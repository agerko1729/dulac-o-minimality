module

public import PeriodDomains.Fibers
public import PeriodDomains.Linear

@[expose] public section

/-!
# Uniform sheets for finite value fibers

A cylindrical decomposition of the incidence supplies all
continuous sections over a base cell. The number and complexity
of the sections are bounded before any class is chosen. Continuous
lifts cannot change their section on a connected domain.
-/

set_option autoImplicit false

noncomputable section

open Set SharpLN SharpLN.LN SharpLN.Filtration SharpLN.Delineation

namespace SharpPeriods.Boxes

variable {a q N D : ℕ}

theorem testBudget_le_levelCost {n : ℕ} (s : Finset (SmoothSA.Pol n)) : testBudget s ≤ levelCost s :=
  Nat.le_mul_of_pos_left _ ((ncard_pos (regions_finite s)).mpr ⟨_, mem_range_self 0⟩)

theorem SignTower.level_le (T : SignTower N) {k : ℕ} (hk : k ≤ N) :
    levelCost (T.tests k) ≤ T.total :=
  Finset.single_le_sum (f := fun k => levelCost (T.tests k)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (by omega))

/-- A finite list of continuous, disjoint sections with explicit
expression bounds. Their images cover each fiber exactly. -/
structure Sheets (R : Set (RealSpace (a+q))) (B : Set (RealSpace a)) (D : ℕ) where
  count : ℕ
  bound : count ≤ D
  value : Fin count → RealSpace a → RealSpace q
  cont : ∀ i, ContinuousOn (value i) B
  graph : ∀ i, GraphOn B (value i) (q+a+1) D
  cover : ∀ c ∈ B, range (fun i => value i c) = valueFiber R c
  disjoint : ∀ c ∈ B, Function.Injective (fun i => value i c)

private theorem swap_graph {t : Finset (SmoothSA.Pol (a+q))} (z : RealSpace (a+q))
    {B : Set (RealSpace a)} {g : RealSpace a → RealSpace q}
    (hg : ∀ c ∈ B, ∀ v, v ∈ valueFiber (region t z) c ↔ v = g c) :
    GraphOn B g (q+a+1) (2 * testBudget t) := by
  let σ : Fin (a+q) → Fin (q+a) := Fin.append (Fin.natAdd q) (Fin.castAdd a)
  have he (c : RealSpace a) (v : RealSpace q) : Fin.append v c ∘ σ = Fin.append c v := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [σ]
  refine ⟨_, signRegion_cost t z σ, fun c hc v => ?_⟩
  change Fin.append v c ∘ σ ∈ region t z ↔ _
  rw [he]
  exact hg c hc v

/-- Uniform sections on any part of a slot region with finite
value fibers. No hypothesis about the fibers elsewhere is needed. -/
theorem SignTower.sheets (T : SignTower N) (hn : a+q ≤ N) (hd : 2 * T.total ≤ D)
    {R : Set (RealSpace (a+q))} (hR : Invariant (T.tests (a+q)) R)
    (y : RealSpace a) {B : Set (RealSpace a)} (hB : B ⊆ region (T.tests a) y)
    (hfin : ∀ c ∈ B, (valueFiber R c).Finite) : Nonempty (Sheets R B D) := by
  classical
  let t := T.tests (a+q)
  let U := region (T.tests a) y
  let I := {C ∈ range (region t) | C ⊆ R ∧ initial '' C = U}
  have hi : I ⊆ range (region t) := fun _ h => h.1
  let _ : Fintype I := ((regions_finite t).subset hi).fintype
  let e := Fintype.equivFin I
  let C (j : Fin (Fintype.card I)) := (e.symm j).val
  have hC (j) : C j ∈ I := (e.symm j).prop
  choose x hx using fun j => (hC j).1
  have hc (j) : IsCell (C j) := by
    rw [← hx j]
    exact region_isCell (T.cylindrical _ hn) _
  have hle : levelCost t ≤ T.total := T.level_le hn
  have hN : Fintype.card I ≤ D := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have := (ncard_le_ncard hi (regions_finite t)).trans (count_le_cost t)
    omega
  choose f hf he using fun j => finite_sheet (hc j)
  have hsub (j) : B ⊆ initial '' C j := by
    rw [(hC j).2.2]
    exact hB
  have hm (j) (c : RealSpace a) (hc : c ∈ B) (v : RealSpace q) :
      v ∈ valueFiber (C j) c ↔ v = f j c := by
    obtain ⟨hv, hu⟩ := he j c (hsub j hc)
    have h : (valueFiber (C j) c).Finite := (hfin c hc).subset (fun _ h => (hC j).2.1 h)
    exact ⟨hu h v, fun e => e.symm ▸ hv⟩
  have hg (j) : GraphOn B (f j) (q+a+1) D := by
    have h := hm j
    rw [← hx j] at h
    have := testBudget_le_levelCost t
    exact (swap_graph (x j) h).enlarge le_rfl (by omega)
  refine ⟨⟨_, hN, f, fun j => (hf j).mono (hsub j), hg, ?_, ?_⟩⟩
  · intro c hc
    ext v
    constructor
    · rintro ⟨j, rfl⟩
      exact (hC j).2.1 ((hm j c hc _).mpr rfl)
    · intro hv
      let z := Fin.append c v
      have hz : region t z ∈ I := by
        refine ⟨mem_range_self _, fun w hw => (hR z w hw).mp hv, ?_⟩
        rw [show initial '' region t z = region (T.tests a) (initial z) from T.image _ hn z,
          show initial z = c from initial_append _ _]
        exact (reg_eq (hB hc)).symm
      let j := e ⟨_, hz⟩
      have hj : C j = region t z := by simp [C, j]
      refine ⟨j, ((hm j c hc v).mp ?_).symm⟩
      rw [hj]
      exact reg_refl _ _
  · intro c hc i j heq
    have hi := (hm i c hc (f i c)).mpr rfl
    have hj := (hm j c hc (f i c)).mpr heq
    rw [← hx i] at hi
    rw [← hx j] at hj
    have he : C i = C j := by
      rw [← hx i, ← hx j]
      exact reg_eq (reg_trans hi (reg_symm hj))
    exact e.symm.injective (Subtype.ext he)

/-- Continuation of any one value is unique in a trivialization. -/
theorem Sheets.transport {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {B : Set (RealSpace a)} {R : Set (RealSpace (a+q))} (S : Sheets R B D)
    (c : Y → RealSpace a) (hc : Continuous c) (hm : ∀ t, c t ∈ B)
    (v : Y → RealSpace q) (hv : Continuous v) (hv' : ∀ t, v t ∈ valueFiber R (c t))
    (i : Fin S.count) {t₀ : Y} (hi : v t₀ = S.value i (c t₀)) (t : Y) :
    v t = S.value i (c t) := by
  let E (j : Fin S.count) := {u | v u = S.value j (c u)}
  have he (j : Fin S.count) : IsClosed (E j) :=
    isClosed_eq hv ((S.cont j).comp_continuous hc hm)
  have heq : (E i)ᶜ = ⋃ j : {j // j ≠ i}, E j := by
    ext u
    simp only [mem_compl_iff, mem_iUnion]
    constructor
    · intro h
      have hval := hv' u
      rw [← S.cover _ (hm u)] at hval
      obtain ⟨j, hj⟩ := hval
      exact ⟨⟨j, fun hji => h (hji ▸ hj.symm)⟩, hj.symm⟩
    · rintro ⟨j, hj⟩ hi
      exact j.prop (S.disjoint _ (hm u) (hj.symm.trans hi))
  have ho : IsOpen (E i) := by
    rw [← isClosed_compl_iff, heq]
    exact isClosed_iUnion_of_finite fun j => he j
  exact (show IsClopen (E i) from ⟨he i, ho⟩).connectedComponent_subset hi
    (by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _)

end SharpPeriods.Boxes
