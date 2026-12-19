module

public import SharpLN.PolyIsolated
public import Mathlib.Topology.Connected.Clopen
import SharpLN.LevelMinima
import Mathlib.Tactic.Linarith
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Components of arbitrary sign conditions

Group points by the number of nonzero tests. Each such level is given
by one polynomial equality and one strict inequality in elementary
symmetric polynomials. On a connected component of a level the signs
are constant. Consequently the component counts add over at most
`D + 1` levels, even for an arbitrary Boolean combination.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SharpLN.FiberDescent

open Set Filter MvPolynomial
open scoped Topology

variable {m D k : ℕ}

/-- The nonvanishing tests at one point. -/
def activeTests (s : Finset (MvPolynomial (Fin m) ℝ)) (x : Fin m → ℝ) :
    Finset (MvPolynomial (Fin m) ℝ) :=
  s.filter fun p => eval x p ≠ 0

/-- Level with exactly `k` nonvanishing tests. -/
def testLevel (s : Finset (MvPolynomial (Fin m) ℝ)) (k : ℕ) : Set (Fin m → ℝ) :=
  {x | (activeTests s x).card = k}

theorem detector_nonneg (s : Finset (MvPolynomial (Fin m) ℝ)) (k : ℕ) (x : Fin m → ℝ) :
    0 ≤ eval x (signDetector s k) := by
  rw [eval_signDetector]
  exact Finset.sum_nonneg fun u _ => Finset.prod_nonneg fun p _ => sq_nonneg _

theorem detector_pos_iff (s : Finset (MvPolynomial (Fin m) ℝ)) (k : ℕ) (x : Fin m → ℝ) :
    0 < eval x (signDetector s k) ↔ k ≤ (activeTests s x).card := by
  constructor
  · intro h
    by_contra! hn
    exact h.ne' (detector_zero s x hn)
  · intro hk
    obtain ⟨t, ht, hcard⟩ := Finset.exists_subset_card_eq hk
    rw [← hcard]
    exact detector_pos (ht.trans (Finset.filter_subset _ _))
      (fun p hp => (Finset.mem_filter.mp (ht hp)).2)

theorem level_eq (s : Finset (MvPolynomial (Fin m) ℝ)) (k : ℕ) :
    testLevel s k = {x | eval x (signDetector s (k + 1)) = 0 ∧ 0 < eval x (signDetector s k)} := by
  ext x
  change (activeTests s x).card = k ↔ _
  constructor
  · intro hk
    have hlt : (activeTests s x).card < k + 1 := by omega
    exact ⟨detector_zero s x hlt, (detector_pos_iff s k x).mpr hk.ge⟩
  · rintro ⟨hz, hp⟩
    have hlo := (detector_pos_iff s k x).mp hp
    have hhi : ¬ k + 1 ≤ (activeTests s x).card :=
      fun h => ((detector_pos_iff s (k + 1) x).mpr h).ne' hz
    omega

/-- Near any point of a level, no nonzero test can vanish or change
sign. Equality of the counts then keeps the remaining tests zero. -/
theorem signs_on_level (s : Finset (MvPolynomial (Fin m) ℝ)) (k : ℕ) (x : testLevel s k) :
    ∀ᶠ y : testLevel s k in 𝓝 x, ∀ p ∈ s,
      (0 < eval x.val p ↔ 0 < eval y.val p) ∧ (eval x.val p = 0 ↔ eval y.val p = 0) := by
  let T := activeTests s x.val
  have he : ∀ᶠ y in 𝓝 x.val, ∀ p ∈ T, eval y p ≠ 0 ∧ (0 < eval x.val p ↔ 0 < eval y p) :=
    (eventually_all_finset T).mpr fun p hp =>
      eventually_same_sign x.val p (Finset.mem_filter.mp hp).2
  filter_upwards [(continuous_subtype_val.tendsto x).eventually he] with y hy
  have hh : T ⊆ activeTests s y.val := fun p hp =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (hy p hp).1⟩
  have heq : T = activeTests s y.val :=
    Finset.eq_of_subset_of_card_le hh (le_of_eq (y.2.trans x.2.symm))
  intro p hp
  by_cases h : p ∈ T
  · exact ⟨(hy p h).2, iff_of_false (Finset.mem_filter.mp h).2 (hy p h).1⟩
  · have hz : eval x.val p = 0 := by simpa [T, activeTests, hp] using h
    rw [heq] at h
    have hz' : eval y.val p = 0 := by simpa [activeTests, hp] using h
    simp [hz, hz']

/-- A component of the target reached from a point of a chosen domain. -/
private def reached {X Y : Type*} [TopologicalSpace X] (S : Set X) (f : Y → X) :
    Set (ConnectedComponents S) :=
  {C | ∃ (y : Y) (hy : f y ∈ S), ConnectedComponents.mk (⟨f y, hy⟩ : S) = C}

/-- If membership pulls back to a clopen constraint, distinct
components reached require distinct components in the domain. -/
private theorem reached_bound {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {f : Y → X} (hf : Continuous f) (hs : IsClopen (f ⁻¹' S)) :
    (reached S f).encard ≤ ENat.card (ConnectedComponents Y) := by
  choose y hy he using (fun C : reached S f => C.2)
  have hi : Function.Injective (ConnectedComponents.mk ∘ y) := by
    intro A B h
    have hv : y A ∈ connectedComponent (y B) := ConnectedComponents.coe_eq_coe'.mp h
    have hs' : f '' connectedComponent (y B) ⊆ S :=
      image_subset_iff.mpr (hs.connectedComponent_subset (hy B))
    have hz : f (y A) ∈ connectedComponentIn S (f (y B)) :=
      (isPreconnected_connectedComponent.image f hf.continuousOn).subset_connectedComponentIn
        ⟨y B, mem_connectedComponent, rfl⟩ hs' ⟨y A, hv, rfl⟩
    rw [connectedComponentIn_eq_image (hy B)] at hz
    obtain ⟨w, hw, hwa⟩ := hz
    have hw' : w = ⟨f (y A), hy A⟩ := Subtype.ext hwa
    rw [hw'] at hw
    exact Subtype.ext ((he A).symm.trans ((ConnectedComponents.coe_eq_coe'.mpr hw).trans (he B)))
  exact ENat.card_le_card_of_injective hi

/-- A continuous parametrization can have arbitrary fibers. Only the
pullbacks of the sign levels need component estimates. -/
theorem SignBudget.of_levels {m D N : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {w : Y → X} (hw : Continuous w) (hs : S ⊆ range w)
    {v : Y → Fin m → ℝ} (h : SignBudget v (w ⁻¹' S) D) (hv : Continuous v)
    (H : ∀ p q : MvPolynomial (Fin m) ℝ, p.totalDegree ≤ 2*D^2 → q.totalDegree ≤ 2*D^2 →
      (∀ x, 0 ≤ eval x p) →
      ENat.card (ConnectedComponents {x : Y | eval (v x) p = 0 ∧ 0 < eval (v x) q}) ≤ (N : ℕ∞)) :
    ENat.card (ConnectedComponents S) ≤ (((D+1)*N : ℕ) : ℕ∞) := by
  obtain ⟨s, hn, hd, htest⟩ := h
  let Z (k : Fin (D+1)) := v ⁻¹' testLevel s k.val
  let f (k : Fin (D + 1)) (x : Z k) := w x.val
  have hg (k : Fin (D + 1)) : IsClopen (f k ⁻¹' S) := by
    let lift : Z k → testLevel s k.val := fun x => ⟨v x.val, x.prop⟩
    have hl : Continuous lift := (hv.comp continuous_subtype_val).subtype_mk _
    have hev (x : Z k) : ∀ᶠ y in 𝓝 x, f k x ∈ S ↔ f k y ∈ S := by
      filter_upwards [(hl.tendsto x).eventually (signs_on_level s k.val (lift x))] with y hy
      exact htest _ _ hy
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun x hx => (hev x).mono fun y hy => mt hy.mpr hx
    · exact isOpen_iff_mem_nhds.mpr fun x hx => (hev x).mono fun y hy => hy.mp hx
  have hcover : (univ : Set (ConnectedComponents S)) ⊆ ⋃ k, reached S (f k) := by
    intro C _
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
    obtain ⟨y, hy⟩ := hs x.prop
    have hcount : (activeTests s (v y)).card ≤ D := (Finset.card_filter_le _ _).trans hn
    let k : Fin (D + 1) := ⟨(activeTests s (v y)).card, by omega⟩
    let z : Z k := ⟨y, rfl⟩
    have hz : f k z = x.val := hy
    exact mem_iUnion_of_mem k ⟨z, hz.symm ▸ x.prop, congrArg ConnectedComponents.mk (Subtype.ext hz)⟩
  have hb (k : Fin (D + 1)) :
      (reached S (f k)).encard ≤ (N : ℕ∞) := by
    apply (reached_bound (hw.comp continuous_subtype_val) (hg k)).trans
    unfold Z
    rw [level_eq]
    exact H _ _ (signDetector_degree hn hd _) (signDetector_degree hn hd _)
      (detector_nonneg s _)
  calc
    _ = (univ : Set (ConnectedComponents S)).encard := by rw [encard_univ]
    _ ≤ (⋃ k, reached S (f k)).encard := encard_mono hcover
    _ ≤ ∑ k, (reached S (f k)).encard := by
      simpa using Finset.set_encard_biUnion_le Finset.univ (fun k => reached S (f k))
    _ ≤ ∑ _k : Fin (D + 1), (N : ℕ∞) :=
      Finset.sum_le_sum fun k _ => hb k
    _ = _ := by simp

/-- Component bound transported from affine coordinates to a space
homeomorphic to that affine space. -/
theorem SignBudget.component_bound {X : Type*} [TopologicalSpace X] {S : Set X}
    (v : X ≃ₜ (Fin m → ℝ)) (h : SignBudget v S D) :
    ENat.card (ConnectedComponents S) ≤ (((D + 1) * (2 * D ^ 2 + 3) ^ m : ℕ) : ℕ∞) := by
  obtain ⟨s, hn, hd, htest⟩ := h
  have hs : SignBudget id (v.symm ⁻¹' S) D :=
    ⟨s, hn, hd, fun x y hxy => htest _ _ (by simpa using hxy)⟩
  refine SignBudget.of_levels v.symm.continuous (fun x _ => v.symm.surjective x)
    hs continuous_id ?_
  exact fun p q hp hq hpos => Minima.level_bound p q hp hq hpos

theorem SignBudget.euclidean_bound {S : Set (E m)}
    (h : SignBudget coords S D) :
    ENat.card (ConnectedComponents S) ≤ (((D + 1) * (2 * D ^ 2 + 3) ^ m : ℕ) : ℕ∞) :=
  SignBudget.component_bound (PiLp.homeomorph 2 (fun _ : Fin m => ℝ)) h

theorem SignBudget.affine_bound {S : Set (Fin m → ℝ)}
    (h : SignBudget id S D) :
    ENat.card (ConnectedComponents S) ≤ (((D + 1) * (2 * D ^ 2 + 3) ^ m : ℕ) : ℕ∞) :=
  SignBudget.component_bound (Homeomorph.refl _) h

/-- A primitive recursive exponent independent of the degree. -/
def componentExponent (m : ℕ) : ℕ := 3 * m + 1

theorem componentExponent_primrec : Primrec componentExponent :=
  Primrec.succ.comp (Primrec.nat_mul.comp (.const 3) .id)

theorem level_cost (m D : ℕ) :
    (D + 1) * (2 * D ^ 2 + 3) ^ m ≤ (D + 2) ^ componentExponent m := by
  have hd : 2 * D ^ 2 + 3 ≤ (D + 2) ^ 3 := by nlinarith [Nat.zero_le (D ^ 3)]
  rw [componentExponent, pow_succ (D + 2), pow_mul, mul_comm (((D + 2) ^ 3) ^ m)]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hd m)

theorem SignBudget.polynomial_bound {X : Type*} [TopologicalSpace X] {S : Set X}
    (v : X ≃ₜ (Fin m → ℝ)) (h : SignBudget v S D) :
    ENat.card (ConnectedComponents S) ≤ ((D + 2) ^ componentExponent m : ℕ) := by
  apply (SignBudget.component_bound v h).trans
  exact_mod_cast level_cost m D

end SharpLN.FiberDescent
