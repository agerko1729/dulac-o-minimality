module

public import PeriodDomains.ZeroCycles
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

/-!
# Closed degree-zero forms on semialgebraic fibers

The integral of a zero-form along a zero-cycle is the weighted
sum of its point values. The form is locally constant along
each used fiber. Its graph is semialgebraic on the total space.
Continuous transport of the points and scalar independence of
the endpoint sum are the branch hypotheses.
-/

set_option autoImplicit false

noncomputable section

open Set SharpLN SharpLN.LN SharpLN.Delineation
open SharpLN.SmoothSA (Pol)
open scoped unitInterval

namespace SharpPeriods.Boxes

variable {a b h m q n N A D d : ℕ} {ι : Type*}

/-- Existentially project any number of coordinates at once. -/
theorem SignTower.project_invariant (T : SignTower N) {k n : ℕ} (hk : k ≤ n) (hn : n ≤ N)
    {R : Set (RealSpace n)} (hr : Invariant (T.tests n) R) :
    Invariant (T.tests k) (Formula.front hk '' R) := by
  have step (x y : RealSpace k) (hy : y ∈ region (T.tests k) x)
      (hx : x ∈ Formula.front hk '' R) : y ∈ Formula.front hk '' R := by
    obtain ⟨z, hz, rfl⟩ := hx
    rw [← T.image hk hn z] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    exact mem_image_of_mem _ ((hr z w hw).mp hz)
  exact fun x y hy => ⟨step x y hy, step y x (reg_symm hy)⟩

/-- Slots precede values, which precede fiber points. -/
def zeroFormGraph (X : RealSpace a → Set (RealSpace h))
    (ω : RealSpace a → RealSpace h → RealSpace q) : Set (RealSpace (a+q+h)) :=
  {z | suffix z ∈ X (initial (initial z)) ∧ suffix (initial z) = ω (initial (initial z)) (suffix z)}

def zeroFormValues (X : RealSpace a → Set (RealSpace h))
    (ω : RealSpace a → RealSpace h → RealSpace q) : Set (RealSpace (a+q)) :=
  initial '' zeroFormGraph X ω

variable {X : RealSpace a → Set (RealSpace h)} {ω : RealSpace a → RealSpace h → RealSpace q}

theorem zeroForm_fiber (c : RealSpace a) : valueFiber (zeroFormValues X ω) c = ω c '' X c := by
  ext v
  constructor
  · rintro ⟨z, hz, he⟩
    change initial z = Fin.append c v at he
    simp only [zeroFormGraph, mem_ofPred_eq, he, initial_append, suffix_append] at hz
    exact ⟨suffix z, hz.1, hz.2.symm⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨Fin.append (Fin.append c (ω c x)) x, ?_, initial_append _ _⟩
    simpa only [zeroFormGraph, mem_ofPred_eq, initial_append, suffix_append, and_true] using hx

/-- A locally constant zero-form takes only finitely many values
on a semialgebraic fiber, even if the fiber has positive dimension. -/
theorem finite_form_values {s : Finset (Pol (a+q+h))} (hc : Cylindrical s)
    (hg : Invariant s (zeroFormGraph X ω)) (c : RealSpace a)
    (hw : IsLocallyConstant (fun x : X c => ω c x)) :
    (valueFiber (zeroFormValues X ω) c).Finite := by
  classical
  let R := valueFiber (zeroFormValues X ω) c
  let J := range (region s)
  have : Finite J := (regions_finite s).to_subtype
  have hex (v : R) : ∃ z ∈ zeroFormGraph X ω, initial z = Fin.append c v.val := v.prop
  choose z hz he using hex
  let f (v : R) : J := ⟨region s (z v), mem_range_self _⟩
  have hinj : Function.Injective f := by
    intro v w heq
    let C := region s (z v)
    have hv : z v ∈ C := reg_refl _ _
    have hw' : z w ∈ C := by
      change z w ∈ (f v).val
      rw [heq]
      exact reg_refl _ _
    have hsub : C ⊆ zeroFormGraph X ω := fun _ hu => (hg _ _ hu).mp (hz v)
    let hk : a ≤ a+q+h := by omega
    let B := slice hk C c
    have hpre (v : R) : Formula.front hk (z v) = c := by
      change initial (initial (z v)) = c
      rw [he, initial_append]
    let v' : B := ⟨z v, hv, hpre v⟩
    let w' : B := ⟨z w, hw', hpre w⟩
    have hB := slice_cell hk (region_isCell hc (z v)) ⟨z v, hv, hpre v⟩
    have : PreconnectedSpace B := isPreconnected_iff_preconnectedSpace.mp hB.connected.2
    have hm (u : B) : suffix u.val ∈ X c ∧ suffix (initial u.val) = ω c (suffix u.val) := by
      have h₁ := hsub u.prop.1
      have h₂ : initial (initial u.val) = c := u.prop.2
      simpa only [zeroFormGraph, mem_ofPred_eq, h₂] using h₁
    let p (u : B) : X c := ⟨suffix u.val, (hm u).1⟩
    have hp : Continuous p := (continuous_suffix.comp continuous_subtype_val).subtype_mk _
    have hh := (hw.comp_continuous hp).apply_eq_of_preconnectedSpace v' w'
    have hvw : suffix (initial (z v)) = suffix (initial (z w)) :=
      (hm v').2.trans (hh.trans (hm w').2.symm)
    apply Subtype.ext
    simpa only [he, suffix_append] using hvw
  have : Finite R := Finite.of_injective f hinj
  exact Set.toFinite R

/-- Local constancy of the zero-form is automatic on finite fibers. -/
theorem locally_constant_finite (c : RealSpace a) (hf : (X c).Finite) :
    IsLocallyConstant (fun x : X c => ω c x) := by
  have : Finite (X c) := hf.to_subtype
  exact fun _ => isOpen_discrete _

/-- A cycle at each initial point is represented by an arbitrary
finite list of points with real matrix coefficients. Real or complex
scalar coefficients are special cases. -/
def PointCycles (U : Set (RealSpace (b+a))) (l : RealSpace (b+a) → ι)
    (X : RealSpace a → Set (RealSpace h)) (ω : RealSpace a → RealSpace h → RealSpace q)
    (P : RealSpace (b+a) → RealSpace m) : Prop :=
  ∀ y ∈ U, ∃ k : ℕ, ∃ M : Fin k → Fin m → Fin q → ℝ, ∃ p : Fin k → RealSpace h,
    (∀ i, p i ∈ X (suffix y)) ∧
    ∀ z (γ : Path y z), Admissible U l γ →
      ∃ g : Fin k → I → RealSpace h,
        (∀ i, Continuous (g i) ∧ g i 0 = p i ∧ ∀ t, g i t ∈ X (suffix (γ t))) ∧
        P z = weighted M (fun i => ω (suffix z) (g i 1))

def ContinuousForm (U : Set (RealSpace (b+a))) (X : RealSpace a → Set (RealSpace h))
    (ω : RealSpace a → RealSpace h → RealSpace q) : Prop :=
  ContinuousOn (fun z : RealSpace a × RealSpace h => ω z.1 z.2)
    {z | z.1 ∈ suffix '' U ∧ z.2 ∈ X z.1}

theorem PointCycles.values {U : Set (RealSpace (b+a))} {l : RealSpace (b+a) → ι}
    {P : RealSpace (b+a) → RealSpace m} (hP : PointCycles U l X ω P) (hw : ContinuousForm U X ω) :
    ZeroContinuation U l (zeroFormValues X ω) P := by
  intro y hy
  obtain ⟨k, M, p, hp, hval⟩ := hP y hy
  refine ⟨k, M, fun i => ω (suffix y) (p i), ?_, fun z γ hγ => ?_⟩
  · intro i
    rw [zeroForm_fiber]
    exact mem_image_of_mem _ (hp i)
  obtain ⟨g, hg, he⟩ := hval z γ hγ
  let f (i : Fin k) (t : I) := ω (suffix (γ t)) (g i t)
  refine ⟨f, fun i => ⟨?_, by simp [f, (hg i).2.1], fun t => ?_⟩, by simpa [f] using he⟩
  · have hc := (continuous_suffix.comp γ.continuous).prodMk (hg i).1
    exact hw.comp_continuous hc (fun t => ⟨mem_image_of_mem _ (hγ t).1, (hg i).2.2 t⟩)
  · rw [zeroForm_fiber]
    exact mem_image_of_mem _ ((hg i).2.2 t)

/-- Uniform graph bound for degree-zero integrals. The graph of
the fiber and form supplies the template cost. The independent
domain budget counts the coefficient graph and the cuts. -/
theorem zero_form_cost {U : Set (RealSpace (b+a))} {l : RealSpace (b+a) → ι}
    {s : Finset (Pol N)} (hk : b+a ≤ N) (hs : ListBound s D) (hU : CutDomain s U l)
    (hg : FiberDescent.SignBudget id (zeroFormGraph X ω) d) (hw : ContinuousForm U X ω)
    (hl : ∀ y ∈ U, IsLocallyConstant (fun x : X (suffix y) => ω (suffix y) x))
    {P : RealSpace (b+a) → RealSpace m} (hm : m ≤ 2) (hP : PointCycles U l X ω P)
    (hA : zeroPrice b a m q ((d+2)^cadExponent (a+q+h)) ≤ A) :
    Psi (b+m) (branchGraph U (fun z v => v = P z)) A ((A+3) * (D+A+2)^cadExponent N) := by
  obtain ⟨t, ht, hd, hgt⟩ := hg
  obtain ⟨S, hS, hb, _⟩ := common_elimination t ⟨ht, hd⟩
  have hinv := (show Invariant t (zeroFormGraph X ω) from hgt).mono hS
  have hfin := fun y hy => finite_form_values (S.cylindrical _ le_rfl) hinv (suffix y) (hl y hy)
  have hproj := S.project_invariant (Nat.le_add_right (a+q) h) le_rfl hinv
  have hp := zeroPrice_large b a m q ((d+2)^cadExponent (a+q+h))
  have hle := S.level_le (show a ≤ a+q+h by omega)
  have hslot := (listBound_of_budget (S.tests a)).mono (testBudget_le_levelCost (S.tests a))
  exact branch_cost hk hs (hslot.mono (by omega)) hm (by omega) hU
    ((hP.values hw).pathwise hfin S (by omega) hb hproj hA)

end SharpPeriods.Boxes
