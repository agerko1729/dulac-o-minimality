module

public import PeriodGeometry.PullLattice

@[expose] public section

/-!
# Testing poles when the denominator is a product of primes

For a denominator supported on principal primes,
regularity at those primes suffices. This version of the
double dual argument works in any Noetherian domain.
-/

noncomputable section

set_option autoImplicit false

open Set IsLocalRing Matrix

namespace SharpPeriods.Lattice

variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]

local notation "K" => FractionRing R
local notation "φ" => algebraMap R (FractionRing R)

theorem principal_dvr (p : Ideal R) [p.IsPrime] {t : R} (ht : t ≠ 0)
    (he : p = Ideal.span {t}) : IsDiscreteValuationRing (Localization.AtPrime p) := by
  let T := Localization.AtPrime p
  let g := algebraMap R T
  have h : maximalIdeal T = Ideal.span {g t} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p T]
    change p.map g = _
    rw [congrArg (Ideal.map g) he,Ideal.map_span,image_singleton]
  have hn : maximalIdeal T ≠ ⊥ := by
    rw [h,Submodule.ne_bot_iff]
    refine ⟨g t,Ideal.subset_span (mem_singleton _),fun h' => ht (IsFractionRing.to_map_eq_zero_iff.mp (?_ : φ t = 0))⟩
    rw [IsScalarTower.algebraMap_apply R T K,h',map_zero]
  have hf : ¬ IsField T := isField_iff_maximalIdeal_eq.not.mpr hn
  have hm : (maximalIdeal T).IsPrincipal := ⟨⟨_,h⟩⟩
  exact ((IsDiscreteValuationRing.TFAE T hf).out 1 5).mpr hm

def Tested (x : K) : Prop :=
  ∀ (p : Ideal R) [p.IsPrime] [IsDiscreteValuationRing (Localization.AtPrime p)],
    p.height = 1 → InRing (Localization.AtPrime p) x

/-- A denominator whose poles are detected at height one. -/
def Detected (c : R) : Prop :=
  c ≠ 0 ∧ ∀ x : K, InRing R (φ c*x) → Tested x → InRing R x

namespace Detected

omit [IsNoetherianRing R] in
theorem unit {c : R} (hc : IsUnit c) : Detected c := by
  refine ⟨hc.ne_zero,fun x hx _ => InRing.of_unit_mul hc ?_⟩
  rwa [mul_comm]

theorem prime {c : R} (hc : c ≠ 0) (hp : (Ideal.span {c}).IsPrime) : Detected c := by
  let p : Ideal R := Ideal.span {c}
  have : p.IsPrime := hp
  have : IsDiscreteValuationRing (Localization.AtPrime p) := principal_dvr p hc rfl
  have hd := IsDiscreteValuationRing.ringKrullDim_eq_one (R := Localization.AtPrime p)
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p] at hd
  have he : p.height = 1 := by exact_mod_cast hd
  refine ⟨hc,?_⟩
  rintro x ⟨a,ha⟩ h
  obtain ⟨s,hs,hp'⟩ := Set.not_subset.mp (localization_denominator p (h p he))
  obtain ⟨b,hb⟩ := hs
  have h' : s*a = c*b := by
    apply IsFractionRing.injective R K
    rw [map_mul,map_mul,ha,hb]
    ring
  have hh : a ∈ p := hp.mem_or_mem (show s*a ∈ p from h'.symm ▸ p.mul_mem_right _ (Ideal.subset_span (mem_singleton c)))
    |>.resolve_left hp'
  obtain ⟨d,hq⟩ := Ideal.mem_span_singleton.mp hh
  rw [hq,map_mul] at ha
  exact ⟨d,mul_left_cancel₀ (IsFractionRing.to_map_eq_zero_iff.not.mpr hc) ha⟩

omit [IsNoetherianRing R] in
theorem mul {c d : R} (hc : Detected c) (hd : Detected d) : Detected (c*d) := by
  refine ⟨mul_ne_zero hc.1 hd.1,fun x hx h => hd.2 x ?_ h⟩
  rw [map_mul,mul_assoc] at hx
  exact hc.2 _ hx fun p _ _ hp => ((InRing.map d).tower _).mul (h p hp)

omit [IsNoetherianRing R] in
theorem pow {c : R} (hc : Detected c) (k : ℕ) : Detected (c^k) := by
  induction k with
  | zero => rw [pow_zero]; exact unit isUnit_one
  | succ k ih => rw [pow_succ]; exact ih.mul hc

omit [IsNoetherianRing R] in
theorem product {α : Type*} (s : Finset α) (f : α → R)
    (h : ∀ i ∈ s, Detected (f i)) : Detected (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact unit isUnit_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).mul (ih fun i hi => h _ (Finset.mem_insert_of_mem hi))

end Detected

namespace Calculus

variable {ι : Type*} {r : ℕ} (D : Calculus (FractionRing R) ι) (h : D.Regular R)
    {c : R} (A : ι → Matrix (Fin r) (Fin r) R)

theorem detected_gauge (hc : Detected c) (hp : D.Places (rationalMatrix c A) h) :
    ∃ G : Gauge (D.rowOps (rationalMatrix c A) h) (D.rowOps (rationalMatrix c A) h).extended,
      ∀ i, G.rows i ∈ cleared R (φ (c^(r-1))) := by
  let B := rationalMatrix c A
  let F := D.rowOps B h
  have hB := rationalMatrix_cleared hc.1 A
  have hw : F.words ≤ cleared R (φ c ^ (r-1)) :=
    D.layer_denominator B h (InRing.map c) hB (r-1)
  have h₁ (i : ι) : MapsTo (F.op i) F.words F.extended := by
    intro x hx y hy
    rw [dotProduct_comm]
    apply (hc.pow ((r-1)+1)).2
    · rw [map_pow,dotProduct,Finset.mul_sum]
      refine InRing.sum _ fun j _ => ?_
      have hj := dual_integral F.has_initial hy j
      rw [one_mul] at hj
      rw [← mul_assoc]
      exact (D.row_cleared B h (InRing.map c) hB i (r-1) (hw hx) j).mul hj
    · intro p _ _ he
      obtain ⟨L,hL,hl⟩ := F.local_stable _ (D.local_lattices B hp) p he
      rw [hL]
      exact F.dual_into _ L hL _ hy _ (hl i (F.into_layer _ L hL _ hx))
  have hs : F.Stable F.extended := F.hull_stable _ (D.dual B h) h₁
  rw [← map_pow] at hw
  have hd : φ (c^(r-1)) ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr (pow_ne_zero _ hc.1)
  obtain ⟨G⟩ := gauge_of_fg F F.extended (fun _ hx => F.words_le (F.has_initial hx)) (hull_fg hd hw) hs
  exact ⟨G,fun i => hull_cleared hw (G.mem i)⟩

theorem detected_frame (hc : Detected c) (hp : D.Places (rationalMatrix c A) h) :
    Nonempty (RingFrame (D.base h) c A) := by
  obtain ⟨G,hG⟩ := D.detected_gauge h A hc hp
  exact D.frame_of_gauge h A hc.1 G hG

end Calculus

end SharpPeriods.Lattice