module

public import PeriodGeometry.GermLocalization
public import PeriodGeometry.PrincipalPlaces

@[expose] public section

/-!
# The prime ideals of the marked parameters

Restrict germs to a coordinate hyperplane. The kernel is
stable under derivatives in the remaining directions.
Euler division identifies it with the principal ideal in
the Noetherian local ring itself.
-/

noncomputable section

set_option autoImplicit false

open Set Filter SharpLN.LN SharpPeriods.Lattice SharpPeriods.Horizontal
open scoped Topology

namespace SharpPeriods.HolomorphicGerm

variable {n m : ℕ}

def erase (i : Fin n) : Space n →L[ℂ] Space n :=
  ContinuousLinearMap.pi fun j => if i = j then 0 else ContinuousLinearMap.proj j

theorem erase_apply (i j : Fin n) (x : Space n) : erase i x j = if i = j then 0 else x j := by
  unfold erase
  by_cases he : i = j <;> simp [he]

theorem erase_vector {i j : Fin n} (he : j ≠ i) : erase i (Pi.single j 1) = Pi.single j 1 := by
  funext t
  rw [erase_apply]
  by_cases h : i = t
  · subst t; simp [he.symm]
  · simp [h]

theorem analytic_erase {f : Space n → ℂ} (hf : AnalyticAt ℂ f 0) (i : Fin n) :
    AnalyticAt ℂ (f ∘ erase i) 0 :=
  (show AnalyticAt ℂ f (erase i 0) by rwa [map_zero]).comp ((erase i).analyticAt _)

def restrictValue (i : Fin n) (t : Hol n) := germ (analytic_erase (analytic t) i)

theorem restrict_germ {f : Space n → ℂ} (hf : AnalyticAt ℂ f 0) (i : Fin n) :
    restrictValue i (germ hf) = germ (analytic_erase hf i) := by
  apply (germ_eq _ _).mpr
  have he := (germ_eq _ _).mp (germ_rep (germ hf))
  exact he.comp_tendsto (by simpa using (erase i).continuous.tendsto 0)

def restrict (i : Fin n) : Hol n →+* Hol n where
  toFun := restrictValue i
  map_one' := restrict_germ (analyticAt_const : AnalyticAt ℂ (fun _ : Space n => (1:ℂ)) 0) i
  map_zero' := restrict_germ (analyticAt_const : AnalyticAt ℂ (fun _ : Space n => (0:ℂ)) 0) i
  map_add' x y := by
    rw [← germ_rep x,← germ_rep y,← germ_add,restrict_germ,restrict_germ,restrict_germ,← germ_add]
  map_mul' x y := by
    rw [← germ_rep x,← germ_rep y,← germ_mul,restrict_germ,restrict_germ,restrict_germ,← germ_mul]

theorem origin_restrict (i : Fin n) (x : Hol n) : origin (restrict i x) = origin x := by
  change origin (restrictValue i x) = _
  rw [← germ_rep x,restrict_germ,origin_germ,origin_germ,Function.comp_apply,map_zero]

theorem restrict_coord (i : Fin n) : restrict i (coord i) = 0 := by
  change restrictValue i (germ (proj_analytic i 0)) = 0
  rw [restrict_germ,germ_zero]
  exact Eventually.of_forall fun x => by simp [erase_apply]

theorem restrict_partial {i j : Fin n} (he : j ≠ i) (x : Hol n) :
    restrict i (partialValue j x) = partialValue j (restrict i x) := by
  change restrictValue i (partialValue j x) = partialValue j (restrictValue i x)
  rw [← germ_rep x,partial_germ,restrict_germ,restrict_germ,partial_germ]
  apply (germ_eq _ _).mpr
  have hl : Tendsto (erase i) (𝓝 0) (𝓝 0) := by simpa using (erase i).continuous.tendsto 0
  filter_upwards [hl.eventually (analytic x).eventually_analyticAt] with z hz
  change direction j (rep x) (erase i z) = direction j (rep x ∘ erase i) z
  rw [direction,direction,(hz.differentiableAt.hasFDerivAt.comp z (erase i).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply,erase_vector he]

variable {Y : Space n → Space m} (h : AnalyticAt ℂ Y 0)

structure Parameters where
  param : Fin n → Local h
  parameter : ∀ i, (param i).val = coord i
  maximal : RingDerivative.parameters param = IsLocalRing.maximalIdeal (Local h)
  closed : ∀ i (x : Local h), partialValue i x.val ∈ affine h

namespace Parameters

variable {h} (P : Parameters h)

def diff (i : Fin n) : RingDerivative (Local h) where
  op :=
    { toFun := fun x => ⟨_,P.closed i x⟩
      map_zero' := Subtype.ext ((derivative i).op.map_zero)
      map_add' x y := Subtype.ext (partial_add i x.val y.val) }
  product a b := Subtype.ext (partial_mul i a.val b.val)

theorem transverse : RingDerivative.Transverse P.diff P.param := by
  intro i j
  apply Subtype.ext
  change partialValue i (P.param j).val = _
  rw [P.parameter]
  have he := derivative_coord i j
  by_cases hh : i = j <;> simp only [hh,↓reduceIte] at he ⊢ <;> exact he

def axis (i : Fin n) := RingHom.ker ((restrict i).comp (affine h).subtype)

theorem kernel (i : Fin n) : axis (h := h) i = Ideal.span {P.param i} := by
  apply le_antisymm
  · apply RingDerivative.axis_division P.diff P.param P.transverse (nat_unit h)
        (by rw [P.maximal]; exact Ideal.IsPrime.ne_top') i
    · intro x hx
      rw [P.maximal,local_maximal]
      change origin x.val = 0
      rw [← origin_restrict i,show restrict i x.val = 0 from hx,map_zero]
    · intro j hj x hx
      change restrict i (partialValue j x.val) = 0
      rw [restrict_partial hj,show restrict i x.val = 0 from hx]
      exact (derivative j).op.map_zero
  · refine Ideal.span_le.mpr (singleton_subset_iff.mpr ?_)
    change restrict i (P.param i).val = 0
    rw [P.parameter,restrict_coord]

theorem prime (i : Fin n) : (Ideal.span {P.param i}).IsPrime := by
  rw [← P.kernel i]
  exact RingHom.ker_isPrime _

theorem nonzero (i : Fin n) : P.param i ≠ 0 := by
  intro he
  have hh := P.parameter i
  rw [he] at hh
  exact coord_ne i hh.symm

theorem detected (i : Fin n) : Detected (P.param i) := Detected.prime (P.nonzero i) (P.prime i)

end Parameters

end SharpPeriods.HolomorphicGerm