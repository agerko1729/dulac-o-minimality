module

public import PeriodAlteration.Passage
public import PeriodAlteration.Resolution
public import PeriodGeometry.Selection

@[expose] public section

/-!
# Finite covering by sets selected along ultrafilters
-/

namespace SharpPeriods.Alteration

open Set Filter AlgebraicChart
open scoped Topology ContDiff

set_option autoImplicit false

noncomputable section

/-!
## Polynomial equations in affine coordinates
-/

section Bases

open AlgebraicChart

variable {n m : ℕ}

private theorem linear_poly (l : Space n →L[ℂ] ℂ) :
    ∃ P : Boxes.CPoly n, ∀ t, MvPolynomial.eval t P = l t := by
  classical
  refine ⟨∑ i, MvPolynomial.X i * MvPolynomial.C (l (Pi.single i 1)),fun t => ?_⟩
  simp only [map_sum,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C]
  have hh (i : Fin n) : t i * l (Pi.single i 1) = l (Pi.single i (t i)) := by
    rw [← smul_eq_mul,← map_smul]
    congr 1
    ext j
    by_cases h : j = i <;> simp [h]
  simp only [hh,← map_sum,Finset.univ_sum_single]

theorem PolyMap.polynomial {f : Space n → ℂ} (hf : PolyMap f) :
    ∃ P : Boxes.CPoly n, ∀ t, MvPolynomial.eval t P = f t := by
  induction hf with
  | const v => exact ⟨.C v,fun _ => MvPolynomial.eval_C _⟩
  | linear l => exact linear_poly l
  | add _ _ ha hb =>
    obtain ⟨a,ha⟩ := ha
    obtain ⟨b,hb⟩ := hb
    exact ⟨a+b,fun _ => by rw [map_add,ha,hb]⟩
  | weight l _ ha =>
    obtain ⟨a,ha⟩ := ha
    obtain ⟨b,hb⟩ := linear_poly l
    exact ⟨b*a,fun _ => by rw [map_mul,ha,hb]; rfl⟩

theorem PolyMap.coordinates {f : Space n → Space m} (hf : PolyMap f) :
    ∃ P : Fin m → Boxes.CPoly n, evaluate P = f := by
  have h (i : Fin m) := (hf.post (ContinuousLinearMap.proj i)).polynomial
  choose p hp using h
  exact ⟨p,funext fun t => funext fun i => hp i t⟩

def splitSpace (n m : ℕ) : Space (n+m) ≃L[ℂ] Space n × Space m :=
  ((LinearEquiv.piCongrLeft' ℂ (fun _ : Fin (n+m) => ℂ) finSumFinEquiv.symm).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) ℂ ℂ)).toContinuousLinearEquiv

@[simp] theorem splitSpace_first (t : Space (n+m)) (i : Fin n) :
    (splitSpace n m t).1 i = t (i.castAdd m) := rfl

@[simp] theorem splitSpace_last (t : Space (n+m)) (i : Fin m) :
    (splitSpace n m t).2 i = t (i.natAdd n) := rfl

variable (W : Type) [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

def basisL : W ≃L[ℂ] Space (Module.finrank ℂ W) :=
  (Module.finBasis ℂ W).equivFun.toContinuousLinearEquiv

def packL (n : ℕ) : (Space n × W) ≃L[ℂ] Space (n+Module.finrank ℂ W) :=
  ((ContinuousLinearEquiv.refl ℂ (Space n)).prodCongr (basisL W)).trans
    (splitSpace n (Module.finrank ℂ W)).symm

theorem unpack (p : Space n × W) :
    splitSpace _ _ (packL W n p) = (p.1,basisL W p.2) :=
  (splitSpace _ _).apply_symm_apply _

@[simp] theorem packL_first (p : Space n × W) (i : Fin n) :
    packL W n p (i.castAdd _) = p.1 i := congrArg (fun t => t.1 i) (unpack W p)

@[simp] theorem packL_last (p : Space n × W) (i : Fin (Module.finrank ℂ W)) :
    packL W n p (i.natAdd n) = basisL W p.2 i := congrArg (fun t => t.2 i) (unpack W p)

end Bases

/-!
## Local uniqueness and the full Jacobian
-/

section ImplicitChart

open scoped ContDiff

variable {n : ℕ} {W F : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {f : Space n → F} (A : Presentation 0 f W)

theorem Presentation.local_graph :
    ∀ᶠ p in 𝓝 (0,A.y 0), A.p p = 0 ↔ A.y p.1 = p.2 := by
  let _ := FiniteDimensional.complete ℂ W
  have hf : ContDiffAt ℂ ω A.p (0,A.y 0) := (A.eqns.analytic _).contDiffAt
  have ho : (ω : ℕ∞ω) ≠ 0 := by simp
  have hh := hf.eventually_apply_eq_iff_implicitFunction ho A.regular.invertible
  rw [A.zero.self_of_nhds] at hh
  have hh' := (continuousAt_id.prodMk A.analytic.continuousAt).eventually hh
  filter_upwards [hh,continuousAt_fst.eventually (hh'.and A.zero)] with p h h'
  have he := h'.1.mp h'.2
  change hf.implicitFunction ho A.regular.invertible p.1 = A.y p.1 at he
  rwa [he] at h

def Presentation.coords (δ : Space n) (p : Space n × W) := (p.1+δ,A.p p)

omit [FiniteDimensional ℂ W] in
theorem Presentation.coords_poly (δ : Space n) : PolyMap (A.coords δ) :=
  (PolyMap.fst.add (.const δ)).pair A.eqns

omit [FiniteDimensional ℂ W] in
theorem Presentation.coords_at (δ : Space n) :
    Function.Injective (fderiv ℂ (A.coords δ) (0,A.y 0)) := by
  let p := ((0 : Space n),A.y 0)
  have he (v : Space n × W) : D (A.coords δ) p v = (v.1,D A.p p v) := by
    unfold Presentation.coords
    rw [D_pair (PolyMap.fst.add (.const δ) |>.analytic p) (A.eqns.analytic p)]
    simp [D]
    exact D_fst p v
  rintro ⟨z,a⟩ ⟨t,b⟩ h
  change D (A.coords δ) p (z,a) = D (A.coords δ) p (t,b) at h
  rw [he,he] at h
  have he' : z = t := congrArg Prod.fst h
  subst t
  exact Prod.ext rfl (A.regular.unique (congrArg Prod.snd h))

theorem Presentation.coordinates (δ : Space n) :
    let l := packL W n
    let m := n+Module.finrank ℂ W
    ∃ P : Fin m → Boxes.CPoly m, (∀ p, AlgebraicChart.evaluate P (l p) = l (A.coords δ p)) ∧
      ∀ᶠ p in 𝓝 (l (0,A.y 0)), IsUnit (AlgebraicChart.matrix P p) := by
  let l := packL W n
  let p := ((0 : Space n),A.y 0)
  let h := A.coords_poly δ
  let he := (h.comp (PolyMap.linear l.symm.toContinuousLinearMap)).post l.toContinuousLinearMap
  obtain ⟨P,hP⟩ := he.coordinates
  change AlgebraicChart.evaluate P = (fun x => l (A.coords δ (l.symm x))) at hP
  refine ⟨P,fun t => by rw [hP]; simp [l],?_⟩
  have hi : Function.Injective (fderiv ℂ (AlgebraicChart.evaluate P) (l p)) := by
    have hf := (l.hasFDerivAt.comp _ ((h.analytic _).differentiableAt.hasFDerivAt.comp (l p) l.symm.hasFDerivAt)).fderiv
    rw [l.symm_apply_apply] at hf
    rw [hP]
    change Function.Injective (fderiv ℂ (l ∘ A.coords δ ∘ l.symm) (l p))
    rw [hf]
    exact l.injective.comp ((A.coords_at δ).comp l.symm.injective)
  have hc : ContinuousAt (fderiv ℂ (AlgebraicChart.evaluate P)) (l p) := by
    rw [hP]; exact (he.analytic _).fderiv.continuousAt
  filter_upwards [hc (ContinuousLinearMap.isOpen_injective.mem_nhds hi)] with x hx
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w h'
  apply hx
  rwa [AlgebraicChart.evaluate_derivative,AlgebraicChart.evaluate_derivative]

end ImplicitChart

/-!
## Finite covering by sets selected along ultrafilters
-/

section Finite

theorem finite_cover {X J : Type} [TopologicalSpace X] {K : Set X} (hc : IsCompact K)
    (S : J → Set X) (hs : ∀ (U : Ultrafilter X) x, x ∈ K → (U : Filter X) ≤ 𝓝 x →
      ∃ j, S j ∈ (U : Filter X)) :
    ∃ s : Finset J, ∀ x ∈ K, ∃ j ∈ s, x ∈ S j := by
  classical
  by_contra h
  push Not at h
  choose v hv hn using h
  let U := Ultrafilter.of (atTop : Filter (Finset J))
  let V := U.map v
  obtain ⟨x,hx,hh⟩ := hc.ultrafilter_le_nhds V (le_principal_iff.mpr
    (show ∀ᶠ i in (U : Filter _), v i ∈ K from .of_forall hv))
  obtain ⟨j,hj⟩ := hs V x hx hh
  have ha : ∀ᶠ s in (U : Filter (Finset J)), ({j} : Finset J) ⊆ s :=
    Ultrafilter.of_le _ (eventually_ge_atTop ({j} : Finset J))
  have hb : ∀ᶠ s in (U : Filter (Finset J)), v s ∈ S j := hj
  obtain ⟨s,hs,ht⟩ := (ha.and hb).exists
  exact hn s j (hs (Finset.mem_singleton_self _)) ht

end Finite

end
end SharpPeriods.Alteration
