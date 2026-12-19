module

public import PeriodCycles.Minors
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

/-!
# Pullbacks of differential forms

Expanding an alternating map in the coordinate frame gives
the signed minors of the Fréchet derivative. Summing over
all ordered row tuples and dividing by the number of
permutations removes any choice of subset order.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory Volumes

variable {n m d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Form (n m : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  RealSpace m [⋀^Fin n]→L[ℝ] E

def multiplicity (n : ℕ) : ℝ := Fintype.card (Equiv.Perm (Fin n))

theorem multiplicity_ne (n : ℕ) : multiplicity n ≠ 0 := by
  unfold multiplicity
  exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin n))).ne'

private theorem expand (ω : RealSpace m [⋀^Fin n]→ₗ[ℝ] E) (v : Fin n → RealSpace m) :
    ω v = ∑ I : Fin n → Fin m, (∏ i, v i (I i)) • ω (frame m ∘ I) := by
  have hv (i : Fin n) : (∑ j, v i j • frame m j) = v i := by
    simpa only [frame,Pi.basisFun_repr] using (Pi.basisFun ℝ (Fin m)).sum_repr (v i)
  have he := ω.toMultilinearMap.map_sum (fun i j => v i j • frame m j)
  simp only [hv] at he
  refine he.trans (Finset.sum_congr rfl fun I _ => ?_)
  exact ω.map_smul_univ _ _

theorem alternating_expansion (ω : RealSpace m [⋀^Fin n]→ₗ[ℝ] E) (v : Fin n → RealSpace m) :
    multiplicity n • ω v = ∑ I : Fin n → Fin m,
      (Matrix.of (fun i j => v i (I j))).det • ω (frame m ∘ I) := by
  calc
    _ = ∑ _ : Equiv.Perm (Fin n), ω v := by
      simp only [multiplicity,Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ I : Fin n → Fin m,
        (Equiv.Perm.sign σ • ∏ i, v (σ i) (I i)) • ω (frame m ∘ I) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [ω.map_congr_perm v σ,expand ω (v ∘ σ),Finset.smul_sum]
      simp only [smul_assoc,Function.comp_apply]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Matrix.det_apply,Matrix.of_apply,Finset.sum_smul]

def density (g : RealSpace n → RealSpace m) (ω : RealSpace m → Form n m E) (x : RealSpace n) :=
  ω (g x) (columns (fderiv ℝ g x))

theorem density_eq (g : RealSpace n → RealSpace m) (ω : RealSpace m → Form n m E) (x : RealSpace n) :
    density g ω x = (multiplicity n)⁻¹ • ∑ I : Fin n → Fin m,
      minor I (fderiv ℝ g x) • ω (g x) (frame m ∘ I) := by
  have h := alternating_expansion (ω (g x)).toAlternatingMap (columns (fderiv ℝ g x))
  simp only [← minor_eq] at h
  change multiplicity n • density g ω x = ∑ I : Fin n → Fin m,
    minor I (fderiv ℝ g x) • ω (g x) (frame m ∘ I) at h
  rw [← h,inv_smul_smul₀ (multiplicity_ne n)]

/-- Absolute integrability on any compact source. No injectivity
or smoothness assumption on the simplex map is needed. -/
theorem density_integrable {S : Set (RealSpace n)} {g : RealSpace n → RealSpace m}
    {ω : RealSpace m → Form n m E} (hg : Signs (mapGraph S g) d) (hs : IsCompact S)
    (hc : ContinuousOn g S) (hω : ContinuousOn ω (g '' S)) : IntegrableOn (density g ω) S := by
  have hcoef (I : Fin n → Fin m) : ContinuousOn (fun x => ω (g x) (frame m ∘ I)) S :=
    (continuous_eval_const _).comp_continuousOn (hω.comp hc (mapsTo_image g S))
  have hi (I : Fin n → Fin m) : IntegrableOn
      (fun x => minor I (fderiv ℝ g x) • ω (g x) (frame m ∘ I)) S :=
    (minor_integrable I hg hs hc).smul_continuousOn (hcoef I) hs
  rw [funext (density_eq g ω)]
  exact (integrable_finsetSum Finset.univ (fun i _ => hi i)).smul _


end SharpPeriods.Cycles
