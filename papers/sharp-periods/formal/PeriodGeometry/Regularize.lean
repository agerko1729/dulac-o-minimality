module

public import PeriodGeometry.Bound
public import PeriodGeometry.LogPoint
import SharpLN.AnnularSlice

@[expose] public section

/-!
# From the horizontal equation to a bounded analytic system

A single scalar rescales all columns. No bound on the initial
condition or on this scalar enters the construction.
-/

noncomputable section

set_option autoImplicit false

open Matrix SharpLN.LN SharpPeriods.Exponential

namespace SharpPeriods.Boxes

open Cover

variable {n s l r m d B T N q : ℕ}

def ComplexSystem.inner (H : ComplexSystem n m s d B 16) : ComplexSystem n m s d B 8 where
  euler := H.euler
  value := H.value
  analytic z hz := H.analytic z (fun j => (hz j).trans (by norm_num))
  bound z hz := H.bound z (fun j => (hz j).trans (by norm_num))
  rule := H.rule
  degree := H.degree
  norm := H.norm
  eqn z hz := H.eqn z (fun j => (hz j).trans (by norm_num))

namespace LogSolution

variable (Y : LogSolution n s l r 16) (H : ComplexSystem n m s d B 16)

/-- Each left coefficient occurs in the holomorphic coefficient
system and each residue entry has norm bounded by `T`. -/
structure Coefficients (T : ℕ) where
  index : Fin n → Fin l → Fin l → Fin m
  left : ∀ z ∈ polydisc n 16, ∀ j a b, Y.left j z a b = H.value z (index j a b)
  right : ∀ i a b, ‖Y.residue i a b‖ ≤ T

theorem Coefficients.bounds {Y : LogSolution n s l r 16} {H : ComplexSystem n m s d B 16}
    (h : Y.Coefficients H T) : Y.Bounds B T where
  left j z hz i a := by rw [h.left z hz]; exact H.bound z hz _
  right := h.right

private theorem mixed_scalar {f : Space n → ℂ} {z : Space n} (h : AnalyticAt ℂ f z)
    (c : ℂ) (j : Fin n) : mixed s (fun u => c * f u) z j = c * mixed s f z j := by
  unfold mixed
  rw [((SharpLN.Annular.coordinate_diff h.differentiableAt j).hasDerivAt.const_mul c).deriv,
    mul_left_comm]

theorem regularize (h : Y.Coefficients H T) (ht : l*B+r*T < N) :
    ∃ G : Rectified H.inner l r N T, ∃ c : ℂ, c ≠ 0 ∧ G.residue = Y.residue ∧
      ∀ z, Y.reduced N z = c • G.value z := by
  obtain ⟨C,hC,hb⟩ := reduced_bound h.bounds ht.le
  let c : ℂ := C
  have hc : c ≠ 0 := by simpa [c] using hC.ne'
  let g := fun z => c⁻¹ • Y.reduced N z
  have he (z) : Y.reduced N z = c • g z := by simp [g, smul_smul, hc]
  have ha := holomorphic_reduced h.bounds ht
  let G : Rectified H.inner l r N T := {
    coeff := h.index
    residue := Y.residue
    small := h.right
    value := g
    analytic := fun z hz a b => analyticAt_const.mul (ha a b z hz)
    bounded := by
      intro z hz a b
      simp only [g, Matrix.smul_apply, norm_smul, c, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hC]
      exact (inv_mul_le_iff₀ hC).mpr (by simpa using hb z hz a b)
    equation := by
      intro z hz a b j
      have h₁ : z ∈ polydisc n 16 := fun i => (hz i).trans (by norm_num)
      have h₂ : Y.left j z * g z + rightTerm N Y.residue (g z) j =
          c⁻¹ • (Y.left j z * Y.reduced N z + rightTerm N Y.residue (Y.reduced N z) j) := by
        rw [← mul_shifted, ← mul_shifted, smul_add]
        unfold g
        rw [Matrix.mul_smul, Matrix.smul_mul]
      have h₃ := congrArg (fun U : Rect l r => U a b) h₂
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h₃
      simp_rw [h.left z h₁] at h₃
      change mixed s (fun u => c⁻¹ * Y.reduced N u a b) z j =
        ∑ i, H.value z (h.index j a i) * g z i b + rightTerm N Y.residue (g z) j a b
      rw [mixed_scalar (ha a b z hz), Y.reduced_eqn N h₁, h₃]
  }
  exact ⟨G,c,hc,rfl,he⟩

/-- The same matrix and scalar work for every choice of sectors. -/
theorem realization (h : Y.Coefficients H T) (ht : l*B+r*T < N) :
    ∃ G : Rectified H.inner l r N T, ∃ c : ℂ, c ≠ 0 ∧ G.residue = Y.residue ∧
      ∀ (q : ℕ) (A : Angles n s q) (x : RealSpace (n+n)), x ∈ realBox (n+n) s →
        Y.value (A.logPoint x) = c • (G.value (A.point (liftReal x)) * A.factors N Y.residue x) := by
  obtain ⟨G,c,hc,hr,hG⟩ := Y.regularize H h ht
  refine ⟨G,c,hc,hr,fun q A x hx => ?_⟩
  rw [← Y.recover N (A.logPoint_mem hx), A.proj_logPoint hx, hG, Matrix.smul_mul,
    A.factors_eq Y.commute N hx]

end LogSolution

end SharpPeriods.Boxes
