module

public import DulacOmin.EndpointsAbscissa
public import DulacOmin.EndpointsNode

@[expose] public section

/-! # Analytic normalization of the pole, including its logarithmic residue -/

noncomputable section
open Set Filter Topology Dulac Hilbert16.Interior.Bridge

namespace DulacOmin.Transport

/-- The first `n` terms of a polynomial in ascending order. -/
def trunc (p : ℕ → ℝ) (n : ℕ) (x : ℝ) := ∑ i ∈ Finset.range n, p i * x^i

@[simp] theorem trunc_zero (p : ℕ → ℝ) (x : ℝ) : trunc p 0 x = 0 := by simp [trunc]

theorem trunc_succ (p : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    trunc p (n+1) x = trunc p n x + p n*x^n := Finset.sum_range_succ _ n

@[simp] theorem trunc_origin (p : ℕ → ℝ) (n : ℕ) : trunc p (n+1) 0 = p 0 := by
  induction n with
  | zero => simp [trunc_succ]
  | succ n ih => rw [trunc_succ, ih]; simp

theorem analytic_trunc (p : ℕ → ℝ) (n : ℕ) (x : ℝ) : AnalyticAt ℝ (trunc p n) x :=
  Finset.analyticAt_fun_sum _ (fun i _ => analyticAt_const.mul (analyticAt_id.fun_pow i))

def principal (p : ℕ → ℝ) (k : ℕ) := trunc (fun i => p i / ((i:ℝ)-(k:ℝ))) k

variable {k : ℕ} {p : ℕ → ℝ}

/-- The polar part of a primitive is `principal p k x / x^k`. -/
theorem principal_eq (x : ℝ) : x * deriv (principal p k) x - k*principal p k x =
    trunc p k x := by
  let c := fun i => p i / ((i:ℝ)-(k:ℝ))
  have h (i : ℕ) (hi : i < k) :
      x * (c i * ((i:ℝ)*x^(i-1))) - (k:ℝ) * (c i*x^i) = p i*x^i := by
    have hk : (i:ℝ) - (k:ℝ) ≠ 0 := (sub_neg.mpr (Nat.cast_lt.mpr hi)).ne
    have he : c i * ((i:ℝ) - (k:ℝ)) = p i := div_mul_cancel₀ _ hk
    have he' : x * ((i:ℝ)*x^(i-1)) = i*x^i := by
      cases i <;> simp [pow_succ]; ring
    linear_combination c i * he' + x^i * he
  have hd : HasDerivAt (principal p k) (∑ i ∈ Finset.range k, c i * ((i:ℝ)*x^(i-1))) x :=
    HasDerivAt.fun_sum (u := Finset.range k) (fun i _ => (hasDerivAt_pow i x).const_mul (c i))
  rw [hd.deriv]
  change _ - (k:ℝ) * (∑ i ∈ Finset.range k, c i * x^i) = ∑ i ∈ Finset.range k, p i * x^i
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i hi => h i (Finset.mem_range.mp hi))

def prepared (rev : Bool) (k : ℕ) (p : ℕ → ℝ) (B : Plane → ℝ) (w : Plane) : Plane :=
  (sign rev * w.1^(k+1), trunc p (k+1) w.1 * w.2 + w.1^(k+1)*B w)

theorem prepared_side {T : Set Atom} (h : Supply T) (rev : Bool)
    (hk : 0 < k) (hp : p 0 < 0) {B : Plane → ℝ} (ha : AnalyticAt ℝ B 0) :
    Side T (prepared rev k p B) := by
  let A := principal p k
  have hA (x : ℝ) : AnalyticAt ℝ A x := analytic_trunc _ k x
  have hK : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have h₀ : 0 < A 0 := by
    have he : A 0 = p 0 / (-(k:ℝ)) := by
      cases k
      · simp at hk
      simp [A, principal]
    rw [he]
    exact div_pos_of_neg_of_neg hp (neg_neg_of_pos hK)
  let m := fun x => Real.exp (-Real.log (A x) / (k:ℝ))
  have hm (x) : 0 < m x := Real.exp_pos _
  have ham : AnalyticAt ℝ m 0 := ((analyticAt_log h₀).comp (hA 0)).neg.div_const.rexp'
  let f := fun x => x * m x
  have hf : AnalyticAt ℝ f 0 := analyticAt_id.mul ham
  have hf₀ : f 0 = 0 := zero_mul _
  have hf' (x : ℝ) (hx : AnalyticAt ℝ m x) : deriv f x = m x + x * deriv m x := by
    simpa [f, Pi.mul_def] using ((hasDerivAt_id' x).mul hx.differentiableAt.hasDerivAt).deriv
  have hpos : 0 < deriv f 0 := by rw [hf' 0 ham]; simpa using hm 0
  obtain ⟨g, hg, hg₀, hgf⟩ := left_inverse hf hf₀ hpos
  let c := p k
  let R := fun w : Plane => sign rev * (B w - c * (deriv m w.1 / m w.1) * w.2) / deriv f w.1
  let D := R ∘ changeX g
  have hR : AnalyticAt ℝ R 0 := by
    have hm' : AnalyticAt ℝ (fun w : Plane => deriv m w.1 / m w.1) 0 :=
      (ham.deriv.div ham (hm 0).ne').comp_of_eq analyticAt_fst rfl
    exact (analyticAt_const.mul (ha.sub ((analyticAt_const.mul hm').mul analyticAt_snd))).div
      (hf.deriv.comp_of_eq analyticAt_fst rfl) hpos.ne'
  have hD : AnalyticAt ℝ D 0 := hR.comp_of_eq (analytic_changeX (x := 0) hg) (by simp [changeX, hg₀])
  let v := fun x => deriv f x * x^k / m x
  have hv : AnalyticAt ℝ v 0 := (hf.deriv.mul (analyticAt_id.fun_pow k)).div ham (hm _).ne'
  have hy : Side T (field rev (node rev k c D)) := node_runs h rev hk c hD
  apply hy.change hf hf₀ hpos hg hgf (v := v)
  filter_upwards [hf.eventually_analyticAt, ham.eventually_analyticAt,
    hv.eventually_analyticAt, continuousAt_const.eventually_lt (hA 0).continuousAt h₀,
    continuousAt_const.eventually_lt hf.deriv.continuousAt hpos, hgf] with x hx hm' hv' hAx hdx hgf'
  intro hx'
  refine ⟨hv'.continuousAt, div_pos (mul_pos hdx (pow_pos hx' _)) (hm x), fun z => ?_⟩
  have hmK : m x ^ k = (A x)⁻¹ := by
    rw [show m x = Real.exp (-Real.log (A x) / k) from rfl, ← Real.exp_nat_mul,
      mul_div_cancel₀ _ hK.ne', Real.exp_neg, Real.exp_log hAx]
  have hmd : deriv m x = m x * (-(deriv A x / A x)/(k:ℝ)) :=
    ((((hA x).differentiableAt.hasDerivAt.log hAx.ne').neg.div_const (k:ℝ)).exp).deriv
  have hc : trunc p (k+1) x = x*deriv A x - (k:ℝ)*A x + c*x^k := by
    rw [trunc_succ, ← principal_eq]
  have he : D (f x, z) = R (x,z) := by simp [D, changeX, hgf']
  rw [derivative_changeX (x := (x,z)) hx]
  apply Prod.ext
  · change deriv f x * (sign rev * x^(k+1)) = v x * (sign rev * f x)
    dsimp only [v, f]
    rw [pow_succ]
    field_simp [(hm x).ne']
  change trunc p (k+1) x*z + x^(k+1)*B (x,z) = v x * node rev k c D (f x,z)
  dsimp only [node, nodeNumerator, v]
  rw [he, hc, pow_succ, pow_succ, show (f x)^k = x^k * (A x)⁻¹ by rw [show f x = x*m x from rfl, mul_pow, hmK]]
  dsimp only [R]
  rw [show f x = x*m x from rfl]
  cases rev <;> simp only [sign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] <;>
    field_simp [(hm x).ne'] <;> rw [hf' x hm', hmd] <;> field_simp <;> ring

end DulacOmin.Transport
