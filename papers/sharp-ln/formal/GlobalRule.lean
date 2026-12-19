module

public import GlobalChain

/-!
# Definability of the individual global scalar rules

On a disc of radius strictly between 1 and `a n`, the input, reciprocal,
sine and cosine form a bounded chain. Both the forward map and its rate
are polynomial outputs. Invert the rate on the real interval only, so
possible complex poles of the reciprocal rate cause no difficulty.
-/

@[expose] public section
noncomputable section
open Set
namespace Pfaffian.Fixed
open SharpLN SharpLN.LN
set_option autoImplicit false

private abbrev P := MvPolynomial (Fin 4) ℂ

private def state (n : ℕ) (z : ℂ) : Space 4 := ![z,v n z,S n z,C n z]

private def system (n : ℕ) : Fin 4 → P :=
  let p := MvPolynomial.X 1 ^ 2
  let q := MvPolynomial.C (t n : ℂ) * p
  ![1,p,q * MvPolynomial.X 3,-q * MvPolynomial.X 2]

variable {n : ℕ}

private lemma state_deriv (z : ℂ) (hz : ‖z‖ < a n) (i : Fin 4) :
    HasDerivAt (fun w => state n w i) (MvPolynomial.eval (state n z) (system n i)) z := by
  have hd : (a n : ℂ) - z ≠ 0 := by
    intro e
    rw [← sub_eq_zero.mp e,Complex.norm_real,Real.norm_eq_abs] at hz
    exact hz.not_ge (le_abs_self _)
  have dv : HasDerivAt (v n) (v n z ^ 2) z := by
    convert ((hasDerivAt_id' z).const_sub (a n : ℂ)).inv hd using 1 <;>
      first | rfl | simp [v,inv_pow]
  have da : HasDerivAt (arg n) (t n * v n z ^ 2) z :=
    (dv.const_mul (t n : ℂ)).sub_const (Real.pi : ℂ)
  fin_cases i
  · simpa [state,system] using hasDerivAt_id' z
  · simpa [state,system] using dv
  · simpa [state,system,S,C,mul_comm] using da.csin
  · simpa [state,system,S,C,mul_comm] using da.ccos

private lemma real_arg (x : ℝ) (hx : x < a n) : arg n x = (↑(Real.pi * phase n x) : ℂ) := by
  have hd : a n - x ≠ 0 := (sub_pos.mpr hx).ne'
  have he : t n * (a n - x)⁻¹ - Real.pi = Real.pi * phase n x := by
    unfold t phase
    field_simp
    ring
  rw [← he,arg,v]
  push_cast
  rfl

private lemma output (hn : 2 ≤ n) (g : ℝ → ℝ) (p : P)
    (hg : ∀ x : ℝ, x < a n → MvPolynomial.eval (state n x) p = (g x : ℂ)) :
    (univ : Set ℝ).Definable Model.language (functionGraph G g) := by
  obtain ⟨r,hr,hr'⟩ := exists_between (a_gt hn)
  exact unit_graph (state n) (system n) hr (fun z hz => state_deriv z (hz.trans_lt hr')) p g
    (fun x hx => hg x ((le_abs_self x).trans_lt (hx.trans hr')))

theorem forward_definable (hn : 2 ≤ n) :
    (univ : Set ℝ).Definable Model.language (functionGraph G (h n)) := by
  let b := 2 * Real.pi * (n : ℝ)^2 * (a n + 1)
  refine output hn _ (MvPolynomial.X 0 + MvPolynomial.X 2 * MvPolynomial.C (↑b⁻¹ : ℂ)) ?_
  intro x hx
  simp [state,h,b,S,real_arg x hx,div_eq_mul_inv]

theorem rate_definable (hn : 2 ≤ n) :
    (univ : Set ℝ).Definable Model.language (functionGraph G (rate n)) := by
  refine output hn _ (1 + MvPolynomial.C (c n : ℂ) * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 3) ?_
  intro x hx
  simp [state,rate,c,v,C,real_arg x hx,div_eq_mul_inv,mul_inv_rev,inv_pow]
  ring

theorem solution_definable (hn : 2 ≤ n) :
    (univ : Set ℝ).Definable Model.language (functionGraph G (f n)) := by
  let s : Fin 2 → Fin 2 := ![1,0]
  have eq : (fun x => x ∘ s) ⁻¹' functionGraph G (h n) = functionGraph G (f n) := by
    ext x
    change x 1 ∈ G ∧ h n (x 1) = x 0 ↔ x 0 ∈ G ∧ f n (x 0) = x 1
    constructor
    · rintro ⟨hy,he⟩
      rw [← he]
      exact ⟨(bijective hn).mapsTo hy,inverse hn hy⟩
    · rintro ⟨hx,he⟩
      rw [← he]
      exact image_inverse hn hx
  rw [← eq]
  exact (forward_definable hn).preimage_comp s

theorem rule_definable (hn : 2 ≤ n) :
    (univ : Set ℝ).Definable Model.language (functionGraph G (rule n)) := by
  let s : Fin 2 → Fin 3 := ![0,2]
  let p : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2 * MvPolynomial.X 1 - 1
  let Z := (fun x => x ∘ s) ⁻¹' functionGraph G (rate n) ∩ Filtration.zeros p
  have hz : (univ : Set ℝ).Definable Model.language Z :=
    ((rate_definable hn).preimage_comp s).inter (Model.definable_of_cost (.poly p))
  have eq : Fin.init '' Z = functionGraph G (rule n) := by
    ext x
    constructor
    · rintro ⟨y,⟨⟨hy,he⟩,hp⟩,rfl⟩
      change rate n (y 0) = y 2 at he
      change y 0 ∈ G ∧ (rate n (y 0))⁻¹ = y 1
      have hh : y 2 * y 1 = 1 := by simpa [Filtration.zeros,p,sub_eq_zero] using hp
      exact ⟨hy,by rw [he]; exact inv_eq_of_mul_eq_one_right hh⟩
    · rintro ⟨hx,he⟩
      have hn' : rate n (x 0) ≠ 0 := by linarith [rate_gt hn hx]
      let y : RealSpace 3 := ![x 0,x 1,rate n (x 0)]
      refine ⟨y,⟨⟨hx,rfl⟩,?_⟩,?_⟩
      · simp [Filtration.zeros,p,y,← he,rule,hn']
      funext i
      fin_cases i <;> rfl
  rw [← eq]
  exact hz.image_comp Fin.castSucc

end Pfaffian.Fixed
