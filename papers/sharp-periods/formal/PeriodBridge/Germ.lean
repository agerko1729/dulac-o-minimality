module

public import PeriodBridge.Real

@[expose] public section

/-!
# Holomorphic horizontal germs and the real analytic pairing

The real numerator and denominator extend along with the solution.
The proof identifies the germ on a whole real neighborhood.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Bridge

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes Set Filter MvPolynomial SharpPeriods.Horizontal SharpPeriods.AlgebraicChart

open scoped Topology

variable {n r : ℕ} {D : Data n r} {U : Set (RealSpace n)} {f : RealSpace n → RealSpace r}
  {w : RealSpace n → ℝ} {L : Fin r → RPoly n}

def Evaluates (D : Data n r) (U : Set (RealSpace n)) (f : RealSpace n → RealSpace r)
    (L : Fin r → RPoly n) (w : RealSpace n → ℝ) : Prop :=
  ∀ x ∈ U, eval x D.den * w x = ∑ i, eval x (L i) * f x i

def value (D : Data n r) (L : Fin r → RPoly n) (Z : Space n → Space r) (z : Space n) :=
  (∑ i, atComplex z (L i) * Z z i) / atComplex z D.den

theorem value_hol {W : Set (Space n)} (hW : W ⊆ base D) {Z : Space n → Space r}
    (hZ : Section W (left D) Z) : AnalyticOnNhd ℂ (value D L Z) W := by
  intro z hz
  have ha (i : Fin r) := (eval_analytic (extend n (L i)) z).mul (hZ.1 i z hz)
  exact (Finset.analyticAt_fun_sum _ (fun i _ => ha i)).div (eval_analytic _ _) (hW hz)

theorem value_real (hw : Evaluates D U f L w) {x : RealSpace n} (hx : x ∈ U)
    (hn : x ∈ D.regular) {Z : Space n → Space r} (he : raised f x = Z (liftReal x)) :
    value D L Z (liftReal x) = (w x : ℂ) := by
  rw [value, ← he]
  simp only [at_real, raised, liftReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← hw x hx,
    ← Complex.ofReal_div, mul_div_cancel_left₀ _ hn]

def Germ (D : Data n r) (f : RealSpace n → RealSpace r) (L : Fin r → RPoly n)
    (w : RealSpace n → ℝ) (x : RealSpace n) : Prop :=
  ∃ W, IsOpen W ∧ W ⊆ base D ∧ liftReal x ∈ W ∧
    ∃ Z, Section W (left D) Z ∧ AnalyticOnNhd ℂ (value D L Z) W ∧
      ∀ᶠ y in 𝓝 x, raised f y = Z (liftReal y) ∧ value D L Z (liftReal y) = (w y : ℂ)

theorem germ (h : D.Solution U f) (ho : IsOpen U) (hf : D.ZeroCurvature)
    (hw : Evaluates D U f L w) {x : RealSpace n} (hx : x ∈ U) : Germ D f L w x := by
  obtain ⟨W, hW, hs, hx', Z, hZ, he⟩ := (horizontal h ho hf).germ hx
  refine ⟨W, hW, hs, hx', Z, hZ, value_hol hs hZ, ?_⟩
  filter_upwards [he, ho.mem_nhds hx] with y hy hy'
  exact ⟨hy, value_real hw hy' (h.valid hy') hy⟩

theorem Germ.analytic {x : RealSpace n} (h : Germ D f L w x) : AnalyticAt ℝ w x := by
  obtain ⟨W, _, _, hx, Z, _, hz, he⟩ := h
  have hc := (hz _ hx).restrictScalars (𝕜 := ℝ)
  have ha : AnalyticAt ℝ (fun y => (value D L Z (liftReal y)).re) x :=
    (Complex.reCLM.analyticAt _).comp (hc.comp ((inclusion n).analyticAt x))
  apply ha.congr
  filter_upwards [he] with y hy
  rw [hy.2, Complex.ofReal_re]

end SharpPeriods.Bridge
