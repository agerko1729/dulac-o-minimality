module

public import DulacOmin.Language
public import Hilbert16.Interior.BridgeLog
public import Wilkie.SmoothGeometricFamily

@[expose] public section

/-!
# Smooth geometric families

Verify the algebra, smoothness and derivative hypotheses of the complement
proof adapted from Chernikov. The generators are the total analytic functions
with Hilbert16 representations used in Appendix A.
-/

noncomputable section
open Set Wilkie Hilbert16.Interior.Bridge

namespace DulacOmin

def functions (T : Set Atom) (n : ℕ) : Set (RealEuclideanFunction n) :=
  {f | AnalyticOnNhd ℝ f univ ∧ Code T univ f}

variable {T : Set Atom} {n : ℕ}

private theorem add_mem {f g : RealEuclideanFunction n}
    (hf : f ∈ functions T n) (hg : g ∈ functions T n) :
    f + g ∈ functions T n :=
  ⟨fun x hx => (hf.1 x hx).add (hg.1 x hx), hf.2.add hg.2⟩

private theorem mul_mem {f g : RealEuclideanFunction n}
    (hf : f ∈ functions T n) (hg : g ∈ functions T n) :
    f * g ∈ functions T n :=
  ⟨fun x hx => (hf.1 x hx).mul (hg.1 x hx), hf.2.mul hg.2⟩

theorem polynomial_mem (P : MvPolynomial (Fin n) ℝ) :
    (fun x => MvPolynomial.eval x P) ∈ functions T n := by
  induction P using MvPolynomial.induction_on with
  | C c =>
      simp only [MvPolynomial.eval_C]
      exact ⟨fun _ _ => analyticAt_const, Code.const c⟩
  | add p q hp hq =>
      simp only [MvPolynomial.eval_add]
      exact add_mem hp hq
  | mul_X p i hp =>
      simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
      let L : RealEuclidean n →L[ℝ] ℝ := ContinuousLinearMap.proj i
      exact mul_mem hp ⟨fun x _ => L.analyticAt x, Code.linear L⟩

theorem geometric (T : Set Atom) : IsGeometricFunctionFamily (functions T) where
  add := add_mem
  mul := mul_mem
  inv hf hn := ⟨fun x hx => (hf.1 x hx).inv (hn x), hf.2.inv (fun x _ => hn x)⟩
  polynomial := polynomial_mem
  affine_comp := by
    intro m n f hf ℓ
    let L := LinearMap.toContinuousLinearMap ℓ.linear
    have he : (ℓ : RealEuclidean m → RealEuclidean n) = fun x => L x + ℓ 0 := by
      funext x
      simpa [L] using ℓ.map_vadd (0 : RealEuclidean m) x
    rw [he]
    exact ⟨fun x _ => (hf.1 _ (mem_univ _)).comp ((L.analyticAt x).add analyticAt_const),
      ((Code.linear L).add (Code.const (ℓ 0))).map hf.2⟩

theorem smooth (T : Set Atom) : IsEverywhereSmoothFunctionFamily (functions T) :=
  fun _ _ hf => contDiff_iff_contDiffAt.mpr fun x => (hf.1 x (mem_univ x)).contDiffAt

theorem derivative_closed (T : Set Atom) :
    IsCoordinateDerivativeClosedFunctionFamily (functions T) := by
  intro n f hf i
  let e := ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1 : RealEuclidean n)
  exact ⟨fun x hx => (e.analyticAt _).comp (hf.1 x hx).fderiv, hf.2.diff.apply e⟩

theorem smooth_family (T : Set Atom) : IsSmoothFamily (functions T) :=
  ⟨geometric T, smooth T, derivative_closed T⟩

end DulacOmin
