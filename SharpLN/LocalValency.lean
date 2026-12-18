module

public import SharpLN.FramePullbacks
public import SharpLN.LogValency
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Regular counts on a disc bound the logarithmic derivative

The scalar test on the disc may have coefficients of any size.
The normalized count is needed only in ordinary dimension one.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular.Disc

noncomputable section

open MvPolynomial LogValency

def unit : Product (Fin 1) := ⟨∅, 0, by simp, by simp⟩

def lift : ℂ →L[ℂ] LN.Space 1 := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ ℂ

@[simp] theorem lift_apply (z : ℂ) (i : Fin 1) : lift z i = z := rfl

@[simp] theorem lift_eq (x : LN.Space 1) : lift (x 0) = x := by
  funext i; rw [Fin.eq_zero i]; rfl

theorem lift_injective : Function.Injective lift := fun _ _ he => congrFun he 0

theorem lifted {z : ℂ} (hz : ‖z‖ < 2) : lift z ∈ unit.P 2 := ⟨fun _ => hz, by simp [unit]⟩

theorem counting {z : ℂ} (hz : ‖z‖ ≤ 1) : lift z ∈ unit.K 1 := ⟨fun _ => hz, by simp [unit]⟩

variable {m B d N : ℕ} (G : Chain unit 2 m B) (H : Poly (Fin 1) m) (hd : H.totalDegree ≤ d)

def scalar := onGraph H G.val ∘ lift

theorem diff {z : ℂ} (hz : ‖z‖ < 2) : DifferentiableAt ℂ (scalar G H) z :=
  (G.onGraph_diff H (lifted hz)).comp z lift.differentiableAt

def tests (c : ℂ) : Tests (Fin 1) m d where
  test _ := H + C (-c)
  degree_le _ := (totalDegree_add _ _).trans (max_le hd (by simp only [totalDegree_C, Nat.zero_le]))

theorem eq_system (c : ℂ) :
    G.system (tests H hd c) = fun x => lift (scalar G H (x 0) - c) := by
  funext x i
  simp only [Chain.system, tests, scalar, onGraph, map_add, eval_C, Function.comp_apply,
    lift_apply, lift_eq, sub_eq_add_neg]

private theorem lift_derivative {F : ℂ → ℂ} {c z : ℂ}
    (hdiff : DifferentiableAt ℂ F z) (hn : deriv F z ≠ 0) :
    Function.Bijective (fderiv ℂ (fun x : LN.Space 1 => lift (F (x 0) - c)) (lift z)) := by
  let π : LN.Space 1 →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  have hf := ((hdiff.hasFDerivAt.sub_const c).comp (lift z) π.hasFDerivAt)
  have hg := lift.hasFDerivAt.comp (lift z) hf
  change HasFDerivAt (fun x : LN.Space 1 => lift (F (x 0) - c)) _ _ at hg
  rw [hg.fderiv]
  have hi : Function.Injective (lift.comp ((fderiv ℂ F z).comp π)).toLinearMap := by
    intro x y he
    have ht : fderiv ℂ F z (x 0) = fderiv ℂ F z (y 0) := lift_injective he
    simp only [fderiv_eq_deriv_mul] at ht
    rw [← lift_eq x, mul_left_cancel₀ hn ht, lift_eq]
  exact ⟨hi, LinearMap.surjective_of_injective hi⟩

theorem regular {z c : ℂ} (hz : ‖z‖ ≤ 1) (hc : scalar G H z = c)
    (hn : deriv (scalar G H) z ≠ 0) : G.IsRegularZero (tests H hd c) (lift z) := by
  refine ⟨counting hz, by simp [eq_system, hc], ?_⟩
  have hdiff := diff G H (hz.trans_lt (show (1 : ℝ) < 2 by norm_num))
  rw [eq_system]
  exact lift_derivative hdiff hn

include hd in
theorem valency (hb : ∀ t, RegularCounts 1 0 B d t → t ≤ N) : Valency (scalar G H) N := by
  classical
  intro c S hS
  have hz (z) (h : z ∈ S.image lift) : G.IsRegularZero (tests H hd c) z := by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hw, hc, hn⟩ := hS w hw
    exact regular G H hd hw hc hn
  have hc : RegularCounts 1 0 B d S.card := by
    simpa only [Fintype.card_fin, unit, Finset.card_empty, Finset.card_image_of_injective S lift_injective]
      using RegularCounts.mk G (tests H hd c) (S.image lift) hz
  exact_mod_cast hb _ hc

include hd in
theorem log_bound (hn : ∀ z ∈ unit.P 2, onGraph H G.val z ≠ 0)
    (hb : ∀ t, RegularCounts 1 0 B d t → t ≤ N) :
    ‖deriv (scalar G H) 0 / scalar G H 0‖ ≤ 64 * Real.pi * (N + 1) := by
  apply log_derivative _ _ (valency G H hd hb)
  · exact fun z hz => (diff G H (by simpa using hz)).differentiableWithinAt
  · exact fun z hz => hn _ (lifted (by simpa using hz))

end

end SharpLN.Annular.Disc
