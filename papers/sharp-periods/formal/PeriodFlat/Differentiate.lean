module

public import PeriodFlat.Directions

@[expose] public section

/-!
# Product rules for the real matrix equations

On an open set where the common denominator does not vanish,
a differentiable solution has commuting coordinate derivatives.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Flat

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Set Filter Transport

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]


open scoped Topology

variable {U : Set (Point n)} {x : Point n} {f g : Point n → ι → ℝ}

def Diff (f : Point n → ι → ℝ) (x : Point n) := ∀ k, DifferentiableAt ℝ (fun z => f z k) x

omit [Fintype ι] [DecidableEq ι] in
theorem dv_congr (he : f =ᶠ[𝓝 x] g) (j : Fin n) : dv j f x = dv j g x := by
  funext i
  have hh : (fun z => f z i) =ᶠ[𝓝 x] (fun z => g z i) := he.mono (fun _ h => congrFun h i)
  simp only [dv, dir, hh.fderiv_eq]

def times (A : Mat n ι) (f : Point n → ι → ℝ) (z : Point n) :=
  (evalM z A).mulVec (f z)

def scaled (p : Poly n) (f : Point n → ι → ℝ) (z : Point n) :=
  eval z p • f z

theorem ev_diff (p : Poly n) (z : Point n) : DifferentiableAt ℝ (ev p) z :=
  (ev_smooth p).differentiable one_ne_zero z

theorem times_diff (A : Mat n ι) (hf : Diff f x) : Diff (times A f) x := by
  intro k
  exact DifferentiableAt.fun_sum fun i _ => (ev_diff (A k i) x).mul (hf i)

theorem dv_times (A : Mat n ι) (hf : Diff f x) (j : Fin n) :
    dv j (times A f) x = times (pd j A) f x + times A (dv j f) x := by
  funext k
  change dir j (fun y => ∑ i, ev (A k i) y * f y i) x =
    (∑ i, eval x (pderiv j (A k i)) * f x i) + ∑ i, ev (A k i) x * dir j (fun y => f y i) x
  rw [dir_sum j (fun i y => ev (A k i) y * f y i) (fun i => (ev_diff (A k i) x).mul (hf i)), ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [dir_mul j (ev_diff _ _) (hf i), dir_ev]

omit [Fintype ι] [DecidableEq ι] in
theorem dv_scaled (p : Poly n) (hf : Diff f x) (j : Fin n) :
    dv j (scaled p f) x = scaled (pderiv j p) f x + scaled p (dv j f) x := by
  funext k
  change dir j (fun y => ev p y * f y k) x = _
  rw [dir_mul j (ev_diff _ _) (hf k), dir_ev]
  rfl

namespace Data.Solution

variable {D : Data n ι} (h : D.Solution U f) (hU : IsOpen U) (hx : x ∈ U)

include h hU hx

theorem twice (j : Fin n) : Diff (dv j f) x := by
  intro i
  have he : (fun t => dv j f t i) =ᶠ[𝓝 x]
      (fun t => (ev D.den t)⁻¹ * times (D.num j) f t i) := by
    filter_upwards [hU.mem_nhds hx] with t ht
    have hn : ev D.den t ≠ 0 := h.valid ht
    have hh : ev D.den t * dv j f t i = times (D.num j) f t i := congrFun (h.ode _ ht j) i
    rw [← hh, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  exact (((ev_diff _ _).inv (h.valid hx)).mul (times_diff _ (h.diff _ hx) i)).congr_of_eventuallyEq he

theorem mixed (a b : Fin n) : dv a (dv b f) x = dv b (dv a f) x := by
  funext i
  apply dir_comm
  · exact Filter.Eventually.mono (hU.mem_nhds hx) (fun t ht => h.diff t ht i)
  · exact fun j => h.twice hU hx j i

end Data.Solution

end SharpPeriods.Flat
