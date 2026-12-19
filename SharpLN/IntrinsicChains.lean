module

public import SharpLN.CellPointMask
public import SharpLN.RealContinuation

/-!
# Chain representatives analytic only within a cell

Point coordinates can be frozen without changing any
value on the cell or any weighted derivative. Thus the
ambient analyticity convention in `Chain` costs nothing.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.LN

open Set Filter Function
open SharpLN.Polynomial (norm₁)
open scoped Topology

noncomputable section

variable {n N c k : ℕ} {C : Cell n}

theorem Cell.analytic_freeze (hb : C.budget c) {g : Space n → ℂ} (ha : AnalyticOn ℂ g C.domain) :
    AnalyticOnNhd ℂ (g ∘ C.freeze) C.domain := by
  intro z hz
  have h : AnalyticWithinAt ℂ (g ∘ C.freeze) (C.freeze ⁻¹' C.domain) z :=
    (ha _ hz).comp_of_eq (C.freeze.analyticAt z).analyticWithinAt (fun _ hx => hx) (Cell.freeze_eq hz)
  exact analyticWithinAt_univ.mp (h.mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Cell.freeze_near hb hz)))

variable (a : Space n → Space N) (q : Fin N → Fin n → MvPolynomial (Fin N) ℂ) (r : ℝ)
  (hr : 0 ≤ r) (hb : C.budget c)
  (hm : ∀ z ∈ C.domain, ∀ i, ‖a z i‖ ≤ r)
  (ha : ∀ i, AnalyticOn ℂ (fun z => a z i) C.domain)
  (he : ∀ z ∈ C.domain, ∀ i j, C.frame z j * deriv (fun t => a (update z j t) i) (z j) =
      MvPolynomial.eval (a z) (q i j))

include hr hb hm ha he in
def Chain.ofWithin : Chain C N where
  value z := a (C.freeze z)
  rule := q
  supBound := r
  sup_nonneg := hr
  bounded z hz i := by rw [Cell.freeze_eq hz]; exact hm z hz i
  analytic z hz i := Cell.analytic_freeze hb (ha i) z hz
  eqn z hz i j := by
    rw [Cell.freeze_eq hz,← he z hz i j]
    rcases C.mask_or_frame z j with h|h
    · simp only [Cell.freeze_update hz h]
    · rw [h,zero_mul,zero_mul]

theorem Chain.ofWithin_values : EqOn (Chain.ofWithin a q r hr hb hm ha he).value a C.domain :=
  fun _ hz => congrArg a (Cell.freeze_eq hz)

theorem Chain.ofWithin_weight :
    (Chain.ofWithin a q r hr hb hm ha he).weight =
      (n : ℝ) + (N : ℝ) + (∑ i, ∑ j, ((q i j).totalDegree + norm₁ (q i j))) + r := rfl

include hr hb hm ha he in
theorem FunctionBudget.of_within (hn : n ≠ 0) {f : Space n → ℂ} (p : MvPolynomial (Fin N) ℂ)
    (hval : ∀ z ∈ C.domain, f z = MvPolynomial.eval (a z) p)
    (hcost : (c : ℝ) + ((n : ℝ) + N + (∑ i, ∑ j, ((q i j).totalDegree + norm₁ (q i j))) + r) +
      p.totalDegree + norm₁ p ≤ k) : FunctionBudget C c f k := by
  rw [FunctionBudget,ite_eq_right hn]
  let G := Chain.ofWithin a q r hr hb hm ha he
  refine ⟨N,G,p,?_,hcost⟩
  intro z hz
  rw [show G.value z = a z from Chain.ofWithin_values a q r hr hb hm ha he hz,hval _ hz]

end

end SharpLN.LN
