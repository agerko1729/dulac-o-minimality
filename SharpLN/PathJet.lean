module

public import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Computability.Primrec.Basic

@[expose] public section

/-!
# Finite trajectory jets (Theorem 3.1)

The field is fixed during iteration. The order bound is an explicit
premise of the finite jet criterion. Its proof for polynomial trajectories
(Binyamini's multiplicity estimate) is outside this file.
-/

namespace SharpLN.PathJet

open Set Filter Topology

set_option autoImplicit false

/-- Number of derivatives allowed by the estimate used in the manuscript. -/
def budget (N D : ℕ) : ℕ := 2^(N+1) * (2*D + N + (N-1)*D)^N

theorem budget_primrec : Primrec₂ budget := by
  have hp : Primrec₂ (fun x y : ℕ => x^y) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact (Primrec.nat_mul.comp (hp.comp (.const _) (Primrec.succ.comp .fst))
    (hp.comp (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const _) .snd) .fst)
      (Primrec.nat_mul.comp (Primrec.nat_sub.comp .fst (.const _)) .snd)) .fst)).to₂

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Repeated differentiation of `R` along one fixed field `X`. -/
def jet (X : E → E) (R : E → F) : ℕ → E → F
  | 0 => R
  | n+1 => fun p => fderiv ℝ (jet X R n) p (X p)

/-- The derivative in time agrees with the test in the ambient variables. -/
theorem iteratedDeriv_eq_jet (X : E → E) (R : E → F) (w : ℝ → E)
    (U : Set ℝ) (hU : IsOpen U) (hw : ∀ t ∈ U, HasDerivAt w (X (w t)) t)
    (n : ℕ) (hR : ∀ i < n, ∀ t ∈ U, DifferentiableAt ℝ (jet X R i) (w t)) :
    ∀ t ∈ U, iteratedDeriv n (R ∘ w) t = jet X R n (w t) := by
  induction n with
  | zero => simp [jet]
  | succ n ih =>
    have ih' := ih (fun i hi => hR i (by omega))
    intro t ht
    have he : iteratedDeriv n (R ∘ w) =ᶠ[𝓝 t] (jet X R n ∘ w) :=
      Filter.eventually_of_mem (hU.mem_nhds ht) (fun s hs => ih' s hs)
    have hd := (hR n (by omega) t ht).hasFDerivAt.comp_hasDerivAt t (hw t ht)
    rw [iteratedDeriv_succ]
    exact (hd.congr_of_eventuallyEq he).deriv

/-- Analytic continuation from a finite jet with a supplied order bound. -/
theorem zero_of_order_bound [CompleteSpace F] (f : ℝ → F) (U : Set ℝ)
    (hc : IsPreconnected U) (t₀ : ℝ) (ht₀ : t₀ ∈ U) (ha : AnalyticOnNhd ℝ f U)
    (μ : ℕ) (horder : analyticOrderAt f t₀ ≠ ⊤ → analyticOrderAt f t₀ ≤ μ)
    (hz : ∀ i ≤ μ, iteratedDeriv i f t₀ = 0) : ∀ t ∈ U, f t = 0 := by
  have hv : (↑(μ+1 : ℕ) : ℕ∞) ≤ analyticOrderAt f t₀ :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha t₀ ht₀)).mpr
      (fun i hi => hz i (by omega))
  have htop : analyticOrderAt f t₀ = ⊤ := by
    by_contra hn
    have hlt : (μ : ℕ∞) < ↑(μ+1 : ℕ) := by exact_mod_cast Nat.lt_succ_self μ
    exact hlt.not_ge (hv.trans (horder hn))
  have h := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc ht₀
    (analyticOrderAt_eq_top.mp htop)
  exact fun t ht => h ht

/-- Given an order bound when finite, vanishing through that order forces
vanishing along the whole connected open time domain. -/
theorem zero_of_finite_jet [CompleteSpace F] (X : E → E) (R : E → F) (w : ℝ → E)
    (U : Set ℝ) (ho : IsOpen U) (hc : IsPreconnected U) (t₀ : ℝ) (ht₀ : t₀ ∈ U)
    (hw : ∀ t ∈ U, HasDerivAt w (X (w t)) t) (ha : AnalyticOnNhd ℝ (R ∘ w) U)
    (μ : ℕ) (hR : ∀ i < μ, ∀ t ∈ U, DifferentiableAt ℝ (jet X R i) (w t))
    (horder : analyticOrderAt (R ∘ w) t₀ ≠ ⊤ → analyticOrderAt (R ∘ w) t₀ ≤ μ)
    (hz : ∀ i ≤ μ, jet X R i (w t₀) = 0) : ∀ t ∈ U, R (w t) = 0 := by
  refine zero_of_order_bound (R ∘ w) U hc t₀ ht₀ ha μ horder ?_
  intro i hi
  have he := iteratedDeriv_eq_jet X R w U ho hw i (fun j hj => hR j (by omega)) t₀ ht₀
  exact he.trans (hz i hi)

end

end SharpLN.PathJet
