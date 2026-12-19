module

public import PeriodForms.Input
public import PeriodTemplates.Encoding

@[expose] public section

/-!
# Syntax bounds for polynomial equations and chartwise forms
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Forms

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles SharpPeriods.Stokes Set Volumes Counts

variable {k n m d N q : ℕ}

theorem signs_tree {S : Set (RealSpace k)} (h : TemplateBound S N) : Signs S (upper 2 N) := by
  obtain ⟨s,hc,hd,he⟩ := h.signBudget
  have h₀ : Size.Fits N 1 ((N+2)^N) := Templates.treeDegree N
  have h₂ : 2*(N+2)^N ≤ upper 2 N := (Size.Fits.two N).mul h₀
  exact ⟨doubled s,doubled_decides he,(doubled_card s).trans ((Nat.mul_le_mul_left _ hc).trans h₂),
    doubled_degree (fun p hp => (hd p hp).trans ((Templates.treeDegree N).trans (up (by decide))))⟩

def Small (p : PolynomialTree k) (N : ℕ) := p.nodes ≤ N ∧ p.exponent ≤ N

def evaluate (p : PolynomialTree k) (x : RealSpace k) := MvPolynomial.eval x p.poly

theorem Small.rep {p : PolynomialTree k} (h : Small p N) : Rep (evaluate p) (upper 1 N) :=
  ⟨p.poly,((p.degree h.2).trans (Nat.pow_le_pow_right (by omega) h.1)).trans (Templates.treeDegree N),fun _ => rfl⟩

namespace Charts

theorem Bounded.mono {A : Charts k n m} (h : A.Bounded d) (hd : d ≤ q) : A.Bounded q :=
  ⟨fun i => (h.den i).mono hd,h.smooth,fun i v L => (h.coord i v L).mono hd⟩

end Charts

/-- Each summand has a fixed alternating tensor. This includes ordered
wedges of real coordinates and their complex linear combinations. -/
structure ListForm (k n m N : ℕ) where
  count : ℕ
  den : Fin count → PolynomialTree k
  size : Fin count → ℕ
  coeff : (i : Fin count) → Fin (size i) → PolynomialTree k
  tensor : (i : Fin count) → Fin (size i) → Form n m ℂ
  denBound : ∀ i, Small (den i) N
  coeffBound : ∀ i j, Small (coeff i j) N

namespace ListForm

variable (A : ListForm k n m N)

def charts : Charts k n m where
  count := A.count
  den i := evaluate (A.den i)
  num i x := ∑ j, evaluate (A.coeff i j) x • A.tensor i j

theorem bounded : A.charts.Bounded (upper 1 N) := by
  refine ⟨fun i => (A.denBound i).rep,fun i => ?_,fun i v L => ?_⟩
  · change ContDiff ℝ 1 (fun x => ∑ j, evaluate (A.coeff i j) x • A.tensor i j)
    apply ContDiff.sum
    intro j _
    exact (rep_smooth (A.coeffBound i j).rep).smul
      (contDiff_const : ContDiff ℝ 1 (fun _ : RealSpace k => A.tensor i j))
  · have h := Rep.sum (fun j => Tests.scale (A.coeffBound i j).rep (L (A.tensor i j v)))
    simpa only [charts,ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,
      map_sum,map_smul,smul_eq_mul,mul_comm] using h

end ListForm

end SharpPeriods.Forms
