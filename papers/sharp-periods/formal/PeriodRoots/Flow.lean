module

public import PeriodRoots.State
public import PeriodRoots.Product

@[expose] public section

/-!
# Integral solutions of the flat logarithmic root system
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Roots

open scoped BigOperators

open SharpLN.LN SharpPeriods.Exponential Finset Set SharpPeriods.Horizontal

variable {k r d q : ℕ} {U : Set (RealSpace k)}
  (L : Fin r → Fin q) (F : RealSpace k → Connection.Coeffs 1 d q)
  (Z : RealSpace k → Space r) (G : RealSpace k → Space q)

def path := fun x => parameter (Z x) (G x)
def moment := fun x => state (F x) (Z x)

theorem parameter_regular {z : Space r} {c : Space q} :
    parameter z c ∈ (forms r).base ↔
      (∀ i, z i ≠ 0) ∧ Function.Injective z ∧ ∀ i, c i ≠ 0 := by
  rw [base_iff]
  simp only [parameter,Fin.init_snoc]
  constructor
  · rintro ⟨h,e⟩
    have hn := h (Fin.last r)
    rw [Fin.snoc_last] at hn
    exact ⟨fun i => by simpa using h i.castSucc,e,fun i => prod_ne_zero_iff.mp hn i (mem_univ i)⟩
  · rintro ⟨h,e,g⟩
    refine ⟨fun i => Fin.lastCases ?_ (fun j => ?_) i,e⟩
    · rw [Fin.snoc_last]
      exact prod_ne_zero_iff.mpr fun j _ => g j
    · rw [Fin.snoc_castSucc]
      exact h j

theorem integral_horizontal (ho : IsOpen U) (hr : MapsTo (path Z G) U (forms r).base)
    (hs : ∀ x ∈ U, good (F x)) (he : ∀ x ∈ U, Represents L (F x) (Z x) (G x))
    (hF : ∀ x ∈ U, DifferentiableAt ℝ F x) (hZ : ∀ x ∈ U, DifferentiableAt ℝ Z x)
    (hG : ∀ x ∈ U, DifferentiableAt ℝ G x) :
    (system r).RealSolution U (path Z G) (moment F Z) := by
  have hh (x) (hx : x ∈ U) (t : RealSpace k) (i : Fin r) :=
    state_derivative (t := t) (hF x hx) (hZ x hx) (hG x hx)
      (Filter.mem_of_superset (ho.mem_nhds hx) he) (hs x hx)
      (parameter_regular.mp (hr hx)).2.1 (parameter_regular.mp (hr hx)).2.2 i
  apply horizontal _ _ ho hr (fun x hx => parameter_diff (hZ x hx) (hG x hx))
    (fun x hx i => (hh x hx 0 i).1)
  intro x hx t i
  unfold path scalar
  rw [parameter_init (hZ x hx) (hG x hx),
    parameter_last (hZ x hx) (hG x hx) (parameter_regular.mp (hr hx)).2.2]
  simp only [parameter,Fin.init_snoc]
  exact (hh x hx t i).2

theorem integral_cost {a b : ℕ} (I : AlgebraicChart.Input k (r+1) a b) (hb : tests r ≤ b)
    (ho : IsOpen I.source)
    (hp : AlgebraicChart.baseMap I.map = path Z G)
    (hr : MapsTo (path Z G) I.source (forms r).base)
    (hs : ∀ x ∈ I.source, good (F x)) (he : ∀ x ∈ I.source, Represents L (F x) (Z x) (G x))
    (hF : ∀ x ∈ I.source, DifferentiableAt ℝ F x) (hZ : ∀ x ∈ I.source, DifferentiableAt ℝ Z x)
    (hG : ∀ x ∈ I.source, DifferentiableAt ℝ G x) (v h : ℕ) :
    ∃ f e, ∀ Q : Pairing k r v h, Q.regular I.source →
      Boxes.Psi _ (Boxes.valueGraph I.source (Q.value (moment F Z))) f e := by
  obtain ⟨f,e,hg⟩ := global_cost I hb (by rwa [hp]) v h
  rw [hp] at hg
  exact ⟨f,e,fun Q hQ => hg Q _ hQ (integral_horizontal L F Z G ho hr hs he hF hZ hG)⟩

end SharpPeriods.Roots
