import Short.RegionStatement

/-! Unconditional statements on the real numbers. The choice defining
T is validated by an existence and uniqueness theorem. -/
noncomputable section
open Set
namespace Short.Kneser

def MapExists : Prop := ∃ L F, RegionData L F

def MapUnique : Prop :=
  ∀ (L M : ℂ) (F G : ℂ → ℂ), RegionData L F → RegionData M G →
    L = M ∧ Set.EqOn F G {z : ℂ | L.re ≤ z.re ∧ ‖z‖ ≤ ‖L‖ ∧ z ≠ L ∧ z ≠ star L}

/-- The real base-e tetration specified by the fundamental region.
The zero branch is used exactly when t ≤ -2. -/
def T (t : ℝ) : ℝ := by
  classical
  exact if h : ∃ x, graph t x then Classical.choose h else 0

def Preservation : Prop := Full.OMinimal T
def GraphPreservation : Prop := GraphOMinimal graph

/-- Joint assertion of nonemptiness, identification and preservation. -/
def Realization : Prop :=
  (∃! A, Spec A) ∧
  (∃ (L : ℂ) (F : ℂ → ℂ) (A : ℝ → ℝ),
    RegionData L F ∧ (∀ x ∈ Icc L.re (Real.exp L.re), F x = A x) ∧
    InitialData A ∧ Spec A ∧ (∀ x, T (A x) = x)) ∧
  (∀ t, (∃! x, graph t x) ↔ -2 < t) ∧
  (∀ t x, graph t x ↔ -2 < t ∧ T t = x) ∧
  T 0 = 1 ∧ (∀ t, -2 < t → T (t+1) = Real.exp (T t)) ∧
  (∀ t, -2 < t → AnalyticAt ℝ T t ∧ 0 < deriv T t) ∧
  (∀ t, t ≤ -2 → T t = 0) ∧
  (∀ n : ℕ, ∀ t : ℝ, 5 * (n : ℝ) + 1 ≤ t → Real.exp^[n] t < T t) ∧
  GraphOMinimal graph ∧ TetrationOMinimal T ∧ Full.OMinimal T

end Short.Kneser
