module

public import PeriodFlat.Mask
public import PeriodFlat.Curvature

@[expose] public section

/-!
# Keeping track of the original system

At every stage a polynomial matrix divided by the current
denominator recovers the original solution from the active
coordinates. This assertion is uniform in the open domain
and in the particular differentiable solution.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Flat

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Set

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]


variable {D₀ : Data n ι}

structure Stage (D₀ : Data n ι) where
  system : Data n ι
  back : Mat n ι
  active : Finset ι
  valid : system.regular ⊆ D₀.regular
  coeff : ∀ j, supported active (system.num j)
  dead : ∀ j i, i ∉ active → ∀ k, system.num j i k = 0
  cols : supported active back
  rows : ∀ i ∈ active, ∀ k, back i k = if i = k then system.den else 0
  transport : ∀ {U v}, IsOpen U → U ⊆ system.regular → D₀.Solution U v →
    system.Solution U (cut active v) ∧ ∀ x ∈ U, times back (cut active v) x = scaled system.den v x

namespace Stage

variable (E : Stage D₀)

def bounded (K : ℕ) := D₀.size K ∧ E.system.size K ∧ Small E.back K

def final : Prop := E.system.ZeroCurvature ∧ ∀ j, E.system.gap D₀ E.back j = 0

def constraint (M : Mat n ι) : Prop :=
  (∃ i j, M = E.system.curl i j) ∨ ∃ i, M = E.system.gap D₀ E.back i

theorem next (h : ¬ E.final) : ∃ M, E.constraint M ∧ ∃ i j, M i j ≠ 0 := by
  by_contra! hh
  apply h
  have hv {M} (hM : E.constraint M) : M = 0 := Matrix.ext fun i j => hh M hM i j
  exact ⟨fun i j => hv (.inl ⟨i, j, rfl⟩), fun i => hv (.inr ⟨i, rfl⟩)⟩

theorem constraint_support {M} (hM : E.constraint M) : supported E.active M := by
  rcases hM with ⟨i, j, rfl⟩ | ⟨i, rfl⟩
  · exact supported.curl E.coeff i j
  · exact supported.gap E.coeff E.cols D₀ i

theorem constraint_degree {a : ℕ} (h : E.bounded a) {M} (hM : E.constraint M) : Small M (3*a) := by
  rcases hM with ⟨i, j, rfl⟩ | ⟨i, rfl⟩
  · exact (Data.curl_degree h.2.1 i j).mono (by omega)
  · exact Data.gap_degree h.2.1 h.1 h.2.2 i

theorem constraint_kills {U : Set (Point n)} {v : Point n → ι → ℝ}
    (hU : IsOpen U) (hu : U ⊆ E.system.regular) (hv : D₀.Solution U v)
    {M} (hM : E.constraint M) {x : Point n} (hx : x ∈ U) : times M (cut E.active v) x = 0 := by
  obtain ⟨hs, he⟩ := E.transport hU hu hv
  rcases hM with ⟨i, j, rfl⟩ | ⟨i, rfl⟩
  · exact hs.curvature hU hx i j
  · exact hs.recovery hU hx hv he i

def start (D : Data n ι) : Stage D where
  system := D
  back := D.den • 1
  active := Finset.univ
  valid := Set.Subset.rfl
  coeff := by simp [supported]
  dead := by simp
  cols := by simp [supported]
  rows := by simp [Matrix.one_apply, mul_ite]
  transport := by
    intro U v _ _ hv
    rw [cut_univ]
    refine ⟨hv, fun x _ => ?_⟩
    simp [times, scaled, evalM_scale, Matrix.smul_mulVec]

theorem start_bound (D : Data n ι) {k : ℕ} (h : D.size k) : (start D).bounded k := by
  refine ⟨h, h, fun i j => ?_⟩
  rw [(start D).rows i (Finset.mem_univ i) j]
  split
  · exact h.1
  · simp

end Stage

end SharpPeriods.Flat
