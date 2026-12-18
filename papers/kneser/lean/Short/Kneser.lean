import Short.KneserReal
import Short.KneserFixed
import Short.KneserTransition

/-!
# Kneser's real superlogarithm and tetration

Results stated for the complex tiling characterization of Kneser's
normalized Abel coordinate. The characterization is unique. Existence
of the conformal map giving this tiling is an explicit input to the
named functions below. See Kneser's 1949 construction and
Trappmann–Kouznetsov, arXiv:1006.3981, Sections 3–4.
-/

noncomputable section

namespace Short.Kneser

open Set Function Filter
open scoped Topology

theorem IsCoordinate.unique {A B : ℝ → ℝ} (hA : IsCoordinate A) (hB : IsCoordinate B) :
    A = B := by
  obtain ⟨a, F, ha, hF, hFA⟩ := hA.complex
  obtain ⟨b, G, hb, hG, hGB⟩ := hB.complex
  have he := hb.unique ha
  subst b
  have hh := tiling_unique ha hF hG
    (show F 1 = 0 by simpa [hA.normalized] using hFA 1)
    (show G 1 = 0 by simpa [hB.normalized] using hGB 1)
  funext x
  apply real_induction (P := fun y => A y = B y) (a := a) _ _ x
  · intro y hy
    exact Complex.ofReal_injective ((hFA y).symm.trans ((hh (ha.mem_real hy)).trans (hGB y)))
  · intro y
    simp [hA.abel, hB.abel]

/-- The geometric existence input. No premise concerning o-minimality. -/
def HasCoordinate : Prop := ∃ A, IsCoordinate A

theorem existsUnique_of_exists (h : HasCoordinate) : ∃! A, IsCoordinate A := by
  obtain ⟨A,hA⟩ := h
  exact ⟨A, hA, fun _ hB => hB.unique hA⟩

/-- The real Abel map selected by the complex characterization. -/
def logω (h : HasCoordinate) : ℝ → ℝ := Classical.choose h

/-- Kneser's tetration, extended by zero on the complement of its
natural real domain. -/
def expω (h : HasCoordinate) : ℝ → ℝ := tetration (logω h)

theorem isCoordinate_logω (h : HasCoordinate) : IsCoordinate (logω h) :=
  Classical.choose_spec h

theorem expω_eq (h : HasCoordinate) {A : ℝ → ℝ} (hA : IsCoordinate A) :
    expω h = tetration A :=
  congrArg tetration ((isCoordinate_logω h).unique hA)

end Short.Kneser
