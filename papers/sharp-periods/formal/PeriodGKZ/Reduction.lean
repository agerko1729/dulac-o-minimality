module

public import PeriodGKZ.Iteration

@[expose] public section

/-!
# An integral flat presentation satisfying the GKZ identities
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.GKZ

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Flat Flat.Volume Volumes Set

variable {m d l : ℕ}

def start (D : Sys m d l) (hD : Height.Source D) : Frame m d l where
  system := D
  active := Finset.univ
  back := D.den • 1
  valid _ h := by rwa [← hD.den_eq]
  coeff := by simp [Flat.supported]
  solution := by rw [cut_univ]; exact hD.solution
  recovery x _ := by simp [times,Flat.scaled,cut_univ,evalM_scale,Matrix.smul_mulVec]

def base (m d l : ℕ) := 16+rank m d l+Height.deg m d (l+2)+Height.rawSize m d l

def degree (m d l : ℕ) := 3^rank m d l * Height.deg m d (l+2)

def height (m d l : ℕ) := (base m d l)^(6^rank m d l)

theorem degree_le : degree m d l ≤ Height.degree m d l :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

theorem height_le : height m d l ≤ Height.height m d l :=
  Nat.pow_le_pow_right (show 0 < base m d l by unfold base; omega)
    (Nat.pow_le_pow_left (by omega) _)

theorem start_small {D : Sys m d l} (hd : Height.Source D) :
    (start D hd).small (Height.deg m d (l+2)) :=
  (Stage.start_bound D hd.degree).2

theorem start_scale {D : Sys m d l} (hd : Height.Source D) : Scale (start D hd) (base m d l) := by
  have hl : 16 ≤ base m d l := by unfold base; omega
  have hc : rank m d l ≤ base m d l := by unfold base; omega
  have hm : Height.deg m d (l+2) ≤ base m d l := by unfold base; omega
  have he := (start D hd).small_mono (start_small hd) hm
  have hb := hd.height.mono (show Height.rawSize m d l ≤ base m d l by unfold base; omega)
  have ha : Fintype.card (J m d l) ≤ base m d l := by simpa only [J,Fintype.card_fin] using hc
  exact ⟨hl,hc,arity_le.trans hm,he,hb,(Height.Scale.start hl ha he.1 hb).back⟩

theorem reduction (hd : 0 < d) :
    ∃ F : Frame m d l, Laws F.system F.active ∧ F.small (degree m d l) ∧ Scale F (height m d l) := by
  obtain ⟨D,hD⟩ := Height.source (m := m) (l := l) hd
  exact (start_scale hD).reduce (rank m d l) (start_small hD)
    (by unfold Height.deg; omega) (by simp [start,J])

end SharpPeriods.GKZ
