module

public import PeriodLogic.Coefficients

@[expose] public section

/-!
# Quantification over simultaneous polynomial families of bounded degree
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Logic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Height SharpPeriods.Boxes Finset SharpPeriods.Connection

variable {ι : Type*} [Fintype ι] {n b s d : ℕ} {m : ι → ℕ}

def labels (s : ℕ) := 8*(s+1)^4

abbrev Slots (m : ι → ℕ) (s : ℕ) := Σ i, Power (m i) s

abbrev Polys (m : ι → ℕ) := (i : ι) → CPoly (m i)

theorem Room.arrays (h : Room b s) (hi : Fintype.card ι ≤ labels s) (hm : ∀ i, m i ≤ s) :
    Fintype.card (Slots m s) ≤ b := by
  apply le_trans _ ((Nat.le_succ _).trans h.slots)
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : ι, (s+1)^s := Finset.sum_le_sum fun i _ =>
      (powers_le _ _).trans (Nat.pow_le_pow_right (by omega) (hm i))
    _ = Fintype.card ι * (s+1)^s := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hi

theorem Room.labels_le (h : Room b s) : labels s ≤ b :=
  (Nat.le_mul_of_pos_right _ (show 0 < (s+1)^s by positivity)).trans
    ((Nat.le_succ _).trans h.slots)

def polynomials (v : Slots m s → ℂ) : Polys m := fun i => polynomial (fun e => v ⟨i,e⟩)

def degree (p : Polys m) (s : ℕ) : Prop := ∀ i, (p i).totalDegree ≤ s

theorem Says.polys (hr : Room b s) (hi : Fintype.card ι ≤ labels s) (hm : ∀ i, m i ≤ s)
    {P : RealSpace n → Polys m → Prop}
    (h : ∀ {k} (r : Fin n → Fin k) (p : RealSpace k → Polys m),
      (∀ i, PolyTerm b s 0 (fun x => p x i)) → Says b d (fun x => P (x ∘ r) (p x))) :
    Says b (d+1) (fun x => ∃ p, degree p s ∧ P x p) := by
  have hc : Says b (d+1) (fun x => ∃ v : Slots m s → ℂ, P x (polynomials v)) := by
    apply Says.complexes (hr.arrays hi hm)
    intro k r y hy
    apply h r (fun x => polynomials (y x))
    exact fun i => PolyTerm.make fun e => (hy ⟨i,e⟩).term hr.two
  refine hc.iff fun x => ?_
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨_,fun i => degree_polynomial _,hv⟩
  · rintro ⟨p,hp,hv⟩
    let v : Slots m s → ℂ := fun ie => (p ie.1).coeff ie.2
    have he : polynomials v = p := funext fun i => reconstruct (hp i)
    exact ⟨v,he.symm ▸ hv⟩

end SharpPeriods.Logic
