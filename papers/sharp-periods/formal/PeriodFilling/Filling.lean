module

public import PeriodFilling.Slots

@[expose] public section

/-!
# Polynomial filling bounds in each fixed dimension
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Filling

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport Cycles.Transport.Flags
open Triangulating (lin_comp)
open Elementary
open Volumes hiding Fits
open scoped Classical

open Triangulating (Frame)

variable {X : Type} [TopologicalSpace X] {m n M D t : ℕ} {F : Frame X m}

def price (M D : ℕ) := height ⟨M+1,D⟩ (200*(M+2))

theorem price_eq (M D : ℕ) :
    price M D = (2^20+(M+1)+D)^(Counts.upper 8 (M+1)^(200*(M+2))) := rfl

theorem price_primrec : Primrec₂ price := by
  have hf : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have h : Primrec₂ (fun x _ : ℕ => x+1) := Primrec.succ.comp₂ .left
  have hj : Primrec₂ (fun x _ : ℕ => 200*(x+2)) := Primrec.nat_mul.comp₂ (.const _) (Primrec.succ.comp₂ h)
  have hr := (Size.primitive 8).comp₂ h
  exact hf.comp₂ (Primrec.nat_add.comp₂ (Primrec.nat_add.comp₂ (.const _) h) .right) (hf.comp₂ hr hj)

theorem price_mono {M' D' : ℕ} (hM : M ≤ M') (hD : D ≤ D') : price M D ≤ price M' D' := by
  rw [price_eq,price_eq]
  have hh := Counts.lower 8 (M'+1)
  have h := Counts.upper_mono 8 (Nat.succ_le_succ hM)
  have aux (x y i j : ℕ) (h : x ≤ y) (hp : 0 < y) (he : i ≤ j) : x^i ≤ y^j :=
    (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right hp he)
  exact aux _ _ _ _ (by omega) (by omega) (aux _ _ _ _ h (by omega) (by omega))

theorem price_room (M D : ℕ) : 200*(M+2) ≤ room ⟨M+1,D⟩ :=
  (Nat.mul_le_mul_right _ (by decide : 200 ≤ 1000)).trans (thousands ⟨M+1,D⟩)

theorem price_single (hm : Counts.upper 12 (M+1) ≤ t) (hd : D ≤ t) : price M D ≤ levelZero t :=
  single (price_room M D) hm hd

theorem price_bound (hm : M+1 ≤ t) (hd : D ≤ t) : price M D ≤ Counts.upper 10 t :=
  majorant (price_room M D) hm hd

/-- Bounded support and semialgebraic graph estimates for one
list of fillings that works for all ordinary boundaries. -/
theorem bounded_fillers (hm : m ≤ M) (hn : n ≤ M) (h : Signs (range F.map) D)
    (S : Finset (Simp X n)) (hs : S.card ≤ D) (ht : TestsFor F D S) :
    ∃ T : Finset (Simp X (n+1)), T.card ≤ price M D ∧ TestsFor F (price M D) T ∧ Fillers S T := by
  let N : Budget := ⟨M+1,D⟩
  have hD : Fits N 0 D := Fits.start le_rfl
  have hm' : m ≤ N.dimension := hm.step
  have hn' : n+1 ≤ N.dimension := Nat.succ_le_succ hn
  exact fillers_slots (Low.of_signs h hD) hm' hn' S (hD.down hs) (ht.mono hD)
    (by simpa only [N,zero_add] using slots_bound (p := 0) hm' hn')
end SharpPeriods.Filling
