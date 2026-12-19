module

public import PeriodGKZ.Degree
public import PeriodGKZ.Counts

@[expose] public section

/-!
# Integral coefficient bounds for the new constraints
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.GKZ

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Flat Flat.Volume Volumes

variable {m d l t a : ℕ} {F : Frame m d l}

structure Scale (F : Frame m d l) (t : ℕ) : Prop where
  large : 16 ≤ t
  count : rank m d l ≤ t
  slots : arity m d l ≤ t
  degree : F.small t
  current : Height.Arithmetic F.system t
  back : Height.Tall F.back t

namespace Scale

variable (h : Scale F t)
include h

theorem mono (ha : t ≤ a) : Scale F a :=
  ⟨h.large.trans ha,h.count.trans ha,h.slots.trans ha,F.small_mono h.degree ha,
    h.current.mono ha,h.back.mono ha⟩

theorem card : Fintype.card (J m d l) ≤ t := by simpa only [J,Fintype.card_fin] using h.count

theorem scaling (k : Axis m l) : Height.Tall (euler F.system F.active k) (6*t^3) := by
  intro i j
  have hu (v : Slot m d l) : Height.Bound (C (↑(2*mult k v) : ℝ) * X v * F.system.num v i j)
      ((2*t)*t) := by
    have hb := (Height.Bound.num (n := arity m d l) (2*mult k v)).mono
      (Nat.mul_le_mul_left 2 ((mult_le k v).trans h.count))
    simpa only [mul_one] using (hb.mul (Height.Bound.coord v)).mul (h.current.2 v i j)
  have hd : Height.Bound (if i = j then C (↑(activeWeight F.active k i) : ℝ) * F.system.den else 0)
      ((2*t)*t) := by
    split
    · exact ((Height.Bound.num _).mono ((weight_le ..).trans (Nat.mul_le_mul_left _ h.count))).mul
        h.current.1
    · exact Height.Bound.zero _
  refine ((Height.Bound.sum univ (fun v _ => hu v)).add hd).mono ?_
  simp only [card_univ,Slot,Fintype.card_fin]
  have hl := h.large
  calc
    _ ≤ t*(2*t*t) + t*(2*t*t) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ h.slots) (Nat.le_mul_of_pos_left _ (by omega))
    _ = 4*t^3 := by ring
    _ ≤ _ := by omega

theorem tall {M : Array m d l} (hM : F.relation M) : Height.Tall M (6*t^3) := by
  have hr := Height.Scale.start h.large h.card h.degree.1 h.current
  rcases hM with ⟨i,j,rfl⟩ | ⟨k,rfl⟩ | ⟨b,c,i,j,k,u,_,rfl⟩
  · exact hr.curl i j
  · exact h.scaling _
  · have he (i j : Slot m d l) := hr.cov i (h.current.2 j) (h.degree.1.2 j)
    exact ((he _ _).sub (he _ _)).mono (by omega)

end Scale

end SharpPeriods.GKZ
