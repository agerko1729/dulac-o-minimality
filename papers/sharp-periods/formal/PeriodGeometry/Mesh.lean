module

public import PeriodGeometry.LocalDisc

@[expose] public section

/-!
# Counting the polydiscs chosen by a real grid

For points of complex norm at most M, quantize each real
and imaginary coordinate at mesh 1/(2H). Points in one
cube have complex sup distance less than 1/H.
-/

noncomputable section

set_option autoImplicit false

open Set Metric SharpLN.LN

namespace SharpPeriods.AlgebraicChart.Mesh

variable {m M H : ℕ}

def count (m M H : ℕ) : ℕ := (4*M*H+1)^(m+m)

def bin (M H : ℕ) (x : ℝ) : Fin (4*M*H+1) :=
  ⟨min ⌊(x+M)*(2*H)⌋₊ (4*M*H),Nat.lt_succ_of_le (min_le_right ..)⟩

theorem bin_eq {x : ℝ} (hx : |x| ≤ M) : (bin M H x).val = ⌊(x+M)*(2*H)⌋₊ := by
  apply min_eq_left
  rw [← Nat.floor_natCast (R := ℝ) (4*M*H)]
  apply Nat.floor_mono
  have h := mul_le_mul_of_nonneg_right (add_le_add_right (abs_le.mp hx).2 (M : ℝ))
    (show 0 ≤ 2*(H : ℝ) by positivity)
  push_cast
  linarith

theorem bin_close (hH : 0 < H) {x y : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M)
    (he : bin M H x = bin M H y) : |x-y| < 1/(2*(H : ℝ)) := by
  have hh := congrArg Fin.val he
  rw [bin_eq hx,bin_eq hy] at hh
  have h (z : ℝ) (hz : |z| ≤ M) : 0 ≤ (z+M)*(2*H) := by
    have := (abs_le.mp hz).1
    exact mul_nonneg (by linarith) (by positivity)
  have hx₁ := Nat.floor_le (h x hx)
  have hy₁ := Nat.floor_le (h y hy)
  have hx₂ := Nat.lt_floor_add_one ((x+M)*(2*H))
  have hy₂ := Nat.lt_floor_add_one ((y+M)*(2*H))
  rw [hh] at hx₁ hx₂
  have hp : 0 < 2*(H : ℝ) := by positivity
  rw [lt_div_iff₀ hp,← abs_of_pos hp,← abs_mul,abs_lt]
  constructor <;> linarith

abbrev Label (m M H : ℕ) := Fin (m+m) → Fin (4*M*H+1)

def label (M H : ℕ) (x : Space m) : Label m M H :=
  Fin.append (fun i => bin M H (x i).re) (fun i => bin M H (x i).im)

theorem close (hH : 0 < H) {x y : Space m} (hx : ∀ i, ‖x i‖ ≤ M) (hy : ∀ i, ‖y i‖ ≤ M)
    (he : label M H x = label M H y) : x ∈ ball y (1/(H : ℝ)) := by
  rw [mem_ball,dist_pi_lt_iff (by positivity)]
  intro i
  have h₁ := congrFun he (i.castAdd m)
  have h₂ := congrFun he (i.natAdd m)
  simp only [label,Fin.append_left] at h₁
  simp only [label,Fin.append_right] at h₂
  have hr := bin_close hH ((Complex.abs_re_le_norm _).trans (hx i)) ((Complex.abs_re_le_norm _).trans (hy i)) h₁
  have hi := bin_close hH ((Complex.abs_im_le_norm _).trans (hx i)) ((Complex.abs_im_le_norm _).trans (hy i)) h₂
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ((add_lt_add hr hi).trans_eq ?_)
  field_simp
  ring

theorem choose_cover {ι : Type*} (P : ι → Prop) (W : ι → Set (Space m)) (X : Set (Space m))
    (hm : ∀ x ∈ X, ∀ i, ‖x i‖ ≤ M) (hh : 0 < H)
    (hs : ∀ x ∈ X, ∃ i, P i ∧ ball x (1/(H : ℝ)) ∩ X ⊆ W i) :
    ∃ s : Finset ι, s.card ≤ count m M H ∧ (∀ i ∈ s, P i) ∧ X ⊆ ⋃ i ∈ s, W i := by
  classical
  let J := {i : Label m M H // ∃ x ∈ X, label M H x = i}
  choose x hx hl using fun i : J => i.property
  choose f hf hw using fun i : J => hs (x i) (hx i)
  refine ⟨Finset.univ.image f,?_,?_,?_⟩
  · refine Finset.card_image_le.trans ?_
    change Fintype.card J ≤ _
    have hc := Fintype.card_le_of_injective (fun i : J => i.val) Subtype.val_injective
    simpa only [Label,count,Fintype.card_fun,Fintype.card_fin] using hc
  · intro i hi
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hi
    exact hf u
  · intro y hy
    let i : J := ⟨label M H y,y,hy,rfl⟩
    have he : label M H y = label M H (x i) := (hl i).symm
    exact mem_iUnion₂.mpr ⟨f i,Finset.mem_image_of_mem _ (Finset.mem_univ _),
      hw i ⟨close hh (hm _ hy) (hm _ (hx i)) he,hy⟩⟩

end SharpPeriods.AlgebraicChart.Mesh