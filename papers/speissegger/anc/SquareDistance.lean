module
public import SquareStatement

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Square
open Question CycleQuestion
set_option autoImplicit false

private def g (t x : ℝ) := t + (1-2*t)*x
private def pull (w : Plane) (t : ℝ) : Plane := (g t w.1, g t w.2)

private theorem g_bounds {t x : ℝ} (ht : t ∈ Icc 0 (1/2)) (hx : x ∈ Icc 0 1) :
    g t x ∈ Icc t (1-t) ∧ dist x (g t x) ≤ t := by
  rcases ht with ⟨ht,ht'⟩
  rcases hx with ⟨hx,hx'⟩
  rw [Real.dist_eq,abs_le]
  unfold g
  constructor <;> constructor <;> nlinarith

private theorem bound_H {t : ℝ} (ht : 0 ≤ t) {z : Plane}
    (hx : z.1 ∈ Icc t (1-t)) (hy : z.2 ∈ Icc t (1-t)) :
    t*t*(t*t) ≤ H z := by
  have hb {x : ℝ} (h : x ∈ Icc t (1-t)) : t*t ≤ f x :=
    mul_le_mul h.1 (by linarith [h.2]) ht (ht.trans h.1)
  exact mul_le_mul (hb hx) (hb hy) (mul_self_nonneg t) ((mul_self_nonneg t).trans (hb hx))

private theorem rim_zero {w : Plane} (hw : w ∈ rim) : H w = 0 := by
  rcases hw with ⟨⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩,hn⟩
  rcases hx.eq_or_lt with he | hx
  · simp [H,f,← he]
  rcases hy.eq_or_lt with he | hy
  · simp [H,f,← he]
  rcases hx'.eq_or_lt with he | hx'
  · simp [H,f,he]
  rcases hy'.eq_or_lt with he | hy'
  · simp [H,f,he]
  exact (hn ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩).elim

theorem approaches : Approaches := by
  intro ε he
  let r := min (ε/2) (1/4)
  have hp : 0 < r := lt_min (by positivity) (by norm_num)
  have hr : r ≤ 1/2 := (min_le_right _ _).trans (by norm_num)
  have he' : r < ε := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨r*r*(r*r),by positivity,fun h hh => ⟨?_,?_⟩⟩
  · rintro ⟨x,y⟩ ⟨⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩,hlt⟩
    dsimp at hx hx' hy hy'
    rcases le_or_gt r x with h₁ | h₁
    swap
    · refine ⟨(0,y),by simp [rim,box,hy.le,hy'.le],?_⟩
      simpa [Prod.dist_eq,Real.dist_eq,abs_of_pos hx,hx.le] using h₁.trans he'
    rcases le_or_gt r y with h₂ | h₂
    swap
    · refine ⟨(x,0),by simp [rim,box,hx.le,hx'.le],?_⟩
      simpa [Prod.dist_eq,Real.dist_eq,abs_of_pos hy,hy.le] using h₂.trans he'
    rcases le_or_gt x (1-r) with h₃ | h₃
    swap
    · refine ⟨(1,y),by simp [rim,box,hy.le,hy'.le],?_⟩
      simp [Prod.dist_eq,Real.dist_eq,abs_lt]
      constructor <;> linarith
    rcases le_or_gt y (1-r) with h₄ | h₄
    swap
    · refine ⟨(x,1),by simp [rim,box,hx.le,hx'.le],?_⟩
      simp [Prod.dist_eq,Real.dist_eq,abs_lt]
      constructor <;> linarith
    exact (hh.2.not_ge (hlt ▸ bound_H (z := (x,y)) hp.le ⟨h₁,h₃⟩ ⟨h₂,h₄⟩)).elim
  intro w hw
  have hc : Continuous (H ∘ pull w) := by unfold H f pull g; fun_prop
  have hstart : H (pull w 0) = 0 := by simpa [pull,g] using rim_zero hw
  have hstop : h ≤ H (pull w r) := hh.2.le.trans (bound_H hp.le
    (g_bounds ⟨hp.le,hr⟩ hw.1.1).1 (g_bounds ⟨hp.le,hr⟩ hw.1.2).1)
  obtain ⟨s,hs,hval⟩ := intermediate_value_Icc hp.le hc.continuousOn
    (show h ∈ Icc (H (pull w 0)) (H (pull w r)) from ⟨hstart.trans_le hh.1.le,hstop⟩)
  change H (pull w s) = h at hval
  have hs' : 0 < s := by
    rcases hs.1.eq_or_lt with rfl | hsp
    · linarith [hh.1]
    exact hsp
  have hbound (x : ℝ) (hx : x ∈ Icc 0 1) : g s x ∈ Ioo (0:ℝ) 1 ∧ dist x (g s x) ≤ s := by
    obtain ⟨⟨ha,hb⟩,hd⟩ := g_bounds ⟨hs.1,hs.2.trans hr⟩ hx
    exact ⟨⟨hs'.trans_le ha,by linarith⟩,hd⟩
  have h₁ := hbound _ hw.1.1
  have h₂ := hbound _ hw.1.2
  refine ⟨pull w s,⟨⟨h₁.1,h₂.1⟩,hval⟩,?_⟩
  rw [Prod.dist_eq]
  exact (max_le h₁.2 h₂.2).trans_lt (hs.2.trans_lt he')

end Speissegger.Square
