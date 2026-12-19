module

public import SharpLN.WallRegions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Enlargement between log walls

The allowed margin depends on the old margin, the integer
linear parts and the required accuracy. It is independent of
all intercepts and edge lengths. Distances in the enlarged
box are measured coordinatewise from the counting box.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Walls

noncomputable section

variable {n : ℕ}

def Edge.openRange (e : Edge) (h : ℝ) : Set ℝ :=
  match e with
  | .ray => Set.Ioi (-h)
  | .segment T _ => Set.Ioo (-h) (T + h)

theorem Edge.near (e : Edge) {h x : ℝ} (hh : 0 < h) (hx : x ∈ e.openRange h) :
    ∃ y ∈ e.range, |x - y| ≤ h := by
  by_cases h₀ : x < 0
  · refine ⟨0, e.zero_mem, ?_⟩
    rw [sub_zero, abs_of_neg h₀]
    cases e with
    | ray => exact (neg_lt.mp hx).le
    | segment => exact (neg_lt.mp hx.1).le
  cases e with
  | ray => exact ⟨x, le_of_not_gt h₀, by simpa using hh.le⟩
  | segment T ht =>
    by_cases h₁ : x ≤ T
    · exact ⟨x, ⟨le_of_not_gt h₀, h₁⟩, by simpa using hh.le⟩
    · exact ⟨T, ⟨ht.le, le_rfl⟩, by rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge h₁))]; linarith [hx.2]⟩

theorem Edge.mem_openRange (e : Edge) {h x y : ℝ} (hx : x ∈ e.range) (hy : |y - x| < h) :
    y ∈ e.openRange h := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hy
  have hn := e.nonneg hx
  cases e with
  | ray => exact show -h < y by linarith
  | segment => exact ⟨by linarith, by linarith [hx.2]⟩

def openRectangle (e : Edges n) (h : ℝ) : Set (Base n) :=
  {x | ∀ i, x i ∈ (e i).openRange h}

def Chart.enlarged {A B : ℤ} (D : Chart n A B) (h : ℝ) : Set (Point n) :=
  openRectangle D.horizontal h ×ˢ D.vertical.openRange h

theorem Chart.near {A B : ℤ} (D : Chart n A B) {h : ℝ} (hh : 0 < h) {x : Point n}
    (hx : x ∈ D.enlarged h) :
    ∃ y ∈ box D.horizontal D.vertical, ∀ i, |vector x i - vector y i| ≤ h := by
  choose y hy he using fun j => (D.horizontal j).near hh (hx.1 j)
  obtain ⟨v, hv, hv'⟩ := D.vertical.near hh hx.2
  exact ⟨(y, v), ⟨hy, hv⟩, fun i => by cases i with
    | none => exact hv'
    | some j => exact he j⟩

private theorem sum_change {ι : Type*} [Fintype ι] (k : ι → ℤ) {B : ℤ}
    (hk : ∀ i, |k i| ≤ B) {x y : ι → ℝ} {h : ℝ} (hd : ∀ i, |x i - y i| ≤ h) :
    |(∑ i, (k i : ℝ) * x i) - (∑ i, (k i : ℝ) * y i)| ≤ Fintype.card ι * (B : ℝ) * h := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : ι, (B : ℝ) * h := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_sub, abs_mul, ← Int.cast_abs]
      exact mul_le_mul (Int.cast_le.mpr (hk i)) (hd i) (abs_nonneg _)
        (Int.cast_nonneg ((abs_nonneg _).trans (hk i)))
    _ = _ := by simp [mul_assoc]

theorem Bounded.change {f : Point n → ℝ} {B : ℤ} (hb : Bounded f B) {x y : Point n}
    {h : ℝ} (hd : ∀ i, |vector x i - vector y i| ≤ h) :
    |f x - f y| ≤ (n + 1 : ℝ) * (B : ℝ) * h := by
  obtain ⟨b, k, hk, he⟩ := hb
  rw [he, he, add_sub_add_left_eq_sub]
  simpa using sum_change k hk hd

theorem Wall.change (W : Wall n) {M : ℤ} (hk : ∀ j, |W.slope j| ≤ M) {x y : Base n}
    {h : ℝ} (hd : ∀ i, |x i - y i| ≤ h) :
    |W.eval x - W.eval y| ≤ n * (M : ℝ) * h := by
  rw [Wall.eval, Wall.eval, add_sub_add_left_eq_sub]
  simpa using sum_change W.slope hk hd

def stretch (n : ℕ) (M : ℤ) : ℝ := (n + 1 : ℝ) * (bound n M : ℝ)

def margin (n : ℕ) (M : ℤ) (h τ : ℝ) : ℝ :=
  min (h / (2 * (1 + stretch n M))) (τ / (2 * (1 + n * (M : ℝ)) * (1 + stretch n M)))

theorem margin_bounds {M : ℤ} {h τ : ℝ} (hM : 0 ≤ M) (hh : 0 < h) (ht : 0 < τ) :
    let S := stretch n M
    let q := margin n M h τ
    0 < q ∧ q < h ∧ S * q < h ∧ (1 + n * (M : ℝ)) * (S * q) < τ := by
  let S := stretch n M
  let r := 1 + n * (M : ℝ)
  let q := margin n M h τ
  have hs : 0 ≤ S := by unfold S stretch bound; positivity
  have hr : 0 < r := by unfold r; positivity
  have he : q = min (h / (2 * (1 + S))) (τ / (2 * r * (1 + S))) := rfl
  have hq : 0 < q := by rw [he]; positivity
  have h₁ := (le_div_iff₀ (show 0 < 2 * (1 + S) by positivity)).mp
    (show q ≤ h / (2 * (1 + S)) from he.le.trans (min_le_left _ _))
  have h₂ := (le_div_iff₀ (show 0 < 2 * r * (1 + S) by positivity)).mp
    (show q ≤ τ / (2 * r * (1 + S)) from he.le.trans (min_le_right _ _))
  change 0 < q ∧ q < h ∧ S * q < h ∧ r * (S * q) < τ
  exact ⟨hq, by linarith [mul_nonneg hs hq.le], by linarith, by linarith [mul_pos hr hq]⟩

def residual (O : Wall n) (x : Point n) : ℝ := x.2 - O.eval x.1

/-- A point of an enlarged chart stays in the enlarged base.
All wall residuals change by less than the prescribed tolerance
relative to the *same* point of its counting image. -/
theorem Chart.enlargement {M : ℤ} (D : Chart n (bound n M) (bound n M)) (e : Edges n)
    (hD : ∀ x ∈ D.image, x.1 ∈ rectangle e)
    {h τ : ℝ} (hM : 0 ≤ M) (hh : 0 < h) (ht : 0 < τ)
    {x : Point n} (hx : x ∈ D.enlarged (margin n M h τ)) :
    (D.map x).1 ∈ openRectangle e h ∧ ∃ y ∈ D.image,
      ∀ O : Wall n, (∀ j, |O.slope j| ≤ M) → |residual O (D.map x) - residual O y| < τ := by
  obtain ⟨hq, _, hbase, hwall⟩ := margin_bounds (n := n) hM hh ht
  obtain ⟨z, hz, he⟩ := D.near hq hx
  have him : D.map z ∈ D.image := ⟨z, hz, rfl⟩
  let r := stretch n M * margin n M h τ
  have hb (j : Fin n) : |(D.map x).1 j - (D.map z).1 j| ≤ r := (D.horizontal_bound j).change he
  have hv : |(D.map x).2 - (D.map z).2| ≤ r := D.vertical_bound.change he
  refine ⟨fun j => (e j).mem_openRange (hD _ him j) ((hb j).trans_lt hbase),
    D.map z, him, ?_⟩
  intro O hk
  unfold residual
  have ho := O.change hk hb
  rw [sub_sub_sub_comm]
  exact ((abs_sub _ _).trans (add_le_add hv ho)).trans_lt (by simpa [add_mul, r] using hwall)

end

end SharpLN.Walls
