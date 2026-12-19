module

public import SharpLN.AffineWalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact cover between affine walls

Section 5.3 of `papers/sharp-ln/paper.tex`. Reflect every
negative coefficient in the width. Strict positivity on the box
forces those edges to be finite. After the reflection, the
lower layers come from the pivot construction. Undoing the
reflection and measuring depth from the upper wall gives an
equidimensional integral-affine cover of the region.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Walls

noncomputable section

variable {n : ℕ}

namespace Edge

def flip (e : Edge) (k : ℤ) (x : ℝ) : ℝ :=
  match e with
  | .ray => x
  | .segment T _ => if k < 0 then T - x else x

@[simp] theorem flip_flip (e : Edge) (k : ℤ) (x : ℝ) : e.flip k (e.flip k x) = x := by
  cases e with
  | ray => rfl
  | segment => by_cases h : k < 0 <;> simp [flip, h]

theorem flip_mem (e : Edge) (k : ℤ) {x : ℝ} (h : x ∈ e.range) : e.flip k x ∈ e.range := by
  cases e with
  | ray => exact h
  | segment T ht =>
    by_cases hk : k < 0
    · rw [flip, ite_eq_left hk]
      exact ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩
    · simpa [flip, hk] using h

theorem flip_bound (e : Edge) (k : ℤ) {A : ℤ} {f : Point n → ℝ} (h : Bounded f A) :
    Bounded (fun x => e.flip k (f x)) A := by
  cases e with
  | ray => exact h
  | segment T ht =>
    by_cases hk : k < 0
    · simpa [flip, hk] using (Bounded.const T).sub h
    · simpa [flip, hk] using h

theorem flip_linear (e : Edge) (k : ℤ) (hk : e = .ray → 0 ≤ k) (x : ℝ) :
    (k : ℝ) * e.flip k x = k * e.flip k 0 + (|k| : ℤ) * x := by
  cases e with
  | ray => simp [flip, abs_of_nonneg (hk rfl)]
  | segment T ht =>
    by_cases h : k < 0
    · simp only [flip, ite_eq_left h, sub_zero, abs_of_neg h, Int.cast_neg]
      ring
    · simp [flip, h, abs_of_nonneg (le_of_not_gt h)]

end Edge

namespace Wall

variable (W : Wall n) (e : Edges n)

def positive : Prop := ∀ x ∈ rectangle e, 0 < W.eval x

theorem ray_nonneg (hp : W.positive e) (i : Fin n) (hi : e i = .ray) : 0 ≤ W.slope i := by
  by_contra h
  have hj : (W.slope i : ℝ) ≤ -1 := by exact_mod_cast (show W.slope i ≤ -1 by omega)
  let t := |W.intercept| + 1
  let x := fun j => if j = i then t else 0
  have hx : x ∈ rectangle e := by
    intro j
    by_cases h' : j = i
    · subst j
      simp only [x, ↓reduceIte, hi, Edge.range, Set.mem_Ici]
      unfold t
      positivity
    · simpa [x, h'] using (e j).zero_mem
  have hpos := hp x hx
  simp [eval, x, mul_ite] at hpos
  have hlt := mul_le_mul_of_nonneg_right hj (show 0 ≤ t by unfold t; positivity)
  unfold t at hlt hpos
  linarith [le_abs_self W.intercept]

def reflect (x : Base n) : Base n := fun i => (e i).flip (W.slope i) (x i)

@[simp] theorem reflect_reflect (x : Base n) : W.reflect e (W.reflect e x) = x := by
  funext i
  exact Edge.flip_flip _ _ _

theorem reflect_mem {x : Base n} (hx : x ∈ rectangle e) : W.reflect e x ∈ rectangle e :=
  fun i => (e i).flip_mem _ (hx i)

def width {K : ℤ} (hK : 0 ≤ K) (hk : ∀ j, |W.slope j| ≤ K) (hp : W.positive e) : Width n K where
  intercept := W.eval (W.reflect e 0)
  slope j := |W.slope j|
  pos := hp _ (W.reflect_mem e (fun i => (e i).zero_mem))
  nonneg _ := abs_nonneg _
  upper := hk
  limit := hK

theorem width_eval {K : ℤ} (hK : 0 ≤ K) (hk : ∀ j, |W.slope j| ≤ K) (hp : W.positive e)
    (x : Base n) : (W.width e hK hk hp).toWall.eval x = W.eval (W.reflect e x) := by
  have he (i : Fin n) := (e i).flip_linear _ (W.ray_nonneg e hp i) (x i)
  change W.eval (W.reflect e 0) + (∑ i, ((|W.slope i| : ℤ) : ℝ) * x i) = _
  simp only [eval, reflect, Pi.zero_apply]
  rw [add_assoc, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => (he i).symm)

def difference (I : Wall n) : Wall n :=
  ⟨W.intercept - I.intercept, fun j => W.slope j - I.slope j⟩

theorem difference_eval (I : Wall n) (x : Base n) :
    (W.difference I).eval x = W.eval x - I.eval x := by
  simp only [difference, eval, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
  ring

theorem difference_bound (I : Wall n) {M : ℤ}
    (ho : ∀ j, |W.slope j| ≤ M) (hi : ∀ j, |I.slope j| ≤ M) (j : Fin n) :
    |(W.difference I).slope j| ≤ 2 * M := by
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (ho j) (hi j))

end Wall


def bound (n : ℕ) (M : ℤ) : ℤ := 10 * (n + 1) * (M + 1)

theorem bound_ge (M : ℤ) (hM : 0 ≤ M) :
    2 ≤ bound n M ∧ n * (M * 2) + Width.budget n (2 * M) ≤ bound n M := by
  unfold bound Width.budget
  have hn := Int.natCast_nonneg n
  constructor <;> linarith [mul_nonneg hn hM]

/-- The vertical variable measures depth beneath the upper wall. -/
def place (e : Edges n) (O W : Wall n) (x : Point n) : Point n :=
  (W.reflect e x.1, O.eval (W.reflect e x.1) - x.2)

theorem place_injective (e : Edges n) (O W : Wall n) : Function.Injective (place e O W) := by
  intro x y h
  have hx : W.reflect e x.1 = W.reflect e y.1 := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only [place, hx] at hy
  exact Prod.ext (by simpa using congrArg (W.reflect e) hx) (sub_right_inj.mp hy)

def Chart.place {M : ℤ} (D : Chart n 2 (Width.budget n (2 * M))) (e : Edges n)
    (O W : Wall n) (hM : 0 ≤ M) (ho : ∀ i, |O.slope i| ≤ M) :
    Chart n (bound n M) (bound n M) where
  horizontal := D.horizontal
  vertical := D.vertical
  map := Walls.place e O W ∘ D.map
  injective := (place_injective e O W).comp D.injective
  horizontal_bound j := ((e j).flip_bound (W.slope j) (D.horizontal_bound j)).mono
    (bound_ge M hM).1
  vertical_bound := by
    let g := fun x => W.reflect e (D.map x).1
    have hg (i : Fin n) : Bounded (fun x => g x i) 2 :=
      (e i).flip_bound (W.slope i) (D.horizontal_bound i)
    have hp := O.part_bound hM ho g hg n
    simp only [Wall.part_all] at hp
    exact (hp.sub D.vertical_bound).mono (bound_ge M hM).2

def between (e : Edges n) (O I : Wall n) : Set (Point n) :=
  {x | x.1 ∈ rectangle e ∧ I.eval x.1 ≤ x.2 ∧ x.2 ≤ O.eval x.1}

/-- The region between two strictly ordered walls is *exactly*
a union of at most `1+3n` injective images of boxes by integral
affine maps. The linear parts have modulus ≤ `10(n+1)(M+1)`
entrywise, independently of the intercepts and edge lengths. -/
theorem between_cover (e : Edges n) (O I : Wall n) {M : ℤ}
    (hM : 0 ≤ M) (ho : ∀ i, |O.slope i| ≤ M) (hi : ∀ i, |I.slope i| ≤ M)
    (hp : ∀ x ∈ rectangle e, I.eval x < O.eval x) :
    ∃ D : Labels n → Chart n (bound n M) (bound n M), (⋃ i, (D i).image) = between e O I := by
  let W := O.difference I
  have hw : W.positive e := by
    intro x hx
    rw [Wall.difference_eval]
    exact sub_pos.mpr (hp x hx)
  let V := W.width e (show 0 ≤ 2 * M by positivity) (O.difference_bound I ho hi) hw
  have he (x : Base n) : V.toWall.eval x = O.eval (W.reflect e x) - I.eval (W.reflect e x) := by
    rw [Wall.width_eval, Wall.difference_eval]
  let D := fun i => (V.chart e i).place e O W hM ho
  refine ⟨D, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨i, z, hz, rfl⟩ := Set.mem_iUnion.mp hx
    let y := (V.chart e i).map z
    have hy : y ∈ V.layer e := V.chart_sub e i ⟨z, hz, rfl⟩
    change place e O W y ∈ between e O I
    obtain ⟨hb, hl, hu⟩ := hy
    rw [he] at hu
    exact ⟨W.reflect_mem e hb, le_sub_comm.mp hu, sub_le_self _ hl⟩
  · rintro x ⟨hb, hl, hu⟩
    let y : Point n := (W.reflect e x.1, O.eval x.1 - x.2)
    have hy : y ∈ V.layer e := by
      refine ⟨W.reflect_mem e hb, sub_nonneg.mpr hu, ?_⟩
      simp only [y, he, Wall.reflect_reflect]
      exact sub_le_sub_left hl _
    obtain ⟨i, z, hz, him⟩ := V.cover e hy
    apply Set.mem_iUnion.mpr
    refine ⟨i, z, hz, ?_⟩
    change place e O W ((V.chart e i).map z) = x
    rw [him]
    simp [place, y]

def below (e : Edges n) (O : Wall n) : Set (Point n) :=
  {x | x.1 ∈ rectangle e ∧ x.2 ≤ O.eval x.1}

/-- With no lower wall a single box suffices. -/
theorem below_cover (e : Edges n) (O : Wall n) {M : ℤ}
    (hM : 0 ≤ M) (ho : ∀ i, |O.slope i| ≤ M) :
    ∃ D : Chart n (bound n M) (bound n M), D.image = below e O := by
  let E : Chart n 2 (Width.budget n (2 * M)) := {
    horizontal := e
    vertical := .ray
    map := id
    injective := Function.injective_id
    horizontal_bound := fun i => (Bounded.proj (some i)).mono (by decide)
    vertical_bound := (Bounded.proj none).mono (Width.one_le_budget n (by positivity))
  }
  refine ⟨E.place e O O hM ho, Set.Subset.antisymm ?_ ?_⟩
  · rintro x ⟨z, hz, rfl⟩
    exact ⟨O.reflect_mem e hz.1, sub_le_self _ hz.2⟩
  · rintro x ⟨hb, hu⟩
    let z : Point n := (O.reflect e x.1, O.eval x.1 - x.2)
    refine ⟨z, ⟨O.reflect_mem e hb, sub_nonneg.mpr hu⟩, ?_⟩
    change place e O O z = x
    simp [place, z]

end

end SharpLN.Walls
