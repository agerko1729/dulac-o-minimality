module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameter boxes in logarithmic coordinates

A puncture gives a half-line with no point at infinity. Finite
lengths may be arbitrarily small or large. A pivot interval
`0 ≤ v ≤ d ≤ T` is covered by three parallelograms in the
finite case and one quadrant in the infinite case.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Walls

noncomputable section

/-- The interval of logarithmic parameters. -/
inductive Edge where
  | ray
  | segment (T : ℝ) (positive : 0 < T)

namespace Edge

def range : Edge → Set ℝ
  | .ray => Set.Ici 0
  | .segment T _ => Set.Icc 0 T

theorem zero_mem (e : Edge) : (0 : ℝ) ∈ e.range := by
  cases e with
  | ray => exact le_rfl
  | segment T hp => exact ⟨le_rfl, hp.le⟩

theorem nonneg {e : Edge} {x : ℝ} (hx : x ∈ e.range) : 0 ≤ x := by
  cases e with
  | ray => exact hx
  | segment => exact hx.1

def half : Edge → Edge
  | .ray => .ray
  | .segment T hp => .segment (T / 2) (half_pos hp)

/-- The three labels at a ray all give the same map. -/
def wedge (e : Edge) (b : Fin 3) (x : ℝ × ℝ) : ℝ × ℝ :=
  match e with
  | .ray => (x.1 + x.2, x.2)
  | .segment T _ => if b = 0 then (x.1 + x.2, x.2)
      else if b = 1 then (T - x.1, x.2) else (T - x.1, T - x.1 - x.2)

theorem wedge_injective (e : Edge) (b : Fin 3) : Function.Injective (e.wedge b) := by
  rintro ⟨p, q⟩ ⟨r, s⟩ h
  cases e <;> simp only [wedge] at h
  all_goals
    (try split_ifs at h) <;> simp only [Prod.mk.injEq] at h ⊢ <;> constructor <;> linarith [h.1, h.2]

theorem wedge_mem (e : Edge) (b : Fin 3) {p q : ℝ} (hp : p ∈ e.half.range) (hq : q ∈ e.half.range) :
    (e.wedge b (p, q)).1 ∈ e.range ∧
      0 ≤ (e.wedge b (p, q)).2 ∧ (e.wedge b (p, q)).2 ≤ (e.wedge b (p, q)).1 := by
  cases e with
  | ray =>
    exact ⟨add_nonneg hp hq, hq, le_add_of_nonneg_left hp⟩
  | segment T ht =>
    simp only [half, range, Set.mem_Icc] at hp hq ⊢
    simp only [wedge]
    split_ifs <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem wedge_cover (e : Edge) {x v : ℝ} (hx : x ∈ e.range) (hv : 0 ≤ v) (hvx : v ≤ x) :
    ∃ b : Fin 3, ∃ p ∈ e.half.range, ∃ q ∈ e.half.range, e.wedge b (p, q) = (x, v) := by
  cases e with
  | ray => exact ⟨0, x - v, sub_nonneg.mpr hvx, v, hv, by simp [wedge]⟩
  | segment T ht =>
    change 0 ≤ x ∧ x ≤ T at hx
    by_cases h : x ≤ T / 2
    · exact ⟨0, x - v, ⟨sub_nonneg.mpr hvx, by linarith⟩, v, ⟨hv, hvx.trans h⟩, by simp [wedge]⟩
    have hp : T - x ∈ (segment T ht).half.range := ⟨by linarith, by linarith⟩
    by_cases hv' : v ≤ T / 2
    · exact ⟨1, T - x, hp, v, ⟨hv, hv'⟩, by simp [wedge]⟩
    · exact ⟨2, T - x, hp, x - v, ⟨sub_nonneg.mpr hvx, by linarith⟩, by simp [wedge]⟩

end Edge

variable {n : ℕ}
abbrev Base (n : ℕ) := Fin n → ℝ
abbrev Point (n : ℕ) := Base n × ℝ

/-- All affine rows act in the original dimension, without auxiliary
parameters. Only the integer linear part is bounded. -/
def vector (x : Point n) : Option (Fin n) → ℝ
  | none => x.2
  | some i => x.1 i

def Bounded (f : Point n → ℝ) (B : ℤ) : Prop :=
  ∃ (b : ℝ) (k : Option (Fin n) → ℤ), (∀ j, |k j| ≤ B) ∧
    ∀ x, f x = b + ∑ j, (k j : ℝ) * vector x j

namespace Bounded

variable {f g : Point n → ℝ} {A B : ℤ}

theorem mono (h : Bounded f A) (h' : A ≤ B) : Bounded f B := by
  obtain ⟨b, k, hk, he⟩ := h
  exact ⟨b, k, fun j => (hk j).trans h', he⟩

theorem const (c : ℝ) : Bounded (fun _ : Point n => c) 0 :=
  ⟨c, 0, by simp, by simp⟩

theorem proj (j : Option (Fin n)) : Bounded (fun x => vector x j) 1 := by
  refine ⟨0, fun i => if i = j then 1 else 0, ?_, ?_⟩
  · intro i; by_cases h : i = j <;> simp [h]
  · intro x; simp [ite_mul]

theorem add (h : Bounded f A) (h' : Bounded g B) : Bounded (fun x => f x + g x) (A + B) := by
  obtain ⟨b, k, hk, he⟩ := h
  obtain ⟨c, l, hl, hf⟩ := h'
  refine ⟨b + c, fun j => k j + l j, fun j =>
    (abs_add_le _ _).trans (add_le_add (hk j) (hl j)), ?_⟩
  intro x
  simp only [Int.cast_add, add_mul, Finset.sum_add_distrib, he, hf]
  ring

theorem neg (h : Bounded f A) : Bounded (fun x => -f x) A := by
  obtain ⟨b, k, hk, he⟩ := h
  exact ⟨-b, fun j => -k j, by simpa using hk, by simp [he, add_comm]⟩

theorem sub (h : Bounded f A) (h' : Bounded g B) : Bounded (fun x => f x - g x) (A + B) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem mul (h : Bounded f A) (k : ℤ) (hk : |k| ≤ B) :
    Bounded (fun x => (k : ℝ) * f x) (B * A) := by
  obtain ⟨c, l, hl, he⟩ := h
  refine ⟨k * c, fun j => k * l j, ?_, ?_⟩
  · intro j
    rw [abs_mul]
    exact mul_le_mul hk (hl j) (abs_nonneg _) ((abs_nonneg _).trans hk)
  · intro x
    simp only [Int.cast_mul, he, mul_add, Finset.mul_sum, mul_assoc]

theorem sum {ι : Type*} (s : Finset ι) (F : ι → Point n → ℝ)
    (h : ∀ i ∈ s, Bounded (F i) B) : Bounded (fun x => ∑ i ∈ s, F i x) ((s.card : ℤ) * B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (n := n) 0
  | insert i s hi ih =>
    have hj := (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, add_mul, add_comm] using hj

end Bounded


theorem Edge.wedge_bound (e : Edge) (b : Fin 3) (j : Fin n) :
    Bounded (fun x : Point n => (e.wedge b (x.1 j, x.2)).1) 2 ∧
    Bounded (fun x : Point n => (e.wedge b (x.1 j, x.2)).2) 2 := by
  have hx : Bounded (fun x : Point n => x.1 j) 1 := Bounded.proj (some j)
  have hy : Bounded (fun x : Point n => x.2) 1 := Bounded.proj none
  cases e with
  | ray => exact ⟨hx.add hy, hy.mono (by decide)⟩
  | segment T h =>
    have ht : Bounded (fun x : Point n => T - x.1 j) 1 := (Bounded.const T).sub hx
    by_cases h₀ : b = 0
    · simp only [wedge, ite_eq_left h₀]
      exact ⟨hx.add hy, hy.mono (by decide)⟩
    by_cases h₁ : b = 1
    · simp only [wedge, ite_eq_right h₀, ite_eq_left h₁]
      exact ⟨ht.mono (by decide), hy.mono (by decide)⟩
    simp only [wedge, ite_eq_right h₀, ite_eq_right h₁]
    exact ⟨ht.mono (by decide), ht.sub hy⟩

abbrev Edges (n : ℕ) := Fin n → Edge

def rectangle (e : Edges n) : Set (Base n) := {x | ∀ i, x i ∈ (e i).range}

def box (e : Edges n) (v : Edge) : Set (Point n) := rectangle e ×ˢ v.range

/-- Globally injective, integral-affine map from an equidimensional
box. The horizontal and vertical rows carry separate bounds. -/
structure Chart (n : ℕ) (A B : ℤ) where
  horizontal : Edges n
  vertical : Edge
  map : Point n → Point n
  injective : Function.Injective map
  horizontal_bound : ∀ j, Bounded (fun x => (map x).1 j) A
  vertical_bound : Bounded (fun x => (map x).2) B

def Chart.image {A B : ℤ} (D : Chart n A B) : Set (Point n) :=
  D.map '' box D.horizontal D.vertical

def before (n p : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => i.val < p

@[simp] theorem mem_before {j : Fin n} {p : ℕ} : j ∈ before n p ↔ j.val < p := by
  simp [before]

@[simp] theorem before_zero (n : ℕ) : before n 0 = ∅ := by ext; simp

@[simp] theorem before_all (n : ℕ) : before n n = Finset.univ := by ext; simp

theorem before_succ (j : Fin n) : before n (j.val + 1) = insert j (before n j.val) := by
  ext i
  simp only [mem_before, Finset.mem_insert, Fin.ext_iff]
  omega

/-- Split a sum at one nonzero term. -/
theorem exists_pivot (w : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (hu : t ≤ ∑ i, w i) :
    ∃ j : Fin n, (∑ i ∈ before n j.val, w i) < t ∧
      t ≤ (∑ i ∈ before n j.val, w i) + w j := by
  suffices h : ∀ p ≤ n, t ≤ ∑ i ∈ before n p, w i →
      ∃ j : Fin n, (∑ i ∈ before n j.val, w i) < t ∧
        t ≤ (∑ i ∈ before n j.val, w i) + w j by
    exact h n le_rfl (by simpa using hu)
  intro p
  induction p with
  | zero => simp [ht.not_ge]
  | succ p ih =>
    intro hp h
    by_cases hl : t ≤ ∑ i ∈ before n p, w i
    · exact ih (by omega) hl
    let j : Fin n := ⟨p, by omega⟩
    change t ≤ ∑ i ∈ before n (j.val + 1), w i at h
    rw [before_succ, Finset.sum_insert (by simp), add_comm] at h
    exact ⟨j, lt_of_not_ge hl, h⟩

/-- A wall is affine in the horizontal logarithmic variables. -/
structure Wall (n : ℕ) where
  intercept : ℝ
  slope : Fin n → ℤ

namespace Wall

variable (W : Wall n)

def part (p : ℕ) (x : Base n) := W.intercept + ∑ i ∈ before n p, (W.slope i : ℝ) * x i

def eval (x : Base n) := W.intercept + ∑ i, (W.slope i : ℝ) * x i

theorem part_all (x : Base n) : W.part n x = W.eval x := by simp [part, eval]

theorem part_succ (j : Fin n) (x : Base n) :
    W.part (j.val + 1) x = W.part j.val x + W.slope j * x j := by
  rw [part, part, before_succ, Finset.sum_insert (by simp)]
  ring

theorem part_bounds (hk : ∀ i, 0 ≤ W.slope i) {x : Base n} (hx : ∀ i, 0 ≤ x i) (p : ℕ) :
    W.intercept ≤ W.part p x ∧ W.part p x ≤ W.eval x := by
  have h (i : Fin n) : 0 ≤ (W.slope i : ℝ) * x i := mul_nonneg (Int.cast_nonneg (hk i)) (hx i)
  exact ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => h i),
    add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => h i) _⟩

theorem part_bound {K : ℤ} (hK : 0 ≤ K) (hk : ∀ i, |W.slope i| ≤ K)
    (f : Point n → Base n) (hf : ∀ i, Bounded (fun x => f x i) 2) (p : ℕ) :
    Bounded (fun x => W.part p (f x)) (n * (K * 2)) := by
  have h := Bounded.sum (before n p) (fun i x => (W.slope i : ℝ) * f x i)
    (fun i _ => (hf i).mul _ (hk i))
  have hc : (before n p).card ≤ n := by simpa using Finset.card_le_univ (before n p)
  apply ((Bounded.const W.intercept).add h).mono
  rw [zero_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)

end Wall


/-- A pivot changes only its own horizontal coordinate and the
vertical coordinate. -/
structure Pivot (n : ℕ) where
  edges : Edges n
  j : Fin n
  label : Fin 3

namespace Pivot

variable (P : Pivot n)

def mix (x : Point n) : ℝ × ℝ := (P.edges P.j).wedge P.label (x.1 P.j, x.2)

def base (x : Point n) : Base n := Function.update x.1 P.j (P.mix x).1

def map (W : Wall n) (x : Point n) : Point n :=
  (P.base x, W.part P.j.val (P.base x) + W.slope P.j * (P.mix x).2)

@[simp] theorem at_pivot (x : Point n) : P.base x P.j = (P.mix x).1 := Function.update_self _ _ _

theorem away (x : Point n) {i : Fin n} (hi : i ≠ P.j) :
    P.base x i = x.1 i := Function.update_of_ne hi _ _

theorem injective (W : Wall n) (h : 0 < W.slope P.j) : Function.Injective (P.map W) := by
  intro x y he
  have hb : P.base x = P.base y := congrArg Prod.fst he
  have hm : P.mix x = P.mix y := by
    apply Prod.ext
    · simpa using congrFun hb P.j
    · have hv := congrArg Prod.snd he
      simp only [map, hb] at hv
      exact mul_left_cancel₀ (by exact_mod_cast h.ne') (add_left_cancel hv)
  have hw := (P.edges P.j).wedge_injective P.label hm
  apply Prod.ext
  · funext i
    by_cases hi : i = P.j
    · subst i; exact congrArg Prod.fst hw
    · simpa only [P.away _ hi] using congrFun hb i
  · exact congrArg (fun u : ℝ × ℝ => u.2) hw

def horizontal : Edges n := Function.update P.edges P.j (P.edges P.j).half

def domain : Set (Point n) := box P.horizontal (P.edges P.j).half

theorem base_bound (i : Fin n) : Bounded (fun x => P.base x i) 2 := by
  by_cases hi : i = P.j
  · subst i
    simp only [at_pivot]
    exact ((P.edges P.j).wedge_bound P.label P.j).1
  · simp only [P.away _ hi]
    exact (Bounded.proj (some i)).mono (by decide)

theorem map_mem (W : Wall n) (hk : 0 ≤ W.slope P.j) (x : Point n) (hx : x ∈ P.domain) :
    (P.map W x).1 ∈ rectangle P.edges ∧ (P.map W x).2 ∈
      Set.Icc (W.part P.j.val (P.base x)) (W.part (P.j.val + 1) (P.base x)) := by
  have hp : x.1 P.j ∈ (P.edges P.j).half.range := by simpa [horizontal] using hx.1 P.j
  obtain ⟨h₁, h₂, h₃⟩ := (P.edges P.j).wedge_mem P.label hp hx.2
  constructor
  · change ∀ i, P.base x i ∈ (P.edges i).range
    intro i
    by_cases hi : i = P.j
    · subst i; rw [at_pivot]; exact h₁
    · simpa [horizontal, P.away _ hi, Function.update_of_ne hi] using hx.1 i
  · have hj : (0 : ℝ) ≤ W.slope P.j := Int.cast_nonneg hk
    rw [Wall.part_succ, at_pivot]
    exact ⟨le_add_of_nonneg_right (mul_nonneg hj h₂),
      add_le_add_right (mul_le_mul_of_nonneg_left h₃ hj) _⟩

/-- Every point over this term of the width has a pivot lift. -/
theorem lift (e : Edges n) (W : Wall n) (j : Fin n) (hj : 0 < W.slope j)
    (x : Point n) (hx : x.1 ∈ rectangle e)
    (hr : x.2 ∈ Set.Icc (W.part j.val x.1) (W.part (j.val + 1) x.1)) :
    ∃ b : Fin 3, let P := Pivot.mk e j b; ∃ z ∈ P.domain, P.map W z = x := by
  have hp : (0 : ℝ) < W.slope j := by exact_mod_cast hj
  let v := (x.2 - W.part j.val x.1) / W.slope j
  have h₀ : 0 ≤ v := div_nonneg (sub_nonneg.mpr hr.1) hp.le
  have h₁ : v ≤ x.1 j := by
    apply (div_le_iff₀ hp).mpr
    rw [Wall.part_succ] at hr
    linarith [hr.2]
  obtain ⟨b, p, hpm, q, hqm, hw⟩ := (e j).wedge_cover (hx j) h₀ h₁
  let P := Pivot.mk e j b
  let z : Point n := (Function.update x.1 j p, q)
  have hm : P.mix z = (x.1 j, v) := by simpa [mix, P, z] using hw
  have hb : P.base z = x.1 := by
    funext i
    by_cases hi : i = j
    · subst i
      change P.base z P.j = _
      rw [at_pivot, hm]
    · simpa [z, Function.update_of_ne hi] using P.away z hi
  refine ⟨b, z, ⟨?_, hqm⟩, ?_⟩
  · intro i
    by_cases hi : i = j
    · subst i; simpa [horizontal, z] using hpm
    · simpa [horizontal, z, Function.update_of_ne hi] using hx i
  · change P.map W z = x
    apply Prod.ext hb
    change W.part j.val (P.base z) + (W.slope j : ℝ) * (P.mix z).2 = x.2
    rw [hm, hb]
    dsimp only [v]
    rw [mul_div_cancel₀ _ hp.ne']
    ring

end Pivot


abbrev Labels (n : ℕ) := Option (Fin n × Fin 3)

theorem label_count (n : ℕ) : Fintype.card (Labels n) = 1 + 3 * n := by
  simp [Labels, add_comm, mul_comm]

/-- A strictly positive affine width with nonnegative slopes. -/
structure Width (n : ℕ) (K : ℤ) extends Wall n where
  pos : 0 < intercept
  nonneg : ∀ i, 0 ≤ slope i
  upper : ∀ i, slope i ≤ K
  limit : 0 ≤ K

namespace Width

variable {K : ℤ} (W : Width n K)

theorem bounded (i : Fin n) : |W.slope i| ≤ K := by rw [abs_of_nonneg (W.nonneg i)]; exact W.upper i

def layer (e : Edges n) : Set (Point n) :=
  {x | x.1 ∈ rectangle e ∧ 0 ≤ x.2 ∧ x.2 ≤ W.toWall.eval x.1}

def budget (n : ℕ) (K : ℤ) := n * (K * 2) + K * 2 + 1

theorem one_le_budget (n : ℕ) (hK : 0 ≤ K) : 1 ≤ budget n K :=
  le_add_of_nonneg_left (by positivity)

def bottom (e : Edges n) : Chart n 2 (budget n K) where
  horizontal := e
  vertical := .segment W.intercept W.pos
  map := id
  injective := Function.injective_id
  horizontal_bound j := (Bounded.proj (some j)).mono (by decide)
  vertical_bound := (Bounded.proj none).mono (one_le_budget n W.limit)

def higher (P : Pivot n) (hj : 0 < W.slope P.j) : Chart n 2 (budget n K) where
  horizontal := P.horizontal
  vertical := (P.edges P.j).half
  map := P.map W.toWall
  injective := P.injective _ hj
  horizontal_bound := P.base_bound
  vertical_bound := by
    have h₁ := W.toWall.part_bound W.limit W.bounded P.base P.base_bound P.j.val
    have h₂ := ((P.edges P.j).wedge_bound P.label P.j).2.mul _ (W.bounded P.j)
    exact (h₁.add h₂).mono (le_add_of_nonneg_right zero_le_one)

def chart (e : Edges n) : Labels n → Chart n 2 (budget n K)
  | none => W.bottom e
  | some (j, b) => if h : 0 < W.slope j then W.higher ⟨e, j, b⟩ h else W.bottom e

theorem chart_sub (e : Edges n) (u : Labels n) : (W.chart e u).image ⊆ W.layer e := by
  have h : (W.bottom e).image ⊆ W.layer e := by
    rintro _ ⟨x, hx, rfl⟩
    have hw := W.toWall.part_bounds W.nonneg (fun i => Edge.nonneg (hx.1 i)) 0
    exact ⟨hx.1, hx.2.1, hx.2.2.trans (hw.1.trans hw.2)⟩
  rcases u with _ | ⟨j, b⟩
  · exact h
  by_cases hj : 0 < W.slope j
  · simp only [chart, dite_eq_left hj]
    rintro _ ⟨x, hx, rfl⟩
    let P := Pivot.mk e j b
    obtain ⟨hy, hl, hu⟩ := P.map_mem W.toWall (W.nonneg j) x hx
    have hbase (i) : 0 ≤ P.base x i := Edge.nonneg (hy i)
    have hw := W.toWall.part_bounds W.nonneg hbase
    exact ⟨hy, W.pos.le.trans ((hw _).1.trans hl), hu.trans (hw _).2⟩
  · simpa only [chart, dite_eq_right hj] using h

theorem cover (e : Edges n) {x : Point n} (hx : x ∈ W.layer e) :
    ∃ u, x ∈ (W.chart e u).image := by
  obtain ⟨hb, hl, hu⟩ := hx
  by_cases ht : x.2 ≤ W.intercept
  · exact ⟨none, x, ⟨hb, hl, ht⟩, rfl⟩
  unfold Wall.eval at hu
  obtain ⟨j, hj, hj'⟩ := exists_pivot (fun i => (W.slope i : ℝ) * x.1 i)
    (t := x.2 - W.intercept) (by linarith) (by linarith)
  have hpos : 0 < W.slope j := by
    have : W.slope j ≠ 0 := by
      intro h
      simp only [h, Int.cast_zero, zero_mul, add_zero] at hj'
      exact hj.not_ge hj'
    exact lt_of_le_of_ne (W.nonneg j) this.symm
  have hwithin : x.2 ∈ Set.Icc (W.toWall.part j.val x.1) (W.toWall.part (j.val + 1) x.1) := by
    rw [Wall.part_succ]
    unfold Wall.part
    constructor <;> linarith
  obtain ⟨b, z, hz, he⟩ := Pivot.lift e W.toWall j hpos x hb hwithin
  refine ⟨some (j, b), ?_⟩
  simp only [chart, dite_eq_left hpos]
  exact ⟨z, hz, he⟩

theorem cover_eq (e : Edges n) : (⋃ u, (W.chart e u).image) = W.layer e := by
  ext x
  exact Set.mem_iUnion.trans ⟨fun ⟨u, hu⟩ => W.chart_sub e u hu, W.cover e⟩

end Width

end

end SharpLN.Walls
