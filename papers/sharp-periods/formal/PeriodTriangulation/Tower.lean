module

public import PeriodTriangulation.Levels

@[expose] public section

/-!
# Real roots over a parameter space

If the top derivative never vanishes on the interval,
a triangular array of minimizers gives a continuous
ordered family containing every root. The finite
predicate on the array uniquely determines every row.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open Set

open Minima

variable {X : Type*} [TopologicalSpace X] {q : ℕ}

/-- Index the functions starting at the highest derivative. -/
structure Tower (X : Type*) [TopologicalSpace X] (q : ℕ) where
  f : ℕ → X → ℝ → ℝ
  continuous : ∀ j, Continuous (Function.uncurry (f j))
  deriv : ∀ j, j < q → ∀ x t, HasDerivAt (f (j+1) x) (f j x t) t
  nonzero : ∀ x t, t ∈ line → f 0 x t ≠ 0

namespace Tower

variable (T : Tower X q)

def rows : (j : ℕ) → j ≤ q → {H : Levels X j // H.Captures (T.f j)}
  | 0, _ => ⟨Levels.flat,fun x t ht hz => (T.nonzero x t ht hz).elim⟩
  | j+1, h =>
    let u := rows j (by omega)
    let e := u.val.interlaces_exists u.property (T.continuous _) (T.deriv j h)
    ⟨e.choose,e.choose_spec.2⟩

def row (j : ℕ) (h : j ≤ q) := (T.rows j h).val

theorem interlaces {j : ℕ} (h : j < q) :
    (T.row j h.le).Interlaces (T.row (j+1) h) (T.f (j+1)) :=
  ((T.rows j h.le).val.interlaces_exists (T.rows j h.le).property (T.continuous _) (T.deriv j h)).choose_spec.1

def levels := T.row q le_rfl

theorem captures : T.levels.Captures (T.f q) := (T.rows q le_rfl).property

abbrev Code (q : ℕ) := Fin (q+1) × Fin (q+2)

def index (q j i : ℕ) : Code q :=
  (⟨min j q,by omega⟩,⟨min i (q+1),by omega⟩)

def table (x : X) (e : Code q) := (T.row e.1 (by have := e.1.isLt; omega)).val e.2 x

theorem table_apply (x : X) (j i : ℕ) (h : j ≤ q) :
    T.table x (index q j i) = (T.row j h).val i x := by
  have he : index q j i = (⟨j,by omega⟩,⟨min i (q+1),by omega⟩) :=
    Prod.ext (Fin.ext (min_eq_left h)) rfl
  rw [he]
  change (T.row j h).val (min i (q+1)) x = _
  rcases le_or_gt i (q+1) with hi | hi
  · rw [min_eq_left hi]
  · rw [min_eq_right hi.le,Levels.right _ _ (by omega),Levels.right _ _ (by omega)]

/-- The test is local to three entries, even for a high degree. -/
def test (f : ℕ → ℝ → ℝ) (u : Code q → ℝ) (e : Code q) : Prop :=
  let j := e.1.val
  let i := e.2.val
  if i = 0 then u e = -1 else if j < i then u e = 1 else
    Picks (f j) (u (index q (j-1) (i-1))) (u (index q (j-1) i)) (u e)

theorem test_table (x : X) (e : Code q) :
    test (fun j => T.f j x) (T.table x) e := by
  rcases e with ⟨⟨j,hj⟩,⟨i,hi⟩⟩
  simp only [test]
  split_ifs with h₀ h₁
  · subst i
    apply Levels.left
  · apply Levels.right _ _ h₁
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₀
    simp only [Nat.succ_sub_one,table_apply _ _ _ _ (show j ≤ q by omega)]
    exact T.interlaces (show j < q by omega) i x

theorem table_unique {x : X} {u : Code q → ℝ}
    (h : ∀ e, test (fun j => T.f j x) u e) : u = T.table x := by
  have aux : ∀ j (hj : j ≤ q) i, u (index q j i) = (T.row j hj).val i x := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj i
      have hu := h (index q j i)
      have he : (index q j i).1.val = j := min_eq_left hj
      have hf : (index q j i).2.val = min i (q+1) := rfl
      simp only [test,he,hf] at hu
      split_ifs at hu with h₀ h₁
      · have : i = 0 := by omega
        subst i
        exact hu.trans ((T.row j hj).left x).symm
      · exact hu.trans ((T.row j hj).right _ (by omega) x).symm
      · have hi : i ≤ q+1 := by omega
        rw [min_eq_left hi] at hu
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        have hj' : j < q := hj
        simp only [Nat.succ_sub_one,ih j (by omega) hj'.le] at hu
        refine hu.unique (T.interlaces hj' i x)
          ((T.continuous _).comp (continuous_const.prodMk continuous_id)).continuousOn ?_
        exact (T.row j hj'.le).next_injective (T.rows j hj'.le).property (T.continuous _) (T.deriv j hj') i x
  funext ⟨j,i⟩
  have hj : j.val ≤ q := by have := j.isLt; omega
  have hi : i.val ≤ q+1 := by have := i.isLt; omega
  simpa only [index,min_eq_left hj,min_eq_left hi,table] using aux j hj i

end Tower


end SharpPeriods.Triangulating
