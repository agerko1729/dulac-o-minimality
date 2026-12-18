module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.Infix
import Mathlib.Tactic.Linarith

/-!
# Grouping strips by area

The input is the ordered list of full strips in §4.2 of the LN manuscript.
The labels need not be distinct. A large strip is treated on its own. In
each run of small strips, add consecutive areas until their sum first reaches
the threshold. The run can end with one unfinished group.

The input length can be arbitrarily large. The outputs include an ordered
partition and bounds on the three types of block in terms of total area.
-/

@[expose] public section

namespace SharpLN.Strips

set_option autoImplicit false

variable {α : Type*}

/-- Add up a quantity over the given list, counting repetitions. -/
def total (w : α → ℝ) (xs : List α) : ℝ := (xs.map w).sum

@[simp] theorem total_nil (w : α → ℝ) : total w [] = 0 := rfl

@[simp] theorem total_cons (w : α → ℝ) (x : α) (xs : List α) :
    total w (x :: xs) = w x + total w xs := by
  simp [total]

@[simp] theorem total_append (w : α → ℝ) (xs ys : List α) :
    total w (xs ++ ys) = total w xs + total w ys := by
  simp [total]

theorem total_nonneg (w : α → ℝ) (xs : List α)
    (hw : ∀ x ∈ xs, 0 ≤ w x) : 0 ≤ total w xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rw [total_cons]
      exact add_nonneg (hw x (by simp)) (ih fun a ha => hw a (by simp [ha]))

/-- The last strip of a completed small group is displayed separately. -/
inductive Block (α : Type*) where
  | large (x : α)
  | completed (xs : List α) (last : α)
  | tail (xs : List α)

/-- Restore the ordered strips of a block. -/
def Block.strips : Block α → List α
  | .large x => [x]
  | .completed xs x => xs ++ [x]
  | .tail xs => xs

/-- Restore the full ordered input from a block list. -/
def unpack : List (Block α) → List α
  | [] => []
  | b :: bs => b.strips ++ unpack bs

def largeCount : List (Block α) → ℕ
  | [] => 0
  | .large _ :: bs => largeCount bs + 1
  | _ :: bs => largeCount bs

def completedCount : List (Block α) → ℕ
  | [] => 0
  | .completed _ _ :: bs => completedCount bs + 1
  | _ :: bs => completedCount bs

def tailCount : List (Block α) → ℕ
  | [] => 0
  | .tail _ :: bs => tailCount bs + 1
  | _ :: bs => tailCount bs

variable {w : α → ℝ} {ε : ℝ}

/-- A group in progress. Nonnegative areas ensure that no earlier
partial sum reached the threshold either. -/
def Pending (w : α → ℝ) (ε : ℝ) (xs : List α) : Prop :=
  (∀ x ∈ xs, 0 ≤ w x ∧ w x ≤ ε) ∧ total w xs < ε

/-- Rules for a greedy ordered partition. An unfinished group is always
nonempty and is immediately followed by a large strip or the end. -/
inductive Greedy (w : α → ℝ) (ε : ℝ) : List (Block α) → Prop where
  | nil : Greedy w ε []
  | large {x : α} {bs : List (Block α)} :
      ε < w x → Greedy w ε bs → Greedy w ε (.large x :: bs)
  | completed {xs : List α} {x : α} {bs : List (Block α)} :
      Pending w ε xs → 0 ≤ w x → w x ≤ ε → ε ≤ total w xs + w x →
      Greedy w ε bs → Greedy w ε (.completed xs x :: bs)
  | interrupted {xs : List α} {x : α} {bs : List (Block α)} :
      Pending w ε xs → xs ≠ [] → ε < w x →
      Greedy w ε bs → Greedy w ε (.tail xs :: .large x :: bs)
  | last {xs : List α} : Pending w ε xs → xs ≠ [] → Greedy w ε [.tail xs]

private theorem continuePartition (hε : 0 < ε) (xs : List α)
    (hw : ∀ x ∈ xs, 0 ≤ w x) (acc : List α) (hp : Pending w ε acc) :
    ∃ bs, unpack bs = acc ++ xs ∧ Greedy w ε bs := by
  have h0 : Pending w ε [] := by simp [Pending, hε]
  induction xs generalizing acc with
  | nil =>
      by_cases he : acc = []
      · exact ⟨[], by simp [unpack, he], .nil⟩
      · exact ⟨[.tail acc], by simp [unpack, Block.strips], .last hp he⟩
  | cons x xs ih =>
      have hn := hw x (by simp)
      have rest := ih (fun y hy => hw y (by simp [hy]))
      by_cases hl : ε < w x
      · obtain ⟨bs, heq, hg⟩ := rest [] h0
        by_cases he : acc = []
        · exact ⟨.large x :: bs, by simp [unpack, Block.strips, heq, he], .large hl hg⟩
        · exact ⟨.tail acc :: .large x :: bs, by simp [unpack, Block.strips, heq],
            .interrupted hp he hl hg⟩
      · have hs : w x ≤ ε := le_of_not_gt hl
        by_cases ht : total w acc + w x < ε
        · have hp' : Pending w ε (acc ++ [x]) := by
            refine ⟨?_, by simpa using ht⟩
            intro y hy
            rcases List.mem_append.mp hy with h | h
            · exact hp.1 y h
            · have : y = x := by simpa using h
              subst y
              exact ⟨hn, hs⟩
          obtain ⟨bs, heq, hg⟩ := rest (acc ++ [x]) hp'
          exact ⟨bs, by simpa [List.append_assoc] using heq, hg⟩
        · obtain ⟨bs, heq, hg⟩ := rest [] h0
          exact ⟨.completed acc x :: bs, by simp [unpack, Block.strips, heq],
            .completed hp hn hs (le_of_not_gt ht) hg⟩

/-- Greedy grouping exists even if some (or all) strip areas vanish. -/
theorem exists_greedy (hε : 0 < ε) (xs : List α) (hw : ∀ x ∈ xs, 0 ≤ w x) :
    ∃ bs, unpack bs = xs ∧ Greedy w ε bs :=
  continuePartition hε xs hw [] (by simp [Pending, hε])

/-- Only large strips and completed groups need to consume a whole threshold.
An unfinished group can be charged to the next large strip or to the end. -/
theorem Greedy.counts {bs : List (Block α)} (hg : Greedy w ε bs) :
    ((largeCount bs : ℝ) + completedCount bs) * ε ≤ total w (unpack bs) ∧
    tailCount bs ≤ largeCount bs + 1 := by
  induction hg with
  | nil => simp [largeCount, completedCount, tailCount, unpack]
  | large hl _ ih =>
      simp [largeCount, completedCount, tailCount, unpack, Block.strips]
      exact ⟨by linarith [ih.1], by omega⟩
  | completed _ _ _ he _ ih =>
      simp [largeCount, completedCount, tailCount, unpack, Block.strips]
      exact ⟨by linarith [ih.1], ih.2⟩
  | interrupted hp _ hl _ ih =>
      have hn := total_nonneg w _ (fun x hx => (hp.1 x hx).1)
      simp [largeCount, completedCount, tailCount, unpack, Block.strips]
      exact ⟨by linarith [ih.1], by omega⟩
  | last hp _ =>
      simpa [largeCount, completedCount, tailCount, unpack, Block.strips]
        using total_nonneg w _ (fun x hx => (hp.1 x hx).1)

/-- Conditions for the small-area two-cut argument. -/
def Small (w : α → ℝ) (ε : ℝ) (xs : List α) : Prop :=
  (∀ x ∈ xs, 0 ≤ w x ∧ w x ≤ ε) ∧ total w xs ≤ 2 * ε

theorem Pending.small {xs : List α} (hp : Pending w ε xs) (hε : 0 < ε) :
    Small w ε xs := ⟨hp.1, by linarith [hp.2]⟩

theorem Pending.small_append {xs : List α} {x : α} (hp : Pending w ε xs)
    (hn : 0 ≤ w x) (hx : w x ≤ ε) : Small w ε (xs ++ [x]) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    rcases List.mem_append.mp hy with h | h
    · exact hp.1 y h
    · have : y = x := by simpa using h
      subst y
      exact ⟨hn, hx⟩
  · simp only [total_append, total_cons, total_nil, add_zero]
    linarith [hp.2]

/-- At any width the full strip list has a greedy partition with at most
`M` large strips, `M` completed groups and `M+1` unfinished groups. -/
theorem bounded_grouping (xs : List α) (hε : 0 < ε) (hw : ∀ x ∈ xs, 0 ≤ w x)
    {M : ℝ} (hM : total w xs ≤ M * ε) :
    ∃ bs, unpack bs = xs ∧ Greedy w ε bs ∧
      (largeCount bs : ℝ) ≤ M ∧ (completedCount bs : ℝ) ≤ M ∧
      (tailCount bs : ℝ) ≤ M + 1 := by
  obtain ⟨bs, hs, hg⟩ := exists_greedy hε xs hw
  obtain ⟨hh, ht⟩ := hg.counts
  rw [hs] at hh
  have h := (mul_le_mul_iff_left₀ hε).mp (hh.trans hM)
  have h₁ : 0 ≤ (largeCount bs : ℝ) := Nat.cast_nonneg _
  have h₂ : 0 ≤ (completedCount bs : ℝ) := Nat.cast_nonneg _
  have h₃ : (tailCount bs : ℝ) ≤ (largeCount bs : ℝ) + 1 := by exact_mod_cast ht
  exact ⟨bs, hs, hg, by linarith, by linarith, by linarith⟩

variable {c : α → ℝ} {W V : ℝ}

/-- Local counting inputs. The interior estimate is needed only when both
end strips and at least one intervening strip are present. -/
structure LocalBounds (w c : α → ℝ) (ε W V : ℝ) (xs : List α) : Prop where
  single : ∀ x ∈ xs, c x ≤ W
  interior : ∀ (a b : α) (mid : List α), mid ≠ [] →
    (a :: (mid ++ [b])).IsInfix xs →
    Small w ε (a :: (mid ++ [b])) → total c mid ≤ 2 * V

theorem LocalBounds.small {xs ys : List α} (h : LocalBounds w c ε W V xs)
    (hW : 0 ≤ W) (hV : 0 ≤ V) (hy : ys.IsInfix xs) (hs : Small w ε ys) :
    total c ys ≤ 2 * W + 2 * V := by
  cases ys with
  | nil => simp only [total_nil]; linarith
  | cons a xs' =>
      have ha := h.single a (hy.subset (by simp))
      induction xs' using List.reverseRecOn with
      | nil => simp only [total_cons, total_nil, add_zero]; linarith
      | append_singleton mid b _ =>
          have hb := h.single b (hy.subset (by simp))
          have hm : total c mid ≤ 2 * V := by
            by_cases he : mid = []
            · simp [he, hV]
            · exact h.interior a b mid he hy hs
          simp only [total_cons, total_append, total_nil, add_zero]
          linarith

/-- Each large strip costs at most `W`. Each completed group and each
unfinished group costs at most `2W+2V`. -/
theorem Greedy.count_bound {xs : List α} {bs : List (Block α)}
    (hg : Greedy w ε bs) (hi : (unpack bs).IsInfix xs)
    (hε : 0 < ε) (hW : 0 ≤ W) (hV : 0 ≤ V) (h : LocalBounds w c ε W V xs) :
    total c (unpack bs) ≤
      largeCount bs * W + ((completedCount bs : ℝ) + tailCount bs) * (2 * W + 2 * V) := by
  induction hg with
  | nil => simp [unpack, largeCount, completedCount, tailCount]
  | @large x bs _ _ ih =>
      have hbs : (unpack bs).IsInfix xs := List.infix_append_right.trans hi
      have hx := h.single x (hi.subset (by simp [unpack, Block.strips]))
      simp [unpack, Block.strips, largeCount, completedCount, tailCount]
      linarith [ih hbs]
  | @completed ys x bs hp hn hx _ _ ih =>
      have hy : (ys ++ [x]).IsInfix xs := List.infix_append_left.trans hi
      have hbs : (unpack bs).IsInfix xs := List.infix_append_right.trans hi
      have hgroup := h.small hW hV hy (hp.small_append hn hx)
      simp [unpack, Block.strips, largeCount, completedCount, tailCount] at hgroup ⊢
      linarith [ih hbs]
  | @interrupted ys x bs hp _ _ _ ih =>
      have hy : ys.IsInfix xs := List.infix_append_left.trans hi
      have hs : ([x] ++ unpack bs).IsInfix xs := List.infix_append_right.trans hi
      have hbs : (unpack bs).IsInfix xs := List.infix_append_right.trans hs
      have hx := h.single x (hs.subset (by simp))
      have hgroup := h.small hW hV hy (hp.small hε)
      simp [unpack, Block.strips, largeCount, completedCount, tailCount]
      linarith [ih hbs]
  | @last ys hp _ =>
      have hy : ys.IsInfix xs := List.infix_append_left.trans hi
      simpa [unpack, Block.strips, largeCount, completedCount, tailCount] using
        h.small hW hV hy (hp.small hε)

/-- The combined count in §4.5 of the manuscript, including the possible terminal
partial strip. The bound is independent of the list length. -/
theorem uniform_strip_bound (xs : List α) (hε : 0 < ε) (hw : ∀ x ∈ xs, 0 ≤ w x)
    {M last : ℝ} (hM : total w xs ≤ M * ε) (hW : 0 ≤ W) (hV : 0 ≤ V)
    (hlast : last ≤ W) (h : LocalBounds w c ε W V xs) :
    total c xs + last ≤ (5 * M + 3) * W + (4 * M + 2) * V := by
  obtain ⟨bs, hs, hg, h₁, h₂, h₃⟩ := bounded_grouping xs hε hw hM
  have hi : (unpack bs).IsInfix xs := by simp [hs]
  have hc := hg.count_bound hi hε hW hV h
  rw [hs] at hc
  have hlarge := mul_le_mul_of_nonneg_right h₁ hW
  have hgroup := mul_le_mul_of_nonneg_right (add_le_add h₂ h₃)
    (show 0 ≤ 2 * W + 2 * V by linarith)
  linarith

end SharpLN.Strips
