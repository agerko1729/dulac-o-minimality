module

public import SharpLN.FramePullbacks

/-!
# Composition of charts and multiplication of frame matrices

Composition has the same format cost as pullback of a chain.
In particular, polynomial multiplier degrees add.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular.FrameChart

noncomputable section

open MvPolynomial SharpLN.Polynomial

variable {ι κ η : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {A : Product ι} {E : Product κ} {l u : ℝ} {B m k p : ℕ}
  {S : Set (η → ℂ)} {v : (η → ℂ) → η → ℂ}
  (T : FrameChart A l (E.P u) E.frame p B) (U : FrameChart E u S v m k)

def matrix (i : ι) (j : η) : Poly ι (p + m) :=
  ∑ a, subst left (T.multiplier i a) * subst T.right (U.multiplier a j)

theorem matrix_degree (i : ι) (j : η) : (T.matrix U i j).totalDegree ≤ B + k := by
  apply totalDegree_finsetSum_le
  intro a _
  exact (totalDegree_mul _ _).trans (add_le_add ((degree_subst_le _ _).trans (T.degree_le _ _))
    ((degree_subst_le _ _).trans (U.degree_le _ _)))

theorem matrix_norm (i : ι) (j : η) : norm₁ (T.matrix U i j) ≤ k * ((B : ℝ) * k) := by
  unfold matrix
  refine (norm₁_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _a : κ, (B : ℝ) * k := Finset.sum_le_sum fun a _ =>
      (norm₁_mul_le _ _).trans (mul_le_mul ((norm_subst_le _ _).trans (T.norm_le i a))
        ((norm_subst_le _ _).trans (U.norm_le a j)) (norm₁_nonneg _) (Nat.cast_nonneg _))
    _ = Fintype.card κ * ((B : ℝ) * k) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr U.chain.dim_le)
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Apply `T` first. -/
def thenMap : FrameChart A l S v (p + m) (format B k) where
  chain := T.pull U.chain.framed
  map := U.map ∘ T.map
  coord j := Fin.natAdd p (U.coord j)
  entry z j := by simp [pull, entries, Chain.framed, U.entry]
  into := U.into.comp T.into
  multiplier := T.matrix U
  degree_le i j := (T.matrix_degree U i j).trans (format_bounds _ _).1
  norm_le i j := (T.matrix_norm U i j).trans (by exact_mod_cast (format_bounds B k).2)
  frame_eq z hz i j := by
    have hd := frame_comp (T.diff hz) (differentiableAt_pi.mp (U.diff (T.into hz)) j)
      i (fun a => onGraph (T.multiplier i a) T.chain.val z) (E.frame (T.map z)) (T.frame_eq z hz i)
    refine hd.trans ?_
    simp only [matrix, onGraph, map_sum, map_mul, Finset.sum_mul, Function.comp_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [mul_assoc]
    exact congrArg₂ (· * ·) (T.eval_left U.chain.framed _ _).symm
      ((U.frame_eq _ (T.into hz) a j).trans (congrArg (· * _) (T.eval_right U.chain.framed _ _).symm))

variable {n : ℕ} {C : LN.Cell n} (P : FrameChart A l C.domain C.frame p B)
  (F : LN.Fiber n)

/-- Reuse an already represented last coordinate. -/
def snoc (q : Fin p) (r : ι → Poly ι p) (hd : ∀ i, (r i).totalDegree ≤ B)
    (hn : ∀ i, norm₁ (r i) ≤ B)
    (hc : ∀ z ∈ A.P l, F.contains (P.map z) (P.chain.val z q))
    (he : ∀ z ∈ A.P l, ∀ i, A.D i (fun t => P.chain.val t q) z =
      onGraph (r i) P.chain.val z * F.weight (P.chain.val z q)) :
    FrameChart A l (C.snoc F).domain (C.snoc F).frame p B where
  chain := P.chain
  map z := Fin.snoc (P.map z) (P.chain.val z q)
  coord := Fin.snoc P.coord q
  entry z j := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp
    · simp [P.entry]
  into z hz := by
    simp only [LN.Cell.domain, Set.mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
    exact ⟨P.into hz, hc z hz⟩
  multiplier i := Fin.snoc (P.multiplier i) (r i)
  degree_le i j := by
    refine Fin.lastCases ?_ (fun a => ?_) j
    · simpa using hd i
    · simpa using P.degree_le i a
  norm_le i j := by
    refine Fin.lastCases ?_ (fun a => ?_) j
    · simpa using hn i
    · simpa using P.norm_le i a
  frame_eq z hz i j := by
    refine Fin.lastCases ?_ (fun a => ?_) j
    · simpa [LN.Cell.frame] using he z hz i
    · simpa [LN.Cell.frame] using P.frame_eq z hz i a

end

end SharpLN.Annular.FrameChart
