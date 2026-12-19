module

public import PeriodRoots.Projectors
public import PeriodDlog.Forms

@[expose] public section

/-!
# Configuration of moving roots with a leading coefficient

The last affine variable is the product of the leading
coefficients. The diagonal of the ordered pair list records
the individual roots. It contributes no differential term.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Roots

open scoped BigOperators

open SharpLN.LN SharpPeriods.Exponential Finset Matrix Set

variable {r : ℕ}

abbrev tests (r : ℕ) := r*r+1+1

def head (r : ℕ) : Fin (tests r) := (Fin.last (r*r)).castSucc

def ref (r : ℕ) : Fin (tests r) := Fin.last (r*r+1)

def pair (i j : Fin r) : Fin (tests r) := (finProdFinEquiv (i,j)).castSucc.castSucc

def pairRow (i j : Fin r) : Space (r+1+1) :=
  if i = j then Pi.single i.castSucc.castSucc 1
    else Pi.single i.castSucc.castSucc 1 - Pi.single j.castSucc.castSucc 1

def table (r : ℕ) : Matrix (Fin (tests r)) (Fin (r+1+1)) ℂ :=
  Matrix.of (Fin.snoc (Fin.snoc (fun k : Fin (r*r) =>
    pairRow (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    (Pi.single (Fin.last r).castSucc 1)) (Pi.single (Fin.last (r+1)) 1))

theorem head_row : table r (head r) = Pi.single (Fin.last r).castSucc 1 := by
  funext a
  simp only [table,Matrix.of_apply,head,Fin.snoc_castSucc,Fin.snoc_last]

theorem ref_row : table r (ref r) = Pi.single (Fin.last (r+1)) 1 := by
  funext a
  simp only [table,Matrix.of_apply,ref,Fin.snoc_last]

theorem pair_row (i j : Fin r) : table r (pair i j) = pairRow i j := by
  funext a
  simp only [table,Matrix.of_apply,pair,Fin.snoc_castSucc,Equiv.symm_apply_apply]

theorem ref_apply (v : Space (r+1+1)) : (table r *ᵥ v) (ref r) = v (Fin.last (r+1)) := by
  simp [mulVec,ref_row]

theorem head_apply (v : Space (r+1+1)) : (table r *ᵥ v) (head r) = v (Fin.last r).castSucc := by
  simp [mulVec,head_row]

theorem pair_apply (v : Space (r+1+1)) (i j : Fin r) :
    (table r *ᵥ v) (pair i j) = if i = j then v i.castSucc.castSucc
      else v i.castSucc.castSucc - v j.castSucc.castSucc := by
  rw [mulVec,pair_row,pairRow]
  split
  · simp
  · rw [sub_dotProduct]; simp

def forms (r : ℕ) : Dlog.Forms (r+1) (tests r) where
  linear := table r
  reference := ref r
  anchor := ref_apply
  faithful := by
    intro x y h
    funext a
    refine Fin.lastCases ?_ (fun k => ?_) a
    · simpa only [ref_apply] using congrFun h (ref r)
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simpa only [head_apply] using congrFun h (head r)
    simpa only [pair_apply,ite_true] using congrFun h (pair j j)

theorem test_cases {P : Fin (tests r) → Prop} (h₁ : P (ref r)) (h₂ : P (head r))
    (h₃ : ∀ i j, P (pair i j)) (k : Fin (tests r)) : P k := by
  refine Fin.lastCases h₁ (fun t => Fin.lastCases h₂ (fun u => ?_) t) k
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective u
  exact h₃ i j

theorem test_sum {E : Type*} [AddCommMonoid E] (f : Fin (tests r) → E) :
    ∑ k, f k = (∑ i, ∑ j, f (pair i j)) + f (head r) + f (ref r) := by
  unfold tests at f ⊢
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  congr 2
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  rfl

end SharpPeriods.Roots
