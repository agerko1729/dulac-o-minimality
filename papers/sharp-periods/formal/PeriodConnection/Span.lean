module

public import PeriodConnection.Blocks
public import PeriodConnection.Space
public import PeriodConnection.Words

@[expose] public section

/-!
# Surjectivity at an explicit cutoff

If the diagonal row and weighted column vectors are in the
constant span, every vector of degree at most (m+q)d is in
the image with multiplier degree at most (m+q−1)d.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Connection

open scoped BigOperators

open Finset MvPolynomial


variable {m q d : ℕ} {τ : Type} [Fintype τ] {G : τ → Rows m q}

def basis (m : ℕ) (i : Fin q) : Rows m q := Pi.single i 1

theorem expand (v : Rows m q) : v = ∑ i, v i • basis m i := by
  funext j
  simp [basis, Pi.single_apply, mul_ite]

def layer (G : τ → Rows m q) (d : ℕ) : ℕ → Submodule ℝ (Rows m q)
  | 0 => ⊥
  | k+1 => image G ((m+k)*d)

theorem block_shift (j : Option (Fin m)) : Shift (layer G d) (block d j) := by
  rintro (_ | k) x hx
  · have he : x = 0 := hx
    simp [he]
  · apply image_mul hx
    have hh := block_degree d j
    rw [← Nat.add_assoc, Nat.succ_mul]
    omega

abbrev Labels (m q : ℕ) := Matrix (Fin q) (Option (Fin m)) ℝ

structure Diagonal (G : τ → Rows m q) (A : Labels m q) (d : ℕ) : Prop where
  position : GeneralPosition A
  row : ∀ i, (∑ j, A i j • block d j) • basis m i ∈ image G 0
  col : ∀ j, block d j • (∑ i, A i j • basis m i) ∈ image G 0

theorem Diagonal.seed {A : Labels m q} (h : Diagonal G A d)
    {b : Poly m} (hb : b.totalDegree ≤ m*d) :
    Links A (block d) (layer G d) 0 (fun i => b • basis m i) := by
  constructor
  · intro i
    rw [smul_comm]
    exact image_mul (h.row i) (by simpa using hb)
  · intro j
    rw [scaled, smul_comm]
    exact image_mul (h.col j) (by simpa using hb)

theorem Diagonal.monomial {A : Labels m q} (h : Diagonal G A d)
    (e : Power m ((m+q)*d)) (a : ℝ) (i : Fin q) :
    MvPolynomial.monomial e.val a • basis m i ∈ layer G d q := by
  obtain ⟨b, l, hb, hl, he⟩ := extract_blocks d q _ a e.prop
  have hh := word_mem h.position block_shift (h.seed hb) l (by simp [hl]) i
  rw [hl] at hh
  rwa [he, mul_comm, mul_smul]

theorem Diagonal.surjective {A : Labels m q} (h : Diagonal G A d)
    (v : Rows m q) (hv : ∀ i, (v i).totalDegree ≤ (m+q)*d) :
    v ∈ image G ((m+q-1)*d) := by
  have hh : v ∈ layer G d q := by
    rw [expand v]
    apply Submodule.sum_mem
    intro i _
    rw [← poly_rep v hv i, poly, Finset.sum_smul]
    exact Submodule.sum_mem _ (fun e _ => h.monomial e _ i)
  cases q with
  | zero =>
    have hz : v = 0 := hh
    rw [hz]; exact Submodule.zero_mem _
  | succ q => simpa [layer, ← Nat.add_assoc] using hh

end SharpPeriods.Connection
