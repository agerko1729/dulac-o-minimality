module

public import PeriodConnection.Independence
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

/-!
# Choosing one matrix with all minors nonzero

Each minor, in either ordering, is a nonzero polynomial. Choose
one joint specialization of their product over the infinite field.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Connection

open scoped BigOperators

open Finset


variable {ι κ σ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private abbrev Key (ι κ : Type) := Σ s : Finset ι, s ↪ κ

private def matrix (c : ι × κ ↪ σ) (x : σ → ℝ) : Matrix ι κ ℝ :=
  fun i j => x (c (i,j))

private def minor (c : ι × κ ↪ σ) (k : Key ι κ) : MvPolynomial σ ℝ :=
  Matrix.det (Matrix.of fun (i j : k.1) => MvPolynomial.X (c (i.val, k.2 j)))

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
private theorem minor_eval (c : ι × κ ↪ σ) (k : Key ι κ) (x : σ → ℝ) :
    MvPolynomial.eval x (minor c k) =
      ((matrix c x).submatrix (fun z : k.1 => z.val) k.2).det := by
  rw [minor, RingHom.map_det]
  congr 1
  ext i j
  simp [matrix, Matrix.submatrix]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
private theorem minor_ne (c : ι × κ ↪ σ) (k : Key ι κ) : minor c k ≠ 0 := by
  classical
  let x : σ → ℝ := fun u => if ∃ i : k.1, u = c (i.val, k.2 i) then 1 else 0
  have he : (matrix c x).submatrix (fun z : k.1 => z.val) k.2 = 1 := by
    ext i j
    have hi : (∃ t : k.1, c (i.val,k.2 j) = c (t.val,k.2 t)) ↔ i = j := by
      constructor
      · rintro ⟨t, ht⟩
        obtain ⟨a, b⟩ := Prod.mk.inj (c.injective ht)
        exact (Subtype.ext a).trans (k.2.injective b).symm
      · rintro rfl
        exact ⟨i, rfl⟩
    simp only [Matrix.submatrix_apply, matrix, x, hi, Matrix.one_apply]
  intro hz
  have h := minor_eval c k x
  rw [hz, map_zero, he, Matrix.det_one] at h
  exact zero_ne_one h

omit [DecidableEq κ] in
private theorem simultaneous (c : ι × κ ↪ σ) :
    ∃ p : MvPolynomial σ ℝ, p ≠ 0 ∧ ∀ x, MvPolynomial.eval x p ≠ 0 → Minors (matrix c x) := by
  classical
  let _ : Fintype (Key ι κ) := Fintype.ofFinite _
  refine ⟨∏ k, minor c k, Finset.prod_ne_zero_iff.mpr (fun k _ => minor_ne c k), ?_⟩
  intro x hx s f
  rw [map_prod] at hx
  have h := Finset.prod_ne_zero_iff.mp hx ⟨s, f⟩ (mem_univ _)
  rwa [minor_eval] at h

theorem exists_general_position : ∃ A : Matrix ι κ ℝ, GeneralPosition A := by
  classical
  let c := Function.Embedding.refl (ι × κ)
  let d := (Equiv.prodComm κ ι).toEmbedding
  obtain ⟨p, hp, he⟩ := simultaneous c
  obtain ⟨q, hq, hf⟩ := simultaneous d
  have hx : ∃ x, MvPolynomial.eval x (p*q) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero hp hq (MvPolynomial.funext fun x => by simpa using h x)
  obtain ⟨x, hx⟩ := hx
  rw [map_mul, mul_ne_zero_iff] at hx
  exact ⟨matrix c x, he x hx.1, hf x hx.2⟩

end SharpPeriods.Connection
