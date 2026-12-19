module

public import PeriodVolumes.Polynomial
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# Interpolation on arbitrary slot sets

Point evaluations span the dual of a finite-dimensional
space of restricted functions. Thus a single finite set of
nodes works for all the polynomials of a given degree, even
on a lower-dimensional or empty slot set.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory Volumes MvPolynomial Module

namespace Polynomial

variable {a d : ℕ} {W : Set (RealSpace a)}

/-- Representation is required only on the given set. -/
def On (W : Set (RealSpace a)) (f : RealSpace a → ℝ) (d : ℕ) : Prop :=
  ∃ g, Rep g d ∧ EqOn g f W

def restrict (W : Set (RealSpace a)) (d : ℕ) :
    restrictTotalDegree (Fin a) ℝ d →ₗ[ℝ] (W → ℝ) where
  toFun p t := eval t.val p.val
  map_add' p q := by ext; simp
  map_smul' c p := by ext; simp

theorem on_iff {f : RealSpace a → ℝ} :
    On W f d ↔ (fun t : W => f t) ∈ (restrict W d).range := by
  constructor
  · rintro ⟨g,⟨p,hp,he⟩,hg⟩
    exact ⟨⟨p,(mem_restrictTotalDegree _ _ _).mpr hp⟩,funext fun t => (he _).trans (hg t.2)⟩
  · rintro ⟨⟨p,hp⟩,he⟩
    exact ⟨_,⟨p,(mem_restrictTotalDegree _ _ _).mp hp,fun _ => rfl⟩,
      fun t ht => congrFun he ⟨t,ht⟩⟩

/-- Lagrange interpolation on a possibly singular slot set. -/
structure Interpolation (W : Set (RealSpace a)) (d : ℕ) where
  Index : Type
  [finite : Fintype Index]
  node : Index → W
  weight : Index → RealSpace a → ℝ
  degree : ∀ i, Rep (weight i) d
  expand : ∀ {f : RealSpace a → ℝ}, On W f d →
    ∀ t ∈ W, f t = ∑ i, weight i t * f (node i)

attribute [instance] Interpolation.finite

private def point (W : Set (RealSpace a)) (d : ℕ) (t : W) :
    Dual ℝ (restrict W d).range :=
  (LinearMap.proj t).comp (restrict W d).range.subtype

private theorem spans (W : Set (RealSpace a)) (d : ℕ) :
    ⊤ ≤ Submodule.span ℝ (range (point W d)) := by
  apply le_of_eq
  symm
  apply Submodule.span_eq_top_of_ne_zero
  intro f hf
  by_contra! h
  apply hf
  ext t
  exact h (point W d t) ⟨t,rfl⟩

private theorem interpolation_of_basis {ι : Type} [Fintype ι]
    (b : Basis ι ℝ (Dual ℝ (restrict W d).range)) (hb : range b ⊆ range (point W d)) :
    Nonempty (Interpolation W d) := by
  let S := (restrict W d).range
  choose node hnode using fun i => hb ⟨i,rfl⟩
  let u (i : ι) : S := (evalEquiv ℝ S).symm (b.coord i)
  choose p hp using fun i => (u i).property
  let g (i : ι) (t : RealSpace a) := eval t (p i).val
  have hg (i : ι) : Rep (g i) d :=
    ⟨(p i).val,(mem_restrictTotalDegree _ _ _).mp (p i).property,fun _ => rfl⟩
  have he (i : ι) (t : W) : g i t = b.repr (point W d t) i := by
    have he' : g i t = point W d t (u i) := congrFun (hp i) t
    rw [he']
    exact apply_evalEquiv_symm_apply ℝ S _ _
  refine ⟨⟨ι,node,g,hg,?_⟩⟩
  intro f hf t ht
  let v : S := ⟨fun t => f t,on_iff.mp hf⟩
  let y : W := ⟨t,ht⟩
  have hx := DFunLike.congr_fun (b.sum_repr (point W d y)).symm v
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,← hnode,← he] at hx
  exact hx

theorem interpolation (W : Set (RealSpace a)) (d : ℕ) : Nonempty (Interpolation W d) := by
  let b := Basis.ofSpan (spans W d)
  let _ := FiniteDimensional.fintypeBasisIndex b
  exact interpolation_of_basis b (Basis.ofSpan_subset _)

end Polynomial

end SharpPeriods.Cycles
