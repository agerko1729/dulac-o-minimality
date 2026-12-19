module

public import PeriodGeometry.NilModel
public import PeriodNil.Reduction

@[expose] public section

/-!
# Stable models containing any finite set of rational functions
-/

namespace SharpPeriods.Nil

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Finite differential subrings of a rational function field
-/

section Saturated

open Horizontal.Principal SharpPeriods.Lattice Boxes

variable {n : ℕ}

def pos (i : Fin n) : FunctionField n := algebraMap (CPoly n) (FunctionField n) (MvPolynomial.X i)

@[simp] theorem diff_pos (i j : Fin n) : ordinary.diff i (pos j) = if i=j then 1 else 0 := by
  by_cases h : i = j <;> simp [pos,ordinary_map,MvPolynomial.pderiv_X,h,eq_comm]

@[simp] theorem diff_const (i : Fin n) (a : ℂ) : ordinary.diff i (coefficients a) = 0 := by
  simp [ordinary_map,coefficients]

theorem pos_independent :
    letI := (coefficients (n := n)).toAlgebra
    AlgebraicIndependent ℂ (pos (n := n)) := by
  let _ := (coefficients (n := n)).toAlgebra
  let g : CPoly n →ₐ[ℂ] FunctionField n :=
    { (algebraMap (CPoly n) (FunctionField n)) with commutes' := fun _ => rfl }
  exact (MvPolynomial.algebraicIndependent_X _ ℂ).map' (f := g) (IsFractionRing.injective _ _)

namespace Generate

variable {F I : Type} [Field F] (D : Calculus F I)

abbrev close (s : Finset F) := Subring.closure (s : Set F)

def Stable (S : Subring F) := ∀ i, MapsTo (D.diff i) S S

theorem closure (s : Finset F) (h : ∀ i, ∀ x ∈ s, D.diff i x ∈ close s) : Stable D (close s) := by
  intro i x hx
  induction hx using Subring.closure_induction with
  | mem x hx => exact h i x hx
  | zero => rw [map_zero]; exact (close s).zero_mem
  | one => rw [D.one]; exact (close s).zero_mem
  | add a b _ _ ha hb => rw [map_add]; exact (close s).add_mem ha hb
  | neg a _ ha => rw [map_neg]; exact (close s).neg_mem ha
  | mul a b h₁ h₂ ha hb =>
    rw [D.product]
    exact (close s).add_mem ((close s).mul_mem ha h₂) ((close s).mul_mem h₁ hb)

theorem join {s t : Finset F} (hs : Stable D (close s)) (ht : Stable D (close t)) :
    ∃ u : Finset F, close s ≤ close u ∧ close t ≤ close u ∧ Stable D (close u) := by
  classical
  let u := s ∪ t
  have h₁ : close s ≤ close u := Subring.closure_mono Finset.subset_union_left
  have h₂ : close t ≤ close u := Subring.closure_mono Finset.subset_union_right
  refine ⟨u,h₁,h₂,closure D u ?_⟩
  intro i x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact h₁ (hs i (Subring.subset_closure hx))
  exact h₂ (ht i (Subring.subset_closure hx))

def Reach (x : F) := ∃ s : Finset F, Stable D (close s) ∧ x ∈ close s

theorem single {x : F} (h : ∀ i, D.diff i x = 0 ∨ D.diff i x = 1) : Reach D x := by
  refine ⟨{x},closure D {x} ?_,Subring.subset_closure (Finset.mem_singleton_self _)⟩
  intro i y hy
  rw [Finset.mem_singleton.mp hy]
  rcases h i with h | h <;> rw [h] <;> first | exact (close _).zero_mem | exact (close _).one_mem

variable {D} {x y : F}

theorem Reach.add (a : Reach D x) (b : Reach D y) : Reach D (x+y) := by
  obtain ⟨_,hs,hx⟩ := a
  obtain ⟨_,ht,hy⟩ := b
  obtain ⟨u,h₁,h₂,hu⟩ := join D hs ht
  exact ⟨u,hu,(close u).add_mem (h₁ hx) (h₂ hy)⟩

theorem Reach.mul (a : Reach D x) (b : Reach D y) : Reach D (x*y) := by
  obtain ⟨_,hs,hx⟩ := a
  obtain ⟨_,ht,hy⟩ := b
  obtain ⟨u,h₁,h₂,hu⟩ := join D hs ht
  exact ⟨u,hu,(close u).mul_mem (h₁ hx) (h₂ hy)⟩

theorem Reach.inv (a : Reach D x) : Reach D x⁻¹ := by
  classical
  obtain ⟨s,hs,hx⟩ := a
  by_cases hz : x = 0
  · rw [hz,inv_zero]; exact ⟨s,hs,(close s).zero_mem⟩
  let u := insert x⁻¹ s
  have h₁ : close s ≤ close u := Subring.closure_mono (Finset.subset_insert ..)
  have hu : x⁻¹ ∈ close u := Subring.subset_closure (Finset.mem_insert_self ..)
  refine ⟨u,closure D u ?_,hu⟩
  intro i y hy
  rcases Finset.mem_insert.mp hy with rfl | hy
  · have he : D.diff i x⁻¹ = -D.diff i x * (x⁻¹)^2 := by
      rw [← one_div,D.quotient i 1 x hz,D.one,zero_mul,one_mul,zero_sub,div_eq_mul_inv,one_div,inv_pow]
    rw [he]
    exact (close u).mul_mem ((close u).neg_mem (h₁ (hs i hx))) ((close u).pow_mem hu 2)
  exact h₁ (hs i (Subring.subset_closure hy))

end Generate

end Saturated

/-!
## Stable models containing any finite set of rational functions
-/

section StableList

open Horizontal.Principal SharpPeriods.Lattice Boxes Generate

variable {n : ℕ}

theorem reach_var (j : Fin n) : Reach ordinary (pos j) :=
  single ordinary fun i => by by_cases h : i = j <;> simp [h]

theorem reach_poly (q : CPoly n) : Reach ordinary (algebraMap (CPoly n) (FunctionField n) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => exact single ordinary fun i => .inl (diff_const i a)
  | add a b ha hb => rw [map_add]; exact ha.add hb
  | mul_X a j ha => rw [map_mul]; exact ha.mul (reach_var j)

theorem reach (x : FunctionField n) : Reach ordinary x := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (CPoly n) x
  rw [div_eq_mul_inv]
  exact (reach_poly a).mul (reach_poly b).inv

theorem model (s : Finset (FunctionField n)) :
    ∃ t : Finset (FunctionField n), Stable ordinary (close t) ∧ (s : Set (FunctionField n)) ⊆ close t := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨∅,Generate.closure ordinary ∅ (by simp),by simp⟩
  | insert x s _ ih =>
    obtain ⟨t,ht,hs⟩ := ih
    obtain ⟨w,hw,hx⟩ := reach x
    obtain ⟨v,h₁,h₂,hv⟩ := join ordinary ht hw
    refine ⟨v,hv,fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact h₂ hx
    exact h₁ (hs hy)

end StableList

end
end SharpPeriods.Nil
