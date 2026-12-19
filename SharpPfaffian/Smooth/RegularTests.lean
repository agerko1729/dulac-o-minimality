module

public import SharpPfaffian.Smooth.ProjectionTests
public import SharpPfaffian.Smooth.Regular
import all SharpPfaffian.Smooth.ContactTest

@[expose] public section

/-!
# Uniform cost of smoothness and tangent predicates

Only the ambient dimension enters the weights. The derivative
is obtained from the coefficients of a supporting quadratic.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set SmoothSA Contact Filter

open scoped Topology

namespace Smooth

variable {m k F D : ℕ} {A : Assignment} {S : Set (RealSpace m)} {σ : Type}
variable (e : Fin k ↪ Fin m) (hS : Test A F D 2 (fun z => z ∈ S))

include hS

theorem support_test (i : Fin m) (s : ℝ) (x : Fin m → σ) (a : Fin k → σ) (c : σ) :
    Test A F D (weight m) (fun z => support S e i s (z ∘ x) (z ∘ a) (z c)) := by
  refine Test.mono (u := Test.nearWeight m (2+5)) ?_ (by unfold Test.nearWeight weight; omega)
  unfold support
  apply Test.near x
  let X : Fin m → σ ⊕ Fin m := Sum.inl ∘ x
  exact (hS.rename Sum.inr).implies
    (bound_test s (Sum.inl ∘ a) (X ∘ e) (Sum.inr ∘ e) (.inl c) (X i) (.inr i))

omit hS in
private theorem gradient_eq (x a p : Fin k → σ) (c : σ) :
    Test A F D (k*2) (fun z => gradient (z ∘ x) (z ∘ a) (z c) = z ∘ p) := by
  have hi (i : Fin k) : Test A F D 2
      (fun z => gradient (z ∘ x) (z ∘ a) (z c) i = z (p i)) :=
    Test.equal (gradient_expr x a c i) ((BExpr.var (p i)).mono (by decide))
  simpa only [Fintype.card_fin, funext_iff, Function.comp_apply] using Test.all hi

theorem coefficient_test (i : Fin m) (x : Fin m → σ) (p : Fin k → σ) :
    Test A F D (3*weight m) (fun z => coefficient S e i (z ∘ x) (z ∘ p)) := by
  have hk := arity_index e
  refine Test.mono (u := (weight m+1+k) + (weight m+k*2+1+k)) ?_ (by unfold weight; omega)
  let X : Fin m → (σ ⊕ Fin k) ⊕ Fin 1 := fun j => .inl (.inl (x j))
  let B : Fin k → (σ ⊕ Fin k) ⊕ Fin 1 := fun j => .inl (.inr j)
  let P : Fin k → (σ ⊕ Fin k) ⊕ Fin 1 := fun j => .inl (.inl (p j))
  let C : (σ ⊕ Fin k) ⊕ Fin 1 := .inr 0
  unfold coefficient
  apply Test.both
  · apply Test.existsVec
    apply Test.existsReal
    exact support_test e hS i (-1) X B C
  · apply Test.existsVec
    apply Test.existsReal
    exact (support_test e hS i 1 X B C).both (gradient_eq (X ∘ e) B P C)

theorem regularRow_test (i : Fin m) (x : Fin m → σ) :
    Test A F D (8*weight m) (fun z => regularRow S e i (z ∘ x)) := by
  have hk := arity_index e
  refine Test.mono (u := 3*weight m + (3 + Test.nearWeight m (2+(3*weight m+4+k)) + 1) + k)
    ?_ (by unfold Test.nearWeight weight; omega)
  unfold regularRow
  apply Test.existsVec
  apply Test.both (coefficient_test e hS i (Sum.inl ∘ x) Sum.inr)
  apply Test.forallReal
  apply Test.implies (Test.pos (.inr 0 : (σ ⊕ Fin k) ⊕ Fin 1))
  apply Test.near (fun j => Sum.inl (Sum.inl (x j)))
  apply Test.implies (hS.rename (Sum.inr : Fin m → ((σ ⊕ Fin k) ⊕ Fin 1) ⊕ Fin m))
  apply Test.forallVec
  let Y : Fin m → (((σ ⊕ Fin k) ⊕ Fin 1) ⊕ Fin m) ⊕ Fin k := fun j => .inl (.inr j)
  let P : Fin k → (((σ ⊕ Fin k) ⊕ Fin 1) ⊕ Fin m) ⊕ Fin k :=
    fun j => .inl (.inl (.inl (.inr j)))
  exact (coefficient_test e hS i Y Sum.inr).implies (radius_test P Sum.inr (.inl (.inl (.inr 0))))

def sheetWeight (m : ℕ) := 512*(m+1)^2

theorem regular_test (x : Fin m → σ) :
    Test A F D (sheetWeight m) (fun z => z ∘ x ∈ regular S e) := by
  have hh := (opens_test e hS x).both ((single_test e hS x).both
    (Test.all (fun i => regularRow_test e hS i x)))
  exact hh.mono (by rw [Fintype.card_fin]; unfold weight sheetWeight; nlinarith)

end Smooth

end SharpLN.Extension
