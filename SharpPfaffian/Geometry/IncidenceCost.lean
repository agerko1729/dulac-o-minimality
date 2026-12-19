module

public import SharpPfaffian.Geometry.FiberLabels
public import SharpPfaffian.Smooth.Near

@[expose] public section

/-!
# First-order cost of a fiber incidence

Closure is taken after fixing the initial coordinates.
The repeated existential variables never include the
sizes of the input partition or the family.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Extension Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {n p F D : ℕ} {A : Assignment} {σ : Type} {S T : Set (RealSpace n)}

theorem vertical_test (hp : p ≤ n) (hn : n ≤ F) (hs : Cost A n S F D)
    (x : Fin p → σ) (z : Fin n → σ) :
    Test A F D (2+p) (fun w => w ∘ z ∈ vertical (front hp) S (w ∘ x)) :=
  (Test.atom hs hn z).both (Test.vecEq (z ∘ Fin.castLE hp) x)

theorem closure_vertical_test (hp : p ≤ n) (hn : n ≤ F) (hs : Cost A n S F D)
    (x : Fin p → σ) (z : Fin n → σ) :
    Test A F D (Test.nearWeight n (2+p)) (fun w => w ∘ z ∈ closure (vertical (front hp) S (w ∘ x))) := by
  have hv := (vertical_test hp hn hs (Sum.inl ∘ x) (Sum.inr : Fin n → σ ⊕ Fin n)).neg
  have ht := Test.near (P := fun w y => y ∉ vertical (front hp) S (w ∘ x)) z hv
  exact ht.neg.congr fun _ => mem_closure_iff_frequently.symm

def incidenceWeight (p n : ℕ) := 2+p+Test.nearWeight n (2+p)+n

theorem incidence_test (hp : p ≤ n) (hn : n ≤ F) (hs : Cost A n S F D) (ht : Cost A n T F D) :
    Test A F D (incidenceWeight p n) (fun x => x ∈ incidence hp S T) := by
  unfold incidenceWeight
  apply Test.existsVec
  exact (vertical_test hp hn hs Sum.inl Sum.inr).both (closure_vertical_test hp hn ht Sum.inl Sum.inr)

theorem incidence_cost (hp : p ≤ n) (hn : n ≤ F) (hs : Cost A n S F D) (ht : Cost A n T F D) :
    Cost A p (incidence hp S T) (16*(F+1)) ((D+1)*(16*(F+1))) := by
  have h := (incidence_test hp hn hs ht).cost
  have hF : F+p+incidenceWeight p n ≤ 16*(F+1) := by unfold incidenceWeight Test.nearWeight; omega
  exact h.enlarge hF (Nat.mul_le_mul_left _ (by omega))

end
end SharpLN.Triangular
