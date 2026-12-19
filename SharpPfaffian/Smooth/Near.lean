module

public import SharpPfaffian.Smooth.ContactTest

@[expose] public section

/-!
# Neighborhood tests with a dimension-dependent format

A neighborhood is quantified by one positive squared Euclidean
radius. These rules allow proofs to use topological statements
while assigning a first-order cost to each occurrence.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set Contact SmoothSA Filter


open scoped Topology

namespace Test

variable {A : Assignment} {F D u n : ℕ} {σ : Type}

theorem pos (r : σ) : Test A F D 3 (fun z => 0 < z r) :=
  Test.lt (BExpr.const 0) (BExpr.var r)

theorem vecEq (x y : Fin n → σ) : Test A F D n (fun z => z ∘ x = z ∘ y) := by
  have he (i : Fin n) : Test A F D 1 (fun z => z (x i) = z (y i)) :=
    equal (BExpr.var (x i)) (BExpr.var (y i))
  simpa only [Fintype.card_fin, mul_one, funext_iff, Function.comp_apply] using Test.all he

def nearWeight (n u : ℕ) := 3 + (4 + u + n) + 1

theorem near {P : (σ → ℝ) → RealSpace n → Prop} (x : Fin n → σ)
    (h : Test A F D u (fun z : σ ⊕ Fin n → ℝ => P (z ∘ Sum.inl) (z ∘ Sum.inr))) :
    Test A F D (nearWeight n u) (fun z => ∀ᶠ y in 𝓝 (z ∘ x), P z y) := by
  simp only [eventually_radius]
  unfold nearWeight
  apply existsReal
  apply both (pos (.inr 0 : σ ⊕ Fin 1))
  apply forallVec
  let X : Fin n → (σ ⊕ Fin 1) ⊕ Fin n := fun i => .inl (.inl (x i))
  let e : σ ⊕ Fin n → (σ ⊕ Fin 1) ⊕ Fin n := Sum.elim (fun j => .inl (.inl j)) Sum.inr
  exact (radius_test X Sum.inr (.inl (.inr 0))).implies (h.rename e)

theorem interior_test {S : Set (RealSpace n)}
    (h : Test A F D u (fun x => x ∈ S)) : Test A F D (nearWeight n u) (fun x => x ∈ interior S) := by
  apply (near (P := fun _ y => y ∈ S) id (h.rename Sum.inr)).congr
  intro x
  exact mem_interior_iff_mem_nhds.symm

end Test

variable {A : Assignment} {n k : ℕ} {S T : Set (RealSpace n)}

theorem expressible_inter (h : Expressible A S) (ht : Expressible A T) :
    Expressible A (S ∩ T) := by
  obtain ⟨_, _, hs⟩ := h
  obtain ⟨_, _, ht⟩ := ht
  exact ⟨_, _, hs.inter ht⟩

theorem expressible_all {ι : Type} [Fintype ι] (B : ι → Set (RealSpace n))
    (h : ∀ i, Expressible A (B i)) : Expressible A {x | ∀ i, x ∈ B i} := by
  classical
  have aux (s : Finset ι) : Expressible A {x | ∀ i ∈ s, x ∈ B i} := by
    induction s using Finset.induction_on with
    | empty =>
      have hx := (Test.const (A := A) (F := 0) (D := 0) (σ := Fin n) True).cost
      simpa using (show Expressible A {x : RealSpace n | True} from ⟨_, _, hx⟩)
    | insert i s _ ih =>
      simp only [Finset.forall_mem_insert]
      exact expressible_inter (h i) ih
  simpa using aux Finset.univ

variable {L : Assignment} {H : ℕ → ℕ}

theorem Sharp.interior (h : Sharp L A H) (hs : Expressible A S) : Expressible A (interior S) := by
  obtain ⟨_, _, hx⟩ := hs
  exact ⟨_, _, (Test.interior_test (Test.atom hx (h.arity _ _ _ _ hx) id)).cost⟩

theorem Sharp.image (h : Sharp L A H) (hs : Expressible A S) (e : Fin k → Fin n) :
    Expressible A ((fun x => x ∘ e) '' S) := by
  obtain ⟨_, _, hx⟩ := hs
  exact ⟨_, _, Formula.image_cost hx (h.arity _ _ _ _ hx) e⟩

theorem Sharp.preimage (h : Sharp L A H) (hs : Expressible A S) (e : Fin n → Fin k) :
    Expressible A ((fun x => x ∘ e) ⁻¹' S) := by
  obtain ⟨_, _, hx⟩ := hs
  exact ⟨_, _, (Test.atom hx (h.arity _ _ _ _ hx) e).cost⟩

end SharpLN.Extension
