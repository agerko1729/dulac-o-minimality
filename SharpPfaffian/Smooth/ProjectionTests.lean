module

public import SharpPfaffian.Smooth.Near
public import SharpPfaffian.Smooth.Sheets

@[expose] public section

/-!
# Cost of the local projection tests

The widths of the auxiliary tuples are bounded by the ambient
dimension. These estimates make no queries to the cell or
component bounds of the base.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set SmoothSA Contact Filter

open scoped Topology

namespace Smooth

variable {m k F D : ℕ} {A : Assignment} {S : Set (RealSpace m)} {σ : Type}

theorem arity_index (e : Fin k ↪ Fin m) : k ≤ m := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective

private theorem opens_iff (e : Fin k ↪ Fin m) (x : RealSpace m) :
    Opens S e x ↔ ∀ r : ℝ, 0 < r → ∀ᶠ y in 𝓝 (project e x),
      ∃ z, z ∈ S ∧ radius x z < r ∧ project e z = y := by
  constructor
  · intro h r hr
    have ht : ∀ᶠ z in 𝓝 x, radius x z < r := eventually_radius.mpr ⟨r, hr, fun _ hz => hz⟩
    filter_upwards [h _ ht] with y hy
    obtain ⟨z, ⟨hz, hS⟩, he⟩ := hy
    exact ⟨z, hS, hz, he⟩
  · intro h V hV
    obtain ⟨r, hr, ht⟩ := eventually_radius.mp hV
    filter_upwards [h r hr] with y hy
    obtain ⟨z, hz, hz', he⟩ := hy
    exact ⟨z, ⟨ht z hz', hz⟩, he⟩

private theorem single_iff (e : Fin k ↪ Fin m) (x : RealSpace m) :
    Single S e x ↔ ∃ r : ℝ, 0 < r ∧ ∀ y z, y ∈ S → z ∈ S → radius x y < r →
      radius x z < r → project e y = project e z → y = z := by
  constructor
  · rintro ⟨V, hv, hi⟩
    obtain ⟨r, hr, hh⟩ := eventually_radius.mp hv
    exact ⟨r, hr, fun y z hy hz hy' hz' => hi ⟨hh y hy', hy⟩ ⟨hh z hz', hz⟩⟩
  · rintro ⟨r, hr, hh⟩
    exact ⟨{z | radius x z < r}, eventually_radius.mpr ⟨r, hr, fun _ hz => hz⟩,
      fun y hy z hz => hh y z hy.2 hz.2 hy.1 hz.1⟩

def weight (m : ℕ) := 32*(m+1)

theorem opens_test (e : Fin k ↪ Fin m) (hS : Test A F D 2 (fun z => z ∈ S)) (x : Fin m → σ) :
    Test A F D (weight m) (fun z => Opens S e (z ∘ x)) := by
  have hk := arity_index e
  refine Test.mono (u := 3 + Test.nearWeight k (2+(4+k)+m) + 1) ?_
    (by unfold Test.nearWeight weight; omega)
  simp only [opens_iff]
  apply Test.forallReal
  apply Test.implies (Test.pos (.inr 0 : σ ⊕ Fin 1))
  apply Test.near (fun j : Fin k => Sum.inl (x (e j)))
  apply Test.existsVec
  let X : Fin m → ((σ ⊕ Fin 1) ⊕ Fin k) ⊕ Fin m := fun i => .inl (.inl (.inl (x i)))
  let R : ((σ ⊕ Fin 1) ⊕ Fin k) ⊕ Fin m := .inl (.inl (.inr 0))
  let Y : Fin k → ((σ ⊕ Fin 1) ⊕ Fin k) ⊕ Fin m := fun j => .inl (.inr j)
  exact (hS.rename Sum.inr).both ((radius_test X Sum.inr R).both (Test.vecEq (Sum.inr ∘ e) Y))

theorem single_test (e : Fin k ↪ Fin m) (hS : Test A F D 2 (fun z => z ∈ S)) (x : Fin m → σ) :
    Test A F D (weight m) (fun z => Single S e (z ∘ x)) := by
  have hk := arity_index e
  refine Test.mono (u := 3 + (2+(2+(4+(4+(k+m))))+m+m) + 1) ?_ (by unfold weight; omega)
  simp only [single_iff]
  apply Test.existsReal
  apply Test.both (Test.pos (.inr 0 : σ ⊕ Fin 1))
  apply Test.forallVec
  apply Test.forallVec
  let X : Fin m → ((σ ⊕ Fin 1) ⊕ Fin m) ⊕ Fin m := fun i => .inl (.inl (.inl (x i)))
  let R : ((σ ⊕ Fin 1) ⊕ Fin m) ⊕ Fin m := .inl (.inl (.inr 0))
  let Y : Fin m → ((σ ⊕ Fin 1) ⊕ Fin m) ⊕ Fin m := fun j => .inl (.inr j)
  let Z : Fin m → ((σ ⊕ Fin 1) ⊕ Fin m) ⊕ Fin m := Sum.inr
  exact (hS.rename Y).implies ((hS.rename Z).implies ((radius_test X Y R).implies
    ((radius_test X Z R).implies ((Test.vecEq (Y ∘ e) (Z ∘ e)).implies (Test.vecEq Y Z)))))

end Smooth

end SharpLN.Extension
