module

public import PeriodCycles.Stars

@[expose] public section

/-!
# The carrier of the approximation homotopy

Each image point belongs to a face already met by the
simplex. Hence both maps preserve every subcomplex
containing the simplex, simultaneously.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open CategoryTheory Set Transport Transport.Flags

namespace Chains

open scoped Classical

variable {V : Type} [Fintype V] {n : ℕ}

theorem affine_std (v : Fin (n+1) → Vector V) (h : ∀ i, v i ∈ std V) (x : Delta n) :
    affine v x ∈ std V := by
  have he (j : V) : affine v x j = ∑ i, x.weights i * v i j := by simp [affine_apply]
  constructor
  · intro j
    rw [he]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (x.weights_nonneg i) ((h i).1 j))
  · simp_rw [he]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,(h _).2,mul_one,x.total_of_fintype]

theorem affine_sub (v : Fin (n+1) → Vector V) (x : Delta n) (S : Finset V)
    (h : ∀ i, support (v i) ⊆ S) : support (affine v x) ⊆ S := by
  intro j hj
  by_contra hn
  have he (i) : v i j = 0 := not_ne_iff.mp fun hi => hn (h i ((mem_support _).mpr hi))
  simp [affine_apply,he] at hj

theorem straight_mem {σ : Simp (Vector V) n} (h : σ ∈ admissible V n) :
    straight rounded σ ∈ within (carrier σ) n := by
  intro x
  exact ⟨affine_std _ (fun _ => round_std (h.1 _)) x,x,
    affine_sub _ x _ (fun _ => near_round (h.1 _) (h.2 _ _))⟩

theorem supports_mono {α : Type} {S T : Set α} (h : S ⊆ T) : supports S ≤ supports T :=
  fun _ hc _ hi => h (hc hi)

theorem supports_inter {α : Type} {S T : Set α} {c : Free α}
    (hs : c ∈ supports S) (ht : c ∈ supports T) : c ∈ supports (S ∩ T) :=
  fun _ hi => ⟨hs hi,ht hi⟩

theorem within_mono {X : Type} [TopologicalSpace X] {S T : Set X} (h : S ⊆ T) (n : ℕ) :
    supports (within S n) ≤ supports (within T n) :=
  supports_mono (fun _ hf x => h (hf x))

theorem boundary_support {X : Type} [TopologicalSpace X] {S : Set (Simp X (n+1))} {T : Set (Simp X n)}
    (h : ∀ σ ∈ S, ∀ i, face σ i ∈ T) {c : Chain X (n+1)} (hc : c ∈ supports S) :
    boundary X n c ∈ supports T := by
  refine apply_supported _ (fun σ hσ => ?_) hc
  rw [boundary_atom]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (supported_atom (h σ hσ i)))

theorem connecting_carrier {σ : Simp (Vector V) n} (h : σ ∈ admissible V n) :
    connectingMap rounded n (atom σ) ∈ supports (within (carrier σ) (n+1)) := by
  have step (k) (τ : Simp (Vector V) k) (hτ : τ ∈ admissible V k)
      (hs : sideMap rounded k (atom τ) ∈ supports (within (carrier τ) k)) :
      connectingMap rounded k (atom τ) ∈ supports (within (carrier τ) (k+1)) := by
    rw [connecting_atom]
    apply cone_within (carrier_cone hτ (.single 0))
    refine Submodule.sub_mem _ (Submodule.sub_mem _ (supported_atom ?_) (supported_atom (straight_mem hτ))) hs
    exact fun x => ⟨hτ.1 x,x,le_rfl⟩
  induction n with
  | zero => exact step _ _ h (Submodule.zero_mem _)
  | succ n ih =>
    apply step _ _ h
    simp only [side_succ,boundary_atom,map_sum,map_smul]
    refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_)
    exact within_mono (carrier_face σ i) _ (ih (admissible_face h i))

theorem connecting_mem {A : Set (Vector V)} (ha : Downward A) {c : Chain (Vector V) n}
    (hc : c ∈ supports (admissible V n)) (hA : c ∈ supports (within A n)) :
    connectingMap rounded n c ∈ supports (within A (n+1)) :=
  apply_supported _ (fun _ h => within_mono (carrier_sub ha h.2) _ (connecting_carrier h.1)) (supports_inter hc hA)

def geometric (V : Type) [Fintype V] (n : ℕ) : Set (Simp (Vector V) n) :=
  range (fun v : Fin (n+1) → V => affine (vertex ∘ v))

theorem straight_geometric {σ : Simp (Vector V) n} (h : σ ∈ admissible V n) :
    straight rounded σ ∈ geometric V n := by
  choose v he _ using fun i => round_eq (h.1 (.single i))
  exact ⟨v,congrArg affine (funext fun i => (he i).symm)⟩

theorem straightening_mem {A : Set (Vector V)} (ha : Downward A) {c : Chain (Vector V) n}
    (hc : c ∈ supports (admissible V n)) (hA : c ∈ supports (within A n)) :
    straightening rounded n c ∈ supports (geometric V n ∩ within A n) := by
  refine supports_push ?_ (supports_inter hc hA)
  exact fun σ h => ⟨straight_geometric h.1,fun x => carrier_sub ha h.2 (straight_mem h.1 x)⟩

end Chains

end SharpPeriods.Cycles
