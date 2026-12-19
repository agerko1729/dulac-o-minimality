module

public import PeriodCycles.Correction
public import PeriodCycles.Carrier

@[expose] public section

/-!
# Homotopies carried by a single simplex

After any number of subdivisions, approximating an
affine vertex chain and the connecting homotopy
both stay in the finite vertex chains of the face.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open CategoryTheory Set Transport Transport.Flags

namespace Chains

open scoped Classical

variable {V : Type} [Fintype V] {n : ℕ} {F : Finset V}

def hull (F : Finset V) : Set (Vector V) := {x | x ∈ std V ∧ support x ⊆ F}

def finiteIn (A : Set (Vector V)) (n : ℕ) := geometric V n ∩ within A n

theorem geometric_face {σ : Simp (Vector V) (n+1)} (h : σ ∈ geometric V (n+1)) (i : Fin (n+2)) :
    face σ i ∈ geometric V n := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨u ∘ i.succAbove,(affine_face (vertex ∘ u) i).symm⟩

theorem finite_face {A : Set (Vector V)} {σ : Simp (Vector V) (n+1)} (h : σ ∈ finiteIn A (n+1))
    (i : Fin (n+2)) : face σ i ∈ finiteIn A n :=
  ⟨geometric_face h.1 i,fun _ => h.2 _⟩

theorem affine_hull (v : Fin (n+1) → Vector V) (h : ∀ i, v i ∈ hull F) :
    affine v ∈ within (hull F) n :=
  fun x => ⟨affine_std v (fun i => (h i).1) x,affine_sub v x _ (fun i => (h i).2)⟩

theorem straight_hull {σ : Simp (Vector V) n} (h : σ ∈ within (hull F) n) :
    straight rounded σ ∈ finiteIn (hull F) n := by
  have hh (i) := (h (.single i)).1
  choose v he _ using fun i => round_eq (hh i)
  refine ⟨⟨v,congrArg affine (funext fun i => (he i).symm)⟩,affine_hull _ (fun i => ?_)⟩
  exact ⟨round_std (hh i),(near_round (hh i) (near_self (hh i))).trans (h _).2⟩

theorem vertex_cone {σ : Simp (Vector V) n} (h : σ ∈ finiteIn (hull F) n)
    (a : V) (ha : vertex a ∈ hull F) : cone (vertex a) σ ∈ finiteIn (hull F) (n+1) := by
  obtain ⟨⟨u,rfl⟩,hu⟩ := h
  rw [affine_cone]
  let v : Fin (n+2) → V := Fin.cons a u
  have he : vertex ∘ v = Fin.cons (vertex a) (vertex ∘ u) := by
    ext i : 1
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [v]
  refine ⟨⟨v,congrArg affine he⟩,affine_hull _ (Fin.cases ha (fun j => ?_))⟩
  simpa only [Fin.cons_succ,affine_single] using hu (.single j)

theorem own_hull {σ : Simp (Vector V) n} (h : σ ∈ geometric V n) :
    σ ∈ finiteIn (hull (support (σ (center n)))) n := by
  refine ⟨h,?_⟩
  obtain ⟨v,rfl⟩ := h
  apply affine_hull
  intro i
  refine ⟨vertex_std _,fun j hj => ?_⟩
  apply (mem_support _).mpr
  have hi : 0 < (center n).weights i := by simp [center]; positivity
  have hv : 0 < vertex (v i) j := lt_of_le_of_ne ((vertex_std _).1 j) ((mem_support _).mp hj).symm
  have hk : 0 < ∑ k, (center n).weights k * vertex (v k) j :=
    Finset.sum_pos' (fun k _ => mul_nonneg ((center n).weights_nonneg k) ((vertex_std _).1 j))
      ⟨i,Finset.mem_univ _,mul_pos hi hv⟩
  simpa only [affine_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply] using hk.ne'

theorem approximate_hull (k : ℕ) {c : Chain (Vector V) n} (h : c ∈ supports (within (hull F) n)) :
    approximate rounded k n c ∈ supports (finiteIn (hull F) n) :=
  supports_push (fun _ hσ => straight_hull hσ) (repeated_within k h)

theorem correction_hull (k : ℕ) {σ : Simp (Vector V) n} (h : σ ∈ finiteIn (hull F) n) :
    correction rounded k n (atom σ) ∈ supports (finiteIn (hull F) (n+1)) := by
  have step (m) (τ : Simp (Vector V) m) (hτ : τ ∈ finiteIn (hull F) m)
      (he : edge rounded k m (atom τ) ∈ supports (finiteIn (hull F) m)) :
      correction rounded k m (atom τ) ∈ supports (finiteIn (hull F) (m+1)) := by
    obtain ⟨u,hu⟩ := hτ.1
    have ha : τ (.single 0) = vertex (u 0) := by rw [← hu,affine_single]; rfl
    rw [correction_atom,ha]
    apply supports_push (fun _ h' => vertex_cone h' _ (ha ▸ hτ.2 (.single 0)))
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (supported_atom hτ)
      (approximate_hull k (supported_atom hτ.2))) he
  induction n with
  | zero => exact step _ _ h (Submodule.zero_mem _)
  | succ n ih =>
    apply step _ _ h
    simp only [edge_succ,boundary_atom,map_sum,map_smul]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (ih (finite_face h i)))

theorem correction_finite (k : ℕ) {A : Set (Vector V)} (hA : Downward A) {c : Chain (Vector V) n}
    (hc : c ∈ supports (finiteIn A n)) : correction rounded k n c ∈ supports (finiteIn A (n+1)) := by
  refine apply_supported _ (fun σ hσ => ?_) hc
  have h := correction_hull k (own_hull hσ.1)
  refine supports_mono ?_ h
  exact fun _ hτ => ⟨hτ.1,fun x => hA _ (hσ.2 _) _ (hτ.2 x).1 (hτ.2 x).2⟩

end Chains

end SharpPeriods.Cycles
