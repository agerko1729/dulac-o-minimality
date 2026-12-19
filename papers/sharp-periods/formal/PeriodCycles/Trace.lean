module

public import PeriodCycles.Cochains

@[expose] public section

/-!
# Boundary coefficients in a finite relative cycle

The same column of coefficients gives the integral on
the top simplices and the negative of the integral on
their full boundary. Only relative faces are needed.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open CategoryTheory Set Transport Transport.Flags

namespace Chains

open scoped Classical

variable {V α : Type} [Fintype V] (A Z : Set (Vector V)) (n : ℕ)

def bottom : Set (Simp A n.pred) :=
  {σ | σ ∈ pieces A n.pred ∧ σ ∈ within (part A Z) n.pred ∧ n ≠ 0}

def lowerInclusion (σ : bottom A Z n) : pieces A n.pred := ⟨σ.val,σ.property.1⟩

theorem lowerInclusion_injective : Function.Injective (lowerInclusion A Z n) :=
  fun _ _ h => Subtype.ext (congrArg (fun σ : pieces A n.pred => σ.val) h)

instance : Fintype (bottom A Z n) := Fintype.ofInjective _ (lowerInclusion_injective A Z n)

abbrev terms := ↥(pieces A n) ⊕ ↥(bottom A Z n)

theorem card_terms : Fintype.card (terms A Z n) ≤ 2*(Fintype.card V+1)^(n+1) := by
  have h : Fintype.card (bottom A Z n) ≤ Fintype.card (pieces A n.pred) :=
    Fintype.card_le_of_injective _ (lowerInclusion_injective A Z n)
  have h' (k) (hk : k ≤ n) : Fintype.card (pieces A k) ≤ (Fintype.card V+1)^(n+1) :=
    (card_pieces A k).trans ((Nat.pow_le_pow_left (by omega : Fintype.card V ≤ Fintype.card V+1) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  simpa only [terms,Fintype.card_sum,two_mul] using Nat.add_le_add (h' n le_rfl) (h.trans (h' _ (Nat.pred_le n)))

def chain : simplicial A Z n →ₗ[ℂ] Chain A n := (matrix (pieces A n)).comp (simplicial A Z n).subtype

def trace : simplicial A Z n →ₗ[ℂ] Chain A n.pred := (fullBoundary A n).comp (chain A Z n)

theorem trace_mem (x : simplicial A Z n) : trace A Z n x ∈ supports (bottom A Z n) := by
  by_cases hn : n=0
  · subst n
    exact Submodule.zero_mem _
  have h₁ := full_pieces (matrix_supported (pieces A n) x.val)
  have h₂ := (represents_class (part A Z) n (matrix (pieces A n)) x).isCycle.full
  exact fun _ hi => ⟨h₁ hi,h₂ hi,hn⟩

def coeff : simplicial A Z n →ₗ[ℂ] (terms A Z n → ℂ) :=
  LinearMap.pi (Sum.elim
    (fun i => (LinearMap.proj i).comp (simplicial A Z n).subtype)
    (fun j => - (Finsupp.lapply j.val).comp (trace A Z n)))

theorem coeff_injective : Function.Injective (coeff A Z n) := by
  intro x y he
  apply Subtype.ext
  exact funext (fun i => congrFun he (.inl i))

def selections (f : Simp A n → ℂ) (g : Simp A n.pred → ℂ) : terms A Z n → ℂ :=
  Sum.elim (fun i => f i.val) (fun j => g j.val)

theorem extend_matrix (S : Set α) [Fintype S] (v : S → ℂ) (f : α → ℂ) :
    extend f (matrix S v) = ∑ i, v i * f i.val := by
  simp only [matrix_apply,map_sum,map_smul,extend_atom,smul_eq_mul]

theorem coeff_sum (x : simplicial A Z n) (f : Simp A n → ℂ) (g : Simp A n.pred → ℂ) :
    pairing f g (chain A Z n x) = ∑ i, coeff A Z n x i * selections A Z n f g i := by
  let T := bottom A Z n
  change extend f (matrix (pieces A n) x.val) - extend g (trace A Z n x) = _
  rw [← matrix_extract (trace_mem A Z n x),extend_matrix,extend_matrix,Fintype.sum_sum_type]
  change _ = (∑ i, x.val i * f i.val) + ∑ j : T, -(extract T (trace A Z n x) j) * g j.val
  simp only [T,neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg]

end Chains

end SharpPeriods.Cycles
