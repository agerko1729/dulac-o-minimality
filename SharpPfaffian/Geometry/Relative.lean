module

public import SharpPfaffian.Geometry.Model
public import SharpLN.FormulaCopy

@[expose] public section

/-!
# Base data for relative triangular extensions

Only the vanishing of each one-form on a point-vector pair
has to be tested by a base predicate. The test and the
differential equation have no requirements outside the
ambient restriction.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Set

set_option autoImplicit false

noncomputable section

variable {m n : ℕ} {W : Set (RealSpace m)}

/-- Cost of a predicate for the kernel of each contact form. -/
def Kernels (A : Assignment) (P : Model W) (F D : ℕ) : Prop :=
  ∀ i : Fin m, ∃ X, Cost A (m+m) X F D ∧
    ∀ x ∈ W, ∀ v, join (x,v) ∈ X ↔ P.row i x v = 0

/-- Effective smooth partition of compact base predicates,
with coordinate mobility labels on all prefix kernels. -/
def BaseGeometry (A : Assignment) (u q : ℕ → ℕ) : Prop :=
  ∀ m F D (W : Set (RealSpace m)) (P : Model W) (K : Compact m),
    m+m ≤ F → (K : Set (RealSpace m)) ⊆ W → Cost A m (K : Set (RealSpace m)) F D →
    Kernels A P F D →
      ∃ s : Finset (Patch P), s.card ≤ (D+2)^q F ∧
        (K : Set (RealSpace m)) = (⋃ T ∈ s, T.source) ∧
        ∀ T ∈ s, IsLocallyClosed T.source ∧ Cost A m T.source (u F) ((D+2)^q F)

/-- Closed base cuts are carried inside the graph block. A compact
polynomial box can then serve as the outer source support. -/
inductive RelativeBlocks (A : Assignment) : Blocks where
  | block {m F D : ℕ} {K : Set (RealSpace m)} (P : Model K) :
      m+m ≤ F → IsClosed K → Cost A m K F D → Kernels A P F D →
      RelativeBlocks A m univ (K ∩ P.locus m) F D

variable {A : Assignment} {F G D d : ℕ} {P : Model W}

theorem Kernels.mono (h : Kernels A P F D) (hf : F ≤ G) (hd : D ≤ d) : Kernels A P G d := by
  intro i
  obtain ⟨X,hX,he⟩ := h i
  exact ⟨X,hX.enlarge hf hd,he⟩

theorem cost_univ (h : m ≤ F) : Cost A m univ F D := by
  have hc : Cost A m (zeros 0) m 0 := by simpa using Cost.poly (A := A) (0 : MvPolynomial (Fin m) ℝ)
  have he : zeros (0 : MvPolynomial (Fin m) ℝ) = univ := by ext; simp [zeros]
  exact he ▸ hc.enlarge h (Nat.zero_le _)

theorem cost_project {S : Set (RealSpace m)} (h : Cost A m S F D) (hm : m ≤ F)
    (e : Fin m ↪ Fin n) : Cost A n (project e ⁻¹' S) (F+n) (D+2) :=
  Formula.pullback h hm (fun i => .inl (e i))

end
end SharpLN.Triangular
