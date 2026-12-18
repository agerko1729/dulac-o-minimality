module

public import SharpLN.SemialgebraicFibers

@[expose] public section

/-!
# Geometric outputs of quantitative real cell decomposition

One output bounds the cost of projecting out a real variable.
Another covers a sign-tested set by smooth pieces. Each piece
is locally the regular common zero set of a fixed polynomial
system. Auxiliary signs may be held constant on each piece.
-/

namespace SharpLN.SmoothSA

open Set Function FiberDescent
open scoped Topology

noncomputable section

set_option autoImplicit false

abbrev Space (m : ℕ) := Fin m → ℝ

abbrev Pol (m : ℕ) := MvPolynomial (Fin m) ℝ

def project {m : ℕ} (S : Set (Space (m+1))) : Set (Space m) :=
  {x | ∃ t : ℝ, Fin.snoc x t ∈ S}

def Eliminate (e : ℕ → ℕ → ℕ) : Prop :=
  ∀ (m D : ℕ) (S : Set (Space (m+1))), SignBudget id S D → SignBudget id (project S) (e m D)

def equations {m r : ℕ} (p : Fin r → Pol m) (x : Space m) (i : Fin r) := MvPolynomial.eval x (p i)

structure Patch (m D : ℕ) where
  source : Set (Space m)
  cost : SignBudget id source D
  r : ℕ
  polys : Fin r → Pol m
  degree : ∀ i, (polys i).totalDegree ≤ D
  zero : ∀ x ∈ source, equations polys x = 0
  local_eq : ∀ x ∈ source, ∀ᶠ y in 𝓝 x, equations polys y = 0 → y ∈ source
  rank : ∀ x ∈ source, Surjective (fderiv ℝ (equations polys) x)

def SmoothCover (a : ℕ → ℕ) : Prop :=
  ∀ (m D : ℕ) (S : Set (Space m)), SignBudget id S D →
    ∃ n ≤ (D+2)^a m, ∃ c : Fin n → Patch m ((D+2)^a m), S = ⋃ i, (c i).source

def SameSigns {m : ℕ} (p : Finset (Pol m)) (x y : Space m) : Prop :=
  ∀ h ∈ p, (0 < MvPolynomial.eval x h ↔ 0 < MvPolynomial.eval y h) ∧
    (MvPolynomial.eval x h = 0 ↔ MvPolynomial.eval y h = 0)

def LabeledCover (a : ℕ → ℕ) : Prop :=
  ∀ (m D : ℕ) (p : Finset (Pol m)), p.card ≤ D → (∀ h ∈ p, h.totalDegree ≤ D) →
    ∃ n ≤ (D+2)^a m, ∃ c : Fin n → Patch m ((D+2)^a m),
      (∀ x, ∃ i, x ∈ (c i).source) ∧
      ∀ i x, x ∈ (c i).source → ∀ y ∈ (c i).source, SameSigns p x y

theorem LabeledCover.smooth {a : ℕ → ℕ} (h : LabeledCover a) : SmoothCover a := by
  classical
  rintro m D S ⟨p,hp,hd,hs⟩
  obtain ⟨n,hn,c,hc,hl⟩ := h m D p hp hd
  let I := {i : Fin n // (c i).source ⊆ S}
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I, (show Fintype.card I ≤ n from ?_).trans hn, fun i => c (e.symm i).val, ?_⟩
  · simpa using Fintype.card_le_of_injective (fun i : I => i.val) Subtype.val_injective
  · ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := hc x
      let j : I := ⟨i,fun y hy => (hs x y (hl i x hi y hy)).mp hx⟩
      exact mem_iUnion.mpr ⟨e j,by simpa using hi⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact (e.symm i).prop hi

end
end SharpLN.SmoothSA
