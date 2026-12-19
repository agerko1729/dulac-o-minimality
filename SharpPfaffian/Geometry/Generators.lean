module

public import SharpPfaffian.Geometry.Tabulation
public import SharpPfaffian.Geometry.RuleCosts
public import SharpPfaffian.Extension.Topology
public import SharpPfaffian.Extension.Tables

@[expose] public section

/-!
# Exact charges for relative graph extensions

Only the chosen additional predicates need be named. Auxiliary
triangular graphs can supply compact witnesses without becoming
definable in the expansion.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Set

set_option autoImplicit false

noncomputable section

variable {A L : Assignment} {m F D : ℕ} {X : Set (RealSpace m)}

/-- Keep every original pair while adjoining an arbitrary
specified family of predicates. -/
def adjoin (A L : Assignment) : Assignment := fun m X F D => Cost A m X F D ∨ L m X F D

/-- The cost of a named graph can be lower than that of its
base data as long as a common pair of bounds is supplied. -/
def Inputs (A L : Assignment) (v r : ℕ → ℕ) : Prop :=
  ∀ m X F D, L m X F D → m ≤ F ∧ 0 < D ∧
    ∃ (W : Set (RealSpace m)) (P : Model W), IsLocallyClosed W ∧
      baseCost A P (v F) ((D+2)^r F) W ∧ W ∩ P.locus m = X

/-- Coefficients are required to agree with their graph
predicates only in the ambient open restriction. -/
inductive RegularGraphs (A : Assignment) : Assignment where
  | graph {p n F D : ℕ} {W : Set (RealSpace (p+n))} {g : RealSpace p → RealSpace n}
      {q : Fin n → RealSpace (p+n) → RealSpace p →L[ℝ] ℝ}
      (h : Regular W g q) (r : Fin n → RealSpace (p+n) → RealSpace p) :
      p+n ≤ F → 0 < D → Cost A (p+n) W F D →
      (∀ i k, GraphCost A W (fun x => r i x k) F D) →
      (∀ i x, x ∈ W → ∀ v, q i x v = ∑ k, r i x k * v k) →
      RegularGraphs A (p+n) (W ∩ {x | project (right p n) x = g (project (left p n) x)}) F D

theorem regular_inputs : Inputs A (RegularGraphs A) (padded id) (padded id) := by
  intro m X F D h
  cases h with
  | @graph p n F D W g q h r hm hd hw hc he =>
    have hF : (F+1)+(p+n)+(p+n)+p ≤ padded id F := by dsimp [padded]; omega
    have hr := h.kernels r (Nat.add_le_add_right hm 1)
      (fun i k => (hc i k).mono (Nat.le_succ _) le_rfl) he
    have hD : p*(D+2)+2 ≤ (D+2)^padded id F := by
      have hb : 2 ≤ D+2 := by omega
      have hp := Nat.mul_le_mul_right (D+2) (Arity.index_le_power hb F)
      rw [← pow_succ] at hp
      have h₁ : p*(D+2)+2 ≤ (F+1)*(D+2) := by
        have := Nat.mul_le_mul_right (D+2) (show p ≤ F by omega)
        rw [Nat.add_mul,one_mul]; omega
      exact (h₁.trans hp).trans (Arity.power_le hb (by dsimp [padded]; omega))
    have hp := padding id F D
    exact ⟨hm,hd,W,h.model,h.open_set.isLocallyClosed,
      ⟨by omega,hr.mono hF hD,hw.enlarge (by omega) (by omega)⟩,by rw [h.model_locus]⟩

/-- A decomposition of arbitrary base sets into locally closed
pieces. Piece costs and counts can come from a sharp cell theorem,
or from a separate partition estimate. -/
def BasePieces (A : Assignment) (v r : ℕ → ℕ) : Prop :=
  ∀ m X F D, Cost A m X F D →
    ∃ s : Finset (Set (RealSpace m)), s.card ≤ (D+2)^r F ∧ X = (⋃ Y ∈ s, Y) ∧
      ∀ Y ∈ s, IsLocallyClosed Y ∧ Cost A m Y (v F) ((D+2)^r F)

theorem pieces_of_sharp {H : ℕ → ℕ} (h : Extension.Sharp L A H) :
    BasePieces A H (fun F => 2*H F) := by
  classical
  intro m X F D hx
  obtain ⟨k,hk,T,hT⟩ := h.cells m 1 F D (fun _ => X) (by decide) (fun _ => hx)
  let I := Finset.univ.filter fun i => T.part i ⊆ X
  refine ⟨I.image T.part,Finset.card_image_le.trans ?_,?_,?_⟩
  · have hi : I.card ≤ k := (Finset.card_filter_le _ _).trans_eq (by simp)
    change I.card ≤ (D+2)^(2*H F)
    rw [pow_mul]
    exact (hi.trans hk).trans (Nat.pow_le_pow_left (by nlinarith) _)
  · ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := T.covers x
      rcases T.compatible i 0 with hs | hd
      · have hi' : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩
        exact mem_iUnion₂_of_mem (Finset.mem_image_of_mem T.part hi') hi
      · exact (Set.disjoint_left.mp hd hi hx).elim
    · intro hx
      obtain ⟨Y,hY,hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hY
      exact (Finset.mem_filter.mp hi).2 hx
  · intro Y hY
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hY
    exact ⟨(T.cell i).locallyClosed,(hT i).enlarge le_rfl
      (Nat.pow_le_pow_right (by omega) (show H F ≤ 2*H F by omega))⟩

end
end SharpLN.Triangular
