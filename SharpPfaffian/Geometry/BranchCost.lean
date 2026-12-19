module

public import SharpPfaffian.Geometry.BranchSelection
public import SharpPfaffian.Geometry.BranchBudget
public import SharpPfaffian.Geometry.IncidenceCost
public import SharpPfaffian.Geometry.BaseCosts

@[expose] public section

/-!
# Cost of the fiber components selected by a section

The predicate selecting one component in every fiber
is definable and bounded in the original filtration,
even if the continuous section is not definable there.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Extension Set

set_option autoImplicit false

noncomputable section

variable {n p F D : ℕ} {A : Assignment} {u e : ℕ → ℕ} {G : Set (RealSpace p)}
  {E : Set (RealSpace n)} {g : RealSpace p → RealSpace n}

theorem selected_cost (cells : CellEstimate (Cost A) e u)
    (hp : p ≤ n) (hn : n ≤ F) (hg : Cost A p G F D) (he : Cost A n E F D)
    (ho : IsOpen G) (he' : IsOpen E) (hb : E ⊆ front hp ⁻¹' G)
    (hs : ContinuousOn g G) (hs' : ∀ x ∈ G, g x ∈ vertical (front hp) E x) :
    Cost A n (selected (firstBlock hp) E g) (branchFormat u F) ((D+2)^branchExponent u e F) := by
  classical
  obtain ⟨m,hm,P,hP⟩ := cells n 1 F D (fun _ => E) (by decide) (fun _ => he)
  let a := padded u F
  let d := (D+2)^e F
  let J := secondFormat u F
  let T := (d+1)*J+D
  let c := branchFormat u F
  have hFa : F ≤ a := le_padded u F
  have hUa : u F ≤ a := by unfold a padded; omega
  have haJ : a ≤ J := by change a ≤ 16*(a+1); omega
  have hc : J ≤ c := le_padded u J
  have ht (i : BranchTests m) : Cost A p (branchTest hp G P.part i) J T := by
    cases i with
    | none => exact hg.enlarge (hFa.trans haJ) (Nat.le_add_left _ _)
    | some i =>
      obtain ⟨i,j⟩ := i
      exact (incidence_cost hp (hn.trans hFa) ((hP i).enlarge hUa le_rfl)
        ((hP j).enlarge hUa le_rfl)).enlarge le_rfl (Nat.le_add_right _ _)
  have hnum : Fintype.card (BranchTests m) = m*m+1 := by simp [BranchTests]
  obtain ⟨k,hk,Q,hQ⟩ := cells _ _ _ _ (branchTests hp G P.part) (by omega) (fun i => ht _)
  have hsel := selected_open (π := firstBlock hp) he' ho hb hs hs'
  obtain ⟨s,heq⟩ := branch_union hp hb hs' hsel P Q
  have hcount : s.card ≤ m*k := by simpa using Finset.card_le_univ s
  let b := u J+J
  have hp' : p ≤ b := by unfold b; omega
  have hbc : b+n ≤ c := by change u J+J+n ≤ padded u J; unfold padded; omega
  have hpiece (i : Fin m × Fin k) :
      Cost A n (P.part i.1 ∩ front hp ⁻¹' Q.part i.2) c (d+(T+2)^e J+2) := by
    let σ : Fin p → Formula.Arg n := fun j => .inl (Fin.castLE hp j)
    have hu := Formula.pullback ((hQ i.2).enlarge (show u J ≤ b from Nat.le_add_right _ _) le_rfl) hp' σ
    exact ((hP i.1).inter hu).enlarge (by omega) (by unfold d; omega)
  rw [heq]
  refine (cost_union s _ (by omega : n ≤ c) (fun i _ => hpiece i)).enlarge le_rfl ?_
  rw [hnum] at hk
  exact (Nat.mul_le_mul_right _ (hcount.trans (Nat.mul_le_mul_left m hk))).trans (branch_degree u e F D m hm)

end
end SharpLN.Triangular
