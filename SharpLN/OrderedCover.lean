module

public import SharpLN.CollectWalls
public import SharpLN.OpenPieces

@[expose] public section

/-!
# Compact cover above a refined open base (§8.2)

The wall comparisons and labels are tested after
taking the limits. Empty members of the corresponding
ordered cover are discarded before the next induction.
-/

namespace SharpLN.Presentation.CompactInduction

open LN Set Arity

set_option autoImplicit false

noncomputable section

variable {H E U V : ℕ → ℕ} {f g b n : ℕ} {R : Blocks}
variable {A B : Set (RealSpace n)} {X : Finset (Compact (n+1))}

def uniformOn (B : Set (RealSpace n)) (K : Compact n) :=
  B ⊆ (K : Set (RealSpace n)) ∨ Disjoint B (K : Set (RealSpace n))

theorem Estimates.ordered_cover (h : Estimates R H E U V) (hb : 2 ≤ b)
    (hB : Piece R b g B) (M : WallArray R X A b f) (hfg : f ≤ g) (hBA : B ⊆ A)
    (ht : ∀ i j, uniformOn B (wallTest (M.support i) (M.support j)))
    (hx : ∀ i K, K ∈ X → uniformOn B (wallTest (M.support i) K)) :
    Nonempty (Cover R b (iter H g 6) X (stripOver B)) := by
  classical
  obtain ⟨i,hi⟩ := M.bottom
  obtain ⟨j,hj⟩ := M.top
  let W := orderWalls hB.connected hBA M.height M.support M.continuous M.graph
    (fun i x hx => M.bounds i x (hBA hx))
    ⟨i,fun x _ => congrFun hi x⟩ ⟨j,fun x _ => congrFun hj x⟩ ht hx M.edges
  let I := {j : OrderedWalls.Index M.m // (W.part j).Nonempty}
  have hc : Fintype.card I ≤ b^iter H g 6 := by
    have hm : Fintype.card I ≤ M.m+M.m*M.m := by
      simpa [OrderedWalls.Index] using Fintype.card_le_of_injective (fun i : I => i.val) Subtype.val_injective
    have hm' := M.count.trans (power_le hb hfg)
    have h₁ := Nat.mul_le_mul hm' hm'
    have h₂ : b^g ≤ b^g*b^g := Nat.le_mul_of_pos_right _ (show 0 < b^g by positivity)
    have h₃ := expand_product H hb g
    have h₄ : b^grow H g ≤ b^iter H g 6 := power_le hb (iter_mono H g (show 1 ≤ 6 by omega))
    omega
  have hp (j : I) := h.ordered_piece hb hB W M.support (fun i => (M.fits i).mono hb hfg)
    (fun i => (M.graph i).mono hBA) j.val j.property
  refine ⟨.ofIndex hc (fun j : I => W.part j) (fun j => (hp j).1) (fun j => (hp j).2)
    ?_ (fun j _ hj => W.compatible hB.connected (hB.inside.trans (openBox_sub _)) j.val hj)⟩
  intro z hz
  obtain ⟨i,hi⟩ := W.covers hz
  exact ⟨⟨i,z,hi⟩,hi⟩

end

end SharpLN.Presentation.CompactInduction
