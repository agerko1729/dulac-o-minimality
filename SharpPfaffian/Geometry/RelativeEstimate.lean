module

public import SharpPfaffian.Geometry.RelativeProducts
public import SharpPfaffian.Geometry.Margin
public import SharpPfaffian.Geometry.Budget

@[expose] public section

/-!
# Relative triangular component counts

The input consists only of a polynomial bound in the base
and a smooth partition for compact base predicates. A single
descent treats every product of the charged closed blocks.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Set

set_option autoImplicit false

noncomputable section

variable {m F D : ℕ} {A : Assignment} {u q e : ℕ → ℕ} {W : Set (RealSpace m)}

/-- One cost on the test and all prefix rows restricts the number of
parameters used for the coordinate tests. -/
def baseCost (A : Assignment) (P : Model W) (F D : ℕ) (K : Set (RealSpace m)) : Prop :=
  m+m ≤ F ∧ Kernels A P F D ∧ Cost A m K F D

def BaseBound (A : Assignment) (e : ℕ → ℕ) : Prop :=
  ∀ n F D (K : Compact n), Cost A n (K : Set (RealSpace n)) F D →
    b₀ (K : Set (RealSpace n)) ≤ (↑((D+2)^e F) : ℕ∞)

theorem BaseGeometry.descent (h : BaseGeometry A u q) (hb : BaseBound A e) (P : Model W) :
    Descent P (baseCost A P) (padded u) (padded q) e := by
  constructor
  · exact fun F D K hc hk _ => hb _ _ _ ⟨K,hk⟩ hc.2.2
  rintro F D K ⟨hm,hr,hK⟩ hk hw
  obtain ⟨s,hs,he,ht⟩ := h m F D W P ⟨K,hk⟩ hm hw hK hr
  have hp := padding q F D
  refine ⟨s,hs.trans (by omega),he,?_⟩
  intro T hT B hB
  obtain ⟨hl,hc⟩ := ht T hT
  obtain ⟨v⟩ := margin (by omega : m ≤ u F + F) (hc.enlarge (Nat.le_add_right _ _) le_rfl) hl
  obtain ⟨k,hk⟩ := v.capture B hB
  let d := D + 5*(D+2)^q F + 36*m + 40
  have hd : d+2 ≤ (D+2)^padded q F := by unfold d; omega
  have hf : u F + F + 4*m + 4 ≤ padded u F := by unfold padded; omega
  refine ⟨d,v.compact k,hd,⟨by omega,hr.mono (by omega) (by unfold d; omega),?_⟩,
    (v.compact k).isCompact,hk,v.compact_subset _⟩
  exact (v.compact_cost (by omega) k).enlarge hf (by unfold d; omega)

theorem BaseGeometry.bound (h : BaseGeometry A u q) (hb : BaseBound A e)
    (hq : Monotone q) (he : Monotone e) (P : Model W)
    {K : Set (RealSpace m)} (hk : IsCompact K) (hw : K ⊆ W)
    (hc : baseCost A P F D K) {j : ℕ} (hj : j ≤ m) :
    b₀ (K ∩ P.locus j) ≤ (↑((D+2)^relativePower u q e F) : ℕ∞) :=
  (h.descent hb P).bound (le_padded u) (padded_mono hq) he hj (hj.trans ((Nat.le_add_right _ _).trans hc.1))
    hc hk hw

/-- Convert any primitive source into one compact base test
on a triangular model, with costs independent of its real parameters. -/
theorem source_model {X : Set (RealSpace m)} (h : sources (RelativeBlocks A) m X F D) :
    ∃ (W : Set (RealSpace m)) (P : Model W) (K : Compact m) (d : ℕ),
      d+2 ≤ (D+2)^startDegree F ∧ (K : Set (RealSpace m)) ⊆ W ∧
      baseCost A P (startFormat F) d (K : Set (RealSpace m)) ∧
      X = (K : Set (RealSpace m)) ∩ P.locus m := by
  obtain ⟨hm,V,H,b,f,d,c,S,hB,_,hf,hd,_,_,hc,rfl⟩ := h
  obtain ⟨W,hW,hw,P,hp,rfl⟩ := relative_product hB
  let K : Compact m := ⟨(S : Set (RealSpace m)) ∩ W,S.isCompact.inter_right hW⟩
  let d' := 3*D + (D+2)^(3*F+4)
  have hS : Cost A m (S : Set (RealSpace m)) (m+1) ((D+2)^(3*F+4)) :=
    (signs_cost (hc.mono (show c ≤ D by omega))).enlarge le_rfl
      (Nat.pow_le_pow_right (by omega) (by unfold FiberDescent.componentExponent; omega))
  have hA : Cost A m W (f+m) (3*d) := hw m (Function.Embedding.refl _)
  have hK : Cost A m (K : Set (RealSpace m)) (startFormat F) d' :=
    (hS.inter hA).enlarge (by unfold startFormat; omega) (by unfold d'; omega)
  have hD := padding (fun m => 3*m+4) F D
  change 64*((D+2)^(3*F+4)+D+F+1) ≤ (D+2)^startDegree F at hD
  exact ⟨W,P,K,d',by unfold d'; omega,inter_subset_right,
    ⟨by unfold startFormat; omega,hp.kernels.mono (by unfold startFormat; omega) (by unfold d'; omega),hK⟩,
    (inter_assoc _ _ _).symm⟩

theorem BaseGeometry.sources (h : BaseGeometry A u q) (hb : BaseBound A e)
    (hq : Monotone q) (he : Monotone e) :
    SourceEstimate (RelativeBlocks A) (atSource (relativePower u q e)) := by
  intro m X F D hx
  obtain ⟨W,P,K,d,hd,hw,hc,rfl⟩ := source_model hx
  exact (h.bound hb hq he P K.isCompact hw hc le_rfl).trans (Nat.cast_le.mpr (atSource_le _ hd))

end
end SharpLN.Triangular
