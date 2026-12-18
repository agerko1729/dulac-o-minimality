module

public import SharpLN.SmoothTransverse

@[expose] public section

/-!
# The arrangement associated to a regular patch

A compact initial cut and compatible word projections
supply all the hypotheses of the cone counting rule.
-/

namespace SharpLN.SmoothSA

open Set Function FiberDescent Degree

noncomputable section

set_option autoImplicit false

variable {m q k D d : ℕ} {ι : Type} [DecidableEq ι]
  {p : Piece m k} {b η : ℝ} (c : Presentation q b η D p) (P : Patch m d)
  (f : ι → Pol m) (age : ι → ℕ) (v : Finset ι → Finset ι → E k) (l : E k →L[ℝ] ℝ)

def WordChoices : Prop :=
  ∀ n, 0 < n → n ≤ k → ∀ u : Word age n, (P.source ∩ u.closed (values f)).Nonempty →
    Nonempty (WordProjection c P f u v) ∧ ∀ i, 1/2 ≤ l (u.ray v i)

variable {c P f age v l}

theorem active_angle {n : ℕ} (hb : 0 < b) (ht : η ≤ FlagRecursion.threshold k b)
    (hn : 0 < n) (hk : n ≤ k) : η < FlagRecursion.angle k n b := by
  have h := FlagRecursion.angle_pos k n hb
  exact ((ht.trans (FlagRecursion.threshold_le_child hn hk hb.le)).trans
    (FlagRecursion.threshold_le_half _ h.le)).trans_lt (half_lt_self h)

theorem WordChoices.get {n : ℕ} (H : WordChoices c P f age v l) (hs : p.source = P.sourceE)
    (hn : 0 < n) (hk : n ≤ k) {u : Word age n} {x : p.source} (hx : x ∈ u.closed (wall p f)) :
    Nonempty (WordProjection c P f u v) ∧ ∀ i, 1/2 ≤ l (u.ray v i) :=
  H n hn hk u ⟨coords x.val,show x.val ∈ P.sourceE from hs ▸ x.prop,hx⟩

theorem root_compact (hs : p.source = P.sourceE)
    (hK : IsCompact (P.source ∩ (Word.root age).closed (values f))) :
    IsCompact ((Word.root age).closed (wall p f)) := by
  let e := EuclideanSpace.equiv (Fin m) ℝ
  have he : Subtype.val '' (Word.root age).closed (wall p f) =
      e.symm '' (P.source ∩ (Word.root age).closed (values f)) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨coords x.val,⟨show x.val ∈ P.sourceE from hs ▸ x.prop,hx⟩,rfl⟩
    · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
      exact ⟨⟨e.symm x,hs.ge hx⟩,hx',rfl⟩
  apply Topology.IsInducing.subtypeVal.isCompact_iff.mpr
  rw [he]
  exact hK.image e.symm.continuous

theorem WordChoices.arrangement (H : WordChoices c P f age v l)
    (hs : p.source = P.sourceE) (hr : P.r+k=m) (hb : 0 < b) (ht : η ≤ FlagRecursion.threshold k b)
    (hc : P.Crossing f) (hK : IsCompact (P.source ∩ (Word.root age).closed (values f))) :
    Nonempty (Arrangement p.map age (wall p f) v l) := by
  have hlt := (ht.trans (FlagRecursion.threshold_le_half _ hb.le)).trans_lt (half_lt_self hb)
  let C (x : p.source) := Classical.choice (P.target_chart c hs hr hlt x)
  refine ⟨⟨root_compact hs hK,fun x _ => (C x).toTargetChart,fun x _ i => (C x).wall_smooth f i,
    fun x _ _ u hu hx => (C x).crossing f hs hc u hu hx,?_,?_⟩⟩
  · intro x _ n u hx
    rcases n.eq_zero_or_pos with rfl | hn
    · exact fun _ _ _ => Subsingleton.elim _ _
    have hk := (C x).word_length hs hc hx
    obtain ⟨⟨A⟩,_⟩ := H.get hs hn hk hx
    exact A.transverse (C x) hs hx (active_angle hb ht hn hk)
  · rintro n u i ⟨x,hx⟩
    exact (H.get hs (Fin.pos i) ((C x).word_length hs hc hx) hx).2 i

end
end SharpLN.SmoothSA
