module

public import SharpPfaffian.Smooth.Pieces
public import SharpPfaffian.Smooth.Regular

@[expose] public section

/-!
# Peeling the maximal-dimensional regular pieces

The cells used to prove the dimension drop may have arbitrary cost.
Only the intrinsic regularity and color predicates are needed to
describe the pieces and the residual set.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set Contact Filter

open scoped Topology

namespace Smooth

variable {m k : ℕ} {S B : Set (RealSpace m)} {e : Fin k ↪ Fin m}
variable {L A : Assignment} {H : ℕ → ℕ} {ι : Type} [Fintype ι]

def piece (S : Set (RealSpace m)) (e : Fin k ↪ Fin m) (T : Set (RealSpace m)) :=
  relative S (regular S e ∩ T)

theorem sheet_piece {T : Set (RealSpace m)} {x} (hx : x ∈ piece S e T) :
    ∃ B, x ∈ B ∧ B ⊆ piece S e T ∧ Nonempty (Sheet S e B) :=
  local_sheet hx (relative_mem hx).1.2.1 (fun _ hy => (relative_mem hy).1.1)

theorem piece_closed (S : Set (RealSpace m)) (e : Fin k ↪ Fin m) (T : Set (RealSpace m)) :
    IsLocallyClosed (piece S e T) := by
  apply isLocallyClosed_iff_isLocallyClosedAt.mpr
  intro x hx
  obtain ⟨B, hb, hs, ⟨c⟩⟩ := sheet_piece hx
  obtain ⟨d⟩ := c.restrict (fun _ hy => hy.1) hs
  exact d.locallyClosedAt hb

theorem piece_sheet {T : Set (RealSpace m)} {x} (hx : x ∈ piece S e T) :
    Nonempty (LocalSheet (piece S e T) (fun y => (tangent S e y).range) k x) := by
  obtain ⟨B, hb, hs, ⟨c⟩⟩ := sheet_piece hx
  exact c.localSheet (fun _ hy => hy.1) hs (fun _ hy => (relative_mem (hs hy)).1) hb

theorem Sheet.generic (c : Sheet S e B) (h : Sharp L A H) (hs : Expressible A B) :
    ∃ V : Set (RealSpace k), IsOpen V ∧ Dense V ∧
      ∀ x ∈ B, project e x ∈ V → x ∈ regular S e := by
  have hi (i : Fin m) : ∃ V : Set (RealSpace k), IsOpen V ∧ Dense V ∧
      ∀ x ∈ V, x ∈ c.U → x ∈ joint c.U (c.coord i) ∧ ContinuousAt (slopes (c.coord i)) x := by
    have hg : Expressible A (sectionGraph c.U (c.coord i)) := by
      unfold coord
      rw [c.coord_graph i, slot_eq]
      exact h.image hs _
    obtain ⟨_, _, hg⟩ := hg
    have ht : ContinuousOn (c.coord i) c.U := continuousOn_pi.mp c.chart.continuous i
    obtain ⟨V, ho, hd, hr⟩ := Contact.generic h (graphTest hg (h.arity _ _ _ _ hg))
      c.chart.open_image ht
    exact ⟨V, ho, hd, fun x hx hu => ⟨(hr x hx hu).1, (hr x hx hu).2.1⟩⟩
  choose V ho hd he using hi
  refine ⟨⋂ i, V i, isOpen_iInter_of_finite ho, dense_iInter_of_isOpen ho hd, fun x hx hu => ?_⟩
  exact c.regular_of_contacts hx fun i => he i _ (mem_iInter.mp hu i) (c.base hx)

theorem Sheet.pieces (c : Sheet S e B) (h : Sharp L A H) (hs : Expressible A B)
    (T : ι → Set (RealSpace m)) (ht : ∀ i, Expressible A (T i)) :
    ∃ V : Set (RealSpace k), IsOpen V ∧ Dense V ∧
      ∀ x ∈ B, project e x ∈ V → ∀ i, x ∈ T i → x ∈ piece S e (T i) := by
  obtain ⟨U, hu, hdu, hh⟩ := c.generic h hs
  let Q i := project e '' (B ∩ T i)
  have hs' i : Expressible A (Q i) := h.image (expressible_inter hs (ht i)) e
  let V := ⋂ i, (frontier (Q i))ᶜ
  have hv i : IsOpen (frontier (Q i))ᶜ := isClosed_frontier.isOpen_compl
  have hdv : Dense V := dense_iInter_of_isOpen hv (fun i => h.frontier (hs' i))
  refine ⟨U ∩ V, hu.inter (isOpen_iInter_of_finite hv), hdu.inter_of_isOpen_left hdv hu,
    fun x hx hy i hi => ⟨c.sub hx, ?_⟩⟩
  have hz : project e x ∈ interior (Q i) := by
    by_contra hn
    exact mem_iInter.mp hy.2 i ⟨subset_closure ⟨x, ⟨hx, hi⟩, rfl⟩, hn⟩
  have hp : IsOpen (project e ⁻¹' (U ∩ interior (Q i))) := (hu.inter isOpen_interior).preimage (continuous_project e)
  filter_upwards [c.near x hx, hp.mem_nhds ⟨hy.1, hz⟩] with y hy' hz' hys
  have hB := hy' hys
  obtain ⟨z, ⟨hzB, hzi⟩, he⟩ := interior_subset hz'.2
  exact ⟨hh y hB hz'.1, c.inj hzB hB he ▸ hzi⟩

theorem generic_pieces (h : Sharp L A H) (hs : Expressible A S) (hs' : Small S (k+1))
    (e : Fin k ↪ Fin m) (T : ι → Set (RealSpace m)) (ht : ∀ i, Expressible A (T i)) :
    ∃ V : Set (RealSpace k), IsOpen V ∧ Dense V ∧
      ∀ x ∈ S, project e x ∈ V → ∀ i, x ∈ T i → x ∈ piece S e (T i) := by
  classical
  obtain ⟨s, hc, U, hu, hdu, he⟩ := generic_sheets h hs hs' e
  have step (B : s) := (hc _ B.property).2.some.pieces h (hc _ B.property).1 T ht
  choose V hv hdv hh using step
  refine ⟨U ∩ ⋂ B, V B, hu.inter (isOpen_iInter_of_finite hv),
    hdu.inter_of_isOpen_left (dense_iInter_of_isOpen hv hdv) hu, fun x hx hy i hi => ?_⟩
  obtain ⟨B, hb, hx'⟩ := he x hx hy.1
  exact hh ⟨B, hb⟩ x hx' (mem_iInter.mp hy.2 ⟨B, hb⟩) i hi

def residual (S : Set (RealSpace m)) (T : (Fin k ↪ Fin m) → ι → Set (RealSpace m)) :=
  S \ ⋃ e, ⋃ i, piece S e (T e i)

theorem dimension_drop (h : Sharp L A H) (hs : Expressible A S) (hs' : Small S (k+1))
    (T : (Fin k ↪ Fin m) → ι → Set (RealSpace m))
    (ht : ∀ e i, Expressible A (T e i)) (hc : ∀ e x, x ∈ S → ∃ i, x ∈ T e i) :
    Small (residual S T) k := by
  intro e
  obtain ⟨V, _, hd, hh⟩ := generic_pieces h hs hs' e (T e) (ht e)
  by_contra hn
  obtain ⟨y, hy, hy'⟩ := hd.exists_mem_open isOpen_interior (nonempty_iff_ne_empty.mpr hn)
  obtain ⟨x, ⟨hx, hx'⟩, rfl⟩ := interior_subset hy'
  obtain ⟨i, hi⟩ := hc e x hx
  exact hx' (mem_iUnion_of_mem e (mem_iUnion_of_mem i (hh x hx hy i hi)))

end Smooth

end SharpLN.Extension
