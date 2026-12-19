module

public import SharpPfaffian.Smooth.Near
public import SharpPfaffian.Smooth.Slots
public import SharpPfaffian.Smooth.Sheets

@[expose] public section

/-!
# Qualitative sheets over a maximal coordinate image

Intersect the independent choices of one scalar graph per ambient
coordinate. Restrict each choice over the interior of its image.
This gives relatively open charts, exhausting every fiber above a
dense open set. The number of choices will play no role in the
quantitative stratification.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set Filter

open scoped Topology

namespace Smooth

variable {m k : ℕ} {L A : Assignment} {H : ℕ → ℕ}
variable {S : Set (RealSpace m)} {e : Fin k ↪ Fin m}

theorem Sheet.coord_graph {B : Set (RealSpace m)} (c : Sheet S e B) (i : Fin m) :
    sectionGraph c.U (fun y => c.chart.decode y i) = slot e i '' B := by
  ext x
  constructor
  · rintro ⟨hx, hx'⟩
    obtain ⟨hy, he⟩ := c.back hx
    refine ⟨_, hy, ?_⟩
    change x (Fin.last k) = c.chart.decode (Fin.init x) i at hx'
    rw [slot, he, ← hx', Fin.snoc_init_self]
  · rintro ⟨y, hy, rfl⟩
    simp only [sectionGraph, mem_ofPred_eq, slot, Fin.init_snoc, Fin.snoc_last]
    exact ⟨c.base hy, congrFun (c.recover hy).symm i⟩

theorem generic_sheets (h : Sharp L A H) (hs : Expressible A S) (ht : Small S (k+1))
    (e : Fin k ↪ Fin m) :
    ∃ s : Finset (Set (RealSpace m)), (∀ B ∈ s, Expressible A B ∧ Nonempty (Sheet S e B)) ∧
      ∃ V : Set (RealSpace k), IsOpen V ∧ Dense V ∧
        ∀ x ∈ S, project e x ∈ V → ∃ B ∈ s, x ∈ B := by
  classical
  let Y (i : Fin m) := slot e i '' S
  have hp (i : Fin m) : ∃ q, ∃ P : Partition (fun _ : Fin 1 => Y i) q,
      ∀ j, Expressible A (P.part j) := by
    have hi : Expressible A (Y i) := by
      unfold Y
      rw [slot_eq]
      exact h.image hs _
    obtain ⟨F, D, hi⟩ := hi
    obtain ⟨q, _, P, hc⟩ := h.cells (k+1) 1 F D (fun _ => Y i) (by decide) (fun _ => hi)
    exact ⟨q, P, fun j => ⟨_, _, hc j⟩⟩
  choose q P hc using hp
  let J := (i : Fin m) → Fin (q i)
  let Q (a : J) (i : Fin m) := (P i).part (a i)
  let T (a : J) := {x ∈ S | ∀ i, slot e i x ∈ Q a i}
  let U (a : J) := project e '' T a
  let B (a : J) := T a ∩ project e ⁻¹' interior (U a)
  have hn (a : J) : Expressible A (T a) := by
    refine expressible_inter hs (expressible_all (fun i => slot e i ⁻¹' Q a i) (fun i => ?_))
    rw [slot_eq]
    exact h.preimage (hc i (a i)) _
  have hu (a : J) : Expressible A (U a) := h.image (hn a) e
  have hb (a : J) : Expressible A (B a) := expressible_inter (hn a) (h.preimage (h.interior (hu a)) e)
  have he (a : J) : project e '' B a = interior (U a) := by
    apply Subset.antisymm (image_subset_iff.mpr inter_subset_right)
    intro y hy
    obtain ⟨x, hx, rfl⟩ := interior_subset hy
    exact ⟨x, ⟨hx, hy⟩, rfl⟩
  have ha (a : J) (hne : (B a).Nonempty) : Nonempty (Sheet S e (B a)) := by
    let R (i : Fin m) := Fin.init '' Q a i
    have hm : (interior (U a)).Nonempty := (he a) ▸ hne.image (project e)
    have hsub (i) : interior (U a) ⊆ R i := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := interior_subset hy
      exact ⟨_, hx.2 i, Fin.init_snoc _ _⟩
    have ho (i) : IsOpen (R i) := by
      by_contra hi
      have hd := (split_cell ((P i).cell (a i))).1.thin hi
      obtain ⟨y, hy, hy'⟩ := hd.exists_mem_open isOpen_interior hm
      exact hy (subset_closure (hsub i hy'))
    have hg (i) : ∃ f, ContinuousOn f (R i) ∧ Q a i = sectionGraph (R i) f := by
      have hi : Q a i ⊆ Y i := ((P i).compatible (a i) 0).resolve_right (by
        intro hd
        obtain ⟨x, hx⟩ := hne
        exact Set.disjoint_left.mp hd (hx.1.2 i) (mem_image_of_mem _ hx.1.1))
      exact layer_graph (split_cell ((P i).cell (a i))).2 (ho i)
        ((P i).connected (a i)).1 hi (ht.slot e i)
    choose f hf hf' using hg
    have hrel (x : RealSpace m) (hx : x ∈ B a) : ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ B a := by
      have hnear (i) : ∀ᶠ y in 𝓝 x, y ∈ S → slot e i y ∈ Q a i := by
        have hh := graph_isolated (P i) (ht.slot e i) (a i) (ho i) (hx.1.2 i)
        filter_upwards [((slot_continuous e i).tendsto x).eventually hh] with y hy hs'
        exact hy (mem_image_of_mem _ hs')
      filter_upwards [eventually_all.mpr hnear,
        (isOpen_interior.preimage (continuous_project e)).mem_nhds hx.2] with y hy hy' hs'
      exact ⟨⟨hs', fun i => hy i hs'⟩, hy'⟩
    let g (y : RealSpace k) (i : Fin m) := f i y
    have hg' (x : RealSpace m) (hx : x ∈ B a) : g (project e x) = x := by
      funext i
      have hi := hx.1.2 i
      rw [hf' i] at hi
      simpa [slot, g] using hi.2.symm
    have hd : ContinuousOn g (project e '' B a) := by
      rw [he a]
      exact continuousOn_pi.mpr fun i => (hf i).mono (hsub i)
    exact ⟨⟨fun _ hx => hx.1.1, hrel, ⟨e, g, hg', hd, (he a).symm ▸ isOpen_interior⟩, rfl⟩⟩
  let s := (Finset.univ.filter (fun a : J => (B a).Nonempty)).image B
  let V := ⋂ a, (frontier (U a))ᶜ
  have ho (a) : IsOpen (frontier (U a))ᶜ := isClosed_frontier.isOpen_compl
  refine ⟨s, ?_, V, isOpen_iInter_of_finite ho, dense_iInter_of_isOpen ho (fun a => h.frontier (hu a)), ?_⟩
  · intro B' hi
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp hi
    exact ⟨hb a, ha a (Finset.mem_filter.mp ha').2⟩
  · intro x hx hv
    choose a ha' using fun i => (P i).covers (slot e i x)
    have ht' : x ∈ T a := ⟨hx, ha'⟩
    have hz : project e x ∈ interior (U a) := by
      by_contra hn
      exact mem_iInter.mp hv a ⟨subset_closure (mem_image_of_mem _ ht'), hn⟩
    have hi : x ∈ B a := ⟨ht', hz⟩
    exact ⟨B a, Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hi⟩, rfl⟩, hi⟩

end Smooth

end SharpLN.Extension
