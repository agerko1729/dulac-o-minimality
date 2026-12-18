module

public import SharpLN.PersistentStrips
public import SharpLN.HeightRegularity

@[expose] public section

/-!
# Ordered sections of compact limits (§8.1)

Remove collisions of distinct heights in the limit.
Local isolation then implies finiteness by compactness.
Persistence on the approximants, off the compact
exceptional sets, passes to the limit on such a base.
-/

namespace SharpLN.Presentation

open LN Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {n : ℕ} {K : Compact (n+1)} {Z : Compact n}

theorem fiber_compact (K : Compact (n+1)) (x : RealSpace n) :
    IsCompact (fiber (K : Set (RealSpace (n+1))) x) := by
  have he : fiber (K : Set (RealSpace (n+1))) x = (fun z => z (Fin.last n)) ''
      ((K : Set (RealSpace (n+1))) ∩ Fin.init ⁻¹' {x}) := by
    ext t
    constructor
    · intro ht
      exact ⟨Fin.snoc x t,⟨ht,by simp⟩,Fin.snoc_last _ _⟩
    · rintro ⟨z,⟨hz,hx⟩,rfl⟩
      have he : Fin.init z = x := hx
      simpa only [fiber,mem_ofPred_eq,← he,Fin.snoc_init_self] using hz
  rw [he]
  exact (K.isCompact.inter_right (isClosed_singleton.preimage CellChart.init_cont)).image
    (continuous_apply _)

/-- There cannot be two heights near the same height in
a whole neighborhood of each height in the fiber. -/
def NoCollision (K : Compact (n+1)) (x : RealSpace n) :=
  ∀ t ∈ fiber (K : Set (RealSpace (n+1))) x, ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧
    ∀ᶠ y in 𝓝 x, (fiber (K : Set (RealSpace (n+1))) y ∩ V).Subsingleton

theorem NoCollision.finite {x : RealSpace n} (h : NoCollision K x) :
    (fiber (K : Set (RealSpace (n+1))) x).Finite := by
  let S := fiber (K : Set (RealSpace (n+1))) x
  choose V hv ht he using fun t : S => h t.val t.property
  obtain ⟨T,hT⟩ := (fiber_compact K x).elim_finite_subcover V hv
    (fun t ht' => mem_iUnion_of_mem (⟨t,ht'⟩ : S) (ht ⟨t,ht'⟩))
  refine (T.finite_toSet.image Subtype.val).subset ?_
  intro t ht'
  obtain ⟨i,hi,hv'⟩ := mem_iUnion₂.mp (hT ht')
  exact ⟨i,hi,(he i).self_of_nhds ⟨i.property,ht i⟩ ⟨ht',hv'⟩⟩

private theorem small_window {V : Set ℝ} {t : ℝ} (ho : IsOpen V) (ht : t ∈ V) :
    ∃ a b, t ∈ Ioo a b ∧ Icc a b ⊆ V := by
  obtain ⟨u,v,⟨hu,hv⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds ht)
  obtain ⟨a,ha,ha'⟩ := exists_between hu
  obtain ⟨b,hb,hb'⟩ := exists_between hv
  exact ⟨a,b,⟨ha',hb⟩,fun _ hh => hs ⟨ha.trans_le hh.1,hh.2.trans_lt hb'⟩⟩

variable {I : Type*} {l : Filter I} [l.NeBot] {p : I → Compact (n+1)} {q : I → Compact n}

/-- Over any base avoiding collisions and the limiting
exceptions, the compact limit has the ordered graph property. -/
theorem isolated_limit (hp : Tendsto p l (𝓝 K)) (hq : Tendsto q l (𝓝 Z))
    (h : ∀ᶠ i in l, Persistent (p i) (q i))
    {B : Set (RealSpace n)} (hb : Disjoint B (Z : Set (RealSpace n)))
    (hn : ∀ x ∈ B, NoCollision K x) :
    ∃ s : B → Finset ℝ, (∀ x, fiber (K : Set (RealSpace (n+1))) x.val = (s x : Set ℝ)) ∧
      HeightFamily s := by
  let s (x : B) := (hn _ x.property).finite.toFinset
  have hs (x : B) : fiber (K : Set (RealSpace (n+1))) x.val = (s x : Set ℝ) :=
    (hn _ x.property).finite.coe_toFinset.symm
  have he (x : B) (t : ℝ) : t ∈ fiber (K : Set (RealSpace (n+1))) x.val ↔ t ∈ s x :=
    Set.ext_iff.mp (hs x) t
  have hf : Continuous (Subtype.val : B → RealSpace n) := continuous_subtype_val
  refine ⟨s,hs,regular_family ?_ ?_⟩
  · intro x
    constructor
    · intro t ht
      obtain ⟨a,b,ht',hv⟩ := small_window (s x).finite_toSet.isClosed.isOpen_compl ht
      have hh : x.val ∉ stripBase K (Icc a b) := by
        intro hh
        obtain ⟨u,hu,hu'⟩ := (stripBase_iff _ _ _).mp hh
        exact hv hu' ((he _ _).mp hu)
      refine ⟨Ioo a b,isOpen_Ioo,ht',?_⟩
      filter_upwards [(hf.tendsto x).eventually ((stripBase_closed isClosed_Icc).isOpen_compl.mem_nhds hh)]
        with y hy hu
      obtain ⟨u,hu,hu'⟩ := hu
      exact hy ((stripBase_iff _ _ _).mpr ⟨u,(he _ _).mpr hu,Ioo_subset_Icc_self hu'⟩)
    · intro t ht
      obtain ⟨V,hv,ht,hi⟩ := hn _ x.property t ((he _ _).mpr ht)
      refine ⟨V,hv,ht,?_⟩
      filter_upwards [(hf.tendsto x).eventually hi] with y hy
      exact not_not.mpr ((hs y) ▸ hy)
    · intro t ht V hv ht'
      have hm := (he _ _).mpr ht
      obtain ⟨U,hu,hu',hi⟩ := hn _ x.property t hm
      obtain ⟨a,b,hh,hs'⟩ := small_window (hu.inter hv) ⟨hu',ht'⟩
      have he' : x.val ∉ stripBase K {a,b} := by
        intro ha
        obtain ⟨u,hu'',hab⟩ := (stripBase_iff _ _ _).mp ha
        have hw : u ∈ Icc a b := by
          rcases hab with rfl | h
          · exact ⟨le_rfl,(hh.1.trans hh.2).le⟩
          · rw [mem_singleton_iff.mp h]; exact ⟨(hh.1.trans hh.2).le,le_rfl⟩
        have hu₀ := hi.self_of_nhds ⟨hu'',(hs' hw).1⟩ ⟨hm,hu'⟩
        rw [hu₀] at hab
        exact hab.elim hh.1.ne' hh.2.ne
      have hm' := persistent_limit_strip hp hq h (Set.disjoint_left.mp hb x.property)
        ((stripBase_iff _ _ _).mpr ⟨t,hm,hh⟩) he'
      filter_upwards [(hf.tendsto x).eventually (mem_interior_iff_mem_nhds.mp hm')] with y hy
      obtain ⟨u,hum,huv⟩ := (stripBase_iff _ _ _).mp hy
      exact ⟨u,(he _ _).mp hum,(hs' huv).2⟩
  · intro x
    have hc := K.isCompact.image (continuous_apply (Fin.last n))
    obtain ⟨a,ha⟩ := hc.bddBelow
    obtain ⟨b,hb⟩ := hc.bddAbove
    refine ⟨a,b,Eventually.of_forall fun y t ht => ?_⟩
    have hm : t ∈ (fun z => z (Fin.last n)) '' (K : Set (RealSpace (n+1))) :=
      ⟨Fin.snoc y.val t,(he _ _).mpr ht,Fin.snoc_last _ _⟩
    exact ⟨ha hm,hb hm⟩

end

end SharpLN.Presentation
