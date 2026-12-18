module

public import SharpLN.HeightFamilies
public import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
# Generic regularity of finite sets of heights (§9.3)

To control singular points it suffices to know that the boundaries
of lower-dimensional tests have empty interior. Use a countable
basis of intervals and Baire's theorem. The only tests needed are
whether there is a height in a given interval and whether there
are two distinct heights in it. This avoids bounding the costs of
formulas specifying the rank of every individual height.
-/

namespace SharpLN.Presentation

open Set TopologicalSpace Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {X : Type*} [TopologicalSpace X] {s : X → Finset ℝ}

def windowHit (s : X → Finset ℝ) (V : Set ℝ) := {x | ((s x : Set ℝ) ∩ V).Nonempty}

def windowDouble (s : X → Finset ℝ) (V : Set ℝ) :=
  {x | ¬ ((s x : Set ℝ) ∩ V).Subsingleton}

/-- The conditions forbid missing points of the graph closure
and collisions, and require every height to persist locally. -/
structure RegularHeight (s : X → Finset ℝ) (x : X) : Prop where
  avoid : ∀ t, t ∉ s x → ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧ ∀ᶠ y in 𝓝 x, y ∉ windowHit s V
  isolate : ∀ t, t ∈ s x → ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧ ∀ᶠ y in 𝓝 x, y ∉ windowDouble s V
  persist : ∀ t ∈ s x, ∀ V : Set ℝ, IsOpen V → t ∈ V → ∀ᶠ y in 𝓝 x, y ∈ windowHit s V

private theorem local_match {V : Set X} {x : X} (h : x ∉ frontier V) :
    ∀ᶠ y in 𝓝 x, y ∈ V ↔ x ∈ V := by
  rw [frontier_eq_closure_inter_closure] at h
  by_cases hx : x ∈ V
  · have ho : x ∉ closure Vᶜ := fun hn => h ⟨subset_closure hx, hn⟩
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds ho] with y hy
    exact iff_of_true (by_contra fun h => hy (subset_closure h)) hx
  · have ho : x ∉ closure V := fun hn => h ⟨hn, subset_closure hx⟩
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds ho] with y hy
    exact iff_of_false (fun h => hy (subset_closure h)) hx

/-- At regular points of the countably many base tests all
three intrinsic conditions on the heights hold. -/
theorem regular_of_basis {b : Set (Set ℝ)} (hb : IsTopologicalBasis b) {x : X}
    (h₁ : ∀ V ∈ b, x ∉ frontier (windowHit s V))
    (h₂ : ∀ V ∈ b, x ∉ frontier (windowDouble s V)) : RegularHeight s x := by
  constructor
  · intro t ht
    obtain ⟨V,hV,htv,hsub⟩ := hb.exists_subset_of_mem_open (show t ∈ (s x : Set ℝ)ᶜ from ht)
      (s x).finite_toSet.isClosed.isOpen_compl
    refine ⟨V, hb.isOpen hV, htv, ?_⟩
    filter_upwards [local_match (h₁ V hV)] with y hy hn
    obtain ⟨u,hu,hu'⟩ := hy.mp hn
    exact hsub hu' hu
  · intro t _
    have h : IsClosed ((s x : Set ℝ) \ {t}) := (s x).finite_toSet.sdiff.isClosed
    obtain ⟨V,hV,htv,hsub⟩ := hb.exists_subset_of_mem_open
      (show t ∈ ((s x : Set ℝ) \ {t})ᶜ by simp) h.isOpen_compl
    have he (u : ℝ) (hu : u ∈ (s x : Set ℝ) ∩ V) : u = t := by
      by_contra hn
      exact hsub hu.2 ⟨hu.1, hn⟩
    refine ⟨V, hb.isOpen hV, htv, ?_⟩
    filter_upwards [local_match (h₂ V hV)] with y hy hn
    exact hy.mp hn (fun u hu v hv => (he u hu).trans (he v hv).symm)
  · intro t ht U ho htu
    obtain ⟨V,hV,htv,hsub⟩ := hb.exists_subset_of_mem_open htu ho
    filter_upwards [local_match (h₁ V hV)] with y hy
    obtain ⟨u,hu,huv⟩ := hy.mpr ⟨t,ht,htv⟩
    exact ⟨u,hu,hsub huv⟩

theorem dense_regular_heights [BaireSpace X] {b : Set (Set ℝ)}
    (hb : IsTopologicalBasis b) (hc : b.Countable)
    (h₁ : ∀ V ∈ b, Dense (frontier (windowHit s V))ᶜ)
    (h₂ : ∀ V ∈ b, Dense (frontier (windowDouble s V))ᶜ) :
    Dense {x | RegularHeight s x} := by
  have : Countable b := hc.to_subtype
  let f : b ⊕ b → Set X := Sum.elim (fun V => (frontier (windowHit s V))ᶜ)
    (fun V => (frontier (windowDouble s V))ᶜ)
  have ho : ∀ i, IsOpen (f i) := by intro i; cases i <;> exact isClosed_frontier.isOpen_compl
  have hd : ∀ i, Dense (f i) := by
    rintro (V | V)
    · exact h₁ _ V.property
    · exact h₂ _ V.property
  apply (dense_iInter_of_isOpen ho hd).mono
  intro x hx
  exact regular_of_basis hb (fun V hV => mem_iInter.mp hx (.inl ⟨V,hV⟩))
    (fun V hV => mem_iInter.mp hx (.inr ⟨V,hV⟩))

theorem RegularHeight.restrict {Y : Type*} [TopologicalSpace Y] {f : Y → X}
    (hf : Continuous f) {y : Y} (h : RegularHeight s (f y)) : RegularHeight (s ∘ f) y := by
  constructor
  · intro t ht
    obtain ⟨V,hv,ht,he⟩ := h.avoid t ht
    exact ⟨V,hv,ht,(hf.tendsto y).eventually he⟩
  · intro t ht
    obtain ⟨V,hv,ht,he⟩ := h.isolate t ht
    exact ⟨V,hv,ht,(hf.tendsto y).eventually he⟩
  · intro t ht V hV hv
    exact (hf.tendsto y).eventually (h.persist t ht V hV hv)


/-- On any base consisting of regular points the heights form
a closed family of locally continuous graphs. -/
theorem regular_family (h : ∀ x, RegularHeight s x)
    (hb : ∀ x, ∃ a b : ℝ, ∀ᶠ y in 𝓝 x, (s y : Set ℝ) ⊆ Icc a b) : HeightFamily s := by
  classical
  refine ⟨?_, hb, ?_⟩
  · apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨V,hv,ht,he⟩ := (h z.1).avoid z.2 hz
    filter_upwards [(continuous_fst.tendsto z).eventually he,
      (continuous_snd.tendsto z).eventually (hv.mem_nhds ht)] with w hw hw' hn
    exact hw ⟨_,hn,hw'⟩
  · intro x t ht
    obtain ⟨V,hv,htv,he⟩ := (h x).isolate t ht
    let f (y : X) := if hy : y ∈ windowHit s V then hy.choose else 0
    have hf (y) (hy : y ∈ windowHit s V) : f y ∈ (s y : Set ℝ) ∩ V := by
      simp only [f, dite_eq_left hy]
      exact hy.choose_spec
    have huniq : ∀ᶠ y in 𝓝 x, ∀ u ∈ V, u ∈ s y ↔ u = f y := by
      filter_upwards [he, (h x).persist t ht V hv htv] with y hy hy' u hu
      have he' : ((s y : Set ℝ) ∩ V).Subsingleton := not_not.mp hy
      exact ⟨fun h => he' ⟨h,hu⟩ (hf y hy'), fun h => h.symm ▸ (hf y hy').1⟩
    have heq : f x = t := ((huniq.self_of_nhds t htv).mp ht).symm
    refine ⟨V, hv, htv, f, heq, ?_, huniq⟩
    apply tendsto_nhds.mpr
    intro U ho hu
    filter_upwards [huniq, (h x).persist t ht (V ∩ U) (hv.inter ho) ⟨htv,heq ▸ hu⟩]
      with y hy hy'
    obtain ⟨u,hum,huv,huu⟩ := hy'
    exact show f y ∈ U from (hy u huv).mp hum ▸ huu



/-- Keep only the heights with the given label. -/
def labeled (s : X → Finset ℝ) (Q : Set (X × ℝ)) (x : X) : Finset ℝ :=
  by classical exact (s x).filter (fun t => (x,t) ∈ Q)

omit [TopologicalSpace X] in
@[simp] theorem mem_labeled {Q : Set (X × ℝ)} {x : X} {t : ℝ} :
    t ∈ labeled s Q x ↔ t ∈ s x ∧ (x,t) ∈ Q := by simp [labeled]

theorem section_label [PreconnectedSpace X] {Q : Set (X × ℝ)}
    {f : X → ℝ} (hf : Continuous f) (h : ∀ x, f x ∈ s x)
    (hp : ∀ x, RegularHeight (labeled s Q) x)
    (hn : ∀ x, RegularHeight (labeled s Qᶜ) x) :
    (∀ x, (x,f x) ∈ Q) ∨ ∀ x, (x,f x) ∉ Q := by
  have ho (R : Set (X × ℝ)) (hr : ∀ x, RegularHeight (labeled s R) x) :
      IsOpen {x | (x,f x) ∉ R} := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨V,hv,ht,he⟩ := (hr x).avoid (f x) (fun h => hx (mem_labeled.mp h).2)
    filter_upwards [he, (hf.tendsto x).eventually (hv.mem_nhds ht)] with y hy hy' hq
    exact hy ⟨f y, mem_labeled.mpr ⟨h y,hq⟩,hy'⟩
  by_contra hh
  push Not at hh
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := hh
  obtain ⟨z,_,hz,hz'⟩ := isPreconnected_univ _ _ (ho _ hp) (ho _ hn)
    (fun x _ => by by_cases he : (x,f x) ∈ Q <;> simp [he])
    ⟨x,mem_univ _,hx⟩ ⟨y,mem_univ _,not_not.mpr hy⟩
  exact hz' hz



def containedWindow (s : X → Finset ℝ) (a b : ℝ) := {x | (s x : Set ℝ) ⊆ Icc a b}

def locallyBoundedHeight (s : X → Finset ℝ) (x : X) : Prop :=
  ∃ a b : ℝ, ∀ᶠ y in 𝓝 x, y ∈ containedWindow s a b

theorem dense_bounded_heights [BaireSpace X]
    (h : ∀ a b : ℝ, Dense (frontier (containedWindow s a b))ᶜ) :
    Dense {x | locallyBoundedHeight s x} := by
  let f : ℚ × ℚ → Set X := fun z => (frontier (containedWindow s z.1 z.2))ᶜ
  have ho : ∀ z, IsOpen (f z) := fun _ => isClosed_frontier.isOpen_compl
  have hd : ∀ z, Dense (f z) := fun _ => h _ _
  apply (dense_iInter_of_isOpen ho hd).mono
  intro x hx
  obtain ⟨a,ha⟩ := (s x).finite_toSet.bddBelow
  obtain ⟨b,hb⟩ := (s x).finite_toSet.bddAbove
  obtain ⟨q,hq⟩ := exists_rat_lt a
  obtain ⟨r,hr⟩ := exists_rat_gt b
  refine ⟨q,r,?_⟩
  have hh : x ∉ frontier (containedWindow s q r) := mem_iInter.mp hx (q,r)
  filter_upwards [local_match hh] with y hy
  exact hy.mpr (fun _ ht => ⟨hq.le.trans (ha ht), (hb ht).trans hr.le⟩)

theorem dense_regular_intervals [BaireSpace X]
    (h₁ : ∀ a b, Dense (frontier (windowHit s (Ioo a b)))ᶜ)
    (h₂ : ∀ a b, Dense (frontier (windowDouble s (Ioo a b)))ᶜ) :
    Dense {x | RegularHeight s x} := by
  apply dense_regular_heights Real.isTopologicalBasis_Ioo_rat
  · exact countable_iUnion fun _ => countable_iUnion fun _ =>
      countable_iUnion fun _ => countable_singleton _
  · intro V hV
    simp only [mem_iUnion,mem_singleton_iff] at hV
    obtain ⟨q,r,_,rfl⟩ := hV
    exact h₁ _ _
  · intro V hV
    simp only [mem_iUnion,mem_singleton_iff] at hV
    obtain ⟨q,r,_,rfl⟩ := hV
    exact h₂ _ _

/-- Lower-dimensional decompositions compatible with a dense
regular locus can have exceptions only on their thin cells. -/
theorem open_compatible {S B : Set X} (h : Dense S) (hb : IsOpen B)
    (hs : B ⊆ S ∨ Disjoint B S) : B ⊆ S := by
  rcases hs with hs | hs
  · exact hs
  · intro x hx
    obtain ⟨y,hy,hy'⟩ := h.inter_open_nonempty _ hb ⟨x,hx⟩
    exact (Set.disjoint_left.mp hs hy hy').elim


end

end SharpLN.Presentation
