module

public import FamilyVertical
public import FamilyFlags

/-! # Gluing the uniformly indexed columns -/

@[expose] public section
noncomputable section
open Set
namespace Speissegger.Strata.Family
open Question Orders
open FamilyQuestion (fibre)

variable {A ι κ : Type}

theorem cells_sum (W : ι → Set (A × Plane)) (T : κ → Set (A × Plane)) (a : A) :
    cells (Sum.elim W T) a = cells W a ∪ cells T a := by
  ext H
  constructor
  · rintro ⟨hne,i | j,e⟩
    · exact .inl ⟨hne,i,e⟩
    exact .inr ⟨hne,j,e⟩
  rintro (⟨hne,i,e⟩ | ⟨hne,j,e⟩)
  · exact ⟨hne,.inl i,e⟩
  exact ⟨hne,.inr j,e⟩

variable {L : FirstOrder.Language.{0,0}} [L.Structure ℝ] [Orders.Field L]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Plane → Plane}

omit [Orders.Field L] [FiniteDimensional ℝ A] in
private theorem package [Finite ι] {U : ι → Set (A × Plane)} {M : Set (A × Plane)}
    (hU : ∀ i, Defined L (U i)) (hM : Defined L M)
    (h : ∀ a, Planar (atParam V a) (cells U a) (markedFlag (fibre M a))) :
    ∃ (m : ℕ) (W : Fin m → Set (A × Plane)) (g : A → Set Plane → Bool),
      Uniform L V W g := by
  let _ := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let W := U ∘ e.symm
  let g := fun a => markedFlag (fibre M a)
  refine ⟨_,W,g,fun i => ⟨hU _,?_⟩,fun a => ?_⟩
  · have k : Defined L {p | p ∈ W i ∧ p ∈ M} := (hU _).inter hM
    simp only [g,markedFlag_spec]
    exact k.ex
  have eq : cells W a = cells U a := by
    ext H
    constructor
    · rintro ⟨hne,i,hi⟩
      exact ⟨hne,_,hi⟩
    rintro ⟨hne,i,hi⟩
    exact ⟨hne,e i,by simpa only [W,Function.comp_apply,Equiv.symm_apply_apply] using hi⟩
  rw [eq]
  exact h a

/-- One list works for any ordered-field language satisfying the three
one-variable tameness tests and uniform finiteness of line fibres. -/
theorem decompose (hv : Orders.Map L V) (ht : Tame L) (hb : BoundedFibres L)
    (hh : ∀ a, Orders.Map (over (atParam V a)) (atParam V a)) :
    ∃ (m : ℕ) (W : Fin m → Set (A × Plane)) (g : A → Set Plane → Bool),
      Uniform L V W g := by
  obtain ⟨n,F,hF,hcuts⟩ := ranked hv ht hb hh
  let E := baseCuts V F
  have he : Defined L E := base_named hv hF
  have hf : ∀ a, (fibre E a).Finite := base_finite hv hF ht
  obtain ⟨b,hb'⟩ := hb he hf
  let W := layer (b := b) E F
  have hw : ∀ i, Defined L (W i) := layer_named he hf hF
  let B := rims (onLine V W)
  have hd : Defined L B := rims_named (onLine_named hv hw)
  have hg : ∀ w, (fibre B w).Finite := rims_finite (onLine_named hv hw) ht
  obtain ⟨c,hc⟩ := hb hd hg
  let T := vertical (b := b) (c := c) E B
  let U := Sum.elim W T
  have hu : ∀ i, Defined L (U i) := by
    rintro (i | j)
    · exact hw i
    exact vertical_named he hf hd hg j
  apply package hu (marked_named hv hF he hd)
  intro a
  let v := atParam V a
  let D := fibre E a
  let G := heights F a
  let C := fun x => fibre B (a,x)
  have hl : cells W a = layers D G := layer_eq (hf a) (hb' a)
  have hk : cells U a = columns D G C := by
    rw [show cells U a = cells W a ∪ cells T a from cells_sum W T a,hl,
      show cells T a = ⋃ x ∈ D, verticals x (C x) from vertical_eq hf hg a (hb' a) (fun x => hc _)]
    rfl
  rw [hk]
  change Planar v (columns D G C) (markedFlag (marked v D G C))
  have hr : ∀ I ∈ intervals D, Ready v (range (labels v)) G I := fun _ hi => base_ready (hf a) hi
  have hG : G.Finite := finite_range _
  have hC : ∀ x ∈ D, (C x).Finite := fun x _ => hg (a,x)
  have hi : Incident (columns D G C) := by
    refine incident (hf a) hG hr hC (fun x _ R hR H hH => ?_)
    exact vertical_agrees (hg _) hR (.inr ⟨H,hl.symm ▸ hH,rfl⟩)
  refine ⟨partition (hf a) hG hr hC,hi,fun _ h _ k => same_projection hG hr h k,?_⟩
  rintro H (h | h)
  · obtain ⟨I,hI,hH⟩ := mem_iUnion₂.mp h
    have k := hr _ hI
    have hN := k.shape (intervals_open (hf a) hI) hG (hcuts a).1 (intervals_named (hf a) hI) hH
    exact ⟨hN.1,layer_flag (hf a) hG hr h,
      label_signs fun _ hD => k.uniform hG (hcuts a).2 hH hD⟩
  obtain ⟨x,hx,hH⟩ := mem_iUnion₂.mp h
  have hs := label_signs (v := v) (fun _ hD => vertical_agrees (hg _) hH (.inl hD))
  refine ⟨?_,vertical_flag hx (hC x hx) hH hs.1,hs⟩
  rcases hH with ⟨y,_,rfl⟩ | ⟨I,hI,rfl⟩
  · exact .singleton _
  let p := Orders.Map.var (L := over v) (X := Plane)
  exact (p.fst.test (.singleton x)).inter (p.snd.test (intervals_named (hC x hx) hI))

end Speissegger.Strata.Family
