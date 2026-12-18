module

public import SharpLN.CellLifting
public import SharpLN.CompactPullbacks
public import SharpLN.ExhaustedWalls
public import SharpLN.OrderedWalls

@[expose] public section

/-!
# Lifting cells with compact presentations (§8.3)

The construction works for cells which have a coordinate
chart but are not known to be definable in the original
structure. A compact support agrees with the ambient cell
over its open projected domain.
-/

namespace SharpLN.Presentation.CellChart

open LN Set

set_option autoImplicit false

noncomputable section

variable {n k l F D : ℕ} {R : Blocks} {E : ℕ → ℕ}
variable {B : Set (RealSpace n)} {T : Set (RealSpace k)} (c : CellChart B k)

def compose (d : CellChart T l) (h : T ⊆ project c.index '' B) : CellChart (c.lift T) l := by
  let e := d.index.trans c.index
  have he : project e '' c.lift T = project d.index '' T := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨project c.index u,hu.2,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      have hb := c.back (h hy)
      refine ⟨c.decode y,⟨hb.1,show project c.index (c.decode y) ∈ T from hb.2.symm ▸ hy⟩,?_⟩
      exact congrArg (project d.index) hb.2
  refine ⟨e,c.decode ∘ d.decode,?_,?_,he.symm ▸ d.open_image⟩
  · intro x hx
    change c.decode (d.decode (project d.index (project c.index x))) = x
    rw [d.recover _ hx.2,c.recover _ hx.1]
  · rw [he]
    exact c.continuous.comp d.continuous (fun _ hy => h (d.back hy).1)

theorem project_strip : project c.extendIndex '' stripOver B = stripOver (project c.index '' B) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [c.extendIndex_eq]
    simp only [stripOver,mem_ofPred_eq,Fin.init_snoc,Fin.snoc_last]
    exact ⟨mem_image_of_mem _ hx.1,hx.2⟩
  · rintro ⟨⟨x,hx,he⟩,ht⟩
    refine ⟨Fin.snoc x (z (Fin.last k)),by simpa [stripOver,hx] using ht,?_⟩
    rw [c.extendIndex_snoc,he,Fin.snoc_init_self]

/-- The extended chart keeps the new vertical coordinate. -/
def stripChart : CellChart (stripOver B) (k+1) := by
  let f := c.decode ∘ (Fin.init : RealSpace (k+1) → RealSpace k)
  let t (z : RealSpace (k+1)) := z (Fin.last k)
  refine ⟨c.extendIndex,fun z => Fin.snoc (f z) (t z),?_,?_,?_⟩
  · intro z hz
    simp [extendIndex_eq,f,t,c.recover _ hz.1]
  · rw [project_strip]
    exact snoc_cont (c.continuous.comp init_cont.continuousOn fun _ h => h.1)
      (continuous_apply _).continuousOn
  · rw [project_strip]
    exact (c.open_image.preimage init_cont).inter (isOpen_Ioo.preimage (continuous_apply _))

/-- The compact support has no extra points over the
open image of the coordinates. -/
def BackedBy (K : Compact n) :=
  B ⊆ K ∧ ∀ z ∈ K, project c.index z ∈ project c.index '' B → z ∈ B

theorem backedBy_closure {K : Compact n} (h : (K : Set (RealSpace n)) = closure B) :
    c.BackedBy K := by
  change B ⊆ (K : Set (RealSpace n)) ∧ ∀ z ∈ (K : Set (RealSpace n)), _
  rw [h]
  exact ⟨subset_closure,fun _ hz => c.over_image hz⟩

theorem backedBy_strip {K : Compact n} (h : c.BackedBy K) :
    c.stripChart.BackedBy (product K (cube 1)) := by
  constructor
  · intro z hz
    apply (mem_product K (cube 1) z).mpr
    have he (i : Fin 1) : right n 1 i = Fin.last n := by
      apply Fin.ext; simp [right,Fin.eq_zero i]
    exact ⟨h.1 hz.1,fun i => by simpa [project,he] using hz.2.1.le,
      fun i => by simpa [project,he] using hz.2.2.le⟩
  · intro z hz hp
    change project c.extendIndex z ∈ project c.extendIndex '' stripOver B at hp
    rw [project_strip,c.extendIndex_eq] at hp
    simp only [stripOver, mem_ofPred_eq,Fin.init_snoc,Fin.snoc_last] at hp
    exact ⟨h.2 _ ((mem_product _ _ _).mp hz).1 hp.1,hp.2⟩

theorem lift_backed {K : Compact n} (h : c.BackedBy K) (ht : T ⊆ project c.index '' B) :
    c.lift T = (K : Set (RealSpace n)) ∩ project c.index ⁻¹' T :=
  Set.ext fun _ => ⟨fun hx => ⟨h.1 hx.1,hx.2⟩,fun hx => ⟨h.2 _ hx.1 (ht hx.2),hx.2⟩⟩

theorem lift_exhausted {K : Compact n} (h : c.BackedBy K) (ht : T ⊆ project c.index '' B)
    (src : SourceEstimate R E) (hK : K ∈ family (sources R) n F D)
    (hT : Exhausted R T F D) : Exhausted R (c.lift T) (F+F)
      (levelDegree E (F+F) (productDegree D (D+D)) 3) := by
  obtain ⟨p,hm,hp,he⟩ := hT
  let q i := compactPull K c.index (p i)
  refine ⟨q,?_,fun i => src.compactPull_cost hK (hp i) c.index,?_⟩
  · intro i j hij
    change (q i : Set (RealSpace n)) ⊆ (q j : Set (RealSpace n))
    simp only [q,coe_compactPull]
    exact fun _ hx => ⟨hx.1,hm hij hx.2⟩
  · rw [lift_backed c h ht, ← he]
    simp only [q,coe_compactPull,preimage_iUnion,inter_iUnion]

theorem lift_gap {K U : Compact n} (h : c.BackedBy K) (ht : T ⊆ project c.index '' B)
    (hu : (U : Set (RealSpace n)) = closure (c.lift T))
    {L : Compact k} (hl : (L : Set (RealSpace k)) = closure T \ T) :
    (compactPull U c.index L : Set (RealSpace n)) = closure (c.lift T) \ c.lift T := by
  have hsub : c.lift T ⊆ (K : Set (RealSpace n)) ∩ project c.index ⁻¹' closure T :=
    fun _ hx => ⟨h.1 hx.1,subset_closure hx.2⟩
  have hh := closure_minimal hsub (K.isCompact.isClosed.inter (isClosed_closure.preimage (continuous_project _)))
  rw [coe_compactPull,hu,hl]
  ext x
  exact and_congr_right fun hx => ⟨fun he hy => he.2 hy.2,
    fun hn => ⟨(hh hx).2, fun he => hn ⟨h.2 _ (hh hx).1 (ht he),he⟩⟩⟩

end

end SharpLN.Presentation.CellChart
