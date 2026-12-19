module

public import PeriodDiagram.Partition

@[expose] public section

/-!
# Triangulating the parameter space

Numbered barycentric coordinates give a saturated
union of open faces. Points in the same open face
give identical answers to the diagram tests.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes MeasureTheory
open SharpPeriods.Volumes hiding Fits
open SharpPeriods.Cycles SharpPeriods.Cycles.Size SharpPeriods.Triangulating
open SharpLN.Delineation SharpPeriods.Cycles.Transport.Flags
open scoped Classical

namespace SharpPeriods.Diagram

variable {a N j : ℕ} (s : Finset (RPoly a))

structure Base (N j : ℕ) where
  dim : ℕ
  size : Fits N j dim
  model : Set (RealSpace dim)
  simplex : model ⊆ std (Fin dim)
  saturated : Saturated model
  homeo : RealSpace a ≃ₜ model
  graph : Graph (height N j) 0 id (Subtype.val ∘ homeo)
  compatible : ∀ x y, support (homeo x).val = support (homeo y).val → Agrees s x y

def parameter (a : ℕ) := ordinary (fun _ : RealSpace 0 => (univ : Set (RealSpace a)))

abbrev ParameterChart := Triangulating.Labelled (standard a) (parameter a)
  (fun (i : s) (_ : RealSpace 0) => strictTest i.val) univ N j

theorem param_locus (Q : Set (RealSpace a)) :
    (standard a).incidence (fun _ : RealSpace 0 => Q) = suffix ⁻¹' Q := by
  ext x
  exact Iff.of_eq (congrArg (fun R => suffix x ∈ R) (image_id Q))

theorem parameter_chart (ha : Fits N j a) (hs : ListBound s (height N j)) :
    Nonempty (ParameterChart (N := N) (j := j+100) s) := by
  have hn : Fits N j (0+a) := by simpa using ha
  have hc : Fits N j (Fintype.card s) := by rw [Fintype.card_coe]; exact hs.card
  have hh (Q : Set (RealSpace a)) (hq : Low N j (· ∈ Q)) :
      Low N j (· ∈ (standard a).incidence (fun _ : RealSpace 0 => Q)) := by
    rw [param_locus]
    exact hq.copy (Copy.right _ _)
  have hp (i : s) : Low N j (· ∈ strictTest i.val) := Signs.strict (hs.degree _ i.2) (one_le_height _ _)
  obtain ⟨r,_,hr⟩ := Elementary.hardt (B := parameter a) hn hc (hh univ (Low.always True))
    (hh ∅ (Low.always False)) (fun i => hh _ (hp i))
  exact hr _ univ_nonempty (fun x _ y _ _ _ => by rw [Subsingleton.elim x y])

namespace ParameterChart

variable {s} (L : ParameterChart (N := N) (j := j) s)

def root : ↥(univ : Set (RealSpace 0)) := ⟨0,mem_univ _⟩

def point (x : RealSpace a) : (parameter a).total univ := ⟨(0,x),mem_univ _,mem_univ _⟩

def coordinates : RealSpace a ≃ₜ L.product.model where
  toFun x := L.product.project (point x)
  invFun x := L.product.run (root,x)
  left_inv x := L.product.run_project (point x)
  right_inv y := congrArg Prod.snd (L.product.homeo.left_inv (root,y))
  continuous_toFun := L.product.project_continuous.comp ((continuous_const.prodMk continuous_id).subtype_mk _)
  continuous_invFun := L.product.continuous.comp (continuous_const.prodMk continuous_id)

theorem agrees (x y : RealSpace a) (he : support (L.coordinates x).val = support (L.coordinates y).val) :
    Agrees s x y := by
  intro p hp
  let i : s := ⟨p,hp⟩
  let P := fun _ : RealSpace 0 => strictTest i.val
  have ht (z : RealSpace a) : (L.coordinates z).val ∈ unionFaces (L.product.parts P) ↔ 0 < MvPolynomial.eval z p := by
    have h := L.product.labels P (L.preserves i) (root,L.coordinates z)
    change _ ↔ 0 < MvPolynomial.eval (L.coordinates.symm (L.coordinates z)) p at h
    rwa [Homeomorph.symm_apply_apply] at h
  rw [← ht,← ht]
  exact ⟨fun ⟨_,r,hr,hx⟩ => ⟨(L.coordinates y).2.1,r,hr,he.symm.trans hx⟩,
    fun ⟨_,r,hr,hy⟩ => ⟨(L.coordinates x).2.1,r,hr,he.trans hy⟩⟩

def base (ha : Fits N j a) : Base s N (j+8) where
  dim := L.chart.dim
  size := L.description.size.widen (by omega)
  model := L.product.model
  simplex := fun _ h => h.1
  saturated := fun _ ⟨_,r,hr,hx⟩ _ hy he => ⟨hy,r,hr,he.trans hx⟩
  homeo := L.coordinates
  graph := by
    have hh := L.product.graph L.description (Low.always True) (by simpa using ha)
    have ht := Tests.specialize hh root.property
    have he : Graph (height N (j+8)) 0 (Subtype.val : L.product.model → _) L.coordinates.symm :=
      Graph.of_signs ht (range_sub _) (fun x => (L.product.realize_eq root x).symm)
    exact (he.flip.reindex L.coordinates.surjective).congr (fun x => L.coordinates.symm_apply_apply x) (fun _ => rfl)
  compatible := L.agrees

end ParameterChart

theorem base (ha : Fits N j a) (hs : ListBound s (height N j)) : Nonempty (Base s N (j+108)) := by
  obtain ⟨L⟩ := parameter_chart s ha hs
  exact ⟨L.base (ha.widen (by omega))⟩

end SharpPeriods.Diagram

end

/-!
## Contracting the parameter cells

One test per vertex of the parameter model decides
whether that coordinate is positive. On the
resulting pieces the straight segment stays in
the same open face.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes MeasureTheory
open SharpPeriods.Volumes hiding Fits
open SharpPeriods.Cycles SharpPeriods.Cycles.Size SharpPeriods.Triangulating
open SharpLN.Delineation SharpPeriods.Cycles.Transport.Flags
open scoped Classical

namespace SharpPeriods.Diagram

local notation "I" => unitInterval

variable {a c N j : ℕ}

structure Contraction (U : Set (RealSpace a)) where
  hom : C((U × I) × U,↥U)
  start : ∀ t u, hom ((t,0),u) = t
  finish : ∀ t u, hom ((t,1),u) = u
  stay : ∀ t u, hom ((t,u),t) = t

theorem same_mix {x y : RealSpace c} (hx : x ∈ std (Fin c)) (hy : y ∈ std (Fin c))
    (he : support y = support x) (t : I) : support (mix t x y) = support x := by
  rcases eq_or_lt_of_le t.2.1 with ht|ht
  · rw [show t = 0 from Subtype.ext ht.symm,mix_zero]
  ext i
  simp only [mem_support,mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases h : x i = 0
  · have hz : y i = 0 := by_contra fun hb => (support_same he i).mp hb h
    simp [h,hz]
  · exact iff_of_true (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.2.2) (hx.1 i))
      (mul_pos ht (lt_of_le_of_ne' (hy.1 i) ((support_same he i).mpr h)))).ne' h

namespace Base

variable {s : Finset (RPoly a)} (V : Base s N j) (t : RealSpace a)

def index (x : RealSpace a) := support (V.homeo x).val

def cell := {y | V.index y = V.index t}

theorem uniform : Uniform s (V.cell t) := fun _ hx _ hy => V.compatible _ _ (hx.trans hy.symm)

theorem coordinate (ha : Fits N j a) (i : Fin V.dim) : Low N (j+4) (fun x => i ∈ V.index x) := by
  have h₁ : Low N j (fun z => Trace id (Subtype.val ∘ V.homeo) (initial z) (suffix z)) := by
    have h := V.graph
    unfold Graph Test at h
    rwa [price.zero] at h
  have h₂ : Low N j (fun z : RealSpace (a+V.dim) => 0 < suffix z i) :=
    (Tests.positive (Rep.coordinate (Copy.right a V.dim) i) le_rfl).mono (one_le_height _ _)
  have hh := (h₁.both h₂).ex (fits_add ha V.size)
  refine hh.iff fun x => ?_
  have hv := (V.simplex (V.homeo x).2).1 i
  simp only [initial_append,suffix_append,Trace,id_eq,Function.comp_apply,index,mem_support]
  exact ⟨fun ⟨_,⟨_,rfl,rfl⟩,he⟩ => he.ne',fun he => ⟨_,⟨x,rfl,rfl⟩,lt_of_le_of_ne' hv he⟩⟩

theorem tests (ha : Fits N j a) : ∃ r : Finset (RPoly a), ListBound r (height N (j+5)) ∧
    ∀ x y, Agrees r x y → V.index x = V.index y := by
  have hd : Fits N (j+4) (Fintype.card (Fin V.dim)) := by
    rw [Fintype.card_fin]
    exact V.size.widen (by omega)
  obtain ⟨r,hr,he⟩ := common (f := fun i => {x | i ∈ V.index x}) (V.coordinate ha) hd
  exact ⟨r,hr,fun x y h => Finset.ext fun i => he i x y h⟩

theorem cell_signs {r : Finset (RPoly a)} {d : ℕ} (hr : ListBound r d)
    (he : ∀ x y, Agrees r x y → V.index x = V.index y) : Signs (V.cell t) d :=
  ⟨r,fun x y h => by change V.index x = _ ↔ V.index y = _; rw [he x y h],hr⟩

abbrev PathInput := (V.cell t × I) × V.cell t

def middle (z : V.PathInput t) := mix z.1.2 (V.homeo z.1.1.val).val (V.homeo z.2.val).val

theorem middle_mem (z : V.PathInput t) : V.middle t z ∈ V.model ∧ support (V.middle t z) = V.index t := by
  have hx := V.simplex (V.homeo z.1.1.val).2
  have hy := V.simplex (V.homeo z.2.val).2
  have he := same_mix hx hy (z.2.2.trans z.1.1.2.symm) z.1.2
  exact ⟨V.saturated _ (V.homeo z.1.1.val).2 _ (mix_mem _ hx hy) he,he.trans z.1.1.2⟩

def segment (z : V.PathInput t) : V.cell t :=
  let y : V.model := ⟨V.middle t z,(V.middle_mem t z).1⟩
  ⟨V.homeo.symm y,(congrArg (fun v : V.model => support v.val) (V.homeo.apply_symm_apply y)).trans (V.middle_mem t z).2⟩

theorem segment_eq (z : V.PathInput t) : (V.homeo (V.segment t z).val).val = V.middle t z :=
  congrArg Subtype.val (V.homeo.apply_symm_apply _)

theorem segment_continuous : Continuous (V.segment t) := by
  have h : Continuous (fun u : V.cell t => (V.homeo u.val).val) :=
    continuous_subtype_val.comp (V.homeo.continuous.comp continuous_subtype_val)
  have hm : Continuous (V.middle t) :=
    continuous_mix (continuous_snd.comp continuous_fst) (h.comp (continuous_fst.comp continuous_fst)) (h.comp continuous_snd)
  exact (V.homeo.symm.continuous.comp (hm.subtype_mk _)).subtype_mk _

theorem segment_target {z : V.PathInput t} {w : V.cell t} (hw : V.middle t z = (V.homeo w.val).val) :
    V.segment t z = w := Subtype.ext (V.homeo.injective (Subtype.ext ((V.segment_eq t z).trans hw)))

def contraction : Contraction (V.cell t) where
  hom := ⟨V.segment t,V.segment_continuous t⟩
  start _ _ := V.segment_target t (mix_zero _ _)
  finish _ _ := V.segment_target t (mix_one _ _)
  stay _ _ := V.segment_target t (mix_self _ _)

end Base

end SharpPeriods.Diagram