module

public import PeriodDiagram.Slots

@[expose] public section

/-!
# The graph of the parameter contraction

The interpolation is quadratic in time and the
two lists of model coordinates.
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

variable {a m c d j : ℕ} {U : Set (RealSpace a)} {X Y : Type}

theorem Test.univ : Test d j (· ∈ range (id : RealSpace a → _)) :=
  ⟨∅,fun _ _ _ => iff_of_true (mem_range_self _) (mem_range_self _),by simp,by simp⟩

theorem Test.cross [Fact (4 ≤ d)] {u : X → RealSpace a} {v : Y → RealSpace m}
    (hu : Test d j (· ∈ range u)) (hv : Test d j (· ∈ range v)) :
    Test d (j+1) (· ∈ range (Diagram.cross u v)) := by
  rw [range_cross]
  exact (hu.copy (Copy.left a m)).both (hv.copy (Copy.right a m))

theorem Test.slot (hs : Signs U d) : Test d 0 (· ∈ range (Subtype.val : U → RealSpace a)) := by
  rw [range_sub]
  exact Test.of_signs hs

theorem Test.time [Fact (4 ≤ d)] : Test d 0 (· ∈ range Coordinates.time) := by
  have hv := Rep.var (0 : Fin 1)
  have hh := (Tests.le (Rep.const 0 1) hv le_rfl).inter (Tests.le hv (Rep.const 1 1) le_rfl)
  have he : Test d 0 (fun z : RealSpace 1 => 0 ≤ z 0 ∧ z 0 ≤ 1) :=
    hh.mono ((by decide : 2 ≤ 4).trans (price.large _))
  refine he.iff fun z => ?_
  exact ⟨fun h => ⟨⟨z 0,h⟩,funext (fun i => (congrArg z (Fin.eq_zero i)).symm)⟩,
    fun ⟨x,hx⟩ => hx ▸ x.2⟩

namespace Contraction

def input (U : Set (RealSpace a)) := cross (cross (Subtype.val : U → RealSpace a) Coordinates.time)
  (Subtype.val : U → RealSpace a)

theorem input_inj : Function.Injective (input U) :=
  cross_inj (cross_inj Subtype.val_injective Coordinates.time_inj) Subtype.val_injective

def Plot (C : Contraction U) (d j : ℕ) := Graph d j (input U) (Subtype.val ∘ C.hom)

def interpolate (x : RealSpace (1+(c+c))) : RealSpace c :=
  (1 - initial x 0) • initial (suffix x) + initial x 0 • suffix (suffix x)

theorem quadratic (i : Fin c) : Rep (fun z => interpolate z i) 2 := by
  have ht := Rep.coordinate (Copy.left 1 (c+c)) 0
  have hx := Rep.coordinate ((Copy.left c c).comp (Copy.right 1 (c+c))) i
  have hy := Rep.coordinate ((Copy.right c c).comp (Copy.right 1 (c+c))) i
  exact (((Rep.const 1 1).sub ht).mul hx).add (ht.mul hy)

end Contraction

namespace Base

variable {N : ℕ} {s : Finset (RPoly a)} (V : Base s N j) (t : RealSpace a) [Fact (4 ≤ d)]

theorem plot (hs : Signs (V.cell t) d) (he : height N j ≤ d)
    (hd : 10^(4*(a+V.dim+1)) ≤ d) : (V.contraction t).Plot d 13 := by
  let U := V.cell t
  let C := Contraction.input U
  let A := fun z : V.PathInput t => z.1.1.val
  let B := fun z : V.PathInput t => z.2.val
  let T := fun z : V.PathInput t => Coordinates.time z.1.2
  let F := Subtype.val ∘ V.homeo
  have hc : Test d 2 (· ∈ range C) := ((Test.slot hs).cross Test.time).cross ((Test.slot hs).widen (by decide))
  have hq := (V.graph.bound he).widen (by decide : 0 ≤ 2)
  have hu : Graph d 3 C (F ∘ A) := hq.pre hc
    (((Copy.left a 1).comp (Copy.left (a+1) a)).poly le_rfl) (f := A)
    (fun z => by simp [C,A,Contraction.input,cross]) Function.injective_id
  have hv : Graph d 3 C (F ∘ B) := hq.pre hc ((Copy.right (a+1) a).poly le_rfl) (f := B)
    (fun _ => (suffix_append ..).symm) Function.injective_id
  have ht : Graph d 3 C T := Graph.linear hc (((Copy.right a 1).comp (Copy.left (a+1) a)).poly le_rfl)
    (fun z => by simp [T,C,Contraction.input,cross])
  have hw := (ht.widen (by decide : 3 ≤ 4)).fork (hu.fork hv Contraction.input_inj) Contraction.input_inj
  have hl {m : ℕ} (hm : m ≤ 4*(a+V.dim+1)) := (Nat.pow_le_pow_right (by decide : 0 < 10) hm).trans hd
  have hg : Graph d 5 id (Contraction.interpolate (c := V.dim)) :=
    Graph.quadratic (j := 4) Test.univ Contraction.quadratic (fun _ => rfl)
  have hM : Graph d 9 C (V.middle t) := by
    have hh := hw.post hg (f := join T (join (F ∘ A) (F ∘ B))) (fun _ => rfl) Function.injective_id (hl (by omega))
    refine hh.congr (fun _ => rfl) (fun z => ?_)
    simp only [Function.comp_apply,join,Contraction.interpolate,initial_append,suffix_append]
    rfl
  exact hM.post (hq.flip.widen (by decide : 2 ≤ 9))
    (f := fun z => (V.segment t z).val) (V.segment_eq t)
    (Subtype.val_injective.comp V.homeo.injective) (hl (by omega))

end Base

end SharpPeriods.Diagram

end

/-!
## Lifting a base contraction

The product at a node transports a point by
varying its parameter while keeping its model
coordinates fixed. Different nodes can use
different products.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes MeasureTheory
open SharpPeriods.Volumes hiding Fits
open SharpPeriods.Cycles SharpPeriods.Cycles.Size SharpPeriods.Triangulating
open SharpLN.Delineation
open scoped Classical

namespace SharpPeriods.Diagram.Coordinates

local notation "I" => unitInterval

variable {G : Shape} {a N j d : ℕ} {B : Bundle G (RealSpace a)} {U : Set (RealSpace a)}
    {F : Coordinates B} {i : G.Node}

def ambient : Space (B := B) U i ≃ₜ (B.node i).total U where
  toFun x := ⟨(x.val.1.val,x.val.2),x.val.1.2,x.2⟩
  invFun x := ⟨(⟨x.val.1,x.2.1⟩,x.val.2),x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _

abbrev Local (F : Coordinates B) (i : G.Node) (U : Set (RealSpace a)) (N j : ℕ) :=
  Product (F.frame i) (B.locus i) U N j

namespace Local

variable (L : F.Local i U N j)

def model := L.product.model

def parameterize : U × L.model ≃ₜ Space (B := B) U i := L.product.homeo.trans ambient.symm

def code := cross (Subtype.val : U → RealSpace a) (Subtype.val : L.model → _)

theorem code_inj : Function.Injective L.code := cross_inj Subtype.val_injective Subtype.val_injective

variable (C : Contraction U)

def target (x : (U × I) × Space (B := B) U i) :=
  (C.hom (x.1,x.2.val.1),(L.parameterize.symm x.2).2)

def follow := L.parameterize ∘ L.target C

theorem follow_eq (x : (U × I) × Space (B := B) U i) :
    (L.follow C x).val.1 = C.hom (x.1,x.2.val.1) := rfl

theorem follow_continuous : Continuous (L.follow C) :=
  L.parameterize.continuous.comp ((C.hom.continuous.comp (continuous_fst.prodMk
    (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
    (continuous_snd.comp (L.parameterize.symm.continuous.comp continuous_snd)))

def retract (u : U) : Retraction (B.inside (Subtype.val : U → _) u i) where
  hom := ⟨fun z => L.follow C ((u,z.1),z.2),L.follow_continuous C |>.comp
    ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)⟩
  start x := (L.follow_eq C ((u,0),x)).trans (C.start _ _)
  finish x := by
    change L.parameterize (C.hom ((u,1),x.val.1),(L.parameterize.symm x).2) = x
    rw [C.finish]
    exact L.parameterize.apply_symm_apply x
  stay t x hx := by
    change (L.follow C ((u,t),x)).val.1 = u
    rw [L.follow_eq,show x.val.1 = u from hx,C.stay]

def Draws (d : ℕ) := Graph d 0 L.code ((F.frame i).map ∘ L.product.run)

theorem draws {p : ℕ} (hjp : j ≤ p) (hU : Low N p (· ∈ U)) (ha : Fits N p (a+F.dim i))
    (hd : height N (p+8) ≤ d) : L.Draws d := by
  have hh := L.product.graph (L.description.widen hjp) hU ha
  have he : range L.code = box U L.product.model := by rw [code,range_cross,range_sub,range_sub]; rfl
  exact Graph.of_signs (hh.mono hd) he (fun x => (L.product.realize_eq x.1 x.2).symm)

variable [Fact (4 ≤ d)]

theorem forward (hh : L.Draws d) (hd : 10^(a+L.chart.dim+F.dim i) ≤ d) :
    Graph d 5 L.code ((F.spot U i) ∘ L.parameterize) := by
  have hu := Graph.copy_of_range (Graph.domain hh hd) (Copy.left _ _)
  have hv := hu.fork (Graph.widen hh (by decide : 0 ≤ 4)) L.code_inj
  refine hv.congr (fun _ => rfl) (fun x => ?_)
  exact congrArg₂ Fin.append (initial_append ..) rfl

theorem backward (hh : L.Draws d) (hd : 10^(a+L.chart.dim+F.dim i) ≤ d) :
    Graph d 5 (F.spot U i) (L.code ∘ L.parameterize.symm) :=
  ((L.forward hh hd).flip.reindex L.parameterize.symm.surjective).congr
    (fun x => congrArg _ (L.parameterize.apply_symm_apply x)) (fun _ => rfl)

end Local

end SharpPeriods.Diagram.Coordinates

end

/-!
## Semialgebraic budget for the lifted homotopy

The graph is computed by solving for the model
coordinates at the old point, contracting the
base coordinate and applying the product map.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes MeasureTheory
open SharpPeriods.Volumes hiding Fits
open SharpPeriods.Cycles SharpPeriods.Cycles.Size SharpPeriods.Triangulating
open SharpLN.Delineation
open scoped Classical

namespace SharpPeriods.Diagram.Coordinates.Local

local notation "I" => unitInterval

variable {G : Shape} {a N j d : ℕ} {B : Bundle G (RealSpace a)} {U : Set (RealSpace a)}
    {F : Coordinates B} {i : G.Node} (L : F.Local i U N j) (C : Contraction U) [Fact (4 ≤ d)]

theorem plot (hc : C.Plot d 13) (hu : Signs U d) (hh : L.Draws d)
    (hd : 10^(8*(a+L.chart.dim+F.dim i+1)) ≤ d) :
    Graph d 19 (F.atTime U i) ((F.spot U i) ∘ L.follow C) := by
  have hl {m : ℕ} (hm : m ≤ 8*(a+L.chart.dim+F.dim i+1)) := (Nat.pow_le_pow_right (by decide : 0 < 10) hm).trans hd
  have hv := L.forward hh (hl (by omega))
  have hw := L.backward hh (hl (by omega))
  have ha := hw.domain (hl (by omega))
  have hr : Test d 9 (· ∈ range (F.atTime U i)) :=
    (((Test.slot hu).cross Test.time).widen (by decide : 1 ≤ 8)).cross ha
  let X := (U × I) × Space (B := B) U i
  let r := fun x : X => (x.1,x.2.val.1)
  have hs := Copy.right (a+1) (a+F.dim i)
  have ht := (Copy.left (a+1) (a+F.dim i)).append ((Copy.left a (F.dim i)).comp hs)
  have hz : Graph d 14 (F.atTime U i) (fun x : X => (C.hom (r x)).val) :=
    Graph.pre hc (hr.widen (by decide : 9 ≤ 13)) (ht.poly le_rfl) (f := r)
      (fun z => by simp [r,Contraction.input,atTime,cross,spot]) Contraction.input_inj
  have hy : Graph d 10 (F.atTime U i) (fun x : X => L.code (L.parameterize.symm x.2)) :=
    (hw.widen (by decide : 5 ≤ 9)).pre hr (hs.poly le_rfl) (f := Prod.snd)
      (fun _ => (suffix_append ..).symm) (F.spot_inj U i)
  have hu' : Graph d 10 id (suffix : RealSpace (a+L.chart.dim) → RealSpace L.chart.dim) :=
    Graph.copy_of_range (j := 9) Test.univ (Copy.right _ _)
  have hg : Graph d 14 (F.atTime U i) (fun x : X => (L.parameterize.symm x.2).2.val) := by
    have hp := hy.post hu' (f := fun x : X => L.code (L.parameterize.symm x.2))
      (fun _ => rfl) Function.injective_id (hl (by omega))
    exact hp.congr (fun _ => rfl) (fun _ => suffix_append ..)
  have hf := hz.fork hg (F.atTime_inj i)
  exact hf.post (hv.widen (by decide : 5 ≤ 15)) (f := L.target C) (fun _ => rfl) L.code_inj (hl (by omega))

end SharpPeriods.Diagram.Coordinates.Local

end

/-!
## Effective covers for finite de Rham diagrams

All size estimates are in the elementary iterates
of the period majorant. The cover list is independent
of the cut domain and the initial class.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes MeasureTheory
open SharpPeriods.Volumes hiding Fits
open SharpPeriods.Cycles SharpPeriods.Cycles.Size SharpPeriods.Triangulating
open SharpLN.Delineation
open scoped Classical

namespace SharpPeriods.Diagram

attribute [local irreducible] price height

variable {G : Shape} {a k N l j m d p : ℕ} {B : Bundle G (RealSpace a)}

theorem hierarchy (N : ℕ) (h : j ≤ l) : height N j ≤ height N l := (fits_height N j).widen h

theorem height_fact (N j : ℕ) : Fact (4 ≤ height N j) :=
  ⟨(Fits.const N (by decide : 4 ≤ 2^20)).widen (Nat.zero_le _)⟩

theorem exponent_size (ha : Fits N j a) (hm : Fits N j m) (hp : Fits N j p) :
    Fits N (j+5) (10^(8*(a+m+p+1))) := by
  have he := ((ha.add hm).add hp).add (Fits.one N)
  have hv := (Fits.const N (by decide : 8 ≤ 2^20)).mul he
  exact ((Fits.const N (by decide : 10 ≤ 2^20)).pow hv).widen (by omega)

namespace Geometry

variable (T : Geometry B k N)

theorem Cover.widen {T : Geometry B k N} (h : T.Cover m) (he : m ≤ d) : T.Cover d := by
  obtain ⟨s,hs,h⟩ := h
  refine ⟨s,hs.mono he,fun t ht => ?_⟩
  obtain ⟨U,hU,hv,⟨S⟩⟩ := h t ht
  exact ⟨U,hU,hv,⟨S.widen he⟩⟩

theorem cover : T.Cover (height N 240) := by
  have ha : Fits N 0 a := Fits.start T.small.slots
  obtain ⟨s,hs,hS⟩ := T.partition
  obtain ⟨V⟩ := base s (ha.widen (by decide : 0 ≤ 106)) hs
  obtain ⟨r,hr,hv⟩ := V.tests (ha.widen (by decide))
  refine ⟨r,hr.mono (hierarchy _ (by decide)),fun t ht => ?_⟩
  let U := V.cell t
  let C := V.contraction t
  let d := height N 230
  let _ := height_fact N 230
  have hU : t ∈ U := rfl
  obtain ⟨hu,hL,h,hc⟩ := hS U ⟨t,hU⟩ (V.uniform t) t hU ht
  have he : Low N 219 (· ∈ U) := V.cell_signs t hr hv
  have he' : Signs U d := he.widen (by decide : 219 ≤ 230)
  let L (i : G.Node) : T.coords.Local i U N 100 := (hL i).some
  let H : B.homs (p := (Subtype.val : U → _)) := fun u i => (L i).retract C u
  have hC : C.Plot d 13 := by
    have hm : Fits N 214 V.dim := V.size
    have hx := exponent_size (ha.widen (by decide : 0 ≤ 214)) hm
      ((Fits.one N).widen (by decide : 0 ≤ 214))
    exact V.plot t he' (hierarchy _ (by decide)) ((Nat.pow_le_pow_right (by decide : 0 < 10)
      (show 4*(a+V.dim+1) ≤ 8*(a+V.dim+1+1) by omega)).trans (hx.widen (by decide : 219 ≤ 230)))
  have hh i : Graph (height N 240) 0 (T.coords.atTime U i) (T.coords.homotopy H i) := by
    have hm := Fits.start (T.small.size i)
    have hq : (L i).Draws d := (L i).draws (by decide : 100 ≤ 219) he
      (hm.widen (by decide)) (hierarchy _ (by decide))
    have hp := (Fits.start ((Nat.le_add_left ..).trans (T.small.size i))).widen (by decide : 0 ≤ 100)
    have hb := (exponent_size (ha.widen (by decide)) (L i).description.size hp).widen (by decide : 105 ≤ 230)
    have hg := (L i).plot C hC he' hq hb
    have hk := price.within (fits_height N 230) (Fits.const N (by decide : 19 ≤ 2^20))
    exact (Graph.flatten.mpr hg).bound (hk.widen (by decide : 232 ≤ 240))
  exact ⟨U,hu,fun x hx => (hv t x hx).symm,⟨⟨h,hc,H,he.widen (by decide : 219 ≤ 240),hh⟩⟩⟩

end Geometry

end SharpPeriods.Diagram