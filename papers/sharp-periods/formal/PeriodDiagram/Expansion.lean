module

public import PeriodDiagram.Forms

@[expose] public section

/-!
# Reading simplices transported in a diagram

On a correct family the output parameter is already
known. Substituting it in the joint graph gives the
simplex graph in the embedded fiber without projection.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.Volumes SharpPeriods.Boxes MeasureTheory
open Chains
open scoped Classical

namespace SharpPeriods.Diagram.Coordinates

variable {G : Shape} {a n d : ℕ} {B : Bundle G (RealSpace a)} {U : Set (RealSpace a)}
    (F : Coordinates B) (h : B.Joint (Subtype.val : U → _))
    {i : G.Node} (σ : Simp ((B.families h).X i) n)

def read (z : RealSpace (a+n)) : RealSpace (F.dim i) :=
  if hu : initial z ∈ U then (F.frame i).map (σ (asDelta (suffix z)) ⟨_,hu⟩).val.2 else 0

theorem read_eq (u : U) (x : RealSpace n) :
    F.read h σ (Fin.append u.val x) = (F.frame i).map (σ (asDelta x) u).val.2 := by
  simp only [read,initial_append,suffix_append,u.2,dite_true]

variable (hs : σ ∈ within (B.correct h i) n)

theorem read_slice (u : U) :
    Jet.slice (F.read h σ) u.val = sample ((F.place u.val i).comp (B.slice h u σ hs)) :=
  funext (F.read_eq h σ u)

include hs in
theorem record_eq (z : U × Delta n) :
    F.record h σ z = Fin.append z.1.val (F.read h σ (domain U n z)) := by
  rw [domain,cross,read_eq,tail_inv]
  exact congrArg₂ Fin.append (congrArg Subtype.val (hs _ _)) rfl

include hs in
theorem read_graph (hσ : σ ∈ (F.family h).item n i d) :
    Signs (mapGraph (box U (simplex n)) (F.read h σ)) d := by
  have hu := Copy.left (a+n) (F.dim i)
  have hx := (Copy.left a n).comp hu
  have hy := Copy.right (a+n) (F.dim i)
  have he := Graph.read hσ hu (hx.append hy)
  have hw : Graph d 0 (domain U n) (F.read h σ ∘ domain U n) := by
    refine he.iff fun z => ?_
    constructor
    · rintro ⟨x,hx',hy'⟩
      rw [F.record_eq h σ hs] at hy'
      exact ⟨x,hx',(join_iff.mp hy').2.trans (suffix_append ..)⟩
    · rintro ⟨x,hx',hy'⟩
      refine ⟨x,hx',?_⟩
      rw [F.record_eq h σ hs]
      have ht : x.1.val = initial (initial z) := by rw [← hx']; exact (initial_append ..).symm
      exact congrArg₂ Fin.append ht hy'
  simpa only [price.zero] using hw.signs (domain_eq _ _) (fun _ => rfl)

theorem slice_tame (hσ : σ ∈ (F.family h).item n i d) (u : U) :
    B.slice h u σ hs ∈ tame (F.place u.val i) n := by
  have hh : Signs (mapGraph (simplex n) (Jet.slice (F.read h σ) u.val)) d := Tests.specialize (F.read_graph h σ hs hσ) u.2
  rw [F.read_slice h σ hs u] at hh
  exact ⟨d,hh⟩

theorem restrict_tame {z : (B.families h).Total} (hz : z ∈ (B.carried h).all)
    (hf : (F.family h).Fits z d) (u : U) : F.Tame u.val (B.restrict h u z) := by
  intro m j
  change B.sliceMap h u m j _ ∈ _
  refine apply_supported _ (S := within (B.correct h j) m ∩ (F.family h).item m j d)
    (fun τ ht => ?_) (fun _ hx => ⟨hz _ _ hx,(hf _ _).belongs hx⟩)
  rw [B.slice_atom h u τ ht.1]
  exact supported_atom (F.slice_tame h τ ht.1 ht.2 u)

end SharpPeriods.Diagram.Coordinates

end

/-!
## Simplex integrals in a transported diagram

A single term uses the parameter coordinates of
its own node and the degree of the simplex.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.Volumes SharpPeriods.Boxes MeasureTheory
open Chains
open scoped Classical

namespace SharpPeriods.Diagram.Forms

variable {G : Shape} {a n d : ℕ} {B : Bundle G (RealSpace a)} {U : Set (RealSpace a)}
    {F : Coordinates B} (ω : Forms F) (h : B.Joint (Subtype.val : U → _))
    {i : G.Node} (σ : Simp ((B.families h).X i) n)
    (hs : σ ∈ within (B.correct h i) n) (hg : σ ∈ (F.family h).item n i d)
    (hw : Triangulating.Regular (F.frame i) U (B.locus i) (ω n i) d)

include hs in
theorem read_mem (t : RealSpace a) (ht : t ∈ U) (x : RealSpace n) :
    Jet.slice (F.read h σ) t x ∈ (F.frame i).map '' B.locus i t := by
  rw [F.read_slice h σ hs ⟨t,ht⟩]
  let z := B.slice h ⟨t,ht⟩ σ hs (asDelta x)
  exact ⟨z.val,z.2,rfl⟩

def chart : Family U n (F.dim i) d ℂ where
  map := F.read h σ
  form := ω n i
  graph := F.read_graph h σ hs hg
  continuous t ht := by rw [F.read_slice h σ hs ⟨t,ht⟩]; exact sample_continuous _
  coefficients t ht := (hw.continuous t ht).mono (fun _ ⟨x,_,he⟩ => he ▸ read_mem h σ hs t ht x)

def moment (hn : n ≤ d) (hi : F.dim i ≤ d) : Moment U d where
  dim := n
  ambient := F.dim i
  dim_le := hn
  ambient_le := hi
  chart := ω.chart h σ hs hg hw
  coefficients s := by
    obtain ⟨Q,hQ,hc⟩ := hw.coefficients s
    refine ⟨Q,hQ,fun t x ht _ => ?_⟩
    obtain ⟨y,hy,he⟩ := read_mem (F := F) h σ hs t ht x
    change Fin.append t (Jet.slice (F.read h σ) t x) ∈ Q
    rw [← he]
    exact hc t ht y hy

theorem moment_value (hn : n ≤ d) (hi : F.dim i ≤ d) (u : U) :
    (ω.moment h σ hs hg hw hn hi).value u.val =
      ω.cochain u.val n i (B.sliceMap h u n i (atom σ)) := by
  rw [B.slice_atom _ _ _ hs,cochain,extend_atom]
  change simplexIntegral (Jet.slice (F.read h σ) u.val) _ = _
  rw [F.read_slice h σ hs u]
  rfl

theorem Regular.restrict {ω : Forms F} {k p : ℕ} {V : Set (RealSpace a)}
    (he : ω.Regular k V p) (hu : U ⊆ V) (hd : p ≤ d) : ω.Regular k U d := by
  intro m j hj
  have hv := he m j hj
  refine ⟨fun t ht => hv.continuous t (hu ht),fun s => ?_⟩
  obtain ⟨Q,hQ,hQ'⟩ := hv.coefficients s
  exact ⟨Q,hQ.mono hd,fun t ht => hQ' t (hu ht)⟩

end SharpPeriods.Diagram.Forms

end

/-!
## Summing a finite family of transported cycles

All weights are taken before specialization. They
do not depend on the parameter or on cancellations
between specialized simplices.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.Volumes SharpPeriods.Boxes MeasureTheory
open Chains
open scoped Classical

namespace SharpPeriods.Diagram

variable {G : Shape} {a n k d : ℕ} {B : Bundle G (RealSpace a)} {U : Set (RealSpace a)}
    {F : Coordinates B} (ω : Forms F) (h : B.Joint (Subtype.val : U → _))

structure Expansion (k d : ℕ) where
  dim : k ≤ d
  ambient : ∀ i, F.dim i ≤ d
  regular : ω.Regular k U d
  family : (B.families h).Total
  grade : family ∈ (B.families h).grade k
  correct : family ∈ (B.carried h).all
  fits : (F.family h).Fits family d

namespace Expansion

variable {ω h} (E : Expansion ω h k d)

abbrev Index := Σ n : Fin (k+1), Σ i : G.Node, (E.family n.val i).support

theorem count : Fintype.card E.Index ≤ (k+1)*(G.count*d) := by
  simp only [Index,Fintype.card_sigma,Fintype.card_coe]
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun (n : Fin (k+1)) _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => (E.fits n.val i).count))
  simpa using ht

def weight (x : E.Index) := E.family x.1.val x.2.1 x.2.2

theorem inhabited (n i) (σ : (E.family n i).support) : n+G.level i = k := by
  by_contra hn
  have he := Finsupp.mem_support_iff.mp σ.2
  exact he (congrArg (fun c : Chains.Chain ((B.families h).X i) n => c σ.val) (E.grade n i hn))

def moment (x : E.Index) : Moment U d :=
  ω.moment h x.2.2.val (E.correct _ _ x.2.2.2) ((E.fits _ _).belongs x.2.2.2)
    (E.regular _ _ (E.inhabited _ _ x.2.2)) ((Nat.lt_succ_iff.mp x.1.2).trans E.dim) (E.ambient _)

def value (t : RealSpace a) := ∑ x : E.Index, E.weight x * (E.moment x).value t

private theorem on_terms {α : Type} (L : Free α →ₗ[ℂ] ℂ) (c : Free α) :
    ∑ σ : c.support, c σ.val * L (atom σ.val) = L c := by
  rw [Finset.sum_coe_sort _ (fun i => c i * L (atom i))]
  simp only [← smul_eq_mul,← map_smul,← map_sum,sum_atoms]

theorem row (u : U) (n : Fin (k+1)) (i : G.Node) :
    ∑ σ : (E.family n.val i).support, E.weight ⟨n,i,σ⟩ * (E.moment ⟨n,i,σ⟩).value u.val =
    ω.cochain u.val n i (B.restrict h u E.family n i) := by
  let L := (ω.cochain u.val n i).comp (B.sliceMap h u n i)
  change _ = L (E.family n.val i)
  rw [← on_terms]
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact congrArg (fun z => E.weight ⟨n,i,σ⟩ * z) (ω.moment_value ..)

theorem computes (u : U) :
    E.value u.val = (ω.cochain u.val).total k (B.restrict h u E.family) := by
  unfold value
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_sigma,E.row u]
  exact Fin.sum_univ_eq_sum_range (fun n => (ω.cochain u.val).column n (B.restrict h u E.family n)) (k+1)

theorem cost {P : ℕ → ℕ} (hp : IntegralBound P) (hm : Monotone P) {m b N : ℕ}
    (out : Fin m → ℂ →L[ℝ] ℝ) (hb : b+a+m ≤ N) (ha : a ≤ d) (hd : d ≤ N)
    (hc : (k+1)*(G.count*d) ≤ N) :
    GraphOn U (fun t i => out i (E.value t)) (chainCost P N-b) (chainCost P N) := by
  have hg := moment_cost E.moment E.weight out ha hp
  have he := E.count.trans hc
  have hq := simplexCost_mono hm hd
  refine hg.enlarge ?_ ?_
  · apply Nat.le_sub_of_add_le
    unfold chainCost
    nlinarith
  · have hv := Nat.mul_le_mul (show Fintype.card E.Index*2 ≤ 2*N by omega) (Nat.add_le_add_right hq 2)
    unfold chainCost
    nlinarith

end Expansion

end SharpPeriods.Diagram