module

public import PeriodConverse.Integrals

@[expose] public section

/-!
# Assembly over a finite path-connected decomposition of the domain
-/

namespace SharpPeriods.Converse

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Partial scalar graphs over arbitrary slot sets
-/

section Local

open SharpLN.LN SharpLN.Filtration MeasureTheory Boxes Cycles MvPolynomial Volumes

variable {k m n : ℕ} {L : Assignment} {W : Set (RealSpace k)}

/-- The slot set itself need not be definable. Only agreement on it
and a definable graph on a larger set are needed in the assembly. -/
def Extends (L : Assignment) (W : Set (RealSpace k)) (f : RealSpace k → ℝ) :=
  ∃ (U : Set (RealSpace k)) (g : RealSpace k → ℝ), W ⊆ U ∧ EqOn g f W ∧ Def L (Volumes.graph U g)

namespace Extends

variable {f g : RealSpace k → ℝ} {ι : Type*}

theorem zero (L : Assignment) (W : Set (RealSpace k)) : Extends L W (fun _ => 0) := by
  refine ⟨univ,fun _ => 0,subset_univ _,fun _ _ => rfl,?_⟩
  simpa only [Volumes.graph,mem_univ,true_and,eval_X] using Def.zero L (X (Fin.last k))

theorem restrict (h : Extends L W f) {U : Set (RealSpace k)} (hu : U ⊆ W) : Extends L U f := by
  obtain ⟨S,g,hS,he,hg⟩ := h
  exact ⟨S,g,hu.trans hS,he.mono hu,hg⟩

theorem congr (h : Extends L W f) (he : EqOn f g W) : Extends L W g := by
  obtain ⟨S,p,hS,hg,hp⟩ := h
  exact ⟨S,p,hS,hg.trans he,hp⟩

theorem times (h : Extends L W f) (a : ℝ) : Extends L W (fun t => a*f t) := by
  obtain ⟨S,p,hS,he,hp⟩ := h
  exact ⟨S,fun t => a*p t,hS,fun t ht => congrArg (a*·) (he ht),hp.times a⟩

theorem add (h : Extends L W f) (hg : Extends L W g) : Extends L W (fun t => f t+g t) := by
  obtain ⟨S,p,hS,he,hp⟩ := h
  obtain ⟨T,q,hT,hq,hh⟩ := hg
  refine ⟨S∩T,fun t => p t+q t,subset_inter hS hT,fun t ht => congrArg₂ (·+·) (he ht) (hq ht),?_⟩
  simpa only [one_mul] using hp.combine hh 1 1

theorem sum [Fintype ι] {f : ι → RealSpace k → ℝ} (h : ∀ i, Extends L W (f i)) :
    Extends L W (fun t => ∑ i, f i t) := by
  classical
  suffices ∀ s : Finset ι, Extends L W (fun t => ∑ i ∈ s, f i t) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero L W
  | insert a s ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih

theorem components [Fintype ι] {f : ι → RealSpace k → ℂ}
    (h : ∀ i z, Extends L W (fun t => coord z (f i t))) (w : ι → ℂ) (out : ℂ →L[ℝ] ℝ) :
    Extends L W (fun t => out (∑ i, w i*f i t)) := by
  have hp := sum fun i => sum fun z => (h i z).times (out (w i * axis z))
  exact hp.congr fun t _ => by simp only [map_sum,← scalar_mul]

end Extends

variable {D H : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem Integrals.family (h : Integrals L) (S : Family W n m D E) {f : E →L[ℝ] ℝ} (hf : S.Coefficients f H) :
    Extends L W (fun t => f (S.value t)) := by
  have hb := (h k n _ _ _ (S.integrand hf)).1
  exact ⟨_,_,fun _ ht => S.scalar_integrable f ht,fun _ ht => S.scalar_value f ht,hb⟩

theorem Integrals.moment (h : Integrals L) (S : Moment W D) (z : Fin 2) :
    Extends L W (fun t => coord z (S.value t)) :=
  h.family S.chart (S.coefficients z)

end Local

/-!
## Definability on a transported branch piece
-/

section Patch

open SharpLN.LN SharpLN.Filtration MeasureTheory Boxes Cycles MvPolynomial Volumes

variable {a b m n r q : ℕ} {L : Assignment} {W : Set (RealSpace a)}

def Patch (L : Assignment) (W : Set (RealSpace a)) (f : RealSpace a → RealSpace m) :=
  ∃ S : Set (RealSpace (m+a)), Def L S ∧ ∀ t ∈ W, ∀ v, Fin.append v t ∈ S ↔ v = f t

theorem Extends.vector {f : RealSpace a → RealSpace m} (h : ∀ i, Extends L W (fun t => f t i)) :
    Patch L W f := by
  choose U g hU he hd using h
  let R (i : Fin m) (z : RealSpace (m+a)) := suffix z ∈ U i ∧ z (Fin.castAdd a i) = g i (suffix z)
  have hr i : Def L {z | R i z} := (hd i).graph_copy (Copy.right m a) (Fin.castAdd a i)
  refine ⟨_,Def.all hr,fun t ht v => ?_⟩
  have hu (i) : t ∈ U i := hU i ht
  have hh (i) : g i t = f t i := he i ht
  simp only [mem_ofPred_eq,R,suffix_append,Fin.append_left,hu,true_and,hh]
  exact funext_iff.symm

theorem Integrals.combination {ι : Type*} [Fintype ι] (h : Integrals L) (G : ι → Moment W n)
    (w : ι → ℂ) (out : Fin m → ℂ →L[ℝ] ℝ) : Patch L W (fun t i => out i (∑ j, w j * (G j).value t)) :=
  Extends.vector fun i => Extends.components (fun j s => h.moment (G j) s) w (out i)

def OnPaths (L : Assignment) (Z : Branch b a m n r) :=
  ∀ y ∈ Z.domain, ∃ S : Set (RealSpace (m+a)), Def L S ∧ ∀ z,
    JoinedIn (branchPiece Z.domain Z.label Z.slots y) y z →
      ∀ v, Fin.append v (suffix z) ∈ S ↔ v = Z.value z

theorem local_comparison {Z : Branch b a m n r}
    (h : ∀ y ∈ Z.domain, ∃ W, Z.covers y W ∧ ∃ (q : ℕ) (g : Fin q → RealSpace a → ℂ),
      Nonempty (Comparison Z.pairing W g) ∧ ∀ w : Fin q → ℂ, Patch L W (fun t i => Z.out i (∑ j, w j*g j t))) :
    OnPaths L Z := by
  intro y hy
  obtain ⟨W,hW,q,g,⟨R⟩,hG⟩ := h y hy
  obtain ⟨c,hc⟩ := Z.continued y hy
  have hyW := hW y ⟨hy,rfl,SharpLN.Delineation.reg_refl _ _⟩
  obtain ⟨w,hw⟩ := R.constant_chain y hyW c
  obtain ⟨E,hE,hv⟩ := hG w
  refine ⟨E,hE,?_⟩
  rintro z ⟨γ,hγ⟩ v
  obtain ⟨d,hd,he⟩ := hc z γ (fun i => ⟨(hγ i).1,(hγ i).2.1⟩)
  have hp : ∀ i, suffix (γ i) ∈ W := fun i => hW _ (hγ i)
  have hz : suffix z ∈ W := by simpa using hp 1
  change _ ↔ v = fun i => Z.out i (Z.scalar z)
  simp only [hv _ hz,← he,hw z γ hp d hd]

theorem Integrals.onPaths (h : Integrals L) {Z : Branch b a m n r} (hz : Geometric Z) : OnPaths L Z := by
  refine local_comparison (fun y hy => ?_)
  obtain ⟨W,hW,⟨T⟩⟩ := hz y hy
  exact ⟨W,hW,T.count,fun i => (T.moments i).value,⟨T.comparison⟩,fun w => h.combination T.moments w Z.out⟩

end Patch

/-!
## Definability of cut relations over transported slot paths
-/

section Assembly

open SharpLN.LN SharpLN.Filtration MeasureTheory Boxes Cycles MvPolynomial Volumes
open SharpLN.Delineation

variable {a b m n r : ℕ} {L : Assignment}


theorem Def.region (L : Assignment) (s : Finset (RPoly n)) (x : RealSpace n) :
    Def L (SharpLN.Delineation.region s x) := by
  apply Def.decide L
  apply doubled_decides (s := s)
  exact fun _ _ h => ⟨fun hx => reg_trans hx h,fun hy => reg_trans hy (reg_symm h)⟩

variable {ι : Type*} {U : Set (RealSpace (b+a))} {l : RealSpace (b+a) → ι}
   {p : Finset (RPoly a)} {V : RealSpace (b+a) → RealSpace m → Prop}

/-- Independent definable relations are allowed on the different
path components of a cut. No definable choice of representatives is assumed. -/
def Localized (L : Assignment) (U : Set (RealSpace (b+a))) (l : RealSpace (b+a) → ι)
    (p : Finset (RPoly a)) (V : RealSpace (b+a) → RealSpace m → Prop) :=
  ∀ y ∈ U, ∃ S : Set (RealSpace (m+a)), Def L S ∧ ∀ z,
    JoinedIn (branchPiece U l p y) y z → ∀ v, Fin.append v (suffix z) ∈ S ↔ V z v

theorem assemble {s : Finset (RPoly n)} (hk : b+a ≤ n) (hm : m ≤ 2)
    (cuts : CutDomain s U l) (h : Localized L U l p V) : Def L (branchGraph U V) := by
  classical
  obtain ⟨t,hc,he,_⟩ := quantified_assembly hk (listBound_of_budget s)
    ((listBound_of_budget p).mono (Nat.le_add_right _ (b+a+3))) hm (by omega)
  let I := range (region t)
  have hI : I.Finite := (encard_le_coe_iff_finite_ncard_le.mp (region_count (listBound_of_budget t))).1
  let _ := hI.fintype
  let u (z : RealSpace (b+m+a)) := Fin.append (initial (initial z) : RealSpace b) (suffix z : RealSpace a)
  let v (z : RealSpace (b+m+a)) := Fin.append (suffix (initial z) : RealSpace m) (suffix z : RealSpace a)
  have hu : Copy u := ((Copy.left b m).comp (Copy.left (b+m) a)).append (Copy.right (b+m) a)
  have hv : Copy v := ((Copy.right b m).comp (Copy.left (b+m) a)).append (Copy.right (b+m) a)
  let R (z : RealSpace (b+m+a)) := u z ∈ U ∧ V (u z) (suffix (initial z))
  have hr (i : I) : Def L {z | u z ∈ i.val ∧ R z} := by
    obtain ⟨y,hy⟩ := i.property
    rw [← hy]
    have hd (z) (hz : z ∈ region t y) := cuts y z (he y z hz).1
    by_cases hm : y ∈ U
    · obtain ⟨S,hS,hf⟩ := h y hm
      have ht : region t y ⊆ branchPiece U l p y :=
        fun z hz => ⟨(hd z hz).1.mp hm,(hd z hz).2 hm,(he y z hz).2⟩
      have eqn : {z | u z ∈ region t y ∧ R z} = (u ⁻¹' region t y) ∩ (v ⁻¹' S) := by
        ext z
        refine and_congr_right (fun hz => ?_)
        have hj := ((cell_pathConnected (region_isCell hc y)).joinedIn _ (reg_refl _ _) _ hz).mono ht
        have hx := hf _ hj (suffix (initial z))
        have hs : suffix (u z) = (suffix z : RealSpace a) := suffix_append _ _
        rw [hs] at hx
        exact (and_iff_right (ht hz).1).trans hx.symm
      rw [eqn]
      exact ((Def.region L t y).copy hu).inter (hS.copy hv)
    · have hz : {z | u z ∈ region t y ∧ R z} = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ hh => hm ((hd _ hh.1).1.mpr hh.2.1)
      rw [hz]
      exact definable_empty
  have ha := Def.any hr
  have hR : Def L {z | R z} := by
    have hx (z : RealSpace (b+m+a)) : (∃ i : I, u z ∈ i.val ∧ R z) ↔ R z :=
      ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨⟨_,u z,rfl⟩,reg_refl _ _,h⟩⟩
    simpa only [hx] using ha
  simpa only [branchGraph,R,u,mem_ofPred_eq,initial_append,suffix_append] using hR.exists_append

end Assembly

/-!
## Assembly over a finite path-connected decomposition of the domain
-/

section Glue

open SharpLN.LN SharpLN.Filtration MeasureTheory Boxes Cycles MvPolynomial Volumes
open SharpLN.Delineation

variable {a b m n r : ℕ} {L : Assignment}

theorem OnPaths.graph {Z : Branch b a m n r} (h : OnPaths L Z) : Def L Z.graph :=
  assemble (Nat.le_add_right (b+a) r) Z.coordinates Z.cuts h

theorem Integrals.geometric (h : Integrals L) {Z : Branch b a m n r} (hz : Geometric Z) : Def L Z.graph :=
  (h.onPaths hz).graph

theorem Integrals.triangulated (h : Integrals L) {Z : Branch b a m n r} (hz : Triangulated Z) : Def L Z.graph := by
  let Y := Z.resize (A := faceSize n) (by have := faceSize_large n; omega)
  have hy : Geometric Y := by
    intro y hy
    obtain ⟨W,hW,⟨Q⟩⟩ := hz y hy
    exact ⟨W,hW,⟨Q.charts⟩⟩
  exact h.geometric (Z := Y) hy

end Glue

end
end SharpPeriods.Converse
