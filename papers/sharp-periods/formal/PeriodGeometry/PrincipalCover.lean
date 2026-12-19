module

public import PeriodGeometry.PrincipalAction
public import PeriodGeometry.RecursiveCost

@[expose] public section

/-!
# From local gauges to a compact cover of the principal open

Restrict each local model to a closed ball inside its
domain. Compactness of the alteration windows gives a
finite family of parts. The family is chosen before
the real input, solution or output pairing.
-/

noncomputable section

set_option autoImplicit false

open Set Filter Metric MvPolynomial SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal
open SharpPeriods.AlgebraicChart
open scoped Topology

namespace SharpPeriods.AlgebraicChart

variable {n m a b j r d k : ℕ} {B : Ordinary j r}

def degree (f : Fin j → Fraction m) := Finset.univ.sup fun i => max (f i).num.totalDegree (f i).den.totalDegree

theorem degree_le {f : Fin j → Fraction m} (h : degree f ≤ b) : degreeBound f b :=
  fun i => max_le_iff.mp ((Finset.le_sup (f := fun i => max (f i).num.totalDegree (f i).den.totalDegree)
    (Finset.mem_univ i)).trans h)

def Affine.LocalModels (A : Affine n a) (B : Ordinary j r) (π : Fin j → Fraction (n+a))
    (K : Set (Space (n+a))) : Prop :=
  ∀ x ∈ K, ∃ (U : Set (Space (n+a))) (hu : IsOpen U), x ∈ U ∧
    ∃ l, ∃ M : (A.cut U hu).Model B l, M.map = π ∧ M.Circles

theorem Affine.LocalModels.compact_parts {A : Affine n a} {π : Fin j → Fraction (n+a)}
    {K : Set (Space (n+a))} (h : A.LocalModels B π K) (hK : IsCompact K) (hs : K ⊆ A.part)
    (hπ : degreeBound π b) :
    ∃ T : Finset (Part B b), point π '' (K ∩ A.good) ⊆ ⋃ P ∈ T, P.image := by
  classical
  have hv (p : K) : ∃ (V : Set (Space (n+a))) (P : Part B b),
      IsOpen V ∧ p.val ∈ V ∧ ∀ x ∈ K ∩ A.good, x ∈ V → point π x ∈ P.image := by
    obtain ⟨U,hu,hx,l,M,he,hM⟩ := h _ p.2
    obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds hx)
    have hc : closedBall p.val (ε/2) ⊆ U := fun _ hy => hsub (lt_of_le_of_lt hy (half_lt_self hε))
    let P : Part B b :=
      { n := n
        a := a
        l := l
        chart := A.cut U hu
        model := M
        degrees := he.symm ▸ hπ
        circles := hM
        compact := K ∩ closedBall p.val (ε/2)
        isCompact := hK.inter_right isClosed_closedBall
        sub := fun _ hy => Affine.cut_part.mpr ⟨hs hy.1,hc hy.2⟩ }
    refine ⟨ball p.val (ε/2),P,isOpen_ball,mem_ball_self (half_pos hε),fun x hx hy => ?_⟩
    have ht := ball_subset_closedBall hy
    exact ⟨x,⟨⟨hx.1,ht⟩,(Affine.cut_good (hu := hu)).mpr ⟨hx.2,hc ht⟩⟩,congrArg (fun p => point p x) he⟩
  choose V T hV ht he using hv
  obtain ⟨s,hs'⟩ := hK.elim_finite_subcover V hV (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,ht ⟨x,hx⟩⟩)
  refine ⟨s.image T,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨p,hp,hV'⟩ := mem_iUnion₂.mp (hs' hx.1)
  exact mem_iUnion₂.mpr ⟨T p,Finset.mem_image_of_mem T hp,he p x hx hV'⟩

structure PrincipalCover (B : Ordinary j r) (P : CPoly j) (b : ℕ) where
  count : ℕ
  part : Fin count → Part B b
  cover : ∀ x, eval x P ≠ 0 → ∃ i, x ∈ (part i).image

variable {P : CPoly j}

def PrincipalCover.family (L : PrincipalCover B P b) (I : Input k j d b)
    (h : MapsTo (baseMap I.map) I.source {x | eval x P ≠ 0}) : Family B I L.count :=
  ⟨L.part,fun _ hx => subset_closure ⟨hx,mem_iUnion.mpr (L.cover _ (h hx))⟩⟩

end SharpPeriods.AlgebraicChart

namespace SharpPeriods.Alteration.Projective.Atlas

variable {n r b : ℕ} {P : CPoly n} (T : Atlas P) (B : Ordinary n r)

def degrees := Finset.univ.sup fun i => AlgebraicChart.degree (T.W i).map

def Models : Prop := ∀ i, (T.W i).V.LocalModels B (T.W i).map (T.W i).K

theorem principal_cover (h : T.Models B) (hd : T.degrees ≤ b) : Nonempty (PrincipalCover B P b) := by
  classical
  have he (i : Fin T.count) := (h i).compact_parts (T.W i).B.compact (T.W i).B.part
    (degree_le ((Finset.le_sup (f := fun k => AlgebraicChart.degree (T.W k).map) (Finset.mem_univ i)).trans hd))
  choose S hS using he
  let J := Σ i : Fin T.count, {C // C ∈ S i}
  let e := Fintype.equivFin J
  let f := fun j : J => j.2.val
  refine ⟨⟨Fintype.card J,fun i => f (e.symm i),fun x hx => ?_⟩⟩
  obtain ⟨j,hj⟩ := T.cover x hx
  obtain ⟨q,hq,hx⟩ := mem_iUnion₂.mp (hS j hj)
  refine ⟨e ⟨j,q,hq⟩,?_⟩
  rw [e.symm_apply_apply]
  exact hx

end SharpPeriods.Alteration.Projective.Atlas