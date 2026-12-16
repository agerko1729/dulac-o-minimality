module

public import DulacOmin.Edges
public import DulacOmin.FamiliesComponents
public import DulacOmin.EndpointsWindow
public import DulacOmin.ResolutionIntegral

@[expose] public section

/-!
# Subdivision of projected analytic sides

For a topological saddle the continuous first integral is injective
on transverse pieces and constant on regular tangent pieces. The
determinant and the velocity along a compact analytic side have
definable graphs independently of the first integral. Thus finitely
many exceptional integral values suffice for all the sides.
-/

noncomputable section
open Set Function Dulac Dulac.Surface Hilbert16.Interior.Bridge

namespace DulacOmin.Resolution

variable {V : Plane → Plane} {U : Set Plane} {F : Plane → ℝ}
  {T : Set Atom} {σ : ℝ → Plane} {I : Set ℝ}

theorem FirstIntegral.same (h : FirstIntegral V U F) {x y : Plane}
    (he : Tangency.SameLeaf V U x y) : F x = F y := by
  rcases he with rfl | he | he
  · rfl
  · exact h.per he
  exact (h.per he).symm

theorem FirstIntegral.tangent (h : FirstIntegral V U F)
    (hI : I.OrdConnected) (hσ : AnalyticOnNhd ℝ σ I) (hm : MapsTo σ I U)
    (hn : ∀ t ∈ I, V (σ t) ≠ 0) (hd : ∀ t ∈ I, det (V (σ t)) (deriv σ t) = 0) :
    ∀ a ∈ I, ∀ b ∈ I, F (σ a) = F (σ b) := by
  have H {a b} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) : F (σ a) = F (σ b) := by
    have hi := hI.out ha hb
    apply h.same
    apply Tangency.sameLeaf_of_tangent_on (cuts := ∅) h.analytic hab (hσ.continuousOn.mono hi)
      (fun t ht => ⟨hm (hi ht),hn _ (hi ht)⟩)
    intro t ht _
    have ht' := hi (Ioo_subset_Icc_self ht)
    obtain ⟨r,hr⟩ := Cuts.parallel_of_det (hn t ht') (hd t ht')
    exact ⟨r,(hσ t ht').differentiableAt.hasDerivAt.congr_deriv hr.symm⟩
  exact fun _ ha _ hb => (le_total _ _).elim (H ha hb) (fun hh => (H hb ha hh).symm)

/-- A bound on the size of the intersection of a set with a level
set, except at finitely many values. -/
def BoundedLevels (F : Plane → ℝ) (S : Set Plane) : Prop :=
  ∃ (E : Finset ℝ) (n : ℕ), ∀ t ∉ E, ∃ P : Finset Plane, P.card ≤ n ∧
    ∀ x ∈ S, F x = t → x ∈ P

namespace BoundedLevels

variable {S R : Set Plane}

theorem mono (h : BoundedLevels F S) (hs : R ⊆ S) : BoundedLevels F R := by
  obtain ⟨E,n,h⟩ := h
  exact ⟨E,n,fun t ht => (h t ht).imp fun _ hp => ⟨hp.1,fun x hx => hp.2 x (hs hx)⟩⟩

theorem const (t : ℝ) (h : ∀ x ∈ S, F x = t) : BoundedLevels F S := by
  refine ⟨{t},0,fun z hz => ⟨∅,by simp,fun x hx he => ?_⟩⟩
  exact (hz (Finset.mem_singleton.mpr (he.symm.trans (h x hx)))).elim

theorem empty : BoundedLevels F ∅ := const 0 fun _ hx => hx.elim

theorem of_injOn (h : InjOn F S) : BoundedLevels F S := by
  refine ⟨∅,1,fun t _ => ?_⟩
  by_cases hi : t ∈ F '' S
  · obtain ⟨x,hx,he⟩ := hi
    exact ⟨{x},by simp,fun y hy he' => Finset.mem_singleton.mpr (h hy hx (he'.trans he.symm))⟩
  exact ⟨∅,by simp,fun x hx he => (hi ⟨x,hx,he⟩).elim⟩

theorem union (h : BoundedLevels F S) (k : BoundedLevels F R) : BoundedLevels F (S ∪ R) := by
  classical
  obtain ⟨E,m,h⟩ := h
  obtain ⟨D,n,k⟩ := k
  refine ⟨E ∪ D,m+n,fun t ht => ?_⟩
  obtain ⟨P,hP,hP'⟩ := h t (fun he => ht (Finset.mem_union_left _ he))
  obtain ⟨Q,hQ,hQ'⟩ := k t (fun he => ht (Finset.mem_union_right _ he))
  exact ⟨P ∪ Q,(Finset.card_union_le _ _).trans (add_le_add hP hQ),
    fun x hx he => Finset.mem_union.mpr (hx.imp (fun hs => hP' x hs he) (fun hs => hQ' x hs he))⟩

theorem finite_iUnion {ι : Type} [Finite ι] {S : ι → Set Plane}
    (h : ∀ i, BoundedLevels F (S i)) : BoundedLevels F (⋃ i, S i) := by
  classical
  let _ := Fintype.ofFinite ι
  have hh (s : Finset ι) : BoundedLevels F (⋃ i ∈ s, S i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (empty (F := F))
    | insert i s _ ih => simpa using (h i).union ih
  simpa using hh Finset.univ

theorem components (hc : ComponentTheorem T) (hd : Definable T I)
    (h : ∀ J : Set ℝ, J ⊆ I → J.OrdConnected → J.Nonempty → BoundedLevels F (σ '' J)) :
    BoundedLevels F (σ '' I) := by
  let A := connectedComponentIn I '' I
  let _ : Finite A := (hc hd).1.to_subtype
  have hh (J : A) : BoundedLevels F (σ '' J.val) := by
    obtain ⟨x,hx,he⟩ := J.property
    rw [← he]
    exact h _ (connectedComponentIn_subset I x) isPreconnected_connectedComponentIn.ordConnected
      ⟨x,mem_connectedComponentIn hx⟩
  apply (finite_iUnion hh).mono
  rintro _ ⟨x,hx,rfl⟩
  exact mem_iUnion_of_mem (⟨_,x,hx,rfl⟩ : A) ⟨x,mem_connectedComponentIn hx,rfl⟩

end BoundedLevels

structure Side (U : Set Plane) where
  curve : ℝ → Plane
  analytic : AnalyticOnNhd ℝ curve (Icc 0 1)
  into : MapsTo curve (Icc 0 1) U

def Side.trace (S : Side U) := S.curve '' Icc 0 1

private theorem compact_side_map {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {f : ℝ → Y} (h : AnalyticOnNhd ℝ f (Icc 0 1)) :
    DefMap T (Icc 0 1) f := by
  obtain ⟨W,_,hsub,_,hd⟩ := compact_analytic_graph (T := T) isCompact_Icc h
  exact DefMap.restrict hd (Transport.interval_definable 0 1) hsub

theorem Side.bounded (S : Side U) (h : FirstIntegral V U F) (hc : ComponentTheorem T) :
    BoundedLevels F {x ∈ S.trace | V x ≠ 0} := by
  let v := V ∘ S.curve
  let d := fun t => det (v t) (deriv S.curve t)
  have hv : AnalyticOnNhd ℝ v (Icc 0 1) := fun t ht => (h.analytic _ (S.into ht)).comp (S.analytic _ ht)
  have hd : AnalyticOnNhd ℝ d (Icc 0 1) := by
    intro t ht
    have h₁ := hv t ht
    have h₂ := (S.analytic t ht).deriv
    exact ((analyticAt_fst.comp h₁).mul (analyticAt_snd.comp h₂)).sub
      ((analyticAt_snd.comp h₁).mul (analyticAt_fst.comp h₂))
  let A := {t ∈ Icc 0 1 | v t ≠ 0}
  let B := {t ∈ Icc 0 1 | d t = 0}
  have hA : Definable T A := (compact_side_map hv).preimage Definable.origin.compl
  have hB : Definable T B := (compact_side_map hd).preimage Definable.origin
  have h₁ : BoundedLevels F (S.curve '' (A ∩ B)) := by
    apply BoundedLevels.components hc (hA.inter hB)
    rintro J hJ hi ⟨t,ht⟩
    have hj : J ⊆ Icc 0 1 := fun _ hx => (hJ hx).1.1
    have he := h.tangent hi (S.analytic.mono hj) (fun _ hx => S.into (hj hx))
      (fun _ hx => (hJ hx).1.2) (fun _ hx => (hJ hx).2.2)
    apply BoundedLevels.const (F (S.curve t))
    rintro _ ⟨u,hu,rfl⟩
    exact he u hu t ht
  have h₂ : BoundedLevels F (S.curve '' (A ∩ Bᶜ)) := by
    apply BoundedLevels.components hc (hA.inter hB.compl)
    intro J hJ hi _
    have hj : J ⊆ Icc 0 1 := fun _ hx => (hJ hx).1.1
    have he := h.injective hi (S.analytic.mono hj) (fun _ hx => S.into (hj hx))
      (fun _ hx hh => (hJ hx).2 ⟨hj hx,hh⟩)
    apply BoundedLevels.of_injOn
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩ hh
    exact congrArg S.curve (he hs ht hh)
  apply (h₁.union h₂).mono
  rintro _ ⟨⟨s,hs,rfl⟩,hn⟩
  by_cases hh : s ∈ B
  · exact .inl ⟨s,⟨⟨hs,hn⟩,hh⟩,rfl⟩
  exact .inr ⟨s,⟨⟨hs,hn⟩,hh⟩,rfl⟩

end DulacOmin.Resolution
