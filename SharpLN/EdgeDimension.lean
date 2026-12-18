module

public import SharpLN.CutDimension
public import SharpLN.ConeFamily

/-!
# Images of corners and faces

Each vanishing cut and each zero ray parameter counts
as one equation. The chart is only needed locally.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.FiberDescent.Degree

open Set Function Module Filter
open scoped Topology

noncomputable section

variable {I X E : Type*} [DecidableEq I] [TopologicalSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {age : I → ℕ} {H : I → X → ℝ} {g : X → E} {d : Finset I → Finset I → E} {l : E →L[ℝ] ℝ}
  {n k : ℕ}

def vanishing [Fintype I] (H : I → X → ℝ) (x : X) := Finset.univ.filter (fun i => H i x = 0)

def missing (t : Params n) := Finset.univ.filter (fun i => t i = 0)

def Track.depth [Fintype I] (w : Track age H) :=
  (vanishing H w.2.val.1).card + (missing w.2.val.2).card - w.1.1

namespace Arrangement

variable (a : Arrangement g age H d l)

include a in
theorem edge_image (u : Word age n) (s : Finset I) (t : Finset (Fin n)) :
    dimH (restrictPush g (u.rays d) (u.domain H) '' {p : u.domain H |
      (∀ i ∈ s, H i p.val.1 = 0) ∧ ∀ j ∈ t, p.val.2 j = 0}) ≤
        (finrank ℝ E + n - (s.card + t.card) : ℕ) := by
  classical
  let S := {p : u.domain H | (∀ i ∈ s, H i p.val.1 = 0) ∧ ∀ j ∈ t, p.val.2 j = 0}
  let f := fun p : u.domain H => (g p.val.1,p.val.2)
  let L := ContinuousLinearMap.fst ℝ E (Params n) + (u.rays d).comp (.snd ℝ _ _)
  have hdim : dimH (f '' S) ≤ (finrank ℝ E + n - (s.card + t.card) : ℕ) := by
    apply image_dimension
    intro p hp
    let x := p.val.1
    let hx := u.to_root H p.prop.1
    let c := a.chart x hx
    let e : Fin (Fintype.card s) ↪ I := (Fintype.equivFin s).symm.toEmbedding.trans (Embedding.subtype _)
    have he (i) : e i ∈ s := ((Fintype.equivFin s).symm i).prop
    let A := fun y i => H (e i) (c.inv y)
    let B : Params n →L[ℝ] (t → ℝ) := ContinuousLinearMap.pi (fun i => .proj i.val)
    have hA : ContDiffAt ℝ 1 A (g x) := contDiffAt_pi.mpr (fun i => a.smooth _ _ _)
    have hAs : Surjective (fderiv ℝ A (g x)) := a.crossing _ _ _ _ e.injective (fun i => hp.1 _ (he i))
    have hBs : Surjective B := by
      intro r
      refine ⟨fun i => if h : i ∈ t then r ⟨i,h⟩ else 0,funext fun j => ?_⟩
      simp [B]
    let F := fun z : E × Params n => (A z.1,B z.2)
    have hd : ContDiffAt ℝ 1 F (f p) := (hA.comp (f p) contDiffAt_fst).prodMk
      (B.contDiff.contDiffAt.comp _ contDiffAt_snd)
    have hs : Surjective (fderiv ℝ F (f p)) := by
      have hd := ((hA.differentiableAt one_ne_zero).hasFDerivAt.comp (f p)
        (ContinuousLinearMap.fst ℝ E (Params n)).hasFDerivAt).prodMk
        (B.hasFDerivAt.comp (f p) (ContinuousLinearMap.snd ℝ E (Params n)).hasFDerivAt)
      change HasFDerivAt F _ (f p) at hd
      rw [hd.fderiv]
      rintro ⟨b,z⟩
      obtain ⟨p,hp⟩ := hAs b
      obtain ⟨q,hq⟩ := hBs z
      exact ⟨(p,q),Prod.ext hp hq⟩
    have hnear : ∀ᶠ z in 𝓝 p, z ∈ S → F (f z) = 0 := by
      filter_upwards [(continuous_subtype_val.fst.tendsto p).eventually c.left] with z hz hm
      change c.inv (g z.val.1) = _ at hz
      exact Prod.ext (funext fun i => by change H _ (c.inv _) = 0; rw [hz]; exact hm.1 _ (he i))
        (funext fun i => hm.2 i.val i.prop)
    obtain ⟨U,hU,hu⟩ := level_dimension hd (hnear.self_of_nhds hp) hs
    have ht : ContinuousAt f p := (c.forward.comp continuous_subtype_val.fst.continuousAt).prodMk
      continuous_subtype_val.snd.continuousAt
    let V := {z | f z ∈ U ∩ F ⁻¹' {0}}
    refine ⟨V,?_,(dimH_mono (image_subset_iff.mpr (Subset.rfl))).trans ?_⟩
    · exact inter_mem (mem_nhdsWithin_of_mem_nhds (ht hU)) (eventually_nhdsWithin_iff.mpr hnear)
    · simpa [finrank_prod] using hu
  change dimH ((L ∘ f) '' S) ≤ _
  rw [image_comp]
  exact (L.lipschitzWith.dimH_image_le _).trans hdim

def exceptions [Fintype I] (r : ℕ) := a.imagePoint '' {x | r ≤ Track.depth x}

theorem exceptions_bound [Fintype I] (r : ℕ) (hr : 0 < r) :
    dimH (a.exceptions r) ≤ (finrank ℝ E - r : ℕ) := by
  let J := Σ i : Index age, {z : Finset I × Finset (Fin i.1) // i.1 + r ≤ z.1.card + z.2.card}
  let U := fun j : J => restrictPush g (j.1.2.rays d) (j.1.2.domain H) ''
    {p : j.1.2.domain H | (∀ i ∈ j.2.val.1, H i p.val.1 = 0) ∧ ∀ i ∈ j.2.val.2, p.val.2 i = 0}
  have h : a.exceptions r ⊆ ⋃ j, U j := by
    rintro y ⟨⟨i,p⟩,hp,rfl⟩
    let s := vanishing H p.val.1
    let t := missing p.val.2
    change r ≤ s.card + t.card - i.1 at hp
    let j : J := ⟨i,⟨(s,t),show i.1+r ≤ s.card+t.card by omega⟩⟩
    exact mem_iUnion_of_mem j ⟨p,⟨fun _ hi => (Finset.mem_filter.mp hi).2,
      fun _ hi => (Finset.mem_filter.mp hi).2⟩,rfl⟩
  refine (dimH_mono h).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun j => (a.edge_image _ _ _).trans (Nat.cast_le.mpr ?_)
  have := j.2.prop
  omega

end Arrangement

end

end SharpLN.FiberDescent.Degree
