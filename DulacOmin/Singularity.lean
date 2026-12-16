module

public import DulacOmin.EndpointsFirst
public import DulacOmin.FamiliesFrame

@[expose] public section

/-! # The singularity hypotheses in the original phase coordinates -/

noncomputable section
open Set Filter Topology Dulac Dulac.Surface Hilbert16.Interior.Bridge

namespace DulacOmin

/-- A planar analytic equilibrium with opposite-sign eigenvalues, or an
isolated one with exactly one zero eigenvalue. The order of the eigenvectors
is chosen separately in the two cases. -/
def SaddleOrNode (X : Plane → Plane) (o : Plane) : Prop :=
  AnalyticAt ℝ X o ∧ X o = 0 ∧
  ∃ (α β : ℝ) (v w : Plane), v ≠ 0 ∧ w ≠ 0 ∧
    fderiv ℝ X o v = α • v ∧ fderiv ℝ X o w = β • w ∧
    ((0 < α ∧ β < 0) ∨ (α = 0 ∧ β ≠ 0 ∧ ∀ᶠ x in 𝓝 o, X x = 0 → x = o))

variable {X : Plane → Plane} {o : Plane}

theorem SaddleOrNode.simple (h : SaddleOrNode X o) : Cone.SimpleReal (fderiv ℝ X o) := by
  obtain ⟨_,_,α,β,v,w,hv,hw,h₁,h₂,hs⟩ := h
  have hn : α ≠ β := by
    rcases hs with ⟨ha,hb⟩ | ⟨rfl,hb,_⟩
    · exact (hb.trans ha).ne'
    · exact hb.symm
  rcases lt_or_gt_of_ne hn with hl | hl
  · exact ⟨β,α,w,v,hl,hw,hv,h₂,h₁⟩
  · exact ⟨α,β,v,w,hl,hv,hw,h₁,h₂⟩

theorem SaddleOrNode.centered (h : SaddleOrNode X o) :
    Transport.Elementary (fun p => X (p + o)) := by
  obtain ⟨ha,hz,α,β,v,w,hv,hw,h₁,h₂,hs⟩ := h
  have hn : α ≠ β := by
    rcases hs with ⟨ha,hb⟩ | ⟨rfl,hb,_⟩
    · exact (hb.trans ha).ne'
    · exact hb.symm
  obtain ⟨e,he⟩ := Cone.eigen_frame hn hv hw h₁ h₂
  let g := fun p => e p + o
  let F := e.symm ∘ X ∘ g
  have hg : g 0 = o := by simp [g]
  have he' : AnalyticAt ℝ g 0 :=
    (e.toContinuousLinearMap.analyticAt _).add analyticAt_const
  have hga : AnalyticAt ℝ X (g 0) := hg.symm ▸ ha
  have hf : AnalyticAt ℝ F 0 :=
    (e.symm.toContinuousLinearMap.analyticAt _).comp (hga.comp he')
  have hfz : F 0 = 0 := by simp [F,hg,hz]
  have hd (p : Plane) : fderiv ℝ F 0 p = (α*p.1,β*p.2) := by
    have dk : HasFDerivAt g e.toContinuousLinearMap 0 :=
      (e.toContinuousLinearMap.hasFDerivAt).add_const o
    have dF := (e.symm.toContinuousLinearMap.hasFDerivAt).comp 0
      (hga.differentiableAt.hasFDerivAt.comp 0 dk)
    change HasFDerivAt F _ 0 at dF
    rw [dF.fderiv, hg]
    exact he p
  refine ⟨e.symm, ?_⟩
  change (∃ a b, Saddle.Diagonal F a b) ∨ ∃ l, SaddleNode.Semi F l
  rcases hs with ⟨hα,hβ⟩ | ⟨rfl,hβ,hi⟩
  · exact .inl ⟨α,-β,hf,hfz,by simpa using hd,hα,neg_pos.mpr hβ⟩
  refine .inr ⟨β,hf,hfz,by simpa using hd,hβ,?_⟩
  have hnear : Tendsto g (𝓝 0) (𝓝 o) := hg ▸ he'.continuousAt
  filter_upwards [hnear.eventually hi] with p hp hfp
  have hh : X (g p) = 0 := e.symm.injective (by simpa [F] using hfp)
  simpa [g] using hp hh

end DulacOmin
