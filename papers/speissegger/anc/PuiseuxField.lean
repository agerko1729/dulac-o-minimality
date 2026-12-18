module
public import PuiseuxDescentQuestion
public import PuiseuxNormalized
public import PuiseuxTuples

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Puiseux
set_option autoImplicit false

variable {a : ℝ → ℝ} {v : ℝ}

theorem Germ.converging (h : Germ a) (ht : Tendsto a (𝓝[>] 0) (𝓝 v)) : Conv a v := by
  have hc : ∃ w, Conv a w := by
    rcases h.leading with h | ⟨ν,w,B,hw,hB,hi⟩
    · exact ⟨0,(Conv.const 0).congr (EventuallyEq.symm h)⟩
    by_cases hv : 0 ≤ ν
    · exact ⟨_,(hB.scale hv).congr (EventuallyEq.symm hi)⟩
    have hr := H_lim (neg_pos.mpr (lt_of_not_ge hv))
    have he : Tendsto B (𝓝[>] 0) (𝓝 (v*0)) := by
      apply (ht.mul hr).congr'
      filter_upwards [hi,self_mem_nhdsWithin] with t he ht
      simp only [he,H_neg ht]
      field_simp [H_ne ht]
    exact (hw (by simpa using tendsto_nhds_unique hB.limit he)).elim
  obtain ⟨w,hc⟩ := hc
  exact tendsto_nhds_unique hc.limit ht ▸ hc

theorem Germ.inv (h : Germ a) : Germ (fun t => (a t)⁻¹) := by
  rcases h.leading with h | ⟨ν,w,B,hw,hB,hi⟩
  · exact (Germ.const 0).congr (h.mono fun _ hh => by simp only [hh,inv_zero])
  have hv : Conv (fun t => (B t)⁻¹) w⁻¹ :=
    hB.combine hB (F := fun z => z.1⁻¹) (analyticAt_fst.inv hw)
  refine ⟨-ν,w⁻¹,_,hv,?_⟩
  filter_upwards [hi,self_mem_nhdsWithin] with t he ht
  rw [he,H_neg ht,mul_inv_rev,mul_comm]

theorem Germ.euler (h : Germ a) : Germ (Puiseux.euler a) := by
  obtain ⟨ν,_,B,hB,he⟩ := h
  have h := ((Conv.const (ν:ℝ)).mul hB).add hB.euler
  refine ⟨ν,_,_,h,?_⟩
  filter_upwards [(eventually_nhdsWithin_eventually_nhds_iff_of_isOpen isOpen_Ioi).mpr he,
    self_mem_nhdsWithin,hB.smooth.1] with t he ht hb
  have hd := ((H_deriv ht ν).mul hb.hasDerivAt).congr_of_eventuallyEq he
  change 0 < t at ht
  simp only [Puiseux.euler,hd.deriv]
  field_simp

theorem arithmetic : Arithmetic := by
  refine ⟨?_,fun b c hb hc => ⟨hb.add hc,hb.mul hc,hb.inv,hb.euler⟩,?_⟩
  · intro b hb
    rcases hb.leading with h | ⟨ν,w,B,hw,hB,hi⟩
    · exact .inl h
    obtain ⟨m,hm,F,hF,hv,h⟩ := hB.ramify
    right
    refine ⟨ν,m,F,hm,hF,hv.trans_ne hw,?_⟩
    filter_upwards [hi,h] with t ht ht'
    rw [ht,ht']
  · intro n b v F hg ht hF
    exact Conv.tuple (fun i => (hg i).converging (ht i)) hF

end Speissegger.Puiseux
