module

public import SharpLN.MultiAnnular

@[expose] public section

/-!
# Multiplicity depends on the ambient germ

Changing a representative outside a neighborhood of
the zero preserves its multiplicity. Each regular
annular zero contributes one.
-/

namespace SharpLN.Annular.Multiplicity

open Set Function Filter Ray
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {ι : Type} [Fintype ι] {F G : V ι → V ι} {x : V ι} {n : ℕ}

theorem HasMultiplicity.congr (h : HasMultiplicity F x n) (e : G =ᶠ[𝓝 x] F) :
    HasMultiplicity G x n := by
  obtain ⟨K,hK⟩ := h.1
  have hn := mem_interior_iff_mem_nhds.mp hK.center
  have hz : x ∈ isolated F := ⟨hK.zero,Filter.Eventually.mono hn hK.only⟩
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp e
  obtain ⟨T,hT,hf⟩ := localizes_exists hz (Filter.Eventually.mono hn hK.smooth) (ho.mem_nhds hx)
  have he (z : V ι) (hz : z ∈ T) : G =ᶠ[𝓝 z] F :=
    Filter.Eventually.mono (ho.mem_nhds (hT hz)) fun _ hw => hU hw
  have hv (z : V ι) (hz : z ∈ T) : G z = F z := hU (hT hz)
  have hg : Localizes G T x :=
    ⟨hf.compact,hf.center,e.self_of_nhds.trans hf.zero,
      fun z hz' he' => hf.only z hz' ((hv z hz').symm.trans he'),
      fun z hz' => (hf.smooth z hz').congr_of_eventuallyEq (he z hz')⟩
  apply hg.hasMultiplicity
  unfold NearCount
  filter_upwards [h.2 T hf] with y hy hr
  have hy' : fiber G T y = fiber F T y := by
    ext z
    by_cases hzt : z ∈ T
    · simp [fiber,hzt,hv z hzt]
    · simp [fiber,hzt]
  rw [hy']
  apply hy
  intro z hz'
  rw [← (he z hz'.1).fderiv_eq]
  exact hr z (hy'.symm ▸ hz')

theorem mult_germ (h : G =ᶠ[𝓝 x] F) : mult G x = mult F x := by
  have he : {n | HasMultiplicity G x n} = {n | HasMultiplicity F x n} := by
    ext n
    exact ⟨fun hn => hn.congr h.symm,fun hn => hn.congr h⟩
  rw [mult,mult,he]

theorem regular_one [DecidableEq ι] {A : Product ι} {l : ℝ} {m B d : ℕ}
    {Q : Chain A l m B} {T : Tests ι m d} (h : Q.IsRegularZero T x) :
    mult (Q.system T) x = 1 := by
  obtain ⟨_,hz,U,hu,he⟩ := h.isolated
  have ht : x ∈ isolated (Q.system T) := ⟨hz,Filter.Eventually.mono hu he⟩
  have hh := (A.isOpen_P _).mem_nhds (A.K_subset_P Q.enlarged h.1)
  obtain ⟨K,_,hK⟩ := localizes_exists ht
    (Filter.Eventually.mono hh fun _ hp => Q.system_contDiffAt T 2 hp) hh
  exact hK.regular h.2.2.1

end
end SharpLN.Annular.Multiplicity
