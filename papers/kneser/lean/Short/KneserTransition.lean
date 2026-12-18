import Short.KneserRigidity
import Short.KneserTile

/-! Uniqueness via an entire transition between two developments. -/

noncomputable section

namespace Short.Kneser

open Set Function Filter
open scoped Topology

variable {a : ℝ} {F G : ℂ → ℂ}

def Tiling.toEquiv (h : Tiling a F) : (tile a × ℤ) ≃ ℂ :=
  Equiv.ofBijective _ h.bijective

def transition (hF : Tiling a F) (hG : Tiling a G) : ℂ ≃ ℂ :=
  hF.toEquiv.symm.trans hG.toEquiv

theorem transition_apply (hF : Tiling a F) (hG : Tiling a G)
    {z : ℂ} (hz : z ∈ tile a) (k : ℤ) :
    transition hF hG (F z + k) = G z + k := by
  let p : tile a × ℤ := (⟨z,hz⟩,k)
  change hG.toEquiv (hF.toEquiv.symm (hF.toEquiv p)) = hG.toEquiv p
  rw [Equiv.symm_apply_apply]

theorem transition_chart (ha : FirstFixedPoint a) (hF : Tiling a F) (hG : Tiling a G)
    {z : ℂ} (hz : z ∈ tile a) (k : ℤ) :
    ∀ᶠ w in 𝓝 z, transition hF hG (F w + k) = G w + k := by
  filter_upwards [hF.near ha hz, hG.near ha hz] with w hw hw'
  rcases lt_or_ge w.re a with hl | hr
  · have h := transition_apply hF hG (hw.2 hl).1 (k - 1)
    rw [(hw.2 hl).2, (hw'.2 hl).2, Int.cast_sub, Int.cast_one] at h
    simpa [add_assoc, add_comm, add_left_comm] using h
  · exact transition_apply hF hG ⟨hr,hw.1⟩ k

theorem transition_differentiable (ha : FirstFixedPoint a)
    (hF : Tiling a F) (hG : Tiling a G) :
    Differentiable ℂ (transition hF hG) := by
  intro x
  obtain ⟨⟨⟨z,hz⟩,k⟩, rfl⟩ := hF.bijective.2 x
  let f : ℂ → ℂ := fun w => F w + k
  let g : ℂ → ℂ := fun w => G w + k
  change DifferentiableAt ℂ _ (f z)
  have hf : HasStrictDerivAt f (deriv F z) z :=
    (hF.analytic z hz).hasStrictDerivAt.add_const _
  have hf' := hF.deriv_ne_zero ha hz
  let u := hf.localInverse _ _ _ hf'
  have hu : u (f z) = z := (hf.eventually_left_inverse hf').self_of_nhds
  have hd : DifferentiableAt ℂ u (f z) := (hf.to_localInverse hf').hasDerivAt.differentiableAt
  have hg : DifferentiableAt ℂ g (u (f z)) := by
    rw [hu]
    exact (hG.analytic z hz).differentiableAt.add_const _
  have hloc : ∀ᶠ w in 𝓝 (f z), transition hF hG w = g (u w) := by
    have hlim : Tendsto u (𝓝 (f z)) (𝓝 z) := by
      simpa only [hu] using hd.continuousAt.tendsto
    filter_upwards [hf.eventually_right_inverse hf',
       hlim.eventually (transition_chart ha hF hG hz k)] with w hw he
    change f (u w) = w at hw
    change transition hF hG (f (u w)) = g (u w) at he
    rwa [hw] at he
  exact (hg.comp (f z) hd).congr_of_eventuallyEq hloc

theorem tiling_unique (ha : FirstFixedPoint a) (hF : Tiling a F) (hG : Tiling a G)
    (hF1 : F 1 = 0) (hG1 : G 1 = 0) : EqOn F G (tile a) := by
  let W : ℂ ≃ₜ ℂ :=
    { transition hF hG with
      continuous_toFun := (transition_differentiable ha hF hG).continuous
      continuous_invFun := (transition_differentiable ha hG hF).continuous }
  have h1 : (1 : ℂ) ∈ tile a := by
    simpa using ha.mem_real (show 1 ∈ Ico a (Real.exp a) from
      ⟨ha.lt_one.le, by linarith [Real.add_one_le_exp a, ha.pos]⟩)
  have hn (n : ℕ) : W n = n := by
    change transition hF hG n = n
    simpa only [hF1, hG1, Int.cast_natCast, zero_add] using transition_apply hF hG h1 (n:ℤ)
  have hW := rigid W (transition_differentiable ha hF hG) hn
  intro z hz
  have h : W (F z) = G z := by
    change transition hF hG (F z) = G z
    simpa using transition_apply hF hG hz 0
  exact (hW _).symm.trans h

end Short.Kneser
