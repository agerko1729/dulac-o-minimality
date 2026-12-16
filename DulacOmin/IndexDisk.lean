module

public import DulacOmin.IndexTurn

@[expose] public section

/-!
# The local index on an isolating disk

We use a positively oriented Euclidean circle, once around in unit
time. The angular increment is independent of the sufficiently small
positive radius. Compactness over one period makes it locally
constant throughout any continuous family of nonvanishing loops.
-/

noncomputable section
open Set Filter Topology Function Dulac
namespace DulacOmin.Index

def phase (t : ℝ) : Circle := Circle.exp (2 * Real.pi * t)

theorem phase_cont : Continuous phase := Circle.exp.continuous.comp (continuous_const.mul continuous_id)

theorem phase_periodic : Periodic phase 1 := by
  unfold phase
  simpa only [div_one] using (AddCircle.scaled_exp_map_periodic (T := (1 : ℝ)))

theorem phase_surjective : Surjective phase := by
  intro z
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective z
  refine ⟨θ / (2 * Real.pi), ?_⟩
  rw [phase, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  exact hθ

def circlePoint (x : Plane) (r : ℝ) (z : Circle) : Plane := x + vec.symm (r • (z : ℂ))
def diskPoint (x : Plane) (r t : ℝ) : Plane := circlePoint x r (phase t)

theorem diskPoint_cont : Continuous (fun w : Plane × ℝ × ℝ => diskPoint w.1 w.2.1 w.2.2) :=
  continuous_fst.add (vec.symm.continuous.comp (continuous_snd.fst.smul
    (continuous_subtype_val.comp (phase_cont.comp continuous_snd.snd))))

theorem diskPoint_periodic (x : Plane) (r : ℝ) : Periodic (diskPoint x r) 1 :=
  fun t => congrArg (circlePoint x r) (phase_periodic t)

theorem diskPoint_diff (x : Plane) (r t : ℝ) : vec (diskPoint x r t - x) = r • (phase t : ℂ) := by
  simp [diskPoint, circlePoint]

theorem diskPoint_norm (x : Plane) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    ‖vec (diskPoint x r t - x)‖ = r := by
  rw [diskPoint_diff, norm_smul, Real.norm_of_nonneg hr, Circle.norm_coe, mul_one]

theorem diskPoint_ne (x : Plane) {r : ℝ} (hr : 0 < r) (t : ℝ) : diskPoint x r t ≠ x := by
  have h := diskPoint_norm x hr.le t
  intro he
  rw [he, sub_self, map_zero, norm_zero] at h
  exact hr.ne h

theorem diskPoint_covers {x y : Plane} {r : ℝ} (hr : 0 < r) (hy : ‖vec (y - x)‖ = r) :
    ∃ t, diskPoint x r t = y := by
  have hn : ‖r⁻¹ • vec (y - x)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hy, inv_mul_cancel₀ hr.ne']
  let z : Circle := ⟨_, mem_sphere_zero_iff_norm.mpr hn⟩
  obtain ⟨t, ht⟩ := phase_surjective z
  have h : vec (diskPoint x r t - x) = vec (y - x) := by
    rw [diskPoint_diff, ht]
    exact smul_inv_smul₀ hr.ne' _
  exact ⟨t, sub_left_injective (vec.injective h)⟩

variable {E : Type} [TopologicalSpace E] {M : E × ℝ → ℂ} {S : Set E}

theorem family_turn (hc : Continuous M) (hl : ∀ x ∈ S, Loop (fun t => M (x, t))) :
    IsLocallyConstant (fun x : S => turn (fun t => M (x.val, t))) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have h : ∀ᶠ y in 𝓝 x.val, ∀ t ∈ Icc (0 : ℝ) 1, dir (M (y, t)) ≠ -dir (M (x.val, t)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hn := (hl x.val x.property).nz t
    have hd : ContinuousAt dir (M (x.val, t)) :=
      continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt)
        (by simpa using hn)
    have hd' : dir (M (x.val, t)) ≠ -dir (M (x.val, t)) := by
      have h₀ : dir (M (x.val, t)) ≠ 0 := div_ne_zero hn (by simpa using hn)
      intro he
      apply h₀
      linear_combination he / 2
    have ha : ContinuousAt (fun w : E × ℝ => dir (M w)) (x.val, t) := hd.comp hc.continuousAt
    have hb : ContinuousAt (fun w : E × ℝ => -dir (M (x.val, w.2))) (x.val, t) :=
      (ha.comp_of_eq (continuousAt_const.prodMk continuousAt_snd) rfl).neg
    exact (ha.ne_iff_eventually_ne hb).mp hd'
  filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually h] with y hy
  have hx := hl x.val x.property
  have hy' := hl y.val y.property
  apply hy'.eq hx
  intro t
  let f := fun s => (M (y.val, s), M (x.val, s))
  have hp : Periodic f 1 := fun s => Prod.ext (hy'.per s) (hx.per s)
  have he : f '' Icc 0 1 = range f := by simpa using hp.image_Icc zero_lt_one 0
  obtain ⟨s, hs, hv⟩ := he.symm ▸ mem_range_self t
  exact (congrArg (fun v : ℂ × ℂ => dir v.1 ≠ -dir v.2) hv).mp (hy s hs)

def Isolates (V : Plane → Plane) (G : Set Plane) (x : Plane) (r : ℝ) : Prop :=
  0 < r ∧ ∀ y, ‖vec (y - x)‖ ≤ r → y ∈ G ∧ (y ≠ x → V y ≠ 0)

def diskIndex (V : Plane → Plane) (x : Plane) (r : ℝ) : ℤ :=
  turn (fun t => vec (V (diskPoint x r t)))

/-- Every equilibrium in the domain is isolated and has nonpositive
winding on a sufficiently small positive circle. -/
def Nonpositive (V : Plane → Plane) (G : Set Plane) : Prop :=
  ∀ x ∈ G, V x = 0 → ∃ r, Isolates V G x r ∧ diskIndex V x r ≤ 0

variable {V : Plane → Plane} {G : Set Plane} {x : Plane} {r s : ℝ}

theorem Isolates.mono (h : Isolates V G x r) (hs : 0 < s) (hle : s ≤ r) : Isolates V G x s :=
  ⟨hs, fun y hy => h.2 y (hy.trans hle)⟩

theorem Isolates.loop (h : Isolates V G x r) (hc : Continuous V) :
    Loop (fun t => vec (V (diskPoint x r t))) := by
  have hd : Continuous (diskPoint x r) :=
    diskPoint_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  exact ⟨vec.continuous.comp (hc.comp hd), fun t => congrArg (vec ∘ V) (diskPoint_periodic x r t),
    fun t => vec.map_ne_zero_iff.mpr ((h.2 _ (diskPoint_norm x h.1.le t).le).2 (diskPoint_ne x h.1 t))⟩

theorem Isolates.equal_index (h : Isolates V G x r) (h' : Isolates V G x s) (hc : Continuous V) :
    diskIndex V x r = diskIndex V x s := by
  wlog hrs : s ≤ r generalizing r s
  · exact (this h' h (le_of_not_ge hrs)).symm
  let M := fun w : ℝ × ℝ => vec (V (diskPoint x w.1 w.2))
  have hM : Continuous M := vec.continuous.comp (hc.comp
    (diskPoint_cont.comp (continuous_const.prodMk continuous_id)))
  have hl : ∀ q ∈ Ioc 0 r, Loop (fun t => M (q, t)) := fun q hq => (h.mono hq.1 hq.2).loop hc
  have : PreconnectedSpace (Ioc 0 r) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioc
  exact (family_turn hM hl).apply_eq_of_preconnectedSpace ⟨r, h.1, le_rfl⟩ ⟨s, h'.1, hrs⟩

end DulacOmin.Index
