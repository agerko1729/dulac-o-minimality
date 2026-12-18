import Short.Stream
import Short.HermiteJet
import Short.LogScale

noncomputable section

namespace Short
open AbelFormalization Function Flat Filter

variable {u : ℕ → ℝ} {A : ℝ → ℝ} {d : ℕ}

private theorem htwo (hu : Tendsto u atTop atTop) (k : ℕ) : 2 ≤ LogScale u k :=
  (lt_LogScale hu k 2).le

private theorem moderateReal (hu : Tendsto u atTop atTop) (k : ℕ) (c : ℝ) :
    Mod (LogScale u k) (c : Hyperreal) := by
  refine ⟨1,?_⟩
  rw [pow_one,abs_le]
  exact ⟨neg_le.mp (lt_LogScale hu k (-c)).le, (lt_LogScale hu k c).le⟩

private theorem time_le (hA : IsAbel A) {x : ℝ} (hx : 1 ≤ x) : A x ≤ x := by
  have h (n : ℕ) : (n : ℝ) + 1 ≤ E^[n] (1 : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', Nat.cast_succ]
      exact (add_le_add ih (le_refl 1)).trans (Real.add_one_le_exp _)
  have h' := (Nat.lt_floor_add_one x).le.trans (h ⌊x⌋₊)
  have h'' := hA.strictMonoOn.monotoneOn (zero_lt_one.trans_le hx)
    (E_iterate_pos zero_lt_one _) h'
  rw [hA.abel_iterate_one] at h''
  exact h''.trans (Nat.floor_le (zero_le_one.trans hx))

private theorem mtime (hA : IsAbel A) (hu : Tendsto u atTop atTop) (k : ℕ) :
    Mod (LogScale u k) (Hyperreal.ofSeq (fun n => A (u n))) := by
  let v := fun n => L^[k] (u n)
  have hv : Tendsto v atTop atTop := (tendsto_L_iterate_atTop _).comp hu
  have he : Hyperreal.ofSeq (fun n => A (u n)) =
      Hyperreal.ofSeq (fun n => A (v n)) + Hyperreal.ofReal (k : ℝ) := by
    apply Germ.coe_eq.mpr
    exact ((hu.eventually (eventually_positivePreimage k)).mono
      fun n hn => hA.time_at_depth hn).filter_mono Nat.hyperfilter_le_atTop
  rw [he]
  refine Mod.add ?_ (moderateReal hu k _) (htwo hu k)
  have h := (hv.eventually (eventually_ge_atTop (1:ℝ))).filter_mono Nat.hyperfilter_le_atTop
  have hpos : 0 ≤ Hyperreal.ofSeq (fun n => A (v n)) :=
    Hyperreal.ofSeq_le_ofSeq.mpr (h.mono fun n hn => hA.nonneg_of_one_le hn)
  refine ⟨1,?_⟩
  rw [pow_one, abs_of_nonneg hpos]
  exact Hyperreal.ofSeq_le_ofSeq.mpr (h.mono fun n hn => time_le hA hn)

private def pure (A : ℝ → ℝ) (u : ℕ → ℝ) (k : ℕ) (r : Fin (d+1)) : Hyperreal :=
  Hyperreal.ofSeq fun n => iteratedDeriv (r.val+1) A (L^[k] (u n))

private theorem pure_bdd (hA : IsAbel A) (hu : Tendsto u atTop atTop) (k : ℕ)
    (r : Fin (d+1)) : |pure A u k r| ≤ 1 := by
  have hb := (((tendsto_L_iterate_atTop k).comp hu).eventually
    (hA.eventually_iteratedDeriv_le_one (r:=r.val+1) (by omega))).filter_mono
      Nat.hyperfilter_le_atTop
  rw [abs_le]
  exact ⟨Hyperreal.ofSeq_le_ofSeq.mpr (hb.mono fun _ h => (abs_le.mp h).1),
    Hyperreal.ofSeq_le_ofSeq.mpr (hb.mono fun _ h => (abs_le.mp h).2)⟩

private theorem pure_pos (hA : IsAbel A) (hu : Tendsto u atTop atTop) (k : ℕ) :
    0 < pure A u k (0 : Fin (d+1)) := by
  apply Hyperreal.ofSeq_lt_ofSeq.mpr
  apply Filter.Eventually.filter_mono Nat.hyperfilter_le_atTop
  filter_upwards [((tendsto_L_iterate_atTop k).comp hu).eventually
    (eventually_gt_atTop (0 : ℝ))] with n hn
  simpa only [Fin.val_zero, Nat.zero_add, iteratedDeriv_one] using
    hA.deriv_pos (L^[k] (u n)) hn

private theorem pure_inv (hA : IsAbel A) (hu : Tendsto u atTop atTop) (k : ℕ) :
    Mod (LogScale u k) (pure A u k (0 : Fin (d+1)))⁻¹ := by
  refine ⟨2,?_⟩
  rw [abs_of_pos (inv_pos.mpr (pure_pos hA hu k)),LogScale_pow]
  apply Hyperreal.ofSeq_le_ofSeq.mpr
  apply Filter.Eventually.filter_mono Nat.hyperfilter_le_atTop
  filter_upwards [((tendsto_L_iterate_atTop k).comp hu).eventually
      hA.eventually_inv_deriv_le_sq] with n hn
  simpa only [Fin.val_zero, Nat.zero_add, iteratedDeriv_one, Function.comp_apply] using hn

private theorem pure_next (hA : IsAbel A) (hu : Tendsto u atTop atTop) (k : ℕ)
    (r : Fin (d+1)) :
    LogScale u k ^ (r.val+1) * pure A u k r = mix (pure A u (k+1)) r := by
  have he := hyper_stirJet A (fun n => L^[k+1] (u n)) r
  change _ = mix (pure A u (k+1)) r at he
  rw [← he, LogScale_pow]
  apply Germ.coe_eq.mpr
  apply Filter.Eventually.filter_mono Nat.hyperfilter_le_atTop
  filter_upwards [((tendsto_L_iterate_atTop k).comp hu).eventually
    (eventually_gt_atTop (1:ℝ))] with n hn
  change 1 < L^[k] (u n) at hn
  have hh := hA.stirJet_transport (u := L (L^[k] (u n))) (Real.log_pos hn) r
  change L^[k] (u n) ^ (r.val+1) * iteratedDeriv (r.val+1) A (L^[k] (u n)) = _
  rw [iterate_succ_apply']
  rwa [E_L (zero_lt_one.trans hn)] at hh

variable {Y : Fin (d+1) → ℕ → ℝ}

private theorem initial (hu : Tendsto u atTop atTop) (hY : jetEstimate A u Y)
    (y : Hyperreal) (hy : LogScale u 1 ≤ y) (hg : Negl y (LogScale u 0)⁻¹)
    (r : Fin (d+1)) :
    Negl y ((LogScale u 0)^(r.val+1) * Hyperreal.ofSeq (Y r) - mix (pure A u 1) r) := by
  obtain ⟨C,hC⟩ := hY.hyper r
  change |(LogScale u 0)^(r.val+1) * Hyperreal.ofSeq (Y r) - mix (pure A u 1) r|
    ≤ (C : Hyperreal) * (1 + LogScale u 1) / LogScale u 0 at hC
  rw [div_eq_mul_inv] at hC
  have h2 := htwo hu 1
  have hy2 := h2.trans hy
  have hm := (moderateReal hu 1 C).mul ((Mod.one _).add (Mod.self h2) h2) h2
  exact ((hm.mono h2 hy).mul_negl hg hy2).of_le (hC.trans (le_abs_self _)) hy2

private theorem moderateInitial (hA : IsAbel A) (hu : Tendsto u atTop atTop)
    (hY : jetEstimate A u Y) (r : Fin (d+1)) :
    Mod (LogScale u 0) (Hyperreal.ofSeq (Y r)) := by
  let s := LogScale u 0
  have hs : 2 ≤ s := htwo hu 0
  have hb : Mod s (s^(r.val+1) * Hyperreal.ofSeq (Y r) - mix (pure A u 1) r) :=
    (initial hu hY (LogScale u 1) le_rfl (LogScale_succ_negl hu 0) r).mod.mono
      (htwo hu 1) (LogScale_succ_le hu 0)
  have he : mix (pure A u 1) r = s^(r.val+1) * pure A u 0 r :=
    (pure_next hA hu 0 r).symm
  rw [he] at hb
  have hm := ((Mod.self hs).pow (r.val+1) hs).mul (Mod.of_le_one (pure_bdd hA hu 0 r)) hs
  have h' := hb.add hm hs
  rw [sub_add_cancel] at h'
  obtain ⟨n,hn⟩ := h'
  refine ⟨n, ?_⟩
  rw [abs_mul] at hn
  refine (le_mul_of_one_le_left (abs_nonneg _) ?_).trans hn
  exact (one_le_pow₀ (by linarith : 1 ≤ s)).trans (le_abs_self _)

/-- The observed jet starts the stream. All subsequent jets are exact. -/
def stream (hA : IsAbel A) (hu : Tendsto u atTop atTop)
    (hY : jetEstimate A u Y) : Stream d where
  s := LogScale u
  time := Hyperreal.ofSeq (fun n => A (u n))
  jet := fun
    | 0,r => Hyperreal.ofSeq (Y r)
    | k+1,r => pure A u (k+1) r
  large k c := (lt_LogScale hu k c).le
  dec := LogScale_succ_le hu
  gap := LogScale_succ_negl hu
  grows c := Hyperreal.ofSeq_le_ofSeq.mpr
    (((hA.tendsto_atTop.comp hu).eventually (eventually_ge_atTop c)).filter_mono
      Nat.hyperfilter_le_atTop)
  mtime := mtime hA hu
  mjet := by
    rintro (_|k) r
    · exact moderateInitial hA hu hY r
    · exact Mod.of_le_one (pure_bdd hA hu (k+1) r)
  first := by
    rintro (_|k) hk
    · contradiction
    · exact (pure_pos hA hu (k+1)).ne'
  inv := by
    rintro (_|k) hk
    · contradiction
    · exact pure_inv hA hu (k+1)
  start := initial hu hY
  next := by
    rintro (_|k) hk r
    · contradiction
    · exact pure_next hA hu (k+1) r

end Short
