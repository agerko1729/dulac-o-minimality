import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Topology.Sequences

/-! A finite lower accumulation value along a region. -/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Short.Kneser

theorem lowest_cluster {U : Set ℂ} {L : ℂ} (v : ℂ → ℝ)
    (hb : ∀ᶠ z in 𝓝[U] L, 0 ≤ v z) (hbad : ¬ Tendsto v (𝓝[U] L) atTop) :
    ∃ (l : ℝ) (z : ℕ → ℂ), (∀ n, z n ∈ U) ∧ Tendsto z atTop (𝓝 L) ∧
      Tendsto (fun n => v (z n)) atTop (𝓝 l) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ w in 𝓝[U] L, l - ε ≤ v w := by
  let T := {a : ℝ | ∀ᶠ w in 𝓝[U] L, a ≤ v w}
  have hn : T.Nonempty := ⟨0,hb⟩
  have hu : BddAbove T := by
    by_contra h
    apply hbad
    apply Filter.tendsto_atTop.mpr
    intro b
    obtain ⟨a,ha,hba⟩ := not_bddAbove_iff.mp h b
    change ∀ᶠ z in 𝓝[U] L, a ≤ v z at ha
    exact ha.mono (fun _ hx => hba.le.trans hx)
  let l := sSup T
  have hlo : ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝[U] L, l - ε < v z := by
    intro ε hε
    obtain ⟨a,ha,hle⟩ := exists_lt_of_lt_csSup hn (show l-ε < l by linarith)
    change ∀ᶠ z in 𝓝[U] L, a ≤ v z at ha
    exact ha.mono (fun _ hz => hle.trans_le hz)
  have hhi : ∀ ε : ℝ, 0 < ε → ∃ᶠ z in 𝓝[U] L, v z < l + ε := by
    intro ε hε h
    have hh : l+ε ∈ T := h.mono (fun _ hz => le_of_not_gt hz)
    have hle : l+ε ≤ l := le_csSup hu hh
    linarith
  let V := {p : ℂ × ℝ | p.1 ∈ U ∧ v p.1 = p.2}
  have hm : (L,l) ∈ closure V := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hnear : ∀ᶠ z in 𝓝[U] L, z ∈ ball L ε :=
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hε)
    obtain ⟨z,hz1,hz2,hz3,hz4⟩ :=
      ((hhi ε hε).and_eventually ((hlo ε hε).and (hnear.and eventually_mem_nhdsWithin))).exists
    refine ⟨(z,v z),⟨hz4,rfl⟩,?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [dist_comm] using hz3, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩
  obtain ⟨q,hq,hlim⟩ := mem_closure_iff_seq_limit.mp hm
  rw [nhds_prod_eq] at hlim
  refine ⟨l,fun n => (q n).1,fun n => (hq n).1,hlim.fst,?_,
    fun ε he => (hlo ε he).mono (fun _ hz => hz.le)⟩
  simpa only [show ∀ n, v (q n).1 = (q n).2 from fun n => (hq n).2] using hlim.snd

end Short.Kneser
