module

public import SharpLN.LiftConnected

/-!
# A simple equation along a section

On a root profile some derivative in the lifting list has a
simple zero. Locally its vanishing recovers the entire profile
over the base even when the original equations are singular.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Delineation

open Set Filter Polynomial
open scoped Topology

noncomputable section

variable {σ Y : Type*} {P : Finset (Family σ)} {d : ℕ}

theorem Full.pivot (h : Full P d) {x : σ → ℝ} {t : ℝ} (ht : t ∈ realRoots P x) :
    ∃ q ∈ P, (fiber q x).eval t = 0 ∧ (fiber q.derivative x).eval t ≠ 0 := by
  obtain ⟨p,hp,hn,hz⟩ := realRoots_iff.mp ht
  suffices he : ∀ k : ℕ, ∀ r ∈ P, (fiber r x).natDegree ≤ k → fiber r x ≠ 0 →
      (fiber r x).eval t = 0 → ∃ q ∈ P, (fiber q x).eval t = 0 ∧ (fiber q.derivative x).eval t ≠ 0 by
    exact he _ p hp le_rfl hn hz
  intro k
  induction k with
  | zero =>
    intro r _ hr hn he
    rw [eq_C_of_natDegree_le_zero hr, eval_C] at he
    exact (hn (by rw [eq_C_of_natDegree_le_zero hr, he, map_zero])).elim
  | succ k ih =>
    intro r hr hd hn he
    by_cases hz : (fiber r.derivative x).eval t = 0
    · have ht : fiber r.derivative x = (fiber r x).derivative := (derivative_map _ _).symm
      have hne : fiber r.derivative x ≠ 0 := by
        rw [ht, derivative_ne_zero]
        intro hz'
        rw [eq_C_of_natDegree_eq_zero hz', eval_C] at he
        exact hn (by rw [eq_C_of_natDegree_eq_zero hz', he, map_zero])
      exact ih _ (h.der _ hr) (by rw [ht]; exact (natDegree_derivative_le _).trans (by omega)) hne hz
    · exact ⟨r,hr,he,hz⟩

theorem System.equation [TopologicalSpace Y] {v : Y → σ → ℝ} {x : Y}
    (H : System P v) {p : Family σ} (hp : p ∈ P) {t : ℝ}
    (h₀ : (fiber p (v x)).eval t = 0) (h' : (fiber p.derivative (v x)).eval t ≠ 0) :
    ∀ᶠ z : Y × ℝ in 𝓝 (x,t), (fiber p (v z.1)).eval z.2 = 0 → profile P (v x) t (v z.1) z.2 := by
  have hn : fiber p (v x) ≠ 0 := by
    intro he
    apply h'
    rw [show fiber p.derivative (v x) = (fiber p (v x)).derivative from (derivative_map _ _).symm, he]
    simp
  have hz := (real_mem (v := v) (x := x)).mpr ⟨hn,h₀⟩
  have h := H.single _ hp
  have hc := (h.continues H.cont x).near_match (Eventually.of_forall fun y => h.count y x) (t : ℂ)
  have he : Continuous (fun a : Y × ℝ => (a.1,(a.2 : ℂ))) :=
    continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)
  filter_upwards [(he.tendsto (x,t)).eventually hc, (continuous_fst.tendsto (x,t)).eventually
    (H.branch_profile hp hz)] with z hmatch hl hzero
  have hm : (z.2 : ℂ) ∈ rootsAt p v z.1 :=
    mem_iff.mpr ⟨(h.null x z.1).not.mp (mem_iff.mp hz).1, by simp [specialize_real, hzero]⟩
  have ht : z.2 = branch p v t z.1 := congrArg Complex.re (hmatch hm)
  rw [ht]
  exact hl.2

end
end SharpLN.Delineation
