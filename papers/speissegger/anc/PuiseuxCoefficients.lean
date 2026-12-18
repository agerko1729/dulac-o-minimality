module
public import PuiseuxNormalized

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Puiseux
set_option autoImplicit false

variable {k : ℕ} {c : Fin k → ℝ → ℝ}

theorem Germ.above {b : ℝ → ℝ} (hb : Germ b) (s : ℚ) :
    ∃ (r : ℚ) (u : ℝ), (u ≠ 0 ∨ r = s) ∧
      ∀ t ≤ r, Conv (fun x => b x / H t x) (if t = r then u else 0) := by
  rcases hb.leading with h | ⟨r,v,B,hv,hB,he⟩
  · refine ⟨s,0,.inr rfl,fun t _ => ?_⟩
    simp only [ite_self]
    exact (Conv.const 0).congr (h.mono fun x hx => by simp only [hx,zero_div])
  exact ⟨r,v,.inl hv,fun _ ht => adjusted hB he ht⟩

/-- Common extraction is performed only after each coefficient has
been collected, so cancellations within it are included. -/
theorem extract (hc : ∀ i, Germ (c i)) (s : ℚ) :
    ∃ (t : ℚ) (a : Fin k → ℝ), t ≤ s ∧ (a ≠ 0 ∨ t = s) ∧
      ∀ i, Conv (fun x => c i x / H t x) (a i) := by
  classical
  choose r u hu hr using fun i => (hc i).above s
  let R := fun i : Option (Fin k) => i.elim s r
  obtain ⟨j,_,hm⟩ := Finset.univ.exists_min_image R ⟨none,Finset.mem_univ _⟩
  let t := R j
  let a := fun i => if t = r i then u i else 0
  refine ⟨t,a,hm none (Finset.mem_univ _),?_,fun i => hr i _ (hm (some i) (Finset.mem_univ _))⟩
  cases j with
  | none => exact .inr rfl
  | some i =>
    rcases hu i with h | h
    · left
      intro hz
      exact h (by simpa [a,t,R] using congrFun hz i)
    exact .inr h

theorem Conv.constant_divisor {c u : ℝ} {r : ℚ} (h : Conv (fun x => c / H r x) u)
    (hn : u ≠ 0) : c ≠ 0 ∧ r = 0 := by
  have hc : c ≠ 0 := by
    intro hc
    subst c
    have he : Tendsto (fun x => 0 / H r x) (𝓝[>] (0:ℝ)) (𝓝 0) := by simp
    exact hn (tendsto_nhds_unique h.limit he)
  refine ⟨hc,?_⟩
  rcases lt_trichotomy r 0 with hr | hr | hr
  · have ht : Tendsto (fun x => c / H r x) (𝓝[>] (0:ℝ)) (𝓝 (c*0)) := by
      apply ((H_lim (neg_pos.mpr hr)).const_mul c).congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [H_neg hx,div_eq_mul_inv]
    exact (hn (by simpa using tendsto_nhds_unique h.limit ht)).elim
  · exact hr
  · have ht : Tendsto (fun _ : ℝ => c) (𝓝[>] 0) (𝓝 (u*0)) := by
      apply (h.limit.mul (H_lim hr)).congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact div_mul_cancel₀ _ (H_ne hx _)
    exact (hc (by simpa using tendsto_nhds_unique tendsto_const_nhds ht)).elim

end Speissegger.Puiseux
