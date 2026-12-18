module
public import PuiseuxIteration

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Puiseux
set_option autoImplicit false

variable {X : Type} {l : Filter X} {x y a P Q : X → ℝ} {v : ℝ} {s : ℚ} {k : ℕ}

theorem Expansion.numerator (D : Expansion l x y v P s k)
    (hx : Tendsto x l (𝓝[>] 0)) (hp : Form l x y v P)
    (ha : Form l x y v (fun z => a z*P z)) :
    Form l x (affine x y D.b D.γ) D.u (fun z => drift x y a D.b D.γ z * P z) := by
  have ht := back (y := y) hx D.center D.pos D.u
  have hP := hp.replace ht rfl hx
  have hA := ha.replace ht rfl hx
  have hB := hA.sub ((D.center.euler.germ.form hx).mul hP hx) hx
  have hC := hB.mul ((Germ.power (-D.γ)).form hx) hx
  have hV := (Kernel.const (D.γ:ℝ)).form.mul (Kernel.state.form.mul hP hx) hx
  apply (hC.sub hV hx).congr
  filter_upwards [hx.eventually self_mem_nhdsWithin] with z hz
  rw [drift,H_neg hz]
  ring

/-- First induction. Depress and rescale the denominator to a unit.
The numerator, including the change of velocity, retains analytic form. -/
theorem HasOrder.quotient [NeBot l] (h : HasOrder l x y v P s k)
    (hx : Tendsto x l (𝓝[>] 0)) (hy : Tendsto y l (𝓝 v)) (hc : Comparable l x y)
    (ha : Form l x y v (fun z => a z*P z)) (hn : ∀ᶠ z in l, P z ≠ 0) : Regular l x y a := by
  induction k using Nat.strong_induction_on generalizing s v a y with
  | h k ih =>
    obtain ⟨f,hf,hu⟩ := h.kernel hx
    by_cases hk : k = 0
    · have ha' : Form l x y v a := by
        apply (ha.div hf (by simpa [hk] using hu) hx).congr
        exact hn.mono fun _ h => mul_div_cancel_right₀ _ h
      exact ha'.resolve hx hy hc
    let D := (h.expand hx hy hc (by omega)).some
    obtain ⟨t,j,hj,hh⟩ := D.denominator hx (by omega)
    exact Regular.lift hx D.center.germ
      (ih j hh hj D.limit (hc.change hx D.center.germ D.γ) (D.numerator hx ⟨s,f,hf⟩ ha))

theorem comparable_case [NeBot l] (hx : Tendsto x l (𝓝[>] 0)) (hy : Tendsto y l (𝓝 v))
    (hc : Comparable l x y) (hp : Form l x y v P) (hq : Form l x y v Q)
    (hn : ∀ᶠ z in l, P z ≠ 0) : Regular l x y (fun z => Q z / P z) := by
  rcases hp.order hx hy with he | ⟨s,k,h⟩
  · obtain ⟨_,he,hn⟩ := (he.and hn).exists
    exact (hn he).elim
  exact h.quotient hx hy hc (hq.congr (hn.mono fun _ e => (div_mul_cancel₀ _ e).symm)) hn

end Speissegger.Puiseux
