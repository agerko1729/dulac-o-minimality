module
public import PuiseuxPrepare
public import PuiseuxForms
public import PuiseuxResonate

/-! The logarithmic quotient is prepared afresh after a rational tilt.
All contributions to the numerator are added before its leading term
is extracted. -/
@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Puiseux
set_option autoImplicit false

variable {X : Type} {l : Filter X} [l.NeBot] {x y P Q : X → ℝ}
  {v : ℝ} {b : ℝ → ℝ} {σ : ℝ}

theorem separated_raw (hx : Tendsto x l (𝓝[>] 0)) (hb : Conv b v)
    (hs : σ = 1 ∨ σ = -1) (hu : Separated l x (distanceTo x y b σ))
    (hp : Form l x y v P) (hq : Form l x y v Q) (hn : ∀ᶠ z in l, P z ≠ 0) (γ : ℚ) :
    Raw l x y (fun z => Q z / P z) b σ γ := by
  let u := distanceTo x y b σ
  have yval (z : X) : b (x z) + σ*u z = y z := by
    dsimp [u,distanceTo]
    rcases hs with h|h <;> rw [h] <;> ring
  have hy : Kernel l x u 0 y (fun w => v+σ*w) :=
    ((hb.kernel hx).add ((Kernel.const σ).mul Kernel.state hx) hx).congr
      (.of_forall yval)
  have HP : Form l x u 0 P := hp.replace hy (by simp) hx
  have HQ : Form l x u 0 Q := hq.replace hy (by simp) hx
  let D := fun z => (y z - b (x z)) * P z
  let N := fun z => Q z - euler b (x z) * P z - (γ:ℝ) * D z
  have HD : Form l x u 0 D := (hy.form.sub (hb.kernel hx).form hx).mul HP hx
  have HN : Form l x u 0 N :=
    (HQ.sub ((hb.euler.kernel hx).form.mul HP hx) hx).sub ((Kernel.const (γ:ℝ)).form.mul HD hx) hx
  have hd : ∀ᶠ z in l, y z - b (x z) ≠ 0 := by
    filter_upwards [hu.1] with z hz
    intro h
    simp [distanceTo,h] at hz
  have e : (fun z => N z / D z) =ᶠ[l] tilted x y (fun z => Q z / P z) b γ := by
    filter_upwards [hd,hn] with z h h'
    dsimp [N,D,tilted]
    field_simp
  rcases HD.prepare hx hu with bad | ⟨c,d,hD⟩
  · obtain ⟨z,h,h',hz⟩ := (hd.and (hn.and bad)).exists
    exact (mul_ne_zero h h' hz).elim
  rcases HN.prepare hx hu with hz | ⟨a,t,hN⟩
  · left
    filter_upwards [e,hz] with z h h'
    rw [← h,h',zero_div]
  right
  exact ⟨_,_,(hN.quot hD (hx.eventually self_mem_nhdsWithin) hu.1).congr e⟩

theorem separated_case {l : Ultrafilter X} (hx : Tendsto x l (𝓝[>] 0))
    (hb : Conv b v) (hs : σ = 1 ∨ σ = -1)
    (hu : Separated l x (fun z => σ * (y z - b (x z))))
    (hp : Form l x y v P) (hq : Form l x y v Q)
    (hn : ∀ᶠ z in (l : Filter X), P z ≠ 0) :
    Annular l x y (fun z => Q z / P z) :=
  retune hb.germ hs hu (separated_raw hx hb hs hu hp hq hn)

end Speissegger.Puiseux
