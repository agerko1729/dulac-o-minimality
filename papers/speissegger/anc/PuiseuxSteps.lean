module
public import PuiseuxDescentQuestion
public import PuiseuxDecrease

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Puiseux
set_option autoImplicit false

variable {X : Type} {l : Filter X} {x y a : X → ℝ} {v : ℝ} {s : ℚ} {k : ℕ}

theorem to_order (h : OrderAt l x y v a s k) (hx : Tendsto x l (𝓝[>] 0)) :
    HasOrder l x y v a s k := by
  obtain ⟨f,⟨r,hr,F,hF,he,hi⟩,hl,hn⟩ := h
  rw [← funext he] at hl hn
  refine ⟨r,hr,F,hF,⟨hl,hn⟩,?_⟩
  filter_upwards [hi,hx.eventually self_mem_nhdsWithin] with z hi hz
  rw [mul_comm]
  exact (div_eq_iff (H_ne hz _)).mp hi

theorem from_order (h : HasOrder l x y v a s k) (hx : Tendsto x l (𝓝[>] 0)) :
    OrderAt l x y v a s k := by
  obtain ⟨r,hr,F,hF,ho,he⟩ := h
  refine ⟨fun t => F (0,t),⟨r,hr,F,hF,fun _ => rfl,?_⟩,ho.lower,ho.active⟩
  filter_upwards [he,hx.eventually self_mem_nhdsWithin] with z he hz
  rw [he,mul_div_cancel_left₀ _ (H_ne hz _)]

theorem steps : Steps := by
  intro X l _ x y a v s d hx hy hc ho hd
  let D := ((to_order ho hx).expand hx hy hc hd).some
  obtain ⟨t,j,hj,hh⟩ := D.denominator hx hd
  refine ⟨D.b,D.γ,D.u,D.center,D.pos,D.nz,D.limit,hc.change hx D.center.germ D.γ,
    ⟨t,j,from_order hj hx,hh⟩,?_⟩
  intro hk
  obtain ⟨t,j,hj,hh⟩ := D.motion hx hk
  refine ⟨t,j,from_order hj hx,hh,?_⟩
  unfold measure
  rcases hh with hh | ⟨he,_,hn,hz⟩
  · split_ifs <;> omega
  have hp : s < 0 := hn.trans_lt (neg_neg_of_pos D.pos)
  simp [he,hp,hz]

end Speissegger.Puiseux
