module
public import PuiseuxDecrease

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Puiseux
set_option autoImplicit false

variable {X : Type} {l : Filter X} {x y a : X → ℝ} {v : ℝ} {s : ℚ} {k : ℕ}

theorem HasOrder.kernel (h : HasOrder l x y v a s k) (hx : Tendsto x l (𝓝[>] 0)) :
    ∃ f, Kernel l x y v (fun z => a z / H s (x z)) f ∧ iteratedDeriv k f v ≠ 0 := by
  obtain ⟨r,hr,F,hF,ho,he⟩ := h
  refine ⟨fun t => F (0,t),⟨r,hr,F,hF,fun _ => rfl,?_⟩,ho.active⟩
  filter_upwards [he,hx.eventually self_mem_nhdsWithin] with z he hz
  rw [he,mul_div_cancel_left₀ _ (H_ne hz _)]

@[simp] theorem affine_id : affine x y (fun _ => 0) 0 = y := by funext z; simp [affine]

@[simp] theorem drift_id : drift x y a (fun _ => 0) 0 = a := by funext z; simp [drift,euler]

theorem HasOrder.simple (h : HasOrder l x y v a s k) (hx : Tendsto x l (𝓝[>] 0))
    (hy : Tendsto y l (𝓝 v)) (hk : k < 2) : Regular l x y a := by
  obtain ⟨f,hf,he⟩ := h.kernel hx
  refine ⟨fun _ => 0,0,v,Germ.const 0,by simpa,?_⟩
  rw [drift_id,affine_id]
  right
  refine ⟨s,f,hf,?_⟩
  rcases show k = 0 ∨ k = 1 by omega with rfl | rfl
  · left; simpa using he
  · right; simpa using he

/-- Second induction. The affine change acts on the actual velocity. -/
theorem HasOrder.resolve [NeBot l] (h : HasOrder l x y v a s k)
    (hx : Tendsto x l (𝓝[>] 0)) (hy : Tendsto y l (𝓝 v)) (hc : Comparable l x y) :
    Regular l x y a := by
  generalize hn : rank s k = n
  induction n using Nat.strong_induction_on generalizing s k v y a with
  | h n ih =>
    by_cases hk : k < 2
    · exact h.simple hx hy hk
    let D := (h.expand hx hy hc (by omega)).some
    obtain ⟨t,j,hj,hj'⟩ := D.decrease hx (by omega)
    exact Regular.lift hx D.center.germ
      (ih (rank t j) (hj'.trans_eq hn) hj D.limit (hc.change hx D.center.germ D.γ) rfl)

theorem Form.resolve [NeBot l] (h : Form l x y v a) (hx : Tendsto x l (𝓝[>] 0))
    (hy : Tendsto y l (𝓝 v)) (hc : Comparable l x y) : Regular l x y a := by
  rcases h.order hx hy with h | ⟨s,k,h⟩
  · exact ⟨fun _ => 0,0,v,Germ.const 0,by simpa,.inl (by simpa)⟩
  exact h.resolve hx hy hc

end Speissegger.Puiseux
