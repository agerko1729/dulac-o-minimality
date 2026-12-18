module
public import PuiseuxForms
public import PuiseuxFactor

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Puiseux
set_option autoImplicit false

/-- A nonzero horizontal germ has a leading power and a convergent unit. -/
theorem Germ.leading {b : ℝ → ℝ} (h : Germ b) :
    (∀ᶠ x in 𝓝[>] (0:ℝ), b x = 0) ∨
      ∃ (ν : ℚ) (v : ℝ) (B : ℝ → ℝ), v ≠ 0 ∧ Conv B v ∧
        ∀ᶠ x in 𝓝[>] (0:ℝ), b x = H ν x * B x := by
  obtain ⟨s,_,_,⟨r,hr,F,hF,_,he⟩,hb⟩ := h
  by_cases hn : F =ᶠ[𝓝 0] fun _ => 0
  · left
    filter_upwards [hb,he,(H_lim hr).eventually hn] with x h i j
    rw [h,i,j,mul_zero]
  obtain ⟨k,G,hG,he',hu⟩ := factor₁ hF hn
  right
  refine ⟨s+r*k,G 0,fun x => G (H r x),hu,⟨r,hr,G,hG,rfl,.of_forall fun _ => rfl⟩,?_⟩
  filter_upwards [hb,he,(H_lim hr).eventually he',self_mem_nhdsWithin] with x h i j hx
  rw [h,i,j,H_add hx,H_nat hx,mul_assoc]

variable {X : Type} {l : Filter X} {x w a : X → ℝ} {v : ℝ}

/-- The order is vertical after the common horizontal power is removed. -/
def HasOrder (l : Filter X) (x w : X → ℝ) (v : ℝ) (a : X → ℝ) (s : ℚ) (d : ℕ) :=
  ∃ r : ℚ, 0 < r ∧ ∃ F : ℝ × ℝ → ℝ, AnalyticAt ℝ F (0,v) ∧ Descent.Order F 0 v d ∧
    ∀ᶠ z in l, a z = H s (x z) * F (H r (x z), w z)

theorem Form.order (h : Form l x w v a) (hx : Tendsto x l (𝓝[>] 0)) (hw : Tendsto w l (𝓝 v)) :
    (∀ᶠ z in l, a z = 0) ∨ ∃ s d, HasOrder l x w v a s d := by
  obtain ⟨s,_,r,hr,F,hF,_,he⟩ := h
  have ht := ((H_lim hr).comp hx).prodMk_nhds hw
  by_cases hn : F =ᶠ[𝓝 (0,v)] fun _ => 0
  · left
    filter_upwards [he,ht.eventually hn,hx.eventually self_mem_nhdsWithin] with z i j hz
    exact (div_eq_zero_iff.mp (i.trans j)).resolve_right (H_ne hz s)
  obtain ⟨k,G,hG,he',hu⟩ := factor hF hn
  obtain ⟨d,hd⟩ := Descent.exists_order hG hu
  right
  refine ⟨s+r*k,d,r,hr,G,hG,hd,?_⟩
  filter_upwards [he,ht.eventually he',hx.eventually self_mem_nhdsWithin] with z i j hz
  have hh := (div_eq_iff (H_ne hz s)).mp (i.trans j)
  rw [hh,H_add hz,H_nat hz]
  simp only [Function.comp_apply]
  ring

end Speissegger.Puiseux
