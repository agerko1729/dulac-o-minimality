module
public import PuiseuxKernel

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Puiseux
set_option autoImplicit false

variable {X : Type} {l : Filter X} {x w y a b : X → ℝ} {v t : ℝ} {f g : ℝ → ℝ}

theorem Kernel.form (h : Kernel l x w v a f) : Form l x w v a :=
  ⟨0,f,h.congr (.of_forall fun _ => by simp)⟩

theorem Form.congr (h : Form l x w v a) (he : a =ᶠ[l] b) : Form l x w v b := by
  obtain ⟨r,f,h⟩ := h
  exact ⟨r,f,h.congr (he.mono fun z e => congrArg (fun u => u/H r (x z)) e)⟩

theorem Form.replace (ha : Form l x y t a) (hb : Kernel l x w v y g)
    (hv : g v = t) (hx : Tendsto x l (𝓝[>] 0)) : Form l x w v a := by
  obtain ⟨r,f,ha⟩ := ha
  exact ⟨r,_,ha.replace hb hv hx⟩

theorem Germ.form (h : Germ f) (hx : Tendsto x l (𝓝[>] 0)) :
    Form l x w v (fun z => f (x z)) := by
  obtain ⟨r,t,A,hA,he⟩ := h
  exact ⟨r,_,(adjusted hA he le_rfl).kernel hx⟩

theorem Form.mul (ha : Form l x w v a) (hb : Form l x w v b)
    (hx : Tendsto x l (𝓝[>] 0)) : Form l x w v (fun z => a z*b z) := by
  obtain ⟨r,f,ha⟩ := ha
  obtain ⟨s,g,hb⟩ := hb
  refine ⟨r+s,_,(ha.mul hb hx).congr ?_⟩
  filter_upwards [hx.eventually self_mem_nhdsWithin] with z hz
  rw [H_add hz,div_mul_div_comm]

theorem Kernel.down {r s : ℚ} (ha : Kernel l x w v (fun z => a z / H r (x z)) f)
    (hs : s ≤ r) (hx : Tendsto x l (𝓝[>] 0)) :
    ∃ g, Kernel l x w v (fun z => a z / H s (x z)) g := by
  rcases hs.eq_or_lt with rfl | hh
  · exact ⟨f,ha⟩
  refine ⟨_,(ha.mul ((Conv.power (sub_pos.mpr hh)).kernel hx) hx).congr ?_⟩
  filter_upwards [hx.eventually self_mem_nhdsWithin] with z hz
  rw [H_sub hz]
  field_simp [H_ne hz]

theorem Form.add (ha : Form l x w v a) (hb : Form l x w v b)
    (hx : Tendsto x l (𝓝[>] 0)) : Form l x w v (fun z => a z+b z) := by
  obtain ⟨r,f,ha⟩ := ha
  obtain ⟨s,g,hb⟩ := hb
  obtain ⟨_,ha⟩ := ha.down (min_le_left r s) hx
  obtain ⟨_,hb⟩ := hb.down (min_le_right r s) hx
  exact ⟨min r s,_,(ha.add hb hx).congr (.of_forall fun _ => (add_div ..).symm)⟩

theorem Form.sub (ha : Form l x w v a) (hb : Form l x w v b)
    (hx : Tendsto x l (𝓝[>] 0)) : Form l x w v (fun z => a z-b z) := by
  simpa [sub_eq_add_neg] using ha.add ((Kernel.const (-1)).form.mul hb hx) hx

theorem Form.div {r : ℚ} (ha : Form l x w v a)
    (hb : Kernel l x w v (fun z => b z / H r (x z)) g) (hg : g v ≠ 0)
    (hx : Tendsto x l (𝓝[>] 0)) : Form l x w v (fun z => a z / b z) := by
  obtain ⟨s,f,ha⟩ := ha
  refine ⟨s-r,_,(ha.combine hb hx (F := fun p => p.1 / p.2)
    (analyticAt_fst.div analyticAt_snd hg)).congr ?_⟩
  filter_upwards [hx.eventually self_mem_nhdsWithin] with z hz
  rw [H_sub hz]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

end Speissegger.Puiseux
