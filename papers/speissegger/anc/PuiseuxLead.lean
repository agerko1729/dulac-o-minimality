module
public import PuiseuxSmall

/-! Distinct state powers are strictly ordered at a separated cut.
A sum with a strictly smaller summand retains the larger leading term. -/
@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Puiseux
set_option autoImplicit false

variable {X : Type} {l : Filter X} {x u g g' h : X → ℝ} {a b c d : ℚ}

theorem mono_ne {z : X} (hx : 0 < x z) (hu : 0 < u z) (r s : ℚ) :
    mono x u r s z ≠ 0 := mul_ne_zero (H_ne hx r) (H_ne hu s)

theorem mono_add {z : X} (hx : 0 < x z) (hu : 0 < u z) (a b c d : ℚ) :
    mono x u (a+c) (b+d) z = mono x u a b z * mono x u c d z := by
  unfold mono
  rw [H_add hx,H_add hu]
  ring

theorem mono_sub {z : X} (hx : 0 < x z) (hu : 0 < u z) (a b c d : ℚ) :
    mono x u (a-c) (b-d) z = mono x u a b z / mono x u c d z := by
  unfold mono
  rw [H_sub hx,H_sub hu,div_mul_div_comm]

theorem Separated.order (hu : Separated l x u) (hx : ∀ᶠ z in l, 0 < x z)
    (a : ℚ) (j : ℕ) (hj : j ≠ 0) :
    Tendsto (mono x u a (j:ℚ)) l (𝓝 0) ∨
    Tendsto (mono x u (-a) (-(j:ℚ))) l (𝓝 0) := by
  let r := (-a) / (j:ℚ)
  have h : r * (j:ℚ) = -a := div_mul_cancel₀ _ (by exact_mod_cast hj)
  rcases hu.2.2 r with h₁ | h₂
  · left
    have ht := h₁.pow j
    rw [zero_pow hj] at ht
    apply ht.congr'
    filter_upwards [hx,hu.1] with z hz he
    have e : H (j:ℚ) (u z) = u z ^ j := by simpa using H_nat he 1 j
    simp only [mono,div_pow,← H_nat hz,h,H_neg hz,div_inv_eq_mul,e,mul_comm]
  · right
    have ht := h₂.pow j
    rw [zero_pow hj] at ht
    apply ht.congr'
    filter_upwards [hx,hu.1] with z hz he
    have e : H (j:ℚ) (u z) = u z ^ j := by simpa using H_nat he 1 j
    rw [mono,div_pow,← H_nat hz,h,H_neg he,e,div_eq_mul_inv]

def Lead (l : Filter X) (x u g : X → ℝ) (a b : ℚ) :=
  ∃ (f : X → ℝ) (v : ℝ), Small l x u f v ∧ v ≠ 0 ∧
    ∀ᶠ z in l, g z = mono x u a b z * f z

theorem Lead.congr (hg : Lead l x u g a b) (he : g =ᶠ[l] g') : Lead l x u g' a b := by
  obtain ⟨f,v,hs,hv,eq⟩ := hg
  exact ⟨f,v,hs,hv,he.symm.trans eq⟩

theorem Lead.scale (hg : Lead l x u g a b)
    (hx : ∀ᶠ z in l, 0 < x z) (hu : ∀ᶠ z in l, 0 < u z) (c d : ℚ) :
    Lead l x u (fun z => mono x u c d z * g z) (c+a) (d+b) := by
  obtain ⟨f,v,hs,hv,eq⟩ := hg
  refine ⟨f,v,hs,hv,?_⟩
  filter_upwards [hx,hu,eq] with z hz he hf
  rw [mono_add hz he,hf,mul_assoc]

theorem Lead.quot (hg : Lead l x u g a b) (hh : Lead l x u h c d)
    (hx : ∀ᶠ z in l, 0 < x z) (hu : ∀ᶠ z in l, 0 < u z) :
    Lead l x u (fun z => g z / h z) (a-c) (b-d) := by
  obtain ⟨f,v,hs,hv,eq⟩ := hg
  obtain ⟨f',v',hs',hv',eq'⟩ := hh
  refine ⟨_,_,hs.div hs' hv',div_ne_zero hv hv',?_⟩
  filter_upwards [hx,hu,eq,eq'] with z hz he hf hf'
  rw [mono_sub hz he,hf,hf',div_mul_div_comm]

theorem Lead.plus (hg : Lead l x u g a b) (hh : Lead l x u h c d)
    (hx : ∀ᶠ z in l, 0 < x z) (hu : ∀ᶠ z in l, 0 < u z)
    (ht : Tendsto (mono x u (c-a) (d-b)) l (𝓝 0)) :
    Lead l x u (fun z => g z + h z) a b := by
  obtain ⟨f,v,hs,hv,eq⟩ := hg
  obtain ⟨f',v',hs',_,eq'⟩ := hh
  refine ⟨_,_,hs.add ((Small.arg ht).mul hs'),by simpa using hv,?_⟩
  filter_upwards [hx,hu,eq,eq'] with z hz he hf hf'
  have hm := mono_add hz he a b (c-a) (d-b)
  rw [show a+(c-a)=c by ring,show b+(d-b)=d by ring] at hm
  rw [hf,hf',hm]
  ring

end Speissegger.Puiseux
