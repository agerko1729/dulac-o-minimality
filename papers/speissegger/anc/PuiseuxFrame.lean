module
public import PuiseuxTests
public import PuiseuxNormalized
public import Speissegger.Prepare.Derivative

@[expose] public section
noncomputable section
open Set Filter Topology Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
namespace Speissegger.Puiseux.Test
open Hilbert16.Projection
set_option autoImplicit false

variable {I : Type} {U : Generic I} (C : Clock U)
variable {b : ℝ → ℝ} {v : ℝ}

theorem bounded (hc : Tendsto C.τ U.base (𝓝[>] 0)) (hb : Conv b v) :
    Prepare.Bounded U (b ∘ C.τ) v := by
  obtain ⟨r,hr,B,ha,rfl,he⟩ := hb
  have hp := Prepare.Bounded.expr (power C r) (((H_lim hr).comp hc).mono_left U.line_le)
  exact (hp.comp ha).congr ((hc.eventually he).mono fun _ h => h.symm)

theorem factored (hc : Tendsto C.τ U.base (𝓝[>] 0)) (hb : Germ b) :
    Prepare.Factor U (b ∘ C.τ) := by
  rcases hb.leading with hz|⟨r,v,B,hn,hb,he⟩
  · exact (Prepare.Factor.const U 0).congr ((hc.eventually hz).mono fun _ h => h.symm)
  exact ⟨_,_,_,power C r,bounded C hc hb,hn,hc.eventually he⟩

def frame (hc : Tendsto C.τ U.base (𝓝[>] 0)) (hb : Germ b) (r : ℚ) :
    Speissegger.Terminal.State U :=
  ⟨b ∘ C.τ,H r ∘ C.τ,factored C hc hb,Prepare.Factor.expr (power C r),
      C.positive.mono fun _ hx => H_ne hx r⟩

theorem offset_dx (f : ℝ → ℝ) (z : Line I) :
    C.offset z * dx (f ∘ C.τ) z = euler f (C.τ z) := by
  simp only [Clock.offset,dx,Clock.τ,Function.comp_apply,Base.side,euler]
  cases C.direction
  · simp only [Bool.false_eq_true,↓reduceIte,deriv_comp_const_sub]
    ring
  · simp only [↓reduceIte,deriv_comp_sub_const]

def ordinate (z : Point I) := z.2.2

theorem free (hc : Tendsto C.τ U.base (𝓝[>] 0)) (hb : Germ b) :
    ∀ᶠ z in U.tested, ordinate z ≠ b (side C z) := by
  filter_upwards [(frame C hc hb 0).nonzero] with z hz
  exact sub_ne_zero.mp (div_ne_zero_iff.mp hz).1

variable {S : Scalar.System} {U : Generic S.Index} (C : Clock U)

def field (S : Scalar.System) (z : Point S.Index) := S.V z.1 z.2

def q (z : Point S.Index) := C.offset (project z) * (field S z).2 / (field S z).1

theorem motions (hc : Tendsto C.τ U.base (𝓝[>] 0)) (hb : Germ b) (r : ℚ)
    (hr : Speissegger.Terminal.Regular S U) :
    let D := frame C hc hb r
    ∀ᶠ z in U.tested, let W := field S z
      speed D.z z W = drift (side C) ordinate (q C) b r z * speed C.log z W ∧
      speed D.v z W = tilted (side C) ordinate (q C) b r z * speed C.log z W := by
  let D := frame C hc hb r
  filter_upwards [D.differential,D.log_deriv,C.log_deriv,U.from_base.eventually C.valid,
    U.from_base.eventually C.positive,hr.nz,free C hc hb] with z hz hv ht hpos hu hP hfree
  let w := field S z
  let a := project z
  change 0 < side C z at hu
  change w.1 ≠ 0 at hP
  change C.offset a ≠ 0 at hpos
  have non := H_ne hu r
  have eb : dx D.b a = euler b (side C z) / C.offset a :=
    (eq_div_iff hpos).mpr ((mul_comm _ _).trans (offset_dx C b a))
  have er : dx D.R a = (r:ℝ) * H r (side C z) / C.offset a := by
    apply (eq_div_iff hpos).mpr
    rw [mul_comm]
    change C.offset a * dx (H r ∘ C.τ) a = _
    rw [offset_dx]
    change side C z * deriv (H r) (side C z) = _
    rw [(H_deriv hu r).deriv]
    field_simp
  have dz : D.z z = affine (side C) ordinate b r z := rfl
  have hn : ordinate z - b (side C z) ≠ 0 := sub_ne_zero.mpr hfree
  have e₁ : speed D.z z w = drift (side C) ordinate (q C) b r z * speed C.log z w := by
    rw [hz.2,ht.2,eb,er,dz]
    change (w.2 - w.1 * (euler b (side C z) / C.offset a +
      (r:ℝ) * H r (side C z) / C.offset a * affine (side C) ordinate b r z)) / H r (side C z) =
      ((C.offset a * w.2/w.1 - euler b (side C z))/H r (side C z) -
      (r:ℝ)*affine (side C) ordinate b r z) * (w.1 / C.offset a)
    field_simp
    ring
  refine ⟨e₁,?_⟩
  change speed D.v z w = tilted (side C) ordinate (q C) b r z * speed C.log z w
  rw [hv.2,e₁,dz,drift,tilted,affine]
  field_simp

end Speissegger.Puiseux.Test
