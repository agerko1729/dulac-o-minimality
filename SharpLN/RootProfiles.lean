module

public import SharpLN.RootCoincidence
public import Mathlib.Topology.Connected.Clopen

/-!
# Real root profiles over connected bases

The locus where a real root realizes a particular profile
is open by continuation and closed by local bijectivity.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Delineation

open Polynomial Set Filter
open scoped Topology

noncomputable section

variable {σ X : Type*} [TopologicalSpace X] {v : X → σ → ℝ}
  {P : Finset (Family σ)} {p : Family σ} {x : X}

def profile (P : Finset (Family σ)) (x : σ → ℝ) (t : ℝ) (y : σ → ℝ) (s : ℝ) : Prop :=
  ∀ q ∈ P, SignsEq ((fiber q x).eval t) ((fiber q y).eval s)

theorem profile.refl (P : Finset (Family σ)) (x : σ → ℝ) (t : ℝ) : profile P x t x t :=
  fun _ _ => SignsEq.refl _

theorem profile.symm {x y : σ → ℝ} {t s : ℝ} (h : profile P x t y s) : profile P y s x t :=
  fun _ hq => (h _ hq).symm

theorem profile.trans {x y z : σ → ℝ} {t s r : ℝ}
    (h : profile P x t y s) (g : profile P y s z r) : profile P x t z r :=
  fun _ hq => (h _ hq).trans (g _ hq)

structure System (P : Finset (Family σ)) (v : X → σ → ℝ) : Prop where
  cont : Continuous v
  single : ∀ p ∈ P, Stable p v
  pair : ∀ p ∈ P, ∀ q ∈ P, Stable (p*q) v

namespace System

variable (H : System P v) (hp : p ∈ P)

include H hp in
theorem branch_profile {t : ℝ} (hz : (t : ℂ) ∈ rootsAt p v x) :
    ∀ᶠ y in 𝓝 x, (branch p v t y : ℂ) ∈ rootsAt p v y ∧
      profile P (v x) t (v y) (branch p v t y) := by
  have h := H.single _ hp
  have he := (eventually_all_finset P).mpr (fun q hq =>
    h.branch_sign (H.single q hq) (H.pair _ hp _ hq) H.cont hz)
  filter_upwards [h.branch_complex H.cont hz, h.root H.cont hz, he] with y hy hr ha
  exact ⟨hy.symm ▸ hr, ha⟩

include H hp in
theorem reverse_profile (x : X) :
    ∀ᶠ y in 𝓝 x, ∀ s : ℝ, (s : ℂ) ∈ rootsAt p v y →
      ∃ t : ℝ, (t : ℂ) ∈ rootsAt p v x ∧ profile P (v x) t (v y) s := by
  have h := H.single _ hp
  have hc := h.continues H.cont x
  have he : ∀ᶠ y in 𝓝 x, ∀ z ∈ rootsAt p v x, ∀ s : ℝ, closest (rootsAt p v y) z = s →
      ∃ t : ℝ, (t : ℂ) ∈ rootsAt p v x ∧ profile P (v x) t (v y) s := by
    refine (eventually_all_finset _).mpr fun z hz => ?_
    by_cases hr : z.im = 0
    · have heq : (z.re : ℂ) = z := Complex.ext rfl hr.symm
      have ht : (z.re : ℂ) ∈ rootsAt p v x := heq.symm ▸ hz
      filter_upwards [H.branch_profile hp ht] with y hy s hs
      refine ⟨z.re, ht, ?_⟩
      simpa only [branch, heq, hs, Complex.ofReal_re] using hy.2
    · have ht := ((Complex.continuous_im.tendsto z).comp (hc.follows hz)).eventually
        (eventually_ne_nhds hr)
      filter_upwards [ht] with y hy s hs
      exact (hy (congrArg Complex.im hs)).elim
  filter_upwards [he, hc.bijection (Eventually.of_forall fun y => h.count y x)] with y he hb s hs
  obtain ⟨z, hz, heq⟩ := hb.2.2 hs
  exact he z hz s heq

include H hp in
theorem root_transport [PreconnectedSpace X] {t : ℝ} (ht : (t : ℂ) ∈ rootsAt p v x) (y : X) :
    ∃ s : ℝ, (s : ℂ) ∈ rootsAt p v y ∧ profile P (v x) t (v y) s := by
  let A := {y | ∃ s : ℝ, (s : ℂ) ∈ rootsAt p v y ∧ profile P (v x) t (v y) s}
  have ho : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    rintro u ⟨s, hs, he⟩
    filter_upwards [H.branch_profile hp hs] with w hw
    exact ⟨_, hw.1, he.trans hw.2⟩
  have hf : IsClosed A := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    filter_upwards [H.reverse_profile hp u] with w hw hw'
    obtain ⟨s, hs, he⟩ := hw'
    obtain ⟨r, hr, hh⟩ := hw s hs
    exact hu ⟨r, hr, he.trans hh.symm⟩
  have hx : x ∈ A := ⟨_, ht, profile.refl _ _ _⟩
  exact (show IsClopen A from ⟨hf, ho⟩).connectedComponent_subset hx
    (by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ y)

end System

end
end SharpLN.Delineation
