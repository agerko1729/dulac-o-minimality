module

public import SharpLN.Specialization

/-!
# Coincidences persist

Testing pairwise products avoids any choice of a common
square-free factor over the base. A root shared at the base
point must have the same local continuation for both factors.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Delineation

open Polynomial Set Filter
open scoped Topology

noncomputable section

variable {σ X : Type*} [TopologicalSpace X] {v : X → σ → ℝ}
  {p q : Family σ} {x : X} {z : ℂ}

omit [TopologicalSpace X] in
theorem mem_iff : z ∈ rootsAt p v x ↔ specialize p (v x) ≠ 0 ∧ (specialize p (v x)).eval z = 0 := by
  by_cases h : specialize p (v x) = 0
  · simp [rootsAt, h]
  · simp [rootsAt, h, mem_roots h, IsRoot]

theorem Stable.root (h : Stable p v) (hv : Continuous v) (hz : z ∈ rootsAt p v x) :
    ∀ᶠ y in 𝓝 x, closest (rootsAt p v y) z ∈ rootsAt p v y :=
  ((h.continues hv x).bijection (Eventually.of_forall fun y => h.count y x)).mono
    (fun _ hy => hy.1 hz)

omit [TopologicalSpace X] in
theorem union_roots (hp : specialize p (v x) ≠ 0) (hq : specialize q (v x) ≠ 0) :
    rootsAt (p*q) v x = rootsAt p v x ∪ rootsAt q v x := by
  have he : specialize (p*q) (v x) = specialize p (v x) * specialize q (v x) :=
    Polynomial.map_mul (point (v x))
  ext w
  simp [mem_iff, he, hp, hq, mul_eq_zero]

theorem Stable.same_branch (hp : Stable p v) (hq : Stable q v) (hpq : Stable (p*q) v)
    (hv : Continuous v) (hz : z ∈ rootsAt p v x) (hw : z ∈ rootsAt q v x) :
    ∀ᶠ y in 𝓝 x, closest (rootsAt p v y) z = closest (rootsAt q v y) z := by
  let R := rootsAt (p*q) v
  have hc : ∀ᶠ y in 𝓝 x, (R y).card = (R x).card :=
    Eventually.of_forall fun y => hpq.count y x
  have hu (y : X) : R y = rootsAt p v y ∪ rootsAt q v y :=
    union_roots ((hp.null x y).not.mp (mem_iff.mp hz).1) ((hq.null x y).not.mp (mem_iff.mp hw).1)
  have h : Continues R x := hpq.continues hv x
  have hp' := h.unique hc ((hp.continues hv x).follows hz)
    ((hp.root hv hz).mono (fun y hy => by rw [hu]; exact Finset.mem_union_left _ hy))
  have hq' := h.unique hc ((hq.continues hv x).follows hw)
    ((hq.root hv hw).mono (fun y hy => by rw [hu]; exact Finset.mem_union_right _ hy))
  filter_upwards [hp', hq'] with y h₁ h₂
  exact h₁.trans h₂.symm

def SignsEq (a b : ℝ) : Prop := (0 < a ↔ 0 < b) ∧ (a = 0 ↔ b = 0)

theorem SignsEq.refl (a : ℝ) : SignsEq a a := ⟨Iff.rfl, Iff.rfl⟩
theorem SignsEq.symm {a b : ℝ} (h : SignsEq a b) : SignsEq b a := ⟨h.1.symm, h.2.symm⟩
theorem SignsEq.trans {a b c : ℝ} (h : SignsEq a b) (k : SignsEq b c) : SignsEq a c :=
  ⟨h.1.trans k.1, h.2.trans k.2⟩

theorem SignsEq.near {a : ℝ} (h : a ≠ 0) : ∀ᶠ b in 𝓝 a, SignsEq a b := by
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [eventually_lt_nhds h] with b hb
    exact ⟨iff_of_false h.not_gt hb.not_gt, iff_of_false h.ne hb.ne⟩
  · filter_upwards [eventually_gt_nhds h] with b hb
    exact ⟨iff_of_true h hb, iff_of_false h.ne' hb.ne'⟩

def branch (p : Family σ) (v : X → σ → ℝ) (t : ℝ) (x : X) :=
  (closest (rootsAt p v x) (t : ℂ)).re

theorem Stable.branch_limit (hp : Stable p v) (hv : Continuous v) {t : ℝ}
    (hz : (t : ℂ) ∈ rootsAt p v x) : Tendsto (branch p v t) (𝓝 x) (𝓝 t) :=
  (Complex.continuous_re.tendsto _).comp ((hp.continues hv x).follows hz)

theorem Stable.branch_complex (hp : Stable p v) (hv : Continuous v) {t : ℝ}
    (hz : (t : ℂ) ∈ rootsAt p v x) :
    ∀ᶠ y in 𝓝 x, (branch p v t y : ℂ) = closest (rootsAt p v y) t := by
  filter_upwards [hp.real hv hz] with y hy
  exact Complex.ext rfl hy.symm

theorem Stable.branch_sign (hp : Stable p v) (hq : Stable q v) (hpq : Stable (p*q) v)
    (hv : Continuous v) {t : ℝ} (hz : (t : ℂ) ∈ rootsAt p v x) :
    ∀ᶠ y in 𝓝 x, SignsEq ((fiber q (v x)).eval t) ((fiber q (v y)).eval (branch p v t y)) := by
  by_cases h : (fiber q (v x)).eval t = 0
  · have hw : ∀ᶠ y in 𝓝 x, (fiber q (v y)).eval (branch p v t y) = 0 := by
      by_cases hn : specialize q (v x) = 0
      · refine Eventually.of_forall fun y => ?_
        apply Complex.ofReal_eq_zero.mp
        rw [← specialize_real, (hq.null x y).mp hn, eval_zero]
      · have h' : (t : ℂ) ∈ rootsAt q v x := mem_iff.mpr ⟨hn, by simp [specialize_real, h]⟩
        filter_upwards [hp.branch_complex hv hz, hp.same_branch hq hpq hv hz h', hq.root hv h']
          with y he hs hy
        apply Complex.ofReal_eq_zero.mp
        rw [← specialize_real, he, hs]
        exact (mem_iff.mp hy).2
    filter_upwards [hw] with y hy
    rw [h, hy]
    exact SignsEq.refl _
  · have he : Continuous (fun a : X × ℝ => (fiber q (v a.1)).eval a.2) :=
      real_cont q (hv.comp continuous_fst) continuous_snd
    exact ((he.tendsto _).comp (tendsto_id.prodMk_nhds (hp.branch_limit hv hz))).eventually
      (SignsEq.near h)

end
end SharpLN.Delineation
