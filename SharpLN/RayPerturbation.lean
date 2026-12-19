module

public import SharpLN.RayExit
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

/-!
# Affine perturbation of the test tuple

Adding arbitrary small affine polynomials costs no extra degree
in the presence of a regular zero. The inverse function theorem
with parameters preserves a finite sample in any open neighborhood.
-/

namespace SharpLN.Annular.Ray

open Set Function Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

abbrev Mat (ι : Type*) := ι → V ι
abbrev Param (ι : Type*) := V ι × Mat ι

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A : Product ι} {l : ℝ} {m B d : ℕ} {F : V ι → V ι}

/-- Store the columns of the perturbation matrix. -/
def lin (M : Mat ι) : V ι →L[ℂ] V ι :=
  ∑ j, (ContinuousLinearMap.proj j).smulRight (M j)

omit [DecidableEq ι] in
theorem lin_apply (M : Mat ι) (x : V ι) : lin M x = ∑ j, x j • M j := by
  simp [lin]

omit [DecidableEq ι] in
@[simp] theorem lin_zero : lin (0 : Mat ι) = 0 := by
  ext x j
  simp [lin_apply]

def shift (F : V ι → V ι) (p : Param ι) (x : V ι) : V ι := F x + lin p.2 x - p.1

omit [DecidableEq ι] in
@[simp] theorem shift_zero (x : V ι) : shift F 0 x = F x := by simp [shift]

omit [DecidableEq ι] in
theorem shift_deriv (p : Param ι) {x : V ι} (h : DifferentiableAt ℂ F x) :
    HasFDerivAt (shift F p) (fderiv ℂ F x + lin p.2) x :=
  (h.hasFDerivAt.fun_add (lin p.2).hasFDerivAt).sub_const _

open MvPolynomial in
def perturb (T : Tests ι m d) (hd : 1 ≤ d) (p : Param ι) : Tests ι m d where
  test j := T.test j + (∑ k, X (.inl k) * C (p.2 k j)) + C (-p.1 j)
  degree_le j := by
    refine (totalDegree_add _ _).trans (max_le ?_ (by rw [totalDegree_C]; omega))
    refine (totalDegree_add _ _).trans (max_le (T.degree_le _) ?_)
    exact totalDegree_finsetSum_le fun k _ => (totalDegree_mul _ _).trans (by simpa using hd)

theorem system_perturb (G : Chain A l m B) (T : Tests ι m d) (hd : 1 ≤ d) (p : Param ι) :
    G.system (perturb T hd p) = shift (G.system T) p := by
  funext x j
  simp [Chain.system, onGraph, perturb, shift, lin_apply, Finset.sum_apply, sub_eq_add_neg]

theorem degree_pos (G : Chain A l m B) (T : Tests ι m d) (i : ι) {x : V ι}
    (hi : Injective (fderiv ℂ (G.system T) x)) : 1 ≤ d := by
  by_contra hn
  have hd : d = 0 := by omega
  have he : G.system T = fun _ j => (T.test j).coeff 0 := by
    funext y j
    have h := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      (Nat.eq_zero_of_le_zero ((T.degree_le j).trans_eq hd))
    unfold Chain.system onGraph
    nth_rw 1 [h]
    simp
  rw [he, fderiv_const_apply] at hi
  have hv : (0 : V ι) = 1 := hi (by simp)
  exact zero_ne_one (congrFun hv i)

private def lift (F : V ι → V ι) (p : Param ι) : Param ι :=
  (F p.1 + lin p.2 p.1, p.2)

omit [DecidableEq ι] in
private theorem lift_diff {p : Param ι} (h : ContDiffAt ℂ 1 F p.1) :
    ContDiffAt ℂ 1 (lift F) p := by
  unfold lift
  simp only [lin_apply]
  fun_prop

omit [DecidableEq ι] in
private theorem lift_inj {x : V ι} (h : ContDiffAt ℂ 1 F x)
    (hi : Injective (fderiv ℂ F x)) : Injective (fderiv ℂ (lift F) (x, 0)) := by
  have hf := ((lift_diff (p := (x, 0)) h).differentiableAt one_ne_zero).hasFDerivAt
  change Injective (fderiv ℂ (lift F) (x, 0)).toLinearMap
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨v, M⟩ hv
  change fderiv ℂ (lift F) (x, 0) (v, M) = 0 at hv
  have hM : M = 0 := by
    have he := DFunLike.congr_fun (hf.snd.unique (hasFDerivAt_snd (𝕜 := ℂ))) (v, M)
    change (fderiv ℂ (lift F) (x, 0) (v, M)).2 = M at he
    rw [← he, hv]
    rfl
  subst M
  have hr := hf.fst.comp (f := fun y => (id y, (0 : Mat ι))) x ((hasFDerivAt_id (𝕜 := ℂ) x).prodMk (hasFDerivAt_const (0 : Mat ι) x))
  simp only [Function.comp_def, lift, lin_zero, zero_apply, add_zero, id_eq] at hr
  have he := DFunLike.congr_fun hr.fderiv v
  change fderiv ℂ F x v = (fderiv ℂ (lift F) (x, 0) (v, 0)).1 at he
  have : v = 0 := hi (by rw [he, hv, map_zero]; rfl)
  exact Prod.ext this rfl

omit [DecidableEq ι] in
private theorem move {x : V ι} (hf : ContDiffAt ℂ 1 F x) (hz : F x = 0)
    (hi : Injective (fderiv ℂ F x)) :
    ∃ u : Param ι → V ι, u 0 = x ∧ ContinuousAt u 0 ∧ ∀ᶠ p in 𝓝 0, shift F p (u p) = 0 := by
  have hj := lift_inj hf hi
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℂ (lift F) (x, 0))
    (LinearMap.ker_eq_bot.mpr hj) (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hj))
  have h : HasStrictFDerivAt (lift F) (e : Param ι →L[ℂ] Param ι) (x, 0) :=
    (lift_diff hf).hasStrictFDerivAt one_ne_zero
  have hx : lift F (x, 0) = 0 := by simp [lift, hz]
  let g := h.localInverse (lift F) e (x, 0)
  have ha : g 0 = (x, 0) := hx ▸ h.localInverse_apply_image
  have hc : ContinuousAt g 0 := hx ▸ h.localInverse_continuousAt
  have hg : ∀ᶠ p in 𝓝 0, lift F (g p) = p := hx ▸ h.eventually_right_inverse
  refine ⟨fun p => (g p).1, congrArg Prod.fst ha, hc.fst, ?_⟩
  filter_upwards [hg] with p hp
  have h₂ := congrArg Prod.snd hp
  change (g p).2 = p.2 at h₂
  rw [shift, sub_eq_zero, ← h₂]
  have h₁ := congrArg Prod.fst hp
  exact h₁

omit [DecidableEq ι] in
/-- All sufficiently small affine perturbations retain a simultaneous
sample of distinct zeros inside the prescribed region. -/
theorem persists {α : Type*} [Finite α] {K : Set (V ι)} (z : α → V ι) (hi : Injective z)
    (hm : ∀ j, K ∈ 𝓝 (z j)) (hf : ∀ j, ContDiffAt ℂ 1 F (z j))
    (hz : ∀ j, F (z j) = 0) (hj : ∀ j, Injective (fderiv ℂ F (z j))) :
    ∀ᶠ p in 𝓝 0, ∃ u : α → V ι, Injective u ∧ ∀ j, u j ∈ K ∧ shift F p (u j) = 0 := by
  choose u hu hc he using fun j => move (hf j) (hz j) (hj j)
  have hk (j : α) : ∀ᶠ p in 𝓝 0, u j p ∈ K := (hc j).preimage_mem_nhds (by rw [hu]; exact hm j)
  have hn (j k : α) : ∀ᶠ p in 𝓝 0, u j p = u k p → j = k := by
    by_cases h : j = k
    · exact Eventually.of_forall fun _ _ => h
    have hne : u j 0 ≠ u k 0 := by rw [hu, hu]; exact hi.ne h
    exact ((hc j).ne_iff_eventually_ne (hc k)).1 hne |>.mono fun _ h' he' => (h' he').elim
  filter_upwards [eventually_all.mpr fun j => eventually_all.mpr (hn j),
    eventually_all.mpr fun j => (hk j).and (he j)] with p hinj hmem
  exact ⟨fun j => u j p, hinj, hmem⟩

end

end SharpLN.Annular.Ray
