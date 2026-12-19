module

public import SharpLN.CleanIntersection
public import SharpLN.CoordinateRanks

@[expose] public section

/-!
# Prefixes of triangular systems

A model gives one ambient one-form per scalar residual. Its error
near a zero of the prefix through that row is bounded by the
prefix residual alone. Unused rows can be zero. This local
estimate allows singular rank on the ambient test.
-/

namespace SharpLN.Triangular

open LN Presentation Set Module Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {m : ℕ}

def truncate {α : Type*} [Zero α] (j : ℕ) (u : Fin m → α) (i : Fin m) : α :=
  if i.val < j then u i else 0

theorem truncate_zero {α : Type*} [Zero α] (j : ℕ) (u : Fin m → α) :
    truncate j u = 0 ↔ ∀ i : Fin m, i.val < j → u i = 0 := by
  simp [truncate, funext_iff]

theorem truncate_norm {i j : ℕ} (h : i ≤ j) (u : RealSpace m) :
    ‖truncate i u‖ ≤ ‖truncate j u‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => ?_
  by_cases hk : k.val < i
  · simpa [truncate, hk, hk.trans_le h] using norm_le_pi_norm (truncate j u) k
  · simp [truncate, hk]

/-- The residuals exist on the entire ambient restriction. No
restriction may be dropped when removing the last equation. -/
structure Model (W : Set (RealSpace m)) where
  f : RealSpace m → RealSpace m
  row : Fin m → RealSpace m → RealSpace m →L[ℝ] ℝ
  smooth : ∀ x ∈ W, ContDiffAt ℝ 1 f x
  continuous : ∀ i x, x ∈ W → ContinuousAt (row i) x
  error : ∀ i x, x ∈ W → truncate (i.val+1) (f x) = 0 →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝 x,
      ‖fderiv ℝ (fun z => f z i) y - row i y‖ ≤ M * ‖truncate (i.val+1) (f y)‖

namespace Model

variable {W : Set (RealSpace m)} (P : Model W)

def residual (j : ℕ) (x : RealSpace m) := truncate j (P.f x)

def locus (j : ℕ) := {x | P.residual j x = 0}

def field (j : ℕ) (x : RealSpace m) : RealSpace m →L[ℝ] RealSpace m :=
  ContinuousLinearMap.pi (truncate j (fun i => P.row i x))

def plane (L : RealSpace m → CoordinateRanks.Plane m) (j : ℕ) (x : RealSpace m) :=
  L x ⊓ (P.field j x).ker

theorem mem_locus (j : ℕ) (x : RealSpace m) :
    x ∈ P.locus j ↔ ∀ i : Fin m, i.val < j → P.f x i = 0 := truncate_zero _ _

theorem locus_zero : P.locus 0 = univ := by ext; simp [mem_locus]

theorem locus_all : P.locus m = {x | P.f x = 0} := by ext; simp [mem_locus,funext_iff]

theorem locus_anti : Antitone P.locus := by
  intro i j hij x hx
  exact (P.mem_locus i x).mpr fun k hk => (P.mem_locus j x).mp hx k (hk.trans_le hij)

theorem locus_succ (i : Fin m) :
    P.locus (i.val+1) = P.locus i.val ∩ {x | P.f x i = 0} := by
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_locus]
  refine ⟨fun h => ⟨fun k hk => h k (by omega), h i (by omega)⟩, ?_⟩
  rintro ⟨h,he⟩ k hk
  by_cases hh : k.val < i.val
  · exact h k hh
  · have : k = i := Fin.ext (by omega)
    rwa [this]

theorem mem_plane (L : RealSpace m → CoordinateRanks.Plane m) (j : ℕ) (x v : RealSpace m) :
    v ∈ P.plane L j x ↔ v ∈ L x ∧ ∀ i : Fin m, i.val < j → P.row i x v = 0 := by
  change v ∈ L x ∧ P.field j x v = 0 ↔ _
  have he : P.field j x v = truncate j (fun i => P.row i x v) := by
    funext i
    change truncate j (fun k => P.row k x) i v = _
    by_cases hi : i.val < j <;> simp [truncate, hi]
  rw [he, truncate_zero]

theorem plane_zero (L : RealSpace m → CoordinateRanks.Plane m) (x : RealSpace m) :
    P.plane L 0 x = L x := by ext; simp [mem_plane]

theorem plane_succ (L : RealSpace m → CoordinateRanks.Plane m) (i : Fin m) (x : RealSpace m) :
    P.plane L (i.val+1) x = P.plane L i.val x ⊓ (P.row i x).ker := by
  ext v
  change v ∈ P.plane L (i.val+1) x ↔ v ∈ P.plane L i.val x ∧ P.row i x v = 0
  rw [mem_plane,mem_plane]
  refine ⟨fun h => ⟨⟨h.1,fun k hk => h.2 k (by omega)⟩,h.2 i (by omega)⟩, ?_⟩
  rintro ⟨⟨h,h'⟩,he⟩
  refine ⟨h,fun k hk => ?_⟩
  by_cases hh : k.val < i.val
  · exact h' k hh
  · have : k = i := Fin.ext (by omega)
    rwa [this]

theorem residual_smooth (j : ℕ) {x : RealSpace m} (hx : x ∈ W) :
    ContDiffAt ℝ 1 (P.residual j) x := by
  refine contDiffAt_pi.mpr fun i => ?_
  by_cases hi : i.val < j
  · simpa only [residual, truncate, ite_eq_left hi] using contDiffAt_pi.mp (P.smooth x hx) i
  · simp only [residual, truncate, ite_eq_right hi]
    exact contDiffAt_const

theorem compact (j : ℕ) {A : Set (RealSpace m)} (hA : IsCompact A) (hW : A ⊆ W) :
    IsCompact (A ∩ P.locus j) := by
  have hc : ContinuousOn (P.residual j) A :=
    fun x hx => (P.residual_smooth j (hW hx)).continuousAt.continuousWithinAt
  exact hA.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hA.isClosed isClosed_singleton)
    inter_subset_left

theorem field_continuous (j : ℕ) {x : RealSpace m} (hx : x ∈ W) :
    ContinuousAt (P.field j) x := by
  let A : (Fin m → RealSpace m →L[ℝ] ℝ) →ₗ[ℝ] (RealSpace m →L[ℝ] RealSpace m) := {
    toFun := ContinuousLinearMap.pi
    map_add' _ _ := by ext; rfl
    map_smul' _ _ := by ext; rfl }
  apply A.continuous_of_finiteDimensional.continuousAt.comp
  refine continuousAt_pi.mpr fun i => ?_
  by_cases hi : i.val < j
  · simpa only [truncate, ite_eq_left hi] using P.continuous i x hx
  · simp only [truncate, ite_eq_right hi]
    exact continuousAt_const

theorem row_exact (i : Fin m) {x : RealSpace m} (hx : x ∈ W) (hz : x ∈ P.locus (i.val+1)) :
    fderiv ℝ (fun z => P.f z i) x = P.row i x := by
  obtain ⟨M,_,h⟩ := P.error i x hx hz
  have h' := h.self_of_nhds
  change truncate (i.val+1) (P.f x) = 0 at hz
  rw [hz,norm_zero,mul_zero] at h'
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h')

theorem prefix_error (j : ℕ) {x : RealSpace m} (hx : x ∈ W) (hz : x ∈ P.locus j) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝 x, ‖fderiv ℝ (P.residual j) y - P.field j y‖ ≤ M * ‖P.residual j y‖ := by
  have he (i : Fin m) : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝 x,
      ‖fderiv ℝ (fun z => P.residual j z i) y - truncate j (fun k => P.row k y) i‖ ≤
        M * ‖P.residual j y‖ := by
    by_cases hi : i.val < j
    · have ht : i.val+1 ≤ j := hi
      obtain ⟨M,hM,he⟩ := P.error i x hx (P.locus_anti ht hz)
      refine ⟨M,hM,?_⟩
      filter_upwards [he] with y hy
      simpa only [residual,truncate,ite_eq_left hi] using
        hy.trans (mul_le_mul_of_nonneg_left (truncate_norm ht _) hM)
    · exact ⟨0,le_rfl,Eventually.of_forall fun _ => by simp [residual,truncate,hi]⟩
  choose M hp hm using he
  let N := ∑ i, M i
  have hN : 0 ≤ N := Finset.sum_nonneg fun i _ => hp i
  have hM (i : Fin m) : M i ≤ N := Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
  refine ⟨N,hN,?_⟩
  filter_upwards [eventually_all.mpr hm,(P.residual_smooth j hx).eventually (by simp)] with y hy hf
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_)
  have h := ((fderiv ℝ (fun z => P.residual j z i) y - truncate j (fun k => P.row k y) i).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((hy i).trans
      (mul_le_mul_of_nonneg_right (hM i) (norm_nonneg _))) (norm_nonneg _))
  rw [fderiv_apply (hf.differentiableAt one_ne_zero) i] at h
  exact h

end Model

/-- The only labels needed on an ambient test patch are coordinate
mobility labels on the successive contact kernels. -/
structure Patch {W : Set (RealSpace m)} (P : Model W) where
  source : Set (RealSpace m)
  subset : source ⊆ W
  plane : RealSpace m → CoordinateRanks.Plane m
  charts : ∀ x ∈ source, ∃ k, Nonempty (LocalSheet source plane k x)
  labels : ∀ j ≤ m, ∀ x ∈ source, ∀ y ∈ source,
    CoordinateRanks.label (P.plane plane j x) = CoordinateRanks.label (P.plane plane j y)

namespace Patch

variable {W : Set (RealSpace m)} {P : Model W} (T : Patch P) {j : ℕ}

def carrier (j : ℕ) := T.source ∩ P.locus j

theorem sheets (hj : j ≤ m) {x : RealSpace m} (hx : x ∈ T.carrier j) :
    ∃ k, Nonempty (LocalSheet (T.carrier j) (P.plane T.plane j) k x) := by
  obtain ⟨k,⟨c⟩⟩ := T.charts x hx.1
  have hW := T.subset hx.1
  obtain ⟨M,hM,he⟩ := P.prefix_error j hW hx.2
  refine ⟨k,c.clean hx.2 (P.residual_smooth _ hW) (P.field_continuous _ hW)
    (Eventually.of_forall fun _ _ => Iff.rfl) hM he ?_⟩
  intro y hy
  have h₁ := CoordinateRanks.dimension (T.labels j hj y hy x hx.1)
  have h₀ := CoordinateRanks.dimension (T.labels 0 (Nat.zero_le _) y hy x hx.1)
  rw [P.plane_zero,P.plane_zero] at h₀
  have ha := rank_inf_kernel (T.plane x) (P.field j x).toLinearMap
  have hb := rank_inf_kernel (T.plane y) (P.field j y).toLinearMap
  unfold Model.plane at h₁
  rw [h₁,h₀] at hb
  omega

end Patch
end
end SharpLN.Triangular
