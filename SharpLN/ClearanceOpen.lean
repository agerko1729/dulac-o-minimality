module

public import SharpLN.FlagDirections

/-!
# Openness of a conditional separation test

On the kernel of A the matrix B is injective. Only vectors for
which the earlier angle bound survives are tested. Homogenizing
the failed test on a compact unit sphere rules out escape to
infinity even when the dimension of the projected image jumps.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Separation

open Set Metric

noncomputable section

variable {X T Z V W : Type*} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : X → T →L[ℝ] Z) (B : X → T →L[ℝ] V) (F : V →L[ℝ] W)
    (w : W) (b c : ℝ)

def failed (x : X) (p : ℝ × T) : Prop :=
  0 ≤ p.1 ∧ A x p.2 = 0 ∧ b * ‖B x p.2‖ ≤ ‖F (B x p.2)‖ ∧
    ‖p.1 • w - F (B x p.2)‖ ≤ p.1 * c

omit [TopologicalSpace X] [T2Space X] [FiniteDimensional ℝ T] in
theorem failed_scale {x : X} {p : ℝ × T} (hp : failed A B F w b c x p)
    {t : ℝ} (ht : 0 ≤ t) : failed A B F w b c x (t • p) := by
  change 0 ≤ t * p.1 ∧ A x (t • p.2) = 0 ∧
    b * ‖B x (t • p.2)‖ ≤ ‖F (B x (t • p.2))‖ ∧
    ‖(t * p.1) • w - F (B x (t • p.2))‖ ≤ (t * p.1) * c
  simp only [map_smul,hp.2.1,smul_zero,mul_smul,← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg ht,mul_assoc,mul_left_comm b t]
  exact ⟨mul_nonneg ht hp.1,True.intro,mul_le_mul_of_nonneg_left hp.2.2.1 ht,
    mul_le_mul_of_nonneg_left hp.2.2.2 ht⟩

def safe (K : Set X) : Set X := {x | x ∈ K → ∀ v, A x v = 0 →
    b * ‖B x v‖ ≤ ‖F (B x v)‖ → c < ‖w - F (B x v)‖}

theorem safe_open {K : Set X} (hK : IsCompact K)
    (ha : ContinuousOn A K) (hb : ContinuousOn B K) (hb' : 0 < b)
    (hi : ∀ x ∈ K, ∀ v, A x v = 0 → B x v = 0 → v = 0) :
    IsOpen (safe A B F w b c K) := by
  let S := sphere (0 : ℝ × T) 1
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let f : K × S → X := fun p => p.1.val
  let g : K × S → ℝ × T := fun p => p.2.val
  let C := {p | failed A B F w b c (f p) (g p)}
  have hf : Continuous f := continuous_subtype_val.comp continuous_fst
  have hg : Continuous g := continuous_subtype_val.comp continuous_snd
  have hAg : Continuous (fun p => A (f p) (g p).2) :=
    (ha.domRestrict.comp continuous_fst).clm_apply hg.snd
  have hBg : Continuous (fun p => B (f p) (g p).2) :=
    (hb.domRestrict.comp continuous_fst).clm_apply hg.snd
  have hFg := F.continuous.comp hBg
  have hC : IsClosed C :=
    (isClosed_le continuous_const hg.fst).inter ((isClosed_eq hAg continuous_const).inter
      ((isClosed_le (continuous_const.mul hBg.norm) hFg.norm).inter
        (isClosed_le ((hg.fst.smul continuous_const).sub hFg).norm (hg.fst.mul continuous_const))))
  have he : safe A B F w b c K = (f '' C)ᶜ := by
    ext x
    constructor
    · rintro hx ⟨⟨⟨y,hy⟩,⟨p,hp⟩⟩,h,rfl⟩
      change failed A B F w b c y p at h
      have ht : p.1 ≠ 0 := by
        intro hz
        have hz' : ‖F (B y p.2)‖ ≤ 0 := by
          simpa only [hz,zero_smul,zero_sub,norm_neg,zero_mul] using h.2.2.2
        have hz'' : B y p.2 = 0 := norm_eq_zero.mp (by
          nlinarith [h.2.2.1,norm_nonneg (B y p.2)])
        have h₀ : p = 0 := Prod.ext hz (hi y hy _ h.2.1 hz'')
        simp [S,h₀] at hp
      have h' := failed_scale A B F w b c h (inv_nonneg.mpr h.1)
      have he : p.1⁻¹ • p = (1,p.1⁻¹ • p.2) := Prod.ext (inv_mul_cancel₀ ht) rfl
      rw [he] at h'
      exact (hx hy _ h'.2.1 h'.2.2.1).not_ge (by simpa only [one_smul,one_mul] using h'.2.2.2)
    · intro hx hKx v hv hv'
      by_contra! hh
      let p : ℝ × T := (1,v)
      have hp : failed A B F w b c x p := by
        exact ⟨zero_le_one,hv,hv',by simpa only [p,one_smul,one_mul] using hh⟩
      have hp' : p ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
      have hunit : ‖p‖⁻¹ • p ∈ S := by
        simp [S,norm_smul,hp']
      exact hx ⟨(⟨x,hKx⟩,⟨_,hunit⟩),failed_scale A B F w b c hp
        (inv_nonneg.mpr (norm_nonneg p)),rfl⟩
  rw [he]
  exact (hC.isCompact.image hf).isClosed.isOpen_compl

end
end SharpLN.Separation
