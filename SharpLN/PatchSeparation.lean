module

public import SharpLN.ClearanceOpen
public import SharpLN.SmoothAngleTests
public import SharpLN.SmoothSubpiece
public import SharpLN.SmoothSections
public import SharpLN.StrictPalettes
public import SharpLN.FlagThreshold

/-!
# Choosing one ray for all earlier choices

The subspace to avoid is the image of the tangent space of a
regular section. The earlier rays need not be transverse here.
The strict test obtained by removing the previous span is open
on imposing the earlier angle bound.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.SmoothSA.Flags

open Set Function FiberDescent Ordinary Module FlagDirections
open scoped InnerProductSpace

noncomputable section

variable {m q k D d n : ℕ} {p : Piece m k} {b η : ℝ}
    (c : Presentation q b η D p) (P : Patch m d)

def coframe (x : Space m) : Space m →L[ℝ] E q :=
  (c.B (point x)).comp (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap

theorem coframe_continuous {K : Set (Space m)} (h : K ⊆ point ⁻¹' c.K) : ContinuousOn (coframe c) K := by
  let A := (EuclideanSpace.equiv (Fin m) ℝ).symm
  exact (c.continuous_B.comp A.continuous.continuousOn h).clm_comp continuousOn_const

def gap (k n : ℕ) := radius k (width k n) / 2

theorem gap_pos (k n : ℕ) : 0 < gap k n := half_pos (radius_pos _ _)

def previous (u : Fin n → E k) := Submodule.span ℝ (range u)

def project (u : Fin n → E k) := (previous u)ᗮ.starProjection

def strong (u : Fin n → E k) (v : E k) : Set (Space m) :=
  {x | x ∈ P.source ∧ ∀ t ∈ P.plane x,
    (3/2) * gap k n ≤ ‖project u v - project u (c.L (coframe c x t))‖}

def safe (K : Set (Space m)) (u : Fin n → E k) (v : E k) : Set (Space m) :=
  Separation.safe (fderiv ℝ (equations P.polys)) (coframe c) ((project u).comp c.L)
    (project u v) (FlagRecursion.angle k n b) (gap k n) K

theorem safe_open {K : Set (Space m)} (hK : IsCompact K) (hi : K ⊆ P.source)
    (hs : P.sourceE ⊆ p.source) (hb : 0 < b) (u : Fin n → E k) (v : E k) :
    IsOpen (safe c P K u v) :=
  Separation.safe_open _ _ _ _ _ _ hK
    ((smooth_equations _).continuous_fderiv (by simp)).continuousOn
    (coframe_continuous c (fun _ hx => c.included (hs (hi hx))))
    (FlagRecursion.angle_pos _ _ hb) (fun x hx => P.inherits_injection c hs x (hi hx))

theorem strong_safe (K : Set (Space m)) (u : Fin n → E k) (v : E k) :
    strong c P u v ⊆ safe c P K u v := by
  intro x hx _ t ht _
  exact lt_of_lt_of_le (by linarith [gap_pos k n]) (hx.2 t ht)

def Avoids (C : ℕ → Finset (E k)) : Prop :=
  ∀ n (W : Submodule ℝ (E k)), finrank ℝ W + n < k →
    ∃ v ∈ C n, ∀ u : Fin n → E k, (∀ i, u i ∈ C i.val) →
      ∀ w ∈ W ⊔ previous u, (3/2) * gap k n ≤ ‖v - w‖

theorem select {C : ℕ → Finset (E k)} (hC : Avoids C) {x : Space m} (hx : x ∈ P.source)
    (hr : m+n < P.r+k) :
    ∃ v ∈ C n, ∀ u : Fin n → E k, (∀ i, u i ∈ C i.val) → x ∈ strong c P u v := by
  let F := (c.L.comp (coframe c x)).toLinearMap
  let W := (P.plane x).map F
  have hw : finrank ℝ W + n < k := by
    have he := P.dim hx
    have hh : finrank ℝ W ≤ finrank ℝ (P.plane x) := Submodule.finrank_map_le F _
    omega
  obtain ⟨v,hv,H⟩ := hC n W hw
  refine ⟨v,hv,fun u hu => ⟨hx,fun t ht => ?_⟩⟩
  let V := previous u
  let y := c.L (coframe c x t)
  have h : y + V.starProjection (v-y) ∈ W ⊔ V := Submodule.add_mem_sup
    (show y ∈ W from ⟨t,ht,rfl⟩) (V.starProjection_apply_mem _)
  have he : project u v - project u y = v - (y + V.starProjection (v-y)) := by
    rw [← map_sub,project,Submodule.starProjection_orthogonal_val,sub_sub]
  rw [he]
  exact H u hu _ h

end
end SharpLN.SmoothSA.Flags
