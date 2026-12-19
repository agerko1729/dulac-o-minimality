module

public import PeriodCycles.Width

@[expose] public section

/-!
# Uniform shrinking of the standard subdivision

All nonzero terms in a k-fold subdivision of the
standard n-simplex have coordinate width at most
the kth power of n/(n+1).
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open CategoryTheory Set Transport

namespace Chains

variable {p n k : ℕ} {D : ℝ}

theorem mapping_cone {X Y : Type} [TopologicalSpace X] [Segments X] [TopologicalSpace Y] [Segments Y]
    (f : C(X,Y)) (hf : ∀ t x y, f (line t x y) = line t (f x) (f y)) (a : X) (c : Chain X n) :
    mapping f (n+1) (coning a n c) = coning (f a) n (mapping f n c) := by
  have h : (mapping f (n+1)).comp (coning a n) = (coning (f a) n).comp (mapping f n) :=
    ext_atoms (fun σ => by simp only [LinearMap.comp_apply,mapping_atom,coning_atom,cone_comp _ hf])
  exact LinearMap.congr_fun h c

def narrow (p n : ℕ) (D : ℝ) : Set (Simp (Delta p) n) := {σ | Flat σ ∧ Width σ D}

theorem refine_narrow {σ : Simp (Delta p) n} (hf : Flat σ) (hw : Width σ D) (hk : n ≤ k) :
    mapping σ n (mesh n) ∈ supports (narrow p n (ratio k * D)) := by
  induction n with
  | zero =>
    simp only [mesh,fundamental,mapping_atom,ContinuousMap.comp_id]
    refine supported_atom ⟨hf,fun x y _ => ?_⟩
    rw [Subsingleton.elim x y,sub_self]
    exact mul_nonneg (ratio_nonneg _) (width_nonneg hw)
  | succ n ih =>
    let c := mapping σ n (sides n n (mesh n))
    have hc : c ∈ supports (narrow p n (ratio k * D)) := by
      simp only [c,sides_apply,map_sum,map_smul]
      refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_)
      rw [← mapping_comp]
      exact ih (hf.faces i) (fun x y j => hw (front i x) (front i y) j) (by omega)
    have hc' : c ∈ supports (within (range σ) n) :=
      mapping_within σ (B := range σ) (fun x => mem_range_self x) _
    rw [mesh,mapping_cone _ hf.linear]
    change coning _ n c ∈ _
    refine supports_push (S := (c.support : Set (Simp (Delta p) n))) ?_ (fun _ h => h)
    intro τ hτ
    obtain ⟨hflat,hwidth⟩ := hc hτ
    refine ⟨hflat.coned _,width_cone hwidth (fun x i => ?_)⟩
    obtain ⟨z,hz⟩ := hc' hτ x
    rw [← hz]
    exact width_center hf hw hk z i

theorem repeated_narrow (n k : ℕ) :
    repeated (Delta n) n k (fundamental n) ∈ supports (narrow n n (ratio n ^ k)) := by
  induction k with
  | zero =>
    rw [repeated_zero,pow_zero]
    exact supported_atom ⟨flat_id n,width_one _⟩
  | succ k ih =>
    rw [repeated_succ,pow_succ']
    refine apply_supported _ (fun σ hσ => ?_) ih
    rw [refineChain,action_atom]
    exact refine_narrow hσ.1 hσ.2 le_rfl

end Chains

end SharpPeriods.Cycles
