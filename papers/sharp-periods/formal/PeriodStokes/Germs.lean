module

public import PeriodStokes.Boundary

@[expose] public section

/-!
# Relative differential identities on the fiber and boundary
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

open Chains

variable {n m : ℕ} {X : Type} [TopologicalSpace X] {f : C(X,RealSpace m)}
  {ω η : RealSpace m → Form n m ℂ}

/-- Compare forms after pullback by analytic germs in a
given locus. This allows a singular relative boundary. -/
def Agrees (S : Set (RealSpace m)) (ω η : RealSpace m → Form n m ℂ) : Prop :=
  ∀ (g : RealSpace n → RealSpace m) x, ContDiffAt ℝ ⊤ g x →
    (∀ᶠ y in 𝓝 x, g y ∈ S) → density g ω x = density g η x

theorem Agrees.of_eqOn {S : Set (RealSpace m)} (h : EqOn ω η S) : Agrees S ω η :=
  fun g x _ ht => congrArg (fun w : Form n m ℂ => w (columns (fderiv ℝ g x)))
    (h (mem_of_mem_nhds (s := g ⁻¹' S) ht))

theorem Agrees.integral {S : Set (RealSpace m)} (h : Agrees S ω η)
    {σ : Simp X n} (hσ : σ ∈ tame f n) (hs : ∀ x, f (σ x) ∈ S) :
    integrate (f.comp σ) ω = integrate (f.comp σ) η := by
  obtain ⟨_,hd⟩ := hσ
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (analytic_ae hd),ae_restrict_mem (compact_simplex n).isClosed.measurableSet]
    with x hx hm
  exact h _ _ (hx hm) (Eventually.of_forall (fun y => hs (asDelta y)))

theorem integral_zero (σ : Simp (RealSpace m) n) : integrate σ 0 = 0 :=
  MeasureTheory.integral_zero _ _

theorem atom_stokes {σ : Simp X (n+1)} (hσ : σ ∈ tame f (n+1))
    (hw : ∀ x, ContDiffAt ℝ 1 ω (f (σ x))) :
    extend (fun τ => integrate (f.comp τ) ω) (boundary X n (atom σ)) =
      integrate (f.comp σ) (extDeriv ω) := by
  rw [face_stokes hσ hw,boundary_atom,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,extend_atom]
  rfl

def primitive : (n : ℕ) → (RealSpace m → Form n.pred m ℂ) → RealSpace m → Form n m ℂ
  | 0, _ => 0
  | _+1, η => extDeriv η

/-- Ambient regularity is local to the relevant images.
Only the restrictions of the differential identities to
analytic germs entering those images are used. -/
structure ClosedPair (Z : Set X) (f : C(X,RealSpace m)) (ω : RealSpace m → Form n m ℂ)
    (η : RealSpace m → Form n.pred m ℂ) : Prop where
  smooth : ∀ x, ContDiffAt ℝ 1 ω (f x)
  correction : n ≠ 0 → ∀ x ∈ Z, ContDiffAt ℝ 1 η (f x)
  closed : Agrees (range f) (extDeriv ω) 0
  relative : Agrees (f '' Z) ω (primitive n η)

variable {Z : Set X} {θ : RealSpace m → Form n.pred m ℂ}

theorem ClosedPair.on_boundary (h : ClosedPair Z f ω θ) {c : Chain X (n+1)}
    (hc : c ∈ supports (tame f (n+1))) : functional f ω θ (boundary X n c) = 0 := by
  have hd : extend (fun τ => integrate (f.comp τ) ω) (boundary X n c) = 0 := by
    refine supported_ext (f := (Chains.extend (fun τ => integrate (f.comp τ) ω)).comp (boundary X n)) (g := 0) ?_ hc
    intro σ hσ
    change extend (fun τ => integrate (f.comp τ) ω) (boundary X n (atom σ)) = 0
    rw [atom_stokes hσ (fun _ => h.smooth _),h.closed.integral hσ (fun _ => mem_range_self _),integral_zero]
  simp only [functional,pairing,LinearMap.sub_apply,LinearMap.comp_apply,fullBoundary_boundary,map_zero,hd,sub_self]

theorem ClosedPair.on_relative (h : ClosedPair Z f ω θ) {c : Chain X n}
    (hc : c ∈ supports (tame f n)) (hz : c ∈ supports (within Z n)) : functional f ω θ c = 0 := by
  refine supported_ext (f := functional f ω θ) (g := 0) ?_ (supports_inter hc hz)
  rintro σ ⟨hσ,hs⟩
  simp only [functional,pairing,LinearMap.sub_apply,LinearMap.comp_apply,extend_atom,LinearMap.zero_apply,sub_eq_zero]
  rw [h.relative.integral hσ (fun x => mem_image_of_mem _ (hs x))]
  cases n with
  | zero => simp [primitive,fullBoundary,integral_zero]
  | succ n => exact (atom_stokes hσ (fun x => h.correction (by omega) _ (hs x))).symm

end SharpPeriods.Stokes
