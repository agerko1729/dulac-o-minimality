module

public import PeriodStokes.Homology
public import PeriodStokes.Germs

@[expose] public section

/-!
# The unique relative integration pairing
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

open Chains Transport Triangulating

variable {n m : ℕ} {X : Type} [TopologicalSpace X] {f : C(X,RealSpace m)}
  {ω : RealSpace m → Form n m ℂ} {η : RealSpace m → Form n.pred m ℂ} {Z : Set X}

theorem full_tame {c : Chain X n} (hc : c ∈ supports (tame f n)) :
    fullBoundary X n c ∈ supports (tame f n.pred) := by
  cases n with
  | zero => exact Submodule.zero_mem _
  | succ n => exact boundary_tame hc

private theorem descend_linear {M V A : Type*} [AddCommGroup M] [AddCommGroup V] [AddCommGroup A]
    [Module ℂ M] [Module ℂ V] [Module ℂ A]
    (U : Submodule ℂ M) (p : M →ₗ[ℂ] A) (j : V →ₗ[ℂ] A) (g : M →ₗ[ℂ] ℂ)
    (hs : ∀ v, ∃ c ∈ U, p c = j v) (hv : ∀ c ∈ U, p c = 0 → g c = 0) :
    ∃! L : V →ₗ[ℂ] ℂ, ∀ c ∈ U, ∀ v, p c = j v → L v = g c := by
  choose c hc he using hs
  have h (v) (d : M) (hd : d ∈ U) (hp : p d = j v) : g (c v) = g d := by
    have hh := hv _ (U.sub_mem (hc v) hd) (by rw [map_sub,he,hp,sub_self])
    rwa [map_sub,sub_eq_zero] at hh
  let L : V →ₗ[ℂ] ℂ := {
    toFun v := g (c v)
    map_add' u v := (h _ _ (U.add_mem (hc u) (hc v)) (by rw [map_add,he,he,map_add])).trans (map_add _ _ _)
    map_smul' a v := (h _ _ (U.smul_mem a (hc v)) (by rw [map_smul,he,map_smul])).trans (map_smul _ _ _) }
  exact ⟨L,fun d hd v hp => h v d hd hp,fun K hK => LinearMap.ext (fun v => hK _ (hc v) _ (he v))⟩

theorem ClosedPair.descend (h : ClosedPair Z f ω η)
    (hs : ∀ v : H Z n, ∃ c ∈ supports (tame f n), Represents Z n c v)
    (hf : ∀ c ∈ supports (tame f n), residue Z n c = 0 →
      ∃ b ∈ supports (tame f (n+1)), c - boundary X n b ∈ supports (within Z n)) :
    ∃! L, Evaluates Z f ω η L := by
  let U := supports (tame f n)
  have hv (c : Chain X n) (hc : c ∈ U) (he : residue Z n c = 0) : functional f ω η c = 0 := by
    obtain ⟨b,hb,hb'⟩ := hf c hc he
    have hh := h.on_relative (U.sub_mem hc (boundary_tame hb)) hb'
    rwa [map_sub,h.on_boundary hb,sub_zero] at hh
  obtain ⟨L,hL,he⟩ := descend_linear U (residue Z n) (image Z n) (functional f ω η) hs hv
  refine ⟨L,fun c hc _ v hr => hL c hc v hr,fun K hK => he K ?_⟩
  exact fun c hc v hr => hK c hc (full_tame hc) v hr

variable {a N : ℕ} {B : Bundle (RealSpace a) X} {t : RealSpace a} {F : Frame X m}

/-- This is a linear functional on Mathlib relative singular
homology, with its values specified on every tame cycle. -/
theorem integration_pairing (hs : Signs (F.incidence B.locus) N) (hz : Signs (F.incidence B.boundary) N)
    (hc : IsClosed (relativePart B t)) (hw : ClosedPair (relativePart B t) (F.fiber B t) ω η) :
    ∃! L, Evaluates (relativePart B t) (F.fiber B t) ω η L :=
  hw.descend (tame_represents hs hz hc) (fun _ h => (tame_kernel hs hz hc h).mp)

end SharpPeriods.Stokes
