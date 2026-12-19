module

public import PeriodCycles.Theorem

@[expose] public section

/-!
# Restriction of a given singular pairing

Take the ordinary and relative integrals on the actual
fiber. Agreement with integration on semialgebraic
representatives implies agreement on the finite model
cycles. No triangulation-dependent scalar choices occur.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory CategoryTheory Transport Transport.Flags Chains Volumes Boxes Charts

namespace Chains

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n m : ℕ}

theorem extend_mapping (f : C(X,Y)) (g : Simp Y n → ℂ) (c : Chain X n) :
    extend g (mapping f n c) = extend (fun σ => g (f.comp σ)) c := by
  have h : (extend g).comp (mapping f n) = extend (fun σ => g (f.comp σ)) :=
    ext_atoms (fun _ => by simp)
  exact LinearMap.congr_fun h c

theorem full_mapping (f : C(X,Y)) (c : Chain X n) :
    fullBoundary Y n (mapping f n c) = mapping f n.pred (fullBoundary X n c) := by
  cases n with
  | zero => simp [fullBoundary]
  | succ n => exact boundary_mapping f c

theorem pairing_mapping (f : C(X,Y)) (a : Simp Y n → ℂ) (b : Simp Y n.pred → ℂ) (c : Chain X n) :
    pairing a b (mapping f n c) = pairing (fun σ => a (f.comp σ)) (fun σ => b (f.comp σ)) c := by
  simp only [pairing,LinearMap.sub_apply,LinearMap.comp_apply,full_mapping,extend_mapping]

def tame (f : C(X,RealSpace m)) (n : ℕ) : Set (Simp X n) :=
  {σ | ∃ d, Signs (mapGraph (simplex n) (sample (f.comp σ))) d}

def functional (f : C(X,RealSpace m)) (ω : RealSpace m → Form n m ℂ)
    (η : RealSpace m → Form n.pred m ℂ) : Chain X n →ₗ[ℂ] ℂ :=
  pairing (fun σ => integrate (f.comp σ) ω) (fun σ => integrate (f.comp σ) η)

/-- A pairing agrees with the relative Bochner integral
on semialgebraic singular representatives. -/
def Evaluates (Z : Set X) (f : C(X,RealSpace m)) (ω : RealSpace m → Form n m ℂ)
    (η : RealSpace m → Form n.pred m ℂ) (L : H Z n →ₗ[ℂ] ℂ) : Prop :=
  ∀ c ∈ supports (tame f n), fullBoundary X n c ∈ supports (tame f n.pred) →
    ∀ v, Represents Z n c v → L v = functional f ω η c

end Chains

namespace Triangulation.Realization

variable {a n m N : ℕ} {X : Type} [TopologicalSpace X] {W : Set (RealSpace a)}
  {B : Bundle (RealSpace a) X} {T : Triangulation B W} (R : T.Realization m N)

def ambient (t : RealSpace a) : C(B.space t,RealSpace m) := R.coordinates.comp (incl (B.locus t))

theorem tame_atom (t : RealSpace a) (ht : t ∈ W) (σ : pieces T.K n) :
    (underlying (T.inFiber t ht)).comp σ.val ∈ tame (R.ambient t) n := by
  have hg := Tests.specialize
    (graph_slice (entry_poly σ) (fun _ hx => R.contains (entry_mem σ hx)) R.graph) ht
  have he : EqOn (sample ((R.toAmbient t ht).comp σ.val))
      (Jet.slice (sliceMap (entry σ) R.map) t) (simplex n) := by
    intro x hx
    rw [slice_apply,sample,asDelta_mem hx,ContinuousMap.comp_apply]
    exact R.at_simplex σ t ht ⟨x,hx⟩
  have hh : mapGraph (simplex n) (sample ((R.toAmbient t ht).comp σ.val)) =
      mapGraph (simplex n) (Jet.slice (sliceMap (entry σ) R.map) t) := by
    ext z
    exact and_congr_right (fun hx => by rw [he hx])
  refine ⟨n+1+N,?_⟩
  change Signs (mapGraph _ (sample ((R.toAmbient t ht).comp σ.val))) _
  rw [hh]
  exact hg

theorem tame_mapping (t : RealSpace a) (ht : t ∈ W) {c : Chain T.K n}
    (h : c ∈ supports (pieces T.K n)) :
    mapping (underlying (T.inFiber t ht)) n c ∈ supports (tame (R.ambient t) n) := by
  refine supports_push ?_ h
  exact fun σ hσ => R.tame_atom t ht ⟨σ,hσ⟩

theorem evaluates_of_fiber (t : RealSpace a) (ht : t ∈ W)
    {ω : RealSpace (a+m) → Form n m ℂ} {η : RealSpace (a+m) → Form n.pred m ℂ}
    {L : (singular n).obj (B.fiber t) →ₗ[ℂ] ℂ}
    (hL : Evaluates {x : B.space t | x.val ∈ B.boundary t} (R.ambient t)
      (fun y => ω (Fin.append t y)) (fun y => η (Fin.append t y)) L) :
    T.Integrates t ht (R.data ω t) (R.data η t) L := by
  intro c hc v hv
  let f := T.inFiber t ht
  have hu := R.tame_mapping t ht hc
  have hl := R.tame_mapping t ht (full_pieces hc)
  rw [← full_mapping] at hl
  have h := hL _ hu hl _ (hv.map f)
  rw [functional,pairing_mapping] at h
  have he {k : ℕ} (z : RealSpace (a+m) → Form k m ℂ) :
      R.data z t = fun σ => integrate ((R.ambient t).comp ((underlying f).comp σ)) (fun y => z (Fin.append t y)) := by
    funext σ
    rw [data,dite_eq_left ht]
    rfl
  rw [he,he]
  exact h

end Triangulation.Realization

end SharpPeriods.Cycles
