module

public import PeriodForms.Restricted

@[expose] public section

/-!
# Relative cocycle identities in charts
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Forms

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles SharpPeriods.Stokes Set Filter

variable {m n : ℕ}

structure Section (A : Charts m n m) (S : Set (RealSpace m)) : Prop where
  smooth : A.Smooth
  cover : A.Covers S
  glue : A.Compatible S

namespace Section

variable {A : Charts m n m} {S : Set (RealSpace m)} (h : Section A S)

theorem contDiff (h : Section A S) {x : RealSpace m} (hx : x ∈ S) : ContDiffAt ℝ 1 A.blended x :=
  A.smooth_blended h.smooth h.cover hx

theorem restrict (h : Section A S) (i : Fin A.count) : Same (S ∩ A.patch i) A.blended (A.localForm i) :=
  A.agrees h.smooth h.glue i

theorem derivative (h : Section A S) (i : Fin A.count) :
    Same (S ∩ A.patch i) (extDeriv A.blended) (extDeriv (A.localForm i)) :=
  A.agrees_deriv h.smooth h.glue h.cover i

theorem closed (h : Section A S) (hw : ∀ i, Same (S ∩ A.patch i) (extDeriv (A.localForm i)) 0) :
    Same S (extDeriv A.blended) 0 :=
  A.covered h.smooth h.cover fun i => (h.derivative i).trans (hw i)

theorem primitive {B : Charts m n.pred m} (hb : Section B S) (j : Fin B.count) :
    Same (S ∩ B.patch j) (Stokes.primitive n B.blended) (Stokes.primitive n (B.localForm j)) := by
  cases n with
  | zero => exact Same.of_eqOn fun _ _ => rfl
  | succ n => exact hb.derivative j

end Section

/-- The correction and its charts are unused in degree zero. -/
structure Cocycle (S Z : Set (RealSpace m)) (A : Charts m n m) (B : Charts m n.pred m) : Prop where
  top : Section A S
  lower : n ≠ 0 → Section B Z
  closed : ∀ i, Same (S ∩ A.patch i) (extDeriv (A.localForm i)) 0
  zero : n = 0 → ∀ i, Same (Z ∩ A.patch i) (A.localForm i) 0
  boundary : n ≠ 0 → ∀ i j,
    Same (Z ∩ A.patch i ∩ B.patch j) (A.localForm i) (Stokes.primitive n (B.localForm j))

namespace Cocycle

variable {S Z : Set (RealSpace m)} {A : Charts m n m} {B : Charts m n.pred m}

theorem relative (h : Cocycle S Z A B) (hs : Z ⊆ S) : Same Z A.blended (Stokes.primitive n B.blended) := by
  apply A.covered h.top.smooth (fun x hx => h.top.cover x (hs hx))
  intro i
  apply ((h.top.restrict i).mono (inter_subset_inter_left _ hs)).trans
  by_cases hn : n = 0
  · subst n
    exact h.zero rfl i
  · have hb := h.lower hn
    apply B.covered hb.smooth (fun x hx => hb.cover x hx.1)
    intro j
    exact (h.boundary hn i j).trans
      ((hb.primitive j).symm.mono (fun _ hx => ⟨hx.1.1,hx.2⟩))

theorem pair {X : Type} [TopologicalSpace X] {f : C(X,RealSpace m)} {T : Set X}
    (h : Cocycle (range f) (f '' T) A B) : ClosedPair T f A.blended B.blended :=
  ⟨fun _ => h.top.contDiff (mem_range_self _),fun hn _ hx => (h.lower hn).contDiff (mem_image_of_mem _ hx),
    (h.top.closed h.closed).agrees,(h.relative (image_subset_range _ _)).agrees⟩

end Cocycle

end SharpPeriods.Forms
