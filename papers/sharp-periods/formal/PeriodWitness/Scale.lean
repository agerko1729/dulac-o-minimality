module

public import PeriodWitness.Formula
public import PeriodBridge.Arithmetic

@[expose] public section

/-!
# A numerical cover of a globally nilpotent integral system
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Witness

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Logic SharpPeriods.AlgebraicChart Horizontal MvPolynomial Packing

variable {j t r s B' : ℕ} {P : CPoly j} {C : Ordinary.Numerators j r} {B : Ordinary j r}

theorem effective_cover (hP : P ≠ 0) (h : B.OnPrincipal P C) (N : Principal.NilModel P C)
    (hi : ∀ x ∈ B.base, eval x P ≠ 0) (hj : j ≤ s) (hr : r ≤ s)
    (hp : Integral s P) (hc : ∀ i q u, Integral s (C i q u)) (ht : t ≤ s)
    (W : Fin t → RawChart j) (hW : ∀ i, (W i).Small s)
    (hw : ∀ᶠ T : ℕ in Filter.atTop, CoversBy W B (fun _ v => v.Shape s) T) :
    ∃ W' : Fin t → RawChart j, (∀ i, degreeBound (W' i).map s) ∧ Covers W' B (Logic.scale s) := by
  let n := fun i => (W i).n
  let a := fun i => (W i).a
  have hd (i) : n i + a i ≤ s := (hW i).ambient
  have he : ∀ᶠ T : ℕ in Filter.atTop, possible n a s P C T :=
    hw.mono fun _ hT => possible_of_cover h hi hW hT
  have hT := Logic.scale_large s
  exact cover_of_possible hP h N hi hd (by omega) (by omega) (effective hj hr hp hc ht hd he)

theorem lift_integer {p : Connection.Poly j} (h : Height.Bounded B' j p) :
    Integral (Height.price B') (Bridge.extend j p) := by
  refine ⟨by rw [Bridge.extend_degree]; exact h.1,fun e => ?_⟩
  obtain ⟨z,hz,ha⟩ := h.2 e
  refine ⟨z,?_,ha⟩
  rw [Bridge.extend,coeff_map,hz,map_intCast]

attribute [local irreducible] levelZero

theorem scale_le (hs : 512 ≤ s) : Height.Within s 19 (Logic.scale s) := by
  have he : 512+s ≤ levelZero s :=
    (Height.Within.add (show Height.Within s 0 512 from hs) (show Height.Within s 0 s from le_rfl))
  exact levelZero_mono.iterate 18 he

end SharpPeriods.Witness
