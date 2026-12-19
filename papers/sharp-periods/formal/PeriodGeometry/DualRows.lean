module

public import PeriodGeometry.LocalLattice
public import PeriodGeometry.HeightOne

@[expose] public section

/-!
# Testing rational rows against dual columns

Use the dot product inside the fraction field. Including
the standard rows makes every dual column integral. If
one denominator clears the rows, the same denominator
clears the double dual.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix

namespace SharpPeriods.Lattice

abbrev Row (K : Type*) (r : ℕ) := Fin r → K

variable (R : Type*) [CommRing R] {K : Type*} [Field K] [Algebra R K] {r : ℕ}

def standards (K : Type*) [Field K] (r : ℕ) : Set (Row K r) :=
  range (fun i => Pi.single i 1)

def dualRows (W : Set (Row K r)) : Submodule R (Row K r) where
  carrier := {y | ∀ x ∈ W, InRing R (x ⬝ᵥ y)}
  zero_mem' := by intro x _; rw [dotProduct_zero]; exact InRing.zero
  add_mem' := by
    intro a b ha hb x hx
    rw [dotProduct_add]
    exact (ha x hx).add (hb x hx)
  smul_mem' := by
    intro a y hy x hx
    rw [dotProduct_smul,Algebra.smul_def]
    exact (InRing.map _).mul (hy x hx)

def hull (W : Set (Row K r)) := dualRows R (dualRows R W : Set (Row K r))

def cleared (c : K) : Submodule R (Row K r) where
  carrier := {y | ∀ i, InRing R (c*y i)}
  zero_mem' := by intro i; rw [Pi.zero_apply,mul_zero]; exact InRing.zero
  add_mem' := by
    intro a b ha hb i
    rw [Pi.add_apply,mul_add]
    exact (ha i).add (hb i)
  smul_mem' := by
    intro a y hy i
    rw [Pi.smul_apply,Algebra.smul_def,mul_left_comm]
    exact (InRing.map _).mul (hy i)

variable {R} {T W : Set (Row K r)}

theorem dual_anti (h : T ⊆ W) : dualRows R W ≤ dualRows R T := fun _ hx _ he => hx _ (h he)

theorem hull_contains (W : Set (Row K r)) : W ⊆ hull R W := by
  intro x hx y hy
  rw [dotProduct_comm]
  exact hy x hx

theorem dual_span (W : Set (Row K r)) : dualRows R (Submodule.span R W : Set (Row K r)) = dualRows R W := by
  refine le_antisymm (dual_anti Submodule.subset_span) ?_
  have hh := Submodule.span_le.mpr (hull_contains (R := R) W)
  intro y hy x hx
  rw [dotProduct_comm]
  exact hh hx y hy

theorem dual_hull (W : Set (Row K r)) : dualRows R (hull R W : Set (Row K r)) = dualRows R W :=
  le_antisymm (dual_anti (hull_contains W)) (hull_contains (dualRows R W : Set (Row K r)))

theorem scaled_mem_dual {c : K} (h : W ⊆ (cleared (r := r) R c : Set (Row K r))) (i : Fin r) :
    Pi.single i c ∈ dualRows R W := by
  intro x hx
  rw [dotProduct_single,mul_comm]
  exact h hx i

theorem dual_cleared {c : K} (h : ∀ i, Pi.single i c ∈ W) : dualRows R W ≤ cleared R c := by
  intro y hy i
  have hh := hy _ (h i)
  rwa [single_dotProduct] at hh

theorem hull_cleared {c : K} (h : W ⊆ (cleared (r := r) R c : Set (Row K r))) : hull R W ≤ cleared R c :=
  dual_cleared (scaled_mem_dual h)

theorem dual_integral (hs : standards K r ⊆ W) : dualRows R W ≤ cleared R 1 :=
  dual_cleared fun i => hs ⟨i,rfl⟩

def load (R : Type*) [CommRing R] [Algebra R K] (c : K) : (Fin r → R) →ₗ[R] Row K r where
  toFun y i := algebraMap R K (y i) / c
  map_add' a b := by ext; simp [add_div]
  map_smul' a x := by ext; simp [smul_eq_mul,Algebra.smul_def,mul_div_assoc]

theorem cleared_range {c : K} (hc : c ≠ 0) : cleared (r := r) R c = LinearMap.range (load R c) := by
  ext x
  constructor
  · intro hx
    choose y hy using (show ∀ i, InRing R (c*x i) from hx)
    refine ⟨y,funext fun i => ?_⟩
    change algebraMap R K (y i) / c = x i
    rw [hy,mul_div_cancel_left₀ _ hc]
  · rintro ⟨y,rfl⟩ i
    change InRing R (c * (algebraMap R K (y i) / c))
    rw [mul_div_cancel₀ _ hc]
    exact InRing.map _

theorem fg_of_cleared [IsNoetherianRing R] {M : Submodule R (Row K r)} {c : K}
    (hc : c ≠ 0) (hm : M ≤ cleared R c) : M.FG := by
  rw [cleared_range hc] at hm
  exact (Submodule.fg_range _).of_le hm

theorem dual_fg [IsNoetherianRing R] (hs : standards K r ⊆ W) : (dualRows R W).FG :=
  fg_of_cleared one_ne_zero (dual_integral hs)

theorem hull_fg [IsNoetherianRing R] {c : K} (hc : c ≠ 0) (hm : W ⊆ (cleared (r := r) R c : Set (Row K r))) : (hull R W).FG :=
  fg_of_cleared hc (hull_cleared hm)

namespace Operators

variable {ι : Type*} (D C : Operators R (Row K r) ι)

def Dual : Prop := ∀ i x y, InRing R (x ⬝ᵥ y) → InRing R (D.op i x ⬝ᵥ y + x ⬝ᵥ C.op i y)

theorem Dual.swap {D C : Operators R (Row K r) ι} (hd : D.Dual C) : C.Dual D := by
  intro i x y h
  rw [dotProduct_comm] at h
  simpa only [add_comm,dotProduct_comm] using hd i y x h

theorem dual_stable (hd : D.Dual C) (h : ∀ i, MapsTo (D.op i) W (hull R W)) : C.Stable (dualRows R W) := by
  intro i y hy x hx
  have hi := hd i x y (hy x hx)
  have hh := h i hx y hy
  rw [dotProduct_comm] at hh
  simpa only [add_sub_cancel_left] using hi.sub hh

theorem hull_stable (hd : D.Dual C) (h : ∀ i, MapsTo (D.op i) W (hull R W)) : D.Stable (hull R W) := by
  have hi := D.dual_stable C hd h
  exact C.dual_stable D hd.swap (fun i _ hx => hull_contains _ (hi i hx))

end Operators

end SharpPeriods.Lattice