module

public import SharpLN.RefinementIndex
import Mathlib.Tactic.Linarith

/-!
# Intrinsic chart data over an LN cell

A point coordinate contributes no variable. A real chart
maps its real parameter part, positive in all Euler
coordinates, into the extended real cell.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.LN

noncomputable section

open Annular Annular.Refinement

variable {n : ℕ}

def Fiber.dim : Fiber n → ℕ
  | .point => 0
  | _ => 1

def Cell.dim : {n : ℕ} → Cell n → ℕ
  | _, .nil => 0
  | _, .snoc C F => C.dim + F.dim

def Cell.realPart : {n : ℕ} → Cell n → Space n → Prop
  | _, .nil, _ => True
  | _, .snoc C F, z => C.realPart (Fin.init z) ∧
      (z (Fin.last _)).im = 0 ∧ F.positive (z (Fin.last _)).re

def realCoords (z : Space n) : RealSpace n := fun i => (z i).re

theorem Cell.lift_realPart (C : Cell n) {z : Space n} (hz : C.realPart z) :
    liftReal (realCoords z) = z := by
  induction C with
  | nil => exact Subsingleton.elim _ _
  | snoc C F ih =>
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact Complex.ext rfl hz.2.1.symm
    · exact congrFun (ih hz.1) j

theorem Cell.realPart_lift (C : Cell n) {x : RealSpace n} (hx : x ∈ C.realDomain) :
    C.realPart (liftReal x) := by
  induction C with
  | nil => exact trivial
  | snoc C F ih => exact ⟨ih hx.1, rfl, hx.2.2⟩

theorem Cell.in_realDomain (C : Cell n) {z : Space n} (hz : C.realPart z) (hd : z ∈ C.domain) :
    realCoords z ∈ C.realDomain := by
  induction C with
  | nil => exact Set.mem_univ _
  | snoc C F ih =>
    refine ⟨ih hz.1 hd.1, ?_, hz.2.2⟩
    have he := (C.snoc F).lift_realPart hz
    rw [← he] at hd
    exact hd.2

theorem Cell.realPart_extend (C : Cell n) (δ : ℝ) (z : Space n) :
    (C.extend δ).realPart z ↔ C.realPart z := by
  induction C with
  | nil => rfl
  | snoc C F ih =>
    simp only [Cell.extend, Cell.realPart, ih]
    cases F <;> rfl

namespace Charts

variable {ι : Type*}

def realInput (e : ι → Refinement.Axis) (z : ι → ℂ) := ∀ i, realAt (e i) (z i)

variable [Fintype ι] [DecidableEq ι] {C : Cell n} {e : ι → Refinement.Axis} {B k p : ℕ} {δ h : ℝ}
  {r : Bool}

abbrev Frame (C : Cell n) (δ h : ℝ) (e : ι → Refinement.Axis) (p k : ℕ) :=
  FrameChart (product e) (Real.exp h) (C.extend δ).domain (C.extend δ).frame p k

def raise (U : Frame C δ h e p k) (hk : k ≤ B) : Frame C δ h e p B where
  chain := {
    format_ge := U.chain.format_ge.trans hk
    dim_le := U.chain.dim_le.trans hk
    length_le := U.chain.length_le.trans hk
    enlarged := U.chain.enlarged
    gap_le := U.chain.gap_le.trans (Nat.cast_le.mpr hk)
    val := U.chain.val
    rule := U.chain.rule
    holomorphic := U.chain.holomorphic
    bounded := fun z hz i => (U.chain.bounded z hz i).trans (Nat.cast_le.mpr hk)
    degree_le := fun i j => (U.chain.degree_le i j).trans hk
    norm_le := fun i j => (U.chain.norm_le i j).trans (Nat.cast_le.mpr hk)
    ode := U.chain.ode
  }
  map := U.map
  coord := U.coord
  entry := U.entry
  into := U.into
  multiplier := U.multiplier
  degree_le := fun i j => (U.degree_le i j).trans hk
  norm_le := fun i j => (U.norm_le i j).trans (Nat.cast_le.mpr hk)
  frame_eq := U.frame_eq

structure Member (C : Cell n) (δ : ℝ) (k : ℕ) (r : Bool) where
  axes : Fin C.dim → Refinement.Axis
  h : ℝ
  positive : 0 < h
  small : h ≤ 1
  enlarged : Real.exp h ≤ 2
  inverse : 1 / h ≤ k
  p : ℕ
  chart : Frame C δ h axes p k
  regular : ∀ z ∈ (product axes).P (Real.exp h), Function.Injective (fderiv ℂ chart.map z)
  real : r → ∀ z ∈ (product axes).P (Real.exp h), realInput axes z → C.realPart (chart.map z)

def Member.image (U : Member C δ k r) : Set (Space n) :=
  {z | ∃ x ∈ (product U.axes).K 1, (r → realInput U.axes x) ∧ U.chart.map x = z}

def Atlas (C : Cell n) (δ : ℝ) (k : ℕ) (r : Bool) :=
  ∃ S : Finset (Member C δ k r), S.card ≤ k ∧
    ∀ z ∈ C.domain, (r → C.realPart z) → ∃ U ∈ S, z ∈ U.image

/-- Reindex a chart on any finite parameter set to the
intrinsic dimension and increase its common budget. -/
theorem member (U : Frame C δ h e p k) (hd : Fintype.card ι = C.dim) (hk : k ≤ B)
    (hp : 0 < h) (hs : h ≤ 1) (he : Real.exp h ≤ 2) (hi : 1 / h ≤ (B : ℝ))
    (hu : ∀ z ∈ (product e).P (Real.exp h), Function.Injective (fderiv ℂ U.map z))
    (hr : r → ∀ z ∈ (product e).P (Real.exp h), realInput e z → C.realPart (U.map z)) :
    ∃ V : Member C δ B r, ∀ x ∈ (product e).K 1, (r → realInput e x) → U.map x ∈ V.image := by
  let E := (Fintype.equivFinOfCardEq hd).symm
  let a := e ∘ E
  let R : Relabel (product a) (product e) := {
    index := E
    euler i := by simp [a]
    inner i _ := rfl
  }
  let Q := raise (R.chart U) hk
  have heq : Q.map = U.map ∘ R.map := rfl
  let V : Member C δ B r := {
    axes := a
    h := h
    positive := hp
    small := hs
    enlarged := he
    inverse := hi
    p := p
    chart := Q
    regular z hz := by
      have hx := (R.buffer _).mpr hz
      rw [heq, fderiv_comp z (U.diff hx) R.map.differentiableAt, R.map.fderiv]
      exact (hu _ hx).comp R.bijective.1
    real H z hz hreal := by
      apply hr H _ ((R.buffer _).mpr hz)
      intro i
      obtain ⟨j, rfl⟩ := R.index.surjective i
      rw [Relabel.at_index]
      exact hreal j
  }
  refine ⟨V, fun x hx hr => ?_⟩
  have hK : R.inv x ∈ (product a).K 1 := (R.counting _).mp (by rwa [R.map_inv])
  refine ⟨R.inv x, hK, fun h i => hr h (E i), ?_⟩
  change Q.map (R.inv x) = _
  rw [heq, Function.comp_apply, R.map_inv]

end Charts

end

end SharpLN.LN
