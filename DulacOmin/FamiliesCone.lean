module

public import DulacOmin.Cone
public import DulacOmin.FamiliesDerivatives

@[expose] public section

/-!
# Local transition graphs in families

This is the deduction from the two monotone passage relations in
*A common o-minimal structure for Dulac maps and first returns*.
Parameters are retained during projection. The first-hit relation being
defined uses actual solution segments and all intermediate times.
-/

noncomputable section

open Set Dulac Dulac.Surface Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge

namespace DulacOmin.Cone

variable {A : Type}

def fibre (H : Set (A × Plane)) (a : A) := {x | (a, x) ∈ H}

def mono (V : A × Plane → Plane) (H : Set (A × Plane)) (l : Plane →L[ℝ] ℝ) : Set (A × Ends) :=
  {w | Runs (fun b => V (w.1, b)) {b | (w.1, b) ∈ H ∧ l (V (w.1, b)) ≠ 0} w.2.1 w.2.2}

def reach (V : A × Plane → Plane) (H : Set (A × Plane)) : Set (A × Ends) :=
  {w | let v := fun b => V (w.1, b)
    Runs v (regular v (fibre H w.1)) w.2.1 w.2.2}

def hits (V : A × Plane → Plane) (H S : Set (A × Plane)) : Set (A × Ends) :=
  {w | let v := fun b => V (w.1, b)
    FirstHit v (regular v (fibre H w.1)) (fibre S w.1) w.2.1 w.2.2}

def sections (U : Set (A × ℝ)) (s : A × ℝ → Plane) : Set (A × Plane) :=
  (fun w => (w.1, s w)) '' U

def sectionHits (V : A × Plane → Plane) (H : Set (A × Plane))
    (U W : Set (A × ℝ)) (s t : A × ℝ → Plane) : Set (A × ℝ × ℝ) :=
  {w | ((w.1, w.2.1) ∈ U ∧ (w.1, w.2.2) ∈ W) ∧
    (w.1, s (w.1, w.2.1), t (w.1, w.2.2)) ∈ hits V H (sections W t)}

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {T : Set Atom} {V : A × Plane → Plane} {H S : Set (A × Plane)}

local notation "X₀" => ContinuousLinearMap.fst ℝ ℝ ℝ
local notation "Y₀" => ContinuousLinearMap.snd ℝ ℝ ℝ

theorem reach_definable (ha : ∀ a, AnalyticOnNhd ℝ (fun y => V (a, y)) univ)
    (hg : ∀ a, Gap (fun y => V (a, y)) (fibre H a))
    (hx : Definable T (mono V H X₀)) (hy : Definable T (mono V H Y₀)) :
    Definable T (reach V H) := by
  let k := DefMap.var (T := T) (X := (A × Ends) × Plane)
  have hy' := (k.fst.fst.pair (k.fst.snd.fst.pair k.snd)).test hy
  have hx' := (k.fst.fst.pair (k.snd.pair k.fst.snd.snd)).test hx
  have he : reach V H = mono V H X₀ ∪ (mono V H Y₀ ∪
      {w : A × Ends | ∃ z, (w.1, w.2.1, z) ∈ mono V H Y₀ ∧ (w.1, z, w.2.2) ∈ mono V H X₀}) := by
    ext ⟨a, x, y⟩
    exact two_arc (ha a) (hg a)
  rw [he]
  exact hx.union (hy.union (hy'.inter hx').ex)

theorem hits_of_noLoop (ha : ∀ a, AnalyticOnNhd ℝ (fun y => V (a, y)) univ)
    (hn : ∀ a w, (a, w, w) ∉ reach V H)
    (hr : Definable T (reach V H)) (hs : Definable T S) :
    Definable T (hits V H S) := by
  let k := DefMap.var (T := T) (X := (A × Ends) × Plane)
  have h₁ := (k.fst.fst.pair (k.fst.snd.fst.pair k.snd)).test hr
  have h₂ := (k.fst.fst.pair (k.snd.pair k.fst.snd.snd)).test hr
  have h₃ := (k.fst.fst.pair k.snd).test hs
  let j := DefMap.var (T := T) (X := A × Ends)
  have h₄ := (j.fst.pair j.snd.snd).test hs
  have he : hits V H S = {w : A × Ends | (w.1, w.2.2) ∈ S} ∩ (reach V H ∩
      {w : A × Ends | ∃ z, (w.1, z) ∈ S ∧ (w.1, w.2.1, z) ∈ reach V H ∧
        (w.1, z, w.2.2) ∈ reach V H}ᶜ) := by
    ext ⟨a, x, y⟩
    exact firstHit_iff (K := regular (fun y => V (a, y)) (fibre H a)) (ha a) (hn a) (fibre S a)
  rw [he]
  exact h₄.inter (hr.inter (h₃.inter (h₁.inter h₂)).ex.compl)

theorem hits_definable (ha : ∀ a, AnalyticOnNhd ℝ (fun y => V (a, y)) univ)
    (hg : ∀ a, Gap (fun y => V (a, y)) (fibre H a))
    (hr : Definable T (reach V H)) (hs : Definable T S) :
    Definable T (hits V H S) :=
  hits_of_noLoop ha (fun a _ => no_loop (ha a) (hg a)) hr hs

theorem sectionHits_of_noLoop {U W : Set (A × ℝ)} {s t : A × ℝ → Plane}
    (ha : ∀ a, AnalyticOnNhd ℝ (fun y => V (a, y)) univ)
    (hn : ∀ a w, (a, w, w) ∉ reach V H) (hreach : Definable T (reach V H))
    (hs : DefMap T U s) (ht : DefMap T W t) :
    Definable T (sectionHits V H U W s t) := by
  have hS : Definable T (sections W t) :=
    (((DefMap.var.fst).restrict ht.domain (subset_univ _)).pair ht).image
  have hhit := hits_of_noLoop ha hn hreach hS
  let j := DefMap.var (T := T) (X := A × ℝ × ℝ)
  let l := j.fst.pair j.snd.fst
  let r := j.fst.pair j.snd.snd
  have hD := (l.test hs.domain).inter (r.test ht.domain)
  have hl := hs.comp (l.restrict hD (subset_univ _)) (fun _ hw => hw.1)
  have hr := ht.comp (r.restrict hD (subset_univ _)) (fun _ hw => hw.2)
  exact ((j.fst.restrict hD (subset_univ _)).pair (hl.pair hr)).preimage hhit

/-- This includes moving sections and arbitrary definable section domains.
The hypotheses concern joint definability of the two monotone relations. -/
theorem sectionHits_definable {U W : Set (A × ℝ)} {s t : A × ℝ → Plane}
    (ha : ∀ a, AnalyticOnNhd ℝ (fun y => V (a, y)) univ)
    (hg : ∀ a, Gap (fun y => V (a, y)) (fibre H a))
    (hx : Definable T (mono V H X₀)) (hy : Definable T (mono V H Y₀))
    (hs : DefMap T U s) (ht : DefMap T W t) :
    Definable T (sectionHits V H U W s t) :=
  sectionHits_of_noLoop ha (fun a _ => no_loop (ha a) (hg a)) (reach_definable ha hg hx hy) hs ht

/-- The gap locus of the joint field in the chosen frame. Off-diagonal
entries are allowed, so the locus can contain a full open product around
a parameter with a diagonal, simple real linear part. -/
def gapLocus (V : A × Plane → Plane) : Set (A × Plane) :=
  {w | let D := jac V w
    |(D (0, 1)).1 - (D (1, 0)).2| < (D (1, 0)).1 - (D (0, 1)).2}

omit [FiniteDimensional ℝ A] in
theorem gap_of_subset (ha : AnalyticOnNhd ℝ V univ) (h : H ⊆ gapLocus V) (a : A) :
    Gap (fun y => V (a, y)) (fibre H a) := by
  intro w hw
  rw [← jac_eq (ha (a, w) (mem_univ _))]
  exact h hw

omit [FiniteDimensional ℝ A] in
theorem gapLocus_open (ha : AnalyticOnNhd ℝ V univ) : IsOpen (gapLocus V) := by
  have h : Continuous (jac V) := continuous_iff_continuousAt.mpr
    fun z => (analytic_jac (ha z (mem_univ _))).continuousAt
  have he (v : Plane) : Continuous (fun z => jac V z v) :=
    (ContinuousLinearMap.apply ℝ Plane v).continuous.comp h
  exact isOpen_lt ((he (0, 1)).fst.sub (he (1, 0)).snd).abs
    ((he (1, 0)).fst.sub (he (0, 1)).snd)

theorem gapLocus_definable (hv : DefMap T univ V) (ha : AnalyticOnNhd ℝ V univ) :
    Definable T (gapLocus V) := by
  have hd := hv.derivative isOpen_univ (fun w hw => (ha w hw).differentiableAt)
  have h (v : Plane) : DefMap T univ (fun w => jac V w v) :=
    hd.eval (DefMap.const (0, v))
  let h₁ := (h (0, 1)).fst.sub (h (1, 0)).snd
  let h₂ := (h (1, 0)).fst.sub (h (0, 1)).snd
  have he : gapLocus V = {w | -((jac V w (1, 0)).1 - (jac V w (0, 1)).2) <
      (jac V w (0, 1)).1 - (jac V w (1, 0)).2} ∩
      {w | (jac V w (0, 1)).1 - (jac V w (1, 0)).2 <
        (jac V w (1, 0)).1 - (jac V w (0, 1)).2} := by
    ext w
    exact abs_lt (a := (jac V w (0, 1)).1 - (jac V w (1, 0)).2)
  rw [he]
  exact ((h₂.apply (-ContinuousLinearMap.id ℝ ℝ)).less h₁).inter (h₁.less h₂)

end DulacOmin.Cone
