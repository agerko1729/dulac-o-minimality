module

public import SharpLN.ChartMember
public import SharpLN.DiscExtension
public import SharpLN.LogExtension

/-!
# Uniform costs of adding one LN fiber

The count for a single ordinary variable is an explicit
parameter. One stage pays for the number of charts as
well as for their data and the reciprocal log margin.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.LN.Charts

noncomputable section

open Annular Annular.Refinement

variable {n k : ℕ} {δ : ℝ} {C : Cell n} {r : Bool} {V : ℕ → ℕ}

def pullSize (k : ℕ) := FrameChart.format k k

theorem pullSize_primrec : Primrec pullSize := FrameChart.format_primrec.comp .id .id

theorem le_pullSize (k : ℕ) : k ≤ pullSize k := by
  unfold pullSize
  have := (FrameChart.format_bounds k k).1
  omega

def Counts (V : ℕ → ℕ) :=
  ∀ k t, RegularCounts 1 0 (pullSize (pullSize k)) (pullSize k) t → t ≤ V k

def branches (V : ℕ → ℕ) (k : ℕ) := 1 + total (pullSize k) k (V k)

def growth (V : ℕ → ℕ) (k : ℕ) :=
  FrameChart.format (DiscExtension.Fiber.elementary k) k +
  nextSize (pullSize k) k (V k) k + k * branches V k + k

theorem growth_ge (V : ℕ → ℕ) (k : ℕ) : k ≤ growth V k := by
  unfold growth
  omega

theorem branches_primrec (hv : Primrec V) : Primrec (branches V) := by
  let a := fun k => ((pullSize k, k), V k)
  have ha : Primrec a := (pullSize_primrec.pair .id).pair hv
  have hu : Primrec (fun k => total (pullSize k) k (V k)) :=
    (total_primrec.comp ha).of_eq (fun _ => rfl)
  exact Primrec.nat_add.comp (.const _) hu

theorem growth_primrec (hv : Primrec V) : Primrec (growth V) := by
  let a := fun k => ((pullSize k, k), (V k, k))
  have ha : Primrec a := (pullSize_primrec.pair .id).pair (hv.pair .id)
  have hu : Primrec (fun k => nextSize (pullSize k) k (V k) k) :=
    (nextSize_primrec.comp ha).of_eq (fun _ => rfl)
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (FrameChart.format_primrec.comp DiscExtension.Fiber.elementary_primrec .id) hu)
    (Primrec.nat_mul.comp .id (branches_primrec hv))) .id

def budget (V : ℕ → ℕ) (f : ℕ) := (growth V)^[f] (4 + f)

theorem budget_primrec (hv : Primrec V) : Primrec (budget V) :=
  Primrec.nat_iterate .id (Primrec.nat_add.comp (.const _) .id) ((growth_primrec hv).comp₂ .right)

theorem iterate_mono (V : ℕ → ℕ) (f : ℕ) : Monotone (fun n : ℕ => (growth V)^[n] (4 + f)) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [Function.iterate_succ_apply']
  exact growth_ge V _

theorem budget_ge (V : ℕ → ℕ) (f : ℕ) : 4 + f ≤ budget V f := iterate_mono V f (Nat.zero_le f)

theorem Member.inputs (U : Member C δ k r) (hv : Counts V) (hp : 0 < δ) (hl : δ < 1)
    (hg : 1 / (1 - δ) ≤ (k : ℝ)) : Inputs k k (pullSize k) (V k) δ U.h :=
  ⟨hp, hl, hg, U.positive, U.small, U.enlarged, U.inverse.trans (Nat.cast_le.mpr (le_pullSize k)),
    le_rfl, hv k⟩

def Next (V : ℕ → ℕ) (U : Member C δ k r) (F : Fiber n) :=
  ∃ S : Finset (Member (C.snoc F) δ (growth V k) r), S.card ≤ branches V k ∧
    ∀ z ∈ U.image, ∀ y, F.contains z y → (r → y.im = 0 ∧ F.positive y.re) →
      ∃ W ∈ S, Fin.snoc z y ∈ W.image

theorem Atlas.step {F : Fiber n} (A : Atlas C δ k r) (hs : ∀ U : Member C δ k r, Next V U F) :
    Atlas (C.snoc F) δ (growth V k) r := by
  classical
  obtain ⟨S, hS, hc⟩ := A
  choose D hD hw using hs
  refine ⟨S.biUnion D, ?_, fun z hz hr => ?_⟩
  · calc
      _ ≤ ∑ i ∈ S, (D i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ S, branches V k := Finset.sum_le_sum fun i _ => hD i
      _ = S.card * branches V k := by simp
      _ ≤ k * branches V k := Nat.mul_le_mul_right _ hS
      _ ≤ growth V k := by unfold growth; omega
  · obtain ⟨U, hU, hu⟩ := hc (Fin.init z) hz.1 (fun h => (hr h).1)
    obtain ⟨W, hW, hv⟩ := hw U _ hu _ hz.2 (fun h => (hr h).2)
    exact ⟨W, Finset.mem_biUnion.mpr ⟨U, hU, hW⟩, by simpa using hv⟩

theorem Atlas.mono {B : ℕ} (A : Atlas C δ k r) (hb : k ≤ B) : Atlas C δ B r := by
  classical
  obtain ⟨S, hS, hc⟩ := A
  let T (U : Member C δ k r) : Member C δ B r := {
    axes := U.axes
    h := U.h
    positive := U.positive
    small := U.small
    enlarged := U.enlarged
    inverse := U.inverse.trans (Nat.cast_le.mpr hb)
    p := U.p
    chart := raise U.chart hb
    regular := U.regular
    real := U.real
  }
  refine ⟨S.image T, Finset.card_image_le.trans (hS.trans hb), fun z hz hr => ?_⟩
  obtain ⟨U, hU, hu⟩ := hc z hz hr
  exact ⟨T U, Finset.mem_image_of_mem T hU, hu⟩

end

end SharpLN.LN.Charts
