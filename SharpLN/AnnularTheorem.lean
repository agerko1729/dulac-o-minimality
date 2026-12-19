module

public import SharpLN.CurveArea
public import SharpLN.CurveRankGeneric
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

/-!
# Annular regular-zero reduction

A simultaneous small affine perturbation retains the finite
sample, gives regularity on the inverse real axis, and makes the
omitted-row curve regular. The projection estimates supply the
curve sample required by the induction. The ordinary estimate
is the only remaining hypothesis for regular zeros.
-/

namespace SharpLN.Annular

open Set Function Filter MeasureTheory AnnularRecursion Ray Strips
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Product ι} {l : ℝ} {m B d : ℕ}
  (G : Chain A l m B) (T : Tests ι m d) (i : ι) {q w : ℝ}

theorem Chain.regular_curve_sample {α : Type*} [Finite α] (hd : 1 ≤ d)
    (z : α → V ι) (hinj : Injective z) (hz : ∀ j, G.IsRegularZero T (z j)) :
    ∃ Q : Tests ι m d, G.CurveRank Q i ∧
      ∃ u : α → V ι, Injective u ∧ ∀ j, G.RegularOn Q (Strip.R B) (u j) := by
  let K := A.K (heightRadius B)
  have ht : Strip.R B < heightRadius B := by
    unfold Strip.R heightRadius
    linarith [margin_pos G.format_ge]
  have hs : 1 < Strip.R B := by unfold Strip.R; linarith [margin_pos G.format_ge]
  have hn (j : α) : A.P (Strip.R B) ∈ 𝓝 (z j) :=
    (A.isOpen_P _).mem_nhds (A.K_subset_P hs (hz j).1)
  have hr := persists z hinj hn
    (fun j => G.system_contDiffAt T 1 (A.K_subset_P G.enlarged (hz j).1))
    (fun j => (hz j).2.1) (fun j => (hz j).2.2.1)
  have hf (x : V ι) (hx : x ∈ K) := G.system_contDiffAt T 2 (A.K_subset_P G.height_lt hx)
  have hg := (CurveRank.generic i hf).and (regular_axis i hf)
  obtain ⟨p, ⟨u, hu, hz'⟩, hc, hj⟩ := mem_closure_iff_nhds.mp (Measure.dense_of_ae hg 0) _ hr
  let Q := perturb T hd p
  have he : G.system Q = shift (G.system T) p := system_perturb G T hd p
  rw [← he] at hc hj hz'
  refine ⟨Q, fun x hx => hc x hx.1 hx.2, u, hu, fun j => ?_⟩
  obtain ⟨hp, hzero⟩ := hz' j
  have hmem := A.P_subset_K _ hp
  have hx : u j ∈ trace (G.system Q) i K :=
    ⟨A.P_subset_K _ (A.K_subset_P ht hmem), by simp [hzero]⟩
  have hi := hj _ hx
  exact ⟨hmem, hzero, hi, LinearMap.injective_iff_surjective.mp hi⟩

include T in
private theorem Chain.empty_curve_sample (hq : 1 ≤ q) (hw : 0 ≤ w) : CurveSample G i d 0 q w := by
  refine .mk (k := 0) (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 T 0 (fun _ => 1)
    (fun _ => 0) (fun _ => 0) (fun _ => True) (by simp) (fun j => Fin.elim0 j)
    (fun j => Fin.elim0 j) measurable_const (fun _ => zero_lt_one) (fun j => Fin.elim0 j) ?_ ?_ ?_
  · change 0 ≤ _
    positivity
  · intro j _ _
    constructor
    · exact integrable_zero _ _ _
    · simp
    · exact integrable_zero _ _ _
    · simp; positivity
    · simp
    · simp
  intro u v _ _ _ _ _ _ _ _
  have hb := Strip.β_pos G.format_ge
  have he (S : Set (Fin 0)) : S.ncard = 0 := by
    rw [show S = ∅ from eq_empty_of_forall_notMem fun j => Fin.elim0 j, ncard_empty]
  have hm : Measurable (depth (outer B) (fun _ : ℝ => 1)) := measurable_const
  rw [sampleMeasure_real _ (hm measurableSet_Ioo), he, Nat.cast_zero]
  positivity

/-- The curve step of the annular induction, with no geometric
or regularity hypothesis beyond the input finite sample. -/
theorem curveReduction : CurveReduction := by
  intro J inst dec P L m B d G T F i q w hp hi hreg hq hw hs hchild
  by_cases hF : F.Nonempty
  · obtain ⟨x, hx⟩ := hF
    have hd := degree_pos G T i (hreg x hx).2.2.1
    let e := (Fintype.equivFin ↥F).symm
    let z := Subtype.val ∘ e
    have hz : Injective z := Subtype.val_injective.comp e.injective
    obtain ⟨Q, hr, u, hu, h⟩ := G.regular_curve_sample T i hd z hz (fun j => hreg _ (e j).property)
    have ht := G.sample_of_rank Q i hi hp (zero_le_one.trans hw) hq hchild u hu h hr hs
    simpa only [Fintype.card_coe] using ht
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.card_empty, Nat.cast_zero]
    exact G.empty_curve_sample T i hq (zero_le_one.trans hw)

/-- Modulus-uniform regular-zero bound for all annular products
assuming the ordinary estimate. -/
theorem regular_zeros_of_ordinary {E₀ : ℕ → ℕ} (hE : Primrec E₀)
    (h₀ : ∀ n B d N, RegularCounts n 0 B d N → N ≤ ((d : ℝ) + 2) ^ E₀ B) :
    ∃ E : ℕ → ℕ, Primrec E ∧
      ∀ (J : Type) [Fintype J] [DecidableEq J] (P : Product J) (L : ℝ) (k b t : ℕ)
        (G : Chain P L k b) (T : Tests J k t),
        {z | G.IsRegularZero T z}.Finite ∧
        {z | G.IsRegularZero T z}.ncard ≤ (t + 2) ^ E b :=
  regular_zeros_of_curve hE h₀ curveReduction

end

end SharpLN.Annular
