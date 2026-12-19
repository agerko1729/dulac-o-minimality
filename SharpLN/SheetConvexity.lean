module

public import SharpLN.SheetLimits
public import SharpLN.BoundaryLimits
public import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Separate convexity and single-valued limits (§8.1)

An open ball for the coordinate supremum metric is a box.
Separate convexity or concavity on its coordinate lines gives
a common Lipschitz bound on a smaller box. The direction of
curvature can change between lines and between approximants.
-/

namespace SharpLN.Presentation

open LN Filtration Set TopologicalSpace Filter Metric
open scoped Topology NNReal

set_option autoImplicit false

noncomputable section

variable {n : ℕ} {x : RealSpace n} {r ε : ℝ} {f : RealSpace n → ℝ}

/-- The height is bounded by one on the box. Each coordinate
line is separately convex or concave. -/
structure BoxHeight (x : RealSpace n) (r : ℝ) (f : RealSpace n → ℝ) : Prop where
  bound : ∀ y ∈ ball x r, |f y| ≤ 1
  curve : ∀ y ∈ ball x r, ∀ j,
    ConvexOn ℝ (ball (x j) r) (fun t => f (Function.update y j t)) ∨
    ConcaveOn ℝ (ball (x j) r) (fun t => f (Function.update y j t))

private theorem update_box {y : RealSpace n} {t : ℝ} (j : Fin n)
    (hy : y ∈ ball x r) (ht : dist t (x j) < r) : Function.update y j t ∈ ball x r := by
  have hr := dist_nonneg.trans_lt ht
  apply (dist_pi_lt_iff hr).mpr
  intro i
  by_cases he : i = j
  · subst i
    simpa using ht
  · rw [Function.update_of_ne he]
    exact (dist_pi_lt_iff hr).mp hy i

private theorem BoxHeight.coordinate (h : BoxHeight x r f) (he : 0 < ε)
    (j : Fin n) (y : RealSpace n) (hy : y ∈ ball x r) :
    LipschitzOnWith (2*1/ε).toNNReal (fun t => f (Function.update y j t)) (ball (x j) (r-ε)) := by
  have hb (t : ℝ) (ht : dist t (x j) < r) : |f (Function.update y j t)| ≤ 1 :=
    h.bound _ (update_box j hy ht)
  rcases h.curve y hy j with hc | hc
  · exact hc.lipschitzOnWith_of_abs_le he hb
  · exact hc.lipschitzOnWith_of_abs_le he hb

theorem BoxHeight.lipschitz (h : BoxHeight x r f) (he : 0 < ε) (hr : ε < r) :
    LipschitzOnWith (n * (2*1/ε).toNNReal) f (ball x (r-ε)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha b hb
  have hpos : 0 < r-ε := sub_pos.mpr hr
  let K := (2*1/ε).toNNReal
  let p (s : Finset (Fin n)) (j : Fin n) := if j ∈ s then b j else a j
  have hp (s : Finset (Fin n)) : p s ∈ ball x (r-ε) := by
    apply (dist_pi_lt_iff hpos).mpr
    intro j
    unfold p
    split_ifs
    · exact (dist_pi_lt_iff hpos).mp hb j
    · exact (dist_pi_lt_iff hpos).mp ha j
  have hbound (s : Finset (Fin n)) : dist (f a) (f (p s)) ≤ s.card * (K:ℝ) * dist a b := by
    induction s using Finset.induction_on with
    | empty =>
      have he : p ∅ = a := by ext; simp [p]
      simp [he]
    | @insert i s hi ih =>
      have hi' : p s i = a i := by simp [p, hi]
      have he' : Function.update (p s) i (b i) = p (insert i s) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [p]
        · simp [p, hj]
      have he'' : Function.update (p s) i (a i) = p s := by rw [← hi', Function.update_eq_self]
      have hc := h.coordinate he i (p s) (ball_subset_ball (sub_le_self _ he.le) (hp s))
      have hd := hc.dist_le_mul (a i) ((dist_pi_lt_iff hpos).mp ha i) (b i) ((dist_pi_lt_iff hpos).mp hb i)
      rw [he', he''] at hd
      have hle := mul_le_mul_of_nonneg_left (dist_le_pi_dist a b i) K.coe_nonneg
      rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_mul]
      exact (dist_triangle _ _ _).trans (add_le_add ih (hd.trans hle))
  have he : p Finset.univ = b := by ext; simp [p]
  simpa only [Finset.card_univ, Fintype.card_fin, he, NNReal.coe_mul, NNReal.coe_natCast] using hbound Finset.univ

/-- Bounded separately convex or concave heights suffice for
the single-valued limit assertion. The functions may be defined
only by their graphs over the local box. -/
theorem convex_sheet_limit {I : Type*} {l : Filter I} [l.NeBot]
    {p : I → Compact (n+1)} {L : Compact (n+1)} {U : Set (RealSpace n)}
    (ht : Tendsto p l (𝓝 L))
    (h : ∀ x ∈ U, ∃ r > 0, ∀ᶠ i in l, ∃ f : RealSpace n → ℝ, BoxHeight x r f ∧
      (p i : Set (RealSpace (n+1))) ∩ Fin.init ⁻¹' ball x r = sectionGraph (ball x r) f) :
    ∃ f : RealSpace n → ℝ, ContinuousOn f U ∧
      (L : Set (RealSpace (n+1))) ∩ Fin.init ⁻¹' U = sectionGraph U f := by
  apply sheet_limit ht
  · intro x hx
    obtain ⟨r, hr, hp⟩ := h x hx
    filter_upwards [hp] with i hi
    obtain ⟨f, _, he⟩ := hi
    have hm : Fin.snoc x (f x) ∈ sectionGraph (ball x r) f := by simp [sectionGraph, hr]
    rw [← he] at hm
    exact ⟨_, hm.1, Fin.init_snoc _ _⟩
  · intro x hx
    obtain ⟨r, hr, hp⟩ := h x hx
    obtain ⟨ε, he, he'⟩ := exists_between hr
    refine ⟨ball x (r-ε), isOpen_ball, mem_ball_self (sub_pos.mpr he'), n * (2*1/ε).toNNReal, ?_⟩
    filter_upwards [hp] with i hi
    obtain ⟨f, hf, hg⟩ := hi
    have hh (z : RealSpace (n+1)) (hz : z ∈ p i) (hz' : Fin.init z ∈ ball x (r-ε)) :
        z (Fin.last n) = f (Fin.init z) := by
      have hh : z ∈ sectionGraph (ball x r) f := by
        rw [← hg]
        exact ⟨hz, ball_subset_ball (sub_le_self _ he.le) hz'⟩
      exact hh.2
    intro a ha b hb ha' hb'
    rw [hh a ha ha', hh b hb hb']
    exact (hf.lipschitz he he').dist_le_mul _ ha' _ hb'

/-- The part of the limiting boundary over an open base is
covered by finitely many continuous sections. Approximating
walls need not be ordered, and their limits may meet. -/
theorem boundary_sections {I : Type*} {l : Filter I} [l.NeBot]
    {p : I → Compact (n+1)} {K : Compact (n+1)}
    {D : ℕ} {w : I → Fin D → Compact (n+1)} {W : Fin D → Compact (n+1)}
    {U : Set (RealSpace n)} {Q : Set (RealSpace (n+1))}
    (hp : Tendsto p l (𝓝 K)) (hw : ∀ j, Tendsto (fun i => w i j) l (𝓝 (W j)))
    (hQ : Convex ℝ Q) (hs : ∀ᶠ i in l, (p i : Set (RealSpace (n+1))) ⊆ Q)
    (hwall : ∀ x ∈ Fin.init ⁻¹' U, ∃ r > 0,
      ∀ᶠ i in l, ∀ y ∈ ball x r ∩ rim Q (p i), ∃ j, y ∈ w i j)
    (hcurve : ∀ j x, x ∈ U → ∃ r > 0, ∀ᶠ i in l, ∃ f : RealSpace n → ℝ, BoxHeight x r f ∧
      (w i j : Set (RealSpace (n+1))) ∩ Fin.init ⁻¹' ball x r = sectionGraph (ball x r) f) :
    ∃ f : Fin D → RealSpace n → ℝ, (∀ j, ContinuousOn (f j) U) ∧
      (∀ j, (W j : Set (RealSpace (n+1))) ∩ Fin.init ⁻¹' U = sectionGraph U (f j)) ∧
      (Fin.init ⁻¹' U) ∩ rim Q K ⊆ ⋃ j, sectionGraph U (f j) := by
  choose f hf he using fun j => convex_sheet_limit (hw j) (hcurve j)
  refine ⟨f, hf, he, fun x hx => ?_⟩
  obtain ⟨j, hj⟩ := labeled_boundary_limit hp hw hQ hs hwall x hx
  exact mem_iUnion_of_mem j (he j ▸ ⟨hj, hx.1⟩)

end

end SharpLN.Presentation
