module

public import SharpLN.CurvePiece
import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-!
# Multiplicity of augmented coordinate projections

A regular projection fiber is counted by the lower-dimensional
slice estimate. The omitted test row can differ from the sliced
coordinate. For a reciprocal, positivity of the inner radius
determines the ordinary coordinate on the fiber.
-/

namespace SharpLN.Annular

open Set Function Filter Ray AnnularRecursion

noncomputable section

set_option autoImplicit false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Product ι} {l : ℝ} {m B d : ℕ}
  (G : Chain A l m B) (T : Tests ι m d) (i : ι)

def Product.index (k : A.Coord) : ι := Sum.elim id Subtype.val k

def Product.inverseCoord (k : A.Coord) (z : ℂ) : ℂ :=
  Sum.elim (fun _ => z) (fun j => (A.inner j.val : ℂ) / z) k

omit [Fintype ι] [DecidableEq ι] in
theorem Product.inverseCoord_apply (hp : ∀ j ∈ A.euler, 0 < A.inner j) (k : A.Coord)
    (x : V ι) : inverseCoord k (A.coords x k) = x (index k) := by
  cases k with
  | inl j => rfl
  | inr j =>
    have h : (A.inner j.val : ℂ) ≠ 0 := by exact_mod_cast (hp j.val j.property).ne'
    change (A.inner j.val : ℂ) / ((A.inner j.val : ℂ) / x j.val) = x j.val
    simp [h]

omit [DecidableEq ι] in
theorem Product.coord_zero (k : A.Coord) {x : V ι} {s : ℝ} (hx : x ∈ A.P s)
    {v : V ι} (hv : v (index k) = 0) : fderiv ℂ (fun y => A.coords y k) x v = 0 := by
  cases k with
  | inl j =>
    change fderiv ℂ (fun y => y j) x v = 0
    rw [(hasFDerivAt_apply (𝕜 := ℂ) j x).fderiv]
    exact hv
  | inr j =>
    let f (t : ℂ) := (A.inner j.val : ℂ) / t
    have h : DifferentiableAt ℂ f (x j.val) :=
      (differentiableAt_const _).div differentiableAt_id (Product.nonzero hx j.property)
    change fderiv ℂ (f ∘ (fun y => y j.val)) x v = 0
    rw [fderiv_comp (f := fun y : V ι => y j.val) x h (differentiableAt_apply _ _),
      (hasFDerivAt_apply (𝕜 := ℂ) j.val x).fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, show v j.val = 0 from hv, map_zero]

private def pick (i k : ι) (j : Rest k) := Equiv.swap i k j.val

omit [Fintype ι] in
private theorem pick_ne (k : ι) (j : Rest k) : pick i k j ≠ i := by
  have := (Equiv.swap i k).injective.ne j.property
  simpa [pick] using this

omit [Fintype ι] in
private theorem pick_surj (k j : ι) (hj : j ≠ i) : ∃ t, pick i k t = j := by
  have h := (Equiv.swap i k).injective.ne hj
  rw [Equiv.swap_apply_left] at h
  exact ⟨⟨_, h⟩, by simp [pick]⟩

def Chain.pivotSet (k : A.Coord) : Set (G.piece T i) :=
  {x | Curve.Pivot (G.system T) i (fun y => A.coords y k) x.val}

theorem Chain.pivot_transverse {k : A.Coord} {x : G.piece T i} (hx : x ∈ G.pivotSet T i k) :
    Transverse (G.system T) (Product.index k) (fun j => Equiv.swap i (Product.index k) j.val) x.val := by
  intro v hv hd
  apply hx v (Product.coord_zero k (G.piece_in T i x) hv)
  intro j hj
  obtain ⟨t, rfl⟩ := pick_surj i (Product.index k) j hj
  exact hd t

theorem Chain.pivot_samples {q : ℝ} (hs : SliceBound G d q) (hp : ∀ j ∈ A.euler, 0 < A.inner j)
    (k : A.Coord) (w : ℂ) (S : Finset (G.piece T i))
    (hz : ∀ x ∈ S, x ∈ G.pivotSet T i k ∧ G.coord T i k x = w) :
    (S.card : ℝ) ≤ q := by
  classical
  let j := Product.index k
  let H := S.image Subtype.val
  have h : (H.card : ℝ) ≤ q := by
    apply hs T j (Product.inverseCoord k w) (pick i j) H
    intro x hx
    obtain ⟨z, hz', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hreg, he⟩ := hz z hz'
    refine ⟨?_, ?_, fun t => z.property.2 _ (pick_ne i j t), G.pivot_transverse T i hreg⟩
    · apply A.P_subset_K
      apply A.K_subset_P _ z.property.1
      unfold heightRadius
      linarith [margin_pos G.format_ge]
    · rw [← he]
      exact (Product.inverseCoord_apply hp k z.val).symm
  simpa only [H, Finset.card_image_of_injective _ Subtype.val_injective] using h

end

end SharpLN.Annular
