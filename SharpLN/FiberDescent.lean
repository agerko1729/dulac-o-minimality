module

public import SharpLN.Densities
public import SharpLN.FlagThreshold
public import SharpLN.Cones
public import SharpLN.Orientation
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Fiber descent from geometric boundary data

The index `k` is the target dimension. We give the analytic reduction
in Lemma 2.1 for a class of maps with quantitative boundary data.
The key inputs are a product rule on test forms and the representation
of each signed term by a density on the range of a cone. Neither the
desired fiber estimate nor a bound on the number of preimages of the
cone is part of that product rule.

The existence of these boundary data for the semialgebraic pieces in
the paper is a separate obligation.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.FiberDescent

open Set MeasureTheory
open scoped ContDiff

abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- A projected map on an ambient piece. -/
structure Piece (m k : ℕ) where
  source : Set (E m)
  map : source → E k

/-- Membership can depend on the angle, the perturbation and the
semialgebraic complexity, in that order. -/
abbrev Family (m : ℕ) := (k : ℕ) → ℝ → ℝ → ℕ → Piece m k → Prop

variable {m k : ℕ}

/-- Finite samples make no a priori assumption about finiteness
of the fiber. -/
def Sample (C : Family m) (k : ℕ) (b η : ℝ) (D N : ℕ) : Prop :=
  ∃ f, C k b η D f ∧ ∃ y, (N : ℕ∞) ≤ (f.map ⁻¹' {y}).encard

/-- A term either has zero density, or comes from a cone over a
piece of smaller dimension. Its absolute multiplicity cannot exceed
the size of a finite fiber of that cone, by change of variables. -/
def ConeData (C : Family m) (k j : ℕ) (b η : ℝ) (P : ℕ)
    (density : E k → ℝ) : Prop :=
  (∀ᵐ y ∂(volume : Measure (E k)), density y = 0) ∨
  ∃ (D' : ℕ) (f : Piece m (k-j)) (u : f.source → E k)
    (v : Fin j → E k) (L : E k →ₗ[ℝ] E (k-j)),
    D' ≤ P ∧ C (k-j) (FlagRecursion.angle k j b) η D' f ∧
    LinearIndependent ℝ v ∧ (∀ i, L (v i) = 0) ∧ f.map = L ∘ u ∧
    ∀ᵐ y ∂(volume : Measure (E k)), (cone u v ⁻¹' {y}).Finite →
      |density y| ≤ ((cone u v ⁻¹' {y}).ncard : ℝ)

/-- The orientable top piece can be disconnected. The number of
strata, the incidence sizes and each child complexity are at most
`P`. No assertion about fiber size occurs in the incidence matrix. -/
structure BoundaryData (C : Family m) (b η : ℝ) (f : Piece m k) (P : ℕ) where
  num : ℕ
  start : Fin num
  rank : Fin num → ℕ
  a : Fin num → Fin num → ℝ
  T : List (Fin num) → Fin num → Flags.densities (volume : Measure (E k))
  hnum : num ≤ P
  bound : ∀ s t, |a s t| ≤ P
  dim : rank start = k
  lower : ∀ s t, a s t ≠ 0 → rank t < rank s
  square : ∀ s u, ∑ t, a s t * a t u = 0
  product : ∀ φ : E k → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∃ F : List (Fin num) → Fin num → ℝ, ∀ p z, Flags.Incident a start p z →
      (∫ y, φ y • (T p z).val y) = Flags.productBoundary a F p z
  count : ∀ᵐ y ∂(volume : Measure (E k)), (f.map ⁻¹' {y}).Finite ∧
    ((f.map ⁻¹' {y}).ncard : ℝ) = (T [] start).val y
  child : ∀ p z, 0 < p.length → p.length ≤ k → Flags.Incident a start p z →
    ConeData C k p.length b η P (T p z).val

theorem cone_bound {C : Family m} {j P V : ℕ} {b η : ℝ} {T : E k → ℝ}
    (h : ConeData C k j b η P T)
    (hind : ∀ D' ≤ P, ∀ N', Sample C (k-j) (FlagRecursion.angle k j b) η D' N' → N' ≤ V) :
    ∀ᵐ y ∂(volume : Measure (E k)), |T y| ≤ (V : ℝ) := by
  rcases h with h | ⟨D', f, u, v, L, hD, hf, hv, hL, he, hT⟩
  · filter_upwards [h] with y hy
    simp [hy]
  filter_upwards [hT] with y hy
  have hsmall : (f.map ⁻¹' {L y}).encard ≤ V := by
    apply ENat.forall_natCast_le_iff_le.mp
    intro n hn
    exact Nat.cast_le.mpr (hind D' hD n ⟨f, hf, L y, hn⟩)
  have hcone := cone_fiber_le u v hv L hL Set.univ y
  rw [univ_inter, ← he] at hcone
  obtain ⟨hfin, hsize⟩ := encard_le_coe_iff_finite_ncard_le.mp
    ((hcone.trans (encard_le_encard inter_subset_right)).trans hsmall)
  exact (hy hfin).trans (Nat.cast_le.mpr hsize)

/-- Deduction of the numerical one-step reduction from weighted
densities and the smaller-dimensional fiber problems. -/
theorem boundary_bound {C : Family m} {b η : ℝ} {P V : ℕ} {f : Piece m k}
    (B : BoundaryData C b η f P) (hg : IsOpenMap f.map)
    (hind : ∀ j, 0 < j → j ≤ k → ∀ D' ≤ P, ∀ N',
      Sample C (k-j) (FlagRecursion.angle k j b) η D' N' → N' ≤ V) (y : E k) :
    (f.map ⁻¹' {y}).encard ≤ (↑(∑ j ∈ Finset.range k, P^(2*(j+1)) * V) : ℕ∞) := by
  have hnum : (Fintype.card (Fin B.num) : ℝ) ≤ P := by
    simpa using (show (B.num : ℝ) ≤ P from Nat.cast_le.mpr B.hnum)
  apply encard_le_coe_iff_finite_ncard_le.mpr
  refine Flags.fiber_le_of_stokes B.a volume B.rank B.lower B.square B.start B.T
    f.map hg B.product B.count P hnum B.bound (fun _ => (V : ℝ)) (fun _ => Nat.cast_nonneg _)
    ?_ _ ?_ y
  · intro p z hp hpk hi
    rw [B.dim] at hpk
    exact cone_bound (B.child _ _ hp hpk hi) (hind _ hp hpk)
  · simp only [B.dim, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, le_refl]

/-- The remaining inputs include a zero-dimensional semialgebraic
cardinality bound and the production of the boundary data on
each positive-dimensional piece. -/
structure Geometry (C : Family m) (score : ℕ → ℕ → ℕ) (q : ℕ) : Prop where
  base : ∀ b η D f, 0 < b → b ≤ 1 → η ≤ 1 → C 0 b η D f →
    f.source.encard ≤ (↑((D+2)^(score m q)) : ℕ∞)
  step : ∀ k b η D f, 0 < k → k ≤ q → 0 < b → b ≤ 1 →
    η ≤ FlagRecursion.threshold k b → C k b η D f →
    IsOpenMap f.map ∧ ∃ P ≤ (D+2)^(score m q), Nonempty (BoundaryData C b η f P)

theorem count_le {C : Family m} {score : ℕ → ℕ → ℕ} {q : ℕ}
    (H : Geometry C score q) {b η : ℝ} {D : ℕ} (hk : k ≤ q) (hb : 0 < b)
    (hb1 : b ≤ 1) (hη : η ≤ FlagRecursion.threshold k b)
    {f : Piece m k} (hf : C k b η D f) (y : E k) :
    (f.map ⁻¹' {y}).encard ≤ (↑((D+2)^(FlagRecursion.uniformExponent score m q)) : ℕ∞) := by
  apply ENat.forall_natCast_le_iff_le.mp
  intro n hn
  apply Nat.cast_le.mpr
  refine FlagRecursion.angular_count_le (Sample C) score m q ?_ ?_ hk hb hb1 hη
    ⟨f, hf, y, hn⟩
  · rintro b η d N hb hb' he ⟨f, hf, z, hz⟩
    have hc := H.base b η d f hb hb' he hf
    exact Nat.cast_le.mp (hz.trans (encard_le_card.trans hc))
  · rintro k b η d N hk0 hk hb hb' he ⟨f, hf, z, hz⟩
    obtain ⟨hg, P, hP, ⟨B⟩⟩ := H.step k b η d f hk0 hk hb hb' he hf
    refine ⟨P, hP, fun V hV => ?_⟩
    have hcount := boundary_bound B hg hV z
    have hpos : 1 ≤ P := Nat.le_trans (Nat.succ_le_of_lt (Fin.pos B.start)) B.hnum
    exact le_trans (Nat.cast_le.mp (hz.trans hcount)) (Nat.le_mul_of_pos_left _ hpos)

/-- Joint primitive recursion in the two ambient dimensions. The
exponent has no argument for the separation angle. -/
theorem uniform_bound (score : ℕ → ℕ → ℕ) (hs : Primrec₂ score) :
    ∃ e : ℕ → ℕ → ℕ, Primrec₂ e ∧
      ∀ (m q : ℕ) (C : Family m), Geometry C score q →
      ∀ k ≤ q, ∀ b η D, 0 < b → b ≤ 1 → η ≤ FlagRecursion.threshold k b →
      ∀ f, C k b η D f → ∀ y, (f.map ⁻¹' {y}).Finite ∧
        (f.map ⁻¹' {y}).ncard ≤ (D+2)^e m q := by
  refine ⟨FlagRecursion.uniformExponent score, FlagRecursion.uniformExponent_primrec hs, ?_⟩
  intro m q C H k hk b η D hb hb' he f hf y
  exact encard_le_coe_iff_finite_ncard_le.mp (count_le H hk hb hb' he hf y)

end SharpLN.FiberDescent
