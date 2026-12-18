module

public import SharpLN.FlagDirections
public import Mathlib.Computability.Primrec.Basic

@[expose] public section

/-!
# Choices along all earlier rays (Lemma 2.1)

The finite sets and reciprocal clearances are chosen before the tangent
image `W` of a face is given. For this face one direction then works
simultaneously for every list of choices on the earlier faces.
-/

namespace SharpLN.FlagDirections

open scoped BigOperators InnerProductSpace
open Module

set_option autoImplicit false

/-- Upper bound on the number of trials for the given number of exclusions. -/
def capacity (k h : ℕ) : ℕ := (2*k)^h

/-- Number of exclusions to budget on a face of codimension `n+1`. -/
def width (k n : ℕ) : ℕ :=
  Nat.rec 1 (fun _ w => w * capacity k w) n

/-- The reciprocal of the prescribed clearance. -/
def denominator (k h : ℕ) : ℕ := 8 * (4 * (k+1))^h

private theorem pow_primrec : Primrec₂ (fun x y : ℕ => x^y) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem capacity_primrec : Primrec₂ capacity :=
  (pow_primrec.comp (Primrec.nat_mul.comp (.const _) .fst) .snd).to₂

theorem width_primrec : Primrec₂ width := by
  have hu : Primrec₂ (fun k h : ℕ => h * capacity k h) :=
    Primrec.nat_mul.comp₂ .right capacity_primrec
  exact Primrec.nat_rec (.const _) (hu.comp₂ .left (Primrec.snd.comp₂ .right))

theorem denominator_primrec : Primrec₂ denominator :=
  (Primrec.nat_mul.comp (.const _)
    (pow_primrec.comp (Primrec.nat_mul.comp (.const _) (Primrec.succ.comp .fst)) .snd)).to₂

theorem bounds_primrec :
    Primrec₂ (fun k n => capacity k (width k n)) ∧
    Primrec₂ (fun k n => denominator k (width k n)) :=
  ⟨capacity_primrec.comp₂ .left width_primrec, denominator_primrec.comp₂ .left width_primrec⟩

theorem clearance (k h : ℕ) : radius k h / 2 = 1 / (denominator k h : ℝ) := by
  simp only [radius, denominator, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_add, Nat.cast_one, div_div]
  congr 1
  ring

theorem width_prod (k n : ℕ) :
    width k n = ∏ i : Fin n, capacity k (width k i.val) := by
  induction n with
  | zero => simp [width]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    change width k n * capacity k (width k n) =
      (∏ i : Fin n, capacity k (width k i.val)) * capacity k (width k n)
    rw [← ih]

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {k : ℕ}

private theorem proper (b : OrthonormalBasis (Fin k) ℝ E) (n : ℕ) (W : Submodule ℝ E)
    (hd : finrank ℝ W + n < k) (u : Fin n → E) :
    W ⊔ Submodule.span ℝ (Set.range u) ≠ ⊤ := by
  have hi := Submodule.finrank_add_le_finrank_add_finrank W (Submodule.span ℝ (Set.range u))
  have hj : finrank ℝ (Submodule.span ℝ (Set.range u)) ≤ n := by
    simpa [Set.finrank] using (finrank_range_le_card (R := ℝ) u)
  have hk : finrank ℝ E = k := by simpa using finrank_eq_card_basis b.toBasis
  intro heq
  rw [heq, finrank_top, hk] at hi
  omega

/-- Uniform direction choice for faces in all codimensions. At level `n`
we avoid the tangent image plus the span of any preceding `n` rays.
The finite sets depend on the space, basis and pole, never on the faces. -/
theorem palettes (b : OrthonormalBasis (Fin k) ℝ E) (e : E) (he : ‖e‖ = 1) :
    ∃ D : ℕ → Finset E,
      (∀ n, (D n).card ≤ capacity k (width k n)) ∧
      (∀ n v, v ∈ D n → ‖v‖ = 1 ∧ 1/2 < ⟪v, e⟫_ℝ) ∧
      ∀ n (W : Submodule ℝ E), finrank ℝ W + n < k →
        ∃ v ∈ D n, ∀ u : Fin n → E, (∀ i, u i ∈ D i.val) →
          ∀ w ∈ W ⊔ Submodule.span ℝ (Set.range u),
            1 / (denominator k (width k n) : ℝ) ≤ ‖v - w‖ := by
  classical
  choose D hc hp hD using fun n => finite_directions b e he (width k n)
  refine ⟨D, hc, hp, ?_⟩
  intro n W hd
  let X := (i : Fin n) → ↥(D i.val)
  have hX : Fintype.card X ≤ width k n := by
    simp only [X, Fintype.card_pi, Fintype.card_coe]
    rw [width_prod]
    exact Finset.prod_le_prod (fun i _ => hc i.val)
  let φ : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let rays : X → Fin n → E := fun x i => (x i).val
  let S := fun t => W ⊔ Submodule.span ℝ (Set.range (rays (φ.symm t)))
  obtain ⟨v, hv, hdist⟩ := hD n _ hX S (fun t => proper b n W hd (rays (φ.symm t)))
  refine ⟨v, hv, ?_⟩
  intro u hu w hw
  let x : X := fun i => ⟨u i, hu i⟩
  rw [← clearance]
  apply hdist (φ x) w
  change w ∈ W ⊔ Submodule.span ℝ (Set.range (rays (φ.symm (φ x))))
  rwa [φ.symm_apply_apply]

end

end SharpLN.FlagDirections
