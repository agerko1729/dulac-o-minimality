module

public import PeriodAssembly

@[expose] public section

/-!
# Legendre periods with semialgebraic coefficient maps

Allow arbitrarily many parameters and a domain described by sign tests
on the parameter and slot variables. The theorem works even if the
coefficient relation is multivalued.
-/

noncomputable section

set_option autoImplicit false

open Set SharpLN SharpLN.LN SharpLN.Filtration

namespace SharpPeriods.Boxes

private def values : Set (RealSpace 3) :=
  {x | x 1 ∈ Ioo 0 1 ∧ x 0 = Legendre.oval (x 1) (x 2)}

private theorem value_cost : Psi 3 values 15 16 := by
  let σ : Fin 2 → Formula.Arg 4 := ![.inl 1, .inl 3]
  let Y := Formula.args σ ⁻¹' Legendre.graph Polynomial.X 1
  let p : MvPolynomial (Fin 4) ℝ := .X 0 - .X 2 * .X 3
  have hy : Psi 4 Y 15 14 :=
    Formula.pullback (legendre_cost (Legendre.graph_cost (d := 1) le_rfl Polynomial.X 1
      (by simp) (by simp))) (by decide) σ
  have hp : p.totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_sub ..).trans (max_le (by simp)
      ((MvPolynomial.totalDegree_mul ..).trans (by simp)))
  have hv (v q : ℝ) (h : v ∈ Ioo 0 1) : Legendre.oval v q = q * Legendre.oval v 1 := by
    rw [(Legendre.oval_eq h q).2, (Legendre.oval_eq h 1).2]
    ring
  have he : values = Formula.existsLast (Y ∩ zeros p) := by
    ext x
    have ht (w : ℝ) : Fin.snoc x w ∈ Y ∩ zeros p ↔
        (x 1 ∈ Ioo 0 1 ∧ w = Legendre.oval (x 1) 1) ∧ x 0 = x 2 * w := by
      simp [Y, Formula.args, σ, Legendre.graph, zeros, p, sub_eq_zero, Fin.snoc]
      exact fun _ _ _ => Iff.rfl
    simp only [values, Formula.existsLast, mem_ofPred_eq, ht]
    constructor
    · rintro ⟨hx, he⟩
      exact ⟨_, ⟨hx, rfl⟩, he.trans (hv _ _ hx)⟩
    · rintro ⟨w, ⟨hx, rfl⟩, he⟩
      exact ⟨hx, he.trans (hv _ _ hx).symm⟩
  rw [he]
  exact (Formula.existsLast_cost (hy.inter (Cost.poly p))).enlarge (by decide) (by omega)

/-- The last coordinate is the oriented oval integral for some admissible
pair of slots over the preceding parameter coordinates. -/
def ovalFamily {b : ℕ} (S : Set (RealSpace (b + 2))) : Set (RealSpace (b + 1)) :=
  {x | ∃ c : RealSpace 2, Fin.append (Fin.init x) c ∈ S ∧
    c 0 ∈ Ioo 0 1 ∧ x (Fin.last b) = Legendre.oval (c 0) (c 1)}

private def incidence {b : ℕ} (S : Set (RealSpace (b + 2))) : Set (RealSpace (b + 1 + 2)) :=
  {x | x ∘ testIndex b 1 2 ∈ S ∧ Formula.back (by omega : 3 ≤ b + 1 + 2) x ∈ values}

private theorem incidence_iff {b : ℕ} (S : Set (RealSpace (b + 2))) (x : RealSpace (b + 1))
    (c : RealSpace 2) :
    Fin.append x c ∈ incidence S ↔
      Fin.append (Fin.init x) c ∈ S ∧ c 0 ∈ Ioo 0 1 ∧ x (Fin.last b) = Legendre.oval (c 0) (c 1) := by
  have hi : Fin.append x c ∘ testIndex b 1 2 = Fin.append (Fin.init x) c := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [testIndex, Function.comp_apply, Fin.append_left]
      rfl
    · simp only [testIndex, Function.comp_apply, Fin.append_right]
  have hb := (show 3 ≤ b + 1 + 2 by omega)
  have h₀ : Formula.rightIndex hb 0 = (Fin.last b).castAdd 2 := by
    apply Fin.ext
    simp [Formula.rightIndex]
  have h₁ : Formula.rightIndex hb 1 = Fin.natAdd (b + 1) (0 : Fin 2) := by
    apply Fin.ext
    simp [Formula.rightIndex]
  have h₂ : Formula.rightIndex hb 2 = Fin.natAdd (b + 1) (1 : Fin 2) := by
    apply Fin.ext
    simp [Formula.rightIndex]
  simp only [incidence, mem_ofPred_eq, hi, values, Formula.back, h₀, h₁, h₂,
    Fin.append_left, Fin.append_right]

private theorem projection {b : ℕ} (S : Set (RealSpace (b + 2))) :
    Formula.front (Nat.le_add_right (b + 1) 2) '' incidence S = ovalFamily S := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    let c := fun i : Fin 2 => y (Fin.natAdd (b + 1) i)
    refine ⟨c, (incidence_iff S _ c).mp ?_⟩
    have he : Fin.append (Formula.front (Nat.le_add_right (b + 1) 2) y) c = y := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]; rfl
      · rw [Fin.append_right]
    rwa [he]
  · rintro ⟨c, hc⟩
    exact ⟨Fin.append x c, (incidence_iff S x c).mpr hc, funext (Fin.append_left x c)⟩

/-- The sign budget bounds the number and maximum degree of the tests.
The paper's sum of one plus each degree suffices for both. -/
theorem ovalFamily_cost {b D : ℕ} {S : Set (RealSpace (b + 2))}
    (hS : FiberDescent.SignBudget id S D) :
    Psi (b + 1) (ovalFamily S) (b + 16)
      ((b + 16 + 3) * (D + (b + 16) + 2) ^ cadExponent (b + 2)) := by
  obtain ⟨s, hc, hd, hs⟩ := hS
  have hb : Delineation.ListBound s (D + (b + 16)) :=
    (show Delineation.ListBound s D from ⟨hc, hd⟩).mono (by omega)
  obtain ⟨t, ht, _, ha⟩ := assembly (b := b) (a := 2) (m := 1) (A := b + 16) hb (by decide) (by omega)
  rw [← projection]
  apply ha
  intro y
  have he : ∀ x ∈ Delineation.region t y, x ∈ S ↔ y ∈ S :=
    fun x hx => (hs y x (Delineation.reg_mono ht y hx)).symm
  by_cases hy : y ∈ S
  · refine ⟨values, value_cost.enlarge (by omega) (by omega), fun x hx => ?_⟩
    exact and_iff_right ((he _ hx).mpr hy)
  · have hn : zeros (1 : MvPolynomial (Fin 3) ℝ) = ∅ := by ext; simp [zeros]
    refine ⟨∅, ?_, fun x hx => ?_⟩
    · rw [← hn]
      exact (Cost.poly _).enlarge (by omega) (by simp)
    · exact iff_of_false (fun h => hy ((he _ hx).mp h.1)) (fun h => h)

end SharpPeriods.Boxes
