import Mathlib.Analysis.Real.Hyperreal
import Mathlib.Analysis.Polynomial.Basic
import Short.Flat

/-! A monic real polynomial cannot be negligible at a positive infinite argument. -/

noncomputable section
open Filter Polynomial

namespace Short.Descent

def evalSequence (u : ℕ → ℝ) : Polynomial ℝ →+* Hyperreal where
  toFun p := Hyperreal.ofSeq (fun n => p.eval (u n))
  map_zero' := by simp only [eval_zero]; rfl
  map_one' := by simp only [eval_one]; rfl
  map_add' p q := by simp only [eval_add]; rfl
  map_mul' p q := by simp only [eval_mul]; rfl

theorem monic_eventual_one_le {p : Polynomial ℝ} (hp : p.Monic) :
    ∀ᶠ u : ℝ in atTop, 1 ≤ p.eval u := by
  by_cases hd : 0 < p.degree
  · exact (p.tendsto_atTop_of_leadingCoeff_nonneg hd (by rw [hp]; exact zero_le_one)).eventually
      (eventually_ge_atTop 1)
  have he := eq_C_of_degree_le_zero (le_of_not_gt hd)
  have he' : p.coeff 0 = 1 := by
    change p.leadingCoeff = 1 at hp
    rw [he, leadingCoeff_C] at hp
    exact hp
  rw [he, he']
  exact Eventually.of_forall fun u => by simp

theorem monic_hyper_one_le (F : Polynomial ℝ →+* Hyperreal)
    (hC : ∀ c, F (C c) = Hyperreal.ofReal c)
    (hX : ∀ c : ℝ, Hyperreal.ofReal c ≤ F X)
    {p : Polynomial ℝ} (hp : p.Monic) : 1 ≤ F p := by
  obtain ⟨u, hu⟩ := Hyperreal.ofSeq_surjective (F X)
  have he : F = evalSequence u := by
    apply Polynomial.ringHom_ext
    · intro c
      change F (C c) = Hyperreal.ofSeq (fun n => (C c).eval (u n))
      simp only [hC, eval_C]
      rfl
    · change F X = Hyperreal.ofSeq (fun n => X.eval (u n))
      simpa only [eval_X] using hu.symm
  obtain ⟨c, hc⟩ := eventually_atTop.mp (monic_eventual_one_le hp)
  have hv : Hyperreal.ofSeq (fun _ => c) ≤ Hyperreal.ofSeq u := by
    rw [hu]
    exact hX c
  rw [he]
  change Hyperreal.ofSeq (fun _ => 1) ≤ Hyperreal.ofSeq (fun n => p.eval (u n))
  exact Hyperreal.ofSeq_le_ofSeq.mpr
    ((Hyperreal.ofSeq_le_ofSeq.mp hv).mono (fun n hn => hc (u n) hn))

theorem monic_hyper_not_negligible (F : Polynomial ℝ →+* Hyperreal)
    (hC : ∀ c, F (C c) = Hyperreal.ofReal c)
    (hX : ∀ c : ℝ, Hyperreal.ofReal c ≤ F X)
    {p : Polynomial ℝ} (hp : p.Monic) {x : Hyperreal} (hx : 2 ≤ x) :
    ¬Short.Flat.Negl x (F p) := by
  intro hz
  have hl := (monic_hyper_one_le F hC hX hp).trans (le_abs_self _)
  have he := hz 1
  rw [pow_one] at he
  have le' := (mul_le_mul_of_nonneg_right hl (le_trans (by norm_num) hx)).trans he
  rw [one_mul] at le'
  linarith

end Short.Descent
