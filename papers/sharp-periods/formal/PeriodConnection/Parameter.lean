module

public import PeriodConnection.Coefficients

@[expose] public section

/-!
# Polynomial dependence on parameters

The input coordinates may include the reciprocal of a fixed
minor. Degree is measured before substituting this reciprocal,
so specialization introduces just one known denominator.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Connection

open scoped BigOperators

open Finset MvPolynomial


abbrev Input (σ : Type) := σ → ℝ

/-- A real polynomial function with a bound on its total degree. -/
def Param {σ : Type} (f : Input σ → ℝ) (d : ℕ) : Prop :=
  ∃ p : MvPolynomial σ ℝ, p.totalDegree ≤ d ∧ ∀ z, eval z p = f z

namespace Param

variable {σ ι : Type} {f g : Input σ → ℝ} {a b : ℕ}

theorem mono (hf : Param f a) (h : a ≤ b) : Param f b := by
  obtain ⟨p, hp, he⟩ := hf
  exact ⟨p, hp.trans h, he⟩

theorem constant (c : ℝ) : Param (fun _ : Input σ => c) a :=
  ⟨C c, by simp, fun _ => by simp⟩

theorem coord (i : σ) : Param (fun z => z i) 1 :=
  ⟨X i, by simp, fun _ => by simp⟩

theorem add (hf : Param f a) (hg : Param g a) : Param (fun z => f z + g z) a := by
  obtain ⟨p, hp, he⟩ := hf
  obtain ⟨t, ht, hv⟩ := hg
  exact ⟨p+t, (totalDegree_add _ _).trans (max_le hp ht), fun z => by rw [map_add, he, hv]⟩

theorem mul (hf : Param f a) (hg : Param g b) : Param (fun z => f z * g z) (a+b) := by
  obtain ⟨p, hp, he⟩ := hf
  obtain ⟨t, ht, hv⟩ := hg
  exact ⟨p*t, (totalDegree_mul _ _).trans (Nat.add_le_add hp ht), fun z => by rw [map_mul, he, hv]⟩

theorem scale (c : ℝ) (hf : Param f a) : Param (fun z => c * f z) a := by
  simpa only [zero_add] using (constant (a := 0) c).mul hf

theorem right (hf : Param f a) (c : ℝ) : Param (fun z => f z * c) a :=
  hf.mul (constant (a := 0) c)

theorem neg (hf : Param f a) : Param (fun z => -f z) a := by
  simpa only [neg_one_mul] using hf.scale (-1)

theorem sub (hf : Param f a) (hg : Param g a) : Param (fun z => f z - g z) a := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum (s : Finset ι) {t : ι → Input σ → ℝ} (h : ∀ i ∈ s, Param (t i) a) :
    Param (fun z => ∑ i ∈ s, t i z) a := by
  classical
  induction s using Finset.induction with
  | empty => simpa using constant (σ := σ) (a := a) 0
  | @insert i s hi ih =>
    simpa only [sum_insert hi] using (h i (mem_insert_self ..)).add
      (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem prod (s : Finset ι) {t : ι → Input σ → ℝ} (h : ∀ i ∈ s, Param (t i) a) :
    Param (fun z => ∏ i ∈ s, t i z) (s.card*a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using constant (σ := σ) (a := 0) 1
  | @insert i s hi ih =>
    have he : (insert i s).card*a = a+s.card*a := by
      rw [card_insert_of_notMem hi, Nat.add_mul, one_mul, add_comm]
    simpa only [prod_insert hi, he] using (h i (mem_insert_self ..)).mul
      (ih (fun j hj => h j (mem_insert_of_mem hj)))

end Param

end SharpPeriods.Connection
