module

public import ResidualTests
public import FixedRestriction
public import SharpLN.SharpStatement
import Mathlib.Order.Interval.Set.Infinite

/-! # A scalar intersection bound when the charged rule covers the solution -/

@[expose] public section
noncomputable section
open Set SharpLN.LN SharpLN.Filtration SharpLN.Model SharpLN.Unary
namespace Pfaffian.Crossings

variable {A : Assignment} {E U' : ℕ → ℕ} {B : Set (ℝ × ℝ)} {q : ℝ × ℝ → ℝ}
  {F D : ℕ}

theorem charge_residual (hA : SharpFiltration A E U') (h : A 3 (ruleGraph B q) F D)
    (p : Polynomial ℝ) (e : ℝ) :
    IntervalPartition (residual B q p.eval p.derivative.eval e)
      ((D + 2*p.natDegree + 6)^E (F+1)) := by
  have hF : 4 ≤ F+1 := Nat.succ_le_succ (hA.arity _ _ _ _ h)
  let d : Fin 3 → ℕ := ![D,p.natDegree+1,p.natDegree+3]
  have ht (i) : A 4 (pieces B q p e i) (F+1) (d i) := by
    fin_cases i
    · exact (hA.cylinders 3 _ _ _ h).2
    · exact hA.monotone _ _ _ _ _ _ (hA.polynomial 4 _) hF (test_degree p 1)
    exact hA.monotone _ _ _ _ _ _ (hA.polynomial 4 _) hF (sign_degree p e)
  have hi := (hA.finite 4 3 (pieces B q p e) (fun _ => F+1) d (by decide) ht).2
  have hu := hA.unary _ _ _ (hA.projection 1 _ _ _
    (hA.projection 2 _ _ _ (hA.projection 3 _ _ _ hi)))
  have hd : (∑ i, d i) + 2 = D + 2*p.natDegree + 6 := by
    simp [d,Fin.sum_univ_three]
    omega
  rwa [tests_eq,hd,Finset.sup_const Finset.univ_nonempty] at hu

/-- The test is an arbitrary real polynomial. The solution need not
be definable in the base. No uniform Lipschitz constant is needed. -/
theorem charged_intersections (hA : SharpFiltration A E U') (h : A 3 (ruleGraph B q) F D)
    {I : Set ℝ} {f : ℝ → ℝ} (p : Polynomial ℝ)
    (ho : IsOpen I) (hi : IsPreconnected I) (hf : AnalyticOnNhd ℝ f I)
    (hd : ∀ x ∈ I, HasDerivAt f (q (x,f x)) x) (hb : ∀ x ∈ I, (x,f x) ∈ B)
    (hq : ∀ x ∈ I, ContDiffAt ℝ 1 q (x,f x)) :
    EqOn f p.eval I ∨ (hits I f p.eval).Finite ∧
      (hits I f p.eval).ncard ≤ 9 * (D + 2*p.natDegree + 6)^E (F+1) :=
  polynomial_intersections p ho hi hf hd hb hq (charge_residual hA h p)

end Pfaffian.Crossings

namespace Pfaffian.Fixed

open Crossings

/-- Applied to §11.6 with the identity polynomial, the full rule
graphs themselves escape every fixed pair of bounds. -/
theorem full_rule_bound {A : Assignment} {E U' : ℕ → ℕ} {n F D : ℕ}
    (hA : SharpFiltration A E U') (hn : 2 ≤ n) (h : A 2 (functionGraph G (rule n)) F D) :
    2*n-1 ≤ 9 * (D+8)^E (F+2) := by
  obtain ⟨he,ha,hd⟩ := scalar hn
  have hmap (x : ℝ) (hx : x ∈ G) : f n x ∈ G := he ▸ mem_image_of_mem _ hx
  let B := {z : ℝ × ℝ | z.2 ∈ G}
  let q := fun z : ℝ × ℝ => rule n z.2
  have hB : A 3 (ruleGraph B q) (F+1) D := (hA.cylinders 2 _ _ _ h).1
  have hq (x : ℝ) (hx : x ∈ G) : ContDiffAt ℝ 1 q (x,f n x) :=
    ContDiffAt.comp (x,f n x) (f := Prod.snd) (analytic_rule hn _ (hmap x hx)).contDiffAt contDiffAt_snd
  have hp : hits G (f n) Polynomial.X.eval = diagonal n := by
    ext x
    simp [hits,diagonal]
  obtain ⟨hf,hc⟩ := diagonal_count hn
  rcases charged_intersections (I := G) hA hB Polynomial.X isOpen_Ioo isPreconnected_Ioo ha hd hmap hq
    with hk | hk
  · have hsub : G ⊆ diagonal n := fun x hx => ⟨hx,by simpa using hk hx⟩
    exact (Ioo_infinite (by norm_num : (-1:ℝ) < 1) (hf.subset hsub)).elim
  simpa only [hp,hc,Polynomial.natDegree_X,mul_one,add_assoc,Nat.reduceAdd] using hk.2

end Pfaffian.Fixed
