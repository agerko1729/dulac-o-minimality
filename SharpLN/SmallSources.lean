module

public import SharpLN.MarginCriterion
public import SharpLN.ExpSigns
import SharpLN.PolyIncidence
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Source components in dimensions at most two

Independent products here contain at most one nontrivial
predicate. It is either the exponential graph or an LN
generator with no arguments and a free positive margin.
-/

namespace SharpLN.Presentation

open LN Filtration FiberDescent Set

set_option autoImplicit false

noncomputable section

variable {n F D : ℕ} {W H : Set (RealSpace n)}

private theorem MarginBlocks.dim (h : MarginBlocks n W H F D) : 2 ≤ n := by
  cases h <;> omega

private theorem join_zero (S : Set (RealSpace 2)) :
    joinSet (univ : Set (RealSpace 0)) S = S := by
  have he : project (right 0 2) = id := by
    funext x i
    exact congrArg x (Fin.ext (Nat.zero_add _))
  simp [joinSet, he]

private theorem zero_join (S : Set (RealSpace 2)) :
    joinSet S (univ : Set (RealSpace 0)) = S := by
  have he : project (left 2 0) = id := rfl
  simp [joinSet, he]

theorem small_product {b : ℕ} (h : BlockProduct MarginBlocks n W H b F D) (hn : n ≤ 2) :
    (W = univ ∧ H = univ) ∨ ∃ f d, MarginBlocks n W H f d := by
  induction h with
  | free => exact Or.inl ⟨rfl,rfl⟩
  | block h => exact Or.inr ⟨_,_,h⟩
  | @prod n m b₁ b₂ f₁ f₂ d₁ d₂ W₁ H₁ W₂ H₂ _ _ ih ih' =>
    rcases ih (by omega) with ⟨rfl,rfl⟩ | ⟨a,b,h₁⟩ <;>
      rcases ih' (by omega) with ⟨rfl,rfl⟩ | ⟨c,d,h₂⟩
    · left; simp [joinSet]
    · have hh := h₂.dim
      have hi : n = 0 := by omega
      have hj : m = 2 := by omega
      subst n
      subst m
      rw [join_zero, join_zero]
      exact Or.inr ⟨_, _, h₂⟩
    · have hh := h₁.dim
      have hi : n = 2 := by omega
      have hj : m = 0 := by omega
      subst n
      subst m
      rw [zero_join, zero_join]
      exact Or.inr ⟨_, _, h₁⟩
    · have hh := h₁.dim
      have hh' := h₂.dim
      omega

private def expParam (t : ℝ) : RealSpace 2 := ![t,Real.exp t]

private theorem expParam_continuous : Continuous expParam := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_id
  · exact Real.continuous_exp

private theorem expParam_range : range expParam = expGraph := by
  ext x
  constructor
  · rintro ⟨_, rfl⟩
    rfl
  · intro hx
    refine ⟨x 0, funext fun i => ?_⟩
    fin_cases i
    · rfl
    · exact hx.symm

/-- Arbitrary sign constraints on the exponential graph in
the ambient plane. -/
theorem exp_source_bound {S : Set (RealSpace 2)} (hS : Signs S D) :
    b₀ (S ∩ expGraph) ≤ (↑(2*(D*(D+1)^2)+1 : ℕ) : ℕ∞) := by
  classical
  obtain ⟨s, hs, hd, hdep⟩ := hS
  let e := Fintype.equivFin s
  let P (i : Fin (Fintype.card s)) := (e.symm i).val
  let signVec (x : RealSpace 2) i := SignType.sign (MvPolynomial.eval x (P i))
  let test z := ∃ x ∈ S, signVec x = z
  have he {x y : RealSpace 2} (h : signVec x = signVec y) : x ∈ S ↔ y ∈ S := by
    refine hdep x y fun p hp => ?_
    have hh := congrFun h (e ⟨p,hp⟩)
    simp only [signVec, P, Equiv.symm_apply_apply] at hh
    constructor
    · simp only [id_eq, ← sign_eq_one_iff, hh]
    · simpa only [sign_eq_zero_iff, id_eq] using
        (show SignType.sign (MvPolynomial.eval x p) = 0 ↔ SignType.sign (MvPolynomial.eval y p) = 0 by rw [hh])
  have ht : ExpZeros.signSet univ (fun i => ExpZeros.evalExp (P i)) test = expParam ⁻¹' S := by
    ext t
    constructor
    · rintro ⟨_, x, hx, heq⟩
      exact (he heq).mp hx
    · intro ht
      exact ⟨mem_univ t, expParam t, ht, rfl⟩
  have hb := ExpZeros.exp_sign_bound (s := univ) ordConnected_univ P test
    (fun i => hd _ (e.symm i).property)
  rw [ht] at hb
  have hcard : Fintype.card s ≤ D := by simpa using hs
  have hmap := image_component_bound (A := expParam ⁻¹' S) expParam_continuous.continuousOn
  rw [image_preimage_eq_inter_range, expParam_range] at hmap
  refine (hmap.trans hb).trans ?_
  exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right ((D+1)^2) hcard)) 1

private theorem constant_test (c : ℝ) : Signs {z : RealSpace 2 | z 0 = c} 1 := by
  let p : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 - MvPolynomial.C c
  have hp : p.totalDegree ≤ 1 := (MvPolynomial.totalDegree_sub_C_le _ _).trans (by simp)
  refine ⟨{p}, by simp, by simpa using hp, fun x y h => ?_⟩
  simpa [p, sub_eq_zero] using (h p (Finset.mem_singleton_self _)).2

private theorem constant_graph {C : Cell 0} {δ : ℝ} {f : Space 0 → ℂ} {k : ℕ}
    (h : GraphBudget C δ f k) {S : Set (RealSpace 2)} (hS : S ⊆ {x | 0 < x (Fin.last 1)}) :
    S ∩ marginGraph C f = S ∩ {x | x 0 = (f 0).re} := by
  cases C
  have hm := h.2.2.2.2.1 0 (Set.mem_univ _)
  have hf : (f 0).im = 0 := by simpa only [Subsingleton.elim (liftReal 0) 0] using hm
  ext x
  constructor
  · rintro ⟨hx, _, _, he⟩
    rw [Subsingleton.elim (liftReal _) 0] at he
    exact ⟨hx, (congrArg Complex.re he).symm⟩
  · rintro ⟨hx, he⟩
    refine ⟨hx, hS hx, True.intro, ?_⟩
    rw [Subsingleton.elim (liftReal _) 0]
    exact Complex.ext he.symm hf

private theorem sign_bound_small {S : Set (RealSpace n)} (hn : n ≤ 2) (h : Signs S (D+1)) :
    b₀ S ≤ (↑((D+2)^14 : ℕ) : ℕ∞) := by
  have hc := SignBudget.polynomial_bound (Homeomorph.refl _) h
  have he : componentExponent n ≤ 7 := by unfold componentExponent; omega
  have hp : D+1+2 ≤ (D+2)^2 := by nlinarith
  have hl : (D+1+2)^componentExponent n ≤ (D+2)^14 := by
    rw [show 14 = 2*7 by decide, pow_mul]
    exact (Nat.pow_le_pow_right (by omega) he).trans (Nat.pow_le_pow_left hp _)
  exact hc.trans (by exact_mod_cast hl)

/-- Source estimate for all margin products of total arity at
most two. This is a bound on source dimension, not on the
dimension of a projection of a higher-dimensional source. -/
theorem small_margin_sources {X : Set (RealSpace n)} (h : sources MarginBlocks n X F D) (hn : n ≤ 2) :
    b₀ X ≤ (↑((D+2)^14 : ℕ) : ℕ∞) := by
  obtain ⟨_, W,H,b,f,d,c,S,hp,_,_,hc,_,hw,hs,rfl⟩ := h
  have hh : Signs (S : Set (RealSpace n)) D := hs.mono (by omega)
  rcases small_product hp hn with ⟨_, h⟩ | ⟨f,d,h⟩
  · rw [h, inter_univ]
    exact sign_bound_small hn (hh.mono (Nat.le_succ _))
  cases h with
  | exp =>
    refine (exp_source_bound hh).trans ?_
    have he : 2*(D*(D+1)^2)+1 ≤ (D+2)^4 := by nlinarith [Nat.zero_le (D^3), Nat.zero_le (D^4)]
    exact_mod_cast he.trans (Nat.pow_le_pow_right (by omega) (show 4 ≤ 14 by decide))
  | @ln n k C δ f h =>
    have he : n = 0 := by omega
    subst n
    rw [constant_graph h hw]
    exact sign_bound_small hn (hh.inter (constant_test _))

end

end SharpLN.Presentation
