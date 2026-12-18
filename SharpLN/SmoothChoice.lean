module

public import SharpLN.SmoothBlocks
public import SharpLN.SmoothLexicographic
public import SharpLN.SmoothClearance
import SharpLN.OrdinaryGradient

@[expose] public section

/-!
# Semialgebraic choice in bounded fibers

First maximize the clearance from sign changes. Among
the resulting compact set of maximizers, take the
lexicographic minimum. Both steps have first-order
descriptions, so the chosen graph has a finite sign budget.
-/

namespace SharpLN.SmoothSA

open Set Function

noncomputable section

set_option autoImplicit false

variable {σ τ ι : Type} {m : ℕ}

theorem lexLE_sa {f g : (τ → ℝ) → Space m} (hf : Exprs f) (hg : Exprs g) :
    SA (fun x => LexLE (f x) (g x)) :=
  SA.all fun i => (SA.all fun j => (SA.const (j < i)).imp ((hf j).eq (hg j))).imp ((hf i).le (hg i))

variable (p : (σ ⊕ Fin m → ℝ) → Prop) (P : ι → MvPolynomial (σ ⊕ Fin m) ℝ)

def family (x : σ → ℝ) (i : ι) (y : Space m) := MvPolynomial.eval (Sum.elim x y) (P i)

def feasible (x : σ → ℝ) (y : Space m) (r : ℝ) :=
  r ∈ Ioc 0 1 ∧ p (Sum.elim x y) ∧ Clear (family P x) r y

def preferred (x : σ → ℝ) (y : Space m) (r : ℝ) :=
  ∀ u t, feasible p P x u t → t ≤ r ∧ (t = r → LexLE y u)

def chosen (x : σ → ℝ) (y : Space m) := ∃ r, feasible p P x y r ∧ preferred p P x y r

theorem chosen_unique {x : σ → ℝ} {y z : Space m} (hy : chosen p P x y) (hz : chosen p P x z) : y = z := by
  obtain ⟨r,hr,hy'⟩ := hy
  obtain ⟨t,ht,hz'⟩ := hz
  have h₁ := hy' _ _ ht
  have h₂ := hz' _ _ hr
  have he := le_antisymm h₁.1 h₂.1
  exact (h₁.2 he).antisymm (h₂.2 he.symm)

variable [Fintype ι]

theorem chosen_exists [Fintype σ] {x : σ → ℝ} (hs : Determines (family P x) {y | p (Sum.elim x y)})
    {K : Set (Space m)} (hc : IsCompact K) (hb : ∀ y, p (Sum.elim x y) → y ∈ K)
    (hn : ∃ y, p (Sum.elim x y)) : ∃ y, chosen p P x y := by
  have hF (i) : Continuous (family P x i) := by
    have h : Continuous (fun u => MvPolynomial.eval u (P i)) :=
      continuous_iff_continuousAt.mpr fun y => (Ordinary.polynomial_deriv _ y).continuousAt
    refine h.comp (continuous_pi ?_)
    rintro (j | j)
    · exact continuous_const
    · exact continuous_apply j
  obtain ⟨r,hr,hc',hn',hm⟩ := maximum_clearance _ _ hF hs hc hb hn
  obtain ⟨y,hy,hmin⟩ := lex_minimum hc' hn'
  refine ⟨y,r,⟨hr,hy⟩,fun u t ht => ⟨hm t ht.1 u ht.2.1 ht.2.2,?_⟩⟩
  rintro rfl
  exact hmin _ ht.2

variable {p} {x : (τ → ℝ) → σ → ℝ} {y : (τ → ℝ) → Space m} {r : (τ → ℝ) → ℝ}

theorem feasible_sa (hp : SA p) (hx : Exprs x) (hy : Exprs y) (hr : Expr r) :
    SA (fun z => feasible p P (x z) (y z) (r z)) := by
  have hf (i) : Expr (fun z => family P (x z) i (y z)) := Expr.subst (P i) (hx.combine hy)
  exact (((Expr.const 0).lt hr).and (hr.le (Expr.const 1))).and
    ((hp.subst (hx.combine hy)).and (SA.all fun i => ((hf i).eq (Expr.const 0)).or (hr.leAbs (hf i))))

theorem preferred_sa [Fintype τ] (h : QE) (hp : SA p) (hx : Exprs x) (hy : Exprs y) (hr : Expr r) :
    SA (fun z => preferred p P (x z) (y z) (r z)) := by
  unfold preferred
  apply h.all
  apply h.realAll
  let X := (hx.comp (exprs_left (τ := Fin m))).comp (exprs_left (τ := Unit))
  let Y := (hy.comp (exprs_left (τ := Fin m))).comp (exprs_left (τ := Unit))
  let R := (hr.comp (exprs_left (τ := Fin m))).comp (exprs_left (τ := Unit))
  let U := (exprs_right (σ := τ) (τ := Fin m)).comp (exprs_left (τ := Unit))
  let T := exprs_right (σ := τ ⊕ Fin m) ()
  exact (feasible_sa P hp X U T).imp ((T.le R).and ((T.eq R).imp (lexLE_sa Y U)))

theorem chosen_sa [Fintype τ] (h : QE) (hp : SA p) (hx : Exprs x) (hy : Exprs y) :
    SA (fun z => chosen p P (x z) (y z)) := by
  unfold chosen
  apply h.realEx
  exact (feasible_sa P hp (hx.comp exprs_left) (hy.comp exprs_left) (exprs_right ())).and
    (preferred_sa P h hp (hx.comp exprs_left) (hy.comp exprs_left) (exprs_right ()))

theorem bounded_choice [Fintype σ] (h : QE) (hp : SA p)
    (hb : ∀ x, ∃ K : Set (Space m), IsCompact K ∧ ∀ y, p (Sum.elim x y) → y ∈ K) :
    ∃ g : (σ → ℝ) → Space m, (∀ x, (∃ y, p (Sum.elim x y)) → p (Sum.elim x (g x))) ∧
      SA (fun z => (∃ y, p (Sum.elim (left z) y)) ∧ g (left z) = right z) := by
  classical
  obtain ⟨d,F,_,_,hF⟩ := hp
  let P : F → MvPolynomial (σ ⊕ Fin m) ℝ := Subtype.val
  have hc (x) : (∃ y, p (Sum.elim x y)) → ∃ y, chosen p P x y := by
    intro hn
    obtain ⟨K,hK,hx⟩ := hb x
    exact chosen_exists p P (fun y z h => hF _ _ fun q hq => h ⟨q,hq⟩) hK hx hn
  let g (x) := if h : ∃ y, p (Sum.elim x y) then (hc x h).choose else 0
  have hg (x) (hx : ∃ y, p (Sum.elim x y)) : chosen p P x (g x) := by
    simpa [g,hx] using (hc x hx).choose_spec
  refine ⟨g, fun x hx => (hg x hx).choose_spec.1.2.1, ?_⟩
  refine (chosen_sa P h ⟨d,F,by assumption,by assumption,hF⟩ exprs_left exprs_right).congr fun z => ?_
  constructor
  · intro h'
    have hh : ∃ y, p (Sum.elim (left z) y) := ⟨_,h'.choose_spec.1.2.1⟩
    exact ⟨hh,chosen_unique p P (hg _ hh) h'⟩
  · rintro ⟨hh,he⟩
    rw [← he]
    exact hg _ hh

end
end SharpLN.SmoothSA
