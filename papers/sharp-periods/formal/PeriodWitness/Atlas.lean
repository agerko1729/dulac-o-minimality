module

public import PeriodWitness.Extract

@[expose] public section

/-!
# Passing between covers and finite-degree scalar conditions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Witness

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Logic SharpPeriods.AlgebraicChart Horizontal Packing MvPolynomial Set

variable {j r s T : ℕ} {P : CPoly j} {C : Ordinary.Numerators j r} {B : Ordinary j r}

theorem Source.of_lift {n a : ℕ} (W : Source n a j)
    (hb : B.OnPrincipal P C) (hi : ∀ y ∈ B.base, eval y P ≠ 0) {x : Space (n+a)}
    (h : W.raw.GoodBy B (fun v => v.Shape s) T x) : W.lift s P C T x := by
  obtain ⟨hx,ht,v,hv,hE,hcov⟩ := h
  obtain ⟨R,_,hd⟩ := hv.domain
  let V := neighborhood v.D R
  have hd' : v.A.domain = V.domain := hd
  have he : v.A.eqs = W.eqs := v.eqs
  have hm : v.P.map = W.map := v.map
  refine ⟨hx,ht,⟨v.l,Nat.lt_succ_of_le hv.rows⟩,v.D.order,⟨v.D.s,Nat.lt_succ_of_le v.D.axes⟩,
    gauge v.P,V,⟨hv.frame,hv.left⟩,W.of_model v.P he hd' hm hb hi,?_,
    W.of_disc he v.D hd,W.of_estimates v.P he v.D hE R,?_⟩
  · apply (W.dominant_iff V).mpr
    rw [W.good_eq he hd',← hm]
    exact hv.dominant
  · intro y hy hg
    have h := hcov ⟨hy,hg⟩
    refine ⟨h.1,?_⟩
    unfold coordinate
    rw [W.params he]
    exact h.2

variable {t : ℕ} {n a : Fin t → ℕ}

abbrev Sources (n a : Fin t → ℕ) (j : ℕ) := ∀ i, Source (n i) (a i) j

def covers (W : Sources n a j) (s : ℕ) (P : CPoly j) (C : Ordinary.Numerators j r) (R : ℝ) :=
  ∀ x, eval x P ≠ 0 → ∃ (i : Fin t) (y : Space (n i+a i)),
    (W i).lift s P C R y ∧ point (W i).map y = x

def possible (n a : Fin t → ℕ) (s : ℕ) (P : CPoly j) (C : Ordinary.Numerators j r) (R : ℝ) :=
  ∃ W : Sources n a j, (∀ i, (W i).degree s) ∧ covers W s P C R

theorem possible_of_cover (hb : B.OnPrincipal P C) (hi : ∀ y ∈ B.base, eval y P ≠ 0)
    {W : Fin t → RawChart j} (hW : ∀ i, (W i).Small s)
    (hc : CoversBy W B (fun _ v => v.Shape s) T) :
    possible (fun i => (W i).n) (fun i => (W i).a) s P C T := by
  let S i : Source (W i).n (W i).a j := ⟨(W i).eqs,(W i).map⟩
  refine ⟨S,fun i => ⟨fun q => ((hW i).eqs q).1,(hW i).degrees⟩,fun x hx => ?_⟩
  obtain ⟨i,y,hy,he⟩ := hc x (hb.into hx)
  exact ⟨i,y,(S i).of_lift hb hi hy,he⟩

theorem cover_of_possible (hp : P ≠ 0) (hb : B.OnPrincipal P C) (N : Principal.NilModel P C)
    (hi : ∀ y ∈ B.base, eval y P ≠ 0) (hd : ∀ i, n i + a i ≤ s)
    (ht : s ≤ T) (ht' : 0 < T) (h : possible n a s P C T) :
    ∃ W : Fin t → RawChart j, (∀ i, degreeBound (W i).map s) ∧ Covers W B T := by
  obtain ⟨S,hS,hc⟩ := h
  refine ⟨fun i => (S i).raw,fun i => (hS i).2,fun x hx => ?_⟩
  obtain ⟨i,y,hy,he⟩ := hc x (hi x hx)
  exact ⟨i,y,Source.to_lift hp hb N (hS i) (hd i) ht ht' hy,he⟩

end SharpPeriods.Witness
