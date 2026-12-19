module

public import SharpPfaffian.Geometry.OpenSigns
public import SharpPfaffian.Geometry.RuleCosts
public import SharpPfaffian.Extension.Criterion

@[expose] public section

/-!
# Effective sharpness of polynomial triangular extensions

The derivative identities are tested only where the
corresponding prefix has its solution values. No definability
hypothesis on the solutions is used. Any subfamily can be
named at the same charges.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Set

set_option autoImplicit false

noncomputable section

def SignGraphs : Assignment := fun m X F D => m ≤ F ∧ 0 < D ∧
  ∃ (W : Set (RealSpace m)) (P : Model W), IsOpen W ∧ Signs W D ∧
    SignKernels P (D+2) ∧ X = W ∩ P.locus m

def signCharge (F : ℕ) :=
  (F+1)+(F+1) + (padded stratumPower F * atomExponent signPower (F+1) + 1)

theorem signCharge_mono : Monotone signCharge := by
  intro n m h
  have h' := Nat.succ_le_succ h
  exact Nat.add_le_add (Nat.add_le_add h' h') (Nat.succ_le_succ
    (Nat.mul_le_mul (padded_mono stratumPower_mono h) (atomExponent_mono signPower_mono h')))

theorem signCharge_primrec : Primrec signCharge :=
  Primrec.nat_add.comp (Primrec.nat_add.comp .succ .succ) (Primrec.succ.comp
    (Primrec.nat_mul.comp (padded_primrec stratumPower_primrec) ((atomExponent_primrec signPower_primrec).comp .succ)))

theorem sign_charges : Extension.Charges SignGraphs SignBlocks signCharge signCharge := by
  refine ⟨fun _ _ _ _ hx => hx.1,fun _ _ _ hx => hx.2.1.false.elim,?_⟩
  rintro m X F D ⟨hm,_,W,P,ho,hs,hr,rfl⟩ _
  have ht := open_table P ho hs hr (hm.trans (Nat.le_succ F)) (Nat.succ_pos F)
  refine table_mono ht (Nat.le_add_right _ _) ?_
  have hd : distanceCost m D ≤ (D+2)^stratumPower F :=
    (Nat.pow_le_pow_left (by omega) _).trans (stratum_cost hm D).2
  have hp := padding stratumPower F D
  have hb : D+2+distanceCost m D+2 ≤ (D+2)^padded stratumPower F := by omega
  have hd' := (atom_degree signPower (F+1) (D+2+distanceCost m D)).trans (Nat.pow_le_pow_left hb _)
  rw [← pow_mul] at hd'
  exact (Nat.mul_le_mul (show 2 ≤ D+2 by omega) hd').trans
    ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)))

theorem effective_sign_family {L : Assignment} (h : ∀ m X F D, L m X F D → SignGraphs m X F D) :
    Extension.Effective L := by
  have hc : Extension.Charges L SignBlocks signCharge signCharge :=
    ⟨fun _ _ _ _ hx => (h _ _ _ _ hx).1,fun _ _ _ hx => (h _ _ _ _ hx).2.1.false.elim,
      fun _ _ _ _ hx hd => sign_charges.atom _ _ _ _ (h _ _ _ _ hx) hd⟩
  exact Extension.effective_of_strata sign_sources sign_projection_strata hc
    signPower_primrec .id stratumPower_primrec signCharge_primrec
    signPower_mono monotone_id stratumPower_mono signCharge_mono

theorem sign_extension : Extension.Effective SignGraphs := effective_sign_family fun _ _ _ _ h => h

/-- A triangular polynomial system with an open semialgebraic
restriction. Only the graph within that restriction is named. -/
inductive PolynomialGraphs : Assignment where
  | graph {p n F D : ℕ} {W : Set (RealSpace (p+n))} {g : RealSpace p → RealSpace n}
      (r : Fin n → Fin p → MvPolynomial (Fin (p+n)) ℝ) :
      p+n ≤ F → 0 < D → IsOpen W → Signs W D → (∀ i k, (r i k).totalDegree ≤ D) →
      (∀ x ∈ W, ContDiffAt ℝ 1 g (project (left p n) x)) →
      (∀ i x, x ∈ W → (∀ j ≤ i, project (right p n) x j = g (project (left p n) x) j) →
        ∀ v, fderiv ℝ (fun z => g z i) (project (left p n) x) v = ∑ k, MvPolynomial.eval x (r i k) * v k) →
      PolynomialGraphs (p+n) (W ∩ {x | project (right p n) x = g (project (left p n) x)}) F D

theorem polynomial_sign_graphs (m X F D) (h : PolynomialGraphs m X F D) : SignGraphs m X F D := by
  cases h with
  | @graph p n F D W g r hm hd ho hs hr hg he =>
    let q (i : Fin n) (x : RealSpace (p+n)) := linearForm p (fun k => MvPolynomial.eval x (r i k))
    have hq (i) : ContDiff ℝ 1 (q i) :=
      (linearForm p).contDiff.comp (contDiff_pi.mpr fun k =>
        (SmoothSA.smooth_polynomial (r i k)).of_le le_top)
    have h : Regular W g q := ⟨ho,hg,fun i _ _ => (hq i).contDiffAt,fun i x hx hi =>
      ContinuousLinearMap.ext fun v => (he i x hx hi v).trans (linearForm_apply _ _).symm⟩
    exact ⟨hm,hd,W,h.model,ho,hs,SignKernels.regular h r hr (fun _ _ _ _ => linearForm_apply _ _),
      by rw [h.model_locus]⟩

theorem polynomial_extension : Extension.Effective PolynomialGraphs :=
  effective_sign_family polynomial_sign_graphs

end
end SharpLN.Triangular
