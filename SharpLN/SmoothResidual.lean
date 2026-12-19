module

public import SharpLN.SmoothForward
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Baire.Lemmas

@[expose] public section

/-!
# Generic membership in projected sign conditions

A smooth sign cover is a finite union of locally closed
pieces. Membership in a sign condition and in its closure
therefore agree on a residual set. This applies also to
linear projections by quantifier elimination.
-/

namespace SharpLN.SmoothSA

open Filter Set Function FiberDescent
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {m k : ℕ} {a : ℕ → ℕ} {S : Set (Space m)}

theorem SA.patches (hs : SA (· ∈ S)) (ha : SmoothCover a) :
    ∃ D n, ∃ c : Fin n → Patch m D, S = ⋃ i, (c i).source := by
  obtain ⟨d,hd⟩ := hs
  obtain ⟨n,_,c,hc⟩ := ha m d S hd
  exact ⟨_,n,c,hc⟩

theorem SA.residual_closure (hs : SA (· ∈ S)) (ha : SmoothCover a) :
    ∀ᵇ x, x ∈ closure S → x ∈ S := by
  obtain ⟨D,n,c,hc⟩ := hs.patches ha
  have h (i) := eventuallyEqSet_iff.mp (closure_residualEq (c i).locClosed)
  rw [hc,closure_iUnion_of_finite]
  filter_upwards [eventually_all.mpr h] with x hx hx'
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
  exact mem_iUnion_of_mem i ((hx i).mp hi)

theorem SA.residual_avoid (hs : SA (· ∈ S)) (ha : SmoothCover a) (h : interior S = ∅) :
    ∀ᵇ x, x ∉ S := by
  have h' : SA (· ∈ Sᶜ) := hs.not
  filter_upwards [h'.residual_closure ha] with x hx
  apply hx
  rw [closure_compl,h]
  simp

theorem exprs_linear (L : Space m →L[ℝ] Space k) : Exprs L := by
  intro i
  have h : Expr (fun x : Space m => ∑ j, x j * L (Pi.single j 1) i) :=
    Expr.sum fun j => (Expr.var j).mul (Expr.const _)
  convert h using 1
  funext x
  have he : x = ∑ j, x j • Pi.single j 1 := by
    simp only [← Pi.single_smul,smul_eq_mul,mul_one,Finset.univ_sum_single]
  conv_lhs => arg 2; rw [he]
  simp [map_sum,map_smul,Finset.sum_apply]

theorem Exprs.eq {σ τ : Type} [Fintype τ] {u v : (σ → ℝ) → τ → ℝ} (hu : Exprs u) (hv : Exprs v) :
    SA (fun x => u x = v x) := (SA.all fun j => (hu j).eq (hv j)).congr fun _ => funext_iff.symm

theorem SA.image_exprs (hs : SA (· ∈ S)) (hq : QE) {f : Space m → Space k} (hf : Exprs f) :
    SA (· ∈ f '' S) := by
  apply hq.ex
  exact (hs.subst exprs_right).and ((hf.comp exprs_right).eq exprs_left)

theorem SA.ball (x : Space m) {r : ℝ} (hr : 0 < r) : SA (· ∈ Metric.ball x r) := by
  have h (i : Fin m) : SA (fun y : Space m => dist (y i) (x i) < r) := by
    simpa [Real.dist_eq] using ((Expr.const r).leAbs ((Expr.var i).sub (Expr.const (x i)))).not
  exact (SA.all h).congr fun _ => (dist_pi_lt_iff hr).symm

end
end SharpLN.SmoothSA
