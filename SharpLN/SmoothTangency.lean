module

public import SharpLN.SmoothTangent
public import SharpLN.SmoothLabels
public import SharpLN.SmoothDescentCosts

@[expose] public section

/-!
# Descent for a polynomial tangency test

On a regular implicit piece, tangency of the field is
tested by differentiating the defining equations once.
Full-dimensional subpieces of the tangent locus keep
all tangent directions. Every further refinement can
therefore be charged to a strict drop in dimension.
-/

namespace SharpLN.SmoothSA

open Set Ordinary FiberDescent

noncomputable section

set_option autoImplicit false

variable {m D N : ℕ} (V : PolyField (Fin m)) (S : Patch m D)

def Patch.condition := {x | ∀ i, MvPolynomial.eval x (PathPolynomial.diff V (S.polys i)) = 0}

theorem Patch.condition_closed : IsClosed (S.condition V) := by
  unfold condition
  rw [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_eq (smooth_polynomial _).continuous continuous_const

theorem Patch.condition_iff (x : Space m) : x ∈ S.condition V ↔ value V x ∈ S.plane x := by
  change _ ↔ fderiv ℝ (equations S.polys) x (value V x) = 0
  rw [funext_iff]
  exact forall_congr' fun i => by
    rw [deriv_equations, Pi.zero_apply]
    exact iff_of_eq (congrArg (fun t => t = 0) (gradient_diff V (S.polys i) x).symm)

theorem Patch.off_label : Labeled V (S.source ∩ (S.condition V)ᶜ) N := by
  refine Labeled.transverse (S.locClosed.inter (S.condition_closed V).isOpen_compl.isLocallyClosed) ?_
  intro x hx ht
  apply hx.2
  apply (S.condition_iff V x).mpr
  apply (S.tangent_iff hx.1).mp
  exact fun f hf he => ht f hf fun y hy => he y hy.1

theorem Patch.equally_tangent {d : ℕ} (T : Patch m d) (h : T.source ⊆ S.source ∩ S.condition V)
    (hr : T.r ≤ S.r) : Labeled V T.source d := by
  refine Labeled.tangent T.locClosed T.cost fun x hx => ?_
  have he : T.plane x = S.plane x := by
    apply Submodule.eq_of_le_of_finrank_le (T.plane_mono S (h.trans inter_subset_left) hx)
    have := T.dim hx
    have := S.dim (h hx).1
    omega
  rw [T.tangent_iff hx, he, ← S.condition_iff]
  exact (h hx).2

variable {V} {a : ℕ → ℕ} (h : SmoothCover a)

include h in
theorem descent (k : ℕ) (hm : m ≤ N) (hd : D ≤ N) (hV : ∀ j, (V j).totalDegree ≤ N)
    (hk : m < S.r+k) : Labeled V S.source (tree a k N) := by
  induction k generalizing D N with
  | zero =>
    exact Labeled.transverse S.locClosed fun _ hx _ => by have := S.dim hx; omega
  | succ k ih =>
    by_cases hr : S.r ≤ m
    swap
    · exact Labeled.transverse S.locClosed fun _ hx _ => by have := S.dim hx; omega
    let X := S.source ∩ S.condition V
    have hx : SignBudget id X (4*N) := by
      have hi (i) : (PathPolynomial.diff V (S.polys i)).totalDegree ≤ D+N :=
        (PathPolynomial.diff_degree V N hV _).trans (Nat.add_le_add_right (S.degree i) _)
      refine budget_mono (budget_inter S.cost (budget_zero _ hi)) ?_
      rw [Fintype.card_fin]
      omega
    obtain ⟨n,hn,c,hc⟩ := h m (4*N) X hx
    let d := grow a N
    have hg : N ≤ d := grow_up a N
    have hp : (4*N+2)^a m ≤ d := grow_covers a hm
    have ht (i : Fin n) : Labeled V (c i).source (tree a k d) := by
      have hs : (c i).source ⊆ X := hc.symm ▸ subset_iUnion (fun i => (c i).source) i
      by_cases he : (c i).r ≤ S.r
      · exact (S.equally_tangent V _ hs he).mono (hp.trans (le_tree _ _ _))
      · exact ih _ (hm.trans hg) hp (fun i => (hV i).trans hg) (by omega)
    have ht' : Labeled V X (d * tree a k d) := by
      rw [hc]
      exact (Labeled.combine _ ht).mono (Nat.mul_le_mul_right _ (by simpa using hn.trans hp))
    have he : X ∪ (S.source ∩ (S.condition V)ᶜ) = S.source := by
      unfold X
      rw [← inter_union_distrib_left, union_compl_self, inter_univ]
    have hh := (ht'.union (S.off_label V)).mono (tree_next a k N)
    rwa [he] at hh

def labelCost (a : ℕ → ℕ) (N : ℕ) := grow a N * tree a (N+1) (grow a N)

theorem labelCost_primrec {a : ℕ → ℕ} (ha : Primrec a) : Primrec (labelCost a) :=
  Primrec.nat_mul.comp (grow_primrec ha) ((tree_primrec ha).comp .succ (grow_primrec ha))

include h in
theorem labeled_of_smooth {Z : Set (Space m)} (hm : m ≤ N) (hV : ∀ i, (V i).totalDegree ≤ N)
    (hz : SignBudget id Z N) : Labeled V Z (labelCost a N) := by
  obtain ⟨n,hn,c,hc⟩ := h m (4*N) Z (budget_mono hz (by omega))
  have hp := grow_covers a hm
  have hd (i : Fin n) : Labeled V (c i).source (tree a (N+1) (grow a N)) :=
    descent (c i) h (N+1) (hm.trans (grow_up _ _)) hp (fun j => (hV j).trans (grow_up _ _)) (by omega)
  rw [hc]
  exact (Labeled.combine _ hd).mono (Nat.mul_le_mul_right _ (by simpa using hn.trans hp))

end
end SharpLN.SmoothSA
