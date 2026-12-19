module

public import PeriodGeometry.Cost
public import SharpLN.FormulaSigns

@[expose] public section

/-!
# Filling in a graph from a dense union of chart images

Taking the closure costs at most seven units of degree. Restriction
over the original domain removes any extraneous limit points there
might be at its boundary. No injectivity of the charts is required.
-/

noncomputable section

set_option autoImplicit false

open Set MvPolynomial SharpLN.LN SharpLN.Filtration SharpLN.Formula

namespace SharpPeriods.Boxes

variable {n v F D G E : ℕ}

private theorem near_iff (x : RealSpace n) (S : Set (RealSpace n)) :
    x ∈ closure S ↔ ∀ t : ℝ, 0 < t → ∃ y ∈ S, ∑ i, (x i - y i)^2 < t := by
  constructor
  · intro h t ht
    let W := {y : RealSpace n | ∑ i, (x i - y i)^2 < t}
    have ho : IsOpen W := isOpen_lt (by fun_prop) continuous_const
    have hw : x ∈ W := by simpa [W] using ht
    obtain ⟨y, hy, hs⟩ := mem_closure_iff.mp h W ho hw
    exact ⟨y, hs, hy⟩
  · intro h
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨y, hy, ht⟩ := h (ε^2) (sq_pos_of_pos hε)
    refine ⟨y, hy, (dist_pi_lt_iff hε).mpr fun i => ?_⟩
    have hi := (Finset.single_le_sum (fun j _ => sq_nonneg (x j - y j)) (Finset.mem_univ i)).trans_lt ht
    rw [Real.dist_eq, abs_lt]
    constructor <;> nlinarith

private def ballTest (n : ℕ) : RPoly (n+1+n) :=
  X ((Fin.last n).castAdd n) - ∑ i : Fin n, (X (i.castSucc.castAdd n) - X (i.natAdd (n+1)))^2

private theorem ball_degree (n : ℕ) : (ballTest n).totalDegree ≤ 2 := by
  refine (totalDegree_sub ..).trans (max_le (by simp) (totalDegree_finsetSum_le fun i _ => ?_))
  refine (totalDegree_pow ..).trans (Nat.mul_le_mul_left 2 (show _ ≤ 1 from ?_))
  exact (totalDegree_sub ..).trans (by simp)

/-- The radius test costs three. One quadratic ball test costs four. -/
theorem closure_cost {S : Set (RealSpace n)} (h : Psi n S F D) :
    Psi n (closure S) (F+n+2) (D+7) := by
  let W := back (Nat.le_add_left n (n+1)) ⁻¹' S ∩ {z | 0 < eval z (ballTest n)}
  let U := {x : RealSpace (n+1) | ∃ y, Fin.append x y ∈ W}
  let T := {x : RealSpace (n+1) | 0 < eval x (X (Fin.last n))}
  have hU : Psi (n+1) U (F+n+2) (D+4) := by
    have hn := psi_arity h
    have hd := ball_degree n
    exact project_app (((first_block h (n+1)).inter (positive_cost _)).enlarge (by omega) (by omega))
  have hT : Psi (n+1) T (n+2) 3 := by
    simpa only [totalDegree_X] using positive_cost (A := Leaves) (X (Fin.last n))
  have he : closure S = (existsLast (T ∩ Uᶜ))ᶜ := by
    ext x
    simp only [existsLast, mem_compl_iff, mem_inter_iff, mem_ofPred_eq, not_exists, not_and, not_not]
    simp only [near_iff, T, U, W, mem_inter_iff, mem_ofPred_eq, mem_preimage, back_app, ballTest, eval_sub, eval_X, map_sum,
      eval_pow, Fin.append_left, Fin.append_right, Fin.snoc_last, Fin.snoc_castSucc, sub_pos]
  rw [he]
  exact (existsLast_cost (hT.inter hU.compl)).compl.enlarge (by omega) (by omega)

/-- Values precede the slots, in the order required by §4.7. -/
def valueGraph (W : Set (RealSpace n)) (f : RealSpace n → RealSpace v) :
    Set (RealSpace (v+n)) :=
  {z | back (Nat.le_add_left n v) z ∈ W ∧
    front (Nat.le_add_right v n) z = f (back (Nat.le_add_left n v) z)}

@[simp] theorem mem_valueGraph {W : Set (RealSpace n)} {f : RealSpace n → RealSpace v}
    (y : RealSpace v) (x : RealSpace n) : Fin.append y x ∈ valueGraph W f ↔ x ∈ W ∧ y = f x := by
  simp only [valueGraph, mem_ofPred_eq, back_app, front_app]

/-- Only the projection of the known part of the graph needs to be dense. -/
theorem valueGraph_eq {W : Set (RealSpace n)} {f : RealSpace n → RealSpace v}
    {S : Set (RealSpace (v+n))} (hf : ContinuousOn f W) (hs : S ⊆ valueGraph W f)
    (hd : W ⊆ closure (back (Nat.le_add_left n v) '' S)) :
    valueGraph W f = closure S ∩ back (Nat.le_add_left n v) ⁻¹' W := by
  let B := back (Nat.le_add_left n v)
  let T := front (Nat.le_add_right v n)
  have hb : Continuous B := continuous_pi fun _ => continuous_apply _
  have ht : Continuous T := continuous_pi fun _ => continuous_apply _
  let g := fun x => Fin.append (f x) x
  have hg : ContinuousOn g W := by
    apply continuousOn_pi.mpr
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [g] using (continuousOn_pi.mp hf j)
    · simpa [g] using (continuous_apply j).continuousOn (s := W)
  have hmap : MapsTo g (B '' S) S := by
    rintro _ ⟨z, hz, rfl⟩
    have he : g (B z) = z := by
      change Fin.append (f _) _ = z
      rw [← (hs hz).2, app_sides]
    rwa [he]
  have hsub : B '' S ⊆ W := by rintro _ ⟨z, hz, rfl⟩; exact (hs hz).1
  ext z
  constructor
  · rintro ⟨hz, he⟩
    refine ⟨?_, hz⟩
    have h := ((hg (B z) hz).mono hsub).mem_closure (hd hz) hmap
    simpa only [g, B, ← he, app_sides] using h
  · rintro ⟨hz, hw⟩
    have hc : ContinuousWithinAt (fun u => T u - f (B u)) S z :=
      ht.continuousWithinAt.sub ((hf _ hw).comp hb.continuousWithinAt (fun _ hu => (hs hu).1))
    have he : T z - f (B z) = 0 :=
      hc.eq_const_of_mem_closure hz fun _ hu => sub_eq_zero.mpr (hs hu).2
    exact ⟨hw, sub_eq_zero.mp he⟩

theorem dense_graph_cost {W : Set (RealSpace n)} {f : RealSpace n → RealSpace v}
    {S : Set (RealSpace (v+n))} (hf : ContinuousOn f W) (hs : S ⊆ valueGraph W f)
    (hd : W ⊆ closure (back (Nat.le_add_left n v) '' S)) (hc : Psi (v+n) S F D)
    (hw : Psi n W G E) :
    Psi (v+n) (valueGraph W f) (max (F+(v+n)+2) (G+v)) (D+7+E) := by
  rw [valueGraph_eq hf hs hd]
  exact (closure_cost hc).inter (first_block hw v)

end SharpPeriods.Boxes
