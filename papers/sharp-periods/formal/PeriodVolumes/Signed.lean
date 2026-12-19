module

public import PeriodVolumes.Subgraphs
public import PeriodVolumes.Improper

@[expose] public section

/-!
# Signed integration in the analytic filtration

The positive and negative subgraph volumes need only be
available over their respective loci of finiteness.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Volumes

open SharpLN.LN Set MeasureTheory SharpLN.Filtration SharpLN.Formula Boxes MvPolynomial

variable {k n F D G E : ℕ} {S T : Set (RealSpace k)} {f g : RealSpace k → ℝ}

private theorem affine_cost (i j l : Fin n) (a b : ℝ) :
    Psi n {x | x l = a*x i + b*x j} n 1 := by
  let p : RPoly n := X l - (C a*X i + C b*X j)
  have hp : p.totalDegree ≤ 1 := by
    refine (totalDegree_sub ..).trans (max_le (by simp) ((totalDegree_add ..).trans (max_le ?_ ?_)))
    all_goals exact (totalDegree_mul ..).trans (by simp)
  have he : {x : RealSpace n | x l = a*x i + b*x j} = zeros p := by
    ext z; simp [zeros,p,sub_eq_zero]
  rw [he]
  exact (Cost.poly p).enlarge le_rfl hp

theorem combine_cost (hf : Psi (k+1) (graph S f) F D) (hg : Psi (k+1) (graph T g) G E)
    (a b : ℝ) :
    Psi (k+1) (graph (S ∩ T) (fun x => a*f x + b*g x)) (max F G+k+3) (D+E+5) := by
  let l := (Fin.last k).castSucc.castSucc
  let i := (Fin.last (k+1)).castSucc
  let j := Fin.last (k+2)
  let p (z : RealSpace (k+3)) := Fin.init (Fin.init (Fin.init z))
  have hp : Copy p := ((Copy.init k).comp (Copy.init (k+1))).comp (Copy.init (k+2))
  let W := {z | p z ∈ S ∧ z i = f (p z)} ∩ {z | p z ∈ T ∧ z j = g (p z)} ∩
    {z : RealSpace (k+3) | z l = a*z i + b*z j}
  have he : graph (S ∩ T) (fun x => a*f x + b*g x) = existsLast (existsLast W) := by
    ext z
    simp [graph, existsLast, W, p, l, i, j, and_assoc, and_left_comm, and_comm]
  have hw := ((graph_copy hf hp i).inter (graph_copy hg hp j)).inter (affine_cost i j l a b)
  rw [he]
  exact (existsLast_cost (existsLast_cost hw)).enlarge (by omega) (by omega)

variable {m : ℕ} (A : RealSpace k → Set (RealSpace m)) (w : RealSpace k → RealSpace m → ℝ)

def convergence : Set (RealSpace k) := {t | IntegrableOn (w t) (A t)}

def value (t : RealSpace k) := ∫ x in A t, w t x

def positivePart (t : RealSpace k) := subgraph (A t) (w t)

def negativePart (t : RealSpace k) := subgraph (A t) (-w t)

theorem parts_eq (h : ∀ t, MeasurableSet (graph (A t) (w t))) :
    graph (convergence A w) (value A w) =
      graph (finiteLocus (positivePart A w) ∩ finiteLocus (negativePart A w))
        (fun t => 1*realVolume (positivePart A w) t + (-1)*realVolume (negativePart A w) t) := by
  ext z
  let t := Fin.init z
  obtain ⟨hs,hf⟩ := measurable_of_graph (h t)
  change (IntegrableOn (w t) (A t) ∧ z (Fin.last k) = value A w t) ↔
    ((volume (subgraph (A t) (w t)) ≠ ⊤ ∧ volume (subgraph (A t) (-w t)) ≠ ⊤) ∧ _)
  rw [← integrableOn_iff hs hf]
  refine and_congr_right fun h => ?_
  unfold value
  rw [integral_as_volumes hs hf h]
  simp only [one_mul,neg_one_mul,sub_eq_add_neg,realVolume,positivePart,negativePart,t]

theorem signed_cost (h : ∀ t, MeasurableSet (graph (A t) (w t)))
    (hp : Psi (k+1) (graph (finiteLocus (positivePart A w)) (realVolume (positivePart A w))) F D)
    (hn : Psi (k+1) (graph (finiteLocus (negativePart A w)) (realVolume (negativePart A w))) G E) :
    Psi (k+1) (graph (convergence A w) (value A w)) (max F G+k+3) (D+E+5) ∧
    Psi k (convergence A w) (max F G+k+3) (D+E+5) := by
  have hh := combine_cost hp hn 1 (-1)
  rw [← parts_eq A w h] at hh
  exact ⟨hh,graph_domain hh⟩

/-- This reduction also works with no integration variables. -/
theorem integral_cost (h : ∀ t, MeasurableSet (graph (A t) (w t)))
    (hp : Psi (k+2) (graph (radii k) (boundedVolume (positivePart A w))) F D)
    (hn : Psi (k+2) (graph (radii k) (boundedVolume (negativePart A w))) F D) :
    Psi (k+1) (graph (convergence A w) (value A w)) (F+3*k+10) (4*(D+m)+39) ∧
    Psi k (convergence A w) (F+3*k+10) (4*(D+m)+39) := by
  have hh := (signed_cost A w h (improper_cost _ hp).1 (improper_cost _ hn).1).1
  have hf : Psi (k+1) (graph (convergence A w) (value A w)) (F+3*k+10) (4*(D+m)+39) :=
    hh.enlarge (by omega) (by omega)
  exact ⟨hf,graph_domain hf⟩

end SharpPeriods.Volumes
