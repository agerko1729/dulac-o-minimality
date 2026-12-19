module

public import PeriodVolumes.Logic
public import PeriodVolumes.Measure

@[expose] public section

/-!
# The cost of the convergence locus and the finite volume

Only the graph on positive radii is needed. Both the upper-bound
and leastness tests are quantified formulas.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Volumes

open SharpLN.LN Set MeasureTheory SharpLN.Filtration SharpLN.Formula Boxes MvPolynomial

variable {k m F D : ℕ} (S : RealSpace k → Set (RealSpace m))

def finiteLocus : Set (RealSpace k) := {t | volume (S t) ≠ ⊤}

def realVolume (t : RealSpace k) := (volume (S t)).toReal

def boundedVolume (z : RealSpace (k+1)) :=
  (volume (scaled (S (Fin.init z)) (z (Fin.last k)))).toReal

def radii (k : ℕ) : Set (RealSpace (k+1)) := {z | 0 < z (Fin.last k)}

def upperGraph : Set (RealSpace (k+1)) := {z | Upper (S (Fin.init z)) (z (Fin.last k))}

private theorem power_test {n : ℕ} (i j l : Fin n) (m : ℕ) :
    Psi n {x | x l < x i^m*x j} (n+1) (m+3) := by
  have hd : (X i^m*X j-X l : RPoly n).totalDegree ≤ m+1 := by
    refine (totalDegree_sub ..).trans (max_le ?_ (by simp))
    refine (totalDegree_mul ..).trans (Nat.add_le_add ?_ (by simp))
    exact (totalDegree_pow ..).trans (by simp)
  simpa only [eval_pow, eval_X, eval_mul, eval_sub, sub_pos] using positive hd

theorem upper_cost (h : Psi (k+2) (graph (radii k) (boundedVolume S)) F D) :
    Psi (k+1) (upperGraph S) (F+k+4) (D+m+5) := by
  let a := (Fin.last k).castSucc.castSucc
  let r := (Fin.last (k+1)).castSucc
  let y := Fin.last (k+2)
  let p (z : RealSpace (k+3)) : RealSpace (k+1) :=
    Fin.snoc (Fin.init (Fin.init (Fin.init z))) (z r)
  have hp : Copy p := (((Copy.init k).comp (Copy.init (k+1))).comp (Copy.init (k+2))).snoc r
  let T := {z | p z ∈ radii k ∧ z y = boundedVolume S (p z)} ∩
    {z : RealSpace (k+3) | z a < z r^m*z y}
  have he : upperGraph S = (existsLast (existsLast T))ᶜ := by
    ext z
    simp [upperGraph, Upper, existsLast, T, p, r, y, a, boundedVolume, radii]
  have ht : Psi (k+3) T (F+k+4) (D+m+5) :=
    ((graph_copy h hp y).inter (power_test r y a m)).enlarge (by omega) (by omega)
  rw [he]
  exact (existsLast_cost (existsLast_cost ht)).compl

theorem least_cost (h : Psi (k+1) (upperGraph S) F D) :
    Psi (k+1) (graph (finiteLocus S) (realVolume S)) (F+k+3) (2*D+5) := by
  let a := (Fin.last k).castSucc
  let b := Fin.last (k+1)
  let p (z : RealSpace (k+2)) : RealSpace (k+1) := Fin.snoc (Fin.init (Fin.init z)) (z b)
  have hp : Copy p := ((Copy.init k).comp (Copy.init (k+1))).snoc b
  let T := p ⁻¹' upperGraph S ∩ {z : RealSpace (k+2) | z b < z a}
  have he : graph (finiteLocus S) (realVolume S) = upperGraph S ∩ (existsLast T)ᶜ := by
    ext z
    simp only [graph, finiteLocus, realVolume, upperGraph, existsLast, T, p, b, a,
      mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_preimage, Fin.init_snoc, Fin.snoc_last,
      Fin.snoc_castSucc, not_exists, not_and, not_lt]
    exact (least_iff _ _).symm
  have ht : Psi (k+2) T (F+k+3) (D+5) := ((hp.cost h).inter (lt_var b a)).enlarge (by omega) (by omega)
  rw [he]
  exact (h.inter (existsLast_cost ht).compl).enlarge (by omega) (by omega)

/-- A bounded-volume estimate extends to all parameters of finite
volume. The same constants bound the convergence locus. -/
theorem improper_cost (h : Psi (k+2) (graph (radii k) (boundedVolume S)) F D) :
    Psi (k+1) (graph (finiteLocus S) (realVolume S)) (F+2*k+7) (2*(D+m)+15) ∧
    Psi k (finiteLocus S) (F+2*k+7) (2*(D+m)+15) := by
  have hg : Psi (k+1) (graph (finiteLocus S) (realVolume S)) (F+2*k+7) (2*(D+m)+15) :=
    (least_cost S (upper_cost S h)).enlarge (by omega) (by omega)
  exact ⟨hg, graph_domain hg⟩

end SharpPeriods.Volumes
