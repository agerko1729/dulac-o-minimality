module

public import PeriodStokes.Quadratic
public import PeriodCycles.Maps

@[expose] public section

/-!
# A graph budget independent of the amount of regularization
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

open Boxes

namespace Regularize

variable {n m d : ℕ} {g : RealSpace n → RealSpace m}

def innerCost (n m d : ℕ) := Tests.projectCost (n+m+n+(n+m)) (d+2)
def outerCost (n m d : ℕ) := Tests.projectCost (n+m+n) (n+1+innerCost n m d)
def budget (n m d : ℕ) := m*(outerCost n m d+outerCost n m d)

def test (R : ℝ → ℝ → Prop) (g : RealSpace n → RealSpace m) (t : ℝ) (i : Fin m)
    (p : RealSpace (n+m+n)) : Prop :=
  ∃ y ∈ simplex n, R (cost t (initial (initial p)) (suffix p) y (g y i)) (suffix (initial p) i)

theorem test_signs {R : ℝ → ℝ → Prop}
    (hR : ∀ {k : ℕ} {a b : RealSpace k → ℝ}, Rep a 2 → Rep b 2 → Signs {p | R (a p) (b p)} 2)
    (hg : Signs (mapGraph (simplex n) g) d) (t : ℝ) (i : Fin m) :
    Signs {p | test R g t i p} (innerCost n m d) := by
  let H := Copy.left (n+m+n) (n+m)
  let P := (Copy.left (n+m) n).comp H
  let V := Copy.right (n+m+n) (n+m)
  have hc := cost_rep t i ((Copy.left n m).comp P) ((Copy.right (n+m) n).comp H)
    ((Copy.left n m).comp V) ((Copy.right n m).comp V)
  have hu := (Rep.coordinate ((Copy.right n m).comp P) i).mono (by decide : 1 ≤ 2)
  let A : Set (RealSpace (n+m+n+(n+m))) := {q | suffix q ∈ mapGraph (simplex n) g ∧
    R (cost t (initial (initial (initial q))) (suffix (initial q)) (initial (suffix q))
      (suffix (suffix q) i)) (suffix (initial (initial q)) i)}
  have ha : Signs A (d+2) := (Tests.pull hg V).inter (hR hc hu)
  have he : {p | test R g t i p} = {p | ∃ w : RealSpace (n+m), Fin.append p w ∈ A} := by
    ext p
    simp only [test,A,mem_ofPred_eq,initial_append,suffix_append]
    constructor
    · rintro ⟨y,hy,hr⟩
      exact ⟨Fin.append y (g y),mem_mapGraph.mpr ⟨hy,rfl⟩,by simpa using hr⟩
    · rintro ⟨w,hw,hr⟩
      exact ⟨initial w,hw.1,by rwa [hw.2] at hr⟩
  rw [he]
  exact Tests.exBlock ha

theorem coordinate_signs (hg : Signs (mapGraph (simplex n) g) d) (h : ContinuousOn g (simplex n))
    (t : ℝ) (i : Fin m) :
    Signs {p : RealSpace (n+m) | suffix p i = map h t (initial p) i}
      (outerCost n m d + outerCost n m d) := by
  have h₁ := test_signs (R := (· < ·)) (fun ha hb => Tests.lt ha hb (by decide)) hg t i
  have h₂ := test_signs (R := (· ≤ ·)) (fun ha hb => Tests.le ha hb (by decide)) hg t i
  have hz : Signs {p : RealSpace (n+m+n) | suffix p ∈ simplex n} (n+1) :=
    Tests.pull (Polynomial.simplex_signs n) (Copy.right (n+m) n)
  have hl := Tests.exBlock (hz.inter (Tests.compl h₁))
  have hu := Tests.allBlock (Tests.implies hz h₂)
  simpa only [← ofPred_and,mem_inter_iff,mem_compl_iff,mem_ofPred_eq,test,initial_append,suffix_append,
    not_exists,not_and,not_lt,← criterion h,outerCost] using hl.inter hu

theorem signs (hg : Signs (mapGraph (simplex n) g) d) (h : ContinuousOn g (simplex n)) (t : ℝ) :
    Signs (mapGraph univ (map h t)) (budget n m d) := by
  have he : mapGraph univ (map h t) = {p | ∀ i, suffix p i = map h t (initial p) i} := by
    ext; simp [mapGraph,funext_iff]
  rw [he]
  simpa only [budget,Fintype.card_fin] using Tests.all (coordinate_signs hg h t)

end Regularize

end SharpPeriods.Stokes
