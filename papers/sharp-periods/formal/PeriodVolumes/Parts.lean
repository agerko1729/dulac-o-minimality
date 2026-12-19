module

public import PeriodVolumes.Strict
public import PeriodVolumes.Signs

@[expose] public section

/-!
# Semialgebraic input for the positive and negative subgraph volumes

One existential variable recovers the value of the integrand from
its graph. The radius multiplies each integration coordinate and
the height of the subgraph. These substitutions are quadratic.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Volumes

open SharpLN.LN Set MeasureTheory Boxes SharpLN.Formula MvPolynomial SharpLN.Delineation

variable {k m D : ℕ}

def scaling (S : RealSpace k → Set (RealSpace m)) : Set (RealSpace (k+1+m)) :=
  {z | let a := front (Nat.le_add_right (k+1) m) z
       a (Fin.last k) • back (Nat.le_add_left m (k+1)) z ∈ S (Fin.init a)}

theorem bounded_eq (S : RealSpace k → Set (RealSpace m)) :
    boundedVolume S = realVolume (boundedFamily (scaling S)) := by
  funext t
  have he : scaled (S (Fin.init t)) (t (Fin.last k)) = boundedFamily (scaling S) t := by
    ext; simp [boundedFamily, scaled, scaling]
  rw [boundedVolume,he]
  rfl

variable (A : RealSpace k → Set (RealSpace m)) (w : RealSpace k → RealSpace m → ℝ)

def familyGraph : Set (RealSpace (k+(m+1))) :=
  {z | let t := front (Nat.le_add_right k (m+1)) z
       back (Nat.le_add_left (m+1) k) z ∈ graph (A t) (w t)}

@[simp] theorem mem_familyGraph (t : RealSpace k) (x : RealSpace (m+1)) :
    Fin.append t x ∈ familyGraph A w ↔ x ∈ graph (A t) (w t) := by
  simp [familyGraph]

theorem family_measurable (h : MeasurableSet (familyGraph A w)) (t : RealSpace k) :
    MeasurableSet (graph (A t) (w t)) := by
  have he : graph (A t) (w t) = Fin.append t ⁻¹' familyGraph A w := by ext; simp
  rw [he]
  exact h.preimage (continuous_fiber t).measurable

def part (c : ℝ) (t : RealSpace k) := subgraph (A t) (fun x => c*w t x)

@[simp] theorem part_one : part A w 1 = positivePart A w := by
  unfold part positivePart
  simp only [one_mul]

@[simp] theorem part_neg_one : part A w (-1) = negativePart A w := by
  unfold part negativePart
  simp only [neg_one_mul]
  rfl

/-- Upper bound on the number and degree of tests after taking a subgraph. -/
def partBudget (k m D : ℕ) := 2*price (k+1+(m+1)+1) (D*2+4)

theorem part_signs (c : ℝ) (h : Signs (familyGraph A w) D) :
    Signs (scaling (part A w c)) (partBudget k m D) := by
  let n := k+1+(m+1)
  let a (z : RealSpace n) := front (Nat.le_add_right (k+1) (m+1)) z
  let x (z : RealSpace n) := back (Nat.le_add_left (m+1) (k+1)) z
  let r := ((Fin.last k).castAdd (m+1)).castSucc
  let t := (rightIndex (Nat.le_add_left (m+1) (k+1)) (Fin.last m)).castSucc
  let y := Fin.last n
  let u (z : RealSpace (n+1)) := Fin.init (a (Fin.init z))
  let v (z : RealSpace (n+1)) := Fin.init (x (Fin.init z))
  have hu : Copy u := ((Copy.init k).comp (Copy.left _ _)).comp (Copy.init n)
  have hv : Copy v := ((Copy.init m).comp (Copy.right _ _)).comp (Copy.init n)
  let p (z : RealSpace (n+1)) := Fin.append (u z) (Fin.snoc (z r • v z) (z y))
  have hp : PolyMap p 2 := (hu.poly (by omega)).append ((hv.scale r).snoc y (by omega))
  let q : RPoly (n+1) := X r * X t
  let b : RPoly (n+1) := C c * X y - q
  have hq : q.totalDegree ≤ 2 := (totalDegree_mul ..).trans (by simp)
  have hb : b.totalDegree ≤ 2 :=
    (totalDegree_sub ..).trans (max_le ((totalDegree_mul ..).trans (by simp)) hq)
  let T := p ⁻¹' familyGraph A w ∩ (strictTest q ∩ strictTest b)
  have hT : Signs T (D*2+4) :=
    (h.pull hp (by omega)).inter ((Signs.strict hq (by omega)).inter (Signs.strict hb (by omega)))
  have he : scaling (part A w c) = existsLast T := by
    ext z
    have hr (l : ℝ) : (Fin.snoc z l : RealSpace (n+1)) r = a z (Fin.last k) := by simp only [r, Fin.snoc_castSucc]; rfl
    have ht (l : ℝ) : (Fin.snoc z l : RealSpace (n+1)) t = x z (Fin.last m) := by simp only [t, Fin.snoc_castSucc]; rfl
    have hx : Fin.init (a z (Fin.last k) • x z) = a z (Fin.last k) • Fin.init (x z) := rfl
    change (a z (Fin.last k) • x z ∈ part A w c (Fin.init (a z))) ↔ ∃ l, Fin.snoc z l ∈ T
    simp only [T,p,u,v,mem_inter_iff,mem_preimage,mem_familyGraph,mem_graph,Fin.init_snoc,
      strictTest,b,q,mem_ofPred_eq,eval_mul,eval_sub,eval_C,eval_X,sub_pos,y,Fin.snoc_last,hr,ht,
      part,subgraph,hx,Pi.smul_apply,smul_eq_mul]
    simp [and_assoc,and_comm]
  rw [he]
  exact hT.project

end SharpPeriods.Volumes
