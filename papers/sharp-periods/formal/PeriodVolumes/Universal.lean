module

public import PeriodVolumes.Substitute
public import PeriodVolumes.Reduction

@[expose] public section

/-!
# The universal weighted input for semialgebraic integrals

A single family in the full coefficient space suffices. Labels
unused by a strict sign region are filled with the constant one.
Only the weighted family on the admissible part of a dense locus
enters the bound.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Volumes

open SharpLN.LN Set MeasureTheory Boxes Connection MvPolynomial SharpLN.Delineation

variable {k m d l F D E : ℕ}

def WeightedEstimate (m d l F D : ℕ) : Prop :=
  ∃ G : Set (Arrangement m d l), Dense G ∧ Psi (arity m d l+1) (weightedGraph G) F D

def labelDegree (E : ℕ) := (E+1)*(E+2)

def ballPoly (k m : ℕ) : RPoly (k+m) := 1 - ∑ i : Fin m, X (Fin.natAdd k i)^2

theorem ball_degree (k m : ℕ) : (ballPoly k m).totalDegree ≤ 2 :=
  (totalDegree_sub ..).trans (max_le (by simp) (totalDegree_finsetSum_le fun _ _ => by simp))

theorem ball_eval (t : RealSpace k) (x : RealSpace m) :
    eval (Fin.append t x) (ballPoly k m) = 1 - square x := by
  simp only [ballPoly,square,eval_sub,map_one,map_sum,eval_pow,eval_X,Fin.append_right]

def paddedList (L : Finset (RPoly (k+m))) (E : ℕ) (i : Fin E) : RPoly (k+m) :=
  if h : i.val < Fintype.card L then ((Fintype.equivFin L).symm ⟨i.val,h⟩).val else 1

theorem padded_degree {L : Finset (RPoly (k+m))} (h : ListBound L E) (i : Fin E) :
    (paddedList L E i).totalDegree ≤ E := by
  unfold paddedList
  split
  · exact h.degree _ (Subtype.property _)
  · simp

theorem padded_positive {L : Finset (RPoly (k+m))} (h : ListBound L E) (z : RealSpace (k+m)) :
    (∀ i, 0 < eval z (paddedList L E i)) ↔ ∀ p ∈ L, 0 < eval z p := by
  constructor
  · intro hx p hp
    let i := Fintype.equivFin L ⟨p,hp⟩
    have hh : Fintype.card L ≤ E := by simpa using h.card
    have he : paddedList L E (i.castLE hh) = p := by
      unfold paddedList
      have hij : (i.castLE hh).val < Fintype.card L := i.isLt
      rw [dite_eq_left hij]
      change ((Fintype.equivFin L).symm ((Fintype.equivFin L) ⟨p,hp⟩)).val = p
      simp
    rw [← he]
    exact hx _
  · intro hx i
    unfold paddedList
    split
    · exact hx _ (Subtype.property _)
    · simp

def tests (L : Finset (RPoly (k+m))) (E : ℕ) : Fin (E+1) → RPoly (k+m) :=
  Fin.cons (ballPoly k m) (paddedList L E)

def target (L : Finset (RPoly (k+m))) (E : ℕ) : Fin (E+2) → RPoly (k+m) :=
  Fin.snoc (tests L E) (∏ i, tests L E i)

theorem target_degree {L : Finset (RPoly (k+m))} (h : ListBound L E) :
    ∀ i, (target L E i).totalDegree ≤ labelDegree E := by
  have hd : ∀ i, (tests L E i).totalDegree ≤ E+2 := by
    refine Fin.cases ?_ (fun i => ?_)
    · simpa only [tests,Fin.cons_zero] using (ball_degree k m).trans (Nat.le_add_left 2 E)
    · simpa only [tests,Fin.cons_succ] using (padded_degree h i).trans (Nat.le_add_right E 2)
  refine Fin.lastCases ?_ (fun i => ?_)
  · simp only [target,Fin.snoc_last]
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa [labelDegree] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd i)
  · simp only [target,Fin.snoc_castSucc]
    exact (hd i).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos E))

theorem fits_target {L : Finset (RPoly (k+m))} (h : ListBound L E)
    (t : RealSpace k) (s : Arrangement m d E) (hs : Fits (target L E) t s) :
    (∀ x, roof s x = product (labels s) x) ∧
    (∀ x ∈ sphereTwo m, labels s 0 x < 0) ∧ active (labels s) = strictRegion L t := by
  have he (i : Fin (E+1)) (x) : labels s i x = eval (Fin.append t x) (tests L E i) := by
    simpa only [labels,target,Fin.snoc_castSucc] using hs x i.castSucc
  have hz (x) : labels s 0 x = 1 - square x := by rw [he, tests,Fin.cons_zero,ball_eval]
  refine ⟨?_,?_,?_⟩
  · intro x
    simpa only [roof,product,he,target,Fin.snoc_last,map_prod] using hs x (Fin.last (E+1))
  · intro x hx
    change square x = 4 at hx
    rw [hz,hx]
    norm_num
  · ext x
    have hh : (∀ i, 0 < labels s i x) ↔ x ∈ strictRegion L t := by
      rw [Fin.forall_fin_succ,hz]
      simp only [he,tests,Fin.cons_succ,padded_positive h,strictRegion,unit,mem_ofPred_eq,sub_pos]
    exact ⟨fun hx => hh.mp hx.2,fun hx => ⟨lt_trans (show square x < 1 from hx.1) (by norm_num),hh.mpr hx⟩⟩

def strictFormat (k m d E F : ℕ) := F+5*((E+2)*(d+1)^m)+m+k+7

def strictDegree (d E D : ℕ) := D+17+(E+1)*(d+3)+2*(1+d)

theorem WeightedEstimate.strict (h : WeightedEstimate m d E F D) (hd : labelDegree E ≤ d) (k : ℕ) :
    StrictEstimate k m E (strictFormat k m d E F) (strictDegree d E D) := by
  obtain ⟨G,hG,hc⟩ := h
  intro L hL
  have hb := specialize_cost G hG hc (target L E)
    (fun i => (target_degree hL i).trans hd) (strictRegion L) (fits_target hL)
  have ha := arity_le m d E
  exact hb.enlarge (by unfold strictFormat; omega) le_rfl

def volumeFormat (k m d E F : ℕ) := integralFormat k E (strictFormat (k+1) (m+1) d E F)

def volumeDegree (m d E D : ℕ) := integralDegree m E (strictDegree d E D)

variable {N H : ℕ} (A : RealSpace k → Set (RealSpace m)) (w : RealSpace k → RealSpace m → ℝ)

/-- A single estimate for the weighted family in integration
dimension `m+1` controls absolute convergence and the integral.
The premise is independent of the given graph and its coefficients. -/
theorem WeightedEstimate.quantified (q : SignFormula N (k+(m+1))) (hn : k+(m+1) ≤ N)
    (hq : ListBound q.tests H) (he : q.realize = familyGraph A w)
    (hE : partBudget k m (2*price N H) ≤ E) (hd : labelDegree E ≤ d)
    (h : WeightedEstimate (m+1) d E F D) :
    Psi (k+1) (graph (convergence A w) (value A w)) (volumeFormat k m d E F) (volumeDegree m d E D) ∧
    Psi k (convergence A w) (volumeFormat k m d E F) (volumeDegree m d E D) :=
  (h.strict hd (k+1)).integral A w (he ▸ Signs.of_formula q hn hq) hE

end SharpPeriods.Volumes
