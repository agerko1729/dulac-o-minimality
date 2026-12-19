module

public import PeriodGeometry.Grid
public import PeriodDomains.Signs

@[expose] public section

/-!
# Polynomial signs of the sector domains

The test coordinates end with the real and imaginary parts of
each source variable. Unit-disc restrictions are quadratic. The
two tests for each rotated sector are linear.
-/

noncomputable section

set_option autoImplicit false

open Set SharpLN SharpLN.LN SharpPeriods.Boxes MvPolynomial

namespace SharpPeriods.Grid

variable {n s a D : ℕ}

def split (z : Space n) : RealSpace (n+n) := Fin.append (fun i => (z i).re) (fun i => (z i).im)

def first (a : ℕ) (i : Fin n) := (i.castAdd n).natAdd a

def second (a : ℕ) (i : Fin n) := (i.natAdd n).natAdd a

def join (w : RealSpace (a+(n+n))) (i : Fin n) : ℂ := ⟨w (first a i),w (second a i)⟩

theorem join_split (u : RealSpace a) (z : Space n) : join (Fin.append u (split z)) = z := by
  funext i
  simp only [join,first,second,split,Fin.append_right,Fin.append_left]

theorem join_continuous : Continuous (join (a := a) (n := n)) := by
  have he (w : RealSpace (a+(n+n))) (i : Fin n) : join w i = w (first a i) + w (second a i)*Complex.I :=
    (Complex.re_add_im _).symm
  apply continuous_pi
  intro i
  simp_rw [he]
  fun_prop

variable (h : s ≤ n) (b : Index s)

def restrict (W : Set (RealSpace (a+(n+n)))) :=
  {w | w ∈ W ∧ join w ∈ polydisc n 1 ∧ join w ∈ cone h b}

private def ballTest (i : Fin n) : RPoly (a+(n+n)) :=
  1 - X (first a i)^2 - X (second a i)^2

private theorem ball_eval (i : Fin n) (w : RealSpace (a+(n+n))) :
    0 < eval w (ballTest i) ↔ ‖join w i‖ < 1 := by
  have he := Complex.sq_norm (join w i)
  rw [Complex.normSq_apply] at he
  change ‖join w i‖^2 = w (first a i)*w (first a i) + w (second a i)*w (second a i) at he
  simp only [ballTest,eval_sub,eval_X,eval_pow,map_one]
  constructor <;> intro hh <;> nlinarith [norm_nonneg (join w i)]

private def lineTest (c : ℂ) (i : Fin n) : RPoly (a+(n+n)) :=
  C c.re * X (first a i) - C c.im * X (second a i)

private theorem line_eval (c : ℂ) (i : Fin n) (w : RealSpace (a+(n+n))) :
    eval w (lineTest c i) = (c*join w i).re := by simp [lineTest,Complex.mul_re,join]

private abbrev Tests (n s : ℕ) := Fin n ⊕ (Fin s × Bool)

private def test : Tests n s → RPoly (a+(n+n))
  | .inl i => ballTest i
  | .inr (i,e) => lineTest ((if e then 1+Complex.I else 1-Complex.I) *
      Complex.exp (-Complex.I * Wedge.center (b i))) (Fin.castLE h i)

private theorem test_degree (i : Tests n s) : (test (a := a) h b i).totalDegree ≤ 2 := by
  rcases i with i | ⟨i,e⟩
  · unfold test ballTest
    refine (totalDegree_sub ..).trans (max_le ((totalDegree_sub ..).trans (max_le (by simp) ?_)) ?_) <;>
      exact (totalDegree_pow ..).trans (by simp)
  · unfold test lineTest
    refine (totalDegree_sub ..).trans (max_le ?_ ?_) <;> exact (totalDegree_mul ..).trans (by simp)

private theorem test_iff (w : RealSpace (a+(n+n))) :
    (∀ i, 0 < eval w (test h b i)) ↔ join w ∈ polydisc n 1 ∧ join w ∈ cone h b := by
  have hi (i : Fin s) : (∀ e, 0 < eval w (test h b (.inr (i,e)))) ↔
      join w (Fin.castLE h i) ∈ Wedge.sector (Wedge.center (b i)) := by
    let z := Wedge.rotate (Wedge.center (b i)) (join w (Fin.castLE h i))
    have he (e : Bool) : eval w (test h b (.inr (i,e))) =
        ((if e then 1+Complex.I else 1-Complex.I)*z).re := by
      simp only [test,line_eval,z,Wedge.rotate,mul_assoc]
    change _ ↔ |z.im| < z.re
    simp only [he,abs_lt]
    constructor
    · intro h
      have h₁ := h false
      have h₂ := h true
      simp [Complex.mul_re] at h₁ h₂
      constructor <;> linarith
    · rintro ⟨h₁,h₂⟩ (_ | _) <;> simp [Complex.mul_re] <;> linarith
  constructor
  · exact fun h => ⟨fun i => (ball_eval _ _).mp (h (.inl i)),fun i => (hi i).mp (fun e => h (.inr (i,e)))⟩
  · rintro ⟨h₁,h₂⟩ (i | ⟨i,e⟩)
    · exact (ball_eval i w).mpr (h₁ i)
    · exact (hi i).mpr (h₂ i) e

theorem restrict_budget {W : Set (RealSpace (a+(n+n)))} (hw : FiberDescent.SignBudget id W D) :
    FiberDescent.SignBudget id (restrict h b W) (D+n+s*2+2) := by
  classical
  obtain ⟨p,hp,hd,he⟩ := hw
  let q := Finset.univ.image (test (a := a) h b)
  refine ⟨p ∪ q,?_,?_,?_⟩
  · have hc : q.card ≤ n+s*2 := by
      simpa [q,Tests] using Finset.card_image_le (s := Finset.univ) (f := test (a := a) h b)
    have hh := Finset.card_union_le p q
    omega
  · intro u hu
    rcases Finset.mem_union.mp hu with hu | hu
    · exact (hd _ hu).trans (by omega)
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
      exact (test_degree h b _).trans (by omega)
  · intro u v huv
    refine and_congr (he _ _ (fun i hi => huv i (Finset.mem_union_left _ hi))) ?_
    rw [← test_iff,← test_iff]
    exact forall_congr' fun i =>
      (huv _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).1

end SharpPeriods.Grid