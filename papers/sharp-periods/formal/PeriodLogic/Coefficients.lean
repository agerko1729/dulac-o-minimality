module

public import PeriodLogic.Budget
public import PeriodGeometry.Reflection

@[expose] public section

/-!
# Complex polynomial parameters and their coordinates
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Logic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Height SharpPeriods.Boxes Finset SharpPeriods.Connection MvPolynomial

variable {m n j s b d : ℕ}

theorem exponent_le (e : Power m s) (i : Fin m) : e.val i ≤ s := by
  refine le_trans ?_ e.2
  rw [Finsupp.degree_eq_sum]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)

def polynomial (c : Power m s → ℂ) : CPoly m := ∑ e, monomial e.val (c e)

theorem degree_polynomial (c : Power m s → ℂ) : (polynomial c).totalDegree ≤ s :=
  totalDegree_finsetSum_le fun e _ => (totalDegree_monomial_le _ _).trans e.2

theorem coefficient (c : Power m s → ℂ) (e : Power m s) :
    (polynomial c).coeff e = c e := by
  classical
  rw [polynomial,coeff_sum,Finset.sum_eq_single e]
  · simp
  · intro u _ hu
    rw [coeff_monomial,ite_eq_right (fun h => hu (Subtype.ext h))]
  · simp

theorem outside {p : CPoly m} (hp : p.totalDegree ≤ s) {e : Fin m →₀ ℕ} (he : ¬ e.degree ≤ s) :
    p.coeff e = 0 := by
  by_contra hh
  exact he ((le_totalDegree (mem_support_iff.mpr hh)).trans hp)

theorem reconstruct {p : CPoly m} (hp : p.totalDegree ≤ s) :
    polynomial (fun e : Power m s => p.coeff e) = p := by
  ext e
  by_cases he : e.degree ≤ s
  · exact coefficient _ ⟨e,he⟩
  · rw [outside (degree_polynomial _) he,outside hp he]

structure PolyTerm (b s d : ℕ) (p : RealSpace n → CPoly m) : Prop where
  degree : ∀ x, (p x).totalDegree ≤ s
  coeff : ∀ e : Power m s, Term b d (fun x => (p x).coeff e)

namespace PolyTerm

variable {p : RealSpace n → CPoly m}

theorem make {c : RealSpace n → Power m s → ℂ} (hc : ∀ e, Term b d (fun x => c x e)) :
    PolyTerm b s d (fun x => polynomial (c x)) :=
  ⟨fun _ => degree_polynomial _,fun e => (hc e).congr fun _ => (coefficient _ e).symm⟩

theorem up {k : ℕ} (h : PolyTerm b s d p) (hd : d ≤ k) : PolyTerm b s k p :=
  ⟨h.degree,fun e => (h.coeff e).up hd⟩

theorem reindex (h : PolyTerm b s d p) (r : Fin n → Fin j) :
    PolyTerm b s d (fun x => p (x ∘ r)) :=
  ⟨fun _ => h.degree _,fun e => (h.coeff e).reindex r⟩

theorem allCoeff (h : PolyTerm b s d p) (hb : 2 ≤ b) (e : Fin m →₀ ℕ) :
    Term b d (fun x => (p x).coeff e) := by
  by_cases he : e.degree ≤ s
  · exact h.coeff ⟨e,he⟩
  · exact (Term.zero hb).congr fun x => (outside (h.degree x) he).symm

end PolyTerm

end SharpPeriods.Logic
