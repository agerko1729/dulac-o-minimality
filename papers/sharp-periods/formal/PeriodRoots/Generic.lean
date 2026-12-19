module

public import PeriodRoots.Flow
public import PeriodRoots.Coefficients
public import PeriodVolumes.Region
public import PeriodConnection.Weighted

@[expose] public section

/-!
# A single dense open test for the one-dimensional integral
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Roots

open scoped BigOperators

open SharpLN.LN SharpPeriods.Exponential Finset Volumes Set MvPolynomial

variable {d l : ℕ}

abbrev Test (d l : ℕ) := Boxes.RPoly (arity 1 d l)

def generic (p : Test d l) := genericSet p ∩ admissible 1 d l

def Usable (p : Test d l) : Prop := p ≠ 0 ∧ ∀ s ∈ generic p, good s ∧ ∀ a, lead s a ≠ 0

def testCap (d l : ℕ) := (l+2)*Connection.count 1 d (l+2)+(l+2)

theorem exists_test (d l : ℕ) (hd : 0 < d) :
    ∃ p : Test d l, p.totalDegree ≤ testCap d l ∧ Usable p := by
  obtain ⟨T⟩ := Connection.exists_pivot 1 d (l+2) hd
  obtain ⟨p,hp,he⟩ := T.discriminant_degree (index 1 d l)
  have hp' (s : Arrangement 1 d l) : eval (encode s) p = T.discriminant s := by
    rw [he]
    change T.discriminant (decode (encode s)) = _
    rw [decode_encode]
  have hn : p ≠ 0 := fun h => T.regular_base (by rw [← hp',h,map_zero])
  let q (a : Fin (l+2)) : Test d l := X (index 1 d l (a,power d))
  have ha (s : Arrangement 1 d l) (a) : eval (encode s) (q a) = lead s a := by
    simp [q,encode,lead]
  have hq : (∏ a, q a).totalDegree ≤ l+2 := by
    refine (totalDegree_finsetProd ..).trans ?_
    simp [q]
  refine ⟨p * ∏ a, q a,(totalDegree_mul ..).trans
    (Nat.add_le_add (hp.trans (Connection.rows_le ..)) hq),
    mul_ne_zero hn (prod_ne_zero_iff.mpr fun i _ => X_ne_zero _),?_⟩
  intro s hs
  have he' : eval (encode s) (p * ∏ a, q a) ≠ 0 := hs.1
  simp only [map_mul,map_prod,hp',ha,mul_ne_zero_iff] at he'
  exact ⟨⟨Transport.admissible_boundary hs.2,T,he'.1⟩,fun i => prod_ne_zero_iff.mp he'.2 i (mem_univ i)⟩

namespace Mask

variable (M : Mask (l+2) d) (p : Test d l)

def domain := M.values ⁻¹' generic p

theorem domain_open : IsOpen (M.domain p) :=
  ((generic_open p).inter (admissible_open ..)).preimage M.values_diff.continuous

theorem regular (h : Usable p) :
    MapsTo (path M.list gains) (M.domain p) (forms ((l+2)*d)).base := by
  intro x hx
  obtain ⟨hs,hl⟩ := h.2 _ hx
  have hg := M.represents x
  refine parameter_regular.mpr ⟨fun i => (simple hs (hg.vanish i)).1,hg.distinct hs,?_⟩
  intro i hi
  have he := hg i
  rw [Roots.labels,hi,map_zero,zero_mul] at he
  have hv := line_lead (M.values x) i
  rw [he,map_zero,Polynomial.coeff_zero] at hv
  exact hl i (Complex.ofReal_eq_zero.mp hv.symm)

theorem horizontal (h : Usable p) :
    (system ((l+2)*d)).RealSolution (M.domain p) (path M.list gains) (moment M.values M.list) :=
  integral_horizontal _ _ _ _ (M.domain_open p) (M.regular p h) (fun _ hx => (h.2 _ hx).1)
    (fun x _ => M.represents x) (fun x _ => M.values_diff x)
    (fun x _ => differentiableAt_pi.mpr (fun i => poly_diff (roots_poly M.val i) x))
    (fun x _ => differentiableAt_pi.mpr (fun i => poly_diff (gains_poly i) x))

end Mask

end SharpPeriods.Roots
