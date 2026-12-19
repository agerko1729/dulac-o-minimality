module

public import PeriodRoots.Generic
public import PeriodRoots.Interpolation

@[expose] public section

/-!
# A rational formula for the original weighted volume
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Roots

open scoped BigOperators

open SharpLN.LN SharpPeriods.Exponential Finset Set SharpPeriods.Horizontal SharpPeriods.AlgebraicChart

variable {d l : ℕ}

abbrev order (d l : ℕ) := (l+2)*d
abbrev slots (d l : ℕ) := dim (l+2) (order d l)

def bound (d l : ℕ) := (l+1)*(d+1) + order d l * order d l

namespace Mask

variable (M : Mask (l+2) d) (i : Fin (order d l)) (x : InputSpace (l+2) d)

def weight := atPoint (M.list x i) (up 1 (Transport.volumePoly (M.values x)))

theorem weight_eq : M.weight i x = ∏ a : Fin (l+1), gains x a.castSucc *
    ∏ j ∈ block (side (l+2) d) a.castSucc, (M.list x i - M.list x j) := by
  simp only [weight,Transport.volumePoly,map_prod]
  refine prod_congr rfl fun a _ => ?_
  rw [M.represents,Roots.labels,map_mul,at_const,at_factors]

theorem diff_poly (j : Fin (order d l)) : PolyOnReal (fun x => M.list x i - M.list x j) 1 :=
  (roots_poly M.val i).difference (roots_poly M.val j)

theorem diffs_poly (t : Finset (Fin (order d l))) :
    PolyOnReal (fun x => ∏ j ∈ t, (M.list x i - M.list x j)) t.card := by
  simpa using poly_prod t (fun j _ => M.diff_poly i j)

theorem weight_poly : PolyOnReal (M.weight i) ((l+1)*(d+1)) := by
  have hg (a : Fin (l+1)) := (gains_poly (r := order d l) a.castSucc).mul
    (M.diffs_poly i (block (side (l+2) d) a.castSucc))
  simp only [block_count,Nat.add_comm 1 d] at hg
  have hh := poly_prod Finset.univ (fun a _ => hg a)
  simpa only [← weight_eq,Finset.card_univ,Fintype.card_fin] using hh

def den (t : Finset (Fin (order d l))) (x : InputSpace (l+2) d) := ∏ j ∈ t, gap (M.list x) j

theorem den_poly (t : Finset (Fin (order d l))) :
    PolyOnReal (M.den t) (order d l * order d l) := by
  have hb (s : Finset (Fin (order d l))) : s.card ≤ order d l := by simpa using card_le_univ s
  have hi (j) : PolyOnReal (fun x => gap (M.list x) j) (order d l) := by
    simp only [gap_eq]
    exact (M.diffs_poly j _).mono (hb _)
  exact (poly_prod t (fun j _ => hi j)).mono (Nat.mul_le_mul_right _ (hb t))

def row := M.weight i x * M.den (Finset.univ.erase i) x

theorem row_poly : PolyOnReal (M.row i) (bound d l) :=
  (M.weight_poly i).mul (M.den_poly _)

def pairing : Pairing (slots d l) (order d l) 1 (bound d l) where
  numerator _ i := (M.row_poly i).choose
  denominator _ := (M.den_poly Finset.univ).choose
  deg_num _ i := (M.row_poly i).choose_spec.1
  deg_den _ := (M.den_poly Finset.univ).choose_spec.1.trans (Nat.le_add_left ..)

theorem pairing_den (j) : M.pairing.den x j = M.den Finset.univ x :=
  (M.den_poly _).choose_spec.2 x

theorem pairing_row (j) : M.pairing.row x j i = M.row i x := (M.row_poly i).choose_spec.2 x

theorem den_ne (h : Function.Injective (M.list x)) (t : Finset (Fin (order d l))) :
    M.den t x ≠ 0 := prod_ne_zero_iff.mpr fun j _ => gap_ne _ j h

theorem pairing_regular {p : Test d l} (h : Usable p) : M.pairing.regular (M.domain p) := by
  intro y hy j
  rw [pairing_den]
  exact M.den_ne y (parameter_regular.mp (M.regular p h hy)).2.1 _

theorem pairing_value {p : Test d l} (hd : 0 < d) (h : Usable p) (hx : x ∈ M.domain p) (j : Fin 1) :
    M.pairing.pair x (moment M.values M.list x) j = (Volumes.approximation (M.values x) : ℂ) := by
  have hz := (parameter_regular.mp (M.regular p h hx)).2.1
  have ht := approximation_output _ (M.values x) (h.2 _ hx).1 hx.2 hz
    (Nat.mul_lt_mul_of_pos_right (by omega) hd)
  rw [← ht]
  simp only [Pairing.pair,pairing_den,pairing_row,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  have he : M.den Finset.univ x = gap (M.list x) i * M.den (Finset.univ.erase i) x :=
    (mul_prod_erase _ _ (mem_univ i)).symm
  unfold row moment weight
  rw [he]
  field_simp [M.den_ne x hz,gap_ne _ _ hz]

end Mask

end SharpPeriods.Roots
