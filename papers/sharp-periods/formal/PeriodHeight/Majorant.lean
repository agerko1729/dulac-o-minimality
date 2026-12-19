module

public import PeriodHeight.Count

@[expose] public section

/-!
# Seventeen level-zero iterations for the differential equations

The bound covers dimensions, degrees and all integer coefficients
of both the flat system and the recovered weighted volume.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Height

open scoped BigOperators

open SharpPeriods.Connection Finset Flat.Volume

variable {m d l s N : ℕ}

private theorem initial {x : ℕ} (h : x ≤ s) : Within s 0 x := h

section

attribute [local irreducible] Within
theorem estimates (hs : 16 ≤ s) (hm : m ≤ s) (hd : d ≤ s) (hl : l+2 ≤ s) :
    Within s 3 (Volumes.arity m d l) ∧ Within s 4 (rank m d l) ∧
    Within s 9 (l+1+degree m d l) ∧ Within s 17 (charge m d l) := by
  let q := l+2
  have M : Within s 0 m := initial hm
  have D : Within s 0 d := initial hd
  have Q : Within s 0 q := initial hl
  have A : Within s 0 16 := initial hs
  have O : Within s 0 1 := A.down (by omega)
  have T : Within s 0 2 := A.down (by omega)
  have F : Within s 0 4 := A.down (by omega)
  have V : Within s 0 7 := A.down (by omega)
  have L : Within s 0 (l+1) := Q.down (by unfold q; omega)
  have U : Within s 2 ((d+1)^m) := (D.add O).pow M
  have K : Within s 2 (cutoff m d q) := (M.add Q).mul D
  have C : Within s 4 (count m d q) := (K.add O).pow M
  have R : Within s 4 (rank m d l) := C.down (states_le ..)
  have B : Within s 5 (keyCount m d q) := (Q.mul C).down (rows_le ..)
  have G : Within s 5 (columnCount m d q) := ((M.add Q).mul C).down (columns_le ..)
  have H : Within s 3 (entryCap m d) := U.mul (D.add O)
  have Z : Within s 9 (minorSize m d q) := B.factorial.mul (((G.mul (H.mul H)).add O).pow B)
  have W : Within s 11 (liftSize m d q) := B.mul (H.mul Z)
  have X : Within s 7 (deg m d q) := O.add (B.mul T)
  have Y : Within s 13 (rowSize m d q) := G.mul ((T.mul (K.add O)).mul W)
  have P : Within s 14 (rawSize m d l) := (T.mul Z).add Y
  have I : Within s 16 (height m d l) := (((A.add R).add X).add P).pow (V.pow R)
  have J : Within s 8 (degree m d l) := (F.pow R).mul X
  have E : Within s 3 (outSize m d l) := U.pow L
  exact ⟨(Q.mul U).down (arity_le ..), R, L.add J, (O.add (R.mul E)).mul I⟩

end

def price (N : ℕ) := levelZero^[17] (2^20+N)

theorem price_le (N : ℕ) : price N ≤ periodFormat N :=
  levelZero_iterate _ (by omega)

theorem majorant (hm : m ≤ N) (hd : d ≤ N) (hl : l ≤ N) :
    Volumes.arity m d l ≤ price N ∧ rank m d l ≤ price N ∧
    l+1+degree m d l ≤ price N ∧ charge m d l ≤ price N := by
  obtain ⟨ha,hr,hg,hh⟩ := estimates (s := 2^20+N) (m := m) (d := d) (l := l)
    (by omega) (by omega) (by omega) (by omega)
  exact ⟨ha.up (by omega),hr.up (by omega),hg.up (by omega),hh⟩

end SharpPeriods.Height
