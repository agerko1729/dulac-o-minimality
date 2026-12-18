module

public import SharpLN.LayerBands
public import SharpLN.OrdinaryCosts

/-!
# Polynomial cost of a flag layer

The palette width is bounded over both dimensions by a finite
primitive recursive maximum. Its cost goes into the exponent.
The number of tuples contributes only the target dimension.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.SmoothSA.Flags

open Ordinary FlagDirections

variable {a b d u v : ℕ}

private theorem absorb (a d : ℕ) : a ≤ (d+2)^a :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)

private theorem times (ha : a ≤ (d+2)^u) (hb : b ≤ (d+2)^v) : a*b ≤ (d+2)^(u+v) := by
  rw [pow_add]
  exact Nat.mul_le_mul ha hb

private theorem plus (ha : a ≤ (d+2)^u) (hb : b ≤ (d+2)^v) : a+b ≤ (d+2)^(u+v+1) := by
  have h₁ : a ≤ (d+2)^(u+v) := ha.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h₂ : b ≤ (d+2)^(u+v) := hb.trans (Nat.pow_le_pow_right (by omega) (by omega))
  rw [pow_succ]
  calc
    _ ≤ (d+2)^(u+v) * 2 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

def countPower (q : ℕ) := q + (peak width q + 1)

def sizePower (m q : ℕ) := q+4 + (q+4+2)*matrixPower projectedPower m q + 1

def layerPower (m q : ℕ) :=
  let s := countPower q + sizePower m q
  s + (s + (s+2) + 1) + 1

theorem layerPower_primrec : Primrec₂ layerPower := by
  have h : Primrec projectedPower := Delineation.power_primrec.comp Primrec.succ
  have c : Primrec countPower :=
    Primrec.nat_add.comp .id (Primrec.succ.comp (peak_primrec width_primrec))
  have t : Primrec₂ (fun (_ : ℕ) (q : ℕ) => q+4) := Primrec.nat_add.comp₂ .right (.const 4)
  have r : Primrec₂ sizePower := Primrec.succ.comp₂ (Primrec.nat_add.comp₂ t
    (Primrec.nat_mul.comp₂ (Primrec.nat_add.comp₂ t (.const 2)) (matrixPower_primrec h)))
  have s := Primrec.nat_add.comp₂ (c.comp₂ .right) r
  exact Primrec.succ.comp₂ (Primrec.nat_add.comp₂ s
    (Primrec.succ.comp₂ (Primrec.nat_add.comp₂ s (Primrec.nat_add.comp₂ s (.const 2)))))

theorem layer_bound {m q k D n : ℕ} (hk : k ≤ q) (hn : n < k) (hD : D ≤ d) :
    layerSize m q k D d n ≤ (d+2)^layerPower m q := by
  have h₂ : 2 ≤ (d+2)^1 := by simp
  have h₁ : d ≤ (d+2)^1 := by simp
  have hw : width k n * capacity k (width k n) ≤ peak width q :=
    le_peak width (m := k) (q := n+1) (by omega) (by omega)
  have hc : testCount k n d ≤ (d+2)^countPower q := by
    have hj : d^(n+1) ≤ (d+2)^q := (Nat.pow_le_pow_left (show d ≤ d+2 by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    exact times hj ((Nat.add_le_add_right hw 1).trans (absorb _ d))
  have hs : testSize m q D d n ≤ (d+2)^sizePower m q := by
    have he : D+(n+1+d) ≤ (d+2)^(q+4) := by
      have hv := plus (hD.trans h₁) (plus ((show n+1 ≤ q by omega).trans (absorb q d)) h₁)
      simpa only [show 1+(q+1+1)+1=q+4 by omega] using hv
    have he' := (Nat.add_le_add_right he 2).trans (price_add d _)
    have hh := Nat.pow_le_pow_left he' (matrixPower projectedPower m q)
    rw [← pow_mul] at hh
    exact plus he hh
  have ht := times hc hs
  have ht' := (Nat.add_le_add_right ht 2).trans (price_add d _)
  exact plus ht (times (times ht ht') h₂)

theorem build : Build layerPower := by
  intro m q k D p b η c P C hb hk hr hs hv hC K hK hi n hn ι _ _ f d hD hI hd hc
  obtain ⟨s,hs',g,hg,hc',h⟩ := add_bands c P f hc hd hb hr hs hn hv hC hI hK hi
  have H := layer_bound (m := m) hk hn hD
  exact ⟨s,hs'.trans H,g,fun i => (hg i).trans H,hc',h⟩

end SharpLN.SmoothSA.Flags
