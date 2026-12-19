module

public import PeriodGaps.Atlas
public import PeriodHeight.Count

@[expose] public section

/-!
# An elementary bound independent of the ambient dimension
-/

namespace SharpPeriods.Alteration.Gaps

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Iteration of polynomial increases
-/

section gPowers

namespace Cost

variable {s t i j k a b N : ℕ}

def Bnd (t i x : ℕ) := 2 ≤ t ∧ x ≤ t^i

theorem start (ht : 2 ≤ t) (ha : a ≤ t) : Bnd t 1 a := ⟨ht,by simpa using ha⟩

namespace Bnd

theorem up (h : Bnd t i a) (he : i ≤ j) : Bnd t j a :=
  ⟨h.1,h.2.trans (Nat.pow_le_pow_right (by have := h.1; omega) he)⟩

theorem mul (h : Bnd t i a) (g : Bnd t j b) : Bnd t (i+j) (a*b) :=
  ⟨h.1,(Nat.mul_le_mul h.2 g.2).trans_eq (pow_add ..).symm⟩

theorem add (h : Bnd t i a) (g : Bnd t j b) : Bnd t (max i j+1) (a+b) := by
  refine ⟨h.1,?_⟩
  rw [pow_succ]
  exact (Nat.add_le_add (h.up (le_max_left ..)).2 (g.up (le_max_right ..)).2).trans
    (by rw [← mul_two]; exact Nat.mul_le_mul_left _ h.1)

theorem pow (h : Bnd t i a) (j : ℕ) : Bnd t (i*j) (a^j) :=
  ⟨h.1,(Nat.pow_le_pow_left h.2 _).trans_eq (pow_mul ..).symm⟩

end Bnd

theorem input (ht : 1 ≤ t) (hk : 0 < k) : t ≤ t^k := le_self_pow₀ ht hk.ne'

theorem iterate {f : ℕ → ℕ} (hs : 1 ≤ s) (hk : 0 < k)
    (hf : ∀ t ≥ s, ∀ a ≤ t, f a ≤ t^k) (ht : s ≤ t) (ha : a ≤ t) (n : ℕ) :
    f^[n] a ≤ t^(k^n) := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ,pow_mul]
    exact hf _ (ht.trans (input (hs.trans ht) (pow_pos hk _))) _ ih

theorem grow_poly (t : ℕ) (ht : 2 ≤ t) (a : ℕ) (ha : a ≤ t) : grow a ≤ t^32 := by
  have h := start ht ha
  have o := start ht (by omega : 1 ≤ t)
  have v := start ht ht
  have u := (h.pow 2).add o
  have hh := (u.add (u.pow 4)).mul ((v.mul u).mul ((h.pow 2).mul h))
  have hb : Bnd t 32 (grow a) := (h.add hh).up (by decide)
  exact hb.2

theorem update_poly (t : ℕ) (ht : 2 ≤ t) (a : ℕ) (ha : a ≤ t) : Circuit.update a ≤ t^8 := by
  have h := start ht ha
  have hh := h.mul h
  have hb : Bnd t 8 (Circuit.update a) :=
    ((((h.add h).add hh).add hh).add (start ht (by omega : 1 ≤ t))).up (by decide)
  exact hb.2

theorem depth_poly (n D : ℕ) : depth n D ≤ (D+2)^(32^n) :=
  iterate (by decide) (by decide) grow_poly (Nat.le_add_left ..) (Nat.le_add_right ..) n

theorem menu_poly (s k : ℕ) : Circuit.menuCost s k ≤ (s+2)^(8^k) :=
  iterate (by decide) (by decide) update_poly (Nat.le_add_left ..) (Nat.le_add_right ..) k

end Cost

end gPowers

/-!
## Bounding the iterated costs of root trees and affine fibers
-/

section gIteration

namespace Cost

open Circuit

variable {N t : ℕ}

def base (N : ℕ) := 16+N+3^(N*N)+16^(N+1)+monicCost N+midCost N+splitCost N

def exponent (N : ℕ) := 4 * 32^(2*N+1) + 16

theorem base_lo (N : ℕ) : 16 ≤ base N := by
  have h₁ := Nat.zero_le (3^(N*N))
  have h₂ := Nat.zero_le (16^N)
  unfold base; omega

theorem exponent_lo (N : ℕ) : 0 < exponent N := by unfold exponent; omega

theorem advance_poly (N t : ℕ) (ht : base N ≤ t) (a : ℕ) (ha : a ≤ t) :
    advance N a ≤ t^32 := by
  have h₁ := Nat.zero_le (3^(N*N))
  have h₂ := Nat.zero_le (16^N)
  unfold base at ht
  have ht' : 2 ≤ t := by omega
  have h := start ht' ha
  have o := start ht' (show 1 ≤ t by omega)
  have v := start ht' ht'
  have u := start ht' (show 3 ≤ t by omega)
  have n := start ht' (show N ≤ t by omega)
  have hn := n.add o
  have x := hn.add h
  have y := x.add x
  have p := start ht' (show 3^(N*N) ≤ t by omega)
  have g := start ht' (show midCost N ≤ t by omega)
  have f := start ht' (show splitCost N ≤ t by omega)
  have w := n.mul ((p.mul (x.add g)).add v)
  have z := ((((hn.add y).add o).add (((hn.add (n.add n)).add y).add o)).add o).add v
  have hh : Bnd t 32 (advance N a) :=
    (((h.add (w.add f)).add (hn.add (n.mul (h.add u)))).add (hn.add (n.mul z))).up (by decide)
  exact hh.2

theorem budget_poly (ht : base N ≤ t) {a : ℕ} (ha : a ≤ t) :
    budget N (a+monicCost N) ≤ t^(4*32^(2*N+1)) := by
  have h₁ := Nat.zero_le (3^(N*N))
  have h₂ := Nat.zero_le (16^N)
  have hl := (base_lo N).trans ht
  have ht' : 2 ≤ t := by omega
  have n := start ht' (show N ≤ t by unfold base at ht; omega)
  have o := start ht' (show 1 ≤ t by omega)
  have m := start ht' (show monicCost N ≤ t by unfold base at ht; omega)
  have hb : Bnd t 4 (N+1+(a+monicCost N)) := ((n.add o).add ((start ht' ha).add m)).up (by decide)
  rw [pow_mul]
  exact iterate (by have := base_lo N; omega) (by decide) (advance_poly N)
    (ht.trans (input (by omega) (by decide))) hb.2 (2*N+1)

theorem fiber_poly (N t : ℕ) (ht : base N ≤ t) (a : ℕ) (ha : a ≤ t) :
    Gaps.fiberCost N a + 2 ≤ t^(exponent N) := by
  have h₁ := Nat.zero_le (3^(N*N))
  have h₂ := Nat.zero_le (16^N)
  have hl := (base_lo N).trans ht
  have ht' : 2 ≤ t := by omega
  have n := start ht' (show N ≤ t by unfold base at ht; omega)
  have o := start ht' (show 1 ≤ t by omega)
  have v := start ht' ht'
  have m := start ht' (show 16^(N+1) ≤ t by unfold base at ht; omega)
  have p : Bnd t (4*32^(2*N+1)) (budget N (a+monicCost N)) := ⟨ht',budget_poly ht ha⟩
  have h := ((m.mul (p.add v)).add ((n.add o).add (start ht' ha))).add v
  have hh : Bnd t (exponent N) (Gaps.fiberCost N a+2) := h.up (by unfold exponent; omega)
  exact hh.2

theorem lift_poly (N n : ℕ) : Gaps.liftCost N n ≤ (base N)^((exponent N)^n) :=
  iterate (by have := base_lo N; omega) (exponent_lo N) (fiber_poly N) le_rfl (Nat.zero_le _) n

end Cost

end gIteration

/-!
## Comparison of projection and circuit sizes with the period hierarchy
-/

section gWithin

open Height

namespace Cost

variable {s n d a N : ℕ}

private theorem begin_bound (h : a ≤ s) : Within s 0 a := h

attribute [local irreducible] Within

theorem depth_bound (hs : 32 ≤ s) (hn : n ≤ s) (hd : d ≤ s) : Within s 2 (depth n d) :=
  (((begin_bound hd).add (begin_bound (show 2 ≤ s by omega))).pow
    ((begin_bound hs).pow (begin_bound hn))).down (depth_poly ..)

theorem order_bound (hs : 32 ≤ s) (hn : n ≤ s) (hd : d ≤ s) :
    Within s 9 (bound n d) ∧ Within s 11 (capacity n d) := by
  have o := begin_bound (show 1 ≤ s by omega)
  have v := begin_bound (show 2 ≤ s by omega)
  have M := begin_bound hn
  have h := depth_bound hs hn hd
  have p : Within s 5 (multiplier (depth n d)) := ((h.pow v).add o).factorial
  have w := ((v.mul p).add o).mul (h.add o)
  have g := w.pow M
  exact ⟨g,((M.add h).add p).add (g.mul p)⟩

theorem thresholds (hs : 32 ≤ s) (h : Within s 11 N) :
    Within s 26 (base N) ∧ Within s 20 (exponent N) := by
  have o := begin_bound (show 1 ≤ s by omega)
  have v := begin_bound (show 2 ≤ s by omega)
  have w := begin_bound (show 3 ≤ s by omega)
  have f := begin_bound (show 4 ≤ s by omega)
  have a := begin_bound (show 16 ≤ s by omega)
  have b := begin_bound hs
  have p := (((h.add h).add o).add ((h.add o).pow h)).add o
  have m := (((v.add (h.mul (h.add v))).add o).add h).add o
  have g := (v.mul h).add w
  have x := ((((a.add h).add (w.pow (h.mul h))).add (a.pow (h.add o))).add p)
  exact ⟨((x.add m).add g).up (by decide),((f.mul (b.pow ((v.mul h).add o))).add a).up (by decide)⟩

theorem templates (hs : 32 ≤ s) (hn : n ≤ s) (hd : d ≤ s) :
    Within s 36 (slots n d) ∧ Within s 24 (paletteBound n d) := by
  have o := begin_bound (show 1 ≤ s by omega)
  have w := begin_bound (show 3 ≤ s by omega)
  have f := begin_bound (show 4 ≤ s by omega)
  have M := begin_bound hn
  have D := begin_bound hd
  obtain ⟨h,p⟩ := order_bound hs hn hd
  obtain ⟨b,g⟩ := thresholds hs p
  have x : Within s 27 (liftCost (capacity n d) n) := (b.pow (g.pow M)).down (lift_poly ..)
  have r := (D.add o).pow M
  have q := ((D.add M).add o).add r
  have a := ((x.add ((w.pow h).mul (x.add q))).add w).add o
  have y := (p.add o).add (p.mul ((p.add o).pow p))
  have z := (((w.add (p.add o)).add (M.mul y)).add r).add f
  exact ⟨a.up (by decide),z.up (by decide)⟩

theorem chart_bound (hs : 32 ≤ s) (hn : n ≤ s) (hd : d ≤ s) : Within s 50 (chartRate n d) := by
  have o := begin_bound (show 1 ≤ s by omega)
  have v := begin_bound (show 2 ≤ s by omega)
  have a := begin_bound (show 8 ≤ s by omega)
  have M := begin_bound hn
  have h := (order_bound hs hn hd).1
  obtain ⟨k,p⟩ := templates hs hn hd
  have u := ((p.add M).add k).add o
  have z : Within s 40 (size n d) := ((u.add v).pow (a.pow k)).down (menu_poly ..)
  have F := ((k.add o).mul ((z.add o).pow (((M.add k).add M).add o))).mul ((h.add o).pow M)
  exact (((((o.add M).add k).add h).add z).add F).up (by decide)

end Cost

end gWithin

/-!
## An elementary bound independent of the ambient dimension
-/

section gTarget

open Height

variable {s n d : ℕ} {P : Boxes.CPoly n}

attribute [local irreducible] levelZero

theorem atlas_bound (hs : 32 ≤ s) (hn : n ≤ s) (hd : d ≤ s) : Within s 53 (atlasRate n d) := by
  have h := levelZero_large s
  have he := Cost.chart_bound (s := levelZero s) (n := n) (d := d+1) (by omega) (by omega) (by omega)
  have hc : Within s 51 (chartRate n (d+1)) := he
  have M : Within s 0 n := hn
  have D : Within s 0 d := hd
  have o : Within s 0 1 := (by omega : 1 ≤ s)
  have hh := ((M.add o).mul hc).add D
  exact hh.up (j := 53) (by decide)

/-- The number of windows, ambient dimensions, vanishing orders,
equation and map degrees and coefficient one-norms all admit one
elementary bound. It applies on the whole principal open. -/
theorem bounded_atlas (hP : P ≠ 0) (hs : 32 ≤ s) (hn : n ≤ s) (hd : P.totalDegree ≤ s) :
    ∃ A : Projective.Atlas P, AtlasBound A (levelZero^[53] s) := by
  obtain ⟨A,hA⟩ := atlas hP hd
  exact ⟨A,hA.mono (atlas_bound hs hn le_rfl)⟩

end gTarget

end
end SharpPeriods.Alteration.Gaps
