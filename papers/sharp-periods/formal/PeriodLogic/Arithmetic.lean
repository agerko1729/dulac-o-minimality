module

public import PeriodLogic.Binary

@[expose] public section

/-!
# Graphs of complex arithmetic, including division at zero
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Logic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Height SharpPeriods.Boxes Finset

variable {n b d : ℕ} {f g w : RealSpace n → ℂ}

namespace Name

theorem add (h : Name f) (h' : Name g) (hw : Name w) (hb : 8 ≤ b) :
    Says b d (fun x => f x + g x = w x) :=
  (((h.re.add h'.re).eq hw.re (by omega)).conj
    ((h.im.add h'.im).eq hw.im (by omega))).iff fun _ => by rw [Complex.ext_iff,Complex.add_re,Complex.add_im]

theorem mul (h : Name f) (h' : Name g) (hw : Name w) (hb : 8 ≤ b) :
    Says b d (fun x => f x * g x = w x) :=
  ((((h.re.mul h'.re).sub (h.im.mul h'.im)).eq hw.re (by omega)).conj
    (((h.re.mul h'.im).add (h.im.mul h'.re)).eq hw.im (by omega))).iff
      fun _ => by rw [Complex.ext_iff,Complex.mul_re,Complex.mul_im]

theorem neg (h : Name f) : Name (fun x => -f x) := ⟨h.re.neg,h.im.neg⟩

theorem div (h : Name f) (h' : Name g) (hw : Name w) (hb : 8 ≤ b) :
    Says b d (fun x => f x / g x = w x) := by
  have hz : Name (fun _ : RealSpace n => (0 : ℂ)) := real Written.zero
  have he := h'.eq (d := d) hz (show 2 ≤ b by omega)
  refine ((he.conj (hz.eq hw (by omega))).disj (he.neg.conj (hw.mul h' h hb))).iff fun x => ?_
  by_cases hn : g x = 0
  · simp [hn]
  · simp only [hn,not_false_eq_true,true_and,false_and,false_or,div_eq_iff hn,eq_comm]

end Name

namespace Term

theorem neg (h : Term b d f) : Term b d (fun x => -f x) :=
  ⟨fun r _ hy => (h.graph r hy.neg).iff fun _ => neg_eq_iff_eq_neg.symm⟩

theorem add (h : Term b d f) (g' : Term b d g) (hb : 8 ≤ b) :
    Term b (d+1) (fun x => f x + g x) :=
  h.binary g' (by omega) (· + ·) fun hu hv hw => hu.add hv hw hb

theorem sub (h : Term b d f) (g' : Term b d g) (hb : 8 ≤ b) :
    Term b (d+1) (fun x => f x - g x) :=
  (h.add g'.neg hb).congr fun _ => (sub_eq_add_neg ..).symm

theorem mul (h : Term b d f) (g' : Term b d g) (hb : 8 ≤ b) :
    Term b (d+1) (fun x => f x * g x) :=
  h.binary g' (by omega) (· * ·) fun hu hv hw => hu.mul hv hw hb

theorem div (h : Term b d f) (g' : Term b d g) (hb : 8 ≤ b) :
    Term b (d+1) (fun x => f x / g x) :=
  h.binary g' (by omega) (· / ·) fun hu hv hw => hu.div hv hw hb

theorem int (k : ℤ) (hk : k.natAbs+1 ≤ b) (hb : 2 ≤ b) :
    Term b d (fun _ : RealSpace n => (k : ℂ)) := by
  cases k with
  | ofNat k => simpa using nat (n := n) (d := d) k hk hb
  | negSucc k => simpa using (nat (n := n) (d := d) (k+1) hk hb).neg

end Term

end SharpPeriods.Logic
