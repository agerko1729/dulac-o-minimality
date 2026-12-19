module

public import PeriodLogic.Term

@[expose] public section

/-!
# Arithmetic and comparison of two computed quantities
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Logic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Height SharpPeriods.Boxes Finset

variable {n b d : ℕ} {f g : RealSpace n → ℂ}

theorem Says.two (hb : 2 ≤ b) (hf : Term b d f) (hg : Term b d g)
    {P : RealSpace n → ℂ → ℂ → Prop}
    (h : ∀ {m} (r : Fin n → Fin m) {u v : RealSpace m → ℂ}, Name u → Name v →
      Says b d (fun x => P (x ∘ r) (u x) (v x))) :
    Says b (d+1) (fun x => P x (f x) (g x)) := by
  let w (x : RealSpace n) : Bool → ℂ := fun i => cond i (f x) (g x)
  have hw (i : Bool) : Term b d (fun x => w x i) := by
    cases i
    · exact hg
    · exact hf
  exact Says.bind (v := w) (P := fun x y => P x (y true) (y false))
    (by simpa using hb) hw fun r _ hy => h r (hy true) (hy false)

namespace Term

theorem binary (hf : Term b d f) (hg : Term b d g) (hb : 2 ≤ b) (F : ℂ → ℂ → ℂ)
    (h : ∀ {m} {u v w : RealSpace m → ℂ}, Name u → Name v → Name w →
      Says b d (fun x => F (u x) (v x) = w x)) :
    Term b (d+1) (fun x => F (f x) (g x)) := by
  constructor
  intro m r w hw
  exact Says.two (P := fun x y z => F y z = w x) hb (hf.reindex r) (hg.reindex r)
    fun s _ _ hu hv => h hu hv (hw.reindex s)

theorem eq (hf : Term b d f) (hg : Term b d g) (hb : 2 ≤ b) :
    Says b (d+1) (fun x => f x = g x) :=
  Says.two (P := fun _ u v => u = v) hb hf hg fun _ _ _ hu hv => hu.eq hv hb

theorem re_lt (hf : Term b d f) (hg : Term b d g) (hb : 2 ≤ b) :
    Says b (d+1) (fun x => (f x).re < (g x).re) :=
  Says.two (P := fun _ u v => u.re < v.re) hb hf hg fun _ _ _ hu hv => hu.re.lt hv.re hb

theorem re_le (hf : Term b d f) (hg : Term b d g) (hb : 2 ≤ b) :
    Says b (d+1) (fun x => (f x).re ≤ (g x).re) :=
  (hg.re_lt hf hb).neg.iff fun _ => not_lt

theorem nat (k : ℕ) (hk : k+1 ≤ b) (hb : 2 ≤ b) : Term b d (fun _ : RealSpace n => (k : ℂ)) := by
  constructor
  intro m _ w hw
  refine (((Written.nat k).eq hw.re hk).conj (Written.zero.eq hw.im hb)).iff fun x => ?_
  rw [Complex.ext_iff,Complex.natCast_re,Complex.natCast_im]

theorem zero (hb : 2 ≤ b) : Term b d (fun _ : RealSpace n => (0 : ℂ)) :=
  (Name.real Written.zero).term hb

theorem one (hb : 2 ≤ b) : Term b d (fun _ : RealSpace n => (1 : ℂ)) := by
  simpa only [Nat.cast_one] using nat (d := d) (n := n) 1 hb hb

end Term

end SharpPeriods.Logic
