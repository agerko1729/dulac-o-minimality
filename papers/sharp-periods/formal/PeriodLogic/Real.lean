module

public import PeriodLogic.Arithmetic

@[expose] public section

/-!
# Real coordinates and Euclidean modulus in a sign formula
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Logic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Height SharpPeriods.Boxes Finset

variable {n m b d e : ℕ} {v w : RealSpace n → ℂ} {f g : RealSpace n → ℝ}

/-- Use the same arithmetic on the real axis. -/
def RealTerm (b d : ℕ) (f : RealSpace n → ℝ) : Prop := Term b d (fun x => (f x : ℂ))

theorem Written.term (h : Written 1 f) (hb : 2 ≤ b) : RealTerm b d f :=
  (Name.real h).term hb

theorem Name.norm (hv : Name v) (hw : Name w) (hb : 8 ≤ b) :
    Says b d (fun x => (‖v x‖ : ℂ) = w x) := by
  have h : Says b d (fun x => (w x).re*(w x).re = (v x).re*(v x).re + (v x).im*(v x).im) :=
    (hw.re.mul hw.re).eq ((hv.re.mul hv.re).add (hv.im.mul hv.im)) (by omega)
  refine (((hw.re.lt Written.zero (by omega)).neg.conj h).conj
    (Written.zero.eq hw.im (by omega))).iff fun x => ?_
  rw [Complex.ext_iff,Complex.ofReal_re,Complex.ofReal_im,not_lt]
  apply and_congr_left
  intro _
  have he := Complex.sq_norm (v x)
  rw [Complex.normSq_apply] at he
  have hp := norm_nonneg (v x)
  constructor
  · rintro ⟨h₁,h₂⟩
    nlinarith
  · intro hw
    rw [← hw]
    exact ⟨hp,by simpa only [pow_two] using he⟩

theorem Term.norm (hv : Term b d v) (hb : 8 ≤ b) : RealTerm b (d+1) (fun x => ‖v x‖) :=
  hv.binary hv (by omega) (fun z _ => (‖z‖ : ℂ)) fun h _ hw => h.norm hw hb

namespace RealTerm

theorem term (h : RealTerm b d f) : Term b d (fun x => (f x : ℂ)) := h

theorem up (h : RealTerm b d f) (hd : d ≤ e) : RealTerm b e f := h.term.up hd

theorem reindex (h : RealTerm b d f) (r : Fin n → Fin m) :
    RealTerm b d (fun x => f (x ∘ r)) := h.term.reindex r

theorem nat (k : ℕ) (hk : k+1 ≤ b) (hb : 2 ≤ b) :
    RealTerm b d (fun _ : RealSpace n => (k : ℝ)) :=
  (Term.nat k hk hb).congr fun _ => (Complex.ofReal_natCast k).symm

theorem zero (hb : 2 ≤ b) : RealTerm b d (fun _ : RealSpace n => 0) := Term.zero hb

theorem one (hb : 2 ≤ b) : RealTerm b d (fun _ : RealSpace n => 1) := Term.one hb

theorem mul (h : RealTerm b d f) (h' : RealTerm b d g) (hb : 8 ≤ b) :
    RealTerm b (d+1) (fun x => f x * g x) :=
  (h.term.mul h'.term hb).congr fun _ => (Complex.ofReal_mul ..).symm

theorem div (h : RealTerm b d f) (h' : RealTerm b d g) (hb : 8 ≤ b) :
    RealTerm b (d+1) (fun x => f x / g x) :=
  (h.term.div h'.term hb).congr fun _ => (Complex.ofReal_div ..).symm

theorem lt (h : RealTerm b d f) (h' : RealTerm b d g) (hb : 2 ≤ b) :
    Says b (d+1) (fun x => f x < g x) := h.term.re_lt h'.term hb

theorem le (h : RealTerm b d f) (h' : RealTerm b d g) (hb : 2 ≤ b) :
    Says b (d+1) (fun x => f x ≤ g x) := h.term.re_le h'.term hb

end RealTerm

end SharpPeriods.Logic
