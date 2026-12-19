module

public import SharpPfaffian.Geometry.Rate

@[expose] public section

/-!
# Primitive recursive iteration of scalar-stage bounds

The format and component exponent are passed separately.
At depth n the base estimate is queried on the nth iterate
of the format function. Bounded recursion processes the
return path in reverse order.
-/

namespace SharpLN.Triangular

set_option autoImplicit false

structure Schedule where
  format : ℕ → ℕ
  exponent : ℕ → ℕ → ℕ
  pf : Primrec format
  pe : Primrec₂ exponent
  mf : Monotone format
  me : Increasing₂ exponent
  enlarge : ∀ F, F ≤ format F
  down : ∀ F D, F ≤ exponent F D
  up : ∀ F D, D ≤ exponent F D

namespace Schedule

variable (s : Schedule) {h : ℕ → ℕ}

def next (h : ℕ → ℕ) (F : ℕ) := s.exponent (s.format F) (h (s.format F))

theorem next_mono (hh : Monotone h) : Monotone (s.next h) :=
  fun _ _ hf => s.me (s.mf hf) (hh (s.mf hf))

theorem next_primrec (hh : Primrec h) : Primrec (s.next h) := s.pe.comp s.pf (hh.comp s.pf)

theorem next_le (hh : Monotone h) (F : ℕ) : h F ≤ s.next h F :=
  (hh (s.enlarge F)).trans (s.up _ _)

def iterate (h : ℕ → ℕ) (n : ℕ) : ℕ → ℕ := (s.next^[n]) h

theorem iterate_next (h : ℕ → ℕ) (n : ℕ) : s.iterate h (n+1) = s.next (s.iterate h n) :=
  Function.iterate_succ_apply' _ _ _

theorem iterate_mono (hh : Monotone h) (n : ℕ) : Monotone (s.iterate h n) := by
  induction n with
  | zero => exact hh
  | succ n ih => rw [iterate_next]; exact s.next_mono ih

theorem iterate_depth (hh : Monotone h) (F : ℕ) : Monotone (fun n => s.iterate h n F) :=
  monotone_nat_of_le_succ fun n => by
    rw [iterate_next]
    exact s.next_le (s.iterate_mono hh n) F

private def descent (v : ℕ × ℕ) := (s.format^[v.1]) v.2

private theorem descent_primrec : Primrec s.descent :=
  Primrec.nat_iterate .fst .snd (s.pf.comp₂ .right)

private def ascent (h : ℕ → ℕ) (v : ℕ × ℕ) (m : ℕ) : ℕ :=
  Nat.rec (h (s.descent v)) (fun i a => s.exponent (s.descent (v.1-i,v.2)) a) m

private theorem ascent_primrec (hh : Primrec h) : Primrec₂ (s.ascent h) := by
  have ht : Primrec (fun w : (ℕ × ℕ) × (ℕ × ℕ) => (w.1.1-w.2.1,w.1.2)) :=
    (Primrec.nat_sub.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd)).pair (Primrec.snd.comp .fst)
  exact Primrec.nat_rec (hh.comp s.descent_primrec)
    (s.pe.comp (s.descent_primrec.comp ht) (Primrec.snd.comp .snd)).to₂

private theorem ascent_eq (h : ℕ → ℕ) (n F m : ℕ) (hm : m ≤ n) :
    s.ascent h (n,F) m = s.iterate h m ((s.format^[n-m]) F) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterate_next]
    change s.exponent ((s.format^[n-m]) F) (s.ascent h (n,F) m) = _
    rw [ih (by omega),next,show n-m = (n-(m+1))+1 by omega,Function.iterate_succ_apply']

theorem iterate_primrec (hh : Primrec h) : Primrec₂ (s.iterate h) := by
  have hi : Primrec₂ (fun n F => s.ascent h (n,F) n) :=
    ((s.ascent_primrec hh).comp .id .fst).to₂
  have he : (fun n F => s.ascent h (n,F) n) = s.iterate h := by
    funext n F
    rw [ascent_eq s h n F n le_rfl,Nat.sub_self,Function.iterate_zero_apply]
  rwa [he] at hi

end Schedule

theorem Controlled.schedule {r : Rate} {v : ℕ → ℕ} (hr : Controlled r) (pv : Primrec v) (mv : Monotone v) :
    ∃ s : Schedule, (∀ F, v F ≤ s.format F) ∧ ∀ h, Monotone h → ∀ F, r h F ≤ s.next h F := by
  obtain ⟨u,k,b⟩ := hr.bound
  let s : Schedule := {
    format := fun F => u F+v F
    exponent := fun F D => F+D+k F D
    pf := Primrec.nat_add.comp b.primrec pv
    pe := Primrec.nat_add.comp₂ Primrec.nat_add b.primrec₂
    mf := fun _ _ hx => Nat.add_le_add (b.mono hx) (mv hx)
    me := fun _ _ _ _ hx hy => Nat.add_le_add (Nat.add_le_add hx hy) (b.mono₂ hx hy)
    enlarge := fun F => (b.size F).trans (Nat.le_add_right _ _)
    down := fun _ _ => (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    up := fun _ _ => (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  }
  refine ⟨s,fun _ => Nat.le_add_left _ _,?_⟩
  intro h hh F
  have hu : u F ≤ s.format F := Nat.le_add_right _ _
  exact ((b.le h hh F).trans (b.mono₂ hu (hh hu))).trans (Nat.le_add_left _ _)

end SharpLN.Triangular
