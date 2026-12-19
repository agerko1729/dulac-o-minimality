module

public import SharpPfaffian.Geometry.Budget

@[expose] public section

/-!
# Uniform bounds for a single stage

A stage may query the preceding rate at formats fixed independently
of that rate. Finite combinations of such queries by monotone
primitive recursive operations have a bound using just one query.
This restriction avoids iterating an unknown function when the
number of stages itself varies.
-/

namespace SharpLN.Triangular

set_option autoImplicit false

abbrev Rate := (ℕ → ℕ) → ℕ → ℕ

def Increasing₂ (k : ℕ → ℕ → ℕ) : Prop :=
  ∀ ⦃a b x y⦄, a ≤ b → x ≤ y → k a x ≤ k b y

structure RateBound (r : Rate) (u : ℕ → ℕ) (k : ℕ → ℕ → ℕ) : Prop where
  primrec : Primrec u
  mono : Monotone u
  size : ∀ x, x ≤ u x
  primrec₂ : Primrec₂ k
  mono₂ : Increasing₂ k
  le : ∀ h, Monotone h → ∀ F, r h F ≤ k (u F) (h (u F))

/-- Arithmetic of monotone estimates using the previous stage
as a parameter. The argument of a parameter call is fixed. -/
inductive Controlled : Rate → Prop where
  | fixed {u : ℕ → ℕ} : Primrec u → Monotone u → Controlled (fun _ F => u F)
  | query : Controlled (fun h F => h F)
  | shift {u : ℕ → ℕ} {r : Rate} : Controlled r → Primrec u → Monotone u →
      Controlled (fun h F => r h (u F))
  | binary {k : ℕ → ℕ → ℕ} {r s : Rate} : Primrec₂ k → Increasing₂ k →
      Controlled r → Controlled s → Controlled (fun h F => k (r h F) (s h F))

namespace Controlled

variable {r s : Rate}

theorem const (n : ℕ) : Controlled (fun _ _ => n) := .fixed (.const _) monotone_const

theorem add (hr : Controlled r) (hs : Controlled s) : Controlled (fun h F => r h F+s h F) :=
  .binary Primrec.nat_add (fun _ _ _ _ hx hy => Nat.add_le_add hx hy) hr hs

theorem mul (hr : Controlled r) (hs : Controlled s) : Controlled (fun h F => r h F*s h F) :=
  .binary Primrec.nat_mul (fun _ _ _ _ hx hy => Nat.mul_le_mul hx hy) hr hs

theorem padded (hr : Controlled r) : Controlled (fun h => Triangular.padded (r h)) :=
  (hr.add ((const 16).mul (.fixed .id monotone_id))).add (const 16)

theorem mono (hr : Controlled r) {h : ℕ → ℕ} (hh : Monotone h) : Monotone (r h) := by
  induction hr with
  | fixed _ hu => exact hu
  | query => exact hh
  | shift _ _ hu ih => exact ih.comp hu
  | binary _ hk _ _ ih ih' => exact fun _ _ hx => hk (ih hx) (ih' hx)

theorem primrec (hr : Controlled r) {h : ℕ → ℕ} (hh : Primrec h) : Primrec (r h) := by
  induction hr with
  | fixed hu _ => exact hu
  | query => exact hh
  | shift _ hu _ ih => exact ih.comp hu
  | binary hk _ _ _ ih ih' => exact hk.comp ih ih'

theorem bound (hr : Controlled r) : ∃ u k, RateBound r u k := by
  induction hr with
  | @fixed u hu mu =>
    refine ⟨fun F => F+u F,fun a _ => a,Primrec.nat_add.comp .id hu,
      fun _ _ hx => Nat.add_le_add hx (mu hx),fun _ => Nat.le_add_right _ _,.left,?_,?_⟩
    · exact fun _ _ _ _ hx _ => hx
    · exact fun _ _ _ => Nat.le_add_left _ _
  | query =>
    exact ⟨id,fun _ a => a,.id,monotone_id,fun _ => le_rfl,.right,
      fun _ _ _ _ _ hy => hy,fun _ _ _ => le_rfl⟩
  | @shift t r _ hp hm hi =>
    obtain ⟨u,k,b⟩ := hi
    refine ⟨fun F => F+u (t F),k,Primrec.nat_add.comp .id (b.primrec.comp hp),
      fun _ _ hx => Nat.add_le_add hx (b.mono (hm hx)),fun _ => Nat.le_add_right _ _,b.primrec₂,b.mono₂,?_⟩
    intro h hh F
    have hf := Nat.le_add_left (u (t F)) F
    exact (b.le h hh (t F)).trans (b.mono₂ hf (hh hf))
  | @binary k r s hp hm _ _ hi hj =>
    obtain ⟨u,a,ha⟩ := hi
    obtain ⟨v,b,hb⟩ := hj
    refine ⟨fun F => u F+v F,fun x y => k (a x y) (b x y),Primrec.nat_add.comp ha.primrec hb.primrec,
      fun _ _ hx => Nat.add_le_add (ha.mono hx) (hb.mono hx),
      fun F => (ha.size F).trans (Nat.le_add_right _ _),hp.comp₂ ha.primrec₂ hb.primrec₂,?_,?_⟩
    · exact fun _ _ _ _ hx hy => hm (ha.mono₂ hx hy) (hb.mono₂ hx hy)
    intro h hh F
    have hu := Nat.le_add_right (u F) (v F)
    have hv := Nat.le_add_left (v F) (u F)
    exact hm ((ha.le h hh F).trans (ha.mono₂ hu (hh hu)))
      ((hb.le h hh F).trans (hb.mono₂ hv (hh hv)))

end Controlled
end SharpLN.Triangular
