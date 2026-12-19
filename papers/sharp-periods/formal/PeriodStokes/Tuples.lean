module

public import PeriodCycles.Quantify

@[expose] public section

/-!
# Polynomial tuples with finite coordinate sets
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

open Boxes

namespace Description

variable {n m : ℕ} {α : Type*}

/-- Qualitative sign descriptions for comparisons of cycles.
The quantitative prices for integration still use explicit
bounds in the original family variables. -/
def Described (P : RealSpace n → Prop) := ∃ d, Signs {x | P x} d

def Poly (f : RealSpace n → ℝ) := ∃ d, Rep f d

def Tuple (f : RealSpace n → α → ℝ) := ∀ i, Poly (fun x => f x i)

namespace Poly

variable {f g : RealSpace n → ℝ}

theorem const (a : ℝ) : Poly (fun _ : RealSpace n => a) := ⟨0,Rep.const _ _⟩

theorem var (i : Fin n) : Poly (fun x => x i) := ⟨1,Rep.var _⟩

theorem shared (hf : Poly f) (hg : Poly g) : ∃ d, 1 ≤ d ∧ Rep f d ∧ Rep g d := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b+1,by omega,ha.mono (by omega),hb.mono (by omega)⟩

theorem add (hf : Poly f) (hg : Poly g) : Poly (fun x => f x + g x) := by
  obtain ⟨_,_,h,h'⟩ := hf.shared hg
  exact ⟨_,h.add h'⟩

theorem sub (hf : Poly f) (hg : Poly g) : Poly (fun x => f x - g x) := by
  obtain ⟨_,_,h,h'⟩ := hf.shared hg
  exact ⟨_,h.sub h'⟩

theorem mul (hf : Poly f) (hg : Poly g) : Poly (fun x => f x * g x) :=
  ⟨_,hf.choose_spec.mul hg.choose_spec⟩

theorem finite [Fintype α] {f : α → RealSpace n → ℝ} (hf : ∀ i, Poly (f i)) :
    ∃ d, 1 ≤ d ∧ ∀ i, Rep (f i) d := by
  choose d hd using hf
  exact ⟨Finset.univ.sup d + 1,by omega,fun i => (hd i).mono
    ((Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_succ _))⟩

theorem sum [Fintype α] {f : α → RealSpace n → ℝ} (hf : ∀ i, Poly (f i)) :
    Poly (fun x => ∑ i, f i x) :=
  ⟨_,Rep.sum (finite hf).choose_spec.2⟩

theorem pre (hf : Poly f) {u : RealSpace m → RealSpace n} (hu : Copy u) : Poly (f ∘ u) := by
  obtain ⟨d,p,hp,he⟩ := hf
  have h := Rep.evaluate hu p hp
  exact ⟨d,by simpa only [Function.comp_def,he] using h⟩

theorem le (hf : Poly f) (hg : Poly g) : Described (fun x => f x ≤ g x) := by
  obtain ⟨_,hd,h,h'⟩ := hf.shared hg
  exact ⟨_,Cycles.Tests.le h h' hd⟩

end Poly

theorem Tuple.copy {u : RealSpace n → RealSpace m} (hu : Copy u) : Tuple u := fun i => ⟨_,Rep.coordinate hu i⟩

theorem Tuple.pre {f : RealSpace n → α → ℝ} (hf : Tuple f) {u : RealSpace m → RealSpace n}
    (hu : Copy u) : Tuple (f ∘ u) := fun i => (hf i).pre hu

theorem Tuple.append {a b : ℕ} {f : RealSpace n → RealSpace a} {g : RealSpace n → RealSpace b}
    (hf : Tuple f) (hg : Tuple g) : Tuple (fun x => Fin.append (f x) (g x)) := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using hf j
  · simpa only [Fin.append_right] using hg j

end Description

end SharpPeriods.Stokes
