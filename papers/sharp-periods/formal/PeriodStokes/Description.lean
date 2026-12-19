module

public import PeriodStokes.Tuples

@[expose] public section

/-!
# Qualitative closure under projection of finite coordinate blocks
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

open Boxes

namespace Description

variable {n m : ℕ} {α : Type*} {P Q : RealSpace n → Prop}

namespace Described

theorem of_iff (hp : Described P) (h : ∀ x, P x ↔ Q x) : Described Q := by
  rwa [show P = Q from funext fun x => propext (h x)] at hp

theorem const (p : Prop) : Described (fun _ : RealSpace n => p) :=
  ⟨0,∅,fun _ _ _ => Iff.rfl,by simp,by simp⟩

theorem both (hp : Described P) (hq : Described Q) : Described (fun x => P x ∧ Q x) :=
  ⟨_,hp.choose_spec.inter hq.choose_spec⟩

theorem neg (hp : Described P) : Described (fun x => ¬P x) := ⟨_,Tests.compl hp.choose_spec⟩

theorem imp (hp : Described P) (hq : Described Q) : Described (fun x => P x → Q x) :=
  ⟨_,Tests.implies hp.choose_spec hq.choose_spec⟩

theorem all [Fintype α] {P : α → RealSpace n → Prop} (h : ∀ i, Described (P i)) :
    Described (fun x => ∀ i, P i x) := by
  choose d hd using h
  have hb (i) : Signs {x | P i x} (Finset.univ.sup d) := (hd i).mono (Finset.le_sup (Finset.mem_univ i))
  exact ⟨_,Tests.all hb⟩

theorem any [Fintype α] {P : α → RealSpace n → Prop} (h : ∀ i, Described (P i)) :
    Described (fun x => ∃ i, P i x) := by
  simpa only [not_forall,not_not] using (all (fun i => (h i).neg)).neg

theorem pull (h : Described P) {u : RealSpace m → RealSpace n} (hu : Tuple u) :
    Described (fun x => P (u x)) := by
  obtain ⟨d,hd,hp⟩ := Poly.finite hu
  exact ⟨_,h.choose_spec.pull (Tests.of_rep hp) hd⟩

/-- Variables in an arbitrary finite coordinate set may be hidden. -/
theorem ex [Fintype α] {Q : RealSpace n → (α → ℝ) → Prop}
    (h : ∀ {k} {p : RealSpace k → RealSpace n} {u : RealSpace k → α → ℝ},
      Copy p → Tuple u → Described (fun x => Q (p x) (u x))) :
    Described (fun x => ∃ y, Q x y) := by
  let f := Fintype.equivFin α
  let k := Fintype.card α
  let u (x : RealSpace (n+k)) := suffix x ∘ f
  obtain ⟨d,hd⟩ := h (Copy.left n k) (u := u) (fun i => Tuple.copy (Copy.right n k) (f i))
  have he : Described (fun x => ∃ y : RealSpace k, Q x (y ∘ f)) := by
    refine ⟨Tests.projectCost (n+k) d,?_⟩
    change Signs {x | Q (initial x) (suffix x ∘ f)} d at hd
    simpa only [mem_ofPred_eq,initial_append,suffix_append] using Tests.exBlock hd
  refine he.of_iff (fun x => ⟨fun ⟨_,hy⟩ => ⟨_,hy⟩,?_⟩)
  rintro ⟨y,hy⟩
  exact ⟨y ∘ f.symm,by simpa [Function.comp_def] using hy⟩

end Described

theorem Poly.eqv {f g : RealSpace n → ℝ} (hf : Poly f) (hg : Poly g) :
    Described (fun x => f x = g x) :=
  ((hf.le hg).both (hg.le hf)).of_iff (fun _ => ⟨fun h => le_antisymm h.1 h.2,fun h => ⟨h.le,h.ge⟩⟩)

theorem Tuple.eqv [Fintype α] {f g : RealSpace n → α → ℝ} (hf : Tuple f) (hg : Tuple g) :
    Described (fun x => f x = g x) :=
  (Described.all (fun i => (hf i).eqv (hg i))).of_iff (fun _ => funext_iff.symm)

end Description

end SharpPeriods.Stokes
