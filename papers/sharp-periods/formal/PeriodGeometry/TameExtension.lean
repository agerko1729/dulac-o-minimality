module

public import PeriodGeometry.FuchsTest

@[expose] public section

/-!
# Tame differential subquotients

Tameness of a vector means that it belongs to a
finite Euler-stable module with a split rational
annihilator modulo the parameter. It passes to images
and to saturated submodules.
-/

noncomputable section

set_option autoImplicit false

open Set

namespace SharpPeriods.Lattice.EulerOp

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (E : EulerOp R M) (F : EulerOp R N)

def FiniteOrbit (x : M) : Prop :=
  ∃ (L : Submodule R M) (q : List ℚ), L.FG ∧ x ∈ L ∧ E.Tame L q

def Everywhere : Prop := ∀ x, E.FiniteOrbit x

theorem finite_collect {α : Type*} (s : Finset α) (x : α → M)
    (h : ∀ i ∈ s, E.FiniteOrbit (x i)) :
    ∃ (L : Submodule R M) (q : List ℚ), L.FG ∧ (∀ i ∈ s, x i ∈ L) ∧ E.Tame L q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⊥,[],Submodule.fg_bot,by simp,?_⟩
    constructor
    · rintro y rfl; exact map_zero _
    · rintro y rfl; exact Submodule.zero_mem _
  | insert i s hi ih =>
    obtain ⟨A,p,ha,ha',ht⟩ := h i (Finset.mem_insert_self ..)
    obtain ⟨B,q,hb,hb',hs⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨A ⊔ B,p++q,ha.sup hb,?_,ht.sup hs⟩
    rw [Finset.forall_mem_insert]
    exact ⟨(le_sup_left : A ≤ A ⊔ B) ha',fun j hj => (le_sup_right : B ≤ A ⊔ B) (hb' j hj)⟩

structure Intertwines (f : M →ₗ[R] N) : Prop where
  constant : E.constants = F.constants
  param : E.t = F.t
  equation : ∀ x, f (E.op x) = F.op (f x)

namespace Intertwines

variable {E F} {f : M →ₗ[R] N} (H : E.Intertwines F f)

include H in
theorem step (a : ℚ) (x : M) : f (E.step a x) = F.step a (f x) := by
  rw [apply_step,apply_step,map_sub,map_smul,H.constant,H.equation]

include H in
theorem run (q : List ℚ) (x : M) : f (E.run q x) = F.run q (f x) := by
  induction q generalizing x with
  | nil => rfl
  | cons a q ih =>
    rw [EulerOp.run,EulerOp.run,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,ih,H.step]

include H in
theorem tame_map {L : Submodule R M} {q : List ℚ} (h : E.Tame L q) : F.Tame (L.map f) q := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,h.stable hx,H.equation x⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,he⟩ := h.factors hx
    change E.t • y = E.run q x at he
    rw [← H.run,← he,map_smul,H.param]
    exact lower_mem _ _ ⟨y,hy,rfl⟩

include H in
theorem finite_map {x : M} (h : E.FiniteOrbit x) : F.FiniteOrbit (f x) := by
  obtain ⟨L,q,hl,hx,ht⟩ := h
  exact ⟨_,q,hl.map _,⟨x,hx,rfl⟩,H.tame_map ht⟩

include H in
theorem quotient (h : E.Everywhere) (hf : Function.Surjective f) : F.Everywhere := by
  intro y
  obtain ⟨x,rfl⟩ := hf y
  exact H.finite_map (h x)

include H in
theorem tame_comap (hf : Function.Injective f) (hs : ∀ x, F.t • x ∈ f.range → x ∈ f.range)
    {L : Submodule R N} {q : List ℚ} (h : F.Tame L q) : E.Tame (L.comap f) q := by
  constructor
  · intro x hx
    change f (E.op x) ∈ L
    rw [H.equation]
    exact h.stable hx
  · intro x hx
    obtain ⟨y,hy,he⟩ := h.factors (show f x ∈ L from hx)
    change F.t • y = F.run q (f x) at he
    obtain ⟨z,hz⟩ := hs y ⟨E.run q x,(H.run q x).trans he.symm⟩
    have hz' : z ∈ L.comap f := by change f z ∈ L; rwa [hz]
    refine ⟨z,hz',hf ?_⟩
    change f (E.t • z) = f (E.run q x)
    rw [map_smul,H.param,hz,he,H.run]

include H in
theorem subobject [IsNoetherianRing R] (h : F.Everywhere) (hf : Function.Injective f)
    (hs : ∀ x, F.t • x ∈ f.range → x ∈ f.range) : E.Everywhere := by
  intro x
  obtain ⟨L,q,hl,hx,ht⟩ := h (f x)
  let B := L.comap f
  have hg : (B.map f).FG := hl.of_le (Submodule.map_le_iff_le_comap.mpr le_rfl)
  have hb : B.FG := by
    obtain ⟨m,y,hy⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hg
    have he (j) : ∃ u ∈ B, f u = y j := by
      change y j ∈ B.map f
      rw [← hy]; exact Submodule.subset_span (mem_range_self _)
    choose z hz he using he
    have hv : Submodule.span R (range z) = B := by
      refine le_antisymm (Submodule.span_le.mpr (range_subset_iff.mpr hz)) ?_
      intro w hw
      have ht : f w ∈ Submodule.span R (range y) := by rw [hy]; exact ⟨_,hw,rfl⟩
      obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp ht
      apply (Submodule.mem_span_range_iff_exists_fun R).mpr
      exact ⟨a,hf (by simp only [map_sum,map_smul,he,ha])⟩
    rw [← hv]; exact Submodule.fg_span (finite_range _)
  exact ⟨B,q,hb,hx,H.tame_comap hf hs ht⟩

end Intertwines

end SharpPeriods.Lattice.EulerOp

end

/-!
## Extensions of tame modules

Lift generators of a tame quotient lattice and
adjoin their differentiation and residue defects.
Tame lattices containing those finitely many kernel
vectors suffice.
-/

noncomputable section

set_option autoImplicit false

open Set

namespace SharpPeriods.Lattice.EulerOp.Intertwines

variable {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {E : EulerOp R M} {F : EulerOp R N}
    {D : Operators R M ι} {e : ι} {f : M →ₗ[R] N}
    (H : E.Intertwines F f) (h : E.Compatible D e) (hk : ∀ x, f x = 0 → E.FiniteOrbit x)

include H h hk in
theorem lift_span {α : Type*} [Fintype α] (w : α → M) {q : List ℚ}
    (hq : F.Tame ((Submodule.span R (range w)).map f) q) :
    ∃ (L : Submodule R M) (p : List ℚ), L.FG ∧ range w ⊆ L ∧ E.Tame L p := by
  classical
  let V := Submodule.span R (range w)
  have hw (j) : f (w j) ∈ V.map f := ⟨_,Submodule.subset_span (mem_range_self _),rfl⟩
  have ho (j) : ∃ v ∈ V, f (E.op (w j)-v) = 0 := by
    obtain ⟨v,hv,he⟩ := hq.stable (hw j)
    exact ⟨v,hv,by rw [map_sub,he,H.equation,sub_self]⟩
  have hp (j) : ∃ v ∈ V, f (E.run q (w j)-E.t • v) = 0 := by
    obtain ⟨_,⟨v,hv,rfl⟩,he⟩ := hq.factors (hw j)
    change F.t • f v = F.run q (f (w j)) at he
    exact ⟨v,hv,by rw [map_sub,map_smul,H.run,H.param,he,sub_self]⟩
  choose u hu ho using ho
  choose v hv hp using hp
  let a := fun i => E.op (w i)-u i
  let b := fun i => E.run q (w i)-E.t • v i
  obtain ⟨A,p,hA,ha,ht⟩ := E.finite_collect Finset.univ (Sum.elim a b)
    (by rintro (i|i) _; exact hk _ (ho i); exact hk _ (hp i))
  let B := V ⊔ A
  have hi : V ≤ B := le_sup_left
  have hj : A ≤ B := le_sup_right
  have hg : range w ⊆ (B : Set M) := fun _ hx => hi (Submodule.subset_span hx)
  have hs : E.Stable B := by
    have he : MapsTo E.op V B := by
      rw [h.axis]
      apply D.deriv_span hi
      rintro _ ⟨i,rfl⟩
      rw [← h.axis]
      have ht' := B.add_mem (hj (ha (.inl i) (Finset.mem_univ _))) (hi (hu i))
      change E.op (w i) - u i + u i ∈ B at ht'
      rwa [sub_add_cancel] at ht'
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact B.add_mem (he hy) (hj (ht.stable hz))
  have he : B = Submodule.span R (range w ∪ (A : Set M)) := by
    rw [Submodule.span_union,Submodule.span_eq]
  refine ⟨B,q++p,(Submodule.fg_span (finite_range w)).sup hA,hg,?_⟩
  rw [he]
  refine h.tame_span (he ▸ hs) ?_
  rw [← he]
  rintro x (⟨i,rfl⟩|hx)
  · have hi' : b i ∈ A := ha (.inr i) (Finset.mem_univ _)
    rw [E.run_append,show E.run q (w i) = b i + E.t • v i from (sub_add_cancel ..).symm,map_add]
    exact (lower B _).add_mem (lower_mono hj _ (ht.factors hi'))
      (E.run_mem (E.lower_stable hs) _ (lower_mem B _ (hi (hv i))))
  rw [E.run_append]
  exact lower_mono hj _ (ht.factors (E.run_mem ht.stable q hx))

include H h hk in
theorem lift_finite (hf : Function.Surjective f) {x : M} (hx : F.FiniteOrbit (f x)) :
    E.FiniteOrbit x := by
  obtain ⟨L,q,hl,hx',ht⟩ := hx
  obtain ⟨m,y,hy⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hl
  choose z hz using fun i => hf (y i)
  let w : Option (Fin m) → M := fun i => i.elim x z
  have he : (Submodule.span R (range w)).map f = L := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_)) ?_
    · rintro _ ⟨(_|i),rfl⟩
      · exact hx'
      change f (z i) ∈ L
      rw [hz,← hy]
      exact Submodule.subset_span (mem_range_self _)
    rw [← hy]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact ⟨_,Submodule.subset_span (mem_range_self (some i)),hz i⟩
  obtain ⟨A,p,hA,ha,hs⟩ := H.lift_span h hk w (he.symm ▸ ht)
  exact ⟨A,p,hA,ha (mem_range_self none),hs⟩

include H h hk in
theorem extension (hf : Function.Surjective f) (ht : F.Everywhere) : E.Everywhere :=
  fun x => H.lift_finite h hk hf (ht (f x))

end SharpPeriods.Lattice.EulerOp.Intertwines