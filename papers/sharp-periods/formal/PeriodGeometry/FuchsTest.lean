module

public import PeriodGeometry.FreeLattice

@[expose] public section

/-!
# A scalar Fuchs criterion

Apply a monic split polynomial in the Euler derivative
to each of finitely many generating rows. Suppose the
result is the parameter times a regular linear
combination of its earlier derivatives. The cyclic
lattices are then tame. Their sum is a tame lattice.
-/

noncomputable section

set_option autoImplicit false

open Set

namespace SharpPeriods.Lattice

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem lower_le (N : Submodule R M) (t : R) : lower N t ≤ N := by
  rintro _ ⟨x,hx,rfl⟩
  exact N.smul_mem t hx

namespace EulerOp

variable (E : EulerOp R M)

theorem run_append (q p : List ℚ) (x : M) : E.run (q++p) x = E.run p (E.run q x) := by
  induction q generalizing x with
  | nil => rfl
  | cons a q ih =>
    rw [List.cons_append,run,run,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,ih]

theorem run_comm (q p : List ℚ) (x : M) : E.run q (E.run p x) = E.run p (E.run q x) := by
  induction p generalizing x with
  | nil => rfl
  | cons a p ih => rw [run,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,ih,run_step]

def cyclic (q : List ℚ) (x : M) :=
  Submodule.span R (range fun i : Fin q.length => E.run (q.take i.val) x)

theorem cyclic_fg (q : List ℚ) (x : M) : (E.cyclic q x).FG := Submodule.fg_span (finite_range _)

def Fuchs (x : M) := ∃ q : List ℚ, E.run q x ∈ lower (E.cyclic q x) E.t

theorem cyclic_mem {q : List ℚ} {x : M} (h : E.run q x ∈ lower (E.cyclic q x) E.t)
    (k : ℕ) : E.run (q.take k) x ∈ E.cyclic q x := by
  by_cases hk : k < q.length
  · exact Submodule.subset_span ⟨⟨k,hk⟩,rfl⟩
  rw [List.take_of_length_le (le_of_not_gt hk)]
  exact lower_le _ _ h

variable {E} {D : Operators R M ι} {e : ι} (H : E.Compatible D e)

include H in
theorem Compatible.cyclic_tame {q : List ℚ} {x : M} (h : E.run q x ∈ lower (E.cyclic q x) E.t) :
    E.Tame (E.cyclic q x) q := by
  let N := E.cyclic q x
  have hs : E.Stable N := by
    rw [Stable,H.axis]
    apply D.deriv_span le_rfl
    rintro _ ⟨i,rfl⟩
    have hh := E.cyclic_mem h (i.val+1)
    rw [List.take_succ_eq_append_getElem i.isLt,E.run_append] at hh
    change E.op (E.run (q.take i.val) x) - E.constants q[i.val] • E.run (q.take i.val) x ∈ N at hh
    have he := N.add_mem hh (N.smul_mem (E.constants q[i.val]) (E.cyclic_mem h i.val))
    rw [sub_add_cancel,H.axis] at he
    exact he
  refine H.tame_span hs ?_
  rintro _ ⟨i,rfl⟩
  rw [E.run_comm]
  exact E.run_mem (E.lower_stable hs) _ h

theorem Tame.sup {N P : Submodule R M} {q p : List ℚ} (h : E.Tame N q) (h' : E.Tame P p) :
    E.Tame (N ⊔ P) (q++p) := by
  constructor
  · intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,h.stable hy,_,h'.stable hz,rfl⟩
  · intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add,E.run_append,E.run_append,E.run_comm p q z]
    exact Submodule.add_mem _
      (lower_mono le_sup_left _ (E.run_mem (E.lower_stable h.stable) _ (h.factors hy)))
      (lower_mono le_sup_right _ (E.run_mem (E.lower_stable h'.stable) _ (h'.factors hz)))

include H in
theorem Compatible.fuchs_lattice {α : Type*} (s : Finset α) (x : α → M)
    (h : ∀ a ∈ s, E.Fuchs (x a)) :
    ∃ (N : Submodule R M) (q : List ℚ), N.FG ∧ (∀ a ∈ s, x a ∈ N) ∧ E.Tame N q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⊥,[],Submodule.fg_bot,by simp,?_⟩
    constructor
    · rintro x rfl; exact map_zero _
    · rintro x rfl; exact Submodule.zero_mem _
  | insert a s ha ih =>
    obtain ⟨N,q,hN,hn,ht⟩ := ih fun _ hk => h _ (Finset.mem_insert_of_mem hk)
    obtain ⟨p,hp⟩ := h a (Finset.mem_insert_self ..)
    let P := E.cyclic p (x a)
    refine ⟨P ⊔ N,p++q,(E.cyclic_fg _ _).sup hN,?_,(H.cyclic_tame hp).sup ht⟩
    rw [Finset.forall_mem_insert]
    exact ⟨(le_sup_left : P ≤ P ⊔ N) (E.cyclic_mem hp 0),fun i hi => (le_sup_right : N ≤ P ⊔ N) (hn i hi)⟩

end EulerOp

end SharpPeriods.Lattice