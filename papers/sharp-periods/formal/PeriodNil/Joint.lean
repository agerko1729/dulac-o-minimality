module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import PeriodVolumes.Coordinates

@[expose] public section

/-!
# The homogeneous characteristic equations have no nonzero joint root
-/

namespace SharpPeriods.Nil

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Barycentric coordinates on the coefficient simplex
-/

section Bary

open Connection

variable {m d : ℕ}

abbrev Vertex (m : ℕ) := Fin (m+1)

def weight (a : Power m d) : Vertex m → ℕ :=
  Fin.cons (d-a.val.degree) a.val

@[simp] theorem wt_succ (a : Power m d) (i : Fin m) : weight a i.succ = a.val i :=
  Fin.cons_succ ..

theorem weight_sum (a : Power m d) : ∑ i, weight a i = d := by
  rw [Fin.sum_univ_succ]
  simp only [wt_succ]
  change d-a.val.degree + ∑ i, a.val i = d
  rw [← Finsupp.degree_eq_sum, Nat.sub_add_cancel a.property]

theorem weight_injective : Function.Injective (weight (m := m) (d := d)) := by
  intro a b h
  exact Subtype.ext (Finsupp.ext fun i => by simpa using congrFun h i.succ)

theorem reconstruct (a : Vertex m → ℕ) (h : ∑ i, a i = d) :
    ∃ b : Power m d, weight b = a := by
  let b := Finsupp.equivFunOnFinite.symm (fun i : Fin m => a i.succ)
  have he : b.degree = ∑ i : Fin m, a i.succ := by rw [Finsupp.degree_eq_sum]; rfl
  rw [Fin.sum_univ_succ, ← he] at h
  refine ⟨⟨b,by omega⟩,funext (Fin.cases ?_ ?_)⟩
  · change d-b.degree = a 0; omega
  exact fun i => by rw [wt_succ]; rfl

def corner (d : ℕ) (i : Vertex m) : Power m d :=
  (reconstruct (Pi.single i d) (by simp)).choose

theorem weight_corner (i : Vertex m) : weight (corner d i) = Pi.single i d :=
  (reconstruct (Pi.single i d) (by simp)).choose_spec

theorem weight_le (a : Power m d) (i : Vertex m) : weight a i ≤ d :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq (weight_sum a)

theorem other (a : Power m d) (i : Vertex m) (ha : a ≠ corner d i) :
    ∃ j, j ≠ i ∧ weight a j ≠ 0 := by
  by_contra! h
  apply ha
  apply weight_injective
  rw [weight_corner]
  funext j
  by_cases he : j = i
  · subst j
    have hh := Finset.sum_eq_single i (s := Finset.univ) (f := weight a)
      (fun k _ hk => h k hk) (fun hi => (hi (Finset.mem_univ _)).elim)
    rw [weight_sum] at hh
    simpa using hh.symm
  simp [he,h j he]

def Step (a b : Power m d) (i j : Vertex m) :=
  weight a + Pi.single j 1 = weight b + Pi.single i 1

theorem take_step (a : Power m d) (i j : Vertex m) (h : weight a i ≠ 0) :
    ∃ b, Step a b i j := by
  let u : Vertex m → ℕ := weight a + Pi.single j 1 - Pi.single i 1
  have he : weight a + Pi.single j 1 = u + Pi.single i 1 := by
    ext t
    simp only [u,Pi.add_apply,Pi.sub_apply]
    symm
    apply Nat.sub_add_cancel
    by_cases ht : t = i
    · subst t; simp only [Pi.single_eq_same]; omega
    simp [ht]
  have hs := congrArg (fun v : Vertex m → ℕ => ∑ i, v i) he
  simp only [Pi.add_apply,Finset.sum_add_distrib,weight_sum] at hs
  obtain ⟨b,hb⟩ := reconstruct (d := d) u (by simpa using hs.symm)
  exact ⟨b,by unfold Step; rwa [hb]⟩

theorem Step.target {a b : Power m d} {i j : Vertex m} (h : Step a b i j) (hn : i ≠ j) :
    weight b j = weight a j+1 := by
  simpa [hn,Ne.symm hn] using (congrFun h j).symm

theorem Step.box {a b c e : Power m d} {i j : Vertex m} (h : Step a b i j) (h' : Step c e j i) :
    a.val+c.val = b.val+e.val := by
  ext s
  have h₁ := congrFun h s.succ
  have h₂ := congrFun h' s.succ
  simp only [Pi.add_apply,wt_succ,Finsupp.add_apply] at *
  omega

end Bary

/-!
## Nonzero corner and reconstruction from its neighboring coefficients
-/

section Cone

open Connection Volumes

variable {m d l : ℕ} {F : Type} [Field F]

def Exchange (u : Index m d l → F) : Prop :=
  ∀ a b i j k t, i.val+j.val = k.val+t.val → u (a,i)*u (b,j) = u (a,k)*u (b,t)

theorem Exchange.corner_ne {u : Index m d l → F} (h : Exchange u) {a} {i : Vertex m} {b : Power m d}
    (hi : weight b i ≠ 0) (hb : u (a,b) ≠ 0) : u (a,corner d i) ≠ 0 := by
  generalize he : d-weight b i = k
  induction k using Nat.strong_induction_on generalizing b with
  | h k ih =>
    by_cases hc : b = corner d i
    · rwa [hc] at hb
    obtain ⟨j,hj,hj'⟩ := other b i hc
    obtain ⟨c,hc⟩ := take_step b j i hj'
    obtain ⟨e,h'⟩ := take_step b i j hi
    have hm := h a a b b c e (hc.box h')
    have ha := hc.target hj
    have hl := weight_le c i
    have hn : u (a,c) ≠ 0 := by intro hz; rw [hz,zero_mul] at hm; exact mul_ne_zero hb hb hm
    exact ih (d-weight c i) (by omega) (by omega) hn rfl

theorem Exchange.exists_corner {u : Index m d l → F} (h : Exchange u) (hn : u ≠ 0) :
    ∃ (a : Fin (l+2)) (i : Vertex m), u (a,corner d i) ≠ 0 := by
  obtain ⟨⟨a,b⟩,hb⟩ : ∃ t, u t ≠ 0 := by contrapose! hn; exact funext hn
  by_cases he : b = corner d (0 : Vertex m)
  · exact ⟨a,0,he ▸ hb⟩
  obtain ⟨j,_,hj⟩ := other b 0 he
  exact ⟨a,j,h.corner_ne hj hb⟩

theorem Exchange.normalized {u : Index m d l → F} (h : Exchange u) (q : F) :
    Exchange (fun t => u t/q) := by
  intro a b i j k t he
  simp only [div_mul_div_comm,h a b i j k t he]

def Neighbor (a : Fin (l+2)) (i : Vertex m) (s : Index m d l) :=
  s.1 = a ∧ ∃ j, j ≠ i ∧ Step (corner d i) s.2 i j

def Selected (u : Index m d l → F) (a : Fin (l+2)) (i : Vertex m) (s : Index m d l) :=
  u s ≠ 0 ∧ (s.2 = corner d i ∨ Neighbor a i s)

theorem Exchange.reconstruct {u : Index m d l → F} (h : Exchange u)
    {a : Fin (l+2)} {i : Vertex m} (ha : u (a,corner d i) = 1) (L : Subfield F)
    (hL : ∀ t, Selected u a i t → u t ∈ L) (s : Index m d l) : u s ∈ L := by
  obtain ⟨t,b⟩ := s
  generalize he : d-weight b i = k
  induction k using Nat.strong_induction_on generalizing b with
  | h k ih =>
    by_cases hu : u (t,b) = 0
    · rw [hu]; exact L.zero_mem
    by_cases hc : b = corner d i
    · exact hL _ ⟨hu,Or.inl hc⟩
    obtain ⟨j,hji,hj⟩ := other b i hc
    obtain ⟨c,hc⟩ := take_step b j i hj
    have hw := hc.target hji
    have hl := weight_le c i
    have hd : d ≠ 0 := by omega
    obtain ⟨e,h'⟩ := take_step (corner d i) i j (by simp [weight_corner,hd])
    have hm := h t a b (corner d i) c e (hc.box h')
    rw [ha,mul_one] at hm
    have he' : u (a,e) ≠ 0 := by intro hz; rw [hz,mul_zero] at hm; exact hu hm
    rw [hm]
    exact L.mul_mem (ih (d-weight c i) (by omega) c rfl) (hL _ ⟨he',Or.inr ⟨rfl,j,hji,h'⟩⟩)

theorem Step.unique {b c e : Power m d} {i j : Vertex m} (h : Step b c i j)
    (hh : Step b e i j) : c = e := weight_injective (add_right_cancel (h.symm.trans hh))

theorem Step.entry {c : Power m d} {i j k : Vertex m} (h : Step (corner d i) c i j) (hk : k ≠ i) :
    weight c k = if k = j then 1 else 0 := by
  simpa [weight_corner,Pi.single_apply,hk] using (congrFun h k).symm

end Cone

/-!
## An independent family cannot be recovered from fewer field generators
-/

section SpanDrop

variable {I F : Type} [Finite I] [Field F] [Algebra ℂ F]

theorem drop_one {x : I → F} (hx : AlgebraicIndependent ℂ x) (y : I → F) (i : I)
    (h : ∀ L : Subfield F, (∀ j, j ≠ i → y j ∈ L) → ∀ j, x j ∈ L) : False := by
  let M := AlgebraicIndependent.matroid ℂ F
  let A : Set I := univ \ {i}
  let B := y '' A
  let R := Algebra.adjoin ℂ B
  let C := Subalgebra.algebraicClosure R F
  let L : Subfield F := { C.toSubring with
    inv_mem' := fun {z} hz => (Subalgebra.mem_algebraicClosure R F).mpr
      ((Subalgebra.mem_algebraicClosure R F).mp hz).inv }
  have he : M.closure B = (L : Set F) := AlgebraicIndependent.matroid_closure_eq
  have hh : range x ⊆ M.closure B := by
    have hg : B ⊆ (L : Set F) := he ▸ M.subset_closure B (by simp [M])
    rw [he]
    exact range_subset_iff.mpr (h L (fun j hj => hg ⟨j,⟨mem_univ _,hj⟩,rfl⟩))
  have hi : M.Indep (range x) := AlgebraicIndependent.matroid_indep_iff.mpr hx.to_subtype_range
  have hl : (univ : Set I).encard ≤ A.encard := calc
    _ = (range x).encard := by rw [← image_univ,hx.injective.encard_image]
    _ = M.eRk (range x) := hi.eRk_eq_encard.symm
    _ ≤ M.eRk (M.closure B) := M.eRk_mono hh
    _ = M.eRk B := M.eRk_closure_eq _
    _ ≤ B.encard := M.eRk_le_encard _
    _ ≤ _ := encard_image_le _ _
  exact not_lt_of_ge hl (A.toFinite.encard_lt_encard (sdiff_singleton_ssubset.mpr (mem_univ _)))

end SpanDrop

/-!
## The homogeneous characteristic equations have no nonzero joint root
-/

section ProjectJoint

open Connection Volumes

variable {m d l : ℕ} {F : Type} [Field F] {x u : Index m d l → F}

def LabelSum (x u : Index m d l → F) :=
  ∀ a, ∑ b : Power m d, x (a,b)*u (a,b) = 0

def VertexSum (x u : Index m d l → F) :=
  ∀ j : Vertex m, ∑ t, (weight t.2 j : F)*x t*u t = 0

theorem LabelSum.normalized (h : LabelSum x u) (q : F) : LabelSum x (fun t => u t/q) := by
  intro a; simp only [← mul_div_assoc, ← Finset.sum_div, h a, zero_div]

theorem VertexSum.normalized (h : VertexSum x u) (q : F) : VertexSum x (fun t => u t/q) := by
  intro j; simp only [← mul_div_assoc, ← Finset.sum_div, h j, zero_div]

theorem missing_term {I : Type} [Fintype I] (L : Subfield F) {f : I → F} (hs : ∑ i, f i = 0) (i : I)
    (h : ∀ j, j ≠ i → f j ∈ L) : f i ∈ L := by
  classical
  rw [← Finset.sum_erase_add _ f (Finset.mem_univ i)] at hs
  rw [eq_neg_of_add_eq_zero_right hs]
  exact L.neg_mem (L.sum_mem fun j hj => h j (Finset.mem_erase.mp hj).1)

theorem recover {a : Fin (l+2)} {i : Vertex m} (he : LabelSum x u) (hv : VertexSum x u)
    (L : Subfield F) (hu : ∀ t, u t ∈ L) (hx : ∀ t, ¬ Selected u a i t → x t ∈ L) :
    ∀ t, x t ∈ L := by
  have hn (t : Index m d l) (ht : t.2 ≠ corner d i) : x t ∈ L := by
    by_cases hm : Selected u a i t
    swap
    · exact hx t hm
    obtain ⟨h₀,h₁,j,hj,h₂⟩ : u t ≠ 0 ∧ Neighbor a i t := ⟨hm.1,hm.2.resolve_left ht⟩
    have hh : (weight t.2 j : F)*x t*u t ∈ L := by
      refine missing_term L (hv j) t ?_
      intro s hs
      by_cases hz : Selected u a i s
      swap
      · exact L.mul_mem (L.mul_mem (natCast_mem _ _) (hx s hz)) (hu s)
      have hj' : weight s.2 j = 0 := by
        rcases hz.2 with h | ⟨h₁',k,_,h₂'⟩
        · simp [h, weight_corner,hj]
        have hk : j ≠ k := by
          rintro rfl
          exact hs (Prod.ext (h₁'.trans h₁.symm) (h₂'.unique h₂))
        simp [h₂'.entry hj,hk]
      rw [hj',Nat.cast_zero,zero_mul,zero_mul]
      exact L.zero_mem
    simp only [h₂.entry hj,↓reduceIte,Nat.cast_one,one_mul] at hh
    simpa [h₀] using L.div_mem hh (hu t)
  rintro ⟨t,b⟩
  by_cases ht : b = corner d i
  swap
  · exact hn _ ht
  by_cases h₀ : u (t,b) = 0
  · exact hx _ fun h => h.1 h₀
  have hh : x (t,b)*u (t,b) ∈ L := missing_term L (he t) b fun c hc =>
    L.mul_mem (hn (t,c) (by change c ≠ _; rwa [← ht])) (hu _)
  simpa [h₀] using L.div_mem hh (hu (t,b))

/-- Replacing the selected coefficients by normalized eigenvalues deletes
one generator. Quadratic exchanges recover every eigenvalue, then the
Euler equations recover the selected coefficients. -/
theorem joint_zero [Algebra ℂ F] (hx : AlgebraicIndependent ℂ x) (hh : Exchange u)
    (hl : LabelSum x u) (hv : VertexSum x u) : u = 0 := by
  classical
  by_contra hne
  obtain ⟨a,i,hi⟩ := hh.exists_corner hne
  let c := (a,corner d i)
  let v t := u t/u c
  have hc : v c = 1 := div_self hi
  have hsel : Selected v a i c := ⟨hc.trans_ne one_ne_zero,.inl rfl⟩
  let y t := if Selected v a i t then v t else x t
  apply drop_one hx y c
  intro L hL
  have hg : ∀ t, Selected v a i t → v t ∈ L := by
    intro t ht
    by_cases he : t = c
    · rw [he,hc]; exact L.one_mem
    simpa [y,ht] using hL t he
  refine recover (a := a) (i := i) (hl.normalized (u c)) (hv.normalized (u c)) L
    ((hh.normalized (u c)).reconstruct hc L hg) ?_
  intro t ht
  have he : t ≠ c := by intro he; subst t; exact ht hsel
  simpa only [y, ite_eq_right (show ¬ Selected v a i t from ht)] using hL t he

end ProjectJoint

end
end SharpPeriods.Nil
