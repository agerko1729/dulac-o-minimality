module

public import PeriodTriangulation.Levels

@[expose] public section

/-!
# Linear interpolation with ties

A graph over a closed band is given by a cross
product equation and two interval constraints.
This description works also on a collapsed band.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open Set

open Function

variable {a b c d u v w : ℝ}

def between (a b c d u v : ℝ) : Prop :=
  u ∈ Icc a b ∧ v ∈ Icc c d ∧ (u-a)*(d-c) = (v-c)*(b-a)

namespace between

theorem symm (h : between a b c d u v) : between c d a b v u := ⟨h.2.1,h.1,h.2.2.symm⟩

theorem unique (h : between a b c d u v) (h' : between a b c d u w)
    (hab : a = b → c = d) : v = w := by
  by_cases he : a = b
  · have h'' := hab he
    exact le_antisymm (h.2.1.2.trans (h''.symm.le.trans h'.2.1.1)) (h'.2.1.2.trans (h''.symm.le.trans h.2.1.1))
  · exact sub_left_inj.mp (mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm he)) (h.2.2.symm.trans h'.2.2))

theorem left (h : a ≤ b) (h' : c ≤ d) : between a b c d a c := ⟨⟨le_rfl,h⟩,⟨le_rfl,h'⟩,by ring⟩

theorem right (h : a ≤ b) (h' : c ≤ d) : between a b c d b d := ⟨⟨h,le_rfl⟩,⟨h',le_rfl⟩,by ring⟩

theorem exists_right (hu : u ∈ Icc a b) (h : c ≤ d) : ∃ v, between a b c d u v := by
  let f : ℝ → ℝ := fun s => a+s*(b-a)
  have he : u ∈ Icc (f 0) (f 1) := by simpa [f] using hu
  obtain ⟨s,hs,rfl⟩ := intermediate_value_Icc zero_le_one (by fun_prop : ContinuousOn f (Icc 0 1)) he
  refine ⟨c+s*(d-c),hu,⟨le_add_of_nonneg_right (mul_nonneg hs.1 (sub_nonneg.mpr h)),?_⟩,?_⟩
  · have h' := mul_le_mul_of_nonneg_right hs.2 (sub_nonneg.mpr h)
    linarith
  · unfold f
    ring

end between

variable {X : Type*} [TopologicalSpace X] {k : ℕ}

namespace Levels

variable (H J : Levels X k)

def Aligned : Prop := ∀ x i j, H.val i x = H.val j x ↔ J.val i x = J.val j x

def link (i : ℕ) (x : X) (u v : ℝ) : Prop :=
  between (H.val i x) (H.val (i+1) x) (J.val i x) (J.val (i+1) x) u v

def couples (x : X) (u v : ℝ) : Prop := ∃ i ≤ k, H.link J i x u v

theorem couples_exists (x : X) (hu : u ∈ line) : ∃ v, H.couples J x u v := by
  obtain ⟨i,hi,h⟩ := H.layer_exists x hu
  obtain ⟨v,hv⟩ := between.exists_right h (J.step i x)
  exact ⟨v,i,hi,hv⟩

variable {H J} {x : X} {i j : ℕ}

theorem Aligned.symm (h : H.Aligned J) : J.Aligned H := fun x i j => (h x i j).symm

theorem couples.symm (h : H.couples J x u v) : J.couples H x v u := by
  obtain ⟨i,hi,h⟩ := h
  exact ⟨i,hi,between.symm h⟩

theorem couples.mem (h : H.couples J x u v) : v ∈ line := by
  obtain ⟨i,_,h⟩ := h
  exact J.layer_sub i x h.2.1

theorem Aligned.unique_lt (h : H.Aligned J) (hi : H.link J i x u v) (hj : H.link J j x u w)
    (hij : i < j) : v = w := by
  have hle := H.mono hij x
  have he := le_antisymm hle (hj.1.1.trans hi.1.2)
  have h₁ := le_antisymm hi.1.2 (hle.trans hj.1.1)
  have h₂ := h₁.trans he
  rw [h₁] at hi
  rw [h₂] at hj
  have h₃ := between.unique hi (between.right (H.step _ x) (J.step _ x)) (h x _ _).mp
  have h₄ := between.unique hj (between.left (H.step _ x) (J.step _ x)) (h x _ _).mp
  exact h₃.trans (((h x _ _).mp he).trans h₄.symm)

theorem Aligned.unique (h : H.Aligned J) (hv : H.couples J x u v) (hw : H.couples J x u w) : v = w := by
  obtain ⟨i,_,hi⟩ := hv
  obtain ⟨j,_,hj⟩ := hw
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact h.unique_lt hi hj hij
  · exact between.unique hi hj (h x _ _).mp
  · exact (h.unique_lt hj hi hij).symm

theorem link_closed (H J : Levels X k) (i : ℕ) :
    IsClosed {z : (X × line) × line | H.link J i z.1.1 z.1.2.val z.2.val} := by
  have hl (K : Levels X k) (j : ℕ) : Continuous (fun z : (X × line) × line => K.val j z.1.1) :=
    (K.continuous j).comp (continuous_fst.comp continuous_fst)
  have hu : Continuous (fun z : (X × line) × line => z.1.2.val) := by fun_prop
  have hv : Continuous (fun z : (X × line) × line => z.2.val) := by fun_prop
  exact ((isClosed_le (hl H _) hu).inter (isClosed_le hu (hl H _))).inter
    (((isClosed_le (hl J _) hv).inter (isClosed_le hv (hl J _))).inter
      (isClosed_eq ((hu.sub (hl H _)).mul ((hl J _).sub (hl J _)))
         ((hv.sub (hl J _)).mul ((hl H _).sub (hl H _)))))

def move (H J : Levels X k) (x : X) (u : line) : line :=
  ⟨(H.couples_exists J x u.2).choose,(H.couples_exists J x u.2).choose_spec.mem⟩

theorem moves (H J : Levels X k) (x : X) (u : line) : H.couples J x u.val (H.move J x u).val :=
  (H.couples_exists J x u.2).choose_spec

theorem Aligned.inverse (h : H.Aligned J) (x : X) (u : line) : J.move H x (H.move J x u) = u :=
  Subtype.ext (h.symm.unique (J.moves _ _ _) (H.moves _ _ _).symm)

theorem Aligned.continuous (h : H.Aligned J) : Continuous (uncurry (H.move J)) := by
  apply continuous_of_isClosed_graph
  have he : (uncurry (H.move J)).graph =
      ⋃ i : Fin (k+1), {z : (X × line) × line | H.link J i z.1.1 z.1.2.val z.2.val} := by
    ext ⟨⟨x,u⟩,v⟩
    simp only [mem_iUnion,mem_ofPred_eq]
    change H.move J x u = v ↔ _
    constructor
    · rintro rfl
      obtain ⟨i,hi,h'⟩ := H.moves J x u
      exact ⟨⟨i,by omega⟩,h'⟩
    · rintro ⟨i,hi⟩
      exact Subtype.ext (h.unique (H.moves _ _ _) ⟨i,by have := i.isLt; omega,hi⟩)
  rw [he]
  exact isClosed_iUnion_of_finite (fun i => H.link_closed J i)

def Aligned.homeo (h : H.Aligned J) : X × line ≃ₜ X × line where
  toFun z := (z.1,H.move J z.1 z.2)
  invFun z := (z.1,J.move H z.1 z.2)
  left_inv z := Prod.ext rfl (h.inverse z.1 z.2)
  right_inv z := Prod.ext rfl (h.symm.inverse z.1 z.2)
  continuous_toFun := continuous_fst.prodMk h.continuous
  continuous_invFun := continuous_fst.prodMk h.symm.continuous

end Levels


end SharpPeriods.Triangulating
