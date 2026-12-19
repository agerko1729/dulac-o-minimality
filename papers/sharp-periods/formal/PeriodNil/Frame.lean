module

public import PeriodNil.Model

@[expose] public section

/-!
# A stable model with exponents independent of the prime
-/

namespace SharpPeriods.Nil

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Integral rows and coordinate operators
-/

section Operators

open Horizontal.Principal SharpPeriods.Lattice Boxes Weyl

variable {n r : ℕ}

structure Frame (A : Fin n → Matrix (Fin r) (Fin r) (FunctionField n)) where
  S : Subring (FunctionField n)
  stable : Generate.Stable ordinary S
  position : ∀ i, pos i ∈ S
  matrix : ∀ i a b, A i a b ∈ S

namespace Frame

variable {A : Fin n → Matrix (Fin r) (Fin r) (FunctionField n)} (B : Frame A)

def rows : AddSubgroup (Fin r → FunctionField n) where
  carrier := {v | ∀ j, v j ∈ B.S}
  zero_mem' := fun _ => B.S.zero_mem
  neg_mem' := fun h i => B.S.neg_mem (h i)
  add_mem' := fun h h' i => B.S.add_mem (h i) (h' i)

def basis (a : Fin r) : B.rows :=
  ⟨Pi.single a 1,fun i => by by_cases hi : i=a <;> simp [hi]⟩

def var (i : Fin n) : B.S := ⟨pos i,B.position i⟩

def scalar (a : B.S) : Op B.rows where
  toFun v := ⟨a.val • v.val,fun j => B.S.mul_mem a.property (v.property j)⟩
  map_zero' := Subtype.ext (smul_zero _)
  map_add' _ _ := Subtype.ext (smul_add ..)

def act : B.S →+* Op B.rows where
  toFun := B.scalar
  map_one' := AddMonoid.End.ext _ fun _ => Subtype.ext (one_smul _ _)
  map_mul' _ _ := AddMonoid.End.ext _ fun _ => Subtype.ext (mul_smul ..)
  map_zero' := AddMonoid.End.ext _ fun _ => Subtype.ext (zero_smul _ _)
  map_add' _ _ := AddMonoid.End.ext _ fun _ => Subtype.ext (add_smul ..)

def T (i : Fin n) : Op B.rows where
  toFun v := ⟨ordinary.row A i v.val,fun b => B.S.add_mem (B.stable i (v.property b))
    (show (∑ a, v.val a * A i a b) ∈ B.S from B.S.sum_mem (fun a _ => B.S.mul_mem (v.property a) (B.matrix i a b)))⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem product (i : Fin n) (a : B.S) :
    B.T i*B.act a = B.act a*B.T i+B.act ⟨ordinary.diff i a.val,B.stable i a.property⟩ := by
  refine AddMonoid.End.ext _ fun v => Subtype.ext ?_
  exact (ordinary.field_smul A i a.val v.val).trans (add_comm ..)

theorem weyl (h : ordinary.CommutingRows A) : Relations (B.act ∘ B.var) B.T where
  position i j := image_commutes B.act (B.var i) (B.var j)
  derivative i j := AddMonoid.End.ext _ fun v => Subtype.ext (h i j v.val)
  disjoint i j e := by
    have hh : (⟨ordinary.diff i (pos j),B.stable i (B.position j)⟩:B.S) = 0 :=
      Subtype.ext (by simp [e])
    change B.T i*B.act (B.var j) = B.act (B.var j)*B.T i
    change (⟨ordinary.diff i (B.var j).val,B.stable i (B.var j).property⟩:B.S) = _ at hh
    rw [B.product,hh,map_zero,add_zero]
  diagonal i := by
    have hh : (⟨ordinary.diff i (pos i),B.stable i (B.position i)⟩:B.S) = 1 :=
      Subtype.ext (by simp)
    change B.T i*B.act (B.var i) = B.act (B.var i)*B.T i+1
    change (⟨ordinary.diff i (B.var i).val,B.stable i (B.var i).property⟩:B.S) = _ at hh
    rw [B.product,hh,map_one]

theorem iterate (i : Fin n) (k : ℕ) (v : B.rows) :
    ((B.T i^k) v).val = (ordinary.row A i)^[k] v.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',apply_mul,Function.iterate_succ_apply']
    exact congrArg (ordinary.row A i) ih

theorem move {I : Type} [Fintype I] (j : I → Fin n) (w : I → ℕ) (u : Fin r) (c : ℕ)
    (h : ∀ b, (∑ i, ((2*w i:ℕ):FunctionField n)*pos (j i)*A (j i) u b)+
      (if u=b then (c:FunctionField n) else 0) = 0) :
    (2*euler w (B.act ∘ B.var ∘ j) (B.T ∘ j)+(c:Op B.rows)) (B.basis u) = 0 := by
  apply Subtype.ext
  funext b
  let f : Op B.rows →+ FunctionField n :=
    { toFun := fun T => (T (B.basis u)).val b
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  change f (2*euler w (B.act ∘ B.var ∘ j) (B.T ∘ j)+(c:Op B.rows)) = 0
  have he (i : I) : f (B.act (B.var (j i))*B.T (j i)) = pos (j i)*A (j i) u b := by
    change pos (j i)*(ordinary.row A (j i) (Pi.single u 1)) b = _
    rw [ordinary.acts_standard]
  have hc : f (c:Op B.rows) = if u=b then (c:FunctionField n) else 0 := by
    change (c • (Pi.single u 1 : Fin r → FunctionField n)) b = _
    by_cases h' : u=b <;> simp [h',eq_comm,nsmul_eq_mul]
  have ht (a : ℕ) (t : Op B.rows) : f ((a:Op B.rows)*t) = (a:FunctionField n)*f t := by
    rw [← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]
  rw [map_add,hc,show (2:Op B.rows)=↑(2:ℕ) from rfl,ht]
  simp only [euler,Function.comp_apply,map_sum,ht,he,Finset.mul_sum]
  simpa only [Nat.cast_mul,mul_assoc] using h b

end Frame

end Operators

/-!
## Integral models for the GKZ connection
-/

section FrameFacts

open Horizontal.Principal SharpPeriods.Lattice Boxes Weyl Volumes Connection

variable {m d l r : ℕ}

abbrev K (m d l : ℕ) := FunctionField (arity m d l)

abbrev Coeff (m d l r : ℕ) := Fin (arity m d l) → Matrix (Fin r) (Fin r) (K m d l)

structure FieldLaw (A : Coeff m d l r) : Prop where
  commute : ordinary.CommutingRows A
  scale : ∀ (a : Axis m l) (u : Fin r), ∃ c : ℕ, ∀ b,
    (∑ i : Index m d l, ((2*mult a i:ℕ):K m d l)*pos (index m d l i)*A (index m d l i) u b)+
      (if u=b then (c:K m d l) else 0) = 0
  box : ∀ a b i j k t, i.val+j.val=k.val+t.val → ∀ u : Fin r,
    ordinary.row A (index m d l (a,i)) (A (index m d l (b,j)) u) =
      ordinary.row A (index m d l (a,k)) (A (index m d l (b,t)) u)

theorem frame (A : Coeff m d l r) (s : Finset (K m d l)) :
    ∃ (B : Frame A) (t : Finset (K m d l)), Generate.close t = B.S ∧ (s:Set (K m d l)) ⊆ B.S := by
  classical
  let M (a : Fin (arity m d l) × Fin r × Fin r) := A a.1 a.2.1 a.2.2
  obtain ⟨t,ht,hs⟩ := model (s ∪ Finset.univ.image pos ∪ Finset.univ.image M)
  have hx i : pos i ∈ Generate.close t :=
    hs (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have ha i a b : A i a b ∈ Generate.close t :=
    hs (Finset.mem_union_right _ (Finset.mem_image_of_mem M (Finset.mem_univ (i,a,b))))
  exact ⟨⟨_,ht,hx,ha⟩,t,rfl,fun _ h => hs (Finset.mem_union_left _ (Finset.mem_union_left _ h))⟩

theorem certified_frame (A : Coeff m d l r) :
    ∃ (B : Frame A) (t : Finset (K m d l)) (k : Index m d l → ℕ),
      Generate.close t = B.S ∧ Certified (B.var ∘ index m d l) k := by
  let _ := (coefficients (n := arity m d l)).toAlgebra
  obtain ⟨s,k,h⟩ := specialize (pos_independent.comp (index m d l) (index m d l).injective)
  obtain ⟨B,t,ht,hB⟩ := frame A s
  exact ⟨B,t,k,ht,h B.S hB _ rfl⟩

theorem Weyl.Relations.reindex {I J R : Type} [Ring R] {X T : I → R}
    (h : Relations X T) (j : J → I) (hj : Function.Injective j) : Relations (X ∘ j) (T ∘ j) where
  position _ _ := h.position _ _
  derivative _ _ := h.derivative _ _
  disjoint _ _ e := h.disjoint _ _ (hj.ne e)
  diagonal _ := h.diagonal _

theorem Frame.division {A : Coeff m d l r} (B : Frame A) (h : FieldLaw A)
    {k : Index m d l → ℕ} (hc : Certified (B.var ∘ index m d l) k) {p : ℕ}
    (hp : p.Prime) (ho : Odd p) (i : Index m d l) (u b : Fin r) :
    ∃ x ∈ B.S, ((ordinary.row A (index m d l i))^[p*k i] (Pi.single u 1)) b = (p:K m d l)*x := by
  let j := index m d l
  let T := B.T ∘ j
  have hw := (B.weyl h.commute).reindex j j.injective
  have hd i a : ∃ b, T i*B.act a = B.act a*T i+B.act b := ⟨_,B.product (j i) a⟩
  have he (a : Axis m l) : ∃ c : ℕ, (2*euler (mult a) (B.act ∘ B.var ∘ j) T+(c:Op B.rows)) (B.basis u)=0 := by
    obtain ⟨c,h₀⟩ := h.scale a u
    exact ⟨c,B.move _ _ u c h₀⟩
  have hb a b i t k l (h₀ : i.val+t.val=k.val+l.val) :
      (T (a,i)*T (b,t)) (B.basis u) = (T (a,k)*T (b,l)) (B.basis u) := by
    apply Subtype.ext
    change ordinary.row A _ (ordinary.row A _ (Pi.single u 1)) = ordinary.row A _ (ordinary.row A _ (Pi.single u 1))
    rw [ordinary.acts_standard,ordinary.acts_standard]
    exact h.box a b i t k l h₀ u
  obtain ⟨w,hw'⟩ := row_division hc B.act T hd hw (B.basis u) he hb hp ho i
  have hh := congrArg (fun v : B.rows => v.val b) hw'.symm
  change ((B.T (j i) ^ _) (B.basis u)).val b = p • w.val b at hh
  rw [B.iterate,nsmul_eq_mul] at hh
  exact ⟨w.val b,w.property b,hh⟩

end FrameFacts

/-!
## A stable model with exponents independent of the prime
-/

section UniformModel

open Horizontal.Principal SharpPeriods.Lattice Boxes Weyl Volumes

variable {m d l r : ℕ}

structure UniformModel {n r : ℕ} (P : CPoly n) (C : Horizontal.Ordinary.Numerators n r)
    extends NilModel P C where
  position : ∀ i, pos i ∈ S
  exponent : Fin n → ℕ
  uniform : ∀ (p : ℕ), p.Prime → Odd p → ∀ i a b, ∃ x ∈ S,
    ((ordinary.row (rationalMatrix P C) i)^[p*exponent i] (Pi.single a 1)) b = (p : FunctionField n)*x

theorem field_nil {P : CPoly (arity m d l)} {C : Horizontal.Ordinary.Numerators (arity m d l) r}
    (h : FieldLaw (m := m) (d := d) (l := l) (rationalMatrix P C)) : Nonempty (UniformModel P C) := by
  obtain ⟨B,t,k,ht,hk⟩ := certified_frame (m := m) (d := d) (l := l) (rationalMatrix P C)
  let e := index m d l
  let u i := k (e.symm i)
  have he (p : ℕ) (hp : p.Prime) (ho : Odd p) (i) (a b : Fin r) : ∃ x ∈ B.S,
      ((ordinary.row (rationalMatrix P C) i)^[p*u i] (Pi.single a 1)) b = (p : K m d l)*x := by
    simpa only [e,Equiv.apply_symm_apply] using B.division h hk hp ho (e.symm i) a b
  refine ⟨⟨⟨B.S,⟨t,ht⟩,B.stable,B.matrix,?_⟩,B.position,u,he⟩⟩
  filter_upwards [eventually_gt_atTop 2] with p hp hp' i
  exact ⟨u i,he p hp' (hp'.odd_of_ne_two (by omega)) i⟩

end UniformModel

end
end SharpPeriods.Nil
