module

public import PeriodAlteration.OrderBound

@[expose] public section

/-!
# Encoding a polynomial and counting its constants
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Fixed coordinates for auxiliary variables
-/

section Layout

namespace Circuit

class Layout (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  dim : ℕ
  iso : E ≃L[ℂ] Space dim

open Layout

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [Layout E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [Layout F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [Layout G]

abbrev vec (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [Layout E] : E ≃L[ℂ] Space (dim E) := Layout.iso

instance space (n : ℕ) : Layout (Space n) := ⟨n,ContinuousLinearEquiv.refl ..⟩

instance scalar : Layout ℂ where
  dim := 1
  iso := (show ℂ ≃ₗ[ℂ] Space 1 from
    { toFun := fun z _ => z, invFun := fun c => c 0, left_inv := fun _ => rfl
      right_inv := fun z => funext fun _ => congrArg z (Subsingleton.elim _ _)
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }).toContinuousLinearEquiv

instance prod : Layout (E × F) :=
  ⟨dim E + dim F,((vec E).prodCongr (vec F)).trans (splitSpace (dim E) (dim F)).symm⟩

abbrev atCoord (i : Fin (dim E)) (x : E) := vec E x i

@[simp] theorem dim_space (n : ℕ) : dim (Space n) = n := rfl
@[simp] theorem dim_scalar : dim ℂ = 1 := rfl
@[simp] theorem dim_prod : dim (E × F) = dim E + dim F := rfl

@[simp] theorem vec_space {n : ℕ} (x : Space n) : vec (Space n) x = x := rfl
@[simp] theorem vec_scalar (x : ℂ) (i) : vec ℂ x i = x := rfl

theorem vec_prod (x : E × F) :
    splitSpace (dim E) (dim F) (vec (E × F) x) = (vec E x.1,vec F x.2) :=
  (splitSpace _ _).apply_symm_apply _

@[simp] theorem at_first (x : E × F) (i : Fin (dim E)) :
    atCoord (i.castAdd (dim F)) x = atCoord i x.1 :=
  congrArg (fun t => t.1 i) (vec_prod x)

@[simp] theorem at_last (x : E × F) (i : Fin (dim F)) :
    atCoord (i.natAdd (dim E)) x = atCoord i x.2 :=
  congrArg (fun t => t.2 i) (vec_prod x)

theorem finite (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [Layout E] : FiniteDimensional ℂ E :=
  (vec E).symm.toLinearEquiv.finiteDimensional

/-- The input coefficients can be chosen once per descent. Arithmetic
expressions use this fixed finite set of constants. -/
structure Palette where
  values : Finset ℂ
  zero : 0 ∈ values
  one : 1 ∈ values
  neg : -1 ∈ values

inductive Wire (C : Palette) : ℕ → (E → ℂ) → Prop where
  | const {c : ℂ} (h : c ∈ C.values) : Wire C 0 (fun _ => c)
  | var (i : Fin (dim E)) : Wire C 0 (atCoord i)
  | add {k : ℕ} {f g : E → ℂ} : Wire C k f → Wire C k g → Wire C (k+1) (fun z => f z+g z)
  | mul {k : ℕ} {f g : E → ℂ} : Wire C k f → Wire C k g → Wire C (k+1) (fun z => f z*g z)
  | mono {k l : ℕ} {f : E → ℂ} : Wire C k f → k ≤ l → Wire C l f

def Map (C : Palette) (k : ℕ) (f : E → F) := ∀ i, Wire C k (fun z => atCoord i (f z))

end Circuit

end Layout

/-!
## Arithmetic with a finite set of coefficients
-/

section Wires

namespace Circuit

open Layout

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [Layout E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [Layout F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [Layout G]
  {C : Palette} {k l : ℕ}

theorem Wire.poly {f : E → ℂ} (h : Wire C k f) : PolyMap f := by
  induction h with
  | const _ => exact .const _
  | var i => exact (axis_poly i).comp (.linear (vec E).toContinuousLinearMap)
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | mono _ _ a => exact a

theorem Map.poly {f : E → F} (h : Map C k f) : PolyMap f := by
  have ha : PolyMap (fun x => vec F (f x)) := PolyMap.pi fun i => (h i).poly
  simpa using ha.post (vec F).symm.toContinuousLinearMap

theorem Map.mono {f : E → F} (h : Map C k f) (hk : k ≤ l) : Map C l f :=
  fun i => (h i).mono hk

theorem Wire.asMap {f : E → ℂ} (h : Wire C k f) : Map C k f := fun _ => h

theorem Map.wire {f : E → ℂ} (h : Map C k f) : Wire C k f := h (⟨0,Nat.zero_lt_one⟩ : Fin 1)

theorem Map.identity : Map C 0 (id : E → E) := fun _ => .var _

theorem Map.zero : Map C 0 (fun _ : E => (0 : F)) := by
  intro i
  simp only [atCoord,map_zero,Pi.zero_apply]
  exact .const C.zero

theorem Map.fst : Map C 0 (Prod.fst : E × F → E) := by
  intro i
  simpa only [← at_first] using (Wire.var (E := E × F) (C := C) (i.castAdd (dim F)))

theorem Map.snd : Map C 0 (Prod.snd : E × F → F) := by
  intro i
  simpa only [← at_last] using (Wire.var (E := E × F) (C := C) (i.natAdd (dim E)))

theorem Map.pair {f : E → F} {g : E → G} (a : Map C k f) (b : Map C k g) :
    Map C k (fun z => (f z,g z)) := by
  intro i
  change Fin (dim F + dim G) at i
  cases i using Fin.addCases with
  | left j => simpa only [at_first] using a j
  | right j => simpa only [at_last] using b j

theorem Wire.comp {g : F → ℂ} {f : E → F} (h : Wire C k g) (a : Map C l f) :
    Wire C (l+k) (fun z => g (f z)) := by
  induction h with
  | const hc => exact (Wire.const hc).mono (Nat.zero_le _)
  | var i => exact a i
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ _ h₁ h₂ => exact h₁.mul h₂
  | mono _ hk h₁ => exact h₁.mono (Nat.add_le_add_left hk _)

theorem Map.comp {g : F → G} {f : E → F} (h : Map C k g) (a : Map C l f) :
    Map C (l+k) (fun z => g (f z)) := fun i => (h i).comp a

theorem Map.pre {g : F → G} {f : E → F} (h : Map C k g) (a : Map C 0 f) :
    Map C k (fun z => g (f z)) := by simpa using h.comp a

theorem Map.post {g : F → G} {f : E → F} (h : Map C k f) (a : Map C 0 g) :
    Map C k (fun z => g (f z)) := a.comp h

theorem Map.add {f g : E → F} (a : Map C k f) (b : Map C k g) :
    Map C (k+1) (fun z => f z + g z) := by
  intro i
  simpa only [atCoord,map_add,Pi.add_apply] using (a i).add (b i)

theorem Wire.neg {f : E → ℂ} (a : Wire C k f) : Wire C (k+1) (fun z => -f z) := by
  simpa using ((Wire.const C.neg).mono (Nat.zero_le _)).mul a

theorem Map.neg {f : E → F} (a : Map C k f) : Map C (k+1) (fun z => -f z) := by
  intro i
  simpa only [atCoord,map_neg,Pi.neg_apply] using (a i).neg

theorem Map.sub {f g : E → F} (a : Map C k f) (b : Map C k g) :
    Map C (k+2) (fun z => f z-g z) := by
  simpa only [sub_eq_add_neg] using (a.mono (Nat.le_succ k)).add b.neg

theorem Map.mul {f g : E → ℂ} (a : Map C k f) (b : Map C k g) :
    Map C (k+1) (fun z => f z * g z) := (a.wire.mul b.wire).asMap

end Circuit

end Wires

/-!
## Bounds for finite sums, products and powers
-/

section Arith

namespace Circuit

open Layout

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [Layout E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [Layout F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [Layout G]
  {C : Palette} {k l : ℕ}

theorem Wire.more {D : Palette} {f : E → ℂ} (h : Wire C k f) (hC : C.values ⊆ D.values) :
    Wire D k f := by
  induction h with
  | const hc => exact .const (hC hc)
  | var i => exact .var i
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | mono _ hk a => exact a.mono hk

theorem Map.more {D : Palette} {f : E → F} (h : Map C k f) (hC : C.values ⊆ D.values) :
    Map D k f := fun i => (h i).more hC

theorem Map.const {c : ℂ} (h : c ∈ C.values) : Map C 0 (fun _ : E => c) := (Wire.const h).asMap

theorem Map.var (i : Fin (dim E)) : Map C 0 (atCoord (E := E) i) := (Wire.var i).asMap

theorem Map.pi {n : ℕ} {f : E → Space n} (hf : ∀ i, Map C k (fun t => f t i)) : Map C k f :=
  fun i => (hf i).wire

theorem Map.coord {f : E → F} (h : Map C k f) (i : Fin (dim F)) :
    Map C k (fun t => atCoord i (f t)) := (h i).asMap

theorem Map.vec : Map C 0 (Circuit.vec E) := fun _ => .var _

theorem Map.unpack : Map C 0 (Circuit.vec E).symm := by
  intro i
  simp only [atCoord,ContinuousLinearEquiv.apply_symm_apply]
  exact Wire.var (E := Space (dim E)) i

theorem Map.smul {f : E → ℂ} {g : E → F} (h : Map C k f) (a : Map C k g) :
    Map C (k+1) (fun z => f z • g z) := by
  intro i
  simpa only [atCoord,map_smul,Pi.smul_apply,smul_eq_mul] using h.wire.mul (a i)

theorem Map.pow {f : E → ℂ} (h : Map C k f) (d : ℕ) : Map C (k+d) (fun t => f t^d) := by
  induction d with
  | zero => simpa using (Map.const (E := E) C.one).mono (Nat.zero_le k)
  | succ d ih =>
    simp only [pow_succ]
    exact ih.mul (h.mono (Nat.le_add_right ..))

theorem Map.sum {I : Type*} (s : Finset I) {f : I → E → F} (h : ∀ i ∈ s, Map C k (f i)) :
    Map C (k+s.card) (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Map.zero (E := E) (F := F) (C := C)).mono (Nat.zero_le k)
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi]
    exact ((h i (Finset.mem_insert_self ..)).mono (Nat.le_add_right _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Map.prod {I : Type*} (s : Finset I) {f : I → E → ℂ} (h : ∀ i ∈ s, Map C k (f i)) :
    Map C (k+s.card) (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Map.const (E := E) C.one).mono (Nat.zero_le k)
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi]
    exact ((h i (Finset.mem_insert_self ..)).mono (Nat.le_add_right _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Map.mon {n : ℕ} (a : Exp n) : Map C (degree a+n) (Alteration.mon a) := by
  have he (i : Fin n) : a i ≤ degree a := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have ha (i : Fin n) : Map C (degree a) (fun z : Space n => z i ^ a i) := by
    exact ((Map.var (E := Space n) i).pow _).mono (by simpa using he i)
  change Map C (degree a+n) (fun z : Space n => ∏ i, z i ^ a i)
  simpa using Map.prod Finset.univ (fun i _ => ha i)

end Circuit

end Arith

/-!
## Encoding a polynomial and counting its constants
-/

section Palette

namespace Circuit

open MvPolynomial Layout

variable {n D : ℕ} {P : Boxes.CPoly n} {C : Palette}

theorem exponent_le {i : Fin n} {s : Fin n →₀ ℕ} (hs : s ∈ P.support) : s i ≤ P.totalDegree := by
  by_cases h : i ∈ s.support
  · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) h).trans (le_totalDegree hs)
  simpa only [not_ne_iff.mp (Finsupp.mem_support_iff.not.mp h)] using Nat.zero_le P.totalDegree

theorem support_bound (h : P.totalDegree ≤ D) : P.support.card ≤ (D+1)^n := by
  let v : P.support → Fin n → Fin (D+1) := fun s i => ⟨s.val i,Nat.lt_succ_of_le ((exponent_le s.2).trans h)⟩
  have hi : Function.Injective v := by
    intro a b he
    apply Subtype.ext
    ext i
    exact congrArg (fun z => (z i).val) he
  simpa using Fintype.card_le_of_injective v hi

def constants (P : Boxes.CPoly n) : Finset ℂ := P.support.image fun j => P.coeff j

theorem constants_bound (h : P.totalDegree ≤ D) : (constants P).card ≤ (D+1)^n :=
  Finset.card_image_le.trans (support_bound h)

theorem Map.mv (hP : P.totalDegree ≤ D) (h : constants P ⊆ C.values) :
    Map C (D+n+1+(D+1)^n) (pol P) := by
  have he : pol P = fun t => ∑ a ∈ P.support, P.coeff a * ∏ j ∈ a.support, t j ^ a j := by
    ext t
    unfold pol
    nth_rw 1 [P.as_sum]
    simp only [map_sum,eval_monomial,Finsupp.prod]
  rw [he]
  refine (Map.sum _ (k := D+n+1) ?_).mono (Nat.add_le_add_left (support_bound hP) _)
  intro a ha
  have h₀ : P.coeff a ∈ C.values := h (Finset.mem_image_of_mem _ ha)
  have h₁ (i : Fin n) : Map C D (fun t : Space n => t i ^ a i) := by
    exact ((Map.var (E := Space n) i).pow _).mono (by simpa only [zero_add] using (exponent_le ha).trans hP)
  have hs : a.support.card ≤ n := by simpa using Finset.card_le_univ a.support
  exact ((Map.const h₀).mono (Nat.zero_le _)).mul
    ((Map.prod a.support fun i _ => h₁ i).mono (Nat.add_le_add_left hs D))

def Palette.enlarge (C : Palette) (s : Finset ℂ) : Palette :=
  ⟨C.values ∪ s,Finset.mem_union_left _ C.zero,Finset.mem_union_left _ C.one,Finset.mem_union_left _ C.neg⟩

theorem Palette.more (C : Palette) (s : Finset ℂ) : C.values ⊆ (C.enlarge s).values := Finset.subset_union_left

theorem Palette.added (C : Palette) (s : Finset ℂ) : s ⊆ (C.enlarge s).values := Finset.subset_union_right

theorem Palette.size (C : Palette) (s : Finset ℂ) : (C.enlarge s).values.card ≤ C.values.card+s.card :=
  Finset.card_union_le ..

end Circuit

end Palette

end
end SharpPeriods.Alteration
