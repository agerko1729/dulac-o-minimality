module

public import PeriodDiagram.Total
public import PeriodCycles.Natural

@[expose] public section

/-!
# Number and admissibility of simplex maps

A single charge bounds the number of nonzero terms.
Eligibility of a generator can impose any independent
bound on the graph of the simplex. Coefficients are
unrestricted complex scalars.
-/

noncomputable section

set_option autoImplicit false

open Set SharpPeriods.Cycles.Chains

namespace SharpPeriods.Diagram

variable {α β ι : Type}

structure Limited (P : Set α) (b : ℕ) (z : Free α) : Prop where
  belongs : z ∈ supports P
  count : z.support.card ≤ b

namespace Limited

variable {P Q : Set α} {S : Set β} {b c : ℕ} {x y : Free α}

theorem larger (h : Limited P b x) (he : P ⊆ Q) (hc : b ≤ c) : Limited Q c x :=
  ⟨fun _ hi => he (h.belongs hi),h.count.trans hc⟩

theorem widen (h : Limited P b x) (hc : b ≤ c) : Limited P c x := h.larger Subset.rfl hc

theorem zero : Limited P b 0 := ⟨(supports P).zero_mem,by simp⟩

theorem atom {a : α} (h : a ∈ P) : Limited P 1 (Cycles.Chains.atom a) :=
  ⟨supported_atom h,by simp [Cycles.Chains.atom]⟩

theorem smul (h : Limited P b x) (a : ℂ) : Limited P b (a • x) :=
  ⟨(supports P).smul_mem a h.belongs,(Finset.card_le_card Finsupp.support_smul).trans h.count⟩

theorem neg (h : Limited P b x) : Limited P b (-x) := by simpa using h.smul (-1)

theorem add (h : Limited P b x) (g : Limited P c y) : Limited P (b+c) (x+y) := by
  classical
  refine ⟨(supports P).add_mem h.belongs g.belongs,?_⟩
  exact ((Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le ..)).trans (Nat.add_le_add h.count g.count)

theorem sub (h : Limited P b x) (g : Limited P c y) : Limited P (b+c) (x-y) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

theorem sum (s : Finset ι) {z : ι → Free α} (h : ∀ i ∈ s, Limited P b (z i)) :
    Limited P (s.card*b) (∑ i ∈ s, z i) := by
  classical
  refine ⟨(supports P).sum_mem (fun i hi => (h i hi).belongs),?_⟩
  refine (Finset.card_le_card Finsupp.support_finsetSum).trans (Finset.card_biUnion_le.trans ?_)
  simpa using Finset.sum_le_sum (s := s) (fun i hi => (h i hi).count)

theorem indexed {k : ℕ} {z : Fin k → Free α} (h : ∀ i, Limited P b (z i)) :
    Limited P (k*b) (∑ i, z i) := by simpa using sum Finset.univ (fun i _ => h i)

theorem apply (h : Limited P b x) (f : Free α →ₗ[ℂ] Free β)
    (hf : ∀ i ∈ P, Limited S c (f (Cycles.Chains.atom i))) : Limited S (b*c) (f x) := by
  rw [← sum_atoms x,map_sum]
  have hk i (hi : i ∈ x.support) := (hf i (h.belongs hi)).smul (x i)
  simp only [map_smul]
  exact (sum _ hk).widen (Nat.mul_le_mul_right _ h.count)

theorem push (h : Limited P b x) (g : α → β) (hg : MapsTo g P S) :
    Limited S b (Cycles.Chains.push g x) := by
  have ht (i) (hi : i ∈ P) : Limited S 1 (Cycles.Chains.push g (Cycles.Chains.atom i)) := by
    rw [push_atom]; exact atom (hg hi)
  simpa using h.apply _ ht

end Limited

end SharpPeriods.Diagram

end

/-!
## Natural operators on chains induced by cylinders

A chain in the standard prism acts on every singular
simplex by postcomposition. The side maps commute
with the chain boundary and compose to zero.
-/

noncomputable section

set_option autoImplicit false

open Set SharpPeriods.Cycles.Chains

local notation "I" => unitInterval

namespace SharpPeriods.Diagram.Prism

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n p : ℕ}

abbrev Body (n : ℕ) := I × Delta n

def endMap (X : Type) [TopologicalSpace X] (t : I) : C(X,I × X) :=
  ⟨fun x => (t,x),continuous_const.prodMk continuous_id⟩

def tower (f : C(X,Y)) : C(I × X,I × Y) :=
  ⟨fun z => (z.1,f z.2),continuous_fst.prodMk (f.continuous.comp continuous_snd)⟩

def carry (H : C(I × X,Y)) (c : Chain (Body n) p) : Chain X n →ₗ[ℂ] Chain Y p :=
  extend fun σ => mapping (H.comp (tower σ)) p c

theorem carry_atom (H : C(I × X,Y)) (c : Chain (Body n) p) (σ : Simp X n) :
    carry H c (atom σ) = mapping (H.comp (tower σ)) p c := extend_atom _ _

theorem carry_id (c : Chain (Body n) p) :
    carry (ContinuousMap.id _) c (fundamental n) = c := by
  rw [fundamental,carry_atom]
  exact mapping_id c

theorem carry_sub (H : C(I × X,Y)) (u v : Chain (Body n) p) (z : Chain X n) :
    carry H (u-v) z = carry H u z - carry H v z := by
  have he : carry H (u-v) = carry H u - carry H v :=
    ext_atoms fun _ => by simp only [carry_atom,map_sub,LinearMap.sub_apply]
  exact LinearMap.congr_fun he z

theorem carry_boundary (H : C(I × X,Y)) (c : Chain (Body n) (p+1)) (z : Chain X n) :
    carry H (boundary _ p c) z = boundary _ p (carry H c z) := by
  have he : carry H (boundary _ p c) = (boundary _ p).comp (carry H c) :=
    ext_atoms fun _ => by simp only [carry_atom,LinearMap.comp_apply,boundary_mapping]
  exact LinearMap.congr_fun he z

def endChain (n : ℕ) (t : I) := atom (endMap (Delta n) t)

theorem carry_end (H : C(I × X,Y)) (t : I) (z : Chain X n) :
    carry H (endChain n t) z = mapping (H.comp (endMap X t)) n z := by
  have he : carry H (endChain n t) = mapping (H.comp (endMap X t)) n := by
    refine ext_atoms fun σ => ?_
    rw [carry_atom,endChain,mapping_atom,mapping_atom]
    rfl
  exact LinearMap.congr_fun he z

def sides (n p : ℕ) : Chain (Body n) p →ₗ[ℂ] Chain (Body (n+1)) p :=
  ∑ i, sign i • mapping (tower (front i)) p

theorem sides_apply (v : Chain (Body n) p) :
    sides n p v = ∑ i, sign i • mapping (tower (front i)) p v := by simp [sides]

theorem carry_sides (H : C(I × X,Y)) (v : Chain (Body n) p) (z : Chain X (n+1)) :
    carry H (sides n p v) z = carry H v (boundary X n z) := by
  have h : carry H (sides n p v) = (carry H v).comp (boundary X n) := by
    refine ext_atoms fun σ => ?_
    simp only [LinearMap.comp_apply,carry_atom,boundary_atom,sides_apply,map_sum,map_smul,← mapping_comp]
    rfl
  exact LinearMap.congr_fun h z

theorem boundary_sides (v : Chain (Body n) (p+1)) :
    boundary _ p (sides n (p+1) v) = sides n p (boundary _ p v) := by
  simp only [sides_apply,map_sum,map_smul,boundary_mapping]

theorem sides_squared (v : Chain (Body n) p) : sides (n+1) p (sides n p v) = 0 := by
  rw [← carry_id (sides (n+1) p _),carry_sides,carry_sides,boundary_squared,map_zero]

theorem sides_end (n : ℕ) (t : I) : sides n n (endChain n t) = boundary _ n (endChain (n+1) t) := by
  rw [sides_apply,endChain,endChain,boundary_atom]
  simp only [mapping_atom]
  rfl

end SharpPeriods.Diagram.Prism

end

/-!
## An affine prism homotopy

Cone the difference of the two ends minus the
prisms already specified on the faces. This makes
the resulting homotopy compatible with all face
identifications, including degenerate simplices.
-/

noncomputable section

set_option autoImplicit false

open Set SharpPeriods.Cycles.Chains

local notation "I" => unitInterval

namespace SharpPeriods.Diagram.Prism

def interpolate (t x y : I) : I :=
  ⟨(1-t.val)*x.val+t.val*y.val,
    add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) x.2.1) (mul_nonneg t.2.1 y.2.1),by
    have hx := mul_le_mul_of_nonneg_left x.2.2 (sub_nonneg.mpr t.2.2)
    have hy := mul_le_mul_of_nonneg_left y.2.2 t.2.1
    linarith⟩

theorem continuous_interpolate : Continuous (fun z : I × I × I => interpolate z.1 z.2.1 z.2.2) := by
  unfold interpolate
  fun_prop

instance bodySegments (n : ℕ) : Segments (Body n) where
  segment t x y := (interpolate t x.1 y.1,line t x.2 y.2)
  continuous := by
    have h : Continuous (fun z : I × Body n × Body n => (z.1,z.2.1.1,z.2.2.1)) := by fun_prop
    have g : Continuous (fun z : I × Body n × Body n => (z.1,z.2.1.2,z.2.2.2)) := by fun_prop
    exact (continuous_interpolate.comp h).prodMk ((Segments.continuous (X := Delta n)).comp g)
  zero x y := by simp [interpolate]
  one x y := by simp [interpolate]

def apex (n : ℕ) : Body n := (0,.single 0)

def seed : ∀ n : ℕ, Chain (Body n) (n+1)
  | 0 => coning (apex 0) 0 (endChain 0 1 - endChain 0 0)
  | n+1 => coning (apex (n+1)) (n+1) (endChain (n+1) 1 - endChain (n+1) 0 - sides n (n+1) (seed n))

def rim : ∀ n, Chain (Body n) n
  | 0 => 0
  | n+1 => sides n (n+1) (seed n)

theorem sides_rim (n : ℕ) : sides n n (rim n) = 0 := by
  cases n with
  | zero => rw [rim,map_zero]
  | succ n => rw [rim,sides_squared]

theorem seed_boundary (n : ℕ) :
    boundary _ n (seed n) = endChain n 1 - endChain n 0 - rim n := by
  induction n with
  | zero =>
    rw [seed,rim,sub_zero]
    apply cone_fill
    simp [Closed,endChain]
  | succ n ih =>
    rw [seed,rim]
    apply cone_fill
    change boundary _ n _ = 0
    rw [map_sub,map_sub,boundary_sides,ih,map_sub,map_sub,sides_rim,sub_zero,sides_end,sides_end,sub_self]

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (H : C(I × X,Y))

def prism (n : ℕ) := carry H (seed n)

def side (n : ℕ) := carry H (rim n)

theorem side_zero (z : Chain X 0) : side H 0 z = 0 := by
  have h : side H 0 = 0 := ext_atoms fun _ => by simp [side,rim,carry_atom]
  rw [h,LinearMap.zero_apply]

theorem side_succ (n : ℕ) (z : Chain X (n+1)) :
    side H (n+1) z = prism H n (boundary _ n z) := carry_sides H (seed n) z

theorem differential (n : ℕ) (z : Chain X n) :
    boundary _ n (prism H n z) = mapping (H.comp (endMap X 1)) n z -
      mapping (H.comp (endMap X 0)) n z - side H n z := by
  rw [prism,← carry_boundary,seed_boundary,carry_sub,carry_sub,carry_end,carry_end]
  rfl

end SharpPeriods.Diagram.Prism