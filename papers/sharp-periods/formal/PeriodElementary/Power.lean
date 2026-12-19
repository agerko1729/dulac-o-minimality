module

public import PeriodCounts.Integral
public import PeriodTriangulation.Periods

@[expose] public section

/-!
# Encoding relations between realizations by shared signs
-/

namespace SharpPeriods.Elementary

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Polynomial estimates at fixed parameter and fiber dimensions
-/

section Arithmetic

open Cycles

structure Budget where
  dimension : ℕ
  tests : ℕ

def room (B : Budget) := Counts.upper 8 B.dimension

def height (B : Budget) (j : ℕ) := (2^20+B.dimension+B.tests)^(room B ^ j)

def Fits (B : Budget) (j x : ℕ) := x ≤ height B j

variable {B : Budget} {j k x y : ℕ}

theorem room_lo (B : Budget) : 1000 ≤ room B := Counts.lower ..

theorem limit_room (B : Budget) : 16*(B.dimension+1) ≤ room B := by
  have h : Height.Within (2^20+B.dimension) 0 (B.dimension+1) := Counts.start (by omega)
  exact ((Counts.start (by omega : 16 ≤ 2^20+B.dimension)).mul h).up (by decide : 1 ≤ 8)

theorem limit_pow {m : ℕ} (hm : m ≤ 16*(B.dimension+1)) : 10^m ≤ room B := by
  have h : Height.Within (2^20+B.dimension) 0 (B.dimension+1) := Counts.start (by omega)
  have h' := ((Counts.start (by omega : 16 ≤ 2^20+B.dimension)).mul h).down hm
  exact ((Counts.start (by omega : 10 ≤ 2^20+B.dimension)).pow h').up (by decide : 2 ≤ 8)

theorem step (B : Budget) (j : ℕ) : height B (j+1) = height B j ^ room B := by
  simp only [height,pow_succ,pow_mul]

theorem height_ge (B : Budget) (j : ℕ) : 2^20+B.dimension+B.tests ≤ height B j := by
  have h := room_lo B
  exact le_self_pow₀ (by omega) (pow_ne_zero _ (by omega))

theorem one_le_height (B : Budget) (j : ℕ) : 1 ≤ height B j := by have := height_ge B j; omega

theorem fits_height (B : Budget) (j : ℕ) : Fits B j (height B j) := le_rfl

namespace Fits

theorem widen (h : Fits B j x) (hj : j ≤ k) : Fits B k x := by
  have hh := room_lo B
  exact h.trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hj))

theorem down (h : Fits B j x) (hx : y ≤ x) : Fits B j y := hx.trans h

theorem start (h : x ≤ B.tests) : Fits B 0 x :=
  (h.trans (Nat.le_add_left ..)).trans (height_ge ..)

theorem const (h : x ≤ 2^20) : Fits B j x :=
  (h.trans (by omega : 2^20 ≤ 2^20+B.dimension+B.tests)).trans (height_ge ..)

theorem one (B : Budget) : Fits B 0 1 := const (by decide)
theorem two (B : Budget) : Fits B 0 2 := const (by decide)

theorem power (h : Fits B j x) (hy : y ≤ room B) : Fits B (j+1) (x^y) := by
  rw [Fits,step]
  exact (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right (one_le_height ..) hy)

end Fits

theorem fits_mul (h : Fits B j x) (g : Fits B j y) : Fits B (j+1) (x*y) := by
  apply ((fits_height B j).power ((by decide : 2 ≤ 1000).trans (room_lo B))).down
  simpa only [pow_two] using Nat.mul_le_mul h g

theorem fits_add (h : Fits B j x) (g : Fits B j y) : Fits B (j+1) (x+y) := by
  have hu : Fits B j 2 := Fits.const (by decide)
  apply (fits_mul (fits_height B j) hu).down
  simpa only [mul_two] using Nat.add_le_add h g

theorem fits_project {m : ℕ} (hm : m ≤ 16*(B.dimension+1)) (h : Fits B j x) :
    Fits B (j+3) (Tests.projectCost m x) := by
  have h₁ := fits_add h (Fits.const (x := 2) (by decide))
  exact fits_mul (Fits.const (by decide)) (h₁.power (limit_pow hm))

end Arithmetic

/-!
## Test bounds that are polynomial in the number and degrees of the input tests
-/

section Syntax

open SharpLN.LN Boxes Cycles Triangulating
open Volumes hiding Fits

variable {n m j p q d : ℕ} {N : Budget} {ι : Type*}

def Low (N : Budget) (j : ℕ) (P : RealSpace n → Prop) := Signs {x | P x} (height N j)

namespace Low

variable {P Q : RealSpace n → Prop} {f g : RealSpace n → ℝ}

theorem of_signs {S : Set (RealSpace n)} (h : Signs S d) (hd : Fits N j d) :
    Low N j (· ∈ S) := h.mono hd

theorem widen (h : Low N p P) (hp : p ≤ q) : Low N q P :=
  Signs.mono h ((fits_height _ _).widen hp)

theorem iff (h : Low N j P) (he : ∀ x, P x ↔ Q x) : Low N j Q := by
  have he' : P = Q := funext fun x => propext (he x)
  rwa [← he']

theorem always (B : Prop) : Low (n := n) N j (fun _ => B) :=
  ⟨∅,fun _ _ _ => Iff.rfl,by simp,by simp⟩

theorem neg (h : Low N j P) : Low N j (fun x => ¬ P x) := Tests.compl h

theorem both (h : Low N j P) (h' : Low N j Q) : Low N (j+1) (fun x => P x ∧ Q x) :=
  (Signs.inter h h').mono (fits_add (fits_height _ _) (fits_height _ _))

theorem implies (h : Low N j P) (h' : Low N j Q) : Low N (j+1) (fun x => P x → Q x) :=
  (Tests.implies h h').mono (fits_add (fits_height _ _) (fits_height _ _))

theorem either (h : Low N j P) (h' : Low N j Q) : Low N (j+1) (fun x => P x ∨ Q x) :=
  (Tests.union h h').mono (fits_add (fits_height _ _) (fits_height _ _))

theorem all [Fintype ι] {P : ι → RealSpace n → Prop}
    (hc : Fits N j (Fintype.card ι)) (h : ∀ i, Low N j (P i)) : Low N (j+1) (fun x => ∀ i, P i x) :=
  (Tests.all h).mono (fits_mul hc (fits_height _ _))

theorem any [Fintype ι] {P : ι → RealSpace n → Prop}
    (hc : Fits N j (Fintype.card ι)) (h : ∀ i, Low N j (P i)) : Low N (j+1) (fun x => ∃ i, P i x) :=
  (all hc (fun i => (h i).neg)).neg.iff (fun _ => by simp)

theorem le (hf : Rep f d) (hg : Rep g d) (hd : Fits N j d) : Low N j (fun z => f z ≤ g z) :=
  Tests.le (hf.mono hd) (hg.mono hd) (one_le_height _ _)

theorem lt (hf : Rep f d) (hg : Rep g d) (hd : Fits N j d) : Low N j (fun z => f z < g z) :=
  Tests.lt (hf.mono hd) (hg.mono hd) (one_le_height _ _)

theorem eq (hf : Rep f d) (hg : Rep g d) (hd : Fits N j d) : Low N (j+1) (fun z => f z = g z) :=
  ((le hf hg hd).both (le hg hf hd)).iff (fun _ => le_antisymm_iff.symm)

theorem eqs [Fintype ι] {f g : ι → RealSpace n → ℝ}
    (hf : ∀ i, Rep (f i) d) (hg : ∀ i, Rep (g i) d) (hd : Fits N j d) :
    Low N (j+1) (fun z => ∀ i, f i z = g i z) :=
  (Tests.equations (fun i => (hf i).mono hd) (fun i => (hg i).mono hd) (one_le_height _ _)).mono
    (fits_mul ((Fits.two N).widen (Nat.zero_le _)) (fits_height _ _))

theorem copy (h : Low N j P) {f : RealSpace m → RealSpace n} (hf : Copy f) :
    Low N j (fun z => P (f z)) := Tests.pull h hf

theorem linear (h : Low N j P) {f : RealSpace m → RealSpace n} (hf : PolyMap f 1) :
    Low N j (fun z => P (f z)) := by
  have hh := Signs.pull h hf le_rfl
  rw [mul_one] at hh
  exact hh

theorem ex {P : RealSpace (n+m) → Prop} (h : Low N j P) (hm : n+m ≤ 16*(N.dimension+1)) :
    Low N (j+3) (fun z => ∃ y, P (Fin.append z y)) :=
  (Tests.exBlock h).mono (fits_project hm (fits_height N j))

theorem every {P : RealSpace (n+m) → Prop} (h : Low N j P) (hm : n+m ≤ 16*(N.dimension+1)) :
    Low N (j+3) (fun z => ∀ y, P (Fin.append z y)) :=
  (Tests.allBlock h).mono (fits_project hm (fits_height N j))

theorem last {P : RealSpace (n+1) → Prop} (h : Low N j P) (hm : n+1 ≤ 16*(N.dimension+1)) :
    Low N (j+3) (fun z => ∀ y, P (Fin.snoc z y)) :=
  (Tests.allLast h).mono (fits_project hm (fits_height N j))

end Low

end Syntax

/-!
## Common lists and the signs of barycentric coordinates
-/

section Collect

open SharpLN.LN Boxes Cycles Triangulating
open Volumes hiding Fits
open Cycles.Transport.Flags Cycles.Chains
open scoped Classical

open SharpLN.Delineation

variable {n j : ℕ} {N : Budget} {V : Type} [Fintype V]

theorem collect (s : V → Finset (RPoly n)) (hs : ∀ i, ListBound (s i) (height N j))
    (hv : Fits N j (Fintype.card V)) :
    ∃ t, ListBound t (height N (j+1)) ∧ ∀ i, s i ⊆ t := by
  refine ⟨Finset.univ.biUnion s,⟨?_,?_⟩,fun i p hp => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hp⟩⟩
  · refine Finset.card_biUnion_le.trans (le_trans ?_ (fits_mul hv (fits_height N j)))
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hs i).card)
  · intro p hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    exact ((hs i).degree _ hi).trans ((fits_height N j).widen (Nat.le_succ j))

theorem common {f : V → Set (RealSpace n)} (h : ∀ i, Low N j (· ∈ f i))
    (hv : Fits N j (Fintype.card V)) :
    ∃ t, ListBound t (height N (j+1)) ∧ ∀ i, Decides t (f i) := by
  choose s he hs using h
  obtain ⟨t,ht,hu⟩ := collect s hs hv
  exact ⟨t,ht,fun i => (he i).mono (hu i)⟩

theorem support_low {f : RealSpace n → Vector V} (hf : ∀ i, Rep (fun x => f x i) 1)
    {S : Set (Vector V)} (hS : S ⊆ std V) (hs : Saturated S) (hv : Fits N j (Fintype.card V)) :
    Low N (j+3) (fun x => f x ∈ S) := by
  have ho : Fits N j 1 := one_le_height _ _
  let Q : Option V → Set (RealSpace n)
    | none => {x | f x ∈ std V}
    | some i => {x | f x i = 0}
  have hl : ∀ i, Low N (j+2) (· ∈ Q i) := by
    rintro (_|i)
    · exact (Low.all hv (fun i => Low.le (Rep.const 0 _) (hf i) ho)).both
        (Low.eq (Rep.sum hf) (Rep.const 1 _) ho)
    · exact (Low.eq (hf i) (Rep.const 0 _) ho).widen (by omega)
  have hc : Fits N (j+2) (Fintype.card (Option V)) := by
    rw [Fintype.card_option]
    exact (fits_add hv ho).widen (by omega)
  obtain ⟨t,ht,hh⟩ := common hl hc
  refine ⟨t,fun x y hxy => ?_,ht⟩
  have he : support (f x) = support (f y) := by
    ext i
    rw [mem_support,mem_support]
    exact (hh (some i) x y hxy).not
  have ha := hh none x y hxy
  exact ⟨fun hx => hs _ hx _ (ha.mp (hS hx)) he.symm,fun hy => hs _ hy _ (ha.mpr (hS hy)) he⟩

end Collect

/-!
## Projecting all realized sign patterns with one finite list
-/

section Lift

open SharpLN.LN Boxes Cycles Triangulating
open Volumes hiding Fits
open scoped Classical
open SharpLN.Delineation (ListBound)

variable {n m j : ℕ} {B : Budget} {s : Finset (RPoly n)}

abbrev Realized (s : Finset (RPoly n)) := ↥(Set.range (signature s))

theorem realized_card (hs : ListBound s (height B j)) (hn : n ≤ 4*(B.dimension+1)) :
    Fits B (j+2) (Fintype.card (Realized s)) := by
  classical
  obtain ⟨hg,hh⟩ := encard_le_coe_iff_finite_ncard_le.mp (SharpLN.Delineation.region_count hs)
  let _ := hg.fintype
  choose f hf using fun i : Realized s => i.property
  let g (i : Realized s) : range (SharpLN.Delineation.region s) := ⟨_,f i,rfl⟩
  have hi : Function.Injective g := by
    intro x y he
    have h : f y ∈ SharpLN.Delineation.region s (f x) := by
      rw [show SharpLN.Delineation.region s (f x) = _ from congrArg Subtype.val he]
      exact SharpLN.Delineation.reg_refl _ _
    apply Subtype.ext
    rw [← hf x,← hf y]
    exact signature_eq.mpr fun p hp => (h p hp).1
  have hcard : Fintype.card (Realized s) ≤ (height B j+2)^(3*n+1) :=
    (Fintype.card_le_of_injective g hi).trans (by simpa [← Nat.card_eq_fintype_card,SharpLN.FiberDescent.componentExponent] using hh)
  apply ((fits_add (fits_height B j) (Fits.const (x := 2) (by decide))).power
    ((by omega : 3*n+1 ≤ 16*(B.dimension+1)).trans (limit_room B))).down hcard

theorem region_low (hs : ListBound s (height B j)) (u : s → Bool) : Low B j (· ∈ region s u) :=
  ⟨s,fun x y he => by change signature s x = u ↔ signature s y = u; rw [signature_eq.mpr he],hs⟩

theorem lift {p : Finset (RPoly (n+m))} (hs : ListBound p (height B j)) (hn : n+m ≤ 4*(B.dimension+1)) :
    ∃ t : Finset (RPoly n), ListBound t (height B (j+4)) ∧
      ∀ x y, Agrees t x y → ∀ u : RealSpace m, ∃ v, Agrees p (Fin.append x u) (Fin.append y v) := by
  let F (i : Realized p) := {x | ∃ u, Fin.append x u ∈ region p i.val}
  have hh (i : Realized p) : Low B (j+3) (· ∈ F i) := (region_low hs i.val).ex (by omega)
  obtain ⟨t,ht,he⟩ := common hh ((realized_card hs hn).widen (by omega))
  refine ⟨t,ht,fun x y hxy u => ?_⟩
  let i : Realized p := ⟨_,Fin.append x u,rfl⟩
  obtain ⟨v,hv⟩ := (he i x y hxy).mp ⟨u,rfl⟩
  exact ⟨v,signature_eq.mp hv.symm⟩

end Lift

/-!
## Encoding relations between realizations by shared signs
-/

section Relations

open SharpLN.LN Boxes Cycles Triangulating
open Volumes hiding Fits
open scoped Classical
open SharpLN.Delineation (ListBound)

variable {n m j k : ℕ} {B : Budget} {R Q : RealSpace n → RealSpace n → Prop}

def Knows (B : Budget) (j : ℕ) (R : RealSpace n → RealSpace n → Prop) :=
  ∃ s : Finset (RPoly n), ListBound s (height B j) ∧ ∀ x y, Agrees s x y → R x y

namespace Knows

theorem widen (h : Knows B j R) (hj : j ≤ k) : Knows B k R := by
  obtain ⟨s,hs,h⟩ := h
  exact ⟨s,hs.mono ((fits_height _ _).widen hj),h⟩

theorem map (h : Knows B j R) (ht : ∀ x y, R x y → Q x y) : Knows B j Q := by
  obtain ⟨s,hs,h⟩ := h
  exact ⟨s,hs,fun x y he => ht x y (h x y he)⟩

theorem both (h : Knows B j R) (g : Knows B j Q) : Knows B (j+1) (fun x y => R x y ∧ Q x y) := by
  obtain ⟨s,hs,h⟩ := h
  obtain ⟨t,ht,g⟩ := g
  have hu : ListBound (s ∪ t) (height B (j+1)) := by
    refine ⟨(Finset.card_union_le ..).trans (fits_add hs.card ht.card),fun p hp => ?_⟩
    exact ((Finset.mem_union.mp hp).elim (hs.degree p) (ht.degree p)).trans
      ((fits_height B j).widen (Nat.le_succ j))
  exact ⟨s ∪ t,hu,fun x y hxy =>
    ⟨h x y (fun p hp => hxy p (Finset.mem_union_left _ hp)),g x y (fun p hp => hxy p (Finset.mem_union_right _ hp))⟩⟩

theorem all {ι : Type} [Fintype ι] {P : ι → RealSpace n → RealSpace n → Prop}
    (hc : Fits B j (Fintype.card ι)) (h : ∀ i, Knows B j (P i)) : Knows B (j+1) (fun x y => ∀ i, P i x y) := by
  choose s hs he using h
  obtain ⟨t,ht,h⟩ := collect s hs hc
  exact ⟨t,ht,fun x y hxy i => he i _ _ (fun p hp => hxy p (h i hp))⟩

theorem test {p : RealSpace n → Prop} (h : Low B j p) : Knows B j (fun x y => p x ↔ p y) := by
  obtain ⟨s,hs,he⟩ := h
  exact ⟨s,he,hs⟩

theorem signs {d : ℕ} {f : RealSpace n → ℝ} (h : Rep f d) (hd : Fits B j d) :
    Knows B (j+2) (fun x y => SharpLN.Delineation.SignsEq (f x) (f y)) :=
  ((test (Low.lt (Rep.const 0 _) h hd)).widen (Nat.le_succ j)).both (test (Low.eq h (Rep.const 0 _) hd))

theorem low {p : RealSpace n → Prop} (h : Knows B j R) (hg : ∀ x y, R x y → (p x ↔ p y)) :
    Low B j p := by
  obtain ⟨s,hs,he⟩ := h
  exact ⟨s,fun x y hxy => hg x y (he x y hxy),hs⟩

theorem copy (h : Knows B j R) {f : RealSpace m → RealSpace n} (hf : Copy f) :
    Knows B (j+1) (fun x y => R (f x) (f y)) := by
  obtain ⟨s,hs,he⟩ := h
  have ht (p : ↥s) : Low B j (fun z => 0 < MvPolynomial.eval (f z) p.val) :=
    (Low.lt (Rep.const 0 _) (show Rep (fun x => MvPolynomial.eval x p.val) (height B j)
      from ⟨_,hs.degree _ p.2,fun _ => rfl⟩) (fits_height ..)).copy hf
  have hh : Fits B j (Fintype.card ↥s) := by rw [Fintype.card_coe]; exact hs.card
  exact (all hh (fun i => test (ht i))).map (fun _ _ h => he _ _ (fun p hp => h ⟨p,hp⟩))

theorem project {P : RealSpace (n+m) → RealSpace (n+m) → Prop} (h : Knows B j P)
    (hn : n+m ≤ 4*(B.dimension+1)) :
    Knows B (j+4) (fun x y => ∀ u : RealSpace m, ∃ v, P (Fin.append x u) (Fin.append y v)) := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨s,hs,h⟩ := lift hp hn
  exact ⟨s,hs,fun x y hxy u => (h x y hxy u).imp (fun v hv => he _ _ hv)⟩

end Knows

end Relations

end
end SharpPeriods.Elementary
