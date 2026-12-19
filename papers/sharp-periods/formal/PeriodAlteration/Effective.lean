module

public import PeriodAlteration.Listed

@[expose] public section

/-!
# A bounded global family of smooth implicit charts
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Maximal Euclidean domains for fixed polynomial data
-/

section Domains

namespace Circuit

open AlgebraicChart

structure Form (n a : ℕ) where
  eqs : Fin (n+a) → Boxes.CPoly (n+a)
  π : Fin n → Boxes.CPoly (n+a)
  unit : Boxes.CPoly (n+a)
  e : Exp n

variable {n a : ℕ} {f : Space n → ℂ}

def form (A : Chart f) : Form n A.a := ⟨A.V.eqs,A.π,A.unit,A.e⟩

namespace Form

variable (S : Form n a)

def zeroSet := {p | ∀ j : Fin a, evaluate S.eqs p (j.natAdd n) = 0}

def param (p : Space (n+a)) (i : Fin n) := evaluate S.eqs p (i.castAdd a)

def admissible (f : Space n → ℂ) :=
  {p | IsUnit (matrix S.eqs p) ∧ (p ∈ S.zeroSet → pol S.unit p ≠ 0 ∧
    f (evaluate S.π p) = mon S.e (S.param p)*pol S.unit p ∧
    (∀ i, S.e i = 0 → S.param p i ≠ 0) ∧
    ∀ T ∈ 𝓝 p, (interior (evaluate S.π '' (T ∩ S.zeroSet))).Nonempty)}

/-- Using the interior of the validity test joins every admissible local
patch with these exact equations, output, unit and exponents. -/
def affine (f : Space n → ℂ) : Affine n a :=
  ⟨S.eqs,interior (S.admissible f),isOpen_interior,fun _ h => (interior_subset h).1⟩

def chart (f : Space n → ℂ) : Chart f where
  a := a
  V := S.affine f
  π := S.π
  unit := S.unit
  e := S.e
  inv := fun _ h => ((interior_subset h.1).2 h.2).1
  eqn := fun _ h => ((interior_subset h.1).2 h.2).2.1
  unused := fun _ h => ((interior_subset h.1).2 h.2).2.2.1
  dom := by
    intro p hp T ht
    have h := ((interior_subset hp.1).2 hp.2).2.2.2 (T ∩ interior (S.admissible f))
      (inter_mem ht (isOpen_interior.mem_nhds hp.1))
    rw [inter_assoc] at h
    exact h

end Form

theorem maximal (A : Chart f) : A.V.part ⊆ ((form A).affine f).part := by
  have h : A.V.domain ⊆ (form A).admissible f := by
    intro p hp
    refine ⟨A.V.nonsingular p hp,?_⟩
    intro hq
    have hz : p ∈ A.V.part := ⟨hp,hq⟩
    refine ⟨A.inv p hz,A.eqn p hz,A.unused p hz,fun T hT => ?_⟩
    exact (A.dom p hz T hT).mono (interior_mono (image_mono (fun _ ht => ⟨ht.1,ht.2.2⟩)))
  exact fun _ hp => ⟨interior_maximal h A.V.isOpen hp.1,hp.2⟩

def enlarge (B : Piece f) : Piece f :=
  ⟨(form B.A).chart f,B.K,B.compact,B.part.trans (maximal B.A)⟩

theorem image_enlarge (B : Piece f) : (enlarge B).image = B.image := rfl

end Circuit

end Domains

/-!
## Finite indexing of the maximal domains
-/

section Names

namespace Circuit

open AlgebraicChart

variable {n a k d : ℕ} {C : Palette} {f : Space n → ℂ}

abbrev Label (n d : ℕ) := {z : Fin n → Fin (d+1) // degree (fun i => (z i).val) ≤ d}

abbrev Entry (n a : ℕ) (C : Palette) (k d : ℕ) :=
  (Fin (n+a) → ↥(menu (n+a) C k)) × (Fin n → ↥(menu (n+a) C k)) × ↥(menu (n+a) C k) × Label n d

abbrev Name (n : ℕ) (C : Palette) (k d : ℕ) := Σ a : Fin (k+1), Entry n a.val C k d

def decode (j : Name n C k d) : Form n j.1.val :=
  ⟨fun i => (j.2.1 i).val,fun i => (j.2.2.1 i).val,j.2.2.2.1.val,fun i => (j.2.2.2.2.val i).val⟩

def label (e : Exp n) (he : degree e ≤ d) : Label n d :=
  ⟨fun i => ⟨e i,Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans he)⟩,he⟩

def name (A : Chart f) (he : degree A.e ≤ d) (h : Listed C k A.a A.V A.π A.unit) : Name n C k d :=
  ⟨⟨A.a,Nat.lt_succ_of_le h.1⟩,fun i => ⟨A.V.eqs i,h.2.1 i⟩,fun i => ⟨A.π i,h.2.2.1 i⟩,
    ⟨A.unit,h.2.2.2⟩,label A.e he⟩

theorem decode_name (A : Chart f) (he : degree A.e ≤ d) (h : Listed C k A.a A.V A.π A.unit) :
    decode (name A he h) = form A := rfl

theorem label_card : Fintype.card (Label n d) ≤ (d+1)^n := by
  refine (Fintype.card_subtype_le _).trans_eq ?_
  simp

def nameBound (n k d M : ℕ) := (k+1)*(M+1)^(n+k+n+1)*(d+1)^n

theorem name_card {M : ℕ} (h : ∀ a ≤ k, (menu (n+a) C k).card ≤ M) :
    Fintype.card (Name n C k d) ≤ nameBound n k d M := by
  classical
  have ht (a : Fin (k+1)) :
      Fintype.card (Entry n a.val C k d) ≤ (M+1)^(n+k+n+1)*(d+1)^n := by
    have ha : a.val ≤ k := Nat.le_of_lt_succ a.isLt
    have hm : (menu (n+a.val) C k).card ≤ M+1 := (h _ ha).trans (Nat.le_succ _)
    let b := (menu (n+a.val) C k).card
    have he : Fintype.card (Entry n a.val C k d) = b^(n+a.val+n+1)*Fintype.card (Label n d) := by
      simp only [Entry,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
      change b^(n+a.val)*(b^n*(b*Fintype.card (Label n d))) = _
      rw [pow_succ,pow_add b (n+a.val) n]
      ac_rfl
    rw [he]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left hm _).trans (Nat.pow_le_pow_right (by omega) (by omega))) label_card
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Fin (k+1), (M+1)^(n+k+n+1)*(d+1)^n := Finset.sum_le_sum fun a _ => ht a
    _ = _ := by simp [nameBound,mul_assoc]

end Circuit

end Names

/-!
## One compact set for each member of a fixed lifting family
-/

section Coalesce

namespace Circuit

open AlgebraicChart

variable {n : ℕ} {f : Space n → ℂ}

theorem single_chart (A : Chart f) (B : Piece f) :
    ∃ K : Set (Space (n+A.a)), IsCompact K ∧ K ⊆ A.V.part ∧
      (B.A = A → B.image ⊆ evaluate A.π '' K) := by
  by_cases h : B.A = A
  · subst A
    exact ⟨B.K,B.compact,B.part,fun _ => Subset.rfl⟩
  exact ⟨∅,isCompact_empty,empty_subset _,fun he => (h he).elim⟩

theorem join_pieces (A : Chart f) (t : Finset (Piece f)) :
    ∃ B : Piece f, B.A = A ∧ ∀ Q ∈ t, Q.A = A → Q.image ⊆ B.image := by
  choose K hc hp hh using fun i : t => single_chart A i.val
  let B : Piece f := ⟨A,⋃ i, K i,isCompact_iUnion hc,iUnion_subset hp⟩
  exact ⟨B,rfl,fun Q hQ he => (hh ⟨Q,hQ⟩ he).trans (image_mono (subset_iUnion _ _))⟩

theorem lift_pieces {s : Finset (Chart f)} (h : CompactLifting s) {K : Set (Space n)} (hc : IsCompact K) :
    ∃ B : s → Piece f, (∀ i, (B i).A = i.val) ∧ ∀ x ∈ K, ∃ i, x ∈ (B i).image := by
  obtain ⟨t,ht,hx⟩ := h K hc
  choose B hB hh using fun i : s => join_pieces i.val t
  refine ⟨B,hB,fun x hx' => ?_⟩
  obtain ⟨Q,hQ,hz⟩ := hx x hx'
  let i : s := ⟨Q.A,ht Q hQ⟩
  exact ⟨i,hh i Q hQ rfl hz⟩

theorem lift_list {C : Palette} {k d : ℕ}
    (h : ∀ (U : Ultrafilter (Space n)) (x : Space n), (U : Filter _) ≤ 𝓝 x →
        ∃ B : Piece f, degree B.A.e ≤ d ∧ Listed C k B.A.a B.A.V B.A.π B.A.unit ∧ B.image ∈ U)
    {s : Finset (Chart f)} (hs : ∀ j : Name n C k d, (decode j).chart f ∈ s) : CompactLifting s := by
  classical
  intro K hK
  let J := {B : Piece f // B.A ∈ s}
  have hh : ∀ (U : Ultrafilter (Space n)) x, x ∈ K → (U : Filter _) ≤ 𝓝 x →
      ∃ B : J, B.val.image ∈ U := by
    intro U x _ hu
    obtain ⟨B,he,hb,hB⟩ := h U x hu
    exact ⟨⟨enlarge B,hs (name B.A he hb)⟩,hB⟩
  obtain ⟨t,ht⟩ := finite_cover hK (fun B : J => B.val.image) hh
  refine ⟨t.image Subtype.val,?_,fun x hx => ?_⟩
  · intro B hB
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hB
    exact j.property
  obtain ⟨B,hB,he⟩ := ht x hx
  exact ⟨B,Finset.mem_image_of_mem _ hB,he⟩

end Circuit

end Coalesce

/-!
## A bounded global family of smooth implicit charts
-/

section Effective

open AlgebraicChart

variable {n D : ℕ} {f : Space n → ℂ} {P : Boxes.CPoly n}

/-- Numerical cost of the local algebraic model. The ambient dimension
includes both its local parameters and its implicit variables. -/
structure Chart.Small (A : Chart f) (B : ℕ) : Prop where
  pos : 1 ≤ B
  ambient : n+A.a ≤ B
  order : degree A.e ≤ B
  equations : ∀ i, Size (A.V.eqs i) B
  output : ∀ i, Size (A.π i) B
  unit : Size A.unit B

theorem Chart.Small.mono {A : Chart f} {B T : ℕ} (h : A.Small B) (ht : B ≤ T) : A.Small T :=
  ⟨h.pos.trans ht,h.ambient.trans ht,h.order.trans ht,
    fun i => (h.equations i).mono ht,fun i => (h.output i).mono ht,h.unit.mono ht⟩

def Chart.Maximal (A : Chart f) : Prop :=
  A.V.domain = interior ((Circuit.form A).admissible f)

namespace Bounds

def size (n D : ℕ) :=
  let k := Circuit.slots n D
  Circuit.menuCost (Circuit.paletteBound n D+n+k+1) k

def chartRate (n D : ℕ) :=
  let k := Circuit.slots n D
  let M := size n D
  let d := bound n D
  1+n+k+d+M+Circuit.nameBound n k d M

def atlasRate (n D : ℕ) := (n+1)*chartRate n (D+1)+D

end Bounds

open Circuit Bounds

/-- The same finite list works simultaneously for all compact subsets of
the target. Its bound depends only on dimension and degree. -/
theorem effective_lifting (hp : P ≠ 0) (hd : P.totalDegree ≤ D) :
    ∃ s : Finset (Chart (pol P)), s.card ≤ chartRate n D ∧
      (∀ A ∈ s, A.Small (chartRate n D) ∧ degree A.e ≤ bound n D ∧ A.Maximal) ∧ CompactLifting s := by
  classical
  obtain ⟨C,hc,hp',ht⟩ := list_estimate hp hd
  let k := slots n D
  let M := size n D
  let d := bound n D
  let H := chartRate n D
  have hh : H = 1+n+k+d+M+nameBound n k d M := rfl
  have hm (a) (ha : a ≤ k) : Cheap (menu (n+a) C k) M :=
    menu_budget hc (by omega) k
  let B (j : Name n C k d) := (decode j).chart (pol P)
  let s := Finset.univ.image B
  have hnum : s.card ≤ H := Finset.card_image_le.trans
    ((name_card (fun a ha => (hm a ha).1)).trans (by omega))
  refine ⟨s,hnum,?_,lift_list ht (fun j => Finset.mem_image_of_mem B (Finset.mem_univ j))⟩
  intro A hA
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hA
  have ha : j.1.val ≤ k := Nat.le_of_lt_succ j.1.isLt
  have he : degree (B j).e ≤ d := j.2.2.2.2.property
  have hu (q) (hq : q ∈ menu (n+j.1.val) C k) : Size q H := ((hm _ ha).2 q hq).mono (by omega)
  refine ⟨⟨?_,?_,he.trans ?_,fun i => hu _ (j.2.1 i).property,fun i => hu _ (j.2.2.1 i).property,
    hu _ j.2.2.2.1.property⟩,he,rfl⟩
  · change 1 ≤ H; omega
  · change n+j.1.val ≤ H; omega
  · change d ≤ H; omega

theorem effective_compact (hp : P ≠ 0) (hd : P.totalDegree ≤ D)
    {K : Set (Space n)} (hc : IsCompact K) :
    ∃ (r : ℕ) (B : Fin r → Piece (pol P)), r ≤ chartRate n D ∧
      (∀ j, (B j).A.Small (chartRate n D) ∧ degree (B j).A.e ≤ bound n D ∧ (B j).A.Maximal) ∧
      ∀ x ∈ K, ∃ i, x ∈ (B i).image := by
  classical
  obtain ⟨s,hs,he,hL⟩ := effective_lifting hp hd
  obtain ⟨B,hB,h⟩ := lift_pieces hL hc
  let e := Fintype.equivFin s
  refine ⟨_,fun j => B (e.symm j),by simpa using hs,?_,fun x hx => ?_⟩
  · intro j
    rw [hB]
    exact he _ (e.symm j).property
  obtain ⟨i,hi⟩ := h x hx
  exact ⟨e i,by simpa using hi⟩

end Effective

end
end SharpPeriods.Alteration
