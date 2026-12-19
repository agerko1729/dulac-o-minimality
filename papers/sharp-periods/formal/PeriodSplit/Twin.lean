module

public import Mathlib.FieldTheory.Finite.Basic
public import PeriodSplit.Field

@[expose] public section

/-!
# Distinct homomorphisms with residual Frobenius invariance
-/

namespace SharpPeriods.Split

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## A common finite ring for finitely many Frobenius identities
-/

section Unified

open Arithmetic

variable {K : Type} [Field K] {A B : Subring K}

def Witness (A : Subring K) (x : K) := ∃ z : A, z.val = x ∧ Fixed A z

theorem Witness.extend {x : K} (h : Witness A x) (hle : A ≤ B) : Witness B x := by
  obtain ⟨z,rfl,hz⟩ := h
  exact ⟨Subring.inclusion hle z,rfl,hz.map _⟩

theorem common (s : Finset K) (h : ∀ x ∈ s, Local x) :
    ∃ A : Subring K, Generated A ∧ ∀ x ∈ s, Witness A x := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨oneRing 0,generated_one _,by simp⟩
  | insert x s _ ih =>
    obtain ⟨B,z,hB,he,hz⟩ := h x (Finset.mem_insert_self ..)
    obtain ⟨A,hA,hf⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    refine ⟨A ⊔ B,generate_sup hA hB,fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Witness.extend ⟨z,he,hz⟩ le_sup_right
    exact (hf y hy).extend le_sup_left

theorem finite_generators (R : Type) [CommRing R] [Module.Finite ℤ R] :
    ∃ s : Finset R, Subring.closure (s : Set R) = ⊤ := by
  have hd : Algebra.FiniteType ℤ R := inferInstance
  obtain ⟨⟨s,he⟩⟩ := hd
  refine ⟨s,?_⟩
  rw [Algebra.adjoin_int] at he
  exact congrArg Subalgebra.toSubring he

def Agrees {R : Type} [CommRing R] (f : R →+* K) (A : Subring K) (s : Finset R) :=
  ∃ g : R →+* A, (∀ x, (g x).val = f x) ∧ ∀ x ∈ s, Fixed A (g x)

theorem agrees {R : Type} [CommRing R] (f : R →+* K) (s : Finset R)
    (hs : Subring.closure (s : Set R) = ⊤) (h : ∀ x ∈ s, Witness A (f x)) : Agrees f A s := by
  have hh : Subring.closure (s : Set R) ≤ A.comap f := Subring.closure_le.mpr (by
    intro y hy
    obtain ⟨z,hz,_⟩ := h y hy
    change f y ∈ A
    rw [← hz]; exact z.property)
  rw [hs] at hh
  let g := f.codRestrict A (fun y => hh (show y ∈ (⊤:Subring R) from by simp))
  refine ⟨g,fun _ => rfl,fun x hx => ?_⟩
  obtain ⟨z,hz,hf⟩ := h x hx
  rwa [show g x = z from Subtype.ext hz.symm]

end Unified

/-!
## A field element fixed by the p-th power belongs to the prime subfield
-/

section PrimeForm

open Polynomial Arithmetic

variable {F R K : Type} [Field F] [CommRing R] [Field K] {p : ℕ}

theorem fixed_nat (hp : p.Prime) (hz : (p:F)=0) {x : F} (hx : x^p=x) : ∃ n : ℕ, (n:F)=x := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F p := (CharP.charP_iff_prime_eq_zero hp).mpr hz
  let j := ZMod.castHom (dvd_refl p) F
  let P := (X:Polynomial F)^p-X
  let a := Finset.univ.image j
  let b := P.roots.toFinset
  have hb (y : F) : y ∈ b ↔ y^p=y := by
    simp only [b,Multiset.mem_toFinset,mem_roots (show P ≠ 0 from FiniteField.X_pow_card_sub_X_ne_zero F hp.one_lt)]
    simp [P,IsRoot,sub_eq_zero]
  have he : a = b := Finset.eq_of_subset_of_card_le (by
    intro y hy
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hy
    rw [hb,← map_pow,ZMod.pow_card]) (by
    have ha : a.card = p := by simp [a,Finset.card_image_of_injective _ j.injective]
    rw [ha]
    exact (P.roots.toFinset_card_le.trans (card_roots' P)).trans_eq
      (FiniteField.X_pow_card_sub_X_natDegree_eq F hp.one_lt))
  obtain ⟨t,_,ht⟩ := Finset.mem_image.mp (show x ∈ a by rw [he,hb]; exact hx)
  exact ⟨t.val,by rw [← map_natCast j,ZMod.natCast_zmod_val,ht]⟩

def PrimeImage (f : R →+* F) := ∀ x, ∃ n : ℕ, (n:F)=f x

theorem prime_image {A : Subring K} {e : R →+* A} {s : Finset R} (hs : Subring.closure (s:Set R)=⊤)
    (he : ∀ x ∈ s, Fixed A (e x)) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (F : Type) [Field F] (g : A →+* F),
      (p:F)=0 → PrimeImage (g.comp e) := by
  have hh := eventually_all.mpr (fun x : s => he x x.property)
  filter_upwards [hh] with p h hp F _ g hz
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F p := (CharP.charP_iff_prime_eq_zero hp).mpr hz
  let j := ZMod.castHom (dvd_refl p) F
  let f := g.comp e
  have ha : Subring.closure (s:Set R) ≤ j.range.comap f := Subring.closure_le.mpr (by
    intro x hx
    obtain ⟨n,hn⟩ := fixed_nat hp hz (h ⟨x,hx⟩ hp F g hz)
    exact ⟨(n:ZMod p),(map_natCast j _).trans hn⟩)
  rw [hs] at ha
  intro x
  obtain ⟨t,ht⟩ := ha (show x ∈ (⊤:Subring R) from by simp)
  exact ⟨t.val,by rw [← map_natCast j,ZMod.natCast_zmod_val]; exact ht⟩

theorem PrimeImage.distinct {f g : R →+* F} (h : PrimeImage f) (hne : f ≠ g) :
    RingHom.ker f ≠ RingHom.ker g := by
  intro he
  apply hne
  ext x
  obtain ⟨n,hn⟩ := h x
  have hx : x-(n:R) ∈ RingHom.ker f := by change f _ = 0; rw [map_sub,map_natCast,hn,sub_self]
  rw [he] at hx
  change g _ = 0 at hx
  rw [map_sub,map_natCast,hn,sub_eq_zero] at hx
  exact hx.symm

end PrimeForm

/-!
## Distinct homomorphisms with residual Frobenius invariance
-/

section TwinMaps

open Arithmetic

variable {F K R : Type} [Field F] [Field K] [CommRing R] {p : ℕ}

theorem PrimeImage.card {f : R →+* F} (h : PrimeImage f) (hp : p.Prime) (hz : (p:F)=0) :
    Nat.card (R ⧸ RingHom.ker f) = p := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F p := (CharP.charP_iff_prime_eq_zero hp).mpr hz
  let j := ZMod.castHom (dvd_refl p) F
  have he : f.range = j.range := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      obtain ⟨n,hn⟩ := h x
      exact ⟨n,(map_natCast j _).trans hn⟩
    rintro _ ⟨t,rfl⟩
    exact ⟨(t.val:R),by rw [map_natCast,← map_natCast j,ZMod.natCast_zmod_val]⟩
  rw [Nat.card_congr (RingHom.quotientKerEquivRange f).toEquiv,he]
  let u : ZMod p → j.range := fun t => ⟨j t,t,rfl⟩
  have hu : Function.Bijective u :=
    ⟨fun _ _ he => j.injective (congrArg Subtype.val he),fun ⟨_,x,hx⟩ => ⟨x,Subtype.ext hx⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective u hu)]
  simp

/-- Choose a single residual field for two maps and protect their
difference, so their two kernels remain distinct. -/
theorem twins [CharZero K] [Module.Finite ℤ R] (f g : R →+* K)
    (hf : ∀ x, Local (f x)) (hg : ∀ x, Local (g x)) (hne : f ≠ g) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∃ (P Q : Ideal R),
      P.IsPrime ∧ Q.IsPrime ∧ Nat.card (R ⧸ P) = p ∧ Nat.card (R ⧸ Q) = p ∧ P ≠ Q := by
  classical
  obtain ⟨s,hs⟩ := finite_generators R
  obtain ⟨A,hA,hf'⟩ := common (s.image f ∪ s.image g) (by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp h; exact hf t
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp h; exact hg t)
  obtain ⟨u,hu,hu'⟩ := agrees f s hs (fun x hx => hf' _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)))
  obtain ⟨v,hv,hv'⟩ := agrees g s hs (fun x hx => hf' _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
  have h : ∃ z, u z - v z ≠ 0 := by
    by_contra! h
    apply hne
    ext z
    rw [← hu,← hv,sub_eq_zero.mp (h z)]
  obtain ⟨z,hz⟩ := h
  filter_upwards [specialize hA hz,prime_image hs hu',prime_image hs hv'] with p h₁ h₂ h₃ hp
  obtain ⟨F,hF,t,ht,hz'⟩ := h₁ hp
  have hne' : t.comp u ≠ t.comp v := fun he => hz' (by
    rw [map_sub,sub_eq_zero]; exact DFunLike.congr_fun he z)
  have ha := h₂ hp F t ht
  have hb := h₃ hp F t ht
  exact ⟨_,_,RingHom.ker_isPrime _,RingHom.ker_isPrime _,ha.card hp ht,hb.card hp ht,ha.distinct hne'⟩

end TwinMaps

end
end SharpPeriods.Split
