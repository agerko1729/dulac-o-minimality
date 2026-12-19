module

public import Mathlib.RingTheory.Localization.FractionRing
public import PeriodNil.Joint

@[expose] public section

/-!
# A finite set of coefficients for specializing the symbol identities
-/

namespace SharpPeriods.Nil

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Characteristic equations over a commutative ring
-/

section ToricLaw

open Connection Volumes

variable {m d l : ℕ} {R S : Type} [CommRing R] [CommRing S]

inductive Test (m d l : ℕ)
  | scale (a : Fin (l+2))
  | degree (j : Fin m)
  | box (a b : Fin (l+2)) (i j k t : Power m d) (h : i.val+j.val=k.val+t.val)

def value (x u : Index m d l → R) : Test m d l → R
  | .scale a => ∑ b : Power m d, x (a,b)*u (a,b)
  | .degree j => ∑ t, (t.2.val j : R)*x t*u t
  | .box a b i j k t _ => u (a,i)*u (b,j)-u (a,k)*u (b,t)

def Vanish (x u : Index m d l → R) := ∀ b, value x u b = 0

theorem map_value (x u : Index m d l → R) (f : R →+* S) (b : Test m d l) :
    f (value x u b) = value (f ∘ x) (f ∘ u) b := by
  cases b <;> simp only [value,map_sum,map_mul,map_natCast,map_sub,Function.comp_apply]

theorem Vanish.joint {F : Type} [Field F] [Algebra ℂ F] {x u : Index m d l → F}
    (h : Vanish x u) (hx : AlgebraicIndependent ℂ x) : u = 0 := by
  have he : Exchange u := fun a b i j k t h' => sub_eq_zero.mp (h (.box a b i j k t h'))
  have hl : LabelSum x u := fun a => h (.scale a)
  have ho : ∑ t, x t*u t = 0 := by rw [Fintype.sum_prod_type]; exact Finset.sum_eq_zero fun a _ => hl a
  let y (j : Vertex m) := ∑ t, (weight t.2 j : F)*x t*u t
  have hs (j : Fin m) : y j.succ = 0 := by simpa only [y,wt_succ,value] using h (.degree j)
  have ht : ∑ j, y j = 0 := by
    unfold y
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← Nat.cast_sum, weight_sum, mul_assoc, ← Finset.mul_sum,ho,mul_zero]
  rw [Fin.sum_univ_succ] at ht
  have h₀ : y 0 = 0 := by simpa only [hs,Finset.sum_const_zero,add_zero] using ht
  exact joint_zero hx he hl (Fin.cases h₀ hs)

abbrev Symbols (m d l : ℕ) (R : Type) [CommRing R] := MvPolynomial (Index m d l) R

def law (x : Index m d l → R) : Test m d l → Symbols m d l R :=
  value (MvPolynomial.C ∘ x) MvPolynomial.X

def equations (x : Index m d l → R) := Ideal.span (range (law x))

theorem kill {x : Index m d l → R} (g : Symbols m d l R →+* S) :
    equations x ≤ RingHom.ker g ↔ Vanish (g ∘ MvPolynomial.C ∘ x) (g ∘ MvPolynomial.X) := by
  rw [equations,Ideal.span_le,range_subset_iff]
  change (∀ b, g (value _ _ b) = 0) ↔ _
  simp only [map_value,Vanish]

theorem map_law {x : Index m d l → R} (f : R →+* S) (b : Test m d l) :
    MvPolynomial.map f (law x b) = law (f ∘ x) b := by
  unfold law
  rw [map_value]
  simp only [Function.comp_def,MvPolynomial.map_C,MvPolynomial.map_X]

end ToricLaw

/-!
## Powers of every curvature symbol lie in the characteristic ideal
-/

section Radical

open Volumes MvPolynomial

variable {m d l : ℕ} {I F L : Type} [Field F] [Field L] [Algebra ℂ F]

theorem independent_map {x : I → F} (h : AlgebraicIndependent ℂ x) (f : F →+* L) :
    letI := (f.comp (algebraMap ℂ F)).toAlgebra
    AlgebraicIndependent ℂ (f ∘ x) := by
  let _ := (f.comp (algebraMap ℂ F)).toAlgebra
  let g : F →ₐ[ℂ] L := {f with commutes' := fun _ => rfl}
  exact h.map' (f := g) f.injective

theorem symbol_radical {x : Index m d l → F} (h : AlgebraicIndependent ℂ x) (i : Index m d l) :
    X i ∈ (equations x).radical := by
  rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
  intro J hJ
  let _ := hJ.2
  let R := Symbols m d l F ⧸ J
  let E := FractionRing R
  let g := (algebraMap R E).comp (Ideal.Quotient.mk J)
  have he : RingHom.ker g = J := by
    ext q
    change algebraMap R E (Ideal.Quotient.mk J q) = 0 ↔ q ∈ J
    rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hv := (kill g).mp (he.symm ▸ hJ.1)
  let f := g.comp C
  let _ := (f.comp (algebraMap ℂ F)).toAlgebra
  have h₀ := hv.joint (independent_map h f)
  rw [← he]
  exact congrFun h₀ i

theorem symbol_power {x : Index m d l → F} (h : AlgebraicIndependent ℂ x) (i : Index m d l) :
    ∃ k : ℕ, X i^k ∈ equations x := symbol_radical h i

end Radical

/-!
## A finite set of coefficients for specializing the symbol identities
-/

section Spread

open Volumes MvPolynomial

variable {m d l : ℕ} {F : Type} [Field F] {x : Index m d l → F}

theorem descend_coefficients {I : Type} (q : MvPolynomial I F) (S : Subring F)
    (h : (q.coeffs : Set F) ⊆ S) : ∃ b, MvPolynomial.map S.subtype b = q :=
  mem_range_map_iff_coeffs_subset.mpr fun c hc => ⟨⟨c,h hc⟩,rfl⟩

def Descends (x : Index m d l → F) (q : Symbols m d l F) :=
  ∃ B : Finset F, ∀ (S : Subring F), (B : Set F) ⊆ S →
    ∀ y : Index m d l → S, S.subtype ∘ y = x →
      ∃ b ∈ equations y, MvPolynomial.map S.subtype b = q

theorem descend {q : Symbols m d l F} (h : q ∈ equations x) : Descends x q := by
  classical
  induction h using Submodule.span_induction with
  | mem b h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨∅,fun S _ y he => ⟨law y i,Ideal.subset_span (mem_range_self i),by rw [map_law,he]⟩⟩
  | zero => exact ⟨∅,fun S _ y _ => ⟨0,(equations y).zero_mem,map_zero _⟩⟩
  | add a b _ _ ha hb =>
    obtain ⟨A,hA⟩ := ha
    obtain ⟨B,hB⟩ := hb
    refine ⟨A ∪ B,fun S h y he => ?_⟩
    obtain ⟨a',ha',ea⟩ := hA S (fun _ hc => h (Finset.mem_union_left _ hc)) y he
    obtain ⟨b',hb',eb⟩ := hB S (fun _ hc => h (Finset.mem_union_right _ hc)) y he
    exact ⟨a'+b',(equations y).add_mem ha' hb',by rw [map_add,ea,eb]⟩
  | smul a b _ hb =>
    obtain ⟨B,hB⟩ := hb
    refine ⟨a.coeffs ∪ B,fun S h y he => ?_⟩
    obtain ⟨a',ea⟩ := descend_coefficients a S (fun _ hc => h (Finset.mem_union_left _ hc))
    obtain ⟨b',hb',eb⟩ := hB S (fun _ hc => h (Finset.mem_union_right _ hc)) y he
    exact ⟨a'*b',(equations y).mul_mem_left _ hb',by rw [map_mul,ea,eb,smul_eq_mul]⟩

/-- Both the auxiliary coefficients and the exponents are chosen before
the coefficient ring and the specialization, hence before the prime. -/
theorem specialize [Algebra ℂ F] (h : AlgebraicIndependent ℂ x) :
    ∃ (B : Finset F) (k : Index m d l → ℕ),
      ∀ (S : Subring F), (B : Set F) ⊆ S → ∀ y : Index m d l → S, S.subtype ∘ y = x →
        ∀ (R : Type) [CommRing R] (f : S →+* R) (u : Index m d l → R),
          Vanish (f ∘ y) u → ∀ i, u i ^ k i = 0 := by
  classical
  choose k hk using symbol_power h
  choose B hB using fun i => descend (hk i)
  refine ⟨Finset.univ.biUnion B,k,fun S hS y hy R _ f u hu i => ?_⟩
  have hsub : ((B i) : Set F) ⊆ S := fun _ hc => hS (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hc⟩)
  obtain ⟨b,hb,he⟩ := hB i S hsub y hy
  have he' : b = X i ^ k i := map_injective S.subtype Subtype.val_injective (by simpa using he)
  let g := eval₂Hom f u
  have hg : equations y ≤ RingHom.ker g := (kill g).mpr (by simpa [g,Function.comp_def] using hu)
  have hz := hg hb
  change g b = 0 at hz
  simpa [g,he'] using hz

end Spread

end
end SharpPeriods.Nil
