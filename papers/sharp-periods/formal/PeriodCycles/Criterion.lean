module

public import PeriodCycles.Classes

@[expose] public section

/-!
# The relative cycle and boundary conditions

A representative exists exactly for chains whose outgoing
boundary is relative. Its class vanishes precisely when
it is a boundary modulo relative chains.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open CategoryTheory Set Transport HomologicalComplex

namespace Chains

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y} {n : ℕ}

def IsCycle (A : Set X) : ∀ n, Chain X n → Prop
  | 0, _ => True
  | n+1, c => boundary X n c ∈ supports (within A n)

theorem Represents.isCycle {c : Chain X n} {v : H A n} (hc : Represents A n c v) : IsCycle A n c := by
  cases n with
  | zero => trivial
  | succ n => exact boundary_relative A n hc

theorem IsCycle.zero_d {c : Chain X n} (h : IsCycle A n c) (k : ℕ) :
    (relative A).d n k (rel A n c) = 0 := by
  by_cases hk : k+1=n
  · subst n
    rw [← rel_boundary]
    exact (rel_eq_zero A k _).mpr h
  rw [(relative A).shape n k hk]
  rfl

theorem IsCycle.represents {c : Chain X n} (hc : IsCycle A n c) : ∃ v, Represents A n c v := by
  let K := relative A
  let S := K.sc n
  let x : S.moduleCatLeftHomologyData.K := ⟨rel A n c,hc.zero_d _⟩
  let y := S.moduleCatCyclesIso.inv x
  refine ⟨K.homologyπ n y,?_⟩
  have he : K.iCycles n y = rel A n c := ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_iCycles x
  have hv := ConcreteCategory.congr_hom (K.homology_π_ι n) y
  exact (congrArg (K.pOpcycles n) he.symm).trans hv.symm

theorem residue_eq_zero_iff (c : Chain X n) :
    residue A n c = 0 ↔ ∃ b : Chain X (n+1), c - boundary X n b ∈ supports (within A n) := by
  constructor
  · intro h
    let K := relative A
    have he : rel A n c ∈ (K.d ((ComplexShape.down ℕ).prev n) n).hom.range :=
      ((K.sc n).moduleCat_pOpcycles_eq_zero_iff _).mp h
    rw [show (ComplexShape.down ℕ).prev n = n+1 by simp] at he
    obtain ⟨x,hx⟩ := he
    obtain ⟨b,rfl⟩ := rel_surjective A (n+1) x
    refine ⟨b,(rel_eq_zero A n _).mp ?_⟩
    rw [map_sub,rel_boundary,sub_eq_zero]
    exact hx.symm
  · rintro ⟨b,hb⟩
    have h := residue_relative A n hb
    rwa [map_sub,residue_boundary,sub_zero] at h

abbrev relativeMap (f : pair A ⟶ pair B) : relative A ⟶ relative B :=
  SSetPair.chainComplexMap (singularPairs.map f) Scalars

abbrev underlying (f : pair A ⟶ pair B) : C(X,Y) := f.hom.right.hom

theorem rel_map (f : pair A ⟶ pair B) (c : Chain X n) :
    rel B n (mapping (underlying f) n c) = (relativeMap f).f n (rel A n c) := by
  have h : absolute.map f.hom.right ≫ project B = project A ≫ relativeMap f :=
    ((SSetPair.chainComplexFunctorπ _).app Scalars).naturality (singularPairs.map f)
  have hh := congrArg (fun k : cx X ⟶ relative B => k.f n (encode X n c)) h
  exact (congrArg ((project B).f n) (encode_map (underlying f) c)).trans hh

theorem Represents.map {c : Chain X n} {v : H A n} (hc : Represents A n c v) (f : pair A ⟶ pair B) :
    Represents B n (mapping (underlying f) n c) ((singular n).map f v) := by
  let φ := relativeMap f
  have he := ConcreteCategory.congr_hom (p_opcyclesMap φ n) (rel A n c)
  have hh := ConcreteCategory.congr_hom (homologyι_naturality φ n) v
  have e : residue B n (mapping (underlying f) n c) = opcyclesMap φ n (residue A n c) :=
    (congrArg ((relative B).pOpcycles n) (rel_map f c)).trans he.symm
  exact e.trans ((congrArg (opcyclesMap φ n) hc).trans hh.symm)

end Chains

end SharpPeriods.Cycles
