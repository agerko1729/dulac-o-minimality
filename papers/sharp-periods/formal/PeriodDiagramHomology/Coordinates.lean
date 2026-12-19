module

public import PeriodDiagramAtlas.Template

@[expose] public section

/-!
# Rational coefficients in singular chains

Every rational linear endomorphism of the coefficient
field acts on free chains. It commutes with the face
maps, pushforwards and rational weighted combinations.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles.Chains
open scoped Classical

namespace SharpPeriods.Diagram.Coeff

variable {α β X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

abbrev R : Submodule ℚ ℂ := (Algebra.linearMap ℚ ℂ).range

theorem rational (q : ℚ) : (q : ℂ) ∈ R := ⟨q,rfl⟩

theorem sign_mem (i : ℕ) : (-1:ℂ)^i ∈ R := by
  simpa only [Rat.cast_pow,Rat.cast_neg,Rat.cast_one] using rational ((-1)^i)

variable (u : ℂ →ₗ[ℚ] ℂ)

def free : Free α →ₗ[ℚ] Free α := Finsupp.mapRange.linearMap u

theorem applies (x : Free α) (i : α) : free u x i = u (x i) := rfl

theorem scale {a : ℂ} (ha : a ∈ R) (x : Free α) : free u (a • x) = a • free u x := by
  obtain ⟨q,rfl⟩ := ha
  change free u ((q:ℂ) • x) = (q:ℂ) • free u x
  rw [Rat.cast_smul_eq_qsmul,Rat.cast_smul_eq_qsmul,map_smul]

theorem basis (c : ℂ) (i : α) : free u (c • atom i) = u c • atom i := by
  ext j
  by_cases h : i = j <;> simp [applies,atom,h]

theorem preserves {S : Set α} {z : Free α} (h : z ∈ supports S) : free u z ∈ supports S := by
  intro i hi
  apply h
  simp only [Finset.mem_coe,Finsupp.mem_support_iff] at hi ⊢
  intro he
  exact hi (by rw [applies,he,map_zero])

theorem maps (f : α → β) (x : Free α) : free u (push f x) = push f (free u x) := by
  rw [← sum_atoms x]
  simp only [map_sum,map_smul,basis,push_atom]

theorem singular (f : C(X,Y)) (x : Chain X n) : free u (mapping f n x) = mapping f n (free u x) :=
  maps u _ x

theorem faces (x : Chain X (n+1)) : free u (boundary X n x) = boundary X n (free u x) := by
  rw [← sum_atoms x]
  simp only [map_sum,map_smul,basis,boundary_atom,Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm (x σ),scale u (show sign i ∈ R from sign_mem _),basis,smul_comm (sign i)]

end SharpPeriods.Diagram.Coeff

end

/-!
## Scalar projections commute with the total differential
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles.Chains
open scoped Classical

namespace SharpPeriods.Diagram

variable {G : Shape}

theorem Shape.Rational.mem (h : G.Rational) (i j : G.Node) (e : G.Edge i j) : G.weight i j e ∈ Coeff.R := by
  obtain ⟨q,hq⟩ := h i j e
  rw [hq]
  exact Coeff.rational q

namespace System

variable (D : System G)

def rational : Submodule ℚ D.Total where
  carrier := {z | ∀ n i σ, z n i σ ∈ Coeff.R}
  zero_mem' _ _ _ := Coeff.R.zero_mem
  add_mem' hx hy n i σ := Coeff.R.add_mem (hx n i σ) (hy n i σ)
  smul_mem' r _ hx n i σ := Coeff.R.smul_mem r (hx n i σ)

variable (u : ℂ →ₗ[ℚ] ℂ)

def change : D.Total →ₗ[ℚ] D.Total where
  toFun z n i := Coeff.free u (z n i)
  map_add' x y := funext fun n => funext fun i => (Coeff.free u).map_add (x n i) (y n i)
  map_smul' r x := funext fun n => funext fun i => (Coeff.free u).map_smul r (x n i)

theorem change_apply (z : D.Total) (n i) : D.change u z n i = Coeff.free u (z n i) := rfl

theorem change_scalar {z : D.Total} (hz : z ∈ D.rational) (c : ℂ) :
    D.change u (c • z) = u c • z := by
  funext n i
  ext σ
  obtain ⟨q,hq⟩ := hz n i σ
  change u (c * z n i σ) = u c * z n i σ
  rw [← hq,mul_comm c,mul_comm (u c)]
  change u ((q:ℂ) * c) = (q:ℂ) * u c
  rw [← Rat.smul_def,← Rat.smul_def,map_smul]

theorem change_fixed {z : D.Total} (hz : z ∈ D.rational) (hu : u 1 = 1) : D.change u z = z := by
  simpa only [hu,one_smul] using D.change_scalar u hz 1

theorem change_rational (hu : ∀ c, u c ∈ Coeff.R) (z : D.Total) : D.change u z ∈ D.rational :=
  fun n i σ => hu (z n i σ)

theorem change_grade {k : ℕ} {z : D.Total} (hz : z ∈ D.grade k) : D.change u z ∈ D.grade k := by
  intro n i hn
  rw [change_apply,hz n i hn,map_zero]

theorem change_diff (h : G.Rational) (z : D.Total) : D.change u (D.diff z) = D.diff (D.change u z) := by
  funext n i
  simp only [change_apply,diff_apply,Pi.add_apply,vert_apply,horiz_apply,edge_apply,map_add,map_sum,
    Coeff.scale u (h.mem _ _ _),Coeff.singular]
  rw [Coeff.scale u (show G.sign i ∈ Coeff.R from Coeff.sign_mem _),Coeff.faces]

theorem change_cycle (h : G.Rational) {k : ℕ} {z : D.Total} (hz : z ∈ D.cycles k) :
    D.change u z ∈ D.cycles k := by
  refine ⟨D.change_grade u hz.1,?_⟩
  change D.diff (D.change u z) = 0
  rw [← D.change_diff u h,show D.diff z = 0 from hz.2,map_zero]

theorem change_boundary (h : G.Rational) {k : ℕ} {z : D.Total} (hz : z ∈ D.boundaries k) :
    D.change u z ∈ D.boundaries k := by
  obtain ⟨w,hw,rfl⟩ := hz
  exact ⟨_,D.change_grade u hw,(D.change_diff u h w).symm⟩

variable {D}

def Supported.Generated (S : D.Supported) := ∀ n i, ∃ A : Set (Simp (D.X i) n), S.node n i = supports A

theorem Supported.Generated.stable {S : D.Supported} (h : S.Generated) {z : D.Total} (hz : z ∈ S.all) :
    D.change u z ∈ S.all := by
  intro n i
  obtain ⟨A,hA⟩ := h n i
  have hi : z n i ∈ S.node n i := hz n i
  change Coeff.free u (z n i) ∈ S.node n i
  rw [hA] at hi ⊢
  exact Coeff.preserves u hi

theorem Morphism.change {E : System G} (f : D.Morphism E) (z : D.Total) :
    E.change u (f.lift z) = f.lift (D.change u z) := by
  funext n i
  exact Coeff.singular u (f.map i) (z n i)

end System

end SharpPeriods.Diagram

end

/-!
## Expanding finite chains over the rationals

A homogeneous chain involves finitely many complex
coefficients. Only finitely many coordinates relative
to a field basis are needed to expand it.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles.Chains
open scoped Classical

namespace SharpPeriods.Diagram.Coeff

abbrev Index := Module.Free.ChooseBasisIndex ℚ ℂ

def B := Module.Free.chooseBasis ℚ ℂ

def coord (i : Index) : ℂ →ₗ[ℚ] ℂ := (Algebra.linearMap ℚ ℂ).comp (B.coord i)

theorem coord_eq (i : Index) (z : ℂ) : coord i z = ((B.repr z i : ℚ) : ℂ) := rfl

theorem inR (i : Index) (z : ℂ) : coord i z ∈ R := rational _

theorem read (i j : Index) : coord i (B j) = if j = i then 1 else 0 := by
  rw [coord_eq,Module.Basis.repr_self,Finsupp.single_apply]
  split <;> simp

theorem sum {s : Finset Index} {c : ℂ} (h : (B.repr c).support ⊆ s) :
    ∑ i ∈ s, (B.repr c i) • B i = c := by
  have hv : ∑ i ∈ (B.repr c).support, (B.repr c i) • B i = c := B.linearCombination_repr c
  rw [← Finset.sum_subset h (fun i _ hi => ?_)]
  · exact hv
  · rw [Finsupp.notMem_support_iff.mp hi,zero_smul]

theorem split : ∃ u : ℂ →ₗ[ℚ] ℂ, (∀ z, u z ∈ R) ∧ u 1 = 1 := by
  have hh : ∃ i, B.repr 1 i ≠ 0 := by
    by_contra! h
    have he : B.repr 1 = B.repr 0 := by ext i; simp [h]
    exact one_ne_zero (B.repr.injective he)
  obtain ⟨i,hi⟩ := hh
  let q := B.repr 1 i
  refine ⟨q⁻¹ • coord i,fun z => R.smul_mem q⁻¹ (inR i z),?_⟩
  rw [LinearMap.smul_apply,coord_eq,Rat.smul_def,← Rat.cast_mul,inv_mul_cancel₀ hi,Rat.cast_one]

end SharpPeriods.Diagram.Coeff

namespace SharpPeriods.Diagram.System

variable {G : Shape} (D : System G) {k : ℕ}

theorem coordinates {z : D.Total} (hz : z ∈ D.grade k) :
    ∃ s : Finset Coeff.Index, z = ∑ i ∈ s, Coeff.B i • D.change (Coeff.coord i) z := by
  let s := (Finset.range (k+1)).biUnion fun n => Finset.univ.biUnion fun j =>
    (z n j).support.biUnion fun σ => (Coeff.B.repr (z n j σ)).support
  have hs n j σ : (Coeff.B.repr (z n j σ)).support ⊆ s := by
    by_cases he : z n j σ = 0
    · simp [he]
    have hn : n ∈ Finset.range (k+1) := by
      rw [Finset.mem_range]
      by_contra! hi
      exact he (by rw [hz n j (by omega),Finsupp.zero_apply])
    exact fun i hi => Finset.mem_biUnion.mpr ⟨n,hn,Finset.mem_biUnion.mpr
      ⟨j,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨σ,Finsupp.mem_support_iff.mpr he,hi⟩⟩⟩
  refine ⟨s,?_⟩
  funext n j
  ext σ
  simp only [Finset.sum_apply,Pi.smul_apply,Finsupp.finsetSum_apply,Finsupp.smul_apply,change_apply,
    Coeff.applies,Coeff.coord_eq,smul_eq_mul]
  calc
    z n j σ = ∑ i ∈ s, (Coeff.B.repr (z n j σ) i) • Coeff.B i := (Coeff.sum (hs n j σ)).symm
    _ = _ := Finset.sum_congr rfl fun i _ => by rw [Rat.smul_def,mul_comm]

end SharpPeriods.Diagram.System