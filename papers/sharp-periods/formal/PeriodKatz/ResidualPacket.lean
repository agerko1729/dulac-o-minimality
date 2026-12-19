module

public import PeriodGeometry.MatrixLattice
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import PeriodKatz.NoSlope

@[expose] public section

/-!
# A split rational annihilator of the correct length

Cayley–Hamilton gives a product of exactly as many
linear factors as the matrix size when all eigenvalues
in an algebraic closure are rational.
-/

noncomputable section

set_option autoImplicit false

open Set Function Polynomial Matrix SharpPeriods.Lattice

namespace SharpPeriods.Arithmetic

variable {R S F : Type*} [CommRing R] [CommRing S] [Field F] [CharZero F] {r : ℕ}

theorem packet_map (f : R →+* S) (g : ℚ →+* R) (A : Matrix (Fin r) (Fin r) R) (q : List ℚ) :
    (packet g A q).map f = packet (f.comp g) (A.map f) q := by
  induction q with
  | nil => exact Matrix.map_one _ (map_zero _) (map_one _)
  | cons b q ih =>
    rw [packet,packet,Matrix.map_mul,ih]
    congr 1
    ext i j
    simp only [Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,map_sub,map_mul,
      RingHom.comp_apply]
    split <;> simp

theorem product_packet (A : Matrix (Fin r) (Fin r) F) (z : Multiset F)
    (h : ∀ x ∈ z, ∃ q : ℚ, x = (q:F)) :
    ∃ q : List ℚ, q.length = z.card ∧
      packet (Rat.castHom F) A q = aeval A (z.map (fun x => X-C x)).prod := by
  induction z using Multiset.induction_on with
  | empty => exact ⟨[],rfl,by simp [packet]⟩
  | cons x z ih =>
    obtain ⟨t,rfl⟩ := h x (by simp)
    obtain ⟨q,hq,he⟩ := ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))
    refine ⟨t::q,by simp [hq],?_⟩
    rw [packet,Multiset.map_cons,Multiset.prod_cons,map_mul,he,map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one]
    rfl

theorem split_packet [IsAlgClosed F] (A : Matrix (Fin r) (Fin r) F)
    (h : ∀ (v : Fin r → F) (z : F), v ≠ 0 → A *ᵥ v = z • v → ∃ q : ℚ, z = (q:F)) :
    ∃ q : List ℚ, q.length = r ∧ packet (Rat.castHom F) A q = 0 := by
  have hs := IsAlgClosed.splits A.charpoly
  have he (x : F) (hx : x ∈ A.charpoly.roots) : ∃ q : ℚ, x = (q:F) := by
    have hl : Module.End.HasEigenvalue A.toLin' x := by
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,Matrix.charpoly_toLin']
      exact isRoot_of_mem_roots hx
    obtain ⟨v,hv⟩ := hl.exists_hasEigenvector
    exact h v x hv.2 hv.apply_eq_smul
  obtain ⟨q,hq,hh⟩ := product_packet A _ he
  refine ⟨q,?_,?_⟩
  · simpa [← hs.natDegree_eq_card_roots] using hq
  rw [hh,← hs.eq_prod_roots_of_monic A.charpoly_monic]
  exact A.aeval_self_charpoly

end SharpPeriods.Arithmetic

end

/-!
## Residue eigenvalues in prime reductions

Pair a reduced differential row with a normalized
residue eigenvector. Differentiation multiplies its
value by the eigenvalue. The prime curvature
therefore multiplies it by the Frobenius difference.
-/

noncomputable section

set_option autoImplicit false

open Set Function Matrix Filter SharpPeriods.Lattice

namespace SharpPeriods.Arithmetic

variable {R F : Type} [CommRing R] [Field F] {r : ℕ}

theorem Generated.enlarge {A : Subring F} (h : Generated A) (s : Set F) (hs : s.Finite) :
    ∃ B : Subring F, Generated B ∧ A ≤ B ∧ s ⊆ B := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨_,Generated.of_finite (t.finite_toSet.union hs),
    Subring.closure_mono subset_union_left,fun _ hx => Subring.subset_closure (.inr hx)⟩

namespace RowEquation

variable (Y : RowEquation R r) (f : R →+* F) (v : Fin r → F) (z : F)
    (hf : ∀ x, f (Y.E.op x) = 0) (hv : Y.A.map f *ᵥ v = z • v)

def pairing (w : Fin r → R) := send f w ⬝ᵥ v

include hf hv in
theorem pairing_action (w : Fin r → R) : pairing f v (Y.op w) = z*pairing f v w := by
  have he : send f (Y.op w) = send f w ᵥ* Y.A.map f := by
    funext a
    change f (Y.E.op (w a) + ∑ b, w b * Y.A b a) = ∑ b, f (w b)*f (Y.A b a)
    simp only [map_add,hf,zero_add,map_sum,map_mul]
  rw [pairing,he,← dotProduct_mulVec,hv,dotProduct_smul]
  rfl

include hf hv in
theorem pairing_powers (p : ℕ) (w : Fin r → R) : pairing f v ((Y.op^p) w) = z^p*pairing f v w := by
  induction p with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,pairing_action Y f v z hf hv,ih,pow_succ',mul_assoc]

include hf hv in
theorem pairing_V (p m : ℕ) (w : Fin r → R) :
    pairing f v ((Y.V p^m) w) = (z^p-z)^m * pairing f v w := by
  have he (u : Fin r → R) : pairing f v (Y.V p u) = (z^p-z)*pairing f v u := by
    rw [V,Chain.curve,LinearMap.sub_apply,pairing,map_sub,sub_dotProduct]
    change pairing f v ((Y.op^p) u) - pairing f v (Y.op u) = _
    rw [pairing_powers Y f v z hf hv,pairing_action Y f v z hf hv,sub_mul]
  induction m with
  | zero => simp
  | succ k ih => rw [pow_succ',Module.End.mul_apply,he,ih,pow_succ',mul_assoc]

def NilOn := ∀ᶠ p : ℕ in atTop, p.Prime → ∃ m : ℕ, ∀ b a, ∃ x : R,
    (Y.V p^m) (Pi.single b 1) a = (p:R)*x

include hf hv in
theorem eigen_rational [CharZero F] (hr : RationalPrimes F) (hg : Generated f.range)
    (hY : Y.NilOn) (hn : v ≠ 0) : ∃ q : ℚ, z = (q:F) := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by by_contra! h; exact hn (funext h)
  let a := (v j)⁻¹
  obtain ⟨B,hB,hf',hb⟩ := hg.enlarge _ (((finite_range v).insert a).insert z)
  let Z : B := ⟨z,hb (mem_insert ..)⟩
  have he (k) : v k ∈ B := hb (.inr (.inr (mem_range_self _)))
  have hi : a ∈ B := hb (.inr (.inl rfl))
  refine hr B hB Z ?_
  filter_upwards [hY] with p hp hpr G iG g hz
  obtain ⟨m,hm⟩ := hp hpr
  choose u hu using hm j
  let x := (∑ i, f (u i)*v i) * a
  have hx : x ∈ B := B.mul_mem (B.sum_mem fun k _ => B.mul_mem (hf' ⟨_,rfl⟩) (he k)) hi
  have hh := pairing_V Y f v z hf hv p m (Pi.single j 1)
  rw [show pairing f v (Pi.single j 1) = v j by simp [pairing,send_basis]] at hh
  change (∑ i, f ((Y.V p^m) (Pi.single j 1) i)*v i) = (z^p-z)^m*v j at hh
  simp only [hu,map_mul,map_natCast,mul_assoc,← Finset.mul_sum] at hh
  have hu' : (Z^p-Z)^m = (p:B)*⟨x,hx⟩ := by
    apply Subtype.ext
    change (z^p-z)^m = (p:F)*x
    rw [show x = _ * (v j)⁻¹ from rfl,← mul_assoc,hh,mul_inv_cancel_right₀ hj]
  have ht := congrArg g hu'
  rw [map_pow,map_sub,map_pow,map_mul,map_natCast,hz,zero_mul] at ht
  by_contra hc
  exact pow_ne_zero _ (sub_ne_zero.mpr hc) ht

end RowEquation

end SharpPeriods.Arithmetic

end

/-!
## The rational residue polynomial

On a regular equation the arithmetic prime
curvature contracts from the punctured model.
All eigenvalues of the residual matrix in the
algebraic closure are then rational.
-/

noncomputable section

set_option autoImplicit false

open Set Function Matrix Filter SharpPeriods.Lattice SharpPeriods.Arithmetic.RowEquation

namespace SharpPeriods.Arithmetic

variable {K F : Type} [Field K] [Field F] {r : ℕ} {Y : RowEquation K r}

theorem RowEquation.Locus.contracts {R : Subring K} {t : K} (L : Y.Locus R t) (ht : t ≠ 0)
    (h : Y.Closed L.A) : (Y.restrict h).NilOn := by
  filter_upwards [L.nil,Arithmetic.contracts L.A L.t₀ L.fg ht] with p hp hc hpr
  obtain ⟨m,hm⟩ := hp hpr
  refine ⟨m,fun i j => ?_⟩
  obtain ⟨x,hx,he⟩ := hm i j
  let y := ((Y.restrict h).V p^m) (Pi.single i 1) j
  have hh : (y : K) = p*x := by
    have hu := (Y.inclusion h).curvature p m (Pi.single i 1)
    rw [send_basis] at hu
    exact (congrFun hu j).trans he
  have hui := hc hpr _ y.2 _ hx hh
  exact ⟨⟨x,hui⟩,Subtype.ext hh⟩

namespace SpecialFiber

variable [CharZero F] (H : SpecialFiber Y.E F)

theorem rational_packet (hp : RationalPrimes (AlgebraicClosure F)) (hs : Y.Spreads H.R H.t)
    (c : ℚ →+* H.R) (M : Matrix (Fin r) (Fin r) H.R) (he : M.map H.R.subtype = Y.A) :
    ∃ q : List ℚ, q.length = r ∧ ∀ i j, H.t ∣ packet c M q i j := by
  let s := range fun ij : Fin r × Fin r => Y.A ij.1 ij.2
  have hsr : s ⊆ H.R := by rintro _ ⟨⟨i,j⟩,rfl⟩; rw [← he]; exact (M i j).2
  obtain ⟨L,hl,_⟩ := hs s ∅ (finite_range _) hsr finite_empty
  have h : Y.Closed L.A := ⟨L.stable,fun i j => hl (mem_range_self (i,j))⟩
  let X := Y.restrict h
  let g := (algebraMap F (AlgebraicClosure F)).comp H.eval
  let f := g.comp (Subring.inclusion L.into)
  have ht : ∀ x, f (X.E.op x) = 0 := by
    intro x
    have hi := H.transverse_zero (x := Subring.inclusion L.into x) (y := Subring.inclusion L.into (X.E.op x)) rfl
    simp only [f,g,RingHom.comp_apply,hi,map_zero]
  have hm : M.map g = X.A.map f := by
    ext i j
    have hv : M i j = Subring.inclusion L.into (X.A i j) := Subtype.ext (congrFun (congrFun he i) j)
    rw [Matrix.map_apply,Matrix.map_apply,hv]
    rfl
  obtain ⟨q,hq,ha⟩ := split_packet (X.A.map f) (fun v z hn hv =>
    X.eigen_rational f v z ht hv hp (L.fg.image f) (L.contracts H.nonzero h) hn)
  have hc : g.comp c = Rat.castHom (AlgebraicClosure F) := Subsingleton.elim _ _
  have hu : (packet c M q).map g = 0 := by rw [packet_map,hc,hm,ha]
  refine ⟨q,hq,fun i j => H.divides _ ?_⟩
  apply (algebraMap F (AlgebraicClosure F)).injective
  rw [map_zero]
  exact congrFun (congrFun hu i) j

end SpecialFiber

end SharpPeriods.Arithmetic