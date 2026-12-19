module

public import PeriodKatz.NilChart
public import PeriodKatz.Slope

@[expose] public section

/-!
# Reduction at a marked divisor

The residue projection is defined on the image of
the valuation ring in the chart field. A minimal
pole order has nonzero leading coefficient when
positive. The Euler derivation reduces to zero.
-/

noncomputable section

set_option autoImplicit false

open Set Function SharpPeriods.Lattice

namespace SharpPeriods.Arithmetic

variable {K F : Type} [Field K] [Field F]

theorem Generated.image {R S : Type*} [CommRing R] [CommRing S] {A : Subring R}
    (ha : Generated A) (f : A →+* S) : Generated f.range := by
  obtain ⟨c,hc,he⟩ := ha.self
  have h : Subring.closure (f '' c) = f.range := by
    refine le_antisymm (Subring.closure_le.mpr (by rintro _ ⟨x,_,rfl⟩; exact ⟨x,rfl⟩)) ?_
    have hv : ⊤ ≤ (Subring.closure (f '' c)).comap f := by
      rw [← he,Subring.closure_le]
      exact fun x hx => Subring.subset_closure ⟨x,hx,rfl⟩
    rintro y ⟨x,rfl⟩
    exact hv (show x ∈ ⊤ from trivial)
  rw [← h]; exact Generated.of_finite (hc.image _)

structure SpecialFiber (D : RingDerivative K) (F : Type) [Field F] where
  R : Subring K
  t : R
  nonzero : (t:K) ≠ 0
  parameter : D.op t = t
  eval : R →+* F
  vanishes : eval t = 0
  divides : ∀ w : R, eval w = 0 → t ∣ w
  clears : ∀ x : K, ∃ k : ℕ, (t:K)^k*x ∈ R
  transverse : ∀ x : R, ∃ y : R, D.op x = t*y

namespace SpecialFiber

variable {D : RingDerivative K} (H : SpecialFiber D F)

theorem order (x : K) : ∃ (k : ℕ) (v : H.R), (H.t:K)^k*x = v ∧ (0 < k → H.eval v ≠ 0) := by
  classical
  let k := Nat.find (H.clears x)
  let v : H.R := ⟨_,Nat.find_spec (H.clears x)⟩
  refine ⟨k,v,rfl,fun hk hv => ?_⟩
  obtain ⟨u,hu⟩ := H.divides v hv
  have he : (H.t:K)^(k-1)*x = u := by
    apply mul_left_cancel₀ H.nonzero
    rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel hk]
    exact congrArg Subtype.val hu
  have hg : (H.t:K)^(k-1)*x ∈ H.R := by rw [he]; exact u.2
  exact Nat.find_min (H.clears x) (Nat.sub_lt hk one_pos) hg

theorem transverse_zero {x y : H.R} (h : D.op x = y) : H.eval y = 0 := by
  obtain ⟨v,hv⟩ := H.transverse x
  rw [show y = H.t*v from Subtype.ext (h.symm.trans hv),map_mul,H.vanishes,zero_mul]

end SpecialFiber

end SharpPeriods.Arithmetic

namespace SharpPeriods.AlgebraicChart.Affine.Disc

open IsLocalRing

variable {n a : ℕ} {A : Affine n a} (D : A.Disc) (i : Fin n)

abbrev Residue := ResidueField (D.At i)

def axisResidue := residue (D.At i)

instance : CharZero (D.Residue i) :=
  ⟨by
    intro m n he
    let f := (D.axisResidue i).comp (D.axisScalar i)
    exact Nat.cast_injective (R := ℂ) (f.injective (by simpa only [map_natCast] using he))⟩

def axisEmbed : D.At i ≃+* D.regularAt i := RingEquiv.ofBijective (D.incl i).rangeRestrict
  ⟨fun _ _ he => IsFractionRing.injective _ _ (congrArg Subtype.val he),by
    rintro ⟨x,y,hy⟩
    exact ⟨y,Subtype.ext hy⟩⟩

def special (hi : i.val < D.s) : Arithmetic.SpecialFiber (D.transverseOp i) (D.Residue i) where
  R := D.regularAt i
  t := D.axisEmbed i (D.generator i)
  nonzero := IsFractionRing.to_map_eq_zero_iff.not.mpr (D.uniformizer i).ne_zero
  parameter := by
    change D.calculus.diff _ (D.incl i _) = D.incl i _
    rw [show D.incl i (D.generator i) = D.parameter i from (D.parameter_eq i).symm]
    exact D.derivative_parameter i hi
  eval := (D.axisResidue i).comp (D.axisEmbed i).symm.toRingHom
  vanishes := by
    change D.axisResidue i ((D.axisEmbed i).symm (D.axisEmbed i _)) = 0
    rw [RingEquiv.symm_apply_apply,axisResidue,residue_eq_zero_iff,D.generated]
    exact Ideal.subset_span (mem_singleton _)
  divides w h := by
    obtain ⟨x,rfl⟩ := (D.axisEmbed i).surjective w
    change D.axisResidue i ((D.axisEmbed i).symm (D.axisEmbed i x)) = 0 at h
    rw [RingEquiv.symm_apply_apply,axisResidue,residue_eq_zero_iff,D.generated,Ideal.mem_span_singleton] at h
    exact map_dvd _ h
  clears x := by
    change ∃ k : ℕ, D.incl i (D.generator i)^k*x ∈ D.regularAt i
    rw [show D.incl i (D.generator i) = D.parameter i from (D.parameter_eq i).symm]
    exact D.clears_regular i x
  transverse x := by
    obtain ⟨x,rfl⟩ := (D.axisEmbed i).surjective x
    obtain ⟨y,hy⟩ := D.axisDiff_transverse i hi x
    refine ⟨D.axisEmbed i y,?_⟩
    change D.calculus.diff _ (algebraMap (D.At i) D.Field x) = D.incl i _ * D.incl i y
    rw [← D.calculus.base_eq (D.axis_regular i),← map_mul,← hy]
    rfl

theorem special_t (hi : i.val < D.s) : ((D.special i hi).t:D.Field) = D.parameter i := (D.parameter_eq i).symm

end SharpPeriods.AlgebraicChart.Affine.Disc

end

/-!
## Regularity of a scalar equation

Clear the poles with minimal powers of the
parameter. The maximal ratio of pole order to
derivative index gives a forbidden positive slope
if any coefficient has a pole.
-/

noncomputable section

set_option autoImplicit false

open Set Function Filter SharpPeriods.Lattice SharpPeriods.Arithmetic.RowEquation

namespace SharpPeriods.Arithmetic

variable {K F : Type} [Field K] [Field F]

def ManyPrimes (F : Type) [Field F] :=
  ∀ (B : Subring F), Generated B → ∀ z : B, z ≠ 0 → ∀ N : ℕ,
    ∃ (p : ℕ), N ≤ p ∧ p.Prime ∧ ∃ (T : Type) (_ : Field T) (g : B →+* T), (p:T) = 0 ∧ g z ≠ 0

def RationalPrimes (F : Type) [Field F] [CharZero F] :=
  ∀ (B : Subring F), Generated B → ∀ z : B,
    (∀ᶠ p : ℕ in atTop, p.Prime → ∀ (T : Type) [Field T] (g : B →+* T), (p:T) = 0 → (g z)^p = g z) →
    ∃ q : ℚ, (z:F) = (q:F)

variable {d : ℕ}

theorem maximal_ratio (k : Fin (d+1) → ℕ) :
    ∃ i : Fin (d+1), ∀ j : Fin (d+1), (1+i.val) * k j ≤ (k i) * (1+j.val) := by
  classical
  let f := fun j : Fin (d+1) => (k j:ℚ) / (1+(j.val:ℚ))
  obtain ⟨i,hi,h⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨i,fun j => ?_⟩
  have ht := (div_le_div_iff₀ (by positivity : 0 < 1+(j.val:ℚ))
    (by positivity : 0 < 1+(i.val:ℚ))).mp (h j (Finset.mem_univ j))
  rw [mul_comm]
  exact_mod_cast ht

namespace SpecialFiber

variable {D : RingDerivative K} (H : SpecialFiber D F)

theorem regular (hp : ManyPrimes F) (c : Fin (d+1) → K) (hs : (companion D c).Spreads H.R H.t) :
    ∀ j, c j ∈ H.R := by
  classical
  choose k v he hv using fun j => H.order (c j)
  obtain ⟨i,hi⟩ := maximal_ratio k
  have hz : k i = 0 := by
    by_contra hn
    have hk := Nat.pos_of_ne_zero hn
    let s := range fun j => (v j:K)
    obtain ⟨L,hv',_⟩ := hs s ∅ (finite_range _) (by rintro _ ⟨j,rfl⟩; exact (v j).2) finite_empty
    let u := fun j => (⟨v j,hv' (mem_range_self j)⟩ : L.A)
    let f := H.eval.comp (Subring.inclusion L.into)
    let B := f.range
    have hu : f.rangeRestrict (u i) ≠ 0 := by
      intro hx
      exact hv i hk (congrArg Subtype.val hx)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (L.nil.and (contracts L.A L.t₀ L.fg H.nonzero))
    obtain ⟨p,hp',pr,T,hT,g,hg,hne⟩ := hp B (L.fg.image f) _ hu N
    let : Field T := hT
    obtain ⟨m,hm⟩ := (hN p hp').1 pr
    let q := g.comp f.rangeRestrict
    have hq : q L.t₀ = 0 := by
      rw [show q L.t₀ = g 0 from congrArg g (Subtype.ext H.vanishes),map_zero]
    let I : Initial K T := ⟨L.A,L.t₀,q,hq,1+i.val,by omega⟩
    let a := k i
    let w := fun j => if I.b*k j = a*(1+j.val) then q (u j) else 0
    have hw : I.Slope a D c w :=
      ⟨hk,L.stable,H.parameter,fun j => ⟨k j,u j,hi j,he j,rfl⟩⟩
    have h₀ := hw.no_positive pr.one_lt hg ((hN p hp').2 pr) (hm 0)
    have h₁ := congrFun h₀ i
    change (if (1+i.val)*k i = k i*(1+i.val) then q (u i) else 0) = 0 at h₁
    rw [ite_eq_left (mul_comm ..)] at h₁
    exact hne h₁
  intro j
  have he' := hi j
  rw [hz,zero_mul,Nat.le_zero,mul_eq_zero] at he'
  have hj := he'.resolve_left (by omega)
  have hv' := he j
  rw [hj,pow_zero,one_mul] at hv'
  rw [hv']
  exact (v j).2

end SpecialFiber

end SharpPeriods.Arithmetic