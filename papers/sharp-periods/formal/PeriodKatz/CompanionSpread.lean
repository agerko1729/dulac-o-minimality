module

public import PeriodGeometry.PullPrime
public import PeriodKatz.NilChart

@[expose] public section

/-!
# Scalar cyclic equations

Successive covariant derivatives of a standard row
produce an independent family until their first
relation. Reverse the order to put the coefficients
of this relation in the first row of the companion
matrix.
-/

noncomputable section

set_option autoImplicit false

open Set Function Matrix SharpPeriods.Lattice

namespace SharpPeriods.Arithmetic.RowEquation

variable {K : Type*} [Field K] {r d : ℕ} (Y : RowEquation K r) (b : Fin r)

structure Cyclic where
  d : ℕ
  u : Fin (d+1) → Row K r
  first : u (Fin.last d) = Pi.single b 1
  shifts : ∀ i : Fin d, Y.op (u i.succ) = u i.castSucc
  free : LinearIndependent K u
  coeff : Fin (d+1) → K
  equation : Y.op (u 0) = ∑ j, coeff j • u j

def derivatives (d : ℕ) (i : Fin (d+1)) := (Y.op^(d-i.val)) (Pi.single b 1)

theorem next_derivatives (d : ℕ) :
    Y.derivatives b (d+1) = Fin.cons (Y.op (Y.derivatives b d 0)) (Y.derivatives b d) := by
  funext k
  refine Fin.cases ?_ (fun i => ?_) k
  · simp only [Fin.cons_zero,derivatives,Fin.val_zero,Nat.sub_zero,pow_succ',Module.End.mul_apply]
  · simp only [Fin.cons_succ,derivatives,Fin.val_succ,Nat.add_sub_add_right]

theorem cyclic : Nonempty (Y.Cyclic b) := by
  classical
  by_contra hn
  have h (d) : LinearIndependent K (Y.derivatives b d) := by
    induction d with
    | zero =>
      apply Fintype.linearIndependent_iff.mpr
      intro c hc i
      have he := congrFun hc b
      simpa [derivatives,Fin.eq_zero i] using he
    | succ d ih =>
      let u := Y.derivatives b d
      have he : Y.op (u 0) ∉ Submodule.span K (range u) := by
        intro he
        obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp he
        refine hn ⟨⟨d,u,?_,?_,ih,c,hc.symm⟩⟩
        · simp [u,derivatives]
        · intro i
          simp only [u,derivatives,Fin.val_succ,Fin.val_castSucc]
          rw [show d-i.val = (d-(i.val+1))+1 by omega,pow_succ',Module.End.mul_apply]
      rw [next_derivatives]
      exact ih.finCons he
  have ht := (h r).fintype_card_le_finrank
  simp at ht

def companionMatrix {R : Type*} [CommRing R] (c : Fin (d+1) → R) : Matrix (Fin (d+1)) (Fin (d+1)) R :=
  Fin.cons c (fun i => Pi.single i.castSucc 1)

def companion {R : Type*} [CommRing R] (E : RingDerivative R) (c : Fin (d+1) → R) : RowEquation R (d+1) where
  E := E
  A := companionMatrix c

theorem standard {R : Type*} [CommRing R] (X : RowEquation R r) (i : Fin r) : X.op (Pi.single i 1) = X.A i := by
  funext b
  change X.E.op ((Pi.single i 1 : Fin r → R) b) + ((Pi.single i 1 : Fin r → R) ᵥ* X.A) b = _
  by_cases h : b = i <;> simp [h,X.E.one]

namespace Cyclic

variable {Y b} (T : Y.Cyclic b)

def Z := companion Y.E T.coeff

def embed : Row K (T.d+1) →ₗ[K] Row K r where
  toFun x := ∑ j, x j • T.u j
  map_add' _ _ := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

theorem embed_basis (i : Fin (T.d+1)) : T.embed (Pi.single i 1) = T.u i := by
  change (∑ j, (Pi.single i 1 : Fin (T.d+1) → K) j • T.u j) = _
  simp [Pi.single_apply]

theorem injective : Injective T.embed := by
  apply LinearMap.ker_eq_bot.mp
  refine bot_unique fun x hx => ?_
  have he := Fintype.linearIndependent_iff.mp T.free x hx
  exact funext he

theorem action (x : Row K (T.d+1)) : T.embed (T.Z.op x) = Y.op (T.embed x) := by
  have hx : x ∈ Submodule.span K (standards K (T.d+1)) := by
    rw [span_standards]
    exact fun i => ⟨_,rfl⟩
  induction hx using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [standard,embed_basis]
    refine Fin.cases ?_ (fun j => ?_) i
    · exact T.equation.symm
    · change T.embed (Pi.single j.castSucc 1) = Y.op (T.u j.succ)
      rw [embed_basis,T.shifts]
  | zero => simp
  | add x y _ _ ih ih' => rw [map_add,map_add,map_add,map_add,ih,ih']
  | smul a x _ ih => rw [leibniz,map_add,map_smul,map_smul,map_smul,leibniz,ih]; rfl

theorem powers (m : ℕ) (x : Row K (T.d+1)) : T.embed ((T.Z.op^m) x) = (Y.op^m) (T.embed x) := by
  induction m with
  | zero => rfl
  | succ k ih => rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,T.action,ih]

theorem curvature (p m : ℕ) (x : Row K (T.d+1)) : T.embed ((T.Z.V p^m) x) = (Y.V p^m) (T.embed x) := by
  have he (z : Row K (T.d+1)) : T.embed (T.Z.V p z) = Y.V p (T.embed z) := by
    simp only [V,Chain.curve,LinearMap.sub_apply,map_sub,T.action,T.powers]
  induction m with
  | zero => rfl
  | succ k ih => rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,he,ih]

end Cyclic

end SharpPeriods.Arithmetic.RowEquation

end

/-!
## Passing arithmetic models to a cyclic equation

The cyclic injection admits a left inverse over
the field. Its finitely many entries may be included
in the punctured arithmetic model. There the prime
curvature kills the cyclic generator. It commutes
with differentiation, so it kills the other basis
vectors as well.
-/

noncomputable section

set_option autoImplicit false

open Set Function Matrix Filter SharpPeriods.Lattice

namespace SharpPeriods.Arithmetic.RowEquation

variable {K : Type*} [Field K] {r d : ℕ} {Y : RowEquation K r} {b : Fin r} {A : Subring K}

theorem Closed.row (h : Y.Closed A) (x : Row K r) (hx : ∀ i, x i ∈ A) (a : Fin r) : Y.op x a ∈ A := by
  change Y.E.op (x a) + ∑ b, x b * Y.A b a ∈ A
  exact A.add_mem (h.derivative (hx _)) (A.sum_mem fun j _ => A.mul_mem (hx j) (h.matrix j a))

def Divisible (A : Subring K) (p : ℕ) (x : Row K r) := ∀ a, ∃ u ∈ A, x a = (p:K)*u

theorem Closed.divisible (h : Y.Closed A) {p : ℕ} {x : Row K r} (hx : Divisible A p x) :
    Divisible A p (Y.op x) := by
  choose u hu he using hx
  rw [show x = (p:K) • u from funext he,Y.leibniz,Y.E.natCast,zero_smul,zero_add]
  exact fun j => ⟨Y.op u j,h.row u hu j,rfl⟩

theorem commute_V (Y : RowEquation K r) (p m : ℕ) : Commute (Y.V p^m) Y.op := by
  apply Commute.pow_left
  exact ((Commute.refl _).pow_left p).sub_left (Commute.refl _)

theorem span_single (x : Row K r) : ∑ j, x j • (Pi.single j 1 : Row K r) = x := by
  funext a
  simp [Pi.single_apply]

theorem Divisible.map {F : Row K r →ₗ[K] Row K d} (hf : ∀ i j, F (Pi.single i 1) j ∈ A)
    {p : ℕ} {x : Row K r} (hx : Divisible A p x) : Divisible A p (F x) := by
  choose u hu he using hx
  have h (i) : F u i ∈ A := by
    rw [← span_single u,map_sum,Finset.sum_apply]
    exact A.sum_mem fun j _ => by rw [map_smul]; exact A.mul_mem (hu j) (hf j i)
  rw [show x = (p:K) • u from funext he,map_smul]
  exact fun i => ⟨F u i,h i,rfl⟩

namespace Cyclic

variable (T : Y.Cyclic b)

theorem nil (h : Y.Nil A) (hz : T.Z.Closed A)
    (F : Row K r →ₗ[K] Row K (T.d+1)) (he : LeftInverse F T.embed)
    (hf : ∀ i j, F (Pi.single i 1) j ∈ A) : T.Z.Nil A := by
  filter_upwards [h] with p hp hpr
  obtain ⟨m,hm⟩ := hp hpr
  refine ⟨m,fun a => ?_⟩
  change Divisible A p ((T.Z.V p^m) (Pi.single a 1))
  induction a using Fin.reverseInduction with
  | last =>
    rw [← he ((T.Z.V p^m) _),T.curvature,T.embed_basis,T.first]
    exact Divisible.map hf (hm b)
  | cast i ih =>
    have ht : T.Z.op (Pi.single i.succ 1) = Pi.single i.castSucc 1 := by rw [standard]; rfl
    rw [← ht,← Module.End.mul_apply,(commute_V ..).eq,Module.End.mul_apply]
    exact hz.divisible ih

theorem spreads {R : Subring K} {t : K} (h : Y.Spreads R t) : T.Z.Spreads R t := by
  obtain ⟨F,hF⟩ := T.embed.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr T.injective)
  have he : LeftInverse F T.embed := DFunLike.congr_fun hF
  let f := fun ij : Fin r × Fin (T.d+1) => F (Pi.single ij.1 1) ij.2
  let g := fun ij : Fin (T.d+1) × Fin (T.d+1) => T.Z.A ij.1 ij.2
  intro s u hs hr hu
  obtain ⟨L,h₁,h₂⟩ := h s _ hs hr ((hu.union (finite_range f)).union (finite_range g))
  have hc : T.Z.Closed L.openRing := ⟨L.off.derivative,fun a b => h₂ (.inr ⟨(a,b),rfl⟩)⟩
  have hn := T.nil L.nil hc F he (fun i j => h₂ (.inl (.inr ⟨(i,j),rfl⟩)))
  exact ⟨⟨L.A,L.into,L.fg,L.param,L.stable,hc,hn⟩,h₁,fun _ hv => h₂ (.inl (.inl hv))⟩

end Cyclic

end SharpPeriods.Arithmetic.RowEquation