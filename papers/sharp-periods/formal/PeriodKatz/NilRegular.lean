module

public import PeriodGeometry.ValuativePeriod
public import PeriodKatz.ResidualPacket

@[expose] public section

/-!
# A scalar relation from a cyclic frame

If the annihilator length equals the number of
successive derivatives, its partial products span
the same lattice. This yields a Fuchs relation
for the original vector with that order.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix

namespace SharpPeriods.Lattice.EulerOp

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (E : EulerOp R M) (q : List ℚ) (x : M)

def prefixes (k : ℕ) := Submodule.span R (range fun j : Fin (k+1) => E.run (q.take j.val) x)

theorem prefix_mem {i k : ℕ} (h : i ≤ k) : E.run (q.take i) x ∈ E.prefixes q x k :=
  Submodule.subset_span ⟨⟨i,by omega⟩,rfl⟩

theorem prefixes_mono : Monotone (E.prefixes q x) := by
  intro i j hij
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨t,rfl⟩
  exact E.prefix_mem q x ((Nat.le_of_lt_succ t.2).trans hij)

theorem prefixes_le {k : ℕ} (h : k < q.length) : E.prefixes q x k ≤ E.cyclic q x := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨t,rfl⟩
  exact Submodule.subset_span ⟨⟨t.val,(Nat.le_of_lt_succ t.2).trans_lt h⟩,rfl⟩

variable {E q x} {D : Operators R M ι} {e : ι} (H : E.Compatible D e)

include H in
theorem Compatible.step_prefixes {k : ℕ} (hk : k < q.length) :
    MapsTo E.op (E.prefixes q x k) (E.prefixes q x (k+1)) := by
  rw [H.axis]
  apply D.deriv_span (E.prefixes_mono q x (Nat.le_succ k))
  rintro _ ⟨j,rfl⟩
  let i := j.val
  have hi : i < q.length := (Nat.le_of_lt_succ j.2).trans_lt hk
  have hv := E.prefix_mem q x (show i+1 ≤ k+1 by omega)
  rw [List.take_succ_eq_append_getElem hi,E.run_append] at hv
  change E.op (E.run (q.take i) x)-E.constants q[i] • E.run (q.take i) x ∈ E.prefixes q x (k+1) at hv
  have he := (E.prefixes q x _).add_mem hv
    ((E.prefixes q x _).smul_mem (E.constants q[i]) (E.prefix_mem q x (show i ≤ k+1 by omega)))
  rwa [sub_add_cancel,H.axis] at he

variable {d : ℕ} {v : Fin (d+1) → M} {A : Matrix (Fin (d+1)) (Fin (d+1)) R}

include H in
theorem Compatible.scalar_relation (hl : q.length = d+1) (h₀ : v (Fin.last d) = x)
    (hs : ∀ j : Fin d, E.op (v j.succ) = v j.castSucc)
    (he : ∀ j, E.op (v j) = mix A v j) (hp : ∀ i j, E.t ∣ packet E.constants A q i j) :
    E.run q x ∈ lower (E.cyclic q x) E.t := by
  have hv (j : Fin (d+1)) : v j ∈ E.prefixes q x (d-j.val) := by
    induction j using Fin.reverseInduction with
    | last =>
      rw [h₀,Fin.val_last,Nat.sub_self]
      exact E.prefix_mem q x (le_refl 0)
    | cast i ih =>
      rw [← hs,show d-i.castSucc.val = d-i.succ.val+1 by simp; omega]
      exact H.step_prefixes (by rw [hl]; omega) ih
  have hw : Submodule.span R (range v) ≤ E.cyclic q x := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact E.prefixes_le q x (by rw [hl]; omega) (hv i)
  have hx : x ∈ Submodule.span R (range v) := Submodule.subset_span ⟨_,h₀⟩
  exact lower_mono hw _ ((H.tame_frame he hp).factors hx)

end SharpPeriods.Lattice.EulerOp

end

/-!
## Fuchs relations from globally nilpotent coordinate equations

The cyclic equation of each original row is regular
at every marked axis. Its indicial polynomial splits
over the rationals and gives a scalar Fuchs relation
of order at most the original rank.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix SharpPeriods.Arithmetic SharpPeriods.Arithmetic.RowEquation
open SharpPeriods.Lattice SharpPeriods.Horizontal SharpPeriods.Boxes SharpPeriods.AlgebraicChart

namespace SharpPeriods.Arithmetic

variable {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}

theorem companion_map (f : R →+* S) (c : Fin (d+1) → R) :
    (companionMatrix c).map f = companionMatrix (f ∘ c) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  exact send_basis f j.castSucc

end SharpPeriods.Arithmetic

namespace SharpPeriods.AlgebraicChart.Affine.Disc

variable {n a r : ℕ} {A : Affine n a} (D : A.Disc) (V : D.Actions r) (i : Fin n)
  (hi : i.val < D.s) (hc : D.calculus.CommutingRows V)
  (hp : ManyPrimes (D.Residue i)) (hr : RationalPrimes (AlgebraicClosure (D.Residue i)))

def axisEquation := ofField D.calculus V (D.order.symm i)

include hc hp hr in
theorem arithmetic_fuchs (hs : (D.axisEquation V i).Spreads (D.regularAt i) (D.parameter i))
    (b : Fin r) :
    ∃ q : List ℚ, q.length ≤ r ∧
      (D.axisEuler i V hi).run q (Pi.single b 1) ∈ lower ((D.axisEuler i V hi).cyclic q (Pi.single b 1)) (D.generator i) := by
  let Y := D.axisEquation V i
  let F := D.special i hi
  let E := D.axisEuler i V hi
  obtain ⟨T⟩ := Y.cyclic b
  have hv : T.Z.Spreads F.R F.t := by
    rw [D.special_t]
    exact T.spreads hs
  have h := F.regular hp T.coeff hv
  let v : Fin (T.d+1) → F.R := fun j => ⟨T.coeff j,h j⟩
  let M := companionMatrix v
  have he : M.map F.R.subtype = T.Z.A := by rw [show M = _ from rfl,companion_map]; rfl
  let f : D.At i ≃+* F.R := D.axisEmbed i
  let u := f.toRingHom.comp (D.axisRat i)
  obtain ⟨q,hq,ha⟩ := SpecialFiber.rational_packet (Y := T.Z) F hr hv u M he
  let J := M.map f.symm
  have hu : J.map (D.incl i) = T.Z.A := by
    rw [← he]
    funext j k
    exact congrArg Subtype.val (f.apply_symm_apply (M j k))
  have hj (k) : E.op (T.u k) = mix J T.u k := by
    have ht := T.action (Pi.single k 1)
    rw [standard,T.embed_basis] at ht
    change Y.op (T.u k) = _
    rw [← ht,← hu]
    change (∑ j, (D.incl i (J k j)) • T.u j) = _
    simp only [incl,IsScalarTower.algebraMap_smul,mix]
  have hq' (j k) : E.t ∣ packet E.constants J q j k := by
    have hh := map_dvd f.symm (ha j k)
    have h₁ : f.symm F.t = E.t := f.symm_apply_apply _
    have h₂ : f.symm.toRingHom.comp u = E.constants := RingHom.ext fun _ => f.symm_apply_apply _
    change f.symm F.t ∣ (packet u M q).map f.symm.toRingHom j k at hh
    rw [h₁,packet_map,h₂] at hh
    exact hh
  refine ⟨q,?_,(D.compatible i V hi hc).scalar_relation hq T.first T.shifts hj hq'⟩
  rw [hq]
  simpa using T.free.fintype_card_le_finrank

end SharpPeriods.AlgebraicChart.Affine.Disc