module

public import PeriodGauges.Words

@[expose] public section

/-!
# Bounded coefficients in the span of rational rows

Clear a common denominator. Solve the resulting
inhomogeneous equations with coefficients regular
at the center.
-/

noncomputable section

set_option autoImplicit false

open Set MvPolynomial SharpPeriods.Boxes SharpPeriods.Hermann SharpPeriods.Lattice

namespace SharpPeriods.AlgebraicChart

variable {n : ℕ}

def Fraction.Degrees (p : Fraction n) (k : ℕ) : Prop := p.num.totalDegree ≤ k ∧ p.den.totalDegree ≤ k

namespace Affine.Disc

variable {a r k l : ℕ} {A : Affine n a} (D : A.Disc) {c : CPoly (n+a)}

theorem liftRow_injective (hc : D.fieldPoly c ≠ 0) : Function.Injective (D.liftRow (r := r) c) := by
  intro x y he
  funext i
  apply IsFractionRing.injective D.Ring D.Field
  exact (div_left_inj' hc).mp (congrFun he i)

theorem span_solve (hc : D.fieldPoly c ≠ 0) (F : Fin l → Fin r → CPoly (n+a)) (p : Fin r → CPoly (n+a))
    (hs : D.packed c p ∈ Submodule.span D.Ring (range (D.packed c ∘ F)))
    (hn : n+a ≤ k) (ha : ∀ i, (A.eqs i).totalDegree ≤ k)
    (hr : r ≤ k) (hl : l+1 ≤ k) (hF : ∀ t i, (F t i).totalDegree ≤ k)
    (hp : ∀ i, (p i).totalDegree ≤ k) :
    ∃ L : Fin l → Fraction (n+a), (∀ t, (L t).Degrees (localRate k) ∧ (L t).regular D.center) ∧
      ∀ i, D.packed c p i = ∑ t, D.rat (L t) * D.packed c (F t) i := by
  obtain ⟨x,hx⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hs
  let M := fun i t => F t i
  have ht : (∑ t, x t • (D.pol ∘ F t)) = D.pol ∘ p := by
    apply D.liftRow_injective hc
    rw [map_sum]
    simp only [map_smul]
    exact hx
  have he (i) : pair (D.eqMap M i) x = D.pol (p i) := by
    have hu := congrFun ht i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply] at hu
    rw [← hu]
    exact Finset.sum_congr rfl fun t _ => mul_comm ..
  obtain ⟨q,z,hq,hz,hv,he⟩ := D.bounded_solution M p hn ha (by simpa using hr) (by simpa using hl)
    (fun i t => hF t i) hp x he
  have hq' : D.fieldPoly q ≠ 0 := ((D.unit_pol.mpr hv).map D.mapRing).ne_zero
  refine ⟨fun t => ⟨z t,q⟩,fun t => ⟨⟨hz t,hq⟩,hv⟩,?_⟩
  intro i
  let f := D.fieldPoly
  have he' : (∑ t, f (F t i) * f (z t)) = f (p i) * f q := by
    have h := congrArg D.mapRing (he i)
    simp only [pair,eqMap,M,Function.comp_apply,map_sum,map_mul] at h
    exact h
  change f (p i) / f c = ∑ t, (f (z t) / f q) * (f (F t i) / f c)
  simp only [div_mul_div_comm,← Finset.sum_div]
  rw [show (∑ t, f (z t) * f (F t i)) = _ from
    Finset.sum_congr rfl (fun t _ => mul_comm (f (z t)) (f (F t i))),he',mul_comm (f (p i))]
  exact (mul_div_mul_left _ _ hq').symm

end Affine.Disc

end SharpPeriods.AlgebraicChart

end

/-!
## Prefixing the identity matrix

A bounded generating family of the differential lattice
may be prefixed by the original rows. The recovery map
is then constant projection onto those coordinates.
-/

noncomputable section

set_option autoImplicit false

open Set MvPolynomial SharpPeriods.Boxes SharpPeriods.Hermann SharpPeriods.Lattice

namespace SharpPeriods.Lattice.Gauge

variable {R K ι : Type} [CommRing R] [Field K] [Algebra R K] {r : ℕ}
    {E : Operators R (Row K r) ι} {M : Submodule R (Row K r)}

theorem stable (G : Gauge E M) : E.Stable M := by
  intro i x hx
  apply E.deriv_span G.generates.le _ (G.generates.symm ▸ hx)
  rintro _ ⟨t,rfl⟩
  rw [G.equation]
  exact M.sum_mem fun j _ => M.smul_mem _ (G.mem j)

end SharpPeriods.Lattice.Gauge

namespace SharpPeriods.AlgebraicChart.Affine.Disc.FrameGen

variable {n a r k : ℕ} {A : Affine n a} {D : A.Disc} {M : Submodule D.Ring (Row D.Field r)}
    {c : CPoly (n+a)} (F : D.FrameGen M c k)

def allRows : Fin (r+F.count) → Fin r → CPoly (n+a) := Fin.append (stdNum c) F.row

theorem degree_all (hc : c.totalDegree ≤ k) (i j) : (F.allRows i j).totalDegree ≤ k := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [allRows,Fin.append_left]; exact degree_std hc i j
  · rw [allRows,Fin.append_right]; exact F.degree i j

theorem prefix_std (hc : D.fieldPoly c ≠ 0) (i : Fin r) :
    D.packed c (F.allRows (i.castAdd F.count)) = Pi.single i 1 := by
  rw [allRows,Fin.append_left,packed_std D hc]

theorem prefix_mem (hc : D.fieldPoly c ≠ 0) (hs : standards D.Field r ⊆ M) (i) :
    D.packed c (F.allRows i) ∈ M := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [F.prefix_std hc]; exact hs ⟨i,rfl⟩
  · rw [allRows,Fin.append_right]; exact F.mem i

theorem prefix_span : M ≤ Submodule.span D.Ring (range (D.packed c ∘ F.allRows)) := by
  apply le_trans F.generates.ge
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨i.natAdd r,congrArg (D.packed c) (Fin.append_right ..)⟩

end SharpPeriods.AlgebraicChart.Affine.Disc.FrameGen

end

/-!
## Bounded logarithmic gauge equations

The stability of the hull gives existence of coefficients.
Solve for them in the smooth local ring after clearing a
single denominator for all derivatives of the frame.
-/

noncomputable section

set_option autoImplicit false

open Set MvPolynomial SharpPeriods.Boxes SharpPeriods.Hermann SharpPeriods.Lattice

namespace SharpPeriods.Hermann

def gaugeRate (k : ℕ) := localRate (opRate (frameRate k))

theorem gauge_pr : Primrec gaugeRate := localRate_pr.comp (op_pr.comp frame_pr)

theorem gauge_large (k : ℕ) : 2*frameRate k + 1 ≤ gaugeRate k :=
  (show 2*frameRate k+1 ≤ opRate (frameRate k) by unfold opRate; omega).trans (local_large _)

end SharpPeriods.Hermann

namespace SharpPeriods.AlgebraicChart.Affine.Disc

variable {n a r k : ℕ} {A : Affine n a} (D : A.Disc)

structure RegularGauge (V : D.Actions r) (k : ℕ) where
  extra : ℕ
  small : r + extra ≤ k
  den : CPoly (n+a)
  support : D.Support (D.pol den)
  bound : den.totalDegree ≤ k
  rows : Fin (r+extra) → Fin r → CPoly (n+a)
  degree : ∀ t b, (rows t b).totalDegree ≤ k
  left : Fin n → Fin (r+extra) → Fin (r+extra) → Fraction (n+a)
  low : ∀ i t q, (left i t q).Degrees k
  regular : ∀ i t q, (left i t q).regular D.center
  identity : ∀ t : Fin r, D.packed den (rows (t.castAdd extra)) = Pi.single t 1
  equation : ∀ i t j, (D.operators V).op i (D.packed den (rows t)) j =
    ∑ q, D.rat (left i t q) * D.packed den (rows q) j

namespace ActionGen

variable {D} {V : D.Actions r} (G : D.ActionGen V k)
  (hs : (D.operators V).Stable (D.operators V).extended)

include G hs in
theorem regularGauge : Nonempty (D.RegularGauge V (gaugeRate k)) := by
  obtain ⟨d,hd,hd',⟨F⟩⟩ := G.frame
  let b := frameRate k
  let c := opRate b
  let S := fun t j => G.more d * F.allRows t j
  have he (t) : D.packed (G.next d) (S t) = D.packed d (F.allRows t) := G.keep hd _
  have hk := frame_large k
  have hh := gauge_large k
  have hr := G.rank
  have hF := F.small
  have h₁ : k ≤ c := hk.trans (op_large _)
  have h₂ : r+F.count+1 ≤ c := by unfold c opRate b; omega
  have h₃ : frameRate k ≤ gaugeRate k := by omega
  have hf (i t) : ∃ L : Fin (r+F.count) → Fraction (n+a),
      (∀ q, (L q).Degrees (gaugeRate k) ∧ (L q).regular D.center) ∧
      ∀ j, (D.operators V).op i (D.packed d (F.allRows t)) j =
        ∑ q, D.rat (L q) * D.packed d (F.allRows q) j := by
    have hu : D.packed (G.next d) (G.applyRow d i (F.allRows t)) ∈
        Submodule.span D.Ring (range (D.packed (G.next d) ∘ S)) := by
      rw [show D.packed (G.next d) ∘ S = D.packed d ∘ F.allRows from funext he,← G.act hd]
      exact F.prefix_span (hs i (F.prefix_mem hd.map_ne (fun _ hx =>
        (D.operators V).words_le ((D.operators V).has_initial hx)) t))
    obtain ⟨L,hL,hL'⟩ := D.span_solve (G.support_next hd).map_ne S _ hu
      (G.ambient.trans h₁) (fun j => (G.eqs j).trans h₁) (hr.trans h₁) h₂
      (fun t j => G.degree_keep hk hd' _ (F.degree_all hd' t j))
      (G.degree_act hk hd' _ (F.degree_all hd' t) i)
    refine ⟨L,hL,?_⟩
    intro j
    rw [G.act hd,hL' j]
    simp only [he]
  choose L hL hL' using hf
  exact ⟨⟨F.count,by omega,d,hd,hd'.trans h₃,F.allRows,fun t j => (F.degree_all hd' t j).trans h₃,
    L,fun i t q => (hL i t q).1,fun i t q => (hL i t q).2,F.prefix_std hd.map_ne,hL'⟩⟩

end ActionGen

end SharpPeriods.AlgebraicChart.Affine.Disc