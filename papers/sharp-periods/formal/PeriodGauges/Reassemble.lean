module

public import PeriodGauges.Projector

@[expose] public section

/-!
# A linear substitution with one monic direction

Invert the substitution on polynomials, keeping track of
the degrees of the coefficients and of the last variable.
-/

noncomputable section

set_option autoImplicit false

open MvPolynomial SharpPeriods.Boxes SharpPeriods.Alteration

namespace SharpPeriods.Hermann.Vertical

variable {n : ℕ} (z : Space (n+1))

def up : CPoly (n+1) →+* Sweep.Poly n := eval₂Hom (Polynomial.C.comp C) (Sweep.lines z)

theorem up_eq (p : CPoly (n+1)) : up z p = Sweep.slice p z := by
  conv_lhs => rw [p.as_sum,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact eval₂_monomial ..

theorem lead (p : CPoly (n+1)) : Sweep.Lead p.totalDegree (pol (Sweep.top p) z) (up z p) := by
  rw [up_eq]
  exact Sweep.slice_lead p z

def last : CPoly (n+1) := C ((z (Fin.last n))⁻¹) * X (Fin.last n)

def base (i : Fin n) : CPoly (n+1) := X i.castSucc - C (z i.castSucc)*last z

def side : CPoly n →+* CPoly (n+1) := eval₂Hom C (base z)

def down : Sweep.Poly n →+* CPoly (n+1) := Polynomial.eval₂RingHom (side z) (last z)

theorem down_C (p : CPoly n) : down z (Polynomial.C p) = side z p := Polynomial.eval₂_C ..

theorem down_X : down z Polynomial.X = last z := Polynomial.eval₂_X ..

theorem down_up (hz : z (Fin.last n) ≠ 0) (p : CPoly (n+1)) : down z (up z p) = p := by
  have hi : (down z).comp (up z) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [up,down_C,side]
    · intro i
      change down z ((X i).eval₂ _ _) = X i
      rw [eval₂_X,Sweep.lines,map_add,map_mul,down_C,down_C,down_X]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Sweep.origin,Fin.snoc_last,map_zero,zero_add]
        rw [show side z (C _) = _ from eval₂_C ..,last,← mul_assoc,← map_mul,mul_inv_cancel₀ hz,map_one,one_mul]
      · simp [Sweep.origin,side,base]
  exact DFunLike.congr_fun hi p

theorem degree_last : (last z).totalDegree ≤ 1 := (totalDegree_mul ..).trans (by simp)

theorem degree_base (i : Fin n) : (base z i).totalDegree ≤ 1 := by
  refine (degree_sub ..).trans (max_le (by simp) ((totalDegree_mul ..).trans ?_))
  simpa only [totalDegree_C,zero_add] using degree_last z

theorem degree_side (p : CPoly n) : (side z p).totalDegree ≤ p.totalDegree := by
  change (p.eval₂ C (base z)).totalDegree ≤ p.totalDegree
  simpa only [mul_one] using degree_compose (base z) (degree_base z) p

theorem select {p : CPoly (n+1)} (hp : p ≠ 0) :
    ∃ z : Space (n+1), z (Fin.last n) ≠ 0 ∧ ∃ c : CPoly n, (Polynomial.C c * up z p).Monic := by
  obtain ⟨z,hz,hl⟩ := Sweep.pick hp
  let c := C ((pol (Sweep.top p) z)⁻¹) (σ := Fin n)
  let q := Polynomial.C c * up z p
  have h := lead z p
  have hd : q.natDegree ≤ p.totalDegree :=
    Polynomial.natDegree_mul_le.trans (by simpa only [Polynomial.natDegree_C,zero_add] using h.deg)
  have he : q.coeff p.totalDegree = 1 := by
    rw [show q = Polynomial.C c * up z p from rfl,Polynomial.coeff_C_mul,h.top]
    exact (map_mul C _ _).symm.trans (by rw [inv_mul_cancel₀ hz,map_one])
  exact ⟨z,hl,c,Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ hd he⟩

end SharpPeriods.Hermann.Vertical

end

/-!
## Bounded residual degree after division

Divide the entries of a solution by the common pivot. Correct
the vector by kernel columns applied to the quotients. The
remaining kernel vector has controlled degree in the last
variable, since multiplication by the pivot agrees with
applying the original projection to the remainders.
-/

noncomputable section

set_option autoImplicit false

open SharpPeriods.Boxes SharpPeriods.Alteration Polynomial

namespace SharpPeriods.Hermann

variable {n d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem divide {δ : Sweep.Poly n} (c : CPoly n) (h : (C c * δ).Monic) (x : Sweep.Poly n) :
    ∃ q s, x = δ*q+s ∧ s.natDegree ≤ δ.natDegree := by
  let p := C c * δ
  refine ⟨C c * (x /ₘ p),x %ₘ p,?_,?_⟩
  · rw [mul_left_comm,← mul_assoc,add_comm,modByMonic_add_div]
  · have hd : p.natDegree ≤ δ.natDegree := natDegree_mul_le.trans (by simp)
    by_cases he : p = 1
    · simp [he]
    · exact (natDegree_modByMonic_lt x h he).le.trans hd

open Vertical

variable {M : ι → κ → CPoly (n+1)} (P : Projector M Finset.univ d)
    (z : Space (n+1))

theorem Projector.trim (c : CPoly n) (hc : (C c * up z P.den).Monic)
    (x : κ → CPoly (n+1)) (hx : Solution M x) :
    ∃ q : κ → Sweep.Poly n, ∃ w : κ → Sweep.Poly n,
      Solution (fun i j => up z (M i j)) w ∧ (∀ i, (w i).natDegree ≤ 2*d) ∧
      ∀ i, up z (x i) = mix (fun a b => up z (P.col a b)) q i + w i := by
  let y := fun i => up z (x i)
  let L := fun a b => up z (P.col a b)
  let t := up z P.den
  have ht : t ≠ 0 := right_ne_zero_of_mul hc.ne_zero
  have hb : t.natDegree ≤ d := (lead z _).deg.trans P.small
  choose q s he hs using fun i => divide c hc (y i)
  let w := y - mix L q
  refine ⟨q,w,(hx.map _).sub (Solution.mix (fun j => (P.solution j).map (up z)) q),?_,?_⟩
  · intro i
    have ha : mix L y i = t * y i := by
      simpa only [mix,y,L,t,map_sum,Pi.smul_apply,smul_eq_mul,map_mul] using
        congrArg (up z) (congrFun (P.acts x hx) i)
    have hr : t * w i = mix L s i := by
      change t * (y i - mix L q i) = _
      rw [mul_sub,← ha]
      simp only [mix,Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [he j]
      ring
    have hd : (mix L s i).natDegree ≤ 2*d := by
      apply natDegree_sum_le_of_forall_le
      intro j _
      have hj := (lead z (P.col j i)).deg.trans (P.degree j i)
      exact (natDegree_mul_le.trans (Nat.add_le_add ((hs j).trans hb) hj)).trans (by omega)
    by_cases hw : w i = 0
    · simp [hw]
    rw [← hr,natDegree_mul ht hw] at hd
    omega
  · intro i
    change y i = mix L q i + (y i - mix L q i)
    abel

end SharpPeriods.Hermann

end

/-!
## Equations for the coefficients in one variable

Bounded univariate degree converts the kernel equations
into a larger system on one fewer variable.
-/

noncomputable section

set_option autoImplicit false

open SharpPeriods.Boxes SharpPeriods.Alteration Polynomial

namespace SharpPeriods.Hermann

variable {n d k : ℕ} {ι κ τ : Type}

def expand (v : κ × Fin (k+1) → CPoly n) (j : κ) : Sweep.Poly n :=
  ∑ t : Fin (k+1), C (v (j,t)) * X ^ (t:ℕ)

def coeffs (k : ℕ) (w : κ → Sweep.Poly n) (s : κ × Fin (k+1)) := (w s.1).coeff s.2

theorem expand_coeffs (w : κ → Sweep.Poly n) (hw : ∀ j, (w j).natDegree ≤ k) :
    expand (coeffs k w) = w := by
  funext j
  unfold expand coeffs
  rw [Fin.sum_univ_eq_sum_range (fun t => C ((w j).coeff t) * X^t)]
  exact ((w j).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (hw j))).symm

theorem expand_mix [Fintype τ] (F : τ → κ × Fin (k+1) → CPoly n) (c : τ → CPoly n) :
    expand (mix F c) = mix (fun j => expand (F j)) (fun i => C (c i)) := by
  funext j
  simp only [expand,mix,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem degree_expand (v : κ × Fin (k+1) → CPoly n) (j : κ) : (expand v j).natDegree ≤ k := by
  apply natDegree_sum_le_of_forall_le
  intro t _
  refine natDegree_mul_le.trans ?_
  simpa using Nat.le_of_lt_succ t.isLt

theorem Vertical.degree_expand (z : Space (n+1)) (v : κ × Fin (k+1) → CPoly n)
    (hv : ∀ j, (v j).totalDegree ≤ d) (j : κ) :
    (down z (expand v j)).totalDegree ≤ d+k := by
  simp only [expand,map_sum,map_mul,map_pow,down_C,down_X]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro t _
  refine (MvPolynomial.totalDegree_mul ..).trans (Nat.add_le_add ((degree_side ..).trans (hv _)) ?_)
  refine (MvPolynomial.totalDegree_pow ..).trans ((Nat.mul_le_mul_left _ (degree_last z)).trans ?_)
  simpa using Nat.le_of_lt_succ t.isLt

variable (M : ι → κ → Sweep.Poly n)

def unroll (k d : ℕ) (i : ι × Fin (d+k+1)) (j : κ × Fin (k+1)) : CPoly n :=
  (M i.1 j.1 * X^(j.2:ℕ)).coeff i.2

theorem degree_unroll (h : ∀ i j, Probe.Low d (M i j)) (i j) :
    (unroll M k d i j).totalDegree ≤ d := by
  have ht : Probe.Low 0 (X ^ (j.2 : ℕ) : Sweep.Poly n) := by
    intro t
    rw [coeff_X_pow]
    split <;> simp
  exact ((h i.1 j.1).mul ht) i.2

variable [Fintype κ]

theorem pair_unroll (v : κ × Fin (k+1) → CPoly n) (i : ι × Fin (d+k+1)) :
    pair (unroll M k d i) v = (pair (M i.1) (expand v)).coeff i.2 := by
  simp only [pair,expand,Finset.mul_sum,finsetSum_coeff,Fintype.sum_prod_type,unroll]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
  rw [mul_left_comm,coeff_C_mul,mul_comm]

theorem solution_unroll (h : ∀ i j, (M i j).natDegree ≤ d) (v : κ × Fin (k+1) → CPoly n) :
    Solution (unroll M k d) v ↔ Solution M (expand v) := by
  constructor
  · intro hs i
    have hd : (pair (M i) (expand v)).natDegree ≤ d+k :=
      natDegree_sum_le_of_forall_le _ _ fun j _ => natDegree_mul_le.trans
        (Nat.add_le_add (h i j) (degree_expand v j))
    apply Polynomial.ext
    intro t
    rw [coeff_zero]
    by_cases ht : t < d+k+1
    · exact (pair_unroll M v (i,⟨t,ht⟩)).symm.trans (hs _)
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · intro hs i
    rw [pair_unroll,hs i.1,coeff_zero]

end SharpPeriods.Hermann

end

/-!
## Lifting a generating family

Adjoin the original projection columns to the residual
generators and invert the linear substitution.
-/

noncomputable section

set_option autoImplicit false

open SharpPeriods.Boxes SharpPeriods.Alteration Polynomial

namespace SharpPeriods.Hermann

open Vertical

variable {n d k b : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {M : ι → κ → CPoly (n+1)}
    (P : Projector M Finset.univ d) (hm : ∀ i j, (M i j).totalDegree ≤ k)
    (z : Space (n+1)) (hz : z (Fin.last n) ≠ 0) (c : CPoly n) (hc : (C c * up z P.den).Monic)

include hm hz hc in
theorem Projector.reassemble (G : KernelGen (unroll (fun i j => up z (M i j)) (2*d) k) b)
    (hκ : Fintype.card κ ≤ b) (hd : 2*d ≤ b) : Nonempty (KernelGen M (2*b)) := by
  let V := fun i j => up z (M i j)
  let L := fun t i => down z (expand (G.rows t) i)
  let F : κ ⊕ Fin G.count → κ → CPoly (n+1) := Sum.elim P.col L
  have hv i j : (V i j).natDegree ≤ k := (lead z _).deg.trans (hm i j)
  have hs t : Solution M (L t) := by
    have h := ((solution_unroll V hv (G.rows t)).mp (G.solves t)).map (down z)
    simpa only [V,down_up z hz] using h
  apply KernelGen.of_family F
  · simp only [Fintype.card_sum,Fintype.card_fin]
    have hG := G.small
    omega
  · rintro (i | i) j
    · exact (P.degree i j).trans (by omega)
    · exact (Vertical.degree_expand z _ (G.degree i) j).trans (by omega)
  · rintro (i | i)
    · exact P.solution i
    · exact hs i
  · intro x hx
    obtain ⟨q,w,hw,he,ha⟩ := P.trim z c hc x hx
    let v := coeffs (2*d) w
    have hp : expand v = w := expand_coeffs w he
    obtain ⟨s,hs⟩ := G.generate v ((solution_unroll V hv v).mpr (hp.symm ▸ hw))
    have hw' : w = mix (fun t => expand (G.rows t)) (fun i => C (s i)) := by
      rw [← hp,← hs,expand_mix]
    refine ⟨Sum.elim (fun i => down z (q i)) (fun i => down z (C (s i))),?_⟩
    funext j
    have h := congrArg (down z) (ha j)
    rw [hw'] at h
    simpa only [mix,F,L,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,map_add,map_sum,map_mul,
      down_up z hz] using h.symm

end SharpPeriods.Hermann