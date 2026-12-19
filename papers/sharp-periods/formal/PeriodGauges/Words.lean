module

public import PeriodGauges.LogNumerator

@[expose] public section

/-!
# A polynomial presentation of the transported equation

All entries of the logarithmic action have a common
supported denominator. Clearing a covariant derivative
preserves this description.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix MvPolynomial SharpPeriods.Boxes SharpPeriods.Hermann SharpPeriods.Lattice

namespace SharpPeriods.AlgebraicChart.Affine.Disc

variable {n a r k : ℕ} {A : Affine n a} (D : A.Disc)

structure ActionGen (V : D.Actions r) (k : ℕ) where
  den : CPoly (n+a)
  num : Fin n → Fin r → Fin r → CPoly (n+a)
  ambient : n+a ≤ k
  rank : r ≤ k
  eqs : ∀ i, (A.eqs i).totalDegree ≤ k
  small : den.totalDegree ≤ k
  degree : ∀ i t q, (num i t q).totalDegree ≤ k
  support : D.Support (D.pol den)
  eqn : ∀ i t q, V i t q = D.fieldPoly (num i t q) / D.fieldPoly den

namespace ActionGen

variable {D} {V : D.Actions r} (G : D.ActionGen V k)

def more (c : CPoly (n+a)) := A.jacDen * G.den * c

def next (c : CPoly (n+a)) := G.more c * c

def applyRow (c : CPoly (n+a)) (i : Fin n) (p : Fin r → CPoly (n+a)) (t : Fin r) :=
  A.ratNum i (p t) c * G.den + A.jacDen * c * ∑ q, p q * G.num i q t

theorem support_more {c : CPoly (n+a)} (hc : D.Support (D.pol c)) : D.Support (D.pol (G.more c)) := by
  rw [more,map_mul,map_mul]
  exact ((Support.of_unit D.jacDen_unit).mul G.support).mul hc

theorem support_next {c : CPoly (n+a)} (hc : D.Support (D.pol c)) : D.Support (D.pol (G.next c)) := by
  rw [next,map_mul]
  exact (G.support_more hc).mul hc

theorem keep {c : CPoly (n+a)} (hc : D.Support (D.pol c)) (p : Fin r → CPoly (n+a)) :
    D.packed (G.next c) (fun j => G.more c * p j) = D.packed c p := by
  funext j
  have ht : D.fieldPoly (G.more c) ≠ 0 := (G.support_more hc).map_ne
  rw [packed_apply,packed_apply,next,map_mul,map_mul,mul_div_mul_left _ _ ht]

theorem act {c : CPoly (n+a)} (hc : D.Support (D.pol c))
    (p : Fin r → CPoly (n+a)) (i : Fin n) :
    (D.operators V).op i (D.packed c p) = D.packed (G.next c) (G.applyRow c i p) := by
  funext t
  let f := D.fieldPoly
  have hc' : f c ≠ 0 := hc.map_ne
  have hd : f G.den ≠ 0 := G.support.map_ne
  have hj : f A.jacDen ≠ 0 := D.jacDen_ne
  change D.calculus.diff i (f (p t) / f c) + ∑ q, (f (p q) / f c) * V i q t =
    f (G.applyRow c i p t) / f (G.next c)
  have hs : (∑ q, (f (p q) / f c) * V i q t) = f (∑ q, p q * G.num i q t) / (f c * f G.den) := by
    rw [map_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [G.eqn,map_mul,div_mul_div_comm]
  rw [hs,D.rat_rule i _ _ hc',applyRow,next,more,map_add]
  simp only [map_mul]
  change f _ / (f A.jacDen * f c ^ 2) + _ = _
  field_simp

end ActionGen

end SharpPeriods.AlgebraicChart.Affine.Disc

end

/-!
## Cost of one differentiation step
-/

noncomputable section

set_option autoImplicit false

open Set MvPolynomial SharpPeriods.Boxes SharpPeriods.Hermann SharpPeriods.Lattice

namespace SharpPeriods.Hermann

def opRate (k : ℕ) := k*k+5*k+1

theorem op_pr : Primrec opRate := prAdd (prAdd (prMul .id .id) (prMul (.const 5) .id)) (.const 1)

theorem op_large (k : ℕ) : k ≤ opRate k := by unfold opRate; omega

def wordRate (k : ℕ) := (opRate^[k]) k

theorem word_pr : Primrec wordRate := Primrec.nat_iterate .id .id (op_pr.comp₂ .right)

theorem iter_mono (k : ℕ) : Monotone fun t => (opRate^[t]) k := by
  apply monotone_nat_of_le_succ
  intro t
  rw [Function.iterate_succ_apply']
  exact op_large _

theorem word_large (k : ℕ) : k ≤ wordRate k := iter_mono k (Nat.zero_le _)

end SharpPeriods.Hermann

namespace SharpPeriods.AlgebraicChart.Affine.Disc.ActionGen

variable {n a r b k : ℕ} {A : Affine n a} {D : A.Disc} {V : D.Actions r}
    (G : D.ActionGen V b) (hk : b ≤ k) {c : CPoly (n+a)} (hc : c.totalDegree ≤ k)

include hk hc

theorem degree_more : (G.more c).totalDegree ≤ k*k+2*k := by
  have ha := A.degree_jacDen (G.ambient.trans hk) (fun i => (G.eqs i).trans hk)
  have he := G.small.trans hk
  have ht := totalDegree_mul A.jacDen G.den
  apply (totalDegree_mul ..).trans
  omega

theorem degree_keep (p : CPoly (n+a)) (hp : p.totalDegree ≤ k) :
    (G.more c * p).totalDegree ≤ opRate k := by
  have h := G.degree_more hk hc
  apply (totalDegree_mul ..).trans
  unfold opRate
  omega

theorem degree_next : (G.next c).totalDegree ≤ opRate k := G.degree_keep hk hc _ hc

theorem degree_act (p : Fin r → CPoly (n+a)) (hp : ∀ j, (p j).totalDegree ≤ k) (i : Fin n) (t : Fin r) :
    (G.applyRow c i p t).totalDegree ≤ opRate k := by
  have hn := G.ambient.trans hk
  have ha (j) := (G.eqs j).trans hk
  have he := G.small.trans hk
  have hJ := A.degree_jacDen hn ha
  have hD := A.degree_ratNum hn ha i (p t) c
  have hs : (∑ q, p q * G.num i q t).totalDegree ≤ k+k :=
    totalDegree_finsetSum_le fun q _ => (totalDegree_mul ..).trans
      (Nat.add_le_add (hp q) ((G.degree ..).trans hk))
  have ht := totalDegree_mul A.jacDen c
  have hh := hp t
  unfold opRate applyRow
  exact (totalDegree_add ..).trans (max_le ((totalDegree_mul ..).trans (by omega))
    ((totalDegree_mul ..).trans (by omega)))

end SharpPeriods.AlgebraicChart.Affine.Disc.ActionGen

end

/-!
## A common denominator for words of bounded length

Retain every previous row and take each of its
covariant derivatives. The resulting family has
exactly the required range even when rows coincide.
-/

noncomputable section

set_option autoImplicit false

open Set MvPolynomial SharpPeriods.Boxes SharpPeriods.Hermann SharpPeriods.Lattice

namespace SharpPeriods.AlgebraicChart.Affine.Disc

variable {n a r b k t : ℕ} {A : Affine n a} (D : A.Disc)

def stdNum (c : CPoly (n+a)) (i j : Fin r) := if j = i then c else 0

theorem degree_std {c : CPoly (n+a)} (hc : c.totalDegree ≤ k) (i j : Fin r) :
    (stdNum c i j).totalDegree ≤ k := by
  unfold stdNum
  split <;> simp [hc]

theorem packed_std {c : CPoly (n+a)} (hc : D.fieldPoly c ≠ 0) (i : Fin r) :
    D.packed c (stdNum c i) = Pi.single i 1 := by
  funext j
  rw [packed_apply,stdNum,Pi.single_apply]
  split <;> simp [hc]

structure TermGen (V : D.Actions r) (t k : ℕ) where
  count : ℕ
  small : count ≤ k
  den : CPoly (n+a)
  bound : den.totalDegree ≤ k
  support : D.Support (D.pol den)
  row : Fin count → Fin r → CPoly (n+a)
  degree : ∀ i j, (row i j).totalDegree ≤ k
  exacts : range (D.packed den ∘ row) = (D.operators V).terms (standards _ _) t

namespace ActionGen

variable {D} {V : D.Actions r} (G : D.ActionGen V b)

include G in
theorem seed : Nonempty (D.TermGen V 0 b) := by
  have h : D.Support (D.pol 1) := by rw [map_one]; exact Support.of_unit isUnit_one
  refine ⟨⟨r,G.rank,1,by simp,h,stdNum 1,degree_std (by simp),?_⟩⟩
  ext v
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨_,⟨j,rfl⟩,[],Nat.le_refl _,(D.packed_std h.map_ne j).symm⟩
  · rintro ⟨_,⟨j,rfl⟩,w,hw,rfl⟩
    have he : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    rw [he]
    exact ⟨j,D.packed_std h.map_ne j⟩

include G in
theorem extend (hk : b ≤ k) (T : D.TermGen V t k) : Nonempty (D.TermGen V (t+1) (opRate k)) := by
  let c := T.den
  let J := Fin T.count ⊕ (Fin n × Fin T.count)
  let e := Fintype.equivFin J
  let F : J → Fin r → CPoly (n+a) := Sum.elim (fun p j => G.more c * T.row p j)
    (fun u => G.applyRow c u.1 (T.row u.2))
  have hJ : Fintype.card J ≤ opRate k := by
    simp only [J,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,opRate]
    have h := T.small
    have hn := G.ambient.trans hk
    have hd := Nat.mul_le_mul (show n ≤ k by omega) h
    omega
  have hd : ∀ p j, (F p j).totalDegree ≤ opRate k := by
    rintro (p | ⟨i,p⟩) j
    · exact G.degree_keep hk T.bound _ (T.degree p j)
    · exact G.degree_act hk T.bound _ (T.degree p) i j
  let L := D.operators V
  let Y := fun p => D.packed (G.next c) (F p)
  let X := fun p => D.packed c (T.row p)
  have hl p : Y (.inl p) = X p := G.keep T.support _
  have hr i p : Y (.inr (i,p)) = L.op i (X p) := (G.act T.support _ _).symm
  have hx : range X = L.terms (standards _ _) t := T.exacts
  refine ⟨⟨_,hJ,G.next c,G.degree_next hk T.bound,G.support_next T.support,F ∘ e.symm,fun p => hd _,?_⟩⟩
  change range (Y ∘ e.symm) = L.terms _ _
  rw [e.symm.surjective.range_comp]
  ext v
  constructor
  · rintro ⟨(p | ⟨i,p⟩),rfl⟩
    · rw [hl]
      obtain ⟨x,h,w,hw,he⟩ := hx ▸ mem_range_self p (f := X)
      exact ⟨x,h,w,hw.trans (Nat.le_succ _),he⟩
    · rw [hr]
      obtain ⟨x,h,w,hw,he⟩ := hx ▸ mem_range_self p (f := X)
      exact ⟨x,h,i::w,Nat.succ_le_succ hw,congrArg (L.op i) he⟩
  · rintro ⟨x,h,w,hw,rfl⟩
    cases w with
    | nil =>
      have hs : x ∈ range X := hx.symm ▸ (show x ∈ L.terms _ t from ⟨x,h,[],Nat.zero_le _,rfl⟩)
      obtain ⟨p,he⟩ := hs
      exact ⟨.inl p,(hl p).trans he⟩
    | cons i w =>
      have hs : L.word w x ∈ range X := by rw [hx]; exact ⟨x,h,w,Nat.le_of_succ_le_succ hw,rfl⟩
      obtain ⟨p,he⟩ := hs
      exact ⟨.inr (i,p),(hr i p).trans (congrArg (L.op i) he)⟩

end ActionGen

end SharpPeriods.AlgebraicChart.Affine.Disc

end

/-!
## A bounded generating family of the stable hull

Use the rank-minus-one word layer. Two bounded
kernels keep a denominator supported on the marked
divisor while bounding the number of rows.
-/

noncomputable section

set_option autoImplicit false

open Set MvPolynomial SharpPeriods.Boxes SharpPeriods.Hermann SharpPeriods.Lattice

namespace SharpPeriods.Hermann

def frameRate (k : ℕ) := hullRate (wordRate k)

theorem frame_pr : Primrec frameRate := hull_pr.comp word_pr

theorem frame_large (k : ℕ) : k ≤ frameRate k := (word_large k).trans (hull_large _)

end SharpPeriods.Hermann

namespace SharpPeriods.AlgebraicChart.Affine.Disc.ActionGen

variable {n a r k : ℕ} {A : Affine n a} {D : A.Disc} {V : D.Actions r} (G : D.ActionGen V k)

include G

theorem terms (t : ℕ) : Nonempty (D.TermGen V t ((opRate^[t]) k)) := by
  induction t with
  | zero => exact G.seed
  | succ t ih =>
    obtain ⟨T⟩ := ih
    rw [Function.iterate_succ_apply']
    exact G.extend (iter_mono k (Nat.zero_le t)) T

theorem words : ∃ d : CPoly (n+a), D.Support (D.pol d) ∧ d.totalDegree ≤ wordRate k ∧
    Nonempty (D.FrameGen (D.operators V).words d (wordRate k)) := by
  obtain ⟨T⟩ := G.terms (r-1)
  have he := iter_mono k ((Nat.sub_le r 1).trans G.rank)
  exact ⟨T.den,T.support,T.bound.trans he,⟨T.count,T.small.trans he,T.row,
    fun i j => (T.degree i j).trans he,congrArg (Submodule.span D.Ring) T.exacts⟩⟩

theorem frame : ∃ d : CPoly (n+a), D.Support (D.pol d) ∧ d.totalDegree ≤ frameRate k ∧
    Nonempty (D.FrameGen (D.operators V).extended d (frameRate k)) := by
  obtain ⟨d,hd,hd',⟨T⟩⟩ := G.words
  have hk := word_large k
  exact ⟨d,hd,hd'.trans (hull_large _),T.double hd.map_ne (G.ambient.trans hk)
    (fun i => (G.eqs i).trans hk) (G.rank.trans hk) hd' (D.operators V).has_initial⟩

end SharpPeriods.AlgebraicChart.Affine.Disc.ActionGen