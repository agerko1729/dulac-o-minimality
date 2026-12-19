module

public import PeriodKatz.PuncturedModel
public import PeriodKatz.CompanionSpread

@[expose] public section

/-!
# Leading coefficients at rational slope

The allowed pole order is the weight divided by
a positive integer. At a nonintegral weight the
leading coefficient is zero. This convention gives
a multiplicative calculus without extending the
discrete valuation field by roots of the parameter.
-/

noncomputable section

set_option autoImplicit false

open Set Function SharpPeriods.Lattice

namespace SharpPeriods.Arithmetic

variable {K F : Type*} [Field K] [Field F]

structure Initial (K F : Type*) [Field K] [Field F] where
  A : Subring K
  t : A
  eval : A →+* F
  zero : eval t = 0
  b : ℕ
  pos : 0 < b

namespace Initial

variable (I : Initial K F)

def Lead (n : ℕ) (x : K) (v : F) :=
  ∃ (k : ℕ) (y : I.A), I.b*k ≤ n ∧ (I.t:K)^k*x = y ∧ v = if I.b*k=n then I.eval y else 0

theorem regular (y : I.A) : I.Lead 0 y (I.eval y) :=
  ⟨0,y,by simp,by simp,by simp⟩

theorem lead_zero (n : ℕ) : I.Lead n 0 0 :=
  ⟨0,0,by simp,by simp,by simp⟩

theorem lead_one : I.Lead 0 1 1 := by simpa using I.regular 1

variable {I} {m n : ℕ} {x y : K} {u v : F}

theorem Lead.less (h : I.Lead m x u) (hm : m < n) : I.Lead n x 0 := by
  obtain ⟨k,w,hk,hw,_⟩ := h
  exact ⟨k,w,hk.trans hm.le,hw,(ite_eq_right (ne_of_lt (lt_of_le_of_lt hk hm))).symm⟩

theorem Lead.neg (h : I.Lead m x u) : I.Lead m (-x) (-u) := by
  obtain ⟨k,w,hk,hw,rfl⟩ := h
  refine ⟨k,-w,hk,by rw [mul_neg,hw]; rfl,?_⟩
  split <;> simp

theorem Lead.canonical (h : I.Lead n x u) :
    ∃ y : I.A, (I.t:K)^(n/I.b)*x = y ∧ u = if I.b*(n/I.b)=n then I.eval y else 0 := by
  obtain ⟨k,w,hk,hw,rfl⟩ := h
  have hn : k ≤ n/I.b := (Nat.le_div_iff_mul_le I.pos).mpr (by rwa [mul_comm])
  by_cases he : k = n/I.b
  · subst k; exact ⟨w,hw,rfl⟩
  have hg : I.b*k < n := (Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne hn he) I.pos).trans_le (Nat.mul_div_le ..)
  let j := n/I.b-k
  refine ⟨I.t^j*w,?_,?_⟩
  · change (I.t:K)^(n/I.b)*x = (I.t:K)^j*w
    rw [← hw,← mul_assoc,← pow_add,Nat.sub_add_cancel hn]
  rw [ite_eq_right hg.ne,map_mul,map_pow,I.zero,zero_pow (by unfold j; omega),zero_mul,ite_self]

theorem Lead.add (h : I.Lead n x u) (h' : I.Lead n y v) : I.Lead n (x+y) (u+v) := by
  obtain ⟨a,ha,rfl⟩ := h.canonical
  obtain ⟨b,hb,rfl⟩ := h'.canonical
  refine ⟨n/I.b,a+b,Nat.mul_div_le ..,by rw [mul_add,ha,hb]; rfl,?_⟩
  split <;> simp

theorem Lead.mul (h : I.Lead n x u) (h' : I.Lead m y v) : I.Lead (n+m) (x*y) (u*v) := by
  obtain ⟨i,a,hi,ha,rfl⟩ := h
  obtain ⟨j,b,hj,hb,rfl⟩ := h'
  refine ⟨i+j,a*b,by rw [mul_add]; omega,by rw [pow_add,mul_mul_mul_comm,ha,hb]; rfl,?_⟩
  rw [mul_add,map_mul]
  by_cases he : I.b*i = n
  · rw [he]; by_cases hf : I.b*j = m <;> simp [hf]
  rw [ite_eq_right he,ite_eq_right (by omega : I.b*i+I.b*j ≠ n+m),zero_mul]

theorem Lead.derivative (D : RingDerivative K) (hs : MapsTo D.op I.A I.A) (ht : D.op I.t = I.t)
    (h : I.Lead m x u) (hn : m < n) : I.Lead n (D.op x) 0 := by
  obtain ⟨k,w,hk,hw,_⟩ := h
  have hd : D.op ((I.t:K)^k) = k*(I.t:K)^k := by
    cases k with
    | zero => simp [D.one]
    | succ k => rw [D.power,ht,Nat.cast_succ,mul_assoc,pow_succ]
  have he := congrArg D.op hw
  rw [D.product,hd,mul_assoc,hw] at he
  have hy : (I.t:K)^k * D.op x ∈ I.A := by
    rw [eq_sub_of_add_eq' he]
    exact I.A.sub_mem (hs w.2) (I.A.mul_mem (natCast_mem _ _) w.2)
  exact ⟨k,⟨_,hy⟩,hk.trans hn.le,rfl,(ite_eq_right (by omega)).symm⟩

theorem Lead.vanish {p : ℕ} (h : I.Lead n x u) (hz : (p:F) = 0)
    (hc : Contracts I.A I.t p) (hp : ∃ y ∈ away I.A I.t, x = (p:K)*y) : u = 0 := by
  obtain ⟨k,w,hk,hw,rfl⟩ := h
  split
  · obtain ⟨y,hy,rfl⟩ := hp
    rw [mul_left_comm] at hw
    have hm := (away I.A I.t).mul_mem (into_away I.A I.t (I.A.pow_mem I.t.2 k)) hy
    have h' := hc _ w.2 _ hm hw.symm
    rw [show w = (p:I.A)*⟨_,h'⟩ from Subtype.ext hw.symm,map_mul,map_natCast,hz,zero_mul]
  rfl

end Initial

end SharpPeriods.Arithmetic

end

/-!
## Excluding a positive slope by prime curvature

For a proposed positive rational slope, the leading
effect of the Euler operator is its weighted companion
matrix. If one leading coefficient is nonzero, the
first basis vector never vanishes under iteration.
Prime nilpotence gives the reverse conclusion.
-/

noncomputable section

set_option autoImplicit false

open Set Function Matrix SharpPeriods.Lattice SharpPeriods.Arithmetic.RowEquation

namespace SharpPeriods.Arithmetic

variable {K F R : Type*} [Field K] [Field F] [CommRing R] {d : ℕ}

def shift (x : Fin (d+1) → R) : Fin (d+1) → R :=
  Fin.lastCases 0 (fun i => x i.succ)

def advance (c x : Fin (d+1) → R) (j : Fin (d+1)) := x 0*c j + shift x j

theorem advance_eq (c x : Fin (d+1) → R) : x ᵥ* companionMatrix c = advance c x := by
  funext j
  simp only [vecMul,dotProduct,Fin.sum_univ_succ,companionMatrix,Fin.cons_zero,Fin.cons_succ,advance]
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [shift,Fin.castSucc_ne_last,Ne.symm]
  simp [shift,Pi.single_apply]

theorem companion_op (D : RingDerivative R) (c x : Fin (d+1) → R) (j : Fin (d+1)) :
    (companion D c).op x j = D.op (x j) + advance c x j := by
  change D.op (x j) + (x ᵥ* companionMatrix c) j = _
  rw [advance_eq]

def Supported (j : Fin (d+1)) (x : Fin (d+1) → R) := ∀ i, j < i → x i = 0

theorem Supported.next {j : Fin (d+1)} {x : Fin (d+1) → R} (h : Supported j x) (i : Fin (d+1))
    (hi : j ≤ i) : shift x i = 0 := by
  revert hi
  refine Fin.lastCases (by simp [shift]) (fun t ht => ?_) i
  rw [shift,Fin.lastCases_castSucc]
  exact h _ (lt_of_le_of_lt ht (by exact Nat.lt_succ_self _))

theorem invariant {j : Fin (d+1)} {c x : Fin (d+1) → F} (hc : Supported j c) (hn : c j ≠ 0)
    (hx : Supported j x) (hv : x ≠ 0) : Supported j (advance c x) ∧ advance c x ≠ 0 := by
  constructor
  · intro i hi
    rw [advance,hc i hi,hx.next _ hi.le,mul_zero,add_zero]
  intro he
  have hh := congrFun he j
  rw [advance,hx.next _ le_rfl,add_zero] at hh
  have h₀ : x 0 = 0 := (mul_eq_zero.mp hh).resolve_right hn
  apply hv
  funext i
  refine Fin.cases h₀ (fun t => ?_) i
  have ht := congrFun he t.castSucc
  simpa only [advance,h₀,shift,Fin.lastCases_castSucc,zero_mul,zero_add,Pi.zero_apply] using ht

theorem never_zero (c : Fin (d+1) → F) (h : ∃ j, c j ≠ 0) (k : ℕ) :
    (advance c)^[k] (Pi.single 0 1) ≠ 0 := by
  classical
  let s := Finset.univ.filter (fun j => c j ≠ 0)
  have hs : s.Nonempty := by obtain ⟨j,hj⟩ := h; exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let j := s.max' hs
  have hj : c j ≠ 0 := (Finset.mem_filter.mp (s.max'_mem hs)).2
  have hc : Supported j c := by
    intro i hi
    by_contra he
    exact hi.not_ge (s.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))
  let v : Fin (d+1) → F := Pi.single 0 1
  have he (n) : Supported j ((advance c)^[n] v) ∧ (advance c)^[n] v ≠ 0 := by
    induction n with
    | zero =>
      refine ⟨fun i hi => ?_,?_⟩
      · simp [v,ne_of_gt ((Fin.zero_le j).trans_lt hi)]
      intro hu
      have ht := congrFun hu 0
      simp [v] at ht
    | succ n ih =>
      rw [iterate_succ_apply']
      exact invariant hc hj ih.1 ih.2
  exact (he k).2

namespace Initial

variable (I : Initial K F) (a : ℕ) (D : RingDerivative K) (c : Fin (d+1) → K) (w : Fin (d+1) → F)

def Profile (n : ℕ) (x : Fin (d+1) → K) (y : Fin (d+1) → F) :=
    ∀ j : Fin (d+1), I.Lead (a*(n+j.val)) (x j) (y j)

structure Slope : Prop where
  pos : 0 < a
  stable : MapsTo D.op I.A I.A
  param : D.op I.t = I.t
  bound : ∀ j : Fin (d+1), I.Lead (a*(1+j.val)) (c j) (w j)

theorem start : I.Profile a 0 (Pi.single (0 : Fin (d+1)) 1) (Pi.single 0 1) := by
  intro j
  by_cases h : j = 0
  · subst j; simpa using I.lead_one
  simpa [h] using I.lead_zero (a*j.val)

variable {I a D c w} (H : I.Slope a D c w) {x : Fin (d+1) → K} {y : Fin (d+1) → F} {n : ℕ}

include H in
theorem Slope.step (hx : I.Profile a n x y) :
    I.Profile a (n+1) ((companion D c).op x) (advance w y) := by
  intro j
  have hd := (hx j).derivative D H.stable H.param
    (Nat.mul_lt_mul_of_pos_left (by omega : n+j.val < n+1+j.val) H.pos)
  have hs : I.Lead (a*(n+1+j.val)) (shift x j) (shift y j) := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [shift,shift,Fin.lastCases_last,Fin.lastCases_last]; exact I.lead_zero _
    simp only [shift,Fin.lastCases_castSucc,Fin.val_castSucc]
    simpa only [Fin.val_succ,add_right_comm n 1,add_assoc] using hx i.succ
  have hc := (hx 0).mul (H.bound j)
  simp only [Fin.val_zero,add_zero,← mul_add,← add_assoc] at hc
  rw [companion_op,advance,advance]
  simpa only [zero_add] using hd.add (hc.add hs)

include H in
theorem Slope.iterate (hx : I.Profile a n x y) (m : ℕ) :
    I.Profile a (n+m) (((companion D c).op^m) x) ((advance w)^[m] y) := by
  induction m with
  | zero => exact hx
  | succ m ih =>
    rw [iterate_succ_apply',pow_succ',Module.End.mul_apply,← Nat.add_assoc]
    exact H.step ih

include H in
theorem Slope.prime (hx : I.Profile a n x y) {p : ℕ} (hp : 1 < p) :
    I.Profile a (n+p) ((companion D c).V p x) ((advance w)^[p] y) := by
  intro j
  have hm := H.iterate hx p j
  have hk := (H.step hx j).less (Nat.mul_lt_mul_of_pos_left (by omega : n+1+j.val < n+p+j.val) H.pos)
  change I.Lead _ ((((companion D c).op^p) x) j - (companion D c).op x j) _
  simpa only [sub_eq_add_neg,neg_zero,add_zero] using hm.add hk.neg

include H in
theorem Slope.curvatures (hx : I.Profile a n x y) {p : ℕ} (hp : 1 < p) (k : ℕ) :
    I.Profile a (n+p*k) (((companion D c).V p^k) x) ((advance w)^[p*k] y) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,Nat.mul_succ,← Nat.add_assoc]
    rw [show (advance w)^[p*k+p] y = (advance w)^[p] ((advance w)^[p*k] y) by
      rw [add_comm (p*k),iterate_add_apply]]
    exact H.prime ih hp

include H in
theorem Slope.no_positive {p k : ℕ} (hp : 1 < p) (hz : (p:F) = 0) (hc : Contracts I.A I.t p)
    (hm : Divisible (away I.A I.t) p (((companion D c).V p^k) (Pi.single 0 1))) : w = 0 := by
  by_contra hn
  have hu : ∃ j, w j ≠ 0 := by
    by_contra! he
    exact hn (funext he)
  have hs := H.curvatures (I.start a) hp k
  exact never_zero w hu (p*k) (funext fun j => (hs j).vanish hz hc (hm j))

end Initial

end SharpPeriods.Arithmetic