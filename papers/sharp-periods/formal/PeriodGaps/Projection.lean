module

public import PeriodAlteration.Cost

@[expose] public section

/-!
# The finite ordered family of monomials for root differences
-/

namespace SharpPeriods.Alteration.Gaps

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## The equation for a difference of two roots
-/

section gEquation

open Boxes Matrix Polynomial Probe

variable {n d D : ℕ} (P : Source n d D)

/-- The eliminant for two roots uses only the tensor square of the
monic quotient. No assumption on distinctness of roots occurs. -/
structure Equation where
  c : Fin (d^2+1) → CPoly n
  lead : c (Fin.last _) = 1
  low : ∀ i, (c i).totalDegree ≤ d^2*D
  eqn : ∀ x y z, P.roots x y → P.roots x z → ∑ i, pol (c i) x * (y-z)^i.val = 0

theorem equation : Nonempty (Equation P) := by
  obtain ⟨M,hM,he⟩ := (P.axis_acts (0 : Fin 2)).sub (P.axis_acts (1 : Fin 2))
  have hn : M.charpoly.natDegree = d^2 := by simp [Source.Index]
  have hb : Low (d^2*D) M.charpoly := by simpa [Source.Index] using charpoly_low M hM
  refine ⟨⟨fun i => M.charpoly.coeff i.val,by rw [Fin.val_last,← hn]; exact M.charpoly_monic,fun i => hb i,?_⟩⟩
  intro x y z hy hz
  have hd : 0 < d := by
    by_contra! ht
    have hh : d = 0 := Nat.eq_zero_of_le_zero ht
    subst d
    simp [Source.roots] at hy
  let t : Space 2 := ![y,z]
  have ht : P.tuple x t := fun i => by fin_cases i <;> assumption
  have ha : M.charpoly.eval₂ (MvPolynomial.eval x) (y-z) = 0 := by
    rw [← eval_map,← Matrix.charpoly_map,Matrix.eval_charpoly]
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨Source.v t,Source.v_ne hd t,?_⟩
    rw [sub_mulVec,he x t ht,sub_eq_zero,scalar_apply]
    ext i
    exact mulVec_diagonal _ _ _
  rw [eval₂_eq_sum_range,hn,← Fin.sum_univ_eq_sum_range] at ha
  exact ha

end gEquation

/-!
## A polynomial degree bound for all comparisons of gap scales
-/

section gTests

open Boxes Probe

variable {n d D : ℕ} {P : Source n d D}

abbrev Slot (d : ℕ) := Fin (d^2+1)

def step (i j : Slot d) := max 1 (j.val - i.val)

theorem step_pos (i j : Slot d) : 0 < step i j := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)

theorem step_le (i j : Slot d) : step i j ≤ d^2+1 := by unfold step; omega

theorem step_eq {i j : Slot d} (h : i < j) : i.val + step i j = j.val := by
  change i.val < j.val at h
  unfold step; omega

def multiplier (d : ℕ) := (d^2+1).factorial

theorem mult_pos (d : ℕ) : 0 < multiplier d := Nat.factorial_pos _

def ratio (i j : Slot d) := multiplier d / step i j

theorem ratio_eq (i j : Slot d) : ratio i j * step i j = multiplier d :=
  Nat.div_mul_cancel (Nat.dvd_factorial (step_pos ..) (step_le ..))

def cap (d D : ℕ) := ((d^2+1)+(d^2+1)^4)*(2*(d^2+1)*(d^2*D))

namespace Equation

variable (E : Equation P)

def cross (i j p q : Slot d) := E.c i ^ step p q * E.c q ^ step i j

def comparison (i j p q : Slot d) := E.cross i j p q - E.cross p q i j

abbrev Index (d : ℕ) := Slot d ⊕ (Slot d × Slot d × Slot d × Slot d)

def entry : Index d → CPoly n
  | .inl i => E.c i
  | .inr (i,j,p,q) => E.comparison i j p q

theorem cross_le (i j p q : Slot d) : (E.cross i j p q).totalDegree ≤ 2*(d^2+1)*(d^2*D) := by
  have hh (a b c : Slot d) : (E.c a ^ step b c).totalDegree ≤ (d^2+1)*(d^2*D) :=
    (MvPolynomial.totalDegree_pow ..).trans (Nat.mul_le_mul (step_le ..) (E.low _))
  refine (MvPolynomial.totalDegree_mul ..).trans ((Nat.add_le_add (hh i p q) (hh q i j)).trans_eq ?_)
  ring

theorem entry_le (i : Index d) : (E.entry i).totalDegree ≤ 2*(d^2+1)*(d^2*D) := by
  rcases i with i|⟨i,j,p,q⟩
  · exact (E.low i).trans (Nat.le_mul_of_pos_left _ (by omega))
  exact (MvPolynomial.totalDegree_sub ..).trans (max_le (E.cross_le ..) (E.cross_le ..))

def A := ∏ i ∈ Finset.univ.filter (fun i => E.entry i ≠ 0), E.entry i

theorem nonzero : E.A ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ h => (Finset.mem_filter.mp h).2

theorem degree : E.A.totalDegree ≤ cap d D := by
  refine (MvPolynomial.totalDegree_finsetProd ..).trans ?_
  calc
    _ ≤ ∑ i : Index d, (E.entry i).totalDegree := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ ∑ _ : Index d, 2*(d^2+1)*(d^2*D) := Finset.sum_le_sum fun i _ => E.entry_le i
    _ = _ := by simp [Index,Slot,cap,pow_succ,mul_assoc]

theorem divides {i : Index d} (h : E.entry i ≠ 0) : E.entry i ∣ E.A :=
  Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

end Equation

end gTests

/-!
## Total order of the weighted coefficient ratios
-/

section gMarked

open Probe Circuit

variable {m n d D k : ℕ} {P : Source n d D} {E : Equation P}
    {o : Space m} {β : Space m → Space n}

theorem marked_entry (hβ : Regular β 0) (h : Marked o k (fun x => pol E.A (β x)))
    {i : Equation.Index d} (he : E.entry i ≠ 0) :
    Marked o k (fun x => pol (E.entry i) (β x)) := by
  obtain ⟨f,hf⟩ := E.divides he
  have hm : Marked o k (fun x => pol (E.entry i) (β x) * pol f (β x)) :=
    h.congr (.of_forall fun x => by rw [hf]; exact map_mul ..)
  exact hm.factor (hβ.post (PolyMap.mv _)) (hβ.post (PolyMap.mv _))

abbrev Equation.Active (E : Equation P) := {i : Slot d // E.c i ≠ 0}

structure Data (E : Equation P) (β : Space m → Space n) (o : Space m) (k : ℕ) where
  base : Regular β 0
  marked : Marked o k (fun x => pol E.A (β x))
  term : ∀ i : E.Active, Term (fun x => pol (E.c i.val) (β x))
  low : ∀ i, degree (term i).e ≤ k
  fits : ∀ i, Fits o (term i).e

theorem data (hβ : Regular β 0) (h : Marked o k (fun x => pol E.A (β x))) :
    Nonempty (Data E β o k) := by
  choose t ht hu using fun i : E.Active => (marked_entry hβ h (i := .inl i.val) i.property).data
  exact ⟨⟨hβ,h,t,ht,hu⟩⟩

namespace Data

variable (T : Data E β o k) (i j p q : E.Active)

def order (i : E.Active) := (T.term i).e

def mix : Exp m := (fun v => T.order i v * step p.val q.val) + (fun v => T.order q v * step i.val j.val)

def unit (x : Space m) := (T.term i).u x ^ step p.val q.val * (T.term q).u x ^ step i.val j.val

theorem unit_reg : Regular (T.unit i j p q) 0 :=
  ((T.term i).regular.pow _).mul ((T.term q).regular.pow _)

theorem unit_val : T.unit i j p q 0 ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (T.term i).nonzero) (pow_ne_zero _ (T.term q).nonzero)

theorem split : ∀ᶠ x in 𝓝 0, pol (E.cross i.val j.val p.val q.val) (β x) =
    mon (T.mix i j p q) x * T.unit i j p q x := by
  filter_upwards [(T.term i).eqn,(T.term q).eqn] with x hi hq
  unfold Equation.cross
  rw [show pol (_*_) _ = _ from map_mul (MvPolynomial.eval (β x)) ..,map_pow,map_pow]
  unfold pol at hi hq
  rw [hi,hq,mix,mon_add,mon_pow,mon_pow]
  unfold order unit
  ring

theorem total : T.mix i j p q ≤ T.mix p q i j ∨ T.mix p q i j ≤ T.mix i j p q := by
  let I : Equation.Index d := .inr (i.val,j.val,p.val,q.val)
  let f x := pol (E.entry I) (β x)
  have hf : Null f 0 ∨ Normal f := by
    by_cases h : E.entry I = 0
    · exact .inl (.of_forall fun x => by simp [f,h,pol])
    exact .inr (marked_entry T.base T.marked h).1.1
  have he : f =ᶠ[𝓝 0] binomial (T.mix i j p q) (T.mix p q i j) (T.unit i j p q) (T.unit p q i j) := by
    filter_upwards [T.split i j p q,T.split p q i j] with x hx hy
    exact (map_sub (MvPolynomial.eval (β x)) ..).trans (congrArg₂ (·-·) hx hy)
  exact compare_exp (T.unit_reg i j p q) (T.unit_reg p q i j) (T.unit_val i j p q) (T.unit_val p q i j)
    (show Null _ 0 ∨ Normal _ from hf.imp (fun h => he.symm.trans h) (fun h => h.congr he))

theorem ordered : T.order i ≤ T.order j ∨ T.order j ≤ T.order i := by
  have h := T.total i j i i
  simp only [mix,step,Nat.sub_self,max_zero,mul_one] at h
  rcases h with h|h
  · left; intro v; change T.order i v ≤ T.order j v; have := h v; simp only [Pi.add_apply] at this; omega
  right; intro v; change T.order j v ≤ T.order i v; have := h v; simp only [Pi.add_apply] at this; omega

end Data

end gMarked

/-!
## The finite ordered family of monomials for root differences
-/

section gSpan

open Probe Circuit

namespace Data

variable {m n d D k : ℕ} {P : Source n d D} {E : Equation P} {o : Space m} {β : Space m → Space n}
  (T : Data E β o k) (i j p q : E.Active)

def gap : Exp m := fun v => (T.order i v - T.order j v)*ratio i.val j.val

def high (i : E.Active) : Exp m := fun v => T.order i v * multiplier d

theorem gap_eq (h : T.order j ≤ T.order i) :
    T.high j + (fun v => T.gap i j v * step i.val j.val) = T.high i := by
  ext v
  simp only [gap,high,Pi.add_apply,mul_assoc,ratio_eq,← add_mul,Nat.add_sub_of_le (h v)]

theorem gap_le : T.gap i j ≤ T.high i := fun _ =>
  Nat.mul_le_mul (Nat.sub_le ..) (Nat.div_le_self ..)

theorem gap_low : degree (T.gap i j) ≤ k*multiplier d := by
  have hh : degree (T.high i) = degree (T.term i).e * multiplier d := by
    simp only [high,order,degree,Finset.sum_mul]
  exact (Finset.sum_le_sum (s := Finset.univ) fun v _ => T.gap_le i j v).trans
    (hh.le.trans (Nat.mul_le_mul_right _ (T.low i)))

theorem gap_fits : Fits o (T.gap i j) := ((T.fits i).pow _).mono (T.gap_le i j)

private theorem balance {x y a b c e w z M : ℕ} (hw : 0 < w) (hz : 0 < z)
    (hx : b*M + x*w = a*M) (hy : e*M + y*z = c*M)
    (h : a*z+e*w ≤ c*w+b*z) : x ≤ y := by
  have ha := Nat.mul_le_mul_right M h
  have hb := congrArg (·*z) hx
  have hc := congrArg (·*w) hy
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hw hz)
  nlinarith only [ha,hb,hc]

theorem gap_order (h : T.order j ≤ T.order i) (g : T.order q ≤ T.order p)
    (he : T.mix i j p q ≤ T.mix p q i j) : T.gap i j ≤ T.gap p q := fun v =>
  balance (step_pos ..) (step_pos ..) (congrFun (T.gap_eq i j h) v)
    (congrFun (T.gap_eq p q g) v) (he v)

def span : Finset (Exp m) := by
  classical
  exact (Finset.univ.filter (fun p : E.Active × E.Active => T.order p.2 ≤ T.order p.1)).image
    (fun p => T.gap p.1 p.2)

theorem mem_span {a : Exp m} : a ∈ T.span ↔ ∃ i j, T.order j ≤ T.order i ∧ T.gap i j = a := by
  classical
  simp [span]

theorem span_order {a b : Exp m} (ha : a ∈ T.span) (hb : b ∈ T.span) : a ≤ b ∨ b ≤ a := by
  obtain ⟨i,j,hi,rfl⟩ := T.mem_span.mp ha
  obtain ⟨p,q,hp,rfl⟩ := T.mem_span.mp hb
  exact (T.total i j p q).imp (T.gap_order i j p q hi hp) (T.gap_order p q i j hp hi)

theorem span_bound {a : Exp m} (ha : a ∈ T.span) : degree a ≤ k*multiplier d ∧ Fits o a := by
  obtain ⟨i,j,_,rfl⟩ := T.mem_span.mp ha
  exact ⟨T.gap_low i j,T.gap_fits i j⟩

end Data

end gSpan

end
end SharpPeriods.Alteration.Gaps
