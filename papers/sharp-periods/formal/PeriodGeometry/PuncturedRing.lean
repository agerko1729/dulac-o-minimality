module

public import PeriodGeometry.RingEvaluation

@[expose] public section

/-!
# Evaluating on the punctured affine chart

Restriction of the rational local ring to the complement
of the marked hyperplanes is injective. Fractions cleared
by powers of a fixed regular denominator can be tested
there by clearing both identities simultaneously.
-/

noncomputable section

set_option autoImplicit false

open Set Filter SharpLN.LN SharpPeriods.Boxes SharpPeriods.Lattice MvPolynomial
open scoped Topology

namespace SharpPeriods.AlgebraicChart.Affine.Disc

variable {n a : ℕ} {A : Affine n a} (D : A.Disc)

abbrev Field := FractionRing D.Ring

def mapRing := algebraMap D.Ring D.Field

abbrev Punctured := Germ (𝓝[A.good] D.center) ℂ

def trace : (Space (n+a) → ℂ) →+* D.Punctured := Germ.coeRingHom _

theorem trace_eq {f g : Space (n+a) → ℂ} :
    D.trace f = D.trace g ↔ f =ᶠ[𝓝[A.good] D.center] g := Germ.coe_eq

theorem trace_eq_of {f g : Space (n+a) → ℂ} (h : ∀ x ∈ A.good, f x = g x) :
    D.trace f = D.trace g := D.trace_eq.mpr (eventually_nhdsWithin_of_forall h)

theorem good_le : 𝓝[A.good] D.center ≤ 𝓝[A.part] D.center :=
  nhdsWithin_mono _ (fun _ h => h.1)

theorem Eval.trace {t : D.Ring} {f : Space (n+a) → ℂ} (h : D.Eval t f) :
    D.trace (D.repr t).value = D.trace f :=
  D.trace_eq.mpr (((D.eval_repr t).eq_near h rfl).filter_mono D.good_le)

def puncture : D.Ring →+* D.Punctured where
  toFun t := D.trace (D.repr t).value
  map_zero' := Eval.trace D Eval.zero
  map_one' := Eval.trace D Eval.one
  map_mul' t u := Eval.trace D ((D.eval_repr t).mul (D.eval_repr u))
  map_add' t u := Eval.trace D ((D.eval_repr t).add (D.eval_repr u))

theorem Eval.puncture {t : D.Ring} {f : Space (n+a) → ℂ} (h : D.Eval t f) :
    D.puncture t = D.trace f := h.trace D

theorem puncture_injective : Function.Injective D.puncture := by
  intro t v he
  let f := fun x => ∏ i, A.u x i
  let c := ∏ i, D.marked i
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (D.marked_detected i).1)
  have hf : D.Eval c f := Eval.product _ fun i _ => D.eval_marked i
  apply mul_left_cancel₀ hc
  apply (hf.mul (D.eval_repr t)).eq_of_near (hf.mul (D.eval_repr v))
  have ht := eventually_nhdsWithin_iff.mp (D.trace_eq.mp he)
  filter_upwards [self_mem_nhdsWithin,ht.filter_mono nhdsWithin_le_nhds] with x hx h
  by_cases hz : f x = 0
  · rw [hz,zero_mul,zero_mul]
  · exact congrArg (f x * ·) (h ⟨hx,fun i => Finset.prod_ne_zero_iff.mp hz i (Finset.mem_univ _)⟩)

theorem trace_unit {f : Space (n+a) → ℂ} (h : ∀ᶠ x in 𝓝[A.good] D.center, f x ≠ 0) :
    IsUnit (D.trace f) := by
  refine isUnit_iff_exists_inv.mpr ⟨D.trace f⁻¹,?_⟩
  rw [← map_mul,← map_one D.trace,D.trace_eq]
  exact h.mono fun _ hx => mul_inv_cancel₀ hx

theorem trace_unit_iff (f : Space (n+a) → ℂ) :
    IsUnit (D.trace f) ↔ ∀ᶠ x in 𝓝[A.good] D.center, f x ≠ 0 := by
  refine ⟨?_,D.trace_unit⟩
  intro h
  obtain ⟨g,hg⟩ := isUnit_iff_exists_inv.mp h
  induction g using Germ.inductionOn with
  | h g =>
    change D.trace f * D.trace g = 1 at hg
    rw [← map_mul,← map_one D.trace,D.trace_eq] at hg
    exact hg.mono fun _ h' => left_ne_zero_of_mul (h'.trans_ne one_ne_zero)

def Marks (c : D.Ring) : Prop :=
    ∀ (p : Ideal D.Ring) [p.IsPrime], c ∈ p → ∃ i : Fin n, D.marked i ∈ p

/-- A denominator supported on the marked components. -/
structure Support (c : D.Ring) : Prop where
  detected : Detected c
  marks : D.Marks c
  unit : IsUnit (D.puncture c)

namespace Support

variable {D} {c d : D.Ring}

theorem of_unit (hc : IsUnit c) : D.Support c :=
  ⟨Detected.unit hc,fun p _ h => (Ideal.IsPrime.ne_top' (p.eq_top_of_isUnit_mem h hc)).elim,
    hc.map D.puncture⟩

theorem marked (i : Fin n) : D.Support (D.marked i) := by
  refine ⟨D.marked_detected _,fun _ _ hi => ⟨i,hi⟩,?_⟩
  rw [Eval.puncture D (D.eval_marked i)]
  exact D.trace_unit (eventually_nhdsWithin_of_forall fun _ hx => hx.2 i)

theorem mul (hc : D.Support c) (hd : D.Support d) : D.Support (c*d) := by
  refine ⟨hc.detected.mul hd.detected,fun p hp he => ?_,by rw [map_mul]; exact hc.unit.mul hd.unit⟩
  exact (hp.mem_or_mem he).elim (hc.marks p) (hd.marks p)

theorem pow (hc : D.Support c) (k : ℕ) : D.Support (c^k) := by
  induction k with
  | zero => rw [pow_zero]; exact of_unit isUnit_one
  | succ k ih => rw [pow_succ]; exact ih.mul hc

theorem product {α : Type*} (s : Finset α) (u : α → D.Ring)
    (h : ∀ i ∈ s, D.Support (u i)) : D.Support (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact of_unit isUnit_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem map_ne (hc : D.Support c) : D.mapRing c ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr hc.detected.1

end Support

end SharpPeriods.AlgebraicChart.Affine.Disc