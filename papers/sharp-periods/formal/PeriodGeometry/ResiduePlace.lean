module

public import PeriodGeometry.TransverseDerivative
public import PeriodGeometry.ResidueSheets

@[expose] public section

/-!
# Specialization of finite matrix identities

Regular elements of the valuation ring specialize
simultaneously. A function divisible by the parameter
vanishes at a general point of the hyperplane.
-/

noncomputable section

set_option autoImplicit false

open Set Filter Matrix SharpLN.LN SharpPeriods.Lattice SharpPeriods.Horizontal SharpPeriods.Boxes SharpPeriods.Exponential
open scoped Topology

namespace SharpPeriods.AlgebraicChart.Affine.Disc

variable {n a l m k : ℕ} {A : Affine n a} (D : A.Disc) (i : Fin n)

structure Spec (t : D.Field) (f : Space n → ℂ) : Prop where
  mer : D.Mer t f
  analytic : ∀ᶠ z in D.along i, AnalyticAt ℂ f z

theorem spec_exists (t : D.Field) (ht : InRing (D.At i) t) : ∃ f, D.Spec i t f := by
  obtain ⟨f,hf,hg⟩ := D.integral i t ht
  exact ⟨f,hf,hg⟩

def Vanishes (t : D.Field) : Prop := InRing (D.At i) (t / D.parameter i)

variable {D i} {u v : D.Field} {f g : Space n → ℂ}

namespace Vanishes

theorem zero : D.Vanishes i 0 := by rw [Vanishes,zero_div]; exact InRing.zero

theorem add (h : D.Vanishes i u) (h' : D.Vanishes i v) : D.Vanishes i (u+v) := by
  rw [Vanishes,add_div]; exact InRing.add h h'

theorem mul (h : D.Vanishes i u) (h' : InRing (D.At i) v) : D.Vanishes i (u*v) := by
  rw [Vanishes,mul_div_right_comm]; exact InRing.mul h h'

theorem factor (h : D.Vanishes i u) (hu : u ≠ 0) (h' : InRing (D.At i) (v / u)) : D.Vanishes i v := by
  have h₁ := h.mul h'
  rwa [mul_div_cancel₀ _ hu] at h₁

theorem integral (h : D.Vanishes i u) : InRing (D.At i) u := by
  have h₁ := InRing.mul h (show InRing (D.At i) (D.parameter i) from ⟨D.generator i,(D.parameter_eq i).symm⟩)
  rwa [div_mul_cancel₀ _ (D.parameter_ne i)] at h₁

theorem of_pow {k : ℕ} (hk : k ≠ 0) (h : InRing (D.At i) (u / D.parameter i ^ k)) : D.Vanishes i u := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have ht : InRing (D.At i) (D.parameter i ^ k) := ⟨D.generator i ^ k,by rw [map_pow,D.parameter_eq]⟩
  unfold Vanishes
  rw [pow_succ',← div_div] at h
  have hh := h.mul ht
  rwa [div_mul_cancel₀ _ (pow_ne_zero _ (D.parameter_ne i))] at hh

end Vanishes

namespace Spec

theorem scalar (b : ℂ) : D.Spec i (D.embed b) (fun _ => b) :=
  ⟨D.mer_embed b,Eventually.of_forall fun _ => analyticAt_const⟩

theorem nat (b : ℕ) : D.Spec i (b:D.Field) (fun _ => (b:ℂ)) :=
  ⟨Mer.nat b,Eventually.of_forall fun _ => analyticAt_const⟩

theorem zero : D.Spec i 0 (fun _ => 0) := ⟨Mer.zero,Eventually.of_forall fun _ => analyticAt_const⟩

theorem one : D.Spec i 1 (fun _ => 1) := ⟨Mer.one,Eventually.of_forall fun _ => analyticAt_const⟩

theorem parameter : D.Spec i (D.parameter i) (fun z => z i) :=
  ⟨D.mer_parameter i,Eventually.of_forall (proj_analytic i)⟩

theorem add (h : D.Spec i u f) (h' : D.Spec i v g) : D.Spec i (u+v) (fun z => f z + g z) :=
  ⟨h.mer.add h'.mer,(h.analytic.and h'.analytic).mono fun _ ha => ha.1.add ha.2⟩

theorem sub (h : D.Spec i u f) (h' : D.Spec i v g) : D.Spec i (u-v) (fun z => f z - g z) :=
  ⟨h.mer.sub h'.mer,(h.analytic.and h'.analytic).mono fun _ ha => ha.1.sub ha.2⟩

theorem mul (h : D.Spec i u f) (h' : D.Spec i v g) : D.Spec i (u*v) (fun z => f z * g z) :=
  ⟨h.mer.mul h'.mer,(h.analytic.and h'.analytic).mono fun _ ha => ha.1.mul ha.2⟩

theorem sum {α : Type*} (s : Finset α) {t : α → D.Field} {f : α → Space n → ℂ}
    (h : ∀ j ∈ s, D.Spec i (t j) (f j)) : D.Spec i (∑ j ∈ s, t j) (fun z => ∑ j ∈ s, f j z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun k hk => h _ (Finset.mem_insert_of_mem hk))

theorem observe (h : D.Spec i u f) (h' : D.Spec i v g) (he : u = v) : f =ᶠ[D.along i] g :=
  D.fill_axis i (h.mer.observe h'.mer he)
    ((h.analytic.and h'.analytic).mono fun _ ha => ⟨ha.1.continuousAt,ha.2.continuousAt⟩)

theorem vanishes (h : D.Spec i u f) (ht : D.Vanishes i u) : ∀ᶠ z in D.along i, z i = 0 → f z = 0 := by
  obtain ⟨g,hg⟩ := D.spec_exists i _ ht
  have he := h.observe (parameter.mul hg) (mul_div_cancel₀ _ (D.parameter_ne i)).symm
  filter_upwards [he] with z hz hn
  rw [hz,hn,zero_mul]

end Spec

def Specs (D : A.Disc) (i : Fin n) (U : Matrix (Fin l) (Fin m) D.Field) (F : Space n → Rect l m) : Prop :=
  ∀ t q, D.Spec i (U t q) (fun z => F z t q)

namespace Specs

variable {U : Matrix (Fin l) (Fin m) D.Field} {F : Space n → Rect l m}

theorem one : D.Specs i (1 : Matrix (Fin l) (Fin l) D.Field) (fun _ => 1) := by
  intro a b
  simp only [Matrix.one_apply]
  by_cases h : a = b
  · simp only [h,↓reduceIte]; exact Spec.one
  · simp only [h,↓reduceIte]; exact Spec.zero

theorem mul {V : Matrix (Fin m) (Fin k) D.Field} {G : Space n → Rect m k}
    (h : D.Specs i U F) (h' : D.Specs i V G) : D.Specs i (U*V) (fun z => F z * G z) :=
  fun a b => Spec.sum Finset.univ fun j _ => (h a j).mul (h' j b)

theorem sub {V : Matrix (Fin l) (Fin m) D.Field} {G : Space n → Rect l m}
    (h : D.Specs i U F) (h' : D.Specs i V G) : D.Specs i (U-V) (fun z => F z - G z) :=
  fun a b => (h a b).sub (h' a b)

theorem scale (h : D.Specs i U F) (h' : D.Spec i u f) :
    D.Specs i (u • U) (fun z => f z • F z) := fun a b => h'.mul (h a b)

theorem factors {U : Matrix (Fin l) (Fin l) D.Field} {F : Space n → Mat l}
    (h : D.Specs i U F) (s : List ℚ) :
    D.Specs i (Lattice.factors D.embed U s) (fun z => Lattice.factors (RingHom.id ℂ) (F z) s) := by
  induction s with
  | nil => exact one
  | cons t q ih => exact (h.sub (one.scale (Spec.scalar (t:ℂ)))).mul ih

theorem vanishes (h : D.Specs i U F) (ht : ∀ a b, D.Vanishes i (U a b)) :
    ∀ᶠ z in D.along i, z i = 0 → F z = 0 := by
  have hh : ∀ᶠ z in D.along i, ∀ a b, z i = 0 → F z a b = 0 := by
    simp only [eventually_all]
    exact fun a b => (h a b).vanishes (ht a b)
  filter_upwards [hh] with z hz he
  ext a b
  exact hz a b he

end Specs

end SharpPeriods.AlgebraicChart.Affine.Disc

end

/-!
## The limiting action on a general transverse disc

At a marked valuation the transverse coefficient is
regular. On the hyperplane its value is the sum of
the commuting residues multiplied by their contact
orders. The spectrum of this sum is rational.
-/

noncomputable section

set_option autoImplicit false

open Set Filter Matrix SharpLN.LN SharpPeriods.Lattice SharpPeriods.Horizontal SharpPeriods.Exponential
open scoped Topology

namespace SharpPeriods.AlgebraicChart.Affine.Disc

variable {n a r : ℕ} {A : Affine n a} (D : A.Disc) (i : Fin n)

abbrev LocalSheet (V : D.Actions r) := Sheet D.calculus V (algebraMap (D.At i) D.Field).range

variable {D i} {V : D.Actions r} (F : D.LocalSheet i V)

namespace LocalSheet

def weight (j : Fin F.count) := D.calculus.diff (D.order.symm i) (F.param j) / F.param j

def limiting : Matrix (Fin F.size) (Fin F.size) D.Field :=
  ∑ j, weight F j • F.coefficient j

theorem equation (p : Fin F.size) (b : Fin r) :
    D.calculus.row V (D.order.symm i) (F.rows p) b = (limiting F * F.rows) p b := by
  rw [Lattice.Sheet.equation F,limiting,Matrix.sum_mul,Matrix.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => by rw [Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul]; rfl

theorem contact (hi : i.val < D.s) (j : Fin F.count) :
    ∃ m : ℕ, (m ≠ 0 → D.Vanishes i (F.param j)) ∧ D.Vanishes i (weight F j - m) := by
  obtain ⟨m,h₁,h₂⟩ := D.log_order i hi _ (F.into j) (F.valid j)
  exact ⟨m,fun h => Vanishes.of_pow h h₁,h₂⟩

theorem residues (hr : F.Residues D.embed) (w : Fin F.count → ℕ)
    (hw : ∀ j, w j ≠ 0 → D.Vanishes i (F.param j))
    (M : Fin F.count → Space n → Mat F.size) (hM : ∀ j, D.Specs i (F.coefficient j) (M j)) :
    ∀ᶠ z in D.along i, z i = 0 → RationalSpectrum (∑ j, (w j:ℂ) • M j z) := by
  have he : ∀ᶠ z in D.along i, ∀ j, z i = 0 → w j ≠ 0 → RationalSpectrum (M j z) := by
    apply eventually_all.mpr
    intro j
    by_cases hj : w j = 0
    · exact Eventually.of_forall fun _ _ hn => (hn hj).elim
    obtain ⟨q,hq⟩ := hr.spectrum j
    have hc := ((hM j).factors q).vanishes (fun p t => (hw j hj).factor (F.valid j) (hq p t))
    exact hc.mono fun _ h hz _ => rational_of_factors (h hz)
  have hc : ∀ᶠ z in D.along i, ∀ j k, z i = 0 → w j ≠ 0 → w k ≠ 0 → M j z * M k z = M k z * M j z := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases hj : w j = 0
    · exact Eventually.of_forall fun _ _ hn _ => (hn hj).elim
    by_cases hk : w k = 0
    · exact Eventually.of_forall fun _ _ _ hn => (hn hk).elim
    have ha (p t) : D.Vanishes i ((F.coefficient j * F.coefficient k - F.coefficient k * F.coefficient j) p t) := by
      obtain ⟨x,hx,y,hy,h⟩ := hr.commute j k p t
      rw [Matrix.sub_apply,h]
      exact ((hw j hj).mul hx).add ((hw k hk).mul hy)
    have hh := (((hM j).mul (hM k)).sub ((hM k).mul (hM j))).vanishes ha
    exact hh.mono fun _ h hz _ _ => sub_eq_zero.mp (h hz)
  filter_upwards [he,hc] with z hz h hz'
  exact RationalSpectrum.sum (fun j => M j z) w (fun j k => h j k hz') (fun j => hz j hz')

theorem specialization (hi : i.val < D.s) (hr : F.Residues D.embed) :
    ∃ H : Space n → Mat F.size, D.Specs i (limiting F) H ∧
      ∀ᶠ z in D.along i, z i = 0 → RationalSpectrum (H z) := by
  choose w hw hd using contact F hi
  have h (j) : InRing (D.At i) (weight F j) := by
    have hh : InRing (D.At i) (w j : D.Field) := ⟨w j,map_natCast ..⟩
    simpa only [sub_add_cancel] using (hd j).integral.add hh
  choose f hf using fun j => D.spec_exists i _ (h j)
  choose g hg using fun j p t => D.spec_exists i _ (F.regular j p t)
  let M : Fin F.count → Space n → Mat F.size := fun j z p t => g j p t z
  have hM (j) : D.Specs i (F.coefficient j) (M j) := hg j
  let H := fun z => ∑ j, f j z • M j z
  refine ⟨H,?_,?_⟩
  · intro p t
    simp only [limiting,H,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact Spec.sum _ fun j _ => (hf j).mul (hM j p t)
  have he : ∀ᶠ z in D.along i, ∀ j, z i = 0 → f j z = (w j : ℂ) :=
    eventually_all.mpr fun j => (((hf j).sub (Spec.nat (w j))).vanishes (hd j)).mono
      fun _ h hz => sub_eq_zero.mp (h hz)
  filter_upwards [he,residues F hr w hw M hM] with z hz h hn
  have hk (j) : f j z = (w j:ℂ) := hz j hn
  unfold H
  simp only [hk]
  exact h hn

end LocalSheet

end SharpPeriods.AlgebraicChart.Affine.Disc