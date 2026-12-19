module

public import PeriodGeometry.AxisPlace

@[expose] public section

/-!
# Specializing rational identities at general points of an axis

A neighborhood condition may omit the zero locus of a
denominator. If that denominator is outside the axis
prime, the condition holds near a point of the axis.
A general nonzero denominator can omit the axis itself,
by factorization in its discrete valuation ring.
-/

noncomputable section

set_option autoImplicit false

open Set Filter SharpLN.LN SharpPeriods.HolomorphicGerm SharpPeriods.Lattice
open scoped Topology

namespace SharpPeriods.AlgebraicChart.Affine.Disc

variable {n a : ℕ} {A : Affine n a} (D : A.Disc)

def localVal (t : D.Ring) := rep t.val

theorem analytic_val (t : D.Ring) : AnalyticAt ℂ (D.localVal t) 0 := analytic t.val

theorem val_germ (t : D.Ring) : includeFun (D.localVal t) = D.includeLocal t :=
  congrArg Subtype.val (germ_rep _)

theorem eval_val {t : D.Ring} {f : Space (n+a) → ℂ} (h : D.Eval t f) :
    D.localVal t =ᶠ[𝓝 0] f ∘ D.lift := Germ.coe_eq.mp ((D.val_germ _).trans h)

theorem val_normalized (i : Fin n) : D.localVal (D.normalized i) =ᶠ[𝓝 0] fun z => z i :=
  Germ.coe_eq.mp ((D.val_germ _).trans (congrArg Subtype.val (D.normalized_coord i)))

theorem val_mul (t u : D.Ring) : D.localVal (t*u) =ᶠ[𝓝 0] fun z => D.localVal t z * D.localVal u z := by
  apply Germ.coe_eq.mp
  change includeFun (D.localVal (t*u)) = includeFun (D.localVal t) * includeFun (D.localVal u)
  rw [val_germ,val_germ,val_germ,map_mul]

theorem val_add (t u : D.Ring) : D.localVal (t+u) =ᶠ[𝓝 0] fun z => D.localVal t z + D.localVal u z := by
  apply Germ.coe_eq.mp
  change includeFun (D.localVal (t+u)) = includeFun (D.localVal t) + includeFun (D.localVal u)
  rw [val_germ,val_germ,val_germ,(D.includeLocal).map_add]

theorem val_pow (t : D.Ring) (k : ℕ) : D.localVal (t^k) =ᶠ[𝓝 0] fun z => D.localVal t z ^ k := by
  apply Germ.coe_eq.mp
  change includeFun (D.localVal (t^k)) = includeFun ((D.localVal t)^k)
  rw [map_pow,val_germ,val_germ,map_pow]

variable (M : Submonoid D.Ring)

def near : Filter (Space n) where
  sets := {s | ∃ q ∈ M, ∀ᶠ z in 𝓝 0, D.localVal q z ≠ 0 → z ∈ s}
  univ_sets := ⟨1,M.one_mem,Eventually.of_forall fun _ _ => trivial⟩
  sets_of_superset := by
    rintro s t ⟨q,hq,hs⟩ h
    exact ⟨q,hq,hs.mono fun _ ht hn => h (ht hn)⟩
  inter_sets := by
    rintro s t ⟨q,hq,hs⟩ ⟨v,hv,ht⟩
    refine ⟨q*v,M.mul_mem hq hv,?_⟩
    filter_upwards [hs,ht,D.val_mul q v] with x hx hy he hn
    rw [he] at hn
    exact ⟨hx (left_ne_zero_of_mul hn),hy (right_ne_zero_of_mul hn)⟩

theorem near_le : D.near M ≤ 𝓝 0 :=
  fun _ h => ⟨1,M.one_mem,Filter.mem_of_superset h (fun _ hx _ => hx)⟩

variable {M}

theorem near_mono {N : Submonoid D.Ring} (h : M ≤ N) : D.near N ≤ D.near M := by
  rintro _ ⟨q,hq,ht⟩
  exact ⟨q,h hq,ht⟩

theorem near_ne {q : D.Ring} (hq : q ∈ M) : ∀ᶠ z in D.near M, D.localVal q z ≠ 0 :=
  ⟨q,hq,Eventually.of_forall fun _ h => h⟩

theorem near_open {p : Space n → Prop} (h : ∀ᶠ z in D.near M, p z) :
    ∀ᶠ z in D.near M, ∀ᶠ w in 𝓝 z, p w := by
  obtain ⟨q,hq,h⟩ := h
  refine ⟨q,hq,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr h,(D.analytic_val q).eventually_analyticAt] with z hz ha hn
  filter_upwards [hz,ha.continuousAt.eventually_ne hn] with w hw ht
  exact hw ht

def generic := D.near (nonZeroDivisors D.Ring)

def along (i : Fin n) := D.near (D.prime i).primeCompl

theorem generic_le (i : Fin n) : D.generic ≤ D.along i :=
  D.near_mono fun _ hx => mem_nonZeroDivisors_iff_ne_zero.mpr (fun he => hx (he.symm ▸ (D.prime i).zero_mem))

theorem on_axis (i : Fin n) {p : Space n → Prop} (h : ∀ᶠ z in D.along i, p z) :
    ∃ x : Space n, x i = 0 ∧ ∀ᶠ z in 𝓝 x, p z := by
  obtain ⟨q,hq,h⟩ := D.near_open h
  by_contra he
  apply hq
  change q ∈ Ideal.span {D.params.param i}
  rw [← D.params.kernel]
  change restrictValue i q.val = 0
  rw [restrictValue,germ_zero]
  have ht : Tendsto (erase i) (𝓝 0) (𝓝 0) := by simpa using (erase i).continuous.tendsto 0
  filter_upwards [ht.eventually h] with z hz
  exact not_ne_iff.mp fun h' => he ⟨erase i z,by simp [erase_apply],hz h'⟩

theorem off_axis (i : Fin n) {p : Space n → Prop} (h : ∀ᶠ z in D.generic, p z) :
    ∀ᶠ z in D.along i, z i ≠ 0 → p z := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨m,u,v,hu,_,he⟩ := D.factor_axis i t (nonZeroDivisors.ne_zero ht)
  refine ⟨u,hu,?_⟩
  filter_upwards [h,D.val_mul t v,D.val_mul (D.normalized i ^ m) u,
    D.val_pow (D.normalized i) m,D.val_normalized i] with z hz hc hd hk hj ha hb
  apply hz
  have hn := mul_ne_zero (pow_ne_zero m hb) ha
  rw [← hj,← hk,← hd,← he,hc] at hn
  exact left_ne_zero_of_mul hn

theorem generic_coord (i : Fin n) : ∀ᶠ z in D.generic, z i ≠ 0 := by
  refine ⟨D.normalized i,mem_nonZeroDivisors_iff_ne_zero.mpr (D.params.nonzero i),?_⟩
  filter_upwards [D.val_normalized i] with z hz
  rw [hz]; exact id

theorem along_coord {i j : Fin n} (h : i ≠ j) : ∀ᶠ z in D.along i, z j ≠ 0 := by
  have hj : D.normalized j ∉ D.prime i := by
    change D.normalized j ∉ Ideal.span {D.params.param i}
    rw [← D.params.kernel]
    intro hn
    change restrictValue i (D.normalized j).val = 0 at hn
    rw [D.normalized_coord,HolomorphicGerm.coord,restrict_germ,germ_zero] at hn
    apply coord_ne j
    apply (germ_zero _).mpr
    exact hn.mono fun x hx => by simpa only [Function.comp_apply,erase_apply,ite_eq_right h] using hx
  refine ⟨D.normalized j,hj,?_⟩
  filter_upwards [D.val_normalized j] with z hz
  rw [hz]; exact id

end SharpPeriods.AlgebraicChart.Affine.Disc