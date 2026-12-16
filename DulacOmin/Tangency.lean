module

public import Hilbert16.Rank.Graph
public import Hilbert16.Interior.Reverse
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# Differentiating passage rules

For the polynomial-families manuscript, the endpoint equation is accompanied
by a square auxiliary block. The test uses the Schur complement of the
differential of this block. We keep the rule, parameters and anchor fixed.

The local-section argument follows `Cyclic.rank_on_graph` in
[Hilbert16/Rank/Graph.lean](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/Hilbert16/Rank/Graph.lean).
The normal calculation uses that project's `Holonomy.Link.factor`, `Box.derivative`
and `Physical.flip` and its bundled Dulac flow theory.
-/

noncomputable section

open Set Filter Function Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Holonomy
open scoped Topology

namespace DulacOmin.Tangency

variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Eliminate the auxiliary velocity using the inverse of the square block. -/
def schur (M : E × Z →L[ℝ] Z × ℝ) (A : Z ≃L[ℝ] Z) : E →L[ℝ] ℝ :=
  ((ContinuousLinearMap.snd ℝ Z ℝ).comp M).comp
    ((ContinuousLinearMap.id ℝ E).prod
      (-(A.symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.fst ℝ Z ℝ).comp (M.comp (ContinuousLinearMap.inl ℝ E Z))))))

variable {M : E × Z →L[ℝ] Z × ℝ} {A : Z ≃L[ℝ] Z}

theorem schur_apply (v : E) :
    schur M A v = (M (v, 0)).2 - (M (0, A.symm (M (v, 0)).1)).2 := by
  change (M (v, -A.symm (M (v, 0)).1)).2 = _
  have he : (v, -A.symm (M (v, 0)).1) = (v, 0) - (0, A.symm (M (v, 0)).1) := by simp
  rw [he, map_sub]
  rfl

theorem schur_of_tangent (hA : ∀ u, A u = (M (0, u)).1) {w : E × Z}
    (hw : (M w).1 = 0) : schur M A w.1 = (M w).2 := by
  obtain ⟨v, u⟩ := w
  have he : (v, u) = (v, 0) + (0, u) := by simp
  rw [he, map_add] at hw
  change (M (v, 0)).1 + (M (0, u)).1 = 0 at hw
  have h : u = -A.symm (M (v, 0)).1 := by
    apply A.injective
    rw [map_neg, A.apply_symm_apply, hA]
    exact eq_neg_of_add_eq_zero_right hw
  change (M (v, -A.symm (M (v, 0)).1)).2 = (M (v, u)).2
  rw [h]

/-- On a regular graph, the Schur complement is the actual derivative
of the reduced residual. Only germ equality on that graph is required. -/
theorem schur_eq_fderiv [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z]
    {f : E × Z → Z × ℝ} {r : E → ℝ} {x : E} {z : Z}
    (hf : AnalyticAt ℝ f (x, z)) (hr : AnalyticAt ℝ r x) (hg : (f (x, z)).1 = 0)
    (hA : ∀ u, A u = (fderiv ℝ f (x, z) (0, u)).1)
    (he : ∀ᶠ u in 𝓝 (x, z), (f u).1 = 0 → (f u).2 = r u.1) :
    schur (fderiv ℝ f (x, z)) A = fderiv ℝ r x := by
  let g := fun u : E × Z => (u.1, (f u).1)
  have h₀ : g (x, z) = (x, 0) := Prod.ext rfl hg
  have ha : AnalyticAt ℝ g (x, z) := analyticAt_fst.prod (analyticAt_fst.comp hf)
  have hfd := hf.differentiableAt.hasFDerivAt
  have hs : Surjective (fderiv ℝ g (x, z)) := by
    rw [(hasFDerivAt_fst.prodMk hfd.fst).fderiv]
    apply Cyclic.onto_prod
    · exact fun v => ⟨(v, 0), rfl⟩
    exact fun u => ⟨(0, A.symm u), rfl, (hA _).symm.trans (A.apply_symm_apply u)⟩
  obtain ⟨k, hk, hk', hk''⟩ := Cyclic.local_section ha hs
  rw [h₀] at hk hk' hk''
  let s := fun u : E => k (u, 0)
  have hbase : s x = (x, z) := hk
  have hsa : AnalyticAt ℝ s x := hk'.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hsec : ∀ᶠ u in 𝓝 x, (s u).1 = u ∧ (f (s u)).1 = 0 :=
    ((continuousAt_id.prodMk continuousAt_const).tendsto.eventually hk'').mono
      fun _ h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hred : f ∘ s =ᶠ[𝓝 x] (fun u => (0, r u)) := by
    filter_upwards [hsec, hsa.continuousAt.tendsto.eventually (hbase.symm ▸ he)] with u hu hv
    exact Prod.ext hu.2 ((hv hu.2).trans (congrArg r hu.1))
  have hsd := hsa.differentiableAt.hasFDerivAt
  have hb := hsd.fst.unique
    ((hasFDerivAt_id x).congr_of_eventuallyEq (hsec.mono fun _ h => h.1))
  have hf' : HasFDerivAt f (fderiv ℝ f (x, z)) (s x) := by rw [hbase]; exact hfd
  have hc := (hf'.comp x hsd).unique
    (((hasFDerivAt_const (0 : Z) x).prodMk hr.differentiableAt.hasFDerivAt).congr_of_eventuallyEq hred)
  apply ContinuousLinearMap.ext
  intro v
  have hb' : (fderiv ℝ s x v).1 = v := DFunLike.congr_fun hb v
  have hc' : fderiv ℝ f (x, z) (fderiv ℝ s x v) = (0, fderiv ℝ r x v) :=
    DFunLike.congr_fun hc v
  exact (congrArg _ hb'.symm).trans
    ((schur_of_tangent hA (congrArg Prod.fst hc')).trans (congrArg Prod.snd hc'))

/-- The kernel of a nonzero planar row is the line spanned by any
nonzero vector it annihilates. -/
theorem parallel_of_kernel {n : Plane →L[ℝ] ℝ} {v w : Plane}
    (hn : n ≠ 0) (hv : v ≠ 0) (hv' : n v = 0) (hw : n w = 0) :
    ∃ a : ℝ, a • v = w := by
  have hne : n.toLinearMap ≠ 0 := fun h => hn (ContinuousLinearMap.ext
    fun a => LinearMap.congr_fun h a)
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero hne
  have hr : Module.finrank ℝ n.toLinearMap.ker = 1 := by
    have : Module.finrank ℝ Plane = 2 := by simp [Plane]
    rw [this] at h
    omega
  have he := eq_span_singleton_of_mem_of_finrank_eq_one hr
    (show v ∈ n.toLinearMap.ker from hv') hv
  have hmem : w ∈ n.toLinearMap.ker := hw
  rw [he] at hmem
  exact Submodule.mem_span_singleton.mp hmem

variable {V : Plane → Plane} {x y : Plane}

/-- The flow-box transverse coordinate has zero velocity along the field
throughout a neighborhood. -/
theorem box_field (B : Holonomy.Box V x) :
    ∀ᶠ y in 𝓝 x, AnalyticAt ℝ B.ξ y ∧ fderiv ℝ B.ξ y (V y) = 0 := by
  have hc : Tendsto B.coord (𝓝 x) (𝓝 0) := B.zero ▸ B.analytic.continuousAt.tendsto
  have hr : ∀ᶠ q in 𝓝 (0 : Plane), HasDerivAt (fun t => B.flow (q.1, t))
      (V (B.flow q)) q.2 := by
    filter_upwards [prod_mem_nhds B.run (Ioo_mem_nhds (neg_neg_of_pos B.pos)
      (show 0 < 0 + B.δ by simpa using B.pos))] with q h
    exact (h.1.2 _ h.2).2
  filter_upwards [B.analyticξ.eventually_analyticAt, B.right, hc.eventually hr,
    hc.eventually (eventually_eventually_nhds.mpr B.left)] with y hy he hd hl
  let q := B.coord y
  have ht : Tendsto (fun t : ℝ => (q.1, t)) (𝓝 q.2) (𝓝 q) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have hz : (fun t => B.ξ (B.flow (q.1, t))) =ᶠ[𝓝 q.2] (fun _ => q.1) :=
    (ht.eventually hl).mono (fun t h => congrArg Prod.fst (a₂ := (q.1, t)) h)
  rw [he] at hd
  exact ⟨hy, (hy.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq q.2 hd he.symm).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq hz)⟩

/-- The differential with the first endpoint held fixed. -/
def outlet (n : Ends →L[ℝ] ℝ) : Plane →L[ℝ] ℝ :=
  n.comp (ContinuousLinearMap.inr ℝ Plane Plane)

/-- Any regular residual vanishing on nearby passages has a nonzero
outlet differential which kills the field there. -/
theorem residual_normal {U : Set Plane} {r : Ends → ℝ}
    (hV : AnalyticOnNhd ℝ V univ) (hx : V x ≠ 0) (hy : V y ≠ 0)
    (hU : IsOpen U) (hp : Surface.Runs V U x y)
    (ha : AnalyticAt ℝ r (x, y)) (hn : fderiv ℝ r (x, y) ≠ 0)
    (he : ∀ᶠ b in 𝓝 (x, y), Surface.Runs V U b.1 b.2 → r b = 0) :
    outlet (fderiv ℝ r (x, y)) ≠ 0 ∧ outlet (fderiv ℝ r (x, y)) (V y) = 0 := by
  obtain ⟨B⟩ := box hV hx
  obtain ⟨D⟩ := box hV hy
  obtain ⟨L⟩ := link B D hV hy hU hp
  obtain ⟨w, hw, hw₀, heq⟩ := L.factor ha hn he
  have hz : L.residual (x, y) = 0 := by simp [Link.residual, L.zero]
  have hmul := ha.differentiableAt.hasFDerivAt.unique
    ((hw.differentiableAt.hasFDerivAt.mul L.analytic_residual.differentiableAt.hasFDerivAt
      ).congr_of_eventuallyEq heq)
  have hd := (L.analytic_residual.differentiableAt.hasFDerivAt.comp
    (f := fun z => (x, z)) y (hasFDerivAt_prodMk_right x y)).unique
      (D.analyticξ.differentiableAt.hasFDerivAt.const_sub (L.H (B.ξ x)))
  have hform (v : Plane) : outlet (fderiv ℝ r (x, y)) v =
      w (x, y) * (-fderiv ℝ D.ξ y v) := by
    have h : fderiv ℝ L.residual (x, y) (0, v) = -fderiv ℝ D.ξ y v :=
      DFunLike.congr_fun hd v
    change fderiv ℝ r (x, y) (0, v) = _
    simp [hmul, hz, h]
  constructor
  · intro h
    have he' := hform (Rotation.J (V y))
    rw [D.derivative, h] at he'
    exact hw₀ (by simpa using he'.symm)
  rw [hform, (box_field D).self_of_nhds.2, neg_zero, mul_zero]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {R : Rule P Z} {p : P} {z : Z}

/-- The auxiliary coordinate is retained here to permit differentiation
along a lifted path. The normal is computed from the derivative of the rule,
without input from a flow box or a physical-passage certificate. -/
def Test (R : Rule P Z) (p : P) (V : Plane → Plane) (x y : Plane) (z : Z) : Prop :=
  (p, (x, y), z) ∈ R.dom.U ∧ R.eqn p ((x, y), z) = 0 ∧
    ∃ A : Z ≃L[ℝ] Z,
      let M := fderiv ℝ (R.eqn p) ((x, y), z)
      let n := outlet (schur M A)
      (∀ u, A u = (M (0, u)).1) ∧ n ≠ 0 ∧ n (V y) = 0

/-- A version of the differential test using only vector quantifiers. -/
def linearTest (M : Ends × Z →L[ℝ] Z × ℝ) (v : Plane) : Prop :=
  (∀ w, (M (0, w)).1 = 0 → w = 0) ∧
    (∃ b w, (M ((0, b), w)).1 = 0 ∧ (M ((0, b), w)).2 ≠ 0) ∧
    (∃ w, M ((0, v), w) = 0)

theorem test_iff [FiniteDimensional ℝ Z] : Test R p V x y z ↔
    (p, (x, y), z) ∈ R.dom.U ∧ R.eqn p ((x, y), z) = 0 ∧
    linearTest (fderiv ℝ (R.eqn p) ((x, y), z)) (V y) := by
  let M := fderiv ℝ (R.eqn p) ((x, y), z)
  constructor
  · rintro ⟨hi, he, A, hA, hn, hz⟩
    have lift (b : Plane) : ∃ w, (M ((0, b), w)).1 = 0 := by
      obtain ⟨w, hw⟩ := A.surjective (-(M ((0, b), 0)).1)
      have he' : (((0, b), w) : Ends × Z) = ((0, b), 0) + (0, w) := by simp
      refine ⟨w, ?_⟩
      rw [he', map_add]
      change (M ((0, b), 0)).1 + (M (0, w)).1 = 0
      rw [← hA, hw, add_neg_cancel]
    refine ⟨hi, he, ?_, ?_, ?_⟩
    · exact fun w hw => A.injective ((hA w).trans (hw.trans (map_zero A).symm))
    · by_contra! h
      apply hn
      apply ContinuousLinearMap.ext
      intro b
      obtain ⟨w, hw⟩ := lift b
      exact (schur_of_tangent hA hw).trans (h b w hw)
    obtain ⟨w, hw⟩ := lift (V y)
    exact ⟨w, Prod.ext hw ((schur_of_tangent hA hw).symm.trans hz)⟩
  rintro ⟨hi, he, hinj, ⟨b, w, hb, hb'⟩, ⟨v, hv⟩⟩
  let a := (ContinuousLinearMap.fst ℝ Z ℝ).comp (M.comp (ContinuousLinearMap.inr ℝ Ends Z))
  have ha : Injective a.toLinearMap := (injective_iff_map_eq_zero _).mpr hinj
  let A := (LinearEquiv.ofBijective a.toLinearMap
    ⟨ha, LinearMap.injective_iff_surjective.mp ha⟩).toContinuousLinearEquiv
  have hA (u) : A u = (M (0, u)).1 := rfl
  refine ⟨hi, he, A, hA, ?_, ?_⟩
  · intro h
    exact hb' ((schur_of_tangent hA hb).symm.trans (DFunLike.congr_fun h b))
  exact (schur_of_tangent hA (congrArg Prod.fst hv)).trans (congrArg Prod.snd hv)

theorem physical_test [FiniteDimensional ℝ Z]
    (hV : AnalyticOnNhd ℝ V univ) (hx : V x ≠ 0) (hy : V y ≠ 0)
    (h : Physical R p V (x, y) z) : Test R p V x y z := by
  let a := fderiv ℝ (fun u => (R.eqn p ((x, y), u)).1) z
  have hi : Injective a := (LinearMap.injective_iff_surjective (f := a.toLinearMap)).mpr h.regular
  let A := (LinearEquiv.ofBijective a.toLinearMap ⟨hi, h.regular⟩).toContinuousLinearEquiv
  have hf := R.analytic_eqn p ((x, y), z) h.inside
  have hA (u) : A u = (fderiv ℝ (R.eqn p) ((x, y), z) (0, u)).1 := by
    have hd := (hf.differentiableAt.hasFDerivAt.fst.comp
      (f := fun b => ((x, y), b)) z (hasFDerivAt_prodMk_right (x, y) z)).fderiv
    exact DFunLike.congr_fun hd u
  refine ⟨h.inside, h.solves, A, hA, ?_⟩
  rw [schur_eq_fderiv hf h.analytic h.graph hA h.reduced]
  exact residual_normal hV hx hy h.open_U h.passage h.analytic h.nonzero h.vanishes

theorem physical_flip_test [FiniteDimensional ℝ Z]
    (hV : AnalyticOnNhd ℝ V univ) (hx : V x ≠ 0) (hy : V y ≠ 0)
    (h : Physical R p V (x, y) z) : Test (flipRule R) p V y x z := by
  have h' : Physical R p (-(-V)) (x, y) z := by rw [neg_neg]; exact h
  have ht := physical_test hV.neg (neg_ne_zero.mpr hy) (neg_ne_zero.mpr hx) h'.flip
  simpa [Test] using ht

/-- The same test excludes spurious transverse motion at arbitrary parameter
values. On each differentiable piece we differentiate both equations with
the anchor and the parameters held fixed. -/
theorem lifted_path_tangent {b : ℝ → Plane} {u : ℝ → Z} {t : ℝ}
    {v : Plane} {w : Z} (hb : HasDerivAt b v t) (hu : HasDerivAt u w t)
    (ht : Test R p V x (b t) (u t)) (hn : V (b t) ≠ 0)
    (he : ∀ᶠ s in 𝓝 t, R.eqn p ((x, b s), u s) = 0) :
    ∃ a : ℝ, a • V (b t) = v := by
  obtain ⟨hi, _, A, hA, hne, hz⟩ := ht
  have hd := (R.analytic_eqn p ((x, b t), u t) hi).differentiableAt.hasFDerivAt
  have hs := ((hasDerivAt_const t x).prodMk hb).prodMk hu
  have hm := (hd.comp_hasDerivAt_of_eq t hs rfl).unique
    ((hasDerivAt_const t (0 : Z × ℝ)).congr_of_eventuallyEq he)
  apply parallel_of_kernel hne hn hz
  exact (schur_of_tangent hA (congrArg Prod.fst hm)).trans (congrArg Prod.snd hm)

end DulacOmin.Tangency
