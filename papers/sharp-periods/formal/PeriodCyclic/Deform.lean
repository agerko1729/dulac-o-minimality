module

public import PeriodCyclic.Data

@[expose] public section

/-!
# Deformation to a Fermat fiber
-/

namespace SharpPeriods.Cyclic

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Fiberwise limits from an open set of regular parameters
-/

section Fiber

open SharpLN.LN SharpLN.Filtration Boxes Cycles Volumes MeasureTheory MvPolynomial
open Converse (Def)
open scoped Classical

variable {k : ℕ} {L : Assignment}

theorem restrict_graph {U V : Set (RealSpace k)} {f g : RealSpace k → ℝ}
    (h : Def L (Volumes.graph U f)) (hV : Def L V) (he : V ⊆ U) (hv : EqOn f g V) :
    Def L (Volumes.graph V g) := by
  have eqn : Volumes.graph V g = Fin.init ⁻¹' V ∩ Volumes.graph U f := by
    ext z
    refine and_congr_right fun hz => ?_
    change z (Fin.last k) = g (Fin.init z) ↔ Fin.init z ∈ U ∧ z (Fin.last k) = f (Fin.init z)
    rw [and_iff_right (he hz),hv hz]
  rw [eqn]
  exact (hV.copy (Copy.init k)).inter h

theorem graph_indicator {U : Set (RealSpace k)} {f : RealSpace k → ℝ}
    (h : Def L (Volumes.graph U f)) : Def L (Volumes.graph univ (U.indicator f)) := by
  have he : Volumes.graph univ (U.indicator f) = Volumes.graph U f ∪
      ((Fin.init ⁻¹' U)ᶜ ∩ {z | z (Fin.last k) = 0}) := by
    ext z
    by_cases hz : Fin.init z ∈ U <;> simp [Volumes.graph,hz]
  have hv : Def L {z | z (Fin.last k) = 0} := by simpa using Def.zero L (X (Fin.last k))
  rw [he]
  exact h.union ((h.graph_domain.copy (Copy.init k)).compl.inter hv)

theorem fiber_limit {U : Set (RealSpace k)} {S : Set (RealSpace (k+1))}
    {f : RealSpace (k+1) → ℝ} {g : RealSpace k → ℝ} (hU : Def L U) (hf : Def L (Volumes.graph S f))
    (hS : ∀ t ∈ U, ∀ᶠ e in 𝓝[>] (0 : ℝ), Fin.snoc t e ∈ S)
    (hg : ∀ t ∈ U, Tendsto (fun e => f (Fin.snoc t e)) (𝓝[>] 0) (𝓝 (g t))) :
    Def L (Volumes.graph U g) := by
  let T : Set (RealSpace (k+1)) := S ∩ Fin.init ⁻¹' U
  have hT : Def L T := hf.graph_domain.inter (hU.copy (Copy.init k))
  have ht := (graph_indicator (restrict_graph hf hT inter_subset_left (fun _ _ => rfl))).restrict_radius
  have hv (t : RealSpace k) : Tendsto (fun e => T.indicator f (Fin.snoc t e)) (𝓝[>] 0) (𝓝 (U.indicator g t)) := by
    by_cases h : t ∈ U
    · rw [indicator_of_mem h]
      apply (hg t h).congr'
      filter_upwards [hS t h] with e he
      simp [T,he,h]
    · simp [T,h]
  exact restrict_graph (ht.limit hv) hU (subset_univ _) (fun _ hx => indicator_of_mem hx _)

end Fiber

/-!
## Openness and continuity of the regularized integral
-/

section Open

open SharpLN.LN Boxes Cycles Volumes MeasureTheory MvPolynomial

namespace Data

variable {k n d : ℕ} (S : Data k n d)

def positive : Set (RealSpace k) := {t | ∀ x ∈ simplex n, 0 < plug t (bary x) S.den}

theorem isOpen_positive : IsOpen S.positive := by
  have : CompactSpace (simplex n) := isCompact_iff_compactSpace.mp (compact_simplex n)
  let F : RealSpace k × (simplex n) → ℝ := fun z => plug z.1 (bary z.2.val) S.den
  have hf : Continuous F :=
    plug_continuous continuous_fst ((Converse.bary_cont n).comp (continuous_subtype_val.comp continuous_snd)) S.den
  have he : S.positive = (Prod.fst '' {z | F z ≤ 0})ᶜ := by
    ext t
    constructor
    · rintro h ⟨⟨u,x⟩,hx,rfl⟩
      exact (h x.val x.property).not_ge hx
    · intro h x hx
      exact lt_of_not_ge fun he => h ⟨(t,⟨x,hx⟩),he,rfl⟩
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ (isClosed_le hf continuous_const)).isOpen_compl

theorem isOpen_good : IsOpen S.good :=
  (isOpen_ne_fun (continuous_eval S.discriminant) continuous_const).inter S.isOpen_positive

theorem value_continuousAt {t : RealSpace k} (ht : t ∈ S.positive) : ContinuousAt S.value t := by
  let X := simplex n
  have hx : IsCompact X := compact_simplex n
  have : IsFiniteMeasure (volume.restrict X) := isFiniteMeasure_restrict.mpr hx.measure_ne_top
  obtain ⟨K,hK,hmem,hsub⟩ := exists_compact_subset S.isOpen_positive ht
  have hne : ∀ᶠ u in 𝓝 t, u ∈ K := mem_interior_iff_mem_nhds.mp hmem
  have hc : ContinuousOn (Function.uncurry S.density) (K ×ˢ X) :=
    (((roots_continuous n).comp continuous_snd).mul
      (plug_continuous continuous_fst ((Converse.bary_cont n).comp continuous_snd) S.num)).continuousOn.div
      (plug_continuous continuous_fst ((Converse.bary_cont n).comp continuous_snd) S.den).sqrt.continuousOn
      (fun z hz => (Real.sqrt_pos.mpr (hsub hz.1 z.2 hz.2)).ne')
  obtain ⟨C,hC⟩ := (hK.prod hx).exists_bound_of_continuousOn hc
  have hae := ae_restrict_mem (μ := volume) hx.measurableSet
  apply tendsto_integral_filter_of_norm_le_const (μ := volume.restrict X)
  · exact hne.mono fun u hu => ((S.density_continuous u (hsub hu)).integrableOn_compact hx).aestronglyMeasurable
  · exact ⟨C,hne.mono fun u hu => hae.mono fun x h => hC (u,x) ⟨hu,h⟩⟩
  · filter_upwards [hae] with x h
    exact (continuous_const.mul (plug_continuous continuous_id continuous_const S.num)).continuousAt.div
      (plug_continuous continuous_id continuous_const S.den).sqrt.continuousAt
      (Real.sqrt_pos.mpr (ht x h)).ne'

end Data

end Open

/-!
## Deformation to a Fermat fiber
-/

section Event

open SharpLN.LN SharpLN.Filtration Boxes Cycles Volumes MeasureTheory MvPolynomial
open Converse (Def)

variable {k n d : ℕ}

theorem analytic_fiber (p : RPoly (k+1)) (t : RealSpace k) :
    AnalyticOnNhd ℝ (fun e : ℝ => eval (Fin.snoc t e) p) univ := by
  intro e _
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact analyticAt_const
  | add p q hp hq => simp only [eval_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [eval_mul,eval_X]
    apply hp.mul
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact analyticAt_id
    | cast i => simp only [Fin.snoc_castSucc]; exact analyticAt_const

theorem eventually_regular (p : RPoly (k+1)) (t : RealSpace k) (hp : eval (Fin.snoc t 1) p ≠ 0) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), eval (Fin.snoc t e) p ≠ 0 := by
  apply Eventually.filter_mono (nhdsGT_le_nhdsNE 0)
  apply Filter.not_frequently.mp
  intro he
  exact hp ((analytic_fiber p t).eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (mem_univ _) he (mem_univ 1))

namespace Data

variable (S : Data (k+1) n d)

def deform : Data (k+1) n d where
  num := S.num
  den := C (1-X (Fin.last k))*S.den + C (X (Fin.last k))*fermat n (pole n d) (RPoly (k+1))
  small := S.small
  large := by
    simpa only [zero_add] using
      ((isHomogeneous_C (Fin (n+1)) (1-X (Fin.last k) : RPoly (k+1))).mul S.large).add
      ((isHomogeneous_C (Fin (n+1)) (X (Fin.last k) : RPoly (k+1))).mul fermat_hom)

theorem deform_zero (t : RealSpace k) (x : RealSpace (n+1)) :
    plug (Fin.snoc t 0) x S.deform.den = plug (Fin.snoc t 0) x S.den := by
  simp [deform]

theorem deform_one (t : RealSpace k) : eval (Fin.snoc t 1) S.deform.discriminant ≠ 0 := by
  unfold discriminant
  rw [← disc_map]
  simp [deform,fermat_map,fermat_disc,(pole_pos n d).ne']

theorem deform_value (t : RealSpace k) : S.deform.value (Fin.snoc t 0) = S.value (Fin.snoc t 0) := by
  unfold value density
  simp only [deform_zero]
  rfl

end Data

theorem Values.positive {L : Assignment} (h : Values L) (hn : 0 < n) (S : Data (k+1) n d)
    {U : Set (RealSpace k)} (hU : Def L U) (hp : ∀ t ∈ U, Fin.snoc t 0 ∈ S.positive) :
    Def L (Volumes.graph U (fun t => S.value (Fin.snoc t 0))) := by
  have hs (t : RealSpace k) : Tendsto (fun e : ℝ => Fin.snoc t e : ℝ → RealSpace (k+1))
      (𝓝[>] 0) (𝓝 (Fin.snoc t 0)) :=
    (continuous_const.finSnoc continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ht (t : RealSpace k) (hu : t ∈ U) : Fin.snoc t 0 ∈ S.deform.positive := by
    intro x hx; rw [S.deform_zero]; exact hp t hu x hx
  apply fiber_limit hU (h _ _ _ hn S.deform)
  · intro t hu
    exact (eventually_regular _ t (S.deform_one t)).and
      ((hs t).eventually (S.deform.isOpen_positive.mem_nhds (ht t hu)))
  · intro t hu
    rw [← S.deform_value t]
    exact (S.deform.value_continuousAt (ht t hu)).tendsto.comp (hs t)

end Event

end
end SharpPeriods.Cyclic
