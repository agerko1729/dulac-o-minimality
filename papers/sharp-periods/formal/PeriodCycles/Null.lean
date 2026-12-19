module

public import PeriodCycles.Tests
public import PeriodVolumes.Primitive
public import PeriodVolumes.Generic
public import SharpLN.SmoothPredicates

@[expose] public section

/-!
# Null exceptional sets of real sign formulas

Fubini's theorem reduces the zero locus of a nonzero real
polynomial to finitely many zeros on almost every parallel
line. Outside these loci all signs are locally constant.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory Filter Boxes Volumes MvPolynomial
open scoped Topology

variable {n : ℕ}

private theorem specialize_last (p : RPoly (n+1)) (a : ℝ) :
    ∃ q : RPoly n, ∀ x, eval x q = eval (Fin.snoc x a) p := by
  refine ⟨eval₂ C (Fin.snoc X (C a)) p,fun x => ?_⟩
  rw [eval_eval₂]
  have h₁ : (eval x).comp C = RingHom.id ℝ := by ext; simp
  have h₂ : (fun i => eval x ((Fin.snoc X (C a) : Fin (n+1) → RPoly n) i)) = Fin.snoc x a := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  rw [h₁,h₂,eval₂_id]

theorem polynomial_nonzero_ae (p : RPoly n) (hp : p ≠ 0) :
    ∀ᵐ x : RealSpace n ∂volume, eval x p ≠ 0 := by
  induction n with
  | zero =>
    obtain ⟨z,hz⟩ := (dense_nonzero p hp).nonempty
    exact Eventually.of_forall fun x => (Subsingleton.elim z x) ▸ hz
  | succ n ih =>
    obtain ⟨z,hz⟩ := (dense_nonzero p hp).nonempty
    let a := z (Fin.last n)
    obtain ⟨q,hq⟩ := specialize_last p a
    have hq' : q ≠ 0 := by
      intro he
      apply hz
      rw [← Fin.snoc_init_self z,← hq,he,map_zero]
    have ht : ∀ᵐ x : RealSpace n ∂volume, ∀ᵐ y : ℝ ∂volume, eval (Fin.snoc x y) p ≠ 0 := by
      filter_upwards [ih q hq'] with x hx
      have hn : Line.slice p x ≠ 0 := by
        intro he
        apply hx
        rw [hq]
        change Line.integrand p x a = 0
        rw [← Line.slice_eval,he,Polynomial.eval_zero]
      have hfin := Polynomial.finite_setOfPred_isRoot hn
      have he : {y : ℝ | eval (Fin.snoc x y) p = 0} = {y | (Line.slice p x).IsRoot y} := by
        ext y
        simp only [mem_ofPred_eq,Polynomial.IsRoot,Line.slice_eval,Line.integrand]
      exact ae_iff.mpr (by simpa only [not_not,he] using hfin.measure_zero volume)
    let g (z : RealSpace n × ℝ) : RealSpace (n+1) := Fin.snoc z.1 z.2
    have hg : Continuous g := by
      apply continuous_pi
      refine Fin.lastCases ?_ (fun i => ?_)
      · simpa only [g,Fin.snoc_last] using (continuous_snd : Continuous (fun z : RealSpace n × ℝ => z.2))
      · simp only [g,Fin.snoc_castSucc]
        fun_prop
    have hm : MeasurableSet {z | eval (g z) p ≠ 0} :=
      (isOpen_ne_fun (p.continuous_eval.comp hg) continuous_const).measurableSet
    have ht' := (Measure.ae_prod_iff_ae_ae hm).mpr ht
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)
    have he : MeasurePreserving (Prod.swap ∘ e) volume (volume.prod volume) :=
      Measure.measurePreserving_swap.comp (volume_preserving_piFinSuccAbove _ _)
    filter_upwards [he.quasiMeasurePreserving.ae ht'] with y hy
    change eval (Fin.snoc (Fin.removeNth (Fin.last n) y) (y (Fin.last n))) p ≠ 0 at hy
    rwa [Fin.removeNth_last,Fin.snoc_init_self] at hy

theorem signs_local_ae (s : Finset (RPoly n)) :
    ∀ᵐ x : RealSpace n ∂volume, ∀ᶠ y in 𝓝 x, SharpLN.SmoothSA.SameSigns s x y := by
  have hh (p : RPoly n) : ∀ᵐ x : RealSpace n ∂volume, ∀ᶠ y in 𝓝 x,
      (0 < eval x p ↔ 0 < eval y p) ∧ (eval x p = 0 ↔ eval y p = 0) := by
    by_cases hp : p = 0
    · simp [hp]
    filter_upwards [polynomial_nonzero_ae p hp] with x hx
    rcases lt_or_gt_of_ne hx with hx | hx
    · filter_upwards [p.continuous_eval.continuousAt.eventually_lt continuousAt_const hx] with y hy
      exact ⟨iff_of_false hx.not_gt hy.not_gt,iff_of_false hx.ne hy.ne⟩
    · filter_upwards [continuousAt_const.eventually_lt p.continuous_eval.continuousAt hx] with y hy
      exact ⟨iff_of_true hx hy,iff_of_false hx.ne' hy.ne'⟩
  filter_upwards [eventually_all.mpr (fun p : s => hh p)] with x hx
  filter_upwards [eventually_all.mpr hx] with y hy
  exact fun p hp => hy ⟨p,hp⟩

theorem ae_avoid {S : Set (RealSpace n)} (h : SharpLN.SmoothSA.SA (· ∈ S)) (he : interior S = ∅) :
    ∀ᵐ x ∂volume, x ∉ S := by
  obtain ⟨D,s,_,_,hs⟩ := h
  filter_upwards [signs_local_ae s] with x hx hx'
  have hm : x ∈ interior S := mem_interior_iff_mem_nhds.mpr (hx.mono fun y hy => (hs x y hy).mp hx')
  rw [he] at hm
  exact hm


end SharpPeriods.Cycles
