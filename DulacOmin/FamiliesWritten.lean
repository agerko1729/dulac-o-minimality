module

public import DulacOmin.EndpointsCompact
public import DulacOmin.FamiliesComponents
public import DulacOmin.FamiliesDerivatives

@[expose] public section

/-!
# Definability of the domain and equations of a passage rule

The atom may have a box that is not itself definable. For compact
atoms we work on definable open supersets. The representative need
agree with the polynomial in jets only on the original open box.
This suffices for local uniqueness. The component theorem is an
explicit geometric hypothesis.
-/

noncomputable section
open Set Filter Topology Hilbert16 Hilbert16.Interior.Bridge
namespace DulacOmin

variable {X Y Z P : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {T : Set Atom}

theorem allowed_graph {a : Atom} (h : Allowed (defAtoms T) a) :
    ∃ W, IsOpen W ∧ a.box ⊆ W ∧ AnalyticOnNhd ℝ a.f W ∧ DefMap T W a.f := by
  induction h with
  | compact hk => exact compact_graph hk
  | exp =>
    exact ⟨univ, isOpen_univ, Subset.rfl, Atom.exponential.analytic,
      Definable.graph Atom.exponential.analytic (Code.atom Allowed.exp)⟩
  | @transfer a ha => exact ⟨_, a.openBox, Subset.rfl, a.analytic, ha⟩
  | prod _ _ ih ih' =>
    obtain ⟨U, ho, hs, ha, hd⟩ := ih
    obtain ⟨U', ho', hs', ha', hd'⟩ := ih'
    exact ⟨_, ho.prod ho', Set.prod_mono hs hs',
      fun _ hx => ((ha _ hx.1).comp analyticAt_fst).prod ((ha' _ hx.2).comp analyticAt_snd),
      hd.prod hd'⟩

theorem DefMap.jet {W : Set X} {f : X → Y} {g : X → Z}
    (hf : DefMap T W f) (ho : IsOpen W) (ha : AnalyticOnNhd ℝ f W) (hj : Jet f g) :
    DefMap T W g := by
  induction hj with
  | base => exact hf
  | next h ih => exact ih.derivative ho (fun x hx => (h.analytic ha x hx).differentiableAt)

theorem DefMap.jetPoly {W : Set X} {f : X → Y} {p : P →L[ℝ] X} {g : P → Z}
    (hf : DefMap T W f) (ho : IsOpen W) (ha : AnalyticOnNhd ℝ f W) (hj : JetPoly f p g) :
    DefMap T (p ⁻¹' W) g := by
  have hw := hf.domain.pull p
  induction hj with
  | leaf h => exact (hf.jet ho ha h).pull p
  | const c => exact (DefMap.const c).restrict hw (subset_univ _)
  | var => exact DefMap.var.restrict hw (subset_univ _)
  | add _ _ ih ih' => exact ih.add ih'
  | linear u _ ih => exact ih.apply u
  | bilin u _ _ ih ih' => exact DefMap.bilin u ih ih'

theorem poly_graph {a : Atom} {p : X →L[ℝ] a.A.X} {g : X → Y}
    (ha : Allowed (defAtoms T) a) (hg : Poly a p g) :
    ∃ (W : Set X) (F : X → Y), IsOpen W ∧ p ⁻¹' a.box ⊆ W ∧
      AnalyticOnNhd ℝ F W ∧ DefMap T W F ∧ EqOn F g (p ⁻¹' a.box) := by
  obtain ⟨U, ho, hs, ha, hd⟩ := allowed_graph ha
  obtain ⟨F, hF, he⟩ := hg
  exact ⟨_, F, ho.preimage p.continuous, preimage_mono hs, hF.analytic ha,
    hd.jetPoly ho ha hF, he⟩

theorem Definable.positiveMargins (n : ℕ) :
    Definable T {w : Fin n → ℝ | ∀ i, 0 < w i} := by
  have he : {w : Fin n → ℝ | ∀ i, 0 < w i} = ⋂ i, {w | 0 < w i} := by ext; simp
  rw [he]
  exact .finite_iInter fun i =>
    Definable.positive.pull (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)

/-- The image of the lift is an entire union of components of the
positive-margin zero locus of its defining equations. -/
theorem lift_graph (hc : ComponentTheorem T) (D : Domain X) {f : X → Y}
    (L : Lift (defAtoms T) D.U (fun x => (f x, fun i => D.g i x))) :
    DefMap T D.U f := by
  let B := L.q ⁻¹' L.a.box
  let N := Fin D.size → ℝ
  let E := L.R.X × Y × N
  obtain ⟨W, F, _, hBW, ha, hf, he⟩ :=
    poly_graph L.permit (L.poly_r.pair L.poly_F)
  let S := W ∩ F ⁻¹' {w : E | w.1 = 0 ∧ ∀ i, 0 < w.2.2 i}
  have hs : Definable T S := hf.preimage
    ((Definable.origin.pull (ContinuousLinearMap.fst ℝ L.R.X (Y × N))).inter
      ((Definable.positiveMargins D.size).pull
        ((ContinuousLinearMap.snd ℝ Y N).comp (ContinuousLinearMap.snd ℝ L.R.X (Y × N)))))
  have he' (x) (hx : x ∈ D.U) : F (L.up x) = (0, f x, fun i => D.g i x) := by
    exact (he (L.inside hx)).trans (Prod.ext (L.zero x hx) (L.output x hx))
  have hsubset : L.up '' D.U ⊆ S := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hBW (L.inside hx), ?_⟩
    change (F (L.up x)).1 = 0 ∧ ∀ i, 0 < (F (L.up x)).2.2 i
    rw [he' x hx]
    exact ⟨rfl, fun i => D.positive i x hx⟩
  have hu : ∀ x ∈ D.U, ∀ᶠ v in 𝓝 (L.up x), v ∈ S → v = L.up (L.back v) := by
    intro x hx
    have hb : IsOpen B := L.a.openBox.preimage L.q.continuous
    filter_upwards [hb.eventually_mem (L.inside hx), L.unique x hx] with v hv hv' hz
    exact hv' ((congrArg Prod.fst (he hv)).symm.trans hz.2.1)
  let m := fun i v => (F v).2.2 i
  have hm : ∀ v ∈ S, ∀ i, 0 < m i v ∧ ContinuousAt (m i) v := by
    intro v hv i
    exact ⟨hv.2.2 i, (continuous_apply i).continuousAt.comp (ha _ hv.1).continuousAt.snd.snd⟩
  have hcl := section_clopen D.isOpen (fun x hx => (L.deriv x hx).continuousAt)
    L.back.continuous L.section' hu D.complete
    (fun x hx i => congrArg (fun w : E => w.2.2 i) (he' x hx)) hm
  have hdef := hs.clopen hc hsubset hcl
  let out := fun v => (L.back v, (F v).2.1)
  have hout : DefMap T (L.up '' D.U) out :=
    ((DefMap.linear L.back).restrict hdef (subset_univ _)).pair
      (hf.snd.fst.restrict hdef (hsubset.trans inter_subset_left))
  have hm' (x) (hx : x ∈ D.U) : out (L.up x) = (x, f x) :=
    Prod.ext (L.section' x hx) (congrArg (fun w : E => w.2.1) (he' x hx))
  have hgraph : graphOn D.U f = out '' (L.up '' D.U) := by
    ext w
    constructor
    · exact fun h => ⟨L.up w.1, ⟨w.1, h.1, rfl⟩, (hm' _ h.1).trans (Prod.ext rfl h.2)⟩
    rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [hm' x hx]
    exact ⟨hx, rfl⟩
  rw [DefMap, hgraph]
  exact hout.image

/-- The equations and domain of a written datum are definable in the
original structure, even if the transfer atoms are not its generators. -/
theorem written_definable {D : Datum P X Y} (hc : ComponentTheorem T)
    (h : Written (defAtoms T) D) : Definable T D.dom.U ∧ DefMap T D.dom.U D.f := by
  obtain ⟨L⟩ := h.basic.lift
  have hf := lift_graph hc D.dom (f := D.f) L
  exact ⟨hf.domain, hf⟩

end DulacOmin
