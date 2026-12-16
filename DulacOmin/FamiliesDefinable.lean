module

public import DulacOmin.Language

@[expose] public section

/-!
# Calculus of graphs on arbitrary domains

All projections and changes of variables used below are linear.
In particular, composition does not extend either map by zero.
-/

noncomputable section
open Set Hilbert16 Hilbert16.Interior.Bridge
namespace DulacOmin

variable {X Y Z V : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

def DefMap (T : Set Atom) (U : Set X) (f : X → Y) : Prop :=
  Definable T (graphOn U f)

/-- Only the graph on the atom's prescribed box is required. -/
def defAtoms (T : Set Atom) : Set Atom := {a | DefMap T a.box a.f}

namespace Definable

variable {T : Set Atom}

theorem finite_iUnion {ι : Type} [Finite ι] {U : ι → Set X}
    (h : ∀ i, Definable T (U i)) : Definable T (⋃ i, U i) := by
  classical
  let _ := Fintype.ofFinite ι
  have hf (s : Finset ι) : Definable T (⋃ i ∈ s, U i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (Definable.empty (T := T) (X := X))
    | insert i s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (h i).union ih
  simpa using hf Finset.univ

theorem finite_iInter {ι : Type} [Finite ι] {U : ι → Set X}
    (h : ∀ i, Definable T (U i)) : Definable T (⋂ i, U i) := by
  simpa only [Set.compl_iUnion, compl_compl] using (finite_iUnion fun i => (h i).compl).compl

theorem positive : Definable T (Ioi (0 : ℝ)) := by
  rw [← Real.range_exp]
  exact .range (fun _ _ => analyticAt_id.rexp') (Code.atom Allowed.exp)

theorem origin : Definable T ({0} : Set X) :=
  .zeros (fun _ _ => analyticAt_id) Code.var

theorem imp {P Q : X → Prop} (hp : Definable T {x | P x}) (hq : Definable T {x | Q x}) :
    Definable T {x | P x → Q x} := by
  have he : {x | P x → Q x} = {x | P x}ᶜ ∪ {x | Q x} := by
    ext x
    exact imp_iff_not_or
  rw [he]
  exact hp.compl.union hq

theorem ex {P : X × Y → Prop} (hp : Definable T {w | P w}) :
    Definable T {x | ∃ y, P (x, y)} := by
  let p := ContinuousLinearMap.fst ℝ X Y
  have he : {x | ∃ y, P (x, y)} = p '' {w | P w} := by
    ext x
    constructor
    · rintro ⟨y, h⟩
      exact ⟨(x, y), h, rfl⟩
    rintro ⟨w, h, rfl⟩
    exact ⟨w.2, h⟩
  rw [he]
  exact hp.image p

theorem every {P : X × Y → Prop} (hp : Definable T {w | P w}) :
    Definable T {x | ∀ y, P (x, y)} := by
  have hn : Definable T {w | ¬ P w} := hp.compl
  have he : {x | ∀ y, P (x, y)} = {x | ∃ y, ¬ P (x, y)}ᶜ := by ext; simp
  rw [he]
  exact hn.ex.compl

end Definable

namespace DefMap

variable {T : Set Atom} {U W : Set X} {S : Set Y} {f : X → Y}

theorem graph (hf : DefMap T U f) : Definable T (graphOn U f) := hf

theorem domain (hf : DefMap T U f) : Definable T U := by
  let p := ContinuousLinearMap.fst ℝ X Y
  have he : p '' graphOn U f = U := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw.1
    exact fun hx => ⟨(x, f x), ⟨hx, rfl⟩, rfl⟩
  rw [← he]
  exact hf.graph.image p

theorem image (hf : DefMap T U f) : Definable T (f '' U) := by
  let p := ContinuousLinearMap.snd ℝ X Y
  have he : p '' graphOn U f = f '' U := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.1, hw.1, hw.2⟩
    rintro ⟨x, hx, rfl⟩
    exact ⟨(x, f x), ⟨hx, rfl⟩, rfl⟩
  rw [← he]
  exact hf.graph.image p

theorem preimage (hf : DefMap T U f) (hs : Definable T S) :
    Definable T (U ∩ f ⁻¹' S) := by
  let p := ContinuousLinearMap.fst ℝ X Y
  let q := ContinuousLinearMap.snd ℝ X Y
  have he : p '' (graphOn U f ∩ q ⁻¹' S) = U ∩ f ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨w, ⟨hw, hy⟩, rfl⟩
      exact ⟨hw.1, show f w.1 ∈ S from hw.2.symm ▸ hy⟩
    exact fun hx => ⟨(x, f x), ⟨⟨hx.1, rfl⟩, hx.2⟩, rfl⟩
  rw [← he]
  exact (hf.graph.inter (hs.pull q)).image p

theorem test (hf : DefMap T univ f) (hs : Definable T S) :
    Definable T {x | f x ∈ S} := by
  change Definable T (f ⁻¹' S)
  simpa only [univ_inter] using hf.preimage hs

theorem restrict (hf : DefMap T U f) (hw : Definable T W) (hs : W ⊆ U) :
    DefMap T W f := by
  let p := ContinuousLinearMap.fst ℝ X Y
  have he : graphOn W f = graphOn U f ∩ p ⁻¹' W := by
    ext w
    exact ⟨fun h => ⟨⟨hs h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  rw [DefMap, he]
  exact hf.graph.inter (hw.pull p)

theorem congr (hf : DefMap T U f) {g : X → Y} (he : EqOn f g U) :
    DefMap T U g := by
  have h : graphOn U f = graphOn U g := by
    ext w
    exact ⟨fun h => ⟨h.1, (he h.1).symm.trans h.2⟩, fun h => ⟨h.1, (he h.1).trans h.2⟩⟩
  rw [DefMap, ← h]
  exact hf

theorem comp {g : Y → Z} (hg : DefMap T S g) (hf : DefMap T U f)
    (hs : MapsTo f U S) : DefMap T U (fun x => g (f x)) := by
  let p := ContinuousLinearMap.fst ℝ X (Y × Z)
  let q := ContinuousLinearMap.snd ℝ X (Y × Z)
  let xy := p.prod ((ContinuousLinearMap.fst ℝ Y Z).comp q)
  let xz := p.prod ((ContinuousLinearMap.snd ℝ Y Z).comp q)
  have he : graphOn U (fun x => g (f x)) = xz '' (xy ⁻¹' graphOn U f ∩ q ⁻¹' graphOn S g) := by
    ext w
    constructor
    · exact fun h => ⟨(w.1, f w.1, w.2), ⟨⟨h.1, rfl⟩, ⟨hs h.1, h.2⟩⟩, rfl⟩
    rintro ⟨v, ⟨hf', hg'⟩, rfl⟩
    exact ⟨hf'.1, (congrArg g hf'.2).trans hg'.2⟩
  rw [DefMap, he]
  exact ((hf.graph.pull xy).inter (hg.graph.pull q)).image xz

theorem map (hf : DefMap T U f) {g : Y → Z} (hg : DefMap T univ g) :
    DefMap T U (fun x => g (f x)) := hg.comp hf (fun _ _ => mem_univ _)

theorem pair (hf : DefMap T U f) {g : X → Z} (hg : DefMap T U g) :
    DefMap T U (fun x => (f x, g x)) := by
  let p := ContinuousLinearMap.fst ℝ X (Y × Z)
  let q := ContinuousLinearMap.snd ℝ X (Y × Z)
  let xy := p.prod ((ContinuousLinearMap.fst ℝ Y Z).comp q)
  let xz := p.prod ((ContinuousLinearMap.snd ℝ Y Z).comp q)
  have he : graphOn U (fun x => (f x, g x)) = xy ⁻¹' graphOn U f ∩ xz ⁻¹' graphOn U g := by
    ext w
    exact ⟨fun h => ⟨⟨h.1, congrArg Prod.fst h.2⟩, ⟨h.1, congrArg Prod.snd h.2⟩⟩,
      fun h => ⟨h.1.1, Prod.ext h.1.2 h.2.2⟩⟩
  rw [DefMap, he]
  exact (hf.graph.pull xy).inter (hg.graph.pull xz)

theorem linear (p : X →L[ℝ] Y) : DefMap T univ p :=
  Definable.graph (fun x _ => p.analyticAt x) (Code.linear p)

theorem var : DefMap T (univ : Set X) id := linear (ContinuousLinearMap.id ℝ X)

theorem pull (hf : DefMap T U f) (p : Z →L[ℝ] X) :
    DefMap T (p ⁻¹' U) (fun z => f (p z)) :=
  hf.comp ((linear p).restrict (hf.domain.pull p) (subset_univ _)) (fun _ hz => hz)

theorem prod (hf : DefMap T U f) {W : Set Z} {g : Z → V} (hg : DefMap T W g) :
    DefMap T (U ×ˢ W) (fun z => (f z.1, g z.2)) := by
  let p := ContinuousLinearMap.fst ℝ X Z
  let q := ContinuousLinearMap.snd ℝ X Z
  have h : Definable T (U ×ˢ W) := (hf.domain.pull p).inter (hg.domain.pull q)
  exact ((hf.pull p).restrict h (fun _ hx => hx.1)).pair
    ((hg.pull q).restrict h (fun _ hx => hx.2))

theorem const (y : Y) : DefMap T (univ : Set X) (fun _ => y) :=
  Definable.graph (fun _ _ => analyticAt_const) (Code.const y)

theorem apply (hf : DefMap T U f) (p : Y →L[ℝ] Z) : DefMap T U (fun x => p (f x)) :=
  hf.map (linear p)

theorem fst {f : X → Y × Z} (hf : DefMap T U f) : DefMap T U (fun x => (f x).1) :=
  hf.apply (ContinuousLinearMap.fst ℝ _ _)

theorem snd {f : X → Y × Z} (hf : DefMap T U f) : DefMap T U (fun x => (f x).2) :=
  hf.apply (ContinuousLinearMap.snd ℝ _ _)

theorem add {g : X → Y} (hf : DefMap T U f) (hg : DefMap T U g) :
    DefMap T U (fun x => f x + g x) :=
  (hf.pair hg).apply (ContinuousLinearMap.fst ℝ Y Y + ContinuousLinearMap.snd ℝ Y Y)

theorem sub {g : X → Y} (hf : DefMap T U f) (hg : DefMap T U g) :
    DefMap T U (fun x => f x - g x) :=
  (hf.pair hg).apply (ContinuousLinearMap.fst ℝ Y Y - ContinuousLinearMap.snd ℝ Y Y)

theorem bilin (p : Y →L[ℝ] Z →L[ℝ] V) (hf : DefMap T U f) {g : X → Z} (hg : DefMap T U g) :
    DefMap T U (fun x => p (f x) (g x)) :=
  (hf.pair hg).map (g := fun y : Y × Z => p y.1 y.2)
    (Definable.graph (fun _ _ => analytic_bilin p analyticAt_fst analyticAt_snd)
      (Code.bilin p Code.first Code.second))

theorem smul {g : X → ℝ} (hg : DefMap T U g) (hf : DefMap T U f) :
    DefMap T U (fun x => g x • f x) :=
  hg.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hf

theorem eval {g : X → Y →L[ℝ] Z} (hg : DefMap T U g) (hf : DefMap T U f) :
    DefMap T U (fun x => g x (f x)) :=
  hg.bilin (ContinuousLinearMap.id ℝ (Y →L[ℝ] Z)) hf

theorem quad (hf : DefMap T U f) : DefMap T U (fun x => Domain.quad (f x)) :=
  hf.map (Definable.graph (fun y _ => Domain.analytic_quad y) Code.var.quad)

theorem less {f g : X → ℝ} (hf : DefMap T univ f) (hg : DefMap T univ g) :
    Definable T {x | f x < g x} := by
  have h := (hg.sub hf).test Definable.positive
  simpa only [mem_Ioi, sub_pos] using h

end DefMap

theorem mem_closure_quad {S : Set X} {x : X} :
    x ∈ closure S ↔ ∀ ε : ℝ, 0 < ε → ∃ y ∈ S, Domain.quad (x - y) < ε * ε := by
  let e := Domain.coords X
  have hm : x ∈ closure S ↔ e x ∈ closure (e '' S) := by
    have hc : e '' closure S = closure (e '' S) := e.toHomeomorph.image_closure S
    rw [← hc]
    constructor
    · intro h
      exact ⟨x, h, rfl⟩
    rintro ⟨y, hy, he⟩
    exact e.injective he ▸ hy
  have hd (y : X) (ε : ℝ) (hε : 0 < ε) :
      Domain.quad (x - y) < ε * ε ↔ dist (e x) (e y) < ε := by
    rw [Domain.quad, map_sub, ← pow_two, dist_eq_norm, sq_lt_sq₀ (norm_nonneg _) hε.le]
  rw [hm, Metric.mem_closure_iff]
  constructor
  · intro h ε hε
    obtain ⟨_, ⟨y, hy, rfl⟩, hh⟩ := h ε hε
    exact ⟨y, hy, (hd y ε hε).mpr hh⟩
  intro h ε hε
  obtain ⟨y, hy, hh⟩ := h ε hε
  exact ⟨e y, ⟨y, hy, rfl⟩, (hd y ε hε).mp hh⟩

theorem Definable.closure {T : Set Atom} {S : Set X} (hs : Definable T S) :
    Definable T (closure S) := by
  let k := DefMap.var (T := T) (X := (X × ℝ) × X)
  have h := ((k.snd.test hs).inter
    ((k.fst.fst.sub k.snd).quad.less (k.fst.snd.smul k.fst.snd))).ex
  have h' := ((Definable.positive.pull (ContinuousLinearMap.snd ℝ X ℝ)).imp h).every
  have he : _root_.closure S = {x | ∀ ε : ℝ, 0 < ε → ∃ y ∈ S, Domain.quad (x - y) < ε * ε} :=
    Set.ext fun _ => mem_closure_quad
  rw [he]
  exact h'

end DulacOmin
