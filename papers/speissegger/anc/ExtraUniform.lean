module
public import ExtraDomain
public import Speissegger.Coordinates
public import Speissegger.FamilyAnswer.Language
public import Speissegger.Frechet.Logic

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Extra
open Question FamilyQuestion
set_option autoImplicit false

open DulacOmin Hilbert16.Interior.Bridge

variable {A C E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : A × E → E} {D : Set (A × E)} {M : Set E} {d : E → E → ℝ} {U : Set (ℝ → ℝ)}

def Padded (L : FirstOrder.Language) [L.Structure ℝ] (V : A × E → E) (D : Set (A × E))
    (M : Set E) (d : E → E → ℝ) :=
  ∀ (C : Type) [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C],
    SurfaceQuestion.Local L (V ∘ forget (C := C)) (forget ⁻¹' D) M d

private theorem base_def {S : Set (A × ℝ × C)} (hs : Definable sourceAtoms S) :
    Definable sourceAtoms (base S) := by
  let w := DefMap.var (T := sourceAtoms) (X := (A × C) × ℝ)
  have hp := (DefMap.const 0).less w.snd
  have hb := (w.fst.fst.pair (w.snd.pair (w.snd.smul w.fst.snd))).test hs
  exact (hp.inter hb).ex.every

private theorem target_def {Y : Set ((A × C) × E)} (hy : Definable sourceAtoms Y) :
    Definable sourceAtoms (target Y) := by
  let w := DefMap.var (T := sourceAtoms) (X := ((A × ℝ × C) × E) × C)
  have ht := ((w.fst.fst.fst.pair w.snd).pair w.fst.snd).test hy
  have he := Frechet.def_eq w.fst.fst.snd.snd (w.fst.fst.snd.fst.smul w.snd)
  exact (ht.inter he).ex

private theorem cuts_def {γ : ℝ → E} {δ : ℝ} {Y : Set ((A × C) × E)} {S : Set (A × ℝ × C)}
    (hs : Definable sourceAtoms (base S))
    (hz : Definable sourceAtoms
      (SurfaceQuestion.passages (V ∘ forget) (forget ⁻¹' D) M d γ S δ (target Y))) :
    Definable sourceAtoms (cuts V D M d γ (base S) δ Y) := by
  let w := DefMap.var (T := sourceAtoms) (X := (((A × C) × E × E) × ℝ) × ℝ)
  let h := w.fst.fst.fst
  have hp := (DefMap.const 0).less w.snd
  let a := h.fst.pair (w.snd.pair (w.snd.smul h.snd))
  have hpass := ((a.pair w.fst.fst.snd).pair w.fst.snd).test hz
  let p := DefMap.var (T := sourceAtoms) (X := ((A × C) × E × E) × ℝ)
  convert (p.fst.fst.fst.test hs).inter ((hp.inter hpass).ex) using 1
  apply Set.ext
  rintro ⟨⟨⟨b,u⟩,x,y⟩,e⟩
  let R := fun H => e ∈ Ioo 0 δ ∧ ∃ T η, Segment (fun z => V (b,z)) Hᶜ (M ∩ fibre D b) η T ∧
    η 0 = x ∧ η T = y ∧ CycleQuestion.follows d γ η T e
  change (b ∈ base S ∧ R (fibre Y (b,u))) ↔ b ∈ base S ∧
    ∃ r > (0:ℝ), (b,r,r • u) ∈ S ∧ R (fibre (target Y) (b,r,r • u))
  constructor
  · rintro ⟨hb,hR⟩
    obtain ⟨r,hr,hr'⟩ := hb u
    exact ⟨hb,r,hr,hr',by rw [fibre_target hr]; exact hR⟩
  rintro ⟨hb,r,hr,_,hR⟩
  rw [fibre_target hr] at hR
  exact ⟨hb,hR⟩

/-- Use the local theorem once at the origin of the auxiliary parameter space.
    Projection along positive rays now covers the entire extra parameter space. -/
theorem uniform (hL : Interprets sourceAtoms (expanded U)) (hp : Padded (expanded U) V D M d) :
    Local (expanded U) V D M d := by
  intro P a γ hP ha hg hc hm hx hy C _ _ _
  let Q : Set (A × ℝ × C) := Prod.fst ⁻¹' P
  have hQ : Given (expanded U) Q := (names (DefMap.var.fst.test (hP.definable hL))).given
  obtain ⟨S,hS,hsub,hn,δ,hδ,hcut⟩ := hp (ℝ × C) Q (a,0,0) γ hQ ha hg hc hm
    (liftEndpoint (0,0) hx) (liftEndpoint (0,0) hy)
  obtain ⟨hB,hBP⟩ := base_near hS hsub
  have hb := base_def (hn.given.definable hL)
  refine ⟨base S,hB,hBP,names hb,δ,hδ,fun Y hY => ?_⟩
  have hy' := hY.definable hL
  have hk := (hcut (target Y) (names (target_def hy')).given).1
  have hd := cuts_def hb (hk.given.definable hL)
  let p := DefMap.var (T := sourceAtoms) (X := ((A × C) × E × E) × ℝ)
  exact ⟨names hd,names (hd.inter ((p.fst.fst.pair p.fst.snd.snd).test hy'))⟩

end Speissegger.Extra
