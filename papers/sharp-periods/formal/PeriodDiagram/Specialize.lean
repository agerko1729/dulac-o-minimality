module

public import PeriodDiagram.Composition

@[expose] public section

/-!
# One total chain for a family of cycles

A simplex in a product gives a family of simplex maps
with fixed coefficients. Applying the diagram corrections
in this product makes all cancellations hold for the
whole family at once.
-/

noncomputable section

set_option autoImplicit false

open Set SharpPeriods.Cycles.Chains

namespace SharpPeriods.Diagram.System

variable {G : Shape} (D : System G) (R : Type)

def power : System G where
  X i := TopCat.of (R → D.X i)
  map i j e := ⟨fun z t => D.map i j e (z t),continuous_pi fun t => (D.map i j e).continuous.comp (continuous_apply t)⟩

def diagonal : D.Morphism (D.power R) where
  map _ := ⟨fun x _ => x,continuous_pi fun _ => continuous_id⟩
  comm _ _ _ := rfl

def eval (t : R) : (D.power R).Morphism D where
  map _ := ⟨fun z => z t,continuous_apply t⟩
  comm _ _ _ := rfl

theorem eval_diagonal (t : R) (x : D.Total) :
    (D.eval R t).lift ((D.diagonal R).lift x) = x := by
  rw [← Morphism.lift_comp]
  funext n i
  exact mapping_id _

theorem cancel_power (h : D.Cancel) : (D.power R).Cancel :=
  h.transfer (fun _ _ _ _ he => ContinuousMap.ext fun z => funext fun t => DFunLike.congr_fun he (z t))

end SharpPeriods.Diagram.System

namespace SharpPeriods.Diagram.Bundle

variable {G : Shape} {T R : Type} [TopologicalSpace R] (B : Bundle G T) {p : R → T} (h : B.Joint p)

abbrev families := (B.pull p h).power R

def correct (i : G.Node) : Set ((B.families h).X i) := {z | ∀ t, z t ∈ B.inside p t i}

def carried : (B.families h).Supported where
  node n i := supports (within (B.correct h i) n)
  arrows _ _ _ _ _ hx := apply_supported _ (by
    intro σ hσ
    rw [mapping_atom]
    exact supported_atom (fun x t => hσ x t)) hx

def homs := ∀ u i, Retraction (B.inside p u i)

variable (H : B.homs (p := p))

def motion : (B.families h).Retracts (B.carried h) where
  locus := B.correct h
  supported _ _ := rfl
  hom i :=
    { hom := ⟨fun x t => (H t i).hom (x.1,x.2 t),continuous_pi fun t =>
        (H t i).hom.continuous.comp (continuous_fst.prodMk ((continuous_apply t).comp continuous_snd))⟩
      start _ t := (H t i).start _
      finish _ := funext fun t => (H t i).finish _
      stay s _ hx t := (H t i).stay s _ (hx t) }

def into (u : R) : (B.fiber (p u)).Morphism (B.pull p h) := B.includeAt p h u rfl

def retracts (u : R) : (B.pull p h).Retracts (B.into h u).image where
  locus := B.inside p u
  supported n i := by
    change (mapping (B.land p u rfl i) n).range = _
    rw [embedded_range _ (B.land_embedding p u rfl i),B.range_land]
    rfl
  hom := H u

include H in
theorem iso (hc : (B.pull p h).Cancel) (u : R) (k : ℕ) :
    Function.Bijective ((B.into h u).classes k) :=
  (B.into h u).iso _ hc (B.include_inj p h u rfl) (B.retracts h H u).shift

def start (u : R) : (B.fiber (p u)).Morphism (B.families h) :=
  ((B.pull p h).diagonal R).comp (B.into h u)

theorem eval_start (u v : R) (x : (B.fiber (p u)).Total) :
    ((B.pull p h).eval R v).lift ((B.start h u).lift x) = (B.into h u).lift x := by
  rw [start,System.Morphism.lift_comp,System.eval_diagonal]

def move (k : ℕ) {u : R} (x : (B.fiber (p u)).Total) : (B.families h).Total :=
  (B.motion h H).shift.move ((B.start h u).lift x) (k+1)

theorem moved (hc : (B.pull p h).Cancel) {k : ℕ} {u : R} {x : (B.fiber (p u)).Total}
    (hx : x ∈ (B.fiber (p u)).cycles k) :
    B.move h H k x ∈ (B.families h).cycles k ∧ B.move h H k x ∈ (B.carried h).all ∧
    ∀ v, (B.pull p h).same k ((B.into h u).lift x) (((B.pull p h).eval R v).lift (B.move h H k x)) := by
  have ht := (B.start h u).cycle hx
  have he := (B.motion h H).shift.same ht.1 (k+1)
  have hd : (B.families h).diff ((B.start h u).lift x) ∈ (B.carried h).all := by
    rw [show (B.families h).diff _ = 0 from ht.2]
    exact (B.carried h).all.zero_mem
  have hw := (B.pull p h).cancel_power R hc
  refine ⟨he.symm.cycle hw ht,(B.motion h H).shift.result hw ht.1 hd,fun v => ?_⟩
  rw [← B.eval_start h u v x]
  exact ((B.pull p h).eval R v).same he

end SharpPeriods.Diagram.Bundle

end

/-!
## Specializing a family in a fiber

Only simplices lying in the prescribed fibers for every
parameter are used. Specialization commutes with their
inclusion in the total diagram.
-/

noncomputable section

set_option autoImplicit false

open Set SharpPeriods.Cycles.Chains
open scoped Classical

namespace SharpPeriods.Diagram.Bundle

variable {G : Shape} {T R : Type} [TopologicalSpace R] (B : Bundle G T) {p : R → T} (h : B.Joint p)
    (u : R) {n : ℕ} {i : G.Node}

theorem slice_mem (σ : Simp ((B.families h).X i) n) (hσ : σ ∈ within (B.correct h i) n) :
    ∀ x : Delta n, (σ x u).val.2 ∈ B.locus i (p u) := by
  intro x
  have hu : (σ x u).val.1 = u := hσ x u
  exact (congrArg (fun t => (σ x u).val.2 ∈ B.locus i (p t)) hu).mp (σ x u).property

def slice (σ : Simp ((B.families h).X i) n) (hσ : σ ∈ within (B.correct h i) n) :
    Simp ((B.fiber (p u)).X i) n where
  toFun x := ⟨(σ x u).val.2,B.slice_mem h u σ hσ x⟩
  continuous_toFun := ((continuous_snd.comp continuous_subtype_val).comp
    ((continuous_apply u).comp σ.continuous)).subtype_mk _

theorem into_slice (σ : Simp ((B.families h).X i) n) (hσ : σ ∈ within (B.correct h i) n) :
    ((B.into h u).map i).comp (B.slice h u σ hσ) = (((B.pull p h).eval R u).map i).comp σ :=
  ContinuousMap.ext fun x => Subtype.ext (Prod.ext (hσ x u).symm rfl)

def sliceMap (n : ℕ) (i : G.Node) : Chain ((B.families h).X i) n →ₗ[ℂ] Chain ((B.fiber (p u)).X i) n :=
  extend fun σ => if hσ : σ ∈ within (B.correct h i) n then atom (B.slice h u σ hσ) else 0

theorem slice_atom (σ : Simp ((B.families h).X i) n) (hσ : σ ∈ within (B.correct h i) n) :
    B.sliceMap h u n i (atom σ) = atom (B.slice h u σ hσ) := by rw [sliceMap,extend_atom,dite_eq_left hσ]

def restrict (x : (B.families h).Total) : (B.fiber (p u)).Total :=
  fun n i => B.sliceMap h u n i (x n i)

theorem include_restrict {x : (B.families h).Total} (hx : x ∈ (B.carried h).all) :
    (B.into h u).lift (B.restrict h u x) = ((B.pull p h).eval R u).lift x := by
  funext n i
  refine supported_ext (f := (mapping ((B.into h u).map i) n).comp (B.sliceMap h u n i))
    (g := mapping (((B.pull p h).eval R u).map i) n) (fun σ hσ => ?_) (hx n i)
  rw [LinearMap.comp_apply,B.slice_atom h u σ hσ,mapping_atom,mapping_atom,B.into_slice h u σ hσ]

theorem restrict_cycle {k : ℕ} {x : (B.families h).Total} (hx : x ∈ (B.carried h).all)
    (hc : x ∈ (B.families h).cycles k) : B.restrict h u x ∈ (B.fiber (p u)).cycles k := by
  apply (B.into h u).cycle_of (B.include_inj _ h u rfl)
  rw [B.include_restrict h u hx]
  exact ((B.pull p h).eval R u).cycle hc

variable (H : B.homs (p := p)) (hc : (B.pull p h).Cancel) {k : ℕ}

def movedCycle (x : (B.fiber (p u)).cycles k) (v : R) : (B.fiber (p v)).cycles k :=
  ⟨B.restrict h v (B.move h H k x.val),B.restrict_cycle h v (B.moved h H hc x.2).2.1 (B.moved h H hc x.2).1⟩

theorem moved_class (x : (B.fiber (p u)).cycles k) (v : R) :
    (B.into h u).classes k ((B.fiber (p u)).project k x) =
    (B.into h v).classes k ((B.fiber (p v)).project k (B.movedCycle h u H hc x v)) := by
  rw [System.Morphism.on_class,System.Morphism.on_class,System.class_eq]
  change (B.pull p h).same k _ ((B.into h v).lift (B.restrict h v (B.move h H k x.val)))
  rw [B.include_restrict h v (B.moved h H hc x.2).2.1]
  exact (B.moved h H hc x.2).2.2 v

theorem moved_unique (x : (B.fiber (p u)).cycles k) (v : R) (d : (B.fiber (p v)).H k)
    (ht : (B.into h u).classes k ((B.fiber (p u)).project k x) = (B.into h v).classes k d) :
    (B.fiber (p v)).project k (B.movedCycle h u H hc x v) = d :=
  (B.iso h H hc v k).1 ((B.moved_class h u H hc x v).symm.trans ht)

end SharpPeriods.Diagram.Bundle