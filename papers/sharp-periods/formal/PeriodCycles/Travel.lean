module

public import PeriodCycles.Cylinder
public import PeriodCycles.Path

@[expose] public section

/-!
# Existence and uniqueness of transport on a product

A jointly continuous trivialization gives a map from
the cylinder of the model to the pair over the path.
Relative homotopy invariance supplies the other direction
of the comparison of endpoint classes.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open CategoryTheory Set unitInterval

namespace Transport

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}

def cylinderMap (g : C(I × X,Y)) (hg : ∀ i x, x ∈ A → g (i,x) ∈ B) :
    cylinder (pair A) ⟶ pair B := by
  let k : C(I × ↥A,↥B) := ⟨fun z => ⟨g (z.1,z.2.val),hg _ _ z.2.property⟩,
    (g.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  exact TopPair.ofHom (TopCat.ofHom g) (TopCat.ofHom k) (by ext; rfl)

theorem relative_homotopy (n : ℕ) (g : C(I × X,Y)) (hg : ∀ i x, x ∈ A → g (i,x) ∈ B)
    (f₀ f₁ : pair A ⟶ pair B) (h₀ : ∀ x, g (0,x) = f₀.hom.right x)
    (h₁ : ∀ x, g (1,x) = f₁.hom.right x) : (singular n).map f₀ = (singular n).map f₁ := by
  have h : endpoint (pair A) 0 ≫ cylinderMap g hg = f₀ := by apply pair_ext; ext x; exact h₀ x
  have k : endpoint (pair A) 1 ≫ cylinderMap g hg = f₁ := by apply pair_ext; ext x; exact h₁ x
  rw [← h,← k,Functor.map_comp,Functor.map_comp,endpoint_eq _ n 0 1]

namespace Product

variable {T : Type} [TopologicalSpace T] {B : Bundle T X} {U : Set T} (P : Product B U)

def Joint : Prop :=
  Continuous (fun z : ↥U × P.Model => (P.iso z.1.val z.1.property z.2).val)

variable {s t : T} (γ : Path s t) (hγ : ∀ i, γ i ∈ U) (hP : P.Joint)

def cylinderLift : cylinder P.model ⟶ B.pull γ := by
  let p : C(I,↥U) := ⟨fun i => ⟨γ i,hγ i⟩,γ.continuous.subtype_mk _⟩
  let g : C(I × P.Model,B.along γ) :=
    ⟨fun z => ⟨(z.1,(P.iso _ (hγ z.1) z.2).val),(P.iso _ (hγ z.1) z.2).property⟩,
      (continuous_fst.prodMk (hP.comp ((p.continuous.comp continuous_fst).prodMk continuous_snd))).subtype_mk _⟩
  exact cylinderMap g (fun i x hx => (P.preserves _ (hγ i) x).mp hx)

theorem lift_endpoint (i : I) {u : T} (he : γ i = u) (hu : u ∈ U) :
    Transport.endpoint P.model i ≫ P.cylinderLift γ hγ hP =
      (P.pairIso u hu).hom ≫ B.includeAt γ i he := by
  subst u
  apply pair_ext
  ext x
  rfl

include hγ hP in
theorem transport (n : ℕ) (hs : s ∈ U) (ht : t ∈ U) (c : (singular n).obj P.model) :
    B.Travels γ (singular n) ((singular n).map (P.pairIso s hs).hom c)
      ((singular n).map (P.pairIso t ht).hom c) := by
  have h : (singular n).map ((P.pairIso s hs).hom ≫ B.includeAt γ 0 γ.source) =
      (singular n).map ((P.pairIso t ht).hom ≫ B.includeAt γ 1 γ.target) := by
    rw [← P.lift_endpoint γ hγ hP 0 γ.source hs,← P.lift_endpoint γ hγ hP 1 γ.target ht,
      Functor.map_comp,Functor.map_comp,endpoint_eq _ n 0 1]
  rw [Functor.map_comp,Functor.map_comp] at h
  exact ConcreteCategory.congr_hom h c

include hγ hP in
theorem unique_transport (n : ℕ) (c : (singular n).obj (B.fiber s)) :
    ∃! d, B.Travels γ (singular n) c d := by
  have hs : s ∈ U := by simpa using hγ 0
  have ht : t ∈ U := by simpa using hγ 1
  let e := (singular n).map (P.pairIso s hs).inv c
  refine ⟨(singular n).map (P.pairIso t ht).hom e,?_,fun _ hd => P.endpoint γ hγ hs ht hd⟩
  have h := P.transport γ hγ hP n hs ht e
  have he : (singular n).map (P.pairIso s hs).hom e = c :=
    ((singular n).mapIso (P.pairIso s hs)).inv_hom_id_apply c
  rwa [he] at h

end Product

end Transport

end SharpPeriods.Cycles
