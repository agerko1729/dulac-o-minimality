module

public import PeriodDiagramHomology.Compare

@[expose] public section

/-!
# Naturality under maps of diagrams

This also applies to the endpoint inclusions
into a diagram over a continuous path. The
target support can be all singular simplices.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles.Chains
open scoped Classical TensorProduct

namespace SharpPeriods.Diagram.System

variable {G : Shape} {D E : System G}

theorem diff_rational (h : G.Rational) {x : D.Total} (hx : x ∈ D.rational) : D.diff x ∈ D.rational := by
  obtain ⟨u,hu,hu1⟩ := Coeff.split
  have he := D.change_rational u hu (D.diff x)
  rwa [D.change_diff u h,D.change_fixed u hx hu1] at he

namespace Supported

variable (S : D.Supported)

def Subcomplex := ∀ n i, MapsTo (boundary (D.X i) n) (S.node (n+1) i) (S.node n i)

theorem Subcomplex.total (hs : S.Subcomplex) {z : D.Total} (hz : z ∈ S.all) : D.diff z ∈ S.all :=
  fun n i => (S.node n i).add_mem ((S.node n i).smul_mem _ (hs n i (hz (n+1) i))) (S.arrows_mem (hz n) i)

theorem qComplex (hs : S.Subcomplex) (hr : G.Rational) (hc : D.Cancel) (k : ℕ) :
    S.qBoundaries k ≤ S.qCycles k := by
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨D.complex hc k ⟨_,hw.1,rfl⟩,hs.total S hw.2.1,diff_rational hr hw.2.2⟩

end Supported

namespace Morphism

variable (f : D.Morphism E) (k : ℕ)

def cycleMap : D.cycles k →ₗ[ℂ] E.cycles k where
  toFun := f.cycles k
  map_add' _ _ := Subtype.ext (map_add f.lift _ _)
  map_smul' _ _ := Subtype.ext (map_smul f.lift _ _)

def betti : D.Betti k →ₗ[ℂ] E.Betti k :=
  Classes.lift ℂ D.Total (D.cycles k) (D.boundaries k) ((E.classOf k).comp (f.cycleMap k)) fun _ hx =>
    (E.class_zero k).mpr (f.boundary hx)

theorem betti_apply (v : D.H k) : f.betti k (D.identify k v) = E.identify k (f.classes k v) := by
  obtain ⟨z,rfl⟩ := D.project_surjective k v
  rfl

theorem rational {x : D.Total} (hx : x ∈ D.rational) : f.lift x ∈ E.rational := by
  obtain ⟨u,hu,hu1⟩ := Coeff.split
  have he := E.change_rational u hu (f.lift x)
  rwa [f.change u,D.change_fixed u hx hu1] at he

variable {S : D.Supported} {T : E.Supported} (h : MapsTo f.lift S.all T.all)

def qCycleMap : S.qCycles k →ₗ[ℚ] T.qCycles k where
  toFun x := ⟨f.lift x.val,f.cycle x.2.1,h x.2.2.1,f.rational x.2.2.2⟩
  map_add' _ _ := Subtype.ext (map_add f.lift _ _)
  map_smul' _ _ := Subtype.ext (map_smul (f.lift.restrictScalars ℚ) _ _)

def qBetti : S.QBetti k →ₗ[ℚ] T.QBetti k :=
  Classes.lift ℚ D.Total (S.qCycles k) (S.qBoundaries k) ((T.qClass k).comp (f.qCycleMap k h)) (by
    rintro v ⟨w,hw,he⟩
    apply (T.q_zero k).mpr
    refine ⟨f.lift w,⟨f.grade hw.1,h hw.2.1,f.rational hw.2.2⟩,?_⟩
    exact (f.differential w).symm.trans (congrArg f.lift he))

theorem natural (x : ℂ ⊗[ℚ] (S.QBetti k)) :
    f.betti k (S.compare k x) = T.compare k (TensorProduct.map LinearMap.id (f.qBetti k h) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c z =>
    obtain ⟨v,hv⟩ := Classes.onto ℚ D.Total (S.qCycles k) (S.qBoundaries k) z
    change S.qClass k v = z at hv
    rw [← hv,S.compare_tmul,map_smul,TensorProduct.map_tmul,LinearMap.id_apply,
      show f.qBetti k h (S.qClass k v) = T.qClass k (f.qCycleMap k h v) from rfl,T.compare_tmul]
    rfl
  | add x y hx hy => simp only [map_add,hx,hy]

end Morphism

end SharpPeriods.Diagram.System

end

/-!
## Rational tame homology and evaluation of a cocycle

The comparison is complex linear and natural. The
functional on a pure tensor integrates the indicated
rational cycle and multiplies by the scalar.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.Cycles.Chains
open scoped Classical TensorProduct

namespace SharpPeriods.Diagram

variable {G : Shape} {a k N : ℕ} {B : Bundle G (RealSpace a)}
    {F : Coordinates B} {V : Set (RealSpace a)} {t : RealSpace a}

namespace Coordinates.Maps

variable (h : F.Maps V N) (ht : t ∈ V)

theorem generated : (h.support ht).Generated :=
  fun n i => ⟨Cycles.Chains.tame (F.place t i) n,h.node_eq ht n i⟩

theorem subcomplex : (h.support ht).Subcomplex := by
  intro n i x hx
  rw [h.node_eq] at hx ⊢
  exact Stokes.boundary_tame hx

end Coordinates.Maps

namespace Geometry

variable (T : Geometry B k N) (ht : t ∈ T.valid) (hr : G.Rational)

include hr in
theorem rational_complex (n : ℕ) :
    (T.maps.support ht).qBoundaries n ≤ (T.maps.support ht).qCycles n :=
  (T.maps.support ht).qComplex (T.maps.subcomplex ht) hr (T.cancel t ht) n

def complexify (n : ℕ) : ℂ ⊗[ℚ] ((T.maps.support ht).QBetti n) ≃ₗ[ℂ] (B.fiber t).Betti n :=
  (T.maps.support ht).complexification n hr (T.maps.generated ht) (T.cancel t ht) (T.shift t ht).some

def conversion (n : ℕ) : ℂ ⊗[ℚ] ((T.maps.support ht).QBetti n) ≃ (B.fiber t).H n :=
  (T.complexify ht hr n).toEquiv.trans ((B.fiber t).identify n).symm

theorem conversion_tmul {n : ℕ} (z : (T.maps.support ht).qCycles n) (c : ℂ) :
    T.conversion ht hr n (c ⊗ₜ[ℚ] (T.maps.support ht).qClass n z) =
      (B.fiber t).project n (c • (T.maps.support ht).includeCycle n z) := by
  apply ((B.fiber t).identify n).injective
  rw [System.identify_project,map_smul]
  unfold conversion
  rw [Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

include T ht in
theorem functional {ω : Forms T.coords} {v : (B.fiber t).H k → ℂ} (h : ω.Evaluates t k v) :
    ∃ f : (B.fiber t).Betti k →ₗ[ℂ] ℂ, ∀ z, f ((B.fiber t).identify k z) = v z := by
  obtain ⟨g,hg⟩ := T.linear t ht h
  have he : (B.fiber t).nullCycles k ≤ g.ker := by
    intro x hx
    have hz : (B.fiber t).project k x = (B.fiber t).project k 0 := by
      apply ((B.fiber t).class_eq k).mpr
      change x.val - 0 ∈ (B.fiber t).boundaries k
      rw [sub_zero]
      exact hx
    change g x = 0
    rw [hg,hz,← hg,map_zero]
  refine ⟨System.Classes.lift ℂ (B.fiber t).Total ((B.fiber t).cycles k) ((B.fiber t).boundaries k) g he,fun z => ?_⟩
  obtain ⟨x,rfl⟩ := (B.fiber t).project_surjective k z
  exact hg x

include hr in
theorem tensor_pairing {ω : Forms T.coords} {v : (B.fiber t).H k → ℂ} (h : ω.Evaluates t k v) :
    ∃ f : ℂ ⊗[ℚ] ((T.maps.support ht).QBetti k) →ₗ[ℂ] ℂ,
      (∀ x, f x = v (T.conversion ht hr k x)) ∧
      ∀ (z : (T.maps.support ht).qCycles k) (c : ℂ),
        f (c ⊗ₜ[ℚ] (T.maps.support ht).qClass k z) = c * (ω.cochain t).total k z.val := by
  obtain ⟨g,hg⟩ := T.functional ht h
  refine ⟨g.comp (T.complexify ht hr k).toLinearMap,?_,?_⟩
  · intro x
    rw [← hg]
    simp only [LinearMap.comp_apply,conversion,Equiv.trans_apply,Equiv.apply_symm_apply]
    rfl
  · intro z c
    change g ((T.maps.support ht).compare k _) = _
    rw [System.Supported.compare_tmul,map_smul,← System.identify_project,hg,smul_eq_mul]
    exact congrArg (c * ·) (h _ ((T.maps.all_iff ht _).mp z.2.2.1))

end Geometry

end SharpPeriods.Diagram

end

/-!
## Endpoint comparisons

The diagram over a continuous path uses ordinary
singular chains. The inclusion maps from the tame
fiber complexes preserve rational coefficients.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles.Chains
open scoped Classical TensorProduct

namespace SharpPeriods.Diagram

variable {G : Shape} {a k N : ℕ}

namespace System

variable (D : System G)

def ordinary : D.Supported := ⟨fun _ _ => supports univ,fun _ _ _ _ _ _ _ _ => mem_univ _⟩

theorem ordinary_generated : D.ordinary.Generated := fun _ _ => ⟨_,rfl⟩

def ordinary_shift : D.ordinary.Shift :=
  ⟨fun _ _ _ => 0,fun _ _ => rfl,fun _ _ _ _ _ _ => mem_univ _⟩

theorem ordinary_mem (z : D.Total) : z ∈ D.ordinary.all := fun _ _ _ _ => mem_univ _

variable {D} {E : System G} (f : D.Morphism E) (S : D.Supported) (k : ℕ)

def Morphism.onTensor : ℂ ⊗[ℚ] (S.QBetti k) →ₗ[ℚ] ℂ ⊗[ℚ] (E.ordinary.QBetti k) :=
  TensorProduct.map LinearMap.id (f.qBetti k (fun _ _ => E.ordinary_mem _))

theorem Morphism.compareTensor (x : ℂ ⊗[ℚ] (S.QBetti k)) :
    E.ordinary.compare k (f.onTensor S k x) = f.betti k (S.compare k x) :=
  (f.natural k (fun _ _ => E.ordinary_mem _) x).symm

end System

namespace Geometry

variable {B : Bundle G (RealSpace a)} (T : Geometry B k N) (hr : G.Rational)
    {y z : RealSpace a} (hy : y ∈ T.valid) (hz : z ∈ T.valid)
    (γ : Path y z) (h : B.Joint γ)

abbrev Tensor {t : RealSpace a} (ht : t ∈ T.valid) := ℂ ⊗[ℚ] ((T.maps.support ht).QBetti k)

theorem conversion_eq {t : RealSpace a} (ht : t ∈ T.valid) (x : T.Tensor ht) :
    (B.fiber t).identify k (T.conversion ht hr k x) = (T.maps.support ht).compare k x :=
  (B.fiber t).identify k |>.apply_symm_apply _

def AgreesOver (u : T.Tensor hy) (v : T.Tensor hz) :=
  (B.includeAt γ h 0 γ.source).onTensor _ k u = (B.includeAt γ h 1 γ.target).onTensor _ k v

theorem endpoint {t : RealSpace a} (ht : t ∈ T.valid) (i : unitInterval) (he : γ i = t) (u : T.Tensor ht) :
    (B.pull γ h).ordinary.compare k ((B.includeAt γ h i he).onTensor _ k u) =
      (B.pull γ h).identify k ((B.includeAt γ h i he).classes k (T.conversion ht hr k u)) := by
  rw [System.Morphism.compareTensor,← T.conversion_eq hr ht,System.Morphism.betti_apply]

theorem travels {u : T.Tensor hy} {v : T.Tensor hz} (he : T.AgreesOver hy hz γ h u v) :
    B.Travels γ k (T.conversion hy hr k u) (T.conversion hz hr k v) := by
  refine ⟨h,((B.pull γ h).identify k).injective ?_⟩
  rw [← T.endpoint hr γ h hy,← T.endpoint hr γ h hz,he]

theorem agrees_iff (hc : (B.pull γ h).Cancel) (u : T.Tensor hy) (v : T.Tensor hz) :
    T.AgreesOver hy hz γ h u v ↔ B.Travels γ k (T.conversion hy hr k u) (T.conversion hz hr k v) := by
  refine ⟨T.travels hr hy hz γ h,?_⟩
  rintro ⟨_,he⟩
  let D := B.pull γ h
  apply D.ordinary.compare_injective k hr D.ordinary_generated hc D.ordinary_shift
  change (B.pull γ h).ordinary.compare k _ = (B.pull γ h).ordinary.compare k _
  rw [T.endpoint hr γ h hy,T.endpoint hr γ h hz,he]

end Geometry

end SharpPeriods.Diagram

end

/-!
## Scalar continuation in complexified rational homology

Callers may work entirely with classes in the
complexification of rational tame homology.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes

namespace SharpPeriods.Diagram.Pairing

variable {ι : Type} {a b N : ℕ} (L : Pairing a) (T : Geometry L.bundle L.dimension N)
    (hr : L.shape.Rational) (U : Set (RealSpace (b+a))) (l : RealSpace (b+a) → ι)
    (hs : ∀ y ∈ U, suffix y ∈ T.valid) (f : RealSpace (b+a) → ℂ)

def TensorContinuation :=
  ∀ y (hy : y ∈ U), ∃ c : T.Tensor (hs y hy), ∀ z (hz : z ∈ U) (γ : Path y z),
    Allowed U l γ → ∃ (h : L.bundle.Joint (γ.map continuous_suffix)) (d : T.Tensor (hs z hz)),
      T.AgreesOver (hs y hy) (hs z hz) (γ.map continuous_suffix) h c d ∧
      L.value (suffix z) (T.conversion (hs z hz) hr L.dimension d) = f z

theorem from_tensor (h : L.TensorContinuation T hr U l hs f) : L.Continuation U l f := by
  intro y hy
  obtain ⟨c,hc⟩ := h y hy
  refine ⟨T.conversion (hs y hy) hr L.dimension c,fun z γ hγ => ?_⟩
  have hz : z ∈ U := by simpa using (hγ 1).1
  obtain ⟨hj,d,hd,hv⟩ := hc z hz γ hγ
  exact ⟨_,T.travels hr (hs y hy) (hs z hz) _ hj hd,hv⟩

theorem tensor_iff
    (hc : ∀ y z (γ : Path y z), Allowed U l γ → ∀ h, (L.bundle.pull (γ.map continuous_suffix) h).Cancel) :
    L.TensorContinuation T hr U l hs f ↔ L.Continuation U l f := by
  refine ⟨L.from_tensor T hr U l hs f,fun h y hy => ?_⟩
  obtain ⟨x,hx⟩ := h y hy
  obtain ⟨c,rfl⟩ := (T.conversion (hs y hy) hr L.dimension).surjective x
  refine ⟨c,fun z hz γ hγ => ?_⟩
  obtain ⟨v,⟨hj,hg⟩,he⟩ := hx z γ hγ
  obtain ⟨d,rfl⟩ := (T.conversion (hs z hz) hr L.dimension).surjective v
  exact ⟨hj,d,(T.agrees_iff hr _ _ _ hj (hc _ _ γ hγ hj) c d).mpr ⟨hj,hg⟩,he⟩

end SharpPeriods.Diagram.Pairing