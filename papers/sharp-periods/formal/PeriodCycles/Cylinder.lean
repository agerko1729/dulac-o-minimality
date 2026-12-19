module

public import PeriodCycles.Equivalence

@[expose] public section

/-!
# Homotopy invariance for pairs

Both endpoint inclusions into the cylinder have the same
map on relative homology, since projection induces an
isomorphism on relative homology.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open CategoryTheory Set unitInterval

namespace Transport

variable (X : TopCat.{0})

abbrev cyl := TopCat.of (I × X)

def firstEnd (i : I) : X ⟶ cyl X := TopCat.ofHom ⟨fun x => (i,x),continuous_const.prodMk continuous_id⟩

def forgetTime : cyl X ⟶ X := TopCat.ofHom ⟨Prod.snd,continuous_snd⟩

def contractTime : TopCat.Homotopy (forgetTime X ≫ firstEnd X 0) (𝟙 _) where
  toFun z := (z.1*z.2.1,z.2.2)
  continuous_toFun := by
    change Continuous (fun z : I × I × X => (z.1*z.2.1,z.2.2))
    refine Continuous.prodMk ?_ (continuous_snd.comp continuous_snd)
    apply continuous_induced_rng.mpr
    change Continuous (fun z : I × I × X => (z.1 : ℝ)*(z.2.1 : ℝ))
    fun_prop
  map_zero_left x := by change (0*x.1,x.2) = (0,x.2); rw [zero_mul]
  map_one_left x := by change (1*x.1,x.2) = x; rw [one_mul]

theorem forgetTime_quasiIso : QuasiIso (absolute.map (forgetTime X)) :=
  absolute_iso _ (firstEnd X 0) (contractTime X) (TopCat.Homotopy.refl _)

variable (P : TopPair.{0})

abbrev cylinder := TopPair.of
  (TopCat.ofHom ⟨Prod.map (id : I → I) (P.hom : P.left → P.right),
    continuous_id.prodMap P.hom.hom.continuous⟩)
  (Topology.IsEmbedding.id.prodMap (TopPair.isEmbedding_map P))

def proj : cylinder P ⟶ P :=
  TopPair.ofHom (forgetTime _) (forgetTime _) (by ext; rfl)

def endpoint (i : I) : P ⟶ cylinder P :=
  TopPair.ofHom (firstEnd _ i) (firstEnd _ i) (by ext; rfl)

theorem endpoint_proj (i : I) : endpoint P i ≫ proj P = 𝟙 P := by apply pair_ext; ext; rfl

theorem proj_iso (n : ℕ) : IsIso ((singular n).map (proj P)) :=
  pair_iso (proj P) n (forgetTime_quasiIso _) (forgetTime_quasiIso _)

theorem endpoint_eq (n : ℕ) (i j : I) :
    (singular n).map (endpoint P i) = (singular n).map (endpoint P j) := by
  have := proj_iso P n
  apply (cancel_mono ((singular n).map (proj P))).mp
  simp only [← Functor.map_comp,endpoint_proj]

variable {P} {Q : TopPair.{0}} {f g : P ⟶ Q}

def ofHomotopy (H : TopPair.Homotopy f g) : cylinder P ⟶ Q :=
  TopPair.ofHom (TopCat.ofHom H.fst.toContinuousMap) (TopCat.ofHom H.snd.toContinuousMap)
    (by ext z; exact (H.w_apply' z.2 z.1).symm)

theorem homotopy (n : ℕ) (H : TopPair.Homotopy f g) :
    (singular n).map f = (singular n).map g := by
  have he : endpoint P 0 ≫ ofHomotopy H = f := by apply pair_ext; ext x; exact H.fst.map_zero_left x
  have he' : endpoint P 1 ≫ ofHomotopy H = g := by apply pair_ext; ext x; exact H.fst.map_one_left x
  conv_lhs => rw [← he,Functor.map_comp]
  conv_rhs => rw [← he',Functor.map_comp]
  rw [endpoint_eq P n 0 1]

end Transport

end SharpPeriods.Cycles
