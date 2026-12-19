module

public import PeriodCyclic.Algebraic
public import PeriodCyclic.Generators

@[expose] public section

/-!
# Period graphs with both real coordinates
-/

namespace SharpPeriods.Cyclic

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Keeping both coordinates of the actual complex period
-/

section Both

open SharpLN.LN SharpLN.Filtration Boxes Cycles Volumes
open Converse (Def Included)

namespace Data

variable {k n d : ℕ} (S : Data k n d)

def both : Branch k k 2 S.cost 0 :=
  { S.presentation with coordinates := le_rfl, out := coord }

theorem both_given : Stokes.Given S.both := S.given

theorem im_zero {t : RealSpace k} (ht : t ∈ S.good) : (S.integral t).im = 0 := by
  rw [S.integral_eq ht]; rfl

theorem both_eq : S.both.graph = Volumes.graph S.periodGraph (fun _ => 0) := by
  ext x
  have hx : initial x = Fin.init (Fin.init x) := rfl
  have hy : suffix x 0 = Fin.init x (Fin.last k) := by rw [suffix_apply]; rfl
  have hz : suffix x 1 = x (Fin.last (k+1)) := by rw [suffix_apply]; rfl
  change (∃ y, Fin.append (initial x) y ∈ S.diagonal ∧
    suffix x = fun i => coord i (S.integral (suffix (Fin.append (initial x) y)))) ↔ _
  simp only [diagonal,mem_ofPred_eq,initial_append,suffix_append,hx,periodGraph,Volumes.graph,realPeriod]
  constructor
  · rintro ⟨y,⟨rfl,ht⟩,he⟩
    exact ⟨⟨ht,hy.symm.trans (congrFun he 0)⟩,(hz.symm.trans (congrFun he 1)).trans (S.im_zero ht)⟩
  · rintro ⟨⟨ht,he⟩,h⟩
    refine ⟨_,⟨rfl,ht⟩,?_⟩
    funext i
    fin_cases i
    · exact hy.trans he
    · exact (hz.trans h).trans (S.im_zero ht).symm

theorem both_iff (L : Assignment) : Def L S.both.graph ↔ Def L S.periodGraph := by
  rw [both_eq]
  refine ⟨Def.graph_domain,fun h => ?_⟩
  have hz : Def L {z | z (Fin.last (k+1)) = 0} := by simpa using Def.zero L (MvPolynomial.X (Fin.last (k+1)))
  exact (h.copy (Copy.init _)).inter hz

end Data

inductive AbsoluteComplex : DataClass
  | mk {k n d : ℕ} (S : Data k n d) (hn : 0 < n) : AbsoluteComplex S.both

theorem AbsoluteComplex.given {b a m N r : ℕ} {Z : Branch b a m N r} (h : AbsoluteComplex Z) : Stokes.Given Z := by
  cases h with | mk S _ => exact S.both_given

theorem complex_language (K : ℕ → ℕ) (L : Assignment) :
    Included (Periods AbsoluteComplex K) L ↔ Converse.Integrals L := by
  constructor
  · intro h
    apply (equivalent L).mp
    apply (projective_iff L).mp
    intro k n d hn S
    exact (S.both_iff L).mp (h.atom (Periods.graph S.both (AbsoluteComplex.mk S hn)))
  · exact fun h => Converse.periods_included K (fun _ _ _ _ _ _ hz => h.embedded hz.given.embedded)

theorem complex_sets (K H : ℕ → ℕ) (m : ℕ) (X : Set (RealSpace m)) :
    Def (Periods AbsoluteComplex K) X ↔ Def (Templates.Integrals H) X := by
  have g : Converse.Integrals (Periods AbsoluteComplex K) := (complex_language K _).mp (fun _ _ h => h)
  have h : Converse.Integrals (Templates.Integrals H) := Converse.Included.integrals (K := H) (fun _ _ h => h)
  exact ⟨(complex_language K _).mpr h _ _,g.include_templates H _ _⟩

theorem complex_between {C : DataClass} (K : ℕ → ℕ) (L : Assignment)
    (lo : ∀ b a m N r (Z : Branch b a m N r), AbsoluteComplex Z → C Z)
    (hi : Converse.Integrals L → ∀ b a m N r (Z : Branch b a m N r), C Z → Def L Z.graph) :
    Included (Periods C K) L ↔ Converse.Integrals L :=
  ⟨fun h => (complex_language K L).mp
    (Converse.periods_included K (fun _ _ _ _ _ Z hz => h.atom (Periods.graph Z (lo _ _ _ _ _ Z hz)))),
    fun h => Converse.periods_included K (hi h)⟩

end Both

/-!
## Definability by absolute periods of smooth projective hypersurfaces
-/

section Claims

open SharpLN.LN SharpLN.Filtration Boxes Cycles Volumes
open Converse (Def Included)

variable {k n d : ℕ}

namespace Data

variable (S : Data k n d)

/-- Geometric and homological content of every generator.
Projective points use the Hermitian real embedding, and the
regular relative form is specified on homogeneous tangent frames. -/
structure Certificate : Prop where
  homogeneous : S.equation.IsHomogeneous (2*pole n d)
  proper : ∀ K : Set (Vec k), IsCompact K →
    IsCompact {z : Vec k × Ambient n | z.1 ∈ K ∧ z.2 ∈ (S.complexFiber z.1).locus}
  charts : ∀ t (x : Ambient n), x ∈ (S.complexFiber t).locus →
    ∃ i, col i x i ≠ 0 ∧ S.chart i t (normal i x) = 0 ∧ project (normal i x) = x
  smooth : ∀ t ∈ S.principal, ∀ i u, S.chart i t u = 0 → Function.Surjective (fderiv ℂ (S.chart i t) u)
  patches : ∀ t ∈ S.principal, ∀ u ∈ (S.complexFiber t).cone, u ≠ 0 → ∃ j, specialize t u (S.edgePoly j) ≠ 0
  regular : ∀ t u j v, u ∈ (S.complexFiber t).cone → specialize t u (S.edgePoly j) ≠ 0 →
    (∀ i, (S.complexFiber t).tangent u (v i)) →
    (S.complexFiber t).residue u v = specialize t u S.factorPoly * (replace u v j).det / specialize t u (S.edgePoly j)
  invariant : ∀ t u v (c : ℂ), c ≠ 0 → ∀ b, (S.complexFiber t).residue (c • u) (move u v c b) =
    (S.complexFiber t).residue u v
  agrees : ∀ t ∈ S.principal, ∀ (h : RealSpace n → Point n) x, DifferentiableAt ℝ h x → h x ≠ 0 →
    (∀ᶠ y in 𝓝 x, h y ∈ (S.complexFiber t).cone) →
    Cycles.density (project ∘ h) (S.complexFiber t).omega x =
      (S.complexFiber t).residue (h x) (fun i => fderiv ℝ h x (Cycles.frame n i))
  on_real : ∀ t ∈ S.good, embed t ∈ S.principal ∧ S.complexFiber (embed t) = S.fiber t
  represents : ∀ t : S.good, Chains.Represents (Stokes.relativePart S.bundle t.val) n (S.cycle t) (S.homology t)
  transport : ∀ (s t : S.good) (γ : Path s.val t.val), (∀ i, γ i ∈ S.good) →
    S.bundle.Travels γ (Transport.singular n) (S.homology s) (S.homology t)
  pairing : ∀ t ∈ S.good, Chains.Evaluates (Stokes.relativePart S.bundle t)
    ((frame n).fiber S.bundle t) (S.fiber t).omega 0 (S.pairing.value t)
  period : ∀ t : S.good, S.pairing.value t.val (S.homology t) = (2^(n+1)*S.value t.val : ℝ)
  branch : Stokes.Given S.presentation ∧ S.presentation.graph = S.periodGraph

theorem certified : S.Certificate where
  homogeneous := S.homogeneous
  proper _ h := S.proper h
  charts _ _ h := S.chart_cover h
  smooth _ ht i _ hu := S.submersion ht i hu
  patches _ ht _ hu hn := S.patches ht hu hn
  regular t _ _ _ hu hj hv := S.regular_form t hu hj hv
  invariant t := (S.complexFiber t).residue_move
  agrees t ht _ _ hd hn he := (S.complexFiber t).project_residue ((S.clean_iff t).mpr ht) hd hn he (Cycles.frame n)
  on_real t ht := ⟨S.into_principal ht,S.complexFiber_real t⟩
  represents t := S.lift.represents t
  transport s t γ hγ := S.travel γ hγ s.property t.property
  pairing _ ht := S.computes ht
  period := S.evaluates
  branch := ⟨S.given,S.graph_eq⟩

end Data

theorem same_sets (K H : ℕ → ℕ) (m : ℕ) (X : Set (RealSpace m)) :
    Def (Generated K) X ↔ Def (Templates.Integrals H) X := by
  have h : Included (Templates.Integrals H) (Generated K) := (all_integrals K).include_templates H
  have g : Included (Generated K) (Templates.Integrals H) :=
    (generated K _).mpr ((projective_language H _).mp (fun _ _ h => h))
  exact ⟨g _ _,h _ _⟩

def Claims : Prop :=
  (∀ k n d (S : Data k n d), S.Certificate) ∧
  (∀ K L, Included (Generated K) L ↔ Converse.Integrals L) ∧
  (∀ K H m (X : Set (RealSpace m)), Def (Generated K) X ↔ Def (Templates.Integrals H) X) ∧
  ∀ K H, Included (Periods Triangulating.Embedded H) (Generated K) ∧ Included (Periods Geometric H) (Generated K)

theorem verified : Claims :=
  ⟨fun _ _ _ S => S.certified,period_language,same_sets,fun K H =>
    ⟨(all_integrals K).include_embedded H,(all_integrals K).include_geometric H⟩⟩

end Claims

/-!
## Period graphs with both real coordinates
-/

section ComplexClaims

open SharpLN.LN SharpLN.Filtration Boxes Cycles Volumes
open Converse (Def Included)

def ComplexClaims : Prop :=
  (∀ k n d (S : Data k n d), S.Certificate ∧ Stokes.Given S.both ∧
    S.both.graph = Volumes.graph S.periodGraph (fun _ => 0)) ∧
  (∀ K H m (X : Set (RealSpace m)), Def (Periods AbsoluteComplex K) X ↔ Def (Templates.Integrals H) X) ∧
  ∀ K, Converse.Integrals (Periods AbsoluteComplex K)

theorem complex_verified : ComplexClaims :=
  ⟨fun _ _ _ S => ⟨S.certified,S.both_given,S.both_eq⟩,complex_sets,
    fun K => (complex_language K _).mp (fun _ _ h => h)⟩

end ComplexClaims

end
end SharpPeriods.Cyclic
