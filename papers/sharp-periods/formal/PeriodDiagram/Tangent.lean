module

public import PeriodDiagram.Forms

@[expose] public section

/-!
# Integration annihilates total boundaries

On almost every point of a tame simplex all arrow
composites are analytic. Their integrands are
absolutely integrable. The cocycle equation then
cancels the vertical Stokes term with the incoming
arrows, even on singular loci.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.Volumes SharpPeriods.Boxes MeasureTheory Filter
open Chains

namespace SharpPeriods.Diagram.Forms

variable {G : Shape} {a k n N : ℕ} {B : Bundle G (RealSpace a)} {F : Coordinates B}
    {ω : Forms F} {V : Set (RealSpace a)} {t : RealSpace a} (hf : F.Maps V N) (ht : t ∈ V)
    (h : ω.Cocycle t k) {j : G.Node} (hn : n+G.level j = k+1)
    {σ : Simp ((B.fiber t).X j) n} (hσ : σ ∈ tame (F.place t j) n)

private theorem tame_analytic {m : ℕ} {X : Type} [TopologicalSpace X] (f : C(X,RealSpace m))
    {s : Simp X n} (hs : s ∈ tame f n) :
    ∀ᵐ x ∂(volume.restrict (simplex n)), ContDiffAt ℝ ⊤ (f ∘ sample s) x := by
  obtain ⟨_,hd⟩ := hs
  filter_upwards [ae_restrict_of_ae (analytic_ae hd),ae_restrict_mem (compact_simplex n).isClosed.measurableSet]
    with x hx hm
  exact hx hm

include hf ht h hn hσ in
theorem Cocycle.almost :
    ∀ᵐ x ∂(volume.restrict (simplex n)), ω.pull t n j (sample σ) x = 0 := by
  have hi : ∀ᵐ x ∂(volume.restrict (simplex n)),
      ∀ i e, ContDiffAt ℝ ⊤ ((F.place t i) ∘ (B.map i j e t) ∘ sample σ) x := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun e => ?_
    exact tame_analytic _ (hf.tame ht e hσ)
  filter_upwards [tame_analytic (F.place t j) hσ,hi] with x hx he
  exact h.closed n j hn _ _ hx he

include hf ht h hn hσ in
theorem Cocycle.integrable (i : G.Node) (e : G.Edge i j) :
    IntegrableOn (density ((F.place t i) ∘ (B.map i j e t) ∘ sample σ) (ω.field t n i)) (simplex n) := by
  have hm : n+G.level i = k := by have := G.order i j e; omega
  obtain ⟨_,hd⟩ := hf.tame ht e hσ
  refine simplex_integrable hd (sample_continuous ((F.place t i).comp ((B.map i j e t).comp σ))) ?_
  rintro _ ⟨x,_,rfl⟩
  exact (h.smooth n i hm _).continuousAt.continuousWithinAt

include hf ht h hn hσ in
theorem Cocycle.atom_zero : (ω.cochain t).check n j (atom σ) = 0 := by
  let μ := volume.restrict (simplex n)
  let A := density ((F.place t j) ∘ sample σ) (ω.derivative t n j)
  let M := fun i e => density ((F.place t i) ∘ (B.map i j e t) ∘ sample σ) (ω.field t n i)
  have hi i e : Integrable (fun x => G.weight i j e * M i e x) μ :=
    (Cocycle.integrable hf ht h hn hσ i e).const_mul _
  have he : ∫ x, G.sign j * A x ∂μ = ∫ x, -(∑ i, ∑ e, G.weight i j e * M i e x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [Cocycle.almost hf ht h hn hσ] with x hx
    exact eq_neg_of_add_eq_zero_left hx
  rw [integral_const_mul,integral_neg,integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun e _ => hi i e))] at he
  have hv i : (∫ x, ∑ e, G.weight i j e * M i e x ∂μ) =
      ∑ e, G.weight i j e * ∫ x, M i e x ∂μ := by
    rw [integral_finsetSum _ (fun e _ => hi i e)]
    simp only [integral_const_mul]
  simp only [hv] at he
  rw [check_atom _ _ _ _ _ _ hn hσ h.smooth,incoming_atom]
  exact add_eq_zero_iff_eq_neg.mpr he

include h in
theorem Cocycle.annihilates : (ω.cochain t).Closed k (hf.support ht) := by
  intro m i hm x hx
  rw [hf.node_eq] at hx
  exact supported_ext (g := 0) (fun _ he => Cocycle.atom_zero hf ht h hm he) hx

include h in
theorem Cocycle.pairing (hc : (B.fiber t).Cancel) (P : (hf.support ht).Shift) :
    ∃! v : (B.fiber t).H k → ℂ, ω.Evaluates t k v := by
  have hu := (Cocycle.annihilates hf ht h).descend hc P
  simpa only [System.Cochain.Evaluates,hf.all_iff,Evaluates] using hu

end SharpPeriods.Diagram.Forms

end

/-!
## Testing a diagram cocycle on tangent vectors

Tangent vectors satisfy the linearizations of the
local defining equations. Each smooth arrow can
be given by extensions local to individual points
of the source. Neither the extensions nor their
derivatives enter the graph costs.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.Volumes SharpPeriods.Boxes MeasureTheory Filter
open scoped Topology
open Chains

namespace SharpPeriods.Diagram

variable {G : Shape} {a n m k : ℕ} {B : Bundle G (RealSpace a)} (F : Coordinates B)
    (t : RealSpace a) (j : G.Node)

def Tangent (S : Set (RealSpace m)) (x v : RealSpace m) := ∀ p : RealSpace m → ℝ,
  DifferentiableAt ℝ p x → (∀ᶠ y in 𝓝 x, y ∈ S → p y = 0) → fderiv ℝ p x v = 0

theorem tangent_columns {S : Set (RealSpace m)} {g : RealSpace n → RealSpace m} {x : RealSpace n}
    (hg : DifferentiableAt ℝ g x) (hs : ∀ y, g y ∈ S) (i : Fin n) :
    Tangent S (g x) (columns (fderiv ℝ g x) i) := by
  intro p hp hv
  have he : p ∘ g =ᶠ[𝓝 x] fun _ => 0 :=
    (hg.continuousAt.tendsto.eventually hv).mono fun z hz => hz (hs z)
  have hh := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hp hg] at hh
  simpa [columns] using DFunLike.congr_fun hh (frame n i)

structure Extensions (y : (B.fiber t).X j) where
  arrow : ∀ i, G.Edge i j → RealSpace (F.dim j) → RealSpace (F.dim i)
  diff : ∀ i e, DifferentiableAt ℝ (arrow i e) (F.place t j y)
  agrees : ∀ i e, ∀ᶠ z in 𝓝 (F.place t j y),
    ∀ u, F.place t j u = z → arrow i e z = F.place t i (B.map i j e t u)

variable {F t j}

theorem Extensions.along {g : RealSpace n → (B.fiber t).X j} {x : RealSpace n} (Q : Extensions F t j (g x))
    (hg : DifferentiableAt ℝ ((F.place t j) ∘ g) x) (i : G.Node) (e : G.Edge i j) :
    columns (fderiv ℝ ((F.place t i) ∘ (B.map i j e t) ∘ g) x) =
      (fderiv ℝ (Q.arrow i e) (F.place t j (g x))) ∘ columns (fderiv ℝ ((F.place t j) ∘ g) x) := by
  have he : (F.place t i) ∘ (B.map i j e t) ∘ g =ᶠ[𝓝 x] Q.arrow i e ∘ (F.place t j) ∘ g :=
    (hg.continuousAt.tendsto.eventually (Q.agrees i e)).mono fun z hz => (hz (g z) rfl).symm
  rw [he.fderiv_eq,fderiv_comp x (Q.diff i e) hg]
  rfl

namespace Forms

variable (ω : Forms F) (t : RealSpace a) (k : ℕ)

structure Differential : Prop where
  smooth : ω.Smooth t k
  equation : ∀ n j, n+G.level j = k+1 → ∀ y, ∃ Q : Extensions F t j y,
    ∀ v : Fin n → RealSpace (F.dim j), (∀ r, Tangent (range (F.place t j)) (F.place t j y) (v r)) →
      G.sign j * ω.derivative t n j (F.place t j y) v +
        ∑ i, ∑ e, G.weight i j e * ω.field t n i (F.place t i (B.map i j e t y))
          ((fderiv ℝ (Q.arrow i e) (F.place t j y)) ∘ v) = 0

variable {ω t k}

theorem Differential.cocycle (h : ω.Differential t k) : ω.Cocycle t k := by
  refine ⟨h.smooth,fun p i hi g x hg _ => ?_⟩
  obtain ⟨Q,hQ⟩ := h.equation p i hi (g x)
  have hd := hg.differentiableAt (by simp)
  have ht := hQ _ (tangent_columns hd (fun _ => mem_range_self _))
  unfold pull density
  simp only [Q.along hd]
  exact ht

end Forms

end SharpPeriods.Diagram