module

public import DulacOmin.Geometric
public import Wilkie.ClosedZeroSetCharbonnelBridge

@[expose] public section

/-!
# From the geometric language to Charbonnel descriptions

The induction uses every positive-dimensional linear substitution, including
nonsurjective ones. This permits images between different dimensions and
zero-dimensional parameter spaces. It does not require any quantifier bound.
-/

noncomputable section
open Set Wilkie Hilbert16.Interior.Bridge

namespace DulacOmin

abbrev family (T : Set Atom) : EuclideanSetFamily :=
  charbonnelClosure (literalZeroSetFamily (functions T))

def Complemented (T : Set Atom) : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ {s : Set (RealEuclidean n)}, s ∈ family T n → sᶜ ∈ family T n

def OMinimal (T : Set Atom) : Prop :=
  ∀ s : Set ℝ, Definable T s → UnaryPieceDecomposable s

variable {T : Set Atom} {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

def coordinates (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    RealEuclidean (Module.finrank ℝ X) ≃L[ℝ] X :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

def left (n k : ℕ) : RealEuclidean (n+k) →L[ℝ] RealEuclidean n :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    (realEuclideanAppendLinearEquiv n k).symm.toContinuousLinearEquiv.toContinuousLinearMap

def right (n k : ℕ) : RealEuclidean (n+k) →L[ℝ] RealEuclidean k :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    (realEuclideanAppendLinearEquiv n k).symm.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem left_append {n k : ℕ} (x : RealEuclidean n) (y : RealEuclidean k) :
    left n k (realEuclideanAppend x y) = x :=
  realEuclideanTakeLeft_append x y

@[simp] theorem right_append {n k : ℕ} (x : RealEuclidean n) (y : RealEuclidean k) :
    right n k (realEuclideanAppend x y) = y :=
  realEuclideanTakeRight_append x y

private theorem zeros_mem {n : ℕ} (hn : 0 < n) {f : RealEuclidean n → Y}
    (ha : AnalyticOnNhd ℝ f univ) (hc : Code T univ f) :
    {x | f x = 0} ∈ family T n := by
  apply mem_charbonnelClosure_of_mem hn
  refine ⟨fun x => Hilbert16.Domain.quad (f x),
    ⟨fun x hx => (Hilbert16.Domain.analytic_quad _).comp (ha x hx), hc.quad⟩, ?_⟩
  ext x
  simp [Hilbert16.Domain.quad]

/-- Definability implies membership in the complement-closed weak structure. -/
theorem Definable.interpret (hC : PositiveArityWeakSetStructure (family T))
    (hcompl : Complemented T) {s : Set X} (hs : Definable T s) :
    ∀ {n : ℕ}, 0 < n → ∀ L : RealEuclidean n →L[ℝ] X, L ⁻¹' s ∈ family T n := by
  induction hs with
  | zeros ha hc =>
      intro n hn L
      exact zeros_mem hn (fun x _ => (ha _ (mem_univ _)).comp (L.analyticAt x))
        ((Code.linear L).map hc)
  | compl hs ih =>
      intro n hn L
      exact hcompl hn (ih hn L)
  | inter hs ht ihs iht =>
      intro n hn L
      exact hC.ws1_inter hn (ihs hn L) (iht hn L)
  | pull hs M ih =>
      intro n hn L
      exact ih hn (M.comp L)
  | @image X Y _ _ _ _ _ _ s hs M ih =>
      intro n hn L
      let k := Module.finrank ℝ X
      let e := coordinates X
      let a := e.toContinuousLinearMap.comp (right n k)
      let b := M.comp a - L.comp (left n k)
      let W := a ⁻¹' s ∩ {u | b u = 0}
      have hk : 0 < n + k := by omega
      have hw : W ∈ family T (n+k) := hC.ws1_inter hk (ih hk a)
        (zeros_mem hk (fun x _ => b.analyticAt x) (Code.linear b))
      have he : L ⁻¹' (M '' s) = realEuclideanExistentialProjection W := by
        ext z
        have hw' (u : RealEuclidean k) :
            realEuclideanAppend z u ∈ W ↔ e u ∈ s ∧ M (e u) = L z := by
          simp [W, b, a, sub_eq_zero]
        change (∃ x ∈ s, M x = L z) ↔ ∃ u, realEuclideanAppend z u ∈ W
        simp only [hw']
        constructor
        · rintro ⟨x,hx,he⟩
          exact ⟨e.symm x, by rw [e.apply_symm_apply]; exact ⟨hx,he⟩⟩
        · rintro ⟨u,hu,he⟩
          exact ⟨e u,hu,he⟩
      rw [he]
      exact charbonnelClosure_projection hn hw

/-- On the real line, the affine-section bound applied to the whole
line gives a finite union of points, open intervals and rays. -/
theorem oMinimal_of_complemented (hC : PositiveArityOMinimalWeakSetStructure (family T))
    (hc : Complemented T) : OMinimal T := by
  intro s hs
  let L : RealEuclidean 1 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let A := L ⁻¹' s
  have hA : A ∈ family T 1 := hs.interpret hC.toPositiveArityWeakSetStructure hc (by decide) L
  obtain ⟨N,hN⟩ := hC.ws5_affineSections (by decide) hA
  have hn : ENat.card (ConnectedComponents A) ≤ N := by
    have h := hN ⊤
    change ENat.card (ConnectedComponents ↥(A ∩ univ)) ≤ N at h
    rw [inter_univ] at h
    exact h
  let p : A → s := fun u => ⟨L u.val,u.property⟩
  have hp : Continuous p := (L.continuous.comp continuous_subtype_val).subtype_mk _
  have he : Function.Surjective p := fun x => ⟨⟨fun _ => x.val,x.property⟩,rfl⟩
  exact unaryPieceDecomposable_of_enatCard_connectedComponents_le s N
    ((enatCard_connectedComponents_le_of_continuous_surjective hp he).trans hn)

end DulacOmin
