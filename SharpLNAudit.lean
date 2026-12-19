module

public import SharpLN
meta import Lean.Util.FoldConsts
meta import Lean.Util.Path

/-!
# SharpLN statement and dependency checks

The private dependency traversal follows this repository's `Audit.lean`,
adapted from [Hilbert16](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/scripts/Audit.lean),
copyright 2026 Alex Gerko, 0BSD. The statement checks are specific to SharpLN.
-/

set_option autoImplicit false

namespace IndependentSharpLN

open SharpLN Set MvPolynomial MeasureTheory
open scoped Topology

/- No assumption of finiteness. Use all the components, including singleton ones. -/
example {m D : ℕ} {S : Set (Fin m → ℝ)}
    (ps : Finset (MvPolynomial (Fin m) ℝ)) (hn : ps.card ≤ D)
    (hd : ∀ p ∈ ps, p.totalDegree ≤ D)
    (hs : ∀ x y, (∀ p ∈ ps, (0 < eval x p ↔ 0 < eval y p) ∧
      (eval x p = 0 ↔ eval y p = 0)) → (x ∈ S ↔ y ∈ S)) :
    ENat.card (ConnectedComponents S) ≤ (((D+1)*(2*D^2+3)^m : ℕ) : ℕ∞) :=
  FiberDescent.SignBudget.affine_bound ⟨ps, hn, hd, hs⟩

/- Projection complexity controls both test count and degree.
A polynomial sign condition can use arbitrary Boolean operations. -/
example {n D : ℕ} {S : Set (Fin (n+1) → ℝ)} (h : FiberDescent.SignBudget id S D) :
    FiberDescent.SignBudget id {x : Fin n → ℝ | ∃ t : ℝ, Fin.snoc x t ∈ S}
      ((D+2)^(10^(n+1))) :=
  Delineation.eliminate n D S h

/- The regular polynomial pieces have a fixed independent equation
tuple, including at singular points of the input. -/
example {n D : ℕ} {S : Set (Fin n → ℝ)} (h : FiberDescent.SignBudget id S D) :
    let F := (D+2)^((10^n+2)*(3*n+1))
    ∃ N ≤ F, ∃ P : Fin N → SmoothSA.Patch n F, S = ⋃ j, (P j).source :=
  Delineation.smoothCover n D S h

/- Quantify over all target values and both ambient dimensions. -/
example {m q D : ℕ} {b η : ℝ} {p : FiberDescent.Piece m 1}
    (h : FiberDescent.Presentation q b η D p) (he : η < b) (y : FiberDescent.E 1) :
    (p.map ⁻¹' {y}).Finite ∧ (p.map ⁻¹' {y}).ncard ≤ (D+2)^(3*m+1) :=
  encard_le_coe_iff_finite_ncard_le.mp (h.one_bound he y)

/- In higher dimensions this tests exact counting almost everywhere.
It does not bound exceptional fibers or the size of the density. -/
example {m q k D : ℕ} {b η : ℝ} {p : FiberDescent.Piece m k}
    (d : FiberDescent.Presentation q b η D p) (hlt : η < b) :
    ∃ f : FiberDescent.E k → ℝ, LocallyIntegrable f volume ∧
      ∀ᵐ y ∂(volume : Measure (FiberDescent.E k)),
        (p.map ⁻¹' {y}).Finite ∧ ((p.map ⁻¹' {y}).ncard : ℝ) = f y := by
  obtain ⟨T, ht⟩ := Sheets.top_count d hlt
  exact ⟨T.val, T.prop, ht⟩

/- Test the extended-cell charge at fixed δ for a family approaching the puncture. -/
example (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
    LN.GraphBudget (LN.roundAnnulus a) (1/2) (LN.reciprocal a) 15 :=
  LN.reciprocal_graph_budget a ha ha'

/- Count analytic orders in the ambient complex plane, including boundary zeros. -/
example (a : ℝ) (ha : 0 < a) (p : MvPolynomial Bool ℂ) :
    let f := fun z : ℂ => eval (fun i => if i then z else (a : ℂ) / z) p
    ∃ s : Finset ℂ,
      (s : Set ℂ) = {z | (a ≤ ‖z‖ ∧ ‖z‖ ≤ 1) ∧ f z = 0 ∧ ∀ᶠ w in 𝓝[≠] z, f w ≠ 0} ∧
      ∑ z ∈ s, analyticOrderAt f z ≤ (↑(2*p.totalDegree) : ℕ∞) :=
  RationalZeros.reciprocal_annulus a ha p p.totalDegree le_rfl

/- A finite system in arbitrary dimension. Isolation is tested in a
punctured neighborhood in the ambient space, not relative to K. -/
example (n m d : ℕ) (A : Annular.Product (Fin n))
    (p : Fin m → MvPolynomial (ComplexPolynomial.Index A) ℂ)
    (hd : ∀ i, (p i).totalDegree ≤ d) :
    let f := fun i z => eval (ComplexPolynomial.coordinates A z) (p i)
    {z | z ∈ A.K 1 ∧ (∀ i, f i z = 0) ∧
      ∀ᶠ w in 𝓝[≠] z, ∃ i, f i w ≠ 0}.encard ≤
        (↑((d+2)^((n+1+2)*(n+n))) : ℕ∞) :=
  ComplexPolynomial.annular_bound A 1 p hd le_rfl

/- The exponent is chosen before the product, its radii and the system.
The only zero-count hypothesis is for products with no Euler coordinate. -/
example (E₀ : ℕ → ℕ) (he : Primrec E₀)
    (h : ∀ n B d N, Annular.RegularCounts n 0 B d N → N ≤ ((d : ℝ)+2)^E₀ B) :
    ∃ E : ℕ → ℕ, Primrec E ∧
      ∀ (n m B d : ℕ) (A : Annular.Product (Fin n)) (l : ℝ)
        (G : Annular.Chain A l m B) (T : Annular.Tests (Fin n) m d),
        {z | z ∈ A.K 1 ∧ G.system T z = 0 ∧
          Function.Bijective (fderiv ℂ (G.system T) z)}.encard ≤ ((d+2)^E B : ℕ) := by
  obtain ⟨E, hE, hb⟩ := Annular.regular_zeros_of_ordinary he h
  refine ⟨E, hE, fun n m B d A l G T => ?_⟩
  exact encard_le_coe_iff_finite_ncard_le.mpr (hb (Fin n) A l m B d G T)

/- Arbitrary Boolean signs on a possibly unbounded interval away from zero. -/
example (n d : ℕ) (s : Set ℝ) (hs : s.OrdConnected) (hz : 0 ∉ s)
    (P : Fin n → MvPolynomial (Fin 3) ℝ) (a : Fin n → ℝ)
    (test : (Fin n → SignType) → Prop) (hd : ∀ i, (P i).totalDegree ≤ d) :
    ENat.card (ConnectedComponents
      {x ∈ s | test (fun i => SignType.sign (eval ![x, a i / x, Real.exp x] (P i)))}) ≤
      (2 * (n * ((d + 1) * (2 * d + 1))) + 1 : ℕ) :=
  ExpZeros.reciprocal_exp_sign_bound hs hz P a test hd

/- An exponent for every target, with no geometric hypothesis beyond
the data of Lemma 2.1. -/
example : ∃ e : ℕ → ℕ → ℕ, Primrec₂ e ∧
    ∀ m q k b η D (p : FiberDescent.Piece m k), k ≤ q → 0 < b → b ≤ 1 →
      η ≤ FlagRecursion.threshold k b → FiberDescent.Presentation q b η D p →
      ∀ y, (p.map ⁻¹' {y}).Finite ∧ (p.map ⁻¹' {y}).ncard ≤ (D+2)^e m q :=
  factored_fiber_bound

/- Isolation holds in the ambient space. No restrictions on
the product's moduli or the test coefficients are added. -/
example : ∃ E : ℕ → ℕ, Primrec E ∧ ∀ (n m B d : ℕ) (A : Annular.Product (Fin n)) (l : ℝ)
    (G : Annular.Chain A l m B) (T : Annular.Tests (Fin n) m d),
    ∃ s : Finset (Fin n → ℂ), (↑s : Set _) =
      {z | z ∈ A.K 1 ∧ G.system T z = 0 ∧ ∃ U ∈ 𝓝 z, ∀ y ∈ U, G.system T y = 0 → y = z} ∧
      (∀ z ∈ s, 0 < Annular.Multiplicity.mult (G.system T) z ∧
        Annular.Multiplicity.HasMultiplicity (G.system T) z (Annular.Multiplicity.mult (G.system T) z)) ∧
      ∑ z ∈ s, Annular.Multiplicity.mult (G.system T) z ≤ (d+2)^E B :=
  annular_multiplicities

/- One filtration and one pair of bounds. The individual cell
cost does not involve N. The original generators have degree one. -/
example : ∃ (A : Filtration.Assignment) (E U : ℕ → ℕ),
    Model.SharpFiltration A E U ∧ Primrec E ∧ Primrec U ∧ Primrec (Filtration.boundPolyCode ∘ E) ∧
    (∀ n (X : Set (LN.RealSpace n)), (∃ F D, A n X F D) ↔ (univ : Set ℝ).Definable Model.language X) ∧
    A 2 Filtration.expGraph 2 1 ∧
    (∀ n (C : LN.Cell n) δ f, LN.LegalGraph C δ f → ∀ t : LN.RecursiveFormat.Convention,
      A (n+1) (LN.graph C f) (max 2 (max (LN.RecursiveFormat.charge t C δ f) (n+1))) 1) ∧
    (∀ n X F D, A n X F D → ENat.card (ConnectedComponents X) ≤ ((D+2)^E F : ℕ)) ∧
    (∀ n N F D (X : Fin N → Set (LN.RealSpace n)), 0 < N → (∀ i, A n (X i) F D) →
      ∃ m ≤ (N+D+2)^E F, ∃ P : Filtration.Decomposition X m, ∀ i, A n (P.part i) (U F) ((D+2)^E F)) := by
  obtain ⟨A,E,U,h,hp,hg⟩ := sharp_ln_exp_original
  exact ⟨A,E,U,h,h.primitiveE,h.primitiveU,hp,h.exhaustive,h.exponential,hg,h.components,h.cells⟩

end IndependentSharpLN

open Lean Elab Command

run_cmd do
  let env ← importModules #[{ module := `SharpLN }] {} (level := .private)
  let roots := #[`SharpLN]
  -- Targets include reductions with named hypotheses. Checking that a
  -- constant is a theorem does not certify its hypotheses.
  let targets ← IO.FS.lines "docs/sharp-ln-targets.txt"
  if targets.isEmpty then throwError "Empty export list"
  for target in targets do
    let n := target.trimAscii.toString.toName
    let some ci := env.find? n | throwError "Missing target {n}"
    unless ci.isTheorem do throwError "Target {n} is not a theorem"
  for root in roots do
    unless env.header.moduleNames.contains root do
      throwError "Missing library {root}"
    forEachModuleInDir (System.FilePath.mk root.toString) fun relative => do
      let m := root ++ relative
      unless env.header.moduleNames.contains m do
        throwError "File {m} is outside the audited import graph"
  let mut modules : Nat := 0
  let mut theorems : Nat := 0
  let mut declarations : Nat := 0
  let mut pending : Array Name := #[]
  for m in env.header.moduleNames, data in env.header.moduleData do
    if !(roots.any fun r => r.isPrefixOf m) then continue
    modules := modules + 1
    for n in data.constNames do
      let some ci := env.find? n | throwError "Missing declaration {n}"
      declarations := declarations + 1
      if ci.isTheorem then theorems := theorems + 1
      pending := pending.push n
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut visited : NameSet := {}
  let mut count : Nat := 0
  while let some n := pending.back? do
    pending := pending.pop
    if visited.contains n then continue
    visited := visited.insert n
    count := count + 1
    let some ci := env.find? n | throwError "Missing dependency {n}"
    if ci.isAxiom && !(allowed.contains n) then
      throwError "Unexpected axiom {n}"
    for dependency in ci.getUsedConstantsAsSet do
      unless visited.contains dependency do
        pending := pending.push dependency
  if modules == 0 || theorems == 0 then throwError "Empty audit"
  logInfo m!"Checked {declarations} declarations ({theorems} theorems) in {modules} project modules."
  logInfo m!"Visited {count} declarations including transitive dependencies."

#print axioms SharpLN.FiberDescent.Presentation.one_bound
#print axioms SharpLN.LN.reciprocal_graph_budget
#print axioms SharpLN.ComplexPolynomial.annular_bound
#print axioms SharpLN.Annular.regular_zeros_of_curve
#print axioms SharpLN.Presentation.of_presentations
#print axioms SharpLN.FiberDescent.of_test_boundaries
#print axioms SharpLN.Model.definable_iff
#print axioms SharpLN.LN.real_graph_counts
#print axioms SharpLN.Annular.curveReduction
#print axioms SharpLN.Annular.regular_zeros_of_ordinary
#print axioms SharpLN.Annular.Chain.sign_bound
#print axioms SharpLN.Presentation.effective_of_margin_partitions
#print axioms SharpLN.Delineation.eliminate
#print axioms SharpLN.Delineation.barrier_cover
#print axioms SharpLN.ordinary_of_fibers
#print axioms SharpLN.Presentation.graph_products_of_ordinary
#print axioms SharpLN.effective_of_fibers_and_covers
#print axioms SharpLN.factored_fiber_bound
#print axioms SharpLN.annular_multiplicities
#print axioms SharpLN.tuple_multiplicities
#print axioms SharpLN.effective_original_ln_exp
#print axioms SharpLN.sharp_ln_exp_original
#print axioms SharpLN.ln_exp_o_minimal
