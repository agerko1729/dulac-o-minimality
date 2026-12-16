module

public import DulacOmin
meta import Lean.Util.FoldConsts
meta import Lean.Util.Path

/-!
# Release checks

The private-environment traversal below adapts Alex Gerko's
[Hilbert16 audit](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/scripts/Audit.lean),
copyright 2026 Alex Gerko, 0BSD. The statement tests are specific to this project.
-/

set_option autoImplicit false

namespace Independent

open Set DulacOmin

/- One list of radii for the entire graph language, before the formula and
parameters. The last line spells out the required finite decomposition. -/
example :
    ∃ r : Named.elementaryGerms → ℝ, (∀ f, 0 < r f) ∧
      ∀ A S : Set ℝ,
        A.Definable₁ (Named.language Named.elementaryGerms r false (fun _ => ∅)) S →
        ∃ n : ℕ, ∃ p : Fin n → Wilkie.UnaryPiece, S = ⋃ i, (p i).carrier := by
  obtain ⟨r,hr,hm,_⟩ := named_maps
  exact ⟨r,hr,hm⟩

/- Verify the physical meaning of a named sector graph. Require an actual
solution and no earlier hit, including when the trial outlet arc is short. -/
example (X : ℝ × ℝ → ℝ × ℝ) (K : Set (ℝ × ℝ)) (i j : ℝ → ℝ × ℝ)
    (a b u v : ℝ) :
    (u,v) ∈ Transport.sectionGraph X K (Ioo 0 a) (Ioo 0 b) i j ↔
      (u ∈ Ioo 0 a ∧ v ∈ Ioo 0 b) ∧
      ∃ (t : ℝ) (γ : ℝ → ℝ × ℝ), 0 < t ∧ γ 0 = i u ∧ γ t = j v ∧
        (∀ s ∈ Icc 0 t, HasDerivAt γ (X (γ s)) s ∧ γ s ∈ K) ∧
        ∀ s ∈ Ioo 0 t, γ s ∉ j '' Ioo 0 b := by
  constructor
  · rintro ⟨h,_,p⟩
    exact ⟨h,p⟩
  · rintro ⟨h,p⟩
    exact ⟨h,mem_image_of_mem j h.2,p⟩

/- The same structure for every parameter dimension and pair of real
polynomials. Test the meaning of positive time, both endpoints, staying
inside the chosen domain and regularity throughout. -/
example (n : ℕ) (P Q : MvPolynomial (Fin n ⊕ Fin 2) ℝ) (a : Fin n → ℝ)
    (o : ℝ × ℝ) (h : SaddleOrNode (fun y => jointField P Q (a,y)) o) :
    ∃ (Λ : Set (Fin n → ℝ)) (U : Set (ℝ × ℝ)), a ∈ Λ ∧ IsOpen Λ ∧ o ∈ U ∧ IsOpen U ∧
      Definable sourceAtoms {z : (Fin n → ℝ) × (ℝ × ℝ) × (ℝ × ℝ) |
        ∃ (t : ℝ) (γ : ℝ → ℝ × ℝ), 0 < t ∧ γ 0 = z.2.1 ∧ γ t = z.2.2 ∧
          ∀ s ∈ Icc 0 t, HasDerivAt γ (jointField P Q (z.1, γ s)) s ∧
            (z.1 ∈ Λ ∧ γ s ∈ U) ∧ jointField P Q (z.1, γ s) ≠ 0} := by
  obtain ⟨Λ,U,ha,hΛ,ho,hU,_,hd,_⟩ := families.2.2 n P Q a o h
  exact ⟨Λ,U,ha,hΛ,ho,hU,hd⟩

/- A return places the open segment in H. Its endpoints may coincide. -/
example (X : ℝ × ℝ → ℝ × ℝ) (H : Set (ℝ × ℝ)) (p q : ℝ × ℝ) :
    Returns.Travel X H p q ↔
      ∃ (t : ℝ) (γ : ℝ → ℝ × ℝ), 0 < t ∧ γ 0 = p ∧ γ t = q ∧
        (∀ s ∈ Icc 0 t, HasDerivAt γ (X (γ s)) s) ∧
        (∀ s ∈ Icc 0 t, X (γ s) ≠ 0) ∧ (∀ s ∈ Ioo 0 t, γ s ∈ H) := by
  constructor
  · rintro ⟨t,γ,⟨ht,hd,hr,hi⟩,hp,hq⟩
    exact ⟨t,γ,ht,hp,hq,hd,hr,hi⟩
  · rintro ⟨t,γ,ht,hp,hq,hd,hr,hi⟩
    exact ⟨t,γ,⟨ht,hd,hr,hi⟩,hp,hq⟩

end Independent

open Lean Elab Command

run_cmd do
  let env ← importModules #[{ module := `DulacOmin }] {} (level := .private)
  let roots := #[`DulacOmin, `Wilkie]
  let targets ← IO.FS.lines "docs/targets.txt"
  for target in targets do
    let n := target.trimAscii.toString.toName
    let some ci := env.find? n | throwError "Missing export target {n}"
    unless ci.isTheorem do throwError "Export target {n} is not a theorem"
  if targets.isEmpty then throwError "No export targets"
  for root in roots do
    unless env.header.moduleNames.contains root do
      throwError "Missing library {root}"
    forEachModuleInDir (System.FilePath.mk root.toString) fun relative => do
      let m := root ++ relative
      unless env.header.moduleNames.contains m do
        throwError "File {m} is outside the audited import graph"
  -- The main theorems are closed propositions without implicit hypotheses.
  for n in #[``DulacOmin.common_expansion, ``DulacOmin.named_maps, ``DulacOmin.individual,
      ``DulacOmin.families, ``DulacOmin.source_oMinimal, ``DulacOmin.physical_maps] do
    let some ci := env.find? n | throwError "Missing main theorem {n}"
    unless ci.isTheorem && ci.levelParams.isEmpty && !ci.type.isForall do
      throwError "Unexpected theorem parameters for {n}"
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
  let excluded := #[``Hilbert16.theoremA, ``Hilbert16.H_finite, ``Hilbert16.ODE.uniform]
  let mut visited : NameSet := {}
  let mut count : Nat := 0
  while let some n := pending.back? do
    pending := pending.pop
    if visited.contains n then continue
    visited := visited.insert n
    count := count + 1
    let some ci := env.find? n | throwError "Missing dependency {n}"
    if excluded.contains n then
      throwError "Used the earlier final limit-cycle bound {n}"
    if ci.isAxiom && !(allowed.contains n) then
      throwError "Unexpected axiom {n}"
    for dependency in ci.getUsedConstantsAsSet do
      unless visited.contains dependency do
        pending := pending.push dependency
  if modules == 0 || theorems == 0 then throwError "Empty audit"
  logInfo m!"Checked {declarations} declarations ({theorems} theorems) in {modules} project modules."
  logInfo m!"Visited {count} declarations including transitive dependencies."

#print axioms DulacOmin.common_expansion
#print axioms DulacOmin.named_maps
#print axioms DulacOmin.physical_maps
#print axioms DulacOmin.dulac_transition
