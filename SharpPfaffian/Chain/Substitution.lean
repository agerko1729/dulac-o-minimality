module

public import SharpPfaffian.Chain.History

@[expose] public section

/-!
# Costs of substitution and joint outputs

The same list of n state variables suffices for any omitted
arguments, with a format increase of order n. The degree
increase is linear in the previous degree.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set Contact SmoothSA

namespace Chain.Data

variable {p n a F D : ℕ} {A : Assignment} (g : Data p n)

theorem scalar_test {i : Fin n} (r : Rule p n i) (hb : g.budget A i.val F D)
    (hn : p+n ≤ F) (hr : Cost A (r.arity+1) r.graph F D) (ha : r.arity+1 ≤ F) :
    GraphTest A F D (2+n*2+(1+2)+n) (g.scalarDomain r) (g.scalarRule r) := by
  intro σ x t
  simp only [g.scalar_spec]
  apply Test.existsVec
  let X : Fin p → σ ⊕ Fin n := fun j => .inl (x j.castSucc)
  let Y : Fin n → σ ⊕ Fin n := Sum.inr
  let u : σ ⊕ Fin n := .inl (x (Fin.last p))
  let b : σ ⊕ Fin n := .inl t
  have hc : GraphTest A F D 2 r.domain r.value := graphTest hr ha
  have hp := hc (Sum.elim X Y ∘ r.slot) b
  simp only [← read_eq] at hp
  exact (g.history_test hb hn X Y).both ((Test.equal (BExpr.var (Y i)) (BExpr.var u)).both hp)

theorem graph_test (hb : g.budget A n F D) (hn : p+n ≤ F) :
    Test A F D (2+n*2) (fun z => z ∈ g.graph) := by
  apply (g.history_test hb hn (left p n) (right p n)).congr
  intro z
  exact g.history_all _ _

theorem output_test {r : ℕ} (s : Fin a → Fin (p+r) ⊕ Fin n) (B : Set (RealSpace a))
    (hb : g.budget A n F D) (hn : p+n ≤ F) (hB : Cost A a B F D) (ha : a ≤ F) :
    Test A F D (2+n*2+2+n) (fun z => z ∈ g.test s B) := by
  have hh : Test A F D (2+n*2+2+n) (fun z =>
      ∃ y, g.history n (project (left p r) z) y ∧ read s z y ∈ B) := by
    apply Test.existsVec
    let X : Fin (p+r) → Fin (p+r) ⊕ Fin n := Sum.inl
    let Y : Fin n → Fin (p+r) ⊕ Fin n := Sum.inr
    have ht := Test.atom hB ha (Sum.elim X Y ∘ s)
    simp only [← read_eq] at ht
    exact (g.history_test hb hn (X ∘ left p r) Y).both ht
  apply hh.congr
  intro z
  simp only [g.history_all, test, mem_ofPred_eq]
  exact ⟨fun ⟨y, ⟨hx, he⟩, hy⟩ => ⟨hx, he ▸ hy⟩, fun h => ⟨_, ⟨h.1, rfl⟩, h.2⟩⟩

end Chain.Data

end SharpLN.Extension
