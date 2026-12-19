module

public import SharpPfaffian.Pfaffian.Transfer

@[expose] public section

/-!
# Bounded costs for partial witnesses

Count the chain length and the domain, coefficient and output
graphs in one common base. No condition is imposed on the cost
of the attained image. This is the comparison in Section 12 for
finite presentations of the literal prefix rules.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Pfaffian

open SharpLN.Extension SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set Tower


variable {A : Assignment} {H : ℕ → ℕ}

/-- Bounds on both base costs, including the domain of each
partial graph. No regularity outside the image is required. -/
structure DataCosts {p n : ℕ} (g : Witness p n) (A : Assignment) (v : ℕ) : Prop where
  length : n ≤ v
  domain : Cost A p g.G v v
  coefficient : ∀ (i : Fin n) (j : Fin p), Cost A (i.val+1+1) (sectionGraph (g.coefficientDomain i j) (g.b i j)) v v
  output : Cost A (n+1) (sectionGraph g.outputDomain g.output) v v

theorem DataCosts.charge {p n k : ℕ} {g : Witness p n} (h : DataCosts g A k)
    (ha : ∀ n X F D, Cost A n X F D → n ≤ F) : g.charged A (2*k+1) (2*k+1) := by
  have hp := ha _ _ _ _ h.domain
  have hn := h.length
  have hk : k ≤ 2*k+1 := by omega
  exact ⟨by omega, ⟨by omega, by omega, h.domain.enlarge hk hk,
    fun i j => (h.coefficient i j).enlarge hk hk⟩, h.output.enlarge hk hk⟩

/-- A family of graphs carrying these witnesses. The natural k is
any tag, in particular the integer charge of a presentation. -/
inductive Counted (s : Selection) (A : Assignment) (v : ℕ → ℕ) : Family where
  | pf {p n k : ℕ} (g : Witness p n) : s p n g → DataCosts g A (v k) →
      Counted s A v (p+1) g.graph k

def majorant (t : ℕ) :=
  let K := 2*t+1
  Extension.Chain.total K + (K+2)^Extension.Chain.total K

theorem majorant_pr : Primrec majorant := by
  have h : Primrec (fun t : ℕ => 2*t+1) :=
    Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) .id)
  have he := Extension.Chain.total_primrec.comp h
  have hp : Primrec₂ (fun x y : ℕ => x^y) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact Primrec.nat_add.comp he (hp.comp (Primrec.nat_add.comp h (.const 2)) he)

theorem bounded_of_data (s : Selection) (hs : Sharp LNGraphs A H) (T : System A)
    {v : ℕ → ℕ} (hv : Primrec v) : Bounded T (Counted s A v) := by
  refine ⟨majorant ∘ v, majorant_pr.comp hv, fun n X k hx => ?_⟩
  cases hx with
  | pf g _ hg =>
    have hb := g.charged_graph (hg.charge hs.arity)
    have hh := (Extension.Chain.conversion T).atom _ _ _ _ (.inr hb) (by omega)
    exact ⟨_, Nat.le_add_right _ _, hh.enlarge (Nat.le_add_right _ _) (Nat.le_add_left _ _)⟩

theorem DataCosts.supported {p n k : ℕ} {g : Witness p n} (h : DataCosts g A k)
    (hs : Sharp LNGraphs A H) : g.supported :=
  ⟨(hs.exhaustive _ _).mp ⟨_, _, h.domain⟩,
    fun i j => (hs.exhaustive _ _).mp ⟨_, _, h.coefficient i j⟩,
    (hs.exhaustive _ _).mp ⟨_, _, h.output⟩⟩

theorem DataCosts.transfer {p n k : ℕ} {g : Witness p n} (h : DataCosts g LNGraphs k)
    (hs : Sharp LNGraphs A H) : DataCosts g A k :=
  ⟨h.length, exact_cost hs.generators h.domain, fun i j => exact_cost hs.generators (h.coefficient i j),
    exact_cost hs.generators h.output⟩

def CommonCharge (s : Selection) (A : Assignment) (v : ℕ → ℕ) :=
  ∃ B E U, Full (Chosen s) B E U ∧ ∀ p n k (g : Witness p n),
    s p n g → DataCosts g A (v k) → B (p+1) g.graph (max 2 (max k (p+1))) 1

theorem prescribed_of_data (s : Selection) (hs : Sharp LNGraphs A H) (T : System A)
    (hc : Prescribed (Chosen s)) {v : ℕ → ℕ} (hv : Primrec v) : CommonCharge s A v := by
  have hd : ∀ n X k, Counted s A v n X k → DefinableIn (Chosen s) X := by
    intro n X k hx
    cases hx with
    | pf g hg hb =>
      obtain ⟨F, D, ha⟩ := (named_iff s _).mpr (.pf g hg (hb.supported hs))
      exact (SharpPeriods.Language.definable_iff _).mpr ⟨F, D, Cost.atom ha⟩
  obtain ⟨B, E, U, hf, he⟩ := hc _ _ hs T _ hd (bounded_of_data s hs T hv)
  exact ⟨B, E, U, hf, fun _ _ _ _ hg hh => he _ _ _ (.pf _ hg hh)⟩


end SharpLN.Pfaffian
