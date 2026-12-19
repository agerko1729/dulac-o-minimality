module

public import SharpPfaffian.Geometry.ScalarEnvelope
public import SharpPfaffian.Geometry.Charges

@[expose] public section

/-!
# Tables for selected scalar solutions

The intermediate filtration can use all regular graphs.
Transferring its costs to tables means that any subfamily
of scalar solutions can be charged in its own language.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Extension Set

set_option autoImplicit false

noncomputable section

variable {A L : Assignment} {R : Blocks} {e u v r U V : ℕ → ℕ}

/-- Tabulation preserving the distinction between format and exponent. -/
def Tabulates (A : Assignment) (R : Blocks) (u e : ℕ → ℕ) :=
  ∀ n X F D, Cost A n X F D → table compress (sources R) n X (u F) ((D+2)^e F)

theorem power_twice (D a b : ℕ) : ((D+2)^a+2)^b ≤ (D+2)^((a+2)*b) := by
  have hp := Nat.mul_le_mul_left ((D+2)^a) (show 4 ≤ (D+2)^2 from Nat.pow_le_pow_left (show 2 ≤ D+2 by omega) 2)
  rw [← pow_add] at hp
  have hn : 1 ≤ (D+2)^a := Nat.one_le_pow _ _ (by omega)
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by omega) _

def scalarFormat (v u : ℕ → ℕ) := u ∘ padded u ∘ smoothFormat v

def scalarExponent (v r u e : ℕ → ℕ) (F : ℕ) :=
  ((smoothExponent r F+2) * recoveryExponent e (smoothFormat v F)+2) *
    e (padded u (smoothFormat v F))

theorem scalarFormat_primrec (pv : Primrec v) (pu : Primrec u) : Primrec (scalarFormat v u) :=
  pu.comp ((padded_primrec pu).comp (smoothFormat_primrec pv))

theorem scalarFormat_mono (mv : Monotone v) (mu : Monotone u) : Monotone (scalarFormat v u) :=
  mu.comp ((padded_mono mu).comp (smoothFormat_mono mv))

theorem scalar_charges (smooth : DenseSmooth A v r) (hc : Charges (adjoin A (RegularGraphs A)) R U V)
    (cells : CellEstimate (Cost (Seed (adjoin A (RegularGraphs A)) R)) e u)
    (tab : Tabulates (Seed (adjoin A (RegularGraphs A)) R) R u e) :
    Charges (ScalarGraphs A) R (scalarFormat v u) (scalarExponent v r u e) := by
  refine ⟨?_,?_,?_⟩
  · rintro n X F D h
    cases h with
    | graph h => exact h.arity
  · rintro n X F h
    cases h with
    | graph h => exact h.positive.false.elim
  intro n X F D h _
  cases h with
  | @graph p F D G f T q h =>
    obtain ⟨Y,hs,hb,hd,hY⟩ := h.envelope smooth
    have hF : F ≤ smoothFormat v F := le_padded _ _
    have hD : D ≤ (D+2)^smoothExponent r F := by
      have := smooth_degree (show 0 ≤ F by omega) r D
      omega
    have hG := (hc.generator p G F D (.inl h.domain)).enlarge hF hD
    have h' := recover_graph cells h.open_set h.continuous hs hb hd (h.arity.trans hF) hG
      (exact_cost hc.generator hY)
    have hg := h'.enlarge le_rfl (power_twice D _ _)
    exact table_mono (tab _ _ _ _ hg) le_rfl (power_twice D _ _)

theorem charges_subfamily (h : ∀ n X F D, L n X F D → A n X F D)
    (hc : Charges A R U V) : Charges L R U V :=
  ⟨fun _ _ _ _ hx => hc.arity _ _ _ _ (h _ _ _ _ hx),
    fun _ _ _ hx => hc.zero _ _ _ (h _ _ _ _ hx),
    fun _ _ _ _ hx => hc.atom _ _ _ _ (h _ _ _ _ hx)⟩

end
end SharpLN.Triangular
