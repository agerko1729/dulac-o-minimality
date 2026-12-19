module

public import SharpPfaffian.Geometry.ScalarRestriction
public import SharpPfaffian.Geometry.RecoveryCost

@[expose] public section

/-!
# A thin envelope of a scalar graph

Intersect the smooth open loci of the extended coefficients.
Off that intersection retain the entire exceptional set.
On it retain only the regular graph. The resulting envelope
is thin, and it has a charge in the regular expansion.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Set

set_option autoImplicit false

noncomputable section

variable {p F D : ℕ} {A : Assignment} {v r : ℕ → ℕ}
  {G : Set (RealSpace p)} {f : RealSpace p → ℝ}
  {T : Fin p → Set (RealSpace (p+1))} {q : Fin p → RealSpace (p+1) → ℝ}

def smoothFormat (v : ℕ → ℕ) := padded (fun F => v (F+1))

def smoothExponent (r : ℕ → ℕ) := padded (fun F => F+2*r (F+1))

theorem smoothFormat_primrec (hp : Primrec v) : Primrec (smoothFormat v) :=
  padded_primrec (hp.comp .succ)

theorem smoothExponent_primrec (hp : Primrec r) : Primrec (smoothExponent r) :=
  padded_primrec (Primrec.nat_add.comp .id (Primrec.nat_mul.comp (.const 2) (hp.comp .succ)))

theorem smoothFormat_mono (hm : Monotone v) : Monotone (smoothFormat v) :=
  padded_mono (fun _ _ h => hm (Nat.succ_le_succ h))

theorem smoothExponent_mono (hm : Monotone r) : Monotone (smoothExponent r) :=
  padded_mono (fun _ _ h => Nat.add_le_add h (Nat.mul_le_mul_left _ (hm (Nat.succ_le_succ h))))

theorem smooth_degree (hp : p ≤ F) (r : ℕ → ℕ) (D : ℕ) :
    6*(D+1+p*(2*D+1+2)^r (F+1)) ≤ (D+2)^smoothExponent r F := by
  have hf := Arity.index_le_power (show 2 ≤ D+2 by omega) F
  have hs := Nat.mul_le_mul (show p ≤ (D+2)^F by omega)
    (Nat.pow_le_pow_left (show 2*D+1+2 ≤ (D+2)^2 by nlinarith) (r (F+1)))
  rw [← pow_mul,← pow_add] at hs
  have h := padding (fun F => F+2*r (F+1)) F D
  change 64*((D+2)^(F+2*r (F+1))+D+F+1) ≤ (D+2)^smoothExponent r F at h
  omega

theorem Scalar.envelope (h : Scalar A G f T q F D) (smooth : DenseSmooth A v r) :
    ∃ Y : Set (RealSpace (p+1)), sectionGraph G f ⊆ Y ∧ Y ⊆ Fin.init ⁻¹' G ∧ Dense Yᶜ ∧
      Cost (adjoin A (RegularGraphs A)) (p+1) Y (smoothFormat v F) ((D+2)^smoothExponent r F) := by
  have hn := h.arity
  choose V ho hd hc hr using fun k => smooth _ _ _ _ (Nat.succ_le_succ hn) (total_cost hn (h.coefficient k))
  let U := ⋂ k, V k
  let S : Set (RealSpace (p+1)) := Fin.init ⁻¹' G
  let W := S ∩ U
  let Z := S ∩ Uᶜ
  let Y := (W ∩ sectionGraph G f) ∪ Z
  have hU : IsOpen U := isOpen_iInter_of_finite ho
  have hD : Dense U := dense_iInter_of_isOpen ho hd
  have hW : IsOpen W := (h.open_set.preimage CellChart.init_cont).inter hU
  have ht : Dense Yᶜ := (hD.inter_of_isOpen_left (section_thin G f) hU).mono fun _ hx hy =>
    hy.elim (fun hs => hx.2 hs.2) (fun hz => hz.2 hx.1)
  refine ⟨Y,?_,fun _ hx => hx.elim (fun hs => hs.1.1) (fun hz => hz.1),ht,?_⟩
  · intro x hx
    by_cases hu : x ∈ U
    · exact .inl ⟨⟨hx.1,hu⟩,hx⟩
    · exact .inr ⟨hx.1,hu⟩
  let a := smoothFormat v F
  let b := p*(2*D+1+2)^r (F+1)
  have ha : F+1 ≤ a := by dsimp [a,smoothFormat,padded]; omega
  have hv : v (F+1) ≤ a := by dsimp [a,smoothFormat,padded]; omega
  have hc' : Cost A (p+1) U a b := by
    have hj := cost_every (fun k x => x ∈ V k) (show p+1 ≤ a by omega) (fun k => (hc k).enlarge hv le_rfl)
    have he : {x | ∀ k, x ∈ V k} = U := by ext; simp [U]
    simpa only [he,Fintype.card_fin] using hj
  have hS : Cost A (p+1) S a D := h.domain.last.enlarge ha le_rfl
  have hz : Cost A (p+1) Z a (D+b) := (hS.inter hc'.compl).enlarge (max_le le_rfl le_rfl) le_rfl
  have hw := h.regular_graph hW inter_subset_left (fun k x hx => hr k x (mem_iInter.mp hx.2 k))
    ha (show 2*D+1 ≤ 2*D+1+b by omega) ((hS.inter hc').enlarge (max_le le_rfl le_rfl) (by omega))
  have hz' : Cost (adjoin A (RegularGraphs A)) (p+1) Z a (D+b) := .atom (.inl hz)
  have hw' : Cost (adjoin A (RegularGraphs A)) (p+1) (W ∩ sectionGraph G f) a (2*D+1+b) := .atom (.inr hw)
  have he := smooth_degree (show p ≤ F by omega) r D
  exact (hw'.union hz').enlarge (max_le le_rfl le_rfl) (by unfold b; omega)

end
end SharpLN.Triangular
