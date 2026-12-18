module

public import SharpLN.UnboundedBlockProducts

/-!
# Tests on independent original LN and exponential graphs

A single positive margin is inserted for each LN factor
and projected away. The number of free real variables
only enters the ambient dimension.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Presentation

noncomputable section

open LN Annular Filtration Set

inductive GraphBlocks : Blocks where
  | ln {n k : ℕ} {C : Cell n} {δ : ℝ} {g : Space n → ℂ} :
      GraphBudget C δ g k → GraphBlocks (n+1) univ (graph C g) (max 2 k) 1
  | exp : GraphBlocks 2 univ expGraph 2 1

variable {n m b f d F D : ℕ} {H W S : Set (RealSpace n)}

private theorem signs_all {d : ℕ} : Signs (univ : Set (RealSpace n)) d :=
  ⟨∅, by simp, by simp, by simp⟩

private theorem signs_pos (i : Fin n) : Signs {x : RealSpace n | 0 < x i} 1 := by
  classical
  refine ⟨{MvPolynomial.X i}, by simp, by simp, fun x y h => ?_⟩
  simpa using (h _ (Finset.mem_singleton_self _)).1

theorem BlockProduct.insertMargins (h : BlockProduct GraphBlocks n W H b f d) :
    ∃ m ≤ n+b, ∃ (e : Fin n ↪ Fin m) (V G : Set (RealSpace m)) (k : ℕ),
      BlockProduct MarginBlocks m V G b k d ∧ k ≤ f+1 ∧ Signs V b ∧ G ⊆ V ∧ project e '' G = H := by
  induction h with
  | free n =>
    exact ⟨n, le_rfl, Function.Embedding.refl _, univ, univ, n, .free n, by omega, signs_all,
      Subset.rfl, image_id _⟩
  | block h =>
    cases h with
    | @ln n k C δ g hg =>
      exact ⟨n+1+1, le_rfl, left (n+1) 1, _, _, _, .block (MarginBlocks.ln hg), by omega,
        signs_pos _, fun _ hy => hy.1, margin_project C g⟩
    | exp =>
      exact ⟨2, by omega, Function.Embedding.refl _, univ, expGraph, 2, .block MarginBlocks.exp,
        by omega, signs_all, subset_univ _, image_id _⟩
  | prod h₁ h₂ ih₁ ih₂ =>
    obtain ⟨a, ha, u, V, G, k, h₁, hk, hs, hG, he⟩ := ih₁
    obtain ⟨a', ha', u', V', G', k', h₂, hk', hs', hG', he'⟩ := ih₂
    refine ⟨a+a', by omega, joinIndex u u', _, _, _, .prod h₁ h₂, by omega,
      (hs.preimage _).inter (hs'.preimage _), fun _ h => ⟨hG h.1, hG' h.2⟩, ?_⟩
    rw [← he, ← he']
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [← join_split z, project_join]
      simp only [joinSet, mem_inter_iff, mem_preimage, left_join, right_join]
      exact ⟨⟨_, hz.1, rfl⟩, ⟨_, hz.2, rfl⟩⟩
    · rintro ⟨⟨y, hy, he⟩, ⟨z, hz, he'⟩⟩
      refine ⟨join (y,z), ?_, ?_⟩
      · simp [joinSet, hy, hz]
      · rw [project_join, he, he', join_split]

theorem BlockProduct.graph_bound {V E : ℕ → ℕ} {X : Type*} [TopologicalSpace X]
    (h : BlockProduct GraphBlocks n W H b f d) (hv : Charts.Counts V) (he : ProductEstimate E)
    (hn : n ≤ F) (hb : b ≤ F) (hf : f ≤ F) (hs : Signs S D)
    (w : RealSpace n → X) (hc : Continuous w) :
    ENat.card (ConnectedComponents (w '' (S ∩ H))) ≤
      (panelCount V (2*F+1) * (D+F+panelBudget V (2*F+1)+3)^boxExponent E (panelBudget V (2*F+1)) : ℕ) := by
  obtain ⟨m, hm, e, U, G, k, hp, hk, hu, hG, hproj⟩ := h.insertMargins
  let T := project e ⁻¹' S ∩ U
  have ht : Signs T (D+F) := (hs.preimage e).inter (hu.mono hb)
  have hset : w '' (S ∩ H) = (w ∘ project e) '' (T ∩ G) := by
    rw [← hproj]
    ext x
    constructor
    · rintro ⟨_, ⟨hy, z, hz, rfl⟩, rfl⟩
      exact ⟨z, ⟨⟨hy, hG hz⟩, hz⟩, rfl⟩
    · rintro ⟨z, ⟨⟨hy, _⟩, hz⟩, rfl⟩
      exact ⟨project e z, ⟨hy, z, hz, rfl⟩, rfl⟩
  rw [hset]
  exact hp.tested_image (F := 2*F+1) hv he (by omega) (by omega) (by omega) ht inter_subset_right
    _ (hc.comp (continuous_project e))

private theorem growth (d t : ℕ) : d+2+t ≤ (d+2)^(t+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ]
    exact (show d+2+(t+1) ≤ (d+2+t)*2 by omega).trans (Nat.mul_le_mul ih (by omega))

/-- The bound is uniform in the original graph budgets and
polynomial in the sign budget. It holds for every continuous
image, including any coordinate projection. -/
theorem graph_products_of_ordinary {E₀ : ℕ → ℕ} (hp : Primrec E₀) (h : OrdinaryEstimate E₀) :
    ∃ P : ℕ → ℕ, Primrec P ∧ Monotone P ∧
      ∀ (n F D b f d : ℕ) (W H S : Set (RealSpace n)), BlockProduct GraphBlocks n W H b f d →
        n ≤ F → b ≤ F → f ≤ F → Signs S D →
        ∀ (X : Type*) [TopologicalSpace X] (w : RealSpace n → X), Continuous w →
          ENat.card (ConnectedComponents (w '' (S ∩ H))) ≤ ((D+2)^P F : ℕ) := by
  obtain ⟨E, he, hE⟩ := product_of_ordinary hp h
  let V := Charts.countBound E₀
  have hv := Charts.countBound_primrec hp
  let G := fun F : ℕ => 2*F+1
  let a := fun F => panelCount V (G F)
  let k := fun F => panelBudget V (G F)
  let e := fun F => boxExponent E (k F)
  let c := fun F => a F + 1 + (F + k F + 2) * e F
  have hG : Primrec G := Primrec.succ.comp (Primrec.nat_mul.comp (.const _) .id)
  have ha : Primrec a := (panelCount_primrec hv).comp hG
  have hk : Primrec k := (panelBudget_primrec hv).comp hG
  have hh : Primrec c := Primrec.nat_add.comp (Primrec.succ.comp ha)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_add.comp .id hk) (.const _))
      ((boxExponent_primrec he).comp hk))
  refine ⟨AnnularRecursion.runningMax c, AnnularRecursion.runningMax_primrec hh,
    monotone_nat_of_le_succ (fun _ => le_max_right _ _), ?_⟩
  intro n F D b f d W H S hB hn hb hf hs X _ w hw
  have ht := hB.graph_bound (Charts.counts_of_ordinary (h 1)) hE hn hb hf hs w hw
  refine ht.trans (Nat.cast_le.mpr ?_)
  change a F * (D+F+k F+3)^e F ≤ _
  apply le_trans _ (Nat.pow_le_pow_right (by omega) (AnnularRecursion.le_runningMax c le_rfl))
  unfold c
  rw [pow_add, pow_mul]
  refine Nat.mul_le_mul ((Nat.le_add_left _ _).trans (growth _ _)) (Nat.pow_le_pow_left ?_ _)
  simpa only [show D + 2 + (F + k F + 1) = D + F + k F + 3 by omega,
    show F + k F + 1 + 1 = F + k F + 2 by omega] using growth D (F + k F + 1)

end

end SharpLN.Presentation
