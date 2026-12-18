module

public import SharpLN.MarginPanels
public import SharpLN.PanelBounds
public import SharpLN.MarginCriterion

/-!
# Reduction for compact LN and exponential block products

Induction on block products preserves a charged common
chain format, even if a product contains arbitrarily many
zero-dimensional free factors. Only the graph blocks
increase the number of parametrizations.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Presentation

noncomputable section

open LN Filtration Set Annular

variable {n b f d F D : ℕ} {X W H : Set (RealSpace n)} {r : Bool} {V E : ℕ → ℕ}
  {R : Blocks} {ρ : ℝ}

def panelLevel (V : ℕ → ℕ) (F : ℕ) := 2*Charts.size 1 F (Charts.budget V F) + 4

def panelBudget (V : ℕ → ℕ) (F : ℕ) := F * panelLevel V F + F + 2

def panelCount (V : ℕ → ℕ) (F : ℕ) := (Charts.budget V F)^F

def panelExponent (V E : ℕ → ℕ) (F : ℕ) :=
  panelCount V F + 1 + (panelBudget V F + 2) * E (panelBudget V F)

theorem panelLevel_primrec (hv : Primrec V) : Primrec (panelLevel V) :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (.const _)
    ((Charts.size_primrec (Charts.budget_primrec hv)).comp (.const 1) .id)) (.const _)

theorem panelBudget_primrec (hv : Primrec V) : Primrec (panelBudget V) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp .id (panelLevel_primrec hv)) .id) (.const _)

theorem panelCount_primrec (hv : Primrec V) : Primrec (panelCount V) :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Charts.budget_primrec hv) .id

theorem panelExponent_primrec (hv : Primrec V) (he : Primrec E) : Primrec (panelExponent V E) :=
  Primrec.nat_add.comp (Primrec.succ.comp (panelCount_primrec hv))
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (panelBudget_primrec hv) (.const _)) (he.comp (panelBudget_primrec hv)))

theorem panel_bounds (V : ℕ → ℕ) (h : n ≤ F) :
    2 ≤ panelBudget V F ∧ 1 ≤ panelLevel V F ∧ n ≤ panelBudget V F ∧ n * panelLevel V F ≤ panelBudget V F := by
  have := Nat.mul_le_mul_right (panelLevel V F) h
  have hL : 1 ≤ panelLevel V F := by unfold panelLevel; omega
  unfold panelBudget
  omega

inductive LNBlocks : Blocks where
  | ln {n k : ℕ} {C : Cell n} {δ : ℝ} {g : Space n → ℂ} :
      GraphBudget C δ g k → LNBlocks (n+1+1) {y | 0 < y (Fin.last _)} (marginGraph C g) (max 2 k + 1) 1

def BlockPanels (R : Blocks) (r : Bool) (V : ℕ → ℕ) :=
  ∀ F n W H f d, R n W H f d → n ≤ F → f ≤ F →
    ∀ ρ : ℝ, 0 < ρ → Panels (panelLevel V F) (panelBudget V F) (Charts.budget V F) r W H ρ

theorem ln_panels (hv : Charts.Counts V) : BlockPanels LNBlocks r V := by
  intro F n W H f d hr hn hh ρ hp
  cases hr with
  | @ln a k C δ g hg =>
    have hk : k ≤ F := by omega
    have hG : GraphBudget C δ g F := by
      obtain ⟨hp, hl, h₁, h₂, h₃, c, t, h₄, h₅, h₆⟩ := hg
      exact ⟨hp, hl, h₁, h₂, h₃, c, t, h₄, h₅, h₆.trans (Nat.cast_le.mpr hk)⟩
    exact panels_margin hG (Charts.of_graph hv hG true) le_rfl (panel_bounds V hn).2.2.2 hp

theorem mixed_panels (hv : Charts.Counts V) : BlockPanels MarginBlocks true V := by
  intro F n W H f d hr hn hh ρ hp
  cases hr with
  | ln hg => exact ln_panels hv F _ _ _ _ _ (.ln hg) hn hh ρ hp
  | exp =>
    have ht := panel_bounds V hn
    have h := panels_rows (r := true) ht.1 ht.2.1 ht.2.2.1 hp {(0, 1)} (fun _ => rfl)
    have he : {y : RealSpace 2 | validRows {(0, 1)} y} = expGraph := by ext; simp [validRows, expGraph]
    rw [he] at h
    exact h.mono (by have := Charts.budget_ge V F; omega)

theorem BlockProduct.panels (hb : BlockPanels R r V) (hr : BlockProduct R n W H b f d)
    (hn : n ≤ F) (hf : f ≤ F) (hp : 0 < ρ) :
    Panels (panelLevel V F) (panelBudget V F) ((Charts.budget V F)^b) r W H ρ := by
  induction hr with
  | free n =>
    have ht := panel_bounds V hn
    have h := panels_rows (r := r) ht.1 ht.2.1 ht.2.2.1 hp ∅ (by simp)
    simpa [validRows] using h
  | block h =>
    rw [pow_one]
    exact hb F _ _ _ _ _ h hn ((le_max_right _ _).trans hf) ρ hp
  | prod _ _ ih₁ ih₂ =>
    rw [pow_add]
    exact (ih₁ (by omega) (by omega)).product (ih₂ (by omega) (by omega)) (panel_bounds V hn).2.2.2

private theorem absorb (d t : ℕ) : d + 2 + t ≤ (d+2)^(t+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ]
    exact (show d + 2 + (t+1) ≤ (d+2+t)*2 by omega).trans (Nat.mul_le_mul ih (by omega))

theorem sources_of_boxes (hb : BlockPanels R r V) (he : BoxBound r E) :
    SourceEstimate R (panelExponent V E) := by
  intro n X F D hs
  obtain ⟨hn, W, H, b, f, d, c, S, hprod, hcount, hf, hd, _, hw, hc, rfl⟩ := hs
  obtain ⟨ρ, hρ⟩ := S.isCompact.isBounded.subset_ball (0 : RealSpace n)
  let t := max 1 ρ
  have ht : 0 < t := zero_lt_one.trans_le (le_max_left _ _)
  have ht' (x) (hx : x ∈ (S : Set (RealSpace n))) (i) : |x i| < t := by
    change ‖x i‖ < t
    refine ((norm_le_pi_norm _ _).trans_lt ?_).trans_le (le_max_right _ _)
    simpa using Metric.mem_ball.mp (hρ hx)
  have hr := (hprod.panels hb hn hf ht).mono (show (Charts.budget V F)^b ≤ panelCount V F from
    Nat.pow_le_pow_right (by have := Charts.budget_ge V F; omega) hcount)
  have h := panel_bounds V hn
  have hz := hr.bound he (hc.mono (show c ≤ D by omega)) h.2.2.1 h.2.2.2 hw ht'
  refine hz.trans (Nat.cast_le.mpr ?_)
  rw [panelExponent, pow_add, pow_mul]
  refine Nat.mul_le_mul ((Nat.le_add_left _ _).trans (absorb _ _)) (Nat.pow_le_pow_left ?_ _)
  simpa only [show D + 2 + (panelBudget V F + 1) = D + panelBudget V F + 3 by omega,
    show panelBudget V F + 1 + 1 = panelBudget V F + 2 by omega] using absorb D (panelBudget V F + 1)

/-- No exponential rows are needed in the products of LN margins. -/
theorem ln_sources_of_ordinary {E₀ : ℕ → ℕ} (hp : Primrec E₀) (h : OrdinaryEstimate E₀) :
    ∃ P, Primrec P ∧ SourceEstimate LNBlocks P := by
  obtain ⟨E, he, hE⟩ := product_of_ordinary hp h
  exact ⟨_, panelExponent_primrec (Charts.countBound_primrec hp) (signExponent_primrec he),
    sources_of_boxes (ln_panels (Charts.counts_of_ordinary (h 1))) (boxes_of_products hE)⟩

/-- For blocks with exponentials the normalized box estimate
has to treat the indicated exponential equations jointly. -/
theorem mixed_sources_of_boxes (hv : Charts.Counts V) (he : BoxBound true E) :
    SourceEstimate MarginBlocks (panelExponent V E) :=
  sources_of_boxes (mixed_panels hv) he

end

end SharpLN.Presentation
