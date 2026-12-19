module

public import SharpLN.ChartTubes
public import SharpLN.OpenBlocks

@[expose] public section

/-!
# Bounds for tables of LN generators on normalized graphs

Both the chart count and the number of coordinates eliminated
depend only on the generator budget. All chart costs can
therefore be absorbed into one primitive recursive function.
-/

namespace SharpLN.Presentation

open LN Filtration Set Annular Arity

set_option autoImplicit false

noncomputable section

variable {B a b k : ℕ} {E U V K : ℕ → ℕ}

def stateBudget (E : ℕ → ℕ) (k : ℕ) := k+k+2*(k+3)^atomExponent E k

theorem stateBudget_primrec (he : Primrec E) : Primrec (stateBudget E) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp .id .id) (Primrec.nat_mul.comp (.const _)
    ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.nat_add.comp .id (.const _))
      (atomExponent_primrec he)))

def imageBudget (E U V : ℕ → ℕ) (k : ℕ) :=
  iter (projectionGrow U V) (stateBudget E k) k

theorem imageBudget_primrec (he : Primrec E) (hu : Primrec U) (hv : Primrec V) :
    Primrec (imageBudget E U V) :=
  (iter_primrec (projectionGrow_primrec hu hv)).comp (stateBudget_primrec he) .id

theorem imageBudget_ge (k : ℕ) : k ≤ imageBudget E U V k :=
  (show k ≤ stateBudget E k by unfold stateBudget; omega).trans (iter_le _ _ _)

theorem chart_image_table (src : SourceEstimate ChartBlocks E) (he : Monotone E)
    (cov : CoverBounds (sources ChartBlocks) compress U V) (hu : Monotone U) (hv : Monotone V)
    (T : Rectangle B) (y : T.states → RealSpace (a+b)) (hy : ∀ i, T.test B (fun x => y x i))
    (hk : a+2*b+6*B ≤ k) :
    table compress (sources ChartBlocks) a (chartImage T y) (imageBudget E U V k)
      (3^imageBudget E U V k) := by
  let F := a+b+hidden T+3*B
  let d := 2*T.dim+(2*T.dim+2*b)
  let f := stateBudget E k
  have hp := T.chain.format_ge
  have hn : T.dim ≤ B := by simpa using T.chain.dim_le
  have hm := T.chain.length_le
  have hg : F ≤ k := by unfold F hidden; omega
  have hd : d ≤ k := by unfold d; omega
  have hs := src.open_block (chartMargin_levels (a := a) (b := b) T)
    (show a+b+hidden T ≤ F by unfold F; omega) (by unfold F; omega)
    (chartState_block T y hy) (chartState_closed T y hy)
  have hD : atomDegree E F (1+d) ≤ (k+3)^atomExponent E k :=
    ((atom_degree E F (1+d)).trans (Nat.pow_le_pow_left (show 1+d+2 ≤ k+3 by omega) _)).trans
      (Nat.pow_le_pow_right (by omega) (atomExponent_mono he hg))
  have hf : 2*atomDegree E F (1+d) ≤ f := by unfold f stateBudget; omega
  have ht : table compress (sources ChartBlocks) (a+b+hidden T) (chartState T y) f (3^f) :=
    table_mono hs (by unfold f stateBudget; omega)
      (hf.trans ((Nat.le_succ f).trans (index_le_power (by omega) f)))
  have hc := cov.prefix hu hv b (cov.prefix hu hv (hidden T) ht)
  rw [chartState_image,← iter_append] at hc
  have ha := iter_mono (projectionGrow U V) f (show hidden T+b ≤ k by unfold F at hg; omega)
  exact table_mono hc ha (power_le (by omega) ha)

def generatorBudget (K : ℕ → ℕ) (F : ℕ) :=
  5*F + 6*Charts.size 1 F (Charts.budget K F) + Charts.budget K F

theorem generatorBudget_primrec (hk : Primrec K) : Primrec (generatorBudget K) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const _) .id)
    (Primrec.nat_mul.comp (.const _) ((Charts.size_primrec (Charts.budget_primrec hk)).comp (.const 1) .id)))
    (Charts.budget_primrec hk)

def chartBudget (K E U V : ℕ → ℕ) (F : ℕ) :=
  2 * imageBudget E U V (generatorBudget K F) + U F + V F

theorem chartBudget_primrec (hk : Primrec K) (he : Primrec E) (hu : Primrec U) (hv : Primrec V) :
    Primrec (chartBudget K E U V) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const _)
    ((imageBudget_primrec he hu hv).comp (generatorBudget_primrec hk))) hu) hv

/-- A common monotone bound for projected graph tables
and the compact cover estimates used in constructing them. -/
theorem chart_tables (hc : Charts.Counts K) (src : SourceEstimate ChartBlocks E) (he : Monotone E)
    (cov : CoverBounds (sources ChartBlocks) compress U V) (hu : Monotone U) (hv : Monotone V)
    (pk : Primrec K) (pe : Primrec E) (pu : Primrec U) (pv : Primrec V) :
    ∃ H, Primrec H ∧ Monotone H ∧ CoverBounds (sources ChartBlocks) compress H H ∧
      GraphTables ChartBlocks H H := by
  let J := chartBudget K E U V
  let H := AnnularRecursion.runningMax J
  have hi {a b : ℕ} (h : a ≤ b) : J a ≤ H b := AnnularRecursion.le_runningMax J h
  refine ⟨H,AnnularRecursion.runningMax_primrec (chartBudget_primrec pk pe pu pv),
    monotone_nat_of_le_succ (fun _ => le_max_right _ _),cov.enlarge ?_ ?_,?_⟩
  · exact fun f => (show U f ≤ J f by unfold J chartBudget; omega).trans (hi le_rfl)
  · exact fun f => (show V f ≤ J f by unfold J chartBudget; omega).trans (hi le_rfl)
  intro n C δ g F hG
  let k := generatorBudget K F
  let f := imageBudget E U V k
  have hf : k ≤ f := imageBudget_ge _
  have hn : n+1 ≤ F := arity_le_graph_budget hG
  have hg : n+1 ≤ f := (show n+1 ≤ k by unfold k generatorBudget; omega).trans hf
  obtain ⟨s,hs,hs'⟩ := graph_parts hG (Charts.of_graph hc hG true)
  have ht : ∀ M ∈ s, table compress (sources ChartBlocks) (n+1) (graphPart M g) f (3^f) := by
    intro M _
    obtain ⟨T,b,y,hb,hy,hT⟩ := graphPart_chart M hG
    rw [← hT]
    exact chart_image_table src he cov hu hv T y hy (by unfold k generatorBudget; omega)
  have hh := table_biUnion s (fun M => graphPart M g) hg ht
  have hw : f+f ≤ H (max 2 F) :=
    (show f+f ≤ J F by unfold J chartBudget f k; omega).trans (hi (le_max_right _ _))
  have hsize : s.card ≤ 3^f := by
    have hk : Charts.budget K F ≤ k := Nat.le_add_left _ _
    exact ((hs.trans (hk.trans hf)).trans (Nat.le_succ f)).trans (index_le_power (by omega) f)
  rw [hs']
  refine table_mono hh (by omega) ?_
  have hp := Nat.mul_le_mul_right (3^f) hsize
  rw [← pow_add] at hp
  exact hp.trans (power_le (by omega) hw)

end

end SharpLN.Presentation
