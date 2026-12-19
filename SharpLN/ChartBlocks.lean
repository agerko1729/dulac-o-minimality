module

public import SharpLN.ReflectedBoxes
public import SharpLN.ExponentialBoxes

@[expose] public section

/-!
# Real graphs with all normalized chain entries retained

On the chart boxes the tangent planes of these graphs
can be computed from ambient coordinates. The original
outputs occupy the leading coordinates, followed by the
parameters and the real and imaginary parts of the chain.
-/

namespace SharpLN.Presentation

open LN Filtration Set Annular

set_option autoImplicit false

noncomputable section

variable {B a : ℕ}

abbrev hidden (U : Rectangle B) := U.dim+(U.length+U.length)

def chartPoint (U : Rectangle B) (y : U.states → RealSpace a) (x : U.states) :
    RealSpace (a+hidden U) :=
  join (y x,join (x,join (fun j => (U.entry x j).re,fun j => (U.entry x j).im)))

def paramIndex (U : Rectangle B) (a : ℕ) :=
  (left U.dim (U.length+U.length)).trans (right a (hidden U))

theorem chartPoint_param (U : Rectangle B) (y : U.states → RealSpace a) (x : U.states) :
    project (paramIndex U a) (chartPoint U y x) = x := by
  change project (left _ _) (project (right _ _) (chartPoint U y x)) = _
  rw [chartPoint,right_join,left_join]

theorem chartPoint_out (U : Rectangle B) (y : U.states → RealSpace a) (x : U.states) :
    project (left a (hidden U)) (chartPoint U y x) = y x := left_join _ _

/-- On every source the ambient restriction has already
been imposed by the compact polynomial support. -/
inductive ChartBlocks : Blocks where
  | state {B a : ℕ} (U : Rectangle B) (y : U.states → RealSpace a)
      (W : Set (RealSpace (a+hidden U))) :
      (∀ i, U.test B (fun x => y x i)) → W ⊆ project (paramIndex U a) ⁻¹' U.box →
      ChartBlocks (a+hidden U) W (W ∩ chartPoint U y '' U.box) (a+hidden U+3*B) 1
  | exp : ChartBlocks 2 univ expGraph 2 1

private theorem test_join {B s t : ℕ} (U : Rectangle B)
    (x : U.states → RealSpace s) (y : U.states → RealSpace t)
    (hx : ∀ i, U.test B (fun z => x z i)) (hy : ∀ j, U.test B (fun z => y z j)) :
    ∀ k, U.test B (fun z => join (x z,y z) k) := by
  intro k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simpa only [join,Fin.append_left] using hx i
  · simpa only [join,Fin.append_right] using hy j

theorem chartPoint_tests {D : ℕ} (U : Rectangle B) (y : U.states → RealSpace a)
    (h : 3*B ≤ D) (hy : ∀ i, U.test B (fun x => y x i)) :
    ∀ i, (U.both h).test D (fun x => chartPoint U y x i) := by
  have hg := U.chain.format_ge
  unfold chartPoint
  apply test_join (U.both h) y
  · exact fun i => Output.mono (U.test_both h (hy i)) (by omega)
  apply test_join (U.both h) id
  · exact fun i => Output.mono (Output.coordinate i) (by omega)
  exact test_join (U.both h) _ _
    (fun j => Output.mono (U.test_parts h j).1 (by omega))
    (fun j => Output.mono (U.test_parts h j).2 (by omega))

theorem chart_panels (V : ℕ → ℕ) : BlockPanels ChartBlocks true V := by
  classical
  intro F n W H f d hr hn hh ρ hp
  cases hr with
  | @state B a U y W hy hW =>
    let L := panelLevel V F
    let D := panelBudget V F
    have hD : 3*B ≤ D := by unfold D panelBudget; omega
    have hL : 1 ≤ L := (panel_bounds V hn).2.1
    have ha : a+hidden U ≤ (a+hidden U)*L := Nat.le_mul_of_pos_right _ hL
    let P : Panel (a+hidden U) L D true := {
      chart := U.both hD
      dim := le_trans (show U.dim ≤ a+hidden U by unfold hidden; omega) ha
      length := by rw [Rectangle.both_length]; exact (show U.length+U.length ≤ a+hidden U by unfold hidden; omega).trans ha
      point := chartPoint U y
      out := chartPoint_tests U y hD hy
      t := 0
      extra := Nat.zero_le _
      check := fun _ => 0
      tests := fun i => i.elim0
      rows := ∅
      allowed := fun _ => rfl }
    refine ⟨{P},by simp; have := Charts.budget_ge V F; omega,?_,?_⟩
    · intro Q hQ x hx _ hx'
      obtain rfl := Finset.mem_singleton.mp hQ
      exact ⟨hx',x,hx,rfl⟩
    · rintro _ ⟨_,x,hx,rfl⟩ _
      exact ⟨P,Finset.mem_singleton_self _,x,hx,⟨fun i => i.elim0,by simp [P,validRows]⟩,rfl⟩
  | exp =>
    have ht := panel_bounds V hn
    have h := panels_rows (r := true) ht.1 ht.2.1 ht.2.2.1 hp {(0,1)} (fun _ => rfl)
    have he : {y : RealSpace 2 | validRows {(0,1)} y} = expGraph := by ext; simp [validRows,expGraph]
    rw [he] at h
    exact h.mono (by have := Charts.budget_ge V F; omega)

theorem chart_sources_of_ordinary {E₀ : ℕ → ℕ} (hp : Primrec E₀) (h : OrdinaryEstimate E₀) :
    ∃ E, Primrec E ∧ Monotone E ∧ SourceEstimate ChartBlocks E := by
  obtain ⟨E,he,hE⟩ := product_of_ordinary hp h
  let K := panelExponent id (boxExponent E)
  have hk : Primrec K := panelExponent_primrec .id (boxExponent_primrec he)
  have hs : SourceEstimate ChartBlocks K := sources_of_boxes (chart_panels id) (exponential_boxes hE)
  refine ⟨AnnularRecursion.runningMax K,AnnularRecursion.runningMax_primrec hk,
    monotone_nat_of_le_succ (fun _ => le_max_right _ _),?_⟩
  intro n X F D hX
  exact (hs n X F D hX).trans
    (Nat.cast_le.mpr (Nat.pow_le_pow_right (by omega) (AnnularRecursion.le_runningMax K le_rfl)))

end

end SharpLN.Presentation
