module

public import SharpLN.ChartBlocks
public import SharpLN.GeneratorCharts
public import SharpLN.CompactPatchSigns
public import SharpLN.PrefixTables

@[expose] public section

/-!
# Relatively closed chart blocks on open test domains

The parameters stay inside their real rectangle and
the last output coordinates are strictly positive.
A bounded family of affine inequalities represents
the ambient support as a single positive level.
-/

namespace SharpLN.Presentation

open LN Annular Set MvPolynomial
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {B a b c D n : ℕ}

theorem LevelCosts.mono {f : RealSpace n → ℝ} (hf : LevelCosts f c) (h : c ≤ D) :
    LevelCosts f D :=
  ⟨hf.continuous,fun r => (hf.lower r).mono h,fun r => (hf.upper r).mono h⟩

def affineMin (p : Fin c → MvPolynomial (Fin n) ℝ) := testsMin (List.ofFn p)

theorem affineMin_pos (p : Fin c → MvPolynomial (Fin n) ℝ) (x : RealSpace n) :
    0 < affineMin p x ↔ ∀ i, 0 < eval x (p i) := by
  rw [affineMin,testsMin_pos]
  exact ⟨fun h i => h _ (List.mem_ofFn.mpr ⟨i,rfl⟩),fun h _ hp =>
    let ⟨i,he⟩ := List.mem_ofFn.mp hp
    he ▸ h i⟩

theorem affineMin_levels {p : Fin c → MvPolynomial (Fin n) ℝ}
    (hp : ∀ i, (p i).totalDegree ≤ 1) : LevelCosts (affineMin p) (2*c) := by
  apply (testsMin_levels (List.ofFn p)).mono
  rw [List.map_ofFn,List.sum_ofFn]
  calc
    _ ≤ ∑ _ : Fin c, 2 := Finset.sum_le_sum fun i _ => Nat.add_le_add_right (hp i) _
    _ = _ := by simp [mul_comm]

variable (U : Rectangle B) (y : U.states → RealSpace (a+b))

def outputIndex (U : Rectangle B) (a b : ℕ) :=
  (right a b).trans (left (a+b) (hidden U))

def chartMargin (a b : ℕ) (x : RealSpace (a+b+hidden U)) :=
  min (affineMin (fun i => X (paramIndex U (a+b) i) - C (U.lo i)) x)
    (min (affineMin (fun i => C (U.hi i) - X (paramIndex U (a+b) i)) x)
      (affineMin (fun i => X (outputIndex U a b i)) x))

theorem chartMargin_levels : LevelCosts (chartMargin U a b) (2*U.dim+(2*U.dim+2*b)) := by
  apply LevelCosts.min
  · exact affineMin_levels fun i => (totalDegree_sub _ _).trans (by simp)
  apply LevelCosts.min
  · exact affineMin_levels fun i => (totalDegree_sub _ _).trans (by simp)
  exact affineMin_levels fun i => by simp

def chartTube (a b : ℕ) := {x | 0 < chartMargin U a b x}

theorem chartTube_iff (x : RealSpace (a+b+hidden U)) :
    x ∈ chartTube U a b ↔ project (paramIndex U (a+b)) x ∈ U.box ∧
      ∀ i, 0 < project (outputIndex U a b) x i := by
  simp only [chartTube,mem_ofPred_eq,chartMargin,lt_min_iff,affineMin_pos,eval_sub,eval_C,eval_X,sub_pos]
  exact ⟨fun h => ⟨fun i => ⟨h.1 i,h.2.1 i⟩,h.2.2⟩,fun h =>
    ⟨fun i => (h.1 i).1,fun i => (h.1 i).2,h.2⟩⟩

def chartState := chartTube U a b ∩ chartPoint U y '' U.box

theorem chartState_block (hy : ∀ i, U.test B (fun x => y x i)) :
    ChartBlocks (a+b+hidden U) (chartTube U a b) (chartState U y) (a+b+hidden U+3*B) 1 :=
  ChartBlocks.state U y _ hy (fun x hx => ((chartTube_iff U x).mp hx).1)

theorem chartState_closed (hy : ∀ i, U.test B (fun x => y x i)) :
    chartState U y = chartTube U a b ∩ closure (chartState U y) := by
  let f := chartPoint U y
  let p := project (paramIndex U (a+b))
  have hc : ContinuousOn f U.box := continuousOn_pi.mpr fun i =>
    Output.continuousOn (Morse.box_open _ _) (U.both le_rfl).within (chartPoint_tests U y le_rfl hy i)
  have hf : ContinuousOn (f ∘ p) (chartTube U a b) :=
    hc.comp (continuous_project _).continuousOn (fun x hx => ((chartTube_iff U x).mp hx).1)
  refine Subset.antisymm (fun _ hx => ⟨hx.1,subset_closure hx⟩) ?_
  rintro z ⟨hz,hz'⟩
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp hz'
  have he (i : ℕ) : (f ∘ p) (v i) = v i := by
    obtain ⟨x,_,hx⟩ := (hv i).2
    rw [← hx]
    change f (project (paramIndex U _) (chartPoint U y x)) = _
    rw [chartPoint_param]
  have hg := (hf z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨ht,Filter.Eventually.of_forall (fun i => (hv i).1)⟩)
  have ht' : Filter.Tendsto ((f ∘ p) ∘ v) Filter.atTop (𝓝 z) := by
    rw [show (f ∘ p) ∘ v = v from funext he]
    exact ht
  exact ⟨hz,p z,((chartTube_iff U z).mp hz).1,tendsto_nhds_unique hg ht'⟩

theorem chartState_image :
    project (left a b) '' project (left (a+b) (hidden U)) '' chartState U y = chartImage U y := by
  have he (x) : project (outputIndex U a b) (chartPoint U y x) = project (right a b) (y x) :=
    congrArg (project (right a b)) (chartPoint_out U y x)
  ext z
  constructor
  · rintro ⟨_,⟨_,⟨hz,x,hx,rfl⟩,rfl⟩,rfl⟩
    have hv := ((chartTube_iff U _).mp hz).2
    rw [he] at hv
    rw [chartPoint_out]
    exact ⟨x,⟨hx,hv⟩,rfl⟩
  · rintro ⟨x,⟨hx,hv⟩,rfl⟩
    have ht : chartPoint U y x ∈ chartTube U a b := by
      rw [chartTube_iff,chartPoint_param,he]
      exact ⟨hx,hv⟩
    exact ⟨y x,⟨_,⟨ht,x,hx,rfl⟩,chartPoint_out U y x⟩,rfl⟩

end

end SharpLN.Presentation
