module

public import SharpLN.SeparationTests
public import SharpLN.FlagLayers

/-!
# Extending simultaneous choices to closed sign cells

The open conditions are indexed by all assignments of one ray
to each ordered tuple. Their number is immaterial. Only the
individual strong tests enter the cost of the new cuts.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.SmoothSA.Flags

open Set Function FiberDescent Ordinary FlagDirections

noncomputable section

variable {m q k D d n : ℕ} {p : Piece m k} {b η : ℝ}
    (c : Presentation q b η D p) (P : Patch m D) {ι : Type}
    [Fintype ι] [DecidableEq ι] (f : ι → Pol m) (hc : P.Crossing f)
    (hd : ∀ i, (f i).totalDegree ≤ d) {C : ℕ → Finset (E k)}

def testBudget (m q k D d n : ℕ) := testCount k n d * testSize m q D d n

theorem test_budget (hr : P.r+k=m) (hs : P.sourceE ⊆ p.source) (hn : n < k)
    (hD : Fintype.card ι ≤ d) (hC : ∀ j, (C j).card ≤ capacity k (width k j)) :
    PatternBudget Set.univ (fun x (t : Tests ι C n) => test c P f hc hd x t)
      (testBudget m q k D d n) := by
  refine PatternBudget.mono (PatternBudget.of_tests (d := testSize m q D d n) ?_)
    (Nat.mul_le_mul_right _ (test_count hD hC))
  intro i
  simpa only [mem_univ,true_and] using test_cost c P f hc hd hr hs hn i

def layerSize (m q k D d n : ℕ) :=
  testBudget m q k D d n + levels (testBudget m q k D d n)

include hc hd in
theorem add_bands (hb : 0 < b) (hr : P.r+k=m) (hs : P.sourceE ⊆ p.source) (hn : n < k)
    (hv : Avoids C) (hC : ∀ j, (C j).card ≤ capacity k (width k j)) (hD : Fintype.card ι ≤ d)
    {K : Set (Space m)} (hK : IsCompact K) (hi : K ⊆ P.source) :
    AddLayer c P C f K n (layerSize m q k D d n) := by
  classical
  obtain ⟨v₀,hv₀,_⟩ := hv n ⊥ (by simpa using hn)
  let : Nonempty ↥(C n) := ⟨⟨v₀,hv₀⟩⟩
  let Q := slice P f hc hd (n := n)
  let Y := Tuple ι (n+1) → ↥(C n)
  let U (w : Y) := ⋂ a, ⋂ u : Past C n,
    safe c (Q a) (K ∩ (Q a).source) (past u) (w a).val
  have ho (w : Y) : IsOpen (U w) :=
    isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun u =>
      safe_open c (Q a) (compact_slice P f hc hd hK hi a) inter_subset_right
        (fun _ hx => hs hx.1) hb (past u) (w a).val
  obtain ⟨l,hl,hl',hl''⟩ := test_budget c P f hc hd hr hs hn hD hC
  have cover (x : Space m) (_hx : x ∈ K) : ∃ w, ∀ y ∈ K, SameSigns l x y → y ∈ U w := by
    have single (a : Tuple ι (n+1)) : ∃ v : ↥(C n), x ∈ (Q a).source →
        ∀ u : Past C n, x ∈ strong c (Q a) (past u) v.val := by
      by_cases hx : x ∈ (Q a).source
      · have hd' : m+n < (Q a).r+k := by change m+n < P.r+(n+1)+k; omega
        obtain ⟨v,hv',hv''⟩ := select c (Q a) hv hx hd'
        exact ⟨⟨v,hv'⟩,fun _ u => hv'' (past u) (fun i => (u i).prop)⟩
      · exact ⟨⟨v₀,hv₀⟩,fun hz => (hx hz).elim⟩
    choose w hw using single
    refine ⟨w,fun y _ hxy => mem_iInter.mpr fun a => mem_iInter.mpr fun u hy => ?_⟩
    have h := hl'' x (mem_univ _) y (mem_univ _) hxy
    have he : (x ∈ (Q a).source) = (y ∈ (Q a).source) := congrFun h (a,none)
    have he' : (x ∈ strong c (Q a) (past u) (w a).val) =
        (y ∈ strong c (Q a) (past u) (w a).val) := congrFun h (a,some (u,w a))
    exact strong_safe c (Q a) _ _ _ (he'.mp (hw a (he.mpr hy.2) u)) hy
  obtain ⟨s,hsize,g,hdeg,hcross,hg⟩ := hc.closed_bands Delineation.smoothCover
    Delineation.eliminate.qe hK l hl hl' U ho cover
  refine ⟨s,hsize.trans (Nat.le_add_left _ _),g,fun i => (hdeg i).trans (Nat.le_add_right _ _),
    hcross,?_⟩
  intro A hA N
  let e : Fin (n+1) ≃ ↥A := (Fintype.equivFinOfCardEq (by simpa using hA)).symm
  let a : Tuple ι (n+1) := ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective⟩
  obtain ⟨w,hw⟩ := hg N
  refine ⟨(w a).val,(w a).prop,?_⟩
  intro x hx hz hN u hu t ht ht' ht''
  let u' : Past C n := fun i => ⟨u i,hu i⟩
  have H := mem_iInter.mp (mem_iInter.mp (hw x hx hN) a) u'
  have hx' : x ∈ (Q a).source := ⟨hi hx,funext (fun i => hz _ (e i).prop)⟩
  have ht₁ : t ∈ (Q a).plane x := (P.cut_plane _ _ _ x t).mpr ⟨ht,fun i => ht' _ (e i).prop⟩
  exact H ⟨hx,hx'⟩ t ht₁ ht''

end
end SharpLN.SmoothSA.Flags
