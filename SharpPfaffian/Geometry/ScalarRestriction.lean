module

public import SharpPfaffian.Geometry.Scalar

@[expose] public section

/-!
# Regular parts of partial scalar equations

Extend each coefficient by zero outside its domain. A
smooth open restriction of the extensions gives one regular
scalar block, including when the state leaves the restriction.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Set SmoothSA

set_option autoImplicit false

noncomputable section

variable {p n F D : ℕ} {A : Assignment}

def total (T : Set (RealSpace n)) (q : RealSpace n → ℝ) (x : RealSpace n) : ℝ := by
  classical exact if x ∈ T then q x else 0

theorem total_cost {T : Set (RealSpace n)} {q : RealSpace n → ℝ}
    (hn : n ≤ F) (h : Cost A (n+1) (sectionGraph T q) F D) :
    Cost A (n+1) (sectionGraph univ (total T q)) (F+1) (2*D+1) := by
  have hT : Cost A n T F D := by
    have he : Fin.init '' sectionGraph T q = T := by
      exact Subset.antisymm (image_subset_iff.mpr fun _ hz => hz.1)
        (fun x hx => ⟨Fin.snoc x (q x),by simp [sectionGraph,hx],Fin.init_snoc _ _⟩)
    rw [← he]; exact h.project
  let Z : Set (RealSpace (n+1)) := {x | x (Fin.last n) = 0}
  have hZ : Cost A (n+1) Z (n+1) 1 := cost_eq (BExpr.var _) (BExpr.const 0)
  have he : sectionGraph univ (total T q) = sectionGraph T q ∪ (Fin.init ⁻¹' Tᶜ ∩ Z) := by
    ext x
    by_cases hx : Fin.init x ∈ T <;> simp [sectionGraph,total,Z,hx]
  rw [he]; exact (h.union (hT.compl.last.inter hZ)).enlarge (by omega) (by omega)

variable {G : Set (RealSpace p)} {f : RealSpace p → ℝ}
  {T : Fin p → Set (RealSpace (p+1))} {q : Fin p → RealSpace (p+1) → ℝ}
  {W : Set (RealSpace (p+1))} {u d : ℕ}

theorem Scalar.regular_graph (h : Scalar A G f T q F D) (ho : IsOpen W)
    (hb : W ⊆ Fin.init ⁻¹' G) (hr : ∀ k x, x ∈ W → ContDiffAt ℝ 1 (total (T k) (q k)) x)
    (hF : F+1 ≤ u) (hD : 2*D+1 ≤ d) (hW : Cost A (p+1) W u d) :
    RegularGraphs A (p+1) (W ∩ sectionGraph G f) u d := by
  let g (x : RealSpace p) : RealSpace 1 := fun _ => f x
  let r (_ : Fin 1) (x : RealSpace (p+1)) (k : Fin p) := total (T k) (q k) x
  let a (i : Fin 1) (x : RealSpace (p+1)) := linearForm p (r i x)
  have hg : Regular W g a := by
    refine ⟨ho,fun x hx => contDiffAt_pi.mpr fun _ => h.solution _ (hb hx),?_,?_⟩
    · intro i x hx
      exact (linearForm p).contDiff.contDiffAt.comp x (contDiffAt_pi.mpr fun k => hr k x hx)
    · intro i x hx hi
      have hl : x (Fin.last p) = f (Fin.init x) := hi 0 (Fin.zero_le _)
      have hs : x ∈ sectionGraph G f := ⟨hb hx,hl⟩
      have he : Fin.snoc (Fin.init x) (f (Fin.init x)) = x := by rw [← hl,Fin.snoc_init_self]
      apply ContinuousLinearMap.ext
      intro w
      change fderiv ℝ f (Fin.init x) w = linearForm p (r i x) w
      rw [h.equation _ (hb hx),he,linearForm_apply]
      exact Finset.sum_congr rfl fun k _ => by simp [r,total,h.defined k hs]
  have hc (i : Fin 1) (k : Fin p) : GraphCost A W (fun x => r i x k) u d :=
    ⟨_,(total_cost h.arity (h.coefficient k)).enlarge hF hD,fun _ _ _ => by simp [sectionGraph,r]⟩
  have he : W ∩ sectionGraph G f = W ∩ {x | project (right p 1) x = g (project (left p 1) x)} := by
    ext x
    refine and_congr_right fun hx => ?_
    constructor
    · intro hg
      exact funext (fun i => by rw [Subsingleton.elim i 0]; exact hg.2)
    · exact fun hg => ⟨hb hx,congrFun hg 0⟩
  rw [he]
  exact .graph hg r (h.arity.trans (by omega)) (by omega) hW hc (fun _ _ _ _ => linearForm_apply _ _)

end
end SharpLN.Triangular
