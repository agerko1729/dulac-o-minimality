module

public import SharpLN.MarginPanels

@[expose] public section

/-!
# Exact graph images from normalized charts

Retain the domain tests among the polynomial outputs.
Positivity cuts the parametrizations back to the real
cell and removes points of its extension.
-/

namespace SharpLN.Presentation

open LN Set Annular

set_option autoImplicit false

noncomputable section

variable {B a b n k F : ℕ} {C : Cell n} {δ : ℝ} {g : Space n → ℂ}

def chartImage (U : Rectangle B) (y : U.states → RealSpace (a+b)) :=
  (fun x => project (left a b) (y x)) ''
    {x ∈ U.box | ∀ i, 0 < project (right a b) (y x) i}

def graphPoint (g : Space n → ℂ) (x : RealSpace n) : RealSpace (n+1) :=
  Fin.snoc x (g (liftReal x)).re

def graphPart (M : Charts.Member C δ k true) (g : Space n → ℂ) :=
  (graphPoint g ∘ M.point) '' {x ∈ M.box | M.point x ∈ C.realDomain}

theorem graphPart_chart (M : Charts.Member C δ k true) (h : GraphBudget C δ g F) :
    ∃ (U : Rectangle (Charts.size 1 F k)) (b : ℕ) (y : U.states → RealSpace (n+1+b)),
      b ≤ 2*n ∧ (∀ i, U.test (Charts.size 1 F k) (fun x => y x i)) ∧
      chartImage U y = graphPart M g := by
  let u := fun _ : Fin 1 => g
  have hg : ∀ i, GraphBudget C δ (u i) F := fun _ => h
  obtain ⟨m,G,hG⟩ := M.outputs (by omega) hg
  let U : Rectangle (Charts.size 1 F k) := {
    dim := C.dim
    length := m
    A := M.source
    l := Annular.Dilation.ratio M.h
    chain := G
    lo := Annular.Dilation.left (h := M.h) (Annular.Refinement.product M.axes)
    hi := 1
    within _ hx := M.in_box hx }
  let I := Fintype.equivFin (Fin n × Bool)
  let b := Fintype.card (Fin n × Bool)
  let p := graphPoint g ∘ M.point
  let v (x) (i : Fin b) := Charts.values u C (M.point x) (.inr (I.symm i))
  let y := fun x => join (p x,v x)
  refine ⟨U,b,y,by simp [b,mul_comm],?_,?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [y,join,Fin.append_left,p,Function.comp_apply,graphPoint]
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Fin.snoc_last]; exact hG (.inl (.inr 0))
      · simp only [Fin.snoc_castSucc]; exact hG (.inl (.inl i))
    · simp only [y,join,Fin.append_right]
      exact hG (.inr (I.symm j))
  · have he : {x ∈ M.box | ∀ i, 0 < v x i} = {x ∈ M.box | M.point x ∈ C.realDomain} := by
      ext x
      simp only [mem_ofPred_eq,and_congr_right_iff]
      intro hx
      rw [← Charts.values_pos (by omega) hg (M.real_point hx)]
      exact ⟨fun ha i => by simpa [v] using ha (I i),fun ha i => ha (I.symm i)⟩
    change (fun x => project (left (n+1) b) (y x)) ''
      {x ∈ M.box | ∀ i, 0 < project (right (n+1) b) (y x) i} = _
    simp only [y,left_join,right_join,he]
    rfl

theorem graph_parts (h : GraphBudget C δ g F) (ha : Charts.Atlas C δ k true) :
    ∃ s : Finset (Charts.Member C δ k true), s.card ≤ k ∧ graph C g = ⋃ M ∈ s, graphPart M g := by
  obtain ⟨s,hs,hu⟩ := ha
  refine ⟨s,hs,Subset.antisymm ?_ ?_⟩
  · intro z hz
    have hx : Fin.init z ∈ C.realDomain := hz.1
    obtain ⟨M,hM,hy⟩ := hu _ (real_mem_domain C hx) (fun _ => C.realPart_lift hx)
    obtain ⟨x,hx',he⟩ := M.point_lift hy
    refine mem_iUnion₂.mpr ⟨M,hM,x,⟨hx',he.symm ▸ hx⟩,?_⟩
    simp only [Function.comp_apply,graphPoint,he,hz.2,Complex.ofReal_re,Fin.snoc_init_self]
  · intro z hz
    obtain ⟨M,_,x,⟨hx,hx'⟩,rfl⟩ := mem_iUnion₂.mp hz
    have he : g (liftReal (M.point x)) = ((g (liftReal (M.point x))).re : ℂ) :=
      Complex.ext rfl (h.2.2.2.2.1 _ (M.real_point hx))
    simp only [graph,mem_ofPred_eq,Function.comp_apply,graphPoint,Fin.init_snoc,Fin.snoc_last]
    exact ⟨hx',he⟩

end

end SharpLN.Presentation
