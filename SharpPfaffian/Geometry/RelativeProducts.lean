module

public import SharpPfaffian.Geometry.Relative
public import SharpPfaffian.Geometry.Product

@[expose] public section

/-!
# Relative costs of independent products

Carry the predicate costs under arbitrary coordinate embeddings.
This pays for each pullback only once, even when a product tree
contains arbitrarily many empty tuples of free coordinates.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Set

set_option autoImplicit false

noncomputable section

variable {m n k F G D d : ℕ} {A : Assignment} {W : Set (RealSpace m)}
  {P : Model W}

theorem Kernels.restrict (h : Kernels A P F D) {S : Set (RealSpace m)} (hs : S ⊆ W) :
    Kernels A (P.restrict hs) F D := by
  intro i
  obtain ⟨X,hX,he⟩ := h i
  exact ⟨X,hX,fun _ hx => he _ (hs hx)⟩

def Copies (A : Assignment) (P : Model W) (F D : ℕ) : Prop :=
  ∀ k (e : Fin m ↪ Fin k) (i : Fin m),
    ∃ X, Cost A (k+k) X (F+(k+k)) D ∧
      ∀ x, project e x ∈ W → ∀ v, join (x,v) ∈ X ↔ P.row i (project e x) (project e v) = 0

theorem Copies.mono (h : Copies A P F D) (hf : F ≤ G) (hd : D ≤ d) : Copies A P G d := by
  intro k e i
  obtain ⟨X,hX,he⟩ := h k e i
  exact ⟨X,hX.enlarge (by omega) hd,he⟩

theorem Kernels.copies (h : Kernels A P F D) (hm : m+m ≤ F) : Copies A P F (D+2) := by
  intro k e i
  obtain ⟨X,hX,he⟩ := h i
  refine ⟨_,cost_project hX hm (joinIndex e e),fun x hx v => ?_⟩
  rw [mem_preimage,project_join]
  exact he _ hx _

theorem Copies.kernels (h : Copies A P F D) : Kernels A P (F+(m+m)) D :=
  h m (Function.Embedding.refl _)

theorem Copies.free : Copies A (Model.free m) F D := fun _ _ _ =>
  ⟨univ,cost_univ (by omega),fun _ _ _ => iff_of_true (mem_univ _) rfl⟩

theorem Copies.product {V : Set (RealSpace n)} {Q : Model V}
    (h : Copies A P F D) (h' : Copies A Q F D) : Copies A (P.product Q) F D := by
  intro k e
  refine Fin.addCases (fun i => ?_) (fun i => ?_)
  · obtain ⟨X,hX,he⟩ := h k ((left m n).trans e) i
    refine ⟨X,hX,fun x hx v => ?_⟩
    simp only [Model.product,Model.productRow,Fin.append_left]
    exact he x hx.1 v
  · obtain ⟨X,hX,he⟩ := h' k ((right m n).trans e) i
    refine ⟨X,hX,fun x hx v => ?_⟩
    simp only [Model.product,Model.productRow,Fin.append_right]
    exact he x hx.2 v

/-- A product of closed base cuts is another closed base cut.
The model is only required to hold on that cut. -/
theorem relative_product {H : Set (RealSpace m)} {b : ℕ}
    (h : BlockProduct (RelativeBlocks A) m W H b F D) :
    ∃ K : Set (RealSpace m), IsClosed K ∧
      (∀ k (e : Fin m ↪ Fin k), Cost A k (project e ⁻¹' K) (F+k) (3*D)) ∧
      ∃ P : Model K, Copies A P F (3*D) ∧ H = K ∩ P.locus m := by
  induction h with
  | free m =>
    refine ⟨univ,isClosed_univ,fun k e => cost_univ (by omega),Model.free m,Copies.free,?_⟩
    rw [Model.locus_all]; ext; simp [Model.free]
  | block h =>
    cases h with
    | @block m F D K P hm hc hK hP =>
      refine ⟨K,hc,?_,P,(hP.copies hm).mono (by omega) (by omega),rfl⟩
      exact fun k e => (cost_project hK (by omega) e).enlarge (by omega) (by omega)
  | @prod m n b₁ b₂ f₁ f₂ d₁ d₂ W₁ H₁ W₂ H₂ _ _ ih ih' =>
    obtain ⟨K,hK,hc,P,hp,rfl⟩ := ih
    obtain ⟨L,hL,hd,Q,hq,rfl⟩ := ih'
    refine ⟨joinSet K L,(hK.preimage (continuous_project _)).inter (hL.preimage (continuous_project _)),
      ?_,P.product Q,(hp.mono (by omega) (by omega)).product (hq.mono (by omega) (by omega)),?_⟩
    · intro k e
      exact ((hc k ((left m n).trans e)).inter (hd k ((right m n).trans e))).enlarge (by omega) (by omega)
    · rw [P.product_locus]; ext; exact and_and_and_comm

/-- Any compact restriction at known base costs is a source.
The extra degree pays for the outer polynomial box. -/
theorem relative_source {K : Set (RealSpace m)} (P : Model W)
    (hm : m+m ≤ F) (hk : IsCompact K) (hw : K ⊆ W) (hK : Cost A m K F D)
    (hr : Kernels A P F D) :
    sources (RelativeBlocks A) m (K ∩ P.locus m) (F+1) (D+2*m+3) := by
  obtain ⟨a,b,hab⟩ := compact_box ⟨K,hk⟩
  have hb : RelativeBlocks A m univ (K ∩ P.locus m) F D :=
    .block (P.restrict hw) hm hk.isClosed hK (hr.restrict hw)
  exact ⟨by omega,univ,_,1,_,_,2*m+2,⟨Icc a b,isCompact_Icc⟩,.block hb,by omega,by omega,
    by omega,by omega,subset_univ _,signs_box a b,(inter_eq_right.mpr (inter_subset_left.trans hab)).symm⟩

end
end SharpLN.Triangular
