module

public import PeriodCycles.Cone

@[expose] public section

/-!
# Affine singular simplices

The affine extension of an ordered list of vertices
commutes with taking faces. Repetitions and degenerate
simplices are allowed.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open CategoryTheory Set Transport Convexity

namespace Chains

open scoped Classical

variable {n p : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def affine (v : Fin (n+1) → E) : Simp E n :=
  ⟨fun x => ∑ i, x.weights i • v i, continuous_finsetSum _ fun i _ => (continuous_weights i).smul continuous_const⟩

theorem affine_apply (v : Fin (n+1) → E) (x : Delta n) :
    affine v x = ∑ i, x.weights i • v i := rfl

@[simp] theorem affine_single (v : Fin (n+1) → E) (i : Fin (n+1)) :
    affine v (.single i) = v i := by simp [affine_apply,Finsupp.single_apply,ite_smul]

@[simp] theorem front_single (i : Fin (n+2)) (j : Fin (n+1)) :
    front i (.single j) = .single (i.succAbove j) := StdSimplex.map_single _ _

theorem affine_face (v : Fin (n+2) → E) (i : Fin (n+2)) :
    face (affine v) i = affine (v ∘ i.succAbove) := by
  ext x
  simp only [face,ContinuousMap.comp_apply,affine_apply]
  rw [Fin.sum_univ_succAbove _ i]
  simp only [front_self,zero_smul,front_other,zero_add,Function.comp_apply]

theorem affine_join (a : E) (v : Fin (n+1) → E) (t : unitInterval) (x : Delta n) :
    affine (Fin.cons a v) (join t x) = line t a (affine v x) := by
  rw [affine_apply,Fin.sum_univ_succ,space_line,affine_apply]
  simp only [Fin.cons_zero,Fin.cons_succ,join_zero,join_succ,Finset.smul_sum,mul_smul]

theorem affine_cone (a : E) (v : Fin (n+1) → E) : cone a (affine v) = affine (Fin.cons a v) := by
  ext x
  obtain ⟨t,y,rfl⟩ := join_surj x
  rw [cone_join,affine_join]

theorem affine_line (v : Fin (n+1) → E) (t : unitInterval) (x y : Delta n) :
    affine v (line t x y) = line t (affine v x) (affine v y) := by
  simp only [space_line,affine_apply,simplex_line,add_smul,mul_smul,Finset.sum_add_distrib,Finset.smul_sum]

def coordinates (n : ℕ) : Simp (Fin (n+1) → ℝ) n :=
  ⟨fun x => x.weights,(StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous⟩

theorem coordinates_emb (n : ℕ) : Topology.IsEmbedding (coordinates n) :=
  StdSimplex.isEmbedding_toFun_comp_weights ℝ _

theorem coordinates_line (t : unitInterval) (x y : Delta n) :
    coordinates n (line t x y) = line t (coordinates n x) (coordinates n y) :=
  funext (simplex_line t x y)

theorem coordinates_affine (n : ℕ) :
    coordinates n = affine (fun i => coordinates n (.single i)) := by
  ext x j
  simp [coordinates,affine_apply,Finsupp.single_apply]

def Flat (σ : Simp (Delta p) n) : Prop :=
  ∃ v, (coordinates p).comp σ = affine v

theorem flat_id (n : ℕ) : Flat (ContinuousMap.id (Delta n)) := ⟨_,coordinates_affine n⟩

theorem cone_comp {X Y : Type} [TopologicalSpace X] [Segments X] [TopologicalSpace Y] [Segments Y]
    (f : C(X,Y)) (hf : ∀ t x y, f (line t x y) = line t (f x) (f y)) (a : X) (σ : Simp X n) :
    f.comp (cone a σ) = cone (f a) (f.comp σ) := by
  ext z
  obtain ⟨t,x,rfl⟩ := join_surj z
  simp only [ContinuousMap.comp_apply,cone_join,hf]

namespace Flat

theorem faces {σ : Simp (Delta p) (n+1)} (h : Flat σ) (i : Fin (n+2)) : Flat (face σ i) := by
  obtain ⟨v,hv⟩ := h
  exact ⟨_,(congrArg (fun f => face f i) hv).trans (affine_face v i)⟩

theorem coned {σ : Simp (Delta p) n} (h : Flat σ) (a : Delta p) : Flat (cone a σ) := by
  obtain ⟨v,hv⟩ := h
  exact ⟨_,(cone_comp _ coordinates_line a σ).trans ((congrArg _ hv).trans (affine_cone _ v))⟩

theorem linear {σ : Simp (Delta p) n} (h : Flat σ) (t : unitInterval) (x y : Delta n) :
    σ (line t x y) = line t (σ x) (σ y) := by
  obtain ⟨v,hv⟩ := h
  have he (x) : coordinates p (σ x) = affine v x := DFunLike.congr_fun hv x
  apply (coordinates_emb p).injective
  rw [coordinates_line,he,he,he,affine_line]

end Flat

end Chains

end SharpPeriods.Cycles
