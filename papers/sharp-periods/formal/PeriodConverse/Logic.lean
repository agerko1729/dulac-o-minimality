module

public import PeriodConverse.Primitive

@[expose] public section

/-!
# Definability of finite volume and linear combinations on the locus of convergence
-/

namespace SharpPeriods.Converse

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Unpriced semialgebraic predicates and graph operations
-/

section Logic

open SharpLN.LN SharpLN.Filtration Boxes Cycles MvPolynomial Volumes SharpLN.Formula

variable {n m d : ℕ} {L : Assignment}

namespace Def

theorem strict (L : Assignment) (p : RPoly n) : Def L (strictTest p) :=
  Language.definable_of_cost (positive_cost p)

theorem zero (L : Assignment) (p : RPoly n) : Def L {x | eval x p = 0} :=
  Language.definable_of_cost (Cost.poly p)

theorem decide (L : Assignment) {s : Finset (RPoly n)} {Q : Set (RealSpace n)}
    (h : Decides s Q) : Def L Q := by
  classical
  induction s using Finset.induction_on generalizing Q with
  | empty =>
    rcases h.empty with rfl | rfl
    · exact definable_empty
    · exact definable_univ
  | @insert p s hp ih =>
    rw [h.split]
    exact ((strict L p).inter (ih (saturation_decides _ _))).union
      ((ih (saturation_decides _ _)).inter (strict L p).compl)

theorem signs (L : Assignment) {Q : Set (RealSpace n)} (h : Signs Q d) : Def L Q :=
  decide L h.choose_spec.1

theorem copy {Q : Set (RealSpace m)} (h : Def L Q) {f : RealSpace n → RealSpace m}
    (hf : Copy f) : Def L (f ⁻¹' Q) := by
  obtain ⟨σ,hσ⟩ := hf
  rw [show f = (fun x => x ∘ σ) from funext fun x => funext (hσ x)]
  exact h.preimage_comp _

theorem exists_last {Q : Set (RealSpace (n+1))} (h : Def L Q) : Def L (existsLast Q) := by
  obtain ⟨F,D,h⟩ := (Language.definable_iff _).mp h
  exact Language.definable_of_cost (existsLast_cost h)

theorem exists_append {Q : Set (RealSpace (n+m))} (h : Def L Q) :
    Def L {x | ∃ y, Fin.append x y ∈ Q} := by
  have he : {x | ∃ y, Fin.append x y ∈ Q} = (initial : RealSpace (n+m) → RealSpace n) '' Q := by
    ext z
    constructor
    · rintro ⟨y,hy⟩; exact ⟨_,hy,initial_append ..⟩
    · rintro ⟨y,hy,rfl⟩; exact ⟨suffix y,by rwa [append_split]⟩
  rw [he]
  exact h.image_comp (Fin.castAdd m)

theorem graph_domain {S : Set (RealSpace n)} {f : RealSpace n → ℝ}
    (h : Def L (Volumes.graph S f)) : Def L S := by
  have he : existsLast (Volumes.graph S f) = S := by ext x; simp [existsLast]
  rw [← he]
  exact h.exists_last

theorem graph_copy {S : Set (RealSpace m)} {f : RealSpace m → ℝ}
    (h : Def L (Volumes.graph S f)) {p : RealSpace n → RealSpace m}
    (hp : Copy p) (j : Fin n) : Def L {x | p x ∈ S ∧ x j = f (p x)} := by
  have he : {x | p x ∈ S ∧ x j = f (p x)} = (fun x => Fin.snoc (p x) (x j)) ⁻¹' Volumes.graph S f := by ext; simp
  rw [he]
  exact h.copy (hp.snoc j)

theorem pos_var (L : Assignment) (i : Fin n) : Def L {x | 0 < x i} := by
  simpa only [strictTest,eval_X] using strict L (X i)

theorem lt_var (L : Assignment) (i j : Fin n) : Def L {x | x i < x j} := by
  have h := strict L (X j-X i)
  simpa only [strictTest,map_sub,eval_X,sub_pos] using h

theorem all {ι : Type*} [Finite ι] {P : ι → RealSpace n → Prop} (h : ∀ i, Def L {x | P i x}) :
    Def L {x | ∀ i, P i x} := by
  rw [show {x | ∀ i, P i x} = ⋂ i, {x | P i x} by ext; simp]
  exact definable_iInter_of_finite h

theorem any {ι : Type*} [Finite ι] {P : ι → RealSpace n → Prop} (h : ∀ i, Def L {x | P i x}) :
    Def L {x | ∃ i, P i x} := by
  rw [show {x | ∃ i, P i x} = ⋃ i, {x | P i x} by ext; simp]
  exact definable_iUnion_of_finite h

end Def

end Logic

/-!
## Definability of one-sided fiber limits
-/

section Limits

open SharpLN.LN SharpLN.Filtration Boxes Cycles MvPolynomial Volumes SharpLN.Formula

variable {k n : ℕ} {L : Assignment}

namespace Def

theorem implies {P Q : RealSpace n → Prop} (hP : Def L {x | P x}) (hQ : Def L {x | Q x}) :
    Def L {x | P x → Q x} := by
  rw [show {x | P x → Q x} = {x | P x}ᶜ ∪ {x | Q x} by ext; exact imp_iff_not_or]
  exact hP.compl.union hQ

theorem forall_last {P : RealSpace (n+1) → Prop} (h : Def L {x | P x}) :
    Def L {z | ∀ x, P (Fin.snoc z x)} := by
  rw [show {z | ∀ x, P (Fin.snoc z x)} = (existsLast {x | P x}ᶜ)ᶜ by ext; simp [existsLast]]
  exact (exists_last h.compl).compl

theorem close (L : Assignment) (v y e : Fin n) : Def L {z | |z v-z y| < z e} := by
  have hp := strict L (X v-X y-(-X e))
  have hq := strict L (X e-(X v-X y))
  simp only [strictTest,map_sub,map_neg,eval_X,sub_pos] at hp hq
  simp only [abs_lt]
  exact hp.inter hq

end Def

theorem tends_iff {f : ℝ → ℝ} {y : ℝ} :
    Tendsto f (𝓝[>] 0) (𝓝 y) ↔
      ∀ e : ℝ, 0 < e → ∃ η : ℝ, 0 < η ∧ ∀ δ v : ℝ, (0 < δ ∧ v = f δ) ∧ δ < η → |v-y| < e := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  simp only [Real.dist_eq,sub_zero,mem_Ioi]
  constructor
  · intro h e he
    obtain ⟨η,hη,hh⟩ := h e he
    refine ⟨η,hη,?_⟩
    rintro δ _ ⟨⟨hδ,rfl⟩,hb⟩
    exact hh hδ (by rwa [abs_of_pos hδ])
  · intro h e he
    obtain ⟨η,hη,hh⟩ := h e he
    exact ⟨η,hη,fun δ hδ hb => hh δ _ ⟨⟨hδ,rfl⟩,(le_abs_self δ).trans_lt hb⟩⟩

theorem Def.limit {f : RealSpace (k+1) → ℝ} {g : RealSpace k → ℝ}
    (h : Def L (Volumes.graph (radii k) f))
    (hg : ∀ t, Tendsto (fun δ => f (Fin.snoc t δ)) (𝓝[>] 0) (𝓝 (g t))) :
    Def L (Volumes.graph univ g) := by
  let y := (Fin.last k).castSucc.castSucc.castSucc.castSucc
  let e := (Fin.last (k+1)).castSucc.castSucc.castSucc
  let r := (Fin.last (k+2)).castSucc.castSucc
  let d := (Fin.last (k+3)).castSucc
  let v := Fin.last (k+4)
  let p (z : RealSpace (k+5)) : RealSpace (k+1) := Fin.snoc (Fin.init (Fin.init (Fin.init (Fin.init (Fin.init z))))) (z d)
  have hp : Copy p := (((((Copy.init k).comp (Copy.init _)).comp (Copy.init _)).comp (Copy.init _)).comp (Copy.init _)).snoc d
  have hq : Def L {z | (p z ∈ radii k ∧ z v = f (p z)) ∧ z d < z r} :=
    (h.graph_copy hp v).inter (Def.lt_var L d r)
  have hv := Def.implies hq (Def.close L v y e)
  have hh := Def.exists_last ((Def.pos_var L (Fin.last (k+2))).inter (hv.forall_last.forall_last))
  have he := (Def.implies (Def.pos_var L (Fin.last (k+1))) hh).forall_last
  simp only [mem_inter_iff,mem_ofPred_eq,p,d,v,r,e,y,radii,Fin.init_snoc,Fin.snoc_castSucc,Fin.snoc_last] at he
  have he' : Def L {z : RealSpace (k+1) | Tendsto (fun δ => f (Fin.snoc (Fin.init z) δ)) (𝓝[>] 0) (𝓝 (z (Fin.last k)))} := by
    simp only [tends_iff]
    exact he
  have ht (z : RealSpace (k+1)) :
      Tendsto (fun δ => f (Fin.snoc (Fin.init z) δ)) (𝓝[>] 0) (𝓝 (z (Fin.last k))) ↔ z (Fin.last k) = g (Fin.init z) :=
    ⟨fun hy => tendsto_nhds_unique hy (hg _),fun hy => by rw [hy]; exact hg _⟩
  simpa only [ht,Volumes.graph,mem_univ,true_and] using he'

end Limits

/-!
## Definability of finite volume and linear combinations on the locus of convergence
-/

section Improper

open SharpLN.LN SharpLN.Filtration Boxes Cycles MvPolynomial Volumes SharpLN.Formula

namespace Def

variable {n m k : ℕ} {L : Assignment} (S : RealSpace k → Set (RealSpace m))

theorem power_test (L : Assignment) (i j l : Fin n) (m : ℕ) :
    Def L {x | x l < x i^m*x j} := by
  have h := strict L (X i^m*X j-X l)
  simpa only [strictTest,map_pow,eval_X,map_mul,map_sub,sub_pos] using h

theorem upper (h : Def L (Volumes.graph (radii k) (boundedVolume S))) : Def L (upperGraph S) := by
  let a := (Fin.last k).castSucc.castSucc
  let r := (Fin.last (k+1)).castSucc
  let y := Fin.last (k+2)
  let p (z : RealSpace (k+3)) : RealSpace (k+1) :=
    Fin.snoc (Fin.init (Fin.init (Fin.init z))) (z r)
  have hp : Copy p := (((Copy.init k).comp (Copy.init (k+1))).comp (Copy.init (k+2))).snoc r
  let T := {z | p z ∈ radii k ∧ z y = boundedVolume S (p z)} ∩
    {z : RealSpace (k+3) | z a < z r^m*z y}
  have he : upperGraph S = (existsLast (existsLast T))ᶜ := by
    ext z
    simp [upperGraph, Upper, existsLast, T, p, r, y, a, boundedVolume, radii]
  have ht : Def L T := (h.graph_copy hp y).inter (power_test L r y a m)
  rw [he]
  exact ht.exists_last.exists_last.compl

theorem least (h : Def L (upperGraph S)) : Def L (Volumes.graph (finiteLocus S) (realVolume S)) := by
  let a := (Fin.last k).castSucc
  let b := Fin.last (k+1)
  let p (z : RealSpace (k+2)) : RealSpace (k+1) := Fin.snoc (Fin.init (Fin.init z)) (z b)
  have hp : Copy p := ((Copy.init k).comp (Copy.init (k+1))).snoc b
  let T := p ⁻¹' upperGraph S ∩ {z : RealSpace (k+2) | z b < z a}
  have he : Volumes.graph (finiteLocus S) (realVolume S) = upperGraph S ∩ (existsLast T)ᶜ := by
    ext z
    simp only [Volumes.graph, finiteLocus, realVolume, upperGraph, existsLast, T, p, b, a,
      mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_preimage, Fin.init_snoc, Fin.snoc_last,
      Fin.snoc_castSucc, not_exists, not_and, not_lt]
    exact (least_iff _ _).symm
  have ht : Def L T := (h.copy hp).inter (lt_var L b a)
  rw [he]
  exact h.inter ht.exists_last.compl

theorem affine (L : Assignment) (i j l : Fin n) (a b : ℝ) :
    Def L {x | x l = a*x i+b*x j} := by
  have h := zero L (X l-(C a*X i+C b*X j))
  simpa only [map_mul,map_add,map_sub,eval_X,eval_C,sub_eq_zero] using h

theorem combine {S T : Set (RealSpace k)} {f g : RealSpace k → ℝ}
    (hf : Def L (Volumes.graph S f)) (hg : Def L (Volumes.graph T g)) (a b : ℝ) :
    Def L (Volumes.graph (S ∩ T) (fun x => a*f x + b*g x)) := by
  let l := (Fin.last k).castSucc.castSucc
  let i := (Fin.last (k+1)).castSucc
  let j := Fin.last (k+2)
  let p (z : RealSpace (k+3)) := Fin.init (Fin.init (Fin.init z))
  have hp : Copy p := ((Copy.init k).comp (Copy.init (k+1))).comp (Copy.init (k+2))
  let W := {z | p z ∈ S ∧ z i = f (p z)} ∩ {z | p z ∈ T ∧ z j = g (p z)} ∩
    {z : RealSpace (k+3) | z l = a*z i + b*z j}
  have he : Volumes.graph (S ∩ T) (fun x => a*f x + b*g x) = existsLast (existsLast W) := by
    ext z
    simp [Volumes.graph, existsLast, W, p, l, i, j, and_assoc, and_left_comm, and_comm]
  have hw : Def L W := ((hf.graph_copy hp i).inter (hg.graph_copy hp j)).inter (affine L i j l a b)
  rw [he]
  exact hw.exists_last.exists_last

theorem times {S : Set (RealSpace k)} {f : RealSpace k → ℝ} (h : Def L (Volumes.graph S f)) (a : ℝ) :
    Def L (Volumes.graph S (fun x => a*f x)) := by
  simpa only [inter_self,zero_mul,add_zero] using h.combine h a 0

end Def

end Improper

end
end SharpPeriods.Converse
