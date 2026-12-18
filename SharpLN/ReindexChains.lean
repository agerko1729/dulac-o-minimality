module

public import SharpLN.FramePullbacks

/-!
# Relabeling the independent coordinates

The product frame, polynomial degrees and coefficient
bounds are preserved. Inner parameters on ordinary discs
are immaterial.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular

noncomputable section

variable {ι κ η : Type*}

structure Relabel (A : Product ι) (E : Product κ) where
  index : ι ≃ κ
  euler : ∀ i, i ∈ A.euler ↔ index i ∈ E.euler
  inner : ∀ i ∈ A.euler, A.inner i = E.inner (index i)

namespace Relabel

variable {A : Product ι} {E : Product κ} (e : Relabel A E) {l : ℝ}

def map : (ι → ℂ) →L[ℂ] (κ → ℂ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (e.index.symm j)

@[simp] theorem at_index (z : ι → ℂ) (i : ι) : e.map z (e.index i) = z i := by simp [map]

def inv (w : κ → ℂ) := w ∘ e.index

@[simp] theorem map_inv (w : κ → ℂ) : e.map (e.inv w) = w := by ext; simp [map, inv]
@[simp] theorem inv_map (z : ι → ℂ) : e.inv (e.map z) = z := by ext; simp [inv]

theorem bijective : Function.Bijective e.map :=
  ⟨Function.LeftInverse.injective e.inv_map, Function.RightInverse.surjective e.map_inv⟩

theorem buffer (z : ι → ℂ) : e.map z ∈ E.P l ↔ z ∈ A.P l := by
  constructor
  · intro hz
    refine ⟨fun i => by simpa using hz.1 (e.index i), fun i hi => ?_⟩
    simpa [e.inner _ hi] using hz.2 _ ((e.euler _).mp hi)
  · intro hz
    refine ⟨fun j => hz.1 _, ?_⟩
    intro j hj
    obtain ⟨i, rfl⟩ := e.index.surjective j
    have hi := (e.euler i).mpr hj
    simpa [e.inner _ hi] using hz.2 _ hi

theorem counting (z : ι → ℂ) : e.map z ∈ E.K l ↔ z ∈ A.K l := by
  constructor
  · intro hz
    refine ⟨fun i => by simpa using hz.1 (e.index i), fun i hi => ?_⟩
    simpa [e.inner _ hi] using hz.2 _ ((e.euler _).mp hi)
  · intro hz
    refine ⟨fun j => hz.1 _, ?_⟩
    intro j hj
    obtain ⟨i, rfl⟩ := e.index.surjective j
    have hi := (e.euler i).mpr hj
    simpa [e.inner _ hi] using hz.2 _ hi

variable {m B : ℕ}

def labels : κ ⊕ Fin m → ι ⊕ Fin m := Sum.map e.index.symm id

def poly (q : Poly κ m) := FrameChart.subst e.labels q

theorem onGraph_eq (q : Poly κ m) (G : (κ → ℂ) → Fin m → ℂ) (z : ι → ℂ) :
    onGraph (e.poly q) (G ∘ e.map) z = onGraph q G (e.map z) := by
  rw [onGraph, poly, FrameChart.eval_subst]
  have he : Sum.elim z ((G ∘ e.map) z) ∘ e.labels = Sum.elim (e.map z) (G (e.map z)) :=
    funext fun i => by cases i <;> rfl
  rw [he]; rfl

variable [DecidableEq ι] [DecidableEq κ]

theorem update (z : ι → ℂ) (i : ι) (t : ℂ) :
    e.map (Function.update z i t) = Function.update (e.map z) (e.index i) t := by
  funext j
  obtain ⟨v, rfl⟩ := e.index.surjective j
  by_cases h : v = i <;> simp [h]

theorem D_eq (F : (κ → ℂ) → ℂ) (z : ι → ℂ) (i : ι) :
    A.D i (F ∘ e.map) z = E.D (e.index i) F (e.map z) := by
  simp only [Product.D, e.euler, Function.comp_apply, e.update, at_index]

variable [Fintype ι] [Fintype κ]

def chain (G : Chain E l m B) : Chain A l m B where
  format_ge := G.format_ge
  dim_le := (Fintype.card_congr e.index).le.trans G.dim_le
  length_le := G.length_le
  enlarged := G.enlarged
  gap_le := G.gap_le
  val := G.val ∘ e.map
  rule i j := e.poly (G.rule (e.index i) j)
  holomorphic z hz := (G.holomorphic _ ((e.buffer z).mpr hz)).comp z e.map.differentiableAt
  bounded z hz j := G.bounded _ ((e.buffer z).mpr hz) j
  degree_le _ _ := (FrameChart.degree_subst_le _ _).trans (G.degree_le _ _)
  norm_le _ _ := (FrameChart.norm_subst_le _ _).trans (G.norm_le _ _)
  ode z hz i j := (e.D_eq (fun x => G.val x j) z i).trans
    ((G.ode _ ((e.buffer z).mpr hz) _ j).trans (e.onGraph_eq _ _ _).symm)

def chart {S : Set (η → ℂ)} {v : (η → ℂ) → η → ℂ} (T : FrameChart E l S v m B) :
    FrameChart A l S v m B where
  chain := e.chain T.chain
  map := T.map ∘ e.map
  coord := T.coord
  entry z j := T.entry (e.map z) j
  into z hz := T.into ((e.buffer z).mpr hz)
  multiplier i j := e.poly (T.multiplier (e.index i) j)
  degree_le _ _ := (FrameChart.degree_subst_le _ _).trans (T.degree_le _ _)
  norm_le _ _ := (FrameChart.norm_subst_le _ _).trans (T.norm_le _ _)
  frame_eq z hz i j := by
    refine (e.D_eq (fun x => T.map x j) z i).trans
      ((T.frame_eq _ ((e.buffer z).mpr hz) _ j).trans ?_)
    exact congrArg (· * _) (e.onGraph_eq _ _ _).symm

end Relabel

end

end SharpLN.Annular
