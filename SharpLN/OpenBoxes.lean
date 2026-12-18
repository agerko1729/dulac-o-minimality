module

public import SharpLN.Compress
public import SharpLN.CompactSources
public import SharpLN.OrderedWalls

@[expose] public section

/-!
# The open target cube and its constant walls (§8.2)

Only the open cube matters for sets pulled back by
the fixed increasing compression. Its two constant
walls have linear presentation cost.
-/

namespace SharpLN.Presentation

open LN Filtration Set

set_option autoImplicit false

noncomputable section

variable {n : ℕ} {R : Blocks}

def openBox (n : ℕ) := {x : RealSpace n | ∀ i, x i ∈ Ioo 0 1}

theorem openBox_open (n : ℕ) : IsOpen (openBox n) := by
  have he : openBox n = ⋂ i, (fun x : RealSpace n => x i) ⁻¹' Ioo 0 1 := by ext; simp [openBox]
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)

theorem openBox_sub (n : ℕ) : openBox n ⊆ Icc 0 1 :=
  fun _ hx => ⟨fun i => (hx i).1.le,fun i => (hx i).2.le⟩

theorem openBox_strip (n : ℕ) : openBox (n+1) = stripOver (openBox n) := by
  ext x
  exact ⟨fun h => ⟨fun i => h i.castSucc,h (Fin.last n)⟩,
    fun h => Fin.lastCases h.2 (fun i => h.1 i)⟩

theorem openBox_range (n : ℕ) : openBox n = range (mapped compress) := by
  ext x
  constructor
  · intro hx
    have h (i) : ∃ t, compress t = x i := by
      change x i ∈ range compress
      rw [compress_range]
      exact hx i
    choose z hz using h
    exact ⟨z,funext hz⟩
  · rintro ⟨z,rfl⟩ i
    exact compress_mem _

def closedBox (a b : RealSpace n) : Compact n := ⟨Icc a b,isCompact_Icc⟩

theorem box_family (a b : RealSpace n) (hab : a ≤ b) :
    closedBox a b ∈ family (sources R) n n (2*n+3) := by
  let K := closedBox a b
  have hs : sources R n (K : Set (RealSpace n)) n (2*n+3) :=
    ⟨le_rfl,univ,univ,0,n,0,2*n+3,K,BlockProduct.free n,by omega,le_rfl,
      by omega,by omega,subset_univ _,(signs_box a b).mono (by omega),(inter_univ _).symm⟩
  let x : (K : Set (RealSpace n)) := ⟨a,le_rfl,hab⟩
  have he : projected (Function.Embedding.refl _) K x = K := by
    apply SetLike.coe_injective
    rw [coe_projected]
    change id '' connectedComponentIn (Icc a b) a = Icc a b
    rw [image_id]
    exact Subset.antisymm (connectedComponentIn_subset _ _) ((convex_Icc a b).isPreconnected
      |>.subset_connectedComponentIn ⟨le_rfl,hab⟩ subset_rfl)
  have hk : Term (sources R) K n (2*n+3) :=
    ⟨by omega,n,le_rfl,K,n,2*n+3,le_rfl,le_rfl,hs,_,x,he⟩
  exact subset_closure (hk.primitive le_rfl)

def flat (n : ℕ) (t : ℝ) : Compact (n+1) := closedBox (Fin.snoc 0 t) (Fin.snoc 1 t)

theorem flat_family (n : ℕ) (t : ℝ) : flat n t ∈ family (sources R) (n+1) (n+1) (2*(n+1)+3) := by
  apply box_family
  refine Fin.lastCases ?_ (fun i => ?_) <;> simp

theorem flat_eq (t : ℝ) {B : Set (RealSpace n)} (hb : B ⊆ Icc 0 1) :
    (flat n t : Set (RealSpace (n+1))) ∩ Fin.init ⁻¹' B = sectionGraph B (fun _ => t) := by
  ext z
  constructor
  · rintro ⟨hh,hz⟩
    have hu : z (Fin.last n) ≤ t := by simpa using hh.2 (Fin.last n)
    have hl : t ≤ z (Fin.last n) := by simpa using hh.1 (Fin.last n)
    exact ⟨hz,le_antisymm hu hl⟩
  · rintro ⟨hz,he⟩
    obtain ⟨hl,hu⟩ := hb hz
    refine ⟨⟨Fin.lastCases ?_ (fun i => ?_),Fin.lastCases ?_ (fun i => ?_)⟩,hz⟩
    · simp [he]
    · simpa [Fin.init] using hl i
    · simp [he]
    · simpa [Fin.init] using hu i

end

end SharpLN.Presentation
