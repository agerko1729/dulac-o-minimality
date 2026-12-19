module

public import PeriodConverse.Branches
public import PeriodTriangulation.Periods

@[expose] public section

/-!
# Convergence loci and partial graphs after slot substitutions
-/

namespace SharpPeriods.Converse

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Passing from named graphs to the full first-order reduct
-/

section Reduct

open SharpLN.LN SharpLN.Filtration Boxes Cycles Volumes

variable {L M : Assignment} {b a m n r : ℕ}

def Included (L M : Assignment) := ∀ n (S : Set (RealSpace n)), Def L S → Def M S

theorem of_atoms (h : ∀ n S F D, L n S F D → Def M S) : Included L M := by
  intro n S hd
  obtain ⟨F,D,hc⟩ := (Language.definable_iff S).mp hd
  clear hd
  induction hc with
  | atom hs => exact h _ _ _ _ hs
  | poly p => exact Def.zero M p
  | enlarge _ _ _ ih => exact ih
  | compl _ ih => exact ih.compl
  | project _ ih => exact ih.image_comp Fin.castSucc
  | first _ ih => exact ih.preimage_comp Fin.succ
  | last _ ih => exact ih.preimage_comp Fin.castSucc
  | union _ _ i j => exact i.union j
  | inter _ _ i j => exact i.inter j

theorem Included.atom (h : Included L M) {S : Set (RealSpace n)} {F D : ℕ} (hs : L n S F D) :
    Def M S := h _ _ (Language.definable_of_cost (Cost.atom hs))

theorem Included.trans {N : Assignment} (h : Included L M) (g : Included M N) : Included L N :=
  fun _ _ hX => g _ _ (h _ _ hX)

theorem Integrals.embedded (h : Integrals L) {Z : Branch b a m n r} (hz : Triangulating.Embedded Z) :
    Def L Z.graph := by
  obtain ⟨s,hs,hg⟩ := hz.triangulated
  exact h.triangulated (Z := Triangulating.withSlots Z s hs) hg

theorem periods_included {C : DataClass} (K : ℕ → ℕ)
    (h : ∀ b a m n r (Z : Branch b a m n r), C Z → Def L Z.graph) : Included (Periods C K) L := by
  apply of_atoms
  intro _ _ _ _ hs
  cases hs with
  | graph Z hZ => exact h _ _ _ _ _ Z hZ

theorem Integrals.include_geometric (h : Integrals L) (K : ℕ → ℕ) : Included (Periods Geometric K) L :=
  periods_included K (fun _ _ _ _ _ _ hZ => h.geometric hZ)

theorem Integrals.include_embedded (h : Integrals L) (K : ℕ → ℕ) :
    Included (Periods Triangulating.Embedded K) L :=
  periods_included K (fun _ _ _ _ _ _ hZ => h.embedded hZ)

theorem sharp_relabel {B : Assignment} {G : ℕ → ℕ} (h : Reduct.Sharp M B G) (hML : Included M L)
    (hs : ∀ n S F D, L n S F D → B n S F D) : Reduct.Sharp L B G := by
  have keep : ∀ n S F D, Cost L n S F D → B n S F D := by
    intro _ _ _ _ hc
    apply h.closed
    induction hc with
    | atom hx => exact Cost.atom (hs _ _ _ _ hx)
    | poly p => exact Cost.poly p
    | enlarge _ hf hd ih => exact ih.enlarge hf hd
    | compl _ ih => exact ih.compl
    | project _ ih => exact ih.project
    | first _ ih => exact ih.first
    | last _ ih => exact ih.last
    | union _ _ i j => exact i.union j
    | inter _ _ i j => exact i.inter j
  refine ⟨h.primitive,h.monotone,h.polynomial,keep,?_,h.arity,h.closed,h.zero,h.components,h.unary,h.cells⟩
  intro n S
  constructor
  · exact fun hh => hML _ _ ((h.exhaustive n S).mp hh)
  · intro hd
    obtain ⟨F,D,hc⟩ := (Language.definable_iff S).mp hd
    exact ⟨F,D,keep _ _ _ _ hc⟩

end Reduct

/-!
## Convergence loci and partial graphs after slot substitutions
-/

section Templates

open SharpLN.LN SharpLN.Filtration Boxes Cycles Volumes

variable {a b d n r : ℕ} {L : Assignment} {U : Set (RealSpace (b+a))} {ι : Type*}
  {l : RealSpace (b+a) → ι} {s : Finset (RPoly (b+a+r))}
  {A : RealSpace a → Set (RealSpace n)} {w : RealSpace a → RealSpace n → ℝ}

theorem Integrals.substituted (h : Integrals L) (hg : Signs (familyGraph A w) d) (hc : CutDomain s U l) :
    Def L (branchGraph U (fun z (v : RealSpace 1) =>
      suffix z ∈ convergence A w ∧ v 0 = Volumes.value A w (suffix z))) := by
  apply assemble (p := ∅) (Nat.le_add_right _ _) (by decide) hc
  let i : Fin (1+a) := (0 : Fin 1).castAdd a
  have hb := (h a n d A w hg).1.graph_copy (Copy.right 1 a) i
  refine fun _ _ => ⟨_,hb,fun z _ v => ?_⟩
  change (suffix (Fin.append v (suffix z)) ∈ convergence A w ∧
    Fin.append v (suffix z) i = Volumes.value A w (suffix (Fin.append v (suffix z)))) ↔ _
  rw [suffix_append,show i = (0 : Fin 1).castAdd a from rfl,Fin.append_left]

theorem Def.project_graph {n m : ℕ} {S : Set (RealSpace (n+m))} (h : Def L S) :
    Def L ((initial : RealSpace (n+m) → RealSpace n) '' S) := h.image_comp (Fin.castAdd m)

end Templates

end
end SharpPeriods.Converse
