module

public import SharpPfaffian.Geometry.RelativeEstimate
public import SharpLN.OpenBlocks
public import SharpLN.CompressCosts

@[expose] public section

/-!
# Tables of relatively closed graph predicates

Exhaust the ambient restriction by compact base sets before
intersecting with the graph. Subtract its missing base frontier
from the closure in the original coordinates. This recovers
every graph value even over an unbounded domain.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {A : Assignment} {m F D : ℕ} {W : Set (RealSpace m)} {E : ℕ → ℕ}

theorem Model.closed_on (P : Model W) (j : ℕ) :
    W ∩ P.locus j = closure (W ∩ P.locus j) \ (closure W \ W) := by
  ext x
  constructor
  · exact fun hx => ⟨subset_closure hx,fun h => h.2 hx.1⟩
  rintro ⟨hx,hn⟩
  have hw : x ∈ W := Classical.byContradiction (fun h => hn ⟨closure_mono inter_subset_left hx,h⟩)
  refine ⟨hw,?_⟩
  by_contra hz
  have he : P.residual j x ≠ 0 := hz
  have hh := (P.residual_smooth j hw).continuousAt.eventually_ne he
  obtain ⟨y,hy,_,h'⟩ := mem_closure_iff_nhds.mp hx _ hh
  exact hy h'

def zeroModel (W : Set (RealSpace m)) := (Model.free m).restrict (subset_univ W)

theorem zero_locus (W : Set (RealSpace m)) : (zeroModel W).locus m = univ := by
  rw [Model.locus_all]; ext; simp [zeroModel,Model.restrict,Model.free]

theorem zero_kernels (hm : m+m ≤ F) : Kernels A (zeroModel W) F D :=
  fun _ => ⟨univ,cost_univ hm,fun _ _ _ => iff_of_true (mem_univ _) rfl⟩

theorem closed_base (hm : m+m ≤ F) (hc : IsClosed W) (hw : Cost A m W F D) :
    RelativeBlocks A m univ W F D := by
  have h := RelativeBlocks.block (zeroModel W) hm hc hw (zero_kernels hm)
  rwa [zero_locus,inter_univ] at h

def tableFormat (F : ℕ) := padded id F + padded id F

def tableExponent (E : ℕ → ℕ) (F : ℕ) :=
  padded id F * atomExponent E (padded id F) + 1

theorem tableFormat_primrec : Primrec tableFormat :=
  Primrec.nat_add.comp (padded_primrec .id) (padded_primrec .id)

theorem tableFormat_mono : Monotone tableFormat :=
  fun _ _ h => Nat.add_le_add (padded_mono monotone_id h) (padded_mono monotone_id h)

theorem tableExponent_primrec (h : Primrec E) : Primrec (tableExponent E) :=
  Primrec.succ.comp (Primrec.nat_mul.comp (padded_primrec .id) ((atomExponent_primrec h).comp (padded_primrec .id)))

theorem tableExponent_mono (h : Monotone E) : Monotone (tableExponent E) :=
  fun _ _ hi => Nat.succ_le_succ (Nat.mul_le_mul (padded_mono monotone_id hi)
    (atomExponent_mono h (padded_mono monotone_id hi)))

theorem model_table (src : SourceEstimate (RelativeBlocks A) E) (P : Model W)
    (hw : IsLocallyClosed W) (hc : baseCost A P F D W) :
    table compress (sources (RelativeBlocks A)) m (W ∩ P.locus m)
      (tableFormat F) ((D+2)^tableExponent E F) := by
  obtain ⟨hm,hr,hW⟩ := hc
  obtain ⟨v⟩ := margin (by omega) hW hw
  let G := padded id F
  let d := 5*D+36*m+40
  let K (i : ℕ) : Compact m := ⟨(v.compact i : Set (RealSpace m)) ∩ P.locus m,
    P.compact _ (v.compact i).isCompact (v.compact_subset i)⟩
  have hG : F+4*m+4+1 ≤ G := by dsimp [G,padded]; omega
  have hd : d+2 ≤ (D+2)^G := by
    have h := padding id F D
    change 64*((D+2)^id F+D+F+1) ≤ (D+2)^G at h
    unfold d; omega
  have hs (i : ℕ) : sources (RelativeBlocks A) m (K i : Set (RealSpace m)) G (d+2*G+3) := by
    have hx := relative_source P (by omega : m+m ≤ F+4*m+4) (v.compact i).isCompact
      (v.compact_subset i) (v.compact_cost (by omega) i) (hr.mono (by omega) (by omega))
    exact sources_mono hx hG (by unfold d; omega)
  have hmono : Monotone K := fun i j h => inter_subset_inter_left _ (v.compact_mono h)
  have hcov : (⋃ i, (K i : Set (RealSpace m))) = W ∩ P.locus m := by
    change (⋃ i, (v.compact i : Set (RealSpace m)) ∩ P.locus m) = _
    rw [← iUnion_inter,v.union_compact]
  have hgraph : table compress (sources (RelativeBlocks A)) m (closure (W ∩ P.locus m))
      (G+G) (atomDegree E G d) := by
    rw [← recover]
    exact table_leaf (by omega) (src.compressed hmono hs hcov)
  have hcl : IsClosed (closure W \ W) := isOpen_compl_iff.mp hw.isOpen_coborder
  have hcost : Cost A m (closure W \ W) G d :=
    ((closure_cost (by omega) hW).inter hW.compl).enlarge (by omega) (by unfold d; omega)
  have hgap := src.closed_block (by omega) (by omega) (closed_base (by omega) hcl hcost) hcl
  rw [P.closed_on]
  refine table_mono (table_diff hgraph hgap) le_rfl ?_
  have hh := (atom_degree E G d).trans (Nat.pow_le_pow_left hd _)
  change 2*atomDegree E G d ≤ (D+2)^(G * atomExponent E G + 1)
  rw [pow_succ,pow_mul,mul_comm]
  exact Nat.mul_le_mul hh (by omega)

end
end SharpLN.Triangular
