module

public import SharpLN.PrimitiveWalls
public import SharpLN.CompactWallGraphs
public import SharpLN.CollisionFrontiers
public import SharpLN.OpenBoxes

@[expose] public section

/-!
# Boundary representation over open base cells (§8.1)

The primitive wall estimate is the geometric input.
Persistence of the approximating union and nullity
of the limiting collision set give the representation
by individually presented compact graphs.
-/

namespace SharpLN.Presentation

open LN Filtration Set MeasureTheory Filter

set_option autoImplicit false

noncomputable section

variable {n G c F D : ℕ} {R : Blocks} {E U V : ℕ → ℕ} {K : Compact (n+1)}

/-- An analytic estimate on primitive sets only. It does
not quantify over limit sets, definable formulas, or cells. -/
def PrimitiveWalls (R : Blocks) (U V : ℕ → ℕ) :=
  ∀ n F D (K : Compact (n+1)), K ∈ primitive (sources R) (n+1) F D →
    ∃ W Z, WallPair R (openBox (n+1)) K W Z (U F) ((D+2)^V F) ∧ Persistent W Z

/-- Compact graphs covering every wall over one base. -/
structure WallList (R : Blocks) (K : Compact (n+1)) (B : Set (RealSpace n)) (F D : ℕ) where
  k : ℕ
  size : k ≤ D
  val : Fin k → RealSpace n → ℝ
  graph : Fin k → Compact (n+1)
  budget : ∀ i, graph i ∈ family (sources R) (n+1) F D
  image : ∀ i, (graph i : Set (RealSpace (n+1))) ∩ Fin.init ⁻¹' B = sectionGraph B (val i)
  continuous : ∀ i, ContinuousOn (val i) B
  inside : ∀ i x, x ∈ B → val i x ∈ Icc 0 1
  covers : (Fin.init ⁻¹' B) ∩ (openBox (n+1) ∩ rim univ K) ⊆ walls B val

/-- One compact null exceptional set per input suffices.
The graph costs depend on the base exhaustion. -/
theorem SourceEstimate.open_walls (h : SourceEstimate R E)
    (hK : K ∈ family (sources R) (n+1) F D) (hn : n+1+1 ≤ G)
    (hw : ∀ L ∈ Presentation.primitive (sources R) (n+1) F D, ∃ W Z,
      WallPair R (openBox (n+1)) L W Z G c ∧ Persistent W Z) :
    ∃ Z' ∈ family (sources R) n (collisionFormat G) (c+collisionDegree E G c),
      volume (Z' : Set (RealSpace n)) = 0 ∧
        ∀ B G' c', G ≤ G' → c ≤ c' → Exhausted R B G' c' → IsConnected B →
          Disjoint B (Z' : Set (RealSpace n)) →
          Nonempty (WallList R K B (restrictFormat G') (restrictDegree E G' c')) := by
  obtain ⟨W,Z,hh,p,q,hp,hq,hp'⟩ := h.wall_limit (openBox_open _) hK hw
  let C := collision W
  have hs := h.collision_cost hn hh.costW
  have hz := h.collision_null hn hh.costW hh.nullW
  refine ⟨Z ⊔ C, family_sup (family_mono (by unfold collisionFormat; omega) le_rfl hh.costZ) hs,
    measure_union_null hh.nullZ hz,?_⟩
  intro B g d hg hd he hc hdis
  have ha : Disjoint B (Z : Set (RealSpace n)) := hdis.mono_right subset_union_left
  have hb : Disjoint B (C : Set (RealSpace n)) := hdis.mono_right subset_union_right
  obtain ⟨s,ht,ht'⟩ := isolated_limit hp hq (Eventually.of_forall hp') ha
    (fun x hx => noCollision_of_avoid hh.boundW (Set.disjoint_left.mp hb hx))
  obtain ⟨k,hk,f,L,_,hf,ht⟩ := h.compact_walls (by omega)
    (family_mono hg hd hh.costW) hh.boundW he hc ht' ht
  refine ⟨⟨k,hk,f,L,fun i => (ht i).2.1,fun i => (ht i).2.2.2,fun i => (ht i).1,?_,?_⟩⟩
  · intro i x hx
    have hw : Fin.snoc x (f i x) ∈ walls B f := mem_iUnion_of_mem i (by simp [sectionGraph,hx])
    rw [← hf] at hw
    have hi := hh.boundW hw.1
    simpa using And.intro (hi.1 (Fin.last n)) (hi.2 (Fin.last n))
  · rw [← hf]
    exact fun _ hz => ⟨hh.covers hz.2,hz.1⟩

end

end SharpLN.Presentation
