module

public import SharpLN.StratumCriterion

@[expose] public section

/-!
# Walls with one auxiliary coordinate

The argument of `SharpLN.ProjectionStrata` is unchanged
if a stratum carries one additional coordinate. This is
useful for base-definable distances that need not themselves
have polynomial sign tests.
-/

namespace SharpLN.Triangular

open LN Filtration Presentation Set Presentation.CompactInduction

set_option autoImplicit false

noncomputable section

variable {n m F D : ℕ} {E U V : ℕ → ℕ} {R : Blocks}

def liftIndex (e : Fin n ↪ Fin m) := e.trans (left m 1)

theorem project_liftIndex (e : Fin n ↪ Fin m) (z : RealSpace (m+1)) :
    project (liftIndex e) z = project e (Fin.init z) := rfl

def LiftedStrata (R : Blocks) (U V : ℕ → ℕ) : Prop :=
  ∀ n m F D (S : Compact m), sources R m (S : Set (RealSpace m)) F D →
    ∀ e : Fin (n+1) ↪ Fin m,
      ∃ s : Finset (WallStratum R (liftIndex e) (U F) ((D+2)^V F)), s.card ≤ (D+2)^V F ∧
        (∀ P ∈ s, Fin.init '' P.carrier ⊆ S) ∧
        ∀ z ∈ S, RegularLift S e z ∨ ∃ P ∈ s, z ∈ Fin.init '' P.carrier

/-- Only fiber extrema on the selected component need to
be covered, but each stratum may include points of other
components. -/
theorem LiftedStrata.term (h : LiftedStrata R U V) (src : SourceEstimate R E)
    {K : Compact (n+1)} (hn : n+1 ≤ F) (hK : Term (sources R) K F D) :
    Nonempty (WallEnvelope R (openBox (n+1) ∩ rim univ K) (F+U F)
      (termWallsDegree E U V F D)) := by
  obtain ⟨_,m,_,S,g,d,hg,hd,hs,e,x,rfl⟩ := hK
  let B := project e ⁻¹' Icc 0 1
  have hB : IsClosed B := isClosed_Icc.preimage (continuous_project e)
  let L : Compact m := ⟨(S : Set (RealSpace m)) ∩ B,S.isCompact.inter_right hB⟩
  have hL : sources R m (L : Set (RealSpace m)) F (D+(2*F+2)) :=
    sources_cut (sources_mono hs hg hd) hB
      (((signs_box 0 1).preimage e).mono (show 2*(n+1)+2 ≤ 2*F+2 by omega))
  let a := stratumDegree V F D
  obtain ⟨s,hc,hi,hreg⟩ := h _ _ _ _ L hL e
  let T (P : WallStratum R (liftIndex e) (U F) a) := project (liftIndex e) '' P.carrier
  have hw : ∀ P ∈ s, Nonempty (WallEnvelope R (T P) (F+U F) (patchDegree E (U F) a)) := by
    intro P hP
    obtain ⟨X⟩ := P.envelope src (by
      intro z hz
      exact (hi P hP (mem_image_of_mem _ hz)).2)
    exact ⟨X.mono subset_rfl (by omega) le_rfl⟩
  obtain ⟨W⟩ := WallEnvelope.unions (by omega) s T hw
  have ht : openBox (n+1) ∩ rim univ (projected e S x) ⊆ ⋃ P ∈ s, T P := by
    rintro q ⟨hq,hq'⟩
    obtain ⟨z,hz,he,hz'⟩ := boundary_extremum S e x hq'
    have hzL : z ∈ L := ⟨connectedComponentIn_subset _ _ hz,show project e z ∈ Icc 0 1 by
      rw [he]; exact openBox_sub _ hq⟩
    rcases hreg z hzL with hr | ⟨P,hP,w,hw,hw'⟩
    · exact (hz' (hr.mono inter_subset_left)).elim
    · exact mem_iUnion₂.mpr ⟨P,hP,w,hw,(congrArg (project e) hw').trans he⟩
  exact ⟨W.mono ht le_rfl (Nat.add_le_add_right (Nat.mul_le_mul_right _ hc) 1)⟩

/-- A boundary point of a primitive union is a boundary
point of each term containing it. -/
theorem LiftedStrata.primitive (h : LiftedStrata R U V) (src : SourceEstimate R E)
    {K : Compact (n+1)} (hK : K ∈ Presentation.primitive (sources R) (n+1) F D) :
    Nonempty (WallEnvelope R (openBox (n+1) ∩ rim univ K) (F+U F)
      (D*termWallsDegree E U V F D+1)) := by
  obtain ⟨hn,_,s,ht,hd,rfl⟩ := hK
  let T (t : Compact (n+1) × ℕ) := openBox (n+1) ∩ rim univ t.1
  have hw : ∀ t ∈ s, Nonempty (WallEnvelope R (T t) (F+U F) (termWallsDegree E U V F D)) := by
    intro t ht'
    have hd' : t.2 ≤ D := (Finset.single_le_sum (fun i _ => Nat.zero_le i.2) ht').trans hd
    exact h.term src hn ((ht t ht').mono le_rfl hd')
  obtain ⟨W⟩ := WallEnvelope.unions (by omega) s T hw
  have hc : openBox (n+1) ∩ rim univ (s.sup Prod.fst) ⊆ ⋃ t ∈ s, T t := by
    rintro q ⟨hq,hq',hz⟩
    obtain ⟨t,hi,hq''⟩ := (mem_union s Prod.fst q).mp hq'
    have hs : t.1 ≤ s.sup Prod.fst := Finset.le_sup hi
    exact mem_iUnion₂.mpr ⟨t,hi,hq,hq'',closure_mono (sdiff_subset_sdiff_right (show (t.1 : Set _) ⊆ (↑(s.sup Prod.fst) : Set (RealSpace (n+1))) from hs)) hz⟩
  exact ⟨W.mono hc le_rfl
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (primitive_size s ht hd)) 1)⟩
theorem walls_of_lifted_strata (src : SourceEstimate R E) (localBound : LiftedStrata R U V)
    (he : Monotone E) (hu : Monotone U) (hv : Monotone V) :
    PrimitiveWalls R (wallTotal (major E U V)) (wallTotal (major E U V)) := by
  intro n F D K hK
  obtain ⟨W⟩ := localBound.primitive src hK
  obtain ⟨hf,hd⟩ := major_walls (common_majorant he hu hv) F D
  let X := W.mono subset_rfl hf hd
  exact ⟨X.W,X.Z,⟨X.covers,X.boundW,X.boundZ,X.costW,X.costZ,X.nullW,X.nullZ⟩,X.persist⟩

end
end SharpLN.Triangular
