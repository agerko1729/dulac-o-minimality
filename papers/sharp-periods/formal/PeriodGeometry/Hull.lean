module

public import PeriodGeometry.DualRows
public import PeriodGeometry.Duality

@[expose] public section

/-!
# Simultaneous logarithmic stability of the double dual

Test a word derivative against a dual column, locally at
height one. The local saturation theorem and normality
show the pairing belongs to the original ring. Applying
the Leibniz rule twice gives stability of the double
dual, without choosing local bases in higher codimension.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix

namespace SharpPeriods.Lattice

variable {R K ι : Type*} [CommRing R] [Field K] [Algebra R K] {r : ℕ}

namespace Operators

variable (D : Operators R (Row K r) ι) (S : Set (Row K r))

def terms (t : ℕ) := {v | ∃ x ∈ S, ∃ w : List ι, w.length ≤ t ∧ D.word w x = v}

theorem terms_finite [Finite ι] (hS : S.Finite) (t : ℕ) : (D.terms S t).Finite := by
  induction t with
  | zero =>
    apply hS.subset
    rintro _ ⟨x,hx,w,hw,rfl⟩
    have he : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    simpa only [he,word] using hx
  | succ t ih =>
    have h : (⋃ i, D.op i '' D.terms S t).Finite := finite_iUnion fun i => ih.image _
    apply (hS.union h).subset
    rintro _ ⟨x,hx,w,hw,rfl⟩
    cases w with
    | nil => exact Or.inl hx
    | cons i w =>
      exact Or.inr (mem_iUnion.mpr ⟨i,_,⟨x,hx,w,Nat.le_of_succ_le_succ hw,rfl⟩,rfl⟩)

theorem layer_cleared [Finite ι] [IsDomain R] [IsFractionRing R K] (hs : S.Finite) (t : ℕ) :
    ∃ a : R, a ≠ 0 ∧ D.layer S t ≤ cleared R (algebraMap R K a) := by
  have : Finite (D.terms S t) := (D.terms_finite S hs t).to_subtype
  obtain ⟨c,hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
    (fun i : (D.terms S t) × Fin r => i.1.val i.2)
  refine ⟨c,mem_nonZeroDivisors_iff_ne_zero.mp c.property,Submodule.span_le.mpr fun x hx i => ?_⟩
  have he := hc (⟨x,hx⟩,i)
  rw [Algebra.smul_def] at he
  exact he

variable {T : Type*} [CommRing T] [Algebra T K] (F : Operators T (Row K r) ι)

theorem words_eq (h : D.op = F.op) (w : List ι) (v : Row K r) : D.word w v = F.word w v := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [word,word,ih,h]

theorem terms_eq (h : D.op = F.op) (t : ℕ) : D.terms S t = F.terms S t := by
  simp only [terms,D.words_eq F h]

variable [Algebra R T] [IsScalarTower R T K]

theorem into_layer (h : D.op = F.op) (t : ℕ) :
    D.layer S t ≤ (F.layer S t).restrictScalars R := by
  change Submodule.span R (D.terms S t) ≤ _
  rw [D.terms_eq S F h]
  exact Submodule.span_le.mpr Submodule.subset_span

theorem dual_into (h : D.op = F.op) (t : ℕ) :
    dualRows R (D.layer S t : Set (Row K r)) ≤ (dualRows T (F.layer S t : Set (Row K r))).restrictScalars R := by
  change dualRows R (Submodule.span R (D.terms S t) : Set (Row K r)) ≤
    (dualRows T (Submodule.span T (F.terms S t) : Set (Row K r))).restrictScalars R
  rw [dual_span,dual_span,← D.terms_eq S F h]
  exact fun _ hy _ hx => (hy _ hx).tower T

end Operators

namespace Operators

variable [IsDomain R] (D C : Operators R (Row (FractionRing R) r) ι)
    (S : Set (Row (FractionRing R) r))

/-- Away from a divisor the original rows can already be
stable. At its generic points use a finite common lattice
and preservation of the maximal ideal. -/
def LocalLattices : Prop :=
  ∀ (p : Ideal R) [p.IsPrime] [IsDiscreteValuationRing (Localization.AtPrime p)], p.height = 1 →
    ∃ F : Operators (Localization.AtPrime p) (Row (FractionRing R) r) ι, D.op = F.op ∧
      (F.Stable (Submodule.span (Localization.AtPrime p) S) ∨
        F.Local ∧ ∃ N : Submodule (Localization.AtPrime p) (Row (FractionRing R) r),
          N.FG ∧ S ⊆ N ∧ F.Stable N)

theorem local_stable (h : D.LocalLattices S) (p : Ideal R) [p.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime p)] (hp : p.height = 1) :
    ∃ F : Operators (Localization.AtPrime p) (Row (FractionRing R) r) ι,
      D.op = F.op ∧ F.Stable (F.layer S (r-1)) := by
  obtain ⟨F,he,hF⟩ := h p hp
  refine ⟨F,he,?_⟩
  rcases hF with hF | ⟨hd,N,hn,hs,ht⟩
  · have h := (F.layer_le S (r-1)).trans (F.minimal S Submodule.subset_span hF)
    rw [le_antisymm h (Submodule.span_le.mpr (F.start S _))]
    exact hF
  · exact (F.stable_lattice S hd hn hs ht).2

variable [IsNoetherianRing R] [IsIntegrallyClosed R]

theorem into_hull (h : D.LocalLattices S) (i : ι) :
    MapsTo (D.op i) (D.layer S (r-1)) (hull R (D.layer S (r-1) : Set (Row (FractionRing R) r))) := by
  intro x hx y hy
  rw [dotProduct_comm]
  refine regular_of_height_one fun p _ _ hp => ?_
  obtain ⟨F,he,hf⟩ := D.local_stable S h p hp
  rw [he]
  exact D.dual_into S F he _ hy _ (hf i (D.into_layer S F he _ hx))

theorem stable_hull (hd : D.Dual C) (hl : D.LocalLattices S) :
    D.Stable (hull R (D.layer S (r-1) : Set (Row (FractionRing R) r))) :=
  D.hull_stable C hd (D.into_hull S hl)

end Operators

end SharpPeriods.Lattice

end

/-!
## Rectangular gauges over the coordinate ring

Prefix a finite generating family by the standard rows.
Express each derivative using coefficients in the original
ring. This gives the rectangular gauge identity without
assuming freeness of the double dual.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix

namespace SharpPeriods.Lattice

variable {R K ι : Type*} [CommRing R] [Field K] [Algebra R K] {r : ℕ}
  (D : Operators R (Row K r) ι) (M : Submodule R (Row K r))

structure Gauge where
  extra : ℕ
  rows : Fin (r+extra) → Row K r
  left : ι → Matrix (Fin (r+extra)) (Fin (r+extra)) R
  identity : ∀ i : Fin r, rows (i.castAdd extra) = Pi.single i 1
  generates : Submodule.span R (range rows) = M
  equation : ∀ i a, D.op i (rows a) = ∑ b, left i a b • rows b

theorem Gauge.mem {M : Submodule R (Row K r)} {D : Operators R (Row K r) ι}
    (G : Gauge D M) (a : Fin (r+G.extra)) : G.rows a ∈ M := by
  have h : G.rows a ∈ Submodule.span R (range G.rows) := Submodule.subset_span (mem_range_self a)
  rwa [G.generates] at h

theorem gauge_of_fg (hs : standards K r ⊆ M) (hm : M.FG) (hd : D.Stable M) : Nonempty (Gauge D M) := by
  obtain ⟨l,v,hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hm
  let B : Fin (r+l) → Row K r := Fin.append (fun i => Pi.single i 1) v
  have hi (i : Fin r) : B (i.castAdd l) = Pi.single i 1 := Fin.append_left _ _ _
  have hh (a) : B a ∈ M := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) a
    · rw [hi]; exact hs ⟨i,rfl⟩
    · rw [show B (i.natAdd r) = v i from Fin.append_right ..,← hv]
      exact Submodule.subset_span (mem_range_self _)
  have he : Submodule.span R (range B) = M := by
    refine le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hh i)) ?_
    rw [← hv]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨i.natAdd r,Fin.append_right ..⟩
  have hf (i) (a) : ∃ f : Fin (r+l) → R, ∑ b, f b • B b = D.op i (B a) := by
    apply (Submodule.mem_span_range_iff_exists_fun _).mp
    rw [he]
    exact hd i (hh a)
  choose C hC using hf
  exact ⟨⟨l,B,C,hi,he,fun i a => (hC i a).symm⟩⟩

namespace Operators

variable [IsDomain R] (D C : Operators R (Row (FractionRing R) r) ι)

def initial := standards (FractionRing R) r

def words := D.layer (initial (R := R) (r := r)) (r-1)

def extended := hull R (D.words : Set (Row (FractionRing R) r))

theorem has_initial : initial (R := R) (r := r) ⊆ D.words := D.start _ _

theorem words_le : D.words ≤ D.extended := hull_contains _

theorem wordScale : AtScale D.words 1 := by
  intro i
  rw [map_one]
  exact D.has_initial ⟨i,rfl⟩

variable [IsNoetherianRing R] [IsIntegrallyClosed R]

theorem gauge_cleared (hd : D.Dual C) (hl : D.LocalLattices (standards _ _))
    {c : FractionRing R} (hc : c ≠ 0) (hw : D.words ≤ cleared R c) :
    Nonempty (Gauge D D.extended) ∧ D.extended ≤ cleared R c := by
  have hs : standards _ _ ⊆ D.extended := fun _ hx => D.words_le (D.has_initial hx)
  exact ⟨gauge_of_fg D _ hs (hull_fg hc hw) (D.stable_hull C _ hd hl),hull_cleared hw⟩

theorem gauge_exists [Finite ι] (hd : D.Dual C) (hl : D.LocalLattices (standards _ _)) :
    Nonempty (Gauge D D.extended) ∧ Nonempty (D.extended ≃ₗ[R] Module.Dual R (Module.Dual R D.words)) := by
  obtain ⟨a,ha,hw⟩ := D.layer_cleared (standards _ _) (finite_range _) (r-1)
  exact ⟨(D.gauge_cleared C hd hl (IsFractionRing.to_map_eq_zero_iff.not.mpr ha) hw).1,
    ⟨hullEquiv ha hw one_ne_zero D.wordScale⟩⟩

end Operators

end SharpPeriods.Lattice