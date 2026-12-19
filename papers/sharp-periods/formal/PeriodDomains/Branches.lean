module

public import PeriodDomains.Assembly

@[expose] public section

/-!
# Period branches on parameter-and-slot relations

The value relation may use different constants on any two path
components of the same piece. No global choice of constants across
a branch cut or across distinct components is needed.
-/

set_option autoImplicit false

noncomputable section

open Set SharpLN SharpLN.LN SharpLN.Filtration
open SharpLN.SmoothSA (Pol)
open SharpLN.Delineation (ListBound region)
open SharpLN.Formula (back)

namespace SharpPeriods.Boxes

variable {a b m n A D N : ℕ} {ι : Type*}

/-- The last block of an ordered pair of real tuples. -/
abbrev suffix {b a : ℕ} (x : RealSpace (b+a)) : RealSpace a :=
  back (Nat.le_add_left a b) x

/-- The first block of an ordered pair of real tuples. -/
abbrev initial {b a : ℕ} (x : RealSpace (b+a)) : RealSpace b :=
  Formula.front (Nat.le_add_right b a) x

theorem suffix_apply (x : RealSpace (b+a)) (i : Fin a) : suffix x i = x (Fin.natAdd b i) := by
  apply congrArg x
  apply Fin.ext
  simp [Formula.rightIndex]

theorem initial_append (x : RealSpace b) (c : RealSpace a) : initial (Fin.append x c) = x :=
  funext (Fin.append_left x c)

theorem suffix_append (x : RealSpace b) (c : RealSpace a) : suffix (Fin.append x c) = c := by
  funext i
  rw [suffix_apply, Fin.append_right]

theorem append_split (x : RealSpace (b+a)) : Fin.append (initial x) (suffix x) = x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]; rfl
  · rw [Fin.append_right, suffix_apply]

/-- The coefficient graph may be an arbitrary relation. With no
value coordinates this also describes a convergence locus. -/
def branchGraph (U : Set (RealSpace (b+a))) (V : RealSpace (b+a) → RealSpace m → Prop) :
    Set (RealSpace (b+m)) :=
  {x | ∃ c : RealSpace a, Fin.append (initial x) c ∈ U ∧ V (Fin.append (initial x) c) (suffix x)}

/-- Follow a path in the coefficient relation without crossing
any branch cut or slot-cell boundary. -/
def branchPiece (U : Set (RealSpace (b+a))) (l : RealSpace (b+a) → ι)
    (p : Finset (Pol a)) (y : RealSpace (b+a)) : Set (RealSpace (b+a)) :=
  {z | z ∈ U ∧ l z = l y ∧ suffix z ∈ region p (suffix y)}

/-- Over each such path component the slot-space relation can
be chosen once. Off the component it need not describe the branch. -/
def Pathwise (A : ℕ) (U : Set (RealSpace (b+a))) (l : RealSpace (b+a) → ι)
    (p : Finset (Pol a)) (V : RealSpace (b+a) → RealSpace m → Prop) : Prop :=
  ∀ y ∈ U, ∃ E : Set (RealSpace (m+a)), Psi (m+a) E (A-b) A ∧
    ∀ z, JoinedIn (branchPiece U l p y) y z → ∀ v, V z v ↔ Fin.append v (suffix z) ∈ E

private def incidence (U : Set (RealSpace (b+a))) (V : RealSpace (b+a) → RealSpace m → Prop) :
    Set (RealSpace (b+m+a)) :=
  {x | x ∘ testIndex b m a ∈ U ∧ V (x ∘ testIndex b m a) (suffix (initial x))}

private theorem test_append (x : RealSpace (b+m)) (c : RealSpace a) :
    Fin.append x c ∘ testIndex b m a = Fin.append (initial x) c := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [testIndex, Function.comp_apply, Fin.append_left]
    rfl
  · simp only [testIndex, Function.comp_apply, Fin.append_right]

private theorem value_slots (x : RealSpace (b+m+a)) :
    Fin.append (suffix (initial x)) (suffix (x ∘ testIndex b m a)) =
      back (by omega : m+a ≤ b+m+a) x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left, suffix_apply]
    apply congrArg x
    apply Fin.ext
    simp [Formula.rightIndex]
    omega
  · rw [Fin.append_right, suffix_apply]
    simp only [Function.comp_apply, testIndex, Fin.append_right]
    apply congrArg x
    apply Fin.ext
    simp [Formula.rightIndex]
    omega

private theorem projection (U : Set (RealSpace (b+a))) (V : RealSpace (b+a) → RealSpace m → Prop) :
    Formula.front (Nat.le_add_right (b+m) a) '' incidence U V = branchGraph U V := by
  have h (x : RealSpace (b+m)) (c : RealSpace a) :
      Fin.append x c ∈ incidence U V ↔ Fin.append (initial x) c ∈ U ∧
        V (Fin.append (initial x) c) (suffix x) := by
    simp only [incidence, mem_ofPred_eq, initial_append, test_append]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨suffix y, (h (initial y) (suffix y)).mp (by rwa [append_split])⟩
  · rintro ⟨c, hc⟩
    exact ⟨Fin.append x c, (h x c).mpr hc, initial_append x c⟩

/-- Quantifiers affect the degree exponent but leave the analytic
format unchanged. The constants and the number of cut labels
have no independent charge. -/
theorem branch_cost {U : Set (RealSpace (b+a))} {l : RealSpace (b+a) → ι}
    {V : RealSpace (b+a) → RealSpace m → Prop} {s : Finset (Pol N)} {p : Finset (Pol a)}
    (hk : b+a ≤ N) (hs : ListBound s D) (hp : ListBound p A)
    (hm : m ≤ 2) (hA : b+a+3 ≤ A) (hU : CutDomain s U l) (hV : Pathwise A U l p V) :
    Psi (b+m) (branchGraph U V) A ((A + 3) * (D + A + 2)^cadExponent N) := by
  obtain ⟨t, hc, he, hcost⟩ := quantified_assembly hk hs hp hm hA
  rw [← projection U V]
  apply hcost
  intro y
  have hdom (z) (hz : z ∈ region t y) := hU y z (he y z hz).1
  by_cases hy : y ∈ U
  · obtain ⟨E, hE, hval⟩ := hV y hy
    have hsub : region t y ⊆ branchPiece U l p y :=
      fun z hz => ⟨(hdom z hz).1.mp hy, (hdom z hz).2 hy, (he y z hz).2⟩
    have hconn := cell_pathConnected (region_isCell hc y)
    refine ⟨E, hE, fun x hx => ?_⟩
    have hj := (hconn.joinedIn _ (Delineation.reg_refl _ _) _ hx).mono hsub
    have hv := hval _ hj (suffix (initial x))
    rw [value_slots] at hv
    exact (and_iff_right (hsub hx).1).trans hv
  · refine ⟨∅, (empty_cost (L := Leaves) (by omega)).enlarge le_rfl (Nat.zero_le _), fun x hx => ?_⟩
    exact iff_of_false (fun h => hy ((hdom _ hx).1.mpr h.1)) (fun h => h)

end SharpPeriods.Boxes
