module

public import SharpPfaffian.Geometry.Substitution
public import SharpPfaffian.Geometry.LocalRuleCost

@[expose] public section

/-!
# Cost of replacing the earlier states

A conjunction of scalar graphs and coordinate equalities
tests the substituted argument. It charges no later-state
solution graph.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Extension SmoothSA Set

set_option autoImplicit false

noncomputable section

variable {p n F D : ℕ} {A : Assignment} {σ : Type} {G : Set (RealSpace p)}
  {g : RealSpace p → RealSpace n} {i : Fin n} {W : Set (RealSpace (p+n))}
  {q : RealSpace (p+n) → RealSpace p}

def Previous (A : Assignment) (G : Set (RealSpace p)) (g : RealSpace p → RealSpace n)
    (i : Fin n) (F D : ℕ) := ∀ j < i, Cost A (p+1) (sectionGraph G (fun x => g x j)) F D

def substitutionWeight (p n : ℕ) := 2+p+n*2

theorem substitution_test (h : Previous A G g i F D) (hc : Cost A p G F D) (hp : p+1 ≤ F)
    (x y : Fin (p+n) → σ) :
    Test A F D (substitutionWeight p n)
      (fun z => project (left p n) (z ∘ x) ∈ G ∧ z ∘ y = substitute i g (z ∘ x)) := by
  let a := x ∘ left p n
  let b := y ∘ left p n
  let u := x ∘ right p n
  let v := y ∘ right p n
  let P j (z : σ → ℝ) := if j < i then z ∘ a ∈ G ∧ z (v j) = g (z ∘ a) j else z (v j) = z (u j)
  have hj (j : Fin n) : Test A F D 2 (P j) := by
    by_cases he : j < i
    · simpa only [P,ite_eq_left he] using Contact.graphTest (h j he) hp a (v j)
    · simpa only [P,ite_eq_right he] using
        (Test.equal (A := A) (F := F) (D := D) (BExpr.var (v j)) (BExpr.var (u j))).mono (by decide : 1 ≤ 2)
  have hall := Test.all hj
  rw [Fintype.card_fin] at hall
  apply (((Test.atom hc (by omega) a).both (Test.vecEq b a)).both hall).congr
  intro z
  let s := replaceBefore i (g (z ∘ a)) (z ∘ u)
  have hs (hz : z ∘ a ∈ G) (j : Fin n) : P j z ↔ (z ∘ v) j = s j := by
    by_cases he : j < i <;> simp [P,s,replaceBefore,he,hz]
  change ((z ∘ a ∈ G ∧ z ∘ b = z ∘ a) ∧ ∀ j, P j z) ↔
    z ∘ a ∈ G ∧ z ∘ y = join (z ∘ a,s)
  constructor
  · rintro ⟨⟨hz,hl⟩,hj⟩
    have he : z ∘ v = s := funext fun j => (hs hz j).mp (hj j)
    exact ⟨hz,by rw [← hl,← he]; exact (join_split (z ∘ y)).symm⟩
  · rintro ⟨hz,he⟩
    have h₁ := congrArg (project (left p n)) he
    have h₂ := congrArg (project (right p n)) he
    rw [left_join] at h₁
    rw [right_join] at h₂
    exact ⟨⟨hz,h₁⟩,fun j => (hs hz j).mpr (congrFun h₂ j)⟩

def actualWeight (p n : ℕ) := substitutionWeight p n+ruleWeight p n+(p+n)

theorem AnalyticRow.actual_test (h : AnalyticRow A G g i W q F D)
    (hp : p+n+1 ≤ F) (hG : Cost A p G F D) (hg : Previous A G g i F D) :
    Test A F D (actualWeight p n) (fun z => z ∈ actualDomain G g i W q) := by
  let P (z w : RealSpace (p+n)) := (project (left p n) z ∈ G ∧ w = substitute i g z) ∧ w ∈ ruleDomain i W q
  have hu := substitution_test hg hG (by omega) Sum.inl (Sum.inr : Fin (p+n) → Fin (p+n) ⊕ Fin (p+n))
  apply (Test.existsVec (P := P) (hu.both ((h.rule_test hp).rename Sum.inr))).congr
  intro z
  exact ⟨fun ⟨w,⟨hx,he⟩,hw⟩ => ⟨hx,by rwa [he] at hw⟩,fun hh => ⟨_,⟨hh.1,rfl⟩,hh.2⟩⟩

end
end SharpLN.Triangular


/-!
# Project the row of a selected analytic branch

Once the values are single-valued above each argument,
the partial scalar coefficients are obtained by a fixed
first-order projection.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Extension Set

set_option autoImplicit false

noncomputable section

variable {p n F D : ℕ} {A : Assignment} {σ : Type} {G : Set (RealSpace p)}
  {g : RealSpace p → RealSpace n} {i : Fin n} {W : Set (RealSpace (p+n))}
  {q : RealSpace (p+n) → RealSpace p}

def argument (i : Fin n) (z : RealSpace (p+n)) : RealSpace (p+1) :=
  Fin.snoc (project (left p n) z) (z (right p n i))

theorem argument_join (i : Fin n) (x : RealSpace p) (y : RealSpace n) :
    argument i (join (x,y)) = Fin.snoc x (y i) := by
  unfold argument
  rw [left_join,show join (x,y) (right p n i) = y i from congrFun (right_join x y) i]

def projectionRule (i : Fin n) (Y : Set (RealSpace (p+n))) (r : RealSpace (p+n) → RealSpace p)
    (x : RealSpace (p+1)) : RealSpace p := by
  classical exact if h : x ∈ argument i '' Y then r h.choose else 0

theorem projectionRule_eq {Y : Set (RealSpace (p+n))} {r : RealSpace (p+n) → RealSpace p}
    (hr : ∀ z ∈ Y, ∀ w ∈ Y, argument i z = argument i w → r z = r w)
    (z : RealSpace (p+n)) (hz : z ∈ Y) : projectionRule i Y r (argument i z) = r z := by
  have h : argument i z ∈ argument i '' Y := mem_image_of_mem _ hz
  rw [projectionRule,dite_eq_left h]
  exact hr _ h.choose_spec.1 _ hz h.choose_spec.2

def projectedWeight (p n : ℕ) := (2+(p+1))+(substitutionWeight p n+2+(p+n))+(p+n)

theorem row_value_test (hp : p+n+1 ≤ F) (hG : Cost A p G F D) (hg : Previous A G g i F D)
    (k : Fin p) (hc : Cost A (p+n+1) (sectionGraph W (fun z => q z k)) F D)
    (y : Fin (p+n) → σ) (t : σ) :
    Test A F D (substitutionWeight p n+2+(p+n)) (fun z => ∃ w : RealSpace (p+n),
      (project (left p n) (z ∘ y) ∈ G ∧ w = substitute i g (z ∘ y)) ∧ w ∈ W ∧ z t = q w k) := by
  apply Test.existsVec
  exact (substitution_test hg hG (by omega) (Sum.inl ∘ y) Sum.inr).both
    (Contact.graphTest hc hp Sum.inr (.inl t))

theorem argument_test (i : Fin n) (y : Fin (p+n) → σ) (x : Fin (p+1) → σ) :
    Test A F D (p+1) (fun z => argument i (z ∘ y) = z ∘ x) := by
  let a : Fin (p+1) → σ := Fin.snoc (y ∘ left p n) (y (right p n i))
  refine (Test.vecEq a x).congr fun z => ?_
  have he : z ∘ a = argument i (z ∘ y) := by
    refine funext (Fin.lastCases ?_ (fun j => ?_)) <;> simp [a,argument,Presentation.project]
  rw [he]

theorem projected_test (hp : p+n+1 ≤ F) (hG : Cost A p G F D) (hg : Previous A G g i F D)
    {Y : Set (RealSpace (p+n))} (hY : Cost A (p+n) Y F D) (hsub : Y ⊆ actualDomain G g i W q)
    {r : RealSpace (p+1) → RealSpace p} (hr : ∀ z ∈ Y, r (argument i z) = q (substitute i g z))
    (k : Fin p) (hc : Cost A (p+n+1) (sectionGraph W (fun z => q z k)) F D) :
    Contact.GraphTest A F D (projectedWeight p n) (argument i '' Y) (fun x => r x k) := by
  intro σ x t
  let P (z : σ → ℝ) (y : RealSpace (p+n)) := (y ∈ Y ∧ argument i y = z ∘ x) ∧
    ∃ w : RealSpace (p+n), (project (left p n) y ∈ G ∧ w = substitute i g y) ∧ w ∈ W ∧ z t = q w k
  have hs := (Test.atom hY (by omega) (Sum.inr : Fin (p+n) → σ ⊕ Fin (p+n))).both
    (argument_test i Sum.inr (Sum.inl ∘ x))
  apply (Test.existsVec (P := P) (hs.both (row_value_test hp hG hg k hc Sum.inr (.inl t)))).congr
  intro z
  constructor
  · rintro ⟨y,⟨hy,he⟩,w,⟨_,rfl⟩,_,hv⟩
    exact ⟨⟨y,hy,he⟩,by change z t = r (z ∘ x) k; rw [← he,hr y hy]; exact hv⟩
  · rintro ⟨⟨y,hy,he⟩,hv⟩
    have ha := hsub hy
    exact ⟨y,⟨hy,he⟩,_,⟨ha.1,rfl⟩,ha.2.1,by rw [← hr y hy,he]; exact hv⟩

end
end SharpLN.Triangular
