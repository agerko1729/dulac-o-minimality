module

public import PeriodIntrinsic.Input

@[expose] public section

/-!
# Graph and component bounds for all direct period branches
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Intrinsic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles Set SharpLN.Filtration Counts

variable {a b N : ℕ} {X : Type} [TopologicalSpace X] (A : Sections a X)
  {ι : Type} {U : Set (RealSpace (b+a))} {l : RealSpace (b+a) → ι}
  {I : RealSpace (b+a) → ℂ} {s : Finset (RPoly (b+a))}

def Sections.branch (hn : b+a+2 ≤ N) (hU : CutDomain s U l)
    (hI : A.pairing.Continuation U l I) : Branch b a 2 N 0 where
  dimension := hn
  coordinates := le_rfl
  Label := ι
  label := l
  domain := U
  tests := s
  cuts := hU
  slots := ∅
  subdivision := ⟨by simp,by simp⟩
  Space := X
  pairing := A.pairing
  out := coord
  scalar := I
  continued := hI

def Estimates (B : Assignment) (G K : ℕ → ℕ) : Prop :=
  ∀ N a b (X : Type) (_ : TopologicalSpace X) (A : Sections a X)
    (ι : Type) (U : Set (RealSpace (b+a))) (l : RealSpace (b+a) → ι)
    (I : RealSpace (b+a) → ℂ) (s : Finset (RPoly (b+a))),
    b+a+2 ≤ N → A.Syntax N → (∀ z ∈ U, suffix z ∈ A.used) →
    CutDomain s U l → A.pairing.Continuation U l I →
    let v := fun z i => coord i (I z)
    let S := branchGraph U (fun z y => y = v z)
    let D := testBudget s
    Psi (b+2) S (K N) ((K N+3)*(D+K N+2)^(1000^(b+a+2))) ∧ B (b+2) S (K N) D ∧
    ∀ (p : RPoly (b+2)) (d : ℕ), p.totalDegree ≤ d →
      b₀ (polynomialZeros U v p) ≤ (↑((D+d+2)^G (K N)) : ℕ∞)

theorem estimates {B L : Assignment} {G K : ℕ → ℕ} (h : Reduct.Sharp L B G)
    (hk : ∀ n, upper 542 n ≤ K n)
    (hp : ∀ n S F D, Periods Presented K n S F D → B n S F D) : Estimates B G K := by
  intro N a b X _ A ι U l I s hn hA hV hcut hcont
  let Z := A.branch hn hcut hcont
  have hZ : Presented Z := ⟨A,hA,rfl,hV⟩
  have hb := hp _ _ _ _ (.graph Z hZ)
  have hx := (ascend 542 N).trans (hk N)
  rw [max_eq_left (by omega : b+a+0 ≤ K N)] at hb
  exact ⟨Elementary.price_enlarge hZ.given.price (hk N),hb,fun p _ hd => polynomial_zero_bound h hb p hd⟩

def BranchClaims :=
  ∃ B G, Reduct.Sharp (Periods Presented periodFormat) B G ∧ Primrec (G ∘ periodFormat) ∧
    Estimates B G periodFormat

theorem branches_verified : BranchClaims := by
  obtain ⟨_,_,_,_,B,G,hg,hp,_⟩ := input_verified.1
  exact ⟨B,G,hg,hp,estimates hg (fun n => Counts.budget (by omega : 542 ≤ 2^20+n))
    (fun _ _ _ _ h => hg.keep _ _ _ _ (.atom h))⟩

end SharpPeriods.Intrinsic
