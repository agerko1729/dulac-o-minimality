module

public import PeriodVolumes.Universal

@[expose] public section

/-!
# Primitive-recursive cost of semialgebraic integration

The analytic input is restricted to one weighted family per
size and per positive dimension. All arithmetic that turns
those bounds into costs for integral graphs is independent of
the coefficients and the length of the Boolean expression.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Volumes

open SharpLN.LN Set MeasureTheory Boxes SharpLN.Delineation

variable {k m N H : ℕ}

def labelCount (n : ℕ) := partBudget n n (2*price n n)

def requestSize (n : ℕ) := n+1+labelCount n+labelDegree (labelCount n)

def integralPrice (W : ℕ → ℕ) (n : ℕ) :=
  let E := labelCount n
  let d := labelDegree E
  let B := W (requestSize n)
  volumeFormat n n d E B + volumeDegree n d E B

theorem labelCount_primrec : Primrec labelCount := by
  exact Primrec.nat_mul.comp (.const _) (SharpLN.Delineation.price_primrec.comp
    (Primrec.succ.comp (Primrec.nat_add.comp .succ .succ))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (.const _) (SharpLN.Delineation.price_primrec.comp .id .id)) (.const _))
      (.const _)))

theorem labelDegree_primrec : Primrec labelDegree :=
  Primrec.nat_mul.comp .succ (Primrec.nat_add.comp .id (.const _))

theorem requestSize_primrec : Primrec requestSize :=
  Primrec.nat_add.comp (Primrec.nat_add.comp .succ labelCount_primrec)
    (labelDegree_primrec.comp labelCount_primrec)

theorem integralPrice_primrec {W : ℕ → ℕ} (hW : Primrec W) : Primrec (integralPrice W) := by
  have he := labelCount_primrec
  have hd := labelDegree_primrec.comp he
  have hb := hW.comp requestSize_primrec
  have hp : Primrec₂ (fun a b : ℕ => a^b) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  let e := labelCount
  let d := labelDegree ∘ e
  let b := W ∘ requestSize
  have hf : Primrec (fun n => strictFormat (n+1) (n+1) (d n) (e n) (b n)) := by
    have hu : Primrec (fun n => (e n+2)*(d n+1)^(n+1)) :=
      Primrec.nat_mul.comp (Primrec.nat_add.comp he (.const _)) (hp.comp (Primrec.succ.comp hd) .succ)
    exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
      (Primrec.nat_add.comp hb (Primrec.nat_mul.comp (.const _) hu)) .succ) .succ) (.const _)
  have hg : Primrec (fun n => strictDegree (d n) (e n) (b n)) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp hb (.const _))
      (Primrec.nat_mul.comp (Primrec.succ.comp he) (Primrec.nat_add.comp hd (.const _))))
      (Primrec.nat_mul.comp (.const _) (Primrec.nat_add.comp (.const _) hd))
  have hF : Primrec (fun n => volumeFormat n n (d n) (e n) (b n)) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp hf
      (Primrec.nat_mul.comp he (Primrec.nat_mul.comp (.const _) (Primrec.nat_add.comp .id (.const _)))))
      (Primrec.nat_mul.comp (.const _) .id)) (.const _)
  have hD : Primrec (fun n => volumeDegree n (d n) (e n) (b n)) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (.const _) (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (hp.comp (.const _) he) (Primrec.nat_add.comp hg (.const _))) .id)) (.const _)
  exact Primrec.nat_add.comp hF hD

private theorem count_le {n : ℕ} (hk : k ≤ n) (hm : m ≤ n) (hN : N ≤ n) (hH : H ≤ n) :
    partBudget k m (2*price N H) ≤ labelCount n := by
  unfold labelCount partBudget SharpLN.Delineation.price SharpLN.Delineation.power
  gcongr <;> omega

theorem labelCount_mono : Monotone labelCount := fun _ _ h => count_le h h h h

theorem labelDegree_mono : Monotone labelDegree := by
  intro n n' hn
  unfold labelDegree
  gcongr

theorem requestSize_mono : Monotone requestSize :=
  fun _ _ h => Nat.add_le_add (Nat.add_le_add (Nat.succ_le_succ h) (labelCount_mono h))
    (labelDegree_mono (labelCount_mono h))

private theorem volumeFormat_mono {k' m' d d' E E' F F' : ℕ} (hk : k ≤ k') (hm : m ≤ m')
    (hd : d ≤ d') (he : E ≤ E') (hf : F ≤ F') :
    volumeFormat k m d E F ≤ volumeFormat k' m' d' E' F' := by
  unfold volumeFormat integralFormat strictFormat
  gcongr
  omega

private theorem volumeDegree_mono {m' d d' E E' D D' : ℕ} (hm : m ≤ m')
    (hd : d ≤ d') (he : E ≤ E') (hf : D ≤ D') :
    volumeDegree m d E D ≤ volumeDegree m' d' E' D' := by
  unfold volumeDegree integralDegree strictDegree
  gcongr

theorem integralPrice_mono {W : ℕ → ℕ} (hW : Monotone W) : Monotone (integralPrice W) := by
  intro n n' hn
  have he := labelCount_mono hn
  have hd := labelDegree_mono he
  have hb := hW (requestSize_mono hn)
  exact Nat.add_le_add (volumeFormat_mono hn hn hd he hb) (volumeDegree_mono hn hd he hb)

def WeightedBound (W : ℕ → ℕ) : Prop :=
  ∀ n m, 0 < m → m ≤ n+1 → WeightedEstimate m (labelDegree (labelCount n)) (labelCount n)
    (W (requestSize n)) (W (requestSize n))

def IntegralBound (P : ℕ → ℕ) : Prop :=
  ∀ n k m N H, N ≤ n → H ≤ n → k+(m+1) ≤ N →
    ∀ (q : SignFormula N (k+(m+1))) (A : RealSpace k → Set (RealSpace m))
      (w : RealSpace k → RealSpace m → ℝ),
      ListBound q.tests H → q.realize = familyGraph A w →
      Psi (k+1) (graph (convergence A w) (value A w)) (P n) (P n) ∧
        Psi k (convergence A w) (P n) (P n)

theorem WeightedBound.integral {W : ℕ → ℕ} (hW : WeightedBound W) : IntegralBound (integralPrice W) := by
  intro n k m N H hN hH hk q A w hq he
  have hk' : k ≤ n := by omega
  have hm' : m ≤ n := by omega
  have h := WeightedEstimate.quantified A w q hk hq he (count_le hk' hm' hN hH) le_rfl
    (hW n (m+1) (by omega) (by omega))
  have h' : Psi (k+1) (graph (convergence A w) (value A w)) (integralPrice W n) (integralPrice W n) :=
    h.1.enlarge ((volumeFormat_mono hk' hm' le_rfl le_rfl le_rfl).trans (Nat.le_add_right _ _))
      ((volumeDegree_mono hm' le_rfl le_rfl le_rfl).trans (Nat.le_add_left _ _))
  exact ⟨h',graph_domain h'⟩

/-- Uniform reduction of the integral-template bound in §4.4. -/
def ReductionClaims : Prop :=
  ∀ W, Primrec W → Monotone W → WeightedBound W →
    Primrec (integralPrice W) ∧ Monotone (integralPrice W) ∧ IntegralBound (integralPrice W)

theorem volume_reduction_verified : ReductionClaims :=
  fun _ hp hm h => ⟨integralPrice_primrec hp,integralPrice_mono hm,h.integral⟩


end SharpPeriods.Volumes
