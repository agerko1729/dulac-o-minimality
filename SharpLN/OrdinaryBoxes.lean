module

public import SharpLN.OrdinaryRealification
public import SharpLN.AnnularGrid
public import SharpLN.TransverseSlices

@[expose] public section

/-!
# Real graph boxes and the ordinary regular-zero estimate

A local real estimate may require boxes much smaller than
the gap in the holomorphic enlargement. The inverse box scale
can be any primitive-recursive function of the input format.
-/

namespace SharpLN.Ordinary

open Set Function Annular AnnularRecursion

noncomputable section

set_option autoImplicit false

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

abbrev Pol (I J : Type) := MvPolynomial (I ⊕ J) ℝ

/-- A smooth real graph on a neighborhood of the closed box. -/
structure LocalGraph (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] (a : I → ℝ) (B : ℕ) where
  size : 2 ≤ B
  dim_base : Fintype.card I ≤ 2 * B
  dim_fiber : Fintype.card J ≤ 2 * B
  center : ∀ j, |a j| ≤ 1
  val : (I → ℝ) → J → ℝ
  rule : I → J → Pol I J
  degree : ∀ j k, (rule j k).totalDegree ≤ B
  norm : ∀ j k, realNorm (rule j k) ≤ B * 2^B
  bounded : ∀ x ∈ Metric.closedBall a (margin B), ∀ k, |val x k| ≤ B
  smooth : ∀ x ∈ Metric.closedBall a (margin B), ∀ n : ℕ, ContDiffAt ℝ n val x
  deriv : ∀ x ∈ Metric.closedBall a (margin B), ∀ j k,
    fderiv ℝ (fun y => val y k) x (Pi.single j 1) = MvPolynomial.eval (Sum.elim x (val x)) (rule j k)

def LocalGraph.eval {a : I → ℝ} {B : ℕ} (H : LocalGraph I J a B) (Q : I → Pol I J)
    (x : I → ℝ) (j : I) := MvPolynomial.eval (Sum.elim x (H.val x)) (Q j)

/-- Remaining local counting problem for real polynomial differential rules. -/
def LocalBound (E R : ℕ → ℕ) : Prop :=
  ∀ (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (a : I → ℝ) (B : ℕ) (H : LocalGraph I J a B) (d : ℕ) (Q : I → Pol I J)
    (S : Finset (I → ℝ)), (∀ j, (Q j).totalDegree ≤ d) →
    (∀ x ∈ S, x ∈ Metric.closedBall a (margin (B + R B) / 40) ∧
      H.eval Q x = 0 ∧ Injective (fderiv ℝ (H.eval Q) x)) → S.card ≤ (d+2)^E B

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Product ι} {l : ℝ} {B m d : ℕ}
  (G : Chain A l m B) (T : Tests ι m d)

include G in
theorem room (hA : A.euler = ∅) {z : ι → ℂ} (hz : z ∈ A.K 1) {x : Space ι}
    (hx : x ∈ Metric.closedBall (unpack z) (margin B)) : pack x ∈ A.P l := by
  have hb := margin_pos G.format_ge
  have ht := extension_room G.format_ge G.enlarged G.gap_le
  refine ⟨fun j => ?_, by simp [hA]⟩
  have h (k : Vars ι) : |x k - unpack z k| ≤ margin B := by
    rw [← Real.dist_eq]
    exact (dist_pi_le_iff hb.le).mp hx k
  have h₁ := h (j, false)
  have h₂ := h (j, true)
  change |x (j, false) - (z j).re| ≤ _ at h₁
  change |x (j, true) - (z j).im| ≤ _ at h₂
  have he := Complex.norm_le_abs_re_add_abs_im (pack x j - z j)
  rw [Complex.sub_re, Complex.sub_im] at he
  have ha : (pack x j).re = x (j, false) := by rw [pack_apply]
  have hc : (pack x j).im = x (j, true) := by rw [pack_apply]
  rw [ha, hc] at he
  linarith [hz.1 j, norm_sub_norm_le (pack x j) (z j)]

def localGraph (hA : A.euler = ∅) {z : ι → ℂ} (hz : z ∈ A.K 1) :
    LocalGraph (Vars ι) (Vars (Fin m)) (unpack z) B where
  size := G.format_ge
  dim_base := by have := G.dim_le; simp [Vars]; omega
  dim_fiber := by have := G.length_le; simp [Vars]; omega
  center j := (component_bound _ _).trans (hz.1 j.1)
  val := realify G.val
  rule := rule G
  degree := rule_degree G
  norm := rule_norm G
  bounded x hx k := (component_bound _ _).trans (G.bounded _ (room G hA hz hx) k.1)
  smooth x hx := real_smooth G (room G hA hz hx)
  deriv x hx := real_partial G hA (room G hA hz hx)

def localExponent (E R : ℕ → ℕ) (B : ℕ) := (8000 * (B + R B) + 1) * (2 * B) + E B

theorem localExponent_primrec {E R : ℕ → ℕ} (he : Primrec E) (hr : Primrec R) :
    Primrec (localExponent E R) :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp
    (Primrec.succ.comp (Primrec.nat_mul.comp (.const _) (Primrec.nat_add.comp .id hr)))
    (Primrec.nat_mul.comp (.const _) .id)) he

theorem local_count {E R : ℕ → ℕ} (h : LocalBound E R) (hA : A.euler = ∅)
    (F : Finset (ι → ℂ)) (hz : ∀ x ∈ F, G.IsRegularZero T x) :
    F.card ≤ (d+2) ^ localExponent E R B := by
  classical
  let D := B + R B
  have hD : 2 ≤ D := G.format_ge.trans (Nat.le_add_right _ _)
  have hF (x : ↥F) (j : Vars ι) : |unpack x.val j| ≤ (1 : ℕ) := by
    rw [Nat.cast_one]
    exact (component_bound _ _).trans ((hz _ x.property).1.1 j.1)
  obtain ⟨U, hU, hcover⟩ := AnnularCharts.grid_cover hD _ hF
  let C (y : ↥F) := Metric.closedBall (unpack y.val) (margin D / 40)
  let part (y : ↥F) := F.filter fun x => unpack x ∈ C y
  have hsub : F ⊆ U.biUnion part := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hcover ⟨x, hx⟩
    refine Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr ⟨hx, ?_⟩⟩
    have hb := margin_pos hD
    apply (dist_pi_le_iff (by positivity)).mpr
    intro j
    exact (hxy j).le
  have hpiece (y : ↥F) : (part y).card ≤ (d+2)^E B := by
    let H := localGraph G hA (hz _ y.property).1
    have he : H.eval (test T) = system G T := rfl
    rw [← Finset.card_image_of_injective _ unpack_inj]
    apply h _ _ _ _ H _ (test T) _ (test_degree T)
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hx', hm⟩ := Finset.mem_filter.mp hx
    rw [he]
    exact ⟨hm, regular G T (hz x hx')⟩
  have hb := G.dim_le
  have hcard : Fintype.card (Vars ι) ≤ 2 * B := by simp [Vars]; omega
  let H := 8000 * D + 1
  have hu : U.card ≤ H ^ (2 * B) := by
    rw [show 2 * 1 * (4000 * D) + 1 = H by unfold H; ring] at hU
    exact hU.trans (Nat.pow_le_pow_right (by unfold H; omega) hcard)
  have he : H ≤ (d+2)^H :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  calc
    F.card ≤ ∑ y ∈ U, (part y).card := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ U, (d+2)^E B := Finset.sum_le_sum fun y _ => hpiece y
    _ = U.card * (d+2)^E B := by simp
    _ ≤ ((d+2)^H)^(2*B) * (d+2)^E B := Nat.mul_le_mul_right _ (hu.trans (Nat.pow_le_pow_left he _))
    _ = _ := by rw [← pow_mul, ← pow_add]; rfl

theorem regular_counts_of_local {E R : ℕ → ℕ} (h : LocalBound E R) {n B d : ℕ} {N : ℝ}
    (hN : RegularCounts n 0 B d N) : N ≤ ((d : ℝ) + 2) ^ localExponent E R B := by
  suffices ∀ s, RegularCounts n s B d N → s = 0 → N ≤ ((d : ℝ) + 2) ^ localExponent E R B from
    this 0 hN rfl
  intro s hN' hs
  clear hN
  cases hN' with
  | @mk J inst dec P L k b t G T F hz =>
    exact_mod_cast local_count G T h (Finset.card_eq_zero.mp hs) F hz

end
end SharpLN.Ordinary
