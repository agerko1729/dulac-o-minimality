module

public import SharpLN.AnnularRecursionBounds
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite covers with centers inside the prescribed set

For the strip disc cover in §4.2 and the angular and Cartesian
coordinates of §4.4, one point in each occupied lattice box
suffices. There is no discretization of the other radial variables.
-/

set_option autoImplicit false

namespace SharpLN.AnnularCharts

open SharpLN.AnnularRecursion

private theorem representatives {X Y : Type*} [Fintype Y] (code : X → Y) :
    ∃ S : Finset X, S.card ≤ Fintype.card Y ∧ ∀ x, ∃ y ∈ S, code x = code y := by
  classical
  let g := fun i : Set.range code => i.property.choose
  have hg (i : Set.range code) : code (g i) = i := i.property.choose_spec
  refine ⟨Finset.univ.image g, ?_, ?_⟩
  · exact Finset.card_image_le.trans (Fintype.card_subtype_le _)
  · intro x
    let i : Set.range code := ⟨code x, ⟨x, rfl⟩⟩
    exact ⟨g i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, (hg i).symm⟩

theorem grid_cover {X ι : Type*} [Fintype ι] {L B : ℕ} (hB : 2 ≤ B)
    (z : X → ι → ℝ) (hz : ∀ x i, |z x i| ≤ L) :
    ∃ S : Finset X, S.card ≤ (2 * L * (4000 * B) + 1) ^ Fintype.card ι ∧
      ∀ x, ∃ y ∈ S, ∀ i, |z x i - z y i| < margin B / 40 := by
  classical
  have hb : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  let u := fun x i => (z x i + L) * (4000 * B)
  have hlo (x : X) (i : ι) : 0 ≤ u x i :=
    mul_nonneg (by linarith [(abs_le.mp (hz x i)).1]) (by positivity)
  have hhi (x : X) (i : ι) : ⌊u x i⌋₊ < 2 * L * (4000 * B) + 1 := by
    apply (Nat.floor_lt (hlo x i)).mpr
    have hupper : z x i + L ≤ 2 * L := by linarith [(abs_le.mp (hz x i)).2]
    have := mul_le_mul_of_nonneg_right hupper (by positivity : 0 ≤ (4000 : ℝ) * B)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, u]
    linarith
  let code : X → ι → Fin (2 * L * (4000 * B) + 1) :=
    fun x i => ⟨⌊u x i⌋₊, hhi x i⟩
  obtain ⟨S, hS, hc⟩ := representatives code
  refine ⟨S, by simpa only [Fintype.card_fun, Fintype.card_fin] using hS, ?_⟩
  intro x
  obtain ⟨y, hy, hxy⟩ := hc x
  refine ⟨y, hy, fun i => ?_⟩
  have hfloor : ⌊u x i⌋₊ = ⌊u y i⌋₊ := congrArg Fin.val (congrFun hxy i)
  have hclose : |u x i - u y i| < 1 := by
    have h₁ := Nat.floor_le (hlo x i)
    have h₂ := Nat.floor_le (hlo y i)
    have h₃ := Nat.lt_floor_add_one (u x i)
    have h₄ := Nat.lt_floor_add_one (u y i)
    rw [hfloor] at h₁ h₃
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have diff : u x i - u y i = (z x i - z y i) * (4000 * B) := by dsimp [u]; ring
  have hpos : 0 < (4000 : ℝ) * B := by positivity
  rw [diff, abs_mul, abs_of_pos hpos] at hclose
  calc
    _ < (1 : ℝ) / (4000 * B) := (lt_div_iff₀ hpos).mpr hclose
    _ = margin B / 40 := by unfold margin; field_simp; ring

/-- The centers belong to `A` itself. Thus lower bounds on the norm
and restrictions on the reciprocal at centers require no extra slack. -/
theorem strip_cover {B : ℕ} {A : Set ℂ} (hB : 2 ≤ B) (hA : ∀ z ∈ A, ‖z‖ ≤ 1) :
    ∃ S : Finset A, (S.card : ℝ) ≤ (20 / (margin B / 10)) ^ 2 ∧
      ∀ z : A, ∃ y ∈ S, ‖(z : ℂ) - (y : ℂ)‖ < margin B / 10 := by
  let f : A → Bool → ℝ := fun z b => if b then z.val.re else z.val.im
  have hf (z : A) (b : Bool) : |f z b| ≤ (1 : ℕ) := by
    rw [Nat.cast_one]
    cases b
    · exact (Complex.abs_im_le_norm _).trans (hA z z.property)
    · exact (Complex.abs_re_le_norm _).trans (hA z z.property)
  obtain ⟨S, hS, hc⟩ := grid_cover hB f hf
  have hb := margin_pos hB
  refine ⟨S, ?_, ?_⟩
  · rw [Fintype.card_bool] at hS
    have hd : S.card ≤ (20000 * B) ^ 2 :=
      hS.trans (Nat.pow_le_pow_left (by omega) _)
    have he : 20 / (margin B / 10) = 20000 * B := by
      unfold margin
      field_simp
      ring
    rw [he]
    exact_mod_cast hd
  · intro z
    obtain ⟨y, hy, hzy⟩ := hc z
    refine ⟨y, hy, (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_⟩
    have h₁ : |z.val.re - y.val.re| < margin B / 40 := hzy true
    have h₂ : |z.val.im - y.val.im| < margin B / 40 := hzy false
    rw [Complex.sub_re, Complex.sub_im]
    linarith

/-- Use only angular and Cartesian coordinates. Their real ranges
lie inside `[-8,8]` and their total number is at most `2n`. -/
theorem cut_cover {X ι : Type*} [Fintype ι] {B n : ℕ}
    (hB : 2 ≤ B) (hn : Fintype.card ι ≤ 2 * n)
    (z : X → ι → ℝ) (hz : ∀ x i, |z x i| ≤ 8) :
    ∃ S : Finset X, (S.card : ℝ) ≤ (100 / (margin B / 10)) ^ (2 * n) ∧
      ∀ x, ∃ y ∈ S, ∀ i, |z x i - z y i| < margin B / 10 := by
  obtain ⟨S, hS, hc⟩ := grid_cover (L := 8) hB z (by simpa using hz)
  refine ⟨S, ?_, ?_⟩
  · have hd : S.card ≤ (100000 * B) ^ (2 * n) :=
      (hS.trans (Nat.pow_le_pow_left (by omega : _ ≤ 100000 * B) _)).trans
        (Nat.pow_le_pow_right (by positivity) hn)
    have he : 100 / (margin B / 10) = 100000 * B := by
      unfold margin
      field_simp
      ring
    rw [he]
    exact_mod_cast hd
  · intro x
    obtain ⟨y, hy, hxy⟩ := hc x
    exact ⟨y, hy, fun i => (hxy i).trans (by linarith [margin_pos hB])⟩

end SharpLN.AnnularCharts
