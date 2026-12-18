module

public import SharpLN.SmoothWallCoordinates
public import SharpLN.PolynomialPatches
import SharpLN.CutWords

@[expose] public section

/-!
# Counting realized words

Remember the ordered active indices and one sign bit
per active index. At a point in the face, the signs of
all other cuts are fixed by the sign cell of the point.
The resulting count is polynomial in the cut budget.
-/

namespace SharpLN.SmoothSA

open Set Function FiberDescent Degree

noncomputable section

set_option autoImplicit false

variable {m k n M : ℕ} {ι X : Type} [DecidableEq ι] {age : ι → ℕ} {H : ι → X → ℝ}

def activeSigns (u : Word age n) : Fin n → Bool := fun i => decide (u.pick i ∈ u.neg)

theorem read_neg (u : Word age n) {x : X} (hx : x ∈ u.face H) {i : ι}
    (hi : age i ≤ n) (hi' : i ∉ u.active n) : i ∈ u.neg ↔ ¬ 0 < H i x := by
  have hu := hx.1.2 i hi
  have hv := hx.2 i hi hi'
  by_cases h : i ∈ u.neg <;> simp only [Word.signed,h,↓reduceIte] at hu <;> grind

theorem recover_word {u v : Word age n} {x y : X} (hx : x ∈ u.face H) (hy : y ∈ v.face H)
    (hp : u.pick = v.pick) (hn : activeSigns u = activeSigns v)
    (he : ∀ i, 0 < H i x ↔ 0 < H i y) : u = v := by
  refine u.eq_of hp ?_
  have ha : u.active n = v.active n := by simp only [Word.active,hp]
  ext i
  by_cases hi : i ∈ u.active n
  · obtain ⟨j,_,hj⟩ := (u.mem_active n i).mp hi
    have hh := congrFun hn j
    simp only [activeSigns,← hp,hj] at hh
    simpa using hh
  by_cases hj : age i ≤ n
  · exact (read_neg u hx hj hi).trans ((not_congr (he i)).trans (read_neg v hy hj (ha ▸ hi)).symm)
  exact iff_of_false (fun h => hj (u.assigned i h).2) (fun h => hj (v.assigned i h).2)

def wordCost (m k M : ℕ) := (M+2)^((k+k)+Delineation.patchExponent m)

theorem realized_word_count [Fintype ι] (p : Piece m k) (f : ι → Pol m) (age : ι → ℕ)
    (hc : Fintype.card ι ≤ M) (hd : ∀ i, (f i).totalDegree ≤ M) (hn : n ≤ k) :
    {u : Word age n | (u.face (wall p f)).Nonempty}.encard ≤ (wordCost m k M : ℕ∞) := by
  classical
  let s := Finset.univ.image f
  have hs : s.card ≤ M := Finset.card_image_le.trans hc
  have ht (g) (hg : g ∈ s) : g.totalDegree ≤ M := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
    exact hd i
  obtain ⟨N,hN,T,hT,hL⟩ := Delineation.labeledCover m M s hs ht
  let A := {u : Word age n | (u.face (wall p f)).Nonempty}
  choose x hx using fun u : A => u.prop
  choose i hi using fun u : A => hT (coords (x u).val)
  let B := (Fin n → ι) × (Fin n → Bool) × Fin N
  let g : A → B := fun u => (u.val.pick,activeSigns u.val,i u)
  have hg : Injective g := by
    intro u v he
    have h₁ : u.val.pick = v.val.pick := congrArg Prod.fst he
    have h₂ : activeSigns u.val = activeSigns v.val := congrArg (fun b : B => b.2.1) he
    have h₃ : i u = i v := congrArg (fun b : B => b.2.2) he
    refine Subtype.ext (recover_word (hx u) (hx v) h₁ h₂ ?_)
    have hv : coords (x v).val ∈ (T (i u)).source := by rw [h₃]; exact hi v
    exact fun j => (hL _ _ (hi u) _ hv _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)).1
  have : Finite A := Finite.of_injective g hg
  let _ := Fintype.ofFinite A
  change A.encard ≤ _
  rw [encard,ENat.card_eq_coe_fintype_card,Nat.cast_le]
  refine (Fintype.card_le_of_injective g hg).trans ?_
  have h₁ : (Fintype.card ι)^n ≤ (M+2)^k := (Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) hn)
  have h₂ : 2^n ≤ (M+2)^k := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hn)
  simp only [B,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,wordCost,pow_add,mul_assoc]
  exact Nat.mul_le_mul h₁ (Nat.mul_le_mul h₂ hN)

end
end SharpLN.SmoothSA
