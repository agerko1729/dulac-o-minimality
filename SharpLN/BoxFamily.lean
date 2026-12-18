module

public import SharpLN.ProductFamily
public import SharpLN.MorseCounts

/-!
# Products of real parameter boxes with independent complex chains
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular

noncomputable section

open LN (RealSpace)

structure Rectangle (B : ℕ) where
  dim : ℕ
  length : ℕ
  A : Product (Fin dim)
  l : ℝ
  chain : Chain A l length B
  lo : RealSpace dim
  hi : RealSpace dim
  within : ∀ x ∈ Morse.box lo hi, complexify x ∈ A.K 1

namespace Rectangle

variable {a B d : ℕ}

def box (U : Rectangle B) := Morse.box U.lo U.hi

abbrev states (U : Rectangle B) := RealSpace U.dim

def test (U : Rectangle B) (d : ℕ) (f : U.states → ℝ) := Output U.chain U.box d f

section

variable (U : Fin a → Rectangle B)

abbrev dims := fun i => (U i).dim

abbrev lengths := fun i => (U i).length

theorem box_parts (x : RealSpace (Join.size (dims U))) :
    x ∈ Morse.box (Family.pack fun i => (U i).lo) (Family.pack fun i => (U i).hi) ↔
      ∀ i, Family.part x i ∈ (U i).box := by
  constructor
  · intro hx i j
    simpa only [Family.at_index, Family.part] using hx (Join.index (dims U) i j)
  · intro hx j
    obtain ⟨i, t, rfl⟩ := Family.each j
    rw [Family.at_index, Family.at_index]
    exact hx i t

variable (hB : 2 ≤ B) (hd : Join.size (dims U) ≤ B) (hm : Join.size (lengths U) ≤ B)

def combine : Rectangle B where
  dim := Join.size (dims U)
  length := Join.size (lengths U)
  A := Family.product fun i => (U i).A
  l := Family.buffer B
  chain := Family.combine (fun i => (U i).chain) hB (fun _ => le_rfl) le_rfl hd hm
  lo := Family.pack fun i => (U i).lo
  hi := Family.pack fun i => (U i).hi
  within _ h := Family.counting _ (fun i => (U i).within _ ((box_parts _ _).mp h i))

theorem combine_test (i : Fin a) (f : (U i).states → ℝ) (hf : (U i).test d f) :
    (combine U hB hd hm).test d (fun x => f (Family.part x i)) := by
  obtain ⟨P, hP, hp⟩ := hf
  refine ⟨Family.embed i P, (Family.degree _ _).trans hP, fun x hx => ?_⟩
  have hh := Family.onGraph_embed (fun i => (U i).chain) i P (fun j : Fin (Join.size (dims U)) => (x j : ℂ))
  exact hh.trans (hp _ ((box_parts U x).mp hx i))

variable (P Q : Rectangle B) (hd' : P.dim + Q.dim ≤ B) (hm' : P.length + Q.length ≤ B)

theorem pair_size (f : Rectangle B → ℕ) : Join.size (fun i => f (![P, Q] i)) = f P + f Q := by
  simp [Join.size, Join.States, Fintype.card_sigma, Fin.sum_univ_two]

def pair : Rectangle B :=
  combine ![P, Q] P.chain.format_ge ((pair_size P Q dim).le.trans hd') ((pair_size P Q length).le.trans hm')

theorem pair_dim : (P.pair Q hd' hm').dim = P.dim + Q.dim := pair_size P Q dim

theorem pair_length : (P.pair Q hd' hm').length = P.length + Q.length := pair_size P Q length

def fst (x : (P.pair Q hd' hm').states) : P.states := Family.part (n := dims ![P, Q]) x 0

def snd (x : (P.pair Q hd' hm').states) : Q.states := Family.part (n := dims ![P, Q]) x 1

theorem pair_box {x : (P.pair Q hd' hm').states} (hx : x ∈ (P.pair Q hd' hm').box) :
    fst P Q hd' hm' x ∈ P.box ∧ snd P Q hd' hm' x ∈ Q.box := by
  have ht := (box_parts ![P, Q] _).mp hx
  exact ⟨ht 0, ht 1⟩

theorem pair_lift (x : P.states) (y : Q.states) (hx : x ∈ P.box) (hy : y ∈ Q.box) :
    ∃ z ∈ (P.pair Q hd' hm').box, fst P Q hd' hm' z = x ∧ snd P Q hd' hm' z = y := by
  let v : ∀ i : Fin 2, (![P, Q] i).states := Fin.cases x (Fin.cases y (fun i => i.elim0))
  let z := Family.pack (n := dims ![P, Q]) v
  have h₁ : Family.part z 0 = x := Family.part_pack _ _
  have h₂ : Family.part z 1 = y := Family.part_pack _ _
  refine ⟨z, (box_parts ![P, Q] z).mpr ?_, h₁, h₂⟩
  intro i
  fin_cases i
  · change Family.part z 0 ∈ P.box
    rwa [h₁]
  · change Family.part z 1 ∈ Q.box
    rwa [h₂]

theorem fst_test {f : P.states → ℝ} (hf : P.test d f) :
    (P.pair Q hd' hm').test d (f ∘ fst P Q hd' hm') :=
  combine_test ![P, Q] _ _ _ 0 f hf

theorem snd_test {f : Q.states → ℝ} (hf : Q.test d f) :
    (P.pair Q hd' hm').test d (f ∘ snd P Q hd' hm') :=
  combine_test ![P, Q] _ _ _ 1 f hf

end

def ordinary (a : ℕ) : Product (Fin a) where
  euler := ∅
  inner := 0
  nonneg _ _ := le_rfl
  le_one _ _ := zero_le_one

def free (a : ℕ) (hB : 2 ≤ B) (ha : a ≤ B) : Rectangle B where
  dim := a
  length := 0
  A := ordinary a
  l := 2
  chain := {
    format_ge := hB
    dim_le := by simpa using ha
    length_le := Nat.zero_le _
    enlarged := one_lt_two
    gap_le := by norm_num; omega
    val _ := 0
    rule _ j := j.elim0
    holomorphic _ _ := differentiableAt_const _
    bounded _ _ j := j.elim0
    degree_le _ j := j.elim0
    norm_le _ j := j.elim0
    ode _ _ _ j := j.elim0
  }
  lo := -1
  hi := 1
  within x hx := by
    refine ⟨fun i => ?_, fun _ h => by simp [ordinary] at h⟩
    change ‖(x i : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_lt.mpr (hx i)).le

theorem scaled (T : Rectangle B) (c : ℝ) (i : Fin T.dim) : T.test 1 (fun x => c * x i) := by
  let p := MvPolynomial.C c * MvPolynomial.X i
  have hd : p.totalDegree ≤ 1 := (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  simpa [test, p] using Output.polynomial (G := T.chain) (U := T.box) p hd

end Rectangle

end

end SharpLN.Annular
