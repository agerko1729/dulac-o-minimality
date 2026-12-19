module

public import SharpLN.BoxFamily
public import SharpLN.CompactSources

/-!
# Parametrizations of independent blocks

Reserve a common budget for all the differential chains.
Dimensions, chain lengths and weak tests add under products.
Exponential equations, when present, are recorded separately.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Presentation

noncomputable section

open LN Annular Set

variable {n m L B a b : ℕ} {r : Bool} {R : ℝ}

structure Panel (n L B : ℕ) (r : Bool) where
  chart : Rectangle B
  dim : chart.dim ≤ n*L
  length : chart.length ≤ n*L
  t : ℕ
  extra : t ≤ n*L
  point : chart.states → RealSpace n
  check : chart.states → RealSpace t
  out : ∀ i, chart.test B (fun x => point x i)
  tests : ∀ i, chart.test B (fun x => check x i)
  rows : Finset (Fin n × Fin n)
  allowed : rows.Nonempty → r

def validRows (rows : Finset (Fin n × Fin n)) (y : RealSpace n) :=
  ∀ i ∈ rows, y i.2 = Real.exp (y i.1)

def Panel.valid (P : Panel n L B r) (z : P.chart.states) :=
  (∀ j, 0 ≤ P.check z j) ∧ validRows P.rows (P.point z)

def Panels (L B a : ℕ) (r : Bool) (W H : Set (RealSpace n)) (R : ℝ) :=
  ∃ S : Finset (Panel n L B r), S.card ≤ a ∧
    (∀ P ∈ S, ∀ z ∈ P.chart.box, P.valid z → P.point z ∈ W → P.point z ∈ H) ∧
    (∀ x ∈ H, (∀ i, |x i| < R) → ∃ P ∈ S, ∃ z ∈ P.chart.box, P.valid z ∧ P.point z = x)

namespace Panel

variable (P : Panel n L B r) (Q : Panel m L B r) (h : (n+m)*L ≤ B)

theorem sum_dim : P.chart.dim + Q.chart.dim ≤ (n+m)*L := by
  rw [add_mul]
  exact Nat.add_le_add P.dim Q.dim

theorem sum_length : P.chart.length + Q.chart.length ≤ (n+m)*L := by
  rw [add_mul]
  exact Nat.add_le_add P.length Q.length

def pairChart := P.chart.pair Q.chart ((P.sum_dim Q).trans h) ((P.sum_length Q).trans h)

abbrev fst := P.chart.fst Q.chart ((P.sum_dim Q).trans h) ((P.sum_length Q).trans h)

abbrev snd := P.chart.snd Q.chart ((P.sum_dim Q).trans h) ((P.sum_length Q).trans h)

def pair : Panel (n+m) L B r where
  chart := P.pairChart Q h
  dim := (Rectangle.pair_dim _ _ _ _).le.trans (P.sum_dim Q)
  length := (Rectangle.pair_length _ _ _ _).le.trans (P.sum_length Q)
  t := P.t + Q.t
  extra := by rw [add_mul]; exact Nat.add_le_add P.extra Q.extra
  point x := join (P.point (P.fst Q h x), Q.point (P.snd Q h x))
  check x := join (P.check (P.fst Q h x), Q.check (P.snd Q h x))
  out i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [join, Fin.append_left]
      exact Rectangle.fst_test _ _ _ _ (P.out j)
    · simp only [join, Fin.append_right]
      exact Rectangle.snd_test _ _ _ _ (Q.out j)
  tests i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [join, Fin.append_left]
      exact Rectangle.fst_test _ _ _ _ (P.tests j)
    · simp only [join, Fin.append_right]
      exact Rectangle.snd_test _ _ _ _ (Q.tests j)
  rows := (P.rows.image (Prod.map (Fin.castAdd m) (Fin.castAdd m))) ∪
    (Q.rows.image (Prod.map (Fin.natAdd n) (Fin.natAdd n)))
  allowed := by
    rintro ⟨i, hi⟩
    rcases Finset.mem_union.mp hi with hp | hq
    · obtain ⟨j, hj, _⟩ := Finset.mem_image.mp hp
      exact P.allowed ⟨j, hj⟩
    · obtain ⟨j, hj, _⟩ := Finset.mem_image.mp hq
      exact Q.allowed ⟨j, hj⟩

theorem pair_valid (x : (P.pair Q h).chart.states) :
    (P.pair Q h).valid x ↔ P.valid (P.fst Q h x) ∧ Q.valid (P.snd Q h x) := by
  let y := P.fst Q h x
  let z := P.snd Q h x
  have hu : (∀ i, 0 ≤ (P.pair Q h).check x i) ↔
      (∀ i, 0 ≤ P.check y i) ∧ ∀ i, 0 ≤ Q.check z i := by
    change (∀ i, 0 ≤ Fin.append (P.check y) (Q.check z) i) ↔ _
    constructor
    · intro h
      exact ⟨fun i => by simpa using h (Fin.castAdd Q.t i), fun i => by simpa using h (Fin.natAdd P.t i)⟩
    · rintro ⟨ha, hb⟩ i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa using ha j
      · simpa using hb j
  have hv : validRows (P.pair Q h).rows ((P.pair Q h).point x) ↔
      validRows P.rows (P.point y) ∧ validRows Q.rows (Q.point z) := by
    simp only [validRows, pair, Finset.forall_mem_union, Finset.forall_mem_image, Prod.map_fst,
      Prod.map_snd, join, Fin.append_left, Fin.append_right]
    rfl
  unfold valid
  rw [hu, hv]
  exact and_and_and_comm

end Panel

theorem Panels.product {W H : Set (RealSpace n)} {V G : Set (RealSpace m)}
    (hp : Panels L B a r W H R) (hq : Panels L B b r V G R) (h : (n+m)*L ≤ B) :
    Panels L B (a*b) r (joinSet W V) (joinSet H G) R := by
  classical
  obtain ⟨S, hs, hs', hS⟩ := hp
  obtain ⟨T, ht, ht', hT⟩ := hq
  let p (u : Panel n L B r × Panel m L B r) := u.1.pair u.2 h
  refine ⟨(S ×ˢ T).image p, Finset.card_image_le.trans ?_, ?_, ?_⟩
  · rw [Finset.card_product]
    exact Nat.mul_le_mul hs ht
  · intro U hU x hx he hw
    obtain ⟨⟨P, Q⟩, hPQ, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hPQ
    let u := P.fst Q h x
    let v := P.snd Q h x
    have hb := Rectangle.pair_box P.chart Q.chart ((P.sum_dim Q).trans h) ((P.sum_length Q).trans h) hx
    have ha := (P.pair_valid Q h x).mp he
    change join (P.point u, Q.point v) ∈ joinSet W V at hw
    change join (P.point u, Q.point v) ∈ joinSet H G
    simp only [joinSet, mem_inter_iff, mem_preimage, left_join, right_join] at hw ⊢
    exact ⟨hs' P hp u hb.1 ha.1 hw.1, ht' Q hq v hb.2 ha.2 hw.2⟩
  · intro x hx hr
    obtain ⟨P, hP, u, hu, hu', he⟩ := hS _ hx.1 (fun i => hr _)
    obtain ⟨Q, hQ, v, hv, hv', he'⟩ := hT _ hx.2 (fun i => hr _)
    obtain ⟨w, hw, hw₁, hw₂⟩ := Rectangle.pair_lift P.chart Q.chart
      ((P.sum_dim Q).trans h) ((P.sum_length Q).trans h) u v hu hv
    change P.fst Q h w = u at hw₁
    change P.snd Q h w = v at hw₂
    have hh : p (P, Q) ∈ (S ×ˢ T).image p := Finset.mem_image_of_mem p (Finset.mem_product.mpr ⟨hP, hQ⟩)
    refine ⟨P.pair Q h, hh, w, hw, (P.pair_valid Q h w).mpr ?_, ?_⟩
    · rw [hw₁, hw₂]
      exact ⟨hu', hv'⟩
    · change join (P.point (P.fst Q h w), Q.point (P.snd Q h w)) = _
      rw [hw₁, hw₂, he, he', join_split]

theorem Panels.mono {W H : Set (RealSpace n)} (h : Panels L B a r W H R) (ht : a ≤ b) :
    Panels L B b r W H R := by
  obtain ⟨S, hS, hh⟩ := h
  exact ⟨S, hS.trans ht, hh⟩

def Panel.free (hB : 2 ≤ B) (hL : 1 ≤ L) (hn : n ≤ B) (R : ℝ)
    (rows : Finset (Fin n × Fin n)) (hw : rows.Nonempty → r) : Panel n L B r where
  chart := Rectangle.free n hB hn
  dim := by simpa [Rectangle.free] using Nat.mul_le_mul_left n hL
  length := Nat.zero_le _
  t := 0
  extra := Nat.zero_le _
  point x i := R * x i
  check _ := Fin.elim0
  out i := Output.mono ((Rectangle.free n hB hn).scaled R i) (by omega)
  tests i := i.elim0
  rows := rows
  allowed := hw

theorem panels_rows (hB : 2 ≤ B) (hL : 1 ≤ L) (hn : n ≤ B) (hR : 0 < R)
    (rows : Finset (Fin n × Fin n)) (hw : rows.Nonempty → r) :
    Panels L B 1 r univ {y | validRows rows y} R := by
  classical
  let P := Panel.free hB hL hn R rows hw
  refine ⟨{P}, by simp, ?_, ?_⟩
  · intro Q hQ x _ h _
    obtain rfl := Finset.mem_singleton.mp hQ
    exact h.2
  · intro y hy ht
    let x := fun i => y i / R
    have hx : x ∈ P.chart.box := by
      intro i
      change -1 < x i ∧ x i < 1
      rw [← abs_lt, show |x i| = |y i| / R by simp [x, abs_div, abs_of_pos hR], div_lt_one hR]
      exact ht i
    have he : P.point x = y := funext fun i => mul_div_cancel₀ _ hR.ne'
    exact ⟨P, Finset.mem_singleton_self _, x, hx, ⟨fun i => i.elim0, by rw [he]; exact hy⟩, he⟩

end

end SharpLN.Presentation
