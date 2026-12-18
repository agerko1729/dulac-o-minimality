import Short.DescentRecurrent
import Short.Measure

/-! Coordinate form of recurrent descent with any finite frozen tuple. -/

noncomputable section
open AbelFormalization MvPolynomial

namespace Short.Descent
open Short.Flat

variable {R K σ : Type*} [CommRing R] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {h d : ℕ}

abbrev orderCount (h d : ℕ) : Fin h → ℕ := fun _ => d
abbrev Coord (h d : ℕ) := Σ _ : Fin h, Fin (d+1)

def coord (a : Fin h → Fin (d+1) → K) (v : Coord h d) := a v.1 v.2
def coordFull (a : Fin h → Fin (d+1) → K) : JetIndex (orderCount h d) → K :=
  Sum.elim (coord a) Empty.elim

theorem height_regroup (x : K) (g : R →+* K) (a : Fin h → Fin (d+1) → K)
    (r : σ → K) :
    height x g (Sum.elim (coord a) r) = height x (eval₂Hom g r) (coordFull a) := by
  rw [height_sum]
  apply height_congr _ _ (Equiv.sumEmpty (Coord h d) Empty).symm
  intro v
  rfl

omit [IsStrictOrderedRing K] in
lemma moderate_coordFull (x : K) (a : Fin h → Fin (d+1) → K)
    (hm : ∀ i j, Mod x (a i j)) : ∀ v, Mod x (coordFull a v) := by
  rintro (⟨i,j⟩ | e)
  · exact hm i j
  · exact e.elim

def transform (a : Fin (d+1) → K) (k : Fin (d+1)) : K :=
  ∑ j : Fin (d+1), (if j ≤ k then (signedStirling (k.val+1) (j.val+1) : K) else 0) * a j

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma scaled_coord (g : R →+* K) {q : K} (i : Fin h) (a b : Fin h → Fin (d+1) → K)
    (hact : ∀ k, q ^ (k.val+1) * a i k = transform (b i) k)
    (hrest : ∀ j ≠ i, ∀ k, a j k = b j k) (v : JetIndex (orderCount h d)) :
    q ^ Wt (size (orderCount h d)) i v * eval₂Hom g (coordFull a) (X v) =
      eval₂Hom g (coordFull b) (stirBlock (size (orderCount h d)) i (X v)) := by
  classical
  rcases v with ⟨j,k⟩ | e
  · rw [stirBlock_X_block]
    by_cases hij : i = j
    · subst j
      simp only [Wt, ↓reduceIte, eval₂Hom_X', terminalGlobalStirlingEquiv_X_block,
        map_sum, map_mul, eval₂Hom_C, coordFull, Sum.elim_inl, coord]
      rw [hact]
      unfold transform
      apply Finset.sum_congr rfl
      intro l _
      by_cases he : l ≤ k <;> simp [he]
    · simp [Wt, hij, coordFull, coord, hrest j (Ne.symm hij)]
  · exact e.elim

theorem single_height [IsNoetherianRing R] [Finite σ]
    {x y q : K} (hy : 2 ≤ y) (hyx : y ≤ x) (hq : q ≠ 0)
    (hqm : Mod x q) (hinv : Negl y q⁻¹)
    (g : R →+* K) (r : σ → K) (hg : ∀ c, Mod y (g c)) (hr : ∀ v, Mod y (r v))
    (i : Fin h) (a b : Fin h → Fin (d+1) → K)
    (ha : ∀ j k, Mod x (a j k)) (hb : ∀ j k, Mod y (b j k))
    (hact : ∀ k, q ^ (k.val+1) * a i k = transform (b i) k)
    (hrest : ∀ j ≠ i, ∀ k, a j k = b j k) :
    height x g (Sum.elim (coord a) r) ≤ height y g (Sum.elim (coord b) r) := by
  have hx := hy.trans hyx
  let f := eval₂Hom g r
  have hf := eval_moderate hy g hg r hr
  have hA := eval_moderate hx f (fun c => (hf c).mono hy hyx) _ (moderate_coordFull x a ha)
  have hB := eval_moderate hy f hf _ (moderate_coordFull y b hb)
  rw [height_regroup, height_regroup, height_eq _ hx _ _ hA, height_eq _ hy _ _ hB]
  exact flat_block_height (orderCount h d) i hx hy hyx hq hqm hinv _ _ hA hB
    (by intro c; simp) (scaled_coord f i a b hact hrest)

/-- After finitely many logarithms the frozen tuple alone supports as much
height as all jet variables and the frozen tuple did initially. -/
theorem recurrent_height [IsNoetherianRing R] [Algebra ℚ R] [Finite σ]
    (pick : ℕ → Fin h) (hrecur : ∀ i n, ∃ m ≥ n, pick m = i)
    (x : ℕ → K) (hx : ∀ n, 2 ≤ x n) (hdec : ∀ n, x (n+1) ≤ x n)
    (hinv : ∀ n, Negl (x (n+1)) (x n)⁻¹)
    (g : R →+* K) (r : σ → K) (hg : ∀ n c, Mod (x n) (g c)) (hr : ∀ n v, Mod (x n) (r v))
    (jet : ℕ → Fin h → Fin (d+1) → K) (hm : ∀ n i k, Mod (x n) (jet n i k))
    (hn : ∀ n i, jet n i 0 ≠ 0) (hi : ∀ n i, Mod (x n) (jet n i 0)⁻¹)
    (hact : ∀ n k, x n ^ (k.val+1) * jet n (pick n) k =
      transform (jet (n+1) (pick n)) k)
    (hrest : ∀ n i, i ≠ pick n → ∀ k, jet n i k = jet (n+1) i k) :
    ∃ N, height (x 0) g (Sum.elim (coord (jet 0)) r) ≤ height (x N) g r := by
  let f := eval₂Hom g r
  let F := fun n => eval₂Hom f (coordFull (jet n))
  have hf (n : ℕ) := eval_moderate (hx n) g (hg n) r (hr n)
  have hF (n : ℕ) (p : Jets (MvPolynomial σ R) (orderCount h d)) : Mod (x n) (F n p) :=
    eval_moderate (hx n) f (hf n) _ (moderate_coordFull _ _ (hm n)) p
  have hfirst (n : ℕ) (i : Fin h) :
      F n (X (first (orderCount h d) i)) = jet n i 0 := by simp [F, coordFull, first, coord]
  obtain ⟨N, hN⟩ := recurrent_flat_height (orderCount h d) pick hrecur x x hx hdec
    (fun n => ne_of_gt (lt_of_lt_of_le (by norm_num) (hx n)))
    (fun n => Mod.self (hx n)) hinv F hF (by intro n c; simp [F])
    (fun n => scaled_coord f (pick n) (jet n) (jet (n+1)) (hact n) (hrest n))
    (by intro n i; rw [hfirst]; exact hn n i)
    (by intro n i; rw [hfirst]; exact hi n i)
  have he : (ideal (x N) (hx N) (F N) (hF N)).comap C = ideal (x N) (hx N) f (hf N) := by
    ext a
    change Negl (x N) (F N (C a)) ↔ Negl (x N) (f a)
    simp only [F, eval₂Hom_C]
  refine ⟨N, ?_⟩
  rw [he] at hN
  rw [height_regroup, height_eq _ (hx 0) _ _ (hF 0), height_eq _ (hx N) _ _ (hf N)]
  exact hN

end Short.Descent
