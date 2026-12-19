module

public import PeriodVolumes.Boolean

@[expose] public section

/-!
# Substitution and projection in Boolean sign tests
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Volumes

open SharpLN.LN Set MeasureTheory Boxes MvPolynomial SharpLN.Delineation SharpLN.Formula

variable {k m n d D E : ℕ} {s : Finset (RPoly n)} {Q T : Set (RealSpace n)}

/-- The Boolean expression length is unrestricted. -/
def Signs (Q : Set (RealSpace n)) (D : ℕ) : Prop :=
  ∃ s, Decides s Q ∧ ListBound s D

theorem Signs.mono (h : Signs Q D) (he : D ≤ E) : Signs Q E := by
  obtain ⟨s,hs,hb⟩ := h
  exact ⟨s,hs,hb.mono he⟩

theorem Signs.measurable (h : Signs Q D) : MeasurableSet Q := by
  obtain ⟨_,hs,_⟩ := h
  exact hs.measurable

theorem Signs.of_formula (q : SignFormula n k) (hk : k ≤ n) (hq : ListBound q.tests D) :
    Signs q.realize (2*price n D) := by
  obtain ⟨s,hs,hn,hd⟩ := formula_decides q hk hq
  exact ⟨s,hs,hn,fun p hp => (hd p hp).trans (by omega)⟩

theorem Signs.strict {p : RPoly n} (hp : p.totalDegree ≤ D) (hd : 1 ≤ D) :
    Signs (strictTest p) D := by
  refine ⟨{p},fun _ _ h => h p (Finset.mem_singleton_self _),by simpa,?_⟩
  simpa using hp

theorem Signs.inter (h : Signs Q D) (ht : Signs T E) : Signs (Q ∩ T) (D+E) := by
  obtain ⟨s,hs,hb⟩ := h
  obtain ⟨t,ht,hc⟩ := ht
  refine ⟨s ∪ t,fun x y hxy => and_congr (hs.mono Finset.subset_union_left x y hxy)
    (ht.mono Finset.subset_union_right x y hxy),
    (Finset.card_union_le ..).trans (Nat.add_le_add hb.card hc.card),?_⟩
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · exact (hb.degree _ hp).trans (Nat.le_add_right _ _)
  · exact (hc.degree _ hp).trans (Nat.le_add_left _ _)

theorem Signs.project {Q : Set (RealSpace (n+1))} (h : Signs Q D) :
    Signs (existsLast Q) (2*price (n+1) D) := by
  obtain ⟨s,hs,hb⟩ := h
  have he : SharpLN.FiberDescent.SignBudget id Q D :=
    ⟨s,hb.card,hb.degree,fun x y h => hs x y (fun p hp => (h p hp).1)⟩
  obtain ⟨t,hc,hd,ht⟩ := eliminate n D Q he
  exact ⟨doubled t,doubled_decides ht,(doubled_card _).trans (Nat.mul_le_mul_left _ hc),
    doubled_degree (fun p hp => (hd p hp).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))⟩

theorem substitution_degree (p : RPoly n) (g : Fin n → RPoly m)
    (hd : ∀ i, (g i).totalDegree ≤ d) :
    (p.eval₂ C g).totalDegree ≤ p.totalDegree*d := by
  classical
  rw [eval₂_eq]
  apply totalDegree_finsetSum_le
  intro a ha
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (Nat.mul_le_mul_right d (le_totalDegree ha)))
  change _ ≤ (∑ i ∈ a.support, a i)*d
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hd i))

def PolyMap (p : RealSpace m → RealSpace n) (d : ℕ) : Prop :=
  ∃ q : Fin n → RPoly m, (∀ i, (q i).totalDegree ≤ d) ∧ ∀ x i, eval x (q i) = p x i

theorem Signs.pull {p : RealSpace m → RealSpace n} (h : Signs Q D) (hp : PolyMap p d) (hd : 1 ≤ d) :
    Signs (p ⁻¹' Q) (D*d) := by
  obtain ⟨s,hs,hb⟩ := h
  obtain ⟨g,hg,he⟩ := hp
  let a (q : RPoly n) := q.eval₂ C g
  have ha (x : RealSpace m) (q : RPoly n) : eval x (a q) = eval (p x) q := by
    have h' : (eval x).comp C = RingHom.id ℝ := by ext r; simp
    unfold a
    rw [eval_eval₂, h', funext (he x), eval₂_id]
  refine ⟨s.image a,?_,Finset.card_image_le.trans (hb.card.trans (Nat.le_mul_of_pos_right _ hd)),?_⟩
  · intro x y hxy
    apply hs (p x) (p y)
    intro q hq
    simpa only [ha] using hxy (a q) (Finset.mem_image.mpr ⟨q,hq,rfl⟩)
  · intro u hu
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hu
    exact (substitution_degree q g hg).trans (Nat.mul_le_mul_right d (hb.degree q hq))

theorem Copy.poly {p : RealSpace m → RealSpace n} (hp : Copy p) (hd : 1 ≤ d) : PolyMap p d := by
  obtain ⟨s,hs⟩ := hp
  exact ⟨fun i => X (s i),fun _ => by simpa using hd,fun x i => by simp [hs]⟩

theorem PolyMap.append {p : RealSpace m → RealSpace n} {q : RealSpace m → RealSpace k}
    (hp : PolyMap p d) (hq : PolyMap q d) : PolyMap (fun x => Fin.append (p x) (q x)) d := by
  obtain ⟨a,ha,he⟩ := hp
  obtain ⟨b,hb,hf⟩ := hq
  refine ⟨Fin.append a b,Fin.addCases (fun i => ?_) (fun i => ?_),
    fun x => Fin.addCases (fun i => ?_) (fun i => ?_)⟩
  · simpa using ha i
  · simpa using hb i
  · simpa using he x i
  · simpa using hf x i

theorem PolyMap.snoc {p : RealSpace m → RealSpace n} (hp : PolyMap p d) (j : Fin m)
    (hd : 1 ≤ d) : PolyMap (fun x => Fin.snoc (p x) (x j)) d := by
  obtain ⟨a,ha,he⟩ := hp
  refine ⟨Fin.snoc a (X j),Fin.lastCases ?_ (fun i => ?_),fun x => Fin.lastCases ?_ (fun i => ?_)⟩
  · simpa using hd
  · simpa using ha i
  · simp
  · simpa using he x i

theorem Copy.scale {p : RealSpace m → RealSpace n} (hp : Copy p) (j : Fin m) :
    PolyMap (fun x => x j • p x) 2 := by
  obtain ⟨a,ha⟩ := hp
  exact ⟨fun i => X j * X (a i),fun _ => (totalDegree_mul ..).trans (by simp),
    fun x i => by simp [ha,smul_eq_mul]⟩

end SharpPeriods.Volumes
