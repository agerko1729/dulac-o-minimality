import Short.AnalyticFamily
import AbelFormalization.AbelNumeratorRestrictedGraphSystem

/-! A simultaneous lift to one restricted algebra with no offsets. -/

noncomputable section
open AbelFormalization Set Function
namespace Short.AnalyticLift
set_option autoImplicit false

abbrev Space (m n : ℕ) := RestrictedSource m m n
abbrev Added (m : ℕ) := RealEuclidean m × RealEuclidean m

def unitBox (m : ℕ) : RestrictedBox m where
  lower := fun _ ↦ -1
  upper := fun _ ↦ 1
  lower_lt_upper := fun _ ↦ by norm_num

def offset {m : ℕ} (_ : Fin m) : (unitBox m).analyticNearClosedBoxSubalgebra :=
  ⟨fun _ ↦ 0, (unitBox m).analyticNearClosedBox_zero⟩

def generators (A : ℝ → ℝ) (m n : ℕ) : Set (Space m n → ℝ) :=
  restrictedAbelJetGenerators A id offset

def base (A : ℝ → ℝ) (m n : ℕ) : Subalgebra ℝ (Space m n → ℝ) :=
  restrictedExpressionBase (unitBox m) (generators A m n)

variable {A : ℝ → ℝ} {m n : ℕ}

def added (a : Fin m → Aff n) (x : RealEuclidean n) : Added m :=
  (fun i ↦ 1 + (a i x)^2, boxInput a x)

def source (a : Fin m → Aff n) (x : RealEuclidean n) : Space m n := (added a x, x)

theorem added_analytic (a : Fin m → Aff n) (x : RealEuclidean n) :
    AnalyticAt ℝ (added a) x := by
  apply AnalyticAt.prod _ (boxInput_analytic a x)
  exact AnalyticAt.pi fun i ↦ analyticAt_const.add ((analyticAt_realEuclideanAffineMap (a i) x).pow 2)

theorem source_analytic (a : Fin m → Aff n) (x : RealEuclidean n) :
    AnalyticAt ℝ (source a) x := (added_analytic a x).prod analyticAt_id

theorem affine_mem (l : Aff n) : (fun z : Space m n ↦ l z.2) ∈ base A m n := by
  have hp := mvPolynomial_eval_functions_mem_subalgebra (base A m n)
    (fun i ↦ restrictedAuxCoordinate (m := m) (p := m) i)
    (fun i ↦ restrictedAuxCoordinate_mem_base (unitBox m) (generators A m n) i)
    (affinePolynomial l)
  convert hp using 1
  funext z
  exact (eval_affinePolynomial l z.2).symm

theorem base_analytic (hA : AnalyticOnNhd ℝ A (Ioi 0)) (a : Fin m → Aff n)
    {f : Space m n → ℝ} (hf : f ∈ base A m n) (x : RealEuclidean n) :
    AnalyticAt ℝ f (source a x) := by
  let l := ContinuousLinearMap.fst ℝ (Added m) (RealEuclidean n)
  let u := ContinuousLinearMap.snd ℝ (Added m) (RealEuclidean n)
  let s := (ContinuousLinearMap.fst ℝ (RealEuclidean m) (RealEuclidean m)).comp l
  let w := (ContinuousLinearMap.snd ℝ (RealEuclidean m) (RealEuclidean m)).comp l
  have hs (i : Fin m) (z : Space m n) : AnalyticAt ℝ (fun y : Space m n ↦ y.1.1 i) z :=
    ((ContinuousLinearMap.proj (R := ℝ) i).comp s).analyticAt z
  have hl : base A m n ≤ analyticOnNhdSubalgebra (Set.range (source a)) := by
    apply Algebra.adjoin_le
    rintro g (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨c, rfl⟩) | ⟨⟨i, r⟩, rfl⟩)
    · intro y _
      exact hs i y
    · intro y _
      exact ((ContinuousLinearMap.proj (R := ℝ) i).comp u).analyticAt y
    · rintro _ ⟨x, rfl⟩
      have hx : boxInput a x ∈ (unitBox m).closedBox :=
        (unitBox m).mem_closedBox.mpr fun i ↦
          ⟨(smallRho_open (a i x)).1.le, (smallRho_open (a i x)).2.le⟩
      have hc := ((unitBox m).analyticNearClosedBox_iff.mp c.property) _ hx
      exact hc.comp (f := fun z : Space m n ↦ z.1.2) (w.analyticAt _)
    · rintro _ ⟨x, rfl⟩
      change AnalyticAt ℝ (iteratedDeriv r A ∘ (fun z : Space m n ↦ z.1.1 i + 0)) _
      have hp : 0 < (source a x).1.1 i + 0 := by
        change 0 < 1 + (a i x)^2 + 0
        positivity
      rw [iteratedDeriv_eq_iterate]
      exact ((hA.iterated_deriv r) _ hp).comp (f := fun z : Space m n ↦ z.1.1 i + 0)
        ((hs i _).add analyticAt_const)
  exact hl hf _ ⟨x, rfl⟩

/-- A rational expression on a fixed graph. Its denominator need only
be nonzero on that graph. -/
def Rep (A : ℝ → ℝ) (a : Fin m → Aff n) (f : RealEuclideanFunction n) : Prop :=
  ∃ P Q : Space m n → ℝ, P ∈ base A m n ∧ Q ∈ base A m n ∧
    (∀ x, Q (source a x) ≠ 0) ∧ (∀ x, Q (source a x) * f x = P (source a x))

namespace Rep

variable {a : Fin m → Aff n} {f g : RealEuclideanFunction n}

theorem of_mem {P : Space m n → ℝ} (hp : P ∈ base A m n)
    (h : ∀ x, f x = P (source a x)) : Rep A a f := by
  exact ⟨P, 1, hp, (base A m n).one_mem, fun _ ↦ one_ne_zero, fun x ↦ by simp [h x]⟩

theorem add (hf : Rep A a f) (hg : Rep A a g) : Rep A a (f + g) := by
  rcases hf with ⟨P,Q,hp,hq,hq0,he⟩
  rcases hg with ⟨R,S,hr,hs,hs0,he'⟩
  let B := base A m n
  refine ⟨P*S + R*Q, Q*S, B.add_mem (B.mul_mem hp hs) (B.mul_mem hr hq), B.mul_mem hq hs,
    fun x ↦ mul_ne_zero (hq0 x) (hs0 x), ?_⟩
  intro x
  simp only [Pi.mul_apply, Pi.add_apply, ← he x, ← he' x]
  ring

theorem mul (hf : Rep A a f) (hg : Rep A a g) : Rep A a (f * g) := by
  rcases hf with ⟨P,Q,hp,hq,hq0,he⟩
  rcases hg with ⟨R,S,hr,hs,hs0,he'⟩
  let B := base A m n
  refine ⟨P*R, Q*S, B.mul_mem hp hr, B.mul_mem hq hs,
    fun x ↦ mul_ne_zero (hq0 x) (hs0 x), ?_⟩
  intro x
  simp only [Pi.mul_apply, ← he x, ← he' x]
  ring

theorem inv (hf : Rep A a f) (hn : ∀ x, f x ≠ 0) : Rep A a f⁻¹ := by
  rcases hf with ⟨P,Q,hp,hq,hq0,he⟩
  refine ⟨Q,P,hq,hp,?_,?_⟩
  · intro x
    rw [← he x]
    exact mul_ne_zero (hq0 x) (hn x)
  · intro x
    simp [← he x, hn x]

end Rep

theorem lift_box {p : ℕ} (h : RealEuclideanFunction p)
    (hh : AnalyticOnNhd ℝ h (cube p)) (b : Fin p → Aff n) (a : Fin m → Aff n)
    (ι : Fin p → Fin m) (hι : ∀ i, a (ι i) = b i) :
    Rep A a (h ∘ boxInput b) := by
  let proj : RealEuclidean m → RealEuclidean p := fun w i ↦ w (ι i)
  have hc : (unitBox m).AnalyticNearClosedBox (h ∘ proj) := by
    rw [(unitBox m).analyticNearClosedBox_iff]
    intro w hw
    have hwi := (unitBox m).mem_closedBox.mp hw
    have hw' : proj w ∈ cube p := ⟨fun i ↦ (hwi (ι i)).1, fun i ↦ (hwi (ι i)).2⟩
    apply (hh _ hw').comp (f := proj)
    exact AnalyticAt.pi fun i ↦ (ContinuousLinearMap.proj (R := ℝ) (ι i)).analyticAt w
  apply Rep.of_mem (restrictedBoxCoefficientPullback_mem_base (unitBox m) (generators A m n)
    ⟨h ∘ proj, hc⟩)
  intro x
  change h (boxInput b x) = h (proj (boxInput a x))
  apply congrArg h
  funext i
  simp [boxInput, proj, hι]

/-- List the arguments before choosing graph coordinates. This permits a
single common lift for any finite collection of expressions. -/
theorem support {f : RealEuclideanFunction n} (hf : AnalyticForm A n f) :
    ∃ S : Finset (Aff n), ∀ m (a : Fin m → Aff n),
      (∀ l ∈ S, ∃ i, a i = l) → Rep A a f := by
  classical
  induction hf with
  | const c =>
      refine ⟨∅, fun m a _ ↦ ?_⟩
      exact Rep.of_mem ((base A m n).algebraMap_mem c) (fun _ ↦ rfl)
  | affine l =>
      exact ⟨∅, fun _ _ _ ↦ Rep.of_mem (affine_mem l) (fun _ ↦ rfl)⟩
  | jet r l =>
      refine ⟨{l}, ?_⟩
      intro m a ha
      obtain ⟨i, hi⟩ := ha l (Finset.mem_singleton_self l)
      have hg : restrictedAbelJet A i (offset i) r ∈ base A m n :=
        specialGenerator_mem_base (unitBox m) ⟨(i, r), rfl⟩
      apply Rep.of_mem hg
      intro x
      change iteratedDeriv r A (1 + (l x)^2) =
        iteratedDeriv r A (1 + (a i x)^2 + 0)
      rw [hi, add_zero]
  | box h hh b =>
      refine ⟨Finset.univ.image b, ?_⟩
      intro m a ha
      choose ι hι using (fun i ↦ ha (b i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
      exact lift_box h hh b a ι hι
  | add _ _ ih ih' =>
      rcases ih with ⟨S, hs⟩
      rcases ih' with ⟨T, ht⟩
      exact ⟨S ∪ T, fun m a ha ↦
        (hs m a (fun l hl ↦ ha l (Finset.mem_union_left T hl))).add
        (ht m a (fun l hl ↦ ha l (Finset.mem_union_right S hl)))⟩
  | mul _ _ ih ih' =>
      rcases ih with ⟨S, hs⟩
      rcases ih' with ⟨T, ht⟩
      exact ⟨S ∪ T, fun m a ha ↦
        (hs m a (fun l hl ↦ ha l (Finset.mem_union_left T hl))).mul
        (ht m a (fun l hl ↦ ha l (Finset.mem_union_right S hl)))⟩
  | inv _ hn ih =>
      rcases ih with ⟨S, hs⟩
      exact ⟨S, fun m a ha ↦ (hs m a ha).inv hn⟩

theorem common_support (F : Fin n → RealEuclideanFunction n)
    (hf : ∀ i, AnalyticForm A n (F i)) :
    ∃ (m : ℕ) (a : Fin m → Aff n), ∀ i, Rep A a (F i) := by
  classical
  choose S hs using (fun i ↦ support (hf i))
  let T := Finset.univ.biUnion S
  let e := Fintype.equivFin ↥T
  refine ⟨_, fun j ↦ (e.symm j).val, fun i ↦ hs i _ _ ?_⟩
  intro l hl
  have h : l ∈ T := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hl⟩
  exact ⟨e ⟨l,h⟩, by simp⟩

end Short.AnalyticLift
