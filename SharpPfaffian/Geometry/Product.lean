module

public import SharpPfaffian.Geometry.Model

@[expose] public section

/-!
# Independent products of triangular models

Rows are concatenated in the same order as ambient coordinates.
The error in a pulled back row still uses only the earlier rows
of the combined product, including that row.
-/

namespace SharpLN.Triangular.Model

open LN Presentation Set Filter Function
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {m n : ℕ} {W : Set (RealSpace m)} {V : Set (RealSpace n)}

def free (m : ℕ) : Model (univ : Set (RealSpace m)) where
  f _ := 0
  row _ _ := 0
  smooth _ _ := contDiffAt_const
  continuous _ _ _ := continuousAt_const
  error _ _ _ _ := ⟨0,le_rfl,Eventually.of_forall fun _ => by simp⟩

def restrict (P : Model W) {S : Set (RealSpace m)} (hs : S ⊆ W) : Model S where
  f := P.f
  row := P.row
  smooth x hx := P.smooth x (hs hx)
  continuous i x hx := P.continuous i x (hs hx)
  error i x hx := P.error i x (hs hx)

theorem project_norm (e : Fin m ↪ Fin n) (x : RealSpace n) : ‖project e x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => norm_le_pi_norm x (e i)

theorem project_prefix (e : Fin m ↪ Fin n) (he : StrictMono e) (i : Fin m) (x : RealSpace n) :
    truncate (i.val+1) (project e x) = project e (truncate ((e i).val+1) x) := by
  funext j
  have hh : j.val < i.val+1 ↔ (e j).val < (e i).val+1 := by
    rw [Nat.lt_succ_iff,Nat.lt_succ_iff]
    exact he.le_iff_le.symm
  simp only [project,comp_apply,truncate,hh]

theorem preimage_error (P : Model W) (e : Fin m ↪ Fin n) (he : StrictMono e)
    {F : RealSpace n → RealSpace n} (hf : ∀ x, project e (F x) = P.f (project e x))
    (i : Fin m) {x : RealSpace n} (hx : project e x ∈ W)
    (hz : truncate ((e i).val+1) (F x) = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝 x,
      ‖fderiv ℝ (fun z => F z (e i)) y - (P.row i (project e y)).comp (linearProject e)‖ ≤
        M * ‖truncate ((e i).val+1) (F y)‖ := by
  let p := linearProject e
  let g := fun z => P.f z i
  have h₀ : truncate (i.val+1) (P.f (project e x)) = 0 := by
    rw [← hf,project_prefix e he,hz]; rfl
  have hh : (fun z => F z (e i)) = g ∘ project e := funext fun z => congrFun (hf z) i
  obtain ⟨M,hM,hm⟩ := P.error i _ hx h₀
  have ht := (continuous_project e).tendsto x
  have hd : ContDiffAt ℝ 1 g (project e x) := contDiffAt_pi.mp (P.smooth _ hx) i
  refine ⟨M*‖p‖,by positivity,?_⟩
  filter_upwards [ht.eventually hm,ht.eventually (hd.eventually (by simp))] with y hm hd
  have ha := ((hd.differentiableAt one_ne_zero).hasFDerivAt.comp y p.hasFDerivAt).fderiv
  rw [hh,ha,← ContinuousLinearMap.sub_comp]
  rw [← hf,project_prefix e he] at hm
  have hm' := hm.trans (mul_le_mul_of_nonneg_left (project_norm e _) hM)
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right hm' (norm_nonneg _))).trans_eq (by ring)

variable (P : Model W) (Q : Model V)

def productValue (z : RealSpace (m+n)) :=
  join (P.f (project (left m n) z), Q.f (project (right m n) z))

def productRow : Fin (m+n) → RealSpace (m+n) → RealSpace (m+n) →L[ℝ] ℝ :=
  Fin.append (fun i z => (P.row i (project (left m n) z)).comp (linearProject (left m n)))
    (fun i z => (Q.row i (project (right m n) z)).comp (linearProject (right m n)))

theorem product_left (x) : project (left m n) (P.productValue Q x) = P.f (project (left m n) x) :=
  left_join _ _

theorem product_right (x) : project (right m n) (P.productValue Q x) = Q.f (project (right m n) x) :=
  right_join _ _

def product : Model (joinSet W V) where
  f := P.productValue Q
  row := P.productRow Q
  smooth x hx := by
    refine contDiffAt_pi.mpr (Fin.addCases (fun i => ?_) (fun i => ?_))
    · have h (z) : P.productValue Q z (Fin.castAdd n i) = P.f (project (left m n) z) i :=
        congrFun (P.product_left Q z) i
      simp only [h]
      exact (contDiffAt_pi.mp (P.smooth _ hx.1) i).comp x (linearProject _).contDiff.contDiffAt
    · have h (z) : P.productValue Q z (Fin.natAdd m i) = Q.f (project (right m n) z) i :=
        congrFun (P.product_right Q z) i
      simp only [h]
      exact (contDiffAt_pi.mp (Q.smooth _ hx.2) i).comp x (linearProject _).contDiff.contDiffAt
  continuous := by
    refine Fin.addCases (fun i x hx => ?_) (fun i x hx => ?_)
    · simp only [productRow,Fin.append_left]
      exact ((P.continuous i _ hx.1).comp (continuous_project _).continuousAt).clm_comp continuousAt_const
    · simp only [productRow,Fin.append_right]
      exact ((Q.continuous i _ hx.2).comp (continuous_project _).continuousAt).clm_comp continuousAt_const
  error := by
    refine Fin.addCases (fun i x hx hz => ?_) (fun i x hx hz => ?_)
    · simp only [productRow,Fin.append_left]
      exact P.preimage_error (left m n) (fun _ _ h => h) (P.product_left Q) i hx.1 hz
    · simp only [productRow,Fin.append_right]
      exact Q.preimage_error (right m n) (fun _ _ h => Nat.add_lt_add_left h _) (P.product_right Q) i hx.2 hz

theorem product_locus : (P.product Q).locus (m+n) = joinSet (P.locus m) (Q.locus n) := by
  rw [locus_all,locus_all,locus_all]
  ext z
  change P.productValue Q z = 0 ↔ P.f (project (left m n) z) = 0 ∧ Q.f (project (right m n) z) = 0
  rw [← product_left P Q,← product_right P Q]
  constructor
  · intro h
    rw [h]
    exact ⟨rfl,rfl⟩
  · rintro ⟨h,h'⟩
    exact funext (Fin.addCases (fun i => congrFun h i) (fun i => congrFun h' i))

end
end SharpLN.Triangular.Model
