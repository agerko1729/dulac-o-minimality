module

public import PeriodCycles.Interpolation
public import PeriodCycles.Density
public import PeriodDomains.Linear

@[expose] public section

/-!
# Polynomial dependence on slots

Preserving a restricted polynomial representation needs
no algebraicity in the variables of integration.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory Volumes Boxes MvPolynomial

namespace Polynomial

variable {a m n d e : ℕ} {W : Set (RealSpace a)} {f g : RealSpace a → ℝ}
  {ι : Type*} [Fintype ι]

theorem substitute {p : RealSpace a → RealSpace m} {q : RealSpace m → ℝ}
    (hp : PolyMap p d) (hq : Rep q e) : Rep (q ∘ p) (e*d) := by
  obtain ⟨u,hu,he⟩ := hp
  obtain ⟨v,hv,hf⟩ := hq
  refine ⟨v.eval₂ C u,(substitution_degree v u hu).trans (Nat.mul_le_mul_right _ hv),fun x => ?_⟩
  have h' : (eval x).comp C = RingHom.id ℝ := by ext; simp
  rw [eval_eval₂,h',funext (he x),eval₂_id,hf]
  rfl

namespace On

theorem global (h : Rep f d) : On W f d := ⟨f,h,fun _ _ => rfl⟩

theorem mono (h : On W f d) (hd : d ≤ e) : On W f e := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨p,hp.mono hd,he⟩

theorem congr (h : On W f d) (he : EqOn f g W) : On W g d := by
  obtain ⟨p,hp,hh⟩ := h
  exact ⟨p,hp,hh.trans he⟩

theorem scale (h : On W f d) (c : ℝ) : On W (fun t => c*f t) d := by
  obtain ⟨p,hp,hh⟩ := h
  exact ⟨_,Tests.scale hp c,fun _ ht => congrArg (c*·) (hh ht)⟩

theorem mul (h : On W f d) (h' : On W g e) : On W (fun t => f t * g t) (d+e) := by
  obtain ⟨p,hp,hh⟩ := h
  obtain ⟨q,hq,hk⟩ := h'
  exact ⟨_,hp.mul hq,fun _ ht => congrArg₂ (·*·) (hh ht) (hk ht)⟩

theorem sum {f : ι → RealSpace a → ℝ} (h : ∀ i, On W (f i) d) :
    On W (fun t => ∑ i, f i t) d := by
  choose p hp he using h
  exact ⟨_,Rep.sum hp,fun _ ht => Finset.sum_congr rfl fun i _ => he i ht⟩

theorem determinant {A : RealSpace a → Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i j, On W (fun t => A t i j) d) : On W (fun t => (A t).det) (n*d) := by
  choose p hp he using h
  let B (t : RealSpace a) := Matrix.of (fun i j => p i j t)
  have hB : Rep (fun t => (B t).det) (n*d) := Tests.determinant hp
  refine ⟨_,hB,fun t ht => ?_⟩
  exact congrArg Matrix.det (Matrix.ext (fun i j => he i j ht))

theorem comp {p : RealSpace a → RealSpace m} {q : RealSpace m → ℝ}
    (hp : ∀ i, On W (fun x => p x i) d) (hq : Rep q e) : On W (q ∘ p) (e*d) := by
  choose u hu he using hp
  choose v hv hf using hu
  have h : PolyMap (fun x i => u i x) d := ⟨v,hv,fun x i => hf i x⟩
  exact ⟨_,substitute h hq,fun t ht => congrArg q (funext fun i => he i ht)⟩

theorem graph {v : RealSpace a → RealSpace m} (h : ∀ i, On W (fun t => v t i) d)
    (hd : 1 ≤ d) : GraphOn W v (m+a) (2*d) := by
  choose p hp he using h
  have hs (i : Fin m) : Rep (fun z : RealSpace (m+a) => p i (suffix z)) d := by
    simpa only [mul_one,Function.comp_def] using substitute ((Copy.right m a).poly le_rfl) (hp i)
  have hg := Rep.equalities (fun i : Fin m => (Rep.var (i.castAdd a)).mono hd) hs
  refine ⟨_,hg,fun t ht u => ?_⟩
  simp only [mem_ofPred_eq,Fin.append_left,suffix_append,he _ ht,funext_iff]

end On

/-- Interpolation derives the entire parameter dependence from
values on a fixed finite set. None of the polynomial coefficients
have to be chosen measurably. -/
theorem Interpolation.reconstruct (I : Interpolation W d) (v : I.Index → ℝ)
    (he : ∀ t ∈ W, f t = ∑ i, I.weight i t * v i) : On W f d := by
  have h := Rep.sum (fun i => Tests.scale (I.degree i) (v i))
  refine ⟨_,h,fun t ht => ?_⟩
  rw [he t ht]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem integral {α : Type*} [MeasurableSpace α] {μ : Measure α} {v : RealSpace a → α → ℝ}
    (h : ∀ t ∈ W, Integrable (v t) μ) (hf : ∀ᵐ x ∂μ, On W (fun t => v t x) d) :
    On W (fun t => ∫ x, v t x ∂μ) d := by
  obtain ⟨I⟩ := interpolation W d
  refine I.reconstruct (fun i => ∫ x, v (I.node i) x ∂μ) (fun t ht => ?_)
  calc
    _ = ∫ x, ∑ i, I.weight i t * v (I.node i) x ∂μ :=
      integral_congr_ae (hf.mono (fun _ hx => I.expand hx t ht))
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => (h _ (I.node i).property).const_mul _)]
      simp only [integral_const_mul]

end Polynomial

end SharpPeriods.Cycles
