module

public import SharpLN.CountingDensity
public import SharpLN.OpenAtlas

/-!
# Cone charts over a full-rank terminal stratum

The projected map on the stratum supplies the inverse charts. Adding
independent ray directions in its kernel preserves injectivity there.
No upper bound on the ray parameters is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Sheets

open Set Function FiberDescent
open scoped Topology

noncomputable section

variable {k j m q D : ℕ} {b η : ℝ}

def rays (v : Fin j → E k) : (Fin j → ℝ) →L[ℝ] E k :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (v i)

theorem rays_apply (v : Fin j → E k) (t : Fin j → ℝ) : rays v t = ∑ i, t i • v i := by
  simp [rays]

theorem injective_rays (v : Fin j → E k) (hv : LinearIndependent ℝ v) :
    Injective (rays v) := by
  intro s t he
  have h : rays v (s-t) = 0 := by rw [map_sub, he, sub_self]
  rw [rays_apply] at h
  exact sub_eq_zero.mp (funext (Fintype.linearIndependent_iff.mp hv _ h))

def productEquiv (hj : j ≤ k) : E k ≃L[ℝ] (Fin j → ℝ) × E (k-j) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod]; omega)

variable {f : Piece m (k-j)}

theorem cone_chart (hj : j ≤ k) (d : Presentation q b η D f) (hlt : η < b)
    (u : E m → E k) (hu : ∀ x ∈ f.source, DifferentiableAt ℝ u x)
    (v : Fin j → E k) (hv : LinearIndependent ℝ v)
    (L : E k →ₗ[ℝ] E (k-j)) (hL : ∀ i, L (v i) = 0)
    (he : f.map = L ∘ f.source.domRestrict u) (x : (Fin j → ℝ) × f.source) :
    ∃ a : Chart (cone (f.source.domRestrict u) v), x ∈ a.param '' a.V := by
  obtain ⟨c, hc, hd⟩ := smooth_chart d hlt x.2
  let W := productEquiv hj
  let s := fun t => (W t).1
  let z := fun t => (W t).2
  let V := z ⁻¹' c.V
  let w := fun t => (s t, c.param (z t))
  let g := cone (f.source.domRestrict u) v
  have hp : w '' V = Prod.snd ⁻¹' (c.param '' c.V) := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨z t, ht, rfl⟩
    · rintro ⟨t, ht, heq⟩
      refine ⟨W.symm (y.1,t), ?_, ?_⟩
      · simpa [V, z] using ht
      · simp [w, s, z, heq]
  have hcont : ContinuousOn w V := W.continuous.fst.continuousOn.prodMk
    (c.cont.comp W.continuous.snd.continuousOn fun _ ht => ht)
  have hg (t : E k) : g (w t) = u (c.param (z t)).val + rays v (s t) := by
    rw [rays_apply]; rfl
  have hpr (t : E k) : L (g (w t)) = f.map (c.param (z t)) := by
    rw [hg, rays_apply, map_add, map_sum]
    simp only [map_smul, hL, smul_zero, Finset.sum_const_zero, add_zero]
    exact (congrFun he (c.param (z t))).symm
  have hi : InjOn (g ∘ w) V := by
    intro a ha t ht heq
    change g (w a) = g (w t) at heq
    have hz : z a = z t := c.inject ha ht ((hpr a).symm.trans ((congrArg L heq).trans (hpr t)))
    rw [hg, hg, hz] at heq
    exact W.injective (Prod.ext (injective_rays v hv (add_left_cancel heq)) hz)
  have hdiff (t : E k) (ht : t ∈ V) : DifferentiableAt ℝ (g ∘ w) t := by
    change DifferentiableAt ℝ (fun t => g (w t)) t
    rw [funext hg]
    have hu' := (hu _ (c.param (z t)).prop).comp (z t) (hd (z t) ht)
    exact (hu'.comp t W.differentiableAt.snd).add
      ((rays v).differentiableAt.comp t W.differentiableAt.fst)
  have ho : IsOpen (w '' V) := hp.symm ▸ c.open_image.preimage continuous_snd
  refine ⟨⟨V, w, c.openV.preimage W.continuous.snd, ho, hcont, hi, hdiff⟩, ?_⟩
  change x ∈ w '' V
  rw [hp]
  exact hc

theorem cone_atlas (hj : j ≤ k) (d : Presentation q b η D f) (hlt : η < b)
    (u : E m → E k) (hu : ∀ x ∈ f.source, DifferentiableAt ℝ u x)
    (v : Fin j → E k) (hv : LinearIndependent ℝ v)
    (L : E k →ₗ[ℝ] E (k-j)) (hL : ∀ i, L (v i) = 0)
    (he : f.map = L ∘ f.source.domRestrict u) {S : Set ((Fin j → ℝ) × f.source)}
    (hs : IsOpen S) (hne : S.Nonempty) :
    Nonempty (Atlas (S.domRestrict (cone (f.source.domRestrict u) v))) := by
  let : Nonempty S := hne.to_subtype
  apply atlas_of_charts
  intro x
  obtain ⟨c, hc⟩ := cone_chart hj d hlt u hu v hv L hL he x.val
  exact c.restrict hs x hc

end
end SharpLN.Sheets
