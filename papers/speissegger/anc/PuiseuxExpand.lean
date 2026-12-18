module
public import PuiseuxAffine
public import PuiseuxNormalized

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Puiseux
set_option autoImplicit false

variable {X : Type} {l : Filter X} {x y a : X → ℝ} {v : ℝ} {s : ℚ} {k : ℕ}

/-- Taylor expansion after the centre and positive rescaling are selected. -/
structure Expansion (l : Filter X) (x y : X → ℝ) (v : ℝ) (a : X → ℝ) (s : ℚ) (k : ℕ) where
  b : ℝ → ℝ
  γ : ℚ
  u : ℝ
  center : Conv b v
  pos : 0 < γ
  nz : u ≠ 0
  limit : Tendsto (affine x y b γ) l (𝓝 u)
  c : Fin k → ℝ → ℝ
  lower : ∀ i, Germ (c i)
  depressed : ∀ i, i.val + 1 = k → c i = 0
  tail : X → ℝ
  val : ℝ
  unit : val ≠ 0
  kernel : Kernel l x (affine x y b γ) u tail (fun _ => val)
  identity : ∀ᶠ z in l, a z = (∑ i, c i (x z) * (affine x y b γ z)^i.val) +
    H (s + γ*k) (x z) * (affine x y b γ z)^k * tail z

theorem HasOrder.expand [NeBot l] (h : HasOrder l x y v a s k)
    (hx : Tendsto x l (𝓝[>] 0)) (hy : Tendsto y l (𝓝 v)) (hc : Comparable l x y) (hk : 0 < k) :
    Nonempty (Expansion l x y v a s k) := by
  obtain ⟨r,hr,F,hF,ho,he⟩ := h
  let D := (ho.depress hF hk).some
  let b := fun t => D.center (H r t)
  have hb : Conv b v := ⟨r,hr,_,D.analytic_center,D.value,.of_forall fun _ => rfl⟩
  obtain ⟨γ,u,hγ,hu,ht⟩ := hc.pick hx hy hb
  let w := affine x y b γ
  let d := fun z => H γ (x z) * w z
  let c := fun (i : Fin k) t => H (s+γ*i.val) t * D.coeff i (H r t)
  let T := fun z => D.tail (H r (x z),d z)
  have hd : Kernel l x w u d (fun _ => 0) := by
    simpa using ((Conv.power hγ).kernel (w := w) (v := u) hx).mul Kernel.state hx
  have hT : Kernel l x w u T (fun _ => D.tail (0,0)) :=
    ((Conv.power hr).kernel hx).combine hd hx D.analytic_tail
  refine ⟨⟨b,γ,u,hb,hγ,hu,ht,c,?_,?_,T,D.tail (0,0),D.unit,hT,?_⟩⟩
  · intro i
    exact ⟨s+γ*i.val,0,_,⟨r,hr,D.coeff i,D.analytic_coeff i,D.lower i,.of_forall fun _ => rfl⟩,
      .of_forall fun _ => rfl⟩
  · intro i hi
    funext t
    simp [c,D.penultimate i hi]
  have hlim := ((H_lim hr).comp hx).prodMk_nhds (hd.limit hx ht)
  filter_upwards [he,hx.eventually self_mem_nhdsWithin,hlim.eventually D.identity] with z he hz h
  have hc : D.center (H r (x z)) + d z = y z := by
    change b (x z) + H γ (x z) * ((y z - b (x z)) / H γ (x z)) = y z
    rw [mul_div_cancel₀ _ (H_ne hz _),add_sub_cancel]
  simp only [Function.comp_apply,hc] at h
  rw [he,h,mul_add,Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [c,d,w,mul_pow,H_add hz,H_nat hz]
    ring
  · simp only [T,d,w,mul_pow,H_add hz,H_nat hz]
    ring

end Speissegger.Puiseux
