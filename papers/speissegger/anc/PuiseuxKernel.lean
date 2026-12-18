module
public import PuiseuxAlgebra

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Puiseux
set_option autoImplicit false

variable {X : Type} {l : Filter X} {x w y a b : X → ℝ} {v t : ℝ} {f g : ℝ → ℝ}
variable (hx : Tendsto x l (𝓝[>] 0))

theorem Kernel.congr (h : Kernel l x w v a f) (he : a =ᶠ[l] b) : Kernel l x w v b f := by
  obtain ⟨r,hr,A,hA,ha,hf⟩ := h
  exact ⟨r,hr,A,hA,ha,he.symm.trans hf⟩

theorem Kernel.limit (h : Kernel l x w v a f) (hx : Tendsto x l (𝓝[>] 0))
    (hw : Tendsto w l (𝓝 v)) : Tendsto a l (𝓝 (f v)) := by
  obtain ⟨r,hr,A,hA,ha,hf⟩ := h
  rw [← ha]
  exact (hA.continuousAt.tendsto.comp (((H_lim hr).comp hx).prodMk_nhds hw)).congr' (EventuallyEq.symm hf)

theorem Kernel.const (t : ℝ) : Kernel l x w v (fun _ => t) (fun _ => t) :=
  ⟨1,one_pos,fun _ => t,analyticAt_const,fun _ => rfl,.of_forall fun _ => rfl⟩

theorem Kernel.state : Kernel l x w v w id :=
  ⟨1,one_pos,Prod.snd,analyticAt_snd,fun _ => rfl,.of_forall fun _ => rfl⟩

theorem Conv.kernel (h : Conv f t) (hx : Tendsto x l (𝓝[>] 0)) :
    Kernel l x w v (fun z => f (x z)) (fun _ => t) := by
  obtain ⟨r,hr,A,hA,hv,he⟩ := h
  exact ⟨r,hr,fun p => A p.1,hA.comp_of_eq analyticAt_fst rfl,fun _ => hv,hx.eventually he⟩

theorem Kernel.combine (ha : Kernel l x w v a f) (hb : Kernel l x w v b g)
    (hx : Tendsto x l (𝓝[>] 0)) {F : ℝ × ℝ → ℝ} (hF : AnalyticAt ℝ F (f v,g v)) :
    Kernel l x w v (fun z => F (a z,b z)) (fun t => F (f t,g t)) := by
  obtain ⟨r,hr,A,hA,ha,he⟩ := ha
  obtain ⟨s,hs,B,hB,hb,hi⟩ := hb
  obtain ⟨t,m,n,ht,hm,hn,rfl,rfl⟩ := common hr hs
  have h₁ : AnalyticAt ℝ (fun p : ℝ × ℝ => A (p.1^m,p.2)) (0,v) :=
    hA.comp_of_eq ((analyticAt_fst.fun_pow _).prod analyticAt_snd) (by simp [hm.ne'])
  have h₂ : AnalyticAt ℝ (fun p : ℝ × ℝ => B (p.1^n,p.2)) (0,v) :=
    hB.comp_of_eq ((analyticAt_fst.fun_pow _).prod analyticAt_snd) (by simp [hn.ne'])
  have eq (u : ℝ) : (A (0^m,u),B (0^n,u)) = (f u,g u) := by rw [zero_pow hm.ne',zero_pow hn.ne',ha,hb]
  refine ⟨t,ht,fun p => F (A (p.1^m,p.2),B (p.1^n,p.2)),hF.comp_of_eq (h₁.prod h₂) (eq v),
    fun u => congrArg F (eq u),?_⟩
  filter_upwards [he,hi,hx.eventually self_mem_nhdsWithin] with z he hi hz
  rw [he,hi,H_nat hz,H_nat hz]

theorem Kernel.add (ha : Kernel l x w v a f) (hb : Kernel l x w v b g)
    (hx : Tendsto x l (𝓝[>] 0)) :
    Kernel l x w v (fun z => a z+b z) (fun t => f t+g t) :=
  ha.combine hb hx (F := fun p => p.1+p.2) (analyticAt_fst.add analyticAt_snd)

theorem Kernel.mul (ha : Kernel l x w v a f) (hb : Kernel l x w v b g)
    (hx : Tendsto x l (𝓝[>] 0)) :
    Kernel l x w v (fun z => a z*b z) (fun t => f t*g t) :=
  ha.combine hb hx (F := fun p => p.1*p.2) (analyticAt_fst.mul analyticAt_snd)

theorem Kernel.replace (ha : Kernel l x y t a f) (hb : Kernel l x w v y g)
    (hv : g v = t) (hx : Tendsto x l (𝓝[>] 0)) :
    Kernel l x w v a (fun z => f (g z)) := by
  obtain ⟨r,hr,A,hA,he,hi⟩ := ha
  have h := ((Conv.power hr).kernel hx).combine hb hx (F := A) (hv.symm ▸ hA)
  simpa only [he] using h.congr (EventuallyEq.symm hi)

end Speissegger.Puiseux
