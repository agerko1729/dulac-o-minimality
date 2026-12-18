module

public import OrdersTopology
public import GlobalLayers

@[expose] public section
noncomputable section
open Set DulacOmin
namespace Speissegger.AlgebraicSections
open Question
open FamilyQuestion (fibre Given Names)
set_option autoImplicit false

open Orders (Map Defined pure)
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Plane → Plane}

theorem direction {F : A × Plane → ℝ} (hf : Map pure F)
    (hd : ∀ a z, DifferentiableAt ℝ (fun x => F (a,x)) z) (hv : Map pure V) :
    Map pure (fun w : A × Plane => fderiv ℝ (fun z => F (w.1,z)) w.2 (V w)) := by
  let H := fun p : (A × Plane) × ℝ => F (p.1.1,p.2 • V p.1 + p.1.2)
  let q := Map.var (L := pure) (X := (A × Plane) × ℝ)
  let v := q.fst.map hv
  have hH : Map pure H := (q.fst.fst.pair (((q.snd.mul v.fst).pair (q.snd.mul v.snd)).add q.fst.snd)).map hf
  convert ((Map.var (L := pure) (X := A × Plane)).pair (Map.const (0:ℝ))).map hH.dF using 1
  funext w
  let g := fun s : ℝ => s • V w + w.2
  have he : g 0 = w.2 := by simp [g]
  have hg : HasDerivAt g (V w) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (V w)).add_const w.2
  have hh := ((hd w.1 (g 0)).hasFDerivAt.comp_hasDerivAt 0 hg).deriv
  rw [he] at hh
  exact hh.symm

theorem jet_named (h : Cycles.Global V) (hv : Map pure V) (n : ℕ) : Map pure (Recovery.jet V n) := by
  induction n with
  | zero => exact hv.fst
  | succ n ih =>
    exact direction ih (fun a z => (Recovery.analytic_jet h.analytic n a z).differentiableAt) (Map.const (0,1))

theorem layer_named (h : Cycles.Global V) (hv : Map pure V) (n : ℕ) :
    Defined pure (Cycles.layer V univ n) := by
  have hh := jet_named h hv n
  have ht := direction hh (fun a z => (Recovery.analytic_jet h.analytic n a z).differentiableAt) hv
  have hz := (jet_named h hv (n+1)).test .origin
  exact (Defined.univ.inter (hz.compl.inter (ht.test .origin).compl)).inter (hh.test .origin)

end Speissegger.AlgebraicSections
