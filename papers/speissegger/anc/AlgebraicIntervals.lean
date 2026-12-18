module

public import AlgebraicBand
public import AlgebraicHeights
public import OrdersFibre

@[expose] public section
noncomputable section
open Set 
namespace Speissegger.AlgebraicSections
open Question
open FamilyQuestion (fibre Given Names)
set_option autoImplicit false

open Orders
variable {L : FirstOrder.Language.{0,0}} [L.Structure ℝ] [Field L]
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] {S : Set (A × ℝ)}

theorem cut_named (hs : Defined L S) : Defined L {w : A × ℝ | w.2 ∈ cuts (fibre S w.1)} :=
  hs.compl.diff hs.compl.slice_interior

theorem band_named (hs : Defined L S) (hf : ∀ a, (cuts (fibre S a)).Finite) (n : ℕ) :
    Defined L {w : A × ℝ | w.2 ∈ band (fibre S w.1) n} :=
  hs.inter (ranks_named (cut_named hs) hf n)

end Speissegger.AlgebraicSections
