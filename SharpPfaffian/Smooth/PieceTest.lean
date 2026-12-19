module

public import SharpPfaffian.Smooth.Dimension
public import SharpPfaffian.Smooth.RegularTests

@[expose] public section

/-!
# Bounds for the intrinsic pieces

The auxiliary decomposition in the proof of dimension drop
does not enter these costs.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set Filter

open scoped Topology

namespace Smooth

variable {m k F D w : ℕ} {A : Assignment} {S T : Set (RealSpace m)}

def pieceWeight (m w : ℕ) := 2 + Test.nearWeight m (2 + (sheetWeight m + w))

theorem piece_test (e : Fin k ↪ Fin m) (hs : Test A F D 2 (fun x => x ∈ S))
    (ht : Test A F D w (fun x => x ∈ T)) :
    Test A F D (pieceWeight m w) (fun x => x ∈ piece S e T) := by
  apply hs.both
  apply Test.near id
  let i : Fin m → Fin m ⊕ Fin m := Sum.inr
  exact (hs.rename i).implies ((regular_test e hs i).both (ht.rename i))

theorem piece_open_image (e : Fin k ↪ Fin m) :
    IsOpen (project e '' piece S e T) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨B, hb, hs, ⟨c⟩⟩ := sheet_piece hx
  have hc := c.chart.open_image
  rw [c.index] at hc
  exact mem_of_superset (hc.mem_nhds (mem_image_of_mem _ hb)) (image_mono hs)

end Smooth

end SharpLN.Extension
