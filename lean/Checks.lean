import ContactChecks
import SepChecks

namespace Lock
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem bodies_ok : (List.range 26).all bodyOK = true := by decide +kernel

def rowOK (i : Nat) : Bool :=
  (List.range 26).all fun j => decide (j ≤ i) || listed i j

theorem pair_list (i j : Nat) (lt : i < j) (bound : j < 26) : listed i j = true := by
  have a : (List.range 26).all rowOK = true := by
    iterate 6
      apply chunk 4
      · decide +kernel
    decide +kernel
  have b := List.all_eq_true.mp a i (List.mem_range.mpr (by omega))
  have h := List.all_eq_true.mp b j (List.mem_range.mpr bound)
  simpa [Nat.not_le.mpr lt] using h

theorem motions_ok : motions.all motionOK = true := by
  iterate 6
    apply chunk 4
    · decide +kernel
  decide +kernel

theorem motion_list (d : Nat) (hd : d < 26) : ∃ m ∈ motions, m.1 = d := by
  have h : (List.range 26).all (fun i => motions.any fun m => m.1 == i) = true := by
    decide +kernel
  simpa [List.any_eq_true] using List.all_eq_true.mp h d (List.mem_range.mpr hd)
end Lock
