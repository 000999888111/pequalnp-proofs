import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_8067 : (let left := fun (a b c : Nat) => ((List.range 9).filter (fun k => (3 : Nat).testBit b && (6 : Nat).testBit c && (5 : Nat).testBit ((k / 3) % 3) && (a != ((k / 1) % 3)) && (a != ((k / 3) % 3)) && (b != ((k / 1) % 3)) && (c != ((k / 1) % 3)))).length; let right := fun (a b c : Nat) => ((List.range 9).filter (fun k => (6 : Nat).testBit b && (3 : Nat).testBit c && (a != ((k / 1) % 3)) && (b != ((k / 1) % 3)) && (b != ((k / 3) % 3)) && (c != ((k / 1) % 3)))).length; let ways := fun (a : Nat) => ((List.range 9).map (fun t => let b := t / 3; let c := t % 3; left a b c * right a b c)).sum; ∀ a : Fin 3, ways a.val = ([2,16,2] : List Nat).getD a.val 0) := by
  decide +kernel
