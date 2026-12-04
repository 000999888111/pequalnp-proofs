import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_18661

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_lib_18661

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_18661 :
  (let blocks : List (List (Nat × Nat)) := [[(2,2),(4,2),(5,1),(6,1)],[(2,2),(4,2),(6,2)]]; let colors := List.range 3; let pathCount := fun (e : Nat × Nat) (d : Nat) => ((List.range (2 ^ (e.1-1))).filter fun w => (e.2 + ((List.range (e.1-1)).map (fun i => if w.testBit i then 2 else 1)).sum) % 3 == d).length; let tab := blocks.map (fun b => colors.map (fun d => (b.map (fun e => pathCount e d)).prod)); let atDelta := fun (b x y : Nat) => (tab.getD b []).getD ((y + 3 - x) % 3) 0; let ways := fun (y : Nat) => colors.map (fun m => atDelta 0 0 m * atDelta 1 m y); colors.map (fun y => (ways y).sum) = [5445,11385,5940] ∧ colors.map (fun y => ((ways y).filter (fun v => v != 0)).length) = [1,2,1]) := by
  decide +kernel
