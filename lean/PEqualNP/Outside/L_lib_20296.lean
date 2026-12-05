import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_20296 : (let blocks : List (List (Nat × Nat)) := [[(2,2),(4,1),(5,1),(5,1)],[(2,2),(5,2),(6,2)],[(2,2),(6,1),(6,2)]]; let colors := List.range 3; let pathCount := fun (e : Nat × Nat) (d : Nat) => ((List.range (2 ^ (e.1-1))).filter fun w => (e.2 + ((List.range (e.1-1)).map (fun i => if w.testBit i then 2 else 1)).sum) % 3 == d).length; let tab := blocks.map (fun b => colors.map (fun d => (b.map (fun e => pathCount e d)).prod)); let atDelta := fun (b x y : Nat) => (tab.getD b []).getD ((y + 3 - x) % 3) 0; let ways := fun (y : Nat) => colors.map (fun i => colors.map (fun j => atDelta 0 0 i * atDelta 1 i j * atDelta 2 j y)); colors.map (fun y => ((ways y).map List.sum).sum) = [934725,1432035,1368510] ∧ colors.map (fun y => ((ways y).map (fun row => (row.filter (fun w => w != 0)).length)).sum) = [2,3,3] ∧ colors.map (fun y => ((ways y).filter (fun row => row.any (fun w => w != 0))).length) = [2,2,2]) := by
  decide +kernel
