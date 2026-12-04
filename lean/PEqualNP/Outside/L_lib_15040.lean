import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_15040 : (let edges : List (Nat × Nat) := [(0,1),(0,3),(0,9),(0,11),(1,4),(1,5),(1,6),(1,7),(1,11),(2,4),(2,5),(2,7),(2,9),(2,11),(3,4),(3,6),(3,9),(3,10),(4,5),(4,6),(4,10),(5,6),(5,8),(5,10),(6,7),(6,9),(6,11),(7,9),(7,10),(8,9),(8,10),(8,11),(9,11)]; let x : List Int := [-3,-3,-3,0,0,-1,1,0,-2,1,2,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [2,4,5,6,7,9]; let right : List Nat := [2,4,5,6,7,11]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 12) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (278 : Int) ∧ bh 3 = (455 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 16 ∧ boundary right = 17 ∧ boundary left < boundary right) := by
  decide +kernel
