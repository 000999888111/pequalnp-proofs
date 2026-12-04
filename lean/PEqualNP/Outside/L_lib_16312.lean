import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_16312 : (let edges : List (Nat × Nat) := [(0,2),(0,4),(0,6),(0,10),(0,11),(1,2),(1,3),(1,6),(1,7),(1,11),(2,3),(2,4),(2,5),(2,7),(2,11),(2,12),(3,4),(3,5),(3,6),(3,11),(4,5),(4,6),(4,7),(4,12),(5,6),(5,9),(5,10),(6,8),(7,9),(7,11),(7,12),(9,10),(10,11),(10,12),(11,12)]; let x : List Int := [-2,2,-2,2,1,1,-3,0,-1,-1,1,-3,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [2,3,5,6,8,11]; let right : List Nat := [0,1,3,4,8,12]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (706 : Int) ∧ bh 4 = (1056 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 18 ∧ boundary right = 21 ∧ boundary left < boundary right) := by
  decide +kernel
