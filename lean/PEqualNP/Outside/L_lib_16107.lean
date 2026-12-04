import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_16107 : (let edges : List (Nat × Nat) := [(0,2),(0,4),(0,5),(0,7),(0,8),(0,10),(1,2),(1,3),(1,6),(1,8),(1,9),(1,10),(2,4),(2,6),(3,4),(3,5),(3,6),(3,7),(3,8),(3,10),(4,7),(4,8),(4,10),(4,11),(5,6),(5,7),(5,8),(5,10),(6,7),(6,8),(6,9),(7,8),(7,10),(8,9),(8,10),(9,10),(9,11)]; let x : List Int := [-3,-1,3,0,-1,-1,-2,1,2,1,3,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,2,3,7,8,11]; let right : List Nat := [1,2,7,8,10,11]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 12) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (538 : Int) ∧ bh 3 = (821 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 23 ∧ boundary right = 24 ∧ boundary left < boundary right) := by
  decide +kernel
