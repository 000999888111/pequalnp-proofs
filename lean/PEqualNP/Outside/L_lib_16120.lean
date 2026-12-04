import Mathlib
import PEqualNP.Defs

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_16120 : (let edges : List (Nat × Nat) := [(0,3),(0,4),(0,5),(0,9),(1,3),(1,5),(1,7),(1,8),(2,8),(2,10),(3,9),(4,5),(4,6),(4,7),(4,9),(5,10),(9,10)]; let x : List Int := [3,-2,2,-1,-2,-2,-3,1,3,-3,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [2,4,7,8,10]; let right : List Nat := [1,2,3,4,6]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (338 : Int) ∧ bh 3 = (614 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 8 ∧ boundary right = 11 ∧ boundary left < boundary right) := by
  decide +kernel
