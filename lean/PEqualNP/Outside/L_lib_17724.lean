import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17724 : (let edges : List (Nat × Nat) := [(0,3),(0,4),(0,5),(1,2),(1,6),(1,7),(1,10),(2,6),(2,8),(2,9),(3,4),(3,9),(4,7),(5,9),(7,9)]; let x : List Int := [-2,1,1,1,-2,3,0,1,0,1,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [1,3,4,7,10]; let right : List Nat := [1,3,4,6,8]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (260 : Int) ∧ bh 4 = (438 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 6 ∧ boundary right = 9 ∧ boundary left < boundary right) := by
  decide +kernel
