import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_17695 :
  let edges : List (Nat × Nat) := [(0,1),(0,4),(0,7),(0,10),(0,12),(1,3),(1,4),(1,8),(1,11),(2,3),(2,5),(2,9),(2,11),(2,12),(3,6),(3,7),(3,9),(4,6),(4,7),(4,11),(4,12),(5,6),(5,10),(6,7),(6,8),(6,11),(6,12),(7,10),(8,10),(9,11)]; let x : List Int := [2,1,1,-1,-1,-2,3,1,-3,-3,1,2,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,8,10,11,12]; let right : List Nat := [1,3,7,8,10,11]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (697 : Int) ∧ bh 4 = (1061 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 14 ∧ boundary right = 15 ∧ boundary left < boundary right := by
  decide +kernel
