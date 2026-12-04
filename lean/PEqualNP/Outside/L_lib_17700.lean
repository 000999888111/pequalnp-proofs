import PEqualNP.Defs

set_option synthInstance.maxSize 200000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_17700 :
  let edges : List (Nat × Nat) := [(0,1),(0,3),(0,4),(0,5),(0,6),(0,8),(0,9),(0,10),(1,2),(1,4),(1,7),(1,8),(1,10),(1,12),(2,4),(2,6),(2,7),(2,8),(2,10),(2,12),(3,6),(3,7),(3,8),(3,9),(3,12),(4,5),(4,6),(4,10),(4,11),(4,12),(5,6),(5,7),(5,8),(5,10),(6,7),(6,10),(6,11),(7,8),(7,10),(7,11),(7,12),(8,10),(8,11),(8,12),(9,10),(9,11),(11,12)]; let x : List Int := [-1,-2,3,-1,3,3,3,3,2,2,2,0,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,3,4,5,9]; let right : List Nat := [0,3,5,7,10,12]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (775 : Int) ∧ bh 4 = (1167 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 23 ∧ boundary right = 27 ∧ boundary left < boundary right := by
  decide +kernel
