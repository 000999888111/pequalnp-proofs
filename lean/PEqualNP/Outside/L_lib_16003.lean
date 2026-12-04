import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_16003 :
    let edges : List (Nat × Nat) := [(0,2),(1,2),(1,5),(1,8),(1,9),(2,5),(2,7),(2,10),(3,5),(3,6),(3,8),(4,8),(5,8),(6,9),(7,8)]; let x : List Int := [-1,1,-3,3,3,-3,-2,-2,-1,1,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [2,3,6,9,10]; let right : List Nat := [3,5,7,8,9]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (565 : Int) ∧ bh 4 = (929 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 7 ∧ boundary right = 8 ∧ boundary left < boundary right := by
  decide +kernel
