import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_14793 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,10),(0,11),(1,2),(1,3),(1,5),(1,6),(1,7),(1,8),(1,10),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,10),(3,4),(3,5),(3,7),(3,8),(3,9),(3,10),(4,6),(4,7),(4,9),(5,6),(5,8),(5,9),(5,10),(5,11),(6,7),(6,9),(6,11),(7,8),(7,9),(7,11),(8,11)]; let x : List Int := [1,1,-2,3,3,1,0,-2,0,-3,1,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [2,5,6,9,10,11]; let right : List Nat := [0,1,6,9,10,11]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 12) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (541 : Int) ∧ bh 4 = (1185 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 23 ∧ boundary right = 25 ∧ boundary left < boundary right := by
  decide +kernel
