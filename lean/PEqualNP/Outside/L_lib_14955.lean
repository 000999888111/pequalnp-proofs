import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_14955 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,5),(0,6),(0,9),(0,10),(1,2),(1,3),(1,4),(1,5),(1,7),(1,8),(1,9),(1,10),(2,3),(2,4),(2,8),(2,10),(2,11),(3,4),(3,5),(3,6),(3,10),(4,5),(4,6),(4,7),(4,8),(4,9),(4,11),(5,6),(5,7),(5,8),(5,9),(5,10),(6,8),(6,10),(7,8),(7,9),(7,10),(7,11),(8,9),(8,11)]; let x : List Int := [3,-2,2,-3,1,-3,2,-3,3,-2,-1,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,2,5,6,9,10]; let right : List Nat := [0,3,4,7,9,10]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 12) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (721 : Int) ∧ bh 3 = (1075 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 22 ∧ boundary right = 24 ∧ boundary left < boundary right := by
  decide +kernel
