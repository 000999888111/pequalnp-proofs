import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_16208 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,4),(0,6),(0,7),(0,8),(0,9),(0,10),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(2,3),(2,4),(2,5),(2,6),(2,10),(3,5),(3,6),(3,10),(4,8),(4,9),(4,10),(5,6),(5,7),(5,8),(5,9),(6,7),(6,9),(7,9),(8,9),(9,10)]; let x : List Int := [-2,-1,0,-3,3,-1,-3,-3,2,3,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [1,5,6,8,9]; let right : List Nat := [2,4,5,9,10]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (443 : Int) ∧ bh 3 = (684 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 16 ∧ boundary right = 18 ∧ boundary left < boundary right := by
  decide +kernel
