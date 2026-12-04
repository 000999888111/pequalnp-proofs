import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_16165 :
  let edges : List (Nat × Nat) := [(0,2),(0,3),(0,6),(0,7),(0,8),(0,10),(0,11),(0,12),(1,6),(1,8),(1,10),(1,11),(1,12),(2,4),(2,5),(2,6),(2,7),(2,8),(2,10),(2,11),(2,12),(3,4),(3,5),(3,6),(3,8),(3,9),(3,10),(3,11),(3,12),(4,5),(4,6),(4,8),(4,10),(4,11),(4,12),(5,6),(5,7),(5,9),(5,11),(6,7),(6,8),(6,9),(6,11),(6,12),(7,8),(7,9),(7,11),(7,12),(9,10),(9,11),(9,12),(10,11),(10,12),(11,12)]; let x : List Int := [-3,3,1,1,0,-2,-3,3,-3,2,-3,-1,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,3,6,7,8,9]; let right : List Nat := [0,2,6,7,10,11]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (1020 : Int) ∧ bh 4 = (2108 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 26 ∧ boundary right = 29 ∧ boundary left < boundary right := by
  first
  | (decide +kernel; done)
  | (intros; ring; done)
  | (norm_num; done)
  | (simp; done)
  | (intros; omega; done)
  | (rfl; done)
