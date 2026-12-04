import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_17588 :
  let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,10),(0,11),(0,13),(1,2),(1,9),(1,10),(1,12),(1,13),(2,4),(2,5),(2,6),(2,7),(2,8),(2,10),(2,12),(3,4),(3,5),(3,6),(3,7),(3,13),(4,5),(4,6),(4,10),(4,11),(4,12),(4,13),(5,6),(5,10),(5,11),(6,7),(6,9),(6,11),(6,12),(6,13),(7,8),(7,10),(7,12),(7,13),(8,9),(8,10),(8,11),(8,12),(8,13),(9,10),(9,12),(10,11),(10,12),(11,13),(12,13)]; let x : List Int := [0,2,1,-2,-2,3,1,-3,-2,3,1,-3,2,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,3,5,6,10,11,12]; let right : List Nat := [0,2,4,7,9,10,11]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (764 : Int) ∧ bh 4 = (1652 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 30 ∧ boundary right = 31 ∧ boundary left < boundary right := by
  first
  | (decide +kernel; done)
  | (intros; ring; done)
  | (norm_num; done)
  | (simp; done)
  | (intros; omega; done)
  | (rfl; done)
