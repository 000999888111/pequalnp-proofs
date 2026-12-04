import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_16310 :
  let edges : List (Nat × Nat) := [(0,2),(0,3),(0,4),(0,5),(0,7),(0,8),(0,9),(0,11),(0,13),(1,2),(1,3),(1,4),(1,7),(1,8),(1,9),(1,10),(1,11),(1,13),(2,4),(2,6),(2,8),(2,9),(2,10),(2,11),(2,12),(2,13),(3,4),(3,5),(3,6),(3,10),(3,11),(3,12),(4,5),(4,6),(4,9),(4,10),(4,11),(4,13),(5,7),(5,8),(5,11),(5,13),(6,7),(6,9),(6,13),(7,8),(7,9),(7,10),(7,11),(7,13),(8,10),(8,12),(8,13),(9,12),(10,11),(10,12),(10,13),(11,13),(12,13)]; let x : List Int := [-3,0,-3,1,-2,-2,0,1,1,3,-2,-1,2,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [1,6,7,8,10,12,13]; let right : List Nat := [1,2,3,4,5,11,12]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (517 : Int) ∧ bh 4 = (1061 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 28 ∧ boundary right = 31 ∧ boundary left < boundary right := by
  first
  | (decide +kernel; done)
  | (intros; ring; done)
  | (norm_num; done)
  | (simp; done)
  | (intros; omega; done)
  | (rfl; done)
