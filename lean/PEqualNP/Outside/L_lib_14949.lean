import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_14949 :
  let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,5),(0,7),(0,8),(0,9),(0,11),(0,12),(1,2),(1,4),(1,6),(1,7),(1,8),(1,9),(1,11),(1,12),(2,3),(2,4),(2,6),(2,7),(2,9),(2,10),(3,4),(3,5),(3,6),(3,8),(3,9),(3,10),(3,11),(3,12),(4,6),(4,7),(4,8),(4,9),(4,10),(4,12),(5,6),(5,8),(5,9),(5,10),(5,12),(6,7),(6,8),(6,9),(6,10),(6,11),(6,12),(7,8),(7,9),(7,10),(8,11),(9,11),(10,11),(11,12)]; let x : List Int := [3,-1,1,-3,-3,1,-3,2,-3,1,-1,2,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [1,2,3,4,9,12]; let right : List Nat := [2,3,5,8,10,12]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (681 : Int) ∧ bh 4 = (1357 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 28 ∧ boundary right = 29 ∧ boundary left < boundary right := by
  first
  | (decide +kernel; done)
  | (intros; ring; done)
  | (norm_num; done)
  | (simp; done)
  | (intros; omega; done)
  | (rfl; done)
