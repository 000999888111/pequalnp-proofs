import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_15924 :
  let edges : List (Nat × Nat) := [(0,1),(0,2),(0,4),(0,5),(0,6),(0,8),(0,10),(1,2),(1,4),(1,5),(1,9),(2,3),(2,4),(2,7),(2,8),(2,10),(3,4),(3,5),(3,8),(3,9),(4,8),(5,6),(5,7),(5,8),(6,8),(6,9),(6,10),(7,9),(7,10),(8,9),(9,10)]; let x : List Int := [-1,2,-3,0,1,0,-1,-1,1,2,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [3,5,6,8,9]; let right : List Nat := [0,2,3,4,10]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (285 : Int) ∧ bh 4 = (649 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 13 ∧ boundary right = 15 ∧ boundary left < boundary right := by
  first
  | (decide +kernel; done)
  | (intros; ring; done)
  | (norm_num; done)
  | (simp; done)
  | (intros; omega; done)
  | (rfl; done)
