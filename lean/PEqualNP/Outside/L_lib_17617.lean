import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_17617 :
  let edges : List (Nat × Nat) := [(0,1),(0,6),(0,8),(1,2),(1,4),(1,5),(1,6),(1,8),(1,9),(1,10),(2,3),(2,5),(2,8),(2,9),(3,4),(3,10),(4,6),(4,7),(4,9),(4,10),(6,7),(6,9),(7,10),(8,10),(9,10)]; let x : List Int := [-1,1,-1,-3,-1,2,2,0,3,-1,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [3,4,5,9,10]; let right : List Nat := [1,2,4,5,10]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (251 : Int) ∧ bh 3 = (428 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 12 ∧ boundary right = 15 ∧ boundary left < boundary right := by
  first
  | (decide +kernel; done)
  | (intros; ring; done)
  | (norm_num; done)
  | (simp; done)
  | (intros; omega; done)
  | (rfl; done)
