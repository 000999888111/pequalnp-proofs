import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_15960 :
  let edges : List (Nat × Nat) := [(0,1),(0,3),(0,4),(0,5),(0,6),(0,8),(0,10),(0,11),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,10),(1,11),(2,4),(2,5),(2,6),(2,7),(2,9),(2,12),(3,4),(3,5),(3,6),(3,7),(3,8),(3,11),(4,5),(4,10),(5,6),(5,9),(5,10),(6,7),(6,8),(6,10),(6,12),(7,8),(7,9),(7,10),(7,12),(8,9),(8,10),(8,11),(8,12),(9,10),(9,12),(10,12)]; let x : List Int := [0,1,1,-1,2,0,-2,-2,1,1,2,-1,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,4,8,9,10]; let right : List Nat := [3,4,5,6,8,9]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (311 : Int) ∧ bh 4 = (675 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 26 ∧ boundary right = 28 ∧ boundary left < boundary right := by
  first
  | (decide +kernel; done)
  | (intros; ring; done)
  | (norm_num; done)
  | (simp; done)
  | (intros; omega; done)
  | (rfl; done)
