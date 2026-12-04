import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_17694 :
  let edges : List (Nat × Nat) := [(0,4),(0,6),(0,10),(0,11),(1,3),(1,4),(1,6),(1,7),(1,8),(2,6),(2,11),(3,5),(3,7),(3,8),(3,9),(4,5),(4,6),(4,7),(4,8),(4,9),(5,7),(5,9),(5,10),(6,7),(6,8),(6,9),(7,8),(7,9),(7,10),(9,10),(10,11)]; let x : List Int := [0,-1,1,-2,-1,0,2,-1,-1,-3,-1,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,3,4,6,8,9]; let right : List Nat := [1,4,5,6,7,11]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 12) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (321 : Int) ∧ bh 4 = (513 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 16 ∧ boundary right = 19 ∧ boundary left < boundary right := by
  first
  | (decide +kernel; done)
  | (intros; ring; done)
  | (norm_num; done)
  | (simp; done)
  | (intros; omega; done)
  | (rfl; done)
