import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_14740 :
  let edges : List (Nat × Nat) := [(0,1),(0,4),(0,5),(0,8),(0,9),(0,11),(0,12),(1,2),(1,3),(1,4),(1,9),(1,10),(1,12),(2,5),(2,6),(2,8),(2,11),(3,4),(3,7),(3,8),(3,10),(3,11),(4,5),(4,7),(4,9),(4,11),(5,6),(5,7),(5,10),(5,12),(6,7),(6,8),(6,9),(6,10),(6,11),(7,9),(7,10),(8,9),(8,10),(8,12),(9,12)]; let x : List Int := [-2,-3,-2,2,2,1,-2,3,-1,2,3,1,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,2,7,9,12]; let right : List Nat := [1,2,4,6,11,12]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (484 : Int) ∧ bh 3 = (743 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 21 ∧ boundary right = 22 ∧ boundary left < boundary right := by
  first
  | (decide +kernel; done)
  | (intros; ring; done)
  | (norm_num; done)
  | (simp; done)
  | (intros; omega; done)
  | (rfl; done)
