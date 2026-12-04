import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_15985 :
  let edges : List (Nat × Nat) := [(0,1),(0,2),(0,5),(0,6),(0,8),(0,12),(1,4),(1,5),(1,6),(1,7),(1,8),(1,11),(1,12),(2,6),(2,8),(2,10),(2,11),(2,12),(3,5),(3,7),(3,12),(4,5),(4,8),(4,12),(5,10),(6,8),(6,9),(6,11),(7,8),(7,11),(9,10),(9,12)]; let x : List Int := [-3,2,-2,1,0,3,1,2,2,-2,0,-3,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [2,6,7,8,9,10]; let right : List Nat := [0,7,8,10,11,12]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (730 : Int) ∧ bh 4 = (1104 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 14 ∧ boundary right = 21 ∧ boundary left < boundary right := by
  first
  | (decide +kernel; done)
  | (intros; ring; done)
  | (norm_num; done)
  | (simp; done)
  | (intros; omega; done)
  | (rfl; done)
