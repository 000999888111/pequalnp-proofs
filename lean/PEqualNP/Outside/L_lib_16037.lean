import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_16037 :
  let edges : List (Nat × Nat) := [(0,1),(0,3),(0,9),(0,11),(0,12),(1,4),(2,4),(2,8),(2,9),(2,10),(3,6),(3,11),(3,12),(4,5),(4,7),(5,11),(6,7),(8,9),(8,10)]; let x : List Int := [2,1,1,-1,3,-3,-1,1,-3,-1,-2,-3,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [3,4,5,6,7,10]; let right : List Nat := [0,1,4,5,8,12]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (275 : Int) ∧ bh 3 = (511 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 8 ∧ boundary right = 10 ∧ boundary left < boundary right := by
  first
  | (decide +kernel; done)
  | (intros; ring; done)
  | (norm_num; done)
  | (simp; done)
  | (intros; omega; done)
  | (rfl; done)
