import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_14778 :
  let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,5),(0,7),(0,9),(1,3),(1,5),(1,6),(1,8),(1,9),(2,3),(2,4),(2,5),(2,6),(2,8),(2,10),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(4,7),(4,8),(5,6),(5,7),(5,8),(5,10),(6,11),(7,9),(7,10),(7,11),(8,10),(8,11),(9,10)]; let x : List Int := [-2,2,-1,-1,3,-3,-3,3,3,3,1,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,4,5,7,8,10]; let right : List Nat := [1,2,3,6,10,11]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 12) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (886 : Int) ∧ bh 4 = (1334 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 20 ∧ boundary right = 21 ∧ boundary left < boundary right := by
  first
  | (decide +kernel; done)
  | (intros; ring; done)
  | (norm_num; done)
  | (simp; done)
  | (intros; omega; done)
  | (rfl; done)
