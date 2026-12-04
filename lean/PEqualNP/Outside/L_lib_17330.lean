import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_17330 :
  let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,6),(0,8),(1,3),(1,4),(1,7),(1,8),(1,9),(2,3),(2,4),(2,6),(2,7),(2,9),(3,7),(3,8),(4,5),(4,6),(5,8),(6,8),(7,8)]; let x : List Int := [2,-3,2,2,3,1,0,-3,-3,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (6 : Int) ∧ d - a = (258 : Int) ∧ bh 4 = (1110 : Int) := by
  first
  | (decide +kernel; done)
  | (intros; ring; done)
  | (norm_num; done)
  | (simp; done)
  | (intros; omega; done)
  | (rfl; done)
