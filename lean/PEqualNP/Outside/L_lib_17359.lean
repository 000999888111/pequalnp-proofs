import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_17359 :
  let edges : List (Nat × Nat) := [(0,1),(0,3),(0,6),(0,8),(1,2),(1,3),(1,6),(1,7),(1,8),(2,4),(2,7),(2,8),(4,5),(4,6),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(6,9),(8,9)]; let x : List Int := [2,-1,3,0,2,-3,-3,-3,-1,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-20 : Int) ∧ d - a = (242 : Int) ∧ bh 3 = (682 : Int) := by
  first
  | (decide +kernel; done)
  | (intros; ring; done)
  | (norm_num; done)
  | (simp; done)
  | (intros; omega; done)
  | (rfl; done)
