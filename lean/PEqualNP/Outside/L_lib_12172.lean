import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_12172 :
  let edges : List (Nat × Nat) := [(0,2),(0,5),(0,6),(0,7),(1,4),(1,5),(1,6),(2,4),(2,6),(2,7),(3,4),(3,6),(3,8),(4,5),(4,7),(6,8)]; let x : List Int := [-2,-3,-3,-2,-1,1,2,-1,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-12 : Int) ∧ d - a = (152 : Int) ∧ bh 2 = (290 : Int) := by
  first
  | (decide +kernel; done)
  | (intros; ring; done)
  | (norm_num; done)
  | (simp; done)
  | (intros; omega; done)
  | (rfl; done)
