import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_12186 :
  let edges : List (Nat × Nat) := [(0,1),(0,2),(0,6),(0,7),(0,9),(1,4),(1,6),(1,7),(1,8),(2,3),(2,4),(2,5),(2,6),(2,8),(2,9),(3,4),(3,6),(3,8),(3,9),(4,6),(4,8),(5,6),(5,7),(5,8),(6,8),(6,9),(7,9)]; let x : List Int := [1,0,1,3,-3,2,1,-2,2,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-16 : Int) ∧ d - a = (202 : Int) ∧ bh 3 = (530 : Int) := by
  first
  | (decide +kernel; done)
  | (intros; ring; done)
  | (norm_num; done)
  | (simp; done)
  | (intros; omega; done)
  | (rfl; done)
