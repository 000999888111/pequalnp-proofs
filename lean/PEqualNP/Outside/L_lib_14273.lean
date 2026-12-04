import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_14273 :
  let edges : List (Nat × Nat) := [(0,2),(0,7),(1,2),(1,4),(1,5),(1,6),(2,3),(2,5),(2,8),(2,9),(3,5),(3,7),(3,8),(4,5),(5,8),(6,7),(7,8),(7,9),(8,9)]; let x : List Int := [3,-1,0,-2,2,-1,0,0,1,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-4 : Int) ∧ d - a = (72 : Int) ∧ bh 4 = (444 : Int) := by
  first
  | (decide +kernel; done)
  | (intros; ring; done)
  | (norm_num; done)
  | (simp; done)
  | (intros; omega; done)
  | (rfl; done)
