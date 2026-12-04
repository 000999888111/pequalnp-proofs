import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_13787 :
  let edges : List (Nat × Nat) := [(0,5),(1,2),(2,7),(3,6),(3,7),(4,5),(4,8),(5,6),(5,8),(6,7),(7,8)]; let x : List Int := [0,-3,3,-3,-1,0,0,1,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-18 : Int) ∧ d - a = (96 : Int) ∧ bh 4 = (720 : Int) := by
  decide +kernel
