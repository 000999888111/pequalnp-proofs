import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_12211 :
  let edges : List (Nat × Nat) := [(0,3),(0,6),(0,8),(1,2),(1,5),(1,6),(2,7),(2,8),(3,6),(4,5),(4,6),(7,8)]; let x : List Int := [1,3,-1,-1,3,-3,1,-1,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-24 : Int) ∧ d - a = (128 : Int) ∧ bh 2 = (275 : Int) := by
  decide +kernel
