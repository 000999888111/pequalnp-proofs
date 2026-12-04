import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_13751 :
  let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(0,9),(1,5),(1,7),(1,8),(2,4),(2,8),(3,8),(3,9),(4,5),(4,7),(4,8),(5,6),(5,8),(5,9),(6,7),(6,8),(6,9),(7,8),(8,9)]; let x : List Int := [-2,1,-3,-3,3,0,2,-3,0,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-58 : Int) ∧ d - a = (253 : Int) ∧ bh 4 = (1162 : Int) := by
  decide +kernel
