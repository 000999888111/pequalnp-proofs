import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_12308 :
  let edges : List (Nat × Nat) := [(0,1),(0,4),(0,5),(0,6),(0,7),(1,2),(1,4),(1,5),(1,6),(1,8),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,6),(3,8),(4,5),(4,6),(4,8),(5,6),(5,7),(6,8)]; let x : List Int := [-3,-1,-3,2,-2,-3,1,1,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (36 : Int) ∧ d - a = (219 : Int) ∧ bh 3 = (483 : Int) := by
  decide +kernel
