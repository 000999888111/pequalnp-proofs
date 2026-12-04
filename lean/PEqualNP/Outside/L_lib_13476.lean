import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_13476 :
  let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(2,5),(2,7),(3,4),(3,6),(4,5),(5,7)]; let x : List Int := [3,0,2,2,2,1,-2,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (14 : Int) ∧ d - a = (70 : Int) ∧ bh 4 = (553 : Int) := by
  decide +kernel
