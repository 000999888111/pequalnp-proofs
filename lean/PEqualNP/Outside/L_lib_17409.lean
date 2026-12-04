import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_17409 : (let edges : List (Nat × Nat) := [(0,2),(0,3),(0,4),(0,6),(1,5),(1,6),(1,8),(2,3),(2,6),(2,8),(2,9),(3,5),(3,6),(3,7),(3,8),(4,5),(4,6),(5,6),(5,7),(5,8),(5,9),(6,7),(6,8),(7,8)]; let x : List Int := [1,2,0,2,0,-1,-2,-1,-2,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-22 : Int) ∧ d - a = (137 : Int) ∧ bh 3 = (365 : Int)) := by
  decide +kernel
