import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_17351 : (let edges : List (Nat × Nat) := [(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,5),(1,6),(1,7),(2,4),(2,7),(3,6),(3,7),(4,6),(5,6),(5,7)]; let x : List Int := [1,-3,1,3,-2,3,-2,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-18 : Int) ∧ d - a = (162 : Int) ∧ bh 2 = (294 : Int)) := by
  decide +kernel
