import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_17356 : (let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(2,5),(2,8),(3,4),(3,6),(4,6),(4,8),(5,7),(6,8),(7,8)]; let x : List Int := [3,0,0,0,0,-2,3,0,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (0 : Int) ∧ d - a = (66 : Int) ∧ bh 4 = (396 : Int)) := by
  decide +kernel
