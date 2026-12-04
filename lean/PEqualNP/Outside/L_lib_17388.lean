import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_17388 : (let edges : List (Nat × Nat) := [(0,4),(0,7),(1,6),(1,9),(2,3),(2,4),(2,8),(3,6),(4,6),(5,7),(5,8),(6,8),(7,9)]; let x : List Int := [2,3,1,2,-3,-1,2,-1,-3,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-12 : Int) ∧ d - a = (132 : Int) ∧ bh 4 = (858 : Int)) := by
  decide +kernel
