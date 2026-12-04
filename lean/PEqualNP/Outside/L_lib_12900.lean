import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_12900 :
    let edges : List (Nat × Nat) := [(0,1),(0,4),(0,5),(0,7),(1,2),(1,7),(1,8),(1,9),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(3,5),(3,8),(4,6),(4,9),(5,6),(5,7),(5,9),(6,7),(6,8),(8,9)]; let x : List Int := [-3,-3,-2,-3,0,1,3,0,1,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-2 : Int) ∧ d - a = (185 : Int) ∧ bh 3 = (525 : Int) := by
  decide +kernel
