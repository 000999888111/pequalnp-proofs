set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_12904 :
  (let edges : List (Nat × Nat) := [(0,2),(0,8),(0,9),(1,2),(1,4),(1,5),(1,6),(2,7),(2,9),(3,4),(4,5),(4,8),(5,9),(7,8),(7,9)]; let x : List Int := [-1,0,0,-1,-1,3,1,0,-2,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (8 : Int) ∧ d - a = (44 : Int) ∧ bh 3 = (172 : Int)) := by
  decide +kernel
