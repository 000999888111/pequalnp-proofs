import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_15292 :
    let edges : List (Nat × Nat) := [(0,4),(0,10),(0,14),(1,4),(1,8),(1,9),(1,10),(1,14),(2,5),(2,8),(2,10),(3,4),(3,8),(3,9),(3,10),(3,14),(4,7),(4,11),(4,12),(5,6),(5,12),(5,13),(6,8),(6,9),(6,10),(6,14),(7,10),(7,12),(7,14),(8,11),(8,12),(8,13),(9,12),(9,13),(10,12),(11,14),(13,14)]; let x : List Int := [-1,-1,-1,-1,1,1,-1,0,1,1,1,0,-1,-1,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let parts : List Nat := [1,1,1,1,0,0,1,2,0,0,0,2,1,1,0]; let vertices := List.range 15; let side := fun (i : Nat) => parts.getD i 3; let sizes := (List.range 3).map (fun c => (vertices.filter (fun v => side v == c)).length); let witness := vertices.map (fun v => if side v == 0 then (1 : Int) else if side v == 1 then -1 else 0); let imbalance := fun (mask : Nat) => let k := (vertices.filter (fun v => mask.testBit (side v))).length; if 2 * k ≤ 15 then 15 - 2 * k else 2 * k - 15; parts.length = 15 ∧ parts.all (fun c => c < 3) = true ∧ sizes = [6,7,2] ∧ sizes.all (fun m => 0 < m) = true ∧ edges.all (fun e => side e.1 != side e.2) = true ∧ x = witness ∧ bh (-2) = (-14 : Int) ∧ bh (-2) < 0 ∧ ((List.range 8).map imbalance).foldl min 15 = 1 := by
  decide +kernel
