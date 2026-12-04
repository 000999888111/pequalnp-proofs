import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_15308 :
    let edges : List (Nat × Nat) := [(0,1),(0,6),(0,8),(0,10),(0,12),(0,14),(1,7),(1,8),(1,13),(2,6),(2,8),(2,9),(2,10),(2,12),(2,14),(3,9),(4,6),(4,8),(4,9),(4,10),(4,11),(4,12),(5,10),(6,7),(6,13),(7,8),(7,9),(7,10),(7,12),(8,11),(8,13),(9,13),(9,14),(10,13),(11,13),(12,13),(13,14)]; let x : List Int := [1,0,1,0,1,0,-1,1,-1,-1,-1,0,-1,1,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let parts : List Nat := [0,2,0,2,0,2,1,0,1,1,1,2,1,0,2]; let vertices := List.range 15; let side := fun (i : Nat) => parts.getD i 3; let sizes := (List.range 3).map (fun c => (vertices.filter (fun v => side v == c)).length); let witness := vertices.map (fun v => if side v == 0 then (1 : Int) else if side v == 1 then -1 else 0); let imbalance := fun (mask : Nat) => let k := (vertices.filter (fun v => mask.testBit (side v))).length; if 2 * k ≤ 15 then 15 - 2 * k else 2 * k - 15; parts.length = 15 ∧ parts.all (fun c => c < 3) = true ∧ sizes = [5,5,5] ∧ sizes.all (fun m => 0 < m) = true ∧ edges.all (fun e => side e.1 != side e.2) = true ∧ x = witness ∧ bh (-2) = (-5 : Int) ∧ bh (-2) < 0 ∧ ((List.range 8).map imbalance).foldl min 15 = 5 := by
  decide +kernel
