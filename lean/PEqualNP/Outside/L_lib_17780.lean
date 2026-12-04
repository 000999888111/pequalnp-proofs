import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_17780 : (let edges : List (Nat × Nat) := [(0,4),(0,5),(0,9),(0,10),(0,13),(0,15),(1,6),(1,7),(1,8),(1,9),(1,11),(1,16),(2,3),(2,6),(2,7),(2,8),(2,9),(2,16),(3,4),(3,10),(3,12),(3,13),(3,15),(4,5),(4,6),(4,7),(4,9),(4,14),(4,16),(5,10),(5,12),(5,13),(5,15),(6,10),(6,12),(6,13),(6,14),(7,8),(7,10),(7,12),(7,13),(7,14),(7,15),(9,10),(9,13),(9,14),(9,15),(10,11),(10,16),(11,12),(11,15),(12,16),(13,14),(13,16),(14,16)]; let x : List Int := [0,-1,-1,1,-1,1,1,1,0,1,-1,1,-1,-1,0,-1,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let parts : List Nat := [2,1,1,0,1,0,0,0,2,0,1,0,1,1,2,1,0]; let vertices := List.range 17; let side := fun (i : Nat) => parts.getD i 3; let sizes := (List.range 3).map (fun c => (vertices.filter (fun v => side v == c)).length); let witness := vertices.map (fun v => if side v == 0 then (1 : Int) else if side v == 1 then -1 else 0); let imbalance := fun (mask : Nat) => let k := (vertices.filter (fun v => mask.testBit (side v))).length; if 2 * k ≤ 17 then 17 - 2 * k else 2 * k - 17; parts.length = 17 ∧ parts.all (fun c => c < 3) = true ∧ sizes = [7,7,3] ∧ sizes.all (fun m => 0 < m) = true ∧ edges.all (fun e => side e.1 != side e.2) = true ∧ x = witness ∧ bh (-2) = (-23 : Int) ∧ bh (-2) < 0 ∧ ((List.range 8).map imbalance).foldl min 17 = 3) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
