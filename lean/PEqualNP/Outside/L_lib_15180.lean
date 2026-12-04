import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_15180 :
  let edges : List (Nat × Nat) := [(0,4),(0,5),(0,6),(0,8),(0,10),(0,11),(0,13),(1,2),(1,4),(1,6),(1,8),(1,9),(1,10),(1,11),(1,14),(2,3),(2,5),(2,7),(2,12),(2,13),(2,15),(2,16),(3,4),(3,8),(3,10),(3,14),(4,7),(4,12),(4,15),(4,16),(5,9),(5,15),(6,7),(6,13),(6,15),(6,16),(7,8),(7,9),(7,10),(7,11),(7,14),(8,12),(8,16),(9,13),(9,16),(10,12),(10,13),(10,15),(10,16),(11,12),(11,16),(12,13),(12,14),(13,14),(13,15),(14,15),(14,16)]; let x : List Int := [1,1,-1,1,-1,0,-1,1,-1,-1,-1,-1,1,0,-1,1,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let parts : List Nat := [0,0,1,0,1,2,1,0,1,1,1,1,0,2,1,0,0]; let vertices := List.range 17; let side := fun (i : Nat) => parts.getD i 3; let sizes := (List.range 3).map (fun c => (vertices.filter (fun v => side v == c)).length); let witness := vertices.map (fun v => if side v == 0 then (1 : Int) else if side v == 1 then -1 else 0); let imbalance := fun (mask : Nat) => let k := (vertices.filter (fun v => mask.testBit (side v))).length; if 2 * k ≤ 17 then 17 - 2 * k else 2 * k - 17; parts.length = 17 ∧ parts.all (fun c => c < 3) = true ∧ sizes = [7,8,2] ∧ sizes.all (fun m => 0 < m) = true ∧ edges.all (fun e => side e.1 != side e.2) = true ∧ x = witness ∧ bh (-2) = (-33 : Int) ∧ bh (-2) < 0 ∧ ((List.range 8).map imbalance).foldl min 17 = 1 := by
  first
  | (decide +kernel; done)
  | (intros; norm_num; done)
  | (simp; done)
