import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_11328 :
    let edges : List (Nat × Nat × Nat) := [(0,1,3),(0,3,1),(0,5,3),(1,3,3),(1,8,3),(2,3,2),(2,7,3),(2,8,3),(4,6,3),(4,8,3),(5,6,3),(5,7,3),(5,8,3)]; let delta := fun (c : Nat → Nat) (a b : Nat) => (c b + 3 - c a) % 3; let valid := fun (c : Nat → Nat) => edges.all (fun e => let d := delta c e.1 e.2.1; d != 0 && (e.2.2 == 3 || e.2.2 == d)); let cs := List.range 3; let col := fun (k a b c j : Nat) => if j == 0 then 0 else if j == 6 then a else if j == 7 then b else if j == 8 then c else k / 3 ^ (j-1) % 3; let views := (List.range 243).map (fun k => let counts := cs.map (fun a => cs.map (fun b => (cs.filter (fun c => valid (col k a b c))).length)); let pairs := counts.map (fun row => (row.filter (fun s => s != 0)).length); ((counts.map (fun row => row.sum)).sum,pairs.sum,(pairs.filter (fun s => s != 0)).length)); (List.range 28).map (fun s => (views.filter (fun w => w.1 == s)).length) = [238,1,3,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] ∧ (List.range 10).map (fun s => (views.filter (fun w => w.2.1 == s)).length) = [238,1,3,0,1,0,0,0,0,0] ∧ (List.range 4).map (fun s => (views.filter (fun w => w.2.2 == s)).length) = [238,3,2,0] ∧ views.getD 233 (0,0,0) = (8,4,2) := by
  decide +kernel
