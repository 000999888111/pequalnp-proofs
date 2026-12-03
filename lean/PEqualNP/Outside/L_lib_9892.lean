import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_9892 : (let edges : List (Nat × Nat × Nat) := [(0,1,2),(0,2,1),(0,4,3),(1,2,2),(1,3,3),(2,7,3),(3,5,2),(4,7,3),(5,6,3),(6,7,2)]; let delta := fun (c : Nat → Nat) (a b : Nat) => (c b + 3 - c a) % 3; let valid := fun (c : Nat → Nat) => edges.all (fun e => let d := delta c e.1 e.2.1; d != 0 && (e.2.2 == 3 || e.2.2 == d)); let cs := List.range 3; let col := fun (k a b j : Nat) => if j == 0 then 0 else if j == 6 then a else if j == 7 then b else k / 3 ^ (j-1) % 3; let views := (List.range 243).map (fun k => let sizes := cs.map (fun a => (cs.filter (fun b => valid (col k a b))).length); (sizes.sum,(sizes.filter (fun s => s != 0)).length)); (List.range 10).map (fun s => (views.filter (fun w => w.1 == s)).length) = [239,3,1,0,0,0,0,0,0,0] ∧ (List.range 4).map (fun s => (views.filter (fun w => w.2 == s)).length) = [239,3,1,0]) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
