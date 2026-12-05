import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_22963

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_lib_22963

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_22963 :
  (let edges : List (Nat × Nat) := [(0,2),(0,14),(0,19),(0,20),(1,2),(1,14),(1,15),(1,18),(2,3),(2,7),(2,8),(2,16),(2,17),(3,6),(3,7),(3,9),(4,7),(4,8),(4,16),(4,17),(4,20),(5,11),(5,15),(5,16),(5,18),(5,20),(6,8),(6,15),(7,9),(8,14),(9,16),(9,17),(9,20),(10,13),(10,15),(10,17),(10,20),(11,19),(11,21),(12,13),(12,15),(12,21),(13,15),(14,18),(15,16),(15,19),(16,18),(16,19),(18,19),(19,20)]; let x : List Nat := [2,2,0,1,0,0,0,2,2,0,0,1,0,2,0,1,2,1,1,0,1,2]; let verts := List.range 22; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 2 0 1; let middle := swap x 2 0 first; let prior := reach edges x 2 1 18; let merged := reach edges middle 2 1 18; let post := swap middle 2 1 merged; let eligible := fun (y : List Nat) (v : Nat) => y.getD v 3 == 2 || y.getD v 3 == 1; proper edges x = true ∧ first = [0,1,2,4,5,6,7,8,9,14,16,19] ∧ middle = [0,0,2,1,2,2,2,0,0,2,0,1,0,2,2,1,0,1,1,2,1,2] ∧ proper edges middle = true ∧ eligible x 18 = true ∧ eligible x 20 = true ∧ eligible middle 18 = true ∧ eligible middle 20 = true ∧ prior = [1,13,15,16,18] ∧ prior.contains 20 = false ∧ merged = [2,3,4,5,6,9,11,13,14,15,17,18,19,20,21] ∧ merged.contains 20 = true ∧ post = [0,0,1,2,1,1,1,0,0,1,0,2,0,1,1,2,0,2,2,1,2,1] ∧ proper edges post = true) := by
  decide +kernel
