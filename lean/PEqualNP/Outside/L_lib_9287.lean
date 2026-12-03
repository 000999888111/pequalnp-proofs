import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_9287 :
    let edges : List (Nat × Nat) := [(0,5),(0,8),(1,4),(1,5),(1,6),(1,7),(2,8),(3,4),(3,5),(3,7),(3,8)]; let cert := fun (g m : List (Nat × Nat)) (c : List Nat) (k : Nat) => m.all (fun e => g.contains e) && (m.flatMap (fun e => [e.1,e.2])).eraseDups.length == 2*k && m.length == k && c.eraseDups.length == k && c.length == k && g.all (fun e => c.contains e.1 || c.contains e.2); let cut := edges.filter (fun e => e != (0,5)); cert edges [(0,5),(1,7),(2,8),(3,4)] [0,1,3,8] 4 = true ∧ cert cut [(0,8),(1,6),(3,5)] [1,3,8] 3 = true := by
  decide +kernel
