import PEqualNP.Defs

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_9234 : let edges : List (Nat × Nat) := [(0,5),(0,6),(1,6),(2,5),(2,6),(2,7),(3,7),(3,9),(4,5),(4,7),(4,8),(4,9)]; let cert := fun (g m : List (Nat × Nat)) (c : List Nat) (k : Nat) => m.all (fun e => g.contains e) && (m.flatMap (fun e => [e.1,e.2])).eraseDups.length == 2*k && m.length == k && c.eraseDups.length == k && c.length == k && g.all (fun e => c.contains e.1 || c.contains e.2); let cut := edges.filter (fun e => e != (3,9)); cert edges [(0,5),(1,6),(2,7),(3,9),(4,8)] [2,3,4,5,6] 5 = true ∧ cert cut [(0,5),(1,6),(3,7),(4,8)] [4,5,6,7] 4 = true := by
  set_option synthInstance.maxSize 16384 in
    decide +kernel
