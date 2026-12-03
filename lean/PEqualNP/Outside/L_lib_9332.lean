import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9332 :
    let edges : List (Nat × Nat) := [(0,4),(0,5),(0,6),(0,7),(1,6),(2,4),(2,6),(3,6)]; let cert := fun (g m : List (Nat × Nat)) (c : List Nat) (k : Nat) => m.all (fun e => g.contains e) && (m.flatMap (fun e => [e.1,e.2])).eraseDups.length == 2*k && m.length == k && c.eraseDups.length == k && c.length == k && g.all (fun e => c.contains e.1 || c.contains e.2); let cut := edges.filter (fun e => e != (2,4)); cert edges [(0,5),(1,6),(2,4)] [0,4,6] 3 = true ∧ cert cut [(0,7),(1,6)] [0,6] 2 = true := by
  decide +kernel
