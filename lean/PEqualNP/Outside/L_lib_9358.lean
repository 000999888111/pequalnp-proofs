import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9358 :
    let edges : List (Nat × Nat) := [(0,7),(0,8),(1,6),(1,8),(2,9),(3,8),(3,9),(4,5),(4,6),(4,7),(4,8)]; let cert := fun (g m : List (Nat × Nat)) (c : List Nat) (k : Nat) => m.all (fun e => g.contains e) && (m.flatMap (fun e => [e.1,e.2])).eraseDups.length == 2*k && m.length == k && c.eraseDups.length == k && c.length == k && g.all (fun e => c.contains e.1 || c.contains e.2); let cut := edges.filter (fun e => e != (3,8)); cert edges [(0,7),(1,6),(2,9),(3,8),(4,5)] [0,1,4,8,9] 5 = true ∧ cert cut [(0,8),(1,6),(2,9),(4,5)] [0,1,4,9] 4 = true := by
  decide +kernel
