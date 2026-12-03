import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9223 :
    let edges : List (Nat × Nat) := [(0,5),(0,8),(1,6),(2,5),(2,7),(2,8),(3,6),(3,9),(4,6),(4,8),(4,9)]; let cert := fun (g m : List (Nat × Nat)) (c : List Nat) (k : Nat) => m.all (fun e => g.contains e) && (m.flatMap (fun e => [e.1,e.2])).eraseDups.length == 2*k && m.length == k && c.eraseDups.length == k && c.length == k && g.all (fun e => c.contains e.1 || c.contains e.2); let cut := edges.filter (fun e => e != (4,8)); cert edges [(0,5),(1,6),(2,7),(3,9),(4,8)] [0,2,3,4,6] 5 = true ∧ cert cut [(0,8),(2,5),(3,9),(4,6)] [0,2,6,9] 4 = true := by
  decide +kernel
