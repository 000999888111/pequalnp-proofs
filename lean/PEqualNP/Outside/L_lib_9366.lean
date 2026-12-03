import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9366 :
    let edges : List (Nat × Nat) := [(0,6),(0,7),(0,8),(0,9),(1,5),(1,8),(2,5),(2,6),(2,8),(2,9),(3,5),(3,7),(4,5),(4,7)]; let cert := fun (g m : List (Nat × Nat)) (c : List Nat) (k : Nat) => m.all (fun e => g.contains e) && (m.flatMap (fun e => [e.1,e.2])).eraseDups.length == 2*k && m.length == k && c.eraseDups.length == k && c.length == k && g.all (fun e => c.contains e.1 || c.contains e.2); let cut := edges.filter (fun e => e != (1,8)); cert edges [(0,9),(1,8),(2,6),(3,5),(4,7)] [0,1,2,5,7] 5 = true ∧ cert cut [(0,8),(1,5),(2,6),(4,7)] [0,2,5,7] 4 = true := by
  decide +kernel
