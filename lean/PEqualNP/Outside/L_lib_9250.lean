import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9250 :
    let edges : List (Nat × Nat) := [(0,5),(0,8),(1,6),(1,8),(1,9),(2,6),(2,7),(2,9),(3,6),(3,8),(4,8),(4,9)]; let cert := fun (g m : List (Nat × Nat)) (c : List Nat) (k : Nat) => m.all (fun e => g.contains e) && (m.flatMap (fun e => [e.1,e.2])).eraseDups.length == 2*k && m.length == k && c.eraseDups.length == k && c.length == k && g.all (fun e => c.contains e.1 || c.contains e.2); let cut := edges.filter (fun e => e != (2,7)); cert edges [(0,5),(1,8),(2,7),(3,6),(4,9)] [0,2,6,8,9] 5 = true ∧ cert cut [(0,5),(1,8),(3,6),(4,9)] [0,6,8,9] 4 = true := by
  decide +kernel
