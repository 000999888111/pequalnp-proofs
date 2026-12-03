import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9238 :
    let edges : List (Nat × Nat) := [(0,5),(1,6),(1,8),(2,6),(2,7),(2,8),(3,7),(4,5),(4,7),(4,9)]; let cert := fun (g m : List (Nat × Nat)) (c : List Nat) (k : Nat) => m.all (fun e => g.contains e) && (m.flatMap (fun e => [e.1,e.2])).eraseDups.length == 2*k && m.length == k && c.eraseDups.length == k && c.length == k && g.all (fun e => c.contains e.1 || c.contains e.2); let cut := edges.filter (fun e => e != (4,9)); cert edges [(0,5),(1,8),(2,6),(3,7),(4,9)] [0,4,6,7,8] 5 = true ∧ cert cut [(0,5),(1,8),(2,6),(3,7)] [1,2,5,7] 4 = true := by
  decide +kernel
