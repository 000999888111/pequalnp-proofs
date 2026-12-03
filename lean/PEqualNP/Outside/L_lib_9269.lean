import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9269 :
    let edges : List (Nat × Nat) := [(0,6),(0,8),(0,9),(1,5),(1,8),(2,7),(3,5),(3,6),(3,8),(4,7),(4,8)]; let cert := fun (g m : List (Nat × Nat)) (c : List Nat) (k : Nat) => m.all (fun e => g.contains e) && (m.flatMap (fun e => [e.1,e.2])).eraseDups.length == 2*k && m.length == k && c.eraseDups.length == k && c.length == k && g.all (fun e => c.contains e.1 || c.contains e.2); let cut := edges.filter (fun e => e != (1,5)); cert edges [(0,9),(1,5),(2,7),(3,6),(4,8)] [0,1,3,4,7] 5 = true ∧ cert cut [(0,9),(2,7),(3,6),(4,8)] [0,3,7,8] 4 = true := by
  decide +kernel
