import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9374 :
    let edges : List (Nat × Nat) := [(0,6),(0,8),(1,5),(1,7),(2,8),(2,9),(3,5),(3,8),(3,9),(4,8)]; let cert := fun (g m : List (Nat × Nat)) (c : List Nat) (k : Nat) => m.all (fun e => g.contains e) && (m.flatMap (fun e => [e.1,e.2])).eraseDups.length == 2*k && m.length == k && c.eraseDups.length == k && c.length == k && g.all (fun e => c.contains e.1 || c.contains e.2); let cut := edges.filter (fun e => e != (0,6)); cert edges [(0,6),(1,7),(2,9),(3,5),(4,8)] [1,2,3,6,8] 5 = true ∧ cert cut [(1,7),(2,9),(3,5),(4,8)] [1,5,8,9] 4 = true := by
  decide +kernel
