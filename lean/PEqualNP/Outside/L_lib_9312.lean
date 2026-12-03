import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9312 :
    let edges : List (Nat × Nat) := [(0,4),(0,5),(0,7),(1,8),(2,7),(3,4),(3,5),(3,6),(3,7),(3,8)]; let cert := fun (g m : List (Nat × Nat)) (c : List Nat) (k : Nat) => m.all (fun e => g.contains e) && (m.flatMap (fun e => [e.1,e.2])).eraseDups.length == 2*k && m.length == k && c.eraseDups.length == k && c.length == k && g.all (fun e => c.contains e.1 || c.contains e.2); let cut := edges.filter (fun e => e != (2,7)); cert edges [(0,5),(1,8),(2,7),(3,6)] [0,2,3,8] 4 = true ∧ cert cut [(0,4),(1,8),(3,7)] [0,3,8] 3 = true := by
  decide +kernel
