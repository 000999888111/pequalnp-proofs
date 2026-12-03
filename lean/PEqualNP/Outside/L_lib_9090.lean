import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9090 :
    let edges : List (Nat × Nat) := [(0,7),(1,4),(1,5),(1,6),(1,7),(1,8),(2,4),(2,6),(3,5)]; let cert := fun (g m : List (Nat × Nat)) (c : List Nat) (k : Nat) => m.all (fun e => g.contains e) && (m.flatMap (fun e => [e.1,e.2])).eraseDups.length == 2*k && m.length == k && c.eraseDups.length == k && c.length == k && g.all (fun e => c.contains e.1 || c.contains e.2); cert edges [(0,7),(1,8),(2,4),(3,5)] [1,2,3,7] 4 = true := by
  decide +kernel
