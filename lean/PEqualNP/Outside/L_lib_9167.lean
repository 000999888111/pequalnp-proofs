import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9167 :
    let edges : List (Nat × Nat) := [(0,6),(0,8),(0,9),(1,7),(2,5),(2,7),(3,6),(4,5),(4,6),(4,7),(4,9)]; let cert := fun (g m : List (Nat × Nat)) (c : List Nat) (k : Nat) => m.all (fun e => g.contains e) && (m.flatMap (fun e => [e.1,e.2])).eraseDups.length == 2*k && m.length == k && c.eraseDups.length == k && c.length == k && g.all (fun e => c.contains e.1 || c.contains e.2); cert edges [(0,8),(1,7),(2,5),(3,6),(4,9)] [0,2,4,6,7] 5 = true := by
  decide +kernel
