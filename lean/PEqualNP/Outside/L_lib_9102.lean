import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9102 :
    let edges : List (Nat × Nat) := [(0,7),(0,8),(1,5),(1,7),(2,9),(3,5),(3,6),(3,8),(3,9),(4,5),(4,7),(4,8),(4,9)]; let cert := fun (g m : List (Nat × Nat)) (c : List Nat) (k : Nat) => m.all (fun e => g.contains e) && (m.flatMap (fun e => [e.1,e.2])).eraseDups.length == 2*k && m.length == k && c.eraseDups.length == k && c.length == k && g.all (fun e => c.contains e.1 || c.contains e.2); cert edges [(0,7),(1,5),(2,9),(3,6),(4,8)] [0,1,3,4,9] 5 = true := by
  decide +kernel
