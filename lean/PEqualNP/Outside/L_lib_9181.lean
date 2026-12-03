import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9181 :
    let edges : List (Nat × Nat) := [(0,6),(0,9),(1,5),(1,6),(1,8),(1,9),(2,6),(2,8),(3,5),(3,8),(4,6),(4,7)]; let cert := fun (g m : List (Nat × Nat)) (c : List Nat) (k : Nat) => m.all (fun e => g.contains e) && (m.flatMap (fun e => [e.1,e.2])).eraseDups.length == 2*k && m.length == k && c.eraseDups.length == k && c.length == k && g.all (fun e => c.contains e.1 || c.contains e.2); cert edges [(0,6),(1,9),(2,8),(3,5),(4,7)] [4,5,6,8,9] 5 = true := by
  decide +kernel
