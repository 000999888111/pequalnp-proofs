import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8851 :
    let hold := fun (x j : Nat) => x / 2^(j/2) % 2 == j % 2; let sat := fun (cs : List (Nat × Nat)) (x : Nat) => cs.all (fun e => hold x e.1 || hold x e.2); let orig : List (Nat × Nat) := [(3,7),(3,4),(9,7),(9,2),(8,0),(8,5),(8,7)]; let proj : List (Nat × Nat) := [(3,7),(3,4),(7,0),(7,5),(7,7),(2,0),(2,5),(2,7)]; let xs := List.range 16; xs.all (fun x => (sat orig x || sat orig (x+16)) == sat proj x) = true ∧ (xs.filter (sat proj)).length = 3 := by
  decide +kernel
