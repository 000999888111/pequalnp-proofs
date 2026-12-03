import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8853 :
    let hold := fun (x j : Nat) => x / 2^(j/2) % 2 == j % 2; let sat := fun (cs : List (Nat × Nat)) (x : Nat) => cs.all (fun e => hold x e.1 || hold x e.2); let orig : List (Nat × Nat) := [(0,5),(5,2),(7,5),(7,2),(6,1),(6,2)]; let proj : List (Nat × Nat) := [(0,5),(5,2),(5,1),(5,2),(2,1),(2,2)]; let xs := List.range 8; xs.all (fun x => (sat orig x || sat orig (x+8)) == sat proj x) = true ∧ (xs.filter (sat proj)).length = 2 := by
  decide +kernel
