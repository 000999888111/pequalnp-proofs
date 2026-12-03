import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8839 :
    let hold := fun (x j : Nat) => x / 2^(j/2) % 2 == j % 2; let sat := fun (cs : List (Nat × Nat)) (x : Nat) => cs.all (fun e => hold x e.1 || hold x e.2); let orig : List (Nat × Nat) := [(2,7),(9,7),(11,8),(11,3),(10,1),(10,7),(10,4)]; let proj : List (Nat × Nat) := [(2,7),(9,7),(8,1),(8,7),(8,4),(3,1),(3,7),(3,4)]; let xs := List.range 32; xs.all (fun x => (sat orig x || sat orig (x+32)) == sat proj x) = true ∧ (xs.filter (sat proj)).length = 7 := by
  decide +kernel
