import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8854 :
    let hold := fun (x j : Nat) => x / 2^(j/2) % 2 == j % 2; let sat := fun (cs : List (Nat × Nat)) (x : Nat) => cs.all (fun e => hold x e.1 || hold x e.2); let orig : List (Nat × Nat) := [(6,2),(4,6),(9,4),(9,7),(9,1),(8,4),(8,3)]; let proj : List (Nat × Nat) := [(6,2),(4,6),(4,4),(4,3),(7,4),(7,3),(1,4),(1,3)]; let xs := List.range 16; xs.all (fun x => (sat orig x || sat orig (x+16)) == sat proj x) = true ∧ (xs.filter (sat proj)).length = 3 := by
  decide +kernel
