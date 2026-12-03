import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8843 :
    let hold := fun (x j : Nat) => x / 2^(j/2) % 2 == j % 2; let sat := fun (cs : List (Nat × Nat)) (x : Nat) => cs.all (fun e => hold x e.1 || hold x e.2); let orig : List (Nat × Nat) := [(2,7),(5,3),(9,6),(9,3),(9,4),(8,1),(8,2)]; let proj : List (Nat × Nat) := [(2,7),(5,3),(6,1),(6,2),(3,1),(4,1),(4,2)]; let xs := List.range 16; xs.all (fun x => (sat orig x || sat orig (x+16)) == sat proj x) = true ∧ (xs.filter (sat proj)).length = 2 := by
  decide +kernel
