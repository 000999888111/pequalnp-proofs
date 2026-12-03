import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8838 :
    let hold := fun (x j : Nat) => x / 2^(j/2) % 2 == j % 2; let sat := fun (cs : List (Nat × Nat)) (x : Nat) => cs.all (fun e => hold x e.1 || hold x e.2); let orig : List (Nat × Nat) := [(3,0),(3,7),(9,0),(9,6),(8,4),(8,0),(8,3)]; let proj : List (Nat × Nat) := [(3,0),(3,7),(0,4),(0,0),(0,3),(6,4),(6,0),(6,3)]; let xs := List.range 16; xs.all (fun x => (sat orig x || sat orig (x+16)) == sat proj x) = true ∧ (xs.filter (sat proj)).length = 3 := by
  decide +kernel
