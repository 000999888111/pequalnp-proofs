import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8848 :
    let hold := fun (x j : Nat) => x / 2^(j/2) % 2 == j % 2; let sat := fun (cs : List (Nat × Nat)) (x : Nat) => cs.all (fun e => hold x e.1 || hold x e.2); let orig : List (Nat × Nat) := [(0,1),(0,3),(7,3),(7,4),(7,1),(6,4),(6,0),(6,3)]; let proj : List (Nat × Nat) := [(0,1),(0,3),(3,4),(3,0),(3,3),(4,4),(4,0),(4,3),(1,4),(1,3)]; let xs := List.range 8; xs.all (fun x => (sat orig x || sat orig (x+8)) == sat proj x) = true ∧ (xs.filter (sat proj)).length = 2 := by
  decide +kernel
