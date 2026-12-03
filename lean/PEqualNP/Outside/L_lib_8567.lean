import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8567 :
    let vs := List.range 9; let blank := List.replicate 9 3; let palette := [0,1,2]; let adj := fun (v : Nat) => ([[3,4,7,8],[6,7,8],[3,4,5,6,7,8],[0,2,7,8],[0,2,8],[2,7,8],[1,2,7],[0,1,2,3,5,6],[0,1,2,3,4,5]] : List (List Nat)).getD v []; let col := fun (cs : List Nat) (v : Nat) => cs.getD v 3; let free := fun (cs : List Nat) (v : Nat) => palette.filter (fun c => (adj v).all (fun u => col cs u != c)); let step := fun (cs : List Nat) (v : Nat) => if cs.contains 4 then cs else cs.set v ((free cs v).headD 4); let valid := fun (cs : List Nat) => vs.all (fun v => col cs v < 3 && (adj v).all (fun w => col cs v != col cs w)); let answer0 := vs.foldl step blank; answer0 = [0,0,0,1,1,1,1,2,2] ∧ valid answer0 = true := by
  decide +kernel
