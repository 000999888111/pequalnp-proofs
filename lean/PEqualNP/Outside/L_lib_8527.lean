import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8527 :
    let vs := List.range 9; let blank := List.replicate 9 3; let palette := [0,1,2]; let adj := fun (v : Nat) => ([[1,6],[0,2,3,4,6,7],[1,4,5],[1,4,5,6],[1,2,3,5,7,8],[2,3,4,7],[0,1,3,8],[1,4,5],[4,6]] : List (List Nat)).getD v []; let col := fun (cs : List Nat) (v : Nat) => cs.getD v 3; let free := fun (cs : List Nat) (v : Nat) => palette.filter (fun c => (adj v).all (fun u => col cs u != c)); let step := fun (cs : List Nat) (v : Nat) => if cs.contains 4 then cs else cs.set v ((free cs v).headD 4); let valid := fun (cs : List Nat) => vs.all (fun v => col cs v < 3 && (adj v).all (fun w => col cs v != col cs w)); let answer0 := vs.foldl step blank; answer0 = [0,1,0,0,2,1,2,0,0] ∧ valid answer0 = true := by
  decide
