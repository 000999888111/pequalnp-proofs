import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_20241 :
    let blocks : List (List (Nat × Nat)) := [[(2,1),(8,2),(8,2),(8,2),(9,1)]]; let colors := List.range 3; let pathCount := fun (e : Nat × Nat) (d : Nat) => ((List.range (2 ^ (e.1-1))).filter fun w => (e.2 + ((List.range (e.1-1)).map (fun i => if w.testBit i then 2 else 1)).sum) % 3 == d).length; let tab := blocks.map (fun b => colors.map (fun d => (b.map (fun e => pathCount e d)).prod)); tab.getD 0 [] = [6758095,0,6297480] := by
  decide +kernel
