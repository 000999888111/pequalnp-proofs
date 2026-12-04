import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14152 :
    let edges : List (Nat × Nat) := [(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,5),(1,6),(2,5),(2,9),(3,7),(3,8),(4,5),(4,7),(4,8),(4,9),(5,7),(5,8),(6,7),(6,9),(7,9),(8,9)]; let x : List Int := [-2,1,1,0,1,0,3,3,2,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (20 : Int) ∧ d - a = (131 : Int) ∧ bh 4 = (521 : Int) := by
  decide +kernel
