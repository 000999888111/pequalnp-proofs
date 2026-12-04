import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14159 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(2,4),(2,7),(3,6),(3,7),(4,5),(4,6),(5,6),(5,7),(6,7)]; let x : List Int := [0,2,-3,0,-3,-2,-3,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-8 : Int) ∧ d - a = (211 : Int) ∧ bh 4 = (820 : Int) := by
  decide +kernel
