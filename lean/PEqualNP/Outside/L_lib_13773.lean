import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13773 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,4),(0,6),(0,7),(1,3),(1,4),(1,7),(1,9),(2,3),(2,5),(2,7),(2,9),(3,5),(3,6),(3,8),(3,9),(4,5),(4,9),(5,6),(5,8),(6,9),(7,8),(7,9)]; let x : List Int := [3,2,-2,0,2,2,-2,-2,-3,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-8 : Int) ∧ d - a = (212 : Int) ∧ bh 3 = (596 : Int) := by
  decide +kernel
