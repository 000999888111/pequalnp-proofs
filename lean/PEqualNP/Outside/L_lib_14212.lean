import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14212 :
    let edges : List (Nat × Nat) := [(0,3),(0,5),(0,6),(1,2),(1,4),(1,5),(1,7),(2,3),(2,5),(2,6),(3,4),(3,5),(4,6),(5,6),(6,7)]; let x : List Int := [3,-3,1,1,-1,-1,0,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (2 : Int) ∧ d - a = (77 : Int) ∧ bh 2 = (141 : Int) := by
  decide +kernel
