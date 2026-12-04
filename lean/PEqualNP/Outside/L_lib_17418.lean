import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17418 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,4),(0,6),(0,7),(0,8),(1,7),(1,8),(2,7),(2,8),(3,5),(5,8)]; let x : List Int := [2,2,2,3,-3,3,2,-3,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-2 : Int) ∧ d - a = (122 : Int) ∧ bh 4 = (908 : Int) := by
  decide +kernel
