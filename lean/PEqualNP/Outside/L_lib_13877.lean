import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13877 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,5),(0,6),(1,2),(1,3),(1,4),(1,6),(1,8),(2,7),(2,8),(3,4),(3,5),(5,7),(5,8),(7,8)]; let x : List Int := [1,3,3,-1,1,2,-1,2,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (32 : Int) ∧ d - a = (89 : Int) ∧ bh 3 = (265 : Int) := by
  decide +kernel
