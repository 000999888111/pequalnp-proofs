import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13377 :
    let edges : List (Nat × Nat) := [(0,2),(0,5),(0,9),(1,2),(1,8),(3,6),(4,6),(4,8),(6,7),(7,9)]; let x : List Int := [3,2,2,-3,-2,-2,0,3,1,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-16 : Int) ∧ d - a = (108 : Int) ∧ bh 4 = (876 : Int) := by
  decide +kernel
