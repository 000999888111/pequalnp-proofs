import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14210 :
    let edges : List (Nat × Nat) := [(0,5),(0,8),(1,3),(1,6),(1,8),(1,9),(2,3),(2,4),(2,6),(2,7),(2,9),(3,5),(3,6),(3,8),(3,9),(4,7),(4,9),(5,6),(5,8),(5,9),(6,8),(6,9),(7,9),(8,9)]; let x : List Int := [3,3,-2,3,3,0,2,2,3,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (164 : Int) ∧ d - a = (153 : Int) ∧ bh 4 = (651 : Int) := by
  decide +kernel
