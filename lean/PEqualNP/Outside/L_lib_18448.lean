import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18448 :
    let edges : List (Nat × Nat) := [(0,6),(0,8),(1,2),(1,5),(1,6),(1,8),(2,3),(2,6),(2,9),(3,5),(3,8),(3,10),(3,12),(4,5),(4,6),(4,7),(4,10),(4,11),(4,13),(5,12),(6,8),(7,9),(7,12),(7,13),(10,11),(10,12),(10,13)]
    let x : List Nat := [0,0,1,2,0,1,2,1,1,0,1,2,0,2]
    let verts := List.range 14
    let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3)
    let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) =>
      let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b
      let usable := es.filter (fun e => eligible e.1 && eligible e.2)
      let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s
      let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false)
      verts.filter (fun v => state.1.testBit v)
    let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k)
    let first := reach edges x 0 2 4
    let middle := swap x 0 2 first
    let second := reach edges x 0 2 3
    let oldOther := swap x 0 2 second
    let aug := (4,3) :: edges
    let both := reach aug x 0 2 4
    let other := reach aug x 0 2 3
    let post := swap x 0 2 both
    proper edges x = true ∧ first = [0,1,4,6,11,13] ∧ second = [3,12] ∧ middle ≠ oldOther ∧ proper edges middle = true ∧ proper edges oldOther = true ∧ proper aug x = true ∧ proper aug middle = false ∧ proper aug oldOther = false ∧ both = [0,1,3,4,6,11,12,13] ∧ other = both ∧ post = [2,2,1,0,2,1,0,1,1,0,1,0,2,0] ∧ proper aug post = true := by
  intro edges x verts proper reach swap first middle second oldOther aug both other post
  decide +kernel
