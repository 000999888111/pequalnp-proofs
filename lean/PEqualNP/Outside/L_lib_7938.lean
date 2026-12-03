import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7938

end PEqualNP.Outside.L_lib_7938

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_7938 : let ways := fun (keep : Bool) (a b c : Fin 3) => ((List.range 81).filter (fun k => (3 : Nat).testBit a.val && (5 : Nat).testBit ((k / 3) % 3) && (5 : Nat).testBit ((k / 9) % 3) && (a.val != ((k / 1) % 3)) && (a.val != ((k / 27) % 3)) && (b.val != ((k / 3) % 3)) && (b.val != ((k / 27) % 3)) && (c.val != ((k / 1) % 3)) && (c.val != ((k / 3) % 3)) && (!keep || (((k / 1) % 3) != ((k / 3) % 3))) && (((k / 1) % 3) != ((k / 27) % 3)) && (((k / 3) % 3) != ((k / 9) % 3)))).length; ∀ a b c : Fin 3, ways true a b c = ([1,0,0,1,0,1,0,1,0,0,1,0,0,2,0,0,1,0,0,0,0,0,0,0,0,0,0] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0 ∧ ways false a b c = ([2,1,0,1,0,1,0,1,0,0,1,0,1,4,1,0,1,0,0,0,0,0,0,0,0,0,0] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0 := by
  intro ways
  simp only [ways]
  decide +kernel
