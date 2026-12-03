import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7807

end PEqualNP.Outside.L_lib_7807

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_7807 : let ways := fun (keep : Bool) (a b : Fin 3) => ((List.range 81).filter (fun code => (5 : Nat).testBit ((code / 1) % 3) && (a.val != b.val) && (a.val != ((code / 1) % 3)) && (!keep || (a.val != ((code / 9) % 3))) && (a.val != ((code / 27) % 3)) && (b.val != ((code / 3) % 3)) && (((code / 1) % 3) != ((code / 3) % 3)) && (((code / 1) % 3) != ((code / 9) % 3)) && (((code / 1) % 3) != ((code / 27) % 3)))).length; ∀ a b : Fin 3, ways true a b = (([0, 1, 2, 3, 0, 3, 2, 1, 0] : List Nat).getD (3 * a.val + b.val) 0) ∧ ways false a b = (([0, 2, 4, 6, 0, 6, 4, 2, 0] : List Nat).getD (3 * a.val + b.val) 0) := by
  intro ways
  simp only [ways]
  decide +kernel
