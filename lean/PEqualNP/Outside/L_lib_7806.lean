import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7806

end PEqualNP.Outside.L_lib_7806

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_7806 : let ways := fun (keep : Bool) (a b : Fin 3) => ((List.range 81).filter (fun code => (6 : Nat).testBit ((code / 9) % 3) && (!keep || (a.val != b.val)) && (a.val != ((code / 1) % 3)) && (a.val != ((code / 9) % 3)) && (b.val != ((code / 1) % 3)) && (b.val != ((code / 3) % 3)) && (((code / 3) % 3) != ((code / 27) % 3)) && (((code / 9) % 3) != ((code / 27) % 3)))).length; ∀ a b : Fin 3, ways true a b = (([0, 5, 5, 3, 0, 2, 3, 2, 0] : List Nat).getD (3 * a.val + b.val) 0) ∧ ways false a b = (([12, 5, 5, 3, 6, 2, 3, 2, 6] : List Nat).getD (3 * a.val + b.val) 0) := by
  intro ways
  simp only [ways]
  decide +kernel
