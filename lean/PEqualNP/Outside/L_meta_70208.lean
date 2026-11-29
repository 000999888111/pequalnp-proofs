import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70208

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def witness : Circuit :=
  ⟨[⟨.and,[4,7]⟩, ⟨.or,[9,10]⟩, ⟨.and,[4,8]⟩, ⟨.or,[0,11]⟩,
     ⟨.or,[8,13]⟩, ⟨.not,[14]⟩, ⟨.or,[12,15]⟩],16⟩

theorem fan : FanInTwo witness := by
  intro g hg
  simp [witness] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem reads : ReadsBack 10 witness := by
  intro i hi w hw
  have hi' : i < 7 := by simpa [witness] using hi
  interval_cases i <;> simp [gateAt,witness] at hw <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fits : PEqualNP.Represents.Represents
    (fun (i j : Fin 5) => (11771104 : Nat).testBit (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_70208

theorem PEqualNP.Outside.L_meta_70208 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771104 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_70208.witness, PEqualNP.Outside.L_meta_70208.fan,
    PEqualNP.Outside.L_meta_70208.reads, by decide, PEqualNP.Outside.L_meta_70208.fits⟩
