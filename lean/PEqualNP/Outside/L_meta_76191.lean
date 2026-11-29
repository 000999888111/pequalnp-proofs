import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76191
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def witness : Circuit :=
  ⟨[⟨.or,[1,10]⟩, ⟨.or,[2,6]⟩, ⟨.or,[5,9]⟩, ⟨.and,[12,13]⟩, ⟨.or,[12,13]⟩, ⟨.and,[14,16]⟩, ⟨.or,[15,17]⟩, ⟨.or,[0,4]⟩, ⟨.or,[6,8]⟩, ⟨.and,[19,20]⟩, ⟨.or,[0,3]⟩, ⟨.or,[22,5]⟩, ⟨.and,[23,7]⟩, ⟨.or,[18,21]⟩, ⟨.or,[25,24]⟩, ⟨.or,[26,11]⟩],27⟩

theorem mono : Monotone2 witness := by
  intro g hg
  simp [witness] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem reads : ReadsBack 12 witness := by
  intro j hj w hw
  have hj' : j < 16 := by simpa [witness] using hj
  interval_cases j <;> simp [gateAt,witness] at hw <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fits : PEqualNP.Represents.Represents
    (fun (i j : Fin 6) => (55390734951 : Nat).testBit (6 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_76191

theorem PEqualNP.Outside.L_meta_76191 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 55390734951 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_76191.witness,PEqualNP.Outside.L_meta_76191.mono,PEqualNP.Outside.L_meta_76191.reads,by decide,PEqualNP.Outside.L_meta_76191.fits⟩
