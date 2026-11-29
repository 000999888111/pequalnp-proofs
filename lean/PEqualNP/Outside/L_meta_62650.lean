import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62650
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def witness : Circuit :=
  ⟨[⟨.or,[2,3]⟩,⟨.or,[0,10]⟩,⟨.or,[1,10]⟩,⟨.and,[11,6]⟩,
    ⟨.and,[12,7]⟩,⟨.or,[3,4]⟩,⟨.and,[15,5]⟩,⟨.and,[4,8]⟩,
    ⟨.or,[13,14]⟩,⟨.or,[16,17]⟩,⟨.or,[18,19]⟩],20⟩

theorem mono : Monotone2 witness := by
  intro g hg
  simp [witness] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem reads : ReadsBack 10 witness := by
  intro j hj w hw
  have hj' : j < 11 := by simpa [witness] using hj
  interval_cases j <;> simp [gateAt,witness] at hw <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fits : PEqualNP.Represents.Represents
    (fun (i j : Fin 5) => (9672834 : Nat).testBit (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_62650

theorem PEqualNP.Outside.L_meta_62650 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672834 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_62650.witness,PEqualNP.Outside.L_meta_62650.mono,PEqualNP.Outside.L_meta_62650.reads,by decide,PEqualNP.Outside.L_meta_62650.fits⟩
