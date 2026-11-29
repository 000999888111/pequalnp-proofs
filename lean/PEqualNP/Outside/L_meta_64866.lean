import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64866
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def witness : Circuit :=
  ⟨[⟨.or,[0,3]⟩, ⟨.or,[2,3]⟩, ⟨.or,[5,6]⟩, ⟨.or,[5,9]⟩, ⟨.or,[6,7]⟩, ⟨.or,[14,8]⟩, ⟨.and,[1,7]⟩, ⟨.and,[10,12]⟩, ⟨.and,[11,15]⟩, ⟨.and,[4,13]⟩, ⟨.or,[16,17]⟩, ⟨.or,[20,18]⟩, ⟨.or,[21,19]⟩],22⟩

theorem mono : Monotone2 witness := by
  intro g hg
  simp [witness] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem reads : ReadsBack 10 witness := by
  intro j hj w hw
  have hj' : j < 13 := by simpa [witness] using hj
  interval_cases j <;> simp [gateAt,witness] at hw <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fits : PEqualNP.Represents.Represents
    (fun (i j : Fin 5) => (18331779 : Nat).testBit (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_64866

theorem PEqualNP.Outside.L_meta_64866 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18331779 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_64866.witness,PEqualNP.Outside.L_meta_64866.mono,PEqualNP.Outside.L_meta_64866.reads,by decide,PEqualNP.Outside.L_meta_64866.fits⟩
