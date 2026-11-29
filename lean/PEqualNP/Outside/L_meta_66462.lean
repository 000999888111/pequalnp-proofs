import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66462
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def witness : Circuit :=
  ⟨[⟨.or,[1,5]⟩, ⟨.or,[6,9]⟩, ⟨.and,[12,13]⟩, ⟨.or,[0,2]⟩, ⟨.or,[9,10]⟩, ⟨.and,[15,16]⟩, ⟨.or,[0,4]⟩, ⟨.or,[10,11]⟩, ⟨.and,[18,19]⟩, ⟨.or,[1,3]⟩, ⟨.and,[21,8]⟩, ⟨.or,[7,14]⟩, ⟨.or,[23,17]⟩, ⟨.or,[24,20]⟩, ⟨.or,[25,22]⟩],26⟩

theorem mono : Monotone2 witness := by
  intro g hg
  simp [witness] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem reads : ReadsBack 12 witness := by
  intro j hj w hw
  have hj' : j < 15 := by simpa [witness] using hj
  interval_cases j <;> simp [gateAt,witness] at hw <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fits : PEqualNP.Represents.Represents
    (fun (i j : Fin 6) => (12651701242 : Nat).testBit (6 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_66462

theorem PEqualNP.Outside.L_meta_66462 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12651701242 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_66462.witness,PEqualNP.Outside.L_meta_66462.mono,PEqualNP.Outside.L_meta_66462.reads,by decide,PEqualNP.Outside.L_meta_66462.fits⟩
