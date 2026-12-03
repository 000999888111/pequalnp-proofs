import Mathlib

namespace PEqualNP.Outside.L_lib_7590

private lemma residues (a b c : ZMod 3) :
    a ^ 2 = 1 → b ^ 2 = 1 → c ^ 2 = 1 → a + b + c = 0 →
      a = b ∧ b = c ∧ (a = 1 ∨ a = -1) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> intro ha hb hc hs <;>
    simp_all (config := { decide := true })
  · exact ⟨rfl, Or.inl rfl⟩
  · exact ⟨rfl, Or.inr rfl⟩

end PEqualNP.Outside.L_lib_7590

theorem PEqualNP.Outside.L_lib_7590 :
    ∀ c1 c2 w1 w2 w3 v1 v2 : ZMod 3,
      c2 - c1 = w1 + w2 + w3 →
      let y1 : ZMod 3 := v1 - c1 - w1;
      let y2 : ZMod 3 := v2 - v1 - w2;
      let y3 : ZMod 3 := c2 - v2 - w3;
      y1 ^ 2 = 1 → y2 ^ 2 = 1 → y3 ^ 2 = 1 →
      y1 + y2 + y3 = 0 ∧ y1 = y2 ∧ y2 = y3 ∧
      v2 = c2 - w3 - (v1 - c1 - w1) ∧
      v1 = c1 + w1 + (c2 - w3 - v2) ∧
      ((v1 = c1 + w1 + 1 ∧ v2 = c2 - w3 - 1) ∨
       (v1 = c1 + w1 - 1 ∧ v2 = c2 - w3 + 1)) := by
  intro c1 c2 w1 w2 w3 v1 v2 h
  dsimp only
  intro h1 h2 h3
  have hsum : (v1 - c1 - w1) + (v2 - v1 - w2) + (c2 - v2 - w3) = 0 := by
    linear_combination h
  obtain ⟨h12, h23, hsign⟩ :=
    PEqualNP.Outside.L_lib_7590.residues _ _ _ h1 h2 h3 hsum
  have h13 := h12.trans h23
  refine ⟨hsum, h12, h23, ?_, ?_, ?_⟩
  · linear_combination h13
  · linear_combination h13
  · rcases hsign with hp | hm
    · left
      constructor
      · linear_combination hp
      · linear_combination h13 - hp
    · right
      constructor
      · linear_combination hm
      · linear_combination h13 - hm
