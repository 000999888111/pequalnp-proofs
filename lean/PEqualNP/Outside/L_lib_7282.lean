import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7282

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((3185898602 : Nat) + (856926193 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 14 → Nat := ![3, 5, 10, 12, 18, 23, 24, 27, 38, 40, 47, 49, 52, 61]
def missing : Fin 14 → Fin 14 → Nat := ![![0, 7, 11, 11, 19, 19, 25, 19, 35, 43, 43, 51, 55, 63], ![7, 0, 11, 4, 20, 7, 25, 25, 7, 44, 7, 53, 53, 53], ![11, 11, 0, 8, 2, 30, 8, 11, 46, 8, 46, 59, 62, 63], ![11, 4, 8, 0, 30, 30, 8, 30, 46, 44, 46, 53, 44, 44], ![19, 20, 2, 30, 0, 19, 16, 19, 54, 58, 63, 51, 54, 63], ![19, 7, 30, 30, 19, 0, 30, 19, 55, 63, 63, 55, 55, 63], ![25, 25, 8, 8, 16, 30, 0, 25, 62, 8, 63, 25, 20, 25], ![19, 25, 11, 30, 19, 19, 25, 0, 63, 59, 63, 59, 63, 63], ![35, 7, 46, 46, 54, 55, 62, 63, 0, 46, 46, 55, 54, 63], ![43, 44, 8, 44, 58, 63, 8, 59, 46, 0, 46, 33, 44, 44], ![43, 7, 46, 46, 63, 63, 63, 63, 46, 46, 0, 63, 63, 63], ![51, 53, 59, 53, 51, 55, 25, 59, 55, 33, 63, 0, 53, 53], ![55, 53, 62, 44, 54, 55, 20, 63, 54, 44, 63, 53, 0, 53], ![63, 53, 63, 44, 63, 63, 25, 63, 63, 44, 63, 53, 53, 0]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem inside : ∀ i : Fin 14, label (pt (positive i)) := by
  unfold label
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem apart : ∀ i j : Fin 14, i ≠ j →
    ¬label (pt (missing i j)) ∧ ∀ h : Fin 6, pt (missing i j) h = pt (positive i) h ∨ pt (missing i j) h = pt (positive j) h := by
  unfold label
  decide +kernel

end PEqualNP.Outside.L_lib_7282

open PEqualNP.Outside.L_lib_7282 in
theorem PEqualNP.Outside.L_lib_7282 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3185898602 : Nat) + (856926193 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro H
  obtain ⟨cov,hsize,heq⟩ := H
  change ∀ x, label x ↔ ∃ c ∈ cov, fits c x at heq
  have select (i : Fin 14) : ∃ c : ↥cov, fits c.val (pt (positive i)) := by
    obtain ⟨c,hc,hf⟩ := (heq _).mp (inside i)
    exact ⟨⟨c,hc⟩,hf⟩
  choose g hg using select
  have inj : Function.Injective g := by
    intro i j hij
    by_contra hne
    obtain ⟨hbad,hrow⟩ := apart i j hne
    apply hbad
    apply (heq _).mpr
    refine ⟨(g i).val, (g i).property, ?_⟩
    intro h
    rcases hrow h with e | e
    · rw [e]
      exact hg i h
    · rw [e, hij]
      exact hg j h
  have bound := Fintype.card_le_of_injective g inj
  simp only [Fintype.card_fin, Fintype.card_coe] at bound
  omega
