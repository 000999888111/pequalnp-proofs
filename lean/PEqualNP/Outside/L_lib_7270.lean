import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7270

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((1450116604 : Nat) + (548626071 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 15 → Nat := ![3, 4, 8, 16, 21, 25, 26, 28, 33, 34, 43, 46, 52, 55, 61]
def missing : Fin 15 → Fin 15 → Nat := ![![0, 1, 11, 1, 23, 27, 27, 31, 35, 35, 35, 47, 54, 51, 63], ![1, 0, 12, 20, 20, 29, 24, 20, 37, 38, 47, 38, 20, 54, 60], ![11, 12, 0, 24, 29, 24, 24, 24, 40, 40, 40, 40, 60, 63, 60], ![1, 20, 24, 0, 20, 24, 24, 24, 1, 50, 59, 62, 20, 54, 60], ![23, 20, 29, 20, 0, 29, 31, 29, 37, 54, 63, 63, 20, 23, 29], ![27, 29, 24, 24, 29, 0, 27, 29, 57, 59, 59, 63, 60, 63, 57], ![27, 24, 24, 24, 31, 27, 0, 24, 59, 58, 59, 62, 62, 63, 63], ![31, 20, 24, 24, 29, 29, 24, 0, 60, 62, 63, 62, 60, 63, 60], ![35, 37, 40, 1, 37, 57, 59, 60, 0, 35, 35, 47, 37, 51, 57], ![35, 38, 40, 50, 54, 59, 58, 62, 35, 0, 35, 38, 54, 54, 63], ![35, 47, 40, 59, 63, 59, 59, 63, 35, 35, 0, 47, 63, 63, 63], ![47, 38, 40, 62, 63, 63, 62, 62, 47, 38, 47, 0, 62, 63, 63], ![54, 20, 60, 20, 20, 60, 62, 60, 37, 54, 63, 62, 0, 54, 60], ![51, 54, 63, 54, 23, 63, 63, 63, 51, 54, 63, 63, 54, 0, 63], ![63, 60, 60, 60, 29, 57, 63, 60, 57, 63, 63, 63, 60, 63, 0]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem inside : ∀ i : Fin 15, label (pt (positive i)) := by
  unfold label
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem apart : ∀ i j : Fin 15, i ≠ j →
    ¬label (pt (missing i j)) ∧ ∀ h : Fin 6, pt (missing i j) h = pt (positive i) h ∨ pt (missing i j) h = pt (positive j) h := by
  unfold label
  decide +kernel

end PEqualNP.Outside.L_lib_7270

open PEqualNP.Outside.L_lib_7270 in
theorem PEqualNP.Outside.L_lib_7270 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1450116604 : Nat) + (548626071 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro H
  obtain ⟨cov,hsize,heq⟩ := H
  change ∀ x, label x ↔ ∃ c ∈ cov, fits c x at heq
  have select (i : Fin 15) : ∃ c : ↥cov, fits c.val (pt (positive i)) := by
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
