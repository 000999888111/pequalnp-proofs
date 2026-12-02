import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7030

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((372500722 : Nat) + (1330013073 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 14 → Nat := ![1, 4, 11, 13, 14, 16, 26, 28, 32, 39, 41, 49, 59, 62]
def missing : Fin 14 → Fin 14 → Nat := ![![0, 0, 9, 9, 12, 0, 27, 29, 33, 37, 33, 33, 51, 63], ![0, 0, 12, 12, 12, 0, 30, 12, 0, 38, 44, 53, 63, 60], ![9, 12, 0, 9, 10, 27, 27, 31, 43, 47, 43, 51, 43, 63], ![9, 12, 9, 0, 12, 29, 31, 29, 44, 47, 9, 61, 63, 63], ![12, 12, 10, 12, 0, 30, 30, 30, 44, 47, 47, 63, 63, 30], ![0, 0, 27, 29, 30, 0, 24, 24, 48, 55, 48, 48, 51, 60], ![27, 30, 27, 31, 30, 24, 0, 30, 48, 63, 43, 51, 27, 30], ![29, 12, 31, 29, 30, 24, 30, 0, 60, 63, 61, 61, 63, 60], ![33, 0, 43, 44, 44, 48, 48, 60, 0, 38, 33, 48, 51, 60], ![37, 38, 47, 47, 47, 55, 63, 63, 38, 0, 47, 55, 63, 63], ![33, 44, 43, 9, 47, 48, 43, 61, 33, 47, 0, 33, 43, 63], ![33, 53, 51, 61, 63, 48, 51, 61, 48, 55, 33, 0, 51, 63], ![51, 63, 43, 63, 63, 51, 27, 63, 51, 63, 43, 51, 0, 63], ![63, 60, 63, 63, 30, 60, 30, 60, 60, 63, 63, 63, 63, 0]]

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

end PEqualNP.Outside.L_lib_7030

open PEqualNP.Outside.L_lib_7030 in
theorem PEqualNP.Outside.L_lib_7030 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((372500722 : Nat) + (1330013073 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
