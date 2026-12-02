import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7280

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((3633169670 : Nat) + (1186968092 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 14 → Nat := ![1, 2, 8, 14, 16, 27, 28, 35, 44, 47, 52, 55, 57, 62]
def missing : Fin 14 → Fin 14 → Nat := ![![0, 3, 9, 13, 17, 25, 29, 33, 40, 43, 37, 39, 33, 63], ![3, 0, 0, 6, 0, 26, 26, 3, 46, 46, 54, 54, 59, 54], ![9, 0, 0, 12, 24, 26, 24, 43, 40, 46, 60, 63, 56, 60], ![13, 6, 12, 0, 26, 26, 12, 46, 46, 46, 60, 63, 63, 46], ![17, 0, 24, 26, 0, 26, 24, 33, 60, 63, 20, 54, 56, 60], ![25, 26, 26, 26, 26, 0, 29, 59, 63, 63, 63, 63, 59, 63], ![29, 26, 24, 12, 24, 29, 0, 63, 60, 63, 60, 63, 61, 60], ![33, 3, 43, 46, 33, 59, 63, 0, 46, 43, 54, 39, 59, 63], ![40, 46, 40, 46, 60, 63, 60, 46, 0, 46, 60, 63, 61, 60], ![43, 46, 46, 46, 63, 63, 63, 43, 46, 0, 63, 63, 63, 63], ![37, 54, 60, 60, 20, 63, 60, 54, 60, 63, 0, 54, 61, 60], ![39, 54, 63, 63, 54, 63, 63, 39, 63, 63, 54, 0, 63, 63], ![33, 59, 56, 63, 56, 59, 61, 59, 61, 63, 61, 63, 0, 63], ![63, 54, 60, 46, 60, 63, 60, 63, 60, 63, 60, 63, 63, 0]]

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

end PEqualNP.Outside.L_lib_7280

open PEqualNP.Outside.L_lib_7280 in
theorem PEqualNP.Outside.L_lib_7280 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3633169670 : Nat) + (1186968092 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
