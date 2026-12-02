import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7246

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((2646334678 : Nat) + (133012803 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 14 → Nat := ![2, 4, 7, 17, 24, 27, 33, 38, 42, 44, 47, 50, 53, 57]
def missing : Fin 14 → Fin 14 → Nat := ![![0, 0, 3, 18, 18, 18, 35, 34, 34, 46, 46, 34, 52, 59], ![0, 0, 5, 5, 8, 30, 37, 36, 46, 36, 46, 52, 52, 61], ![3, 5, 0, 5, 30, 3, 39, 39, 46, 46, 39, 39, 39, 63], ![18, 5, 5, 0, 25, 25, 49, 52, 59, 61, 63, 49, 49, 49], ![18, 8, 30, 25, 0, 25, 49, 62, 8, 60, 63, 18, 61, 25], ![18, 30, 3, 25, 25, 0, 59, 63, 59, 63, 63, 59, 63, 59], ![35, 37, 39, 49, 49, 59, 0, 39, 41, 45, 45, 49, 49, 49], ![34, 36, 39, 52, 62, 63, 39, 0, 46, 46, 46, 34, 52, 63], ![34, 46, 46, 59, 8, 59, 41, 46, 0, 46, 46, 34, 63, 59], ![46, 36, 46, 61, 60, 63, 45, 46, 46, 0, 46, 62, 61, 61], ![46, 46, 39, 63, 63, 63, 45, 46, 46, 46, 0, 63, 63, 63], ![34, 52, 39, 49, 18, 59, 49, 34, 34, 62, 63, 0, 52, 59], ![52, 52, 39, 49, 61, 63, 49, 52, 63, 61, 63, 52, 0, 61], ![59, 61, 63, 49, 25, 59, 49, 63, 59, 61, 63, 59, 61, 0]]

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

end PEqualNP.Outside.L_lib_7246

open PEqualNP.Outside.L_lib_7246 in
theorem PEqualNP.Outside.L_lib_7246 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2646334678 : Nat) + (133012803 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
