import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7228

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((1856666413 : Nat) + (1776412570 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 16 → Nat := ![2, 5, 8, 11, 14, 17, 26, 33, 36, 39, 42, 45, 53, 54, 56, 59]
def missing : Fin 16 → Fin 16 → Nat := ![![0, 7, 10, 10, 10, 18, 18, 34, 38, 38, 34, 44, 52, 50, 58, 58], ![7, 0, 4, 15, 15, 1, 31, 37, 37, 37, 44, 37, 37, 52, 60, 63], ![10, 4, 0, 10, 10, 24, 24, 32, 44, 44, 10, 44, 60, 60, 24, 58], ![10, 15, 10, 0, 15, 1, 10, 43, 44, 43, 43, 43, 63, 63, 58, 43], ![10, 15, 10, 15, 0, 31, 10, 44, 44, 38, 10, 44, 63, 38, 60, 63], ![18, 1, 24, 1, 31, 0, 24, 49, 52, 51, 58, 57, 49, 52, 57, 57], ![18, 31, 24, 10, 10, 24, 0, 58, 60, 63, 58, 63, 63, 58, 58, 58], ![34, 37, 32, 43, 44, 49, 58, 0, 37, 37, 43, 37, 49, 52, 57, 57], ![38, 37, 44, 44, 44, 52, 60, 37, 0, 38, 44, 44, 52, 52, 60, 63], ![38, 37, 44, 43, 38, 51, 63, 37, 38, 0, 43, 37, 37, 38, 63, 63], ![34, 44, 10, 43, 10, 58, 58, 43, 44, 43, 0, 44, 63, 58, 58, 58], ![44, 37, 44, 43, 44, 57, 63, 37, 44, 37, 44, 0, 37, 63, 60, 63], ![52, 37, 60, 63, 63, 49, 63, 49, 52, 37, 63, 37, 0, 52, 60, 63], ![50, 52, 60, 63, 38, 52, 58, 52, 52, 38, 58, 63, 52, 0, 60, 63], ![58, 60, 24, 58, 60, 57, 58, 57, 60, 63, 58, 60, 60, 60, 0, 58], ![58, 63, 58, 43, 63, 57, 58, 57, 63, 63, 58, 63, 63, 63, 58, 0]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem inside : ∀ i : Fin 16, label (pt (positive i)) := by
  unfold label
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem apart : ∀ i j : Fin 16, i ≠ j →
    ¬label (pt (missing i j)) ∧ ∀ h : Fin 6, pt (missing i j) h = pt (positive i) h ∨ pt (missing i j) h = pt (positive j) h := by
  unfold label
  decide +kernel

end PEqualNP.Outside.L_lib_7228

open PEqualNP.Outside.L_lib_7228 in
theorem PEqualNP.Outside.L_lib_7228 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1856666413 : Nat) + (1776412570 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro H
  obtain ⟨cov,hsize,heq⟩ := H
  change ∀ x, label x ↔ ∃ c ∈ cov, fits c x at heq
  have select (i : Fin 16) : ∃ c : ↥cov, fits c.val (pt (positive i)) := by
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
