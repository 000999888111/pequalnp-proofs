import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7018

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((2996017356 : Nat) + (2001360615 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 14 → Nat := ![2, 11, 17, 20, 23, 29, 32, 39, 41, 42, 44, 51, 54, 56]
def missing : Fin 14 → Fin 14 → Nat := ![![0, 10, 19, 22, 22, 30, 0, 35, 43, 10, 40, 50, 50, 50], ![10, 0, 27, 30, 27, 27, 43, 47, 43, 43, 47, 59, 63, 59], ![19, 27, 0, 21, 21, 21, 48, 55, 9, 59, 53, 19, 55, 48], ![22, 30, 21, 0, 22, 21, 52, 55, 53, 52, 52, 55, 52, 52], ![22, 27, 21, 22, 0, 21, 55, 55, 63, 63, 63, 55, 55, 63], ![30, 27, 21, 21, 21, 0, 53, 63, 45, 63, 45, 63, 63, 24], ![0, 43, 48, 52, 55, 53, 0, 36, 40, 40, 40, 50, 52, 48], ![35, 47, 55, 55, 55, 63, 36, 0, 47, 47, 47, 55, 55, 63], ![43, 43, 9, 53, 63, 45, 40, 47, 0, 43, 45, 59, 63, 40], ![10, 43, 59, 52, 63, 63, 40, 47, 43, 0, 40, 59, 50, 40], ![40, 47, 53, 52, 63, 45, 40, 47, 45, 40, 0, 63, 52, 40], ![50, 59, 19, 55, 55, 63, 50, 55, 59, 59, 63, 0, 55, 59], ![50, 63, 55, 52, 55, 63, 52, 55, 63, 50, 52, 55, 0, 52], ![50, 59, 48, 52, 63, 24, 48, 63, 40, 40, 40, 59, 52, 0]]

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

end PEqualNP.Outside.L_lib_7018

open PEqualNP.Outside.L_lib_7018 in
theorem PEqualNP.Outside.L_lib_7018 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2996017356 : Nat) + (2001360615 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
