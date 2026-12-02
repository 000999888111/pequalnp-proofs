import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7130

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((2654823478 : Nat) + (3679251775 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 15 → Nat := ![1, 2, 13, 14, 16, 19, 21, 25, 28, 31, 35, 36, 47, 54, 56]
def missing : Fin 15 → Fin 15 → Nat := ![![0, 3, 9, 15, 17, 17, 17, 17, 29, 29, 3, 0, 41, 55, 49], ![3, 0, 15, 6, 0, 3, 23, 24, 30, 30, 3, 38, 39, 38, 58], ![9, 15, 0, 15, 29, 29, 29, 29, 29, 29, 41, 44, 15, 61, 61], ![15, 6, 15, 0, 30, 30, 30, 30, 30, 30, 39, 44, 15, 38, 58], ![17, 0, 29, 30, 0, 17, 17, 24, 24, 30, 49, 52, 61, 52, 48], ![17, 3, 29, 30, 17, 0, 23, 17, 30, 23, 3, 55, 55, 55, 58], ![17, 23, 29, 30, 17, 23, 0, 29, 29, 29, 55, 53, 61, 55, 61], ![17, 24, 29, 30, 24, 17, 29, 0, 29, 29, 49, 61, 61, 61, 24], ![29, 30, 29, 30, 24, 30, 29, 29, 0, 30, 61, 52, 61, 52, 24], ![29, 30, 29, 30, 30, 23, 29, 29, 30, 0, 55, 61, 15, 55, 61], ![3, 3, 41, 39, 49, 3, 55, 49, 61, 55, 0, 39, 39, 55, 58], ![0, 38, 44, 44, 52, 55, 53, 61, 52, 61, 39, 0, 44, 52, 52], ![41, 39, 15, 15, 61, 55, 61, 61, 61, 15, 39, 44, 0, 55, 61], ![55, 38, 61, 38, 52, 55, 55, 61, 52, 55, 55, 52, 55, 0, 58], ![49, 58, 61, 58, 48, 58, 61, 24, 24, 61, 58, 52, 61, 58, 0]]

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

end PEqualNP.Outside.L_lib_7130

open PEqualNP.Outside.L_lib_7130 in
theorem PEqualNP.Outside.L_lib_7130 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2654823478 : Nat) + (3679251775 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
