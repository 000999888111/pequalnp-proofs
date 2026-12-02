import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7132

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((1672175229 : Nat) + (3531859762 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 15 → Nat := ![0, 9, 10, 12, 19, 24, 29, 30, 33, 36, 40, 47, 48, 55, 60]
def missing : Fin 15 → Fin 15 → Nat := ![![0, 8, 8, 8, 18, 8, 28, 28, 32, 32, 32, 44, 32, 54, 56], ![8, 0, 8, 13, 27, 8, 13, 31, 1, 44, 8, 43, 56, 61, 61], ![8, 8, 0, 8, 27, 26, 31, 26, 43, 44, 8, 43, 58, 59, 58], ![8, 13, 8, 0, 31, 28, 28, 28, 44, 44, 44, 44, 56, 61, 44], ![18, 27, 27, 31, 0, 27, 31, 31, 51, 54, 59, 59, 51, 51, 61], ![8, 8, 26, 28, 27, 0, 28, 28, 56, 56, 56, 61, 56, 61, 56], ![28, 13, 31, 28, 31, 28, 0, 31, 61, 61, 61, 61, 61, 61, 61], ![28, 31, 26, 28, 31, 28, 31, 0, 61, 54, 58, 31, 58, 54, 28], ![32, 1, 43, 44, 51, 56, 61, 61, 0, 32, 32, 43, 32, 53, 61], ![32, 44, 44, 44, 54, 56, 61, 54, 32, 0, 44, 44, 52, 54, 52], ![32, 8, 8, 44, 59, 56, 61, 58, 32, 44, 0, 44, 56, 61, 56], ![44, 43, 43, 44, 59, 61, 61, 31, 43, 44, 44, 0, 61, 39, 61], ![32, 56, 58, 56, 51, 56, 61, 58, 32, 52, 56, 61, 0, 54, 56], ![54, 61, 59, 61, 51, 61, 61, 54, 53, 54, 61, 39, 54, 0, 61], ![56, 61, 58, 44, 61, 56, 61, 28, 61, 52, 56, 61, 56, 61, 0]]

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

end PEqualNP.Outside.L_lib_7132

open PEqualNP.Outside.L_lib_7132 in
theorem PEqualNP.Outside.L_lib_7132 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1672175229 : Nat) + (3531859762 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
