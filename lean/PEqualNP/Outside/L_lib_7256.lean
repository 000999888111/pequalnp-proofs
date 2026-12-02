import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7256

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((1724247664 : Nat) + (987022281 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 14 → Nat := ![5, 6, 11, 16, 26, 29, 32, 35, 41, 47, 50, 55, 59, 60]
def missing : Fin 14 → Fin 14 → Nat := ![![0, 7, 7, 21, 31, 21, 37, 37, 45, 45, 53, 53, 63, 53], ![7, 0, 7, 20, 2, 31, 36, 34, 45, 7, 34, 7, 63, 62], ![7, 7, 0, 27, 27, 31, 43, 43, 43, 43, 58, 63, 43, 63], ![21, 20, 27, 0, 24, 28, 48, 51, 56, 63, 48, 53, 58, 56], ![31, 2, 27, 24, 0, 31, 58, 58, 58, 63, 58, 63, 58, 62], ![21, 31, 31, 28, 31, 0, 56, 63, 45, 63, 63, 63, 63, 28], ![37, 36, 43, 48, 58, 56, 0, 34, 33, 45, 48, 53, 58, 56], ![37, 34, 43, 51, 58, 63, 34, 0, 43, 43, 51, 51, 51, 63], ![45, 45, 43, 56, 58, 45, 33, 43, 0, 45, 58, 63, 43, 56], ![45, 7, 43, 63, 63, 63, 45, 43, 45, 0, 63, 63, 63, 63], ![53, 34, 58, 48, 58, 63, 48, 51, 58, 63, 0, 51, 58, 62], ![53, 7, 63, 53, 63, 63, 53, 51, 63, 63, 51, 0, 63, 63], ![63, 63, 43, 58, 58, 63, 58, 51, 43, 63, 58, 63, 0, 63], ![53, 62, 63, 56, 62, 28, 56, 63, 56, 63, 62, 63, 63, 0]]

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

end PEqualNP.Outside.L_lib_7256

open PEqualNP.Outside.L_lib_7256 in
theorem PEqualNP.Outside.L_lib_7256 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1724247664 : Nat) + (987022281 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
