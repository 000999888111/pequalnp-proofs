import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7012

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((3157894440 : Nat) + (1587293174 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 14 → Nat := ![3, 10, 15, 16, 21, 27, 38, 40, 45, 50, 52, 55, 57, 62]
def missing : Fin 14 → Fin 14 → Nat := ![![0, 11, 11, 18, 23, 11, 35, 42, 47, 35, 54, 35, 49, 63], ![11, 0, 14, 24, 30, 11, 46, 42, 47, 42, 56, 63, 56, 46], ![11, 14, 0, 30, 23, 11, 47, 47, 47, 63, 63, 63, 63, 63], ![18, 24, 30, 0, 17, 25, 54, 56, 61, 48, 48, 54, 56, 56], ![23, 30, 23, 17, 0, 25, 54, 61, 61, 54, 53, 53, 61, 63], ![11, 11, 11, 25, 25, 0, 63, 56, 63, 18, 63, 63, 25, 63], ![35, 46, 47, 54, 54, 63, 0, 46, 47, 54, 54, 54, 63, 54], ![42, 42, 47, 56, 61, 56, 46, 0, 44, 56, 56, 63, 56, 56], ![47, 47, 47, 61, 61, 63, 47, 44, 0, 63, 61, 63, 61, 63], ![35, 42, 63, 48, 54, 18, 54, 56, 63, 0, 54, 54, 56, 54], ![54, 56, 63, 48, 53, 63, 54, 56, 61, 54, 0, 54, 61, 54], ![35, 63, 63, 54, 53, 63, 54, 63, 63, 54, 54, 0, 63, 63], ![49, 56, 63, 56, 61, 25, 63, 56, 61, 56, 61, 63, 0, 63], ![63, 46, 63, 56, 63, 63, 54, 56, 63, 54, 54, 63, 63, 0]]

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

end PEqualNP.Outside.L_lib_7012

open PEqualNP.Outside.L_lib_7012 in
theorem PEqualNP.Outside.L_lib_7012 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3157894440 : Nat) + (1587293174 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
