import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7170

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((3210401185 : Nat) + (1709388839 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 14 → Nat := ![0, 7, 14, 19, 22, 28, 31, 42, 44, 49, 55, 56, 61, 62]
def missing : Fin 14 → Fin 14 → Nat := ![![0, 6, 6, 18, 18, 16, 30, 40, 40, 16, 52, 40, 60, 60], ![6, 0, 6, 23, 23, 30, 23, 47, 47, 51, 39, 63, 63, 63], ![6, 6, 0, 30, 30, 30, 30, 46, 46, 63, 63, 60, 63, 46], ![18, 23, 30, 0, 23, 30, 23, 59, 63, 51, 51, 59, 63, 63], ![18, 23, 30, 23, 0, 30, 30, 50, 60, 52, 23, 60, 63, 30], ![16, 30, 30, 30, 30, 0, 30, 60, 60, 60, 63, 60, 60, 60], ![30, 23, 30, 23, 30, 30, 0, 63, 63, 63, 63, 63, 63, 63], ![40, 47, 46, 59, 50, 60, 63, 0, 46, 59, 63, 40, 63, 46], ![40, 47, 46, 63, 60, 60, 63, 46, 0, 60, 63, 60, 60, 60], ![16, 51, 63, 51, 52, 60, 63, 59, 60, 0, 51, 57, 57, 63], ![52, 39, 63, 51, 23, 63, 63, 63, 63, 51, 0, 63, 63, 63], ![40, 63, 60, 59, 60, 60, 63, 40, 60, 57, 63, 0, 60, 60], ![60, 63, 63, 63, 63, 60, 63, 63, 60, 57, 63, 60, 0, 63], ![60, 63, 46, 63, 30, 60, 63, 46, 60, 63, 63, 60, 63, 0]]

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

end PEqualNP.Outside.L_lib_7170

open PEqualNP.Outside.L_lib_7170 in
theorem PEqualNP.Outside.L_lib_7170 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3210401185 : Nat) + (1709388839 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
