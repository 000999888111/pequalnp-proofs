import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7134

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((2637971316 : Nat) + (1483164907 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 14 → Nat := ![2, 13, 19, 20, 24, 31, 32, 35, 38, 42, 50, 53, 59, 60]
def missing : Fin 14 → Fin 14 → Nat := ![![0, 15, 3, 22, 16, 30, 34, 34, 34, 34, 34, 55, 58, 58], ![15, 0, 29, 29, 29, 29, 45, 47, 47, 47, 63, 61, 63, 61], ![3, 29, 0, 23, 25, 23, 51, 51, 55, 58, 51, 55, 51, 63], ![22, 29, 23, 0, 16, 30, 52, 55, 52, 58, 52, 52, 63, 52], ![16, 29, 25, 16, 0, 30, 56, 58, 58, 58, 58, 61, 58, 56], ![30, 29, 23, 30, 30, 0, 63, 63, 63, 63, 63, 63, 63, 63], ![34, 45, 51, 52, 56, 63, 0, 34, 36, 40, 34, 52, 58, 56], ![34, 47, 51, 55, 58, 63, 34, 0, 34, 34, 51, 55, 51, 63], ![34, 47, 55, 52, 58, 63, 36, 34, 0, 34, 34, 55, 63, 52], ![34, 47, 58, 58, 58, 63, 40, 34, 34, 0, 58, 63, 58, 58], ![34, 63, 51, 52, 58, 63, 34, 51, 34, 58, 0, 55, 58, 58], ![55, 61, 55, 52, 61, 63, 52, 55, 55, 63, 55, 0, 63, 61], ![58, 63, 51, 63, 58, 63, 58, 51, 63, 58, 58, 63, 0, 63], ![58, 61, 63, 52, 56, 63, 56, 63, 52, 58, 58, 61, 63, 0]]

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

end PEqualNP.Outside.L_lib_7134

open PEqualNP.Outside.L_lib_7134 in
theorem PEqualNP.Outside.L_lib_7134 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2637971316 : Nat) + (1483164907 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
