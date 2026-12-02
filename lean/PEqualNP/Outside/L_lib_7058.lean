import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7058

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((2662955981 : Nat) + (3668420656 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 15 → Nat := ![2, 8, 14, 16, 19, 25, 26, 28, 36, 43, 45, 49, 50, 55, 62]
def missing : Fin 15 → Fin 15 → Nat := ![![0, 10, 10, 18, 18, 24, 18, 30, 38, 42, 46, 51, 34, 54, 58], ![10, 0, 10, 24, 24, 24, 24, 24, 44, 42, 44, 56, 58, 61, 58], ![10, 10, 0, 30, 30, 30, 30, 30, 46, 46, 46, 61, 58, 54, 46], ![18, 24, 30, 0, 18, 24, 24, 24, 52, 58, 61, 17, 18, 54, 58], ![18, 24, 30, 18, 0, 17, 18, 30, 54, 51, 61, 51, 51, 51, 58], ![24, 24, 30, 24, 17, 0, 24, 29, 61, 41, 61, 17, 58, 61, 61], ![18, 24, 30, 24, 18, 24, 0, 30, 58, 58, 61, 58, 58, 58, 58], ![30, 24, 30, 24, 30, 29, 30, 0, 52, 61, 61, 61, 58, 61, 30], ![38, 44, 46, 52, 54, 61, 58, 52, 0, 46, 44, 52, 54, 54, 54], ![42, 42, 46, 58, 51, 41, 58, 61, 46, 0, 41, 51, 58, 51, 58], ![46, 44, 46, 61, 61, 61, 61, 61, 44, 41, 0, 61, 61, 61, 61], ![51, 56, 61, 17, 51, 17, 58, 61, 52, 51, 61, 0, 51, 51, 61], ![34, 58, 58, 18, 51, 58, 58, 58, 54, 58, 61, 51, 0, 54, 58], ![54, 61, 54, 54, 51, 61, 58, 61, 54, 51, 61, 51, 54, 0, 54], ![58, 58, 46, 58, 58, 61, 58, 30, 54, 58, 61, 61, 58, 54, 0]]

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

end PEqualNP.Outside.L_lib_7058

open PEqualNP.Outside.L_lib_7058 in
theorem PEqualNP.Outside.L_lib_7058 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2662955981 : Nat) + (3668420656 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
