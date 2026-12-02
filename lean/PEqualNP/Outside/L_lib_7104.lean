import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7104

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((2663559199 : Nat) + (3681910606 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 15 → Nat := ![2, 4, 15, 17, 23, 26, 28, 33, 42, 45, 50, 53, 56, 59, 62]
def missing : Fin 15 → Fin 15 → Nat := ![![0, 6, 14, 19, 19, 18, 30, 32, 10, 47, 18, 55, 58, 58, 58], ![6, 0, 14, 21, 21, 30, 20, 37, 36, 37, 36, 37, 36, 61, 36], ![14, 14, 0, 29, 7, 30, 30, 47, 47, 47, 58, 61, 61, 47, 47], ![19, 21, 29, 0, 21, 24, 29, 49, 58, 61, 51, 49, 49, 51, 61], ![19, 21, 7, 21, 0, 30, 30, 55, 58, 61, 55, 55, 61, 55, 55], ![18, 30, 30, 24, 30, 0, 30, 58, 58, 61, 58, 61, 58, 58, 58], ![30, 20, 30, 29, 30, 30, 0, 61, 58, 61, 58, 61, 24, 61, 30], ![32, 37, 47, 49, 55, 58, 61, 0, 32, 37, 51, 49, 49, 51, 61], ![10, 36, 47, 58, 58, 58, 58, 32, 0, 47, 58, 61, 58, 58, 58], ![47, 37, 47, 61, 61, 61, 61, 37, 47, 0, 61, 61, 61, 61, 61], ![18, 36, 58, 51, 55, 58, 58, 51, 58, 61, 0, 55, 58, 58, 58], ![55, 37, 61, 49, 55, 61, 61, 49, 61, 61, 55, 0, 61, 61, 61], ![58, 36, 61, 49, 61, 58, 24, 49, 58, 61, 58, 61, 0, 58, 58], ![58, 61, 47, 51, 55, 58, 61, 51, 58, 61, 58, 61, 58, 0, 58], ![58, 36, 47, 61, 55, 58, 30, 61, 58, 61, 58, 61, 58, 58, 0]]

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

end PEqualNP.Outside.L_lib_7104

open PEqualNP.Outside.L_lib_7104 in
theorem PEqualNP.Outside.L_lib_7104 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2663559199 : Nat) + (3681910606 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
