import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7014

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((1488531329 : Nat) + (2197422461 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 14 → Nat := ![7, 10, 13, 16, 21, 27, 30, 34, 37, 40, 51, 54, 57, 63]
def missing : Fin 14 → Fin 14 → Nat := ![![0, 15, 15, 22, 5, 31, 31, 39, 39, 47, 39, 39, 61, 47], ![15, 0, 15, 26, 31, 26, 26, 42, 47, 42, 59, 62, 59, 62], ![15, 15, 0, 29, 29, 31, 31, 47, 45, 45, 61, 62, 61, 61], ![22, 26, 29, 0, 17, 26, 26, 50, 48, 56, 50, 50, 56, 62], ![5, 31, 29, 17, 0, 31, 31, 50, 5, 61, 17, 22, 61, 61], ![31, 26, 31, 26, 31, 0, 31, 59, 61, 59, 59, 62, 59, 59], ![31, 26, 31, 26, 31, 31, 0, 62, 62, 62, 62, 62, 62, 62], ![39, 42, 47, 50, 50, 59, 62, 0, 39, 42, 50, 50, 59, 62], ![39, 47, 45, 48, 5, 61, 62, 39, 0, 45, 39, 39, 61, 61], ![47, 42, 45, 56, 61, 59, 62, 42, 45, 0, 59, 62, 56, 62], ![39, 59, 61, 50, 17, 59, 62, 50, 39, 59, 0, 50, 59, 59], ![39, 62, 62, 50, 22, 62, 62, 50, 39, 62, 50, 0, 62, 62], ![61, 59, 61, 56, 61, 59, 62, 59, 61, 56, 59, 62, 0, 61], ![47, 62, 61, 62, 61, 59, 62, 62, 61, 62, 59, 62, 61, 0]]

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

end PEqualNP.Outside.L_lib_7014

open PEqualNP.Outside.L_lib_7014 in
theorem PEqualNP.Outside.L_lib_7014 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1488531329 : Nat) + (2197422461 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
