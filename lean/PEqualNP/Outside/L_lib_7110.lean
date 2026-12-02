import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7110

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((4120866188 : Nat) + (3267298669 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 15 → Nat := ![7, 8, 11, 13, 14, 17, 28, 32, 35, 37, 38, 52, 55, 57, 62]
def missing : Fin 15 → Fin 15 → Nat := ![![0, 15, 15, 15, 15, 21, 22, 39, 39, 39, 39, 54, 39, 61, 54], ![15, 0, 9, 12, 12, 25, 12, 0, 43, 45, 46, 60, 61, 56, 60], ![15, 9, 0, 15, 15, 27, 27, 43, 43, 47, 47, 61, 59, 59, 59], ![15, 12, 15, 0, 15, 25, 12, 45, 47, 45, 47, 61, 61, 61, 61], ![15, 12, 15, 15, 0, 27, 12, 46, 47, 47, 46, 60, 54, 61, 46], ![21, 25, 27, 25, 27, 0, 25, 33, 33, 33, 54, 21, 21, 25, 61], ![22, 12, 27, 12, 12, 25, 0, 60, 61, 61, 60, 60, 61, 61, 60], ![39, 0, 43, 45, 46, 33, 60, 0, 33, 36, 36, 36, 54, 56, 60], ![39, 43, 43, 47, 47, 33, 61, 33, 0, 39, 39, 54, 39, 59, 59], ![39, 45, 47, 45, 47, 33, 61, 36, 39, 0, 39, 36, 39, 61, 61], ![39, 46, 47, 47, 46, 54, 60, 36, 39, 39, 0, 54, 54, 61, 54], ![54, 60, 61, 61, 60, 21, 60, 36, 54, 36, 54, 0, 54, 61, 60], ![39, 61, 59, 61, 54, 21, 61, 54, 39, 39, 54, 54, 0, 61, 54], ![61, 56, 59, 61, 61, 25, 61, 56, 59, 61, 61, 61, 61, 0, 61], ![54, 60, 59, 61, 46, 61, 60, 60, 59, 61, 54, 60, 54, 61, 0]]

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

end PEqualNP.Outside.L_lib_7110

open PEqualNP.Outside.L_lib_7110 in
theorem PEqualNP.Outside.L_lib_7110 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4120866188 : Nat) + (3267298669 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
