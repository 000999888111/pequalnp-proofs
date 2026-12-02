import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7094

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((2375371110 : Nat) + (1975792959 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 14 → Nat := ![2, 5, 8, 11, 14, 20, 26, 31, 35, 36, 42, 55, 61, 62]
def missing : Fin 14 → Fin 14 → Nat := ![![0, 7, 10, 10, 10, 22, 10, 30, 3, 38, 10, 51, 63, 46], ![7, 0, 13, 15, 15, 21, 30, 29, 39, 4, 47, 53, 53, 63], ![10, 13, 0, 10, 12, 28, 10, 30, 43, 12, 10, 63, 57, 46], ![10, 15, 10, 0, 15, 30, 10, 15, 43, 47, 43, 63, 63, 63], ![10, 15, 12, 15, 0, 30, 30, 30, 47, 46, 46, 63, 63, 46], ![22, 21, 28, 30, 30, 0, 30, 30, 53, 52, 52, 53, 53, 52], ![10, 30, 10, 10, 30, 30, 0, 30, 59, 52, 10, 63, 63, 30], ![30, 29, 30, 15, 30, 30, 30, 0, 63, 63, 63, 63, 63, 63], ![3, 39, 43, 43, 47, 53, 59, 63, 0, 39, 43, 51, 63, 63], ![38, 4, 12, 47, 46, 52, 52, 63, 39, 0, 46, 53, 53, 52], ![10, 47, 10, 43, 46, 52, 10, 63, 43, 46, 0, 63, 63, 46], ![51, 53, 63, 63, 63, 53, 63, 63, 51, 53, 63, 0, 63, 63], ![63, 53, 57, 63, 63, 53, 63, 63, 63, 53, 63, 63, 0, 63], ![46, 63, 46, 63, 46, 52, 30, 63, 63, 52, 46, 63, 63, 0]]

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

end PEqualNP.Outside.L_lib_7094

open PEqualNP.Outside.L_lib_7094 in
theorem PEqualNP.Outside.L_lib_7094 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2375371110 : Nat) + (1975792959 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
