import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7258

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((2612564035 : Nat) + (265310909 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 15 → Nat := ![1, 6, 12, 15, 19, 21, 24, 32, 35, 37, 41, 46, 52, 55, 59]
def missing : Fin 15 → Fin 15 → Nat := ![![0, 7, 13, 13, 17, 17, 17, 33, 33, 33, 33, 47, 53, 53, 51], ![7, 0, 14, 14, 22, 22, 30, 38, 38, 38, 47, 38, 38, 38, 63], ![13, 14, 0, 14, 30, 29, 8, 40, 47, 45, 45, 14, 60, 63, 63], ![13, 14, 14, 0, 11, 29, 30, 47, 47, 47, 47, 47, 63, 63, 63], ![17, 22, 30, 11, 0, 17, 26, 51, 51, 53, 51, 63, 53, 51, 51], ![17, 22, 29, 29, 17, 0, 29, 53, 53, 53, 61, 63, 53, 53, 63], ![17, 30, 8, 30, 26, 29, 0, 48, 51, 61, 40, 62, 60, 63, 26], ![33, 38, 40, 47, 51, 53, 48, 0, 33, 33, 40, 42, 48, 53, 51], ![33, 38, 47, 47, 51, 53, 51, 33, 0, 33, 43, 47, 53, 51, 51], ![33, 38, 45, 47, 53, 53, 61, 33, 33, 0, 45, 47, 53, 53, 63], ![33, 47, 45, 47, 51, 61, 40, 40, 43, 45, 0, 47, 61, 63, 43], ![47, 38, 14, 47, 63, 63, 62, 42, 47, 47, 47, 0, 62, 63, 63], ![53, 38, 60, 63, 53, 53, 60, 48, 53, 53, 61, 62, 0, 53, 63], ![53, 38, 63, 63, 51, 53, 63, 53, 51, 53, 63, 63, 53, 0, 63], ![51, 63, 63, 63, 51, 63, 26, 51, 51, 63, 43, 63, 63, 63, 0]]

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

end PEqualNP.Outside.L_lib_7258

open PEqualNP.Outside.L_lib_7258 in
theorem PEqualNP.Outside.L_lib_7258 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2612564035 : Nat) + (265310909 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
