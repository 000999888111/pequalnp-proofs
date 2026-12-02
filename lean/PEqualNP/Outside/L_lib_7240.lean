import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7240

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((734674240 : Nat) + (2794850267 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 14 → Nat := ![11, 12, 19, 22, 24, 29, 32, 35, 38, 42, 49, 50, 52, 63]
def missing : Fin 14 → Fin 14 → Nat := ![![0, 15, 3, 31, 26, 31, 43, 43, 47, 43, 59, 59, 62, 59], ![15, 0, 31, 30, 28, 28, 44, 47, 46, 46, 60, 62, 60, 62], ![3, 31, 0, 18, 26, 31, 51, 51, 54, 59, 51, 51, 54, 59], ![31, 30, 18, 0, 30, 31, 54, 54, 54, 62, 54, 54, 54, 62], ![26, 28, 26, 30, 0, 28, 56, 59, 62, 56, 56, 56, 60, 62], ![31, 28, 31, 31, 28, 0, 60, 59, 62, 62, 53, 62, 60, 31], ![43, 44, 51, 54, 56, 60, 0, 34, 34, 34, 48, 48, 48, 62], ![43, 47, 51, 54, 59, 59, 34, 0, 34, 43, 51, 51, 54, 59], ![47, 46, 54, 54, 62, 62, 34, 34, 0, 46, 54, 54, 54, 62], ![43, 46, 59, 62, 56, 62, 34, 43, 46, 0, 59, 34, 62, 62], ![59, 60, 51, 54, 56, 53, 48, 51, 54, 59, 0, 51, 53, 59], ![59, 62, 51, 54, 56, 62, 48, 51, 54, 34, 51, 0, 54, 62], ![62, 60, 54, 54, 60, 60, 48, 54, 54, 62, 53, 54, 0, 62], ![59, 62, 59, 62, 62, 31, 62, 59, 62, 62, 59, 62, 62, 0]]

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

end PEqualNP.Outside.L_lib_7240

open PEqualNP.Outside.L_lib_7240 in
theorem PEqualNP.Outside.L_lib_7240 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((734674240 : Nat) + (2794850267 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
