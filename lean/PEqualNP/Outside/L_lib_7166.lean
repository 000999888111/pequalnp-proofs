import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7166

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((1903084326 : Nat) + (3834117496 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 16 → Nat := ![2, 5, 9, 15, 19, 22, 24, 29, 38, 40, 43, 45, 49, 50, 55, 62]
def missing : Fin 16 → Fin 16 → Nat := ![![0, 7, 11, 11, 3, 6, 26, 31, 34, 34, 34, 41, 51, 34, 54, 54], ![7, 0, 13, 13, 23, 23, 25, 13, 39, 41, 41, 13, 53, 54, 53, 60], ![11, 13, 0, 13, 27, 31, 25, 25, 41, 41, 41, 41, 57, 59, 59, 60], ![11, 13, 13, 0, 31, 31, 31, 31, 39, 41, 11, 13, 59, 59, 39, 31], ![3, 23, 27, 31, 0, 23, 27, 31, 54, 59, 59, 59, 51, 51, 51, 59], ![6, 23, 31, 31, 23, 0, 26, 31, 54, 60, 59, 60, 54, 54, 54, 54], ![26, 25, 25, 31, 27, 26, 0, 25, 60, 56, 59, 60, 57, 56, 60, 60], ![31, 13, 25, 31, 31, 31, 25, 0, 60, 60, 59, 13, 57, 60, 53, 60], ![34, 39, 41, 39, 54, 54, 60, 60, 0, 34, 39, 39, 54, 54, 54, 54], ![34, 41, 41, 41, 59, 60, 56, 60, 34, 0, 41, 41, 57, 56, 60, 60], ![34, 41, 41, 11, 59, 59, 59, 59, 39, 41, 0, 41, 59, 59, 59, 59], ![41, 13, 41, 13, 59, 60, 60, 13, 39, 41, 41, 0, 57, 60, 53, 60], ![51, 53, 57, 59, 51, 54, 57, 57, 54, 57, 59, 57, 0, 51, 53, 60], ![34, 54, 59, 59, 51, 54, 56, 60, 54, 56, 59, 60, 51, 0, 54, 54], ![54, 53, 59, 39, 51, 54, 60, 53, 54, 60, 59, 53, 53, 54, 0, 54], ![54, 60, 60, 31, 59, 54, 60, 60, 54, 60, 59, 60, 60, 54, 54, 0]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem inside : ∀ i : Fin 16, label (pt (positive i)) := by
  unfold label
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem apart : ∀ i j : Fin 16, i ≠ j →
    ¬label (pt (missing i j)) ∧ ∀ h : Fin 6, pt (missing i j) h = pt (positive i) h ∨ pt (missing i j) h = pt (positive j) h := by
  unfold label
  decide +kernel

end PEqualNP.Outside.L_lib_7166

open PEqualNP.Outside.L_lib_7166 in
theorem PEqualNP.Outside.L_lib_7166 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1903084326 : Nat) + (3834117496 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro H
  obtain ⟨cov,hsize,heq⟩ := H
  change ∀ x, label x ↔ ∃ c ∈ cov, fits c x at heq
  have select (i : Fin 16) : ∃ c : ↥cov, fits c.val (pt (positive i)) := by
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
