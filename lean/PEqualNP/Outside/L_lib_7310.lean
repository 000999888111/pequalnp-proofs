import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7310

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((3805748543 : Nat) + (29175130 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 14 → Nat := ![2, 5, 12, 17, 29, 30, 33, 38, 43, 45, 50, 52, 55, 56]
def missing : Fin 14 → Fin 14 → Nat := ![![0, 7, 14, 19, 28, 26, 34, 34, 34, 47, 34, 54, 54, 58], ![7, 0, 13, 21, 21, 28, 37, 39, 47, 37, 54, 37, 39, 61], ![14, 13, 0, 28, 28, 28, 44, 46, 47, 44, 62, 60, 63, 60], ![19, 21, 28, 0, 21, 28, 49, 54, 59, 61, 49, 49, 49, 57], ![28, 21, 28, 21, 0, 28, 61, 63, 63, 61, 63, 61, 63, 61], ![26, 28, 28, 28, 28, 0, 63, 62, 63, 63, 62, 62, 63, 62], ![34, 37, 44, 49, 61, 63, 0, 39, 41, 41, 49, 49, 49, 57], ![34, 39, 46, 54, 63, 62, 39, 0, 47, 47, 54, 54, 54, 62], ![34, 47, 47, 59, 63, 63, 41, 47, 0, 47, 59, 63, 63, 59], ![47, 37, 44, 61, 61, 63, 41, 47, 47, 0, 63, 61, 63, 61], ![34, 54, 62, 49, 63, 62, 49, 54, 59, 63, 0, 54, 54, 58], ![54, 37, 60, 49, 61, 62, 49, 54, 63, 61, 54, 0, 54, 60], ![54, 39, 63, 49, 63, 63, 49, 54, 63, 63, 54, 54, 0, 63], ![58, 61, 60, 57, 61, 62, 57, 62, 59, 61, 58, 60, 63, 0]]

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

end PEqualNP.Outside.L_lib_7310

open PEqualNP.Outside.L_lib_7310 in
theorem PEqualNP.Outside.L_lib_7310 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3805748543 : Nat) + (29175130 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
