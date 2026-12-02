import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7102

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((1925953206 : Nat) + (2178530647 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 14 → Nat := ![4, 7, 16, 22, 25, 28, 33, 34, 43, 45, 51, 52, 56, 63]
def missing : Fin 14 → Fin 14 → Nat := ![![0, 6, 20, 20, 24, 20, 37, 6, 46, 37, 53, 20, 60, 62], ![6, 0, 21, 6, 31, 31, 39, 39, 39, 39, 39, 53, 62, 39], ![20, 21, 0, 20, 24, 24, 49, 50, 59, 61, 50, 20, 24, 62], ![20, 6, 20, 0, 31, 20, 53, 50, 62, 62, 50, 20, 62, 62], ![24, 31, 24, 31, 0, 24, 57, 59, 59, 61, 59, 61, 57, 61], ![20, 31, 24, 20, 24, 0, 61, 62, 62, 61, 62, 60, 60, 62], ![37, 39, 49, 53, 57, 61, 0, 35, 41, 41, 49, 53, 57, 61], ![6, 39, 50, 50, 59, 62, 35, 0, 35, 46, 50, 50, 58, 62], ![46, 39, 59, 62, 59, 62, 41, 35, 0, 41, 59, 62, 59, 59], ![37, 39, 61, 62, 61, 61, 41, 46, 41, 0, 61, 61, 61, 61], ![53, 39, 50, 50, 59, 62, 49, 50, 59, 61, 0, 53, 59, 59], ![20, 53, 20, 20, 61, 60, 53, 50, 62, 61, 53, 0, 60, 62], ![60, 62, 24, 62, 57, 60, 57, 58, 59, 61, 59, 60, 0, 62], ![62, 39, 62, 62, 61, 62, 61, 62, 59, 61, 59, 62, 62, 0]]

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

end PEqualNP.Outside.L_lib_7102

open PEqualNP.Outside.L_lib_7102 in
theorem PEqualNP.Outside.L_lib_7102 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1925953206 : Nat) + (2178530647 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
