import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7168

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((798778107 : Nat) + (971601428 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 16 → Nat := ![1, 6, 18, 20, 23, 24, 29, 34, 36, 41, 46, 48, 53, 54, 59, 60]
def missing : Fin 16 → Fin 16 → Nat := ![![0, 2, 17, 21, 21, 17, 21, 35, 37, 33, 47, 49, 49, 52, 57, 57], ![2, 0, 22, 22, 22, 30, 31, 38, 38, 47, 38, 52, 52, 38, 63, 62], ![17, 22, 0, 22, 22, 16, 31, 50, 52, 58, 62, 50, 52, 50, 58, 62], ![21, 22, 22, 0, 22, 28, 28, 52, 52, 57, 62, 52, 52, 52, 63, 52], ![21, 22, 22, 22, 0, 31, 31, 50, 52, 63, 63, 52, 21, 22, 63, 63], ![17, 30, 16, 28, 31, 0, 28, 58, 52, 57, 62, 16, 57, 62, 58, 28], ![21, 31, 31, 28, 31, 28, 0, 63, 52, 57, 63, 57, 21, 63, 63, 28], ![35, 38, 50, 52, 50, 58, 63, 0, 38, 43, 38, 50, 52, 50, 58, 62], ![37, 38, 52, 52, 52, 52, 52, 38, 0, 40, 38, 52, 52, 52, 63, 52], ![33, 47, 58, 57, 63, 57, 57, 43, 40, 0, 47, 57, 57, 63, 57, 57], ![47, 38, 62, 62, 63, 62, 63, 38, 38, 47, 0, 62, 63, 62, 63, 62], ![49, 52, 50, 52, 52, 16, 57, 50, 52, 57, 62, 0, 52, 52, 58, 52], ![49, 52, 52, 52, 21, 57, 21, 52, 52, 57, 63, 52, 0, 52, 63, 52], ![52, 38, 50, 52, 22, 62, 63, 50, 52, 63, 62, 52, 52, 0, 63, 62], ![57, 63, 58, 63, 63, 58, 63, 58, 63, 57, 63, 58, 63, 63, 0, 63], ![57, 62, 62, 52, 63, 28, 28, 62, 52, 57, 62, 52, 52, 62, 63, 0]]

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

end PEqualNP.Outside.L_lib_7168

open PEqualNP.Outside.L_lib_7168 in
theorem PEqualNP.Outside.L_lib_7168 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((798778107 : Nat) + (971601428 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
