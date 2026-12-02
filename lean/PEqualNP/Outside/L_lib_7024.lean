import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7024

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((3599709549 : Nat) + (841590036 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 17 → Nat := ![0, 3, 5, 6, 12, 17, 23, 30, 34, 36, 40, 47, 48, 51, 53, 57, 60]
def missing : Fin 17 → Fin 17 → Nat := ![![0, 1, 4, 4, 4, 1, 22, 24, 32, 32, 32, 46, 32, 50, 52, 56, 56], ![1, 0, 7, 7, 15, 1, 7, 27, 35, 39, 43, 43, 50, 35, 55, 59, 63], ![4, 7, 0, 7, 4, 21, 21, 29, 39, 37, 44, 39, 52, 55, 37, 49, 52], ![4, 7, 7, 0, 14, 22, 22, 22, 38, 38, 46, 46, 54, 55, 55, 63, 62], ![4, 15, 4, 14, 0, 29, 29, 14, 46, 44, 44, 46, 56, 63, 52, 56, 44], ![1, 1, 21, 22, 29, 0, 21, 29, 50, 52, 56, 63, 49, 49, 49, 49, 56], ![22, 7, 21, 22, 29, 21, 0, 22, 55, 55, 63, 63, 55, 55, 55, 63, 63], ![24, 27, 29, 22, 14, 29, 22, 0, 62, 62, 62, 63, 62, 63, 63, 63, 62], ![32, 35, 39, 38, 46, 50, 55, 62, 0, 38, 32, 46, 50, 50, 55, 59, 62], ![32, 39, 37, 38, 44, 52, 55, 62, 38, 0, 44, 46, 52, 55, 52, 56, 52], ![32, 43, 44, 46, 44, 56, 63, 62, 32, 44, 0, 46, 56, 59, 56, 56, 56], ![46, 43, 39, 46, 46, 63, 63, 63, 46, 46, 46, 0, 63, 63, 63, 63, 63], ![32, 50, 52, 54, 56, 49, 55, 62, 50, 52, 56, 63, 0, 50, 52, 56, 56], ![50, 35, 55, 55, 63, 49, 55, 63, 50, 55, 59, 63, 50, 0, 55, 59, 63], ![52, 55, 37, 55, 52, 49, 55, 63, 55, 52, 56, 63, 52, 55, 0, 49, 52], ![56, 59, 49, 63, 56, 49, 63, 63, 59, 56, 56, 63, 56, 59, 49, 0, 56], ![56, 63, 52, 62, 44, 56, 63, 62, 62, 52, 56, 63, 56, 63, 52, 56, 0]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem inside : ∀ i : Fin 17, label (pt (positive i)) := by
  unfold label
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem apart : ∀ i j : Fin 17, i ≠ j →
    ¬label (pt (missing i j)) ∧ ∀ h : Fin 6, pt (missing i j) h = pt (positive i) h ∨ pt (missing i j) h = pt (positive j) h := by
  unfold label
  decide +kernel

end PEqualNP.Outside.L_lib_7024

open PEqualNP.Outside.L_lib_7024 in
theorem PEqualNP.Outside.L_lib_7024 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 16 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3599709549 : Nat) + (841590036 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro H
  obtain ⟨cov,hsize,heq⟩ := H
  change ∀ x, label x ↔ ∃ c ∈ cov, fits c x at heq
  have select (i : Fin 17) : ∃ c : ↥cov, fits c.val (pt (positive i)) := by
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
