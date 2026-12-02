import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7222

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((549661581 : Nat) + (2946812382 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 14 → Nat := ![2, 7, 9, 17, 22, 29, 33, 36, 40, 43, 46, 50, 53, 57]
def missing : Fin 14 → Fin 14 → Nat := ![![0, 6, 10, 19, 18, 31, 32, 32, 42, 42, 42, 18, 54, 51], ![6, 0, 15, 21, 6, 31, 37, 37, 45, 15, 15, 54, 37, 51], ![10, 15, 0, 25, 31, 25, 41, 45, 41, 41, 45, 51, 49, 41], ![19, 21, 25, 0, 21, 25, 49, 52, 49, 51, 62, 51, 49, 49], ![18, 6, 31, 21, 0, 31, 54, 54, 62, 62, 62, 54, 54, 62], ![31, 31, 25, 25, 31, 0, 49, 60, 60, 45, 62, 62, 21, 25], ![32, 37, 41, 49, 54, 49, 0, 37, 41, 41, 45, 51, 49, 49], ![32, 37, 45, 52, 54, 60, 37, 0, 44, 45, 44, 54, 52, 60], ![42, 45, 41, 49, 62, 60, 41, 44, 0, 42, 44, 48, 60, 41], ![42, 15, 41, 51, 62, 45, 41, 45, 42, 0, 42, 51, 51, 41], ![42, 15, 45, 62, 62, 62, 45, 44, 44, 42, 0, 62, 62, 62], ![18, 54, 51, 51, 54, 62, 51, 54, 48, 51, 62, 0, 54, 51], ![54, 37, 49, 49, 54, 21, 49, 52, 60, 51, 62, 54, 0, 49], ![51, 51, 41, 49, 62, 25, 49, 60, 41, 41, 62, 51, 49, 0]]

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

end PEqualNP.Outside.L_lib_7222

open PEqualNP.Outside.L_lib_7222 in
theorem PEqualNP.Outside.L_lib_7222 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((549661581 : Nat) + (2946812382 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
