import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7126

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((3639190990 : Nat) + (2354031361 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 14 → Nat := ![1, 6, 10, 13, 16, 19, 21, 30, 32, 41, 49, 54, 58, 63]
def missing : Fin 14 → Fin 14 → Nat := ![![0, 5, 11, 9, 17, 17, 17, 29, 33, 33, 33, 55, 57, 61], ![5, 0, 14, 14, 20, 18, 20, 14, 38, 46, 55, 38, 62, 62], ![11, 14, 0, 14, 26, 26, 29, 26, 42, 42, 57, 62, 42, 62], ![9, 14, 14, 0, 29, 29, 29, 29, 44, 9, 61, 62, 62, 61], ![17, 20, 26, 29, 0, 18, 20, 26, 0, 57, 17, 52, 56, 62], ![17, 18, 26, 29, 18, 0, 17, 26, 35, 57, 17, 55, 26, 55], ![17, 20, 29, 29, 20, 17, 0, 29, 53, 61, 53, 55, 62, 61], ![29, 14, 26, 29, 26, 26, 29, 0, 62, 62, 62, 62, 62, 62], ![33, 38, 42, 44, 0, 35, 53, 62, 0, 33, 33, 52, 56, 62], ![33, 46, 42, 9, 57, 57, 61, 62, 33, 0, 57, 62, 57, 61], ![33, 55, 57, 61, 17, 17, 53, 62, 33, 57, 0, 55, 57, 61], ![55, 38, 62, 62, 52, 55, 55, 62, 52, 62, 55, 0, 62, 62], ![57, 62, 42, 62, 56, 26, 62, 62, 56, 57, 57, 62, 0, 62], ![61, 62, 62, 61, 62, 55, 61, 62, 62, 61, 61, 62, 62, 0]]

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

end PEqualNP.Outside.L_lib_7126

open PEqualNP.Outside.L_lib_7126 in
theorem PEqualNP.Outside.L_lib_7126 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3639190990 : Nat) + (2354031361 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
