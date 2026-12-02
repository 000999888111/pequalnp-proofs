import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7190

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((689253759 : Nat) + (2104429231 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 14 → Nat := ![5, 6, 10, 18, 20, 24, 27, 29, 39, 41, 51, 53, 54, 60]
def missing : Fin 14 → Fin 14 → Nat := ![![0, 7, 15, 23, 21, 28, 31, 21, 7, 45, 55, 21, 55, 52], ![7, 0, 14, 22, 22, 30, 31, 31, 38, 47, 55, 55, 38, 52], ![15, 14, 0, 26, 30, 26, 26, 31, 47, 42, 42, 63, 46, 46], ![23, 22, 26, 0, 22, 26, 26, 31, 55, 57, 19, 55, 22, 52], ![21, 22, 30, 22, 0, 28, 31, 28, 55, 57, 55, 52, 52, 52], ![28, 30, 26, 26, 28, 0, 26, 28, 63, 57, 57, 57, 52, 28], ![31, 31, 26, 26, 31, 26, 0, 31, 63, 57, 19, 63, 63, 63], ![21, 31, 31, 31, 28, 28, 31, 0, 63, 57, 63, 21, 63, 28], ![7, 38, 47, 55, 55, 63, 63, 63, 0, 47, 55, 55, 55, 63], ![45, 47, 42, 57, 57, 57, 57, 57, 47, 0, 57, 57, 63, 57], ![55, 55, 42, 19, 55, 57, 19, 63, 55, 57, 0, 55, 55, 63], ![21, 55, 63, 55, 52, 57, 63, 21, 55, 57, 55, 0, 55, 52], ![55, 38, 46, 22, 52, 52, 63, 63, 55, 63, 55, 55, 0, 52], ![52, 52, 46, 52, 52, 28, 63, 28, 63, 57, 63, 52, 52, 0]]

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

end PEqualNP.Outside.L_lib_7190

open PEqualNP.Outside.L_lib_7190 in
theorem PEqualNP.Outside.L_lib_7190 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((689253759 : Nat) + (2104429231 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
