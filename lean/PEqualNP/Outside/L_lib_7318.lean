import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7318

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((4189499044 : Nat) + (397531197 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 17 → Nat := ![7, 9, 10, 17, 18, 20, 24, 27, 30, 34, 37, 43, 46, 48, 55, 57, 58]
def missing : Fin 17 → Fin 17 → Nat := ![![0, 3, 14, 19, 22, 22, 26, 19, 22, 39, 39, 39, 39, 54, 39, 63, 63], ![3, 0, 8, 25, 26, 25, 25, 25, 26, 42, 45, 41, 45, 49, 63, 41, 59], ![14, 8, 0, 26, 26, 26, 26, 26, 26, 42, 45, 42, 42, 50, 63, 59, 42], ![19, 25, 26, 0, 19, 16, 25, 25, 26, 51, 49, 59, 63, 49, 51, 49, 59], ![22, 26, 26, 19, 0, 22, 26, 26, 26, 50, 54, 59, 62, 50, 54, 59, 50], ![22, 25, 26, 16, 22, 0, 16, 26, 22, 54, 4, 63, 62, 16, 54, 61, 62], ![26, 25, 26, 25, 26, 16, 0, 26, 26, 50, 61, 59, 62, 16, 63, 25, 26], ![19, 25, 26, 25, 26, 26, 26, 0, 26, 59, 63, 59, 63, 59, 63, 59, 59], ![22, 26, 26, 26, 26, 22, 26, 26, 0, 62, 63, 63, 62, 62, 63, 63, 62], ![39, 42, 42, 51, 50, 54, 50, 59, 62, 0, 39, 42, 42, 50, 54, 59, 50], ![39, 45, 45, 49, 54, 4, 61, 63, 63, 39, 0, 45, 45, 49, 39, 61, 63], ![39, 41, 42, 59, 59, 63, 59, 59, 63, 42, 45, 0, 42, 59, 63, 59, 59], ![39, 45, 42, 63, 62, 62, 62, 63, 62, 42, 45, 42, 0, 62, 63, 63, 62], ![54, 49, 50, 49, 50, 16, 16, 59, 62, 50, 49, 59, 62, 0, 54, 49, 50], ![39, 63, 63, 51, 54, 54, 63, 63, 63, 54, 39, 63, 63, 54, 0, 63, 63], ![63, 41, 59, 49, 59, 61, 25, 59, 63, 59, 61, 59, 63, 49, 63, 0, 59], ![63, 59, 42, 59, 50, 62, 26, 59, 62, 50, 63, 59, 62, 50, 63, 59, 0]]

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

end PEqualNP.Outside.L_lib_7318

open PEqualNP.Outside.L_lib_7318 in
theorem PEqualNP.Outside.L_lib_7318 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 16 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4189499044 : Nat) + (397531197 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
