import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7210

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((3151425183 : Nat) + (2173121755 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 14 → Nat := ![2, 14, 17, 22, 27, 28, 32, 35, 38, 42, 45, 50, 56, 63]
def missing : Fin 14 → Fin 14 → Nat := ![![0, 6, 19, 6, 26, 30, 34, 34, 34, 34, 47, 34, 58, 62], ![6, 0, 30, 30, 30, 30, 46, 47, 46, 46, 47, 62, 62, 62], ![19, 30, 0, 21, 19, 21, 16, 51, 54, 59, 61, 51, 57, 61], ![6, 30, 21, 0, 30, 30, 54, 54, 54, 62, 62, 54, 62, 62], ![26, 30, 19, 30, 0, 30, 59, 59, 62, 59, 61, 59, 59, 59], ![30, 30, 21, 30, 30, 0, 60, 62, 62, 62, 61, 62, 60, 62], ![34, 46, 16, 54, 59, 60, 0, 34, 34, 40, 41, 34, 40, 62], ![34, 47, 51, 54, 59, 62, 34, 0, 34, 43, 47, 51, 59, 59], ![34, 46, 54, 54, 62, 62, 34, 34, 0, 46, 47, 54, 62, 62], ![34, 46, 59, 62, 59, 62, 40, 43, 46, 0, 47, 58, 58, 62], ![47, 47, 61, 62, 61, 61, 41, 47, 47, 47, 0, 62, 61, 61], ![34, 62, 51, 54, 59, 62, 34, 51, 54, 58, 62, 0, 58, 62], ![58, 62, 57, 62, 59, 60, 40, 59, 62, 58, 61, 58, 0, 62], ![62, 62, 61, 62, 59, 62, 62, 59, 62, 62, 61, 62, 62, 0]]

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

end PEqualNP.Outside.L_lib_7210

open PEqualNP.Outside.L_lib_7210 in
theorem PEqualNP.Outside.L_lib_7210 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3151425183 : Nat) + (2173121755 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
