import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7202

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((3192782500 : Nat) + (130997121 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 14 → Nat := ![5, 10, 16, 19, 22, 28, 31, 32, 41, 44, 47, 49, 55, 58]
def missing : Fin 14 → Fin 14 → Nat := ![![0, 8, 21, 23, 23, 21, 23, 37, 45, 45, 45, 53, 53, 63], ![8, 0, 24, 3, 30, 30, 30, 42, 42, 42, 42, 59, 63, 42], ![21, 24, 0, 17, 20, 24, 30, 48, 48, 60, 63, 48, 53, 48], ![23, 3, 17, 0, 23, 30, 23, 48, 59, 63, 63, 17, 23, 59], ![23, 30, 20, 23, 0, 30, 30, 52, 63, 62, 63, 53, 23, 62], ![21, 30, 24, 30, 30, 0, 30, 60, 61, 60, 63, 61, 63, 62], ![23, 30, 30, 23, 30, 30, 0, 63, 63, 63, 63, 63, 63, 63], ![37, 42, 48, 48, 52, 60, 63, 0, 33, 36, 45, 48, 53, 48], ![45, 42, 48, 59, 63, 61, 63, 33, 0, 45, 45, 33, 63, 59], ![45, 42, 60, 63, 62, 60, 63, 36, 45, 0, 45, 61, 63, 62], ![45, 42, 63, 63, 63, 63, 63, 45, 45, 45, 0, 63, 63, 63], ![53, 59, 48, 17, 53, 61, 63, 48, 33, 61, 63, 0, 53, 59], ![53, 63, 53, 23, 23, 63, 63, 53, 63, 63, 63, 53, 0, 63], ![63, 42, 48, 59, 62, 62, 63, 48, 59, 62, 63, 59, 63, 0]]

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

end PEqualNP.Outside.L_lib_7202

open PEqualNP.Outside.L_lib_7202 in
theorem PEqualNP.Outside.L_lib_7202 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3192782500 : Nat) + (130997121 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
