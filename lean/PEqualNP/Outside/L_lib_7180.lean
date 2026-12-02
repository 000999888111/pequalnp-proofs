import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7180

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((3549054340 : Nat) + (4143705054 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 14 → Nat := ![7, 10, 19, 25, 28, 31, 33, 34, 36, 40, 45, 46, 53, 58]
def missing : Fin 14 → Fin 14 → Nat := ![![0, 15, 3, 29, 29, 15, 37, 6, 37, 44, 37, 15, 37, 59], ![15, 0, 27, 27, 26, 27, 42, 42, 44, 42, 44, 42, 59, 42], ![3, 27, 0, 27, 29, 27, 3, 50, 50, 59, 59, 59, 21, 59], ![29, 27, 27, 0, 29, 29, 9, 59, 56, 56, 29, 59, 29, 59], ![29, 26, 29, 29, 0, 29, 56, 56, 44, 56, 44, 44, 29, 56], ![15, 27, 27, 29, 29, 0, 59, 59, 44, 59, 29, 15, 29, 59], ![37, 42, 3, 9, 56, 59, 0, 32, 37, 32, 37, 44, 37, 59], ![6, 42, 50, 59, 56, 59, 32, 0, 32, 42, 44, 42, 50, 50], ![37, 44, 50, 56, 44, 44, 37, 32, 0, 44, 44, 44, 37, 56], ![44, 42, 59, 56, 56, 59, 32, 42, 44, 0, 44, 44, 56, 56], ![37, 44, 59, 29, 44, 29, 37, 44, 44, 44, 0, 44, 37, 59], ![15, 42, 59, 59, 44, 15, 44, 42, 44, 44, 44, 0, 44, 42], ![37, 59, 21, 29, 29, 29, 37, 50, 37, 56, 37, 44, 0, 59], ![59, 42, 59, 59, 56, 59, 59, 50, 56, 56, 59, 42, 59, 0]]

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

end PEqualNP.Outside.L_lib_7180

open PEqualNP.Outside.L_lib_7180 in
theorem PEqualNP.Outside.L_lib_7180 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3549054340 : Nat) + (4143705054 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
