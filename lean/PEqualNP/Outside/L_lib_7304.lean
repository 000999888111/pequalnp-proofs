import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7304

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((3251821434 : Nat) + (3164812159 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 14 → Nat := ![5, 11, 12, 17, 20, 24, 31, 35, 38, 41, 48, 53, 59, 60]
def missing : Fin 14 → Fin 14 → Nat := ![![0, 13, 13, 21, 21, 29, 29, 39, 39, 13, 52, 21, 57, 52], ![13, 0, 13, 27, 29, 27, 27, 43, 47, 43, 57, 57, 43, 62], ![13, 13, 0, 29, 28, 28, 29, 47, 46, 13, 56, 52, 62, 28], ![21, 27, 29, 0, 21, 25, 29, 51, 54, 57, 16, 21, 57, 57], ![21, 29, 28, 21, 0, 28, 29, 54, 54, 57, 52, 52, 62, 52], ![29, 27, 28, 25, 28, 0, 29, 57, 62, 57, 56, 57, 57, 56], ![29, 27, 29, 29, 29, 29, 0, 51, 62, 57, 62, 29, 27, 62], ![39, 43, 47, 51, 54, 57, 51, 0, 39, 43, 51, 51, 51, 62], ![39, 47, 46, 54, 54, 62, 62, 39, 0, 47, 54, 54, 62, 62], ![13, 43, 13, 57, 57, 57, 57, 43, 47, 0, 57, 57, 57, 57], ![52, 57, 56, 16, 52, 56, 62, 51, 54, 57, 0, 52, 57, 56], ![21, 57, 52, 21, 52, 57, 29, 51, 54, 57, 52, 0, 57, 52], ![57, 43, 62, 57, 62, 57, 27, 51, 62, 57, 57, 57, 0, 62], ![52, 62, 28, 57, 52, 56, 62, 62, 62, 57, 56, 52, 62, 0]]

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

end PEqualNP.Outside.L_lib_7304

open PEqualNP.Outside.L_lib_7304 in
theorem PEqualNP.Outside.L_lib_7304 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3251821434 : Nat) + (3164812159 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
