import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7088

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((4205169113 : Nat) + (2135148892 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 14 → Nat := ![0, 7, 18, 21, 27, 30, 35, 36, 40, 47, 49, 54, 58, 61]
def missing : Fin 14 → Fin 14 → Nat := ![![0, 5, 2, 20, 26, 26, 33, 32, 32, 45, 33, 52, 50, 53], ![5, 0, 22, 5, 19, 22, 39, 39, 45, 39, 55, 55, 63, 63], ![2, 22, 0, 22, 26, 26, 51, 52, 50, 63, 51, 50, 50, 63], ![20, 5, 22, 0, 19, 22, 55, 53, 53, 63, 53, 55, 63, 53], ![26, 19, 26, 19, 0, 26, 51, 63, 42, 63, 51, 63, 26, 63], ![26, 22, 26, 22, 26, 0, 63, 52, 44, 63, 63, 22, 26, 63], ![33, 39, 51, 55, 51, 63, 0, 39, 42, 39, 51, 55, 51, 63], ![32, 39, 52, 53, 63, 52, 39, 0, 44, 45, 53, 52, 52, 53], ![32, 45, 50, 53, 42, 44, 42, 44, 0, 45, 41, 52, 42, 45], ![45, 39, 63, 63, 63, 63, 39, 45, 45, 0, 63, 63, 63, 63], ![33, 55, 51, 53, 51, 63, 51, 53, 41, 63, 0, 55, 51, 53], ![52, 55, 50, 55, 63, 22, 55, 52, 52, 63, 55, 0, 50, 63], ![50, 63, 50, 63, 26, 26, 51, 52, 42, 63, 51, 50, 0, 63], ![53, 63, 63, 53, 63, 63, 63, 53, 45, 63, 53, 63, 63, 0]]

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

end PEqualNP.Outside.L_lib_7088

open PEqualNP.Outside.L_lib_7088 in
theorem PEqualNP.Outside.L_lib_7088 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4205169113 : Nat) + (2135148892 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
