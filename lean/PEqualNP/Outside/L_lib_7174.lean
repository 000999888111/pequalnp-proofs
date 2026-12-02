import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7174

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((3771972329 : Nat) + (3356569565 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 14 → Nat := ![0, 5, 11, 12, 17, 20, 23, 29, 36, 39, 42, 45, 59, 62]
def missing : Fin 14 → Fin 14 → Nat := ![![0, 4, 10, 8, 1, 4, 21, 28, 4, 37, 10, 44, 58, 60], ![4, 0, 1, 4, 21, 21, 21, 21, 37, 37, 47, 37, 61, 61], ![10, 1, 0, 14, 27, 28, 27, 27, 47, 47, 10, 47, 27, 58], ![8, 4, 14, 0, 28, 28, 28, 28, 44, 47, 46, 44, 61, 60], ![1, 21, 27, 28, 0, 21, 21, 25, 53, 55, 58, 61, 57, 61], ![4, 21, 28, 28, 21, 0, 21, 28, 4, 55, 60, 61, 61, 60], ![21, 21, 27, 28, 21, 21, 0, 21, 55, 55, 58, 61, 55, 55], ![28, 21, 27, 28, 25, 28, 21, 0, 61, 61, 61, 61, 61, 61], ![4, 37, 47, 44, 53, 4, 55, 61, 0, 37, 46, 44, 61, 60], ![37, 37, 47, 47, 55, 55, 55, 61, 37, 0, 47, 47, 55, 55], ![10, 47, 10, 46, 58, 60, 58, 61, 46, 47, 0, 47, 58, 58], ![44, 37, 47, 44, 61, 61, 61, 61, 44, 47, 47, 0, 61, 61], ![58, 61, 27, 61, 57, 61, 55, 61, 61, 55, 58, 61, 0, 58], ![60, 61, 58, 60, 61, 60, 55, 61, 60, 55, 58, 61, 58, 0]]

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

end PEqualNP.Outside.L_lib_7174

open PEqualNP.Outside.L_lib_7174 in
theorem PEqualNP.Outside.L_lib_7174 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3771972329 : Nat) + (3356569565 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
