import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7106

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((3720763490 : Nat) + (3019430373 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 15 → Nat := ![5, 6, 12, 17, 18, 23, 24, 27, 34, 39, 40, 43, 51, 52, 57]
def missing : Fin 15 → Fin 15 → Nat := ![![0, 7, 13, 21, 21, 21, 29, 29, 36, 7, 45, 45, 49, 36, 49], ![7, 0, 4, 21, 2, 7, 20, 19, 2, 7, 42, 42, 50, 36, 62], ![13, 4, 0, 29, 20, 29, 8, 29, 42, 45, 8, 45, 62, 36, 45], ![21, 21, 29, 0, 19, 21, 25, 25, 50, 49, 49, 59, 49, 49, 49], ![21, 2, 20, 19, 0, 19, 16, 19, 50, 50, 58, 59, 50, 50, 59], ![21, 7, 29, 21, 19, 0, 29, 19, 50, 7, 62, 59, 19, 21, 59], ![29, 20, 8, 25, 16, 29, 0, 25, 58, 62, 8, 59, 59, 48, 25], ![29, 19, 29, 25, 19, 19, 25, 0, 59, 59, 59, 59, 59, 62, 59], ![36, 2, 42, 50, 50, 50, 58, 59, 0, 35, 42, 42, 50, 50, 59], ![7, 7, 45, 49, 50, 7, 62, 59, 35, 0, 45, 35, 35, 36, 59], ![45, 42, 8, 49, 58, 62, 8, 59, 42, 45, 0, 42, 59, 48, 41], ![45, 42, 45, 59, 59, 59, 59, 59, 42, 35, 42, 0, 59, 62, 59], ![49, 50, 62, 49, 50, 19, 59, 59, 50, 35, 59, 59, 0, 50, 59], ![36, 36, 36, 49, 50, 21, 48, 62, 50, 36, 48, 62, 50, 0, 49], ![49, 62, 45, 49, 59, 59, 25, 59, 59, 59, 41, 59, 59, 49, 0]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem inside : ∀ i : Fin 15, label (pt (positive i)) := by
  unfold label
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem apart : ∀ i j : Fin 15, i ≠ j →
    ¬label (pt (missing i j)) ∧ ∀ h : Fin 6, pt (missing i j) h = pt (positive i) h ∨ pt (missing i j) h = pt (positive j) h := by
  unfold label
  decide +kernel

end PEqualNP.Outside.L_lib_7106

open PEqualNP.Outside.L_lib_7106 in
theorem PEqualNP.Outside.L_lib_7106 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3720763490 : Nat) + (3019430373 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro H
  obtain ⟨cov,hsize,heq⟩ := H
  change ∀ x, label x ↔ ∃ c ∈ cov, fits c x at heq
  have select (i : Fin 15) : ∃ c : ↥cov, fits c.val (pt (positive i)) := by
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
