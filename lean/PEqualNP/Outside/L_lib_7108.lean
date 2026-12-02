import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7108
def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
abbrev fits (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) :=
  ∀ i, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)
def label (x : Fin 6 → Bool) : Prop :=
  Nat.testBit ((2673749704 : Nat) + (1698595951 : Nat) * 4294967296) (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = true
def positive : Fin 33 → Nat := ![7, 7, 10, 11, 13, 13, 17, 22, 22, 25, 28, 28, 31, 31, 32, 32, 37, 37, 38, 38, 42, 47, 47, 50, 51, 52, 52, 56, 56, 61, 61, 62, 62]
def bucket (c : Fin 6 → Fin 3) : Finset (Fin 33) :=
  Finset.univ.filter (fun i => fits c (pt (positive i)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma all_positive : ∀ i : Fin 33, label (pt (positive i)) := by
  unfold label
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bycode : ∀ i : Fin 64, label (pt i.val) ↔ ((2673749704 : Nat) + (1698595951 : Nat) * 4294967296).testBit i.val = true := by
  unfold label
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bound_or_outside : ∀ c : Fin 6 → Fin 3, (bucket c).card ≤ 2 ∨
  ∃ i : Fin 64, ((2673749704 : Nat) + (1698595951 : Nat) * 4294967296).testBit i.val = false ∧ fits c (pt i.val) := by
  decide +kernel
end PEqualNP.Outside.L_lib_7108

open PEqualNP.Outside.L_lib_7108 in
theorem PEqualNP.Outside.L_lib_7108 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 16 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2673749704 : Nat) + (1698595951 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro h
  obtain ⟨cov,hk,eq⟩ := h
  change ∀ x, label x ↔ ∃ c ∈ cov, fits c x at eq
  have local_bound (c) (hc : c ∈ cov) : (bucket c).card ≤ 2 := by
    rcases bound_or_outside c with sz | ⟨i,ho,hi⟩
    · exact sz
    · have yes := (bycode i).mp ((eq _).mpr ⟨c,hc,hi⟩)
      rw [ho] at yes
      cases yes
  have all : (Finset.univ : Finset (Fin 33)) ⊆ cov.biUnion bucket := by
    intro i _
    obtain ⟨c,hc,hf⟩ := (eq _).mp (all_positive i)
    exact Finset.mem_biUnion.mpr ⟨c,hc,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩⟩
  have nle := Finset.card_le_card all
  have ub := Finset.card_biUnion_le_card_mul cov bucket 2 local_bound
  simp only [Finset.card_univ, Fintype.card_fin] at nle
  omega
