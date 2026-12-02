import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7050

def S : Fin 15 → Fin 6 → Bool := (fun (a : Fin 15) (i : Fin 6) => Nat.testBit (([0, 7, 10, 19, 22, 25, 31, 38, 40, 47, 50, 52, 55, 59, 62] : List ℕ).getD a.val 0) i.val)

theorem span (cube : Fin 6 → Fin 3) (x y z : Fin 6 → Bool) (hz : ∀ i, x i = y i → z i = x i)
    (hx : (∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) (hy : (∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if y i then 1 else 0))) : (∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if z i then 1 else 0)) := by
  intro i
  rcases hx i with h | h
  · exact Or.inl h
  · rcases hy i with h' | h'
    · exact Or.inl h'
    · right
      have e : x i = y i := by
        cases hxi : x i <;> cases hyi : y i <;> simp [hxi, hyi] at h h' <;> first | rfl | (rw [h] at h'; exact absurd h' (by decide))
      rw [hz i e]; exact h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem apart : ∀ a b : Fin 15, a ≠ b → ∃ z : Fin 6 → Bool, (∀ i, S a i = S b i → z i = S a i) ∧ Nat.testBit ((4064997007 : Nat) + (1284890960 : Nat) * 4294967296) (∑ i : Fin 6, if z i then 2 ^ (i : Nat) else 0) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ones : ∀ a : Fin 15, Nat.testBit ((4064997007 : Nat) + (1284890960 : Nat) * 4294967296) (∑ i : Fin 6, if (S a) i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_7050

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_7050 :
  (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4064997007 : Nat) + (1284890960 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  dsimp only
  rintro ⟨cover, hc, h⟩
  choose g hg using fun a => (h (PEqualNP.Outside.L_lib_7050.S a)).mp (PEqualNP.Outside.L_lib_7050.ones a)
  have inj : Function.Injective g := by
    intro a b e
    by_contra hne
    obtain ⟨z, hz, hf⟩ := PEqualNP.Outside.L_lib_7050.apart a b hne
    have hb := (hg b).2
    rw [← e] at hb
    have ht := (h z).mpr ⟨g a, (hg a).1, PEqualNP.Outside.L_lib_7050.span (g a) _ _ z hz (hg a).2 hb⟩
    rw [hf] at ht
    exact Bool.noConfusion ht
  have le := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin 15))) (t := cover) g
    (fun a _ => (hg a).1) (inj.injOn)
  simp only [Finset.card_univ, Fintype.card_fin] at le
  omega
