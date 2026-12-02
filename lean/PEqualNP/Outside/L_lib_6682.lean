import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6682

def S : Fin 15 → Fin 6 → Bool := (fun (a : Fin 15) (i : Fin 6) => Nat.testBit (([0, 3, 5, 9, 10, 15, 18, 20, 34, 36, 40, 48, 51, 54, 61] : List ℕ).getD a.val 0) i.val)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem key : ∀ cube : Fin 6 → Fin 3, (∀ x : Fin 6 → Bool, (∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) → Nat.testBit ((3174872873 : Nat) + (1783312884 : Nat) * 4294967296) (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = true) →
    ∀ a b : Fin 15, (∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if S a i then 1 else 0)) → (∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if S b i then 1 else 0)) → a = b := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ones : ∀ a : Fin 15, (fun x : Fin 6 → Bool => Nat.testBit ((3174872873 : Nat) + (1783312884 : Nat) * 4294967296) (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = true) (S a) := by
  decide +kernel

end PEqualNP.Outside.L_lib_6682

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_6682 :
  (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3174872873 : Nat) + (1783312884 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  dsimp only
  rintro ⟨cover, hc, h⟩
  choose g hg using fun a => (h (PEqualNP.Outside.L_lib_6682.S a)).mp (PEqualNP.Outside.L_lib_6682.ones a)
  have inj : Function.Injective g := fun a b e =>
    PEqualNP.Outside.L_lib_6682.key (g a) (fun x hx => (h x).mpr ⟨g a, (hg a).1, hx⟩) a b (hg a).2 (by rw [e]; exact (hg b).2)
  have le := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin 15))) (t := cover) g
    (fun a _ => (hg a).1) (inj.injOn)
  simp only [Finset.card_univ, Fintype.card_fin] at le
  omega
