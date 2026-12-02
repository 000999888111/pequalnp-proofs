import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7098

def code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0

def onT (x : Fin 6 → Bool) : Prop := Nat.testBit ((1945804641 : Nat) + (3784452793 : Nat) * 4294967296) (code x) = true

instance (x : Fin 6 → Bool) : Decidable (onT x) := by unfold onT; infer_instance

def inCube (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)

instance (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Decidable (inCube cube x) := by
  unfold inCube; infer_instance

def ofCode (c : ℕ) : Fin 6 → Bool := fun i => c.testBit i.val

def ptCodes : List ℕ := [0, 5, 6, 10, 12, 15, 19, 20, 25, 35, 36, 41, 49, 55, 56, 61, 62]

def witCodes : List (List ℕ) := [[0, 1, 2, 2, 4, 1, 1, 4, 1, 1, 4, 1, 1, 1, 16, 1, 2], [1, 0, 4, 1, 4, 7, 1, 4, 1, 1, 4, 1, 1, 7, 1, 13, 4], [2, 4, 0, 2, 4, 7, 2, 4, 1, 2, 4, 1, 1, 7, 2, 4, 14], [2, 1, 2, 0, 14, 14, 2, 2, 26, 2, 2, 40, 1, 2, 26, 13, 14], [4, 4, 4, 14, 0, 13, 1, 4, 13, 1, 4, 13, 1, 4, 40, 13, 14], [1, 7, 7, 14, 13, 0, 3, 4, 13, 3, 4, 13, 1, 7, 13, 13, 14], [1, 1, 2, 2, 1, 3, 0, 16, 27, 3, 1, 1, 51, 51, 16, 27, 18], [4, 4, 4, 2, 4, 4, 16, 0, 16, 1, 4, 1, 16, 53, 16, 53, 54], [1, 1, 1, 26, 13, 13, 27, 16, 0, 1, 1, 57, 57, 27, 57, 57, 26], [1, 1, 2, 2, 1, 3, 3, 1, 1, 0, 33, 33, 33, 51, 33, 33, 34], [4, 4, 4, 2, 4, 4, 1, 4, 1, 33, 0, 33, 33, 38, 40, 44, 38], [1, 1, 1, 40, 13, 13, 1, 1, 57, 33, 33, 0, 33, 33, 40, 57, 40], [1, 1, 1, 1, 1, 1, 51, 16, 57, 33, 33, 33, 0, 51, 48, 53, 48], [1, 7, 7, 2, 4, 7, 51, 53, 27, 51, 38, 33, 51, 0, 48, 53, 54], [16, 1, 2, 26, 40, 13, 16, 16, 57, 33, 40, 40, 48, 48, 0, 57, 58], [1, 13, 4, 13, 13, 13, 27, 53, 57, 33, 44, 57, 53, 53, 57, 0, 60], [2, 4, 14, 14, 14, 14, 18, 54, 26, 34, 38, 40, 48, 54, 58, 60, 0]]

def pt (k : Fin 17) : Fin 6 → Bool := ofCode (ptCodes.getD k.val 0)

def wit (k k' : Fin 17) : Fin 6 → Bool := ofCode ((witCodes.getD k.val []).getD k'.val 0)

set_option maxRecDepth 1000000 in
theorem ptOn : ∀ k : Fin 17, onT (pt k) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem witOff : ∀ k k' : Fin 17, k ≠ k' → ¬ onT (wit k k') := by decide +kernel

set_option maxRecDepth 1000000 in
theorem witIn : ∀ (cube : Fin 6 → Fin 3) (k k' : Fin 17), k ≠ k' →
    inCube cube (pt k) → inCube cube (pt k') → inCube cube (wit k k') := by decide +kernel

theorem lower (cover : Finset (Fin 6 → Fin 3)) (hcard : cover.card ≤ 16)
    (hcov : ∀ x : Fin 6 → Bool, onT x ↔ ∃ cube ∈ cover, inCube cube x) : False := by
  have hex : ∀ k : Fin 17, ∃ cube ∈ cover, inCube cube (pt k) := fun k => (hcov (pt k)).mp (ptOn k)
  choose f hf using hex
  have hinj : ∀ k k' : Fin 17, f k = f k' → k = k' := by
    intro k k' h
    by_contra hne
    have h1 : inCube (f k) (pt k') := by rw [h]; exact (hf k').2
    have h2 := witIn (f k) k k' hne (hf k).2 h1
    exact witOff k k' hne ((hcov (wit k k')).mpr ⟨f k, (hf k).1, h2⟩)
  have hle : (Finset.univ : Finset (Fin 17)).card ≤ cover.card :=
    Finset.card_le_card_of_injOn f (fun k _ => (hf k).1) (fun a _ b _ h => hinj a b h)
  rw [Finset.card_univ, Fintype.card_fin] at hle
  omega

end PEqualNP.Outside.L_lib_7098

theorem PEqualNP.Outside.L_lib_7098 :
  (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 16 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1945804641 : Nat) + (3784452793 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro h
  obtain ⟨cover, hcard, hcov⟩ := h
  exact PEqualNP.Outside.L_lib_7098.lower cover hcard hcov
