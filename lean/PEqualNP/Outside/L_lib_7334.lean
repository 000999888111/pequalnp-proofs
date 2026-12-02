import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7334

def P5 (x : Fin 5 → ZMod 2) : ZMod 2 := x 0 + x 1 + x 2 + x 3 * x 4

def mom2 (y : ZMod 2) (S : Finset (Fin 5)) : (Fin 5 → ZMod 2) → ZMod 2 :=
  fun x => if P5 x = y then Finset.prod S (fun j : Fin 5 => x j) else (0 : ZMod 2)

def mom3 (y : ZMod 2) (S : Finset (Fin 5)) : (Fin 5 → ZMod 2) → ZMod 3 :=
  fun x => if P5 x = y then Finset.prod S (fun j : Fin 5 => if x j = (1 : ZMod 2) then (1 : ZMod 3) else (0 : ZMod 3)) else (0 : ZMod 3)

def T16 : Fin 16 → Finset (Fin 5) :=
  ![∅, {0}, {1}, {2}, {3}, {4}, {0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}]

def T13 : Fin 13 → Finset (Fin 5) :=
  ![∅, {0}, {1}, {2}, {3}, {4}, {0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}]

def TX : Fin 3 → Finset (Fin 5) := ![{2, 3}, {2, 4}, {3, 4}]

def pts (y : ZMod 2) : Fin 16 → Fin 5 → ZMod 2 :=
  if y = 0 then
    ![![0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1],
      ![0, 0, 0, 1, 0],
      ![0, 0, 1, 1, 1],
      ![0, 1, 0, 1, 1],
      ![0, 1, 1, 0, 0],
      ![0, 1, 1, 0, 1],
      ![0, 1, 1, 1, 0],
      ![1, 0, 0, 1, 1],
      ![1, 0, 1, 0, 0],
      ![1, 0, 1, 0, 1],
      ![1, 0, 1, 1, 0],
      ![1, 1, 0, 0, 0],
      ![1, 1, 0, 0, 1],
      ![1, 1, 0, 1, 0],
      ![1, 1, 1, 1, 1]]
  else
    ![![0, 0, 0, 1, 1],
      ![0, 0, 1, 0, 0],
      ![0, 0, 1, 0, 1],
      ![0, 0, 1, 1, 0],
      ![0, 1, 0, 0, 0],
      ![0, 1, 0, 0, 1],
      ![0, 1, 0, 1, 0],
      ![0, 1, 1, 1, 1],
      ![1, 0, 0, 0, 0],
      ![1, 0, 0, 0, 1],
      ![1, 0, 0, 1, 0],
      ![1, 0, 1, 1, 1],
      ![1, 1, 0, 1, 1],
      ![1, 1, 1, 0, 0],
      ![1, 1, 1, 0, 1],
      ![1, 1, 1, 1, 0]]

def E3 (y : ZMod 2) : Fin 16 → Fin 16 → ZMod 3 :=
  if y = 0 then
    ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1],
      ![1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1],
      ![1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0],
      ![1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0],
      ![1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1],
      ![1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0],
      ![1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0],
      ![1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0],
      ![1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0],
      ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]
  else
    ![![1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      ![1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
      ![1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      ![1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      ![1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1],
      ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      ![1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1],
      ![1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1],
      ![1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0],
      ![1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0],
      ![1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0]]

def B3 (y : ZMod 2) : Fin 16 → Fin 16 → ZMod 3 :=
  if y = 0 then
    ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![2, 2, 2, 2, 2, 1, 0, 0, 0, 0, 2, 2, 0, 2, 2, 2],
      ![2, 2, 2, 2, 0, 0, 2, 2, 2, 1, 0, 0, 0, 2, 2, 2],
      ![2, 2, 2, 0, 2, 0, 2, 2, 2, 0, 2, 2, 1, 0, 0, 2],
      ![2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 2, 2, 2, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 2, 2],
      ![1, 2, 2, 1, 2, 2, 1, 1, 1, 1, 2, 2, 2, 1, 1, 2],
      ![2, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 2, 1, 0, 2, 0],
      ![2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 2, 0, 1, 2, 0, 0],
      ![1, 2, 2, 1, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1, 1, 2],
      ![2, 0, 1, 0, 0, 1, 0, 2, 0, 2, 0, 1, 1, 0, 2, 0],
      ![2, 1, 0, 0, 0, 1, 2, 0, 0, 2, 1, 0, 1, 2, 0, 0],
      ![2, 0, 1, 0, 0, 1, 0, 2, 0, 1, 0, 2, 2, 0, 1, 0],
      ![2, 1, 0, 0, 0, 1, 2, 0, 0, 1, 2, 0, 2, 1, 0, 0],
      ![1, 2, 2, 1, 1, 1, 2, 2, 1, 1, 2, 2, 1, 2, 2, 1]]
  else
    ![![0, 0, 2, 2, 0, 2, 2, 2, 0, 2, 2, 2, 2, 1, 0, 0],
      ![0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 0, 0],
      ![0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 2, 0, 0],
      ![0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 2, 0, 0],
      ![0, 1, 0, 2, 1, 0, 2, 0, 1, 0, 2, 0, 0, 2, 0, 1],
      ![0, 1, 2, 0, 1, 2, 0, 0, 1, 2, 0, 0, 0, 2, 1, 0],
      ![2, 1, 2, 2, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 2],
      ![2, 2, 1, 1, 1, 2, 2, 1, 2, 1, 1, 2, 1, 1, 2, 2],
      ![0, 2, 0, 1, 2, 0, 1, 0, 1, 0, 2, 0, 0, 1, 0, 2],
      ![0, 2, 1, 0, 2, 1, 0, 0, 1, 2, 0, 0, 0, 1, 2, 0],
      ![2, 2, 1, 1, 2, 1, 1, 2, 1, 2, 2, 1, 1, 1, 2, 2],
      ![0, 2, 0, 1, 1, 0, 2, 0, 2, 0, 1, 0, 0, 1, 0, 2],
      ![0, 2, 1, 0, 1, 2, 0, 0, 2, 1, 0, 0, 0, 1, 2, 0],
      ![0, 1, 0, 2, 2, 0, 1, 0, 2, 0, 1, 0, 0, 1, 0, 2],
      ![0, 1, 2, 0, 2, 1, 0, 0, 2, 1, 0, 0, 0, 1, 2, 0],
      ![1, 1, 2, 2, 1, 2, 2, 1, 1, 2, 2, 1, 1, 1, 2, 2]]

def E2 (y : ZMod 2) : Fin 16 → Fin 13 → ZMod 2 :=
  if y = 0 then
    ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1],
      ![1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      ![1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1],
      ![1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0],
      ![1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0],
      ![1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0],
      ![1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0],
      ![1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      ![1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1],
      ![1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0],
      ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]
  else
    ![![1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1],
      ![1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0],
      ![1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1],
      ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0],
      ![1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0],
      ![1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0],
      ![1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1],
      ![1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0],
      ![1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1],
      ![1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0]]

def B2 (y : ZMod 2) : Fin 13 → Fin 16 → ZMod 2 :=
  if y = 0 then
    ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0],
      ![1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0],
      ![1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0],
      ![1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0],
      ![1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0],
      ![1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
  else
    ![![1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0],
      ![1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0],
      ![0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0],
      ![0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0],
      ![1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def C2 (y : ZMod 2) : Fin 3 → Fin 13 → ZMod 2 :=
  if y = 0 then
    ![![0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0],
      ![0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1],
      ![0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
  else
    ![![1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0],
      ![1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1],
      ![1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem cover : ∀ S : Finset (Fin 5), S.card ≤ 2 → ∃ i : Fin 16, T16 i = S := by decide +kernel

theorem cover2 : ∀ S : Finset (Fin 5), S.card ≤ 2 → (∃ i : Fin 13, T13 i = S) ∨ (∃ t : Fin 3, TX t = S) := by
  decide +kernel

theorem card16 : ∀ i, (T16 i).card ≤ 2 := by decide +kernel

theorem card13 : ∀ i, (T13 i).card ≤ 2 := by decide +kernel

theorem hE3 : ∀ y : ZMod 2, ∀ k : Fin 16, ∀ i : Fin 16, mom3 y (T16 i) (pts y k) = E3 y k i := by
  decide +kernel

theorem hB3 : ∀ y : ZMod 2, ∀ i j : Fin 16, ∑ k, B3 y i k * E3 y k j = if i = j then 1 else 0 := by
  decide +kernel

theorem hE2 : ∀ y : ZMod 2, ∀ k : Fin 16, ∀ j : Fin 13, mom2 y (T13 j) (pts y k) = E2 y k j := by
  decide +kernel

theorem hB2 : ∀ y : ZMod 2, ∀ i j : Fin 13, ∑ k, B2 y i k * E2 y k j = if i = j then 1 else 0 := by
  decide +kernel

theorem rel2 : ∀ y : ZMod 2, ∀ t : Fin 3, ∀ x : Fin 5 → ZMod 2,
    mom2 y (TX t) x = ∑ j : Fin 13, C2 y t j * mom2 y (T13 j) x := by
  decide +kernel

theorem linInd_of_leftInv {K X : Type*} [Field K] {n m : ℕ} (g : Fin n → X → K) (p : Fin m → X)
    (E : Fin m → Fin n → K) (B : Fin n → Fin m → K)
    (hE : ∀ k j, g j (p k) = E k j)
    (hB : ∀ i j, ∑ k, B i k * E k j = if i = j then 1 else 0) : LinearIndependent K g := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h1 : ∀ k, ∑ j, c j * E k j = 0 := by
    intro k
    have h := congrFun hc (p k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hE] at h
    exact h
  have h2 : ∑ j, (∑ k, B i k * E k j) * c j = c i := by
    simp [hB]
  rw [← h2]
  calc ∑ j, (∑ k, B i k * E k j) * c j = ∑ j, ∑ k, B i k * (c j * E k j) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        ring
    _ = ∑ k, B i k * ∑ j, c j * E k j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.mul_sum]
    _ = 0 := by simp [h1]

theorem linInd3 (y : ZMod 2) : LinearIndependent (ZMod 3) (fun i : Fin 16 => mom3 y (T16 i)) :=
  linInd_of_leftInv _ (pts y) (E3 y) (B3 y) (hE3 y) (hB3 y)

theorem linInd2 (y : ZMod 2) : LinearIndependent (ZMod 2) (fun j : Fin 13 => mom2 y (T13 j)) :=
  linInd_of_leftInv _ (pts y) (E2 y) (B2 y) (hE2 y) (hB2 y)

theorem span3_eq (y : ZMod 2) :
    Submodule.span (ZMod 3) {v : (Fin 5 → ZMod 2) → ZMod 3 | ∃ S : Finset (Fin 5), S.card ≤ 2 ∧ v = mom3 y S}
      = Submodule.span (ZMod 3) (Set.range (fun i : Fin 16 => mom3 y (T16 i))) := by
  congr 1
  ext v
  constructor
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨i, rfl⟩ := cover S hS
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨T16 i, card16 i, rfl⟩

theorem span2_eq (y : ZMod 2) :
    Submodule.span (ZMod 2) {v : (Fin 5 → ZMod 2) → ZMod 2 | ∃ S : Finset (Fin 5), S.card ≤ 2 ∧ v = mom2 y S}
      = Submodule.span (ZMod 2) (Set.range (fun j : Fin 13 => mom2 y (T13 j))) := by
  apply Submodule.span_eq_span
  · rintro v ⟨S, hS, rfl⟩
    rcases cover2 S hS with ⟨i, rfl⟩ | ⟨t, rfl⟩
    · exact Submodule.subset_span ⟨i, rfl⟩
    · have h : mom2 y (TX t) = ∑ j : Fin 13, C2 y t j • mom2 y (T13 j) := by
        funext x
        rw [rel2 y t x, Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul]
      rw [h]
      exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  · rintro v ⟨j, rfl⟩
    exact Submodule.subset_span ⟨T13 j, card13 j, rfl⟩

theorem part3 (y : ZMod 2) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      {v : (Fin 5 → ZMod 2) → ZMod 2 | ∃ S : Finset (Fin 5), S.card ≤ 2 ∧ v = mom2 y S}) = 13 ∧
    Module.finrank (ZMod 3) (Submodule.span (ZMod 3)
      {v : (Fin 5 → ZMod 2) → ZMod 3 | ∃ S : Finset (Fin 5), S.card ≤ 2 ∧ v = mom3 y S}) = 16 := by
  constructor
  · rw [span2_eq y, finrank_span_eq_card (linInd2 y), Fintype.card_fin]
  · rw [span3_eq y, finrank_span_eq_card (linInd3 y), Fintype.card_fin]

theorem part1 : ∃ M : Fin 3 → Fin 3 → ℤ,
    (∀ a : Fin 3, M a a = 0) ∧
    (∀ a : Fin 3, (Finset.univ : Finset (Fin 3)).sum (fun b : Fin 3 => M a b) = (if a = 0 then (1 : ℤ) else (0 : ℤ))) ∧
    (∀ b : Fin 3, (Finset.univ : Finset (Fin 3)).sum (fun a : Fin 3 => M a b) = (if b = 0 then (1 : ℤ) else (0 : ℤ))) :=
  ⟨![![0, 1, 0], ![0, 0, 0], ![1, -1, 0]], by decide +kernel⟩

def wt (y : ZMod 2) (x : Fin 5 → ZMod 2) : ℤ :=
  if y = 0 then (if x = ![0, 0, 0, 0, 0] then 1 else 0)
  else (if x = ![0, 0, 1, 0, 1] then 1 else if x = ![0, 1, 0, 1, 0] then 1
    else if x = ![0, 1, 1, 1, 1] then -1 else 0)

theorem part2 : ∀ y : ZMod 2, ∃ w : (Fin 5 → ZMod 2) → ℤ,
    (∀ x : Fin 5 → ZMod 2, P5 x ≠ y → w x = 0) ∧
    (Finset.univ : Finset (Fin 5 → ZMod 2)).sum w = 1 ∧
    (∀ j : Fin 5, (Finset.univ : Finset (Fin 5 → ZMod 2)).sum (fun x : Fin 5 → ZMod 2 =>
      w x * (if x j = (1 : ZMod 2) then (1 : ℤ) else (0 : ℤ))) = 0) := by
  intro y
  refine ⟨wt y, ?_⟩
  revert y
  decide +kernel

end PEqualNP.Outside.L_lib_7334

theorem PEqualNP.Outside.L_lib_7334 : (let P5 (x : Fin 5 → ZMod 2) : ZMod 2 := x 0 + x 1 + x 2 + x 3 * x 4
let mom2 (y : ZMod 2) (S : Finset (Fin 5)) : (Fin 5 → ZMod 2) → ZMod 2 :=
  fun x => if P5 x = y then Finset.prod S (fun j : Fin 5 => x j) else (0 : ZMod 2)
let mom3 (y : ZMod 2) (S : Finset (Fin 5)) : (Fin 5 → ZMod 2) → ZMod 3 :=
  fun x => if P5 x = y then Finset.prod S (fun j : Fin 5 => if x j = (1 : ZMod 2) then (1 : ZMod 3) else (0 : ZMod 3)) else (0 : ZMod 3)
let span2 (y : ZMod 2) : Submodule (ZMod 2) ((Fin 5 → ZMod 2) → ZMod 2) :=
  Submodule.span (ZMod 2) {v : (Fin 5 → ZMod 2) → ZMod 2 | ∃ S : Finset (Fin 5), S.card ≤ 2 ∧ v = mom2 y S}
let span3 (y : ZMod 2) : Submodule (ZMod 3) ((Fin 5 → ZMod 2) → ZMod 3) :=
  Submodule.span (ZMod 3) {v : (Fin 5 → ZMod 2) → ZMod 3 | ∃ S : Finset (Fin 5), S.card ≤ 2 ∧ v = mom3 y S}
(∃ M : Fin 3 → Fin 3 → ℤ,
  (∀ a : Fin 3, M a a = 0) ∧
  (∀ a : Fin 3, (Finset.univ : Finset (Fin 3)).sum (fun b : Fin 3 => M a b) = (if a = 0 then (1 : ℤ) else (0 : ℤ))) ∧
  (∀ b : Fin 3, (Finset.univ : Finset (Fin 3)).sum (fun a : Fin 3 => M a b) = (if b = 0 then (1 : ℤ) else (0 : ℤ)))) ∧
(∀ y : ZMod 2, ∃ w : (Fin 5 → ZMod 2) → ℤ,
  (∀ x : Fin 5 → ZMod 2, P5 x ≠ y → w x = 0) ∧
  (Finset.univ : Finset (Fin 5 → ZMod 2)).sum w = 1 ∧
  (∀ j : Fin 5, (Finset.univ : Finset (Fin 5 → ZMod 2)).sum (fun x : Fin 5 → ZMod 2 =>
    w x * (if x j = (1 : ZMod 2) then (1 : ℤ) else (0 : ℤ))) = 0)) ∧
(∀ y : ZMod 2, Module.finrank (ZMod 2) (span2 y) = 13 ∧ Module.finrank (ZMod 3) (span3 y) = 16)) := by
  intro P5 mom2 mom3 span2 span3
  exact ⟨PEqualNP.Outside.L_lib_7334.part1, PEqualNP.Outside.L_lib_7334.part2,
    PEqualNP.Outside.L_lib_7334.part3⟩
