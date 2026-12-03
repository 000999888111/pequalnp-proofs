import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7538_aux

def cx (a : Fin 3) : ℤ := if a = 0 then 2 else -1
def cy (a : Fin 3) : ℤ := if a = 0 then 0 else if a = 1 then 1 else -1

lemma other_col : ∀ a c : Fin 3, a ≠ c → a = c + 1 ∨ a = c + 2 := by decide
lemma col_ne : ∀ c : Fin 3, c + 1 ≠ c + 2 := by decide

lemma pointwise : ∀ (c : Fin 3) (a b : ℤ),
    (2 * (a * cx (c + 1) + b * cx (c + 2)) + (a + b) * cx c) ^ 2 +
      3 * (2 * (a * cy (c + 1) + b * cy (c + 2)) + (a + b) * cy c) ^ 2 = 12 * (a - b) ^ 2 := by
  intro c
  fin_cases c <;> intro a b <;> simp [cx, cy] <;> ring

lemma split_sum {n : ℕ} (S : Finset (Fin n)) (colour : Fin n → Fin 3) (c : Fin 3)
    (hS : ∀ w ∈ S, colour w ≠ c) (F : Fin 3 → ℤ) :
    S.sum (fun w => F (colour w)) =
      ((S.filter (fun w => colour w = c + 1)).card : ℤ) * F (c + 1) +
      ((S.filter (fun w => colour w = c + 2)).card : ℤ) * F (c + 2) := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun w => colour w = c + 1)]
  have h2 : S.filter (fun w => ¬ colour w = c + 1) = S.filter (fun w => colour w = c + 2) := by
    ext w
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hw, hne⟩
      exact ⟨hw, (other_col _ _ (hS w hw)).resolve_left hne⟩
    · rintro ⟨hw, heq⟩
      refine ⟨hw, fun h => col_ne c ?_⟩
      rw [← h, heq]
  rw [h2]
  have e1 : (S.filter (fun w => colour w = c + 1)).sum (fun w => F (colour w)) =
      (S.filter (fun w => colour w = c + 1)).sum (fun _ => F (c + 1)) :=
    Finset.sum_congr rfl (fun w hw => by rw [(Finset.mem_filter.mp hw).2])
  have e2 : (S.filter (fun w => colour w = c + 2)).sum (fun w => F (colour w)) =
      (S.filter (fun w => colour w = c + 2)).sum (fun _ => F (c + 2)) :=
    Finset.sum_congr rfl (fun w hw => by rw [(Finset.mem_filter.mp hw).2])
  rw [e1, e2]
  simp [Finset.sum_const]

lemma card_split {n : ℕ} (S : Finset (Fin n)) (colour : Fin n → Fin 3) (c : Fin 3)
    (hS : ∀ w ∈ S, colour w ≠ c) :
    (S.card : ℤ) = ((S.filter (fun w => colour w = c + 1)).card : ℤ) +
      ((S.filter (fun w => colour w = c + 2)).card : ℤ) := by
  have := split_sum S colour c hS (fun _ => (1 : ℤ))
  simpa using this

lemma vertex {n : ℕ} (N : Finset (Fin n)) (colour : Fin n → Fin 3) (c : Fin 3)
    (hS : ∀ w ∈ N, colour w ≠ c) :
    N.sum (fun u => (2 * (N.erase u).sum (fun w => cx (colour w)) + ((N.card : ℤ) - 1) * cx c) ^ 2
        + 3 * (2 * (N.erase u).sum (fun w => cy (colour w)) + ((N.card : ℤ) - 1) * cy c) ^ 2)
      = 12 * (((N.card : ℤ) - 2) * (((N.filter (fun w => colour w = c + 1)).card : ℤ) -
          ((N.filter (fun w => colour w = c + 2)).card : ℤ)) ^ 2 + (N.card : ℤ)) := by
  set P : ℤ := ((N.filter (fun w => colour w = c + 1)).card : ℤ) with hP
  set M : ℤ := ((N.filter (fun w => colour w = c + 2)).card : ℤ) with hM
  have hd : (N.card : ℤ) = P + M := card_split N colour c hS
  let G : Fin 3 → ℤ := fun k => if k = c + 1 then 12 * (P - M - 1) ^ 2 else 12 * (P - M + 1) ^ 2
  have hterm : ∀ u ∈ N,
      (2 * (N.erase u).sum (fun w => cx (colour w)) + ((N.card : ℤ) - 1) * cx c) ^ 2
        + 3 * (2 * (N.erase u).sum (fun w => cy (colour w)) + ((N.card : ℤ) - 1) * cy c) ^ 2
        = G (colour u) := by
    intro u hu
    have hS' : ∀ w ∈ N.erase u, colour w ≠ c := fun w hw => hS w (Finset.mem_of_mem_erase hw)
    rw [split_sum _ colour c hS' cx, split_sum _ colour c hS' cy]
    have hcard : ((N.erase u).card : ℤ) = (N.card : ℤ) - 1 := by
      rw [Finset.card_erase_of_mem hu]
      have : 1 ≤ N.card := Finset.card_pos.mpr ⟨u, hu⟩
      push_cast [this]; ring
    have hsplit := card_split _ colour c hS'
    rw [hcard] at hsplit
    rw [hsplit, pointwise]
    rw [Finset.filter_erase, Finset.filter_erase]
    rcases other_col _ _ (hS u hu) with h | h
    · have hu1 : u ∈ N.filter (fun w => colour w = c + 1) := Finset.mem_filter.mpr ⟨hu, h⟩
      have hu2 : u ∉ N.filter (fun w => colour w = c + 2) := by
        intro hm; exact col_ne c (h ▸ (Finset.mem_filter.mp hm).2)
      rw [Finset.card_erase_of_mem hu1, Finset.erase_eq_of_notMem hu2]
      have : 1 ≤ (N.filter (fun w => colour w = c + 1)).card := Finset.card_pos.mpr ⟨u, hu1⟩
      simp only [G, h, ite_true]
      push_cast [this]; ring
    · have hu2 : u ∈ N.filter (fun w => colour w = c + 2) := Finset.mem_filter.mpr ⟨hu, h⟩
      have hu1 : u ∉ N.filter (fun w => colour w = c + 1) := by
        intro hm; exact col_ne c ((Finset.mem_filter.mp hm).2 ▸ h)
      rw [Finset.card_erase_of_mem hu2, Finset.erase_eq_of_notMem hu1]
      have : 1 ≤ (N.filter (fun w => colour w = c + 2)).card := Finset.card_pos.mpr ⟨u, hu2⟩
      have hne : ¬ (c + 2 = c + 1) := fun e => col_ne c e.symm
      simp only [G, h, hne, ite_false]
      push_cast [this]; ring
  rw [Finset.sum_congr rfl hterm, split_sum N colour c hS G]
  have hne : ¬ (c + 2 = c + 1) := fun e => col_ne c e.symm
  simp only [G, hne, ite_true, ite_false]
  rw [hd]; ring

end PEqualNP.Outside.L_lib_7538_aux

open PEqualNP.Outside.L_lib_7538_aux in
theorem PEqualNP.Outside.L_lib_7538 : (∀ (n : ℕ) (N : Fin n → Finset (Fin n)) (colour : Fin n → Fin 3),
  (∀ v, v ∉ N v) →
  (∀ v w, w ∈ N v ↔ v ∈ N w) →
  (∀ v w, w ∈ N v → colour w ≠ colour v) →
  let x : Fin n → ℤ := fun v => if colour v = 0 then (2 : ℤ) else (-1 : ℤ);
  let y : Fin n → ℤ := fun v =>
    if colour v = 0 then (0 : ℤ) else if colour v = 1 then (1 : ℤ) else (-1 : ℤ);
  let nbOp : (Fin n → ℤ) → Fin n → Fin n → ℤ := fun f u v =>
    2 * ((N v).erase u).sum f + (((N v).card : ℤ) - 1) * f v;
  let imbalance : Fin n → ℤ := fun v =>
    (((N v).filter (fun w => colour w = colour v + 1)).card : ℤ) -
    (((N v).filter (fun w => colour w = colour v + 2)).card : ℤ);
  let nbEnergy : ℤ := (Finset.univ : Finset (Fin n)).sum (fun v =>
    (N v).sum (fun u => (nbOp x u v) ^ 2 + 3 * (nbOp y u v) ^ 2));
  let degSum : ℤ := (Finset.univ : Finset (Fin n)).sum (fun v => ((N v).card : ℤ));
  nbEnergy = 12 * (Finset.univ : Finset (Fin n)).sum (fun v =>
      (((N v).card : ℤ) - 2) * (imbalance v) ^ 2 + ((N v).card : ℤ)) ∧
    ((∀ v, 2 ≤ (N v).card) → 12 * degSum ≤ nbEnergy)) := by
  intro n N colour _ _ h3 x y nbOp imbalance nbEnergy degSum
  have key : ∀ v, (N v).sum (fun u => (nbOp x u v) ^ 2 + 3 * (nbOp y u v) ^ 2) =
      12 * ((((N v).card : ℤ) - 2) * (imbalance v) ^ 2 + ((N v).card : ℤ)) := fun v =>
    vertex (N v) colour (colour v) (fun w hw => h3 v w hw)
  have hE : nbEnergy = 12 * (Finset.univ : Finset (Fin n)).sum (fun v =>
      (((N v).card : ℤ) - 2) * (imbalance v) ^ 2 + ((N v).card : ℤ)) := by
    show (Finset.univ : Finset (Fin n)).sum (fun v =>
      (N v).sum (fun u => (nbOp x u v) ^ 2 + 3 * (nbOp y u v) ^ 2)) = _
    rw [Finset.sum_congr rfl (fun v _ => key v), Finset.mul_sum]
  refine ⟨hE, fun hdeg => ?_⟩
  rw [hE]
  show 12 * (Finset.univ : Finset (Fin n)).sum (fun v => ((N v).card : ℤ)) ≤ _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  have h2 : (2 : ℤ) ≤ ((N v).card : ℤ) := by exact_mod_cast hdeg v
  nlinarith [sq_nonneg (imbalance v)]
