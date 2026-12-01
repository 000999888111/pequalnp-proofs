import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5257

open Finset in
theorem sep_not {n k : ℕ} (R : Finset (Fin n → Bool)) (x : Fin n → Bool) (u : ZMod k) (w : Fin n → ZMod k)
    (hR : ∀ p ∈ R, u + ∑ i, w i * (if p i = true then (1 : ZMod k) else 0) = 0)
    (hx : u + ∑ i, w i * (if x i = true then (1 : ZMod k) else 0) ≠ 0) :
    ¬ ∃ c : (Fin n → Bool) → ZMod k, (∑ p ∈ R, c p) = 1 ∧
        ∀ i, (∑ p ∈ R, c p * (if p i = true then (1 : ZMod k) else 0)) = (if x i = true then (1 : ZMod k) else 0) := by
  rintro ⟨c, h1, h2⟩
  apply hx
  have h0 : ∑ p ∈ R, c p * (u + ∑ i, w i * (if p i = true then (1 : ZMod k) else 0)) = 0 :=
    Finset.sum_eq_zero (fun p hp => by rw [hR p hp, mul_zero])
  refine Eq.trans ?_ h0
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  · rw [← Finset.sum_mul, h1, one_mul]
  · apply Finset.sum_congr rfl
    intro i _
    rw [← h2 i, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring

def REL : Finset (Fin 7 → Bool) := Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (0 : Nat) = 1))
def InH (R : Finset (Fin 7 → Bool)) (x : (Fin 7 → Bool)) : Prop := ∃ c : (Fin 7 → Bool) → ZMod 3, (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * (if p i = true then (1 : ZMod 3) else 0)) = (if x i = true then (1 : ZMod 3) else 0)
def eqs : List (ZMod 3 × (Fin 7 → ZMod 3)) := []
set_option maxRecDepth 100000 in
theorem vanish : ∀ e ∈ eqs, ∀ p ∈ REL, e.1 + ∑ i, e.2 i * (if p i = true then (1 : ZMod 3) else 0) = 0 := by decide +kernel
set_option maxRecDepth 100000 in
theorem cover : ∀ x : (Fin 7 → Bool), x ∉ REL → ∃ e ∈ eqs, e.1 + ∑ i, e.2 i * (if x i = true then (1 : ZMod 3) else 0) ≠ 0 := by decide +kernel
theorem main : (@Finset.filter (Fin 7 → Bool) (fun x => InH REL x) (fun x => Classical.propDecidable (InH REL x)) Finset.univ) = REL := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    by_contra hx
    obtain ⟨e, he, hne⟩ := cover x hx
    exact sep_not REL x e.1 e.2 (vanish e he) hne h
  · intro hx
    refine ⟨fun p => if p = x then 1 else 0, ?_, ?_⟩
    · rw [Finset.sum_ite_eq' REL x (fun _ => (1 : ZMod 3))]; simp [hx]
    · intro i
      simp only [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq' REL x (fun p => (if p i = true then (1 : ZMod 3) else 0))]; simp [hx]
end PEqualNP.Outside.L_lib_5257

theorem PEqualNP.Outside.L_lib_5257 : (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 3 rel) :=
  PEqualNP.Outside.L_lib_5257.main.symm
