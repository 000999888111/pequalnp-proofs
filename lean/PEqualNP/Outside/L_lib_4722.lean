import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4722

def bit (k : Nat) (v : Bool) : ZMod k := if v then 1 else 0

def InHull {n : Nat} (k : Nat) (R : Finset (Fin n → Bool)) (x : Fin n → Bool) : Prop :=
  ∃ c : (Fin n → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)

noncomputable def hull {n : Nat} (k : Nat) (R : Finset (Fin n → Bool)) : Finset (Fin n → Bool) :=
  @Finset.filter (Fin n → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ

theorem mem_hull {n k : Nat} (R : Finset (Fin n → Bool)) (x : Fin n → Bool) : x ∈ hull k R ↔ InHull k R x := by
  unfold hull
  rw [@Finset.mem_filter _ _ (fun x => Classical.propDecidable (InHull k R x))]
  simp only [Finset.mem_univ, true_and]

theorem inHull_of_mem {n k : Nat} (R : Finset (Fin n → Bool)) (x : Fin n → Bool) (hx : x ∈ R) : InHull k R x := by
  refine ⟨fun p => if p = x then 1 else 0, ?_, fun i => ?_⟩
  · rw [Finset.sum_ite_eq' R x]; simp [hx]
  · simp only [ite_mul, one_mul, zero_mul]; rw [Finset.sum_ite_eq' R x]; simp [hx]

def aff {n k : Nat} (a : Fin n → ZMod k) (b : ZMod k) (p : Fin n → Bool) : ZMod k :=
  b + ∑ i, a i * bit k (p i)

theorem not_inHull {n k : Nat} (R : Finset (Fin n → Bool)) (x : Fin n → Bool) (a : Fin n → ZMod k) (b : ZMod k)
    (hR : ∀ p ∈ R, aff a b p = 0) (hx : aff a b x ≠ 0) : ¬ InHull k R x := by
  rintro ⟨c, h1, h2⟩
  apply hx
  have h0 : ∑ p ∈ R, c p * aff a b p = 0 := Finset.sum_eq_zero (fun p hp => by rw [hR p hp, mul_zero])
  rw [← h0]
  unfold aff
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← h2 i, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun p _ => by ring)

def code {n : Nat} (p : Fin n → Bool) : Nat := ∑ i : Fin n, if p i = true then 2 ^ (i : Nat) else 0

def rel : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 6, 8, 9, 10, 20, 22, 23, 40, 41, 43, 53, 54, 55, 57, 58, 59, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1))

def pt : Fin 6 → Bool := ![false, false, false, false, false, true]

def coef (p : Fin 6 → Bool) : ZMod 2 := if code p = 0 then 1 else if code p = 8 then 1 else if code p = 40 then 1 else 0

theorem pt_not_mem : pt ∉ rel := by decide +kernel

set_option maxRecDepth 100000 in
theorem pt_in : InHull 2 rel pt :=
  ⟨coef, by decide +kernel, by decide +kernel⟩

theorem main : ¬ (rel = hull 2 rel) := by
  intro h
  apply pt_not_mem
  have : pt ∈ hull 2 rel := (mem_hull rel pt).2 pt_in
  rw [h]; exact this

end PEqualNP.Outside.L_lib_4722

theorem PEqualNP.Outside.L_lib_4722 :
¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 6 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
  @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 6, 8, 9, 10, 20, 22, 23, 40, 41, 43, 53, 54, 55, 57, 58, 59, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 2 rel) :=
  PEqualNP.Outside.L_lib_4722.main
