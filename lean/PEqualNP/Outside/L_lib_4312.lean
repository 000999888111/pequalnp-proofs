import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4312

def bt (k : Nat) (v : Bool) : ZMod k := if v then 1 else 0

def idx (x : Fin 7 → Bool) : Nat := ∑ i : Fin 7, if x i = true then 2 ^ (i : Nat) else 0

def R : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 7, 9, 11, 13, 15, 20, 25, 27, 33, 35, 41, 43, 48, 52, 56, 60, 67, 71, 75, 79, 84, 86, 92, 94, 100, 102, 107, 112, 114, 116, 118, 120, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))

theorem mem_self {n k : Nat} (R : Finset (Fin n → Bool)) (x : Fin n → Bool) (hx : x ∈ R) :
    ∃ c : (Fin n → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bt k (p i)) = bt k (x i) := by
  refine ⟨fun q => if q = x then 1 else 0, ?_, ?_⟩
  · rw [Finset.sum_ite_eq' R x (fun _ => (1 : ZMod k))]
    simp [hx]
  · intro i
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' R x (fun q => bt k (q i))]
    simp [hx]

theorem sum_char {n k : Nat} (R : Finset (Fin n → Bool)) (x : Fin n → Bool)
    (c : (Fin n → Bool) → ZMod k) (h1 : (∑ p ∈ R, c p) = 1)
    (hi : ∀ i, (∑ p ∈ R, c p * bt k (p i)) = bt k (x i))
    (w : Fin n → ZMod k) (t : ZMod k) (hw : ∀ p ∈ R, (∑ i, w i * bt k (p i)) = t) :
    (∑ i, w i * bt k (x i)) = t := by
  have e : (∑ i, w i * bt k (x i)) = ∑ p ∈ R, c p * ∑ i, w i * bt k (p i) := by
    calc (∑ i, w i * bt k (x i)) = ∑ i, w i * ∑ p ∈ R, c p * bt k (p i) := by
          refine Finset.sum_congr rfl (fun i _ => ?_); rw [hi i]
      _ = ∑ i, ∑ p ∈ R, c p * (w i * bt k (p i)) := by
          refine Finset.sum_congr rfl (fun i _ => ?_); rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun p _ => ?_); ring
      _ = ∑ p ∈ R, ∑ i, c p * (w i * bt k (p i)) := Finset.sum_comm
      _ = ∑ p ∈ R, c p * ∑ i, w i * bt k (p i) := by
          refine Finset.sum_congr rfl (fun p _ => ?_); rw [Finset.mul_sum]
  rw [e, Finset.sum_congr rfl (fun p hp => by rw [hw p hp]), ← Finset.sum_mul, h1, one_mul]

open Classical in
theorem not_eq {n k : Nat} (R : Finset (Fin n → Bool)) (x : Fin n → Bool) (hxR : x ∉ R)
    (c : (Fin n → Bool) → ZMod k) (h1 : (∑ p ∈ R, c p) = 1)
    (hi : ∀ i, (∑ p ∈ R, c p * bt k (p i)) = bt k (x i)) :
    @Finset.filter (Fin n → Bool)
      (fun x => ∃ c : (Fin n → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bt k (p i)) = bt k (x i))
      (fun x => Classical.propDecidable _) Finset.univ ≠ R := by
  intro h
  apply hxR
  rw [← h, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, c, h1, hi⟩

open Classical in
theorem eq_of_cert {n k : Nat} (R : Finset (Fin n → Bool)) (W : (Fin n → Bool) → Fin n → ZMod k)
    (T : (Fin n → Bool) → ZMod k)
    (hc : ∀ x, x ∉ R → (∀ p ∈ R, (∑ i, W x i * bt k (p i)) = T x) ∧ (∑ i, W x i * bt k (x i)) ≠ T x) :
    @Finset.filter (Fin n → Bool)
      (fun x => ∃ c : (Fin n → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bt k (p i)) = bt k (x i))
      (fun x => Classical.propDecidable _) Finset.univ = R := by
  apply Finset.ext
  intro x
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, c, h1, hi⟩
    by_contra hn
    exact (hc x hn).2 (sum_char R x c h1 hi (W x) (T x) (hc x hn).1)
  · intro hx
    exact ⟨Finset.mem_univ _, mem_self R x hx⟩

def X : Fin 7 → Bool := fun i => Nat.testBit 1 i
def CT : List Nat := [1, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def C : (Fin 7 → Bool) → ZMod 3 := fun p => ((CT.getD (idx p) 0 : Nat) : ZMod 3)

set_option maxRecDepth 100000 in
theorem X_out : X ∉ R := by decide +kernel
set_option maxRecDepth 100000 in
theorem C_sum : (∑ p ∈ R, C p) = 1 := by decide +kernel
set_option maxRecDepth 100000 in
theorem C_pt : ∀ i, (∑ p ∈ R, C p * bt 3 (p i)) = bt 3 (X i) := by decide +kernel

end PEqualNP.Outside.L_lib_4312

theorem PEqualNP.Outside.L_lib_4312 :
¬ (let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 7, 9, 11, 13, 15, 20, 25, 27, 33, 35, 41, 43, 48, 52, 56, 60, 67, 71, 75, 79, 84, 86, 92, 94, 100, 102, 107, 112, 114, 116, 118, 120, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 3 rel = rel) :=
  PEqualNP.Outside.L_lib_4312.not_eq PEqualNP.Outside.L_lib_4312.R PEqualNP.Outside.L_lib_4312.X PEqualNP.Outside.L_lib_4312.X_out PEqualNP.Outside.L_lib_4312.C PEqualNP.Outside.L_lib_4312.C_sum PEqualNP.Outside.L_lib_4312.C_pt
