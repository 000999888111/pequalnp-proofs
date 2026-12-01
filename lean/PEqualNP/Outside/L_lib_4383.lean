import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4383

def bit (k : Nat) (v : Bool) : ZMod k := if v then 1 else 0

def InHull (k : Nat) (R : Finset (Fin 5 → Bool)) (x : Fin 5 → Bool) : Prop :=
  ∃ c : (Fin 5 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)

def R : Finset (Fin 5 → Bool) :=
  Finset.univ.filter (fun p => (Finset.univ.filter (fun i => p i = true)).card ∈ ({1, 4} : Finset Nat))

theorem self_mem (m : Nat) (x : Fin 5 → Bool) (hx : x ∈ R) : InHull m R x := by
  refine ⟨fun p => if p = x then 1 else 0, ?_, ?_⟩
  · simp [Finset.sum_ite_eq', hx]
  · intro i
    simp [ite_mul, Finset.sum_ite_eq', hx]

theorem key3 : ∀ p ∈ R, ∑ i, bit 3 (p i) = 1 := by decide

theorem back3 : ∀ x : Fin 5 → Bool, ∑ i, bit 3 (x i) = 1 → x ∈ R := by decide

theorem part1 (m : Nat) (h : 3 ∣ m) (x : Fin 5 → Bool) (hx : InHull m R x) : x ∈ R := by
  obtain ⟨c, h1, h2⟩ := hx
  let φ := ZMod.castHom h (ZMod 3)
  have hb : ∀ v, φ (bit m v) = bit 3 v := by
    intro v; cases v <;> simp [bit]
  apply back3
  calc ∑ i, bit 3 (x i) = ∑ i, φ (bit m (x i)) := by simp only [hb]
    _ = ∑ i, ∑ p ∈ R, φ (c p) * bit 3 (p i) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← h2 i, map_sum]
        simp only [map_mul, hb]
    _ = ∑ p ∈ R, φ (c p) * ∑ i, bit 3 (p i) := by
        rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ = ∑ p ∈ R, φ (c p) := Finset.sum_congr rfl (fun p hp => by rw [key3 p hp, mul_one])
    _ = 1 := by rw [← map_sum, h1, map_one]

def e0 : Fin 5 → Bool := ![true, false, false, false, false]
def e1 : Fin 5 → Bool := ![false, true, false, false, false]
def e2 : Fin 5 → Bool := ![false, false, true, false, false]
def e3 : Fin 5 → Bool := ![false, false, false, true, false]
def e4 : Fin 5 → Bool := ![false, false, false, false, true]
def f0 : Fin 5 → Bool := ![false, true, true, true, true]
def f1 : Fin 5 → Bool := ![true, false, true, true, true]
def f2 : Fin 5 → Bool := ![true, true, false, true, true]
def f3 : Fin 5 → Bool := ![true, true, true, false, true]
def f4 : Fin 5 → Bool := ![true, true, true, true, false]

theorem R_eq : R = {e0, e1, e2, e3, e4, f0, f1, f2, f3, f4} := by decide

def coef {A : Type} [Ring A] (a : Fin 5 → A) (t : A) (p : Fin 5 → Bool) : A :=
  if p = e0 then a 0 else if p = e1 then a 1 - t else if p = e2 then a 2 - t else
  if p = e3 then a 3 - t else if p = e4 then a 4 - t else if p = f0 then t else 0

theorem part2 (m : Nat) (h : ¬ 3 ∣ m) (x : Fin 5 → Bool) : InHull m R x := by
  have hc : Nat.Coprime 3 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h
  let u : ZMod m := ((ZMod.unitOfCoprime 3 hc)⁻¹ : (ZMod m)ˣ)
  have hu : (3 : ZMod m) * u = 1 := by
    have := (ZMod.unitOfCoprime 3 hc).mul_inv
    rw [ZMod.coe_unitOfCoprime] at this
    exact_mod_cast this
  let a : Fin 5 → ZMod m := fun i => bit m (x i)
  let t : ZMod m := u * (∑ i, a i - 1)
  have ht : 3 * t = ∑ i, a i - 1 := by
    simp only [t, ← mul_assoc, hu, one_mul]
  refine ⟨coef a t, ?_, ?_⟩
  · rw [R_eq]
    simp [Finset.sum_insert, coef, e0, e1, e2, e3, e4, f0, f1, f2, f3, f4, Fin.sum_univ_five] at ht ⊢
    linear_combination (-1 : ZMod m) * ht
  · intro i
    rw [R_eq]
    fin_cases i <;>
      simp [Finset.sum_insert, coef, e0, e1, e2, e3, e4, f0, f1, f2, f3, f4, bit, a]

end PEqualNP.Outside.L_lib_4383

theorem PEqualNP.Outside.L_lib_4383 : (let weightRel : Finset Nat → Finset (Fin 5 → Bool) := fun W => Finset.univ.filter (fun p => (Finset.univ.filter (fun i => p i = true)).card ∈ W)
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 5 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
  @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
∀ m : Nat,
  (3 ∣ m → hull m (weightRel {1, 4}) = weightRel {1, 4}) ∧
  (¬ 3 ∣ m → hull m (weightRel {1, 4}) = Finset.univ)) := by
  intro weightRel bit InHull hull m
  refine ⟨fun h => ?_, fun h => ?_⟩
  · ext x
    show x ∈ @Finset.filter (Fin 5 → Bool) (fun x => PEqualNP.Outside.L_lib_4383.InHull m
        PEqualNP.Outside.L_lib_4383.R x) (fun x => Classical.propDecidable _) Finset.univ ↔
        x ∈ PEqualNP.Outside.L_lib_4383.R
    rw [@Finset.mem_filter _ _ (fun x => Classical.propDecidable (PEqualNP.Outside.L_lib_4383.InHull m PEqualNP.Outside.L_lib_4383.R x))]
    simp only [Finset.mem_univ, true_and]
    exact ⟨PEqualNP.Outside.L_lib_4383.part1 m h x, PEqualNP.Outside.L_lib_4383.self_mem m x⟩
  · ext x
    show x ∈ @Finset.filter (Fin 5 → Bool) (fun x => PEqualNP.Outside.L_lib_4383.InHull m
        PEqualNP.Outside.L_lib_4383.R x) (fun x => Classical.propDecidable _) Finset.univ ↔
        x ∈ Finset.univ
    rw [@Finset.mem_filter _ _ (fun x => Classical.propDecidable (PEqualNP.Outside.L_lib_4383.InHull m PEqualNP.Outside.L_lib_4383.R x))]
    simp only [Finset.mem_univ, true_and, iff_true]
    exact PEqualNP.Outside.L_lib_4383.part2 m h x
