import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4396

def bit (k : Nat) (v : Bool) : ZMod k := if v then 1 else 0

def InHull {n : Nat} (k : Nat) (R : Finset (Fin n → Bool)) (x : Fin n → Bool) : Prop :=
  ∃ c : (Fin n → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)

noncomputable def hull {n : Nat} (k : Nat) (R : Finset (Fin n → Bool)) : Finset (Fin n → Bool) :=
  @Finset.filter (Fin n → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ

theorem mem_hull {n k : Nat} {R : Finset (Fin n → Bool)} {x : Fin n → Bool} :
    x ∈ hull k R ↔ InHull k R x := by
  unfold hull
  rw [@Finset.mem_filter _ _ (fun x => Classical.propDecidable (InHull k R x))]
  simp

theorem inHull_self {n k : Nat} {R : Finset (Fin n → Bool)} {x : Fin n → Bool} (hx : x ∈ R) :
    InHull k R x := by
  classical
  refine ⟨fun p => if p = x then 1 else 0, ?_, fun i => ?_⟩
  · rw [Finset.sum_eq_single x (fun p _ h => by simp [h]) (fun h => absurd hx h)]
    simp
  · rw [Finset.sum_eq_single x (fun p _ h => by simp [h]) (fun h => absurd hx h)]
    simp

theorem sep {n k : Nat} {R : Finset (Fin n → Bool)} (u : ZMod k) (w : Fin n → ZMod k)
    (h0 : ∀ p ∈ R, u + ∑ i, w i * bit k (p i) = 0) {x : Fin n → Bool} (hx : InHull k R x) :
    u + ∑ i, w i * bit k (x i) = 0 := by
  obtain ⟨c, h1, h2⟩ := hx
  have e1 : ∑ p ∈ R, u * c p = ∑ p ∈ R, c p * u := Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have e2 : ∑ i, ∑ p ∈ R, w i * (c p * bit k (p i)) = ∑ p ∈ R, ∑ i, c p * (w i * bit k (p i)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  have key : u + ∑ i, w i * bit k (x i) = ∑ p ∈ R, c p * (u + ∑ i, w i * bit k (p i)) := by
    calc u + ∑ i, w i * bit k (x i)
        = u * (∑ p ∈ R, c p) + ∑ i, w i * (∑ p ∈ R, c p * bit k (p i)) := by
          rw [h1, mul_one]
          simp only [h2]
      _ = ∑ p ∈ R, c p * (u + ∑ i, w i * bit k (p i)) := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          rw [e1, e2]
  rw [key]
  exact Finset.sum_eq_zero (fun p hp => by rw [h0 p hp, mul_zero])

theorem hull_eq {n k : Nat} (P : (Fin n → Bool) → Prop) [DecidablePred P]
    (L : List (ZMod k × (Fin n → ZMod k)))
    (hL : ∀ l ∈ L, ∀ p : Fin n → Bool, P p → l.1 + ∑ i, l.2 i * bit k (p i) = 0)
    (hc : ∀ x : Fin n → Bool, (∀ l ∈ L, l.1 + ∑ i, l.2 i * bit k (x i) = 0) → P x) :
    hull k (Finset.univ.filter P) = Finset.univ.filter P := by
  ext x
  rw [mem_hull, Finset.mem_filter]
  constructor
  · intro hx
    exact ⟨Finset.mem_univ _, hc x (fun l hl => sep l.1 l.2
      (fun p hp => hL l hl p (Finset.mem_filter.1 hp).2) hx)⟩
  · intro hx
    exact inHull_self (Finset.mem_filter.2 hx)

theorem hull_ne {n k : Nat} (R : Finset (Fin n → Bool)) (x : Fin n → Bool) (c : (Fin n → Bool) → ZMod k)
    (hx : x ∉ R) (h1 : (∑ p ∈ R, c p) = 1) (h2 : ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)) :
    ¬ hull k R = R := by
  intro h
  apply hx
  rw [← h]
  exact mem_hull.2 ⟨c, h1, h2⟩

def code {n : Nat} (p : Fin n → Bool) : Nat := ∑ i : Fin n, if p i = true then 2 ^ (i : Nat) else 0

set_option maxRecDepth 100000 in
theorem main0 : hull 2 (Finset.univ.filter (fun p : Fin 3 → Bool => (∑ i : Fin 3, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (1 : Nat) = 1)) = (Finset.univ.filter (fun p : Fin 3 → Bool => (∑ i : Fin 3, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (1 : Nat) = 1)) :=
  hull_eq _ [((1 : ZMod 2), (![0, 0, 0] : Fin 3 → ZMod 2))] (by decide +kernel) (by decide +kernel)

theorem main : (Finset.univ.filter (fun p : Fin 3 → Bool => (∑ i : Fin 3, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (1 : Nat) = 1)) = hull 2 (Finset.univ.filter (fun p : Fin 3 → Bool => (∑ i : Fin 3, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (1 : Nat) = 1)) := main0.symm

end PEqualNP.Outside.L_lib_4396

theorem PEqualNP.Outside.L_lib_4396 : (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 3 → Bool) → (Fin 3 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 3 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 3 → Bool) → Finset (Fin 3 → Bool) := fun k R =>
  @Finset.filter (Fin 3 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 3 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 3, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 2 rel) := by
  exact PEqualNP.Outside.L_lib_4396.main
