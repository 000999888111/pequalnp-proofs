import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5086.B2

open Finset

def bitZ (k : Nat) (v : Bool) : ZMod k := if v then 1 else 0

def InHullG {n : Nat} (k : Nat) (R : Finset (Fin n → Bool)) (x : Fin n → Bool) : Prop :=
  ∃ c : (Fin n → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bitZ k (p i)) = bitZ k (x i)

noncomputable def hullG {n : Nat} (k : Nat) (R : Finset (Fin n → Bool)) : Finset (Fin n → Bool) :=
  @Finset.filter (Fin n → Bool) (fun x => InHullG k R x) (fun x => Classical.propDecidable (InHullG k R x))
    Finset.univ

theorem mem_hullG {n : Nat} (k : Nat) (R : Finset (Fin n → Bool)) (x : Fin n → Bool) :
    x ∈ hullG k R ↔ InHullG k R x := by
  classical
  unfold hullG
  exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

def dot {n : Nat} (k : Nat) (a : List (ZMod k)) (x : Fin n → Bool) : ZMod k :=
  ∑ i : Fin n, a.getD (i : Nat) 0 * bitZ k (x i)

def codeOf {n : Nat} (p : Fin n → Bool) : Nat := ∑ i : Fin n, if p i = true then 2 ^ (i : Nat) else 0

def cOf {n : Nat} (k : Nat) (cs : List (ZMod k)) (p : Fin n → Bool) : ZMod k := cs.getD (codeOf p) 0

def xOf (n : Nat) (code : Nat) : Fin n → Bool := fun i => code.testBit (i : Nat)

theorem exact_gen {n : Nat} (k : Nat) (R : Finset (Fin n → Bool)) (fs : List (List (ZMod k) × ZMod k))
    (hR : ∀ p ∈ R, ∀ f ∈ fs, dot k f.1 p = f.2)
    (hX : ∀ x : Fin n → Bool, x ∉ R → ∃ f ∈ fs, dot k f.1 x ≠ f.2) : hullG k R = R := by
  classical
  ext x
  rw [mem_hullG]
  unfold InHullG
  constructor
  · rintro ⟨c, h1, h2⟩
    by_contra hx
    obtain ⟨f, hf, hne⟩ := hX x hx
    apply hne
    unfold dot
    calc ∑ i : Fin n, f.1.getD (i : Nat) 0 * bitZ k (x i)
        = ∑ i : Fin n, f.1.getD (i : Nat) 0 * ∑ p ∈ R, c p * bitZ k (p i) :=
          Finset.sum_congr rfl (fun i _ => by rw [h2 i])
      _ = ∑ i : Fin n, ∑ p ∈ R, f.1.getD (i : Nat) 0 * (c p * bitZ k (p i)) := by
          simp only [Finset.mul_sum]
      _ = ∑ p ∈ R, ∑ i : Fin n, f.1.getD (i : Nat) 0 * (c p * bitZ k (p i)) := Finset.sum_comm
      _ = ∑ p ∈ R, c p * ∑ i : Fin n, f.1.getD (i : Nat) 0 * bitZ k (p i) := by
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = ∑ p ∈ R, c p * f.2 := Finset.sum_congr rfl (fun p hp => by
          have := hR p hp f hf
          unfold dot at this
          rw [this])
      _ = f.2 := by rw [← Finset.sum_mul, h1, one_mul]
  · intro hx
    refine ⟨fun p => if p = x then 1 else 0, ?_, ?_⟩
    · simp [Finset.sum_ite_eq', hx]
    · intro i
      simp [ite_mul, Finset.sum_ite_eq', hx]

theorem not_exact_gen {n : Nat} (k : Nat) (R : Finset (Fin n → Bool)) (x : Fin n → Bool) (hx : x ∉ R)
    (c : (Fin n → Bool) → ZMod k) (h1 : (∑ p ∈ R, c p) = 1)
    (h2 : ∀ i, (∑ p ∈ R, c p * bitZ k (p i)) = bitZ k (x i)) : ¬ hullG k R = R := by
  classical
  intro h
  have hm : x ∈ hullG k R := by
    rw [mem_hullG]
    exact ⟨c, h1, h2⟩
  rw [h] at hm
  exact hx hm

def relU : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 8, 9, 10, 11, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 36, 37, 38, 39, 42, 43, 46, 47, 52, 53, 54, 55, 61, 66, 72, 73, 74, 75, 80, 81, 84, 85, 88, 89, 90, 91, 100, 101, 102, 103, 104, 105, 106, 107, 110, 111, 116, 117, 118, 119, 121, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))

def csU : List (ZMod 4) := [3, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def xU : Fin 7 → Bool := xOf 7 3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hx_ok : xU ∉ relU := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1_ok : (∑ p ∈ relU, cOf 4 csU p) = 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2_ok : ∀ i : Fin 7, (∑ p ∈ relU, cOf 4 csU p * bitZ 4 (p i)) = bitZ 4 (xU i) := by
  decide +kernel

end PEqualNP.Outside.L_lib_5086.B2

open PEqualNP.Outside.L_lib_5086.B2 in
theorem PEqualNP.Outside.L_lib_5086 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 8, 9, 10, 11, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 36, 37, 38, 39, 42, 43, 46, 47, 52, 53, 54, 55, 61, 66, 72, 73, 74, 75, 80, 81, 84, 85, 88, 89, 90, 91, 100, 101, 102, 103, 104, 105, 106, 107, 110, 111, 116, 117, 118, 119, 121, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 4 rel)) := by
  exact fun h => not_exact_gen 4 relU xU hx_ok (cOf 4 csU) h1_ok h2_ok h.symm
