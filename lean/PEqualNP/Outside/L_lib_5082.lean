import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5082

def bit (k : Nat) (v : Bool) : ZMod k := if v then 1 else 0

def InHull {n : Nat} (k : Nat) (R : Finset (Fin n → Bool)) (x : Fin n → Bool) : Prop :=
  ∃ c : (Fin n → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)

def HullEq {n : Nat} (k : Nat) (R : Finset (Fin n → Bool)) : Prop :=
  R = @Finset.filter (Fin n → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ

theorem hullEq_iff {n k : Nat} (R : Finset (Fin n → Bool)) : HullEq k R ↔ ∀ x, InHull k R x ↔ x ∈ R := by
  unfold HullEq
  rw [eq_comm, Finset.ext_iff]
  refine forall_congr' (fun x => ?_)
  rw [@Finset.mem_filter _ _ (fun x => Classical.propDecidable (InHull k R x))]
  simp only [Finset.mem_univ, true_and]

def rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 8, 9, 10, 11, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 36, 37, 38, 39, 42, 43, 46, 47, 52, 53, 54, 55, 61, 66, 72, 73, 74, 75, 80, 81, 84, 85, 88, 89, 90, 91, 100, 101, 102, 103, 104, 105, 106, 107, 110, 111, 116, 117, 118, 119, 121, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))

def code {n : Nat} (p : Fin n → Bool) : Nat := ∑ i : Fin n, if p i = true then 2 ^ (i : Nat) else 0

theorem hull_ne {n k : Nat} (R : Finset (Fin n → Bool)) (x : Fin n → Bool) (c : (Fin n → Bool) → ZMod k)
    (hx : x ∉ R) (h1 : (∑ p ∈ R, c p) = 1) (h2 : ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)) :
    ¬ HullEq k R :=
  fun h => hx (((hullEq_iff R).1 h x).1 ⟨c, h1, h2⟩)

def pt : Fin 7 → Bool := ![true, true, false, false, false, false, false]

def coef (p : Fin 7 → Bool) : ZMod 2 :=
  if code p = 0 then 1 else if code p = 1 then 1 else if code p = 2 then 1 else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem main : ¬ HullEq 2 rel :=
  hull_ne rel pt coef (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.L_lib_5082

theorem PEqualNP.Outside.L_lib_5082 :
¬ (
  let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
    ∃ c : (Fin 7 → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
    @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  let rel : Finset (Fin 7 → Bool) :=
    Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 8, 9, 10, 11, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 36, 37, 38, 39, 42, 43, 46, 47, 52, 53, 54, 55, 61, 66, 72, 73, 74, 75, 80, 81, 84, 85, 88, 89, 90, 91, 100, 101, 102, 103, 104, 105, 106, 107, 110, 111, 116, 117, 118, 119, 121, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
  rel = hull 2 rel
) :=
  PEqualNP.Outside.L_lib_5082.main
