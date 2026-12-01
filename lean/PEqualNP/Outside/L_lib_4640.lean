import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4640

def bit (k : Nat) (v : Bool) : ZMod k := if v then 1 else 0

def InHull (k : Nat) (R : Finset (Fin 5 → Bool)) (x : Fin 5 → Bool) : Prop :=
  ∃ c : (Fin 5 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)

def HullEq (k : Nat) (R : Finset (Fin 5 → Bool)) : Prop :=
  @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ = R

theorem hullEq_iff (k : Nat) (R : Finset (Fin 5 → Bool)) : HullEq k R ↔ ∀ x, InHull k R x ↔ x ∈ R := by
  unfold HullEq
  rw [Finset.ext_iff]
  refine forall_congr' (fun x => ?_)
  rw [@Finset.mem_filter _ _ (fun x => Classical.propDecidable (InHull k R x))]
  simp only [Finset.mem_univ, true_and]

def rel : Finset (Fin 5 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 28, 30} : Finset Nat) ↔ (0 : Nat) = 1))

def code (p : Fin 5 → Bool) : Nat := ∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0

def pt : Fin 5 → Bool := fun i => (1 : Nat).testBit i.val

def coef (p : Fin 5 → Bool) : ZMod 3 :=
  if code p = 0 then 1 else if code p = 16 then 2 else if code p = 17 then 1 else 0

theorem hull_ne (R : Finset (Fin 5 → Bool)) (x : Fin 5 → Bool) (c : (Fin 5 → Bool) → ZMod 3)
    (hx : x ∉ R) (h1 : (∑ p ∈ R, c p) = 1) (h2 : ∀ i, (∑ p ∈ R, c p * bit 3 (p i)) = bit 3 (x i)) :
    ¬ HullEq 3 R :=
  fun h => hx (((hullEq_iff 3 R).1 h x).1 ⟨c, h1, h2⟩)

set_option maxRecDepth 100000 in
theorem main : ¬ HullEq 3 rel :=
  hull_ne rel pt coef (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.L_lib_4640

theorem PEqualNP.Outside.L_lib_4640 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 5 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
  @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 5 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 28, 30} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 3 rel)) := by
  intro h
  exact PEqualNP.Outside.L_lib_4640.main (by
    unfold PEqualNP.Outside.L_lib_4640.HullEq
    exact h.symm)
