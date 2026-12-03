import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4543

def seps : List (ZMod 3 × (Fin 5 → ZMod 3)) := [(1, ![0, 0, 0, 0, 0])]

def val (s : ZMod 3 × (Fin 5 → ZMod 3)) (p : Fin 5 → Bool) : ZMod 3 :=
  s.1 + ∑ i, s.2 i * (if p i then 1 else 0)

def rel : Finset (Fin 5 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (1 : Nat) = 1))

set_option maxRecDepth 100000 in
theorem zero : ∀ p ∈ rel, ∀ s ∈ seps, val s p = 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem sep : ∀ x : Fin 5 → Bool, (∀ s ∈ seps, val s x = 0) → x ∈ rel := by decide +kernel

theorem comb (x : Fin 5 → Bool) (c : (Fin 5 → Bool) → ZMod 3) (h1 : (∑ p ∈ rel, c p) = 1)
    (h2 : ∀ i, (∑ p ∈ rel, c p * (if p i then 1 else 0)) = if x i then 1 else 0) : x ∈ rel := by
  apply sep
  intro s hs
  have h0 : ∑ p ∈ rel, c p * val s p = 0 :=
    Finset.sum_eq_zero (fun p hp => by rw [zero p hp s hs, mul_zero])
  have h3 : ∑ p ∈ rel, c p * val s p = val s x := by
    unfold val
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [← Finset.sum_mul, h1, one_mul, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← h2 i, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  rw [← h3, h0]

theorem self (x : Fin 5 → Bool) (hx : x ∈ rel) : ∃ c : (Fin 5 → Bool) → ZMod 3,
    (∑ p ∈ rel, c p) = 1 ∧ ∀ i, (∑ p ∈ rel, c p * (if p i then 1 else 0)) = if x i then 1 else 0 := by
  refine ⟨fun p => if p = x then 1 else 0, ?_, fun i => ?_⟩
  · rw [Finset.sum_eq_single x (fun p _ hp => if_neg hp) (fun h => absurd hx h)]
    exact if_pos rfl
  · rw [Finset.sum_eq_single x (fun p _ hp => by
      show (if p = x then (1 : ZMod 3) else 0) * _ = 0
      rw [if_neg hp, zero_mul]) (fun h => absurd hx h)]
    show (if x = x then (1 : ZMod 3) else 0) * _ = _
    rw [if_pos rfl, one_mul]

end PEqualNP.Outside.L_lib_4543

theorem PEqualNP.Outside.L_lib_4543 :
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 5 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
  @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 5 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 3 rel := by
  intro bit InHull hull rel
  apply Finset.ext
  intro x
  constructor
  · intro h
    exact (@Finset.mem_filter _ _ (_) _ _).mpr ⟨Finset.mem_univ _, PEqualNP.Outside.L_lib_4543.self x h⟩
  · intro h
    obtain ⟨c, h1, h2⟩ := ((@Finset.mem_filter _ _ (_) _ _).mp h).2
    exact PEqualNP.Outside.L_lib_4543.comb x c h1 h2
