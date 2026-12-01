import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5200

abbrev V := Fin 7 → Bool
abbrev Z := ZMod 4
def bit (b : Bool) : Z := if b then 1 else 0
def pt (m : Nat) (i : Fin 7) : Bool := m.testBit i.val
def code (p : V) : Nat := ∑ i : Fin 7, if p i = true then 2 ^ i.val else 0
def excluded : Finset Nat := {1, 5, 15, 17, 21, 25, 29, 33, 37, 39, 42, 48, 49, 53, 55, 58, 61, 66, 69, 72, 74, 78, 79, 85, 88, 90, 94, 98, 102, 106, 110, 112, 122, 126}
def rel : Finset V := Finset.univ.filter (fun p => code p ∈ excluded ↔ (0 : Nat) = 1)
def inside (x : V) : Prop := ∃ c : V → Z, (∑ p ∈ rel, c p) = 1 ∧ ∀ i, (∑ p ∈ rel, c p * bit (p i)) = bit (x i)
theorem member (m : Nat) (h : code (pt m) ∉ excluded) : pt m ∈ rel := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_,?_⟩
  · intro e; exact (h e).elim
  · intro e; exact (Nat.zero_ne_one e).elim
theorem absent : pt 1 ∉ rel := by
  intro h
  exact Nat.zero_ne_one ((Finset.mem_filter.mp h).2.mp (by decide))
def delta (m : Nat) (a : Z) (p : V) := if p = pt m then a else 0
theorem sumDelta (m : Nat) (hm : pt m ∈ rel) (a : Z) (F : V → Z) :
    (∑ p ∈ rel, delta m a p * F p) = a * F (pt m) := by
  rw [Finset.sum_eq_single (pt m)]
  · simp [delta]
  · intro p _ h; simp [delta,h]
  · intro h; exact (h hm).elim
def total (x : V) : Z := (bit (x 0)) + (bit (x 1) - bit (x 0)) + (bit (x 2)) + (bit (x 3)) + (bit (x 4)) + (bit (x 5)) + (bit (x 6))
def coef (x p : V) : Z := delta 0 (1 - total x) p + delta 3 (bit (x 0)) p + delta 2 (bit (x 1) - bit (x 0)) p + delta 4 (bit (x 2)) p + delta 8 (bit (x 3)) p + delta 16 (bit (x 4)) p + delta 32 (bit (x 5)) p + delta 64 (bit (x 6)) p
theorem moment (x : V) (F : V → Z) : (∑ p ∈ rel, coef x p * F p) =
    (1 - total x) * F (pt 0) + (bit (x 0)) * F (pt 3) + (bit (x 1) - bit (x 0)) * F (pt 2) + (bit (x 2)) * F (pt 4) + (bit (x 3)) * F (pt 8) + (bit (x 4)) * F (pt 16) + (bit (x 5)) * F (pt 32) + (bit (x 6)) * F (pt 64) := by
  simp only [coef,add_mul,Finset.sum_add_distrib]
  rw [sumDelta 0 (member 0 (by decide)), sumDelta 3 (member 3 (by decide)), sumDelta 2 (member 2 (by decide)), sumDelta 4 (member 4 (by decide)), sumDelta 8 (member 8 (by decide)), sumDelta 16 (member 16 (by decide)), sumDelta 32 (member 32 (by decide)), sumDelta 64 (member 64 (by decide))]
theorem sumOne (x : V) : (∑ p ∈ rel, coef x p) = 1 := by
  have h := moment x (fun _ => (1 : Z))
  simp only [mul_one] at h
  rw [h]
  unfold total
  ring
theorem coords (x : V) (i : Fin 7) : (∑ p ∈ rel, coef x p * bit (p i)) = bit (x i) := by
  rw [moment x (fun p => bit (p i))]
  fin_cases i
  · change (1 - total x) * 0 + (bit (x 0)) * 1 + (bit (x 1) - bit (x 0)) * 0 + (bit (x 2)) * 0 + (bit (x 3)) * 0 + (bit (x 4)) * 0 + (bit (x 5)) * 0 + (bit (x 6)) * 0 = bit (x 0)
    ring
  · change (1 - total x) * 0 + (bit (x 0)) * 1 + (bit (x 1) - bit (x 0)) * 1 + (bit (x 2)) * 0 + (bit (x 3)) * 0 + (bit (x 4)) * 0 + (bit (x 5)) * 0 + (bit (x 6)) * 0 = bit (x 1)
    ring
  · change (1 - total x) * 0 + (bit (x 0)) * 0 + (bit (x 1) - bit (x 0)) * 0 + (bit (x 2)) * 1 + (bit (x 3)) * 0 + (bit (x 4)) * 0 + (bit (x 5)) * 0 + (bit (x 6)) * 0 = bit (x 2)
    ring
  · change (1 - total x) * 0 + (bit (x 0)) * 0 + (bit (x 1) - bit (x 0)) * 0 + (bit (x 2)) * 0 + (bit (x 3)) * 1 + (bit (x 4)) * 0 + (bit (x 5)) * 0 + (bit (x 6)) * 0 = bit (x 3)
    ring
  · change (1 - total x) * 0 + (bit (x 0)) * 0 + (bit (x 1) - bit (x 0)) * 0 + (bit (x 2)) * 0 + (bit (x 3)) * 0 + (bit (x 4)) * 1 + (bit (x 5)) * 0 + (bit (x 6)) * 0 = bit (x 4)
    ring
  · change (1 - total x) * 0 + (bit (x 0)) * 0 + (bit (x 1) - bit (x 0)) * 0 + (bit (x 2)) * 0 + (bit (x 3)) * 0 + (bit (x 4)) * 0 + (bit (x 5)) * 1 + (bit (x 6)) * 0 = bit (x 5)
    ring
  · change (1 - total x) * 0 + (bit (x 0)) * 0 + (bit (x 1) - bit (x 0)) * 0 + (bit (x 2)) * 0 + (bit (x 3)) * 0 + (bit (x 4)) * 0 + (bit (x 5)) * 0 + (bit (x 6)) * 1 = bit (x 6)
    ring
theorem allIn (x : V) : inside x := ⟨coef x,sumOne x,coords x⟩
theorem full : (@Finset.filter V inside (fun x => Classical.propDecidable (inside x)) Finset.univ) = Finset.univ := by
  ext x
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
  exact allIn x
theorem mismatch : rel ≠ (@Finset.filter V inside (fun x => Classical.propDecidable (inside x)) Finset.univ) := by
  intro eq
  rw [full] at eq
  exact absent (eq ▸ Finset.mem_univ _)

end PEqualNP.Outside.L_lib_5200

theorem PEqualNP.Outside.L_lib_5200 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 15, 17, 21, 25, 29, 33, 37, 39, 42, 48, 49, 53, 55, 58, 61, 66, 69, 72, 74, 78, 79, 85, 88, 90, 94, 98, 102, 106, 110, 112, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 4 rel) :=
  PEqualNP.Outside.L_lib_5200.mismatch
