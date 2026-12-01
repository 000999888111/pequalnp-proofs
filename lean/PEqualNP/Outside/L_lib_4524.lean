import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4524

abbrev Pt (n : ℕ) := Fin n → Bool

def bitval (k : ℕ) (v : Bool) : ZMod k := if v then 1 else 0

noncomputable def Hull (k : ℕ) {n : ℕ} (R : Finset (Pt n)) : Finset (Pt n) :=
  @Finset.filter (Pt n) (fun x => ∃ c : Pt n → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bitval k (p i)) = bitval k (x i))
    (fun p => Classical.propDecidable _) Finset.univ

theorem affineMem (k : ℕ) {n : ℕ} (R : Finset (Pt n)) (a b d x : Pt n)
    (ha : a ∈ R) (hb : b ∈ R) (hd : d ∈ R)
    (aff : ∀ i, bitval k (a i) + bitval k (b i) - bitval k (d i) = bitval k (x i)) :
    x ∈ Hull k R := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  let w (t p : Pt n) : ZMod k := if p = t then 1 else 0
  have sumw (t : Pt n) (ht : t ∈ R) : (∑ p ∈ R, w t p) = 1 := by
    simp [w, ht]
  have moment (t : Pt n) (ht : t ∈ R) (i : Fin n) :
      (∑ p ∈ R, w t p * bitval k (p i)) = bitval k (t i) := by
    simp [w, ite_mul, ht]
  refine ⟨fun p => w a p + w b p - w d p, ?_, ?_⟩
  · rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sumw a ha, sumw b hb, sumw d hd]
    ring
  · intro i
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, moment a ha i, moment b hb i, moment d hd i]
    exact aff i

def givenRelation : Finset (Pt 4) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 14, 15} : Finset Nat) ↔ (0 : Nat) = 1))

def anchor (v : Bool) : Pt 4 := ![false, v, true, false]

def flip (x : Pt 4) : Pt 4 := Function.update x 1 (!(x 1))

theorem fullHull (k : ℕ) : Hull k givenRelation = Finset.univ := by
  ext x
  simp only [Finset.mem_univ, iff_true]
  by_cases hx : x ∈ givenRelation
  · exact affineMem k _ x x x x hx hx hx (by intro i; simp)
  have covers : ∀ y : Pt 4, y ∉ givenRelation → flip y ∈ givenRelation := by decide +kernel
  have ha : ∀ v, anchor v ∈ givenRelation := by decide +kernel
  apply affineMem k _ (flip x) (anchor (x 1)) (anchor (!(x 1))) x (covers x hx) (ha _) (ha _)
  intro i
  fin_cases i <;> cases h : x 1 <;> simp [flip, anchor, Function.update, bitval, h]

theorem allModuli (k : ℕ) : givenRelation ≠ Hull k givenRelation := by
  rw [fullHull]
  intro h
  have hx : ![false, false, false, false] ∉ givenRelation := by decide +kernel
  exact hx (h ▸ Finset.mem_univ _)

end PEqualNP.Outside.L_lib_4524

open PEqualNP.Outside.L_lib_4524 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_4524 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 14, 15} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 2 rel)) := by
  exact allModuli 2
