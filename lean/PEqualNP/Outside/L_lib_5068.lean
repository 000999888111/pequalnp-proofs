import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5068_aux

def rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 8, 9, 10, 11, 12, 14, 16, 17, 18, 20, 22, 24, 25, 26, 27, 36, 38, 39, 42, 45, 46, 47, 52, 54, 58, 62, 65, 69, 73, 75, 80, 81, 82, 85, 88, 89, 91, 100, 101, 102, 103, 105, 107, 109, 110, 111, 113, 115, 116, 117, 118, 119, 121, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))

def bit (k : Nat) (v : Bool) : ZMod k := if v then 1 else 0

def InHull (k : Nat) (R : Finset (Fin 7 → Bool)) (x : Fin 7 → Bool) : Prop :=
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)

noncomputable def hull (k : Nat) (R : Finset (Fin 7 → Bool)) : Finset (Fin 7 → Bool) :=
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x)
    (fun x => Classical.propDecidable (InHull k R x)) Finset.univ

def pt (m : Nat) : Fin 7 → Bool := fun i => m.testBit i.val

def idx (p : Fin 7 → Bool) : Nat := ∑ i : Fin 7, if p i = true then 2 ^ i.val else 0

lemma idx_pt (m : Nat) (hm : m < 128) : idx (pt m) = m := by
  revert m hm; decide +kernel

lemma idx_lt (p : Fin 7 → Bool) : idx p < 128 := by
  have hle : idx p ≤ ∑ i : Fin 7, 2 ^ i.val := by
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  have hsum : (∑ i : Fin 7, 2 ^ i.val) = 128 - 1 := by decide
  omega

lemma testBit_bitSum : ∀ (m : Nat) (f : Fin m → Bool) (i : Fin m),
    (∑ j : Fin m, if f j = true then 2 ^ j.val else 0).testBit i.val = f i := by
  intro m
  induction m with
  | zero => intro _ i; exact Fin.elim0 i
  | succ m ih =>
    intro f i
    rw [Fin.sum_univ_succ]
    have hmul : (∑ j : Fin m, if f j.succ = true then 2 ^ (j.succ : Nat) else 0) =
        2 * (∑ j : Fin m, if f j.succ = true then 2 ^ j.val else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [pow_succ, mul_comm]
    rw [hmul]
    refine Fin.cases ?_ ?_ i
    · cases hf0 : f 0 <;> simp [Nat.testBit_zero]
    · intro j
      rw [Fin.val_succ, Nat.testBit_succ]
      simp only [Fin.val_zero, pow_zero]
      have hdiv : ((if f 0 = true then 1 else 0) + 2 * ∑ x : Fin m, if f x.succ = true then 2 ^ x.val else 0) / 2 =
          ∑ x : Fin m, if f x.succ = true then 2 ^ x.val else 0 := by
        generalize (∑ x : Fin m, if f x.succ = true then 2 ^ x.val else 0) = s
        cases f 0 <;> simp
        omega
      rw [hdiv]
      exact ih (fun x => f x.succ) j

lemma pt_idx (p : Fin 7 → Bool) : pt (idx p) = p := by
  funext i
  exact testBit_bitSum 7 p i

lemma mem_rel_iff (m : Nat) (hm : m < 128) :
    pt m ∈ rel ↔ (312342190330361810151720281766595354455 : Nat).testBit m = true := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
  revert m hm
  decide +kernel

def suppN : Finset Nat := {1, 2, 0}

def supp : Finset (Fin 7 → Bool) := suppN.image pt

def cVal (m : Nat) : ZMod 4 :=
  if m = 1 then (1 : ZMod 4) else (if m = 2 then (1 : ZMod 4) else (if m = 0 then (3 : ZMod 4) else (0)))

def cWit (p : Fin 7 → Bool) : ZMod 4 := cVal (idx p)

lemma suppN_lt : ∀ m ∈ suppN, m < 128 := by decide

lemma supp_sub : supp ⊆ rel := by
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨m, hm, rfl⟩
  have hlt := suppN_lt m hm
  rw [mem_rel_iff m hlt]
  revert m hm; decide

lemma pt_injOn : Set.InjOn pt (suppN : Set Nat) := by
  intro a ha b hb hab
  have ha' := idx_pt a (suppN_lt a ha)
  have hb' := idx_pt b (suppN_lt b hb)
  rw [← ha', ← hb', hab]

lemma cWit_zero_outside : ∀ p ∈ rel, p ∉ supp → cWit p = 0 := by
  intro p _ hp
  have hnot : idx p ∉ suppN := by
    intro hm
    exact hp (Finset.mem_image.mpr ⟨idx p, hm, pt_idx p⟩)
  simp only [suppN, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  simp [cWit, cVal, hnot]

lemma sum_one : (∑ p ∈ rel, cWit p) = 1 := by
  rw [← Finset.sum_subset supp_sub cWit_zero_outside, supp, Finset.sum_image pt_injOn]
  have hcongr : (∑ m ∈ suppN, cWit (pt m)) = ∑ m ∈ suppN, cVal m := by
    refine Finset.sum_congr rfl fun m hm => by simp only [cWit, idx_pt m (suppN_lt m hm)]
  rw [hcongr]; decide

lemma sum_coords : ∀ i : Fin 7, (∑ p ∈ rel, cWit p * bit 4 (p i)) = bit 4 (pt 3 i) := by
  intro i
  rw [← Finset.sum_subset supp_sub (fun p hp hns => by rw [cWit_zero_outside p hp hns, zero_mul]),
    supp, Finset.sum_image pt_injOn]
  have hcongr : (∑ m ∈ suppN, cWit (pt m) * bit 4 (pt m i)) = ∑ m ∈ suppN, cVal m * bit 4 (pt m i) := by
    refine Finset.sum_congr rfl fun m hm => by simp only [cWit, idx_pt m (suppN_lt m hm)]
  rw [hcongr]; revert i; decide

lemma main : ¬ (hull 4 rel = rel) := by
  intro h
  have hin : pt 3 ∈ hull 4 rel := by
    rw [hull, @Finset.mem_filter _ _ (fun x => Classical.propDecidable (InHull 4 rel x))]
    exact ⟨Finset.mem_univ _, ⟨cWit, sum_one, sum_coords⟩⟩
  rw [h] at hin
  have hnot : pt 3 ∉ rel := by
    rw [mem_rel_iff 3 (by decide)]
    decide
  exact hnot hin

end PEqualNP.Outside.L_lib_5068_aux

theorem PEqualNP.Outside.L_lib_5068 :
¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 8, 9, 10, 11, 12, 14, 16, 17, 18, 20, 22, 24, 25, 26, 27, 36, 38, 39, 42, 45, 46, 47, 52, 54, 58, 62, 65, 69, 73, 75, 80, 81, 82, 85, 88, 89, 91, 100, 101, 102, 103, 105, 107, 109, 110, 111, 113, 115, 116, 117, 118, 119, 121, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 4 rel)
:=
  fun h => PEqualNP.Outside.L_lib_5068_aux.main h.symm
