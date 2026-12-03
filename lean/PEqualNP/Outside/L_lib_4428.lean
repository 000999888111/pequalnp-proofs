import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4428_aux

def rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 3, 5, 10, 12, 15} : Finset Nat) ↔ (1 : Nat) = 1))

def bit (k : Nat) (v : Bool) : ZMod k := if v then 1 else 0

def InHull (k : Nat) (R : Finset (Fin 4 → Bool)) (x : Fin 4 → Bool) : Prop :=
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)

noncomputable def hull (k : Nat) (R : Finset (Fin 4 → Bool)) : Finset (Fin 4 → Bool) :=
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x)
    (fun x => Classical.propDecidable (InHull k R x)) Finset.univ

def pt (m : Nat) : Fin 4 → Bool := fun i => m.testBit i.val

def idx (p : Fin 4 → Bool) : Nat := ∑ i : Fin 4, if p i = true then 2 ^ i.val else 0

lemma idx_pt (m : Nat) (hm : m < 16) : idx (pt m) = m := by
  revert m hm; decide +kernel

lemma idx_lt (p : Fin 4 → Bool) : idx p < 16 := by
  have hle : idx p ≤ ∑ i : Fin 4, 2 ^ i.val := by
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  have hsum : (∑ i : Fin 4, 2 ^ i.val) = 16 - 1 := by decide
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

lemma pt_idx (p : Fin 4 → Bool) : pt (idx p) = p := by
  funext i
  exact testBit_bitSum 4 p i

lemma mem_rel_iff (m : Nat) (hm : m < 16) :
    pt m ∈ rel ↔ (37929 : Nat).testBit m = true := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
  revert m hm
  decide +kernel

lemma pt_of_fn (x : Fin 4 → Bool) : ∃ m < 16, pt m = x :=
  ⟨idx x, idx_lt x, pt_idx x⟩

lemma inHull_of_mem {x : Fin 4 → Bool} (hx : x ∈ rel) : InHull 3 rel x := by
  classical
  refine ⟨fun p => if p = x then 1 else 0, ?_, ?_⟩
  · simp [hx]
  · intro i; simp [hx]

lemma lin_preserve (w : Fin 4 → ZMod 3) (d : ZMod 3)
    (hw : ∀ p ∈ rel, (∑ i : Fin 4, w i * bit 3 (p i)) = d)
    {x : Fin 4 → Bool} (hx : InHull 3 rel x) :
    (∑ i : Fin 4, w i * bit 3 (x i)) = d := by
  rcases hx with ⟨c, hc1, hcx⟩
  calc (∑ i : Fin 4, w i * bit 3 (x i))
      = ∑ i : Fin 4, w i * (∑ p ∈ rel, c p * bit 3 (p i)) := by simp_rw [← hcx]
    _ = ∑ p ∈ rel, c p * (∑ i : Fin 4, w i * bit 3 (p i)) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ p ∈ rel, c p * d := Finset.sum_congr rfl fun p hp => by rw [hw p hp]
    _ = (∑ p ∈ rel, c p) * d := by rw [← Finset.sum_mul]
    _ = d := by rw [hc1, one_mul]

def w0 : Fin 4 → ZMod 3 := fun i => ([1, 2, 2, 1] : List (ZMod 3)).getD i.val 0
lemma hw0 : ∀ p ∈ rel, (∑ i : Fin 4, w0 i * bit 3 (p i)) = (0 : ZMod 3) := by
  intro p hp
  obtain ⟨m, hm, rfl⟩ := pt_of_fn p
  rw [mem_rel_iff m hm] at hp
  revert m hm hp; decide +kernel

lemma duals_suff (m : Nat) (hm : m < 16) (h : (∑ i : Fin 4, w0 i * bit 3 (pt m i)) = (0 : ZMod 3)) :
    (37929 : Nat).testBit m = true := by
  revert m hm h; decide +kernel

lemma main : hull 3 rel = rel := by
  ext x
  rw [hull, @Finset.mem_filter _ _ (fun x => Classical.propDecidable (InHull 3 rel x))]
  constructor
  · rintro ⟨_, hx⟩
    obtain ⟨m, hm, rfl⟩ := pt_of_fn x
    rw [mem_rel_iff m hm]
    exact duals_suff m hm (lin_preserve w0 (0 : ZMod 3) hw0 hx)
  · intro hx; exact ⟨Finset.mem_univ _, inHull_of_mem hx⟩

end PEqualNP.Outside.L_lib_4428_aux

theorem PEqualNP.Outside.L_lib_4428 :
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 3, 5, 10, 12, 15} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 3 rel
:=
  PEqualNP.Outside.L_lib_4428_aux.main.symm
