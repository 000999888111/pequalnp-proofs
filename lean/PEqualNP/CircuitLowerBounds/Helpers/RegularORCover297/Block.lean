import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Tauto
namespace PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297
inductive BlockMode where
  | clique (lbl : Fin 4 → Bool)
  | traded (lbl : Fin 4 → Bool) (r : Fin 4)

def bitOf (lbl : Fin 4 → Bool) (p : ℕ) : Bool :=
  if p = 0 then false else if hp : p - 1 < 4 then lbl ⟨p - 1, hp⟩ else false

def blockTag (lbl : Fin 4 → Bool) (s : ℕ) : Bool :=
  xor (decide (s % 2 = 1)) (bitOf lbl (s / 2))

def blockAdj (mode : BlockMode) (s1 s2 : ℕ) : Bool :=
  if s1 / 2 = s2 / 2 then false
  else match mode with
  | BlockMode.clique lbl => decide (blockTag lbl s1 = blockTag lbl s2)
  | BlockMode.traded lbl r =>
      if (s1 / 2 = 0 ∧ s2 / 2 = r.val + 1) ∨ (s1 / 2 = r.val + 1 ∧ s2 / 2 = 0) then
        decide (blockTag lbl s1 ≠ blockTag lbl s2)
      else decide (blockTag lbl s1 = blockTag lbl s2)

lemma blockAdj_symm (mode : BlockMode) (s1 s2 : ℕ) : blockAdj mode s1 s2 = blockAdj mode s2 s1 := by
  cases mode with
  | clique lbl =>
    by_cases h : s1 / 2 = s2 / 2
    · simp only [blockAdj, if_pos h, if_pos h.symm]
    · simp only [blockAdj, if_neg h, if_neg (Ne.symm h), eq_comm (a := blockTag lbl s1) (b := blockTag lbl s2)]
  | traded lbl r =>
    by_cases h : s1 / 2 = s2 / 2
    · simp only [blockAdj, if_pos h, if_pos h.symm]
    · simp only [blockAdj, h, Ne.symm h, ↓reduceIte]
      by_cases hsw : (s1 / 2 = 0 ∧ s2 / 2 = r.val + 1) ∨ (s1 / 2 = r.val + 1 ∧ s2 / 2 = 0)
      · have hsw2 : (s2 / 2 = 0 ∧ s1 / 2 = r.val + 1) ∨ (s2 / 2 = r.val + 1 ∧ s1 / 2 = 0) := by tauto
        simp only [if_pos hsw, if_pos hsw2, ne_comm (a := blockTag lbl s1) (b := blockTag lbl s2)]
      · have hsw2 : ¬ ((s2 / 2 = 0 ∧ s1 / 2 = r.val + 1) ∨ (s2 / 2 = r.val + 1 ∧ s1 / 2 = 0)) := by tauto
        simp only [if_neg hsw, if_neg hsw2, eq_comm (a := blockTag lbl s1) (b := blockTag lbl s2)]

lemma blockAdj_irrefl (mode : BlockMode) (s : ℕ) : blockAdj mode s s = false := by
  simp [blockAdj]

lemma xor_eq_bool_unique (a b c : Bool) : (xor b a = c) ↔ b = xor c a := by
  cases a <;> cases b <;> cases c <;> decide

lemma xor_ne_bool_unique (a b c : Bool) : (xor b a ≠ c) ↔ b = !(xor c a) := by
  cases a <;> cases b <;> cases c <;> decide

def desired : BlockMode → ℕ → ℕ → Bool
  | .clique lbl, a, p => xor (blockTag lbl a) (bitOf lbl p)
  | .traded lbl r, a, p =>
    if (a / 2 = 0 ∧ p = r.val + 1) ∨ (a / 2 = r.val + 1 ∧ p = 0)
    then !(xor (blockTag lbl a) (bitOf lbl p))
    else xor (blockTag lbl a) (bitOf lbl p)

lemma blockRow (mode : BlockMode) (a b : ℕ) :
    blockAdj mode a b = true ↔ a/2 ≠ b/2 ∧ decide (b%2 = 1) = desired mode a (b/2) := by
  by_cases h : a/2 = b/2
  · simp only [blockAdj, if_pos h]; simp [h]
  · rw [and_iff_right h]
    cases mode with
    | clique lbl =>
      simp only [blockAdj, if_neg h, decide_eq_true_eq, desired]
      rw [eq_comm (a := blockTag lbl a) (b := blockTag lbl b)]
      exact xor_eq_bool_unique _ _ _
    | traded lbl r =>
      by_cases sw : (a/2=0 ∧ b/2=r.val+1) ∨ (a/2=r.val+1 ∧ b/2=0)
      · simp only [blockAdj, if_neg h, if_pos sw, desired, decide_eq_true_eq]
        rw [ne_comm (a := blockTag lbl a) (b := blockTag lbl b)]
        exact xor_ne_bool_unique _ _ _
      · simp only [blockAdj, if_neg h, if_neg sw, desired, decide_eq_true_eq]
        rw [eq_comm (a := blockTag lbl a) (b := blockTag lbl b)]
        exact xor_eq_bool_unique _ _ _

lemma blockAdj_deg (mode : BlockMode) (s1 : Fin 10) :
    (Finset.univ.filter (fun s2 : Fin 10 => blockAdj mode s1.val s2.val = true)).card = 4 := by
  let p1 : Fin 5 := ⟨s1.val / 2, by omega⟩
  let emit (p : Fin 5) : Fin 10 :=
    ⟨2*p.val + (if desired mode s1.val p.val then 1 else 0), by split_ifs <;> omega⟩
  have div (p : Fin 5) : (emit p).val/2 = p.val := by dsimp [emit]; split_ifs <;> omega
  have bit (p : Fin 5) : decide ((emit p).val%2 = 1) = desired mode s1.val p.val := by
    have digit (n : ℕ) (b : Bool) : decide ((2*n + (if b then 1 else 0))%2 = 1) = b := by
      cases b <;> simp <;> omega
    exact digit _ _
  have card : (Finset.univ.erase p1).card = 4 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
  rw [← card]
  symm
  refine Finset.card_bij (fun p _ => emit p) ?_ ?_ ?_
  · intro p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (blockRow _ _ _).mpr ?_⟩
    rw [div, bit]
    exact ⟨fun e => (Finset.mem_erase.mp hp).1 (Fin.ext e.symm), rfl⟩
  · intro a _ b _ h
    exact Fin.ext ((div a).symm.trans ((congrArg (fun q : Fin 10 => q.val/2) h).trans (div b)))
  · intro q hq
    obtain ⟨hn,hb⟩ := (blockRow _ _ _).mp (Finset.mem_filter.mp hq).2
    let p : Fin 5 := ⟨q.val/2, by omega⟩
    refine ⟨p, Finset.mem_erase.mpr ⟨fun e => hn (congrArg Fin.val e).symm, Finset.mem_univ _⟩, ?_⟩
    apply Fin.ext
    change 2*(q.val/2) + (if desired mode s1.val (q.val/2) then 1 else 0) = q.val
    rw [← hb]
    split_ifs <;> simp_all <;> omega


end PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297
