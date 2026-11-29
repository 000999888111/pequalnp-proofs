import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_387

lemma idx_lt (d h j : ℕ) (hd : 0 < d) (hj : j < h + 1) : j * d < (h + 1) * d := by
  have h1 := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at h1
  omega

def blk (d h : ℕ) (hd : 0 < d) (word : Fin ((h + 1) * d) → Bool) (j : Fin (h + 1))
    (k : Fin d) : Bool :=
  word ⟨(j.val * d + k.val) % ((h + 1) * d), Nat.mod_lt _ (Nat.mul_pos (Nat.succ_pos h) hd)⟩

def win (d h : ℕ) (hd : 0 < d) (word : Fin ((h + 1) * d) → Bool) (i : Fin ((h + 1) * d)) :
    Fin (d + d) → Bool :=
  fun off => word ⟨(i.val + off.val) % ((h + 1) * d),
    Nat.mod_lt _ (Nat.mul_pos (Nat.succ_pos h) hd)⟩

def encJ (d h : ℕ) (start finish : Fin d → Bool)
    (M : Fin h → (Fin d → Bool) → (Fin d → Bool) → Bool)
    (j r : ℕ) (pat : Fin (d + d) → Bool) : Bool :=
  if r = 0 then
    (if hj : j < h then
      (if j = 0 ∧ (fun k : Fin d => pat (Fin.castAdd d k)) ≠ start then false
       else M ⟨j, hj⟩ (fun k : Fin d => pat (Fin.castAdd d k))
         (fun k : Fin d => pat (Fin.natAdd d k)))
     else decide ((fun k : Fin d => pat (Fin.castAdd d k)) = finish ∧
       (h = 0 → (fun k : Fin d => pat (Fin.castAdd d k)) = start)))
  else true

def encF (d h : ℕ) (start finish : Fin d → Bool)
    (M : Fin h → (Fin d → Bool) → (Fin d → Bool) → Bool)
    (i : Fin ((h + 1) * d)) (pat : Fin (d + d) → Bool) : Bool :=
  encJ d h start finish M (i.val / d) (i.val % d) pat

lemma encJ_shape (d h : ℕ) (start finish : Fin d → Bool) (j r : ℕ) (pat : Fin (d + d) → Bool) :
    (∃ c : Bool, ∀ M, encJ d h start finish M j r pat = c) ∨
      ∃ (j' : Fin h) (u v : Fin d → Bool), ∀ M, encJ d h start finish M j r pat = M j' u v := by
  by_cases hr : r = 0
  · by_cases hj : j < h
    · by_cases hc : j = 0 ∧ (fun k : Fin d => pat (Fin.castAdd d k)) ≠ start
      · left
        exact ⟨false, fun M => by unfold encJ; rw [if_pos hr, dif_pos hj, if_pos hc]⟩
      · right
        exact ⟨⟨j, hj⟩, (fun k : Fin d => pat (Fin.castAdd d k)),
          (fun k : Fin d => pat (Fin.natAdd d k)),
          fun M => by unfold encJ; rw [if_pos hr, dif_pos hj, if_neg hc]⟩
    · left
      exact ⟨decide ((fun k : Fin d => pat (Fin.castAdd d k)) = finish ∧
        (h = 0 → (fun k : Fin d => pat (Fin.castAdd d k)) = start)),
        fun M => by unfold encJ; rw [if_pos hr, dif_neg hj]⟩
  · left
    exact ⟨true, fun M => by unfold encJ; rw [if_neg hr]⟩

lemma win_lo (d h : ℕ) (hd : 0 < d) (word : Fin ((h + 1) * d) → Bool) (i : Fin ((h + 1) * d))
    (j : Fin (h + 1)) (hi : i.val = j.val * d) :
    (fun k : Fin d => win d h hd word i (Fin.castAdd d k)) = blk d h hd word j := by
  funext k
  unfold win blk
  refine congrArg word (Fin.ext ?_)
  show (i.val + k.val) % ((h + 1) * d) = (j.val * d + k.val) % ((h + 1) * d)
  rw [hi]

lemma win_hi (d h : ℕ) (hd : 0 < d) (word : Fin ((h + 1) * d) → Bool) (i : Fin ((h + 1) * d))
    (j : Fin (h + 1)) (a : ℕ) (hi : i.val = a * d) (hj : j.val = a + 1) :
    (fun k : Fin d => win d h hd word i (Fin.natAdd d k)) = blk d h hd word j := by
  funext k
  unfold win blk
  refine congrArg word (Fin.ext ?_)
  show (i.val + (d + k.val)) % ((h + 1) * d) = (j.val * d + k.val) % ((h + 1) * d)
  rw [hi, hj]
  congr 1
  ring

lemma edge_eval (d h : ℕ) (hd : 0 < d) (start finish : Fin d → Bool)
    (M : Fin h → (Fin d → Bool) → (Fin d → Bool) → Bool) (word : Fin ((h + 1) * d) → Bool)
    (j : ℕ) (hj : j < h) (pf : j * d < (h + 1) * d) :
    encF d h start finish M ⟨j * d, pf⟩ (win d h hd word ⟨j * d, pf⟩) =
      if (j = 0 ∧ blk d h hd word ⟨j, Nat.lt_succ_of_lt hj⟩ ≠ start) then false
      else M ⟨j, hj⟩ (blk d h hd word ⟨j, Nat.lt_succ_of_lt hj⟩)
        (blk d h hd word ⟨j + 1, Nat.succ_lt_succ hj⟩) := by
  have h1 : j * d % d = 0 := Nat.mod_eq_zero_of_dvd (Dvd.intro_left j rfl)
  show encJ d h start finish M (j * d / d) (j * d % d) _ = _
  rw [Nat.mul_div_cancel _ hd, h1]
  unfold encJ
  rw [if_pos rfl, dif_pos hj, win_lo d h hd word ⟨j * d, pf⟩ ⟨j, Nat.lt_succ_of_lt hj⟩ rfl,
    win_hi d h hd word ⟨j * d, pf⟩ ⟨j + 1, Nat.succ_lt_succ hj⟩ j rfl rfl]

lemma last_eval (d h : ℕ) (hd : 0 < d) (start finish : Fin d → Bool)
    (M : Fin h → (Fin d → Bool) → (Fin d → Bool) → Bool) (word : Fin ((h + 1) * d) → Bool)
    (pf : h * d < (h + 1) * d) :
    encF d h start finish M ⟨h * d, pf⟩ (win d h hd word ⟨h * d, pf⟩) =
      decide (blk d h hd word (Fin.last h) = finish ∧
        (h = 0 → blk d h hd word (Fin.last h) = start)) := by
  have h1 : h * d % d = 0 := Nat.mod_eq_zero_of_dvd (Dvd.intro_left h rfl)
  show encJ d h start finish M (h * d / d) (h * d % d) _ = _
  rw [Nat.mul_div_cancel _ hd, h1]
  unfold encJ
  rw [if_pos rfl, dif_neg (lt_irrefl h), win_lo d h hd word ⟨h * d, pf⟩ (Fin.last h) rfl]

lemma other_eval (d h : ℕ) (start finish : Fin d → Bool)
    (M : Fin h → (Fin d → Bool) → (Fin d → Bool) → Bool)
    (i : Fin ((h + 1) * d)) (pat : Fin (d + d) → Bool) (hr : i.val % d ≠ 0) :
    encF d h start finish M i pat = true := by
  unfold encF encJ
  rw [if_neg hr]

lemma blk_congr (d h : ℕ) (hd : 0 < d) (word : Fin ((h + 1) * d) → Bool) (a b : Fin (h + 1))
    (e : a.val = b.val) : blk d h hd word a = blk d h hd word b := by
  rw [Fin.ext e]

theorem core (d h : ℕ) (hd : 0 < d) (start finish : Fin d → Bool) :
    ∃ enc : (Fin h → (Fin d → Bool) → (Fin d → Bool) → Bool) → Fin ((h + 1) * d) →
        (Fin (d + d) → Bool) → Bool,
      (∀ (i : Fin ((h + 1) * d)) (pat : Fin (d + d) → Bool),
        (∃ c : Bool, ∀ M, enc M i pat = c) ∨
        ∃ (j : Fin h) (u v : Fin d → Bool), ∀ M, enc M i pat = M j u v) ∧
      ∀ (M : Fin h → (Fin d → Bool) → (Fin d → Bool) → Bool)
        (word : Fin ((h + 1) * d) → Bool),
        (∀ i : Fin ((h + 1) * d), enc M i (win d h hd word i) = true) ↔
          blk d h hd word 0 = start ∧ blk d h hd word (Fin.last h) = finish ∧
            ∀ j : Fin h, M j (blk d h hd word j.castSucc) (blk d h hd word j.succ) = true := by
  refine ⟨encF d h start finish, fun i pat => encJ_shape d h start finish _ _ pat,
    fun M word => ?_⟩
  have z0 : blk d h hd word ⟨0, Nat.succ_pos h⟩ = blk d h hd word 0 :=
    blk_congr d h hd word _ _ (by simp)
  constructor
  · intro H
    have hl := H ⟨h * d, idx_lt d h h hd (Nat.lt_succ_self h)⟩
    rw [last_eval] at hl
    obtain ⟨hfin, hst0⟩ := of_decide_eq_true hl
    refine ⟨?_, hfin, fun j => ?_⟩
    · by_cases h0 : h = 0
      · rw [← hst0 h0]
        exact blk_congr d h hd word 0 (Fin.last h)
          (by rw [Fin.val_zero, Fin.val_last]; exact h0.symm)
      · have e := H ⟨0 * d, idx_lt d h 0 hd (Nat.succ_pos h)⟩
        rw [edge_eval d h hd start finish M word 0 (Nat.pos_of_ne_zero h0)] at e
        by_contra hne
        rw [← z0] at hne
        rw [if_pos ⟨rfl, hne⟩] at e
        exact Bool.false_ne_true e
    · have e := H ⟨j.val * d, idx_lt d h j.val hd (Nat.lt_succ_of_lt j.isLt)⟩
      rw [edge_eval d h hd start finish M word j.val j.isLt] at e
      by_cases hc : (j.val = 0 ∧ blk d h hd word ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ≠ start)
      · rw [if_pos hc] at e
        exact absurd e Bool.false_ne_true
      · rw [if_neg hc] at e
        exact e
  · rintro ⟨hs, hf, hM⟩ i
    by_cases hr : i.val % d = 0
    · obtain ⟨j, hj⟩ : ∃ j, i.val = j * d :=
        ⟨i.val / d, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hr)).symm⟩
      obtain ⟨iv, ilt⟩ := i
      have hj' : iv = j * d := hj
      subst hj'
      have hjle : j < h + 1 := by
        by_contra hcon
        have h1 := Nat.mul_le_mul_right d (Nat.le_of_not_lt hcon)
        omega
      by_cases hjh : j < h
      · rw [edge_eval d h hd start finish M word j hjh]
        have hc : ¬ (j = 0 ∧ blk d h hd word ⟨j, Nat.lt_succ_of_lt hjh⟩ ≠ start) := by
          rintro ⟨hj0, hne⟩
          apply hne
          rw [← hs]
          exact blk_congr d h hd word _ _ (by rw [Fin.val_zero]; exact hj0)
        rw [if_neg hc]
        exact hM ⟨j, hjh⟩
      · have hjeq : j = h := by omega
        subst hjeq
        rw [last_eval]
        refine decide_eq_true ⟨hf, fun h0 => ?_⟩
        rw [← hs]
        exact blk_congr _ _ _ _ _ _ (by rw [Fin.val_zero, Fin.val_last]; exact h0)
    · exact other_eval d h start finish M i _ hr

theorem main : ∀ (d h : ℕ) (hd : 0 < d),
  let n := (h + 1) * d
  let hn := Nat.mul_pos (Nat.succ_pos h) hd
  let Name := Fin d → Bool
  let Pattern := Fin (d + d) → Bool
  let Mat := Fin h → Name → Name → Bool
  ∀ start finish : Name, ∃ enc : Mat → Fin n → Pattern → Bool,
    (∀ (i : Fin n) (pat : Pattern), (∃ c : Bool, ∀ M, enc M i pat = c) ∨
      ∃ (j : Fin h) (u v : Name), ∀ M, enc M i pat = M j u v) ∧
    ∀ (M : Mat) (word : Fin n → Bool),
      let block := fun (j : Fin (h + 1)) (k : Fin d) =>
        word ⟨(j.val * d + k.val) % n, Nat.mod_lt _ hn⟩
      (∀ i : Fin n, enc M i (fun off => word ⟨(i.val + off.val) % n, Nat.mod_lt _ hn⟩) = true) ↔
        block 0 = start ∧ block (Fin.last h) = finish ∧
          ∀ j : Fin h, M j (block j.castSucc) (block j.succ) = true := by
  intro d h hd n hn Name Pattern Mat start finish
  exact core d h hd start finish

end PEqualNP.Outside.L_lib_387

theorem PEqualNP.Outside.L_lib_387 : ∀ (d h : ℕ) (hd : 0 < d),
  let n := (h + 1) * d
  let hn := Nat.mul_pos (Nat.succ_pos h) hd
  let Name := Fin d → Bool
  let Pattern := Fin (d + d) → Bool
  let Mat := Fin h → Name → Name → Bool
  ∀ start finish : Name, ∃ enc : Mat → Fin n → Pattern → Bool,
    (∀ (i : Fin n) (pat : Pattern), (∃ c : Bool, ∀ M, enc M i pat = c) ∨
      ∃ (j : Fin h) (u v : Name), ∀ M, enc M i pat = M j u v) ∧
    ∀ (M : Mat) (word : Fin n → Bool),
      let block := fun (j : Fin (h + 1)) (k : Fin d) =>
        word ⟨(j.val * d + k.val) % n, Nat.mod_lt _ hn⟩
      (∀ i : Fin n, enc M i (fun off => word ⟨(i.val + off.val) % n, Nat.mod_lt _ hn⟩) = true) ↔
        block 0 = start ∧ block (Fin.last h) = finish ∧
          ∀ j : Fin h, M j (block j.castSucc) (block j.succ) = true :=
  PEqualNP.Outside.L_lib_387.main
