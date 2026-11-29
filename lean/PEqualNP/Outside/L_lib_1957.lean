import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1957_aux

abbrev Q (t : ℕ) := Fin t → ZMod 2

def agree {t : ℕ} (u v : Q t) : ℕ :=
  (Finset.univ.filter (fun i : Fin t => u i = v i)).card

def legal {t : ℕ} (u v : Q t) : Prop :=
  agree u v ≤ 1

def dir {t : ℕ} (a : Option (Fin t)) : Q t :=
  match a with
  | none => fun _ => 1
  | some k => fun i => if i = k then 0 else 1

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

lemma zmod2_sub_eq_add (x y : ZMod 2) : x - y = x + y := by
  fin_cases x <;> fin_cases y <;> decide

lemma zmod2_eq_iff_add_zero (x y : ZMod 2) : x = y ↔ x + y = 0 := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;> decide

lemma zmod2_ne_iff_add_one (x y : ZMod 2) : x ≠ y ↔ x + y = 1 := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;> decide

lemma zmod2_natCast (n : ℕ) : (n : ZMod 2) = if n % 2 = 0 then 0 else 1 := by
  by_cases h : n % 2 = 0
  · rw [if_pos h]
    have hd : 2 ∣ n := Nat.dvd_of_mod_eq_zero h
    exact (ZMod.natCast_eq_zero_iff n 2).2 hd
  · rw [if_neg h]
    rcases zmod2_cases (n : ZMod 2) with h0 | h1
    · exfalso
      have hd : 2 ∣ n := (ZMod.natCast_eq_zero_iff n 2).1 h0
      omega
    · exact h1

lemma dir_injective {t : ℕ} (ht : 2 ≤ t) : Function.Injective (@dir t) := by
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some k =>
      have h := congrFun hab k
      simp [dir] at h
  | some k =>
    cases b with
    | none =>
      have h := congrFun hab k
      simp [dir] at h
    | some j =>
      by_cases hkj : k = j
      · subst hkj; rfl
      · have h := congrFun hab k
        simp [dir, hkj] at h

lemma legal_iff_dir {t : ℕ} (u v : Q t) :
    legal u v ↔ ∃ a : Option (Fin t), v + u = dir a := by
  constructor
  · intro hleg
    have hcard : (Finset.univ.filter (fun i : Fin t => u i = v i)).card ≤ 1 := hleg
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with h0 | h1
    · refine ⟨none, ?_⟩
      funext i
      have hne : u i ≠ v i := by
        intro heq
        have hmem : i ∈ Finset.univ.filter (fun i : Fin t => u i = v i) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ i, heq⟩
        have hpos := Finset.card_pos.2 ⟨i, hmem⟩
        omega
      simp only [Pi.add_apply, dir]
      exact (zmod2_ne_iff_add_one (v i) (u i)).1 hne.symm
    · obtain ⟨k, hk⟩ := Finset.card_eq_one.1 h1
      refine ⟨some k, ?_⟩
      funext i
      simp only [Pi.add_apply, dir]
      split_ifs with hik
      · subst hik
        have hmem : i ∈ Finset.univ.filter (fun j : Fin t => u j = v j) := by
          rw [hk]; exact Finset.mem_singleton_self i
        have heq : u i = v i := (Finset.mem_filter.1 hmem).2
        exact (zmod2_eq_iff_add_zero (v i) (u i)).1 heq.symm
      · have hne : u i ≠ v i := by
          intro heq
          have hmem : i ∈ Finset.univ.filter (fun j : Fin t => u j = v j) :=
            Finset.mem_filter.2 ⟨Finset.mem_univ i, heq⟩
          rw [hk, Finset.mem_singleton] at hmem
          exact hik hmem
        exact (zmod2_ne_iff_add_one (v i) (u i)).1 hne.symm
  · rintro ⟨a, ha⟩
    cases a with
    | none =>
      have hfilt : Finset.univ.filter (fun i : Fin t => u i = v i) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro heq
        have hi := congrFun ha i
        simp only [Pi.add_apply, dir, heq, zmod2_add_self] at hi
        exact zero_ne_one hi
      simp [legal, agree, hfilt]
    | some k =>
      have hfilt : Finset.univ.filter (fun i : Fin t => u i = v i) = {k} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        have hi := congrFun ha i
        simp only [Pi.add_apply, dir] at hi
        constructor
        · intro heq
          rw [heq, zmod2_add_self] at hi
          by_contra hne
          rw [if_neg hne] at hi
          exact zero_ne_one hi
        · rintro rfl
          rw [if_pos rfl] at hi
          exact ((zmod2_eq_iff_add_zero (v i) (u i)).2 hi).symm
      simp [legal, agree, hfilt]

lemma agree_dir {t : ℕ} (u v : Q t) (a : Option (Fin t)) (ha : v + u = dir a) :
    agree u v = match a with | none => 0 | some _ => 1 := by
  cases a with
  | none =>
    have hfilt : Finset.univ.filter (fun i : Fin t => u i = v i) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro heq
      have hi := congrFun ha i
      simp only [Pi.add_apply, dir, heq, zmod2_add_self] at hi
      exact zero_ne_one hi
    simp [agree, hfilt]
  | some k =>
    have hfilt : Finset.univ.filter (fun i : Fin t => u i = v i) = {k} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have hi := congrFun ha i
      simp only [Pi.add_apply, dir] at hi
      constructor
      · intro heq
        rw [heq, zmod2_add_self] at hi
        by_contra hne
        rw [if_neg hne] at hi
        exact zero_ne_one hi
      · rintro rfl
        rw [if_pos rfl] at hi
        exact ((zmod2_eq_iff_add_zero (v i) (u i)).2 hi).symm
    simp [agree, hfilt]

lemma legal_symm {t : ℕ} {u v : Q t} (h : legal u v) : legal v u := by
  rw [legal_iff_dir] at h ⊢
  rwa [add_comm]

def GoodSet (t : ℕ) : Finset (Option (Fin t)) :=
  if t % 2 = 0 then Finset.univ else Finset.univ.erase none

lemma goodSet_card (t : ℕ) : (GoodSet t).card = t + (if t % 2 = 0 then 1 else 0) := by
  unfold GoodSet
  split_ifs with h
  · simp [Fintype.card_option, Fintype.card_fin]
  · rw [Finset.card_erase_of_mem (Finset.mem_univ none)]
    simp [Fintype.card_option, Fintype.card_fin]

lemma sum_dir_eval {t : ℕ} (S : Finset (Option (Fin t))) (i : Fin t) :
    (∑ a ∈ S, dir a) i = (S.card : ZMod 2) + (if some i ∈ S then 1 else 0) := by
  rw [Finset.sum_apply]
  have hterm : ∀ a ∈ S, dir a i = (1 : ZMod 2) + (if a = some i then 1 else 0) := by
    intro a _
    cases a with
    | none => simp [dir]
    | some k =>
      simp only [dir, Option.some.injEq]
      by_cases h : i = k
      · subst h; simp; decide
      · have h' : k ≠ i := Ne.symm h
        simp [h, h']
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  by_cases hmem : some i ∈ S
  · rw [if_pos hmem, Finset.sum_ite_eq' S (some i) (fun _ => (1 : ZMod 2)), if_pos hmem]
  · rw [if_neg hmem, Finset.sum_ite_eq' S (some i) (fun _ => (1 : ZMod 2)), if_neg hmem]

lemma sum_dir_eq_zero_iff {t : ℕ} (ht : 2 ≤ t) (S : Finset (Option (Fin t))) (hne : S.Nonempty) :
    (∑ a ∈ S, dir a) = 0 ↔ S = GoodSet t := by
  constructor
  · intro hsum
    have hcoord : ∀ i : Fin t, (S.card : ZMod 2) + (if some i ∈ S then 1 else 0) = 0 := by
      intro i
      have h := congrFun hsum i
      rw [sum_dir_eval S i] at h
      exact h
    by_cases hpar : S.card % 2 = 0
    · have hcard0 : (S.card : ZMod 2) = 0 := by rw [zmod2_natCast, if_pos hpar]
      have hnosome : ∀ i : Fin t, some i ∉ S := by
        intro i hi
        have h := hcoord i
        rw [hcard0, if_pos hi, zero_add] at h
        exact one_ne_zero h
      have hsub : S ⊆ {none} := by
        intro a ha
        cases a with
        | none => exact Finset.mem_singleton_self none
        | some i => exact (hnosome i ha).elim
      have hle : S.card ≤ 1 := le_trans (Finset.card_le_card hsub) (by simp)
      have hpos : 1 ≤ S.card := Finset.card_pos.2 hne
      omega
    · have hcard1 : (S.card : ZMod 2) = 1 := by rw [zmod2_natCast, if_neg hpar]
      have hallsome : ∀ i : Fin t, some i ∈ S := by
        intro i
        by_contra hnot
        have h := hcoord i
        rw [hcard1, if_neg hnot, add_zero] at h
        exact one_ne_zero h
      have hsub : Finset.univ.erase none ⊆ S := by
        intro a ha
        cases a with
        | none => simp at ha
        | some i => exact hallsome i
      by_cases hte : t % 2 = 0
      · simp only [GoodSet, if_pos hte]
        by_cases hnone : none ∈ S
        · ext a; cases a with
          | none => simp [hnone]
          | some i => simp [hallsome i]
        · have heq : S = Finset.univ.erase none := by
            ext a; cases a with
            | none => simp [hnone]
            | some i => simp [hallsome i]
          have hc : S.card = t := by
            rw [heq, Finset.card_erase_of_mem (Finset.mem_univ none)]
            simp [Fintype.card_option, Fintype.card_fin]
          omega
      · simp only [GoodSet, if_neg hte]
        by_cases hnone : none ∈ S
        · have heq : S = Finset.univ := by
            ext a; cases a with
            | none => simp [hnone]
            | some i => simp [hallsome i]
          have hc : S.card = t + 1 := by
            rw [heq]; simp [Fintype.card_option, Fintype.card_fin]
          omega
        · ext a; cases a with
          | none => simp [hnone]
          | some i => simp [hallsome i]
  · rintro rfl
    funext i
    rw [sum_dir_eval, goodSet_card]
    have hmem : some i ∈ GoodSet t := by
      unfold GoodSet
      split_ifs <;> simp
    rw [if_pos hmem, zmod2_natCast]
    by_cases hte : t % 2 = 0
    · simp only [if_pos hte, Pi.zero_apply]
      rw [if_neg (by omega)]
      exact zmod2_add_self 1
    · simp only [if_neg hte, Pi.zero_apply]
      rw [if_neg (by omega)]
      exact zmod2_add_self 1

lemma sum_dir_fun_eq_odd {t g : ℕ} (d : Fin g → Option (Fin t)) :
    (∑ k : Fin g, dir (d k)) =
      ∑ a ∈ Finset.univ.filter (fun a : Option (Fin t) =>
        (Finset.univ.filter (fun k : Fin g => d k = a)).card % 2 = 1), dir a := by
  classical
  have hfib : (∑ k : Fin g, dir (d k)) =
      ∑ a : Option (Fin t), ∑ k ∈ Finset.univ.filter (fun k : Fin g => d k = a), dir (d k) := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  rw [hfib]
  have hinner : ∀ a : Option (Fin t),
      (∑ k ∈ Finset.univ.filter (fun k : Fin g => d k = a), dir (d k)) =
        if (Finset.univ.filter (fun k : Fin g => d k = a)).card % 2 = 1 then dir a else 0 := by
    intro a
    have hcongr : (∑ k ∈ Finset.univ.filter (fun k : Fin g => d k = a), dir (d k)) =
        ∑ _k ∈ Finset.univ.filter (fun k : Fin g => d k = a), dir a := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [(Finset.mem_filter.1 hk).2]
    rw [hcongr, Finset.sum_const]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
    rw [zmod2_natCast]
    split_ifs with h1 h2 <;> simp_all
  simp_rw [hinner]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]

set_option maxHeartbeats 800000 in
lemma cycle_count {t : ℕ} (ht : 2 ≤ t) (u v : Q t) (huv : legal u v) :
    let g := t + (if t % 2 = 0 then 1 else 0)
    Nat.card {f : Fin g → Q t // (∀ i : Fin g, i.val = 0 → f i = u) ∧
      (∀ i : Fin g, i.val = 1 → f i = v) ∧
      ∀ i j : Fin g, j.val = (i.val + 1) % g → legal (f i) (f j)} =
      if t % 2 = 1 ∧ agree u v = 0 then 0 else Nat.factorial (g - 1) := by
  classical
  dsimp only
  set g := t + (if t % 2 = 0 then 1 else 0) with hg_def
  have hg_ge3 : 3 ≤ g := by
    dsimp only [g]; split_ifs <;> omega
  have hg_odd : g % 2 = 1 := by
    dsimp only [g]; split_ifs <;> omega
  obtain ⟨a0, ha0⟩ := (legal_iff_dir u v).1 huv
  have hagree0 : agree u v = 0 ↔ a0 = none := by
    rw [agree_dir u v a0 ha0]
    cases a0 <;> simp
  let Cyc := {f : Fin g → Q t // (∀ i : Fin g, i.val = 0 → f i = u) ∧
    (∀ i : Fin g, i.val = 1 → f i = v) ∧
    ∀ i j : Fin g, j.val = (i.val + 1) % g → legal (f i) (f j)}
  let DirSeq := {d : Fin g → Option (Fin t) // d ⟨0, by omega⟩ = a0 ∧ (∑ k : Fin g, dir (d k)) = 0}
  have heq_cyc_dir : Cyc ≃ DirSeq := by
    refine
      { toFun := fun ⟨f, hf0, hf1, hfl⟩ =>
          ⟨fun k => Classical.choose ((legal_iff_dir (f k) (f ⟨(k.val + 1) % g, Nat.mod_lt _ (by omega)⟩)).1
            (hfl k ⟨(k.val + 1) % g, Nat.mod_lt _ (by omega)⟩ rfl)), ?_, ?_⟩
        invFun := fun ⟨d, hd0, hdsum⟩ =>
          ⟨fun k => u + ∑ r ∈ Finset.univ.filter (fun r : Fin g => r.val < k.val), dir (d r),
            ?_, ?_, ?_⟩
        left_inv := ?_
        right_inv := ?_ }
    · have hspec := Classical.choose_spec
        ((legal_iff_dir (f ⟨0, by omega⟩) (f ⟨(0 + 1) % g, Nat.mod_lt _ (by omega)⟩)).1
          (hfl ⟨0, by omega⟩ ⟨(0 + 1) % g, Nat.mod_lt _ (by omega)⟩ rfl))
      have h0 : f ⟨0, by omega⟩ = u := hf0 ⟨0, by omega⟩ rfl
      have h1 : f ⟨(0 + 1) % g, Nat.mod_lt _ (by omega)⟩ = v := hf1 _ (Nat.mod_eq_of_lt (by omega))
      have hsum_eq : f ⟨(0 + 1) % g, Nat.mod_lt _ (by omega)⟩ + f ⟨0, by omega⟩ = dir a0 := by
        rw [h0, h1, ha0]
      exact dir_injective ht (hspec.symm.trans hsum_eq)
    · have hspec : ∀ k : Fin g,
          dir (Classical.choose ((legal_iff_dir (f k) (f ⟨(k.val + 1) % g, Nat.mod_lt _ (by omega)⟩)).1
            (hfl k ⟨(k.val + 1) % g, Nat.mod_lt _ (by omega)⟩ rfl))) =
          f ⟨(k.val + 1) % g, Nat.mod_lt _ (by omega)⟩ + f k := fun k =>
        (Classical.choose_spec ((legal_iff_dir (f k) (f ⟨(k.val + 1) % g, Nat.mod_lt _ (by omega)⟩)).1
          (hfl k ⟨(k.val + 1) % g, Nat.mod_lt _ (by omega)⟩ rfl))).symm
      simp_rw [hspec]
      rw [Finset.sum_add_distrib]
      let sh : Fin g ≃ Fin g :=
        { toFun := fun k => ⟨(k.val + 1) % g, Nat.mod_lt _ (by omega)⟩
          invFun := fun k => ⟨(k.val + g - 1) % g, Nat.mod_lt _ (by omega)⟩
          left_inv := fun k => by
            apply Fin.ext
            dsimp only
            by_cases hlt : k.val + 1 < g
            · rw [Nat.mod_eq_of_lt hlt, show k.val + 1 + g - 1 = k.val + g by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
            · have hk : k.val + 1 = g := by omega
              rw [hk, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          right_inv := fun k => by
            apply Fin.ext
            dsimp only
            have hklt := k.isLt
            by_cases h0 : k.val = 0
            · rw [h0]
              have h1 : (0 + g - 1) % g = g - 1 := by
                rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
              rw [h1, show g - 1 + 1 = g by omega, Nat.mod_self]
            · have h1 : (k.val + g - 1) % g = k.val - 1 := by
                rw [show k.val + g - 1 = (k.val - 1) + g by omega, Nat.add_mod_right]
                exact Nat.mod_eq_of_lt (by omega)
              rw [h1, show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt hklt] }
      have hreidx : (∑ k : Fin g, f (sh k)) = ∑ k : Fin g, f k := Equiv.sum_comp sh f
      change (∑ k : Fin g, f (sh k)) + (∑ k : Fin g, f k) = 0
      rw [hreidx]
      funext i
      simp only [Pi.add_apply, Pi.zero_apply, zmod2_add_self]
    · intro i hi
      dsimp only
      have hfilt : Finset.univ.filter (fun r : Fin g => r.val < i.val) = ∅ := by
        ext r; simp [hi]
      rw [hfilt, Finset.sum_empty, add_zero]
    · intro i hi
      dsimp only
      have hfilt : Finset.univ.filter (fun r : Fin g => r.val < i.val) = {⟨0, by omega⟩} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_singleton, hd0, ← ha0]
      funext j
      simp only [Pi.add_apply]
      rw [add_comm (v j), ← add_assoc, zmod2_add_self, zero_add]
    · intro i j hij
      dsimp only
      rw [legal_iff_dir]
      refine ⟨d i, ?_⟩
      by_cases hlt : i.val + 1 < g
      · have hjv : j.val = i.val + 1 := by rw [hij, Nat.mod_eq_of_lt hlt]
        have hfilt : Finset.univ.filter (fun r : Fin g => r.val < j.val) =
            insert i (Finset.univ.filter (fun r : Fin g => r.val < i.val)) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnot : i ∉ Finset.univ.filter (fun r : Fin g => r.val < i.val) := by simp
        rw [hfilt, Finset.sum_insert hnot]
        funext c
        simp only [Pi.add_apply]
        have h1 : (u c + (dir (d i) c + (∑ r ∈ Finset.univ.filter (fun r : Fin g => r.val < i.val), dir (d r)) c)) +
            (u c + (∑ r ∈ Finset.univ.filter (fun r : Fin g => r.val < i.val), dir (d r)) c) =
            (u c + u c) + ((∑ r ∈ Finset.univ.filter (fun r : Fin g => r.val < i.val), dir (d r)) c +
              (∑ r ∈ Finset.univ.filter (fun r : Fin g => r.val < i.val), dir (d r)) c) + dir (d i) c := by ring
        rw [h1, zmod2_add_self, zmod2_add_self, zero_add, zero_add]
      · have hiv : i.val = g - 1 := by omega
        have hjv : j.val = 0 := by rw [hij, show i.val + 1 = g by omega, Nat.mod_self]
        have hfj : Finset.univ.filter (fun r : Fin g => r.val < j.val) = ∅ := by
          ext r; simp [hjv]
        have hfi : insert i (Finset.univ.filter (fun r : Fin g => r.val < i.val)) = Finset.univ := by
          ext r
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.ext_iff]
          have := r.isLt; omega
        have hnot : i ∉ Finset.univ.filter (fun r : Fin g => r.val < i.val) := by simp
        have hsum_i : dir (d i) + ∑ r ∈ Finset.univ.filter (fun r : Fin g => r.val < i.val), dir (d r) = 0 := by
          calc dir (d i) + ∑ r ∈ Finset.univ.filter (fun r : Fin g => r.val < i.val), dir (d r)
              = ∑ r ∈ insert i (Finset.univ.filter (fun r : Fin g => r.val < i.val)), dir (d r) :=
                (Finset.sum_insert (f := fun r => dir (d r)) hnot).symm
            _ = ∑ r ∈ Finset.univ, dir (d r) := by rw [hfi]
            _ = 0 := hdsum
        rw [hfj, Finset.sum_empty, add_zero]
        funext c
        have hc := congrFun hsum_i c
        simp only [Pi.add_apply, Pi.zero_apply] at hc ⊢
        have hseq : (∑ r ∈ Finset.univ.filter (fun r : Fin g => r.val < i.val), dir (d r)) c = dir (d i) c :=
          ((zmod2_eq_iff_add_zero _ _).2 hc).symm
        rw [hseq, ← add_assoc, zmod2_add_self, zero_add]
    · rintro ⟨f, hf0, hf1, hfl⟩
      apply Subtype.ext
      funext k
      dsimp only
      rcases k with ⟨kv, hk⟩
      induction kv with
      | zero =>
        have hfilt : Finset.univ.filter (fun r : Fin g => r.val < 0) = ∅ := by ext r; simp
        simp only [hfilt, Finset.sum_empty, add_zero]
        exact (hf0 ⟨0, hk⟩ rfl).symm
      | succ kv ih =>
        have hih := ih (by omega)
        have hfilt : Finset.univ.filter (fun r : Fin g => r.val < kv + 1) =
            insert ⟨kv, by omega⟩ (Finset.univ.filter (fun r : Fin g => r.val < kv)) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnot : (⟨kv, by omega⟩ : Fin g) ∉ Finset.univ.filter (fun r : Fin g => r.val < kv) := by simp
        rw [hfilt, Finset.sum_insert hnot]
        have hspec := Classical.choose_spec
          ((legal_iff_dir (f ⟨kv, by omega⟩) (f ⟨(kv + 1) % g, Nat.mod_lt _ (by omega)⟩)).1
            (hfl ⟨kv, by omega⟩ ⟨(kv + 1) % g, Nat.mod_lt _ (by omega)⟩ rfl))
        have hmod : (⟨(kv + 1) % g, Nat.mod_lt _ (by omega)⟩ : Fin g) = ⟨kv + 1, hk⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hk)
        have hfeq : f ⟨(kv + 1) % g, Nat.mod_lt _ (by omega)⟩ = f ⟨kv + 1, hk⟩ := congrArg f hmod
        funext c
        have hc1 := congrFun hih c
        have hc2 := congrFun hspec c
        have hc3 := congrFun hfeq c
        simp only [Pi.add_apply] at hc1 hc2 ⊢
        rw [add_left_comm, hc1, ← hc2, hc3, add_assoc, zmod2_add_self, add_zero]
    · rintro ⟨d, hd0, hdsum⟩
      apply Subtype.ext
      funext k
      dsimp only
      have hdiff : (u + ∑ r ∈ Finset.univ.filter (fun r : Fin g => r.val < (k.val + 1) % g), dir (d r)) +
          (u + ∑ r ∈ Finset.univ.filter (fun r : Fin g => r.val < k.val), dir (d r)) = dir (d k) := by
        by_cases hlt : k.val + 1 < g
        · rw [Nat.mod_eq_of_lt hlt]
          have hfilt : Finset.univ.filter (fun r : Fin g => r.val < k.val + 1) =
              insert k (Finset.univ.filter (fun r : Fin g => r.val < k.val)) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
          have hnot : k ∉ Finset.univ.filter (fun r : Fin g => r.val < k.val) := by simp
          rw [hfilt, Finset.sum_insert hnot]
          funext c; simp only [Pi.add_apply]
          have h1 : (u c + (dir (d k) c + (∑ r ∈ Finset.univ.filter (fun r : Fin g => r.val < k.val), dir (d r)) c)) +
              (u c + (∑ r ∈ Finset.univ.filter (fun r : Fin g => r.val < k.val), dir (d r)) c) =
              (u c + u c) + ((∑ r ∈ Finset.univ.filter (fun r : Fin g => r.val < k.val), dir (d r)) c +
                (∑ r ∈ Finset.univ.filter (fun r : Fin g => r.val < k.val), dir (d r)) c) + dir (d k) c := by ring
          rw [h1, zmod2_add_self, zmod2_add_self, zero_add, zero_add]
        · have hkv : k.val = g - 1 := by omega
          rw [show k.val + 1 = g by omega, Nat.mod_self]
          have hfj : Finset.univ.filter (fun r : Fin g => r.val < 0) = ∅ := by ext r; simp
          have hfi : insert k (Finset.univ.filter (fun r : Fin g => r.val < k.val)) = Finset.univ := by
            ext r; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.ext_iff]
            have := r.isLt; omega
          have hnot : k ∉ Finset.univ.filter (fun r : Fin g => r.val < k.val) := by simp
          have hsum_k : dir (d k) + ∑ r ∈ Finset.univ.filter (fun r : Fin g => r.val < k.val), dir (d r) = 0 := by
            calc dir (d k) + ∑ r ∈ Finset.univ.filter (fun r : Fin g => r.val < k.val), dir (d r)
                = ∑ r ∈ insert k (Finset.univ.filter (fun r : Fin g => r.val < k.val)), dir (d r) :=
                  (Finset.sum_insert (f := fun r => dir (d r)) hnot).symm
              _ = ∑ r ∈ Finset.univ, dir (d r) := by rw [hfi]
              _ = 0 := hdsum
          rw [hfj, Finset.sum_empty, add_zero]
          funext c
          have hc := congrFun hsum_k c
          simp only [Pi.add_apply, Pi.zero_apply] at hc ⊢
          have hseq : (∑ r ∈ Finset.univ.filter (fun r : Fin g => r.val < k.val), dir (d r)) c = dir (d k) c :=
            ((zmod2_eq_iff_add_zero _ _).2 hc).symm
          rw [hseq, ← add_assoc, zmod2_add_self, zero_add]
      have hspec := Classical.choose_spec
        ((legal_iff_dir (u + ∑ r ∈ Finset.univ.filter (fun r : Fin g => r.val < k.val), dir (d r))
          (u + ∑ r ∈ Finset.univ.filter (fun r : Fin g => r.val < (k.val + 1) % g), dir (d r))).1
          ((legal_iff_dir _ _).2 ⟨d k, hdiff⟩))
      exact dir_injective ht (hspec.symm.trans hdiff)
  have hsum_iff_bij : ∀ d : Fin g → Option (Fin t),
      (∑ k : Fin g, dir (d k)) = 0 ↔
        (∀ k, d k ∈ GoodSet t) ∧ Function.Injective d := by
    intro d
    let S := Finset.univ.filter (fun a : Option (Fin t) =>
      (Finset.univ.filter (fun k : Fin g => d k = a)).card % 2 = 1)
    have hS_ne : S.Nonempty := by
      have htot : (∑ a : Option (Fin t), (Finset.univ.filter (fun k : Fin g => d k = a)).card) = g := by
        have h1 := Finset.card_eq_sum_card_fiberwise (f := d) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
        simpa [Fintype.card_fin] using h1.symm
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have heven : ∀ a : Option (Fin t), (Finset.univ.filter (fun k : Fin g => d k = a)).card % 2 = 0 := by
        intro a
        have hnot : a ∉ S := by rw [hempty]; simp
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        omega
      have hsum_even : (∑ a : Option (Fin t), (Finset.univ.filter (fun k : Fin g => d k = a)).card) % 2 = 0 := by
        have hdvd : 2 ∣ ∑ a : Option (Fin t), (Finset.univ.filter (fun k : Fin g => d k = a)).card :=
          Finset.dvd_sum (fun a _ => Nat.dvd_of_mod_eq_zero (heven a))
        exact Nat.mod_eq_zero_of_dvd hdvd
      omega
    constructor
    · intro hsum
      rw [sum_dir_fun_eq_odd d, sum_dir_eq_zero_iff ht S hS_ne] at hsum
      have hsub_img : GoodSet t ⊆ Finset.univ.image d := by
        intro a ha
        rw [← hsum] at ha
        have hpos : 0 < (Finset.univ.filter (fun k : Fin g => d k = a)).card := by
          simp only [S, Finset.mem_filter] at ha; omega
        obtain ⟨k, hk⟩ := Finset.card_pos.1 hpos
        exact Finset.mem_image.2 ⟨k, Finset.mem_univ k, (Finset.mem_filter.1 hk).2⟩
      have himg_card : (Finset.univ.image d).card ≤ g := by
        calc (Finset.univ.image d).card ≤ (Finset.univ : Finset (Fin g)).card := Finset.card_image_le
          _ = g := by simp
      have hgood_card : (GoodSet t).card = g := goodSet_card t
      have himg_eq : Finset.univ.image d = GoodSet t :=
        (Finset.eq_of_subset_of_card_le hsub_img (by omega)).symm
      refine ⟨fun k => himg_eq ▸ Finset.mem_image_of_mem d (Finset.mem_univ k), ?_⟩
      have hinj_on : Set.InjOn d (Finset.univ : Finset (Fin g)) :=
        Finset.injOn_of_card_image_eq (by rw [himg_eq, hgood_card, Finset.card_univ, Fintype.card_fin])
      intro k1 k2 h
      exact hinj_on (Finset.mem_univ k1) (Finset.mem_univ k2) h
    · rintro ⟨hmem, hinj⟩
      have hS_eq : S = GoodSet t := by
        have himg_sub : Finset.univ.image d ⊆ GoodSet t := by
          intro a ha
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 ha
          exact hmem k
        have himg_eq : Finset.univ.image d = GoodSet t :=
          Finset.eq_of_subset_of_card_le himg_sub (by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, goodSet_card])
        ext a
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases ha : a ∈ GoodSet t
        · rw [← himg_eq, Finset.mem_image] at ha
          obtain ⟨k, _, rfl⟩ := ha
          have hfilt : Finset.univ.filter (fun k' : Fin g => d k' = d k) = {k} := by
            ext k'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => hinj h, fun h => h ▸ rfl⟩
          simp [hfilt, hmem k]
        · have hfilt : Finset.univ.filter (fun k' : Fin g => d k' = a) = ∅ := by
            ext k'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            intro h; exact ha (h ▸ hmem k')
          simp [hfilt, ha]
      rw [sum_dir_fun_eq_odd d]
      change (∑ a ∈ S, dir a) = 0
      rw [hS_eq, (sum_dir_eq_zero_iff ht (GoodSet t) (Finset.card_pos.1 (by rw [goodSet_card]; omega))).2 rfl]
  rw [Nat.card_congr heq_cyc_dir]
  by_cases hbad : t % 2 = 1 ∧ agree u v = 0
  · rw [if_pos hbad]
    have ha0_none : a0 = none := hagree0.1 hbad.2
    have hnotmem : a0 ∉ GoodSet t := by
      rw [ha0_none]; unfold GoodSet; rw [if_neg (by omega)]; simp
    haveI : IsEmpty DirSeq := by
      refine ⟨fun ⟨d, hd0, hdsum⟩ => ?_⟩
      have ⟨hmem, _⟩ := (hsum_iff_bij d).1 hdsum
      exact hnotmem (hd0 ▸ hmem ⟨0, by omega⟩)
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
  · rw [if_neg hbad]
    have ha0_mem : a0 ∈ GoodSet t := by
      unfold GoodSet
      by_cases hte : t % 2 = 0
      · rw [if_pos hte]; exact Finset.mem_univ a0
      · rw [if_neg hte]
        have hne : a0 ≠ none := fun h => hbad ⟨by omega, hagree0.2 h⟩
        exact Finset.mem_erase.2 ⟨hne, Finset.mem_univ a0⟩
    let RemDom := {k : Fin g // k ≠ ⟨0, by omega⟩}
    let RemCod := {a : Option (Fin t) // a ∈ (GoodSet t).erase a0}
    have hdom_card : Fintype.card RemDom = g - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have hcod_card : Fintype.card RemCod = g - 1 := by
      rw [Fintype.card_coe, Finset.card_erase_of_mem ha0_mem, goodSet_card]
    let eDir : DirSeq ≃ (RemDom ≃ RemCod) :=
      { toFun := fun ⟨d, hd0, hdsum⟩ =>
          have hbij := (hsum_iff_bij d).1 hdsum
          Equiv.ofBijective
            (fun ⟨k, hk⟩ => ⟨d k, Finset.mem_erase.2 ⟨fun h => hk (hbij.2 (h.trans hd0.symm)), hbij.1 k⟩⟩)
            ((Fintype.bijective_iff_injective_and_card _).2
              ⟨fun ⟨k1, _⟩ ⟨k2, _⟩ h => Subtype.ext (hbij.2 (congrArg Subtype.val h)),
               by rw [hdom_card, hcod_card]⟩)
        invFun := fun e =>
          ⟨fun k => if hk : k = ⟨0, by omega⟩ then a0 else (e ⟨k, hk⟩).1,
            by simp,
            (hsum_iff_bij _).2
              ⟨fun k => by
                by_cases hk : k = ⟨0, by omega⟩
                · simp only [hk, ↓reduceDIte]; exact ha0_mem
                · simp only [hk, ↓reduceDIte]; exact Finset.mem_of_mem_erase (e ⟨k, hk⟩).2,
               fun k1 k2 h => by
                dsimp only at h
                by_cases h1 : k1 = ⟨0, by omega⟩ <;> by_cases h2 : k2 = ⟨0, by omega⟩
                · exact h1.trans h2.symm
                · simp only [h1, h2, ↓reduceDIte] at h
                  exfalso; exact (Finset.mem_erase.1 (e ⟨k2, h2⟩).2).1 h.symm
                · simp only [h1, h2, ↓reduceDIte] at h
                  exfalso; exact (Finset.mem_erase.1 (e ⟨k1, h1⟩).2).1 h
                · simp only [h1, h2, ↓reduceDIte] at h
                  have heq : e ⟨k1, h1⟩ = e ⟨k2, h2⟩ := Subtype.ext h
                  exact congrArg Subtype.val (e.injective heq)⟩⟩
        left_inv := fun ⟨d, hd0, hdsum⟩ => by
          apply Subtype.ext
          funext k
          dsimp only
          split_ifs with hk
          · rw [hk, hd0]
          · rfl
        right_inv := fun e => by
          ext ⟨k, hk⟩
          simp [hk] }
    rw [Nat.card_congr eDir, Nat.card_eq_fintype_card]
    have e1 : RemDom ≃ Fin (g - 1) := Fintype.equivFinOfCardEq hdom_card
    have e2 : RemCod ≃ Fin (g - 1) := Fintype.equivFinOfCardEq hcod_card
    have ePerm : (RemDom ≃ RemCod) ≃ Equiv.Perm (Fin (g - 1)) :=
      { toFun := fun f => e1.symm.trans (f.trans e2)
        invFun := fun p => e1.trans (p.trans e2.symm)
        left_inv := fun f => by ext x; simp
        right_inv := fun p => by ext x; simp }
    rw [Fintype.card_congr ePerm, Fintype.card_perm, Fintype.card_fin]

lemma ext_eq_of_aut {t m : ℕ} (H : SimpleGraph (Fin 2 ⊕ Fin m)) (u v w z : Q t)
    (φ : Q t ≃ Q t) (hpres : ∀ x y, legal (φ x) (φ y) ↔ legal x y)
    (hu : φ u = w) (hv : φ v = z) :
    Nat.card {f : (Fin 2 ⊕ Fin m) → Q t //
      f (Sum.inl 0) = u ∧ f (Sum.inl 1) = v ∧ ∀ i j, H.Adj i j → legal (f i) (f j)} =
    Nat.card {f : (Fin 2 ⊕ Fin m) → Q t //
      f (Sum.inl 0) = w ∧ f (Sum.inl 1) = z ∧ ∀ i j, H.Adj i j → legal (f i) (f j)} := by
  apply Nat.card_congr
  refine
    { toFun := fun ⟨f, h0, h1, hadj⟩ =>
        ⟨fun x => φ (f x), by dsimp only; rw [h0, hu], by dsimp only; rw [h1, hv],
          fun i j hij => (hpres _ _).2 (hadj i j hij)⟩
      invFun := fun ⟨f, h0, h1, hadj⟩ =>
        ⟨fun x => φ.symm (f x),
          by dsimp only; rw [h0, ← hu, φ.symm_apply_apply],
          by dsimp only; rw [h1, ← hv, φ.symm_apply_apply],
          fun i j hij => (hpres _ _).1 (by simpa using hadj i j hij)⟩
      left_inv := fun ⟨f, _, _, _⟩ => by apply Subtype.ext; funext x; simp
      right_inv := fun ⟨f, _, _, _⟩ => by apply Subtype.ext; funext x; simp }

def coordSwap {t : ℕ} (a b : Fin t) : Q t ≃ Q t :=
  { toFun := fun x i => x (Equiv.swap a b i)
    invFun := fun x i => x (Equiv.swap a b i)
    left_inv := fun x => by funext i; simp
    right_inv := fun x => by funext i; simp }

lemma coordSwap_pres_legal {t : ℕ} (a b : Fin t) (x y : Q t) :
    legal (coordSwap a b x) (coordSwap a b y) ↔ legal x y := by
  have hcard : agree (coordSwap a b x) (coordSwap a b y) = agree x y := by
    unfold agree coordSwap
    apply Finset.card_bij (fun i _ => Equiv.swap a b i)
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
    · intro i1 _ i2 _ h; exact (Equiv.swap a b).injective h
    · intro j hj; refine ⟨Equiv.swap a b j, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; simpa using hj
  simp [legal, hcard]

def evenFlip {t : ℕ} (ht : 2 ≤ t) : Q t ≃ Q t :=
  { toFun := fun x j => if j.val = 0 then ∑ r : Fin t, x r else x j
    invFun := fun x j => if j.val = 0 then ∑ r : Fin t, x r else x j
    left_inv := fun x => by
      funext j
      dsimp only
      split_ifs with hj
      · have h0 : j = ⟨0, by omega⟩ := Fin.ext hj
        rw [h0]
        have hsplit : (∑ r : Fin t, if r.val = 0 then ∑ s : Fin t, x s else x r) =
            (∑ s : Fin t, x s) + ∑ r ∈ Finset.univ.erase ⟨0, by omega⟩, x r := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin t))]
          simp only [↓reduceIte]
          congr 1
          apply Finset.sum_congr rfl
          intro r hr
          have hne : r.val ≠ 0 := fun h => (Finset.mem_erase.1 hr).1 (Fin.ext h)
          rw [if_neg hne]
        rw [hsplit]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin t))]
        rw [add_assoc, zmod2_add_self, add_zero]
      · rfl
    right_inv := fun x => by
      funext j
      dsimp only
      split_ifs with hj
      · have h0 : j = ⟨0, by omega⟩ := Fin.ext hj
        rw [h0]
        have hsplit : (∑ r : Fin t, if r.val = 0 then ∑ s : Fin t, x s else x r) =
            (∑ s : Fin t, x s) + ∑ r ∈ Finset.univ.erase ⟨0, by omega⟩, x r := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin t))]
          simp only [↓reduceIte]
          congr 1
          apply Finset.sum_congr rfl
          intro r hr
          have hne : r.val ≠ 0 := fun h => (Finset.mem_erase.1 hr).1 (Fin.ext h)
          rw [if_neg hne]
        rw [hsplit]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin t))]
        rw [add_assoc, zmod2_add_self, add_zero]
      · rfl }

lemma evenFlip_add {t : ℕ} (ht : 2 ≤ t) (x y : Q t) :
    evenFlip ht (x + y) = evenFlip ht x + evenFlip ht y := by
  funext j
  simp only [evenFlip, Equiv.coe_fn_mk, Pi.add_apply]
  split_ifs
  · exact Finset.sum_add_distrib
  · rfl

lemma evenFlip_dir {t : ℕ} (ht : 2 ≤ t) (heven : t % 2 = 0) (a : Option (Fin t)) :
    evenFlip ht (dir a) =
      match a with
      | none => dir (some ⟨0, by omega⟩)
      | some k => if k.val = 0 then dir none else dir (some k) := by
  cases a with
  | none =>
    funext j
    simp only [evenFlip, Equiv.coe_fn_mk, dir]
    by_cases h1 : j.val = 0
    · have h2 : j = ⟨0, by omega⟩ := Fin.ext h1
      simp only [h1, h2, ↓reduceIte]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, zmod2_natCast, if_pos heven]
    · have h2 : j ≠ ⟨0, by omega⟩ := fun h => h1 (congrArg Fin.val h)
      simp only [h1, h2, ↓reduceIte]
  | some k =>
    have hsumk : (∑ r : Fin t, dir (some k) r) = 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hk0 : dir (some k) k = 0 := by simp [dir]
      have hrest : ∑ r ∈ Finset.univ.erase k, dir (some k) r = ∑ _r ∈ Finset.univ.erase k, (1 : ZMod 2) := by
        apply Finset.sum_congr rfl
        intro r hr
        simp [dir, (Finset.mem_erase.1 hr).1]
      rw [hk0, zero_add, hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, zmod2_natCast, if_neg (by omega)]
    dsimp only
    by_cases hk : k.val = 0
    · rw [if_pos hk]
      funext j
      simp only [evenFlip, Equiv.coe_fn_mk, dir]
      by_cases h1 : j.val = 0
      · simp only [h1, ↓reduceIte]
        exact hsumk
      · have hne : j ≠ k := fun h => h1 (by rw [h, hk])
        simp only [h1, hne, ↓reduceIte]
    · rw [if_neg hk]
      funext j
      simp only [evenFlip, Equiv.coe_fn_mk, dir]
      by_cases h1 : j.val = 0
      · have h2 : j ≠ k := fun h => hk (by rw [← h, h1])
        simp only [h1, h2, ↓reduceIte]
        exact hsumk
      · simp only [h1, ↓reduceIte]

lemma evenFlip_pres_legal {t : ℕ} (ht : 2 ≤ t) (heven : t % 2 = 0) (x y : Q t) :
    legal (evenFlip ht x) (evenFlip ht y) ↔ legal x y := by
  have hfwd : ∀ a b : Q t, legal a b → legal (evenFlip ht a) (evenFlip ht b) := by
    intro a b hab
    rw [legal_iff_dir] at hab ⊢
    obtain ⟨d, hd⟩ := hab
    rw [← evenFlip_add ht, hd, evenFlip_dir ht heven d]
    cases d with
    | none => exact ⟨some ⟨0, by omega⟩, rfl⟩
    | some k =>
      dsimp only
      split_ifs
      · exact ⟨none, rfl⟩
      · exact ⟨some k, rfl⟩
  constructor
  · intro h
    have h2 := hfwd _ _ h
    have hx : evenFlip ht (evenFlip ht x) = x := (evenFlip ht).left_inv x
    have hy : evenFlip ht (evenFlip ht y) = y := (evenFlip ht).left_inv y
    rw [hx, hy] at h2
    exact h2
  · exact hfwd x y

lemma exists_legal_aut {t : ℕ} (ht : 2 ≤ t) (u v w z : Q t)
    (huv : legal u v) (hwz : legal w z)
    (hcond : t % 2 = 0 ∨ agree u v = agree w z) :
    ∃ φ : Q t ≃ Q t, (∀ x y, legal (φ x) (φ y) ↔ legal x y) ∧ φ u = w ∧ φ v = z := by
  have htrans : ∀ c : Q t, ∃ τ : Q t ≃ Q t, (∀ x y, legal (τ x) (τ y) ↔ legal x y) ∧ ∀ x, τ x = x + c := by
    intro c
    refine ⟨⟨fun x => x + c, fun x => x + c,
      fun x => by funext i; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero],
      fun x => by funext i; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]⟩, ?_, fun _ => rfl⟩
    intro x y
    simp only [Equiv.coe_fn_mk, legal_iff_dir]
    have hsum : (y + c) + (x + c) = y + x := by
      funext i; simp only [Pi.add_apply]
      have h1 : (y i + c i) + (x i + c i) = (y i + x i) + (c i + c i) := by ring
      rw [h1, zmod2_add_self, add_zero]
    rw [hsum]
  obtain ⟨a, ha⟩ := (legal_iff_dir u v).1 huv
  obtain ⟨b, hb⟩ := (legal_iff_dir w z).1 hwz
  have hex0 : ∃ ψ : Q t ≃ Q t, (∀ x y, legal (ψ x) (ψ y) ↔ legal x y) ∧ ψ 0 = 0 ∧ ψ (dir a) = dir b := by
    have hswap : ∀ i j : Fin t,
        ∃ ψ : Q t ≃ Q t, (∀ x y, legal (ψ x) (ψ y) ↔ legal x y) ∧ ψ 0 = 0 ∧ ψ (dir (some i)) = dir (some j) := by
      intro i j
      refine ⟨coordSwap i j, coordSwap_pres_legal i j, by funext r; rfl, ?_⟩
      funext r
      simp only [coordSwap, Equiv.coe_fn_mk, dir]
      by_cases hrj : r = j
      · subst hrj; simp
      · have hne : Equiv.swap i j r ≠ i := by
          intro h
          have := (Equiv.swap i j).injective (h.trans (Equiv.swap_apply_right i j).symm)
          exact hrj this
        simp [hrj, hne]
    cases a with
    | none =>
      cases b with
      | none => exact ⟨Equiv.refl _, fun _ _ => Iff.rfl, rfl, rfl⟩
      | some j =>
        have heven : t % 2 = 0 := by
          rcases hcond with h | h
          · exact h
          · simp only [agree_dir u v none ha, agree_dir w z (some j) hb] at h; omega
        obtain ⟨ψ2, hψ2, hψ20, hψ2d⟩ := hswap ⟨0, by omega⟩ j
        refine ⟨(evenFlip ht).trans ψ2,
          fun x y => (hψ2 _ _).trans (evenFlip_pres_legal ht heven x y), ?_, ?_⟩
        · simp only [Equiv.trans_apply]
          have h0 : evenFlip ht 0 = 0 := by funext r; simp [evenFlip]
          rw [h0, hψ20]
        · simp only [Equiv.trans_apply, evenFlip_dir ht heven none, hψ2d]
    | some i =>
      cases b with
      | none =>
        have heven : t % 2 = 0 := by
          rcases hcond with h | h
          · exact h
          · simp only [agree_dir u v (some i) ha, agree_dir w z none hb] at h; omega
        obtain ⟨ψ1, hψ1, hψ10, hψ1d⟩ := hswap i ⟨0, by omega⟩
        refine ⟨ψ1.trans (evenFlip ht),
          fun x y => (evenFlip_pres_legal ht heven _ _).trans (hψ1 x y), ?_, ?_⟩
        · simp only [Equiv.trans_apply, hψ10]
          funext r; simp [evenFlip]
        · simp only [Equiv.trans_apply, hψ1d, evenFlip_dir ht heven (some ⟨0, by omega⟩)]
          simp
      | some j => exact hswap i j
  obtain ⟨τ1, hτ1, hτ1_eq⟩ := htrans u
  obtain ⟨ψ, hψ, hψ0, hψd⟩ := hex0
  obtain ⟨τ2, hτ2, hτ2_eq⟩ := htrans w
  refine ⟨τ1.trans (ψ.trans τ2),
    fun x y => (hτ2 _ _).trans ((hψ _ _).trans (hτ1 x y)), ?_, ?_⟩
  · simp only [Equiv.trans_apply, hτ1_eq, hτ2_eq]
    have huu : u + u = 0 := by funext i; exact zmod2_add_self (u i)
    rw [huu, hψ0, zero_add]
  · simp only [Equiv.trans_apply, hτ1_eq, hτ2_eq, ha, hψd, ← hb]
    funext i; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]

lemma main_proof :
    let F := ZMod 2
    ∀ t : ℕ, 2 ≤ t →
      let Q := Fin t → F
      let agree := fun (u v : Q) => (Finset.univ.filter (fun i => u i = v i)).card
      let legal := fun (u v : Q) => agree u v ≤ 1
      let g := t + (if t % 2 = 0 then 1 else 0)
      let ext := fun (m : ℕ) (H : SimpleGraph (Fin 2 ⊕ Fin m)) (u v : Q) =>
        Nat.card {f : (Fin 2 ⊕ Fin m) → Q //
          f (Sum.inl 0) = u ∧ f (Sum.inl 1) = v ∧ ∀ i j, H.Adj i j → legal (f i) (f j)}
      let cycle := fun (u v : Q) =>
        Nat.card {f : Fin g → Q // (∀ i : Fin g, i.val = 0 → f i = u) ∧
          (∀ i : Fin g, i.val = 1 → f i = v) ∧
          ∀ i j : Fin g, j.val = (i.val+1) % g → legal (f i) (f j)}
      (∀ u v : Q, legal u v →
        cycle u v = (if t % 2 = 1 ∧ agree u v = 0 then 0 else Nat.factorial (g-1))) ∧
      ∀ u v w z : Q, legal u v → legal w z →
        ((∀ (m : ℕ) (H : SimpleGraph (Fin 2 ⊕ Fin m)),
            H.Adj (Sum.inl 0) (Sum.inl 1) → ext m H u v = ext m H w z)
          ↔ t % 2 = 0 ∨ agree u v = agree w z) := by
  intro F t ht Q' agree' legal' g ext' cycle'
  have hcyc : ∀ u v : Q t, legal u v →
      cycle' u v = (if t % 2 = 1 ∧ agree u v = 0 then 0 else Nat.factorial (g - 1)) :=
    fun u v huv => cycle_count ht u v huv
  refine ⟨hcyc, ?_⟩
  intro u v w z huv hwz
  constructor
  · intro hext
    by_contra hnot
    push_neg at hnot
    obtain ⟨hodd_ne, hagr_ne⟩ := hnot
    have hodd : t % 2 = 1 := by omega
    have hg_ge3 : 3 ≤ g := by dsimp only [g]; split_ifs <;> omega
    let m := g - 2
    let e : (Fin 2 ⊕ Fin m) ≃ Fin g :=
      { toFun := fun x => match x with
          | Sum.inl i => ⟨i.val, by have := i.isLt; omega⟩
          | Sum.inr k => ⟨k.val + 2, by have := k.isLt; omega⟩
        invFun := fun k =>
          if hk : k.val < 2 then Sum.inl ⟨k.val, hk⟩
          else Sum.inr ⟨k.val - 2, by have := k.isLt; omega⟩
        left_inv := fun x => by
          cases x with
          | inl i => simp [i.isLt]
          | inr k => simp [show ¬(k.val + 2 < 2) by omega]
        right_inv := fun k => by
          dsimp only
          split_ifs with hk
          · rfl
          · apply Fin.ext; dsimp only; omega }
    let H : SimpleGraph (Fin 2 ⊕ Fin m) :=
      { Adj := fun x y =>
          (e y).val = ((e x).val + 1) % g ∨ (e x).val = ((e y).val + 1) % g
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun x h => by
          have hx := (e x).isLt
          rcases h with h | h <;>
          (by_cases hlt : (e x).val + 1 < g
           · rw [Nat.mod_eq_of_lt hlt] at h; omega
           · rw [show (e x).val + 1 = g by omega, Nat.mod_self] at h; omega)⟩ }
    have hadj01 : H.Adj (Sum.inl 0) (Sum.inl 1) := by
      left
      simp only [e, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, zero_add]
      exact (Nat.mod_eq_of_lt (by omega)).symm
    have hext_eq_cyc : ∀ a b : Q t, ext' m H a b = cycle' a b := by
      intro a b
      apply Nat.card_congr
      refine
        { toFun := fun ⟨f, h0, h1, hf⟩ =>
            ⟨fun k => f (e.symm k),
              fun i hi => by
                dsimp only
                have he0 : e.symm i = Sum.inl 0 := by
                  apply e.injective; rw [e.apply_symm_apply]; apply Fin.ext; exact hi
                rw [he0, h0],
              fun i hi => by
                dsimp only
                have he1 : e.symm i = Sum.inl 1 := by
                  apply e.injective; rw [e.apply_symm_apply]; apply Fin.ext; exact hi
                rw [he1, h1],
              fun i j hij => hf (e.symm i) (e.symm j) (Or.inl (by simpa [e.apply_symm_apply] using hij))⟩
          invFun := fun ⟨f, h0, h1, hf⟩ =>
            ⟨fun x => f (e x),
              h0 (e (Sum.inl 0)) rfl,
              h1 (e (Sum.inl 1)) rfl,
              fun x y hxy => by
                rcases hxy with h1 | h2
                · exact hf (e x) (e y) h1
                · exact legal_symm (hf (e y) (e x) h2)⟩
          left_inv := fun ⟨f, _, _, _⟩ => by apply Subtype.ext; funext x; simp
          right_inv := fun ⟨f, _, _, _⟩ => by apply Subtype.ext; funext k; simp }
    have hceq : cycle' u v = cycle' w z := by
      rw [← hext_eq_cyc u v, ← hext_eq_cyc w z]
      exact hext m H hadj01
    rw [hcyc u v huv, hcyc w z hwz] at hceq
    have huv_le : agree u v ≤ 1 := huv
    have hwz_le : agree w z ≤ 1 := hwz
    have hagr_ne' : agree u v ≠ agree w z := hagr_ne
    have hfac_pos : 0 < Nat.factorial (g - 1) := Nat.factorial_pos _
    by_cases hu0 : agree u v = 0
    · have hw1 : agree w z ≠ 0 := by omega
      simp [hodd, hu0, hw1] at hceq
      omega
    · have hw0 : agree w z = 0 := by omega
      simp [hodd, hu0, hw0] at hceq
      omega
  · intro hcond m H _
    obtain ⟨φ, hpres, hu, hv⟩ := exists_legal_aut ht u v w z huv hwz hcond
    exact ext_eq_of_aut H u v w z φ hpres hu hv

end PEqualNP.Outside.L_lib_1957_aux

theorem PEqualNP.Outside.L_lib_1957 : (let F := ZMod 2
∀ t : ℕ, 2 ≤ t →
  let Q := Fin t → F
  let agree := fun (u v : Q) => (Finset.univ.filter (fun i => u i = v i)).card
  let legal := fun (u v : Q) => agree u v ≤ 1
  let g := t + (if t % 2 = 0 then 1 else 0)
  let ext := fun (m : ℕ) (H : SimpleGraph (Fin 2 ⊕ Fin m)) (u v : Q) =>
    Nat.card {f : (Fin 2 ⊕ Fin m) → Q //
      f (Sum.inl 0) = u ∧ f (Sum.inl 1) = v ∧ ∀ i j, H.Adj i j → legal (f i) (f j)}
  let cycle := fun (u v : Q) =>
    Nat.card {f : Fin g → Q // (∀ i : Fin g, i.val = 0 → f i = u) ∧
      (∀ i : Fin g, i.val = 1 → f i = v) ∧
      ∀ i j : Fin g, j.val = (i.val+1) % g → legal (f i) (f j)}
  (∀ u v : Q, legal u v →
    cycle u v = (if t % 2 = 1 ∧ agree u v = 0 then 0 else Nat.factorial (g-1))) ∧
  ∀ u v w z : Q, legal u v → legal w z →
    ((∀ (m : ℕ) (H : SimpleGraph (Fin 2 ⊕ Fin m)),
        H.Adj (Sum.inl 0) (Sum.inl 1) → ext m H u v = ext m H w z)
      ↔ t % 2 = 0 ∨ agree u v = agree w z)) :=
  PEqualNP.Outside.L_lib_1957_aux.main_proof
