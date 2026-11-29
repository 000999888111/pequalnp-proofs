import PEqualNP.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_2332_aux

lemma decide_eq_inst (P : Prop) (d1 d2 : Decidable P) :
    @decide P d1 = @decide P d2 := by
  rw [Subsingleton.elim d1 d2]

lemma image_eq_inst {α β : Type*} (d1 d2 : DecidableEq β) (f : α → β) (s : Finset α) :
    @Finset.image α β d1 f s = @Finset.image α β d2 f s := by
  rw [Subsingleton.elim d1 d2]

lemma dec_eq_iff (P Q : Prop) (d1 : Decidable P) (d2 : Decidable Q) (h : P ↔ Q) :
    @decide P d1 = @decide Q d2 := by
  by_cases hp : P
  · have hq : Q := h.mp hp
    rw [@decide_eq_true P d1 hp, @decide_eq_true Q d2 hq]
  · have hq : ¬Q := fun hq => hp (h.mpr hq)
    rw [@decide_eq_false P d1 hp, @decide_eq_false Q d2 hq]

def ideal3 {t w : Nat} (I : Finset (Fin t × Fin w × Fin w)) : Prop :=
  ∀ a x y u v, (a, x, y) ∈ I → u ≤ x → v ≤ y → (a, u, v) ∈ I

lemma ideal3_congr {t w : Nat} {I1 I2 : Finset (Fin t × Fin w × Fin w)}
    (h : ∀ x, x ∈ I1 ↔ x ∈ I2) : ideal3 I1 → ideal3 I2 := by
  intro hi a x y u v hm hux hvy
  exact (h _).mp (hi a x y u v ((h _).mpr hm) hux hvy)

lemma sum_filter_disjoint {α ι : Type*} [DecidableEq ι] (L : List α)
    (T : Finset ι) (P : ι → α → Prop) [∀ i, DecidablePred (P i)]
    (hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ x, ¬(P i x ∧ P j x)) :
    (L.filter (fun x => decide (∃ i ∈ T, P i x))).length =
    ∑ i ∈ T, (L.filter (fun x => decide (P i x))).length := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filter_cons]
    by_cases hex : ∃ i ∈ T, P i a
    · rcases hex with ⟨i0, hi0T, hi0a⟩
      rw [if_pos (decide_eq_true ⟨i0, hi0T, hi0a⟩)]
      simp only [List.length_cons, ih]
      have h1 : ∑ i ∈ T, (if decide (P i a) = true then a :: List.filter (fun x => decide (P i x)) tl
          else List.filter (fun x => decide (P i x)) tl).length =
          ∑ i ∈ T, ((if i = i0 then 1 else 0) + (tl.filter (fun x => decide (P i x))).length) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        by_cases heq : i = i0
        · subst heq
          rw [if_pos (decide_eq_true hi0a), if_pos rfl]
          simp [Nat.add_comm]
        · have hnot : ¬P i a := fun h => hdisj i hi i0 hi0T heq a ⟨h, hi0a⟩
          rw [if_neg (by simp [hnot]), if_neg heq, zero_add]
      rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq' T i0, if_pos hi0T]
      omega
    · rw [if_neg (by simp [hex]), ih]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hnot : ¬P i a := fun h => hex ⟨i, hi, h⟩
      rw [if_neg (by simp [hnot])]

lemma sum_filter_le_length {α ι : Type*} [DecidableEq ι] (L : List α)
    (T : Finset ι) (P : ι → α → Prop) [∀ i, DecidablePred (P i)]
    (hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ x, ¬(P i x ∧ P j x)) :
    ∑ i ∈ T, (L.filter (fun x => decide (P i x))).length ≤ L.length := by
  rw [← sum_filter_disjoint L T P hdisj]
  exact List.length_filter_le _ _

lemma exists_min_le_avg {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → Nat) :
    ∃ i : ι, Fintype.card ι * c i ≤ ∑ j : ι, c j := by
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset ι) c Finset.univ_nonempty
  refine ⟨i, ?_⟩
  calc Fintype.card ι * c i = ∑ _j : ι, c i := by simp
    _ ≤ ∑ j : ι, c j := Finset.sum_le_sum fun j _ => hmin j (Finset.mem_univ j)

lemma select_cheap_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → Nat) (next E D A : Nat)
    (hD : 0 < D) (hnext_le : next ≤ Fintype.card ι)
    (hsum : D * (∑ i : ι, c i) ≤ A)
    (hbudget : next + A / D ≤ Fintype.card ι ∨ next * A < (E + 1) * D * Fintype.card ι) :
    ∃ S : Finset ι, S.card = next ∧ ∑ i ∈ S, c i ≤ E := by
  rcases hbudget with hzero | havg
  · let Z0 : Finset ι := Finset.univ.filter (fun i => c i = 0)
    let Pos : Finset ι := Finset.univ.filter (fun i => 0 < c i)
    have hdisj : Disjoint Z0 Pos := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Z0, Pos, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    have hunion : Z0 ∪ Pos = Finset.univ := by
      ext i
      simp only [Z0, Pos, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    have hcard_sum : Z0.card + Pos.card = Fintype.card ι := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hpos_le : Pos.card ≤ ∑ i : ι, c i := by
      calc Pos.card = ∑ _i ∈ Pos, 1 := by simp
        _ ≤ ∑ i ∈ Pos, c i := Finset.sum_le_sum fun i hi => by
            simp only [Pos, Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega
        _ ≤ ∑ i : ι, c i := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hsum_div : ∑ i : ι, c i ≤ A / D := (Nat.le_div_iff_mul_le hD).mpr (by rw [Nat.mul_comm]; exact hsum)
    have hnext_Z0 : next ≤ Z0.card := by omega
    obtain ⟨S, hSZ0, hScard⟩ := Finset.exists_subset_card_eq hnext_Z0
    refine ⟨S, hScard, ?_⟩
    have hS0 : ∑ i ∈ S, c i = 0 := Finset.sum_eq_zero fun i hi => by
      have := hSZ0 hi
      simp only [Z0, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    rw [hS0]; exact Nat.zero_le _
  · by_cases htot : Fintype.card ι = 0
    · have hnext0 : next = 0 := by omega
      exact ⟨∅, by simp [hnext0], by simp⟩
    · have hPne : (Finset.powersetCard next (Finset.univ : Finset ι)).Nonempty := by
        obtain ⟨S, _, hSc⟩ := Finset.exists_subset_card_eq (show next ≤ (Finset.univ : Finset ι).card by simpa using hnext_le)
        exact ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hSc⟩⟩
      obtain ⟨S, hSmem, hSmin⟩ := Finset.exists_min_image _ (fun T : Finset ι => ∑ i ∈ T, c i) hPne
      have hScard : S.card = next := (Finset.mem_powersetCard.mp hSmem).2
      have hpair : ∀ i ∈ S, ∀ j ∈ Finset.univ \ S, c i ≤ c j := by
        intro i hi j hj
        have hjnot : j ∉ S := (Finset.mem_sdiff.mp hj).2
        let T : Finset ι := insert j (S.erase i)
        have hj_not_er : j ∉ S.erase i := fun h => hjnot (Finset.mem_of_mem_erase h)
        have hTcard : T.card = next := by
          dsimp only [T]
          rw [Finset.card_insert_of_notMem hj_not_er, Finset.card_erase_of_mem hi, hScard]
          have : 0 < S.card := Finset.card_pos.mpr ⟨i, hi⟩
          omega
        have hTmem : T ∈ Finset.powersetCard next (Finset.univ : Finset ι) :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩
        have hle := hSmin T hTmem
        have hST : ∑ x ∈ T, c x + c i = ∑ x ∈ S, c x + c j := by
          dsimp only [T]
          rw [Finset.sum_insert hj_not_er]
          have her := Finset.add_sum_erase S c hi
          omega
        omega
      have hcross : (Finset.univ \ S).card * (∑ i ∈ S, c i) ≤ S.card * (∑ j ∈ Finset.univ \ S, c j) := by
        have h1 : ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, c i ≤ ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, c j :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpair i hi j hj
        have hL : ∑ i ∈ S, ∑ _j ∈ Finset.univ \ S, c i = (Finset.univ \ S).card * (∑ i ∈ S, c i) := by
          simp only [Finset.sum_const, smul_eq_mul]
          rw [← Finset.mul_sum]
        have hR : ∑ _i ∈ S, ∑ j ∈ Finset.univ \ S, c j = S.card * (∑ j ∈ Finset.univ \ S, c j) := by
          simp only [Finset.sum_const, smul_eq_mul]
        rw [hL, hR] at h1
        exact h1
      have hcomp_card : (Finset.univ \ S).card + S.card = Fintype.card ι := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
        omega
      have hcomp_sum : ∑ i ∈ S, c i + ∑ j ∈ Finset.univ \ S, c j = ∑ i : ι, c i := by
        rw [Nat.add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
      have havg_ineq : Fintype.card ι * (∑ i ∈ S, c i) ≤ next * (∑ i : ι, c i) := by
        rw [hScard] at hcross hcomp_card
        calc Fintype.card ι * (∑ i ∈ S, c i)
            = ((Finset.univ \ S).card + next) * (∑ i ∈ S, c i) := by rw [hcomp_card]
          _ = (Finset.univ \ S).card * (∑ i ∈ S, c i) + next * (∑ i ∈ S, c i) := Nat.add_mul _ _ _
          _ ≤ next * (∑ j ∈ Finset.univ \ S, c j) + next * (∑ i ∈ S, c i) := Nat.add_le_add_right hcross _
          _ = next * (∑ i ∈ S, c i + ∑ j ∈ Finset.univ \ S, c j) := by ring
          _ = next * (∑ i : ι, c i) := by rw [hcomp_sum]
      have hmul : (∑ i ∈ S, c i) * (D * Fintype.card ι) < (E + 1) * (D * Fintype.card ι) := by
        calc (∑ i ∈ S, c i) * (D * Fintype.card ι)
            = D * (Fintype.card ι * (∑ i ∈ S, c i)) := by ring
          _ ≤ D * (next * (∑ i : ι, c i)) := Nat.mul_le_mul_left D havg_ineq
          _ = next * (D * (∑ i : ι, c i)) := by ring
          _ ≤ next * A := Nat.mul_le_mul_left next hsum
          _ < (E + 1) * D * Fintype.card ι := havg
          _ = (E + 1) * (D * Fintype.card ι) := by ring
      have hpos : 0 < D * Fintype.card ι := Nat.mul_pos hD (by omega)
      have hlt : ∑ i ∈ S, c i < E + 1 := Nat.lt_of_mul_lt_mul_right hmul
      exact ⟨S, hScard, by omega⟩

def remWidth (h R : Nat) (k : Fin R → Nat) (r : Nat) : Nat :=
  h * ∏ j ∈ Finset.univ.filter (fun j : Fin R => r ≤ j.val), k j

lemma remWidth_zero (h R : Nat) (k : Fin R → Nat) :
    remWidth h R k 0 = h * ∏ j : Fin R, k j := by
  unfold remWidth
  congr 1
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext j; simp

lemma remWidth_R (h R : Nat) (k : Fin R → Nat) :
    remWidth h R k R = h := by
  unfold remWidth
  have hempty : Finset.univ.filter (fun j : Fin R => R ≤ j.val) = ∅ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega
  rw [hempty, Finset.prod_empty, Nat.mul_one]

lemma remWidth_succ (h R : Nat) (k : Fin R → Nat) (r : Nat) (hr : r < R) :
    remWidth h R k r = k ⟨r, hr⟩ * remWidth h R k (r + 1) := by
  unfold remWidth
  have hins : Finset.univ.filter (fun j : Fin R => r ≤ j.val) =
      insert (⟨r, hr⟩ : Fin R) (Finset.univ.filter (fun j : Fin R => r + 1 ≤ j.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : (⟨r, hr⟩ : Fin R) ∉ Finset.univ.filter (fun j : Fin R => r + 1 ≤ j.val) := by
    simp
  rw [hins, Finset.prod_insert hnot]
  ring

lemma remWidth_pos (h R : Nat) (hh : 0 < h) (k : Fin R → Nat) (hk : ∀ j, 0 < k j) (r : Nat) :
    0 < remWidth h R k r := by
  unfold remWidth
  exact Nat.mul_pos hh (Finset.prod_pos fun j _ => hk j)

lemma main_proof_2332 (m n h R : Nat) (hh : 0 < h)
    (A E k l : Fin R → Nat) (p : Nat → Nat)
    (hp0 : p 0 = m) (hppos : ∀ i, i ≤ R → 0 < p i)
    (hprod : h * (∏ i, k i) ≤ n)
    (hstep : ∀ i : Fin R, 0 < l i ∧ l i ≤ k i ∧
      (let D := 2 * (k i - l i) + 1
       let total := p i.val * l i
       let next := p (i.val + 1)
       next ≤ total ∧ (next + A i / D ≤ total ∨ next * A i < (E i + 1) * D * total)))
    (P : List (List (Option Bool)) → List (Fin m × Fin n × Fin n))
    (hP : ∀ (i : Fin R) (past : List (List (Option Bool))), past.length = i.val → (P past).length ≤ A i) :
    let X := Fin m × Fin n × Fin n
    let Y := List (Option Bool)
    let Z := Fin (p R) × Fin h × Fin h
    ∃ (y : Nat → Y) (base : Finset X) (embed : Z → X),
      Function.Injective embed ∧ Disjoint base (Finset.univ.image embed) ∧
      (∃ (block : Fin (p R) → Fin m) (dx dy : Fin (p R) → Nat),
        ∀ a u v, (embed (a, u, v)).1 = block a ∧
          (embed (a, u, v)).2.1.val = dx a + u.val ∧ (embed (a, u, v)).2.2.val = dy a + v.val) ∧
      ∀ J : Finset Z, ideal3 J →
        let I := base ∪ J.image embed
        ideal3 I ∧ ∀ i : Fin R,
          let bank := P (List.ofFn (fun j : Fin i.val => y j.val))
          let z := y i.val
          z.length = bank.length ∧ (z.filter (fun x => decide (x = none))).length ≤ E i ∧
            ∀ pair ∈ z.zip bank, pair.1 = none ∨ pair.1 = some (decide (pair.2 ∈ I)) := by
  let X := Fin m × Fin n × Fin n
  let Y := List (Option Bool)
  have hkpos : ∀ i : Fin R, 0 < k i := fun i => lt_of_lt_of_le (hstep i).1 (hstep i).2.1
  have hinv : ∀ r ≤ R,
      let w := remWidth h R k r
      ∃ (y : Nat → Y) (base : Finset X) (block : Fin (p r) → Fin m) (dx dy : Fin (p r) → Nat)
        (hbd : ∀ a, dx a + w ≤ n ∧ dy a + w ≤ n),
        let emb : Fin (p r) × Fin w × Fin w → X := fun q =>
          (block q.1, ⟨dx q.1 + q.2.1.val, lt_of_lt_of_le (Nat.add_lt_add_left q.2.1.isLt _) (hbd q.1).1⟩,
                      ⟨dy q.1 + q.2.2.val, lt_of_lt_of_le (Nat.add_lt_add_left q.2.2.isLt _) (hbd q.1).2⟩)
        Function.Injective emb ∧
        Disjoint base (Finset.univ.image emb) ∧
        (∀ J : Finset (Fin (p r) × Fin w × Fin w), ideal3 J → ideal3 (base ∪ J.image emb)) ∧
        (∀ i : Fin R, i.val < r →
          let bank := P (List.ofFn (fun j : Fin i.val => y j.val))
          let z := y i.val
          z.length = bank.length ∧ (z.filter (fun x => decide (x = none))).length ≤ E i ∧
            ∀ pair ∈ z.zip bank, pair.1 = none ∨
              (pair.2 ∉ Finset.univ.image emb ∧ pair.1 = some (decide (pair.2 ∈ base)))) := by
    intro r
    induction r with
    | zero =>
      intro _
      have hw0 : remWidth h R k 0 ≤ n := by rw [remWidth_zero]; exact hprod
      let block0 : Fin (p 0) → Fin m := fun a => ⟨a.val, hp0 ▸ a.isLt⟩
      refine ⟨fun _ => [], ∅, block0, fun _ => 0, fun _ => 0, fun _ => ⟨by simpa, by simpa⟩, ?_, ?_, ?_, ?_⟩
      · intro ⟨a1, u1, v1⟩ ⟨a2, u2, v2⟩ heq
        have h1 : (block0 a1).val = (block0 a2).val := congrArg (fun z : X => z.1.val) heq
        have h2 : 0 + u1.val = 0 + u2.val := congrArg (fun z : X => z.2.1.val) heq
        have h3 : 0 + v1.val = 0 + v2.val := congrArg (fun z : X => z.2.2.val) heq
        simp only [block0, zero_add] at h1 h2 h3
        exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3))
      · simp
      · intro J hJ a x y u v hmem hux hvy
        simp only [Finset.empty_union, Finset.mem_image] at hmem ⊢
        rcases hmem with ⟨⟨a0, u0, v0⟩, hmemJ, heq⟩
        simp only [Prod.mk.injEq, Fin.ext_iff, block0, zero_add] at heq
        have hu_lt : u.val < remWidth h R k 0 := lt_of_le_of_lt (show u.val ≤ x.val from hux) (heq.2.1 ▸ u0.isLt)
        have hv_lt : v.val < remWidth h R k 0 := lt_of_le_of_lt (show v.val ≤ y.val from hvy) (heq.2.2 ▸ v0.isLt)
        refine ⟨(a0, ⟨u.val, hu_lt⟩, ⟨v.val, hv_lt⟩), ?_, ?_⟩
        · exact hJ a0 u0 v0 ⟨u.val, hu_lt⟩ ⟨v.val, hv_lt⟩ hmemJ
            (show u.val ≤ u0.val by omega) (show v.val ≤ v0.val by omega)
        · exact Prod.ext (Fin.ext heq.1) (Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp)))
      · intro i hi; omega
    | succ r ih =>
      intro hr_le
      have hr_lt : r < R := hr_le
      obtain ⟨y, base, block, dx, dy, hbd, hinj, hdisj, hideal, htrans⟩ := ih (Nat.le_of_lt hr_lt)
      let ir : Fin R := ⟨r, hr_lt⟩
      let w := remWidth h R k r
      let w' := remWidth h R k (r + 1)
      have hw_eq : w = k ir * w' := remWidth_succ h R k r hr_lt
      have hw'_pos : 0 < w' := remWidth_pos h R hh k hkpos (r + 1)
      obtain ⟨hl_pos, hl_le, hnext_le, hbudget⟩ := hstep ir
      let D := 2 * (k ir - l ir) + 1
      have hD_pos : 0 < D := by dsimp only [D]; omega
      let emb : Fin (p r) × Fin w × Fin w → X := fun q =>
        (block q.1, ⟨dx q.1 + q.2.1.val, lt_of_lt_of_le (Nat.add_lt_add_left q.2.1.isLt _) (hbd q.1).1⟩,
                    ⟨dy q.1 + q.2.2.val, lt_of_lt_of_le (Nat.add_lt_add_left q.2.2.isLt _) (hbd q.1).2⟩)
      let bank_r : List X := P (List.ofFn (fun j : Fin r => y j.val))
      have hbank_len : bank_r.length ≤ A ir := hP ir _ (by simp [ir])
      have hw_bound : ∀ (tu : Nat) (_ : tu < k ir) (u : Fin w'), tu * w' + u.val < w := by
        intro tu htu u
        rw [hw_eq]
        have h1 : (tu + 1) * w' ≤ k ir * w' := Nat.mul_le_mul_right w' htu
        have h2 : (tu + 1) * w' = tu * w' + w' := by ring
        have h3 := u.isLt
        omega
      let d_val (t : Fin D) : Nat := (l ir - 1) + t.val
      let u_start (t : Fin D) : Nat := if d_val t < k ir then 0 else d_val t - (k ir - 1)
      let u_coord (t : Fin D) (j : Fin (l ir)) : Nat := u_start t + j.val
      let v_coord (t : Fin D) (j : Fin (l ir)) : Nat := d_val t - u_coord t j
      have hcoord_prop : ∀ (t : Fin D) (j : Fin (l ir)),
          u_coord t j < k ir ∧ v_coord t j < k ir ∧ u_coord t j + v_coord t j = d_val t := by
        intro t j
        have ht := t.isLt
        have hj := j.isLt
        dsimp only [u_coord, v_coord, u_start, d_val, D] at ht ⊢
        split_ifs <;> omega
      let inSubTile (a : Fin (p r)) (tu tv : Nat) (x : X) : Prop :=
        x.1 = block a ∧
        dx a + tu * w' ≤ x.2.1.val ∧ x.2.1.val < dx a + (tu + 1) * w' ∧
        dy a + tv * w' ≤ x.2.2.val ∧ x.2.2.val < dy a + (tv + 1) * w'
      have hinSubTile_emb : ∀ (a : Fin (p r)) (tu tv : Nat) (htu : tu < k ir) (htv : tv < k ir) (x : X),
          inSubTile a tu tv x →
          ∃ (u v : Fin w'),
            x = emb (a, ⟨tu * w' + u.val, hw_bound tu htu u⟩, ⟨tv * w' + v.val, hw_bound tv htv v⟩) := by
        intro a tu tv htu htv x ⟨h1, h2, h3, h4, h5⟩
        have hu : x.2.1.val - (dx a + tu * w') < w' := by
          have : (tu + 1) * w' = tu * w' + w' := by ring
          omega
        have hv : x.2.2.val - (dy a + tv * w') < w' := by
          have : (tv + 1) * w' = tv * w' + w' := by ring
          omega
        refine ⟨⟨x.2.1.val - (dx a + tu * w'), hu⟩, ⟨x.2.2.val - (dy a + tv * w'), hv⟩, ?_⟩
        exact Prod.ext h1 (Prod.ext (Fin.ext (by dsimp only [emb]; omega)) (Fin.ext (by dsimp only [emb]; omega)))
      have hdisj_tiles : ∀ (t1 t2 : Fin D) (a1 a2 : Fin (p r)) (j1 j2 : Fin (l ir)),
          (t1, a1, j1) ≠ (t2, a2, j2) → ∀ x : X,
          ¬(inSubTile a1 (u_coord t1 j1) (v_coord t1 j1) x ∧ inSubTile a2 (u_coord t2 j2) (v_coord t2 j2) x) := by
        intro t1 t2 a1 a2 j1 j2 hne x hboth
        have h1 := hboth.1
        have h2 := hboth.2
        obtain ⟨hu1, hv1, hs1⟩ := hcoord_prop t1 j1
        obtain ⟨hu2, hv2, hs2⟩ := hcoord_prop t2 j2
        obtain ⟨u1, v1, hx1⟩ := hinSubTile_emb a1 _ _ hu1 hv1 x h1
        obtain ⟨u2, v2, hx2⟩ := hinSubTile_emb a2 _ _ hu2 hv2 x h2
        have hq := hinj (hx1.symm.trans hx2)
        have ha : a1 = a2 := congrArg Prod.fst hq
        have hxu : u_coord t1 j1 * w' + u1.val = u_coord t2 j2 * w' + u2.val :=
          congrArg (fun z => z.2.1.val) hq
        have hxv : v_coord t1 j1 * w' + v1.val = v_coord t2 j2 * w' + v2.val :=
          congrArg (fun z => z.2.2.val) hq
        have htu : u_coord t1 j1 = u_coord t2 j2 := by
          have hq1 : (u_coord t1 j1 * w' + u1.val) / w' = u_coord t1 j1 := by
            rw [Nat.mul_comm, Nat.mul_add_div hw'_pos, Nat.div_eq_of_lt u1.isLt, Nat.add_zero]
          have hq2 : (u_coord t2 j2 * w' + u2.val) / w' = u_coord t2 j2 := by
            rw [Nat.mul_comm, Nat.mul_add_div hw'_pos, Nat.div_eq_of_lt u2.isLt, Nat.add_zero]
          rw [← hq1, hxu, hq2]
        have htv : v_coord t1 j1 = v_coord t2 j2 := by
          have hq1 : (v_coord t1 j1 * w' + v1.val) / w' = v_coord t1 j1 := by
            rw [Nat.mul_comm, Nat.mul_add_div hw'_pos, Nat.div_eq_of_lt v1.isLt, Nat.add_zero]
          have hq2 : (v_coord t2 j2 * w' + v2.val) / w' = v_coord t2 j2 := by
            rw [Nat.mul_comm, Nat.mul_add_div hw'_pos, Nat.div_eq_of_lt v2.isLt, Nat.add_zero]
          rw [← hq1, hxv, hq2]
        have ht : t1 = t2 := Fin.ext (by
          have : d_val t1 = d_val t2 := by omega
          dsimp only [d_val] at this; omega)
        subst ht
        have hj : j1 = j2 := Fin.ext (by dsimp only [u_coord] at htu; omega)
        exact hne (Prod.ext rfl (Prod.ext ha hj))
      let tileHits (t : Fin D) (idx : Fin (p r) × Fin (l ir)) : Nat :=
        (bank_r.filter (fun x => decide (inSubTile idx.1 (u_coord t idx.2) (v_coord t idx.2) x))).length
      let diagCost (t : Fin D) : Nat := ∑ idx : Fin (p r) × Fin (l ir), tileHits t idx
      have htot_cost : ∑ t : Fin D, diagCost t ≤ A ir := by
        calc ∑ t : Fin D, diagCost t
            = ∑ q : Fin D × (Fin (p r) × Fin (l ir)), tileHits q.1 q.2 := by
              rw [Fintype.sum_prod_type]
          _ ≤ bank_r.length := by
              refine sum_filter_le_length bank_r Finset.univ
                (fun (q : Fin D × (Fin (p r) × Fin (l ir))) x =>
                  inSubTile q.2.1 (u_coord q.1 q.2.2) (v_coord q.1 q.2.2) x) ?_
              intro q1 _ q2 _ hne x
              exact hdisj_tiles q1.1 q2.1 q1.2.1 q2.2.1 q1.2.2 q2.2.2 (fun h => hne (by
                rcases q1 with ⟨t1, a1, j1⟩; rcases q2 with ⟨t2, a2, j2⟩
                simp only [Prod.mk.injEq] at h ⊢; exact h)) x
          _ ≤ A ir := hbank_len
      haveI : Nonempty (Fin D) := ⟨⟨0, hD_pos⟩⟩
      obtain ⟨tstar, htstar⟩ := exists_min_le_avg diagCost
      rw [Fintype.card_fin] at htstar
      have htstar_A : D * ∑ idx : Fin (p r) × Fin (l ir), tileHits tstar idx ≤ A ir :=
        le_trans htstar htot_cost
      have hcard_idx : Fintype.card (Fin (p r) × Fin (l ir)) = p r * l ir := by
        simp [Fintype.card_prod]
      obtain ⟨S, hScard, hScost⟩ := select_cheap_subset (tileHits tstar) (p (r + 1)) (E ir) D (A ir) hD_pos
        (by rw [hcard_idx]; exact hnext_le) htstar_A (by rw [hcard_idx]; exact hbudget)
      let eqS : Fin (p (r + 1)) ≃ {idx : Fin (p r) × Fin (l ir) // idx ∈ S} :=
        Fintype.equivOfCardEq (by simp [hScard])
      let par (a' : Fin (p (r + 1))) : Fin (p r) := (eqS a').1.1
      let ttu (a' : Fin (p (r + 1))) : Nat := u_coord tstar (eqS a').1.2
      let ttv (a' : Fin (p (r + 1))) : Nat := v_coord tstar (eqS a').1.2
      let block' (a' : Fin (p (r + 1))) : Fin m := block (par a')
      let dx' (a' : Fin (p (r + 1))) : Nat := dx (par a') + ttu a' * w'
      let dy' (a' : Fin (p (r + 1))) : Nat := dy (par a') + ttv a' * w'
      have hbd' : ∀ a', dx' a' + w' ≤ n ∧ dy' a' + w' ≤ n := by
        intro a'
        obtain ⟨hu, hv, _⟩ := hcoord_prop tstar (eqS a').1.2
        have h1 : (ttu a' + 1) * w' ≤ k ir * w' := Nat.mul_le_mul_right w' hu
        have h2 : (ttv a' + 1) * w' ≤ k ir * w' := Nat.mul_le_mul_right w' hv
        have h1' : (ttu a' + 1) * w' = ttu a' * w' + w' := by ring
        have h2' : (ttv a' + 1) * w' = ttv a' * w' + w' := by ring
        have hb := hbd (par a')
        dsimp only [dx', dy']
        constructor
        · omega
        · omega
      let lift (q : Fin (p (r + 1)) × Fin w' × Fin w') : Fin (p r) × Fin w × Fin w :=
        (par q.1,
         ⟨ttu q.1 * w' + q.2.1.val, hw_bound (ttu q.1) (hcoord_prop tstar (eqS q.1).1.2).1 q.2.1⟩,
         ⟨ttv q.1 * w' + q.2.2.val, hw_bound (ttv q.1) (hcoord_prop tstar (eqS q.1).1.2).2.1 q.2.2⟩)
      let emb' : Fin (p (r + 1)) × Fin w' × Fin w' → X := fun q =>
        (block' q.1, ⟨dx' q.1 + q.2.1.val, lt_of_lt_of_le (Nat.add_lt_add_left q.2.1.isLt _) (hbd' q.1).1⟩,
                     ⟨dy' q.1 + q.2.2.val, lt_of_lt_of_le (Nat.add_lt_add_left q.2.2.isLt _) (hbd' q.1).2⟩)
      have hemb'_eq : ∀ q, emb' q = emb (lift q) := by
        intro q
        exact Prod.ext rfl (Prod.ext (Fin.ext (by dsimp only [emb', emb, lift, dx']; omega))
                                     (Fin.ext (by dsimp only [emb', emb, lift, dy']; omega)))
      have hlift_inj : Function.Injective lift := by
        intro q1 q2 heq
        have hpar : par q1.1 = par q2.1 := congrArg (fun z : Fin (p r) × Fin w × Fin w => z.1) heq
        have hxu : ttu q1.1 * w' + q1.2.1.val = ttu q2.1 * w' + q2.2.1.val :=
          congrArg (fun z : Fin (p r) × Fin w × Fin w => z.2.1.val) heq
        have hxv : ttv q1.1 * w' + q1.2.2.val = ttv q2.1 * w' + q2.2.2.val :=
          congrArg (fun z : Fin (p r) × Fin w × Fin w => z.2.2.val) heq
        have htu : ttu q1.1 = ttu q2.1 := by
          have h1 : (ttu q1.1 * w' + q1.2.1.val) / w' = ttu q1.1 := by
            rw [Nat.mul_comm, Nat.mul_add_div hw'_pos, Nat.div_eq_of_lt q1.2.1.isLt, Nat.add_zero]
          have h2 : (ttu q2.1 * w' + q2.2.1.val) / w' = ttu q2.1 := by
            rw [Nat.mul_comm, Nat.mul_add_div hw'_pos, Nat.div_eq_of_lt q2.2.1.isLt, Nat.add_zero]
          rw [← h1, hxu, h2]
        have hj : (eqS q1.1).1.2 = (eqS q2.1).1.2 := Fin.ext (by dsimp only [ttu, u_coord] at htu; omega)
        have ha' : q1.1 = q2.1 := eqS.injective (Subtype.ext (Prod.ext hpar hj))
        rw [ha'] at hxu hxv
        exact Prod.ext ha' (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      have hinj' : Function.Injective emb' := by
        intro q1 q2 heq
        rw [hemb'_eq, hemb'_eq] at heq
        exact hlift_inj (hinj heq)
      let fill : Finset (Fin (p r) × Fin w × Fin w) :=
        Finset.univ.filter (fun q => q.2.1.val / w' + q.2.2.val / w' < d_val tstar)
      let base' : Finset X := base ∪ fill.image emb
      have hact'_sub : Finset.univ.image emb' ⊆ Finset.univ.image emb := by
        intro x hx
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
        rcases hx with ⟨q, rfl⟩
        exact ⟨lift q, (hemb'_eq q).symm⟩
      have hdisj' : Disjoint base' (Finset.univ.image emb') := by
        rw [Finset.disjoint_left]
        intro x hxb hxa
        simp only [base', Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hxb hxa
        rcases hxa with ⟨q, rfl⟩
        rcases hxb with hbase | ⟨q0, hq0f, hq0eq⟩
        · exact (Finset.disjoint_left.mp hdisj hbase) (hact'_sub (Finset.mem_image_of_mem emb' (Finset.mem_univ q)))
        · rw [hemb'_eq] at hq0eq
          have hql := hinj hq0eq
          subst hql
          simp only [fill, Finset.mem_filter, Finset.mem_univ, true_and] at hq0f
          have h1 : (lift q).2.1.val / w' = ttu q.1 := by
            dsimp only [lift]
            rw [Nat.mul_comm, Nat.mul_add_div hw'_pos, Nat.div_eq_of_lt q.2.1.isLt, Nat.add_zero]
          have h2 : (lift q).2.2.val / w' = ttv q.1 := by
            dsimp only [lift]
            rw [Nat.mul_comm, Nat.mul_add_div hw'_pos, Nat.div_eq_of_lt q.2.2.isLt, Nat.add_zero]
          have hsum_d := (hcoord_prop tstar (eqS q.1).1.2).2.2
          rw [h1, h2] at hq0f
          dsimp only [ttu, ttv] at hq0f
          omega
      have hideal' : ∀ J : Finset (Fin (p (r + 1)) × Fin w' × Fin w'), ideal3 J → ideal3 (base' ∪ J.image emb') := by
        intro J hJ
        let Jlift : Finset (Fin (p r) × Fin w × Fin w) := fill ∪ J.image lift
        have heq_set : base' ∪ J.image emb' = base ∪ Jlift.image emb := by
          dsimp only [base', Jlift]
          rw [Finset.image_union, Finset.union_assoc]
          congr 2
          ext x
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨q, hq, rfl⟩; exact ⟨lift q, ⟨q, hq, rfl⟩, (hemb'_eq q).symm⟩
          · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q, hq, hemb'_eq q⟩
        rw [heq_set]
        refine hideal Jlift ?_
        intro a x y u v hmem hux hvy
        simp only [Jlift, Finset.mem_union, fill, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hmem ⊢
        have hqx : u.val / w' ≤ x.val / w' := Nat.div_le_div_right hux
        have hqy : v.val / w' ≤ y.val / w' := Nat.div_le_div_right hvy
        rcases hmem with hfill | ⟨⟨a', u0, v0⟩, hmemJ, hlift_eq⟩
        · left; omega
        · have ha_eq : par a' = a := congrArg Prod.fst hlift_eq
          have hx_eq : ttu a' * w' + u0.val = x.val := congrArg (fun z => z.2.1.val) hlift_eq
          have hy_eq : ttv a' * w' + v0.val = y.val := congrArg (fun z => z.2.2.val) hlift_eq
          have hxq : x.val / w' = ttu a' := by
            rw [← hx_eq, Nat.mul_comm, Nat.mul_add_div hw'_pos, Nat.div_eq_of_lt u0.isLt, Nat.add_zero]
          have hyq : y.val / w' = ttv a' := by
            rw [← hy_eq, Nat.mul_comm, Nat.mul_add_div hw'_pos, Nat.div_eq_of_lt v0.isLt, Nat.add_zero]
          have hd_eq : ttu a' + ttv a' = d_val tstar := (hcoord_prop tstar (eqS a').1.2).2.2
          by_cases hlt : u.val / w' + v.val / w' < d_val tstar
          · left; exact hlt
          · right
            have huq : u.val / w' = ttu a' := by omega
            have hvq : v.val / w' = ttv a' := by omega
            have hu_mod : u.val = ttu a' * w' + u.val % w' := by
              have := Nat.div_add_mod u.val w'; rw [huq, Nat.mul_comm] at this; omega
            have hv_mod : v.val = ttv a' * w' + v.val % w' := by
              have := Nat.div_add_mod v.val w'; rw [hvq, Nat.mul_comm] at this; omega
            let u' : Fin w' := ⟨u.val % w', Nat.mod_lt u.val hw'_pos⟩
            let v' : Fin w' := ⟨v.val % w', Nat.mod_lt v.val hw'_pos⟩
            refine ⟨(a', u', v'), hJ a' u0 v0 u' v' hmemJ
              (show u'.val ≤ u0.val by dsimp only [u']; omega)
              (show v'.val ≤ v0.val by dsimp only [v']; omega), ?_⟩
            exact Prod.ext ha_eq (Prod.ext (Fin.ext (by dsimp only [lift, u']; omega))
                                           (Fin.ext (by dsimp only [lift, v']; omega)))
      have hact'_iff : ∀ x : X, x ∈ Finset.univ.image emb' ↔
          ∃ idx ∈ S, inSubTile idx.1 (u_coord tstar idx.2) (v_coord tstar idx.2) x := by
        intro x
        constructor
        · intro hx
          simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
          rcases hx with ⟨⟨a', u, v⟩, rfl⟩
          refine ⟨(eqS a').1, (eqS a').2, ?_⟩
          refine ⟨rfl, ?_, ?_, ?_, ?_⟩
          · dsimp only [emb', dx', ttu, par]; omega
          · dsimp only [emb', dx', ttu, par]
            have : (u_coord tstar (eqS a').1.2 + 1) * w' = u_coord tstar (eqS a').1.2 * w' + w' := by ring
            omega
          · dsimp only [emb', dy', ttv, par]; omega
          · dsimp only [emb', dy', ttv, par]
            have : (v_coord tstar (eqS a').1.2 + 1) * w' = v_coord tstar (eqS a').1.2 * w' + w' := by ring
            omega
        · rintro ⟨idx, hidxS, htile⟩
          let a' : Fin (p (r + 1)) := eqS.symm ⟨idx, hidxS⟩
          have ha'_eq : (eqS a').1 = idx := congrArg Subtype.val (eqS.apply_symm_apply ⟨idx, hidxS⟩)
          obtain ⟨hu, hv, _⟩ := hcoord_prop tstar idx.2
          obtain ⟨u, v, hx_eq⟩ := hinSubTile_emb idx.1 _ _ hu hv x htile
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          refine ⟨(a', u, v), ?_⟩
          rw [hemb'_eq, hx_eq]
          congr 1
          exact Prod.ext (by dsimp only [lift, par]; rw [ha'_eq])
            (Prod.ext (Fin.ext (by dsimp only [lift, ttu]; rw [ha'_eq]))
                      (Fin.ext (by dsimp only [lift, ttv]; rw [ha'_eq])))
      let zr : Y := bank_r.map (fun x => if x ∈ Finset.univ.image emb' then none else some (decide (x ∈ base')))
      let y' : Nat → Y := fun j => if j = r then zr else y j
      refine ⟨y', base', block', dx', dy', hbd', hinj', hdisj', hideal', ?_⟩
      intro i hi_lt
      have hhist_eq : List.ofFn (fun j : Fin i.val => y' j.val) = List.ofFn (fun j : Fin i.val => y j.val) := by
        congr 1; funext j
        dsimp only [y']
        rw [if_neg (by omega)]
      by_cases hir : i.val = r
      · have hi_eq : i = ir := Fin.ext hir
        subst hi_eq
        have hyr : y' ir.val = zr := by dsimp only [y', ir]; rw [if_pos rfl]
        rw [hhist_eq, hyr]
        have hbank_eq : P (List.ofFn (fun j : Fin ir.val => y j.val)) = bank_r := rfl
        rw [hbank_eq]
        refine ⟨by simp [zr], ?_, ?_⟩
        · have hfilt : (zr.filter (fun o => decide (o = none))).length =
              (bank_r.filter (fun x => decide (x ∈ Finset.univ.image emb'))).length := by
            dsimp only [zr]
            induction bank_r with
            | nil => simp
            | cons a tl ihtl =>
              simp only [List.map_cons, List.filter_cons]
              by_cases ha : a ∈ Finset.univ.image emb'
              · rw [if_pos ha, if_pos (by decide), if_pos (decide_eq_true ha)]
                exact congrArg Nat.succ ihtl
              · rw [if_neg ha, if_neg (by simp), if_neg (by rw [decide_eq_false ha]; decide)]
                exact ihtl
          rw [hfilt]
          have hfilt_eq : (bank_r.filter (fun x => decide (x ∈ Finset.univ.image emb'))).length =
              (bank_r.filter (fun x => decide (∃ idx ∈ S, inSubTile idx.1 (u_coord tstar idx.2) (v_coord tstar idx.2) x))).length := by
            congr 1
            refine List.filter_congr fun x _ => ?_
            simp [hact'_iff x]
          rw [hfilt_eq, sum_filter_disjoint bank_r S (fun idx x => inSubTile idx.1 (u_coord tstar idx.2) (v_coord tstar idx.2) x)]
          · exact hScost
          · intro idx1 _ idx2 _ hne x
            exact hdisj_tiles tstar tstar idx1.1 idx2.1 idx1.2 idx2.2 (fun h => hne (by
              rcases idx1 with ⟨a1, j1⟩; rcases idx2 with ⟨a2, j2⟩
              simp only [Prod.mk.injEq] at h ⊢; exact h.2)) x
        · intro pair hmem
          have hzip : ∀ (L : List X), pair ∈ (L.map (fun x => if x ∈ Finset.univ.image emb' then none else some (decide (x ∈ base')))).zip L →
              pair.1 = none ∨ (pair.2 ∉ Finset.univ.image emb' ∧ pair.1 = some (decide (pair.2 ∈ base'))) := by
            intro L hL
            induction L with
            | nil => simp at hL
            | cons a tl ihtl =>
              simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hL
              rcases hL with rfl | htl
              · by_cases ha : a ∈ Finset.univ.image emb'
                · left; simp [ha]
                · right; simp [ha]
              · exact ihtl htl
          exact hzip bank_r hmem
      · have hilt : i.val < r := by omega
        have hyi : y' i.val = y i.val := by dsimp only [y']; rw [if_neg hir]
        rw [hhist_eq, hyi]
        obtain ⟨hlen, heras, hzip⟩ := htrans i hilt
        refine ⟨hlen, heras, fun pair hmem => ?_⟩
        rcases hzip pair hmem with hnone | ⟨hnotact, hval⟩
        · exact Or.inl hnone
        · right
          refine ⟨fun h => hnotact (hact'_sub h), ?_⟩
          have hbase_iff : pair.2 ∈ base' ↔ pair.2 ∈ base := by
            simp only [base', Finset.mem_union, or_iff_left_iff_imp]
            intro hf
            exfalso
            apply hnotact
            simp only [Finset.mem_image, Finset.mem_univ, true_and] at hf ⊢
            rcases hf with ⟨q, _, hqeq⟩
            exact ⟨q, hqeq⟩
          rw [hval]
          congr 1
          simp [hbase_iff]
  obtain ⟨y, base, block, dx, dy, hbd, hinj, hdisj, hideal, htrans⟩ := hinv R le_rfl
  have hwR : remWidth h R k R = h := remWidth_R h R k
  let castW : Fin h → Fin (remWidth h R k R) := fun u => ⟨u.val, Nat.lt_of_lt_of_eq u.isLt hwR.symm⟩
  let embR : Fin (p R) × Fin h × Fin h → X := fun q =>
    (block q.1, ⟨dx q.1 + q.2.1.val, lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq q.2.1.isLt hwR.symm) _) (hbd q.1).1⟩,
                ⟨dy q.1 + q.2.2.val, lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq q.2.2.isLt hwR.symm) _) (hbd q.1).2⟩)
  let embOrig : Fin (p R) × Fin (remWidth h R k R) × Fin (remWidth h R k R) → X := fun q =>
    (block q.1, ⟨dx q.1 + q.2.1.val, lt_of_lt_of_le (Nat.add_lt_add_left q.2.1.isLt _) (hbd q.1).1⟩,
                ⟨dy q.1 + q.2.2.val, lt_of_lt_of_le (Nat.add_lt_add_left q.2.2.isLt _) (hbd q.1).2⟩)
  have hemb_eq : ∀ q : Fin (p R) × Fin h × Fin h, embR q = embOrig (q.1, castW q.2.1, castW q.2.2) :=
    fun _ => rfl
  have himg_eq : Finset.univ.image embR = Finset.univ.image embOrig := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, rfl⟩; exact ⟨(q.1, castW q.2.1, castW q.2.2), rfl⟩
    · rintro ⟨⟨a, u, v⟩, rfl⟩
      exact ⟨(a, ⟨u.val, Nat.lt_of_lt_of_eq u.isLt hwR⟩, ⟨v.val, Nat.lt_of_lt_of_eq v.isLt hwR⟩), rfl⟩
  refine ⟨y, base, embR, ?_, ?_, ⟨block, dx, dy, fun a u v => ⟨rfl, rfl, rfl⟩⟩, ?_⟩
  · intro q1 q2 heq
    rw [hemb_eq, hemb_eq] at heq
    have hq := hinj heq
    exact Prod.ext (congrArg (fun z : Fin (p R) × Fin (remWidth h R k R) × Fin (remWidth h R k R) => z.1) hq)
      (Prod.ext (Fin.ext (congrArg (fun z : Fin (p R) × Fin (remWidth h R k R) × Fin (remWidth h R k R) => z.2.1.val) hq))
                (Fin.ext (congrArg (fun z : Fin (p R) × Fin (remWidth h R k R) × Fin (remWidth h R k R) => z.2.2.val) hq)))
  · rw [himg_eq]; exact hdisj
  · intro J hJ
    let J' : Finset (Fin (p R) × Fin (remWidth h R k R) × Fin (remWidth h R k R)) :=
      J.image (fun q => (q.1, castW q.2.1, castW q.2.2))
    have hJ'_img : J.image embR = J'.image embOrig := by
      ext x
      simp only [J', Finset.mem_image]
      constructor
      · rintro ⟨q, hq, rfl⟩; exact ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q, hq, rfl⟩
    have hJ'_ideal : ideal3 J' := by
      intro a x y u v hmem hux hvy
      simp only [J', Finset.mem_image] at hmem ⊢
      rcases hmem with ⟨⟨a0, u0, v0⟩, hmemJ, heq⟩
      have ha0 : a0 = a := congrArg (fun z : Fin (p R) × Fin (remWidth h R k R) × Fin (remWidth h R k R) => z.1) heq
      have hu0 : u0.val = x.val := congrArg (fun z : Fin (p R) × Fin (remWidth h R k R) × Fin (remWidth h R k R) => z.2.1.val) heq
      have hv0 : v0.val = y.val := congrArg (fun z : Fin (p R) × Fin (remWidth h R k R) × Fin (remWidth h R k R) => z.2.2.val) heq
      subst ha0
      let u1 : Fin h := ⟨u.val, Nat.lt_of_lt_of_eq u.isLt hwR⟩
      let v1 : Fin h := ⟨v.val, Nat.lt_of_lt_of_eq v.isLt hwR⟩
      refine ⟨(a0, u1, v1), hJ a0 u0 v0 u1 v1 hmemJ (show u1.val ≤ u0.val by dsimp only [u1]; omega)
        (show v1.val ≤ v0.val by dsimp only [v1]; omega), ?_⟩
      exact Prod.ext rfl (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
    refine ⟨by rw [hJ'_img]; exact hideal J' hJ'_ideal, fun i => ?_⟩
    obtain ⟨hlen, heras, hzip⟩ := htrans i i.isLt
    refine ⟨hlen, heras, fun pair hmem => ?_⟩
    rcases hzip pair hmem with hnone | ⟨hnotact, hval⟩
    · exact Or.inl hnone
    · right
      have hI_iff : pair.2 ∈ base ∪ J.image embR ↔ pair.2 ∈ base := by
        simp only [Finset.mem_union, or_iff_left_iff_imp]
        intro hj
        exfalso
        apply hnotact
        rw [← himg_eq]
        exact Finset.image_subset_image (Finset.subset_univ J) hj
      rw [hval]
      congr 1
      simp [hI_iff]

end PEqualNP.Outside.L_lib_2332_aux

theorem PEqualNP.Outside.L_lib_2332 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m n h R : Nat, 0 < h →
  let X := Fin m × Fin n × Fin n
  let ideal := fun {t w : Nat} (I : Finset (Fin t × Fin w × Fin w)) =>
    ∀ a x y u v, (a,x,y) ∈ I → u ≤ x → v ≤ y → (a,u,v) ∈ I
  let Y := List (Option Bool)
  ∀ (A E k l : Fin R → Nat) (p : Nat → Nat),
    p 0 = m → (∀ i, i ≤ R → 0 < p i) → h * (∏ i, k i) ≤ n →
    (∀ i : Fin R, 0 < l i ∧ l i ≤ k i ∧
      (let D := 2*(k i-l i)+1
       let total := p i.val * l i
       let next := p (i.val+1)
       next ≤ total ∧ (next + A i / D ≤ total ∨ next * A i < (E i+1)*D*total))) →
    ∀ P : List Y → List X,
      (∀ (i : Fin R) (past : List Y), past.length = i.val → (P past).length ≤ A i) →
      let Z := Fin (p R) × Fin h × Fin h
      ∃ (y : Nat → Y) (base : Finset X) (embed : Z → X),
        Function.Injective embed ∧ Disjoint base (Finset.univ.image embed) ∧
        (∃ (block : Fin (p R) → Fin m) (dx dy : Fin (p R) → Nat),
          ∀ a u v, (embed (a,u,v)).1 = block a ∧
            (embed (a,u,v)).2.1.val = dx a + u.val ∧ (embed (a,u,v)).2.2.val = dy a + v.val) ∧
        ∀ J : Finset Z, ideal J →
          let I := base ∪ J.image embed
          ideal I ∧ ∀ i : Fin R,
            let bank := P (List.ofFn (fun j : Fin i.val => y j.val))
            let z := y i.val
            z.length = bank.length ∧ (z.filter (fun x => decide (x = none))).length ≤ E i ∧
              ∀ pair ∈ z.zip bank, pair.1 = none ∨ pair.1 = some (decide (pair.2 ∈ I))) := by
  intro m n h R hh X ideal Y A E k l p hp0 hppos hprod hstep P hP Z
  obtain ⟨y, base, embed, hinj, hdisj, hgeom, hmain⟩ :=
    PEqualNP.Outside.L_lib_2332_aux.main_proof_2332 m n h R hh A E k l p hp0 hppos hprod hstep P hP
  have himg_eq : ∀ (s : Finset Z),
      @Finset.image Z X (fun a b => Classical.propDecidable (a = b)) embed s =
      @Finset.image Z X inferInstance embed s := fun s =>
    PEqualNP.Outside.L_lib_2332_aux.image_eq_inst _ _ embed s
  refine ⟨y, base, embed, hinj, ?_, hgeom, fun J hJ => ?_⟩
  · exact Finset.disjoint_left.mpr fun x h1 h2 =>
      Finset.disjoint_left.mp hdisj h1 (Finset.mem_image.mpr ((@Finset.mem_image _ _ (fun a b => Classical.propDecidable (a = b)) _ _ _).mp h2))
  · obtain ⟨hideal, htr⟩ := hmain J hJ
    refine ⟨PEqualNP.Outside.L_lib_2332_aux.ideal3_congr (fun x => by simp only [Finset.mem_union, Finset.mem_image]; exact Iff.rfl) hideal, fun i => ?_⟩
    obtain ⟨hlen, heras, hzip⟩ := htr i
    refine ⟨hlen, ?_, ?_⟩
    · have hfeq : (fun x : Option Bool => @decide (x = none) (Classical.propDecidable _)) =
          (fun x : Option Bool => @decide (x = none) inferInstance) := by
        funext x; exact PEqualNP.Outside.L_lib_2332_aux.decide_eq_inst _ _ _
      rw [hfeq]; exact heras
    · intro pair hmem
      rcases hzip pair hmem with h1 | h2
      · exact Or.inl h1
      · right
        rw [h2]; congr 1
        exact PEqualNP.Outside.L_lib_2332_aux.dec_eq_iff _ _ _ _ (by simp only [Finset.mem_union, Finset.mem_image]; exact Iff.rfl)
