import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60320

def validP (n : Nat) (D : Nat) (w : Finset (Fin n) → Nat) : Prop :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
  let need := Finset.univ.image neg
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))
  valid D w

theorem pairsum {n : Nat} (w : Finset (Fin n) → Nat) (j : Fin n) :
    ∑ x, w x = ∑ t ∈ (Finset.univ.erase j).powerset, (w t + w (insert j t)) := by
  have h := Finset.sum_powerset_insert (Finset.notMem_erase j (Finset.univ : Finset (Fin n))) w
  rw [Finset.insert_erase (Finset.mem_univ j), Finset.powerset_univ] at h
  rw [h, Finset.sum_add_distrib]

def fitP {n : Nat} (L : List (Finset (Fin n) → Bool)) (T : Finset (Finset (Fin n) → Bool))
    (P : Finset (Finset (Fin n))) (p : Nat) : Prop :=
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ T, ∃ j < L.length+C.size,
        ∀ x ∈ P, (C.wires (L.map (fun g => g x))).getD j false = f x

theorem flipBound {n : Nat} (w : Finset (Fin n) → Nat) (j : Fin n) (F : Finset (Finset (Fin n)))
    (blk : Finset (Fin n)) (hF : ∀ u ∈ F, j ∉ u) (hb : ∀ u, u ∪ blk = insert j u) :
    ∑ u ∈ F, min (w u) (w (u ∪ blk)) ≤ ∑ t ∈ (Finset.univ.erase j).powerset, min (w t) (w (insert j t)) := by
  calc ∑ u ∈ F, min (w u) (w (u ∪ blk)) = ∑ u ∈ F, min (w u) (w (insert j u)) :=
        Finset.sum_congr rfl (fun u _ => by rw [hb])
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro u hu
        rw [Finset.mem_powerset]
        intro x hx
        rw [Finset.mem_erase]
        exact ⟨fun h => hF u hu (h ▸ hx), Finset.mem_univ x⟩
      · intro _ _ _; exact Nat.zero_le _

theorem gapLemma {n : Nat} (hn : 0 < n) (c D : Nat) (hD : D = c * 2^(n-1)) (hc : 0 < c) (i : Fin n)
    (F : Finset (Finset (Fin n))) (h : ∀ u, i ∉ u → u ∈ F ∨ insert i u ∈ F) : D - 1 < ∑ u ∈ F, c := by
  classical
  rw [Finset.sum_const, smul_eq_mul]
  have hcard : 2^(n-1) ≤ F.card := by
    have hP : ((Finset.univ.erase i).powerset).card = 2^(n-1) := by
      rw [Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [← hP]
    have notin : ∀ u ∈ (Finset.univ.erase i).powerset, i ∉ u := by
      intro u hu h'
      have := Finset.mem_powerset.mp hu h'
      simp at this
    have key : ∀ x, i ∉ x → ((if x ∈ F then x else insert i x).erase i) = x := by
      intro x hx; split_ifs
      · exact Finset.erase_eq_of_notMem hx
      · exact Finset.erase_insert hx
    refine Finset.card_le_card_of_injOn (fun u => if u ∈ F then u else insert i u) ?_ ?_
    · intro u hu
      have hiu := notin u (Finset.mem_coe.mp hu)
      show (if u ∈ F then u else insert i u) ∈ F
      by_cases hF : u ∈ F
      · simp only [hF, ite_true]
      · simp only [hF, ite_false]; exact (h u hiu).resolve_left hF
    · intro u hu v hv huv
      rw [← key u (notin u (Finset.mem_coe.mp hu)), ← key v (notin v (Finset.mem_coe.mp hv))]
      exact congrArg (fun z => z.erase i) huv
  have h2 : 2^(n-1) * c ≤ F.card * c := Nat.mul_le_mul_right c hcard
  have h3 : 0 < 2^(n-1) * c := Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) hc
  rw [hD, Nat.mul_comm c]
  omega

theorem step1 (n : Nat) (hn : 0 < n) (D : Nat) (w : Finset (Fin n) → Nat) (hs : ∑ x, w x = 2 * D) :
    validP n D w ↔ ∃ c, ∀ x, w x = c := by
  rcases Nat.eq_zero_or_pos D with hD | hD
  · subst hD
    have hw : ∀ x, w x = 0 := by
      intro x
      have := Finset.single_le_sum (fun y _ => Nat.zero_le (w y)) (Finset.mem_univ x)
      omega
    constructor
    · intro _; exact ⟨0, hw⟩
    · intro _ lost h; exact absurd h (Nat.not_lt_zero _)
  have key := PEqualNP.GraphSampleDistance.criterion n n ∅ id Function.surjective_id (by simp) (by simp)
    (Finset.univ.filter (fun x => 0 < w x)) w (D-1) (by simp)
  refine Iff.trans ?_ (key.trans ?_)
  · unfold validP
    dsimp only
    constructor
    · intro h lost hl S p
      have hl' : ∑ x, (if 0 < w x then lost x else 0) < D := by
        rw [← Finset.sum_filter]; exact lt_of_le_of_lt hl (Nat.sub_lt hD Nat.one_pos)
      have := h (fun x => if 0 < w x then lost x else 0) hl' S p
      change fitP _ _ _ p ↔ _ at this
      change fitP _ _ _ p ↔ _
      convert this using 2
      · congr 1; ext f; simp; congr!
      · ext f; simp [Finset.image_image, Function.comp_def]; congr!
      · ext x; by_cases hx : 0 < w x <;> simp [hx]
      all_goals (try simp) <;> exact Iff.rfl
    · intro h lost hl S p
      have hl' : ∑ x ∈ Finset.univ.filter (fun x => 0 < w x), lost x ≤ D - 1 := by
        exact le_trans (Finset.sum_le_sum_of_subset (f := lost) (Finset.filter_subset (fun x => 0 < w x) Finset.univ)) (by omega)
      have := h lost hl' S p
      change fitP _ _ _ p ↔ _ at this
      change fitP _ _ _ p ↔ _
      convert this using 2
      · congr 1; ext f; simp; congr!
      · ext f; simp [Finset.image_image, Function.comp_def]; congr!
      · ext x; simp; omega
      all_goals (try simp) <;> exact Iff.rfl
  · dsimp only
    constructor
    · rintro ⟨flip, -, -⟩
      have eqj : ∀ j : Fin n, ∀ t ∈ (Finset.univ.erase j).powerset, w t = w (insert j t) := by
        intro j
        have h1 : D - 1 < ∑ t ∈ (Finset.univ.erase j).powerset, min (w t) (w (insert j t)) := by
          refine lt_of_lt_of_le (flip j) (flipBound w j _ _ ?_ ?_)
          · intro u hu
            simp at hu
            exact fun h => Finset.disjoint_left.mp hu.2.1 h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
          · intro u; ext x; simp; tauto
        have hp := pairsum w j
        have hle : ∀ t ∈ (Finset.univ.erase j).powerset, 2 * min (w t) (w (insert j t)) ≤ w t + w (insert j t) :=
          fun t _ => by omega
        have hsum := Finset.sum_le_sum hle
        rw [← Finset.mul_sum] at hsum
        have heq : ∑ t ∈ (Finset.univ.erase j).powerset, 2 * min (w t) (w (insert j t)) =
            ∑ t ∈ (Finset.univ.erase j).powerset, (w t + w (insert j t)) := by
          rw [← Finset.mul_sum]; omega
        intro t ht
        have := (Finset.sum_eq_sum_iff_of_le hle).mp heq t ht
        omega
      refine ⟨w ∅, fun x => ?_⟩
      induction x using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [← eqj a s (Finset.mem_powerset.mpr (fun x hx => Finset.mem_erase.mpr
          ⟨fun h => ha (h ▸ hx), Finset.mem_univ x⟩))]
        exact ih
    · rintro ⟨c, hc⟩
      have hw : w = fun _ => c := funext hc
      subst hw
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, smul_eq_mul] at hs
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hD2 : D = c * 2^(m + 1 - 1) := by
        simp only [Nat.add_sub_cancel]; rw [pow_succ] at hs; linarith
      have hc0 : 0 < c := by
        rcases Nat.eq_zero_or_pos c with h | h
        · subst h; omega
        · exact h
      refine ⟨fun j => ?_, ?_, ?_⟩
      · simp only [min_self]
        refine gapLemma hn c D hD2 hc0 j _ ?_
        intro u hu; left; simp [hc0, hu]
        exact Finset.disjoint_left.mpr fun a ha hb => hu ((Finset.mem_filter.mp hb).2 ▸ ha)
      · intro f hf g hg hne
        simp at hf hg
        obtain ⟨i, rfl⟩ := hf
        obtain ⟨k, rfl⟩ := hg
        have hik : i ≠ k := fun h => hne (h ▸ rfl)
        refine gapLemma hn c D hD2 hc0 i _ ?_
        intro u hu
        by_cases hk : k ∈ u
        · left; simp [hc0, hu, hk]
        · right; simp [hc0, hu, hk, hik, Ne.symm hik]
      · intro f hf g hg
        simp at hf hg
        obtain ⟨i, rfl⟩ := hf
        refine gapLemma hn c D hD2 hc0 i _ ?_
        intro u hu
        rcases hg with rfl | rfl | ⟨k, rfl⟩
        · left; simp [hc0, hu]
        · right; simp [hc0, hu]
        · by_cases hik : k = i
          · subst hik; left; simp [hc0, hu]
          · by_cases hk : k ∈ u
            · right; simp [hc0, hu, hk, hik, Ne.symm hik]
            · left; simp [hc0, hu, hk]

def bm (N : Nat) (i y : Fin N) : Nat :=
  if y.val + 1 = N then (if i.val = 0 then 0 else if i.val + 1 = N then 3 else 1)
  else if i = y then 4 else if i.val = y.val + 1 then 1 else 2

theorem bm_le (N : Nat) (i y : Fin N) : bm N i y ≤ 4 := by
  unfold bm; split_ifs <;> omega

theorem rowsum (N : Nat) (hN : 2 ≤ N) (i : Fin N) : ∑ y, bm N i y = 2 * N := by
  let L : Fin N := ⟨N - 1, by omega⟩
  let P : Fin N := ⟨i.val - 1, by omega⟩
  have pt : ∀ y : Fin N, bm N i y + (if y = L then (if i.val = 0 then 2 else if i.val + 1 < N then 1 else 0) else 0)
      + (if y = P then (if 0 < i.val then 1 else 0) else 0)
      = 2 + (if y = i then (if i.val + 1 < N then 2 else 0) else 0) + (if y = L then (if i.val + 1 = N then 1 else 0) else 0) := by
    intro y
    have hi := i.isLt
    have hy := y.isLt
    unfold bm
    simp only [Fin.ext_iff, L, P]
    split_ifs <;> omega
  have hs := Finset.sum_congr rfl (fun y (_ : y ∈ Finset.univ) => pt y)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  have hi := i.isLt
  split_ifs at hs <;> omega

theorem colform (N : Nat) (a : Fin N → Nat) (y : Fin N) (hy : y.val + 1 < N) :
    (∑ i, a i * bm N i y) + a ⟨y.val + 1, hy⟩ = 2 * (∑ i, a i) + 2 * a y := by
  have pt : ∀ i : Fin N, a i * bm N i y + (if i = ⟨y.val + 1, hy⟩ then a i else 0)
      = 2 * a i + (if i = y then 2 * a i else 0) := by
    intro i
    unfold bm
    simp only [Fin.ext_iff]
    split_ifs <;> first | omega | (subst_vars; ring_nf; omega) | ring_nf
  have hs := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => pt i)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum] at hs
  exact hs

theorem totsum (N : Nat) (hN : 2 ≤ N) (a : Fin N → Nat) :
    ∑ y, ∑ i, a i * bm N i y = 2 * N * ∑ i, a i := by
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, rowsum N hN]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem constIff (N : Nat) (hN : 2 ≤ N) (a : Fin N → Nat) :
    (∃ c, ∀ y, ∑ i, a i * bm N i y = c) ↔ ∃ t, ∀ i : Fin N, a i = t * 2^i.val := by
  constructor
  · rintro ⟨c, hc⟩
    have ht := totsum N hN a
    simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at ht
    have hc2 : c = 2 * ∑ i, a i := by
      have : N * c = N * (2 * ∑ i, a i) := by rw [ht]; ring
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    have step : ∀ k (hk : k + 1 < N), a ⟨k + 1, hk⟩ = 2 * a ⟨k, by omega⟩ := by
      intro k hk
      have := colform N a ⟨k, by omega⟩ hk
      rw [hc ⟨k, by omega⟩] at this
      dsimp only at this
      omega
    refine ⟨a ⟨0, by omega⟩, fun i => ?_⟩
    have gen : ∀ k (hk : k < N), a ⟨k, hk⟩ = a ⟨0, by omega⟩ * 2^k := by
      intro k
      induction k with
      | zero => intro hk; simp
      | succ m ih =>
        intro hk
        rw [step m hk, ih (by omega), pow_succ]
        ring
    exact gen i.val i.isLt
  · rintro ⟨t, ht⟩
    have mid : ∀ y : Fin N, y.val + 1 < N → ∑ i, a i * bm N i y = 2 * ∑ i, a i := by
      intro y hy
      have := colform N a y hy
      rw [ht ⟨y.val + 1, hy⟩, ht y, pow_succ] at this
      have e : t * (2 ^ y.val * 2) = 2 * (t * 2 ^ y.val) := by ring
      omega
    refine ⟨2 * ∑ i, a i, fun y => ?_⟩
    by_cases hy : y.val + 1 < N
    · exact mid y hy
    · let L : Fin N := ⟨N - 1, by omega⟩
      have hyL : y = L := Fin.ext (by simp [L]; omega)
      have tot := totsum N hN a
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ L)] at tot
      rw [Finset.sum_congr rfl (fun z hz => mid z (by
        have := Finset.ne_of_mem_erase hz
        have h1 : z.val ≠ N - 1 := fun h => this (Fin.ext h)
        omega))] at tot
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ L), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul] at tot
      rw [hyL]
      have e : (N - 1) * (2 * ∑ i, a i) + 2 * ∑ i, a i = 2 * N * ∑ i, a i := by
        obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        ring
      omega

theorem geom (m : Nat) : ∑ i : Fin m, 2 ^ i.val + 1 = 2 ^ m := by
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) m]
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

noncomputable def eqv (n : Nat) : Finset (Fin n) ≃ Fin (2^n) :=
  Fintype.equivFinOfCardEq (by simp)

theorem twoLe (n : Nat) (hn : 0 < n) : 2 ≤ 2^n := by
  calc 2 = 2^1 := by norm_num
    _ ≤ 2^n := Nat.pow_le_pow_right (by norm_num) hn

theorem goodIff (n : Nat) (hn : 0 < n) (a : Fin (2^n) → Nat) :
    validP n ((∑ i, a i) * 2^n) (fun x => ∑ i, a i * bm (2^n) i (eqv n x)) ↔
      ∃ t, ∀ i : Fin (2^n), a i = t * 2^i.val := by
  have hN := twoLe n hn
  rw [step1 n hn _ _ ?_]
  · rw [← constIff (2^n) hN a]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, fun y => by have := hc ((eqv n).symm y); simpa using this⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, fun x => hc (eqv n x)⟩
  · rw [Equiv.sum_comp (eqv n) (fun y => ∑ i, a i * bm (2^n) i y), totsum _ hN]
    ring

theorem countIff (n : Nat) (hn : 0 < n) (K : Nat) :
    (∃ a : Fin (2^n) → Nat, (∑ i, a i) = K ∧
      validP n ((∑ i, a i) * 2^n) (fun x => ∑ i, a i * bm (2^n) i (eqv n x))) ↔
      (2^(2^n) - 1) ∣ K := by
  have g := geom (2^n)
  have g2 : ∑ i : Fin (2^n), 2^i.val = 2^(2^n) - 1 := by omega
  constructor
  · rintro ⟨a, rfl, h⟩
    obtain ⟨t, ht⟩ := (goodIff n hn a).mp h
    refine ⟨t, ?_⟩
    rw [Finset.sum_congr rfl (fun i _ => ht i), ← Finset.mul_sum, g2, Nat.mul_comm]
  · rintro ⟨t, rfl⟩
    refine ⟨fun i => t * 2^i.val, ?_, (goodIff n hn _).mpr ⟨t, fun i => rfl⟩⟩
    rw [← Finset.mul_sum, g2, Nat.mul_comm]

end PEqualNP.Outside.L_meta_60320

open PEqualNP.Outside.L_meta_60320 in
theorem PEqualNP.Outside.L_meta_60320 :
∀ n : Nat, 0 < n →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
  let need := Finset.univ.image neg
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))
  let N := 2^n
  ∃ B : Fin N → W → Nat,
    (∀ i, (∑ x, B i x) = 2*N ∧ ∀ x, B i x ≤ 4) ∧
    let count := fun a : Fin N → Nat => ∑ i, a i
    let good := fun a : Fin N → Nat =>
      valid (count a * N) (fun x => ∑ i, a i * B i x)
    (∀ a, good a ↔ ∃ t : Nat, ∀ i, a i = t * 2^i.val) ∧
    ∀ K : Nat, (∃ a, count a = K ∧ good a) ↔ (2^N-1) ∣ K := by
  intro n hn W bit neg raw need keeps valid N
  refine ⟨fun i x => bm (2^n) i (eqv n x), fun i => ⟨?_, fun x => bm_le _ _ _⟩, ?_⟩
  · exact (Equiv.sum_comp (eqv n) (fun y => bm (2^n) i y)).trans (rowsum _ (twoLe n hn) i)
  · intro count good
    exact ⟨fun a => goodIff n hn a, fun K => countIff n hn K⟩
