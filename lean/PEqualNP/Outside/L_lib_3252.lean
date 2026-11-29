import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Matrix.Rank

namespace PEqualNP.Outside.L_lib_3252

open scoped BigOperators Matrix
open Finset

private abbrev K := ZMod 2

private noncomputable def bit (p : Prop) : K :=
  @ite K p (Classical.propDecidable p) 1 0

private theorem bit_true {p : Prop} (hp : p) : bit p = 1 := by
  classical
  simp [bit, hp]

private theorem bit_false {p : Prop} (hp : ¬p) : bit p = 0 := by
  classical
  simp [bit, hp]

@[simp] private theorem bit_eq_one {p : Prop} : bit p = 1 ↔ p := by
  classical
  by_cases hp : p <;> simp [bit, hp]

@[simp] private theorem bit_ne_zero {p : Prop} : bit p ≠ 0 ↔ p := by
  classical
  by_cases hp : p <;> simp [bit, hp]

private theorem bit_congr {p q : Prop} (h : p ↔ q) : bit p = bit q :=
  congrArg bit (propext h)

private theorem bit_and (p q : Prop) : bit (p ∧ q) = bit p * bit q := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> simp [bit, hp, hq]

private theorem two_zero : (2 : K) = 0 := by decide

private theorem double_zero (a : K) : a + a = 0 := by
  rw [← two_mul, two_zero, zero_mul]

private theorem cast_parity (n : Nat) : (n : K) = 1 ↔ n % 2 = 1 := by
  constructor
  · intro h
    simpa [ZMod.val_natCast, ZMod.val_one_eq_one_mod] using congrArg ZMod.val h
  · intro h
    rw [← ZMod.natCast_mod n 2, h, Nat.cast_one]

private theorem eq_zero_or_one (a : K) : a = 0 ∨ a = 1 := by
  have h := a.val_lt
  have hc := a.natCast_zmod_val
  rcases (show a.val = 0 ∨ a.val = 1 by omega) with h | h <;>
    simp_all

private theorem bit_cast (n : Nat) : bit (n % 2 = 1) = (n : K) := by
  rcases eq_zero_or_one (n : K) with hn | hn
  · rw [hn]
    apply bit_false
    intro h
    exact zero_ne_one (hn.symm.trans ((cast_parity n).2 h))
  · exact (bit_true ((cast_parity n).1 hn)).trans hn.symm

private theorem sum_bit {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] : (∑ x ∈ s, bit (p x)) = ((s.filter p).card : K) := by
  classical
  rw [← Finset.sum_boole p s]
  apply sum_congr rfl
  intro i _
  by_cases h : p i <;> simp [bit, h]

private def zeta {α : Type*} (f : Finset α → K) (s : Finset α) : K :=
  ∑ t ∈ s.powerset, f t

private theorem zeta_insert {α : Type*} [DecidableEq α] (f : Finset α → K)
    {a : α} {s : Finset α} (ha : a ∉ s) :
    zeta f (insert a s) = zeta f s + zeta (fun t => f (insert a t)) s := by
  have hnot : ∀ t ∈ s.powerset, a ∉ t := fun t ht h => ha ((mem_powerset.mp ht) h)
  have hinj : Set.InjOn (insert a) (↑s.powerset : Set (Finset α)) := by
    intro x hx y hy he
    simpa [erase_insert, hnot x hx, hnot y hy] using congrArg (fun t : Finset α => t.erase a) he
  have hd : Disjoint s.powerset (s.powerset.image (insert a)) := by
    refine disjoint_left.2 ?_
    intro t ht ht'
    obtain ⟨u, _, rfl⟩ := mem_image.mp ht'
    exact hnot _ ht (mem_insert_self _ _)
  simp only [zeta, powerset_insert, sum_union hd, sum_image hinj]

private theorem zeta_zeta {α : Type*} [DecidableEq α] (f : Finset α → K)
    (s : Finset α) : zeta (zeta f) s = f s := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [zeta]
  | @insert a s ha ih =>
    rw [zeta_insert _ ha, ih]
    have he : zeta (fun t => zeta f (insert a t)) s =
        zeta (zeta f) s + zeta (zeta (fun t => f (insert a t))) s := by
      unfold zeta at ⊢
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro t ht
      exact zeta_insert f (fun h => ha ((mem_powerset.mp ht) h))
    rw [he, ih, ih, ← add_assoc, double_zero, zero_add]

private theorem zeta_point {α : Type*} [DecidableEq α] (v s : Finset α) :
    zeta (fun t => bit (v = t)) s = bit (v ⊆ s) := by
  classical
  unfold zeta
  rw [sum_bit]
  by_cases h : v ⊆ s
  · have he : s.powerset.filter (fun t => v = t) = {v} := by
      ext t
      simp only [mem_filter, mem_powerset, mem_singleton]
      exact ⟨fun ht => ht.2.symm, fun ht => by subst t; exact ⟨h, rfl⟩⟩
    rw [he, card_singleton, Nat.cast_one, bit_true h]
  · have he : s.powerset.filter (fun t => v = t) = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro t ht
      rcases mem_filter.mp ht with ⟨ht, rfl⟩
      exact h (mem_powerset.mp ht)
    rw [he, card_empty, Nat.cast_zero, bit_false h]

private theorem zeta_containment {α : Type*} [DecidableEq α] (v s : Finset α) :
    zeta (fun t => bit (v ⊆ t)) s = bit (v = s) := by
  simp_rw [← zeta_point v]
  apply zeta_zeta

private theorem zeta_as_sum {α : Type*} [Fintype α] [DecidableEq α]
    (f : Finset α → K) (s : Finset α) :
    zeta f s = ∑ t : Finset α, f t * bit (t ⊆ s) := by
  classical
  have he : (univ : Finset (Finset α)).filter (fun t => t ⊆ s) = s.powerset := by
    ext t
    simp
  rw [zeta, ← he, sum_filter]
  apply sum_congr rfl
  intro t _
  by_cases ht : t ⊆ s <;> simp [bit, ht]

private abbrev U (d : Nat) := Finset (Fin d)
private abbrev W (h : Nat) := Finset (Fin h)

private def Down {d : Nat} (A : Finset (U d)) : Prop :=
  ∀ X ∈ A, ∀ S : U d, S ⊆ X → S ∈ A

private noncomputable def shore {d : Nat} (A : Finset (U d))
    (f : U d → K) (s : U d) : K :=
  if s ∈ A then zeta f s else 0

private noncomputable def transform {d : Nat} (A B : Finset (U d))
    (f : U d → U d → K) (s t : U d) : K :=
  if s ∈ A ∧ t ∈ B then zeta (fun x => zeta (f x) t) s else 0

private theorem transform_eq {d : Nat} {A B : Finset (U d)}
    (hA : Down A) (hB : Down B) {f g : U d → U d → K} :
    transform A B f = transform A B g ↔ ∀ x ∈ A, ∀ y ∈ B, f x y = g x y := by
  classical
  constructor
  · intro he x hx y hy
    have hZ (t : U d) (ht : t ∈ B) :
        zeta (f x) t = zeta (g x) t := by
      have hh : zeta (fun s => zeta (fun u => zeta (f u) t) s) x =
          zeta (fun s => zeta (fun u => zeta (g u) t) s) x := by
        apply sum_congr rfl
        intro s hs
        have hsA := hA x hx s (mem_powerset.mp hs)
        simpa [transform, hsA, ht] using congrFun (congrFun he s) t
      simpa only [zeta_zeta] using hh
    rw [← zeta_zeta (f x) y, ← zeta_zeta (g x) y]
    apply sum_congr rfl
    intro t ht
    exact hZ t (hB y hy t (mem_powerset.mp ht))
  · intro he
    funext s t
    by_cases hs : s ∈ A <;> by_cases ht : t ∈ B <;> simp only [transform, hs, ht, and_self,
      and_true, and_false, false_and, if_true, if_false]
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    exact he x (hA s hs x (mem_powerset.mp hx)) y (hB t ht y (mem_powerset.mp hy))

private theorem zeta_outer {d : Nat} {ι : Type*} [Fintype ι]
    (l r : ι → U d → K) (c : ι → K) (s t : U d) :
    zeta (fun x => zeta (fun y => ∑ i, l i x * r i y * c i) t) s =
      ∑ i, zeta (l i) s * zeta (r i) t * c i := by
  unfold zeta
  calc
    _ = ∑ x ∈ s.powerset, ∑ i, ∑ y ∈ t.powerset, l i x * r i y * c i := by
      apply sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]

private theorem transform_outer {d : Nat} {ι : Type*} [Fintype ι]
    (A B : Finset (U d)) (l r : ι → U d → K) (c : ι → K) (s t : U d) :
    transform A B (fun x y => ∑ i, l i x * r i y * c i) s t =
      ∑ i, shore A (l i) s * shore B (r i) t * c i := by
  classical
  by_cases hs : s ∈ A <;> by_cases ht : t ∈ B <;>
    simp [transform, shore, hs, ht, zeta_outer]

private theorem transform_inter {d : Nat} (A B : Finset (U d)) (g : U d → K)
    (s t : U d) :
    transform A B (fun x y => g (x ∩ y)) s t =
      bit (s = t) * (if s ∈ A ∧ s ∈ B then zeta g s else 0) := by
  classical
  have hg (x y : U d) : g (x ∩ y) =
      ∑ v : U d, bit (v ⊆ x) * bit (v ⊆ y) * zeta g v := by
    rw [← zeta_zeta g (x ∩ y), zeta_as_sum]
    apply sum_congr rfl
    intro v _
    have h : bit (v ⊆ x ∩ y) = bit (v ⊆ x) * bit (v ⊆ y) := by
      rw [← bit_and]
      exact bit_congr subset_inter_iff
    rw [h, mul_comm]
  simp_rw [hg, transform_outer, shore]
  by_cases hs : s ∈ A <;> by_cases ht : t ∈ B
  · simp only [hs, ht, if_true, zeta_containment]
    rw [Finset.sum_eq_single s]
    · by_cases h : s = t
      · subst t
        simp [bit, hs, ht]
      · simp [bit, h]
    · intro v _ hv
      simp [bit, hv]
    · simp
  all_goals
    by_cases h : s = t
    · subst t
      simp_all [bit]
    · simp [hs, ht, bit, h]

private theorem matrix_column {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (M : Matrix α ι K) (N : Matrix ι α K) (v : α → K)
    (he : M * N = Matrix.diagonal v) (hr : (Matrix.diagonal v).rank = Fintype.card ι)
    (i : ι) (s : α) (hs : v s = 0) : M s i = 0 := by
  classical
  have hle : LinearMap.range (Matrix.diagonal v).mulVecLin ≤
      LinearMap.range M.mulVecLin := by
    rw [← he, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have hfin : Module.finrank K (LinearMap.range M.mulVecLin) ≤
      Module.finrank K (LinearMap.range (Matrix.diagonal v).mulVecLin) := by
    change M.rank ≤ (Matrix.diagonal v).rank
    rw [hr]
    exact M.rank_le_card_width
  have hEq := Submodule.eq_of_le_of_finrank_le hle hfin
  have hcol : (fun t => M t i) ∈ LinearMap.range M.mulVecLin := by
    refine ⟨Pi.single i 1, ?_⟩
    exact Matrix.mulVec_single_one M i
  rw [← hEq] at hcol
  obtain ⟨x, hx⟩ := hcol
  have hh := congrFun hx s
  change (Matrix.diagonal v *ᵥ x) s = M s i at hh
  simpa [Matrix.mulVec_diagonal, hs] using hh.symm

private noncomputable def nzCount {α : Type*} [Fintype α] (v : α → K) : Nat :=
  (univ.filter (fun s => v s ≠ 0)).card

private theorem factor_bound {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (l r : ι → α → K) (u : ι → K) (v : α → K)
    (he : ∀ s t, (∑ i, l i s * r i t * u i) = bit (s = t) * v s) :
    nzCount v ≤ nzCount u ∧
      (nzCount v = nzCount u → ∀ i, u i ≠ 0 → ∀ s, v s = 0 → l i s = 0 ∧ r i s = 0) := by
  classical
  let I := univ.filter (fun i => u i ≠ 0)
  let M : Matrix α I K := fun s i => l i s
  let N : Matrix I α K := fun i t => r i t
  have heq : M * N = Matrix.diagonal v := by
    ext s t
    change (∑ i : I, l i s * r i t) = Matrix.diagonal v s t
    have hd : Matrix.diagonal v s t = bit (s = t) * v s := by
      by_cases h : s = t <;> simp [Matrix.diagonal_apply, bit, h]
    rw [Finset.sum_coe_sort I (fun i => l i s * r i t), Finset.sum_filter, hd, ← he s t]
    apply sum_congr rfl
    intro i _
    rcases eq_zero_or_one (u i) with hi | hi <;> simp [hi]
  have hr : (Matrix.diagonal v).rank = nzCount v := by
    rw [Matrix.rank_diagonal, Fintype.card_subtype]
    rfl
  have hc : Fintype.card I = nzCount u := Fintype.card_coe _
  constructor
  · rw [← hr, ← hc, ← heq]
    exact (Matrix.rank_mul_le_left M N).trans M.rank_le_card_width
  · intro h i hi s hs
    have hfull : (Matrix.diagonal v).rank = Fintype.card I := hr.trans (h.trans hc.symm)
    have heqt : N.transpose * M.transpose = Matrix.diagonal v := by
      rw [← Matrix.transpose_mul, heq, Matrix.diagonal_transpose]
    have hiI : i ∈ I := mem_filter.mpr ⟨mem_univ _, hi⟩
    exact ⟨matrix_column M N v heq hfull ⟨i, hiI⟩ s hs,
      matrix_column N.transpose M.transpose v heqt hfull ⟨i, hiI⟩ s hs⟩

private noncomputable def mask {J : Type*} [Fintype J] (b : J → K) (w : Finset J) : K :=
  ∑ j, b j * bit (j ∈ w)

private theorem mask_add {J : Type*} [Fintype J] (b c : J → K) (w : Finset J) :
    mask (b + c) w = mask b w + mask c w := by
  simp only [mask, Pi.add_apply, add_mul, sum_add_distrib]

private theorem mask_single {J : Type*} [Fintype J] [DecidableEq J] (j : J) (w : Finset J) :
    mask (Pi.single j 1) w = bit (j ∈ w) := by
  unfold mask
  rw [sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

private theorem mask_empty {J : Type*} [Fintype J] (b : J → K) :
    mask b ∅ = 0 := by
  simp [mask, bit, notMem_empty]

private theorem mask_separates {J : Type*} [Fintype J] [DecidableEq J] {w v : Finset J}
    (hw : w.Nonempty) (h : ∀ b : J → K, mask b w ≠ 0 → mask b v ≠ 0) : w = v := by
  have hsub : w ⊆ v := by
    intro j hj
    have hk := h (Pi.single j 1)
    simpa only [mask_single, bit_ne_zero] using hk (by simpa [mask_single] using hj)
  apply Subset.antisymm hsub
  intro j hj
  by_contra hnj
  obtain ⟨k, hk⟩ := hw
  have hp := h (Pi.single k 1 + Pi.single j 1)
  rw [mask_add, mask_add, mask_single, mask_single, mask_single, mask_single,
    bit_true hk, bit_true (hsub hk), bit_true hj, bit_false hnj, add_zero, double_zero] at hp
  exact hp one_ne_zero rfl

private noncomputable def half (J : Type*) [Fintype J] [DecidableEq J] : Nat :=
  Fintype.card (J → K) / 2

private theorem mask_count {J : Type*} [Fintype J] [DecidableEq J] (w : Finset J) :
    nzCount (fun b : J → K => mask b w) = if w.Nonempty then half J else 0 := by
  classical
  by_cases hw : w.Nonempty
  · obtain ⟨j, hj⟩ := hw
    let v : J → K := Pi.single j 1
    have hv : mask v w = 1 := (mask_single j w).trans (bit_true hj)
    have hvv : v + v = 0 := by
      funext k
      exact double_zero (v k)
    have he : Function.Involutive (fun b : J → K => b + v) := by
      intro b
      change b + v + v = b
      rw [add_assoc, hvv, add_zero]
    have hc : (univ.filter (fun b : J → K => mask b w ≠ 0)).card =
        (univ.filter (fun b : J → K => mask b w = 0)).card := by
      apply card_bijective (fun b : J → K => b + v) he.bijective
      intro b
      simp only [mem_filter, mem_univ, true_and, mask_add, hv]
      rcases eq_zero_or_one (mask b w) with hb | hb <;>
        simp [hb, double_zero]
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (J → K))) (fun b => mask b w ≠ 0)
    simp only [not_ne_iff, card_univ] at hsum
    rw [← hc] at hsum
    simp only [nzCount, if_pos (show w.Nonempty from ⟨j, hj⟩), half]
    omega
  · have he : w = ∅ := Finset.not_nonempty_iff_eq_empty.mp hw
    simp [nzCount, he, mask_empty]

private theorem half_pos {J : Type*} [Fintype J] [DecidableEq J] {w : Finset J}
    (hw : w.Nonempty) : 0 < half J := by
  classical
  have h : 0 < nzCount (fun b : J → K => mask b w) := by
    obtain ⟨j, hj⟩ := hw
    exact card_pos.mpr ⟨Pi.single j 1, mem_filter.mpr ⟨mem_univ _, by simp [mask_single, hj]⟩⟩
  simpa only [mask_count, if_pos hw] using h

private noncomputable def live {α J : Type*} [Fintype α] (v : α → Finset J) : Finset α :=
  univ.filter (fun s => (v s).Nonempty)

private theorem mask_total {α J : Type*} [Fintype α] [Fintype J] [DecidableEq J]
    (v : α → Finset J) :
    (∑ b : J → K, nzCount (fun i => mask b (v i))) = (live v).card * half J := by
  classical
  calc
    _ = ∑ b : J → K, ∑ i : α, if mask b (v i) ≠ 0 then (1 : Nat) else 0 := by
      apply sum_congr rfl
      intro b _
      exact (Finset.sum_boole (fun i => mask b (v i) ≠ 0) univ).symm
    _ = ∑ i : α, nzCount (fun b : J → K => mask b (v i)) := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro i _
      exact Finset.sum_boole (fun b : J → K => mask b (v i) ≠ 0) univ
    _ = _ := by
      simp_rw [mask_count]
      rw [← sum_filter, sum_const, Nat.nsmul_eq_mul]
      rfl

private theorem mask_optimal {α ι J : Type*} [Fintype α] [Fintype ι] [Fintype J]
    [DecidableEq J] (v : α → Finset J) (w : ι → Finset J)
    (hle : ∀ b : J → K, nzCount (fun s => mask b (v s)) ≤ nzCount (fun i => mask b (w i))) :
    (live v).card ≤ Fintype.card ι ∧
      ((live v).card = Fintype.card ι →
        (∀ i, (w i).Nonempty) ∧
        ∀ b : J → K, nzCount (fun s => mask b (v s)) = nzCount (fun i => mask b (w i))) := by
  classical
  have hcard : (live w).card ≤ Fintype.card ι := by
    simpa using (card_le_card (subset_univ (live w)))
  by_cases hv : (live v).Nonempty
  · obtain ⟨s, hs⟩ := hv
    have hk : 0 < half J := half_pos ((mem_filter.mp hs).2)
    have hmul := Finset.sum_le_sum (fun b (_ : b ∈ (univ : Finset (J → K))) => hle b)
    rw [mask_total, mask_total] at hmul
    have hcards : (live v).card ≤ (live w).card := Nat.le_of_mul_le_mul_right hmul hk
    refine ⟨hcards.trans hcard, fun he => ?_⟩
    have hwcard : (live w).card = Fintype.card ι := by omega
    have hwuniv : live w = univ := eq_of_subset_of_card_le (subset_univ _) (by simp [hwcard])
    refine ⟨fun i => (mem_filter.mp (show i ∈ live w by simp [hwuniv])).2, fun b => ?_⟩
    apply Nat.le_antisymm (hle b)
    by_contra hn
    have hlt := Finset.sum_lt_sum
      (fun c (_ : c ∈ (univ : Finset (J → K))) => hle c)
      ⟨b, mem_univ b, Nat.lt_of_not_ge hn⟩
    rw [mask_total, mask_total, he, hwcard] at hlt
    exact (Nat.lt_irrefl _) hlt
  · have hv0 : (live v).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hv)
    refine ⟨by simp [hv0], fun he => ?_⟩
    have hι : IsEmpty ι := Fintype.card_eq_zero_iff.mp (he.symm.trans hv0)
    refine ⟨fun i => (hι.false i).elim, fun b => ?_⟩
    have hr : nzCount (fun i => mask b (w i)) = 0 := by simp [nzCount]
    exact Nat.le_antisymm (hle b) (by simp [hr])

private def Equations {α ι J : Type*} [Fintype ι] (v : α → Finset J)
    (l r : ι → α → K) (w : ι → Finset J) : Prop :=
  ∀ (j : J) (s t : α),
    (∑ i, l i s * r i t * bit (j ∈ w i)) = bit (s = t) * bit (j ∈ v s)

private theorem equations_mask {α ι J : Type*} [Fintype ι] [Fintype J] {v : α → Finset J}
    {l r : ι → α → K} {w : ι → Finset J} (he : Equations v l r w)
    (b : J → K) (s t : α) :
    (∑ i, l i s * r i t * mask b (w i)) = bit (s = t) * mask b (v s) := by
  unfold mask
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  calc
    _ = (∑ i, l i s * r i t * bit (j ∈ w i)) * b j := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      simp only [mul_assoc, mul_comm (b j) (bit (j ∈ w i))]
    _ = _ := by rw [he j s t, mul_assoc, mul_comm (bit (j ∈ v s))]

private def Supported {α ι J : Type*} [Fintype α] (v : α → Finset J)
    (l : ι → α → K) (w : ι → Finset J) : Prop :=
  ∀ i s, l i s ≠ 0 → s ∈ live v ∧ w i = v s

private def Identity {α ι J : Type*} [Fintype α] [Fintype ι] (v : α → Finset J)
    (l r : ι → α → K) : Prop :=
  ∀ s ∈ live v, ∀ t ∈ live v, (∑ i, l i s * r i t) = bit (s = t)

private theorem equations_optimal {α ι J : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [Fintype J] [DecidableEq J] {v : α → Finset J} {l r : ι → α → K}
    {w : ι → Finset J} (he : Equations v l r w) :
    (live v).card ≤ Fintype.card ι ∧
      ((live v).card = Fintype.card ι → Supported v l w ∧ Supported v r w ∧ Identity v l r) := by
  classical
  have hf (b : J → K) :=
    factor_bound l r (fun i => mask b (w i)) (fun s => mask b (v s)) (equations_mask he b)
  obtain ⟨hle, hh⟩ := mask_optimal v w (fun b => (hf b).1)
  refine ⟨hle, fun hcard => ?_⟩
  obtain ⟨hw, hr⟩ := hh hcard
  have hsupp (i s) (hn : l i s ≠ 0 ∨ r i s ≠ 0) : s ∈ live v ∧ w i = v s := by
    have hsig : w i = v s := mask_separates (hw i) (fun b hb hz => by
      obtain ⟨hl, hr'⟩ := (hf b).2 (hr b) i hb s hz
      exact hn.elim (fun h => h hl) (fun h => h hr'))
    exact ⟨mem_filter.mpr ⟨mem_univ _, hsig ▸ hw i⟩, hsig⟩
  refine ⟨fun i s h => hsupp i s (Or.inl h), fun i s h => hsupp i s (Or.inr h), ?_⟩
  intro s hs t _
  obtain ⟨j, hj⟩ := (mem_filter.mp hs).2
  have h := he j s t
  rw [bit_true hj, mul_one] at h
  rw [← h]
  apply sum_congr rfl
  intro i _
  by_cases hzero : l i s = 0
  · simp [hzero]
  · simp [(hsupp i s (Or.inl hzero)).2, bit_true hj]

private theorem equations_of_identity {α ι J : Type*} [Fintype α] [Fintype ι]
    {v : α → Finset J} {l r : ι → α → K} {w : ι → Finset J}
    (hl : Supported v l w) (hr : Supported v r w) (hid : Identity v l r) :
    Equations v l r w := by
  classical
  intro j s t
  by_cases hs : s ∈ live v
  · by_cases ht : t ∈ live v
    · rw [← hid s hs t ht, sum_mul]
      apply sum_congr rfl
      intro i _
      by_cases hz : l i s = 0
      · simp [hz]
      · rw [(hl i s hz).2]
    · have hz (i : ι) : r i t = 0 := by
        by_contra h
        exact ht (hr i t h).1
      have hne : s ≠ t := fun h => ht (h ▸ hs)
      simp [hz, bit_false hne]
  · have hz (i : ι) : l i s = 0 := by
      by_contra h
      exact hs (hl i s h).1
    have hj : j ∉ v s := fun h => hs (mem_filter.mpr ⟨mem_univ _, ⟨j, h⟩⟩)
    simp [hz, bit_false hj]

private noncomputable def signature {d h : Nat} (g : U d → W h) (s : U d) : W h :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.filter (fun j : Fin h => (s.powerset.filter (fun t => j ∈ g t)).card % 2 = 1)

private noncomputable def activeSets {d h : Nat} (A B : Finset (U d)) (g : U d → W h) :
    Finset (U d) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (A ∩ B).filter (fun s => (signature g s).Nonempty)

private noncomputable def clipped {d h : Nat} (A B : Finset (U d)) (g : U d → W h)
    (s : U d) : W h :=
  if s ∈ A ∧ s ∈ B then signature g s else ∅

private theorem live_clipped {d h : Nat} (A B : Finset (U d)) (g : U d → W h) :
    live (clipped A B g) = activeSets A B g := by
  classical
  apply Finset.ext
  intro s
  constructor
  · intro hs
    have hv : (clipped A B g s).Nonempty := (mem_filter.mp hs).2
    have ha : s ∈ A ∧ s ∈ B := by
      by_contra hn
      simp [clipped, hn] at hv
    rw [clipped, if_pos ha] at hv
    simpa only [activeSets, mem_filter, mem_inter] using And.intro ha hv
  · intro hs
    have ⟨ha, hv⟩ : (s ∈ A ∧ s ∈ B) ∧ (signature g s).Nonempty := by
      simpa only [activeSets, mem_filter, mem_inter] using hs
    exact mem_filter.mpr ⟨mem_univ _, by simpa only [clipped, if_pos ha] using hv⟩

private theorem active_info {d h : Nat} {A B : Finset (U d)} {g : U d → W h}
    {s : U d} (hs : s ∈ activeSets A B g) :
    (s ∈ A ∧ s ∈ B) ∧ (signature g s).Nonempty := by
  simpa [activeSets] using hs

private theorem clipped_active {d h : Nat} {A B : Finset (U d)} {g : U d → W h}
    {s : U d} (hs : s ∈ activeSets A B g) : clipped A B g s = signature g s := by
  simp only [clipped, if_pos (active_info hs).1]

private theorem signature_zeta {d h : Nat} (g : U d → W h) (s : U d) (j : Fin h) :
    bit (j ∈ signature g s) = zeta (fun t => bit (j ∈ g t)) s := by
  classical
  simp only [signature, mem_filter, mem_univ, true_and, zeta, sum_bit, bit_cast]
  congr 2
  ext t
  simp only [mem_filter]

private noncomputable def Fits {d h m : Nat} (A B : Finset (U d)) (g : U d → W h)
    (L R : Fin m → U d → Prop) (w : Fin m → W h) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ x ∈ A, ∀ y ∈ B, ∀ j : Fin h, j ∈ g (x ∩ y) ↔
    (univ.filter (fun i => L i x ∧ R i y ∧ j ∈ w i)).card % 2 = 1

private theorem fit_equations {d h m : Nat} {A B : Finset (U d)} {g : U d → W h}
    (hA : Down A) (hB : Down B) (L R : Fin m → U d → Prop) (w : Fin m → W h) :
    Fits A B g L R w ↔ Equations (clipped A B g)
      (fun i => shore A (fun x => bit (L i x))) (fun i => shore B (fun y => bit (R i y))) w := by
  classical
  let f (j : Fin h) (x y : U d) := ∑ i, bit (L i x) * bit (R i y) * bit (j ∈ w i)
  let k (j : Fin h) (x y : U d) := bit (j ∈ g (x ∩ y))
  have hbit (j x y) : f j x y = bit
      ((univ.filter (fun i => L i x ∧ R i y ∧ j ∈ w i)).card % 2 = 1) := by
    rw [bit_cast, ← sum_bit]
    apply sum_congr rfl
    intro i _
    rw [mul_assoc, ← bit_and, ← bit_and]
  have hb (j x y) : (j ∈ g (x ∩ y) ↔
      (univ.filter (fun i => L i x ∧ R i y ∧ j ∈ w i)).card % 2 = 1) ↔
      f j x y = k j x y := by
    rw [hbit]
    exact ⟨fun hh => bit_congr hh.symm, fun hh =>
      ⟨fun hj => bit_eq_one.mp (hh.trans (bit_true hj)),
       fun hp => bit_eq_one.mp (hh.symm.trans (bit_true hp))⟩⟩
  have hl (j s t) : transform A B (f j) s t =
      ∑ i, shore A (fun x => bit (L i x)) s * shore B (fun y => bit (R i y)) t * bit (j ∈ w i) :=
    transform_outer A B _ _ _ s t
  have hr (j s t) : transform A B (k j) s t =
      bit (s = t) * bit (j ∈ clipped A B g s) := by
    rw [show k j = (fun x y => bit (j ∈ g (x ∩ y))) from rfl,
      transform_inter A B (fun u => bit (j ∈ g u))]
    by_cases hs : s ∈ A ∧ s ∈ B <;> simp [hs, clipped, signature_zeta, bit_false]
  have hmin (x y : U d) :
      (letI : ∀ p : Prop, Decidable p := Classical.propDecidable; x ∩ y) = x ∩ y := by
    ext a
    simp only [mem_inter]
  have hfilt (x y : U d) (j : Fin h) :
      (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
       univ.filter (fun i => L i x ∧ R i y ∧ j ∈ w i)) =
      univ.filter (fun i => L i x ∧ R i y ∧ j ∈ w i) := by
    ext i
    simp only [mem_filter]
  simp only [Fits, hmin, hfilt]
  constructor
  · intro hf j s t
    have he := (transform_eq hA hB).2 (fun x hx y hy => (hb j x y).1 (hf x hx y hy j))
    rw [← hl, ← hr, he]
  · intro he x hx y hy j
    apply (hb j x y).2
    apply (transform_eq hA hB).1 _ x hx y hy
    funext s t
    rw [hl, hr]
    exact he j s t

private noncomputable def Reads {d : Nat} (P : Finset (U d)) (x : U d) : Prop :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  (P.filter (fun s => s ⊆ x)).card % 2 = 1

private theorem reads_zeta {d : Nat} (P : Finset (U d)) (x : U d) :
    bit (Reads P x) = zeta (fun s => bit (s ∈ P)) x := by
  classical
  rw [Reads, bit_cast, zeta, sum_bit]
  congr 1
  congr 1
  ext s
  simp [and_comm]

private theorem shore_eq {d : Nat} {A : Finset (U d)} (hA : Down A) {f g : U d → K} :
    shore A f = shore A g ↔ ∀ x ∈ A, f x = g x := by
  classical
  constructor
  · intro hh x hx
    rw [← zeta_zeta f x, ← zeta_zeta g x]
    apply sum_congr rfl
    intro y hy
    have hya := hA x hx y (mem_powerset.mp hy)
    simpa [shore, hya] using congrFun hh y
  · intro hh
    funext x
    by_cases hx : x ∈ A
    · simp only [shore, if_pos hx]
      apply sum_congr rfl
      intro y hy
      exact hh y (hA x hx y (mem_powerset.mp hy))
    · simp [shore, hx]

private theorem reads_iff {d : Nat} {A P : Finset (U d)} (hA : Down A) (hP : P ⊆ A)
    (L : U d → Prop) :
    (∀ x ∈ A, L x ↔ Reads P x) ↔
      shore A (fun x => bit (L x)) = fun s => bit (s ∈ P) := by
  classical
  have he : shore A (fun x => bit (Reads P x)) = fun s => bit (s ∈ P) := by
    funext s
    by_cases hs : s ∈ A
    · simp only [shore, if_pos hs, reads_zeta, zeta_zeta]
    · simp [shore, hs, bit_false (fun h => hs (hP h))]
  rw [← he, shore_eq hA]
  exact ⟨fun hh x hx => bit_congr (hh x hx), fun hh x hx => by
    rw [← bit_eq_one (p := L x), hh x hx, bit_eq_one]⟩

private theorem block_iff {d h m : Nat} {A B : Finset (U d)} {g : U d → W h}
    (P : Fin m → Finset (U d)) (w : Fin m → W h) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    (∀ i, P i ⊆ (activeSets A B g).filter (fun s => signature g s = w i)) ↔
      Supported (clipped A B g) (fun i s => bit (s ∈ P i)) w := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  unfold Supported
  simp only [bit_ne_zero, live_clipped]
  constructor
  · intro hh i s hs
    have h := mem_filter.mp (hh i hs)
    exact ⟨h.1, h.2.symm.trans (clipped_active h.1).symm⟩
  · intro hh i s hs
    obtain ⟨ha, hw⟩ := hh i s hs
    exact mem_filter.mpr ⟨ha, (clipped_active ha).symm.trans hw.symm⟩

private theorem cast_eq_bit (n : Nat) (p : Prop) [Decidable p] :
    (n : K) = bit p ↔ n % 2 = if p then 1 else 0 := by
  by_cases hp : p
  · simpa only [bit_true hp, if_pos hp] using cast_parity n
  · rw [bit_false hp, if_neg hp]
    constructor
    · intro h
      simpa [ZMod.val_natCast] using congrArg ZMod.val h
    · intro h
      rw [← ZMod.natCast_mod n 2, h, Nat.cast_zero]

private theorem identity_iff {d h m : Nat} {A B : Finset (U d)} {g : U d → W h}
    (P Q : Fin m → Finset (U d)) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    Identity (clipped A B g) (fun i s => bit (s ∈ P i)) (fun i t => bit (t ∈ Q i)) ↔
      (∀ s ∈ activeSets A B g, ∀ t ∈ activeSets A B g,
        (univ.filter (fun i => s ∈ P i ∧ t ∈ Q i)).card % 2 = if s = t then 1 else 0) := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  unfold Identity
  simp only [live_clipped, ← bit_and, sum_bit, cast_eq_bit]

private noncomputable def Terms {d h m : Nat} (A B : Finset (U d)) (g : U d → W h)
    (L R : Fin m → U d → Prop) (w : Fin m → W h) : Prop :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  ∃ P Q : Fin m → Finset (U d),
    (∀ i, P i ⊆ (activeSets A B g).filter (fun s => signature g s = w i) ∧
          Q i ⊆ (activeSets A B g).filter (fun s => signature g s = w i) ∧
          (∀ x ∈ A, L i x ↔ Reads (P i) x) ∧
          (∀ y ∈ B, R i y ↔ Reads (Q i) y)) ∧
    (∀ s ∈ activeSets A B g, ∀ t ∈ activeSets A B g,
      (univ.filter (fun i => s ∈ P i ∧ t ∈ Q i)).card % 2 = if s = t then 1 else 0)

private theorem terms_forward {d h : Nat} {A B : Finset (U d)} {g : U d → W h}
    (hA : Down A) (hB : Down B)
    {L R : Fin (activeSets A B g).card → U d → Prop}
    {w : Fin (activeSets A B g).card → W h} (hf : Fits A B g L R w) :
    Terms A B g L R w := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  let l i := shore A (fun x => bit (L i x))
  let r i := shore B (fun y => bit (R i y))
  have he : Equations (clipped A B g) l r w := (fit_equations hA hB L R w).1 hf
  obtain ⟨hl, hr, hi⟩ := (equations_optimal he).2 (by rw [live_clipped, Fintype.card_fin])
  let P i := univ.filter (fun s => l i s ≠ 0)
  let Q i := univ.filter (fun s => r i s ≠ 0)
  have hp : (fun i s => bit (s ∈ P i)) = l := by
    funext i s
    rcases eq_zero_or_one (l i s) with hz | ho
    · simp [P, bit, hz]
    · simp [P, bit, ho]
  have hq : (fun i s => bit (s ∈ Q i)) = r := by
    funext i s
    rcases eq_zero_or_one (r i s) with hz | ho
    · simp [Q, bit, hz]
    · simp [Q, bit, ho]
  have hP := (block_iff (A := A) (B := B) (g := g) P w).2 (by rw [hp]; exact hl)
  have hQ := (block_iff (A := A) (B := B) (g := g) Q w).2 (by rw [hq]; exact hr)
  refine ⟨P, Q, fun i => ⟨hP i, hQ i, ?_, ?_⟩, ?_⟩
  · exact (reads_iff hA (fun _ hs => (active_info (mem_filter.mp (hP i hs)).1).1.1) (L i)).2
      (congrFun hp i).symm
  · exact (reads_iff hB (fun _ hs => (active_info (mem_filter.mp (hQ i hs)).1).1.2) (R i)).2
      (congrFun hq i).symm
  · apply (identity_iff (A := A) (B := B) (g := g) P Q).1
    rw [hp, hq]
    exact hi

private theorem terms_backward {d h m : Nat} {A B : Finset (U d)} {g : U d → W h}
    (hA : Down A) (hB : Down B) {L R : Fin m → U d → Prop}
    {w : Fin m → W h} (hh : Terms A B g L R w) : Fits A B g L R w := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  obtain ⟨P, Q, hPQ, hid⟩ := hh
  have hl (i : Fin m) : shore A (fun x => bit (L i x)) = fun s => bit (s ∈ P i) :=
    (reads_iff hA (fun _ hs => (active_info (mem_filter.mp ((hPQ i).1 hs)).1).1.1) (L i)).1
      (hPQ i).2.2.1
  have hr (i : Fin m) : shore B (fun y => bit (R i y)) = fun s => bit (s ∈ Q i) :=
    (reads_iff hB (fun _ hs => (active_info (mem_filter.mp ((hPQ i).2.1 hs)).1).1.2) (R i)).1
      (hPQ i).2.2.2
  apply (fit_equations hA hB L R w).2
  rw [funext hl, funext hr]
  exact equations_of_identity
    ((block_iff P w).1 (fun i => (hPQ i).1))
    ((block_iff Q w).1 (fun i => (hPQ i).2.1)) ((identity_iff P Q).2 hid)

private theorem canonical_fit {d h m : Nat} {A B : Finset (U d)} {g : U d → W h}
    (hA : Down A) (hB : Down B) (hm : (activeSets A B g).card ≤ m) :
    ∃ L R w, @Fits d h m A B g L R w := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  let C := activeSets A B g
  let e : C ↪ Fin m := (Finset.equivFin C).toEmbedding.trans (Fin.castLEEmb hm)
  let P (i : Fin m) := C.filter (fun s => ∃ hs : s ∈ C, e ⟨s, hs⟩ = i)
  let w (i : Fin m) := (P i).biUnion (signature g)
  have hp (i : Fin m) (s : U d) : s ∈ P i ↔ ∃ hs : s ∈ C, e ⟨s, hs⟩ = i := by
    exact ⟨fun hs => (mem_filter.mp hs).2, fun ⟨hs, he⟩ => mem_filter.mpr ⟨hs, ⟨hs, he⟩⟩⟩
  have hblock (i : Fin m) :
      P i ⊆ (activeSets A B g).filter (fun s => signature g s = w i) := by
    intro s hs
    obtain ⟨hs', he⟩ := (hp i s).1 hs
    refine mem_filter.mpr ⟨hs', ?_⟩
    ext j
    simp only [w, mem_biUnion]
    refine ⟨fun hj => ⟨s, hs, hj⟩, ?_⟩
    rintro ⟨t, ht, hj⟩
    obtain ⟨ht', het⟩ := (hp i t).1 ht
    have hst := congrArg Subtype.val (e.injective (het.trans he.symm))
    change t = s at hst
    exact hst ▸ hj
  refine ⟨fun i => Reads (P i), fun i => Reads (P i), w, terms_backward hA hB ?_⟩
  refine ⟨P, P, fun i => ⟨hblock i, hblock i, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩, ?_⟩
  apply (identity_iff (A := A) (B := B) (g := g) P P).1
  intro s hs t ht
  rw [live_clipped] at hs ht
  by_cases hst : s = t
  · subst t
    rw [sum_eq_single (e ⟨s, hs⟩)]
    · simp [(hp _ _).2 ⟨hs, rfl⟩, bit_true rfl]
    · intro i _ hi
      have hni : s ∉ P i := fun h => hi ((hp i s).1 h).choose_spec.symm
      simp [bit_false hni]
    · simp
  · rw [bit_false hst]
    apply sum_eq_zero
    intro i _
    by_cases hsi : s ∈ P i
    · have hti : t ∉ P i := by
        intro hti
        obtain ⟨hs', hes⟩ := (hp i s).1 hsi
        obtain ⟨ht', het⟩ := (hp i t).1 hti
        exact hst (congrArg Subtype.val (e.injective (hes.trans het.symm)))
      simp [bit_false hti]
    · simp [bit_false hsi]

private theorem solve (d h : Nat) (A B : Finset (U d)) (g : U d → W h)
    (hA : Down A) (hB : Down B) :
    (∀ m : Nat, (∃ L R w, @Fits d h m A B g L R w) ↔ (activeSets A B g).card ≤ m) ∧
    (∀ (L R : Fin (activeSets A B g).card → U d → Prop) (w : Fin (activeSets A B g).card → W h),
      Fits A B g L R w ↔ Terms A B g L R w) := by
  refine ⟨fun m => ⟨?_, canonical_fit hA hB⟩, fun L R w => ⟨terms_forward hA hB, terms_backward hA hB⟩⟩
  rintro ⟨L, R, w, hf⟩
  have h := (equations_optimal ((fit_equations hA hB L R w).1 hf)).1
  rwa [live_clipped, Fintype.card_fin] at h

end PEqualNP.Outside.L_lib_3252

theorem PEqualNP.Outside.L_lib_3252 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ d h : Nat,
  let U := Finset (Fin d)
  let W := Finset (Fin h)
  ∀ (A B : Finset U) (g : U → W),
  (∀ X ∈ A, ∀ S : U, S ⊆ X → S ∈ A) →
  (∀ Y ∈ B, ∀ S : U, S ⊆ Y → S ∈ B) →
  let sig := fun S : U => Finset.univ.filter (fun j : Fin h =>
    (S.powerset.filter (fun T => j ∈ g T)).card % 2 = 1)
  let active := (A ∩ B).filter (fun S => (sig S).Nonempty)
  let fits := fun (m : Nat) (L R : Fin m → U → Prop) (w : Fin m → W) =>
    ∀ X ∈ A, ∀ Y ∈ B, ∀ j : Fin h, j ∈ g (X ∩ Y) ↔
      (Finset.univ.filter (fun i => L i X ∧ R i Y ∧ j ∈ w i)).card % 2 = 1
  let reads := fun (F : Finset U) (X : U) =>
    (F.filter (fun S => S ⊆ X)).card % 2 = 1
  (∀ m : Nat, (∃ L R w, fits m L R w) ↔ active.card ≤ m) ∧
  (∀ (L R : Fin active.card → U → Prop) (w : Fin active.card → W),
    fits active.card L R w ↔
    ∃ P Q : Fin active.card → Finset U,
      (∀ i, P i ⊆ active.filter (fun S => sig S = w i) ∧
            Q i ⊆ active.filter (fun S => sig S = w i) ∧
            (∀ X ∈ A, L i X ↔ reads (P i) X) ∧
            (∀ Y ∈ B, R i Y ↔ reads (Q i) Y)) ∧
      (∀ S ∈ active, ∀ T ∈ active,
        (Finset.univ.filter (fun i => S ∈ P i ∧ T ∈ Q i)).card % 2 =
          if S = T then 1 else 0)) := by
  exact PEqualNP.Outside.L_lib_3252.solve
