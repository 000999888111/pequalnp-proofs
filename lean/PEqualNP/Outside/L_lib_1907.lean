import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1907

open Finset

def Adj {n : ℕ} (Q : Finset (Fin n)) : Prop :=
  Q.card ≤ 2 ∧ ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b →
    a.val = (b.val + 1) % n ∨ b.val = (a.val + 1) % n

def Clean (m r h : ℕ) (P : Fin h → Finset (Fin (2 * m))) : Prop :=
  ∀ S : Finset ℕ, (∃ i ∈ S, i < m) →
    r ≤ (univ.filter (fun j => ((P j).filter (fun y => y.val / 2 ∈ S)).card % 2 = 1)).card

def needFn (m r : ℕ) : ℕ :=
  if m = 0 then 0 else max ((r * (m + 1) + 1) / 2) (if r % 2 = 1 then ((r + 1) / 2) * m else 0)

theorem need_eq (m r : ℕ) [d1 : Decidable (m = 0)] [d2 : Decidable (r % 2 = 1)] :
    (if m = 0 then 0 else max ((r * (m + 1) + 1) / 2) (if r % 2 = 1 then ((r + 1) / 2) * m else 0))
      = needFn m r := by
  unfold needFn
  split_ifs <;> rfl

theorem succ_mod (n y : ℕ) (hy : y < n) : (y + 1) % n = if y + 1 = n then 0 else y + 1 := by
  split_ifs with h
  · rw [h]; exact Nat.mod_self n
  · exact Nat.mod_eq_of_lt (by omega)

theorem two_mem {α : Type} [DecidableEq α] (Q : Finset α) (h2 : Q.card ≤ 2) (a b z : α)
    (ha : a ∈ Q) (hb : b ∈ Q) (hab : a ≠ b) (hz : z ∈ Q) : z = a ∨ z = b := by
  by_contra hcon
  push Not at hcon
  have hsub : ({z, a, b} : Finset α) ⊆ Q := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have h3 : ({z, a, b} : Finset α).card = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simpa only [mem_singleton] using hab
    · simp only [mem_insert, mem_singleton]
      rintro (h | h)
      · exact hcon.1 h
      · exact hcon.2 h
  have := card_le_card hsub
  omega

theorem adj_of {m : ℕ} [dE : DecidableEq (Fin (2 * m))] (Q : Finset (Fin (2 * m)))
    [dS : DecidablePred (fun x : Fin (2 * m) => ∃ y ∈ Q, x.val = (y.val + 1) % (2 * m))]
    (h2 : Q.card ≤ 2)
    (h : (Q \ Finset.univ.filter
      (fun x : Fin (2 * m) => ∃ y ∈ Q, x.val = (y.val + 1) % (2 * m))).card ≤ 1) :
    Adj Q := by
  refine ⟨h2, fun a ha b hb hab => ?_⟩
  by_contra hcon
  push Not at hcon
  have key : ∀ z ∈ Q, z = a ∨ z = b := fun z hz => two_mem Q h2 a b z ha hb hab hz
  have hself : ∀ z : Fin (2 * m), z.val ≠ (z.val + 1) % (2 * m) := by
    intro z
    have := z.isLt
    rw [succ_mod _ _ z.isLt]
    split_ifs <;> omega
  have ha' : a ∈ Q \ Finset.univ.filter
      (fun x : Fin (2 * m) => ∃ y ∈ Q, x.val = (y.val + 1) % (2 * m)) := by
    simp only [mem_sdiff, mem_filter, mem_univ, true_and]
    refine ⟨ha, ?_⟩
    rintro ⟨y, hy, hay⟩
    rcases key y hy with rfl | rfl
    · exact hself _ hay
    · exact hcon.1 hay
  have hb' : b ∈ Q \ Finset.univ.filter
      (fun x : Fin (2 * m) => ∃ y ∈ Q, x.val = (y.val + 1) % (2 * m)) := by
    simp only [mem_sdiff, mem_filter, mem_univ, true_and]
    refine ⟨hb, ?_⟩
    rintro ⟨y, hy, hby⟩
    rcases key y hy with rfl | rfl
    · exact hcon.2 hby
    · exact hself _ hby
  exact hab (Finset.card_le_one.mp h a ha' b hb')

theorem adj_to {n : ℕ} [dE : DecidableEq (Fin n)] (Q : Finset (Fin n))
    [dS : DecidablePred (fun x : Fin n => ∃ y ∈ Q, x.val = (y.val + 1) % n)]
    (hQ : Adj Q) :
    Q.card ≤ 2 ∧ (Q \ Finset.univ.filter
      (fun x : Fin n => ∃ y ∈ Q, x.val = (y.val + 1) % n)).card ≤ 1 := by
  refine ⟨hQ.1, ?_⟩
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hab
  simp only [mem_sdiff, mem_filter, mem_univ, true_and] at ha hb
  rcases hQ.2 a ha.1 b hb.1 hab with h | h
  · exact ha.2 ⟨b, hb.1, h⟩
  · exact hb.2 ⟨a, ha.1, h⟩

theorem good_mem {n : ℕ} [dE : DecidableEq (Fin n)] (π : Equiv.Perm (Fin n))
    (hπ : ∀ i, (π i).val / 2 = i.val / 2)
    (U : Finset (Fin n)) (x y : Fin n) (hxy : x.val / 2 = y.val / 2) (hne : x ≠ y) :
    ((x ∈ U.image (fun i => π i) ↔ x ∈ U) ∧ (y ∈ U.image (fun i => π i) ↔ y ∈ U)) ∨
    ((x ∈ U.image (fun i => π i) ↔ y ∈ U) ∧ (y ∈ U.image (fun i => π i) ↔ x ∈ U)) := by
  have hval : ∀ z : Fin n, z.val / 2 = x.val / 2 → z = x ∨ z = y := by
    intro z hz
    have h1 : x.val ≠ y.val := fun h => hne (Fin.ext h)
    rcases (by omega : z.val = x.val ∨ z.val = y.val) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have hx := hval (π x) (hπ x)
  have hy := hval (π y) (by rw [hπ y]; exact hxy.symm)
  have mem : ∀ z, z ∈ U.image (fun i => π i) ↔ π.symm z ∈ U := by
    intro z
    simp only [mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [Equiv.symm_apply_apply]; exact hu
    · intro hz
      exact ⟨π.symm z, hz, Equiv.apply_symm_apply π z⟩
  rcases hx with hx | hx
  · have hy' : π y = y := by
      rcases hy with hy | hy
      · exact absurd (π.injective (hy.trans hx.symm)) (Ne.symm hne)
      · exact hy
    left
    rw [mem, mem]
    have e1 : π.symm x = x := by rw [Equiv.symm_apply_eq]; exact hx.symm
    have e2 : π.symm y = y := by rw [Equiv.symm_apply_eq]; exact hy'.symm
    rw [e1, e2]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · have hy' : π y = x := by
      rcases hy with hy | hy
      · exact hy
      · exact absurd (π.injective (hy.trans hx.symm)) (Ne.symm hne)
    right
    rw [mem, mem]
    have e1 : π.symm x = y := by rw [Equiv.symm_apply_eq]; exact hy'.symm
    have e2 : π.symm y = x := by rw [Equiv.symm_apply_eq]; exact hx.symm
    rw [e1, e2]
    exact ⟨Iff.rfl, Iff.rfl⟩

theorem good_sym {n : ℕ} [dE : DecidableEq (Fin n)] (π ρ : Equiv.Perm (Fin n))
    (hπ : ∀ i, (π i).val / 2 = i.val / 2) (hρ : ∀ i, (ρ i).val / 2 = i.val / 2)
    (U : Finset (Fin n)) (x y : Fin n) (hxy : x.val / 2 = y.val / 2)
    (h : ¬ (x ∈ U.image (fun i => π i) ↔ x ∈ U.image (fun i => ρ i))) :
    ¬ (y ∈ U.image (fun i => π i) ↔ y ∈ U.image (fun i => ρ i)) := by
  by_cases hne : x = y
  · subst hne; exact h
  · rcases good_mem π hπ U x y hxy hne with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases good_mem ρ hρ U x y hxy hne with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      rw [a1, b1] at h <;> rw [a2, b2] <;> tauto

def flipFn (m : ℕ) (y : Fin (2 * m)) : Fin (2 * m) :=
  ⟨if y.val % 2 = 0 then y.val + 1 else y.val - 1, by
    have := y.isLt
    split_ifs <;> omega⟩

theorem flip_inv (m : ℕ) : Function.Involutive (flipFn m) := by
  intro y
  apply Fin.ext
  simp only [flipFn]
  have := y.isLt
  split_ifs <;> omega

theorem bridge_lower {m r h : ℕ} [dE : DecidableEq (Fin (2 * m))]
    (P : Fin h → Finset (Fin (2 * m)))
    [dN : ∀ (A B : Finset (Fin (2 * m))),
      DecidablePred (fun j : Fin h => (A ∩ P j).card % 2 ≠ (B ∩ P j).card % 2)]
    (hw : ∀ (U : Finset (Fin (2 * m))) (π ρ : Equiv.Perm (Fin (2 * m))),
      (∀ i, (π i).val / 2 = i.val / 2) → (∀ i, (ρ i).val / 2 = i.val / 2) →
      U.image (fun i => π i) ≠ U.image (fun i => ρ i) →
      r ≤ (Finset.univ.filter (fun j => (U.image (fun i => π i) ∩ P j).card % 2 ≠
        (U.image (fun i => ρ i) ∩ P j).card % 2)).card) :
    Clean m r h P := by
  intro S hS
  obtain ⟨i, hiS, him⟩ := hS
  let fl : Equiv.Perm (Fin (2 * m)) := (flip_inv m).toPerm (flipFn m)
  have hfl : ∀ y, fl y = flipFn m y := fun y => rfl
  have hflv : ∀ y : Fin (2 * m), (fl y).val = if y.val % 2 = 0 then y.val + 1 else y.val - 1 :=
    fun y => rfl
  let U : Finset (Fin (2 * m)) := Finset.univ.filter (fun x => x.val % 2 = 0 ∧ x.val / 2 ∈ S)
  have memA : ∀ y, y ∈ U.image (fun i => (1 : Equiv.Perm (Fin (2 * m))) i) ↔
      (y.val % 2 = 0 ∧ y.val / 2 ∈ S) := by
    intro y
    simp only [mem_image, Equiv.Perm.coe_one, id_eq, exists_eq_right, U, mem_filter, mem_univ,
      true_and]
  have memB : ∀ y, y ∈ U.image (fun i => fl i) ↔ (y.val % 2 = 1 ∧ y.val / 2 ∈ S) := by
    intro y
    simp only [mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      simp only [U, mem_filter, mem_univ, true_and] at hu
      rw [hflv, if_pos hu.1]
      have e : (u.val + 1) / 2 = u.val / 2 := by omega
      rw [e]
      exact ⟨by omega, hu.2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fl y, ?_, ?_⟩
      · simp only [U, mem_filter, mem_univ, true_and]
        rw [hflv, if_neg (by omega)]
        have e : (y.val - 1) / 2 = y.val / 2 := by omega
        rw [e]
        exact ⟨by omega, h2⟩
      · rw [hfl, hfl]; exact flip_inv m y
  have hne : U.image (fun i => (1 : Equiv.Perm (Fin (2 * m))) i) ≠ U.image (fun i => fl i) := by
    intro heq
    have h1 : (⟨2 * i, by omega⟩ : Fin (2 * m)) ∈
        U.image (fun i => (1 : Equiv.Perm (Fin (2 * m))) i) := by
      rw [memA]
      refine ⟨by simp, ?_⟩
      have e : (2 * i) / 2 = i := by omega
      show (2 * i) / 2 ∈ S
      rw [e]; exact hiS
    rw [heq, memB] at h1
    have h2 := h1.1
    simp only [Nat.mul_mod_right] at h2
    omega
  have hgood : ∀ y, (fl y).val / 2 = y.val / 2 := by
    intro y
    rw [hflv]
    split_ifs <;> omega
  refine le_trans (hw U 1 fl (fun _ => rfl) hgood hne) (card_le_card ?_)
  intro j
  simp only [mem_filter, mem_univ, true_and]
  intro hj
  have hdisj : Disjoint (U.image (fun i => (1 : Equiv.Perm (Fin (2 * m))) i) ∩ P j)
      (U.image (fun i => fl i) ∩ P j) := by
    rw [disjoint_left]
    intro y hy1 hy2
    rw [mem_inter, memA] at hy1
    rw [mem_inter, memB] at hy2
    omega
  have heq : (P j).filter (fun y => y.val / 2 ∈ S) =
      (U.image (fun i => (1 : Equiv.Perm (Fin (2 * m))) i) ∩ P j) ∪
        (U.image (fun i => fl i) ∩ P j) := by
    ext y
    rw [mem_union, mem_inter, mem_inter, memA, memB, mem_filter]
    have : y.val % 2 = 0 ∨ y.val % 2 = 1 := by omega
    tauto
  rw [heq, card_union_of_disjoint hdisj]
  omega

theorem bridge_upper {m r h : ℕ} [dE : DecidableEq (Fin (2 * m))]
    (P : Fin h → Finset (Fin (2 * m)))
    [dN : ∀ (A B : Finset (Fin (2 * m))),
      DecidablePred (fun j : Fin h => (A ∩ P j).card % 2 ≠ (B ∩ P j).card % 2)]
    (hC : Clean m r h P)
    (U : Finset (Fin (2 * m))) (π ρ : Equiv.Perm (Fin (2 * m)))
    (hπ : ∀ i, (π i).val / 2 = i.val / 2) (hρ : ∀ i, (ρ i).val / 2 = i.val / 2)
    (hne : U.image (fun i => π i) ≠ U.image (fun i => ρ i)) :
    r ≤ (Finset.univ.filter (fun j => (U.image (fun i => π i) ∩ P j).card % 2 ≠
        (U.image (fun i => ρ i) ∩ P j).card % 2)).card := by
  generalize hA : U.image (fun i => π i) = A at *
  generalize hB : U.image (fun i => ρ i) = B at *
  have hsym : ∀ x y : Fin (2 * m), x.val / 2 = y.val / 2 → ¬ (x ∈ A ↔ x ∈ B) →
      ¬ (y ∈ A ↔ y ∈ B) := by
    intro x y hxy hx
    rw [← hA, ← hB] at hx ⊢
    exact good_sym π ρ hπ hρ U x y hxy hx
  let S : Finset ℕ := ((A \ B) ∪ (B \ A)).image (fun x => x.val / 2)
  have hS : ∀ y : Fin (2 * m), y.val / 2 ∈ S ↔ ¬ (y ∈ A ↔ y ∈ B) := by
    intro y
    simp only [S, mem_image, mem_union, mem_sdiff]
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact hsym x y hxy (by tauto)
    · intro hy
      exact ⟨y, by tauto, rfl⟩
  have hex : ∃ y : Fin (2 * m), ¬ (y ∈ A ↔ y ∈ B) := by
    by_contra hcon
    push Not at hcon
    exact hne (Finset.ext hcon)
  obtain ⟨y0, hy0⟩ := hex
  refine le_trans (hC S ⟨y0.val / 2, (hS y0).2 hy0, by have := y0.isLt; omega⟩) (card_le_card ?_)
  intro j
  simp only [mem_filter, mem_univ, true_and]
  intro hj
  have e1 := card_filter_add_card_filter_not (s := A ∩ P j) (fun y => y ∈ B)
  have e2 := card_filter_add_card_filter_not (s := B ∩ P j) (fun y => y ∈ A)
  have e3 : (A ∩ P j).filter (fun y => y ∈ B) = (B ∩ P j).filter (fun y => y ∈ A) := by
    ext y
    simp only [mem_filter, mem_inter]
    tauto
  have hdisj : Disjoint ((A ∩ P j).filter (fun y => ¬ y ∈ B))
      ((B ∩ P j).filter (fun y => ¬ y ∈ A)) := by
    rw [disjoint_left]
    intro y hy1 hy2
    simp only [mem_filter, mem_inter] at hy1 hy2
    tauto
  have e4 : (P j).filter (fun y => y.val / 2 ∈ S) =
      (A ∩ P j).filter (fun y => ¬ y ∈ B) ∪ (B ∩ P j).filter (fun y => ¬ y ∈ A) := by
    ext y
    simp only [mem_filter, mem_union, mem_inter, hS]
    tauto
  rw [e4, card_union_of_disjoint hdisj] at hj
  rw [e3] at e1
  omega

theorem mod_succ (m v : ℕ) (hm : 0 < m) :
    (v + 1) % m = if v % m + 1 = m then 0 else v % m + 1 := by
  rw [← Nat.mod_add_mod]
  exact succ_mod m (v % m) (Nat.mod_lt _ hm)

theorem per_sum (m : ℕ) (f : ℕ → ℕ) (hf : ∀ v, f (v + m) = f v) (a : ℕ) :
    ∑ v ∈ Ico a (a + m), f v = ∑ v ∈ range m, f v := by
  induction a with
  | zero => rw [Nat.zero_add, range_eq_Ico]
  | succ a ih =>
    have h1 := Finset.sum_eq_sum_Ico_succ_bot (show a < a + m + 1 by omega) f
    have h2 := Finset.sum_Ico_succ_top (show a ≤ a + m by omega) f
    have h3 : a + 1 + m = a + m + 1 := by omega
    rw [h3]
    have := hf a
    omega

theorem seg (m k : ℕ) (T S : ℕ → ℕ) (hS : ∀ v, S (v + m) = S v)
    (hcut : ∀ g b, g < b → b < g + m → 2 * k + 1 ≤ T g + T b + ∑ v ∈ Ico g b, S v)
    (hall : 2 * k + 1 ≤ ∑ v ∈ range m, S v) :
    ∀ d g b, b = g + d → 0 < d → d ≤ m → T g ≤ k → T b ≤ k →
      (k + 1) * d ≤ ∑ v ∈ Ico g b, (T v + S v) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro g b hb hd hdm hg hbk
    by_cases hc : ∃ c, g < c ∧ c < b ∧ T c ≤ k
    · obtain ⟨c, hgc, hcb, hck⟩ := hc
      have i1 := ih (c - g) (by omega) g c (by omega) (by omega) (by omega) hg hck
      have i2 := ih (b - c) (by omega) c b (by omega) (by omega) (by omega) hck hbk
      have hsplit := Finset.sum_Ico_consecutive (fun v => T v + S v) (le_of_lt hgc) (le_of_lt hcb)
      have hmul : (k + 1) * d = (k + 1) * (c - g) + (k + 1) * (b - c) := by
        rw [← Nat.mul_add]; congr 1; omega
      omega
    · push Not at hc
      have hsum : ∑ v ∈ Ico g b, (T v + S v) = ∑ v ∈ Ico g b, T v + ∑ v ∈ Ico g b, S v :=
        Finset.sum_add_distrib
      have hT := Finset.sum_eq_sum_Ico_succ_bot (show g < b by omega) T
      have hheavy : (Ico (g + 1) b).card • (k + 1) ≤ ∑ v ∈ Ico (g + 1) b, T v := by
        apply Finset.card_nsmul_le_sum
        intro v hv
        rw [mem_Ico] at hv
        exact hc v (by omega) hv.2
      rw [Nat.card_Ico, smul_eq_mul] at hheavy
      have hSs : 2 * k + 1 ≤ T g + T b + ∑ v ∈ Ico g b, S v := by
        by_cases hlt : d < m
        · exact hcut g b (by omega) (by omega)
        · have hdm' : d = m := by omega
          have := per_sum m S hS g
          rw [hb, hdm', this]
          omega
      have hmul : (k + 1) * d = (b - (g + 1)) * (k + 1) + (k + 1) := by
        have : d = (b - (g + 1)) + 1 := by omega
        rw [this]; ring
      omega

theorem ring_bound (m k : ℕ) (T S : ℕ → ℕ) (hT : ∀ v, T (v + m) = T v)
    (hS : ∀ v, S (v + m) = S v)
    (hcut : ∀ g b, g < b → b < g + m → 2 * k + 1 ≤ T g + T b + ∑ v ∈ Ico g b, S v)
    (hall : 2 * k + 1 ≤ ∑ v ∈ range m, S v) :
    (k + 1) * m ≤ ∑ v ∈ range m, (T v + S v) := by
  by_cases hm : m = 0
  · subst hm; simp
  by_cases hl : ∃ a, a < m ∧ T a ≤ k
  · obtain ⟨a, ham, hak⟩ := hl
    have h1 := seg m k T S hS hcut hall m a (a + m) rfl (by omega) le_rfl hak
      (by rw [hT]; exact hak)
    rw [per_sum m (fun v => T v + S v) (fun v => by simp only [hT, hS]) a] at h1
    exact h1
  · push Not at hl
    have h1 : (range m).card • (k + 1) ≤ ∑ v ∈ range m, (T v + S v) := by
      apply Finset.card_nsmul_le_sum
      intro v hv
      rw [mem_range] at hv
      have := hl v hv
      omega
    rw [card_range, smul_eq_mul] at h1
    rw [Nat.mul_comm]; exact h1

def prd (m g : ℕ) : ℕ := if g = 0 then 2 * m - 1 else 2 * g - 1

def pv (m w : ℕ) : ℕ := if w = 0 then m - 1 else w - 1

def IsGap {m : ℕ} (Q : Finset (Fin (2 * m))) (g : ℕ) : Prop :=
  Q.card = 2 ∧ (∃ x ∈ Q, x.val = 2 * g) ∧ (∃ x ∈ Q, x.val = prd m g)

def IsSpoke {m : ℕ} (Q : Finset (Fin (2 * m))) (g : ℕ) : Prop :=
  Q.card = 1 ∧ ∃ x ∈ Q, x.val / 2 = g

open Classical in
noncomputable def Tc {m h : ℕ} (P : Fin h → Finset (Fin (2 * m))) (g : ℕ) : ℕ :=
  (univ.filter (fun j => IsGap (P j) g)).card

open Classical in
noncomputable def Sc {m h : ℕ} (P : Fin h → Finset (Fin (2 * m))) (g : ℕ) : ℕ :=
  (univ.filter (fun j => IsSpoke (P j) g)).card

theorem type_uniq {m : ℕ} (Q : Finset (Fin (2 * m))) (v v' : ℕ)
    (h : IsGap Q v ∨ IsSpoke Q v) (h' : IsGap Q v' ∨ IsSpoke Q v') : v = v' := by
  rcases h with ⟨hc, ⟨x, hx, hxv⟩, ⟨x1, hx1, hx1v⟩⟩ | ⟨hc, x, hx, hxv⟩ <;>
    rcases h' with ⟨hc', ⟨x', hx', hxv'⟩, ⟨x1', hx1', hx1v'⟩⟩ | ⟨hc', x', hx', hxv'⟩
  · have hp : prd m v % 2 = 1 := by
      unfold prd
      have := x1.isLt
      split_ifs <;> omega
    have hne : x ≠ x1 := by
      intro e
      have := congrArg Fin.val e
      omega
    rcases two_mem Q (by omega) x x1 x' hx hx1 hne hx' with e | e
    · have := congrArg Fin.val e
      omega
    · have := congrArg Fin.val e
      omega
  · omega
  · omega
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
    rw [mem_singleton] at hx hx'
    rw [hx] at hxv
    rw [hx'] at hxv'
    omega

theorem count_le {m h : ℕ} (P : Fin h → Finset (Fin (2 * m))) :
    ∑ v ∈ range m, (Tc P v + Sc P v) ≤ h := by
  classical
  have hper : ∀ j : Fin h, ∑ v ∈ range m,
      ((if IsGap (P j) v then 1 else 0) + (if IsSpoke (P j) v then 1 else 0)) ≤ 1 := by
    intro j
    have h1 : ∑ v ∈ range m,
        ((if IsGap (P j) v then 1 else 0) + (if IsSpoke (P j) v then 1 else 0)) ≤
        ∑ v ∈ range m, (if (IsGap (P j) v ∨ IsSpoke (P j) v) then 1 else 0) := by
      apply sum_le_sum
      intro v _
      by_cases hG : IsGap (P j) v
      · by_cases hS : IsSpoke (P j) v
        · have := hG.1
          have := hS.1
          omega
        · rw [if_pos hG, if_neg hS, if_pos (Or.inl hG)]
      · by_cases hS : IsSpoke (P j) v
        · rw [if_neg hG, if_pos hS, if_pos (Or.inr hS)]
        · rw [if_neg hG, if_neg hS]; exact Nat.zero_le _
    refine le_trans h1 ?_
    rw [← card_filter, card_le_one]
    intro v hv v' hv'
    rw [mem_filter] at hv hv'
    exact type_uniq _ v v' hv.2 hv'.2
  have h2 : ∑ v ∈ range m, (Tc P v + Sc P v) = ∑ j : Fin h, ∑ v ∈ range m,
      ((if IsGap (P j) v then 1 else 0) + (if IsSpoke (P j) v then 1 else 0)) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    rw [sum_add_distrib, ← card_filter, ← card_filter]
    rfl
  rw [h2]
  refine le_trans (sum_le_sum (fun j _ => hper j)) ?_
  simp

theorem pair_filter_odd {α : Type} [DecidableEq α] (a c : α) (hac : a ≠ c) (p : α → Prop)
    [DecidablePred p] (h : (({a, c} : Finset α).filter p).card % 2 = 1) :
    (p a ∧ ¬ p c) ∨ (¬ p a ∧ p c) := by
  by_cases ha : p a <;> by_cases hc : p c
  · exfalso
    rw [filter_true_of_mem (by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption), card_pair hac] at h
    omega
  · exact Or.inl ⟨ha, hc⟩
  · exact Or.inr ⟨ha, hc⟩
  · exfalso
    rw [filter_false_of_mem (by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption), card_empty] at h
    omega

theorem gap_of {m : ℕ} (Q : Finset (Fin (2 * m))) (hc : Q.card = 2) (hd tl : Fin (2 * m))
    (hhd : hd ∈ Q) (htl : tl ∈ Q) (hadj : hd.val = (tl.val + 1) % (2 * m))
    (hne : hd.val / 2 ≠ tl.val / 2) :
    IsGap Q (hd.val / 2) ∧ tl.val / 2 = pv m (hd.val / 2) := by
  have h1 := hd.isLt
  have h2 := tl.isLt
  rw [succ_mod _ _ tl.isLt] at hadj
  have e1 : hd.val = 2 * (hd.val / 2) := by
    split_ifs at hadj <;> omega
  have e2 : tl.val = prd m (hd.val / 2) := by
    unfold prd
    split_ifs at hadj <;> split_ifs <;> omega
  have e3 : tl.val / 2 = pv m (hd.val / 2) := by
    unfold pv
    split_ifs at hadj <;> split_ifs <;> omega
  exact ⟨⟨hc, ⟨hd, hhd, e1⟩, ⟨tl, htl, e2⟩⟩, e3⟩

theorem arc_bd (m g b w : ℕ) (hm : 0 < m) (hgb : g < b) (hbm : b < g + m) (hw : w < m)
    (hx : (w ∈ (Ico g b).image (fun v => v % m) ∧ pv m w ∉ (Ico g b).image (fun v => v % m)) ∨
      (w ∉ (Ico g b).image (fun v => v % m) ∧ pv m w ∈ (Ico g b).image (fun v => v % m))) :
    w = g % m ∨ w = b % m := by
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    obtain ⟨v, hv, hvw⟩ := mem_image.1 h1
    rw [mem_Ico] at hv
    by_contra hne
    have hvg : v ≠ g := by
      intro e
      rw [e] at hvw
      exact hne hvw.symm
    apply h2
    refine mem_image.2 ⟨v - 1, mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩
    have hs := mod_succ m (v - 1) hm
    have e : v - 1 + 1 = v := by omega
    rw [e] at hs
    have hlt := Nat.mod_lt (v - 1) hm
    show (v - 1) % m = pv m w
    unfold pv
    split_ifs at hs <;> split_ifs <;> omega
  · right
    obtain ⟨v, hv, hvw⟩ := mem_image.1 h2
    rw [mem_Ico] at hv
    have hs := mod_succ m v hm
    have hlt := Nat.mod_lt v hm
    have hvw' : v % m = pv m w := hvw
    unfold pv at hvw'
    have e : (v + 1) % m = w := by
      split_ifs at hs <;> split_ifs at hvw' <;> omega
    by_cases hvb : v + 1 = b
    · rw [← hvb]; exact e.symm
    · exfalso
      apply h1
      exact mem_image.2 ⟨v + 1, mem_Ico.2 ⟨by omega, by omega⟩, e⟩

theorem gap_class {m : ℕ} (hm : 0 < m) (Q : Finset (Fin (2 * m))) (g b : ℕ) (hgb : g < b)
    (hbm : b < g + m) (hc : Q.card = 2) (hd tl : Fin (2 * m))
    (hhd : hd ∈ Q) (htl : tl ∈ Q) (hadj : hd.val = (tl.val + 1) % (2 * m))
    (hx : (hd.val / 2 ∈ (Ico g b).image (fun v => v % m) ∧
        tl.val / 2 ∉ (Ico g b).image (fun v => v % m)) ∨
      (hd.val / 2 ∉ (Ico g b).image (fun v => v % m) ∧
        tl.val / 2 ∈ (Ico g b).image (fun v => v % m))) :
    IsGap Q (g % m) ∨ IsGap Q (b % m) := by
  have hne : hd.val / 2 ≠ tl.val / 2 := by
    intro e
    rw [e] at hx
    tauto
  obtain ⟨hG, hp⟩ := gap_of Q hc hd tl hhd htl hadj hne
  rw [hp] at hx
  have hw : hd.val / 2 < m := by
    have := hd.isLt
    omega
  rcases arc_bd m g b (hd.val / 2) hm hgb hbm hw hx with e | e
  · left; rw [← e]; exact hG
  · right; rw [← e]; exact hG

theorem cut_arc {m r h : ℕ} (hm : 0 < m) (P : Fin h → Finset (Fin (2 * m)))
    (hA : ∀ j, Adj (P j)) (hC : Clean m r h P) (g b : ℕ) (hgb : g < b) (hbm : b < g + m) :
    r ≤ Tc P (g % m) + Tc P (b % m) + ∑ v ∈ Ico g b, Sc P (v % m) := by
  classical
  have h0 := hC ((Ico g b).image (fun v => v % m))
    ⟨g % m, mem_image.2 ⟨g, mem_Ico.2 ⟨le_rfl, hgb⟩, rfl⟩, Nat.mod_lt _ hm⟩
  refine le_trans h0 ?_
  have hsub : univ.filter (fun j => ((P j).filter
        (fun y => y.val / 2 ∈ (Ico g b).image (fun v => v % m))).card % 2 = 1) ⊆
      (univ.filter (fun j => IsGap (P j) (g % m)) ∪ univ.filter (fun j => IsGap (P j) (b % m))) ∪
        (Ico g b).biUnion (fun v => univ.filter (fun j => IsSpoke (P j) (v % m))) := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_biUnion, mem_Ico]
    have hcard := (hA j).1
    have hfl : ((P j).filter
        (fun y => y.val / 2 ∈ (Ico g b).image (fun v => v % m))).card ≤ (P j).card :=
      card_filter_le _ _
    rcases (by omega : (P j).card = 1 ∨ (P j).card = 2) with h1 | h2
    · right
      obtain ⟨a, ha⟩ := card_eq_one.mp h1
      have hmem : a.val / 2 ∈ (Ico g b).image (fun v => v % m) := by
        by_contra hcon
        rw [ha, filter_singleton, if_neg hcon, card_empty] at hj
        omega
      obtain ⟨v, hv, hve⟩ := mem_image.1 hmem
      exact ⟨v, mem_Ico.1 hv, h1, a, by rw [ha]; exact mem_singleton_self a, hve.symm⟩
    · left
      obtain ⟨a, c, hac, hQ⟩ := card_eq_two.mp h2
      have ha : a ∈ P j := by rw [hQ]; exact mem_insert_self _ _
      have hcm : c ∈ P j := by rw [hQ]; exact mem_insert_of_mem (mem_singleton_self c)
      rw [hQ] at hj
      have hx := pair_filter_odd a c hac _ hj
      rcases (hA j).2 a ha c hcm hac with hadj | hadj
      · exact gap_class hm (P j) g b hgb hbm h2 a c ha hcm hadj hx
      · exact gap_class hm (P j) g b hgb hbm h2 c a hcm ha hadj (hx.symm.imp And.symm And.symm)
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := add_le_add (card_union_le _ _) card_biUnion_le

theorem cut_all {m r h : ℕ} (hm : 0 < m) (P : Fin h → Finset (Fin (2 * m)))
    (hA : ∀ j, Adj (P j)) (hC : Clean m r h P) :
    r ≤ ∑ v ∈ range m, Sc P v := by
  classical
  have h0 := hC (range m) ⟨0, mem_range.2 hm, hm⟩
  refine le_trans h0 ?_
  have hsub : univ.filter (fun j => ((P j).filter
        (fun y => y.val / 2 ∈ range m)).card % 2 = 1) ⊆
        (range m).biUnion (fun v => univ.filter (fun j => IsSpoke (P j) v)) := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    have hcard := (hA j).1
    rw [filter_true_of_mem (by
      intro y _
      have := y.isLt
      rw [mem_range]; omega)] at hj
    obtain ⟨a, ha⟩ := card_eq_one.mp (by omega : (P j).card = 1)
    refine ⟨a.val / 2, ?_, by omega, a, by rw [ha]; exact mem_singleton_self a, rfl⟩
    have := a.isLt
    rw [mem_range]; omega
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_biUnion_le

theorem low3 {m r h : ℕ} (hm : 0 < m) (k : ℕ) (hr : r = 2 * k + 1)
    (P : Fin h → Finset (Fin (2 * m)))
    (hA : ∀ j, Adj (P j)) (hC : Clean m r h P) : (k + 1) * m ≤ h := by
  have hb := ring_bound m k (fun v => Tc P (v % m)) (fun v => Sc P (v % m))
    (fun v => by simp only [Nat.add_mod_right]) (fun v => by simp only [Nat.add_mod_right])
    (fun g b hgb hbm => by
      have := cut_arc hm P hA hC g b hgb hbm
      omega)
    (by
      have h1 := cut_all hm P hA hC
      have h2 : ∑ v ∈ range m, Sc P (v % m) = ∑ v ∈ range m, Sc P v :=
        sum_congr rfl (fun v hv => by rw [Nat.mod_eq_of_lt (mem_range.1 hv)])
      omega)
  have h2 : ∑ v ∈ range m, (Tc P (v % m) + Sc P (v % m)) = ∑ v ∈ range m, (Tc P v + Sc P v) :=
    sum_congr rfl (fun v hv => by rw [Nat.mod_eq_of_lt (mem_range.1 hv)])
  have h3 := count_le P
  omega

theorem low1 {m r h : ℕ} (hm : 0 < m) (P : Fin h → Finset (Fin (2 * m)))
    (hA : ∀ j, Adj (P j)) (hC : Clean m r h P) :
    r * m ≤ ∑ j, (P j).card ∧ r * m + r ≤ 2 * h := by
  have hA1 : ∀ i ∈ range m, r ≤ ∑ j : Fin h,
      (if ((P j).filter (fun y => y.val / 2 = i)).card % 2 = 1 then 1 else 0) := by
    intro i hi
    have h0 := hC {i} ⟨i, mem_singleton_self i, mem_range.1 hi⟩
    simp only [mem_singleton] at h0
    rw [card_filter] at h0
    exact h0
  have hB : r ≤ ∑ j : Fin h, (if (P j).card % 2 = 1 then 1 else 0) := by
    have h0 := hC (range m) ⟨0, mem_range.2 hm, hm⟩
    rw [card_filter] at h0
    refine le_trans h0 (le_of_eq (sum_congr rfl (fun j _ => ?_)))
    rw [filter_true_of_mem (by
      intro y _
      have := y.isLt
      rw [mem_range]; omega)]
  have hsumA : (range m).card • r ≤ ∑ i ∈ range m, ∑ j : Fin h,
      (if ((P j).filter (fun y => y.val / 2 = i)).card % 2 = 1 then 1 else 0) :=
    Finset.card_nsmul_le_sum _ _ _ hA1
  rw [card_range, smul_eq_mul, sum_comm] at hsumA
  have hfib : ∀ j : Fin h, (P j).card =
      ∑ i ∈ range m, ((P j).filter (fun y => y.val / 2 = i)).card := by
    intro j
    apply Finset.card_eq_sum_card_fiberwise
    intro y _
    have := y.isLt
    simp only [mem_coe, mem_range]; omega
  have hX : ∀ j : Fin h, ∑ i ∈ range m,
      (if ((P j).filter (fun y => y.val / 2 = i)).card % 2 = 1 then 1 else 0) ≤ (P j).card := by
    intro j
    rw [hfib j]
    apply sum_le_sum
    intro i _
    split_ifs <;> omega
  constructor
  · rw [Nat.mul_comm]
    exact le_trans hsumA (sum_le_sum (fun j _ => hX j))
  · have hsum2 : m * r + r ≤ ∑ j : Fin h, ((∑ i ∈ range m,
        (if ((P j).filter (fun y => y.val / 2 = i)).card % 2 = 1 then 1 else 0)) +
        (if (P j).card % 2 = 1 then 1 else 0)) := by
      rw [sum_add_distrib]
      exact add_le_add hsumA hB
    have hle : ∑ j : Fin h, ((∑ i ∈ range m,
        (if ((P j).filter (fun y => y.val / 2 = i)).card % 2 = 1 then 1 else 0)) +
        (if (P j).card % 2 = 1 then 1 else 0)) ≤ ∑ j : Fin h, 2 := by
      apply sum_le_sum
      intro j _
      have h1 := hX j
      have h2 := (hA j).1
      split_ifs <;> omega
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hle
    rw [Nat.mul_comm r m]
    omega

theorem main_lower (m r h : ℕ) (hr : 0 < r) (P : Fin h → Finset (Fin (2 * m)))
    (hA : ∀ j, Adj (P j)) (hC : Clean m r h P) :
    needFn m r ≤ h ∧ r * m ≤ ∑ j, (P j).card := by
  by_cases hm : m = 0
  · subst hm
    simp [needFn]
  · have h1 := low1 (Nat.pos_of_ne_zero hm) P hA hC
    refine ⟨?_, h1.1⟩
    unfold needFn
    rw [if_neg hm]
    apply max_le
    · have : r * (m + 1) = r * m + r := by ring
      have h2 := h1.2
      omega
    · split_ifs with hodd
      · have hk : r = 2 * (r / 2) + 1 := by omega
        have e : (r + 1) / 2 = r / 2 + 1 := by omega
        rw [e]
        exact low3 (Nat.pos_of_ne_zero hm) (r / 2) hk P hA hC
      · exact Nat.zero_le _

theorem prd_lt (m v : ℕ) (hv : v < m) : prd m v < 2 * m := by
  unfold prd
  split_ifs <;> omega

theorem prd_div (m v : ℕ) (hv : v < m) : prd m v / 2 = pv m v := by
  unfold prd pv
  split_ifs <;> omega

def gapset (m v : ℕ) : Finset (Fin (2 * m)) :=
  univ.filter (fun y => y.val = 2 * v ∨ y.val = prd m v)

def spoke (m v : ℕ) : Finset (Fin (2 * m)) :=
  univ.filter (fun y => y.val = 2 * v)

theorem spoke_eq (m v : ℕ) (hv : v < m) :
    spoke m v = {(⟨2 * v, by omega⟩ : Fin (2 * m))} := by
  ext y
  simp only [spoke, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]

theorem gapset_eq (m v : ℕ) (hv : v < m) :
    gapset m v = {(⟨2 * v, by omega⟩ : Fin (2 * m)), (⟨prd m v, prd_lt m v hv⟩ : Fin (2 * m))} := by
  ext y
  simp only [gapset, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]

theorem gap_ne (m v : ℕ) (hv : v < m) :
    (⟨2 * v, by omega⟩ : Fin (2 * m)) ≠ (⟨prd m v, prd_lt m v hv⟩ : Fin (2 * m)) := by
  intro e
  have e' := congrArg Fin.val e
  simp only at e'
  unfold prd at e'
  split_ifs at e' <;> omega

theorem adj_empty {n : ℕ} : Adj (∅ : Finset (Fin n)) := by
  refine ⟨by simp, ?_⟩
  intro a ha
  simp at ha

theorem adj_spoke (m v : ℕ) (hv : v < m) : Adj (spoke m v) := by
  rw [spoke_eq m v hv]
  refine ⟨by simp, ?_⟩
  intro a ha b hb hab
  rw [mem_singleton] at ha hb
  exact absurd (ha.trans hb.symm) hab

theorem adj_gap (m v : ℕ) (hv : v < m) : Adj (gapset m v) := by
  refine ⟨?_, ?_⟩
  · rw [gapset_eq m v hv]
    exact card_le_two
  · intro a ha b hb hab
    simp only [gapset, mem_filter, mem_univ, true_and] at ha hb
    have h1 := a.isLt
    have h2 := b.isLt
    have hne : a.val ≠ b.val := fun e => hab (Fin.ext e)
    rw [succ_mod _ _ a.isLt, succ_mod _ _ b.isLt]
    unfold prd at ha hb
    split_ifs at ha hb ⊢ <;> omega

theorem pair_filter_odd_iff {α : Type} [DecidableEq α] (a c : α) (hac : a ≠ c) (p : α → Prop)
    [DecidablePred p] :
    (({a, c} : Finset α).filter p).card % 2 = 1 ↔ (p a ∧ ¬ p c) ∨ (¬ p a ∧ p c) := by
  constructor
  · exact pair_filter_odd a c hac p
  · rintro (⟨ha, hc⟩ | ⟨ha, hc⟩)
    · rw [filter_insert, if_pos ha, filter_singleton, if_neg hc]
      rfl
    · rw [filter_insert, if_neg ha, filter_singleton, if_pos hc]
      rfl

def Fodd {m : ℕ} (S : Finset ℕ) (Q : Finset (Fin (2 * m))) : ℕ :=
  if (Q.filter (fun y => y.val / 2 ∈ S)).card % 2 = 1 then 1 else 0

theorem Fodd_spoke {m : ℕ} (S : Finset ℕ) (v : ℕ) (hv : v < m) :
    Fodd S (spoke m v) = if v ∈ S then 1 else 0 := by
  rw [Fodd, spoke_eq m v hv, filter_singleton]
  have e : (2 * v) / 2 = v := by omega
  have hmem : ((⟨2 * v, by omega⟩ : Fin (2 * m)).val / 2 ∈ S) ↔ v ∈ S := by
    show (2 * v) / 2 ∈ S ↔ v ∈ S
    rw [e]
  by_cases h : v ∈ S
  · rw [if_pos (hmem.2 h), card_singleton, if_pos h]
    rfl
  · rw [if_neg (fun h' => h (hmem.1 h')), card_empty, if_neg h]
    rfl

theorem Fodd_gap {m : ℕ} (S : Finset ℕ) (v : ℕ) (hv : v < m) :
    Fodd S (gapset m v) =
      if (v ∈ S ∧ pv m v ∉ S) ∨ (v ∉ S ∧ pv m v ∈ S) then 1 else 0 := by
  rw [Fodd, gapset_eq m v hv]
  apply if_congr ?_ rfl rfl
  rw [pair_filter_odd_iff _ _ (gap_ne m v hv)]
  have e : (2 * v) / 2 = v := by omega
  show ((2 * v) / 2 ∈ S ∧ ¬ (prd m v) / 2 ∈ S) ∨ (¬ (2 * v) / 2 ∈ S ∧ (prd m v) / 2 ∈ S) ↔ _
  rw [e, prd_div m v hv]

theorem flat_sum {α : Type} (m : ℕ) (a : ℕ → ℕ) (G : ℕ → α) (F : α → ℕ) :
    (((List.range m).flatMap (fun v => List.replicate (a v) (G v))).map F).sum =
      ∑ v ∈ range m, a v * F (G v) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    simp

def Lst (m r c x : ℕ) : List (Finset (Fin (2 * m))) :=
  (List.range m).flatMap (fun v => List.replicate (if v = 0 then c - x else c) (gapset m v))
  ++ (List.range m).flatMap (fun v => List.replicate (r - 2 * c) (spoke m v))
  ++ (List.replicate x (spoke m 0) ++ List.replicate x (spoke m (m - 1)))

theorem Lst_sum (m r c x : ℕ) (F : Finset (Fin (2 * m)) → ℕ) :
    ((Lst m r c x).map F).sum =
      ∑ v ∈ range m, (if v = 0 then c - x else c) * F (gapset m v) +
      ∑ v ∈ range m, (r - 2 * c) * F (spoke m v) +
      (x * F (spoke m 0) + x * F (spoke m (m - 1))) := by
  unfold Lst
  simp only [List.map_append, List.sum_append, flat_sum, List.map_replicate, List.sum_replicate,
    smul_eq_mul]

theorem Lst_adj (m r c x : ℕ) (hm : 0 < m) : ∀ Q ∈ Lst m r c x, Adj Q := by
  intro Q hQ
  simp only [Lst, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_replicate] at hQ
  rcases hQ with (⟨v, hv, -, rfl⟩ | ⟨v, hv, -, rfl⟩) | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact adj_gap m v hv
  · exact adj_spoke m v hv
  · exact adj_spoke m 0 hm
  · exact adj_spoke m (m - 1) (by omega)

theorem getD_sum {α : Type} (d : α) (F : α → ℕ) (hd : F d = 0) :
    ∀ (L : List α) (h : ℕ), L.length ≤ h → ∑ j : Fin h, F (L.getD j.val d) = (L.map F).sum := by
  intro L
  induction L with
  | nil =>
    intro h _
    simp [hd]
  | cons a L ih =>
    intro h hh
    cases h with
    | zero => simp at hh
    | succ h =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ,
        List.map_cons, List.sum_cons]
      rw [ih h (by simpa using hh)]

theorem getD_all {α : Type} (d : α) (p : α → Prop) (hd : p d) (L : List α)
    (hL : ∀ Q ∈ L, p Q) (j : ℕ) : p (L.getD j d) := by
  by_cases h : j < L.length
  · rw [List.getD_eq_getElem (l := L) (d := d) h]
    exact hL _ (List.getElem_mem _)
  · rw [List.getD_eq_default (l := L) (d := d) (by omega)]
    exact hd

theorem len_sum {α : Type} (L : List α) : (L.map (fun _ => 1)).sum = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons]
    omega

theorem const_sum (m a : ℕ) : ∑ _v ∈ range m, a = a * m := by
  rw [sum_const, card_range, smul_eq_mul, Nat.mul_comm]

theorem mult_sum (c x : ℕ) (hx : x ≤ c) :
    ∀ m, 0 < m → ∑ v ∈ range m, (if v = 0 then c - x else c) + x = c * m := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro _
    rw [Finset.sum_range_succ]
    by_cases hm : m = 0
    · subst hm
      simp
      omega
    · have := ih (Nat.pos_of_ne_zero hm)
      rw [if_neg hm]
      have e : c * (m + 1) = c * m + c := by ring
      omega

theorem closed_all (m : ℕ) (p : ℕ → Prop) (hcl : ∀ u, u < m → p u → p (pv m u))
    (i : ℕ) (him : i < m) (hi : p i) : ∀ j, j < m → p j := by
  have down : ∀ t top, top < m → p top → ∀ j, j + t = top → p j := by
    intro t
    induction t with
    | zero =>
      intro top _ hp j hj
      have : j = top := by omega
      rw [this]; exact hp
    | succ t ih =>
      intro top htop hp j hj
      have h1 := hcl top htop hp
      have e : pv m top = top - 1 := by
        unfold pv
        rw [if_neg (by omega)]
      rw [e] at h1
      exact ih (top - 1) (by omega) h1 j (by omega)
  have p0 : p 0 := down i i him hi 0 (by omega)
  have pm : p (m - 1) := by
    have h1 := hcl 0 (by omega) p0
    have e : pv m 0 = m - 1 := by
      unfold pv
      rw [if_pos rfl]
    rw [e] at h1
    exact h1
  intro j hj
  exact down (m - 1 - j) (m - 1) (by omega) pm j (by omega)

theorem construct (m r c x h : ℕ) (hm : 0 < m) (hx : x ≤ c) (h2c : 2 * c ≤ r)
    (hall : r ≤ (r - 2 * c) * m + 2 * x) (hlen : c * m + (r - 2 * c) * m + x ≤ h) :
    ∃ P : Fin h → Finset (Fin (2 * m)), (∀ j, Adj (P j)) ∧ Clean m r h P ∧
      (∑ j, (P j).card) = r * m := by
  have hW := mult_sum c x hx m hm
  have hlenL : (Lst m r c x).length ≤ h := by
    rw [← len_sum, Lst_sum]
    simp only [Nat.mul_one]
    rw [const_sum]
    omega
  refine ⟨fun j => (Lst m r c x).getD j.val ∅,
    fun j => getD_all ∅ Adj adj_empty _ (Lst_adj m r c x hm) j.val, ?_, ?_⟩
  · intro S hS
    obtain ⟨i, hiS, him⟩ := hS
    rw [card_filter]
    have key := getD_sum (∅ : Finset (Fin (2 * m))) (Fodd S) (by simp [Fodd]) (Lst m r c x) h hlenL
    refine le_of_le_of_eq ?_ key.symm
    rw [Lst_sum]
    have hS0 : ∀ v, v < m → Fodd S (spoke m v) = if v ∈ S then 1 else 0 :=
      fun v hv => Fodd_spoke S v hv
    have hG : ∀ v, v < m → Fodd S (gapset m v) =
        if (v ∈ S ∧ pv m v ∉ S) ∨ (v ∉ S ∧ pv m v ∈ S) then 1 else 0 :=
      fun v hv => Fodd_gap S v hv
    by_cases hall' : ∀ v, v < m → v ∈ S
    · have e1 : ∑ v ∈ range m, (r - 2 * c) * Fodd S (spoke m v) = (r - 2 * c) * m := by
        rw [← const_sum m (r - 2 * c)]
        apply sum_congr rfl
        intro v hv
        rw [hS0 v (mem_range.1 hv), if_pos (hall' v (mem_range.1 hv)), Nat.mul_one]
      have e2 : Fodd S (spoke m 0) = 1 := by rw [hS0 0 hm, if_pos (hall' 0 hm)]
      have e3 : Fodd S (spoke m (m - 1)) = 1 := by
        rw [hS0 _ (by omega), if_pos (hall' _ (by omega))]
      rw [e1, e2, e3]
      omega
    · push Not at hall'
      obtain ⟨i', hi'm, hi'S⟩ := hall'
      obtain ⟨u, hum, huS, hpu⟩ : ∃ u, u < m ∧ u ∈ S ∧ pv m u ∉ S := by
        by_contra hcon
        push Not at hcon
        exact hi'S (closed_all m (fun v => v ∈ S) hcon i him hiS i' hi'm)
      obtain ⟨d, hdm, hdS, hpd⟩ : ∃ d, d < m ∧ d ∉ S ∧ pv m d ∈ S := by
        by_contra hcon
        push Not at hcon
        exact (closed_all m (fun v => v ∉ S) hcon i' hi'm hi'S i him) hiS
      have hud : u ≠ d := fun e => hdS (e ▸ huS)
      have e1 : (if u = 0 then c - x else c) + (if d = 0 then c - x else c) ≤
          ∑ v ∈ range m, (if v = 0 then c - x else c) * Fodd S (gapset m v) := by
        have hsub : ({u, d} : Finset ℕ) ⊆ range m := by
          intro v hv
          simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact mem_range.2 hum
          · exact mem_range.2 hdm
        have h1 := Finset.sum_le_sum_of_subset
          (f := fun v => (if v = 0 then c - x else c) * Fodd S (gapset m v)) hsub
        rw [sum_pair hud] at h1
        beta_reduce at h1
        rw [hG u hum, hG d hdm, if_pos (Or.inl ⟨huS, hpu⟩), if_pos (Or.inr ⟨hdS, hpd⟩),
          Nat.mul_one, Nat.mul_one] at h1
        exact h1
      have e2 : r - 2 * c ≤ ∑ v ∈ range m, (r - 2 * c) * Fodd S (spoke m v) := by
        have h1 := Finset.single_le_sum
          (f := fun v => (r - 2 * c) * Fodd S (spoke m v)) (fun _ _ => Nat.zero_le _)
          (mem_range.2 hum)
        beta_reduce at h1
        rw [hS0 u hum, if_pos huS, Nat.mul_one] at h1
        exact h1
      rw [hS0 0 hm, hS0 (m - 1) (by omega)]
      by_cases hu0 : u = 0
      · subst hu0
        rw [if_pos huS]
        rw [if_pos rfl, if_neg (Ne.symm hud)] at e1
        omega
      · by_cases hd0 : d = 0
        · subst hd0
          have e : pv m 0 = m - 1 := by
            unfold pv
            rw [if_pos rfl]
          rw [e] at hpd
          rw [if_pos hpd]
          rw [if_neg hu0, if_pos rfl] at e1
          omega
        · rw [if_neg hu0, if_neg hd0] at e1
          omega
  · have key := getD_sum (∅ : Finset (Fin (2 * m))) Finset.card card_empty (Lst m r c x) h hlenL
    refine key.trans ?_
    rw [Lst_sum]
    have e1 : ∑ v ∈ range m, (if v = 0 then c - x else c) * (gapset m v).card =
        ∑ v ∈ range m, (if v = 0 then c - x else c) * 2 := by
      apply sum_congr rfl
      intro v hv
      rw [gapset_eq m v (mem_range.1 hv), card_pair (gap_ne m v (mem_range.1 hv))]
    have e2 : ∑ v ∈ range m, (r - 2 * c) * (spoke m v).card = (r - 2 * c) * m := by
      rw [← const_sum m (r - 2 * c)]
      apply sum_congr rfl
      intro v hv
      rw [spoke_eq m v (mem_range.1 hv), card_singleton, Nat.mul_one]
    have e3 : (spoke m 0).card = 1 := by rw [spoke_eq m 0 hm, card_singleton]
    have e4 : (spoke m (m - 1)).card = 1 := by
      rw [spoke_eq m (m - 1) (by omega), card_singleton]
    rw [e1, e2, e3, e4, ← Finset.sum_mul]
    have e5 : 2 * (c * m) + (r - 2 * c) * m = r * m := by
      obtain ⟨e, rfl⟩ : ∃ e, r = 2 * c + e := ⟨r - 2 * c, by omega⟩
      simp only [Nat.add_sub_cancel_left]
      ring
    omega

theorem main_upper (m r h : ℕ) (hr : 0 < r) (hle : needFn m r ≤ h) :
    ∃ P : Fin h → Finset (Fin (2 * m)), (∀ j, Adj (P j)) ∧ Clean m r h P ∧
      (∑ j, (P j).card) = r * m := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨fun _ => ∅, fun j => adj_empty, ?_, by simp⟩
    intro S hS
    obtain ⟨i, _, hi⟩ := hS
    omega
  · have hm' := Nat.pos_of_ne_zero hm
    unfold needFn at hle
    rw [if_neg hm] at hle
    rcases Nat.mod_two_eq_zero_or_one r with he | ho
    · obtain ⟨c, rfl⟩ : ∃ c, r = 2 * c := ⟨r / 2, by omega⟩
      have hA := le_trans (le_max_left _ _) hle
      have e : 2 * c * (m + 1) = 2 * (c * m) + 2 * c := by ring
      rw [e] at hA
      apply construct m (2 * c) c c h hm' le_rfl le_rfl
      · rw [Nat.sub_self, Nat.zero_mul]; omega
      · rw [Nat.sub_self, Nat.zero_mul]; omega
    · obtain ⟨c, rfl⟩ : ∃ c, r = 2 * c + 1 := ⟨r / 2, by omega⟩
      rw [if_pos ho] at hle
      have hA := le_trans (le_max_left _ _) hle
      have hB := le_trans (le_max_right _ _) hle
      have e : (2 * c + 1) * (m + 1) = 2 * (c * m) + m + 2 * c + 1 := by ring
      rw [e] at hA
      have e2 : (2 * c + 1 + 1) / 2 = c + 1 := by omega
      have e3 : (c + 1) * m = c * m + m := by ring
      rw [e2, e3] at hB
      have e4 : 2 * c + 1 - 2 * c = 1 := by omega
      obtain ⟨x, hxdef⟩ : ∃ x, x = (2 * c + 1 + 1 - m) / 2 := ⟨_, rfl⟩
      apply construct m (2 * c + 1) c x h hm' (by omega) (by omega)
      · rw [e4, Nat.one_mul]; omega
      · rw [e4, Nat.one_mul]; omega

end PEqualNP.Outside.L_lib_1907

theorem PEqualNP.Outside.L_lib_1907 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (m r h : Nat), 0 < r →
  let n := 2*m
  let Col := Finset (Fin n)
  let good := fun π : Equiv.Perm (Fin n) => ∀ i, (π i).val / 2 = i.val / 2
  let shift := fun U : Col => Finset.univ.filter (fun x : Fin n =>
    ∃ y ∈ U, x.val = (y.val+1) % n)
  let works := fun P : Fin h → Col =>
    (∀ j, (P j).card ≤ 2 ∧ ((P j) \ shift (P j)).card ≤ 1) ∧
    ∀ (U : Col) (π ρ : Equiv.Perm (Fin n)), good π → good ρ →
      let A := U.image (fun i => π i)
      let B := U.image (fun i => ρ i)
      A ≠ B → r ≤ (Finset.univ.filter (fun j =>
        (A ∩ P j).card % 2 ≠ (B ∩ P j).card % 2)).card
  let need := if m = 0 then 0 else
    max ((r*(m+1)+1)/2) (if r % 2 = 1 then ((r+1)/2)*m else 0)
  (∀ P, works P → need ≤ h ∧ r*m ≤ ∑ j, (P j).card) ∧
  (need ≤ h ↔ ∃ P, works P ∧ (∑ j, (P j).card) = r*m)) := by
  intro m r h hr n Col good shift works need
  have hneed : need = PEqualNP.Outside.L_lib_1907.needFn m r :=
    PEqualNP.Outside.L_lib_1907.need_eq m r (d1 := Classical.propDecidable _)
      (d2 := Classical.propDecidable _)
  have low : ∀ P, works P → need ≤ h ∧ r*m ≤ ∑ j, (P j).card := by
    intro P hP
    rw [hneed]
    exact PEqualNP.Outside.L_lib_1907.main_lower m r h hr P
      (fun j => PEqualNP.Outside.L_lib_1907.adj_of
        (dE := fun a b => Classical.propDecidable (a = b))
        (dS := fun _ => Classical.propDecidable _) (P j) (hP.1 j).1 (hP.1 j).2)
      (PEqualNP.Outside.L_lib_1907.bridge_lower
        (dE := fun a b => Classical.propDecidable (a = b))
        (dN := fun _ _ _ => Classical.propDecidable _) P
        (fun U π ρ hπ hρ hne => hP.2 U π ρ hπ hρ hne))
  refine ⟨low, fun hle => ?_, fun hex => ?_⟩
  · rw [hneed] at hle
    obtain ⟨P, hA, hC, hsum⟩ := PEqualNP.Outside.L_lib_1907.main_upper m r h hr hle
    refine ⟨P, ⟨fun j => PEqualNP.Outside.L_lib_1907.adj_to
        (dE := fun a b => Classical.propDecidable (a = b))
        (dS := fun _ => Classical.propDecidable _) (P j) (hA j), ?_⟩, hsum⟩
    intro U π ρ hπ hρ A B hne
    exact PEqualNP.Outside.L_lib_1907.bridge_upper
        (dE := fun a b => Classical.propDecidable (a = b))
        (dN := fun _ _ _ => Classical.propDecidable _) P hC U π ρ hπ hρ hne
  · obtain ⟨P, hP, -⟩ := hex
    exact (low P hP).1
