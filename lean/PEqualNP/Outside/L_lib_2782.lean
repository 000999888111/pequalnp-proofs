import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_2782_aux

open Finset

def mk {n : ℕ} (a b : Fin n) : Fin n × Fin n := if a < b then (a, b) else (b, a)

theorem mk_ne {n : ℕ} (c : Fin n → Fin 3) (a b : Fin n) :
    c (mk a b).1 ≠ c (mk a b).2 ↔ c a ≠ c b := by
  unfold mk
  split_ifs
  · exact Iff.rfl
  · exact ⟨Ne.symm, Ne.symm⟩

theorem mk_lt {n : ℕ} {a b : Fin n} (h : a ≠ b) : (mk a b).1 < (mk a b).2 := by
  unfold mk
  split_ifs with h1
  · exact h1
  · exact lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h)

theorem mk_eq {n : ℕ} {a b c d : Fin n} (h : mk a b = mk c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold mk at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨h1, h2⟩ := h
  all_goals first
    | exact Or.inl ⟨h1, h2⟩
    | exact Or.inr ⟨h1, h2⟩
    | exact Or.inr ⟨h2, h1⟩
    | exact Or.inl ⟨h2, h1⟩

theorem mk_comm {n : ℕ} (a b : Fin n) : mk a b = mk b a := by
  unfold mk
  rcases lt_trichotomy a b with h | h | h
  · simp [h, not_lt.mpr h.le]
  · subst h; simp
  · simp [h, not_lt.mpr h.le]

abbrev Role (s : ℕ) := (Bool × Fin s) ⊕ ((Bool × Fin s) × Bool) ⊕ (Fin 3 ⊕ (Bool × Fin s × Fin 2))

abbrev FE (s : ℕ) := Fin 3 ⊕ (Bool × Fin s × Fin 8)

def rP {s : ℕ} (k : Fin 3) : Role s := Sum.inr (Sum.inr (Sum.inl k))
def rD {s : ℕ} (t : Bool) (i : Fin s) : Role s := Sum.inl (t, i)
def rX {s : ℕ} (t : Bool) (i : Fin s) : Role s := Sum.inr (Sum.inl ((t, i), false))
def rY {s : ℕ} (t : Bool) (i : Fin s) : Role s := Sum.inr (Sum.inl ((t, i), true))
def rW {s : ℕ} (t : Bool) (i : Fin s) (w : Fin 2) : Role s := Sum.inr (Sum.inr (Sum.inr (t, i, w)))

def qq (t : Bool) : Fin 3 := if t then 0 else 1

def e1 {s : ℕ} : FE s → Role s
  | Sum.inl k => ![rP 0, rP 0, rP 1] k
  | Sum.inr (t, i, k) => ![rD t i, rY t i, rY t i, rW t i 0, rW t i 0, rW t i 1, rW t i 0, rW t i 1] k

def e2 {s : ℕ} : FE s → Role s
  | Sum.inl k => ![rP 1, rP 2, rP 2] k
  | Sum.inr (t, i, k) => ![rP (qq t), rP (qq t), rP 2, rW t i 1, rD t i, rD t i, rX t i, rX t i] k

def cD {s : ℕ} (i0 j0 : Fin s) (t : Bool) (i : Fin s) : Fin 3 :=
  if i = (if t then j0 else i0) then 2 else (if t then 1 else 0)

def col {s : ℕ} (i0 j0 : Fin s) : Role s → Fin 3
  | Sum.inl (t, i) => cD i0 j0 t i
  | Sum.inr (Sum.inl ((t, i), b)) => if b then (if t then 1 else 0) else cD i0 j0 t i
  | Sum.inr (Sum.inr (Sum.inl k)) => k
  | Sum.inr (Sum.inr (Sum.inr (t, i, w))) => cD i0 j0 t i + (if w = 0 then 1 else 2)

theorem cD_ne (i0 j0 : Fin s) (i : Fin s) : cD i0 j0 false i ≠ 1 ∧ cD i0 j0 true i ≠ 0 := by
  unfold cD
  constructor <;> simp only [Bool.false_eq_true, if_false, if_true] <;> split_ifs <;> decide

theorem col_fixed {s : ℕ} (i0 j0 : Fin s) (f : FE s) : col i0 j0 (e1 f) ≠ col i0 j0 (e2 f) := by
  have h1 : ∀ x : Fin 3, x + 1 ≠ x := by decide
  have h2 : ∀ x : Fin 3, x + 2 ≠ x := by decide
  have h3 : ∀ x : Fin 3, x + 1 ≠ x + 2 := by decide
  rcases f with k | ⟨t, i, k⟩
  · fin_cases k <;> simp [e1, e2, col, rP]
  · have hc := cD_ne i0 j0 i
    fin_cases k <;> cases t <;> simp [e1, e2, col, rP, rD, rX, rY, rW, qq, h1, h2, h3, hc]

theorem L1 (a b d y : Fin 3) : a ≠ b → a ≠ d → b ≠ d → y ≠ b → y ≠ d → y = a := by
  intro h1 h2 h3 h4 h5
  simp only [ne_eq, Fin.ext_iff] at *
  omega

theorem L2 (w1 w2 x z : Fin 3) : w1 ≠ w2 → w1 ≠ z → w2 ≠ z → w1 ≠ x → w2 ≠ x → x = z := by
  intro h1 h2 h3 h4 h5
  simp only [ne_eq, Fin.ext_iff] at *
  omega

theorem core (n s : ℕ) (pairs red : Finset (Fin n × Fin n))
    (hp : ∀ e, e ∈ pairs ↔ e.1 < e.2)
    (φ : Role s → Fin n) (hφ : Function.Injective φ)
    (hb : ∀ t i, mk (φ (rX t i)) (φ (rY t i)) ∉ red)
    (hc : s ^ 2 ≤ 16 * ((univ : Finset (Fin s × Fin s)).filter
        (fun ij => mk (φ (rD false ij.1)) (φ (rD true ij.2)) ∈ red)).card) :
    ∃ (data fixed : Finset (Fin n × Fin n)) (select : (Fin n × Fin n) → Finset (Fin n × Fin n)),
      data ⊆ red ∧ s ^ 2 ≤ 16 * data.card ∧
      fixed ⊆ pairs ∧ Disjoint fixed data ∧
      (∀ e ∈ data, select e ⊆ pairs \ red ∧ (select e).card = 2 ∧ Disjoint (select e) fixed) ∧
      ∀ X ⊆ data, ∀ e ∈ data,
        (∃ c : Fin n → Fin 3, ∀ p ∈ fixed ∪ X ∪ select e, c p.1 ≠ c p.2) ↔ e ∉ X := by
  let dset := (univ : Finset (Fin s × Fin s)).filter
    (fun ij => mk (φ (rD false ij.1)) (φ (rD true ij.2)) ∈ red)
  let em : Fin s × Fin s → Fin n × Fin n := fun ij => mk (φ (rD false ij.1)) (φ (rD true ij.2))
  let sel : Fin s × Fin s → Finset (Fin n × Fin n) := fun ij =>
    {mk (φ (rX false ij.1)) (φ (rY false ij.1)), mk (φ (rX true ij.2)) (φ (rY true ij.2))}
  let fixed : Finset (Fin n × Fin n) :=
    (univ : Finset (FE s)).image (fun f => mk (φ (e1 f)) (φ (e2 f)))
  let select : Fin n × Fin n → Finset (Fin n × Fin n) := fun e =>
    if h : ∃ ij : Fin s × Fin s, e = em ij then sel (Classical.choose h) else ∅
  have em_inj : Function.Injective em := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    rcases mk_eq h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' := hφ h1
      have h2' := hφ h2
      simp only [rD, Sum.inl.injEq, Prod.mk.injEq, true_and] at h1' h2'
      rw [h1', h2']
    · have h1' := hφ h1
      simp [rD] at h1'
  have hsel : ∀ ij, select (em ij) = sel ij := by
    intro ij
    have hex : ∃ ij' : Fin s × Fin s, em ij = em ij' := ⟨ij, rfl⟩
    show (if h : ∃ ij' : Fin s × Fin s, em ij = em ij' then sel (Classical.choose h) else ∅) = sel ij
    rw [dif_pos hex, ← em_inj (Classical.choose_spec hex)]
  have hfix : ∀ f, mk (φ (e1 f)) (φ (e2 f)) ∈ fixed := fun f => mem_image_of_mem _ (mem_univ f)
  refine ⟨dset.image em, fixed, select, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp'
    obtain ⟨ij, hij, rfl⟩ := mem_image.mp hp'
    exact (mem_filter.mp hij).2
  · rw [card_image_of_injective _ em_inj]
    exact hc
  · intro p hp'
    obtain ⟨f, -, rfl⟩ := mem_image.mp hp'
    rw [hp]
    apply mk_lt
    intro h
    have h' := hφ h
    revert h'
    rcases f with k | ⟨t, i, k⟩ <;> fin_cases k <;> simp [e1, e2, rP, rD, rX, rY, rW]
  · rw [disjoint_left]
    intro p hp1 hp2
    obtain ⟨f, -, rfl⟩ := mem_image.mp hp1
    obtain ⟨⟨i, j⟩, -, hij⟩ := mem_image.mp hp2
    rcases mk_eq hij with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> have h1' := hφ h1 <;> have h2' := hφ h2 <;>
      revert h1' h2' <;>
      rcases f with k | ⟨t, i, k⟩ <;> fin_cases k <;> simp [e1, e2, rP, rD, rX, rY, rW]
  · intro e he
    obtain ⟨⟨i0, j0⟩, -, rfl⟩ := mem_image.mp he
    rw [hsel]
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      simp only [sel, mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl
      · rw [mem_sdiff, hp]
        refine ⟨mk_lt ?_, hb _ _⟩
        intro h
        have := hφ h
        simp [rX, rY] at this
      · rw [mem_sdiff, hp]
        refine ⟨mk_lt ?_, hb _ _⟩
        intro h
        have := hφ h
        simp [rX, rY] at this
    · apply card_pair
      intro h
      rcases mk_eq h with ⟨h1, -⟩ | ⟨h1, -⟩ <;> have := hφ h1 <;> simp [rX, rY] at this
    · rw [disjoint_left]
      intro q hq hq2
      obtain ⟨f, -, hf⟩ := mem_image.mp hq2
      simp only [sel, mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl <;> rcases mk_eq hf with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        have h1' := hφ h1 <;> have h2' := hφ h2 <;> revert h1' h2' <;>
        rcases f with k | ⟨t, i, k⟩ <;> fin_cases k <;> simp [e1, e2, rP, rD, rX, rY, rW]
  · intro Xs hX e he
    obtain ⟨⟨i0, j0⟩, -, rfl⟩ := mem_image.mp he
    rw [hsel]
    constructor
    · rintro ⟨c, hcol⟩ heX
      have hf : ∀ f, c (φ (e1 f)) ≠ c (φ (e2 f)) := fun f =>
        (mk_ne c _ _).mp (hcol _ (mem_union_left _ (mem_union_left _ (hfix f))))
      have hx : c (φ (rD false i0)) ≠ c (φ (rD true j0)) :=
        (mk_ne c _ _).mp (hcol _ (mem_union_left _ (mem_union_right _ heX)))
      have hsu : c (φ (rX false i0)) ≠ c (φ (rY false i0)) :=
        (mk_ne c _ _).mp (hcol _ (mem_union_right _ (by simp [sel])))
      have hsv : c (φ (rX true j0)) ≠ c (φ (rY true j0)) :=
        (mk_ne c _ _).mp (hcol _ (mem_union_right _ (by simp [sel])))
      have p01 := hf (Sum.inl 0)
      have p02 := hf (Sum.inl 1)
      have p12 := hf (Sum.inl 2)
      have u0 := hf (Sum.inr (false, i0, 0))
      have u1 := hf (Sum.inr (false, i0, 1))
      have u2 := hf (Sum.inr (false, i0, 2))
      have u3 := hf (Sum.inr (false, i0, 3))
      have u4 := hf (Sum.inr (false, i0, 4))
      have u5 := hf (Sum.inr (false, i0, 5))
      have u6 := hf (Sum.inr (false, i0, 6))
      have u7 := hf (Sum.inr (false, i0, 7))
      have v0 := hf (Sum.inr (true, j0, 0))
      have v1 := hf (Sum.inr (true, j0, 1))
      have v2 := hf (Sum.inr (true, j0, 2))
      have v3 := hf (Sum.inr (true, j0, 3))
      have v4 := hf (Sum.inr (true, j0, 4))
      have v5 := hf (Sum.inr (true, j0, 5))
      have v6 := hf (Sum.inr (true, j0, 6))
      have v7 := hf (Sum.inr (true, j0, 7))
      simp only [e1, e2, qq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Bool.false_eq_true, if_false, if_true] at p01 p02 p12 u0 u1 u2 u3 u4 u5 u6 u7 v0 v1 v2 v3 v4 v5 v6 v7
      have yu := L1 _ _ _ _ p01 p02 p12 u1 u2
      have xu := L2 _ _ _ _ u3 u4 u5 u6 u7
      have yv := L1 _ _ _ _ (Ne.symm p01) p12 p02 v1 v2
      have xv := L2 _ _ _ _ v3 v4 v5 v6 v7
      rw [yu, xu] at hsu
      rw [yv, xv] at hsv
      have du := L1 _ _ _ _ (Ne.symm p02) (Ne.symm p12) p01 hsu u0
      have dv := L1 _ _ _ _ (Ne.symm p12) (Ne.symm p02) (Ne.symm p01) hsv v0
      exact hx (du.trans dv.symm)
    · intro heX
      refine ⟨Function.extend φ (col i0 j0) (fun _ => 0), ?_⟩
      have hc' : ∀ r, Function.extend φ (col i0 j0) (fun _ => 0) (φ r) = col i0 j0 r :=
        fun r => hφ.extend_apply _ _ r
      intro p hp0
      rcases mem_union.mp hp0 with hp1 | hp'
      · rcases mem_union.mp hp1 with hpF | hpX
        · obtain ⟨f, -, rfl⟩ := mem_image.mp hpF
          rw [mk_ne, hc', hc']
          exact col_fixed i0 j0 f
        · obtain ⟨⟨a, b⟩, -, hab⟩ := mem_image.mp (hX hpX)
          subst hab
          rw [mk_ne, hc', hc']
          simp only [col, rD, cD, Bool.false_eq_true, if_false, if_true]
          by_cases ha : a = i0
          · by_cases hb' : b = j0
            · subst ha; subst hb'; exact absurd hpX heX
            · simp [ha, hb']
          · by_cases hb' : b = j0 <;> simp [ha, hb']
      · simp only [sel, mem_insert, mem_singleton] at hp'
        rcases hp' with rfl | rfl <;> rw [mk_ne, hc', hc'] <;> simp [col, rX, rY, cD]

theorem top {α : Type} [DecidableEq α] (f : α → ℕ) : ∀ (m : ℕ) (S : Finset α) (s : ℕ),
    S.card = s + m → ∃ T ⊆ S, T.card = s ∧ s * ∑ x ∈ S, f x ≤ S.card * ∑ x ∈ T, f x := by
  intro m
  induction m with
  | zero =>
    intro S s h
    exact ⟨S, Subset.rfl, by omega, by rw [h, Nat.add_zero]⟩
  | succ m ih =>
    intro S s h
    have hne : S.Nonempty := by
      rw [← card_pos]; omega
    obtain ⟨a, ha, hmin⟩ := S.exists_min_image f hne
    obtain ⟨T, hT, hTc, hsum⟩ := ih (S.erase a) s (by rw [card_erase_of_mem ha]; omega)
    refine ⟨T, hT.trans (erase_subset a S), hTc, ?_⟩
    have h1 : T.card • f a ≤ ∑ x ∈ T, f x :=
      card_nsmul_le_sum T f (f a) (fun x hx => hmin x (erase_subset a S (hT hx)))
    rw [hTc, smul_eq_mul] at h1
    have h2 := sum_erase_add S f ha
    have h3 := card_erase_of_mem ha
    have h4 : (S.erase a).card + 1 = S.card := by rw [h3]; omega
    rw [← h2, ← h4]
    nlinarith

theorem two {n : ℕ} (S : Finset (Fin n × Fin n)) (hS : ∀ p ∈ S, p.1 < p.2) :
    ((univ : Finset (Fin n × Fin n)).filter (fun p => mk p.1 p.2 ∈ S)).card = 2 * S.card := by
  have h : (univ : Finset (Fin n × Fin n)).filter (fun p => mk p.1 p.2 ∈ S) =
      S ∪ S.image Prod.swap := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_image, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · intro h
      unfold mk at h
      split_ifs at h with hab
      · exact Or.inl h
      · exact Or.inr ⟨b, a, h, rfl, rfl⟩
    · rintro (h | ⟨x, y, h, h1, h2⟩)
      · have := hS _ h
        unfold mk
        rw [if_pos this]
        exact h
      · subst h1; subst h2
        have := hS _ h
        rw [mk_comm]
        unfold mk
        rw [if_pos this]
        exact h
  rw [h, card_union_of_disjoint, card_image_of_injective _ Prod.swap_injective, two_mul]
  rw [disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  obtain ⟨⟨x, y⟩, h3, h4⟩ := mem_image.mp h2
  simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h4
  obtain ⟨rfl, rfl⟩ := h4
  have e1 := hS _ h1
  have e2 := hS _ h3
  exact (lt_asymm e1 e2).elim

theorem pairs_two {n : ℕ} (pairs : Finset (Fin n × Fin n)) (hp : ∀ e, e ∈ pairs ↔ e.1 < e.2) :
    n * n - n = 2 * pairs.card := by
  rw [← two pairs (fun e he => (hp e).mp he)]
  have : (univ : Finset (Fin n × Fin n)).filter (fun p => mk p.1 p.2 ∈ pairs) =
      (univ : Finset (Fin n)).offDiag := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_univ, true_and, mem_offDiag, hp]
    constructor
    · intro h h'
      subst h'
      unfold mk at h
      simp at h
    · intro h
      exact mk_lt h
  rw [this, offDiag_card, card_univ, Fintype.card_fin]

theorem avoid {n : ℕ} (B : Finset (Fin n × Fin n)) (T : Finset (Fin n))
    (h : 6 * T.card * n < 3 * ((univ : Finset (Fin n × Fin n)).filter
      (fun p => mk p.1 p.2 ∈ B)).card) :
    ∃ a b, mk a b ∈ B ∧ a ∉ T ∧ b ∉ T := by
  by_contra hne
  push_neg at hne
  have hsub : (univ : Finset (Fin n × Fin n)).filter (fun p => mk p.1 p.2 ∈ B) ⊆
      T ×ˢ univ ∪ univ ×ˢ T := by
    intro p hp
    rw [mem_filter] at hp
    rw [mem_union, mem_product, mem_product]
    by_cases h1 : p.1 ∈ T
    · exact Or.inl ⟨h1, mem_univ _⟩
    · exact Or.inr ⟨mem_univ _, hne p.1 p.2 hp.2 h1⟩
  have h1 := card_le_card hsub
  have h2 := card_union_le (T ×ˢ (univ : Finset (Fin n))) (univ ×ˢ T)
  rw [card_product, card_product, card_univ, Fintype.card_fin] at h2
  nlinarith

theorem matching {n : ℕ} (B : Finset (Fin n × Fin n)) (T0 : Finset (Fin n)) (k : ℕ)
    (H : ∀ T : Finset (Fin n), T.card < T0.card + 2 * k → ∃ a b, mk a b ∈ B ∧ a ∉ T ∧ b ∉ T) :
    ∀ m ≤ k, ∃ M : Finset (Fin n × Fin n), M.card = m ∧ (∀ p ∈ M, mk p.1 p.2 ∈ B) ∧
      (∀ p ∈ M, p.1 ∉ T0 ∧ p.2 ∉ T0) ∧
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨∅, rfl, by simp, by simp, by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨M, hMc, hMB, hMT, hMd⟩ := ih (by omega)
    let T := T0 ∪ M.image Prod.fst ∪ M.image Prod.snd
    have hT : T.card < T0.card + 2 * k := by
      have a1 := card_union_le (T0 ∪ M.image Prod.fst) (M.image Prod.snd)
      have a2 := card_union_le T0 (M.image Prod.fst)
      have a3 : (M.image Prod.fst).card ≤ m := hMc ▸ card_image_le
      have a4 : (M.image Prod.snd).card ≤ m := hMc ▸ card_image_le
      show (T0 ∪ M.image Prod.fst ∪ M.image Prod.snd).card < _
      omega
    obtain ⟨a, b, hab, ha, hb⟩ := H T hT
    have ha1 : a ∉ T0 := fun h => ha (by simp [T, h])
    have hb1 : b ∉ T0 := fun h => hb (by simp [T, h])
    have ha2 : ∀ q ∈ M, a ≠ q.1 ∧ a ≠ q.2 := fun q hq => ⟨fun h => ha (by
      simp only [T, mem_union, mem_image]; exact Or.inl (Or.inr ⟨q, hq, h.symm⟩)), fun h => ha (by
      simp only [T, mem_union, mem_image]; exact Or.inr ⟨q, hq, h.symm⟩)⟩
    have hb2 : ∀ q ∈ M, b ≠ q.1 ∧ b ≠ q.2 := fun q hq => ⟨fun h => hb (by
      simp only [T, mem_union, mem_image]; exact Or.inl (Or.inr ⟨q, hq, h.symm⟩)), fun h => hb (by
      simp only [T, mem_union, mem_image]; exact Or.inr ⟨q, hq, h.symm⟩)⟩
    have hnot : (a, b) ∉ M := fun h => (ha2 _ h).1 rfl
    refine ⟨insert (a, b) M, by rw [card_insert_of_notMem hnot, hMc], ?_, ?_, ?_⟩
    · intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · exact hab
      · exact hMB p hp
    · intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · exact ⟨ha1, hb1⟩
      · exact hMT p hp
    · intro p hp q hq hpq
      rcases mem_insert.mp hp with rfl | hp <;> rcases mem_insert.mp hq with rfl | hq
      · exact absurd rfl hpq
      · exact ⟨(ha2 q hq).1, (ha2 q hq).2, (hb2 q hq).1, (hb2 q hq).2⟩
      · exact ⟨Ne.symm (ha2 p hp).1, Ne.symm (hb2 p hp).1, Ne.symm (ha2 p hp).2,
          Ne.symm (hb2 p hp).2⟩
      · exact hMd p hp q hq hpq

theorem arith (n s R A G K : ℕ) (hn : 256 ≤ n) (hs : 128 * s ≤ n) (hR : n * n - n ≤ 3 * R)
    (h1 : s * R ≤ n * A) (h2 : A ≤ G + s * s) (h3 : s * G ≤ n * K) : s * s ≤ 16 * K := by
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · simp
  by_contra hneg
  push_neg at hneg
  obtain ⟨N2, hN2⟩ : ∃ N2, N2 = n * n - n := ⟨_, rfl⟩
  have hN : N2 + n = n * n := by rw [hN2]; exact Nat.sub_add_cancel (Nat.le_mul_self n)
  rw [← hN2] at hR
  have e1 : 16 * (s * G) < n * (s * s) := by nlinarith
  have e2 : 16 * G < n * s := by
    have : s * (16 * G) < s * (n * s) := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left this
  have e3 : 16 * A < n * s + 16 * (s * s) := by nlinarith
  have e4 : s * N2 ≤ 3 * (n * A) := by nlinarith
  have e5 : 16 * (s * N2) < 3 * n * (n * s + 16 * (s * s)) := by nlinarith
  have e6 : s * (16 * N2) < s * (3 * n * n + 48 * n * s) := by nlinarith
  have e7 : 16 * N2 < 3 * n * n + 48 * n * s := Nat.lt_of_mul_lt_mul_left e6
  have e8 : 128 * (48 * n * s) ≤ 48 * n * n := by nlinarith
  nlinarith

theorem uv {n s : ℕ} (red : Finset (Fin n × Fin n)) (hn : 256 ≤ n) (hs : 128 * s ≤ n)
    (hR : n * n - n ≤ 3 * ((univ : Finset (Fin n × Fin n)).filter
      (fun p => mk p.1 p.2 ∈ red)).card) :
    ∃ U W : Finset (Fin n), U.card = s ∧ W.card = s ∧ Disjoint U W ∧
      s * s ≤ 16 * ((U ×ˢ W).filter (fun p => mk p.1 p.2 ∈ red)).card := by
  let deg : Fin n → ℕ := fun v => ((univ : Finset (Fin n)).filter (fun w => mk v w ∈ red)).card
  have hsum : ∑ v, deg v = ((univ : Finset (Fin n × Fin n)).filter
      (fun p => mk p.1 p.2 ∈ red)).card := by
    rw [card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl (fun v _ => ?_)
    exact card_filter _ _
  obtain ⟨U, -, hU, hUs⟩ := top deg (n - s) univ s (by rw [card_univ, Fintype.card_fin]; omega)
  let g : Fin n → ℕ := fun w => (U.filter (fun u => mk u w ∈ red)).card
  obtain ⟨W, hWsub, hW, hWs⟩ := top g (n - s - s) Uᶜ s
    (by rw [card_compl, Fintype.card_fin, hU]; omega)
  refine ⟨U, W, hU, hW, disjoint_of_subset_right hWsub disjoint_compl_right, ?_⟩
  have hK : ((U ×ˢ W).filter (fun p => mk p.1 p.2 ∈ red)).card = ∑ w ∈ W, g w := by
    rw [card_filter, sum_product_right]
    refine sum_congr rfl (fun w _ => ?_)
    exact (card_filter _ _).symm
  have hA : ∑ u ∈ U, deg u ≤ ∑ w ∈ Uᶜ, g w + s * s := by
    have e1 : ∀ u, deg u ≤ s + ∑ w ∈ Uᶜ, (if mk u w ∈ red then 1 else 0) := by
      intro u
      have : deg u = ∑ w ∈ U, (if mk u w ∈ red then 1 else 0) +
          ∑ w ∈ Uᶜ, (if mk u w ∈ red then 1 else 0) := by
        simp only [deg, card_filter]
        rw [sum_add_sum_compl]
      rw [this]
      have : ∑ w ∈ U, (if mk u w ∈ red then 1 else 0) ≤ s := by
        calc _ ≤ ∑ w ∈ U, 1 := sum_le_sum (fun w _ => by split_ifs <;> omega)
          _ = s := by simp [hU]
      omega
    calc ∑ u ∈ U, deg u ≤ ∑ u ∈ U, (s + ∑ w ∈ Uᶜ, (if mk u w ∈ red then 1 else 0)) :=
          sum_le_sum (fun u _ => e1 u)
      _ = s * s + ∑ w ∈ Uᶜ, g w := by
          rw [sum_add_distrib, sum_const, hU, smul_eq_mul, sum_comm]
          congr 1
          refine sum_congr rfl (fun w _ => ?_)
          exact (card_filter _ _).symm
      _ = _ := by ring
  rw [card_univ, Fintype.card_fin, hsum] at hUs
  rw [card_compl, Fintype.card_fin, hU] at hWs
  rw [hK]
  have hWs' : s * ∑ w ∈ Uᶜ, g w ≤ n * ∑ w ∈ W, g w :=
    hWs.trans (Nat.mul_le_mul_right _ (Nat.sub_le n s))
  exact arith n s _ _ _ _ hn hs hR hUs hA hWs'

theorem fresh {n : ℕ} (used : Finset (Fin n)) (α : Type) [Fintype α]
    (h : Fintype.card α + used.card ≤ n) :
    ∃ g : α → Fin n, Function.Injective g ∧ ∀ x, g x ∉ used := by
  have hc : Fintype.card α ≤ usedᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨F, hF, hFc⟩ := exists_subset_card_eq hc
  refine ⟨fun x => F.orderEmbOfFin hFc (Fintype.equivFin α x), ?_, ?_⟩
  · intro x y hxy
    exact (Fintype.equivFin α).injective ((F.orderEmbOfFin hFc).injective hxy)
  · intro x
    have := hF (F.orderEmbOfFin_mem hFc (Fintype.equivFin α x))
    simpa using this

theorem exists_phi (n s : ℕ) (hn : 256 ≤ n) (hs : 128 * s ≤ n) (red B : Finset (Fin n × Fin n))
    (hBm : ∀ a b, mk a b ∈ B → a ≠ b ∧ mk a b ∉ red)
    (hR : n * n - n ≤ 3 * ((univ : Finset (Fin n × Fin n)).filter
      (fun p => mk p.1 p.2 ∈ red)).card)
    (hB : n * n - n ≤ 3 * ((univ : Finset (Fin n × Fin n)).filter
      (fun p => mk p.1 p.2 ∈ B)).card) :
    ∃ φ : Role s → Fin n, Function.Injective φ ∧ (∀ t i, mk (φ (rX t i)) (φ (rY t i)) ∉ red) ∧
      s ^ 2 ≤ 16 * ((univ : Finset (Fin s × Fin s)).filter
        (fun ij => mk (φ (rD false ij.1)) (φ (rD true ij.2)) ∈ red)).card := by
  obtain ⟨U, W, hU, hW, hUW, hcnt⟩ := uv red hn hs hR
  have hN : n * n - n + n = n * n := Nat.sub_add_cancel (Nat.le_mul_self n)
  have hUWc : (U ∪ W).card ≤ 2 * s := by
    have := card_union_le U W; omega
  obtain ⟨M, hMc, hMB, hMT, hMd⟩ := matching B (U ∪ W) (2 * s) (fun T hT => avoid B T (by
    have hT' : T.card < 6 * s := by omega
    have q1 : 6 * T.card * n < 36 * s * n := by nlinarith
    have q2 : 128 * (36 * s * n) ≤ 36 * n * n := by nlinarith
    nlinarith)) (2 * s) le_rfl
  let u := U.orderEmbOfFin hU
  let w := W.orderEmbOfFin hW
  have hcard : Fintype.card (Bool × Fin s) = M.card := by simp [hMc]
  let E : Bool × Fin s ≃ M := (Fintype.equivFinOfCardEq hcard).trans M.equivFin.symm
  let me : Bool × Fin s → Fin n × Fin n := fun d => (E d).val
  have me_mem : ∀ d, me d ∈ M := fun d => (E d).property
  have me_inj : Function.Injective me := Subtype.val_injective.comp E.injective
  have hused : (U ∪ W ∪ M.image Prod.fst ∪ M.image Prod.snd).card ≤ 6 * s := by
    have a1 := card_union_le (U ∪ W ∪ M.image Prod.fst) (M.image Prod.snd)
    have a2 := card_union_le (U ∪ W) (M.image Prod.fst)
    have a3 : (M.image Prod.fst).card ≤ 2 * s := hMc ▸ card_image_le
    have a4 : (M.image Prod.snd).card ≤ 2 * s := hMc ▸ card_image_le
    omega
  set used := U ∪ W ∪ M.image Prod.fst ∪ M.image Prod.snd with hu
  obtain ⟨g, hg, hgu⟩ := fresh used (Fin 3 ⊕ (Bool × Fin s × Fin 2)) (by simp; omega)
  let fA : Bool × Fin s → Fin n := fun d => if d.1 then w d.2 else u d.2
  let fB : (Bool × Fin s) × Bool → Fin n := fun p => if p.2 then (me p.1).2 else (me p.1).1
  let φ : Role s → Fin n := Sum.elim fA (Sum.elim fB g)
  have huw : ∀ i j, u i ≠ w j := fun i j h =>
    disjoint_left.mp hUW (U.orderEmbOfFin_mem hU i) (h ▸ W.orderEmbOfFin_mem hW j)
  have fA_mem : ∀ d, fA d ∈ U ∪ W := by
    rintro ⟨t, i⟩
    cases t
    · exact mem_union_left _ (U.orderEmbOfFin_mem hU i)
    · exact mem_union_right _ (W.orderEmbOfFin_mem hW i)
  have fB_mem : ∀ p, fB p ∈ M.image Prod.fst ∪ M.image Prod.snd := by
    rintro ⟨d, b⟩
    cases b
    · exact mem_union_left _ (mem_image_of_mem _ (me_mem d))
    · exact mem_union_right _ (mem_image_of_mem _ (me_mem d))
  have fB_out : ∀ p, fB p ∉ U ∪ W := by
    rintro ⟨d, b⟩
    cases b
    · exact (hMT _ (me_mem d)).1
    · exact (hMT _ (me_mem d)).2
  have fA_inj : Function.Injective fA := by
    rintro ⟨t, i⟩ ⟨t', i'⟩ h
    cases t <;> cases t' <;> simp only [fA, Bool.false_eq_true, if_false, if_true] at h
    · rw [u.injective h]
    · exact absurd h (huw _ _)
    · exact absurd h.symm (huw _ _)
    · rw [w.injective h]
  have fB_inj : Function.Injective fB := by
    rintro ⟨d, b⟩ ⟨d', b'⟩ h
    by_cases hd : d = d'
    · subst hd
      have hne := (hBm _ _ (hMB _ (me_mem d))).1
      cases b <;> cases b' <;> simp only [fB, Bool.false_eq_true, if_false, if_true] at h
      · rfl
      · exact absurd h hne
      · exact absurd h.symm hne
      · rfl
    · have hd' := hMd _ (me_mem d) _ (me_mem d') (fun h' => hd (me_inj h'))
      cases b <;> cases b' <;> simp only [fB, Bool.false_eq_true, if_false, if_true] at h
      · exact absurd h hd'.1
      · exact absurd h hd'.2.1
      · exact absurd h hd'.2.2.1
      · exact absurd h hd'.2.2.2
  have fA_used : ∀ d, fA d ∈ used := fun d => mem_union_left _ (mem_union_left _ (fA_mem d))
  have fB_used : ∀ p, fB p ∈ used := by
    intro p
    rcases mem_union.mp (fB_mem p) with h | h
    · exact mem_union_left _ (mem_union_right _ h)
    · exact mem_union_right _ h
  have hφ : Function.Injective φ := by
    rintro (a | b | c) (a' | b' | c') h <;> simp only [φ, Sum.elim_inl, Sum.elim_inr] at h
    · rw [fA_inj h]
    · exact absurd (h ▸ fA_mem a) (fB_out b')
    · exact absurd (h ▸ fA_used a) (hgu c')
    · exact absurd (h.symm ▸ fA_mem a') (fB_out b)
    · rw [fB_inj h]
    · exact absurd (h ▸ fB_used b) (hgu c')
    · exact absurd (h.symm ▸ fA_used a') (hgu c)
    · exact absurd (h.symm ▸ fB_used b') (hgu c)
    · rw [hg h]
  refine ⟨φ, hφ, ?_, ?_⟩
  · intro t i
    have := (hBm _ _ (hMB _ (me_mem (t, i)))).2
    simpa [φ, rX, rY, fB] using this
  · have hc2 : ((univ : Finset (Fin s × Fin s)).filter
        (fun ij => mk (u ij.1) (w ij.2) ∈ red)).card =
        ((U ×ˢ W).filter (fun p => mk p.1 p.2 ∈ red)).card := by
      rw [← card_image_of_injective _ (u.injective.prodMap w.injective)]
      congr 1
      ext ⟨x, y⟩
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_product, Prod.exists,
        Prod.map_apply, Prod.mk.injEq]
      constructor
      · rintro ⟨i, j, h, rfl, rfl⟩
        exact ⟨⟨U.orderEmbOfFin_mem hU i, W.orderEmbOfFin_mem hW j⟩, h⟩
      · rintro ⟨⟨hx, hy⟩, h⟩
        have hx' : x ∈ Set.range u := by rw [range_orderEmbOfFin]; exact hx
        have hy' : y ∈ Set.range w := by rw [range_orderEmbOfFin]; exact hy
        obtain ⟨i, rfl⟩ := hx'
        obtain ⟨j, rfl⟩ := hy'
        exact ⟨i, j, h, rfl, rfl⟩
    have hφD : ∀ ij : Fin s × Fin s, mk (φ (rD false ij.1)) (φ (rD true ij.2)) = mk (u ij.1) (w ij.2) :=
      fun ij => by simp [φ, rD, fA]
    simp only [hφD]
    rw [hc2, sq]
    exact hcnt

theorem sdiff_inst {α : Type} (i1 i2 : DecidableEq α) (s t : Finset α) :
    @SDiff.sdiff _ (@Finset.instSDiff _ i1) s t = @SDiff.sdiff _ (@Finset.instSDiff _ i2) s t := by
  cases Subsingleton.elim i1 i2
  rfl

end PEqualNP.Outside.L_lib_2782_aux

open PEqualNP.Outside.L_lib_2782_aux in
theorem PEqualNP.Outside.L_lib_2782 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n : Nat, 256 ≤ n →
  let V := Fin n
  let pairs := (Finset.univ : Finset (V × V)).filter (fun e => e.1 < e.2)
  let proper := fun E : Finset (V × V) =>
    ∃ c : V → Fin 3, ∀ p ∈ E, c p.1 ≠ c p.2
  ∀ red : Finset (V × V), red ⊆ pairs →
    let blue := pairs \ red
    pairs.card ≤ 3*red.card → pairs.card ≤ 3*blue.card →
    ∃ (data fixed : Finset (V × V)) (select : (V × V) → Finset (V × V)),
      data ⊆ red ∧ (n/128)^2 ≤ 16*data.card ∧
      fixed ⊆ pairs ∧ Disjoint fixed data ∧
      (∀ e ∈ data, select e ⊆ blue ∧ (select e).card = 2 ∧ Disjoint (select e) fixed) ∧
      ∀ X ⊆ data, ∀ e ∈ data, proper (fixed ∪ X ∪ select e) ↔ e ∉ X := by
  intro n hn V pairs proper red hred blue h1 h2
  have hp : ∀ e, e ∈ pairs ↔ e.1 < e.2 := fun e => by simp [pairs]
  have hredp : ∀ p ∈ red, p.1 < p.2 := fun p hp' => (hp p).mp (hred hp')
  have hbe : blue = pairs \ red := sdiff_inst _ _ pairs red
  rw [hbe] at h2
  have hbluep : ∀ p ∈ pairs \ red, p.1 < p.2 := fun p hp' => (hp p).mp (Finset.mem_sdiff.mp hp').1
  have hP := pairs_two pairs hp
  have hR := two red hredp
  have hB := two (pairs \ red) hbluep
  obtain ⟨φ, hφ, hb, hc⟩ := exists_phi n (n / 128) hn (by omega) red (pairs \ red)
    (fun a b h => by
      have h' := Finset.mem_sdiff.mp h
      rw [hp] at h'
      refine ⟨fun hab => ?_, h'.2⟩
      subst hab
      have h3 := h'.1
      unfold mk at h3
      simp at h3)
    (by rw [hR]; omega) (by rw [hB]; omega)
  obtain ⟨data, fixed, select, h⟩ := core n (n / 128) pairs red hp φ hφ hb hc
  exact ⟨data, fixed, select, by convert h⟩