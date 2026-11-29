import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2908_aux

open Finset

def good {n : ℕ} (s t : Fin n) (D : Finset (Fin n × Fin n)) : Prop :=
  ∃ (c p : Fin 3) (l r : Fin n → Fin 3), c ≠ p ∧ l s ≠ p ∧ r t ≠ p ∧
    (∀ i, l i ≠ c ∧ r i ≠ c) ∧ ∀ e ∈ D, l e.1 ≠ r e.2

def thin {n : ℕ} (D : Finset (Fin n × Fin n)) : Prop :=
  (∀ i : Fin n, (D.filter (fun e => e.1 = i)).card ≤ 3 ∧
    (D.filter (fun e => e.2 = i)).card ≤ 3) ∧
  ∃ f : (Fin n ⊕ Fin n) ≃ Fin (2 * n), ∀ e ∈ D,
    Nat.dist (f (Sum.inl e.1)).val (f (Sum.inr e.2)).val ≤ 32

def matching {m : ℕ} (M : Finset (Fin m × Fin m)) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, x.1 = y.1 ∨ x.2 = y.2 → x = y

lemma extendToEquiv {α : Type*} [Fintype α] [DecidableEq α] {a : ℕ}
    (ha : a ≤ Fintype.card α) (p : Fin a ↪ α) :
    ∃ e : Fin (Fintype.card α) ≃ α, ∀ i : Fin a, e ⟨i.val, Nat.lt_of_lt_of_le i.isLt ha⟩ = p i := by
  classical
  let img : Finset α := univ.image p
  have himg : img.card = a := by
    rw [card_image_of_injective _ p.injective, card_univ, Fintype.card_fin]
  let rest : Finset α := univ \ img
  have hrest : rest.card = Fintype.card α - a := by
    rw [show rest = univ \ img from rfl, card_sdiff, inter_univ, card_univ, himg]
  let eqR : Fin (Fintype.card α - a) ≃ ↥rest :=
    (Fin.castOrderIso hrest.symm).toEquiv.trans rest.equivFin.symm
  let g : Fin (Fintype.card α) → α := fun i =>
    if h : i.val < a then p ⟨i.val, h⟩
    else (eqR ⟨i.val - a, by have := i.isLt; omega⟩).val
  have hg_inj : Function.Injective g := by
    intro i j hij
    by_cases hi : i.val < a <;> by_cases hj : j.val < a
    · have hli : g i = p ⟨i.val, hi⟩ := by simp [g, hi]
      have hlj : g j = p ⟨j.val, hj⟩ := by simp [g, hj]
      rw [hli, hlj] at hij
      have := p.injective hij
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · exfalso
      have hli : g i = p ⟨i.val, hi⟩ := by simp [g, hi]
      have hlj : g j = (eqR ⟨j.val - a, by have := j.isLt; omega⟩).val := by simp [g, hj]
      rw [hli, hlj] at hij
      have hmem : p ⟨i.val, hi⟩ ∈ img := mem_image_of_mem _ (mem_univ _)
      have hnot : (eqR ⟨j.val - a, by have := j.isLt; omega⟩).val ∈ rest := (eqR _).property
      rw [← hij] at hnot
      exact (mem_sdiff.mp hnot).2 hmem
    · exfalso
      have hli : g i = (eqR ⟨i.val - a, by have := i.isLt; omega⟩).val := by simp [g, hi]
      have hlj : g j = p ⟨j.val, hj⟩ := by simp [g, hj]
      rw [hli, hlj] at hij
      have hmem : p ⟨j.val, hj⟩ ∈ img := mem_image_of_mem _ (mem_univ _)
      have hnot : (eqR ⟨i.val - a, by have := i.isLt; omega⟩).val ∈ rest := (eqR _).property
      rw [hij] at hnot
      exact (mem_sdiff.mp hnot).2 hmem
    · have hli : g i = (eqR ⟨i.val - a, by have := i.isLt; omega⟩).val := by simp [g, hi]
      have hlj : g j = (eqR ⟨j.val - a, by have := j.isLt; omega⟩).val := by simp [g, hj]
      rw [hli, hlj] at hij
      have hval : eqR ⟨i.val - a, by have := i.isLt; omega⟩ =
          eqR ⟨j.val - a, by have := j.isLt; omega⟩ := Subtype.ext hij
      have hfin := eqR.injective hval
      have hsub : i.val - a = j.val - a := congrArg Fin.val hfin
      exact Fin.ext (by omega)
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by simp⟩
  refine ⟨Equiv.ofBijective g hbij, fun i => ?_⟩
  simp [Equiv.ofBijective_apply, g]

lemma perm_fiber_card {α : Type*} [Fintype α] [DecidableEq α] (x u : α) :
    Fintype.card α * (univ.filter (fun π : Equiv.Perm α => π x = u)).card =
      Fintype.card (Equiv.Perm α) := by
  classical
  have hconst : ∀ v : α,
      (univ.filter (fun π : Equiv.Perm α => π x = u)).card =
      (univ.filter (fun π : Equiv.Perm α => π x = v)).card := by
    intro v
    refine card_bij (fun π _ => Equiv.swap u v * π) ?_ ?_ ?_
    · intro π hπ
      rw [mem_filter] at hπ ⊢
      refine ⟨mem_univ _, ?_⟩
      simp [Equiv.Perm.mul_apply, hπ.2]
    · intro π₁ _ π₂ _ h
      exact mul_left_cancel h
    · intro π hπ
      rw [mem_filter] at hπ
      refine ⟨Equiv.swap u v * π, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · simp [Equiv.Perm.mul_apply, hπ.2]
      · simp [← mul_assoc]
  have hsum : (∑ v : α, (univ.filter (fun π : Equiv.Perm α => π x = v)).card) =
      Fintype.card (Equiv.Perm α) := by
    simp_rw [← card_univ (α := Equiv.Perm α)]
    rw [← card_biUnion]
    · congr 1
      ext π
      simp
    · intro v _ w _ hvw
      rw [Function.onFun, disjoint_left]
      intro π h1 h2
      rw [mem_filter] at h1 h2
      exact hvw (h1.2.symm.trans h2.2)
  rw [← hsum]
  calc
    Fintype.card α * (univ.filter (fun π : Equiv.Perm α => π x = u)).card
        = ∑ _v : α, (univ.filter (fun π : Equiv.Perm α => π x = u)).card := by simp
    _ = ∑ v : α, (univ.filter (fun π : Equiv.Perm α => π x = v)).card := by
        refine sum_congr rfl (fun v _ => hconst v)

lemma perm_avg {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    [DecidableEq α] [DecidableEq β]
    (S : Finset (α × β)) (bA : ι ↪ α) (bB : ι ↪ β) :
    ∃ (πA : Equiv.Perm α) (πB : Equiv.Perm β),
      Fintype.card ι * Fintype.card ι * S.card ≤
        Fintype.card α * Fintype.card β *
          ((univ : Finset (ι × ι)).filter (fun z => (πA (bA z.1), πB (bB z.2)) ∈ S)).card := by
  classical
  let hits (p : Equiv.Perm α × Equiv.Perm β) : Finset (ι × ι) :=
    univ.filter (fun z => (p.1 (bA z.1), p.2 (bB z.2)) ∈ S)
  have h_sum_z : ∀ z : ι × ι,
      Fintype.card α * Fintype.card β *
        (univ.filter (fun p : Equiv.Perm α × Equiv.Perm β => (p.1 (bA z.1), p.2 (bB z.2)) ∈ S)).card =
      S.card * Fintype.card (Equiv.Perm α × Equiv.Perm β) := by
    intro z
    have hsplit : (univ.filter (fun p : Equiv.Perm α × Equiv.Perm β => (p.1 (bA z.1), p.2 (bB z.2)) ∈ S)).card =
        ∑ e ∈ S,
          (univ.filter (fun πA : Equiv.Perm α => πA (bA z.1) = e.1)).card *
          (univ.filter (fun πB : Equiv.Perm β => πB (bB z.2) = e.2)).card := by
      have hpart : univ.filter (fun p : Equiv.Perm α × Equiv.Perm β => (p.1 (bA z.1), p.2 (bB z.2)) ∈ S) =
          S.biUnion (fun e =>
            (univ.filter (fun πA : Equiv.Perm α => πA (bA z.1) = e.1)) ×ˢ
            (univ.filter (fun πB : Equiv.Perm β => πB (bB z.2) = e.2))) := by
        ext ⟨πA, πB⟩
        simp [mem_biUnion, mem_product]
      rw [hpart, card_biUnion]
      · refine sum_congr rfl (fun e _ => card_product _ _)
      · intro e₁ _ e₂ _ hne
        rw [Function.onFun, disjoint_left]
        rintro ⟨πA, πB⟩ h1 h2
        simp only [mem_product, mem_filter, mem_univ, true_and] at h1 h2
        exact hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
    rw [hsplit, mul_sum]
    have hterm : ∀ e ∈ S,
        Fintype.card α * Fintype.card β *
          ((univ.filter (fun πA : Equiv.Perm α => πA (bA z.1) = e.1)).card *
           (univ.filter (fun πB : Equiv.Perm β => πB (bB z.2) = e.2)).card) =
        Fintype.card (Equiv.Perm α × Equiv.Perm β) := by
      intro e _
      rw [Fintype.card_prod]
      calc
        Fintype.card α * Fintype.card β *
          ((univ.filter (fun πA : Equiv.Perm α => πA (bA z.1) = e.1)).card *
           (univ.filter (fun πB : Equiv.Perm β => πB (bB z.2) = e.2)).card)
            = (Fintype.card α * (univ.filter (fun πA : Equiv.Perm α => πA (bA z.1) = e.1)).card) *
              (Fintype.card β * (univ.filter (fun πB : Equiv.Perm β => πB (bB z.2) = e.2)).card) := by ring
        _ = Fintype.card (Equiv.Perm α) * Fintype.card (Equiv.Perm β) := by
            rw [perm_fiber_card, perm_fiber_card]
    rw [sum_congr rfl hterm]
    simp
  have h_double :
      ∑ p : Equiv.Perm α × Equiv.Perm β, (hits p).card =
      ∑ z : ι × ι, (univ.filter (fun p : Equiv.Perm α × Equiv.Perm β => (p.1 (bA z.1), p.2 (bB z.2)) ∈ S)).card := by
    simp only [hits, card_filter]
    exact sum_comm
  have h_total :
      Fintype.card α * Fintype.card β * (∑ p : Equiv.Perm α × Equiv.Perm β, (hits p).card) =
      (Fintype.card ι * Fintype.card ι * S.card) * Fintype.card (Equiv.Perm α × Equiv.Perm β) := by
    rw [h_double, mul_sum]
    rw [sum_congr rfl (fun z _ => h_sum_z z)]
    simp [Fintype.card_prod]
    ring
  by_contra hno
  push Not at hno
  have hpos : 0 < Fintype.card (Equiv.Perm α × Equiv.Perm β) := Fintype.card_pos
  have hlt : ∑ p : Equiv.Perm α × Equiv.Perm β, Fintype.card α * Fintype.card β * (hits p).card <
      ∑ _p : Equiv.Perm α × Equiv.Perm β, Fintype.card ι * Fintype.card ι * S.card := by
    refine sum_lt_sum_of_nonempty univ_nonempty (fun p _ => hno p.1 p.2)
  rw [← mul_sum] at hlt
  simp only [sum_const, card_univ, smul_eq_mul] at hlt
  rw [mul_comm (Fintype.card (Equiv.Perm α × Equiv.Perm β))] at hlt
  omega

lemma greedy_receivers {n m : ℕ} (hm : 0 < m) (hmn : 64 * m ≤ n)
    (s t : Fin n) (B : Finset (Fin n × Fin n)) (hB : n * n ≤ 3 * B.card) :
    ∀ r ≤ 2 * m, ∃ (ls rs : Fin r → Fin n),
      Function.Injective ls ∧ Function.Injective rs ∧
      (∀ a, ls a ≠ s ∧ rs a ≠ t) ∧ (∀ a, (ls a, rs a) ∈ B) := by
  intro r hr
  induction r with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
  | succ r ih =>
    obtain ⟨ls, rs, hls, hrs, hst, hmem⟩ := ih (Nat.le_of_succ_le hr)
    let badL : Finset (Fin n) := insert s (univ.image ls)
    let badR : Finset (Fin n) := insert t (univ.image rs)
    have hbadL : badL.card ≤ r + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (by simp)) 1)
    have hbadR : badR.card ≤ r + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (by simp)) 1)
    let badE : Finset (Fin n × Fin n) := B.filter (fun e => e.1 ∈ badL ∨ e.2 ∈ badR)
    have hsub : badE ⊆ badL ×ˢ univ ∪ univ ×ˢ badR := by
      intro e he
      rcases (mem_filter.mp he).2 with h1 | h2
      · exact mem_union_left _ (mem_product.mpr ⟨h1, mem_univ _⟩)
      · exact mem_union_right _ (mem_product.mpr ⟨mem_univ _, h2⟩)
    have hbadE : badE.card ≤ 4 * m * n := by
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      rw [card_product, card_product, card_univ, Fintype.card_fin] at h1
      have h2 : badL.card * n + n * badR.card ≤ 2 * m * n + n * (2 * m) :=
        Nat.add_le_add (Nat.mul_le_mul_right n (by omega)) (Nat.mul_le_mul_left n (by omega))
      nlinarith
    have hlt : badE.card < B.card := by
      have h3 : 3 * badE.card < 3 * B.card := by nlinarith
      omega
    have hne : (B \ badE).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro hemp
      have : B ⊆ badE := sdiff_eq_empty_iff_subset.mp hemp
      have := card_le_card this
      omega
    obtain ⟨⟨u, v⟩, huv⟩ := hne
    have huvB : (u, v) ∈ B := (mem_sdiff.mp huv).1
    have huvN : (u, v) ∉ badE := (mem_sdiff.mp huv).2
    have huL : u ∉ badL := fun h => huvN (mem_filter.mpr ⟨huvB, Or.inl h⟩)
    have hvR : v ∉ badR := fun h => huvN (mem_filter.mpr ⟨huvB, Or.inr h⟩)
    have hu_s : u ≠ s := fun h => huL (h ▸ mem_insert_self s _)
    have hv_t : v ≠ t := fun h => hvR (h ▸ mem_insert_self t _)
    have hu_ls : ∀ a, ls a ≠ u := fun a h => huL (mem_insert_of_mem (mem_image.mpr ⟨a, mem_univ _, h⟩))
    have hv_rs : ∀ a, rs a ≠ v := fun a h => hvR (mem_insert_of_mem (mem_image.mpr ⟨a, mem_univ _, h⟩))
    refine ⟨Fin.snoc ls u, Fin.snoc rs v, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      cases a using Fin.lastCases with
      | last =>
        cases b using Fin.lastCases with
        | last => rfl
        | cast b' => exfalso; simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab; exact hu_ls b' hab.symm
      | cast a' =>
        cases b using Fin.lastCases with
        | last => exfalso; simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab; exact hu_ls a' hab
        | cast b' => simp only [Fin.snoc_castSucc] at hab; exact congrArg Fin.castSucc (hls hab)
    · intro a b hab
      cases a using Fin.lastCases with
      | last =>
        cases b using Fin.lastCases with
        | last => rfl
        | cast b' => exfalso; simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab; exact hv_rs b' hab.symm
      | cast a' =>
        cases b using Fin.lastCases with
        | last => exfalso; simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab; exact hv_rs a' hab
        | cast b' => simp only [Fin.snoc_castSucc] at hab; exact congrArg Fin.castSucc (hrs hab)
    · intro a
      cases a using Fin.lastCases with
      | last => simp [hu_s, hv_t]
      | cast a' => simp [hst a']
    · intro a
      cases a using Fin.lastCases with
      | last => simp [huvB]
      | cast a' => simp [hmem a']

lemma greedy_matching {m k : ℕ} (hk : 0 < k) (hm : m = 32 * k)
    (C : Finset (Fin m × Fin m)) (hC : m ^ 2 ≤ 6 * C.card) :
    ∀ r ≤ k, ∃ T ⊆ C, T.card = r ∧ matching T := by
  intro r hr
  induction r with
  | zero =>
    exact ⟨∅, empty_subset _, rfl, fun _ hx => (notMem_empty _ hx).elim⟩
  | succ r ih =>
    obtain ⟨T, hTC, hTcard, hTmat⟩ := ih (Nat.le_of_succ_le hr)
    let free := C.filter (fun z => ∀ w ∈ T, w.1 ≠ z.1 ∧ w.2 ≠ z.2)
    let bad := C \ free
    have hbad : bad.card ≤ r * (2 * m) := by
      have hsub : bad ⊆ T.biUnion (fun w => (univ.image (fun j => (w.1, j))) ∪ (univ.image (fun i => (i, w.2)))) := by
        intro z hz
        obtain ⟨hzC, hzn⟩ := mem_sdiff.mp hz
        have hex : ∃ w ∈ T, ¬ (w.1 ≠ z.1 ∧ w.2 ≠ z.2) := by
          by_contra hno
          push Not at hno
          exact hzn (mem_filter.mpr ⟨hzC, fun w hw => hno w hw⟩)
        obtain ⟨w, hwT, hbadw⟩ := hex
        refine mem_biUnion.mpr ⟨w, hwT, ?_⟩
        by_cases h1 : w.1 = z.1
        · exact mem_union_left _ (mem_image.mpr ⟨z.2, mem_univ _, Prod.ext h1 rfl⟩)
        · have h2 : w.2 = z.2 := by tauto
          exact mem_union_right _ (mem_image.mpr ⟨z.1, mem_univ _, Prod.ext rfl h2⟩)
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      have hterm : ∀ w ∈ T, ((univ.image (fun j : Fin m => (w.1, j))) ∪ (univ.image (fun i : Fin m => (i, w.2)))).card ≤ 2 * m := by
        intro w _
        refine (card_union_le _ _).trans ?_
        have a : (univ.image (fun j : Fin m => (w.1, j))).card ≤ m := card_image_le.trans (by simp)
        have b : (univ.image (fun i : Fin m => (i, w.2))).card ≤ m := card_image_le.trans (by simp)
        omega
      calc
        ∑ w ∈ T, _ ≤ ∑ _w ∈ T, (2 * m) := sum_le_sum hterm
        _ = T.card * (2 * m) := by simp
        _ = r * (2 * m) := by rw [hTcard]
    have hlt : bad.card < C.card := by
      subst hm
      have h6 : 6 * bad.card < 6 * C.card := by nlinarith
      omega
    have hne : free.Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro hemp
      have : C ⊆ bad := by
        intro z hz
        exact mem_sdiff.mpr ⟨hz, by rw [hemp]; exact notMem_empty _⟩
      have := card_le_card this
      omega
    obtain ⟨z, hz⟩ := hne
    obtain ⟨hzC, hzfree⟩ := mem_filter.mp hz
    have hznot : z ∉ T := fun h => (hzfree z h).1 rfl
    refine ⟨insert z T, insert_subset_iff.mpr ⟨hzC, hTC⟩, ?_, ?_⟩
    · rw [card_insert_of_notMem hznot, hTcard]
    · intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hxT <;> rcases mem_insert.mp hy with rfl | hyT
      · rfl
      · exfalso; rcases hxy with h1 | h2; exact (hzfree y hyT).1 h1.symm; exact (hzfree y hyT).2 h2.symm
      · exfalso; rcases hxy with h1 | h2; exact (hzfree x hxT).1 h1; exact (hzfree x hxT).2 h2
      · exact hTmat x hxT y hyT hxy

structure Setup (n k : ℕ) where
  fL : Unit ⊕ (Fin 4 × Fin (32 * k)) ↪ Fin n
  fR : Unit ⊕ (Fin 4 × Fin (32 * k)) ↪ Fin n

namespace Setup

def s {n k : ℕ} (S : Setup n k) : Fin n := S.fL (Sum.inl ())
def t {n k : ℕ} (S : Setup n k) : Fin n := S.fR (Sum.inl ())
def ls1 {n k : ℕ} (S : Setup n k) (i : Fin (32 * k)) : Fin n := S.fL (Sum.inr (0, i))
def rs1 {n k : ℕ} (S : Setup n k) (j : Fin (32 * k)) : Fin n := S.fL (Sum.inr (1, j))
def spR {n k : ℕ} (S : Setup n k) (j : Fin (32 * k)) : Fin n := S.fL (Sum.inr (2, j))
def row {n k : ℕ} (S : Setup n k) (i : Fin (32 * k)) : Fin n := S.fL (Sum.inr (3, i))

def ls2 {n k : ℕ} (S : Setup n k) (i : Fin (32 * k)) : Fin n := S.fR (Sum.inr (0, i))
def rs2 {n k : ℕ} (S : Setup n k) (j : Fin (32 * k)) : Fin n := S.fR (Sum.inr (1, j))
def spL {n k : ℕ} (S : Setup n k) (i : Fin (32 * k)) : Fin n := S.fR (Sum.inr (2, i))
def col {n k : ℕ} (S : Setup n k) (j : Fin (32 * k)) : Fin n := S.fR (Sum.inr (3, j))

def site {n k : ℕ} (S : Setup n k) (z : Fin (32 * k) × Fin (32 * k)) : Fin n × Fin n :=
  (S.row z.1, S.col z.2)

def leftSel {n k : ℕ} (S : Setup n k) (i : Fin (32 * k)) : Fin n × Fin n :=
  (S.ls1 i, S.ls2 i)

def rightSel {n k : ℕ} (S : Setup n k) (j : Fin (32 * k)) : Fin n × Fin n :=
  (S.rs1 j, S.rs2 j)

noncomputable def H {n k : ℕ} (S : Setup n k) (hk : 0 < k) : Finset (Fin n × Fin n) :=
  let m := 32 * k
  let zero : Fin m := ⟨0, by omega⟩
  {(S.s, S.spL zero), (S.spR zero, S.t)} ∪
  (univ : Finset (Fin m)).image (fun i => (S.ls1 i, S.spL i)) ∪
  (univ : Finset (Fin (m - 1))).image (fun i => (S.ls1 ⟨i.val, by omega⟩, S.spL ⟨i.val + 1, by omega⟩)) ∪
  (univ : Finset (Fin m)).image (fun j => (S.spR j, S.rs2 j)) ∪
  (univ : Finset (Fin (m - 1))).image (fun j => (S.spR ⟨j.val + 1, by omega⟩, S.rs2 ⟨j.val, by omega⟩)) ∪
  (univ : Finset (Fin m)).image (fun i => (S.row i, S.ls2 i)) ∪
  (univ : Finset (Fin m)).image (fun j => (S.rs1 j, S.col j))

noncomputable def G {n k : ℕ} (S : Setup n k) (hk : 0 < k)
    (M : Finset (Fin (32 * k) × Fin (32 * k))) (X Y : Finset (Fin (32 * k))) :
    Finset (Fin n × Fin n) :=
  S.H hk ∪ M.image S.site ∪ X.image S.leftSel ∪ Y.image S.rightSel

lemma inj_site {n k : ℕ} (S : Setup n k) : Function.Injective S.site := by
  intro a b hab
  have h1 := S.fL.injective (congrArg Prod.fst hab)
  have h2 := S.fR.injective (congrArg Prod.snd hab)
  simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at h1 h2
  exact Prod.ext h1 h2

lemma inj_leftSel {n k : ℕ} (S : Setup n k) : Function.Injective S.leftSel := by
  intro a b hab
  have h1 := S.fL.injective (congrArg Prod.fst hab)
  simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at h1
  exact h1

lemma inj_rightSel {n k : ℕ} (S : Setup n k) : Function.Injective S.rightSel := by
  intro a b hab
  have h1 := S.fL.injective (congrArg Prod.fst hab)
  simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at h1
  exact h1

lemma disjoint_sels {n k : ℕ} (S : Setup n k) :
    Disjoint (univ.image S.leftSel) (univ.image S.rightSel) := by
  rw [disjoint_left]
  intro e he1 he2
  obtain ⟨i, _, rfl⟩ := mem_image.mp he1
  obtain ⟨j, _, heq⟩ := mem_image.mp he2
  have h1 := S.fL.injective (congrArg Prod.fst heq)
  simp at h1

lemma disjoint_H {n k : ℕ} (S : Setup n k) (hk : 0 < k) (C : Finset (Fin (32 * k) × Fin (32 * k))) :
    Disjoint (S.H hk) (C.image S.site ∪ univ.image S.leftSel ∪ univ.image S.rightSel) := by
  rw [disjoint_left]
  intro e heH heR
  have hR : (∃ z, e = S.site z) ∨ (∃ i, e = S.leftSel i) ∨ (∃ j, e = S.rightSel j) := by
    rcases mem_union.mp heR with heR1 | heR2
    · rcases mem_union.mp heR1 with hs | hl
      · obtain ⟨z, _, rfl⟩ := mem_image.mp hs; exact Or.inl ⟨z, rfl⟩
      · obtain ⟨i, _, rfl⟩ := mem_image.mp hl; exact Or.inr (Or.inl ⟨i, rfl⟩)
    · obtain ⟨j, _, rfl⟩ := mem_image.mp heR2; exact Or.inr (Or.inr ⟨j, rfl⟩)
  unfold H at heH
  simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and] at heH
  rcases hR with ⟨z, rfl⟩ | ⟨i0, rfl⟩ | ⟨j0, rfl⟩ <;>
  · rcases heH with (((((((h | h) | ⟨i, h⟩) | ⟨i, h⟩) | ⟨j, h⟩) | ⟨j, h⟩) | ⟨i, h⟩) | ⟨j, h⟩)
    all_goals
      exfalso
      have hL := S.fL.injective (congrArg Prod.fst h)
      have hR' := S.fR.injective (congrArg Prod.snd h)
      simp at hL hR'

lemma mem_H_of_baseL {n k : ℕ} (S : Setup n k) (hk : 0 < k) :
    (S.s, S.spL ⟨0, by omega⟩) ∈ S.H hk := by
  unfold H
  simp only [mem_union, mem_insert, mem_singleton]
  left; left; left; left; left; left; left; trivial

lemma mem_H_of_baseR {n k : ℕ} (S : Setup n k) (hk : 0 < k) :
    (S.spR ⟨0, by omega⟩, S.t) ∈ S.H hk := by
  unfold H
  simp only [mem_union, mem_insert, mem_singleton]
  left; left; left; left; left; left; right; trivial

lemma mem_H_ls1_spL {n k : ℕ} (S : Setup n k) (hk : 0 < k) (i : Fin (32 * k)) :
    (S.ls1 i, S.spL i) ∈ S.H hk := by
  unfold H
  simp only [mem_union, mem_image, mem_univ, true_and]
  left; left; left; left; left; right; exact ⟨i, rfl⟩

lemma mem_H_ls1_spL_succ {n k : ℕ} (S : Setup n k) (hk : 0 < k) (i : ℕ) (hi : i + 1 < 32 * k) :
    (S.ls1 ⟨i, by omega⟩, S.spL ⟨i + 1, hi⟩) ∈ S.H hk := by
  unfold H
  simp only [mem_union, mem_image, mem_univ, true_and]
  left; left; left; left; right; exact ⟨⟨i, by omega⟩, rfl⟩

lemma mem_H_spR_rs2 {n k : ℕ} (S : Setup n k) (hk : 0 < k) (j : Fin (32 * k)) :
    (S.spR j, S.rs2 j) ∈ S.H hk := by
  unfold H
  simp only [mem_union, mem_image, mem_univ, true_and]
  left; left; left; right; exact ⟨j, rfl⟩

lemma mem_H_spR_succ_rs2 {n k : ℕ} (S : Setup n k) (hk : 0 < k) (j : ℕ) (hj : j + 1 < 32 * k) :
    (S.spR ⟨j + 1, hj⟩, S.rs2 ⟨j, by omega⟩) ∈ S.H hk := by
  unfold H
  simp only [mem_union, mem_image, mem_univ, true_and]
  left; left; right; exact ⟨⟨j, by omega⟩, rfl⟩

lemma mem_H_row_ls2 {n k : ℕ} (S : Setup n k) (hk : 0 < k) (i : Fin (32 * k)) :
    (S.row i, S.ls2 i) ∈ S.H hk := by
  unfold H
  simp only [mem_union, mem_image, mem_univ, true_and]
  left; right; exact ⟨i, rfl⟩

lemma mem_H_rs1_col {n k : ℕ} (S : Setup n k) (hk : 0 < k) (j : Fin (32 * k)) :
    (S.rs1 j, S.col j) ∈ S.H hk := by
  unfold H
  simp only [mem_union, mem_image, mem_univ, true_and]
  right; exact ⟨j, rfl⟩

lemma fin3_step : ∀ c p a b : Fin 3, c ≠ p → a ≠ c → b ≠ c → a ≠ b → (a ≠ p ↔ b = p) := by
  decide

lemma good_iff {n k : ℕ} (S : Setup n k) (hk : 0 < k)
    (M : Finset (Fin (32 * k) × Fin (32 * k))) (hM : matching M)
    (X Y : Finset (Fin (32 * k))) :
    good S.s S.t (S.G hk M X Y) ↔ ¬ ∃ z ∈ M, z.1 ∈ X ∧ z.2 ∈ Y := by
  classical
  constructor
  · rintro ⟨c, p, l, r, hcp, hls, hrt, hnc, hedges⟩ ⟨⟨i, j⟩, hijM, hiX, hjY⟩
    have step : ∀ u v, (u, v) ∈ S.G hk M X Y → (l u ≠ p ↔ r v = p) := fun u v huv =>
      fin3_step c p (l u) (r v) hcp (hnc u).1 (hnc v).2 (hedges (u, v) huv)
    have hH : ∀ e, e ∈ S.H hk → e ∈ S.G hk M X Y := fun e he =>
      mem_union_left _ (mem_union_left _ (mem_union_left _ he))
    have hLpath : ∀ a : ℕ, (ha : a < 32 * k) → l (S.ls1 ⟨a, ha⟩) ≠ p := by
      intro a ha
      induction a with
      | zero =>
        have h1 := (step _ _ (hH _ (S.mem_H_of_baseL hk))).mp hls
        exact (step _ _ (hH _ (S.mem_H_ls1_spL hk ⟨0, ha⟩))).mpr h1
      | succ a ih =>
        have hprev := ih (by omega)
        have h1 := (step _ _ (hH _ (S.mem_H_ls1_spL_succ hk a ha))).mp hprev
        exact (step _ _ (hH _ (S.mem_H_ls1_spL hk ⟨a + 1, ha⟩))).mpr h1
    have h_ls1 : l (S.ls1 i) ≠ p := hLpath i.val i.isLt
    have h_leftSel : S.leftSel i ∈ S.G hk M X Y :=
      mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hiX))
    have h_ls2 : r (S.ls2 i) = p := (step _ _ h_leftSel).mp h_ls1
    have h_row : l (S.row i) ≠ p := (step _ _ (hH _ (S.mem_H_row_ls2 hk i))).mpr h_ls2
    have h_site : S.site (i, j) ∈ S.G hk M X Y :=
      mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hijM)))
    have h_col : r (S.col j) = p := (step _ _ h_site).mp h_row
    have h_rs1 : l (S.rs1 j) ≠ p := (step _ _ (hH _ (S.mem_H_rs1_col hk j))).mpr h_col
    have h_rightSel : S.rightSel j ∈ S.G hk M X Y :=
      mem_union_right _ (mem_image_of_mem _ hjY)
    have h_rs2 : r (S.rs2 j) = p := (step _ _ h_rightSel).mp h_rs1
    have hRpath : ∀ a : ℕ, (ha : a ≤ j.val) → r (S.rs2 ⟨a, by omega⟩) = p := by
      intro a ha
      have hdown : ∀ d : ℕ, (hd : a + d ≤ j.val) → r (S.rs2 ⟨j.val - d, by omega⟩) = p := by
        intro d
        induction d with
        | zero => intro _; simpa using h_rs2
        | succ d ih =>
          intro hd
          have hprev := ih (by omega)
          have hlt : j.val - (d + 1) + 1 < 32 * k := by omega
          have heq : (⟨j.val - (d + 1) + 1, hlt⟩ : Fin (32 * k)) = ⟨j.val - d, by omega⟩ := by
            ext; dsimp; omega
          have he1 := S.mem_H_spR_rs2 hk ⟨j.val - d, by omega⟩
          have hsp : l (S.spR ⟨j.val - d, by omega⟩) ≠ p := (step _ _ (hH _ he1)).mpr hprev
          have he2 := S.mem_H_spR_succ_rs2 hk (j.val - (d + 1)) hlt
          rw [heq] at he2
          exact (step _ _ (hH _ he2)).mp hsp
      have hres := hdown (j.val - a) (by omega)
      have heq : (⟨j.val - (j.val - a), by omega⟩ : Fin (32 * k)) = ⟨a, by omega⟩ := by
        ext; dsimp; omega
      rwa [heq] at hres
    have h0 := hRpath 0 (Nat.zero_le _)
    have hsp0 : l (S.spR ⟨0, by omega⟩) ≠ p := (step _ _ (hH _ (S.mem_H_spR_rs2 hk ⟨0, by omega⟩))).mpr h0
    have ht : r S.t = p := (step _ _ (hH _ (S.mem_H_of_baseR hk))).mp hsp0
    exact hrt ht
  · intro hno
    let colL : Fin n → Bool := fun u =>
      decide (u = S.s ∨ (∃ i, u = S.ls1 i) ∨ (∃ i ∈ X, u = S.row i) ∨
        (∃ j, u = S.rs1 j ∧ ∃ i, (i, j) ∈ M ∧ i ∈ X))
    let colR : Fin n → Bool := fun v =>
      decide ((∃ i, v = S.spL i) ∨ (∃ i ∈ X, v = S.ls2 i) ∨
        (∃ j, v = S.col j ∧ ∃ i, (i, j) ∈ M ∧ i ∈ X))
    let l : Fin n → Fin 3 := fun u => if colL u then 0 else 1
    let r : Fin n → Fin 3 := fun v => if colR v then 1 else 0
    have hl_s : colL S.s = true := by simp [colL]
    have hl_ls1 : ∀ i, colL (S.ls1 i) = true := fun i => by simp [colL]
    have hl_spR : ∀ j, colL (S.spR j) = false := fun j => by
      simp only [colL, decide_eq_false_iff_not]
      rintro (h | ⟨i, h⟩ | ⟨i, _, h⟩ | ⟨j', h, _⟩) <;>
        exact absurd (S.fL.injective h) (by simp)
    have hl_row : ∀ i, colL (S.row i) = decide (i ∈ X) := fun i => by
      simp only [colL, decide_eq_decide]
      constructor
      · rintro (h | ⟨a, h⟩ | ⟨a, ha, h⟩ | ⟨j, h, _⟩)
        · exact absurd (S.fL.injective h) (by simp)
        · exact absurd (S.fL.injective h) (by simp)
        · have := S.fL.injective h
          simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at this
          rwa [this]
        · exact absurd (S.fL.injective h) (by simp)
      · intro hi
        exact Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))
    have hl_rs1 : ∀ j, colL (S.rs1 j) = decide (∃ i, (i, j) ∈ M ∧ i ∈ X) := fun j => by
      simp only [colL, decide_eq_decide]
      constructor
      · rintro (h | ⟨a, h⟩ | ⟨a, _, h⟩ | ⟨j', h, hex⟩)
        · exact absurd (S.fL.injective h) (by simp)
        · exact absurd (S.fL.injective h) (by simp)
        · exact absurd (S.fL.injective h) (by simp)
        · have := S.fL.injective h
          simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at this
          rwa [this]
      · intro hex
        exact Or.inr (Or.inr (Or.inr ⟨j, rfl, hex⟩))
    have hr_t : colR S.t = false := by
      simp only [colR, decide_eq_false_iff_not]
      rintro (⟨i, h⟩ | ⟨i, _, h⟩ | ⟨j, h, _⟩) <;>
        exact absurd (S.fR.injective h) (by simp)
    have hr_spL : ∀ i, colR (S.spL i) = true := fun i => by simp [colR]
    have hr_rs2 : ∀ j, colR (S.rs2 j) = false := fun j => by
      simp only [colR, decide_eq_false_iff_not]
      rintro (⟨i, h⟩ | ⟨i, _, h⟩ | ⟨j', h, _⟩) <;>
        exact absurd (S.fR.injective h) (by simp)
    have hr_ls2 : ∀ i, colR (S.ls2 i) = decide (i ∈ X) := fun i => by
      simp only [colR, decide_eq_decide]
      constructor
      · rintro (⟨a, h⟩ | ⟨a, ha, h⟩ | ⟨j, h, _⟩)
        · exact absurd (S.fR.injective h) (by simp)
        · have := S.fR.injective h
          simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at this
          rwa [this]
        · exact absurd (S.fR.injective h) (by simp)
      · intro hi
        exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
    have hr_col : ∀ j, colR (S.col j) = decide (∃ i, (i, j) ∈ M ∧ i ∈ X) := fun j => by
      simp only [colR, decide_eq_decide]
      constructor
      · rintro (⟨a, h⟩ | ⟨a, _, h⟩ | ⟨j', h, hex⟩)
        · exact absurd (S.fR.injective h) (by simp)
        · exact absurd (S.fR.injective h) (by simp)
        · have := S.fR.injective h
          simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at this
          rwa [this]
      · intro hex
        exact Or.inr (Or.inr ⟨j, rfl, hex⟩)
    refine ⟨2, 1, l, r, by decide, ?_, ?_, ?_, ?_⟩
    · simp [l, hl_s]
    · simp [r, hr_t]
    · intro u
      constructor <;> · dsimp [l, r]; split <;> decide
    · intro e he
      have hne : ∀ {u v}, colL u = colR v → l u ≠ r v := by
        intro u v h
        dsimp [l, r]
        rw [h]
        cases colR v <;> decide
      apply hne
      unfold G at he
      simp only [mem_union, mem_image] at he
      rcases he with ((heH | ⟨⟨i, j⟩, hijM, rfl⟩) | ⟨i, hiX, rfl⟩) | ⟨j, hjY, rfl⟩
      · unfold H at heH
        simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and] at heH
        rcases heH with (((((((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨i, rfl⟩) | ⟨j, rfl⟩)
        · rw [hl_s, hr_spL]
        · rw [hl_spR, hr_t]
        · rw [hl_ls1, hr_spL]
        · rw [hl_ls1, hr_spL]
        · rw [hl_spR, hr_rs2]
        · rw [hl_spR, hr_rs2]
        · rw [hl_row, hr_ls2]
        · rw [hl_rs1, hr_col]
      · dsimp [site]
        rw [hl_row, hr_col, decide_eq_decide]
        constructor
        · intro hi; exact ⟨i, hijM, hi⟩
        · rintro ⟨i', hi'M, hi'X⟩
          have heq := hM (i', j) hi'M (i, j) hijM (Or.inr rfl)
          have hi_eq : i' = i := congrArg Prod.fst heq
          rwa [← hi_eq]
      · dsimp [leftSel]
        rw [hl_ls1, hr_ls2]
        symm
        exact decide_eq_true hiX
      · dsimp [rightSel]
        rw [hl_rs1, hr_rs2, decide_eq_false_iff_not]
        rintro ⟨i, hiM, hiX⟩
        exact hno ⟨(i, j), hiM, hiX, hjY⟩

lemma degree_bound {n k : ℕ} (S : Setup n k) (hk : 0 < k)
    (M : Finset (Fin (32 * k) × Fin (32 * k))) (hM : matching M)
    (X Y : Finset (Fin (32 * k))) :
    ∀ v : Fin n,
      ((S.G hk M X Y).filter (fun e => e.1 = v)).card ≤ 3 ∧
      ((S.G hk M X Y).filter (fun e => e.2 = v)).card ≤ 3 := by
  classical
  let m := 32 * k
  have card_triple : ∀ a b c : Fin n × Fin n, ({a, b, c} : Finset (Fin n × Fin n)).card ≤ 3 := by
    intro a b c
    exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
  have hmemG : ∀ e ∈ S.G hk M X Y,
      e = (S.s, S.spL ⟨0, by omega⟩) ∨
      e = (S.spR ⟨0, by omega⟩, S.t) ∨
      (∃ i, e = (S.ls1 i, S.spL i)) ∨
      (∃ i : Fin (m - 1), e = (S.ls1 ⟨i.val, by omega⟩, S.spL ⟨i.val + 1, by omega⟩)) ∨
      (∃ j, e = (S.spR j, S.rs2 j)) ∨
      (∃ j : Fin (m - 1), e = (S.spR ⟨j.val + 1, by omega⟩, S.rs2 ⟨j.val, by omega⟩)) ∨
      (∃ i, e = (S.row i, S.ls2 i)) ∨
      (∃ j, e = (S.rs1 j, S.col j)) ∨
      (∃ z ∈ M, e = S.site z) ∨
      (∃ i, e = S.leftSel i) ∨
      (∃ j, e = S.rightSel j) := by
    intro e he
    unfold G H at he
    simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and] at he
    rcases he with ((((((((((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨z, hz, rfl⟩) | ⟨i, _, rfl⟩) | ⟨j, _, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨z, hz, rfl⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, rfl⟩)))))))))
  intro v
  constructor
  · by_cases hv : ∃ a, S.fL a = v
    · obtain ⟨a, rfl⟩ := hv
      rcases a with ⟨⟩ | ⟨r, p⟩
      · have hsub : (S.G hk M X Y).filter (fun e => e.1 = S.s) ⊆ {(S.s, S.spL ⟨0, by omega⟩)} := by
          intro e he
          obtain ⟨heG, he1⟩ := mem_filter.mp he
          rcases hmemG e heG with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨z, _, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
          · exact mem_singleton_self _
          all_goals exact absurd (S.fL.injective he1) (by simp)
        exact (card_le_card hsub).trans (by simp)
      · fin_cases r
        · let e2 := S.spL ⟨if p.val + 1 < m then p.val + 1 else p.val, by split <;> omega⟩
          have hsub : (S.G hk M X Y).filter (fun e => e.1 = S.ls1 p) ⊆
              {(S.ls1 p, S.spL p), (S.ls1 p, e2), S.leftSel p} := by
            intro e he
            obtain ⟨heG, he1⟩ := mem_filter.mp he
            rcases hmemG e heG with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨z, _, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
            · exact absurd (S.fL.injective he1) (by simp)
            · exact absurd (S.fL.injective he1) (by simp)
            · have hi := S.fL.injective he1
              simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hi
              subst hi; simp
            · have hi := S.fL.injective he1
              simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hi
              have hval : i.val = p.val := congrArg Fin.val hi
              have hlt : p.val + 1 < m := by omega
              have heq : (⟨i.val + 1, by omega⟩ : Fin m) = ⟨if p.val + 1 < m then p.val + 1 else p.val, by split <;> omega⟩ := by
                ext; simp [hlt, hval]
              rw [show S.ls1 ⟨i.val, _⟩ = S.ls1 p from congrArg S.ls1 (Fin.ext hval)]
              simp [e2, heq]
            · exact absurd (S.fL.injective he1) (by simp)
            · exact absurd (S.fL.injective he1) (by simp)
            · exact absurd (S.fL.injective he1) (by simp)
            · exact absurd (S.fL.injective he1) (by simp)
            · exact absurd (S.fL.injective he1) (by simp)
            · have hi := S.fL.injective he1
              simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hi
              subst hi; simp
            · exact absurd (S.fL.injective he1) (by simp)
          exact (card_le_card hsub).trans (card_triple _ _ _)
        · have hsub : (S.G hk M X Y).filter (fun e => e.1 = S.rs1 p) ⊆
              {(S.rs1 p, S.col p), S.rightSel p} := by
            intro e he
            obtain ⟨heG, he1⟩ := mem_filter.mp he
            rcases hmemG e heG with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨z, _, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
            · exact absurd (S.fL.injective he1) (by simp)
            · exact absurd (S.fL.injective he1) (by simp)
            · exact absurd (S.fL.injective he1) (by simp)
            · exact absurd (S.fL.injective he1) (by simp)
            · exact absurd (S.fL.injective he1) (by simp)
            · exact absurd (S.fL.injective he1) (by simp)
            · exact absurd (S.fL.injective he1) (by simp)
            · have hj := S.fL.injective he1; simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hj; subst hj; simp
            · exact absurd (S.fL.injective he1) (by simp)
            · exact absurd (S.fL.injective he1) (by simp)
            · have hj := S.fL.injective he1; simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hj; subst hj; simp
          exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
        · let e2 := S.rs2 ⟨p.val - 1, by omega⟩
          have hsub : (S.G hk M X Y).filter (fun e => e.1 = S.spR p) ⊆
              {(S.spR p, S.t), (S.spR p, S.rs2 p), (S.spR p, e2)} := by
            intro e he
            obtain ⟨heG, he1⟩ := mem_filter.mp he
            rcases hmemG e heG with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨z, _, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
            · exact absurd (S.fL.injective he1) (by simp)
            · have hp := S.fL.injective he1; simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hp; rw [← hp]; simp
            · exact absurd (S.fL.injective he1) (by simp)
            · exact absurd (S.fL.injective he1) (by simp)
            · have hj := S.fL.injective he1; simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hj; subst hj; simp
            · have hj := S.fL.injective he1
              simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hj
              have hval : j.val + 1 = p.val := congrArg Fin.val hj
              have heq : (⟨j.val, by omega⟩ : Fin m) = ⟨p.val - 1, by omega⟩ := by ext; dsimp; omega
              rw [show S.spR ⟨j.val + 1, _⟩ = S.spR p from congrArg S.spR (Fin.ext hval)]
              simp [e2, heq]
            · exact absurd (S.fL.injective he1) (by simp)
            · exact absurd (S.fL.injective he1) (by simp)
            · exact absurd (S.fL.injective he1) (by simp)
            · exact absurd (S.fL.injective he1) (by simp)
            · exact absurd (S.fL.injective he1) (by simp)
          exact (card_le_card hsub).trans (card_triple _ _ _)
        · by_cases hex : ∃ q, (p, q) ∈ M
          · let q := hex.choose
            have hq : (p, q) ∈ M := hex.choose_spec
            have hsub : (S.G hk M X Y).filter (fun e => e.1 = S.row p) ⊆
                {(S.row p, S.ls2 p), S.site (p, q)} := by
              intro e he
              obtain ⟨heG, he1⟩ := mem_filter.mp he
              rcases hmemG e heG with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
              · exact absurd (S.fL.injective he1) (by simp)
              · exact absurd (S.fL.injective he1) (by simp)
              · exact absurd (S.fL.injective he1) (by simp)
              · exact absurd (S.fL.injective he1) (by simp)
              · exact absurd (S.fL.injective he1) (by simp)
              · exact absurd (S.fL.injective he1) (by simp)
              · have hi := S.fL.injective he1; simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hi; subst hi; simp
              · exact absurd (S.fL.injective he1) (by simp)
              · have hz1 := S.fL.injective he1
                simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hz1
                have hz' := hM z hz (p, q) hq (Or.inl hz1)
                subst hz'; simp
              · exact absurd (S.fL.injective he1) (by simp)
              · exact absurd (S.fL.injective he1) (by simp)
            exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
          · have hsub : (S.G hk M X Y).filter (fun e => e.1 = S.row p) ⊆ {(S.row p, S.ls2 p)} := by
              intro e he
              obtain ⟨heG, he1⟩ := mem_filter.mp he
              rcases hmemG e heG with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
              · exact absurd (S.fL.injective he1) (by simp)
              · exact absurd (S.fL.injective he1) (by simp)
              · exact absurd (S.fL.injective he1) (by simp)
              · exact absurd (S.fL.injective he1) (by simp)
              · exact absurd (S.fL.injective he1) (by simp)
              · exact absurd (S.fL.injective he1) (by simp)
              · have hi := S.fL.injective he1; simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hi; subst hi; simp
              · exact absurd (S.fL.injective he1) (by simp)
              · exfalso
                have hz1 := S.fL.injective he1
                simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hz1
                exact hex ⟨z.2, by rw [← hz1]; exact hz⟩
              · exact absurd (S.fL.injective he1) (by simp)
              · exact absurd (S.fL.injective he1) (by simp)
            exact (card_le_card hsub).trans (by simp)
    · have hsub : (S.G hk M X Y).filter (fun e => e.1 = v) = ∅ := by
        rw [filter_eq_empty_iff]
        intro e heG he1
        rcases hmemG e heG with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨z, _, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
        · exact hv ⟨Sum.inl (), he1⟩
        · exact hv ⟨Sum.inr (2, ⟨0, by omega⟩), he1⟩
        · exact hv ⟨Sum.inr (0, i), he1⟩
        · exact hv ⟨Sum.inr (0, ⟨i.val, by omega⟩), he1⟩
        · exact hv ⟨Sum.inr (2, j), he1⟩
        · exact hv ⟨Sum.inr (2, ⟨j.val + 1, by omega⟩), he1⟩
        · exact hv ⟨Sum.inr (3, i), he1⟩
        · exact hv ⟨Sum.inr (1, j), he1⟩
        · exact hv ⟨Sum.inr (3, z.1), he1⟩
        · exact hv ⟨Sum.inr (0, i), he1⟩
        · exact hv ⟨Sum.inr (1, j), he1⟩
      rw [hsub]; simp
  · by_cases hv : ∃ b, S.fR b = v
    · obtain ⟨b, rfl⟩ := hv
      rcases b with ⟨⟩ | ⟨r, p⟩
      · have hsub : (S.G hk M X Y).filter (fun e => e.2 = S.t) ⊆ {(S.spR ⟨0, by omega⟩, S.t)} := by
          intro e he
          obtain ⟨heG, he2⟩ := mem_filter.mp he
          rcases hmemG e heG with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨z, _, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
          · exact absurd (S.fR.injective he2) (by simp)
          · exact mem_singleton_self _
          all_goals exact absurd (S.fR.injective he2) (by simp)
        exact (card_le_card hsub).trans (by simp)
      · fin_cases r
        · have hsub : (S.G hk M X Y).filter (fun e => e.2 = S.ls2 p) ⊆
              {(S.row p, S.ls2 p), S.leftSel p} := by
            intro e he
            obtain ⟨heG, he2⟩ := mem_filter.mp he
            rcases hmemG e heG with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨z, _, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
            · exact absurd (S.fR.injective he2) (by simp)
            · exact absurd (S.fR.injective he2) (by simp)
            · exact absurd (S.fR.injective he2) (by simp)
            · exact absurd (S.fR.injective he2) (by simp)
            · exact absurd (S.fR.injective he2) (by simp)
            · exact absurd (S.fR.injective he2) (by simp)
            · have hi := S.fR.injective he2; simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hi; subst hi; simp
            · exact absurd (S.fR.injective he2) (by simp)
            · exact absurd (S.fR.injective he2) (by simp)
            · have hi := S.fR.injective he2; simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hi; subst hi; simp
            · exact absurd (S.fR.injective he2) (by simp)
          exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
        · let e2 := S.spR ⟨if p.val + 1 < m then p.val + 1 else p.val, by split <;> omega⟩
          have hsub : (S.G hk M X Y).filter (fun e => e.2 = S.rs2 p) ⊆
              {(S.spR p, S.rs2 p), (e2, S.rs2 p), S.rightSel p} := by
            intro e he
            obtain ⟨heG, he2⟩ := mem_filter.mp he
            rcases hmemG e heG with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨z, _, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
            · exact absurd (S.fR.injective he2) (by simp)
            · exact absurd (S.fR.injective he2) (by simp)
            · exact absurd (S.fR.injective he2) (by simp)
            · exact absurd (S.fR.injective he2) (by simp)
            · have hj := S.fR.injective he2; simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hj; subst hj; simp
            · have hj := S.fR.injective he2
              simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hj
              have hval : j.val = p.val := congrArg Fin.val hj
              have hlt : p.val + 1 < m := by omega
              have heq : (⟨j.val + 1, by omega⟩ : Fin m) = ⟨if p.val + 1 < m then p.val + 1 else p.val, by split <;> omega⟩ := by
                ext; simp [hlt, hval]
              rw [show S.rs2 ⟨j.val, _⟩ = S.rs2 p from congrArg S.rs2 (Fin.ext hval)]
              simp [e2, heq]
            · exact absurd (S.fR.injective he2) (by simp)
            · exact absurd (S.fR.injective he2) (by simp)
            · exact absurd (S.fR.injective he2) (by simp)
            · exact absurd (S.fR.injective he2) (by simp)
            · have hj := S.fR.injective he2; simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hj; subst hj; simp
          exact (card_le_card hsub).trans (card_triple _ _ _)
        · let e2 := S.ls1 ⟨p.val - 1, by omega⟩
          have hsub : (S.G hk M X Y).filter (fun e => e.2 = S.spL p) ⊆
              {(S.s, S.spL p), (S.ls1 p, S.spL p), (e2, S.spL p)} := by
            intro e he
            obtain ⟨heG, he2⟩ := mem_filter.mp he
            rcases hmemG e heG with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨z, _, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
            · have hp := S.fR.injective he2; simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hp; rw [← hp]; simp
            · exact absurd (S.fR.injective he2) (by simp)
            · have hi := S.fR.injective he2; simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hi; subst hi; simp
            · have hi := S.fR.injective he2
              simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hi
              have hval : i.val + 1 = p.val := congrArg Fin.val hi
              have heq : (⟨i.val, by omega⟩ : Fin m) = ⟨p.val - 1, by omega⟩ := by ext; dsimp; omega
              rw [show S.spL ⟨i.val + 1, _⟩ = S.spL p from congrArg S.spL (Fin.ext hval)]
              simp [e2, heq]
            · exact absurd (S.fR.injective he2) (by simp)
            · exact absurd (S.fR.injective he2) (by simp)
            · exact absurd (S.fR.injective he2) (by simp)
            · exact absurd (S.fR.injective he2) (by simp)
            · exact absurd (S.fR.injective he2) (by simp)
            · exact absurd (S.fR.injective he2) (by simp)
            · exact absurd (S.fR.injective he2) (by simp)
          exact (card_le_card hsub).trans (card_triple _ _ _)
        · by_cases hex : ∃ q, (q, p) ∈ M
          · let q := hex.choose
            have hq : (q, p) ∈ M := hex.choose_spec
            have hsub : (S.G hk M X Y).filter (fun e => e.2 = S.col p) ⊆
                {(S.rs1 p, S.col p), S.site (q, p)} := by
              intro e he
              obtain ⟨heG, he2⟩ := mem_filter.mp he
              rcases hmemG e heG with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
              · exact absurd (S.fR.injective he2) (by simp)
              · exact absurd (S.fR.injective he2) (by simp)
              · exact absurd (S.fR.injective he2) (by simp)
              · exact absurd (S.fR.injective he2) (by simp)
              · exact absurd (S.fR.injective he2) (by simp)
              · exact absurd (S.fR.injective he2) (by simp)
              · exact absurd (S.fR.injective he2) (by simp)
              · have hj := S.fR.injective he2; simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hj; subst hj; simp
              · have hz2 := S.fR.injective he2
                simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hz2
                have hz' := hM z hz (q, p) hq (Or.inr hz2)
                subst hz'; simp
              · exact absurd (S.fR.injective he2) (by simp)
              · exact absurd (S.fR.injective he2) (by simp)
            exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
          · have hsub : (S.G hk M X Y).filter (fun e => e.2 = S.col p) ⊆ {(S.rs1 p, S.col p)} := by
              intro e he
              obtain ⟨heG, he2⟩ := mem_filter.mp he
              rcases hmemG e heG with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
              · exact absurd (S.fR.injective he2) (by simp)
              · exact absurd (S.fR.injective he2) (by simp)
              · exact absurd (S.fR.injective he2) (by simp)
              · exact absurd (S.fR.injective he2) (by simp)
              · exact absurd (S.fR.injective he2) (by simp)
              · exact absurd (S.fR.injective he2) (by simp)
              · exact absurd (S.fR.injective he2) (by simp)
              · have hj := S.fR.injective he2; simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hj; subst hj; simp
              · exfalso
                have hz2 := S.fR.injective he2
                simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hz2
                exact hex ⟨z.1, by rw [← hz2]; exact hz⟩
              · exact absurd (S.fR.injective he2) (by simp)
              · exact absurd (S.fR.injective he2) (by simp)
            exact (card_le_card hsub).trans (by simp)
    · have hsub : (S.G hk M X Y).filter (fun e => e.2 = v) = ∅ := by
        rw [filter_eq_empty_iff]
        intro e heG he2
        rcases hmemG e heG with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨z, _, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
        · exact hv ⟨Sum.inr (2, ⟨0, by omega⟩), he2⟩
        · exact hv ⟨Sum.inl (), he2⟩
        · exact hv ⟨Sum.inr (2, i), he2⟩
        · exact hv ⟨Sum.inr (2, ⟨i.val + 1, by omega⟩), he2⟩
        · exact hv ⟨Sum.inr (1, j), he2⟩
        · exact hv ⟨Sum.inr (1, ⟨j.val, by omega⟩), he2⟩
        · exact hv ⟨Sum.inr (0, i), he2⟩
        · exact hv ⟨Sum.inr (3, j), he2⟩
        · exact hv ⟨Sum.inr (3, z.2), he2⟩
        · exact hv ⟨Sum.inr (0, i), he2⟩
        · exact hv ⟨Sum.inr (1, j), he2⟩
      rw [hsub]; simp

end Setup

abbrev Tag (m : ℕ) := (Unit ⊕ (Fin 4 × Fin m)) ⊕ (Unit ⊕ (Fin 4 × Fin m))

def tagC (m : ℕ) (idx : Fin (2 + 8 * m)) : Tag m :=
  if h0 : idx.val = 0 then Sum.inl (Sum.inl ())
  else if h1 : idx.val = 1 then Sum.inr (Sum.inl ())
  else
    let q : Fin m := ⟨(idx.val - 2) / 8, by have := idx.isLt; omega⟩
    let r := (idx.val - 2) % 8
    if r = 0 then Sum.inl (Sum.inr (0, q))
    else if r = 1 then Sum.inr (Sum.inr (2, q))
    else if r = 2 then Sum.inl (Sum.inr (3, q))
    else if r = 3 then Sum.inr (Sum.inr (0, q))
    else if r = 4 then Sum.inl (Sum.inr (1, q))
    else if r = 5 then Sum.inr (Sum.inr (3, q))
    else if r = 6 then Sum.inl (Sum.inr (2, q))
    else Sum.inr (Sum.inr (1, q))

def untagC (m : ℕ) : Tag m → ℕ
  | Sum.inl (Sum.inl ()) => 0
  | Sum.inr (Sum.inl ()) => 1
  | Sum.inl (Sum.inr (0, q)) => 2 + 8 * q.val
  | Sum.inr (Sum.inr (2, q)) => 2 + 8 * q.val + 1
  | Sum.inl (Sum.inr (3, q)) => 2 + 8 * q.val + 2
  | Sum.inr (Sum.inr (0, q)) => 2 + 8 * q.val + 3
  | Sum.inl (Sum.inr (1, q)) => 2 + 8 * q.val + 4
  | Sum.inr (Sum.inr (3, q)) => 2 + 8 * q.val + 5
  | Sum.inl (Sum.inr (2, q)) => 2 + 8 * q.val + 6
  | Sum.inr (Sum.inr (1, q)) => 2 + 8 * q.val + 7

lemma untagC_lt (m : ℕ) (v : Tag m) : untagC m v < 2 + 8 * m := by
  rcases v with (u | ⟨r, q⟩) | (u | ⟨r, q⟩)
  · cases u; simp [untagC]
  · fin_cases r <;> simp [untagC] <;> omega
  · cases u; simp [untagC]; omega
  · fin_cases r <;> simp [untagC] <;> omega

lemma untagC_tagC (m : ℕ) (idx : Fin (2 + 8 * m)) : untagC m (tagC m idx) = idx.val := by
  dsimp [tagC]
  split_ifs with h0 h1 hr0 hr1 hr2 hr3 hr4 hr5 hr6
  · simp [untagC]; omega
  · simp [untagC]; omega
  all_goals
    have hlt : (idx.val - 2) % 8 < 8 := Nat.mod_lt _ (by decide)
    simp [untagC]
    omega

lemma tagC_untagC (m : ℕ) (v : Tag m) : tagC m ⟨untagC m v, untagC_lt m v⟩ = v := by
  rcases v with (u | ⟨r, q⟩) | (u | ⟨r, q⟩)
  · cases u; simp [untagC, tagC]
  · fin_cases r <;>
    · simp only [untagC]
      dsimp [tagC]
      split_ifs <;> first | (exfalso; omega) | (simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, true_and]; ext; dsimp; omega)
  · cases u; simp [untagC, tagC]
  · fin_cases r <;>
    · simp only [untagC]
      dsimp [tagC]
      split_ifs <;> first | (exfalso; omega) | (simp only [Sum.inr.injEq, Prod.mk.injEq, true_and]; ext; dsimp; omega)

lemma tagC_inj (m : ℕ) : Function.Injective (tagC m) := fun a b hab =>
  Fin.ext ((untagC_tagC m a).symm.trans ((congrArg (untagC m) hab).trans (untagC_tagC m b)))

lemma Setup.thin_aligned {n k : ℕ} (S : Setup n k) (hk : 0 < k) (hkn : 2048 * k ≤ n)
    (M : Finset (Fin (32 * k) × Fin (32 * k))) (hMdiag : ∀ z ∈ M, z.1 = z.2)
    (X Y : Finset (Fin (32 * k))) :
    thin (S.G hk M X Y) := by
  classical
  have hM : matching M := fun x hx y hy h => by
    have hx' := hMdiag x hx
    have hy' := hMdiag y hy
    rcases h with h1 | h2
    · exact Prod.ext h1 (hx'.symm.trans (h1.trans hy'))
    · exact Prod.ext (hx'.trans (h2.trans hy'.symm)) h2
  refine ⟨S.degree_bound hk M hM X Y, ?_⟩
  let placeC : Fin (2 + 8 * (32 * k)) ↪ (Fin n ⊕ Fin n) :=
    ⟨fun idx => Sum.map S.fL S.fR (tagC (32 * k) idx),
      (S.fL.injective.sumMap S.fR.injective).comp (tagC_inj (32 * k))⟩
  have hle : 2 + 8 * (32 * k) ≤ Fintype.card (Fin n ⊕ Fin n) := by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  obtain ⟨e, he⟩ := extendToEquiv hle placeC
  let f : (Fin n ⊕ Fin n) ≃ Fin (2 * n) :=
    e.symm.trans (Fin.castOrderIso (by rw [Fintype.card_sum, Fintype.card_fin]; ring)).toEquiv
  have hpos : ∀ v : Tag (32 * k), (f (Sum.map S.fL S.fR v)).val = untagC (32 * k) v := fun v => by
    let idx : Fin (2 + 8 * (32 * k)) := ⟨untagC (32 * k) v, untagC_lt (32 * k) v⟩
    have h1 : e ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hle⟩ = placeC idx := he idx
    have h2 : e.symm (placeC idx) = ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hle⟩ :=
      e.symm_apply_eq.mpr h1.symm
    have h3 : (f (placeC idx)).val = idx.val := by simp [f, h2]
    change (f (Sum.map S.fL S.fR (tagC (32 * k) idx))).val = idx.val at h3
    rw [tagC_untagC] at h3
    exact h3
  have h_s : (f (Sum.inl S.s)).val = 0 := by simpa [s, untagC] using hpos (Sum.inl (Sum.inl ()))
  have h_t : (f (Sum.inr S.t)).val = 1 := by simpa [t, untagC] using hpos (Sum.inr (Sum.inl ()))
  have h_ls1 : ∀ i, (f (Sum.inl (S.ls1 i))).val = 2 + 8 * i.val := fun i => by
    simpa [ls1, untagC] using hpos (Sum.inl (Sum.inr (0, i)))
  have h_spL : ∀ i, (f (Sum.inr (S.spL i))).val = 2 + 8 * i.val + 1 := fun i => by
    simpa [spL, untagC] using hpos (Sum.inr (Sum.inr (2, i)))
  have h_row : ∀ i, (f (Sum.inl (S.row i))).val = 2 + 8 * i.val + 2 := fun i => by
    simpa [row, untagC] using hpos (Sum.inl (Sum.inr (3, i)))
  have h_ls2 : ∀ i, (f (Sum.inr (S.ls2 i))).val = 2 + 8 * i.val + 3 := fun i => by
    simpa [ls2, untagC] using hpos (Sum.inr (Sum.inr (0, i)))
  have h_rs1 : ∀ i, (f (Sum.inl (S.rs1 i))).val = 2 + 8 * i.val + 4 := fun i => by
    simpa [rs1, untagC] using hpos (Sum.inl (Sum.inr (1, i)))
  have h_col : ∀ i, (f (Sum.inr (S.col i))).val = 2 + 8 * i.val + 5 := fun i => by
    simpa [col, untagC] using hpos (Sum.inr (Sum.inr (3, i)))
  have h_spR : ∀ i, (f (Sum.inl (S.spR i))).val = 2 + 8 * i.val + 6 := fun i => by
    simpa [spR, untagC] using hpos (Sum.inl (Sum.inr (2, i)))
  have h_rs2 : ∀ i, (f (Sum.inr (S.rs2 i))).val = 2 + 8 * i.val + 7 := fun i => by
    simpa [rs2, untagC] using hpos (Sum.inr (Sum.inr (1, i)))
  refine ⟨f, fun e he => ?_⟩
  unfold G H at he
  simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and] at he
  rcases he with ((((((((((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨z, hz, rfl⟩) | ⟨i, _, rfl⟩) | ⟨j, _, rfl⟩)
  · simp [h_s, h_spL, Nat.dist]
  · simp [h_spR, h_t, Nat.dist]
  · rw [h_ls1, h_spL]; unfold Nat.dist; omega
  · rw [h_ls1, h_spL]; dsimp; unfold Nat.dist; omega
  · rw [h_spR, h_rs2]; unfold Nat.dist; omega
  · rw [h_spR, h_rs2]; dsimp; unfold Nat.dist; omega
  · rw [h_row, h_ls2]; unfold Nat.dist; omega
  · rw [h_rs1, h_col]; unfold Nat.dist; omega
  · dsimp [site]; rw [hMdiag z hz]; rw [h_row, h_col]; unfold Nat.dist; omega
  · dsimp [leftSel]; rw [h_ls1, h_ls2]; unfold Nat.dist; omega
  · dsimp [rightSel]; rw [h_rs1, h_rs2]; unfold Nat.dist; omega

lemma idxOf_append_left {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ (L₁ L₂ : List α) (x : α), x ∈ L₁ → (L₁ ++ L₂).idxOf x = L₁.idxOf x
  | [], _, _, hx => by simp at hx
  | a :: t, L₂, x, hx => by
    by_cases hxa : x = a
    · subst hxa; simp
    · have hxt : x ∈ t := (List.mem_cons.mp hx).resolve_left hxa
      simp only [List.cons_append]
      rw [List.idxOf_cons_ne _ (Ne.symm hxa), List.idxOf_cons_ne _ (Ne.symm hxa)]
      exact congrArg Nat.succ (idxOf_append_left t L₂ x hxt)

lemma idxOf_append_right {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ (L₁ L₂ : List α) (x : α), x ∉ L₁ → (L₁ ++ L₂).idxOf x = L₁.length + L₂.idxOf x
  | [], _, _, _ => by simp
  | a :: t, L₂, x, hx => by
    have hxa : x ≠ a := fun h => hx (h ▸ List.mem_cons_self)
    have hxt : x ∉ t := fun h => hx (List.mem_cons_of_mem a h)
    simp only [List.cons_append, List.length_cons]
    rw [List.idxOf_cons_ne _ (Ne.symm hxa)]
    rw [idxOf_append_right t L₂ x hxt]
    omega

lemma idxOf_reverse {α : Type*} [BEq α] [LawfulBEq α] (L : List α) (hL : L.Nodup)
    (x : α) (hx : x ∈ L) : L.reverse.idxOf x = L.length - 1 - L.idxOf x := by
  have hlt : L.idxOf x < L.length := List.idxOf_lt_length_of_mem hx
  have hj : L.length - 1 - L.idxOf x < L.reverse.length := by rw [List.length_reverse]; omega
  have hget : L.reverse[L.length - 1 - L.idxOf x]'hj = x := by
    rw [List.getElem_reverse]
    have hidx : L.length - 1 - (L.length - 1 - L.idxOf x) = L.idxOf x := by omega
    simp_rw [hidx]
    exact List.getElem_idxOf hlt
  have hrev := List.Nodup.idxOf_getElem (List.nodup_reverse.mpr hL) (L.length - 1 - L.idxOf x) hj
  simpa [hget] using hrev

lemma dist_reverse {α : Type*} [BEq α] [LawfulBEq α] (L : List α) (hL : L.Nodup)
    (x y : α) (hx : x ∈ L) (hy : y ∈ L) :
    Nat.dist (L.reverse.idxOf x) (L.reverse.idxOf y) = Nat.dist (L.idxOf x) (L.idxOf y) := by
  rw [idxOf_reverse L hL x hx, idxOf_reverse L hL y hy]
  have hxlt : L.idxOf x < L.length := List.idxOf_lt_length_of_mem hx
  have hylt : L.idxOf y < L.length := List.idxOf_lt_length_of_mem hy
  unfold Nat.dist; omega

def interleave {α : Type*} : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => x :: y :: interleave xs ys

lemma interleave_perm {α : Type*} : ∀ (xs ys : List α), (interleave xs ys).Perm (xs ++ ys)
  | [], ys => List.Perm.refl _
  | x :: xs, [] => by simp [interleave]
  | x :: xs, y :: ys => by
    simp only [interleave, List.cons_append]
    exact ((interleave_perm xs ys).cons y).cons x |>.trans
      (List.Perm.cons x List.perm_middle.symm)

lemma interleave_nodup {α : Type*} {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hd : List.Disjoint xs ys) :
    (interleave xs ys).Nodup :=
  (interleave_perm xs ys).nodup_iff.mpr (List.nodup_append.mpr ⟨hx, hy, fun _ ha _ hb h => hd ha (h ▸ hb)⟩)

lemma interleave_head_left {α : Type*} [BEq α] [LawfulBEq α] (x : α) (xs ys : List α) :
    (interleave (x :: xs) ys).idxOf x = 0 := by
  cases ys <;> simp [interleave]

lemma interleave_head_right {α : Type*} [BEq α] [LawfulBEq α] (xs : List α) (y : α) (ys : List α)
    (hn : (interleave xs (y :: ys)).Nodup) :
    (interleave xs (y :: ys)).idxOf y ≤ 1 := by
  cases xs with
  | nil => simp [interleave]
  | cons x xs' =>
    simp only [interleave] at hn ⊢
    have hne : x ≠ y := by
      intro h; subst h
      simp [List.nodup_cons] at hn
    rw [List.idxOf_cons_ne _ hne]
    simp

lemma interleave_dist_left {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ (xs ys : List α), (interleave xs ys).Nodup →
      ∀ k (hk : k + 1 < xs.length),
      Nat.dist ((interleave xs ys).idxOf xs[k]) ((interleave xs ys).idxOf xs[k + 1]) ≤ 2
  | [], _, _, k, hk => by simp at hk
  | x :: xs', [], hn, k, hk => by
    simp only [interleave] at hn ⊢
    rw [List.Nodup.idxOf_getElem hn k (by omega), List.Nodup.idxOf_getElem hn (k + 1) hk]
    unfold Nat.dist; omega
  | x :: xs', y :: ys', hn, k, hk => by
    simp only [interleave] at hn
    have hnodup' : (interleave xs' ys').Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).2
    have hnotx : x ∉ interleave xs' ys' := fun h =>
      (List.nodup_cons.mp hn).1 (List.mem_cons_of_mem y h)
    have hnoty : y ∉ interleave xs' ys' := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
    cases k with
    | zero =>
      cases xs' with
      | nil => simp at hk
      | cons x1 xs'' =>
        have hx1_mem : x1 ∈ interleave (x1 :: xs'') ys' :=
          (interleave_perm (x1 :: xs'') ys').mem_iff.mpr (List.mem_append_left _ List.mem_cons_self)
        have h1x : x ≠ x1 := fun h => hnotx (h ▸ hx1_mem)
        have h1y : y ≠ x1 := fun h => hnoty (h ▸ hx1_mem)
        simp only [interleave, List.getElem_cons_zero, List.getElem_cons_succ]
        rw [List.idxOf_cons_self, List.idxOf_cons_ne _ h1x, List.idxOf_cons_ne _ h1y,
          interleave_head_left]
        unfold Nat.dist; omega
    | succ k' =>
      have hk1' : k' < xs'.length := by simp at hk; omega
      have hk2' : k' + 1 < xs'.length := by simp at hk; omega
      have hk1 : xs'[k'] ∈ interleave xs' ys' :=
        (interleave_perm xs' ys').mem_iff.mpr (List.mem_append_left _ (List.getElem_mem hk1'))
      have hk2 : xs'[k' + 1] ∈ interleave xs' ys' :=
        (interleave_perm xs' ys').mem_iff.mpr (List.mem_append_left _ (List.getElem_mem hk2'))
      have h1x : x ≠ xs'[k'] := fun h => hnotx (h ▸ hk1)
      have h1y : y ≠ xs'[k'] := fun h => hnoty (h ▸ hk1)
      have h2x : x ≠ xs'[k' + 1] := fun h => hnotx (h ▸ hk2)
      have h2y : y ≠ xs'[k' + 1] := fun h => hnoty (h ▸ hk2)
      simp only [interleave, List.getElem_cons_succ]
      rw [List.idxOf_cons_ne _ h1x, List.idxOf_cons_ne _ h1y,
        List.idxOf_cons_ne _ h2x, List.idxOf_cons_ne _ h2y]
      have ih := interleave_dist_left xs' ys' hnodup' k' hk2'
      unfold Nat.dist at ih ⊢; omega

lemma interleave_dist_right {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ (xs ys : List α), (interleave xs ys).Nodup →
      ∀ k (hk : k + 1 < ys.length),
      Nat.dist ((interleave xs ys).idxOf ys[k]) ((interleave xs ys).idxOf ys[k + 1]) ≤ 2
  | _, [], _, k, hk => by simp at hk
  | [], y :: ys', hn, k, hk => by
    simp only [interleave] at hn ⊢
    rw [List.Nodup.idxOf_getElem hn k (by omega), List.Nodup.idxOf_getElem hn (k + 1) hk]
    unfold Nat.dist; omega
  | x :: xs', y :: ys', hn, k, hk => by
    simp only [interleave] at hn
    have hnodup' : (interleave xs' ys').Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).2
    have hnotx : x ∉ interleave xs' ys' := fun h =>
      (List.nodup_cons.mp hn).1 (List.mem_cons_of_mem y h)
    have hnoty : y ∉ interleave xs' ys' := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
    have hxy : x ≠ y := fun h => (List.nodup_cons.mp hn).1 (h ▸ List.mem_cons_self)
    cases k with
    | zero =>
      cases ys' with
      | nil => simp at hk
      | cons y1 ys'' =>
        have hy1_mem : y1 ∈ interleave xs' (y1 :: ys'') :=
          (interleave_perm xs' (y1 :: ys'')).mem_iff.mpr (List.mem_append_right _ List.mem_cons_self)
        have h1x : x ≠ y1 := fun h => hnotx (h ▸ hy1_mem)
        have h1y : y ≠ y1 := fun h => hnoty (h ▸ hy1_mem)
        simp only [interleave, List.getElem_cons_zero, List.getElem_cons_succ]
        rw [List.idxOf_cons_ne _ hxy, List.idxOf_cons_self,
          List.idxOf_cons_ne _ h1x, List.idxOf_cons_ne _ h1y]
        have hhd := interleave_head_right xs' y1 ys'' hnodup'
        unfold Nat.dist; omega
    | succ k' =>
      have hk1' : k' < ys'.length := by simp at hk; omega
      have hk2' : k' + 1 < ys'.length := by simp at hk; omega
      have hk1 : ys'[k'] ∈ interleave xs' ys' :=
        (interleave_perm xs' ys').mem_iff.mpr (List.mem_append_right _ (List.getElem_mem hk1'))
      have hk2 : ys'[k' + 1] ∈ interleave xs' ys' :=
        (interleave_perm xs' ys').mem_iff.mpr (List.mem_append_right _ (List.getElem_mem hk2'))
      have h1x : x ≠ ys'[k'] := fun h => hnotx (h ▸ hk1)
      have h1y : y ≠ ys'[k'] := fun h => hnoty (h ▸ hk1)
      have h2x : x ≠ ys'[k' + 1] := fun h => hnotx (h ▸ hk2)
      have h2y : y ≠ ys'[k' + 1] := fun h => hnoty (h ▸ hk2)
      simp only [interleave, List.getElem_cons_succ]
      rw [List.idxOf_cons_ne _ h1x, List.idxOf_cons_ne _ h1y,
        List.idxOf_cons_ne _ h2x, List.idxOf_cons_ne _ h2y]
      have ih := interleave_dist_right xs' ys' hnodup' k' hk2'
      unfold Nat.dist at ih ⊢; omega

def foldPref {L : ℕ} (v : Fin (L + 1) → α) (p : Fin (L + 1)) : List α :=
  (List.finRange p.val).map (fun a => v ⟨a.val, by omega⟩)

def foldSuff {L : ℕ} (v : Fin (L + 1) → α) (p : Fin (L + 1)) : List α :=
  (List.finRange (L - p.val)).map (fun d => v ⟨p.val + 1 + d.val, by omega⟩)

def foldL {L : ℕ} (v : Fin (L + 1) → α) (p : Fin (L + 1)) : List α :=
  (interleave (foldPref v p).reverse (foldSuff v p)).reverse ++ [v p]

def foldR {L : ℕ} (v : Fin (L + 1) → α) (p : Fin (L + 1)) : List α :=
  [v p] ++ interleave (foldPref v p).reverse (foldSuff v p)

lemma foldPref_nodup {L : ℕ} {v : Fin (L + 1) → α} (hv : Function.Injective v)
    (p : Fin (L + 1)) : (foldPref v p).Nodup := by
  refine (List.nodup_finRange p.val).map ?_
  intro a b hab
  have := congrArg Fin.val (hv hab)
  exact Fin.ext (by simpa using this)

lemma foldSuff_nodup {L : ℕ} {v : Fin (L + 1) → α} (hv : Function.Injective v)
    (p : Fin (L + 1)) : (foldSuff v p).Nodup := by
  refine (List.nodup_finRange (L - p.val)).map ?_
  intro a b hab
  have := congrArg Fin.val (hv hab)
  exact Fin.ext (by dsimp at this; omega)

lemma foldPref_disjoint_foldSuff {L : ℕ} {v : Fin (L + 1) → α} (hv : Function.Injective v)
    (p : Fin (L + 1)) : List.Disjoint (foldPref v p).reverse (foldSuff v p) := by
  intro x hx1 hx2
  rw [List.mem_reverse] at hx1
  simp only [foldPref, foldSuff, List.mem_map, List.mem_finRange, true_and] at hx1 hx2
  obtain ⟨a, rfl⟩ := hx1
  obtain ⟨b, hb⟩ := hx2
  have := congrArg Fin.val (hv hb)
  dsimp at this
  omega

lemma vp_notMem_interleave {L : ℕ} {v : Fin (L + 1) → α} (hv : Function.Injective v)
    (p : Fin (L + 1)) : v p ∉ interleave (foldPref v p).reverse (foldSuff v p) := by
  intro h
  have h1 := (interleave_perm _ _).mem_iff.mp h
  rcases List.mem_append.mp h1 with hp | hs
  · rw [List.mem_reverse] at hp
    simp only [foldPref, List.mem_map, List.mem_finRange, true_and] at hp
    obtain ⟨a, ha⟩ := hp
    have := congrArg Fin.val (hv ha)
    dsimp at this; omega
  · simp only [foldSuff, List.mem_map, List.mem_finRange, true_and] at hs
    obtain ⟨b, hb⟩ := hs
    have := congrArg Fin.val (hv hb)
    dsimp at this; omega

lemma foldL_nodup {L : ℕ} {v : Fin (L + 1) → α} (hv : Function.Injective v)
    (p : Fin (L + 1)) : (foldL v p).Nodup := by
  have hint := interleave_nodup (List.nodup_reverse.mpr (foldPref_nodup hv p))
    (foldSuff_nodup hv p) (foldPref_disjoint_foldSuff hv p)
  have hrev : (interleave (foldPref v p).reverse (foldSuff v p)).reverse.Nodup :=
    List.nodup_reverse.mpr hint
  refine List.nodup_append.mpr ⟨hrev, List.nodup_singleton _, fun x hx1 y hx2 heq => ?_⟩
  subst heq
  rw [List.mem_singleton] at hx2; subst hx2
  rw [List.mem_reverse] at hx1
  exact vp_notMem_interleave hv p hx1

lemma foldR_nodup {L : ℕ} {v : Fin (L + 1) → α} (hv : Function.Injective v)
    (p : Fin (L + 1)) : (foldR v p).Nodup := by
  have hint := interleave_nodup (List.nodup_reverse.mpr (foldPref_nodup hv p))
    (foldSuff_nodup hv p) (foldPref_disjoint_foldSuff hv p)
  refine List.nodup_append.mpr ⟨List.nodup_singleton _, hint, fun x hx1 y hx2 heq => ?_⟩
  subst heq
  rw [List.mem_singleton] at hx1; subst hx1
  exact vp_notMem_interleave hv p hx2

lemma foldL_mem {L : ℕ} (v : Fin (L + 1) → α) (p a : Fin (L + 1)) :
    v a ∈ foldL v p := by
  by_cases h1 : a.val < p.val
  · apply List.mem_append_left
    rw [List.mem_reverse, (interleave_perm _ _).mem_iff]
    apply List.mem_append_left
    rw [List.mem_reverse]
    simp only [foldPref, List.mem_map, List.mem_finRange, true_and]
    exact ⟨⟨a.val, h1⟩, rfl⟩
  · by_cases h2 : a.val = p.val
    · have : a = p := Fin.ext h2
      subst this; simp [foldL]
    · apply List.mem_append_left
      rw [List.mem_reverse, (interleave_perm _ _).mem_iff]
      apply List.mem_append_right
      simp only [foldSuff, List.mem_map, List.mem_finRange, true_and]
      refine ⟨⟨a.val - (p.val + 1), by omega⟩, congrArg v (Fin.ext (by dsimp; omega))⟩

lemma foldR_mem {L : ℕ} (v : Fin (L + 1) → α) (p a : Fin (L + 1)) :
    v a ∈ foldR v p := by
  by_cases h1 : a.val < p.val
  · apply List.mem_append_right
    rw [(interleave_perm _ _).mem_iff]
    apply List.mem_append_left
    rw [List.mem_reverse]
    simp only [foldPref, List.mem_map, List.mem_finRange, true_and]
    exact ⟨⟨a.val, h1⟩, rfl⟩
  · by_cases h2 : a.val = p.val
    · have : a = p := Fin.ext h2
      subst this; simp [foldR]
    · apply List.mem_append_right
      rw [(interleave_perm _ _).mem_iff]
      apply List.mem_append_right
      simp only [foldSuff, List.mem_map, List.mem_finRange, true_and]
      refine ⟨⟨a.val - (p.val + 1), by omega⟩, congrArg v (Fin.ext (by dsimp; omega))⟩

lemma mem_foldL_iff {L : ℕ} (v : Fin (L + 1) → α) (p : Fin (L + 1)) (x : α) :
    x ∈ foldL v p ↔ ∃ a : Fin (L + 1), v a = x := by
  constructor
  · intro hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · rw [List.mem_reverse, (interleave_perm _ _).mem_iff] at hx1
      rcases List.mem_append.mp hx1 with hp | hs
      · rw [List.mem_reverse] at hp
        simp only [foldPref, List.mem_map, List.mem_finRange, true_and] at hp
        obtain ⟨a, rfl⟩ := hp; exact ⟨_, rfl⟩
      · simp only [foldSuff, List.mem_map, List.mem_finRange, true_and] at hs
        obtain ⟨d, rfl⟩ := hs; exact ⟨_, rfl⟩
    · rw [List.mem_singleton] at hx2; exact ⟨p, hx2.symm⟩
  · rintro ⟨a, rfl⟩; exact foldL_mem v p a

lemma mem_foldR_iff {L : ℕ} (v : Fin (L + 1) → α) (p : Fin (L + 1)) (x : α) :
    x ∈ foldR v p ↔ ∃ a : Fin (L + 1), v a = x := by
  constructor
  · intro hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · rw [List.mem_singleton] at hx1; exact ⟨p, hx1.symm⟩
    · rw [(interleave_perm _ _).mem_iff] at hx2
      rcases List.mem_append.mp hx2 with hp | hs
      · rw [List.mem_reverse] at hp
        simp only [foldPref, List.mem_map, List.mem_finRange, true_and] at hp
        obtain ⟨a, rfl⟩ := hp; exact ⟨_, rfl⟩
      · simp only [foldSuff, List.mem_map, List.mem_finRange, true_and] at hs
        obtain ⟨d, rfl⟩ := hs; exact ⟨_, rfl⟩
  · rintro ⟨a, rfl⟩; exact foldR_mem v p a

lemma foldL_idxOf_p {L : ℕ} [BEq α] [LawfulBEq α] {v : Fin (L + 1) → α} (hv : Function.Injective v)
    (p : Fin (L + 1)) : (foldL v p).idxOf (v p) = (foldL v p).length - 1 := by
  have hnot : v p ∉ (interleave (foldPref v p).reverse (foldSuff v p)).reverse := by
    rw [List.mem_reverse]; exact vp_notMem_interleave hv p
  unfold foldL
  rw [idxOf_append_right _ _ _ hnot]
  simp

lemma foldR_idxOf_p {L : ℕ} [BEq α] [LawfulBEq α] (v : Fin (L + 1) → α) (p : Fin (L + 1)) :
    (foldR v p).idxOf (v p) = 0 := by
  unfold foldR
  simp

lemma foldPref_rev_get {L : ℕ} (v : Fin (L + 1) → α) (p : Fin (L + 1))
    (a : ℕ) (ha : a < p.val) :
    ∃ h : p.val - 1 - a < (foldPref v p).reverse.length,
      (foldPref v p).reverse[p.val - 1 - a]'h = v ⟨a, by omega⟩ := by
  have hlen : (foldPref v p).length = p.val := by simp [foldPref]
  refine ⟨by rw [List.length_reverse, hlen]; omega, ?_⟩
  rw [List.getElem_reverse]
  simp [foldPref, show p.val - 1 - (p.val - 1 - a) = a by omega]

lemma foldSuff_get {L : ℕ} (v : Fin (L + 1) → α) (p : Fin (L + 1))
    (a : ℕ) (ha : p.val < a) (hal : a ≤ L) :
    ∃ h : a - (p.val + 1) < (foldSuff v p).length,
      (foldSuff v p)[a - (p.val + 1)]'h = v ⟨a, by omega⟩ := by
  have hlen : (foldSuff v p).length = L - p.val := by simp [foldSuff]
  refine ⟨by rw [hlen]; omega, ?_⟩
  simp [foldSuff]
  exact congrArg v (Fin.ext (by dsimp; omega))

lemma fold_interleave_adj {L : ℕ} [BEq α] [LawfulBEq α] {v : Fin (L + 1) → α} (hv : Function.Injective v)
    (p : Fin (L + 1)) (a : ℕ) (ha : a < L) (h2 : a + 1 ≠ p.val) (h3 : a ≠ p.val) :
    let mid := interleave (foldPref v p).reverse (foldSuff v p)
    Nat.dist (mid.idxOf (v ⟨a, by omega⟩)) (mid.idxOf (v ⟨a + 1, by omega⟩)) ≤ 2 := by
  intro mid
  have hnodup : mid.Nodup := interleave_nodup (List.nodup_reverse.mpr (foldPref_nodup hv p))
    (foldSuff_nodup hv p) (foldPref_disjoint_foldSuff hv p)
  by_cases h1 : a + 1 < p.val
  · obtain ⟨hk1, hget1⟩ := foldPref_rev_get v p (a + 1) h1
    obtain ⟨hk2, hget2⟩ := foldPref_rev_get v p a (by omega)
    have hidx : p.val - 1 - (a + 1) + 1 = p.val - 1 - a := by omega
    have hd := interleave_dist_left (foldPref v p).reverse (foldSuff v p) hnodup (p.val - 1 - (a + 1)) (by rw [hidx]; exact hk2)
    simp_rw [hidx, hget1, hget2] at hd
    rwa [Nat.dist_comm]
  · have hgt : p.val < a := by omega
    obtain ⟨hk1, hget1⟩ := foldSuff_get v p a hgt (by omega)
    obtain ⟨hk2, hget2⟩ := foldSuff_get v p (a + 1) (by omega) (by omega)
    have hidx : a - (p.val + 1) + 1 = a + 1 - (p.val + 1) := by omega
    have hd := interleave_dist_right (foldPref v p).reverse (foldSuff v p) hnodup (a - (p.val + 1)) (by rw [hidx]; exact hk2)
    simp_rw [hidx, hget1, hget2] at hd
    exact hd

lemma foldL_adj {L : ℕ} [BEq α] [LawfulBEq α] {v : Fin (L + 1) → α} (hv : Function.Injective v)
    (p : Fin (L + 1)) (a : ℕ) (ha : a < L) :
    Nat.dist ((foldL v p).idxOf (v ⟨a, by omega⟩)) ((foldL v p).idxOf (v ⟨a + 1, by omega⟩)) ≤ 2 := by
  let mid := interleave (foldPref v p).reverse (foldSuff v p)
  have hnodup : mid.Nodup := interleave_nodup (List.nodup_reverse.mpr (foldPref_nodup hv p))
    (foldSuff_nodup hv p) (foldPref_disjoint_foldSuff hv p)
  by_cases h2 : a + 1 = p.val
  · have hlen : 0 < (foldPref v p).reverse.length := by
      simp only [List.length_reverse, foldPref, List.length_map, List.length_finRange]; omega
    have heq0 : v ⟨a, by omega⟩ = (foldPref v p).reverse[0]'hlen := by
      obtain ⟨hk, hget⟩ := foldPref_rev_get v p a (by omega)
      have h0 : p.val - 1 - a = 0 := by omega
      simp_rw [h0] at hget
      exact hget.symm
    have hmid_mem : v ⟨a, by omega⟩ ∈ mid := by
      rw [(interleave_perm _ _).mem_iff]
      apply List.mem_append_left
      rw [heq0]; exact List.getElem_mem hlen
    have hidx_mid : mid.idxOf (v ⟨a, by omega⟩) = 0 := by
      rw [heq0]
      obtain ⟨x0, xs', hcons⟩ := List.exists_cons_of_length_pos hlen
      have hx0 : (foldPref v p).reverse[0]'hlen = x0 := by simp [hcons]
      rw [hx0]
      dsimp [mid]; rw [hcons]; exact interleave_head_left x0 xs' _
    have hrev_idx : (foldL v p).idxOf (v ⟨a, by omega⟩) = mid.length - 1 := by
      unfold foldL
      rw [idxOf_append_left _ _ _ (List.mem_reverse.mpr hmid_mem),
        idxOf_reverse _ hnodup _ hmid_mem, hidx_mid]
      omega
    have hpeq : (⟨a + 1, by omega⟩ : Fin (L + 1)) = p := Fin.ext h2
    rw [hpeq, foldL_idxOf_p hv p, hrev_idx]
    have hmlen : 0 < mid.length := List.length_pos_of_mem hmid_mem
    have hllen : (foldL v p).length = mid.length + 1 := by simp [foldL, mid]
    rw [hllen]
    unfold Nat.dist; omega
  · by_cases h3 : a = p.val
    · have hlen : 0 < (foldSuff v p).length := by
        simp only [foldSuff, List.length_map, List.length_finRange]; omega
      have heq0 : v ⟨a + 1, by omega⟩ = (foldSuff v p)[0]'hlen := by
        obtain ⟨hk, hget⟩ := foldSuff_get v p (a + 1) (by omega) (by omega)
        have h0 : a + 1 - (p.val + 1) = 0 := by omega
        simp_rw [h0] at hget
        exact hget.symm
      have hmid_mem : v ⟨a + 1, by omega⟩ ∈ mid := by
        rw [(interleave_perm _ _).mem_iff]
        apply List.mem_append_right
        rw [heq0]; exact List.getElem_mem hlen
      have hidx_mid : mid.idxOf (v ⟨a + 1, by omega⟩) ≤ 1 := by
        rw [heq0]
        obtain ⟨y0, ys', hcons⟩ := List.exists_cons_of_length_pos hlen
        have hy0 : (foldSuff v p)[0]'hlen = y0 := by simp [hcons]
        rw [hy0]
        dsimp [mid] at hnodup ⊢
        rw [hcons] at hnodup ⊢
        exact interleave_head_right _ y0 ys' hnodup
      have hrev_idx : (foldL v p).idxOf (v ⟨a + 1, by omega⟩) = mid.length - 1 - mid.idxOf (v ⟨a + 1, by omega⟩) := by
        unfold foldL
        rw [idxOf_append_left _ _ _ (List.mem_reverse.mpr hmid_mem),
          idxOf_reverse _ hnodup _ hmid_mem]
      have hpeq : (⟨a, by omega⟩ : Fin (L + 1)) = p := Fin.ext h3
      rw [hpeq, foldL_idxOf_p hv p, hrev_idx]
      have hmlen : 0 < mid.length := List.length_pos_of_mem hmid_mem
      have hllen : (foldL v p).length = mid.length + 1 := by simp [foldL, mid]
      rw [hllen]
      unfold Nat.dist; omega
    · have hmem_of_ne : ∀ b : Fin (L + 1), b ≠ p → v b ∈ mid.reverse := by
        intro b hb
        have hm := foldL_mem v p b
        rcases List.mem_append.mp hm with h | h
        · exact h
        · rw [List.mem_singleton] at h; exact absurd (hv h) hb
      have hb1 : (⟨a, by omega⟩ : Fin (L + 1)) ≠ p := fun h => h3 (congrArg Fin.val h)
      have hb2 : (⟨a + 1, by omega⟩ : Fin (L + 1)) ≠ p := fun h => h2 (congrArg Fin.val h)
      have hm1 := hmem_of_ne ⟨a, by omega⟩ hb1
      have hm2 := hmem_of_ne ⟨a + 1, by omega⟩ hb2
      have hmid := fold_interleave_adj hv p a ha h2 h3
      unfold foldL
      rw [idxOf_append_left _ _ _ hm1, idxOf_append_left _ _ _ hm2,
        dist_reverse _ hnodup _ _ (List.mem_reverse.mp hm1) (List.mem_reverse.mp hm2)]
      exact hmid

lemma foldR_adj {L : ℕ} [BEq α] [LawfulBEq α] {v : Fin (L + 1) → α} (hv : Function.Injective v)
    (p : Fin (L + 1)) (a : ℕ) (ha : a < L) :
    Nat.dist ((foldR v p).idxOf (v ⟨a, by omega⟩)) ((foldR v p).idxOf (v ⟨a + 1, by omega⟩)) ≤ 2 := by
  let mid := interleave (foldPref v p).reverse (foldSuff v p)
  have hnodup : mid.Nodup := interleave_nodup (List.nodup_reverse.mpr (foldPref_nodup hv p))
    (foldSuff_nodup hv p) (foldPref_disjoint_foldSuff hv p)
  have hnot_sing : ∀ x : α, x ∈ mid → x ∉ [v p] := fun x hx1 hx2 => by
    rw [List.mem_singleton] at hx2; subst hx2; exact vp_notMem_interleave hv p hx1
  by_cases h2 : a + 1 = p.val
  · have hlen : 0 < (foldPref v p).reverse.length := by
      simp only [List.length_reverse, foldPref, List.length_map, List.length_finRange]; omega
    have heq0 : v ⟨a, by omega⟩ = (foldPref v p).reverse[0]'hlen := by
      obtain ⟨hk, hget⟩ := foldPref_rev_get v p a (by omega)
      have h0 : p.val - 1 - a = 0 := by omega
      simp_rw [h0] at hget
      exact hget.symm
    have hmid_mem : v ⟨a, by omega⟩ ∈ mid := by
      rw [(interleave_perm _ _).mem_iff]
      apply List.mem_append_left
      rw [heq0]; exact List.getElem_mem hlen
    have hidx_mid : mid.idxOf (v ⟨a, by omega⟩) = 0 := by
      rw [heq0]
      obtain ⟨x0, xs', hcons⟩ := List.exists_cons_of_length_pos hlen
      have hx0 : (foldPref v p).reverse[0]'hlen = x0 := by simp [hcons]
      rw [hx0]
      dsimp [mid]; rw [hcons]; exact interleave_head_left x0 xs' _
    have hr_idx : (foldR v p).idxOf (v ⟨a, by omega⟩) = 1 := by
      unfold foldR
      rw [idxOf_append_right _ _ _ (hnot_sing _ hmid_mem), hidx_mid]
      simp
    have hpeq : (⟨a + 1, by omega⟩ : Fin (L + 1)) = p := Fin.ext h2
    rw [hpeq, foldR_idxOf_p v p, hr_idx]
    unfold Nat.dist; omega
  · by_cases h3 : a = p.val
    · have hlen : 0 < (foldSuff v p).length := by
        simp only [foldSuff, List.length_map, List.length_finRange]; omega
      have heq0 : v ⟨a + 1, by omega⟩ = (foldSuff v p)[0]'hlen := by
        obtain ⟨hk, hget⟩ := foldSuff_get v p (a + 1) (by omega) (by omega)
        have h0 : a + 1 - (p.val + 1) = 0 := by omega
        simp_rw [h0] at hget
        exact hget.symm
      have hmid_mem : v ⟨a + 1, by omega⟩ ∈ mid := by
        rw [(interleave_perm _ _).mem_iff]
        apply List.mem_append_right
        rw [heq0]; exact List.getElem_mem hlen
      have hidx_mid : mid.idxOf (v ⟨a + 1, by omega⟩) ≤ 1 := by
        rw [heq0]
        obtain ⟨y0, ys', hcons⟩ := List.exists_cons_of_length_pos hlen
        have hy0 : (foldSuff v p)[0]'hlen = y0 := by simp [hcons]
        rw [hy0]
        have hnodup' : (interleave (foldPref v p).reverse (y0 :: ys')).Nodup := by
          change mid.Nodup at hnodup; dsimp only [mid] at hnodup; rwa [hcons] at hnodup
        have hres := interleave_head_right _ y0 ys' hnodup'
        rwa [← hcons] at hres
      have hr_idx : (foldR v p).idxOf (v ⟨a + 1, by omega⟩) = 1 + mid.idxOf (v ⟨a + 1, by omega⟩) := by
        unfold foldR
        rw [idxOf_append_right _ _ _ (hnot_sing _ hmid_mem)]
        simp [mid]
      have hpeq : (⟨a, by omega⟩ : Fin (L + 1)) = p := Fin.ext h3
      rw [hpeq, foldR_idxOf_p v p, hr_idx]
      unfold Nat.dist; omega
    · have hmem_of_ne : ∀ b : Fin (L + 1), b ≠ p → v b ∈ mid := by
        intro b hb
        have hm := foldR_mem v p b
        rcases List.mem_append.mp hm with h | h
        · rw [List.mem_singleton] at h; exact absurd (hv h) hb
        · exact h
      have hb1 : (⟨a, by omega⟩ : Fin (L + 1)) ≠ p := fun h => h3 (congrArg Fin.val h)
      have hb2 : (⟨a + 1, by omega⟩ : Fin (L + 1)) ≠ p := fun h => h2 (congrArg Fin.val h)
      have hm1 := hmem_of_ne ⟨a, by omega⟩ hb1
      have hm2 := hmem_of_ne ⟨a + 1, by omega⟩ hb2
      have hmid := fold_interleave_adj hv p a ha h2 h3
      unfold foldR
      rw [idxOf_append_right _ _ _ (hnot_sing _ hm1), idxOf_append_right _ _ _ (hnot_sing _ hm2)]
      simp only [List.length_singleton]
      unfold Nat.dist at hmid ⊢; omega

lemma dist_flatten {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ (blocks : List (List α)) (b : List α),
    blocks.flatten.Nodup → b ∈ blocks → b.length ≤ 4 →
    ∀ x ∈ b, ∀ y ∈ b, Nat.dist (blocks.flatten.idxOf x) (blocks.flatten.idxOf y) ≤ 3
  | [], _, _, hb, _, _, _, _, _ => by simp at hb
  | b0 :: bs, b, hn, hb, hlen, x, hx, y, hy => by
    simp only [List.flatten_cons] at hn ⊢
    rcases List.mem_cons.mp hb with rfl | hbs
    · rw [idxOf_append_left b bs.flatten x hx, idxOf_append_left b bs.flatten y hy]
      have h1 : b.idxOf x < b.length := List.idxOf_lt_length_of_mem hx
      have h2 : b.idxOf y < b.length := List.idxOf_lt_length_of_mem hy
      unfold Nat.dist; omega
    · have hnd : bs.flatten.Nodup := (List.nodup_append.mp hn).2.1
      have hdisj : ∀ z ∈ b0, ∀ w ∈ bs.flatten, z ≠ w := (List.nodup_append.mp hn).2.2
      have hxb : x ∈ bs.flatten := List.mem_flatten.mpr ⟨b, hbs, hx⟩
      have hyb : y ∈ bs.flatten := List.mem_flatten.mpr ⟨b, hbs, hy⟩
      have hx0 : x ∉ b0 := fun h => hdisj x h x hxb rfl
      have hy0 : y ∉ b0 := fun h => hdisj y h y hyb rfl
      rw [idxOf_append_right b0 bs.flatten x hx0, idxOf_append_right b0 bs.flatten y hy0]
      have ih := dist_flatten bs b hnd hbs hlen x hx y hy
      unfold Nat.dist at ih ⊢; omega

lemma pairwise_filterMap {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    (f : α → Option β)
    (h : ∀ a₁ a₂ b₁ b₂, R a₁ a₂ → f a₁ = some b₁ → f a₂ = some b₂ → S b₁ b₂) :
    ∀ {l : List α}, l.Pairwise R → (l.filterMap f).Pairwise S
  | [], _ => List.Pairwise.nil
  | a :: as, List.Pairwise.cons ha hpw => by
    cases hf : f a with
    | none => simpa [List.filterMap_cons, hf] using pairwise_filterMap f h hpw
    | some b =>
      simp only [List.filterMap_cons, hf, List.pairwise_cons]
      refine ⟨fun b' hb' => ?_, pairwise_filterMap f h hpw⟩
      obtain ⟨a', ha', hf'⟩ := List.mem_filterMap.mp hb'
      exact h a a' b b' (ha a' ha') hf hf'

def spineLV (m : ℕ) (a : Fin (2 * m + 1)) : Tag m :=
  if h0 : a.val = 0 then Sum.inl (Sum.inl ())
  else if h1 : a.val % 2 = 1 then Sum.inr (Sum.inr (2, ⟨(a.val - 1) / 2, by have := a.isLt; omega⟩))
  else Sum.inl (Sum.inr (0, ⟨(a.val - 2) / 2, by have := a.isLt; omega⟩))

def spineRV (m : ℕ) (a : Fin (2 * m + 1)) : Tag m :=
  if h0 : a.val = 0 then Sum.inr (Sum.inl ())
  else if h1 : a.val % 2 = 1 then Sum.inl (Sum.inr (2, ⟨(a.val - 1) / 2, by have := a.isLt; omega⟩))
  else Sum.inr (Sum.inr (1, ⟨(a.val - 2) / 2, by have := a.isLt; omega⟩))

lemma spineLV_inj (m : ℕ) : Function.Injective (spineLV m) := by
  intro a b hab
  dsimp [spineLV] at hab
  split_ifs at hab <;> simp at hab
  all_goals exact Fin.ext (by omega)

lemma spineRV_inj (m : ℕ) : Function.Injective (spineRV m) := by
  intro a b hab
  dsimp [spineRV] at hab
  split_ifs at hab <;> simp at hab
  all_goals exact Fin.ext (by omega)

lemma spineLV_zero (m : ℕ) (hm : 0 < m) :
    spineLV m ⟨0, by omega⟩ = Sum.inl (Sum.inl ()) := by
  simp [spineLV]

lemma spineLV_odd (m : ℕ) (p : Fin m) :
    spineLV m ⟨2 * p.val + 1, by omega⟩ = Sum.inr (Sum.inr (2, p)) := by
  have := p.isLt
  dsimp [spineLV]
  split_ifs <;> first | (exfalso; omega) | (simp only [Sum.inr.injEq, Prod.mk.injEq, true_and]; ext; dsimp; omega)

lemma spineLV_even (m : ℕ) (p : Fin m) :
    spineLV m ⟨2 * p.val + 2, by omega⟩ = Sum.inl (Sum.inr (0, p)) := by
  have := p.isLt
  dsimp [spineLV]
  split_ifs <;> first | (exfalso; omega) | (simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, true_and]; ext; dsimp; omega)

lemma spineRV_zero (m : ℕ) (hm : 0 < m) :
    spineRV m ⟨0, by omega⟩ = Sum.inr (Sum.inl ()) := by
  simp [spineRV]

lemma spineRV_odd (m : ℕ) (q : Fin m) :
    spineRV m ⟨2 * q.val + 1, by omega⟩ = Sum.inl (Sum.inr (2, q)) := by
  have := q.isLt
  dsimp [spineRV]
  split_ifs <;> first | (exfalso; omega) | (simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, true_and]; ext; dsimp; omega)

lemma spineRV_even (m : ℕ) (q : Fin m) :
    spineRV m ⟨2 * q.val + 2, by omega⟩ = Sum.inr (Sum.inr (1, q)) := by
  have := q.isLt
  dsimp [spineRV]
  split_ifs <;> first | (exfalso; omega) | (simp only [Sum.inr.injEq, Prod.mk.injEq, true_and]; ext; dsimp; omega)

lemma dist_add_left (k x y : ℕ) : Nat.dist (k + x) (k + y) = Nat.dist x y := by
  unfold Nat.dist; omega

lemma dist_in_interval {a len x y : ℕ} (hlen : len ≤ 8)
    (hx : a ≤ x ∧ x < a + len) (hy : a ≤ y ∧ y < a + len) : Nat.dist x y ≤ 32 := by
  unfold Nat.dist; omega

lemma dist_in_offset {off x y : ℕ} (h : Nat.dist x y ≤ 3) :
    Nat.dist (off + x) (off + y) ≤ 32 := by
  unfold Nat.dist at h ⊢; omega

lemma dist_flatten_offset {α : Type*} [BEq α] [LawfulBEq α]
    (off : ℕ) (blocks : List (List α)) (b : List α)
    (hn : blocks.flatten.Nodup) (hb : b ∈ blocks) (hlen : b.length ≤ 4)
    (x : α) (hx : x ∈ b) (y : α) (hy : y ∈ b) :
    Nat.dist (off + blocks.flatten.idxOf x) (off + blocks.flatten.idxOf y) ≤ 32 :=
  dist_in_offset (dist_flatten blocks b hn hb hlen x hx y hy)

lemma dist_left_edge {flen mlen x y : ℕ} (hx : 0 < flen) (hml : mlen ≤ 8)
    (hy : flen ≤ y ∧ y < flen + mlen) (heq : x = flen - 1) : Nat.dist x y ≤ 32 := by
  unfold Nat.dist; omega

lemma dist_right_edge {flen mlen x y : ℕ} (hml : mlen ≤ 8)
    (hx : flen ≤ x ∧ x < flen + mlen) (hy : y = flen + mlen + 0) : Nat.dist x y ≤ 32 := by
  unfold Nat.dist; omega

lemma Setup.thin_singleton {n k : ℕ} (S : Setup n k) (hk : 0 < k) (hkn : 2048 * k ≤ n)
    (M : Finset (Fin (32 * k) × Fin (32 * k))) (hM : matching M)
    (i j : Fin (32 * k)) :
    thin (S.G hk M {i} {j}) := by
  classical
  refine ⟨S.degree_bound hk M hM {i} {j}, ?_⟩
  let m := 32 * k
  have hm : 0 < m := by omega
  let pL : Fin (2 * m + 1) := ⟨2 * i.val + 2, by omega⟩
  let pR : Fin (2 * m + 1) := ⟨2 * j.val + 2, by omega⟩
  let foldedL := foldL (spineLV m) pL
  let foldedR := foldR (spineRV m) pR
  let midL : List (Fin m) := (List.finRange m).filter (fun p => decide (p = i ∨ (p, j) ∈ M))
  let midR : List (Fin m) := (List.finRange m).filter (fun q => decide (q = j ∨ (i, q) ∈ M))
  have h_midL_mem : ∀ p, p ∈ midL ↔ p = i ∨ (p, j) ∈ M := fun p => by simp [midL]
  have h_midR_mem : ∀ q, q ∈ midR ↔ q = j ∨ (i, q) ∈ M := fun q => by simp [midR]
  have h_midL_nodup : midL.Nodup := List.Nodup.filter _ (List.nodup_finRange m)
  have h_midR_nodup : midR.Nodup := List.Nodup.filter _ (List.nodup_finRange m)
  have h_midL_len : midL.length ≤ 2 := by
    have hcard : midL.length = (univ.filter (fun p => p = i ∨ (p, j) ∈ M)).card := by
      rw [← List.toFinset_card_of_nodup h_midL_nodup]
      congr 1; ext p; simp [midL]
    rw [hcard]
    by_cases hex : ∃ p0, (p0, j) ∈ M
    · obtain ⟨p0, hp0⟩ := hex
      have hsub : univ.filter (fun p => p = i ∨ (p, j) ∈ M) ⊆ {i, p0} := by
        intro p hp
        rcases (mem_filter.mp hp).2 with rfl | hpM
        · exact mem_insert_self _ _
        · have heq := hM (p, j) hpM (p0, j) hp0 (Or.inr rfl)
          have hpf : p = p0 := congrArg Prod.fst heq
          rw [hpf]; simp
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
    · have hsub : univ.filter (fun p => p = i ∨ (p, j) ∈ M) ⊆ {i} := by
        intro p hp
        rcases (mem_filter.mp hp).2 with rfl | hpM
        · exact mem_singleton_self _
        · exact absurd ⟨p, hpM⟩ hex
      exact (card_le_card hsub).trans (by simp)
  have h_midR_len : midR.length ≤ 2 := by
    have hcard : midR.length = (univ.filter (fun q => q = j ∨ (i, q) ∈ M)).card := by
      rw [← List.toFinset_card_of_nodup h_midR_nodup]
      congr 1; ext q; simp [midR]
    rw [hcard]
    by_cases hex : ∃ q0, (i, q0) ∈ M
    · obtain ⟨q0, hq0⟩ := hex
      have hsub : univ.filter (fun q => q = j ∨ (i, q) ∈ M) ⊆ {j, q0} := by
        intro q hq
        rcases (mem_filter.mp hq).2 with rfl | hqM
        · exact mem_insert_self _ _
        · have heq := hM (i, q) hqM (i, q0) hq0 (Or.inl rfl)
          have hqf : q = q0 := congrArg Prod.snd heq
          rw [hqf]; simp
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
    · have hsub : univ.filter (fun q => q = j ∨ (i, q) ∈ M) ⊆ {j} := by
        intro q hq
        rcases (mem_filter.mp hq).2 with rfl | hqM
        · exact mem_singleton_self _
        · exact absurd ⟨q, hqM⟩ hex
      exact (card_le_card hsub).trans (by simp)
  let mkL : Fin m → List (Tag m) := fun p => [Sum.inr (Sum.inr (0, p)), Sum.inl (Sum.inr (3, p))]
  let mkR : Fin m → List (Tag m) := fun q => [Sum.inl (Sum.inr (1, q)), Sum.inr (Sum.inr (3, q))]
  let middle : List (Tag m) := midL.flatMap mkL ++ midR.flatMap mkR
  have h_mid_len : middle.length ≤ 8 := by
    have h1 : (midL.flatMap mkL).length = 2 * midL.length := by
      induction midL with
      | nil => simp
      | cons a t ih => simp [mkL, ih]; omega
    have h2 : (midR.flatMap mkR).length = 2 * midR.length := by
      induction midR with
      | nil => simp
      | cons a t ih => simp [mkR, ih]; omega
    simp only [middle, List.length_append]
    omega
  have h_mid_nodup : middle.Nodup := by
    have hn1 : (midL.flatMap mkL).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun p _ => by simp [mkL], ?_⟩
      refine h_midL_nodup.imp (fun {a b} hab x hx1 hx2 => ?_)
      simp only [mkL, List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> simp at h <;> exact hab h
    have hn2 : (midR.flatMap mkR).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun q _ => by simp [mkR], ?_⟩
      refine h_midR_nodup.imp (fun {a b} hab x hx1 hx2 => ?_)
      simp only [mkR, List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> simp at h <;> exact hab h
    refine List.nodup_append.mpr ⟨hn1, hn2, fun x hx1 y hx2 heq => ?_⟩
    subst heq
    simp only [List.mem_flatMap, mkL, mkR, List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
    obtain ⟨p, _, hp⟩ := hx1
    obtain ⟨q, _, hq⟩ := hx2
    rcases hp with rfl | rfl <;> rcases hq with h | h <;> simp at h
  have h_match_mid : ∀ p q, (p, q) ∈ M → (p ∈ midL ↔ q ∈ midR) := fun p q hpq => by
    rw [h_midL_mem, h_midR_mem]
    constructor
    · rintro (rfl | hpj)
      · exact Or.inr hpq
      · exact Or.inl (congrArg Prod.snd (hM (p, q) hpq (p, j) hpj (Or.inl rfl)))
    · rintro (rfl | hiq)
      · exact Or.inr hpq
      · exact Or.inl (congrArg Prod.fst (hM (p, q) hpq (i, q) hiq (Or.inr rfl)))
  let unmM : List (List (Tag m)) := (List.finRange m).filterMap fun p =>
    if h : p ∉ midL ∧ ∃ q, (p, q) ∈ M then
      some [Sum.inr (Sum.inr (0, p)), Sum.inl (Sum.inr (3, p)),
        Sum.inr (Sum.inr (3, h.2.choose)), Sum.inl (Sum.inr (1, h.2.choose))]
    else none
  let unmL : List (List (Tag m)) := (List.finRange m).filterMap fun p =>
    if p ∉ midL ∧ ¬ ∃ q, (p, q) ∈ M then
      some [Sum.inr (Sum.inr (0, p)), Sum.inl (Sum.inr (3, p))]
    else none
  let unmR : List (List (Tag m)) := (List.finRange m).filterMap fun q =>
    if q ∉ midR ∧ ¬ ∃ p, (p, q) ∈ M then
      some [Sum.inl (Sum.inr (1, q)), Sum.inr (Sum.inr (3, q))]
    else none
  let blocks : List (List (Tag m)) := unmM ++ unmL ++ unmR
  let comps : List (Tag m) := blocks.flatten
  have h_blk_len : ∀ b ∈ blocks, b.length ≤ 4 := fun b hb => by
    simp only [blocks, List.mem_append] at hb
    rcases hb with (hb | hb) | hb
    · simp only [unmM, List.mem_filterMap, List.mem_finRange, true_and] at hb
      obtain ⟨p, hp⟩ := hb; split_ifs at hp; cases hp; simp
    · simp only [unmL, List.mem_filterMap, List.mem_finRange, true_and] at hb
      obtain ⟨p, hp⟩ := hb; split_ifs at hp; cases hp; simp
    · simp only [unmR, List.mem_filterMap, List.mem_finRange, true_and] at hb
      obtain ⟨q, hq⟩ := hb; split_ifs at hq; cases hq; simp
  have h_comps_nodup : comps.Nodup := by
    rw [List.nodup_flatten]
    constructor
    · intro b hb
      simp only [blocks, List.mem_append] at hb
      rcases hb with (hb | hb) | hb
      · simp only [unmM, List.mem_filterMap, List.mem_finRange, true_and] at hb
        obtain ⟨p, hp⟩ := hb; split_ifs at hp; cases hp; simp
      · simp only [unmL, List.mem_filterMap, List.mem_finRange, true_and] at hb
        obtain ⟨p, hp⟩ := hb; split_ifs at hp; cases hp; simp
      · simp only [unmR, List.mem_filterMap, List.mem_finRange, true_and] at hb
        obtain ⟨q, hq⟩ := hb; split_ifs at hq; cases hq; simp
    · have hM_pw : unmM.Pairwise List.Disjoint := by
        refine pairwise_filterMap _ (fun p₁ p₂ b₁ b₂ hne hb₁ hb₂ => ?_) (List.nodup_finRange m)
        split_ifs at hb₁ with h1; split_ifs at hb₂ with h2
        cases hb₁; cases hb₂
        intro x hx1 hx2
        have hqne : h1.2.choose ≠ h2.2.choose := fun h => hne (congrArg Prod.fst
          (hM (p₁, h1.2.choose) h1.2.choose_spec (p₂, h2.2.choose) h2.2.choose_spec (Or.inr h)))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
        rcases hx1 with rfl | rfl | rfl | rfl <;> rcases hx2 with h | h | h | h <;> simp at h
        · exact hne h
        · exact hne h
        · exact hqne h
        · exact hqne h
      have hL_pw : unmL.Pairwise List.Disjoint := by
        refine pairwise_filterMap _ (fun p₁ p₂ b₁ b₂ hne hb₁ hb₂ => ?_) (List.nodup_finRange m)
        split_ifs at hb₁; split_ifs at hb₂
        cases hb₁; cases hb₂
        intro x hx1 hx2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> simp at h <;> exact hne h
      have hR_pw : unmR.Pairwise List.Disjoint := by
        refine pairwise_filterMap _ (fun q₁ q₂ b₁ b₂ hne hb₁ hb₂ => ?_) (List.nodup_finRange m)
        split_ifs at hb₁; split_ifs at hb₂
        cases hb₁; cases hb₂
        intro x hx1 hx2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> simp at h <;> exact hne h
      have hML : ∀ b₁ ∈ unmM, ∀ b₂ ∈ unmL, List.Disjoint b₁ b₂ := by
        intro b₁ hb₁ b₂ hb₂ x hx1 hx2
        simp only [unmM, List.mem_filterMap, List.mem_finRange, true_and] at hb₁
        simp only [unmL, List.mem_filterMap, List.mem_finRange, true_and] at hb₂
        obtain ⟨p₁, hp₁⟩ := hb₁; split_ifs at hp₁ with h1; cases hp₁
        obtain ⟨p₂, hp₂⟩ := hb₂; split_ifs at hp₂ with h2; cases hp₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
        rcases hx1 with rfl | rfl | rfl | rfl <;> rcases hx2 with h | h <;> simp at h <;>
          (subst h; exact h2.2 h1.2)
      have hMR : ∀ b₁ ∈ unmM, ∀ b₂ ∈ unmR, List.Disjoint b₁ b₂ := by
        intro b₁ hb₁ b₂ hb₂ x hx1 hx2
        simp only [unmM, List.mem_filterMap, List.mem_finRange, true_and] at hb₁
        simp only [unmR, List.mem_filterMap, List.mem_finRange, true_and] at hb₂
        obtain ⟨p₁, hp₁⟩ := hb₁; split_ifs at hp₁ with h1; cases hp₁
        obtain ⟨q₂, hq₂⟩ := hb₂; split_ifs at hq₂ with h2; cases hq₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
        rcases hx1 with rfl | rfl | rfl | rfl <;> rcases hx2 with h | h <;> simp at h <;>
          (subst h; exact h2.2 ⟨p₁, h1.2.choose_spec⟩)
      have hLR : ∀ b₁ ∈ unmL, ∀ b₂ ∈ unmR, List.Disjoint b₁ b₂ := by
        intro b₁ hb₁ b₂ hb₂ x hx1 hx2
        simp only [unmL, List.mem_filterMap, List.mem_finRange, true_and] at hb₁
        simp only [unmR, List.mem_filterMap, List.mem_finRange, true_and] at hb₂
        obtain ⟨p₁, hp₁⟩ := hb₁; split_ifs at hp₁; cases hp₁
        obtain ⟨q₂, hq₂⟩ := hb₂; split_ifs at hq₂; cases hq₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> simp at h
      exact (List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨hM_pw, hL_pw, hML⟩, hR_pw,
        fun b₁ hb₁ b₂ hb₂ => (List.mem_append.mp hb₁).elim (fun h => hMR b₁ h b₂ hb₂) (fun h => hLR b₁ h b₂ hb₂)⟩)
  have h_mid_disj_comps : List.Disjoint middle comps := by
    intro x hx1 hx2
    simp only [comps, List.mem_flatten, blocks, List.mem_append] at hx2
    obtain ⟨b, hb, hxb⟩ := hx2
    simp only [middle, List.mem_append, List.mem_flatMap, mkL, mkR, List.mem_cons, List.not_mem_nil, or_false] at hx1
    rcases hb with (hb | hb) | hb
    · simp only [unmM, List.mem_filterMap, List.mem_finRange, true_and] at hb
      obtain ⟨p, hp⟩ := hb; split_ifs at hp with h; cases hp
      have hq_not : h.2.choose ∉ midR := fun hqm => h.1 ((h_match_mid p h.2.choose h.2.choose_spec).mpr hqm)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxb
      rcases hx1 with ⟨p', hp', hxp⟩ | ⟨q', hq', hxq⟩
      · rcases hxp with rfl | rfl <;> rcases hxb with h' | h' | h' | h' <;> simp at h' <;>
          (subst h'; exact h.1 hp')
      · rcases hxq with rfl | rfl <;> rcases hxb with h' | h' | h' | h' <;> simp at h' <;>
          (subst h'; exact hq_not hq')
    · simp only [unmL, List.mem_filterMap, List.mem_finRange, true_and] at hb
      obtain ⟨p, hp⟩ := hb; split_ifs at hp with h; cases hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxb
      rcases hx1 with ⟨p', hp', hxp⟩ | ⟨q', hq', hxq⟩
      · rcases hxp with rfl | rfl <;> rcases hxb with h' | h' <;> simp at h' <;>
          (subst h'; exact h.1 hp')
      · rcases hxq with rfl | rfl <;> rcases hxb with h' | h' <;> simp at h'
    · simp only [unmR, List.mem_filterMap, List.mem_finRange, true_and] at hb
      obtain ⟨q, hq⟩ := hb; split_ifs at hq with h; cases hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxb
      rcases hx1 with ⟨p', hp', hxp⟩ | ⟨q', hq', hxq⟩
      · rcases hxp with rfl | rfl <;> rcases hxb with h' | h' <;> simp at h'
      · rcases hxq with rfl | rfl <;> rcases hxb with h' | h' <;> simp at h' <;>
          (subst h'; exact h.1 hq')
  let isLSpine : Tag m → Prop
    | Sum.inl (Sum.inl ()) => True
    | Sum.inr (Sum.inr (2, _)) => True
    | Sum.inl (Sum.inr (0, _)) => True
    | _ => False
  let isRSpine : Tag m → Prop
    | Sum.inr (Sum.inl ()) => True
    | Sum.inl (Sum.inr (2, _)) => True
    | Sum.inr (Sum.inr (1, _)) => True
    | _ => False
  let isData : Tag m → Prop
    | Sum.inr (Sum.inr (0, _)) => True
    | Sum.inl (Sum.inr (3, _)) => True
    | Sum.inl (Sum.inr (1, _)) => True
    | Sum.inr (Sum.inr (3, _)) => True
    | _ => False
  have h_fL_sp : ∀ x ∈ foldedL, isLSpine x := fun x hx => by
    obtain ⟨a, rfl⟩ := (mem_foldL_iff (spineLV m) pL x).mp hx
    dsimp [spineLV]; split_ifs <;> simp [isLSpine]
  have h_fR_sp : ∀ x ∈ foldedR, isRSpine x := fun x hx => by
    obtain ⟨a, rfl⟩ := (mem_foldR_iff (spineRV m) pR x).mp hx
    dsimp [spineRV]; split_ifs <;> simp [isRSpine]
  have h_mid_data : ∀ x ∈ middle, isData x := fun x hx => by
    simp only [middle, List.mem_append, List.mem_flatMap, mkL, mkR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨p, _, h⟩ | ⟨q, _, h⟩ <;> rcases h with rfl | rfl <;> simp [isData]
  have h_comps_data : ∀ x ∈ comps, isData x := fun x hx => by
    simp only [comps, List.mem_flatten, blocks, List.mem_append] at hx
    obtain ⟨b, hb, hxb⟩ := hx
    rcases hb with (hb | hb) | hb
    · simp only [unmM, List.mem_filterMap, List.mem_finRange, true_and] at hb
      obtain ⟨p, hp⟩ := hb; split_ifs at hp; cases hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxb
      rcases hxb with rfl | rfl | rfl | rfl <;> simp [isData]
    · simp only [unmL, List.mem_filterMap, List.mem_finRange, true_and] at hb
      obtain ⟨p, hp⟩ := hb; split_ifs at hp; cases hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxb
      rcases hxb with rfl | rfl <;> simp [isData]
    · simp only [unmR, List.mem_filterMap, List.mem_finRange, true_and] at hb
      obtain ⟨q, hq⟩ := hb; split_ifs at hq; cases hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxb
      rcases hxb with rfl | rfl <;> simp [isData]
  have h_sp_disj : ∀ x, ¬ (isLSpine x ∧ isRSpine x) := by
    intro x ⟨h1, h2⟩
    rcases x with (u | ⟨r, _⟩) | (u | ⟨r, _⟩)
    · cases u; exact h2
    · fin_cases r <;> dsimp [isLSpine, isRSpine] at h1 h2 <;> contradiction
    · cases u; exact h1
    · fin_cases r <;> dsimp [isLSpine, isRSpine] at h1 h2 <;> contradiction
  have h_LD_disj : ∀ x, ¬ (isLSpine x ∧ isData x) := by
    intro x ⟨h1, h2⟩
    rcases x with (u | ⟨r, _⟩) | (u | ⟨r, _⟩)
    · cases u; exact h2
    · fin_cases r <;> dsimp [isLSpine, isData] at h1 h2 <;> contradiction
    · cases u; exact h1
    · fin_cases r <;> dsimp [isLSpine, isData] at h1 h2 <;> contradiction
  have h_RD_disj : ∀ x, ¬ (isRSpine x ∧ isData x) := by
    intro x ⟨h1, h2⟩
    rcases x with (u | ⟨r, _⟩) | (u | ⟨r, _⟩)
    · cases u; exact h1
    · fin_cases r <;> dsimp [isRSpine, isData] at h1 h2 <;> contradiction
    · cases u; exact h2
    · fin_cases r <;> dsimp [isRSpine, isData] at h1 h2 <;> contradiction
  let L : List (Tag m) := foldedL ++ middle ++ foldedR ++ comps
  have h_fL_nodup : foldedL.Nodup := foldL_nodup (spineLV_inj m) pL
  have h_fR_nodup : foldedR.Nodup := foldR_nodup (spineRV_inj m) pR
  have h_L_nodup : L.Nodup := by
    have h12 : (foldedL ++ middle).Nodup := List.nodup_append.mpr
      ⟨h_fL_nodup, h_mid_nodup, fun x hx1 y hx2 heq =>
        h_LD_disj x ⟨h_fL_sp x hx1, h_mid_data x (heq ▸ hx2)⟩⟩
    have h123 : (foldedL ++ middle ++ foldedR).Nodup := List.nodup_append.mpr
      ⟨h12, h_fR_nodup, fun x hx1 y hx2 heq => by
        subst heq
        rcases List.mem_append.mp hx1 with h1 | h2
        · exact h_sp_disj x ⟨h_fL_sp x h1, h_fR_sp x hx2⟩
        · exact h_RD_disj x ⟨h_fR_sp x hx2, h_mid_data x h2⟩⟩
    refine List.nodup_append.mpr ⟨h123, h_comps_nodup, fun x hx1 y hx2 heq => ?_⟩
    subst heq
    rcases List.mem_append.mp hx1 with h12' | h3
    · rcases List.mem_append.mp h12' with h1 | h2
      · exact h_LD_disj x ⟨h_fL_sp x h1, h_comps_data x hx2⟩
      · exact h_mid_disj_comps h2 hx2
    · exact h_RD_disj x ⟨h_fR_sp x h3, h_comps_data x hx2⟩
  have h_L_len : L.length ≤ 2 * n := by
    have hcard : L.toFinset.card ≤ Fintype.card (Tag m) := card_le_univ _
    rw [List.toFinset_card_of_nodup h_L_nodup] at hcard
    have htag_card : Fintype.card (Tag m) = 2 + 8 * m := by
      simp [Tag, Fintype.card_sum, Fintype.card_prod]
      ring
    omega
  have h_map_inj : Function.Injective (Sum.map S.fL S.fR) := S.fL.injective.sumMap S.fR.injective
  let placeB : Fin L.length ↪ (Fin n ⊕ Fin n) :=
    ⟨fun idx => Sum.map S.fL S.fR (L[idx.val]'idx.isLt), fun a b hab => by
      have h1 := h_map_inj hab
      exact Fin.ext (congrArg Fin.val ((List.Nodup.get_inj_iff h_L_nodup).mp h1))⟩
  have hle : L.length ≤ Fintype.card (Fin n ⊕ Fin n) := by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  obtain ⟨e, he⟩ := extendToEquiv hle placeB
  let f : (Fin n ⊕ Fin n) ≃ Fin (2 * n) :=
    e.symm.trans (Fin.castOrderIso (by rw [Fintype.card_sum, Fintype.card_fin]; ring)).toEquiv
  have hidx_pos : ∀ v ∈ L, (f (Sum.map S.fL S.fR v)).val = L.idxOf v := fun v hv => by
    let idx : Fin L.length := ⟨L.idxOf v, List.idxOf_lt_length_of_mem hv⟩
    have h1 : e ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hle⟩ = placeB idx := he idx
    have h2 : e.symm (placeB idx) = ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hle⟩ :=
      e.symm_apply_eq.mpr h1.symm
    have h3 : (f (placeB idx)).val = idx.val := by simp [f, h2]
    have h4 : placeB idx = Sum.map S.fL S.fR v :=
      congrArg (Sum.map S.fL S.fR) (List.getElem_idxOf (List.idxOf_lt_length_of_mem hv))
    rw [h4] at h3
    exact h3
  have h_fL_idx : ∀ x ∈ foldedL, L.idxOf x = foldedL.idxOf x := fun x hx => by
    change ((foldedL ++ middle ++ foldedR) ++ comps).idxOf x = foldedL.idxOf x
    rw [idxOf_append_left (foldedL ++ middle ++ foldedR) comps x (List.mem_append_left _ (List.mem_append_left _ hx)),
      idxOf_append_left (foldedL ++ middle) foldedR x (List.mem_append_left _ hx),
      idxOf_append_left foldedL middle x hx]
  have h_mid_idx : ∀ x ∈ middle,
      foldedL.length ≤ L.idxOf x ∧ L.idxOf x < foldedL.length + middle.length := fun x hx => by
    have hnot1 : x ∉ foldedL := fun h => h_LD_disj x ⟨h_fL_sp x h, h_mid_data x hx⟩
    change foldedL.length ≤ ((foldedL ++ middle ++ foldedR) ++ comps).idxOf x ∧
      ((foldedL ++ middle ++ foldedR) ++ comps).idxOf x < foldedL.length + middle.length
    rw [idxOf_append_left (foldedL ++ middle ++ foldedR) comps x (List.mem_append_left _ (List.mem_append_right _ hx)),
      idxOf_append_left (foldedL ++ middle) foldedR x (List.mem_append_right _ hx),
      idxOf_append_right foldedL middle x hnot1]
    have hlt := List.idxOf_lt_length_of_mem hx
    omega
  have h_fR_idx : ∀ x ∈ foldedR,
      L.idxOf x = foldedL.length + middle.length + foldedR.idxOf x := fun x hx => by
    have hnot1 : x ∉ foldedL := fun h => h_sp_disj x ⟨h_fL_sp x h, h_fR_sp x hx⟩
    have hnot2 : x ∉ middle := fun h => h_RD_disj x ⟨h_fR_sp x hx, h_mid_data x h⟩
    have hnot12 : x ∉ foldedL ++ middle := fun h => (List.mem_append.mp h).elim hnot1 hnot2
    change ((foldedL ++ middle ++ foldedR) ++ comps).idxOf x = foldedL.length + middle.length + foldedR.idxOf x
    rw [idxOf_append_left (foldedL ++ middle ++ foldedR) comps x (List.mem_append_right _ hx),
      idxOf_append_right (foldedL ++ middle) foldedR x hnot12]
    simp [List.length_append, Nat.add_assoc]
  have h_comps_idx : ∀ x ∈ comps, L.idxOf x = (foldedL ++ middle ++ foldedR).length + blocks.flatten.idxOf x := fun x hx => by
    have hnot123 : x ∉ foldedL ++ middle ++ foldedR := fun h => by
      rcases List.mem_append.mp h with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact h_LD_disj x ⟨h_fL_sp x h1, h_comps_data x hx⟩
        · exact h_mid_disj_comps h2 hx
      · exact h_RD_disj x ⟨h_fR_sp x h3, h_comps_data x hx⟩
    exact idxOf_append_right (foldedL ++ middle ++ foldedR) comps x hnot123
  refine ⟨f, fun e he => ?_⟩
  have hedge : ∀ a b, Sum.inl a ∈ L → Sum.inr b ∈ L →
      Nat.dist (L.idxOf (Sum.inl a)) (L.idxOf (Sum.inr b)) ≤ 32 →
      Nat.dist (f (Sum.inl (S.fL a))).val (f (Sum.inr (S.fR b))).val ≤ 32 := by
    intro a b ha hb hd
    have ha' := hidx_pos (Sum.inl a) ha
    have hb' := hidx_pos (Sum.inr b) hb
    change (f (Sum.inl (S.fL a))).val = L.idxOf (Sum.inl a) at ha'
    change (f (Sum.inr (S.fR b))).val = L.idxOf (Sum.inr b) at hb'
    rw [ha', hb']; exact hd
  have hinL : ∀ x ∈ foldedL, x ∈ L := fun x hx =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))
  have hinM : ∀ x ∈ middle, x ∈ L := fun x hx =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))
  have hinR : ∀ x ∈ foldedR, x ∈ L := fun x hx =>
    List.mem_append_left _ (List.mem_append_right _ hx)
  have hinC : ∀ x ∈ comps, x ∈ L := fun x hx =>
    List.mem_append_right _ hx
  unfold G H at he
  simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and] at he
  rcases he with ((((((((((rfl | rfl) | ⟨p, rfl⟩) | ⟨p, rfl⟩) | ⟨q, rfl⟩) | ⟨q, rfl⟩) | ⟨p, rfl⟩) | ⟨q, rfl⟩) | ⟨z, hz, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨q, hq, rfl⟩)
  · have ha := spineLV_zero m hm
    have hb := spineLV_odd m ⟨0, hm⟩
    have hm1 : Sum.inl (Sum.inl ()) ∈ foldedL := ha ▸ foldL_mem (spineLV m) pL ⟨0, by omega⟩
    have hm2 : Sum.inr (Sum.inr (2, ⟨0, hm⟩)) ∈ foldedL := hb ▸ foldL_mem (spineLV m) pL ⟨1, by omega⟩
    refine hedge _ _ (hinL _ hm1) (hinL _ hm2) ?_
    rw [h_fL_idx _ hm1, h_fL_idx _ hm2]
    dsimp only [foldedL]
    rw [← ha, ← hb]
    have hadj := foldL_adj (spineLV_inj m) pL 0 (by omega)
    exact hadj.trans (by decide)
  · have ha := spineRV_odd m ⟨0, hm⟩
    have hb := spineRV_zero m hm
    have hm1 : Sum.inl (Sum.inr (2, ⟨0, hm⟩)) ∈ foldedR := ha ▸ foldR_mem (spineRV m) pR ⟨1, by omega⟩
    have hm2 : Sum.inr (Sum.inl ()) ∈ foldedR := hb ▸ foldR_mem (spineRV m) pR ⟨0, by omega⟩
    refine hedge _ _ (hinR _ hm1) (hinR _ hm2) ?_
    rw [h_fR_idx _ hm1, h_fR_idx _ hm2]
    dsimp only [foldedR]
    rw [← ha, ← hb, dist_add_left]
    have hadj := foldR_adj (spineRV_inj m) pR 0 (by omega)
    rw [Nat.dist_comm] at hadj
    exact le_trans hadj (by decide)
  · have ha := spineLV_even m p
    have hb := spineLV_odd m p
    have hm1 : Sum.inl (Sum.inr (0, p)) ∈ foldedL := ha ▸ foldL_mem (spineLV m) pL ⟨2 * p.val + 2, by omega⟩
    have hm2 : Sum.inr (Sum.inr (2, p)) ∈ foldedL := hb ▸ foldL_mem (spineLV m) pL ⟨2 * p.val + 1, by omega⟩
    refine hedge _ _ (hinL _ hm1) (hinL _ hm2) ?_
    rw [h_fL_idx _ hm1, h_fL_idx _ hm2]
    dsimp only [foldedL]
    rw [← ha, ← hb]
    have hadj := foldL_adj (spineLV_inj m) pL (2 * p.val + 1) (by omega)
    rw [Nat.dist_comm] at hadj
    exact le_trans hadj (by decide)
  · have ha := spineLV_even m ⟨p.val, by omega⟩
    have hb := spineLV_odd m ⟨p.val + 1, by omega⟩
    have hm1 : Sum.inl (Sum.inr (0, ⟨p.val, by omega⟩)) ∈ foldedL := ha ▸ foldL_mem (spineLV m) pL ⟨2 * p.val + 2, by omega⟩
    have hm2 : Sum.inr (Sum.inr (2, ⟨p.val + 1, by omega⟩)) ∈ foldedL := hb ▸ foldL_mem (spineLV m) pL ⟨2 * p.val + 3, by omega⟩
    refine hedge _ _ (hinL _ hm1) (hinL _ hm2) ?_
    rw [h_fL_idx _ hm1, h_fL_idx _ hm2]
    dsimp only [foldedL]
    rw [← ha, ← hb]
    exact le_trans (foldL_adj (spineLV_inj m) pL (2 * p.val + 2) (by omega)) (by decide)
  · have ha := spineRV_odd m q
    have hb := spineRV_even m q
    have hm1 : Sum.inl (Sum.inr (2, q)) ∈ foldedR := ha ▸ foldR_mem (spineRV m) pR ⟨2 * q.val + 1, by omega⟩
    have hm2 : Sum.inr (Sum.inr (1, q)) ∈ foldedR := hb ▸ foldR_mem (spineRV m) pR ⟨2 * q.val + 2, by omega⟩
    refine hedge _ _ (hinR _ hm1) (hinR _ hm2) ?_
    rw [h_fR_idx _ hm1, h_fR_idx _ hm2]
    dsimp only [foldedR]
    rw [← ha, ← hb, dist_add_left]
    have hadj := foldR_adj (spineRV_inj m) pR (2 * q.val + 1) (by omega)
    exact le_trans hadj (by decide)
  · have ha := spineRV_odd m ⟨q.val + 1, by omega⟩
    have hb := spineRV_even m ⟨q.val, by omega⟩
    have hm1 : Sum.inl (Sum.inr (2, ⟨q.val + 1, by omega⟩)) ∈ foldedR := ha ▸ foldR_mem (spineRV m) pR ⟨2 * q.val + 3, by omega⟩
    have hm2 : Sum.inr (Sum.inr (1, ⟨q.val, by omega⟩)) ∈ foldedR := hb ▸ foldR_mem (spineRV m) pR ⟨2 * q.val + 2, by omega⟩
    refine hedge _ _ (hinR _ hm1) (hinR _ hm2) ?_
    rw [h_fR_idx _ hm1, h_fR_idx _ hm2]
    dsimp only [foldedR]
    rw [← ha, ← hb, dist_add_left]
    have hadj := foldR_adj (spineRV_inj m) pR (2 * q.val + 2) (by omega)
    rw [Nat.dist_comm] at hadj
    exact le_trans hadj (by decide)
  · by_cases hpm : p ∈ midL
    · have hm1 : Sum.inl (Sum.inr (3, p)) ∈ middle := by
        apply List.mem_append_left; rw [List.mem_flatMap]; exact ⟨p, hpm, by simp [mkL]⟩
      have hm2 : Sum.inr (Sum.inr (0, p)) ∈ middle := by
        apply List.mem_append_left; rw [List.mem_flatMap]; exact ⟨p, hpm, by simp [mkL]⟩
      exact hedge _ _ (hinM _ hm1) (hinM _ hm2)
        (dist_in_interval h_mid_len (h_mid_idx _ hm1) (h_mid_idx _ hm2))
    · by_cases hex : ∃ q, (p, q) ∈ M
      · let b : List (Tag m) := [Sum.inr (Sum.inr (0, p)), Sum.inl (Sum.inr (3, p)),
          Sum.inr (Sum.inr (3, hex.choose)), Sum.inl (Sum.inr (1, hex.choose))]
        have hbb : b ∈ blocks := by
          apply List.mem_append_left; apply List.mem_append_left
          simp only [unmM, List.mem_filterMap, List.mem_finRange, true_and]
          exact ⟨p, by split_ifs with h <;> [rfl; exact absurd ⟨hpm, hex⟩ h]⟩
        have hm1 : Sum.inl (Sum.inr (3, p)) ∈ comps := List.mem_flatten.mpr ⟨b, hbb, by simp [b]⟩
        have hm2 : Sum.inr (Sum.inr (0, p)) ∈ comps := List.mem_flatten.mpr ⟨b, hbb, by simp [b]⟩
        refine hedge _ _ (hinC _ hm1) (hinC _ hm2) ?_
        rw [h_comps_idx _ hm1, h_comps_idx _ hm2]
        exact dist_flatten_offset _ blocks b h_comps_nodup hbb (h_blk_len b hbb)
          (Sum.inl (Sum.inr (3, p))) (by simp [b]) (Sum.inr (Sum.inr (0, p))) (by simp [b])
      · let b : List (Tag m) := [Sum.inr (Sum.inr (0, p)), Sum.inl (Sum.inr (3, p))]
        have hbb : b ∈ blocks := by
          apply List.mem_append_left; apply List.mem_append_right
          simp only [unmL, List.mem_filterMap, List.mem_finRange, true_and]
          exact ⟨p, by split_ifs with h <;> [rfl; exact absurd ⟨hpm, hex⟩ h]⟩
        have hm1 : Sum.inl (Sum.inr (3, p)) ∈ comps := List.mem_flatten.mpr ⟨b, hbb, by simp [b]⟩
        have hm2 : Sum.inr (Sum.inr (0, p)) ∈ comps := List.mem_flatten.mpr ⟨b, hbb, by simp [b]⟩
        refine hedge _ _ (hinC _ hm1) (hinC _ hm2) ?_
        rw [h_comps_idx _ hm1, h_comps_idx _ hm2]
        exact dist_flatten_offset _ blocks b h_comps_nodup hbb (h_blk_len b hbb)
          (Sum.inl (Sum.inr (3, p))) (by simp [b]) (Sum.inr (Sum.inr (0, p))) (by simp [b])
  · by_cases hqm : q ∈ midR
    · have hm1 : Sum.inl (Sum.inr (1, q)) ∈ middle := by
        apply List.mem_append_right; rw [List.mem_flatMap]; exact ⟨q, hqm, by simp [mkR]⟩
      have hm2 : Sum.inr (Sum.inr (3, q)) ∈ middle := by
        apply List.mem_append_right; rw [List.mem_flatMap]; exact ⟨q, hqm, by simp [mkR]⟩
      exact hedge _ _ (hinM _ hm1) (hinM _ hm2)
        (dist_in_interval h_mid_len (h_mid_idx _ hm1) (h_mid_idx _ hm2))
    · by_cases hex : ∃ p, (p, q) ∈ M
      · obtain ⟨p, hpq⟩ := hex
        have hpm : p ∉ midL := fun h => hqm ((h_match_mid p q hpq).mp h)
        have hexp : ∃ q', (p, q') ∈ M := ⟨q, hpq⟩
        have hcq : hexp.choose = q := congrArg Prod.snd (hM (p, hexp.choose) hexp.choose_spec (p, q) hpq (Or.inl rfl))
        let b : List (Tag m) := [Sum.inr (Sum.inr (0, p)), Sum.inl (Sum.inr (3, p)),
          Sum.inr (Sum.inr (3, hexp.choose)), Sum.inl (Sum.inr (1, hexp.choose))]
        have hbb : b ∈ blocks := by
          apply List.mem_append_left; apply List.mem_append_left
          simp only [unmM, List.mem_filterMap, List.mem_finRange, true_and]
          exact ⟨p, by split_ifs with h <;> [rfl; exact absurd ⟨hpm, hexp⟩ h]⟩
        have hm1 : Sum.inl (Sum.inr (1, q)) ∈ comps := List.mem_flatten.mpr ⟨b, hbb, by simp [b, hcq]⟩
        have hm2 : Sum.inr (Sum.inr (3, q)) ∈ comps := List.mem_flatten.mpr ⟨b, hbb, by simp [b, hcq]⟩
        refine hedge _ _ (hinC _ hm1) (hinC _ hm2) ?_
        rw [h_comps_idx _ hm1, h_comps_idx _ hm2]
        exact dist_flatten_offset _ blocks b h_comps_nodup hbb (h_blk_len b hbb)
          (Sum.inl (Sum.inr (1, q))) (by simp [b, hcq]) (Sum.inr (Sum.inr (3, q))) (by simp [b, hcq])
      · let b : List (Tag m) := [Sum.inl (Sum.inr (1, q)), Sum.inr (Sum.inr (3, q))]
        have hbb : b ∈ blocks := by
          apply List.mem_append_right
          simp only [unmR, List.mem_filterMap, List.mem_finRange, true_and]
          exact ⟨q, by split_ifs with h <;> [rfl; exact absurd ⟨hqm, hex⟩ h]⟩
        have hm1 : Sum.inl (Sum.inr (1, q)) ∈ comps := List.mem_flatten.mpr ⟨b, hbb, by simp [b]⟩
        have hm2 : Sum.inr (Sum.inr (3, q)) ∈ comps := List.mem_flatten.mpr ⟨b, hbb, by simp [b]⟩
        refine hedge _ _ (hinC _ hm1) (hinC _ hm2) ?_
        rw [h_comps_idx _ hm1, h_comps_idx _ hm2]
        exact dist_flatten_offset _ blocks b h_comps_nodup hbb (h_blk_len b hbb)
          (Sum.inl (Sum.inr (1, q))) (by simp [b]) (Sum.inr (Sum.inr (3, q))) (by simp [b])
  · dsimp [site]
    by_cases hzm : z.1 ∈ midL
    · have hzm2 : z.2 ∈ midR := (h_match_mid z.1 z.2 hz).mp hzm
      have hm1 : Sum.inl (Sum.inr (3, z.1)) ∈ middle := by
        apply List.mem_append_left; rw [List.mem_flatMap]; exact ⟨z.1, hzm, by simp [mkL]⟩
      have hm2 : Sum.inr (Sum.inr (3, z.2)) ∈ middle := by
        apply List.mem_append_right; rw [List.mem_flatMap]; exact ⟨z.2, hzm2, by simp [mkR]⟩
      exact hedge _ _ (hinM _ hm1) (hinM _ hm2)
        (dist_in_interval h_mid_len (h_mid_idx _ hm1) (h_mid_idx _ hm2))
    · have hexp : ∃ q', (z.1, q') ∈ M := ⟨z.2, hz⟩
      have hcq : hexp.choose = z.2 := congrArg Prod.snd (hM (z.1, hexp.choose) hexp.choose_spec z hz (Or.inl rfl))
      let b : List (Tag m) := [Sum.inr (Sum.inr (0, z.1)), Sum.inl (Sum.inr (3, z.1)),
        Sum.inr (Sum.inr (3, hexp.choose)), Sum.inl (Sum.inr (1, hexp.choose))]
      have hbb : b ∈ blocks := by
        apply List.mem_append_left; apply List.mem_append_left
        simp only [unmM, List.mem_filterMap, List.mem_finRange, true_and]
        exact ⟨z.1, by split_ifs with h <;> [rfl; exact absurd ⟨hzm, hexp⟩ h]⟩
      have hm1 : Sum.inl (Sum.inr (3, z.1)) ∈ comps := List.mem_flatten.mpr ⟨b, hbb, by simp [b]⟩
      have hm2 : Sum.inr (Sum.inr (3, z.2)) ∈ comps := List.mem_flatten.mpr ⟨b, hbb, by simp [b, hcq]⟩
      refine hedge _ _ (hinC _ hm1) (hinC _ hm2) ?_
      rw [h_comps_idx _ hm1, h_comps_idx _ hm2]
      exact dist_flatten_offset _ blocks b h_comps_nodup hbb (h_blk_len b hbb)
        (Sum.inl (Sum.inr (3, z.1))) (by simp [b]) (Sum.inr (Sum.inr (3, z.2))) (by simp [b, hcq])
  · dsimp [leftSel]; rw [hp]
    have hpL_val := spineLV_even m i
    have him : i ∈ midL := (h_midL_mem i).mpr (Or.inl rfl)
    have hm1 : Sum.inl (Sum.inr (0, i)) ∈ foldedL := hpL_val ▸ foldL_mem (spineLV m) pL pL
    have hm2 : Sum.inr (Sum.inr (0, i)) ∈ middle := by
      apply List.mem_append_left; rw [List.mem_flatMap]; exact ⟨i, him, by simp [mkL]⟩
    refine hedge _ _ (hinL _ hm1) (hinM _ hm2) ?_
    rw [h_fL_idx _ hm1]
    have hp_pos : foldedL.idxOf (Sum.inl (Sum.inr (0, i))) = foldedL.length - 1 := by
      dsimp only [foldedL]; rw [← hpL_val]; exact foldL_idxOf_p (spineLV_inj m) pL
    exact dist_left_edge (List.length_pos_of_mem hm1) h_mid_len (h_mid_idx _ hm2) hp_pos
  · dsimp [rightSel]; rw [hq]
    have hpR_val := spineRV_even m j
    have hjm : j ∈ midR := (h_midR_mem j).mpr (Or.inl rfl)
    have hm1 : Sum.inl (Sum.inr (1, j)) ∈ middle := by
      apply List.mem_append_right; rw [List.mem_flatMap]; exact ⟨j, hjm, by simp [mkR]⟩
    have hm2 : Sum.inr (Sum.inr (1, j)) ∈ foldedR := hpR_val ▸ foldR_mem (spineRV m) pR pR
    refine hedge _ _ (hinM _ hm1) (hinR _ hm2) ?_
    rw [h_fR_idx _ hm2]
    have hp_pos : foldedR.idxOf (Sum.inr (Sum.inr (1, j))) = 0 := by
      dsimp only [foldedR]; rw [← hpR_val]; exact foldR_idxOf_p (spineRV m) pR
    exact dist_right_edge h_mid_len (h_mid_idx _ hm1) (congrArg (foldedL.length + middle.length + ·) hp_pos)

lemma inj_emb4 {n m : ℕ} (s : Fin n) (f0 f1 f2 f3 : Fin m → Fin n)
    (h0 : Function.Injective f0) (h1 : Function.Injective f1)
    (h2 : Function.Injective f2) (h3 : Function.Injective f3)
    (F R : Finset (Fin n))
    (hsF : s ∈ F) (h0F : ∀ i, f0 i ∈ F) (h1F : ∀ j, f1 j ∈ F)
    (hFR : ∀ {x}, x ∈ F → x ∈ R)
    (h01 : ∀ a b, f0 a ≠ f1 b)
    (hs0 : ∀ a, f0 a ≠ s) (hs1 : ∀ b, f1 b ≠ s)
    (h2F : ∀ j, f2 j ∉ F) (h2R : ∀ j, f2 j ∈ R)
    (h3R : ∀ i, f3 i ∉ R) :
    Function.Injective (fun x : Unit ⊕ (Fin 4 × Fin m) =>
      match x with
      | Sum.inl () => s
      | Sum.inr (0, i) => f0 i
      | Sum.inr (1, j) => f1 j
      | Sum.inr (2, j) => f2 j
      | Sum.inr (3, i) => f3 i) := by
  intro x y hxy
  rcases x with ⟨⟩ | ⟨rx, px⟩ <;> rcases y with ⟨⟩ | ⟨ry, py⟩
  · rfl
  · fin_cases ry <;> dsimp at hxy
    · exact absurd hxy.symm (hs0 py)
    · exact absurd hxy.symm (hs1 py)
    · exact absurd (hxy ▸ hsF) (h2F py)
    · exact absurd (hxy ▸ hFR hsF) (h3R py)
  · fin_cases rx <;> dsimp at hxy
    · exact absurd hxy (hs0 px)
    · exact absurd hxy (hs1 px)
    · exact absurd (hxy.symm ▸ hsF) (h2F px)
    · exact absurd (hxy.symm ▸ hFR hsF) (h3R px)
  · fin_cases rx <;> fin_cases ry <;> dsimp at hxy
    · exact congrArg (fun z => Sum.inr (0, z)) (h0 hxy)
    · exact absurd hxy (h01 px py)
    · exact absurd (hxy ▸ h0F px) (h2F py)
    · exact absurd (hxy ▸ hFR (h0F px)) (h3R py)
    · exact absurd hxy.symm (h01 py px)
    · exact congrArg (fun z => Sum.inr (1, z)) (h1 hxy)
    · exact absurd (hxy ▸ h1F px) (h2F py)
    · exact absurd (hxy ▸ hFR (h1F px)) (h3R py)
    · exact absurd (hxy.symm ▸ h0F py) (h2F px)
    · exact absurd (hxy.symm ▸ h1F py) (h2F px)
    · exact congrArg (fun z => Sum.inr (2, z)) (h2 hxy)
    · exact absurd (hxy ▸ h2R px) (h3R py)
    · exact absurd (hxy.symm ▸ hFR (h0F py)) (h3R px)
    · exact absurd (hxy.symm ▸ hFR (h1F py)) (h3R px)
    · exact absurd (hxy.symm ▸ h2R py) (h3R px)
    · exact congrArg (fun z => Sum.inr (3, z)) (h3 hxy)

lemma build_setup (n k : ℕ) (hk : 0 < k) (hkn : 2048 * k ≤ n) (s t : Fin n)
    (A : Finset (Fin n × Fin n)) (hA : n * n ≤ 3 * A.card)
    (hAc : n * n ≤ 3 * (univ \ A).card) :
    ∃ (S : Setup n k) (C T : Finset (Fin (32 * k) × Fin (32 * k))),
      S.s = s ∧ S.t = t ∧
      (32 * k) ^ 2 ≤ 6 * C.card ∧
      (∀ z ∈ C, S.site z ∈ A) ∧
      (∀ i, S.leftSel i ∉ A ∧ S.rightSel i ∉ A) ∧
      T ⊆ C ∧ T.card = k ∧ matching T ∧ (∀ z ∈ T, z.1 = z.2) := by
  classical
  let m := 32 * k
  have hm : 0 < m := by omega
  have hmn : 64 * m ≤ n := by dsimp [m]; omega
  obtain ⟨ls, rs, hls, hrs, hst, hB⟩ := greedy_receivers hm hmn s t (univ \ A) hAc (2 * m) le_rfl
  let ls1₀ : Fin m → Fin n := fun i => ls ⟨i.val, by omega⟩
  let rs1₀ : Fin m → Fin n := fun j => ls ⟨m + j.val, by omega⟩
  let ls2₀ : Fin m → Fin n := fun i => rs ⟨i.val, by omega⟩
  let rs2₀ : Fin m → Fin n := fun j => rs ⟨m + j.val, by omega⟩
  let FL : Finset (Fin n) := insert s (univ.image ls1₀ ∪ univ.image rs1₀)
  let FR : Finset (Fin n) := insert t (univ.image ls2₀ ∪ univ.image rs2₀)
  have hFL_card : FL.card ≤ 1 + 2 * m := by
    refine (card_insert_le _ _).trans ?_
    have h1 := card_union_le (univ.image ls1₀) (univ.image rs1₀)
    have h2 : (univ.image ls1₀).card ≤ m := card_image_le.trans (by simp)
    have h3 : (univ.image rs1₀).card ≤ m := card_image_le.trans (by simp)
    omega
  have hFR_card : FR.card ≤ 1 + 2 * m := by
    refine (card_insert_le _ _).trans ?_
    have h1 := card_union_le (univ.image ls2₀) (univ.image rs2₀)
    have h2 : (univ.image ls2₀).card ≤ m := card_image_le.trans (by simp)
    have h3 : (univ.image rs2₀).card ≤ m := card_image_le.trans (by simp)
    omega
  let SL : Finset (Fin n) := univ \ FL
  let SR : Finset (Fin n) := univ \ FR
  have hSL_card : m ≤ SL.card := by
    rw [show SL = univ \ FL from rfl, card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    omega
  have hSR_card : m ≤ SR.card := by
    rw [show SR = univ \ FR from rfl, card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    omega
  let spR₀ : Fin m ↪ ↥SL := (Fin.castLEEmb hSL_card).trans SL.equivFin.symm.toEmbedding
  let spL₀ : Fin m ↪ ↥SR := (Fin.castLEEmb hSR_card).trans SR.equivFin.symm.toEmbedding
  let ResL : Finset (Fin n) := FL ∪ univ.image (fun j => (spR₀ j).val)
  let ResR : Finset (Fin n) := FR ∪ univ.image (fun i => (spL₀ i).val)
  have hResL_card : ResL.card ≤ 1 + 3 * m := by
    refine (card_union_le _ _).trans ?_
    have h1 : (univ.image (fun j => (spR₀ j).val)).card ≤ m := card_image_le.trans (by simp)
    omega
  have hResR_card : ResR.card ≤ 1 + 3 * m := by
    refine (card_union_le _ _).trans ?_
    have h1 : (univ.image (fun i => (spL₀ i).val)).card ≤ m := card_image_le.trans (by simp)
    omega
  let UL : Finset (Fin n) := univ \ ResL
  let UR : Finset (Fin n) := univ \ ResR
  have hUL_card : m ≤ UL.card := by
    rw [show UL = univ \ ResL from rfl, card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    omega
  have hUR_card : m ≤ UR.card := by
    rw [show UR = univ \ ResR from rfl, card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    omega
  have hUL_le : UL.card ≤ n := by simpa [Fintype.card_fin] using card_le_univ UL
  have hUR_le : UR.card ≤ n := by simpa [Fintype.card_fin] using card_le_univ UR
  let A' : Finset (Fin n × Fin n) := A.filter (fun e => e.1 ∈ UL ∧ e.2 ∈ UR)
  have hA'_card : n * n ≤ 6 * A'.card := by
    let bad := A \ A'
    have hsub : bad ⊆ ResL ×ˢ univ ∪ univ ×ˢ ResR := by
      intro e he
      obtain ⟨heA, heN⟩ := mem_sdiff.mp he
      have hne : ¬ (e.1 ∈ UL ∧ e.2 ∈ UR) := fun h => heN (mem_filter.mpr ⟨heA, h⟩)
      by_cases h1 : e.1 ∈ ResL
      · exact mem_union_left _ (mem_product.mpr ⟨h1, mem_univ _⟩)
      · have h1u : e.1 ∈ UL := mem_sdiff.mpr ⟨mem_univ _, h1⟩
        have h2u : e.2 ∉ UR := fun h2 => hne ⟨h1u, h2⟩
        have h2 : e.2 ∈ ResR := by
          by_contra hn
          exact h2u (mem_sdiff.mpr ⟨mem_univ _, hn⟩)
        exact mem_union_right _ (mem_product.mpr ⟨mem_univ _, h2⟩)
    have hbad : bad.card ≤ (6 * m + 2) * n := by
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      rw [card_product, card_product, card_univ, Fintype.card_fin] at h1
      have h2 : ResL.card * n + n * ResR.card ≤ (1 + 3 * m) * n + n * (1 + 3 * m) :=
        Nat.add_le_add (Nat.mul_le_mul_right n hResL_card) (Nat.mul_le_mul_left n hResR_card)
      nlinarith
    have hAcov : A.card ≤ A'.card + bad.card := by
      have : A ⊆ A' ∪ bad := fun e he => by
        by_cases h : e ∈ A'
        · exact mem_union_left _ h
        · exact mem_union_right _ (mem_sdiff.mpr ⟨he, h⟩)
      exact (card_le_card this).trans (card_union_le _ _)
    have hm32 : 32 ≤ m := by dsimp [m]; omega
    have hbound : 6 * ((6 * m + 2) * n) ≤ n * n := by nlinarith
    nlinarith
  let S' : Finset (↥UL × ↥UR) := univ.filter (fun p => (p.1.val, p.2.val) ∈ A')
  have hS'_card : S'.card = A'.card := by
    refine card_bij (fun p _ => (p.1.val, p.2.val)) ?_ ?_ ?_
    · intro p hp; exact (mem_filter.mp hp).2
    · intro p₁ _ p₂ _ h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    · intro e he
      have h12 := (mem_filter.mp he).2
      exact ⟨(⟨e.1, h12.1⟩, ⟨e.2, h12.2⟩), mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩
  let bL : Fin m ↪ ↥UL := (Fin.castLEEmb hUL_card).trans UL.equivFin.symm.toEmbedding
  let bR : Fin m ↪ ↥UR := (Fin.castLEEmb hUR_card).trans UR.equivFin.symm.toEmbedding
  obtain ⟨πL, πR, havg⟩ := perm_avg S' bL bR
  let row₀ : Fin m → Fin n := fun i => (πL (bL i)).val
  let col₀ : Fin m → Fin n := fun j => (πR (bR j)).val
  let C₀ : Finset (Fin m × Fin m) := univ.filter (fun z => (row₀ z.1, col₀ z.2) ∈ A)
  have hC₀_hits : (univ.filter (fun z : Fin m × Fin m => (πL (bL z.1), πR (bR z.2)) ∈ S')).card ≤ C₀.card := by
    refine card_le_card (fun z hz => ?_)
    have hmem := (mem_filter.mp hz).2
    have ha' := (mem_filter.mp hmem).2
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha').1⟩
  have hC₀_card : m ^ 2 ≤ 6 * C₀.card := by
    simp only [Fintype.card_fin, Fintype.card_coe] at havg
    have h1 : m * m * S'.card ≤ n * n * C₀.card := by
      have ha : UL.card * UR.card * (univ.filter (fun z : Fin m × Fin m => (πL (bL z.1), πR (bR z.2)) ∈ S')).card ≤
          n * n * C₀.card :=
        Nat.mul_le_mul (Nat.mul_le_mul hUL_le hUR_le) hC₀_hits
      exact havg.trans ha
    rw [hS'_card] at h1
    have hn_pos : 0 < n * n := by nlinarith
    have h2 : n * n * (m * m) ≤ n * n * (6 * C₀.card) := by nlinarith
    have h3 := Nat.le_of_mul_le_mul_left h2 hn_pos
    simpa [sq] using h3
  obtain ⟨T₀, hT₀C, hT₀card, hT₀mat⟩ := greedy_matching hk rfl C₀ hC₀_card k le_rfl
  let eT : Fin k ≃ ↥T₀ := (Fin.castOrderIso hT₀card.symm).toEquiv.trans T₀.equivFin.symm
  let pL : Fin k ↪ Fin m := ⟨fun a => (eT a).val.1, fun a b hab =>
    eT.injective (Subtype.ext (hT₀mat (eT a).val (eT a).property (eT b).val (eT b).property (Or.inl hab)))⟩
  let pR : Fin k ↪ Fin m := ⟨fun a => (eT a).val.2, fun a b hab =>
    eT.injective (Subtype.ext (hT₀mat (eT a).val (eT a).property (eT b).val (eT b).property (Or.inr hab)))⟩
  obtain ⟨σL', hσL⟩ := extendToEquiv (show k ≤ Fintype.card (Fin m) by simp [m]; omega) pL
  obtain ⟨σR', hσR⟩ := extendToEquiv (show k ≤ Fintype.card (Fin m) by simp [m]; omega) pR
  let σL : Fin m ≃ Fin m := (Fin.castOrderIso (Fintype.card_fin m).symm).toEquiv.trans σL'
  let σR : Fin m ≃ Fin m := (Fin.castOrderIso (Fintype.card_fin m).symm).toEquiv.trans σR'
  have hσL_eq : ∀ a : Fin k, σL ⟨a.val, by omega⟩ = (eT a).val.1 := fun a => by
    change σL' ⟨a.val, _⟩ = pL a
    exact hσL a
  have hσR_eq : ∀ a : Fin k, σR ⟨a.val, by omega⟩ = (eT a).val.2 := fun a => by
    change σR' ⟨a.val, _⟩ = pR a
    exact hσR a
  have hfnL_inj := inj_emb4 s (fun i => ls1₀ (σL i)) (fun j => rs1₀ (σR j))
    (fun j => (spR₀ j).val) (fun i => row₀ (σL i))
    (fun a b hab => σL.injective (Fin.ext (by have := congrArg Fin.val (hls hab); dsimp at this; omega)))
    (fun a b hab => σR.injective (Fin.ext (by have := congrArg Fin.val (hls hab); dsimp at this; omega)))
    (fun a b hab => spR₀.injective (Subtype.ext hab))
    (fun a b hab => σL.injective (bL.injective (πL.injective (Subtype.ext hab))))
    FL ResL (mem_insert_self _ _)
    (fun i => mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ _))))
    (fun j => mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ _))))
    (fun hx => mem_union_left _ hx)
    (fun a b hab => by have := congrArg Fin.val (hls hab); dsimp at this; omega)
    (fun a => (hst _).1)
    (fun b => (hst _).1)
    (fun j => (mem_sdiff.mp (spR₀ j).property).2)
    (fun j => mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
    (fun i => (mem_sdiff.mp (πL (bL (σL i))).property).2)
  have hfnR_inj := inj_emb4 t (fun i => ls2₀ (σL i)) (fun j => rs2₀ (σR j))
    (fun i => (spL₀ i).val) (fun j => col₀ (σR j))
    (fun a b hab => σL.injective (Fin.ext (by have := congrArg Fin.val (hrs hab); dsimp at this; omega)))
    (fun a b hab => σR.injective (Fin.ext (by have := congrArg Fin.val (hrs hab); dsimp at this; omega)))
    (fun a b hab => spL₀.injective (Subtype.ext hab))
    (fun a b hab => σR.injective (bR.injective (πR.injective (Subtype.ext hab))))
    FR ResR (mem_insert_self _ _)
    (fun i => mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ _))))
    (fun j => mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ _))))
    (fun hx => mem_union_left _ hx)
    (fun a b hab => by have := congrArg Fin.val (hrs hab); dsimp at this; omega)
    (fun a => (hst _).2)
    (fun b => (hst _).2)
    (fun i => (mem_sdiff.mp (spL₀ i).property).2)
    (fun i => mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
    (fun j => (mem_sdiff.mp (πR (bR (σR j))).property).2)
  let S : Setup n k := ⟨⟨_, hfnL_inj⟩, ⟨_, hfnR_inj⟩⟩
  let C : Finset (Fin m × Fin m) := univ.filter (fun z => (σL z.1, σR z.2) ∈ C₀)
  let diag : Fin k → Fin m × Fin m := fun a => (⟨a.val, by omega⟩, ⟨a.val, by omega⟩)
  let T : Finset (Fin m × Fin m) := univ.image diag
  have hC_card : C.card = C₀.card := by
    refine card_bij (fun z _ => (σL z.1, σR z.2)) ?_ ?_ ?_
    · intro z hz; exact (mem_filter.mp hz).2
    · intro a _ b _ h
      exact Prod.ext (σL.injective (congrArg Prod.fst h)) (σR.injective (congrArg Prod.snd h))
    · intro w hw
      refine ⟨(σL.symm w.1, σR.symm w.2), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · simpa using hw
      · simp
  refine ⟨S, C, T, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [m, hC_card] using hC₀_card
  · intro z hz
    exact (mem_filter.mp (mem_filter.mp hz).2).2
  · intro i
    constructor
    · have h1 := hB ⟨(σL i).val, by omega⟩
      exact (mem_sdiff.mp h1).2
    · have h2 := hB ⟨m + (σR i).val, by omega⟩
      exact (mem_sdiff.mp h2).2
  · intro z hz
    obtain ⟨a, _, rfl⟩ := mem_image.mp hz
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    dsimp [diag]
    rw [hσL_eq a, hσR_eq a]
    exact hT₀C (eT a).property
  · rw [card_image_of_injective _ (fun a b h => Fin.ext (by
      have := congrArg (fun z : Fin m × Fin m => z.1.val) h
      simpa [diag] using this)), card_univ, Fintype.card_fin]
  · intro x hx y hy hxy
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := mem_image.mp hy
    rcases hxy with h1 | h2
    · have : a = b := Fin.ext (by simpa [diag] using congrArg Fin.val h1)
      subst this; rfl
    · have : a = b := Fin.ext (by simpa [diag] using congrArg Fin.val h2)
      subst this; rfl
  · intro z hz
    obtain ⟨a, _, rfl⟩ := mem_image.mp hz
    rfl

end PEqualNP.Outside.L_lib_2908_aux


namespace PEqualNP.Outside.L_lib_2908_aux

open Finset

def resp {n : ℕ} (D : Finset (Fin n × Fin n)) (σ : Fin n ⊕ Fin n → Bool) : Prop :=
  ∀ e ∈ D, σ (Sum.inl e.1) = σ (Sum.inr e.2)

lemma good_iff_sig {n : ℕ} (s t : Fin n) (D : Finset (Fin n × Fin n)) :
    good s t D ↔ ∃ σ, resp D σ ∧ σ (Sum.inl s) = true ∧ σ (Sum.inr t) = false := by
  constructor
  · rintro ⟨c, p, l, r, hcp, hls, hrt, hc, hD⟩
    refine ⟨fun v => Sum.elim (fun i => decide (l i ≠ p)) (fun i => decide (r i = p)) v, ?_, ?_, ?_⟩
    · intro e he
      have key := Setup.fin3_step c p (l e.1) (r e.2) hcp (hc e.1).1 (hc e.2).2 (hD e he)
      simp only [Sum.elim_inl, Sum.elim_inr]
      exact decide_eq_decide.mpr key
    · simp only [Sum.elim_inl]; exact decide_eq_true hls
    · simp only [Sum.elim_inr]; exact decide_eq_false hrt
  · rintro ⟨σ, hσ, h1, h2⟩
    refine ⟨0, 1, fun i => bif σ (Sum.inl i) then 2 else 1, fun i => bif σ (Sum.inr i) then 1 else 2,
      by decide, ?_, ?_, ?_, ?_⟩
    · show (bif σ (Sum.inl s) then (2 : Fin 3) else 1) ≠ 1
      rw [h1]; decide
    · show (bif σ (Sum.inr t) then (1 : Fin 3) else 2) ≠ 1
      rw [h2]; decide
    · intro i
      constructor
      · show (bif σ (Sum.inl i) then (2 : Fin 3) else 1) ≠ 0
        cases σ (Sum.inl i) <;> decide
      · show (bif σ (Sum.inr i) then (1 : Fin 3) else 2) ≠ 0
        cases σ (Sum.inr i) <;> decide
    · intro e he
      show (bif σ (Sum.inl e.1) then (2 : Fin 3) else 1) ≠ (bif σ (Sum.inr e.2) then 1 else 2)
      rw [hσ e he]
      cases σ (Sum.inr e.2) <;> decide

lemma resp_union {n : ℕ} (X Y : Finset (Fin n × Fin n)) (σ : Fin n ⊕ Fin n → Bool) :
    resp (X ∪ Y) σ ↔ resp X σ ∧ resp Y σ := by
  unfold resp
  constructor
  · intro h
    exact ⟨fun e he => h e (mem_union_left _ he), fun e he => h e (mem_union_right _ he)⟩
  · rintro ⟨h1, h2⟩ e he
    rcases mem_union.mp he with he | he
    · exact h1 e he
    · exact h2 e he

def rel {n : ℕ} (X : Finset (Fin n × Fin n)) (v w : Fin n ⊕ Fin n) : Prop :=
  ∀ σ, resp X σ → σ v = σ w

lemma resp_iff_rel {n : ℕ} (X : Finset (Fin n × Fin n)) (σ : Fin n ⊕ Fin n → Bool) :
    resp X σ ↔ ∀ v w, rel X v w → σ v = σ w := by
  constructor
  · intro h v w hvw; exact hvw σ h
  · intro h e he; exact h _ _ (fun τ hτ => hτ e he)

noncomputable def fEq (n : ℕ) : (Fin n ⊕ Fin n) ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (two_mul n).symm)

noncomputable def vals {n : ℕ} (X : Finset (Fin n × Fin n)) (v : Fin n ⊕ Fin n) :
    Finset (Fin (2 * n)) := by
  classical
  exact univ.filter (fun m => rel X v ((fEq n).symm m))

lemma mem_vals {n : ℕ} (X : Finset (Fin n × Fin n)) (v : Fin n ⊕ Fin n) (m : Fin (2 * n)) :
    m ∈ vals X v ↔ rel X v ((fEq n).symm m) := by
  simp only [vals, Finset.mem_filter, Finset.mem_univ, true_and]

lemma vals_ne {n : ℕ} (X : Finset (Fin n × Fin n)) (v : Fin n ⊕ Fin n) : (vals X v).Nonempty :=
  ⟨fEq n v, (mem_vals X v _).mpr (by rw [Equiv.symm_apply_apply]; exact fun _ _ => rfl)⟩

noncomputable def gc {n : ℕ} (X : Finset (Fin n × Fin n)) (v : Fin n ⊕ Fin n) : Fin (2 * n) :=
  (vals X v).min' (vals_ne X v)

lemma gc_eq_iff {n : ℕ} (X : Finset (Fin n × Fin n)) (v w : Fin n ⊕ Fin n) :
    gc X v = gc X w ↔ rel X v w := by
  constructor
  · intro h
    have h1 := (mem_vals X v _).mp (min'_mem (vals X v) (vals_ne X v))
    have h2 := (mem_vals X w _).mp (min'_mem (vals X w) (vals_ne X w))
    change rel X v ((fEq n).symm (gc X v)) at h1
    change rel X w ((fEq n).symm (gc X w)) at h2
    rw [h] at h1
    intro σ hσ
    rw [h1 σ hσ, h2 σ hσ]
  · intro h
    have hsame : ∀ m, m ∈ vals X v ↔ m ∈ vals X w := by
      intro m
      rw [mem_vals, mem_vals]
      constructor
      · intro hm σ hσ; rw [← h σ hσ, hm σ hσ]
      · intro hm σ hσ; rw [h σ hσ, hm σ hσ]
    apply le_antisymm
    · exact min'_le _ _ ((hsame _).mpr (min'_mem (vals X w) (vals_ne X w)))
    · exact min'_le _ _ ((hsame _).mp (min'_mem (vals X v) (vals_ne X v)))

lemma good_transfer {n : ℕ} (s t : Fin n) (X X' Y : Finset (Fin n × Fin n))
    (h : gc X = gc X') : good s t (X ∪ Y) ↔ good s t (X' ∪ Y) := by
  have hr : ∀ v w, rel X v w ↔ rel X' v w := by
    intro v w
    rw [← gc_eq_iff, ← gc_eq_iff, h]
  have hresp : ∀ σ, resp X σ ↔ resp X' σ := by
    intro σ
    rw [resp_iff_rel, resp_iff_rel]
    simp only [hr]
  rw [good_iff_sig, good_iff_sig]
  simp only [resp_union, hresp]

noncomputable def codeEq (n : ℕ) : (Fin n ⊕ Fin n → Fin (2 * n)) ≃ Fin ((2 * n) ^ (2 * n)) :=
  Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, two_mul])

lemma upper_one {n : ℕ} (s t : Fin n) :
    ∃ (enc : Finset (Fin n × Fin n) → Fin ((2 * n) ^ (2 * n)))
      (out : Fin ((2 * n) ^ (2 * n)) → Finset (Fin n × Fin n) → Bool),
      ∀ X Y, (out (enc X) Y = true ↔ good s t (X ∪ Y)) := by
  classical
  refine ⟨fun X => codeEq n (gc X),
    fun c Y => decide (∃ X, codeEq n (gc X) = c ∧ good s t (X ∪ Y)), ?_⟩
  intro X Y
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨X', hX', hg⟩
    exact (good_transfer s t X' X Y ((codeEq n).injective hX')).mp hg
  · intro h; exact ⟨X, rfl, h⟩

noncomputable def cEq (m : ℕ) : (Fin m ⊕ Fin m → Bool) ≃ Fin (2 ^ (2 * (m + 1) - 2)) :=
  Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
    congr 1
    omega)

noncomputable def sCode {m : ℕ} (s t : Fin (m + 1)) (σ : Fin (m + 1) ⊕ Fin (m + 1) → Bool) :
    Fin (2 ^ (2 * (m + 1) - 2)) :=
  cEq m (fun x => Sum.elim (fun a => σ (Sum.inl (s.succAbove a)))
    (fun b => σ (Sum.inr (t.succAbove b))) x)

lemma sCode_inj {m : ℕ} (s t : Fin (m + 1)) (σ σ' : Fin (m + 1) ⊕ Fin (m + 1) → Bool)
    (h1 : σ (Sum.inl s) = true) (h2 : σ (Sum.inr t) = false)
    (h1' : σ' (Sum.inl s) = true) (h2' : σ' (Sum.inr t) = false)
    (h : sCode s t σ = sCode s t σ') : σ = σ' := by
  have hc := (cEq m).injective h
  funext v
  rcases v with i | i
  · rcases Fin.eq_self_or_eq_succAbove s i with rfl | ⟨a, rfl⟩
    · rw [h1, h1']
    · have := congrFun hc (Sum.inl a)
      simpa only [Sum.elim_inl] using this
  · rcases Fin.eq_self_or_eq_succAbove t i with rfl | ⟨a, rfl⟩
    · rw [h2, h2']
    · have := congrFun hc (Sum.inr a)
      simpa only [Sum.elim_inr] using this

lemma upper_cover {n : ℕ} (s t : Fin n) :
    ∃ L R : Fin (2 ^ (2 * n - 2)) → Finset (Finset (Fin n × Fin n)),
      ∀ X Y, ((∃ i, X ∈ L i ∧ Y ∈ R i) ↔ good s t (X ∪ Y)) := by
  classical
  cases n with
  | zero => exact s.elim0
  | succ m =>
    refine ⟨fun i => univ.filter (fun X => ∃ σ, σ (Sum.inl s) = true ∧ σ (Sum.inr t) = false ∧
        sCode s t σ = i ∧ resp X σ),
      fun i => univ.filter (fun Y => ∃ σ, σ (Sum.inl s) = true ∧ σ (Sum.inr t) = false ∧
        sCode s t σ = i ∧ resp Y σ), ?_⟩
    intro X Y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [good_iff_sig]
    constructor
    · rintro ⟨i, ⟨σ, h1, h2, hc, hX⟩, ⟨σ', h1', h2', hc', hY⟩⟩
      have : σ = σ' := sCode_inj s t σ σ' h1 h2 h1' h2' (hc.trans hc'.symm)
      subst this
      exact ⟨σ, (resp_union X Y σ).mpr ⟨hX, hY⟩, h1, h2⟩
    · rintro ⟨σ, hσ, h1, h2⟩
      obtain ⟨hX, hY⟩ := (resp_union X Y σ).mp hσ
      exact ⟨sCode s t σ, ⟨σ, h1, h2, rfl, hX⟩, ⟨σ, h1, h2, rfl, hY⟩⟩

end PEqualNP.Outside.L_lib_2908_aux


namespace PEqualNP.Outside.L_lib_2908_aux

open Finset

noncomputable def XM {n k : ℕ} (S : Setup n k) (hk : 0 < k) (A : Finset (Fin n × Fin n))
    (M : Finset (Fin (32 * k) × Fin (32 * k))) : Finset (Fin n × Fin n) :=
  (S.H hk).filter (· ∈ A) ∪ M.image S.site

noncomputable def YS {n k : ℕ} (S : Setup n k) (hk : 0 < k) (A : Finset (Fin n × Fin n))
    (X Y : Finset (Fin (32 * k))) : Finset (Fin n × Fin n) :=
  (S.H hk).filter (· ∉ A) ∪ X.image S.leftSel ∪ Y.image S.rightSel

lemma XM_union {n k : ℕ} (S : Setup n k) (hk : 0 < k) (A : Finset (Fin n × Fin n))
    (M : Finset (Fin (32 * k) × Fin (32 * k))) (X Y : Finset (Fin (32 * k))) :
    XM S hk A M ∪ YS S hk A X Y = S.G hk M X Y := by
  ext e
  simp only [XM, YS, Setup.G, mem_union, mem_filter]
  by_cases he : e ∈ A <;> tauto

lemma XM_sub {n k : ℕ} (S : Setup n k) (hk : 0 < k) (A : Finset (Fin n × Fin n))
    (C M : Finset (Fin (32 * k) × Fin (32 * k))) (hMC : M ⊆ C) (hCA : ∀ z ∈ C, S.site z ∈ A) :
    XM S hk A M ⊆ A := by
  intro e he
  simp only [XM, mem_union, mem_filter, mem_image] at he
  rcases he with ⟨_, h⟩ | ⟨z, hz, rfl⟩
  · exact h
  · exact hCA z (hMC hz)

lemma YS_sub {n k : ℕ} (S : Setup n k) (hk : 0 < k) (A B : Finset (Fin n × Fin n))
    (hB : ∀ e, e ∈ B ↔ e ∉ A) (hsel : ∀ i, S.leftSel i ∉ A ∧ S.rightSel i ∉ A)
    (X Y : Finset (Fin (32 * k))) : YS S hk A X Y ⊆ B := by
  intro e he
  rw [hB]
  simp only [YS, mem_union, mem_filter, mem_image] at he
  rcases he with (⟨_, h⟩ | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩
  · exact h
  · exact (hsel i).1
  · exact (hsel i).2

def seqs {m : ℕ} (C : Finset (Fin m × Fin m)) (j : ℕ) : Finset (Fin j → Fin m × Fin m) :=
  univ.filter (fun f => (∀ a, f a ∈ C) ∧ ∀ a b, a ≠ b → (f a).1 ≠ (f b).1 ∧ (f a).2 ≠ (f b).2)

lemma mem_seqs {m j : ℕ} (C : Finset (Fin m × Fin m)) (f : Fin j → Fin m × Fin m) :
    f ∈ seqs C j ↔ (∀ a, f a ∈ C) ∧ ∀ a b, a ≠ b → (f a).1 ≠ (f b).1 ∧ (f a).2 ≠ (f b).2 := by
  simp only [seqs, mem_filter, mem_univ, true_and]

def extC {m j : ℕ} (C : Finset (Fin m × Fin m)) (f : Fin j → Fin m × Fin m) :
    Finset (Fin m × Fin m) :=
  C.filter (fun z => ∀ a, z.1 ≠ (f a).1 ∧ z.2 ≠ (f a).2)

lemma extC_card {m j : ℕ} (C : Finset (Fin m × Fin m)) (f : Fin j → Fin m × Fin m) :
    C.card ≤ (extC C f).card + j * (2 * m) := by
  let F : Fin j → Finset (Fin m × Fin m) := fun a =>
    (univ : Finset (Fin m)).image (fun b => ((f a).1, b)) ∪
      (univ : Finset (Fin m)).image (fun b => (b, (f a).2))
  have hsub : C ⊆ extC C f ∪ (univ : Finset (Fin j)).biUnion F := by
    intro z hz
    by_cases h : ∀ a, z.1 ≠ (f a).1 ∧ z.2 ≠ (f a).2
    · exact mem_union_left _ (mem_filter.mpr ⟨hz, h⟩)
    · obtain ⟨a, ha⟩ := not_forall.mp h
      apply mem_union_right
      rw [mem_biUnion]
      refine ⟨a, mem_univ _, ?_⟩
      by_cases h1 : z.1 = (f a).1
      · exact mem_union_left _ (mem_image.mpr ⟨z.2, mem_univ _, Prod.ext h1.symm rfl⟩)
      · have h2 : z.2 = (f a).2 := by
          by_contra h2
          exact ha ⟨h1, h2⟩
        exact mem_union_right _ (mem_image.mpr ⟨z.1, mem_univ _, Prod.ext rfl h2.symm⟩)
  have hF : ∀ a, (F a).card ≤ 2 * m := by
    intro a
    refine (card_union_le _ _).trans ?_
    have e1 : ((univ : Finset (Fin m)).image (fun b => ((f a).1, b))).card ≤ m :=
      card_image_le.trans (by rw [card_univ, Fintype.card_fin])
    have e2 : ((univ : Finset (Fin m)).image (fun b => (b, (f a).2))).card ≤ m :=
      card_image_le.trans (by rw [card_univ, Fintype.card_fin])
    omega
  have hU : ((univ : Finset (Fin j)).biUnion F).card ≤ j * (2 * m) := by
    refine card_biUnion_le.trans ?_
    refine (sum_le_sum (fun a _ => hF a)).trans ?_
    simp
  have := card_le_card hsub
  have := card_union_le (extC C f) ((univ : Finset (Fin j)).biUnion F)
  omega

def consF {m j : ℕ} (z : Fin m × Fin m) (f : Fin j → Fin m × Fin m) : Fin (j + 1) → Fin m × Fin m :=
  Fin.cons z f

lemma consF_zero {m j : ℕ} (z : Fin m × Fin m) (f : Fin j → Fin m × Fin m) : consF z f 0 = z := by
  simp [consF]

lemma consF_succ {m j : ℕ} (z : Fin m × Fin m) (f : Fin j → Fin m × Fin m) (a : Fin j) :
    consF z f a.succ = f a := by
  simp [consF]

lemma seqs_succ {m j : ℕ} (C : Finset (Fin m × Fin m)) (N : ℕ)
    (hN : ∀ f ∈ seqs C j, N ≤ (extC C f).card) :
    (seqs C j).card * N ≤ (seqs C (j + 1)).card := by
  have h1 : (seqs C j).card * N ≤ ((seqs C j).sigma (fun f => extC C f)).card := by
    rw [card_sigma]
    have := card_nsmul_le_sum (seqs C j) (fun f => (extC C f).card) N hN
    simpa [smul_eq_mul, mul_comm] using this
  refine h1.trans (card_le_card_of_injOn (fun p => consF p.2 p.1) ?_ ?_)
  · intro p hp
    simp only [mem_coe, mem_sigma] at hp
    obtain ⟨hp1, hp2⟩ := hp
    rw [mem_seqs] at hp1
    simp only [extC, mem_filter] at hp2
    simp only [mem_coe]
    rw [mem_seqs]
    constructor
    · intro a
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩
      · rw [consF_zero]; exact hp2.1
      · rw [consF_succ]; exact hp1.1 a
    · intro a b hab
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b, rfl⟩
      · exact absurd rfl hab
      · rw [consF_zero, consF_succ]; exact hp2.2 b
      · rw [consF_zero, consF_succ]
        exact ⟨(hp2.2 a).1.symm, (hp2.2 a).2.symm⟩
      · rw [consF_succ, consF_succ]
        exact hp1.2 a b (fun h => hab (by rw [h]))
  · intro p _ q _ hpq
    have hpq' : consF p.2 p.1 = consF q.2 q.1 := hpq
    have h0 := congrFun hpq' 0
    have hs : ∀ a, p.1 a = q.1 a := by
      intro a
      have := congrFun hpq' a.succ
      rwa [consF_succ, consF_succ] at this
    rw [consF_zero, consF_zero] at h0
    exact Sigma.ext (funext hs) (heq_of_eq h0)

lemma seqs_zero {m : ℕ} (C : Finset (Fin m × Fin m)) : 1 ≤ (seqs C 0).card := by
  apply card_pos.mpr
  refine ⟨fun a => a.elim0, ?_⟩
  rw [mem_seqs]
  exact ⟨fun a => a.elim0, fun a => a.elim0⟩

lemma seqs_card {k : ℕ} (C : Finset (Fin (32 * k) × Fin (32 * k)))
    (hC : (32 * k) ^ 2 ≤ 6 * C.card) : ∀ j, j ≤ k → (96 * (k * k)) ^ j ≤ (seqs C j).card := by
  intro j
  induction j with
  | zero => intro _; simpa using seqs_zero C
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    have hN : ∀ f ∈ seqs C j, 96 * (k * k) ≤ (extC C f).card := by
      intro f _
      have h1 := extC_card C f
      have h2 : j * (2 * (32 * k)) = 64 * (j * k) := by ring
      have h3 : (32 * k) ^ 2 = 1024 * (k * k) := by ring
      have h4 : j * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
      omega
    calc (96 * (k * k)) ^ (j + 1) = (96 * (k * k)) ^ j * (96 * (k * k)) := pow_succ _ _
      _ ≤ (seqs C j).card * (96 * (k * k)) := Nat.mul_le_mul_right _ ih'
      _ ≤ (seqs C (j + 1)).card := seqs_succ C _ hN

noncomputable def key {m : ℕ} (z : Fin m × Fin m) : ℕ := (Fintype.equivFin (Fin m × Fin m) z).val

lemma key_inj {m : ℕ} : Function.Injective (@key m) := by
  intro x y h
  exact (Fintype.equivFin (Fin m × Fin m)).injective (Fin.val_injective h)

lemma rank_inj {m : ℕ} {M : Finset (Fin m × Fin m)} {x y : Fin m × Fin m} (hx : x ∈ M) (hy : y ∈ M)
    (h : (M.filter (fun z => key z < key x)).card = (M.filter (fun z => key z < key y)).card) :
    x = y := by
  by_contra hne
  have hk : key x ≠ key y := fun e => hne (key_inj e)
  rcases lt_or_gt_of_ne hk with hlt | hlt
  · have hs : M.filter (fun z => key z < key x) ⊂ M.filter (fun z => key z < key y) := by
      rw [ssubset_iff_of_subset]
      · exact ⟨x, mem_filter.mpr ⟨hx, hlt⟩, fun h' => lt_irrefl _ (mem_filter.mp h').2⟩
      · intro z hz
        rw [mem_filter] at hz ⊢
        exact ⟨hz.1, hz.2.trans hlt⟩
    have := card_lt_card hs
    omega
  · have hs : M.filter (fun z => key z < key y) ⊂ M.filter (fun z => key z < key x) := by
      rw [ssubset_iff_of_subset]
      · exact ⟨y, mem_filter.mpr ⟨hy, hlt⟩, fun h' => lt_irrefl _ (mem_filter.mp h').2⟩
      · intro z hz
        rw [mem_filter] at hz ⊢
        exact ⟨hz.1, hz.2.trans hlt⟩
    have := card_lt_card hs
    omega

lemma rank_lt {m k : ℕ} (f : Fin k → Fin m × Fin m) (a : Fin k) :
    ((univ.image f).filter (fun z => key z < key (f a))).card < k := by
  have hs : (univ.image f).filter (fun z => key z < key (f a)) ⊂ univ.image f := by
    rw [ssubset_iff_of_subset (filter_subset _ _)]
    exact ⟨f a, mem_image_of_mem f (mem_univ a), fun h' => lt_irrefl _ (mem_filter.mp h').2⟩
  have h1 := card_lt_card hs
  have h2 : (univ.image f).card ≤ k := card_image_le.trans (by rw [card_univ, Fintype.card_fin])
  omega

lemma img_props {m j : ℕ} (C : Finset (Fin m × Fin m)) (f : Fin j → Fin m × Fin m)
    (hf : f ∈ seqs C j) : univ.image f ⊆ C ∧ matching (univ.image f) := by
  rw [mem_seqs] at hf
  constructor
  · intro z hz
    obtain ⟨a, _, rfl⟩ := mem_image.mp hz
    exact hf.1 a
  · intro x hx y hy hxy
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := mem_image.mp hy
    by_cases hab : a = b
    · rw [hab]
    · exfalso
      have := hf.2 a b hab
      rcases hxy with h | h
      · exact this.1 h
      · exact this.2 h

lemma lower_one {n k : ℕ} (hk : 0 < k) (hkn : 2048 * k ≤ n) (s t : Fin n)
    (A B : Finset (Fin n × Fin n)) (hB : ∀ e, e ∈ B ↔ e ∉ A)
    (hA : n * n ≤ 3 * A.card) (hBc : n * n ≤ 3 * B.card)
    (P : Finset (Fin n × Fin n) → Finset (Fin n × Fin n) → Prop) (hP : ∀ X Y, thin (X ∪ Y) → P X Y) (h : ℕ)
    (enc : Finset (Fin n × Fin n) → Fin h) (out : Fin h → Finset (Fin n × Fin n) → Bool)
    (hout : ∀ X ⊆ A, ∀ Y ⊆ B, P X Y → (out (enc X) Y = true ↔ good s t (X ∪ Y))) :
    (96 * k) ^ k ≤ h := by
  have hB' : univ \ A = B := by
    ext e; rw [hB, mem_sdiff]; simp
  obtain ⟨S, C, T, hs, ht, hC, hCA, hsel, -, -, -, -⟩ :=
    build_setup n k hk hkn s t A hA (by rw [hB']; exact hBc)
  subst hs ht
  have fool : ∀ M M' : Finset (Fin (32 * k) × Fin (32 * k)), M ⊆ C → M' ⊆ C → matching M →
      matching M' → enc (XM S hk A M) = enc (XM S hk A M') → M ⊆ M' := by
    intro M M' hMC hM'C hM hM' he z hz
    by_contra hz'
    have hY := YS_sub S hk A B hB hsel {z.1} {z.2}
    have e1 := hout _ (XM_sub S hk A C M hMC hCA) _ hY
      (hP _ _ (by rw [XM_union]; exact S.thin_singleton hk hkn M hM z.1 z.2))
    have e2 := hout _ (XM_sub S hk A C M' hM'C hCA) _ hY
      (hP _ _ (by rw [XM_union]; exact S.thin_singleton hk hkn M' hM' z.1 z.2))
    rw [XM_union] at e1 e2
    rw [he] at e1
    have g1 : ¬ good S.s S.t (S.G hk M {z.1} {z.2}) := by
      intro hg
      exact (S.good_iff hk M hM _ _).mp hg ⟨z, hz, mem_singleton_self _, mem_singleton_self _⟩
    have g2 : good S.s S.t (S.G hk M' {z.1} {z.2}) := by
      rw [S.good_iff hk M' hM']
      rintro ⟨w, hw, h1, h2⟩
      rw [mem_singleton] at h1 h2
      exact hz' (by rw [show z = w from Prod.ext h1.symm h2.symm]; exact hw)
    exact g1 (e1.mp (e2.mpr g2))
  let Φ : (Fin k → Fin (32 * k) × Fin (32 * k)) → Fin h × (Fin k → Fin k) := fun f =>
    (enc (XM S hk A (univ.image f)), fun a => ⟨_, rank_lt f a⟩)
  have hinj : Set.InjOn Φ (seqs C k) := by
    intro f hf f' hf' hff
    obtain ⟨hfC, hfm⟩ := img_props C f hf
    obtain ⟨hf'C, hf'm⟩ := img_props C f' hf'
    have hff' := Prod.mk.inj hff
    have hM : univ.image f = univ.image f' :=
      Subset.antisymm (fool _ _ hfC hf'C hfm hf'm hff'.1) (fool _ _ hf'C hfC hf'm hfm hff'.1.symm)
    funext a
    have hr := congrArg Fin.val (congrFun hff'.2 a)
    simp only at hr
    rw [hM] at hr
    exact rank_inj (mem_image_of_mem f' (mem_univ a)) (by rw [← hM]; exact mem_image_of_mem f (mem_univ a))
      hr.symm |>.symm
  have hcard : (seqs C k).card ≤ h * k ^ k := by
    have := card_le_card_of_injOn Φ (fun f _ => mem_coe.mpr (mem_univ (Φ f))) hinj
    simpa [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using this
  have hlow := seqs_card C hC k le_rfl
  have hpow : (96 * (k * k)) ^ k = (96 * k) ^ k * k ^ k := by
    rw [← mul_pow]; ring
  have hkpos : 0 < k ^ k := by positivity
  rw [hpow] at hlow
  exact Nat.le_of_mul_le_mul_right (hlow.trans hcard) hkpos

lemma matching_mono {m : ℕ} {M M' : Finset (Fin m × Fin m)} (h : M ⊆ M') (hM' : matching M') :
    matching M := fun x hx y hy hxy => hM' x (h hx) y (h hy) hxy

lemma lower_cover {n k : ℕ} (hk : 0 < k) (hkn : 2048 * k ≤ n) (s t : Fin n)
    (A B : Finset (Fin n × Fin n)) (hB : ∀ e, e ∈ B ↔ e ∉ A)
    (hA : n * n ≤ 3 * A.card) (hBc : n * n ≤ 3 * B.card)
    (P : Finset (Fin n × Fin n) → Finset (Fin n × Fin n) → Prop) (hP : ∀ X Y, thin (X ∪ Y) → P X Y) (h : ℕ)
    (L R : Fin h → Finset (Finset (Fin n × Fin n)))
    (hLR : ∀ X ⊆ A, ∀ Y ⊆ B, P X Y → ((∃ i, X ∈ L i ∧ Y ∈ R i) ↔ good s t (X ∪ Y))) :
    2 ^ k ≤ h := by
  have hB' : univ \ A = B := by
    ext e; rw [hB, mem_sdiff]; simp
  obtain ⟨S, C, T, hs, ht, -, hCA, hsel, hTC, hTk, hTm, hTd⟩ :=
    build_setup n k hk hkn s t A hA (by rw [hB']; exact hBc)
  subst hs ht
  let Yof : Finset (Fin (32 * k) × Fin (32 * k)) → Finset (Fin n × Fin n) := fun S' =>
    YS S hk A ((T \ S').image Prod.fst) univ
  have hXA : ∀ S', S' ⊆ T → XM S hk A S' ⊆ A := fun S' h' =>
    XM_sub S hk A C S' (h'.trans hTC) hCA
  have hYB : ∀ S', Yof S' ⊆ B := fun S' => YS_sub S hk A B hB hsel _ _
  have hPP : ∀ S1 S2, S1 ⊆ T → P (XM S hk A S1) (Yof S2) := by
    intro S1 S2 h1
    exact hP _ _ (by rw [XM_union]; exact S.thin_aligned hk hkn S1 (fun z hz => hTd z (h1 hz)) _ _)
  have gd : ∀ S', S' ⊆ T → good S.s S.t (XM S hk A S' ∪ Yof S') := by
    intro S' h'
    rw [XM_union, S.good_iff hk S' (matching_mono h' hTm)]
    rintro ⟨z, hz, hz1, -⟩
    obtain ⟨w, hw, hwz⟩ := mem_image.mp hz1
    have hw' := mem_sdiff.mp hw
    have := hTm w hw'.1 z (h' hz) (Or.inl hwz)
    rw [this] at hw'
    exact hw'.2 hz
  have bad : ∀ S1 S2, S1 ⊆ T → ∀ z ∈ S1, z ∉ S2 → ¬ good S.s S.t (XM S hk A S1 ∪ Yof S2) := by
    intro S1 S2 h1 z hz hz2 hg
    rw [XM_union, S.good_iff hk S1 (matching_mono h1 hTm)] at hg
    exact hg ⟨z, hz, mem_image_of_mem _ (mem_sdiff.mpr ⟨h1 hz, hz2⟩), mem_univ _⟩
  have ex : ∀ S', S' ⊆ T → ∃ i, XM S hk A S' ∈ L i ∧ Yof S' ∈ R i := fun S' h' =>
    (hLR _ (hXA S' h') _ (hYB S') (hPP S' S' h')).mpr (gd S' h')
  obtain ⟨i0, -⟩ := ex ∅ (empty_subset _)
  haveI : Nonempty (Fin h) := ⟨i0⟩
  choose! idx hidx using ex
  have sub : ∀ S1 S2, S1 ⊆ T → S2 ⊆ T → idx S1 = idx S2 → S1 ⊆ S2 := by
    intro S1 S2 h1 h2 he z hz
    by_contra hz2
    have := (hLR _ (hXA S1 h1) _ (hYB S2) (hPP S1 S2 h1)).mp
      ⟨idx S1, (hidx S1 h1).1, by rw [he]; exact (hidx S2 h2).2⟩
    exact bad S1 S2 h1 z hz hz2 this
  have hinj : Set.InjOn idx (T.powerset : Set _) := by
    intro S1 h1 S2 h2 he
    rw [mem_coe, mem_powerset] at h1 h2
    exact Subset.antisymm (sub S1 S2 h1 h2 he) (sub S2 S1 h2 h1 he.symm)
  have := card_le_card_of_injOn idx (fun S' _ => mem_coe.mpr (mem_univ (idx S'))) hinj
  rw [card_powerset, hTk, card_univ, Fintype.card_fin] at this
  exact this

end PEqualNP.Outside.L_lib_2908_aux


namespace PEqualNP.Outside.L_lib_2908_aux

open Finset

lemma mem_compl_g {α : Type*} [Fintype α] {d : DecidableEq α} {s : Finset α} {a : α} :
    a ∈ sᶜ ↔ a ∉ s := Finset.mem_compl

lemma upper_one_g {n : ℕ} {d : DecidableEq (Fin n × Fin n)} (s t : Fin n) :
    ∃ (enc : Finset (Fin n × Fin n) → Fin ((2 * n) ^ (2 * n)))
      (out : Fin ((2 * n) ^ (2 * n)) → Finset (Fin n × Fin n) → Bool),
      ∀ X Y, (out (enc X) Y = true ↔ good s t (X ∪ Y)) := by
  obtain rfl : d = (fun a b => instDecidableEqProd a b) := Subsingleton.elim _ _
  exact upper_one s t

lemma upper_cover_g {n : ℕ} {d : DecidableEq (Fin n × Fin n)} (s t : Fin n) :
    ∃ L R : Fin (2 ^ (2 * n - 2)) → Finset (Finset (Fin n × Fin n)),
      ∀ X Y, ((∃ i, X ∈ L i ∧ Y ∈ R i) ↔ good s t (X ∪ Y)) := by
  obtain rfl : d = (fun a b => instDecidableEqProd a b) := Subsingleton.elim _ _
  exact upper_cover s t

lemma lower_one_g {n k : ℕ} {d : DecidableEq (Fin n × Fin n)} (hk : 0 < k) (hkn : 2048 * k ≤ n)
    (s t : Fin n) (A B : Finset (Fin n × Fin n)) (hB : ∀ e, e ∈ B ↔ e ∉ A)
    (hA : n * n ≤ 3 * A.card) (hBc : n * n ≤ 3 * B.card)
    (P : Finset (Fin n × Fin n) → Finset (Fin n × Fin n) → Prop) (hP : ∀ X Y, thin (X ∪ Y) → P X Y) (h : ℕ)
    (enc : Finset (Fin n × Fin n) → Fin h) (out : Fin h → Finset (Fin n × Fin n) → Bool)
    (hout : ∀ X ⊆ A, ∀ Y ⊆ B, P X Y → (out (enc X) Y = true ↔ good s t (X ∪ Y))) :
    (96 * k) ^ k ≤ h := by
  obtain rfl : d = (fun a b => instDecidableEqProd a b) := Subsingleton.elim _ _
  exact lower_one hk hkn s t A B hB hA hBc P hP h enc out hout

lemma lower_cover_g {n k : ℕ} {d : DecidableEq (Fin n × Fin n)} (hk : 0 < k) (hkn : 2048 * k ≤ n)
    (s t : Fin n) (A B : Finset (Fin n × Fin n)) (hB : ∀ e, e ∈ B ↔ e ∉ A)
    (hA : n * n ≤ 3 * A.card) (hBc : n * n ≤ 3 * B.card)
    (P : Finset (Fin n × Fin n) → Finset (Fin n × Fin n) → Prop) (hP : ∀ X Y, thin (X ∪ Y) → P X Y) (h : ℕ)
    (L R : Fin h → Finset (Finset (Fin n × Fin n)))
    (hLR : ∀ X ⊆ A, ∀ Y ⊆ B, P X Y → ((∃ i, X ∈ L i ∧ Y ∈ R i) ↔ good s t (X ∪ Y))) :
    2 ^ k ≤ h := by
  obtain rfl : d = (fun a b => instDecidableEqProd a b) := Subsingleton.elim _ _
  exact lower_cover hk hkn s t A B hB hA hBc P hP h L R hLR

end PEqualNP.Outside.L_lib_2908_aux

open PEqualNP.Outside.L_lib_2908_aux in
theorem PEqualNP.Outside.L_lib_2908 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : ℕ,
  let V := Fin n
  let E := V × V
  ∀ s t : V,
  let good := fun D : Finset E =>
    ∃ (c p : Fin 3) (l r : V → Fin 3), c ≠ p ∧ l s ≠ p ∧ r t ≠ p ∧
      (∀ i, l i ≠ c ∧ r i ≠ c) ∧ ∀ e ∈ D, l e.1 ≠ r e.2
  let thin := fun D : Finset E =>
    (∀ i : V, (D.filter (fun e => e.1 = i)).card ≤ 3 ∧
      (D.filter (fun e => e.2 = i)).card ≤ 3) ∧
    ∃ f : (V ⊕ V) ≃ Fin (2*n), ∀ e ∈ D,
      Nat.dist (f (Sum.inl e.1)).val (f (Sum.inr e.2)).val ≤ 32
  let one := fun (A : Finset E) (h : ℕ) (P : Finset E → Prop) =>
    ∃ (enc : Finset E → Fin h) (out : Fin h → Finset E → Bool),
      ∀ X ⊆ A, ∀ Y ⊆ Aᶜ, P (X ∪ Y) → (out (enc X) Y = true ↔ good (X ∪ Y))
  let cover := fun (A : Finset E) (h : ℕ) (P : Finset E → Prop) =>
    ∃ L R : Fin h → Finset (Finset E), ∀ X ⊆ A, ∀ Y ⊆ Aᶜ, P (X ∪ Y) →
      ((∃ i, X ∈ L i ∧ Y ∈ R i) ↔ good (X ∪ Y))
  (∀ A, one A ((2*n)^(2*n)) (fun _ => True) ∧
    cover A (2^(2*n-2)) (fun _ => True)) ∧
  ∀ (k : ℕ) (A : Finset E), 0 < k → 2048*k ≤ n →
    n*n ≤ 3*A.card → n*n ≤ 3*Aᶜ.card → ∀ h : ℕ,
      (one A h thin → (96*k)^k ≤ h) ∧ (cover A h thin → 2^k ≤ h)) := by
  intro n
  dsimp only
  intro s t
  refine ⟨fun A => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨enc, out, h⟩ := upper_one_g s t
    exact ⟨enc, out, fun X _ Y _ _ => h X Y⟩
  · obtain ⟨L, R, h⟩ := upper_cover_g s t
    exact ⟨L, R, fun X _ Y _ _ => h X Y⟩
  · intro k A hk hkn hA hAc h
    refine ⟨fun hone => ?_, fun hcov => ?_⟩
    · obtain ⟨enc, out, hout⟩ := hone
      refine lower_one_g hk hkn s t A _ ?_ hA hAc _ ?_ h enc out hout
      · intro e; exact mem_compl_g
      · intro X Y hD
        obtain ⟨h1, f, hf⟩ := hD
        exact ⟨fun i => ⟨by convert (h1 i).1, by convert (h1 i).2⟩, f, hf⟩
    · obtain ⟨L, R, hLR⟩ := hcov
      refine lower_cover_g hk hkn s t A _ ?_ hA hAc _ ?_ h L R hLR
      · intro e; exact mem_compl_g
      · intro X Y hD
        obtain ⟨h1, f, hf⟩ := hD
        exact ⟨fun i => ⟨by convert (h1 i).1, by convert (h1 i).2⟩, f, hf⟩
