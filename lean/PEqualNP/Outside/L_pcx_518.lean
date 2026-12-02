import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace PEqualNP.Outside.L_pcx_518

open scoped BigOperators Classical

noncomputable section

abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Input (n k : ℕ) := Fin k → Finset (Edge n)

abbrev Shape (n : ℕ) :=
  {s : Finset (Fin n) × Finset (Fin n) // s.1.card + s.2.card = n + 1}

def rows {n : ℕ} (s : Shape n) : Finset (Fin n) := s.val.1
def cols {n : ℕ} (s : Shape n) : Finset (Fin n) := s.val.2

lemma shape_sum {n : ℕ} (s : Shape n) : (rows s).card + (cols s).card = n + 1 :=
  s.property

lemma card_fin_le {n : ℕ} (s : Finset (Fin n)) : s.card ≤ n := by
  simpa only [Fintype.card_fin] using s.card_le_univ

lemma rows_pos {n : ℕ} (s : Shape n) : 0 < (rows s).card := by
  have := shape_sum s
  have := card_fin_le (cols s)
  omega

lemma cols_pos {n : ℕ} (s : Shape n) : 0 < (cols s).card := by
  have := shape_sum s
  have := card_fin_le (rows s)
  omega

lemma shape_eq {n : ℕ} {s t : Shape n} (hr : rows s = rows t) (hc : cols s = cols t) :
    s = t :=
  Subtype.ext (Prod.ext hr hc)

lemma shape_eq_of_subset {n : ℕ} {s t : Shape n} (hr : rows s ⊆ rows t)
    (hc : cols s ⊆ cols t) : s = t := by
  have h₁ := Finset.card_le_card hr
  have h₂ := Finset.card_le_card hc
  have h₃ := shape_sum s
  have h₄ := shape_sum t
  exact shape_eq (Finset.eq_of_subset_of_card_le hr (by omega))
    (Finset.eq_of_subset_of_card_le hc (by omega))

def cells {n : ℕ} (s : Shape n) : Finset (Edge n) := (rows s).product (cols s)

lemma mem_cells {n : ℕ} {s : Shape n} {e : Edge n} :
    e ∈ cells s ↔ e.1 ∈ rows s ∧ e.2 ∈ cols s :=
  Finset.mem_product

lemma shape_eq_of_cells_subset {n : ℕ} {s t : Shape n} (h : cells s ⊆ cells t) : s = t := by
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (rows_pos s)
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (cols_pos s)
  apply shape_eq_of_subset
  · intro a ha
    exact (mem_cells.mp (h ((mem_cells (e := (a, v))).mpr ⟨ha, hv⟩))).1
  · intro b hb
    exact (mem_cells.mp (h ((mem_cells (e := (u, b))).mpr ⟨hu, hb⟩))).2

def blocked {n k : ℕ} (x : Input n k) : Prop :=
  ¬ ∃ p : Equiv.Perm (Fin n), ∀ (u : Fin n) (j : Fin k), (u, p u) ∉ x j

lemma blocked_iff {n k : ℕ} (x : Input n k) :
    blocked x ↔ ∃ s : Shape n, ∀ e ∈ cells s, ∃ j, e ∈ x j := by
  classical
  constructor
  · intro h
    let t (u : Fin n) := Finset.univ.filter fun v : Fin n => ∀ j : Fin k, (u, v) ∉ x j
    have hHall : ¬ ∀ A : Finset (Fin n), A.card ≤ (A.biUnion t).card := by
      intro hH
      obtain ⟨f, hi, hf⟩ :=
        (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hH
      exact h ⟨Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩,
        fun u => (Finset.mem_filter.mp (hf u)).2⟩
    push Not at hHall
    obtain ⟨A, hA⟩ := hHall
    have hAc := card_fin_le A
    have hcap : n + 1 - A.card ≤ (A.biUnion t)ᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq hcap
    refine ⟨⟨(A, B), by dsimp; omega⟩, ?_⟩
    intro e he
    have hu : e.1 ∈ A := (mem_cells.mp he).1
    have hv : e.2 ∉ A.biUnion t := Finset.mem_compl.mp (hB (mem_cells.mp he).2)
    by_contra hn
    push Not at hn
    exact hv (Finset.mem_biUnion.mpr ⟨e.1, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩⟩)
  · rintro ⟨s, hs⟩ ⟨p, hp⟩
    have hsub : (rows s).image p ⊆ (cols s)ᶜ := by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      apply Finset.mem_compl.mpr
      intro hv
      obtain ⟨j, hj⟩ := hs (u, p u) (mem_cells.mpr ⟨hu, hv⟩)
      exact hp u j hj
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ p.injective, Finset.card_compl, Fintype.card_fin] at hcard
    have := shape_sum s
    have := card_fin_le (cols s)
    omega

abbrev Color (k : ℕ) {n : ℕ} (s : Shape n) := (↥(cells s) → Fin k)
abbrev Witness (n k : ℕ) := Σ s : Shape n, Color k s

def assigned {n k : ℕ} (q : Witness n k) : Input n k :=
  fun j => (cells q.1).filter fun e => ∃ h : e ∈ cells q.1, q.2 ⟨e, h⟩ = j

lemma assigned_subset {n k : ℕ} (q : Witness n k) (j : Fin k) :
    assigned q j ⊆ cells q.1 :=
  Finset.filter_subset _ _

lemma assigned_mem {n k : ℕ} (q : Witness n k) {e : Edge n} (h : e ∈ cells q.1) (j : Fin k) :
    e ∈ assigned q j ↔ q.2 ⟨e, h⟩ = j := by
  simp only [assigned, Finset.mem_filter]
  exact ⟨fun ⟨_, _, hv⟩ => hv, fun hv => ⟨h, h, hv⟩⟩

lemma blocked_iff_witness {n k : ℕ} (x : Input n k) :
    blocked x ↔ ∃ q : Witness n k, ∀ j, assigned q j ⊆ x j := by
  rw [blocked_iff]
  constructor
  · rintro ⟨s, hs⟩
    let f : Color k s := fun e => Classical.choose (hs e e.property)
    refine ⟨⟨s, f⟩, ?_⟩
    intro j e he
    have hin := assigned_subset _ _ he
    have hj := (assigned_mem ⟨s, f⟩ hin j).mp he
    exact hj ▸ Classical.choose_spec (hs e hin)
  · rintro ⟨q, hq⟩
    exact ⟨q.1, fun e he => ⟨q.2 ⟨e, he⟩, hq _ ((assigned_mem q he _).mpr rfl)⟩⟩

lemma blocked_assigned {n k : ℕ} (q : Witness n k) : blocked (assigned q) :=
  (blocked_iff_witness _).mpr ⟨q, fun _ => Finset.Subset.refl _⟩

def Covers (n k s : ℕ) : Prop :=
  ∃ P : Fin s → Fin k → Finset (Edge n) → Prop,
    ∀ x, blocked x ↔ ∃ h, ∀ j, P h j (x j)

lemma indexed_cover {n k : ℕ} {I : Type} [Fintype I]
    (P : I → Fin k → Finset (Edge n) → Prop)
    (hP : ∀ x, blocked x ↔ ∃ h, ∀ j, P h j (x j)) :
    Covers n k (Fintype.card I) := by
  let e := Fintype.equivFin I
  refine ⟨fun h => P (e.symm h), fun x => (hP x).trans ?_⟩
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨e h, by simpa only [Equiv.symm_apply_apply] using hh⟩
  · rintro ⟨h, hh⟩
    exact ⟨e.symm h, hh⟩

lemma covers_mono {n k s t : ℕ} (hk : 0 < k) (hst : s ≤ t) (hs : Covers n k s) :
    Covers n k t := by
  obtain ⟨P, hP⟩ := hs
  refine ⟨fun h j z => ∃ hi : h.val < s, P ⟨h.val, hi⟩ j z, fun x => (hP x).trans ?_⟩
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨⟨h.val, h.isLt.trans_le hst⟩, fun j => ⟨h.isLt, hh j⟩⟩
  · rintro ⟨h, hh⟩
    obtain ⟨hi, _⟩ := hh ⟨0, hk⟩
    exact ⟨⟨h.val, hi⟩, fun j => by obtain ⟨_, hj⟩ := hh j; exact hj⟩

def total (n k : ℕ) : ℕ :=
  (Finset.range n).sum (fun i =>
    n.choose (i + 1) * n.choose (n - i) * k ^ ((i + 1) * (n - i)))

abbrev Slice (n a : ℕ) := {A : Finset (Fin n) // A.card = a}
abbrev Rank (n : ℕ) (i : Fin n) := Slice n (i.val + 1) × Slice n (n - i.val)

def rankShape {n : ℕ} {i : Fin n} (p : Rank n i) : Shape n :=
  ⟨(p.1.val, p.2.val), by dsimp; rw [p.1.property, p.2.property]; omega⟩

def rankIndex {n : ℕ} (s : Shape n) : Fin n :=
  ⟨(rows s).card - 1, by have := card_fin_le (rows s); have := rows_pos s; omega⟩

def rankPair {n : ℕ} (s : Shape n) : Rank n (rankIndex s) :=
  ⟨⟨rows s, by have := rows_pos s; change _ = (rows s).card - 1 + 1; omega⟩,
    ⟨cols s, by have := shape_sum s; have := rows_pos s; change _ = n - ((rows s).card - 1); omega⟩⟩

lemma rank_heq {n : ℕ} {i j : Fin n} (h : i = j) (p : Rank n i) (q : Rank n j)
    (h₁ : p.1.val = q.1.val) (h₂ : p.2.val = q.2.val) : HEq p q := by
  subst j
  exact heq_of_eq (Prod.ext (Subtype.ext h₁) (Subtype.ext h₂))

def rankEquiv (n : ℕ) : Shape n ≃ Σ i : Fin n, Rank n i where
  toFun s := ⟨rankIndex s, rankPair s⟩
  invFun p := rankShape p.2
  left_inv s := shape_eq rfl rfl
  right_inv := by
    rintro ⟨i, A, B⟩
    have hi : rankIndex (rankShape (A, B)) = i := by
      apply Fin.ext
      change A.val.card - 1 = i.val
      rw [A.property]
      omega
    exact Sigma.ext hi (rank_heq hi _ _ rfl rfl)

lemma color_card {n k : ℕ} (s : Shape n) :
    Fintype.card (Color k s) = k ^ ((rows s).card * (cols s).card) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  exact congrArg (k ^ ·) (Finset.card_product (rows s) (cols s))

lemma witness_card (n k : ℕ) : Fintype.card (Witness n k) = total n k := by
  rw [Fintype.card_sigma]
  simp_rw [color_card]
  calc
    _ = ∑ p : Σ i : Fin n, Rank n i,
        k ^ ((rows (rankShape p.2)).card * (cols (rankShape p.2)).card) := by
      exact (Equiv.sum_comp (rankEquiv n).symm _).symm
    _ = ∑ i : Fin n, n.choose (i.val + 1) * n.choose (n - i.val) *
        k ^ ((i.val + 1) * (n - i.val)) := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      have he (p : Rank n i) :
          k ^ ((rows (rankShape p)).card * (cols (rankShape p)).card) =
            k ^ ((i.val + 1) * (n - i.val)) := by
        change k ^ (p.1.val.card * p.2.val.card) = _
        rw [p.1.property, p.2.property]
      simp_rw [he]
      simp [Fintype.card_prod, nsmul_eq_mul]
    _ = total n k := by
      exact Fin.sum_univ_eq_sum_range
        (fun i : ℕ => n.choose (i + 1) * n.choose (n - i) * k ^ ((i + 1) * (n - i))) n

lemma covers_total (n k : ℕ) : Covers n k (total n k) := by
  rw [← witness_card]
  exact indexed_cover (fun q j z => assigned q j ⊆ z) blocked_iff_witness

lemma minimum_cover {n k : ℕ} (hk : 0 < k) :
    ∃ R : ℕ, (∀ s, Covers n k s ↔ R ≤ s) ∧ R ≤ total n k := by
  let h : ∃ s, Covers n k s := ⟨_, covers_total n k⟩
  refine ⟨Nat.find h, fun s => ⟨Nat.find_min' h, ?_⟩, Nat.find_min' h (covers_total n k)⟩
  intro hs
  exact covers_mono hk hs (Nat.find_spec h)

abbrev Line (n : ℕ) := Fin n ⊕ Fin n

def hits {n : ℕ} : Line n → Edge n → Prop
  | .inl u, e => e.1 = u
  | .inr v, e => e.2 = v

def present {n : ℕ} (s : Shape n) : Line n → Prop
  | .inl u => u ∈ rows s
  | .inr v => v ∈ cols s

def across {n : ℕ} (s : Shape n) : Line n → Finset (Fin n)
  | .inl _ => cols s
  | .inr _ => rows s

lemma present_of_hits {n : ℕ} {s : Shape n} {l : Line n} {e : Edge n}
    (he : e ∈ cells s) (hl : hits l e) : present s l := by
  cases l with
  | inl u =>
    change e.1 = u at hl
    exact hl ▸ (mem_cells.mp he).1
  | inr v =>
    change e.2 = v at hl
    exact hl ▸ (mem_cells.mp he).2

def linePart {n : ℕ} (s : Shape n) (l : Line n) : Finset (Edge n) :=
  (cells s).filter (hits l)

lemma linePart_card {n : ℕ} {s : Shape n} {l : Line n} (h : present s l) :
    (linePart s l).card = (across s l).card := by
  cases l with
  | inl u =>
    change u ∈ rows s at h
    have he : linePart s (.inl u) = ({u} : Finset (Fin n)) ×ˢ cols s := by
      ext e
      simp only [linePart, Finset.mem_filter, mem_cells, hits, Finset.mem_product,
        Finset.mem_singleton]
      constructor
      · exact fun ⟨⟨_, hv⟩, hu⟩ => ⟨hu, hv⟩
      · exact fun ⟨hu, hv⟩ => ⟨⟨hu.symm ▸ h, hv⟩, hu⟩
    rw [he]
    simpa only [Finset.card_singleton, one_mul, across] using
      Finset.card_product ({u} : Finset (Fin n)) (cols s)
  | inr v =>
    change v ∈ cols s at h
    have he : linePart s (.inr v) = rows s ×ˢ ({v} : Finset (Fin n)) := by
      ext e
      simp only [linePart, Finset.mem_filter, mem_cells, hits, Finset.mem_product,
        Finset.mem_singleton]
      constructor
      · exact fun ⟨⟨hu, _⟩, hv⟩ => ⟨hu, hv⟩
      · exact fun ⟨hu, hv⟩ => ⟨⟨hu, hv.symm ▸ h⟩, hv⟩
    rw [he]
    simpa only [Finset.card_singleton, mul_one, across] using
      Finset.card_product (rows s) ({v} : Finset (Fin n))

def lineFin {n : ℕ} (s : Shape n) (l : Line n) : Finset ↥(cells s) :=
  Finset.univ.filter fun e => hits l e.val

def edgeEmbedding {n : ℕ} (s : Shape n) : ↥(cells s) ↪ Edge n :=
  ⟨Subtype.val, Subtype.val_injective⟩

lemma map_lineFin {n : ℕ} (s : Shape n) (l : Line n) :
    (lineFin s l).map (edgeEmbedding s) = linePart s l := by
  ext e
  simp only [lineFin, linePart, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨f, hf⟩, hl, rfl⟩
    exact ⟨hf, hl⟩
  · rintro ⟨he, hl⟩
    exact ⟨⟨e, he⟩, hl, rfl⟩

lemma lineFin_card_le {n : ℕ} (s : Shape n) (l : Line n) :
    (lineFin s l).card ≤ (across s l).card := by
  rw [← Finset.card_map (f := edgeEmbedding s), map_lineFin]
  by_cases h : present s l
  · rw [linePart_card h]
  · have he : linePart s l = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he =>
      h (present_of_hits (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2)
    simp only [he, Finset.card_empty, Nat.zero_le]

def batch {k : ℕ} (j : Fin k) : Bool := decide (j.val < k / 2)

def countColor {α : Type} {k : ℕ} (L : Finset α) (b : Bool) (f : α → Fin k) : ℕ :=
  (L.filter fun e => batch (f e) = b).card

def picked {n k : ℕ} (q : Witness n k) (l : Line n) (b : Bool) : Finset (Edge n) :=
  ((lineFin q.1 l).filter fun e => batch (q.2 e) = b).map (edgeEmbedding q.1)

lemma picked_card {n k : ℕ} (q : Witness n k) (l : Line n) (b : Bool) :
    (picked q l b).card = countColor (lineFin q.1 l) b q.2 :=
  Finset.card_map _

lemma picked_present {n k : ℕ} {q : Witness n k} {l : Line n} {b : Bool} {e : Edge n}
    (h : e ∈ picked q l b) : present q.1 l := by
  obtain ⟨⟨a, ha⟩, hp, rfl⟩ := Finset.mem_map.mp h
  exact present_of_hits ha ((Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)

lemma mem_picked_of_assigned {n k : ℕ} {q : Witness n k} {l : Line n} {e : Edge n} {j : Fin k}
    (he : e ∈ assigned q j) (hl : hits l e) :
    e ∈ picked q l (batch j) := by
  have hm := assigned_subset q j he
  have hj := (assigned_mem q hm j).mp he
  exact Finset.mem_map.mpr ⟨⟨e, hm⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩, congrArg batch hj⟩, rfl⟩

def Central {n : ℕ} (s : Shape n) : Prop :=
  100 * (rows s).card ≤ 51 * n ∧ 100 * (cols s).card ≤ 51 * n

def Balanced {n k : ℕ} (s : Shape n) (f : Color k s) : Prop :=
  ∀ l : Line n, 100 * countColor (lineFin s l) true f ≤ 27 * n ∧
    100 * countColor (lineFin s l) false f ≤ 35 * n

def Good {n k : ℕ} (q : Witness n k) : Prop :=
  Central q.1 ∧ Balanced q.1 q.2

def splice {n k : ℕ} (x y : Input n k) (p : Fin k → Prop) : Input n k :=
  fun j => if p j then x j else y j

lemma batch_splice_shape {n k : ℕ} {q r : Witness n k}
    (hq : Balanced q.1 q.2) (hr : Balanced r.1 r.2)
    (h : blocked (splice (assigned q) (assigned r) (fun j => batch j = true))) :
    q.1 = r.1 := by
  obtain ⟨t, ht⟩ := (blocked_iff _).mp h
  have coverLine (l : Line n) : linePart t l ⊆ picked q l true ∪ picked r l false := by
    intro e he
    obtain ⟨he, hl⟩ := Finset.mem_filter.mp he
    obtain ⟨j, hj⟩ := ht e he
    cases hb : batch j with
    | false =>
      have hm : e ∈ assigned r j := by simpa only [splice, hb, Bool.false_eq_true, if_false] using hj
      exact Finset.mem_union.mpr (Or.inr (hb ▸ mem_picked_of_assigned hm hl))
    | true =>
      have hm : e ∈ assigned q j := by simpa only [splice, hb, if_true] using hj
      exact Finset.mem_union.mpr (Or.inl (hb ▸ mem_picked_of_assigned hm hl))
  have acrossBound (l : Line n) (hl : present t l) : 100 * (across t l).card ≤ 62 * n := by
    have hb := (Finset.card_le_card (coverLine l)).trans (Finset.card_union_le _ _)
    rw [linePart_card hl, picked_card, picked_card] at hb
    have h₁ := (hq l).1
    have h₂ := (hr l).2
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (rows_pos t)
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (cols_pos t)
  have hc : 100 * (cols t).card ≤ 62 * n := acrossBound (.inl u) hu
  have ha : 100 * (rows t).card ≤ 62 * n := acrossBound (.inr v) hv
  have hsize := shape_sum t
  have both (l : Line n) (hl : present t l) : present q.1 l ∧ present r.1 l := by
    have large : 35 * n < 100 * (across t l).card := by
      cases l <;> simp only [across] <;> omega
    constructor
    · by_contra hn
      have sub : linePart t l ⊆ picked r l false := fun e he =>
        (Finset.mem_union.mp (coverLine l he)).resolve_left fun hm => hn (picked_present hm)
      have hb := Finset.card_le_card sub
      rw [linePart_card hl, picked_card] at hb
      have := (hr l).2
      omega
    · by_contra hn
      have sub : linePart t l ⊆ picked q l true := fun e he =>
        (Finset.mem_union.mp (coverLine l he)).resolve_right fun hm => hn (picked_present hm)
      have hb := Finset.card_le_card sub
      rw [linePart_card hl, picked_card] at hb
      have := (hq l).1
      omega
  exact (shape_eq_of_subset (fun u hu => (both (.inl u) hu).1)
    (fun v hv => (both (.inr v) hv).1)).symm.trans
    (shape_eq_of_subset (fun u hu => (both (.inl u) hu).2) (fun v hv => (both (.inr v) hv).2))

lemma same_shape_splice {n k : ℕ} {s : Shape n} {f g : Color k s} (h : f ≠ g) :
    ∃ p : Fin k → Prop, ¬ blocked (splice (assigned ⟨s, f⟩) (assigned ⟨s, g⟩) p) := by
  have hex : ∃ e, f e ≠ g e := by
    by_contra hn
    push Not at hn
    exact h (funext hn)
  obtain ⟨⟨e, he⟩, hne⟩ := hex
  let j₀ := f ⟨e, he⟩
  let p : Fin k → Prop := fun j => j ≠ j₀
  refine ⟨p, ?_⟩
  intro hb
  obtain ⟨t, ht⟩ := (blocked_iff _).mp hb
  have hts : t = s := by
    apply shape_eq_of_cells_subset
    intro a ha
    obtain ⟨j, hj⟩ := ht a ha
    by_cases hj₀ : p j
    · exact assigned_subset ⟨s, f⟩ j (by simpa only [splice, if_pos hj₀] using hj)
    · exact assigned_subset ⟨s, g⟩ j (by simpa only [splice, if_neg hj₀] using hj)
  subst t
  obtain ⟨j, hj⟩ := ht e he
  by_cases hj₀ : p j
  · have hm : e ∈ assigned ⟨s, f⟩ j := by simpa only [splice, if_pos hj₀] using hj
    exact hj₀ ((assigned_mem ⟨s, f⟩ he j).mp hm).symm
  · have hm : e ∈ assigned ⟨s, g⟩ j := by simpa only [splice, if_neg hj₀] using hj
    exact hne (((assigned_mem ⟨s, g⟩ he j).mp hm).trans (not_not.mp hj₀)).symm

lemma good_splice {n k : ℕ} (q r : Witness n k) (hq : Good q) (hr : Good r) (hne : q ≠ r) :
    ∃ p : Fin k → Prop, ¬ blocked (splice (assigned q) (assigned r) p) := by
  rcases q with ⟨s, f⟩
  rcases r with ⟨t, g⟩
  by_cases h : s = t
  · subst t
    exact same_shape_splice fun hf => hne (by subst g; rfl)
  · exact ⟨fun j => batch j = true, fun hb => h (batch_splice_shape hq.2 hr.2 hb)⟩

lemma good_le_cover {n k m : ℕ} (hc : Covers n k m) :
    Fintype.card {q : Witness n k // Good q} ≤ m := by
  obtain ⟨P, hP⟩ := hc
  have hx (q : {q : Witness n k // Good q}) : ∃ h, ∀ j, P h j (assigned q.val j) :=
    (hP _).mp (blocked_assigned q.val)
  let f (q : {q : Witness n k // Good q}) := Classical.choose (hx q)
  have hi : Function.Injective f := by
    intro q r he
    by_contra hne
    obtain ⟨p, hp⟩ := good_splice q.val r.val q.property r.property
      (fun h => hne (Subtype.ext h))
    apply hp
    refine (hP _).mpr ⟨f q, fun j => ?_⟩
    by_cases h : p j
    · simpa only [splice, if_pos h] using Classical.choose_spec (hx q) j
    · rw [splice, if_neg h, he]
      exact Classical.choose_spec (hx r) j
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hi

def batchCap (b : Bool) : ℚ := if b then 41 / 40 else 31 / 30
def cutoff (b : Bool) : ℕ := if b then 27 else 35
def tilt : ℚ := 21 / 20

lemma tilt_one : 1 ≤ tilt := by norm_num [tilt]
lemma tilt_pos : 0 < tilt := zero_lt_one.trans_le tilt_one

lemma batch_true_card (k : ℕ) :
    (Finset.univ.filter fun j : Fin k => batch j = true).card = k / 2 := by
  let e : Fin (k / 2) ≃ {j : Fin k // batch j = true} :=
    { toFun := fun i => ⟨⟨i.val, i.isLt.trans_le (Nat.div_le_self k 2)⟩, by
        simp only [batch, decide_eq_true_eq]; exact i.isLt⟩
      invFun := fun j => ⟨j.val.val, of_decide_eq_true j.property⟩
      left_inv := fun i => Fin.ext rfl
      right_inv := fun j => Subtype.ext (Fin.ext rfl) }
  rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fin]

lemma batch_false_card (k : ℕ) :
    (Finset.univ.filter fun j : Fin k => batch j = false).card = k - k / 2 := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin k))) (p := fun j => batch j = true)
  rw [batch_true_card, Finset.card_univ, Fintype.card_fin] at h
  simp only [Bool.not_eq_true] at h
  omega

lemma weight_sum (k : ℕ) (hk : 2 ≤ k) (b : Bool) :
    (∑ j : Fin k, if batch j = b then tilt else (1 : ℚ)) ≤ (k : ℚ) * batchCap b := by
  have hs :
      (∑ j : Fin k, if batch j = b then tilt else (1 : ℚ)) =
        (k : ℚ) + ((Finset.univ.filter fun j : Fin k => batch j = b).card : ℚ) * (1 / 20) := by
    calc
      _ = ∑ j : Fin k, ((1 : ℚ) + if batch j = b then 1 / 20 else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        split <;> norm_num [tilt, *]
      _ = _ := by
        simp [Finset.sum_add_distrib, Finset.sum_ite, nsmul_eq_mul]
  rw [hs]
  cases b with
  | true =>
    rw [batch_true_card]
    have h : 2 * (k / 2) ≤ k := by omega
    have h' : 2 * ((k / 2 : ℕ) : ℚ) ≤ (k : ℚ) := by exact_mod_cast h
    norm_num [batchCap]
    linarith only [h']
  | false =>
    rw [batch_false_card]
    have h : 3 * (k - k / 2) ≤ 2 * k := by omega
    have h' : 3 * ((k - k / 2 : ℕ) : ℚ) ≤ 2 * (k : ℚ) := by exact_mod_cast h
    norm_num [batchCap]
    linarith only [h']

def weighted {α : Type} {k : ℕ} (L : Finset α) (b : Bool) (a : α) (j : Fin k) : ℚ :=
  if a ∈ L ∧ batch j = b then tilt else 1

lemma weighted_prod {α : Type} [Fintype α] {k : ℕ} (L : Finset α) (b : Bool)
    (f : α → Fin k) :
    (∏ a, weighted L b a (f a)) = tilt ^ countColor L b f := by
  have hf : (Finset.univ.filter fun a => a ∈ L ∧ batch (f a) = b) =
      L.filter fun a => batch (f a) = b := by ext; simp
  simp only [weighted, Finset.prod_ite, Finset.prod_const, one_pow, mul_one,
    hf, countColor]

lemma moment_bound {α : Type} [Fintype α] {k : ℕ} (hk : 2 ≤ k) (L : Finset α)
    (b : Bool) (A : Finset (α → Fin k)) (t : ℕ) (ht : ∀ f ∈ A, t ≤ countColor L b f) :
    (A.card : ℚ) * tilt ^ t ≤
      (k : ℚ) ^ Fintype.card α * batchCap b ^ L.card := by
  calc
    _ = ∑ f ∈ A, tilt ^ t := by simp [nsmul_eq_mul]
    _ ≤ ∑ f ∈ A, tilt ^ countColor L b f :=
      Finset.sum_le_sum fun f hf => pow_le_pow_right₀ tilt_one (ht f hf)
    _ ≤ ∑ f : α → Fin k, tilt ^ countColor L b f :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun f _ _ =>
        pow_nonneg tilt_pos.le _
    _ = ∏ a, ∑ j : Fin k, weighted L b a j := by
      simp_rw [← weighted_prod L b]
      exact (Fintype.prod_sum (weighted L b)).symm
    _ ≤ ∏ a, (k : ℚ) * (if a ∈ L then batchCap b else 1) := by
      apply Finset.prod_le_prod₀
      · intro a _
        exact Finset.sum_nonneg fun j _ => by
          unfold weighted
          split
          · exact tilt_pos.le
          · exact zero_le_one
      · intro a _
        by_cases ha : a ∈ L
        · simpa only [weighted, ha, true_and, if_true] using weight_sum k hk b
        · simp [weighted, ha]
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      simp [Finset.prod_ite_mem_eq]

lemma batchCap_one (b : Bool) : 1 ≤ batchCap b := by cases b <;> norm_num [batchCap]

lemma batchCap_pow (b : Bool) : batchCap b ^ 51 ≤ (49 / 50 : ℚ) * tilt ^ cutoff b := by
  cases b <;> norm_num [batchCap, tilt, cutoff]

lemma batchCap_small (b : Bool) : batchCap b ^ 51 ≤ (6 : ℚ) := by
  cases b <;> norm_num [batchCap]

lemma decay_pow (a : ℕ) : (2 : ℚ) ^ (a / 50) * (49 / 50 : ℚ) ^ a ≤ 1 := by
  have h₀ : (49 / 50 : ℚ) ^ 50 ≤ 1 / 2 := by norm_num
  have ha : 50 * (a / 50) + a % 50 = a := Nat.div_add_mod _ _
  have hpower : (49 / 50 : ℚ) ^ a =
      ((49 / 50 : ℚ) ^ 50) ^ (a / 50) * (49 / 50 : ℚ) ^ (a % 50) := by
    calc
      _ = (49 / 50 : ℚ) ^ (50 * (a / 50) + a % 50) := congrArg _ ha.symm
      _ = _ := by rw [pow_add, pow_mul]
  calc
    _ = (2 : ℚ) ^ (a / 50) *
          (((49 / 50 : ℚ) ^ 50) ^ (a / 50) * (49 / 50 : ℚ) ^ (a % 50)) := by
      exact congrArg ((2 : ℚ) ^ (a / 50) * ·) hpower
    _ ≤ (2 : ℚ) ^ (a / 50) * ((1 / 2 : ℚ) ^ (a / 50) * 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hm : (49 / 50 : ℚ) ^ (a % 50) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) h₀ _) hm (by positivity) (by positivity)
    _ = 1 := by rw [mul_one, ← mul_pow]; norm_num

lemma scaled_batchCap (n m : ℕ) (b : Bool) (hm : 100 * m ≤ 51 * n) :
    (2 : ℚ) ^ (n / 5000) * batchCap b ^ m ≤ 6 * tilt ^ (cutoff b * (n / 100)) := by
  let a := n / 100
  have he : n / 5000 = a / 50 := by omega
  have hm' : m ≤ 51 * (a + 1) := by omega
  have hpow : 0 ≤ batchCap b ^ 51 := pow_nonneg ((by norm_num : (0 : ℚ) ≤ 1).trans (batchCap_one b)) _
  rw [he]
  calc
    _ ≤ (2 : ℚ) ^ (a / 50) * batchCap b ^ (51 * (a + 1)) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (batchCap_one b) hm') (by positivity)
    _ = (2 : ℚ) ^ (a / 50) * ((batchCap b ^ 51) ^ a * batchCap b ^ 51) := by
      rw [pow_mul, pow_succ]
    _ ≤ (2 : ℚ) ^ (a / 50) * (((49 / 50 : ℚ) * tilt ^ cutoff b) ^ a * 6) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_left₀ hpow (batchCap_pow b) _) (batchCap_small b)
          hpow (pow_nonneg (mul_nonneg (by norm_num) (pow_nonneg tilt_pos.le _)) _))
        (by positivity)
    _ = ((2 : ℚ) ^ (a / 50) * (49 / 50 : ℚ) ^ a) * (6 * tilt ^ (cutoff b * a)) := by
      rw [mul_pow, pow_mul]
      ac_rfl
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (decay_pow a)
        (mul_nonneg (by norm_num : (0 : ℚ) ≤ 6) (pow_nonneg tilt_pos.le (cutoff b * a)))

def excessive {α : Type} [Fintype α] [DecidableEq α] {k : ℕ} (n : ℕ) (L : Finset α) (b : Bool) :
    Finset (α → Fin k) :=
  Finset.univ.filter fun f => cutoff b * n < 100 * countColor L b f

lemma excessive_card {α : Type} [Fintype α] [DecidableEq α] {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    (L : Finset α) (b : Bool) (hL : 100 * L.card ≤ 51 * n) :
    2 ^ (n / 5000) * (excessive (k := k) n L b).card ≤ 6 * k ^ Fintype.card α := by
  let A := excessive (k := k) n L b
  let t := cutoff b * (n / 100)
  have ht : ∀ f ∈ A, t ≤ countColor L b f := by
    intro f hf
    have h := (Finset.mem_filter.mp hf).2
    cases b <;> simp only [t, cutoff, Bool.false_eq_true, if_false, if_true] at h ⊢ <;> omega
  have h := moment_bound hk L b A t ht
  have h₁ := scaled_batchCap n L.card b hL
  have hr : (2 : ℚ) ^ (n / 5000) * (A.card : ℚ) ≤ (6 : ℚ) * (k : ℚ) ^ Fintype.card α := by
    apply le_of_mul_le_mul_right _ (pow_pos tilt_pos t)
    calc
      _ = (2 : ℚ) ^ (n / 5000) * ((A.card : ℚ) * tilt ^ t) := mul_assoc _ _ _
      _ ≤ (2 : ℚ) ^ (n / 5000) * ((k : ℚ) ^ Fintype.card α * batchCap b ^ L.card) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = (k : ℚ) ^ Fintype.card α * ((2 : ℚ) ^ (n / 5000) * batchCap b ^ L.card) := by ac_rfl
      _ ≤ (k : ℚ) ^ Fintype.card α * (6 * tilt ^ t) :=
        mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = _ := by
        rw [← mul_assoc, mul_comm ((k : ℚ) ^ Fintype.card α) 6]
  exact_mod_cast hr

def amplification (n : ℕ) : ℕ := 2 ^ (n / 10000 + 1)

lemma dyadic_dominates (n : ℕ) (hn : 1000000 ≤ n) : 48 * n ≤ 2 ^ (n / 10000) := by
  have hp (a : ℕ) (ha : 32 ≤ a) : 480000 * (a + 1) ≤ 2 ^ a := by
    induction a, ha using Nat.le_induction with
    | base => norm_num
    | succ a _ ih =>
      rw [pow_succ]
      omega
  have hn' : 48 * n ≤ 480000 * (n / 10000 + 1) := by omega
  exact hn'.trans (hp _ (by omega))

def unbalancedColors {n : ℕ} (k : ℕ) (s : Shape n) : Finset (Color k s) :=
  Finset.univ.filter fun f => ¬ Balanced s f

lemma unbalanced_union {n k : ℕ} (s : Shape n) :
    unbalancedColors k s ⊆ (Finset.univ : Finset (Line n × Bool)).biUnion
      (fun p => excessive (k := k) n (lineFin s p.1) p.2) := by
  intro f hf
  have h : ¬ Balanced s f := (Finset.mem_filter.mp hf).2
  unfold Balanced at h
  push Not at h
  obtain ⟨l, hl⟩ := h
  by_cases hh : 100 * countColor (lineFin s l) true f ≤ 27 * n
  · refine Finset.mem_biUnion.mpr ⟨(l, false), Finset.mem_univ _, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl hh⟩
  · refine Finset.mem_biUnion.mpr ⟨(l, true), Finset.mem_univ _, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_ge hh⟩

lemma unbalanced_scaled {n k : ℕ} (hn : 1000000 ≤ n) (hk : 2 ≤ k) {s : Shape n}
    (hs : Central s) : amplification n * (unbalancedColors k s).card ≤
      Fintype.card (Color k s) := by
  let C := Fintype.card (Color k s)
  let Y := (unbalancedColors k s).card
  let T := 2 ^ (n / 5000)
  let B (p : Line n × Bool) := excessive (k := k) n (lineFin s p.1) p.2
  have hY : Y ≤ ∑ p : Line n × Bool, (B p).card :=
    (Finset.card_le_card (unbalanced_union s)).trans Finset.card_biUnion_le
  have hB (p : Line n × Bool) : T * (B p).card ≤ 6 * C := by
    have hl : 100 * (lineFin s p.1).card ≤ 51 * n := by
      refine (Nat.mul_le_mul_left 100 (lineFin_card_le s p.1)).trans ?_
      rcases p with ⟨l, b⟩
      cases l
      · exact hs.2
      · exact hs.1
    simpa only [C, Fintype.card_fun, Fintype.card_fin] using
      excessive_card hk n (lineFin s p.1) p.2 hl
  have hTY : T * Y ≤ 24 * n * C := by
    calc
      _ ≤ T * (∑ p : Line n × Bool, (B p).card) := Nat.mul_le_mul_left _ hY
      _ = ∑ p : Line n × Bool, T * (B p).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _p : Line n × Bool, 6 * C := Finset.sum_le_sum fun p _ => hB p
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
          Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Nat.cast_id]
        ring
  have hAT : amplification n * (24 * n) ≤ T := by
    unfold amplification
    rw [pow_succ]
    calc
      _ = 2 ^ (n / 10000) * (48 * n) := by ring
      _ ≤ 2 ^ (n / 10000) * 2 ^ (n / 10000) :=
        Nat.mul_le_mul_left _ (dyadic_dominates n hn)
      _ = 2 ^ (n / 10000 + n / 10000) := (pow_add _ _ _).symm
      _ ≤ T := Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 0 < 24 * n := by omega
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    (24 * n) * (amplification n * Y) = (amplification n * (24 * n)) * Y := by ac_rfl
    _ ≤ T * Y := Nat.mul_le_mul_right _ hAT
    _ ≤ 24 * n * C := hTY

def centralBad (n k : ℕ) : Finset (Witness n k) :=
  (Finset.univ.filter fun s : Shape n => Central s).sigma (unbalancedColors k)

def outsideCenter (n k : ℕ) : Finset (Witness n k) :=
  (Finset.univ.filter fun s : Shape n => ¬ Central s).sigma (fun _ => Finset.univ)

lemma central_bad_bound {n k : ℕ} (hn : 1000000 ≤ n) (hk : 2 ≤ k) :
    amplification n * (centralBad n k).card ≤ total n k := by
  rw [centralBad, Finset.card_sigma, Finset.mul_sum, ← witness_card, Fintype.card_sigma]
  calc
    _ ≤ ∑ s ∈ Finset.univ.filter (fun s : Shape n => Central s), Fintype.card (Color k s) :=
      Finset.sum_le_sum fun s hs => unbalanced_scaled hn hk (Finset.mem_filter.mp hs).2
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

lemma bad_le_union (n k : ℕ) :
    (Finset.univ.filter fun q : Witness n k => ¬ Good q) ⊆
      centralBad n k ∪ outsideCenter n k := by
  intro q hq
  have h : ¬ Good q := (Finset.mem_filter.mp hq).2
  by_cases hs : Central q.1
  · exact Finset.mem_union_left _ (Finset.mem_sigma.mpr ⟨
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hb => h ⟨hs, hb⟩⟩⟩)
  · exact Finset.mem_union_right _ (Finset.mem_sigma.mpr ⟨
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, Finset.mem_univ _⟩)

lemma deficit_le_bad {n k R : ℕ} (hR : Covers n k R) :
    total n k - R ≤ (centralBad n k).card + (outsideCenter n k).card := by
  have hgood := good_le_cover hR
  rw [Fintype.card_subtype] at hgood
  have hc := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Witness n k))) (p := fun q => Good q)
  rw [Finset.card_univ, witness_card] at hc
  have hb := (Finset.card_le_card (bad_le_union n k)).trans (Finset.card_union_le _ _)
  omega

def mid (n : ℕ) : ℕ := (n + 1) / 2
def upper (n : ℕ) : ℕ := n + 1 - mid n
def centralArea (n : ℕ) : ℕ := upper n * mid n

lemma mid_upper (n : ℕ) : mid n ≤ upper n := by
  unfold upper mid
  omega

lemma oriented_area {n a b : ℕ} (hs : a + b = n + 1) (ha : upper n ≤ a) :
    a * b + (a - upper n) * (a - upper n) ≤ centralArea n := by
  let d := a - upper n
  have h₁ : a = upper n + d := by omega
  have h₂ : b + d = mid n := by
    dsimp [d, upper, mid] at *
    omega
  have h₃ : b + d ≤ upper n := h₂.le.trans (mid_upper n)
  change a * b + d * d ≤ centralArea n
  calc
    _ = upper n * b + d * (b + d) := by rw [h₁]; ring
    _ ≤ upper n * b + d * upper n :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ h₃) _
    _ = centralArea n := by
      unfold centralArea
      rw [← h₂]
      ring

lemma area_max {n a b : ℕ} (hs : a + b = n + 1) : a * b ≤ centralArea n := by
  by_cases ha : upper n ≤ a
  · exact (Nat.le_add_right _ _).trans (oriented_area hs ha)
  · have hb : upper n ≤ b := by
      unfold upper mid at *
      omega
    rw [mul_comm]
    exact (Nat.le_add_right _ _).trans (oriented_area (by omega) hb)

lemma oriented_area_gap {n a b : ℕ} (hn : 1000000 ≤ n) (hs : a + b = n + 1)
    (ha : 51 * n < 100 * a) : a * b + 4 * n ≤ centralArea n := by
  have hupper : upper n ≤ a := by
    unfold upper mid
    omega
  let d := a - upper n
  have hnd : n ≤ 200 * d := by
    dsimp [d, upper, mid]
    omega
  have hd : 800 ≤ d := by omega
  have hl : 4 * n ≤ d * d := by
    calc
      _ ≤ 4 * (200 * d) := Nat.mul_le_mul_left 4 hnd
      _ = 800 * d := by ring
      _ ≤ d * d := Nat.mul_le_mul_right _ hd
  exact (Nat.add_le_add_left hl _).trans (oriented_area hs hupper)

lemma shape_area_gap {n : ℕ} (hn : 1000000 ≤ n) (s : Shape n) (hs : ¬ Central s) :
    (rows s).card * (cols s).card + 4 * n ≤ centralArea n := by
  by_cases hr : 100 * (rows s).card ≤ 51 * n
  · have hc : 51 * n < 100 * (cols s).card := Nat.lt_of_not_ge fun h => hs ⟨hr, h⟩
    rw [mul_comm (rows s).card]
    exact oriented_area_gap hn ((Nat.add_comm _ _).trans (shape_sum s)) hc
  · exact oriented_area_gap hn (shape_sum s) (Nat.lt_of_not_ge hr)

lemma shape_card_le (n : ℕ) : Fintype.card (Shape n) ≤ 2 ^ (2 * n) := by
  have h := Fintype.card_le_of_injective (fun s : Shape n => s.val) Subtype.val_injective
  simpa only [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, two_mul, pow_add] using h

lemma slice_nonempty {n a : ℕ} (ha : a ≤ n) : Nonempty (Slice n a) := by
  have hl : a ≤ (Finset.univ : Finset (Fin n)).card := by simpa using ha
  obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq hl
  exact ⟨⟨A, hA⟩⟩

lemma central_power_le_total (n k : ℕ) (hn : 0 < n) : k ^ centralArea n ≤ total n k := by
  have he : upper n + mid n = n + 1 := by unfold upper mid; omega
  obtain ⟨A⟩ := slice_nonempty (n := n) (a := upper n) (by unfold upper mid; omega)
  obtain ⟨B⟩ := slice_nonempty (n := n) (a := mid n) (by unfold mid; omega)
  let s : Shape n := ⟨(A.val, B.val), by dsimp; rw [A.property, B.property]; exact he⟩
  rw [← witness_card, Fintype.card_sigma]
  have h : Fintype.card (Color k s) ≤ ∑ t : Shape n, Fintype.card (Color k t) :=
    Finset.single_le_sum (fun t _ => Nat.zero_le (Fintype.card (Color k t))) (Finset.mem_univ s)
  rw [color_card] at h
  change k ^ (A.val.card * B.val.card) ≤ _ at h
  rwa [A.property, B.property] at h

lemma total_area_bound {n k : ℕ} (hk : 2 ≤ k) :
    total n k ≤ 2 ^ (2 * n) * k ^ centralArea n := by
  rw [← witness_card, Fintype.card_sigma]
  calc
    _ ≤ ∑ _s : Shape n, k ^ centralArea n := by
      apply Finset.sum_le_sum
      intro s _
      rw [color_card]
      exact Nat.pow_le_pow_right (by omega) (area_max (shape_sum s))
    _ = Fintype.card (Shape n) * k ^ centralArea n := by simp [nsmul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (shape_card_le n)

lemma outside_center_bound {n k : ℕ} (hn : 1000000 ≤ n) (hk : 2 ≤ k) :
    amplification n * (outsideCenter n k).card ≤ total n k := by
  let A := (Finset.univ : Finset (Shape n)).filter fun s => ¬ Central s
  let e := centralArea n - 4 * n
  have hcnt : (outsideCenter n k).card ≤ 2 ^ (2 * n) * k ^ e := by
    change (A.sigma (fun s => (Finset.univ : Finset (Color k s)))).card ≤ _
    rw [Finset.card_sigma]
    calc
      _ ≤ ∑ _s ∈ A, k ^ e := by
        apply Finset.sum_le_sum
        intro s hs
        have hg := shape_area_gap hn s (Finset.mem_filter.mp hs).2
        rw [Finset.card_univ, color_card]
        exact Nat.pow_le_pow_right (by omega) (by dsimp [e]; omega)
      _ = A.card * k ^ e := by simp [nsmul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _
        ((Finset.card_le_card (Finset.subset_univ A)).trans (by
          rw [Finset.card_univ]; exact shape_card_le n))
  have hA : amplification n ≤ 2 ^ (2 * n) := by
    unfold amplification
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hE : 4 * n ≤ centralArea n := by
    unfold centralArea upper mid
    have h₃ : n ≤ 2 * (n + 1 - (n + 1) / 2) := by omega
    calc
      _ ≤ 4 * (2 * (n + 1 - (n + 1) / 2)) := Nat.mul_le_mul_left _ h₃
      _ = (n + 1 - (n + 1) / 2) * 8 := by ring
      _ ≤ (n + 1 - (n + 1) / 2) * ((n + 1) / 2) :=
        Nat.mul_le_mul_left _ (by omega)
  calc
    _ ≤ 2 ^ (2 * n) * (2 ^ (2 * n) * k ^ e) := Nat.mul_le_mul hA hcnt
    _ = 2 ^ (4 * n) * k ^ e := by rw [← mul_assoc, ← pow_add]; congr 2 <;> omega
    _ ≤ k ^ (4 * n) * k ^ e := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk _)
    _ = k ^ centralArea n := by rw [← pow_add]; congr 1; dsimp [e]; omega
    _ ≤ _ := central_power_le_total n k (by omega)

lemma deficit_upper {n k R : ℕ} (hn : 1000000 ≤ n) (hk : 2 ≤ k) (hR : Covers n k R) :
    2 ^ (n / 10000) * (total n k - R) ≤ total n k := by
  have h₁ := central_bad_bound hn hk
  have h₂ := outside_center_bound hn hk
  have h₃ := Nat.mul_le_mul_left (amplification n) (deficit_le_bad hR)
  rw [Nat.mul_add] at h₃
  have h₄ : amplification n * (total n k - R) ≤ 2 * total n k := by omega
  simp only [amplification, pow_succ] at h₄
  rw [mul_comm (2 ^ (n / 10000)) 2, mul_assoc] at h₄
  exact Nat.le_of_mul_le_mul_left h₄ (by decide)

lemma paired_cover {n k : ℕ} {I : Type} [Fintype I] (l r : I → Witness n k)
    (o : Fin k) (hri : Function.Injective r) (hd : ∀ i j, l i ≠ r j)
    (ha : ∀ i j, j ≠ o → assigned (l i) j = assigned (r i) j) :
    Covers n k (total n k - Fintype.card I) := by
  let removed := Finset.univ.image r
  let kept := (Finset.univ : Finset (Witness n k)) \ removed
  let P (q : ↥kept) (j : Fin k) (z : Finset (Edge n)) :=
    assigned q.val j ⊆ z ∨ ∃ i, l i = q.val ∧ assigned (r i) j ⊆ z
  have hP (x : Input n k) : blocked x ↔ ∃ q : ↥kept, ∀ j, P q j (x j) := by
    rw [blocked_iff_witness]
    constructor
    · rintro ⟨q, hq⟩
      by_cases h : q ∈ removed
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
        have hl : l i ∈ kept := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hr => ?_⟩
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hr
          exact hd i j hj.symm
        exact ⟨⟨l i, hl⟩, fun j => Or.inr ⟨i, rfl, hq j⟩⟩
      · exact ⟨⟨q, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩, fun j => Or.inl (hq j)⟩
    · rintro ⟨q, hq⟩
      have hother (j : Fin k) (hj : j ≠ o) : assigned q.val j ⊆ x j := by
        rcases hq j with h | ⟨i, hi, h⟩
        · exact h
        · rw [← hi, ha i j hj]
          exact h
      rcases hq o with h | ⟨i, hi, h⟩
      · refine ⟨q.val, fun j => ?_⟩
        by_cases hj : j = o
        · exact hj.symm ▸ h
        · exact hother j hj
      · refine ⟨r i, fun j => ?_⟩
        by_cases hj : j = o
        · exact hj.symm ▸ h
        · rw [← ha i j hj, hi]
          exact hother j hj
  have h := indexed_cover P hP
  have hc : Fintype.card ↥kept = total n k - Fintype.card I := by
    rw [Fintype.card_coe]
    change ((Finset.univ : Finset (Witness n k)) \ removed).card = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, witness_card]
    congr 1
    exact (Finset.card_image_of_injective _ hri).trans Finset.card_univ
  rwa [hc] at h

abbrev PairKey {n : ℕ} (k : ℕ) (A : Finset (Fin n)) :=
  Σ B : Slice n (mid n), (↥(A ×ˢ B.val) → Fin k)

def enlargedShape {n : ℕ} {A : Finset (Fin n)} (hA : A.card = upper n - 1)
    (hn : 0 < n) (r : Fin n) (hr : r ∉ A) (B : Slice n (mid n)) : Shape n :=
  ⟨(insert r A, B.val), by
    dsimp
    rw [Finset.card_insert_of_notMem hr, hA, B.property]
    unfold upper mid
    omega⟩

def extendWitness {n k : ℕ} {A : Finset (Fin n)} (hA : A.card = upper n - 1)
    (hn : 0 < n) (r : Fin n) (hr : r ∉ A) (o : Fin k) (c : PairKey k A) : Witness n k :=
  ⟨enlargedShape hA hn r hr c.1, fun e =>
    if he : e.val ∈ A ×ˢ c.1.val then c.2 ⟨e.val, he⟩ else o⟩

lemma common_mem {n : ℕ} {A : Finset (Fin n)} (hA : A.card = upper n - 1)
    (hn : 0 < n) (r : Fin n) (hr : r ∉ A) (B : Slice n (mid n)) {e : Edge n}
    (he : e ∈ A ×ˢ B.val) : e ∈ cells (enlargedShape hA hn r hr B) := by
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp he
  exact mem_cells.mpr ⟨Finset.mem_insert_of_mem ha, hb⟩

lemma extend_injective {n k : ℕ} {A : Finset (Fin n)} (hA : A.card = upper n - 1)
    (hn : 0 < n) (r : Fin n) (hr : r ∉ A) (o : Fin k) :
    Function.Injective (extendWitness hA hn r hr o) := by
  rintro ⟨B, f⟩ ⟨B', g⟩ hh
  have hB : B = B' := Subtype.ext (congrArg (fun q : Witness n k => cols q.1) hh)
  subst B'
  have hfg : f = g := by
    funext e
    let q := extendWitness hA hn r hr o ⟨B, f⟩
    let q' := extendWitness hA hn r hr o ⟨B, g⟩
    have he : e.val ∈ cells q.1 := common_mem hA hn r hr B e.property
    have he' : e.val ∈ cells q'.1 := common_mem hA hn r hr B e.property
    have hmem : e.val ∈ assigned q (f e) := by
      apply (assigned_mem q he (f e)).mpr
      exact dif_pos e.property
    change q = q' at hh
    rw [hh] at hmem
    have hv := (assigned_mem q' he' (f e)).mp hmem
    have hv' : q'.2 ⟨e.val, he'⟩ = g e := dif_pos e.property
    exact hv.symm.trans hv'
  subst g
  rfl

lemma extend_different {n k : ℕ} {A : Finset (Fin n)} (hA : A.card = upper n - 1)
    (hn : 0 < n) {r s : Fin n} (hr : r ∉ A) (hs : s ∉ A) (hrs : r ≠ s)
    (o : Fin k) (c d : PairKey k A) :
    extendWitness hA hn r hr o c ≠ extendWitness hA hn s hs o d := by
  intro h
  have he : insert r A = insert s A := congrArg (fun q : Witness n k => rows q.1) h
  have hm : r ∈ insert s A := he ▸ Finset.mem_insert_self _ _
  exact (Finset.mem_insert.mp hm).elim hrs hr

lemma extend_nonowner {n k : ℕ} {A : Finset (Fin n)} (hA : A.card = upper n - 1)
    (hn : 0 < n) (r : Fin n) (hr : r ∉ A) {o j : Fin k} (hjo : j ≠ o)
    (c : PairKey k A) (e : Edge n) :
    e ∈ assigned (extendWitness hA hn r hr o c) j ↔
      ∃ he : e ∈ A ×ˢ c.1.val, c.2 ⟨e, he⟩ = j := by
  let q := extendWitness hA hn r hr o c
  constructor
  · intro h
    have hm := assigned_subset q j h
    have hv := (assigned_mem q hm j).mp h
    change (if he : e ∈ A ×ˢ c.1.val then c.2 ⟨e, he⟩ else o) = j at hv
    by_cases he : e ∈ A ×ˢ c.1.val
    · rw [dif_pos he] at hv
      exact ⟨he, hv⟩
    · exact False.elim (hjo (dif_neg he ▸ hv).symm)
  · rintro ⟨he, hv⟩
    have hm : e ∈ cells q.1 := common_mem hA hn r hr c.1 he
    apply (assigned_mem q hm j).mpr
    exact (dif_pos he).trans hv

lemma pairing_rows {n : ℕ} (hn : 3 ≤ n) :
    ∃ (A : Finset (Fin n)) (r s : Fin n), A.card = upper n - 1 ∧
      r ∉ A ∧ s ∉ A ∧ r ≠ s := by
  obtain ⟨a⟩ := slice_nonempty (n := n) (a := upper n - 1) (by unfold upper mid; omega)
  let A := a.val
  have hA : A.card = upper n - 1 := a.property
  have hC : 2 ≤ Aᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin, hA]
    unfold upper mid
    omega
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < Aᶜ.card)
  have hCe : 0 < (Aᶜ.erase r).card := by rw [Finset.card_erase_of_mem hr]; omega
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hCe
  exact ⟨A, r, s, hA, Finset.mem_compl.mp hr,
    Finset.mem_compl.mp (Finset.mem_erase.mp hs).2, (Finset.mem_erase.mp hs).1.symm⟩

lemma pair_key_card {n k : ℕ} {A : Finset (Fin n)} (hA : A.card = upper n - 1) :
    Fintype.card (PairKey k A) = n.choose (mid n) * k ^ ((upper n - 1) * mid n) := by
  rw [Fintype.card_sigma]
  have h (B : Slice n (mid n)) :
      Fintype.card (↥(A ×ˢ B.val) → Fin k) = k ^ ((upper n - 1) * mid n) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Finset.card_product, hA, B.property]
  simp_rw [h]
  simp [nsmul_eq_mul]

def savings (n k : ℕ) : ℕ := n.choose (mid n) * k ^ ((upper n - 1) * mid n)

lemma cover_with_savings {n k : ℕ} (hn : 3 ≤ n) (hk : 0 < k) :
    Covers n k (total n k - savings n k) := by
  obtain ⟨A, r, s, hA, hr, hs, hrs⟩ := pairing_rows hn
  let o : Fin k := ⟨0, hk⟩
  have ha (c : PairKey k A) (j : Fin k) (hjo : j ≠ o) :
      assigned (extendWitness hA (by omega) r hr o c) j =
      assigned (extendWitness hA (by omega) s hs o c) j := by
    ext e
    rw [extend_nonowner hA (by omega) r hr hjo, extend_nonowner hA (by omega) s hs hjo]
  have h := paired_cover (extendWitness hA (by omega) r hr o)
    (extendWitness hA (by omega) s hs o) o (extend_injective hA (by omega) s hs o)
    (extend_different hA (by omega) hr hs hrs o) ha
  rwa [pair_key_card hA] at h

lemma choose_mid_max (n a : ℕ) : n.choose a ≤ n.choose (mid n) := by
  have hb : mid n = n / 2 ∨ mid n = n - n / 2 := by unfold mid; omega
  have he : n.choose (mid n) = n.choose (n / 2) := by
    rcases hb with h | h
    · rw [h]
    · rw [h, Nat.choose_symm (Nat.div_le_self n 2)]
  rw [he]
  exact Nat.choose_le_middle a n

lemma choose_mid_lower {n : ℕ} (hn : 1000000 ≤ n) : 2 ^ mid n ≤ n.choose (mid n) := by
  have hs : 2 ^ n ≤ (n + 1) * n.choose (mid n) := by
    rw [← Nat.sum_range_choose]
    calc
      _ ≤ ∑ _a ∈ Finset.range (n + 1), n.choose (mid n) :=
        Finset.sum_le_sum fun a _ => choose_mid_max n a
      _ = _ := by simp [nsmul_eq_mul]
  have hm : mid n ≤ n := by unfold mid; omega
  have hd : n / 10000 ≤ n - mid n := by unfold mid; omega
  have hn' : n + 1 ≤ 2 ^ (n - mid n) :=
    (by omega : n + 1 ≤ 48 * n).trans ((dyadic_dominates n hn).trans
      (Nat.pow_le_pow_right (by decide) hd))
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
  calc
    (n + 1) * 2 ^ mid n ≤ 2 ^ (n - mid n) * 2 ^ mid n := Nat.mul_le_mul_right _ hn'
    _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel hm]
    _ ≤ _ := hs

lemma savings_bound {n k : ℕ} (hn : 1000000 ≤ n) (hk : 2 ≤ k) :
    total n k ≤ k ^ (2 * n) * savings n k := by
  let b := mid n
  let d := (upper n - 1) * b
  have hb : b ≤ 2 * n := by dsimp [b, mid]; omega
  have hupper : upper n - 1 + 1 = upper n := by unfold upper mid; omega
  have hdb : d + b = centralArea n := by
    calc
      _ = (upper n - 1 + 1) * b := by rw [Nat.add_mul, one_mul]
      _ = _ := congrArg (· * b) hupper
  have he : b + (2 * n - b) = 2 * n := by omega
  calc
    _ ≤ 2 ^ (2 * n) * k ^ centralArea n := total_area_bound hk
    _ = (2 ^ b * 2 ^ (2 * n - b)) * (k ^ d * k ^ b) := by rw [← pow_add, ← pow_add, he, hdb]
    _ ≤ (n.choose b * k ^ (2 * n - b)) * (k ^ d * k ^ b) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (choose_mid_lower hn) (Nat.pow_le_pow_left hk _))
    _ = (k ^ b * k ^ (2 * n - b)) * (n.choose b * k ^ d) := by ac_rfl
    _ = _ := by rw [← pow_add, he]; rfl

lemma deficit_lower {n k R : ℕ} (hn : 1000000 ≤ n) (hk : 2 ≤ k)
    (hR : ∀ s, Covers n k s ↔ R ≤ s) :
    total n k ≤ k ^ (2 * n) * (total n k - R) := by
  have h := (hR _).mp (cover_with_savings (by omega : 3 ≤ n) (by omega : 0 < k))
  have hs : savings n k ≤ total n k := by
    obtain ⟨A, r, _, hA, hr, _, _⟩ := pairing_rows (by omega : 3 ≤ n)
    let o : Fin k := ⟨0, by omega⟩
    have hc := Fintype.card_le_of_injective _ (extend_injective hA (by omega) r hr o)
    rwa [pair_key_card hA, witness_card] at hc
  exact (savings_bound hn hk).trans (Nat.mul_le_mul_left _ (by omega))

end

end PEqualNP.Outside.L_pcx_518

theorem PEqualNP.Outside.L_pcx_518 : ∃ D N : Nat, 0 < D ∧ ∀ n k : Nat, N ≤ n → 2 ≤ k →
  let E := Fin n × Fin n
  let blocked := fun x : Fin k → Finset E =>
    ¬ ∃ p : Equiv.Perm (Fin n), ∀ (u : Fin n) (j : Fin k), (u, p u) ∉ x j
  let cover := fun s : Nat => ∃ P : Fin s → Fin k → Finset E → Prop,
    ∀ x, blocked x ↔ ∃ h, ∀ j, P h j (x j)
  let W := (Finset.range n).sum (fun i =>
    n.choose (i + 1) * n.choose (n - i) * k ^ ((i + 1) * (n - i)))
  ∃ R : Nat, (∀ s, cover s ↔ R ≤ s) ∧ R ≤ W ∧
    2 ^ (n / D) * (W - R) ≤ W ∧ W ≤ k ^ (2 * n) * (W - R) := by
  open PEqualNP.Outside.L_pcx_518 in
  refine ⟨10000, 1000000, by decide, ?_⟩
  intro n k hn hk
  change ∃ R : ℕ, (∀ s, Covers n k s ↔ R ≤ s) ∧ R ≤ total n k ∧
    2 ^ (n / 10000) * (total n k - R) ≤ total n k ∧
    total n k ≤ k ^ (2 * n) * (total n k - R)
  obtain ⟨R, hR, hW⟩ := minimum_cover (n := n) (k := k) (by omega)
  exact ⟨R, hR, hW, deficit_upper hn hk ((hR R).mpr le_rfl), deficit_lower hn hk hR⟩
