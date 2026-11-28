import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_57338

noncomputable section
open Classical PEqualNP CircuitLowerBounds MetaComplexity

abbrev W (n : Nat) := Finset (Fin n)

def bitFn (n : Nat) (i : Fin n) (x : W n) : Bool := decide (i ∈ x)
def negFn (n : Nat) (i : Fin n) (x : W n) : Bool := !(bitFn n i x)

def rawSet (n : Nat) : Finset (W n → Bool) :=
  {fun _ => false, fun _ => true} ∪ Finset.univ.image (bitFn n)

def bankList (n : Nat) (S : W n) : List (W n → Bool) :=
  (rawSet n ∪ S.image (negFn n)).toList

def fitsAt (n : Nat) (A : Finset (W n)) (S : W n) (p : Nat) : Prop :=
  let L := bankList n S
  ∃ C : Circuit,
    Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
    C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ i : Fin n, ∃ j < L.length + C.size,
      ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = negFn n i x

def keepsRow (n m : Nat) (row : Fin m → W n) : Prop :=
  ∀ (lost : Finset (Fin m)), lost.card < 4 → ∀ (S : W n) (p : Nat),
    let L := bankList n S
    (∃ C : Circuit,
      Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
      C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ i : Fin n, ∃ j < L.length + C.size,
        ∀ k : Fin m, k ∉ lost → (C.wires (L.map (fun g => g (row k)))).getD j false = negFn n i (row k)) ↔
      S = Finset.univ

def mult {n m : Nat} (row : Fin m → W n) (u : W n) : Nat :=
  (Finset.univ.filter (fun k : Fin m => row k = u)).card

def mass {n : Nat} (w : W n → Nat) : Nat := ∑ u : W n, w u

def edgeCount {n : Nat} (w : W n → Nat) (i : Fin n) : Nat :=
  ∑ u ∈ Finset.univ.filter (fun u : W n => i ∉ u), min (w u) (w (insert i u))

def ind {n : Nat} (A : Finset (W n)) (u : W n) : Nat := if u ∈ A then 1 else 0

theorem mass_mult {n m : Nat} (row : Fin m → W n) : mass (mult row) = m := by
  unfold mass mult
  have h := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin m)))
    (t := (Finset.univ : Finset (W n))) (g := row)
  simpa using h

theorem mass_ind {n : Nat} (A : Finset (W n)) : mass (ind A) = A.card := by
  unfold mass ind
  simp

theorem mult_eq_ind_of_inj {n m : Nat} {row : Fin m → W n} (hinj : Function.Injective row) :
    mult row = ind (Finset.univ.image row) := by
  funext u
  unfold mult ind
  by_cases h : u ∈ Finset.univ.image row
  · simp only [h, ↓reduceIte]
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
    have hf : Finset.univ.filter (fun k' : Fin m => row k' = row k) = {k} := by
      ext k'; simp [hinj.eq_iff]
    rw [hf, Finset.card_singleton]
  · simp only [h, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ hk
    exact h (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)

theorem injective_iff_mult_le_one {n m : Nat} (row : Fin m → W n) :
    Function.Injective row ↔ ∀ u, mult row u ≤ 1 := by
  constructor
  · intro hinj u
    rw [mult_eq_ind_of_inj hinj]
    unfold ind; split <;> omega
  · intro hle a b hab
    have h1 := hle (row a)
    have ha : a ∈ Finset.univ.filter (fun k : Fin m => row k = row a) := by simp
    have hb : b ∈ Finset.univ.filter (fun k : Fin m => row k = row a) := by simp [hab]
    by_contra hne
    have hsub : ({a, b} : Finset (Fin m)) ⊆ Finset.univ.filter (fun k => row k = row a) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2 : 2 ≤ mult row (row a) := by
      calc 2 = ({a, b} : Finset (Fin m)).card := (Finset.card_pair hne).symm
        _ ≤ _ := Finset.card_le_card hsub
    omega

theorem negFn_eq_inv (n : Nat) (i : Fin n) : negFn n i = GraphSeedSamples.inv i := by
  funext x
  unfold negFn bitFn GraphSeedSamples.inv
  by_cases h : i ∈ x <;> simp [h]

theorem bankList_eq (n : Nat) (S : W n) :
    bankList n S = (GraphSeedSamples.bank (∅ : Finset (Fin n × Fin n)) S).toList := by
  unfold bankList rawSet GraphSeedSamples.bank
  congr 1
  simp only [Finset.image_empty, Finset.union_empty]
  have hbit : bitFn n = GraphSeedSamples.bit (n := n) := rfl
  ext f
  simp [hbit, negFn_eq_inv]

theorem fitsAt_univ (n : Nat) (A : Finset (W n)) (p : Nat) :
    fitsAt n A Finset.univ p := by
  let L := bankList n Finset.univ
  have hzero : (fun _ : W n => false) ∈ L := by
    simp [L, bankList, rawSet]
  have hlen : 0 < L.length := List.length_pos_of_mem hzero
  refine ⟨⟨[], 0⟩, by intro g hg; simp at hg, by intro g hg; simp at hg,
    by show 0 < L.length + ([] : List Gate).length; simp [hlen],
    by show ([] : List Gate).length ≤ p; simp, ?_⟩
  intro i
  have hmem : negFn n i ∈ L := by
    simp [L, bankList]
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
  refine ⟨j, by show j < L.length + ([] : List Gate).length; omega, ?_⟩
  intro x _
  change (L.map (fun g => g x)).getD j false = negFn n i x
  rw [List.getD_eq_getElem _ _ (by simpa using hj)]
  simp [hget]

theorem fitsAt_iff_tested (n : Nat) (A : Finset (W n)) :
    (∀ (S : W n) (p : Nat), fitsAt n A S p ↔ S = Finset.univ) ↔
      ∀ i : Fin n, ∃ x ∈ A, i ∉ x ∧ insert i x ∈ A := by
  let T : Finset (W n → Bool) := Finset.univ.image (GraphSeedSamples.inv (n := n))
  have hreq : ∀ i : Fin n, GraphSeedSamples.inv i ∈ T :=
    fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hcrit := (GraphSeedSamples.criterion n n ∅ id Function.surjective_id
    (by intro V; simp) T hreq).1 A
  have hcov : ∀ S : W n, (∀ j : Fin n, ∃ i ∈ S, id i = j) ↔ S = Finset.univ := by
    intro S; simp [Finset.eq_univ_iff_forall]
  have hblock : ∀ j : Fin n, Finset.univ.filter (fun i : Fin n => id i = j) = {j} := by
    intro j; ext i; simp
  have htest : (∀ j : Fin n, ∃ x ∈ A, Disjoint x (Finset.univ.filter (fun i : Fin n => id i = j)) ∧
      x ∪ Finset.univ.filter (fun i : Fin n => id i = j) ∈ A) ↔
      ∀ i : Fin n, ∃ x ∈ A, i ∉ x ∧ insert i x ∈ A := by
    constructor <;> intro h j <;> obtain ⟨x, hx, hd, hu⟩ := h j
    · rw [hblock] at hd hu
      exact ⟨x, hx, by simpa using hd, by simpa [Finset.union_comm] using hu⟩
    · refine ⟨x, hx, ?_, ?_⟩
      · rw [hblock]; simpa using hd
      · rw [hblock]; simpa [Finset.union_comm] using hu
  have hbank_eq : ∀ S : W n,
      (({fun _ : W n => false, fun _ : W n => true} : Finset (W n → Bool)) ∪
        Finset.univ.image (fun i x => decide (i ∈ x)) ∪
        (∅ : Finset (Fin n × Fin n)).image (fun e x => decide (e.1 ∈ x ↔ e.2 ∈ x)) ∪
        (∅ : Finset (Fin n × Fin n)).image (fun e x => !(fun e x => decide (e.1 ∈ x ↔ e.2 ∈ x)) e x) ∪
        S.image (fun i x => decide (i ∉ x))).toList = bankList n S := by
    intro S; exact (bankList_eq n S).symm
  dsimp only at hcrit
  rw [← htest, ← hcrit]
  constructor
  · intro h S
    rw [hcov]
    constructor
    · rintro ⟨C, hm, hr, ho, hw⟩
      rw [hbank_eq S] at hr ho hw
      refine (h S C.size).mp ⟨C, hm, hr, ho, le_rfl, ?_⟩
      intro i
      obtain ⟨j, hj, hv⟩ := hw (GraphSeedSamples.inv i) (hreq i)
      refine ⟨j, hj, fun x hx => ?_⟩
      rw [negFn_eq_inv]
      exact hv x hx
    · intro hS
      subst hS
      obtain ⟨C, hm, hr, ho, _, hw⟩ := fitsAt_univ n A 0
      rw [hbank_eq Finset.univ]
      refine ⟨C, hm, hr, ho, ?_⟩
      intro f hf
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨j, hj, hv⟩ := hw i
      refine ⟨j, hj, fun x hx => ?_⟩
      rw [← negFn_eq_inv]
      exact hv x hx
  · intro h S p
    constructor
    · rintro ⟨C, hm, hr, ho, _, hw⟩
      rw [← hcov]
      have hS := (h S).mp
      apply hS
      rw [hbank_eq S]
      refine ⟨C, hm, hr, ho, ?_⟩
      intro f hf
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨j, hj, hv⟩ := hw i
      refine ⟨j, hj, fun x hx => ?_⟩
      rw [← negFn_eq_inv]
      exact hv x hx
    · intro hS
      subst hS
      exact fitsAt_univ n A p

theorem keepsRow_iff_edgeCount {n m : Nat} (row : Fin m → W n) :
    keepsRow n m row ↔ ∀ i : Fin n, 4 ≤ edgeCount (mult row) i := by
  have hsurv : ∀ (lost : Finset (Fin m)) (S : W n) (p : Nat),
      (∃ C : Circuit,
        Monotone2 C ∧ NestedCover.ReadsBack (bankList n S).length C ∧
        C.output < (bankList n S).length + C.size ∧ C.size ≤ p ∧
        ∀ i : Fin n, ∃ j < (bankList n S).length + C.size,
          ∀ k : Fin m, k ∉ lost →
            (C.wires ((bankList n S).map (fun g => g (row k)))).getD j false = negFn n i (row k)) ↔
      fitsAt n ((Finset.univ \ lost).image row) S p := by
    intro lost S p
    unfold fitsAt
    constructor
    · rintro ⟨C, hm, hr, ho, hs, hw⟩
      refine ⟨C, hm, hr, ho, hs, fun i => ?_⟩
      obtain ⟨j, hj, hv⟩ := hw i
      refine ⟨j, hj, fun x hx => ?_⟩
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      exact hv k (Finset.mem_sdiff.mp hk).2
    · rintro ⟨C, hm, hr, ho, hs, hw⟩
      refine ⟨C, hm, hr, ho, hs, fun i => ?_⟩
      obtain ⟨j, hj, hv⟩ := hw i
      refine ⟨j, hj, fun k hk => hv (row k) (Finset.mem_image_of_mem _ (by simp [hk]))⟩
  have hk : keepsRow n m row ↔
      ∀ (lost : Finset (Fin m)), lost.card < 4 →
        ∀ i : Fin n, ∃ x ∈ (Finset.univ \ lost).image row, i ∉ x ∧ insert i x ∈ (Finset.univ \ lost).image row := by
    unfold keepsRow
    constructor
    · intro h lost hl
      exact (fitsAt_iff_tested n _).mp (fun S p => (hsurv lost S p).symm.trans (h lost hl S p))
    · intro h lost hl S p
      exact (hsurv lost S p).trans ((fitsAt_iff_tested n _).mpr (h lost hl) S p)
  rw [hk]
  constructor
  · intro h i
    by_contra! hlt
    let U := Finset.univ.filter (fun u : W n => i ∉ u)
    let pick (u : W n) : W n := if mult row u ≤ mult row (insert i u) then u else insert i u
    let fib (u : W n) : Finset (Fin m) := Finset.univ.filter (fun k : Fin m => row k = pick u)
    let lost : Finset (Fin m) := U.biUnion fib
    have hcard_fib : ∀ u ∈ U, (fib u).card = min (mult row u) (mult row (insert i u)) := by
      intro u _
      unfold fib pick mult
      split_ifs with hle
      · exact (min_eq_left hle).symm
      · exact (min_eq_right (le_of_not_ge hle)).symm
    have hcard_lost : lost.card ≤ edgeCount (mult row) i := by
      calc lost.card ≤ ∑ u ∈ U, (fib u).card := Finset.card_biUnion_le
        _ = ∑ u ∈ U, min (mult row u) (mult row (insert i u)) :=
          Finset.sum_congr rfl hcard_fib
        _ = edgeCount (mult row) i := rfl
    obtain ⟨x, hx, hni, hix⟩ := h lost (lt_of_le_of_lt hcard_lost hlt) i
    obtain ⟨k1, hk1, hr1⟩ := Finset.mem_image.mp hx
    obtain ⟨k2, hk2, hr2⟩ := Finset.mem_image.mp hix
    have hxU : x ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hni⟩
    by_cases hle : mult row x ≤ mult row (insert i x)
    · have hk1_in : k1 ∈ lost :=
        Finset.mem_biUnion.mpr ⟨x, hxU, by simp [fib, pick, hle, hr1]⟩
      exact (Finset.mem_sdiff.mp hk1).2 hk1_in
    · have hk2_in : k2 ∈ lost :=
        Finset.mem_biUnion.mpr ⟨x, hxU, by simp [fib, pick, hle, hr2]⟩
      exact (Finset.mem_sdiff.mp hk2).2 hk2_in
  · intro h lost hl i
    by_contra hno
    push Not at hno
    let U := Finset.univ.filter (fun u : W n => i ∉ u)
    let pick (u : W n) : W n :=
      if ∀ k : Fin m, row k = u → k ∈ lost then u else insert i u
    have hsub : ∀ u ∈ U, Finset.univ.filter (fun k : Fin m => row k = pick u) ⊆ lost := by
      intro u hu k hk
      have hru : row k = pick u := (Finset.mem_filter.mp hk).2
      unfold pick at hru
      split_ifs at hru with hall
      · exact hall k hru
      · push Not at hall
        obtain ⟨k1, hr1, hk1⟩ := hall
        have hu_surv : u ∈ (Finset.univ \ lost).image row :=
          Finset.mem_image.mpr ⟨k1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk1⟩, hr1⟩
        by_contra hk_out
        have hiu_surv : insert i u ∈ (Finset.univ \ lost).image row :=
          Finset.mem_image.mpr ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk_out⟩, hru⟩
        exact hno u hu_surv (Finset.mem_filter.mp hu).2 hiu_surv
    have hdisj : Set.PairwiseDisjoint (U : Set (W n))
        (fun u => Finset.univ.filter (fun k : Fin m => row k = pick u)) := by
      intro u hu v hv huv
      change Disjoint (Finset.univ.filter (fun k : Fin m => row k = pick u))
        (Finset.univ.filter (fun k : Fin m => row k = pick v))
      rw [Finset.disjoint_left]
      intro k hku hkv
      have h1 := (Finset.mem_filter.mp hku).2
      have h2 := (Finset.mem_filter.mp hkv).2
      have heq : pick u = pick v := h1.symm.trans h2
      have hu_ni : i ∉ u := (Finset.mem_filter.mp hu).2
      have hv_ni : i ∉ v := (Finset.mem_filter.mp hv).2
      have herase : ∀ x : W n, i ∉ x → (pick x).erase i = x := by
        intro x hxi; unfold pick; split_ifs
        · exact Finset.erase_eq_of_notMem hxi
        · exact Finset.erase_insert hxi
      exact huv ((herase u hu_ni).symm.trans ((congrArg (fun s => s.erase i) heq).trans (herase v hv_ni)))
    have hge : edgeCount (mult row) i ≤ lost.card := by
      calc edgeCount (mult row) i
          ≤ ∑ u ∈ U, (Finset.univ.filter (fun k : Fin m => row k = pick u)).card := by
            apply Finset.sum_le_sum
            intro u _
            unfold pick mult
            split_ifs
            · exact min_le_left _ _
            · exact min_le_right _ _
        _ = (U.biUnion (fun u => Finset.univ.filter (fun k : Fin m => row k = pick u))).card :=
            (Finset.card_biUnion hdisj).symm
        _ ≤ lost.card := Finset.card_le_card (Finset.biUnion_subset.mpr hsub)
    have h4 := h i
    omega

def sortCoord {n : Nat} (i : Fin n) (w : W n → Nat) (u : W n) : Nat :=
  if i ∈ u then min (w (u.erase i)) (w u) else max (w u) (w (insert i u))

theorem sortCoord_notMem {n : Nat} (i : Fin n) (w : W n → Nat) {u : W n} (h : i ∉ u) :
    sortCoord i w u = max (w u) (w (insert i u)) := by
  simp [sortCoord, h]

theorem sortCoord_insert {n : Nat} (i : Fin n) (w : W n → Nat) {u : W n} (h : i ∉ u) :
    sortCoord i w (insert i u) = min (w u) (w (insert i u)) := by
  simp [sortCoord, Finset.erase_insert h]

theorem sum_split_coord {n : Nat} (i : Fin n) (f : W n → Nat) :
    ∑ u : W n, f u = ∑ u ∈ Finset.univ.filter (fun u : W n => i ∉ u), (f u + f (insert i u)) := by
  let U0 := Finset.univ.filter (fun u : W n => i ∉ u)
  let U1 := Finset.univ.filter (fun u : W n => i ∈ u)
  have hpart : ∑ u : W n, f u = (∑ u ∈ U0, f u) + (∑ u ∈ U1, f u) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : W n => i ∉ u) f]
    congr 2; ext u; simp [U1]
  have hbij : ∑ u ∈ U1, f u = ∑ u ∈ U0, f (insert i u) := by
    refine Finset.sum_nbij (fun u => u.erase i) ?_ ?_ ?_ ?_
    · intro u _; simp [U0]
    · intro u hu v hv h
      dsimp only at h
      have hui : i ∈ u := (Finset.mem_filter.mp hu).2
      have hvi : i ∈ v := (Finset.mem_filter.mp hv).2
      rw [← Finset.insert_erase hui, ← Finset.insert_erase hvi, h]
    · intro u hu
      have hni : i ∉ u := (Finset.mem_filter.mp hu).2
      exact ⟨insert i u, by simp [U1], Finset.erase_insert hni⟩
    · intro u hu
      have hui : i ∈ u := (Finset.mem_filter.mp hu).2
      rw [Finset.insert_erase hui]
  rw [hpart, hbij, ← Finset.sum_add_distrib]

theorem mass_sortCoord {n : Nat} (i : Fin n) (w : W n → Nat) :
    mass (sortCoord i w) = mass w := by
  unfold mass
  rw [sum_split_coord i (sortCoord i w), sum_split_coord i w]
  apply Finset.sum_congr rfl
  intro u hu
  have hni : i ∉ u := (Finset.mem_filter.mp hu).2
  rw [sortCoord_notMem i w hni, sortCoord_insert i w hni]
  omega

theorem le_one_sortCoord_iff {n : Nat} (i : Fin n) (w : W n → Nat) :
    (∀ u, sortCoord i w u ≤ 1) ↔ (∀ u, w u ≤ 1) := by
  constructor
  · intro h u
    by_cases hi : i ∈ u
    · have h1 := h (u.erase i)
      rw [sortCoord_notMem i w (Finset.notMem_erase i u), Finset.insert_erase hi] at h1
      omega
    · have h1 := h u
      rw [sortCoord_notMem i w hi] at h1
      omega
  · intro h u
    unfold sortCoord
    split_ifs
    · have := h (u.erase i); have := h u; omega
    · have := h u; have := h (insert i u); omega

theorem edgeCount_sortCoord_self {n : Nat} (i : Fin n) (w : W n → Nat) :
    edgeCount (sortCoord i w) i = edgeCount w i := by
  unfold edgeCount
  apply Finset.sum_congr rfl
  intro u hu
  have hni : i ∉ u := (Finset.mem_filter.mp hu).2
  rw [sortCoord_notMem i w hni, sortCoord_insert i w hni]
  omega

theorem two_face_le (a b c d : Nat) :
    min a c + min b d ≤ min (max a b) (max c d) + min (min a b) (min c d) := by
  omega

theorem edgeCount_split_other {n : Nat} {i j : Fin n} (hij : i ≠ j) (w : W n → Nat) :
    edgeCount w j =
      ∑ u ∈ Finset.univ.filter (fun u : W n => i ∉ u ∧ j ∉ u),
        (min (w u) (w (insert j u)) + min (w (insert i u)) (w (insert j (insert i u)))) := by
  unfold edgeCount
  let U := Finset.univ.filter (fun u : W n => j ∉ u)
  let U0 := Finset.univ.filter (fun u : W n => i ∉ u ∧ j ∉ u)
  let U1 := Finset.univ.filter (fun u : W n => i ∈ u ∧ j ∉ u)
  have hpart : ∑ u ∈ U, min (w u) (w (insert j u)) =
      (∑ u ∈ U0, min (w u) (w (insert j u))) + (∑ u ∈ U1, min (w u) (w (insert j u))) := by
    rw [← Finset.sum_filter_add_sum_filter_not U (fun u : W n => i ∉ u)]
    congr 1
    · congr 1; ext u; simp [U, U0, and_comm]
    · congr 1; ext u; simp [U, U1, and_comm]
  have hbij : ∑ u ∈ U1, min (w u) (w (insert j u)) =
      ∑ u ∈ U0, min (w (insert i u)) (w (insert j (insert i u))) := by
    refine Finset.sum_nbij (fun u => u.erase i) ?_ ?_ ?_ ?_
    · intro u hu
      have ⟨_, hnj⟩ := (Finset.mem_filter.mp hu).2
      simp [U0, hnj]
    · intro u hu v hv h
      dsimp only at h
      have ⟨hui, _⟩ := (Finset.mem_filter.mp hu).2
      have ⟨hvi, _⟩ := (Finset.mem_filter.mp hv).2
      rw [← Finset.insert_erase hui, ← Finset.insert_erase hvi, h]
    · intro u hu
      have ⟨hni, hnj⟩ := (Finset.mem_filter.mp hu).2
      exact ⟨insert i u, by simp [U1, hnj, hij.symm], Finset.erase_insert hni⟩
    · intro u hu
      have ⟨hui, _⟩ := (Finset.mem_filter.mp hu).2
      rw [Finset.insert_erase hui]
  rw [hpart, hbij, ← Finset.sum_add_distrib]

theorem edgeCount_sortCoord_le {n : Nat} (i j : Fin n) (w : W n → Nat) :
    edgeCount w j ≤ edgeCount (sortCoord i w) j := by
  by_cases hij : i = j
  · subst hij; exact (edgeCount_sortCoord_self i w).ge
  · rw [edgeCount_split_other hij w, edgeCount_split_other hij (sortCoord i w)]
    apply Finset.sum_le_sum
    intro u hu
    have ⟨hni, hnj⟩ := (Finset.mem_filter.mp hu).2
    have hni_ju : i ∉ insert j u := by simp [hij, hni]
    have hcomm : insert j (insert i u) = insert i (insert j u) := Finset.insert_comm j i u
    rw [sortCoord_notMem i w hni, sortCoord_notMem i w hni_ju,
      sortCoord_insert i w hni, hcomm, sortCoord_insert i w hni_ju]
    exact two_face_le _ _ _ _

theorem edgeCount_sortCoord_eq_face {n : Nat} {i j : Fin n} (hij : i ≠ j) {w : W n → Nat}
    (heq : edgeCount w j = edgeCount (sortCoord i w) j)
    {u : W n} (hni : i ∉ u) (hnj : j ∉ u) :
    min (w u) (w (insert j u)) + min (w (insert i u)) (w (insert i (insert j u))) =
      min (max (w u) (w (insert i u))) (max (w (insert j u)) (w (insert i (insert j u)))) +
      min (min (w u) (w (insert i u))) (min (w (insert j u)) (w (insert i (insert j u)))) := by
  rw [edgeCount_split_other hij w, edgeCount_split_other hij (sortCoord i w)] at heq
  let U0 := Finset.univ.filter (fun u : W n => i ∉ u ∧ j ∉ u)
  have hle : ∀ x ∈ U0,
      min (w x) (w (insert j x)) + min (w (insert i x)) (w (insert j (insert i x))) ≤
      min (sortCoord i w x) (sortCoord i w (insert j x)) +
      min (sortCoord i w (insert i x)) (sortCoord i w (insert j (insert i x))) := by
    intro x hx
    have ⟨hxi, hxj⟩ := (Finset.mem_filter.mp hx).2
    have hxi_jx : i ∉ insert j x := by simp [hij, hxi]
    rw [sortCoord_notMem i w hxi, sortCoord_notMem i w hxi_jx,
      sortCoord_insert i w hxi, Finset.insert_comm j i x, sortCoord_insert i w hxi_jx]
    exact two_face_le _ _ _ _
  have hpoint := (Finset.sum_eq_sum_iff_of_le hle).mp heq u (by simp [U0, hni, hnj])
  have hni_ju : i ∉ insert j u := by simp [hij, hni]
  rw [sortCoord_notMem i w hni, sortCoord_notMem i w hni_ju,
    sortCoord_insert i w hni, Finset.insert_comm j i u, sortCoord_insert i w hni_ju] at hpoint
  exact hpoint

def DownClosed {n : Nat} (w : W n → Nat) : Prop :=
  ∀ u : W n, ∀ i : Fin n, i ∉ u → w (insert i u) ≤ w u

def pot {n : Nat} (w : W n → Nat) : Nat := ∑ u : W n, w u * u.card

theorem pot_sortCoord_lt {n : Nat} {i : Fin n} {w : W n → Nat} {u0 : W n}
    (hni0 : i ∉ u0) (hlt : w u0 < w (insert i u0)) :
    pot (sortCoord i w) < pot w := by
  unfold pot
  rw [sum_split_coord i (fun u => sortCoord i w u * u.card),
      sum_split_coord i (fun u => w u * u.card)]
  apply Finset.sum_lt_sum
  · intro u hu
    have hni : i ∉ u := (Finset.mem_filter.mp hu).2
    rw [sortCoord_notMem i w hni, sortCoord_insert i w hni, Finset.card_insert_of_notMem hni]
    have h1 : max (w u) (w (insert i u)) + min (w u) (w (insert i u)) = w u + w (insert i u) := by omega
    have h2 : min (w u) (w (insert i u)) ≤ w (insert i u) := min_le_right _ _
    nlinarith
  · refine ⟨u0, by simp [hni0], ?_⟩
    rw [sortCoord_notMem i w hni0, sortCoord_insert i w hni0, Finset.card_insert_of_notMem hni0]
    have h1 : max (w u0) (w (insert i u0)) = w (insert i u0) := max_eq_right (le_of_lt hlt)
    have h2 : min (w u0) (w (insert i u0)) = w u0 := min_eq_left (le_of_lt hlt)
    rw [h1, h2]
    nlinarith

inductive SortReach {n : Nat} : (W n → Nat) → (W n → Nat) → Prop
  | refl (w : W n → Nat) : SortReach w w
  | step (i : Fin n) {w w' : W n → Nat} : SortReach (sortCoord i w) w' → SortReach w w'

theorem sortReach_mass {n : Nat} {w w' : W n → Nat} (h : SortReach w w') :
    mass w' = mass w := by
  induction h with
  | refl _ => rfl
  | step i _ ih => exact ih.trans (mass_sortCoord i _)

theorem sortReach_le_one_iff {n : Nat} {w w' : W n → Nat} (h : SortReach w w') :
    (∀ u, w' u ≤ 1) ↔ (∀ u, w u ≤ 1) := by
  induction h with
  | refl _ => rfl
  | step i _ ih => exact ih.trans (le_one_sortCoord_iff i _)

theorem sortReach_edgeCount_le {n : Nat} {w w' : W n → Nat} (h : SortReach w w') (j : Fin n) :
    edgeCount w j ≤ edgeCount w' j := by
  induction h with
  | refl _ => exact le_rfl
  | step i _ ih => exact (edgeCount_sortCoord_le i j _).trans ih

theorem exists_sortReach_downClosed {n : Nat} (w : W n → Nat) :
    ∃ w', SortReach w w' ∧ DownClosed w' := by
  suffices ∀ k : Nat, ∀ w : W n → Nat, pot w ≤ k → ∃ w', SortReach w w' ∧ DownClosed w' from
    this (pot w) w le_rfl
  intro k
  induction k with
  | zero =>
    intro w hk
    refine ⟨w, SortReach.refl w, ?_⟩
    intro u i hni
    by_contra! hlt
    have := pot_sortCoord_lt hni hlt
    omega
  | succ k ih =>
    intro w hk
    by_cases hd : DownClosed w
    · exact ⟨w, SortReach.refl w, hd⟩
    · unfold DownClosed at hd; push Not at hd
      obtain ⟨u0, i, hni0, hlt⟩ := hd
      have hplt := pot_sortCoord_lt hni0 hlt
      obtain ⟨w', hr, hd'⟩ := ih (sortCoord i w) (by omega)
      exact ⟨w', SortReach.step i hr, hd'⟩

theorem downClosed_mono {n : Nat} {w : W n → Nat} (hd : DownClosed w) {u v : W n} (h : u ⊆ v) :
    w v ≤ w u := by
  have hdiff : v = u ∪ (v \ u) := (Finset.union_sdiff_of_subset h).symm
  rw [hdiff]
  generalize hs : v \ u = s
  clear h hdiff hs
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hni ih =>
    by_cases hiu : i ∈ u
    · have : u ∪ insert i s = u ∪ s := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (h | rfl | h)
          · exact Or.inl h
          · exact Or.inl hiu
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
      rw [this]; exact ih
    · have hni' : i ∉ u ∪ s := by simp [hiu, hni]
      have : u ∪ insert i s = insert i (u ∪ s) := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      rw [this]
      exact (hd (u ∪ s) i hni').trans ih

theorem edgeCount_of_downClosed {n : Nat} {w : W n → Nat} (hd : DownClosed w) (i : Fin n) :
    edgeCount w i = ∑ u ∈ Finset.univ.filter (fun u : W n => i ∈ u), w u := by
  unfold edgeCount
  refine Finset.sum_nbij (fun u => insert i u) ?_ ?_ ?_ ?_
  · intro u _; simp
  · intro u hu v hv heq
    dsimp only at heq
    have hui : i ∉ u := (Finset.mem_filter.mp hu).2
    have hvi : i ∉ v := (Finset.mem_filter.mp hv).2
    rw [← Finset.erase_insert hui, ← Finset.erase_insert hvi, heq]
  · intro u hu
    have hui : i ∈ u := (Finset.mem_filter.mp hu).2
    exact ⟨u.erase i, by simp, Finset.insert_erase hui⟩
  · intro u hu
    have hui : i ∉ u := (Finset.mem_filter.mp hu).2
    exact min_eq_right (hd u i hui)

def share {n : Nat} (u : W n) : Nat :=
  if u.card = 1 then 6 else if u.card = 2 then 3 else if u.card = 3 then 2 else 0

def degSum {n : Nat} (w : W n → Nat) (i : Fin n) : Nat :=
  ∑ u ∈ Finset.univ.filter (fun u : W n => i ∈ u), w u

def k1 {n : Nat} (w : W n → Nat) (i : Fin n) : Nat := w {i}
def k2 {n : Nat} (w : W n → Nat) (i : Fin n) : Nat :=
  ∑ u ∈ Finset.univ.filter (fun u : W n => i ∈ u ∧ u.card = 2), w u
def k3 {n : Nat} (w : W n → Nat) (i : Fin n) : Nat :=
  ∑ u ∈ Finset.univ.filter (fun u : W n => i ∈ u ∧ u.card = 3), w u
def k4 {n : Nat} (w : W n → Nat) (i : Fin n) : Nat :=
  ∑ u ∈ Finset.univ.filter (fun u : W n => i ∈ u ∧ 4 ≤ u.card), w u

def Tcharge {n : Nat} (w : W n → Nat) (i : Fin n) : Nat :=
  ∑ u ∈ Finset.univ.filter (fun u : W n => i ∈ u), w u * share u

theorem sum_split_card {n : Nat} (S : Finset (W n)) (f : W n → Nat) (hpos : ∀ u ∈ S, 1 ≤ u.card) :
    ∑ u ∈ S, f u =
      (∑ u ∈ S.filter (fun u => u.card = 1), f u) +
      (∑ u ∈ S.filter (fun u => u.card = 2), f u) +
      (∑ u ∈ S.filter (fun u => u.card = 3), f u) +
      (∑ u ∈ S.filter (fun u => 4 ≤ u.card), f u) := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun u => u.card = 1) f]
  rw [← Finset.sum_filter_add_sum_filter_not (S.filter (fun u => ¬u.card = 1)) (fun u => u.card = 2) f]
  rw [← Finset.sum_filter_add_sum_filter_not ((S.filter (fun u => ¬u.card = 1)).filter (fun u => ¬u.card = 2)) (fun u => u.card = 3) f]
  have f2 : (S.filter (fun u => ¬u.card = 1)).filter (fun u => u.card = 2) = S.filter (fun u => u.card = 2) := by
    ext u; simp only [Finset.mem_filter]; constructor
    · rintro ⟨⟨hu, _⟩, h2⟩; exact ⟨hu, h2⟩
    · rintro ⟨hu, h2⟩; exact ⟨⟨hu, by omega⟩, h2⟩
  have f3 : ((S.filter (fun u => ¬u.card = 1)).filter (fun u => ¬u.card = 2)).filter (fun u => u.card = 3) = S.filter (fun u => u.card = 3) := by
    ext u; simp only [Finset.mem_filter]; constructor
    · rintro ⟨⟨⟨hu, _⟩, _⟩, h3⟩; exact ⟨hu, h3⟩
    · rintro ⟨hu, h3⟩; exact ⟨⟨⟨hu, by omega⟩, by omega⟩, h3⟩
  have f4 : ((S.filter (fun u => ¬u.card = 1)).filter (fun u => ¬u.card = 2)).filter (fun u => ¬u.card = 3) = S.filter (fun u => 4 ≤ u.card) := by
    ext u; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hu, h1⟩, h2⟩, h3⟩; have := hpos u hu; exact ⟨hu, by omega⟩
    · rintro ⟨hu, h4⟩; exact ⟨⟨⟨hu, by omega⟩, by omega⟩, by omega⟩
  rw [f2, f3, f4]; omega

theorem degSum_decomp {n : Nat} (w : W n → Nat) (i : Fin n) :
    degSum w i = k1 w i + k2 w i + k3 w i + k4 w i := by
  unfold degSum
  rw [sum_split_card _ w (fun u hu => Finset.card_pos.mpr ⟨i, (Finset.mem_filter.mp hu).2⟩)]
  simp only [Finset.filter_filter]
  have f1 : Finset.univ.filter (fun u : W n => i ∈ u ∧ u.card = 1) = {{i}} := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, hc⟩; obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc; simp at hi; subst hi; rfl
    · rintro rfl; simp
  rw [f1, Finset.sum_singleton]
  have hk1_eq : w {i} = k1 w i := rfl
  rw [hk1_eq]
  rfl

theorem Tcharge_formula {n : Nat} (w : W n → Nat) (i : Fin n) :
    Tcharge w i = 6 * k1 w i + 3 * k2 w i + 2 * k3 w i := by
  unfold Tcharge
  rw [sum_split_card _ (fun u => w u * share u) (fun u hu => Finset.card_pos.mpr ⟨i, (Finset.mem_filter.mp hu).2⟩)]
  simp only [Finset.filter_filter]
  have f1 : Finset.univ.filter (fun u : W n => i ∈ u ∧ u.card = 1) = {{i}} := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, hc⟩; obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc; simp at hi; subst hi; rfl
    · rintro rfl; simp
  rw [f1, Finset.sum_singleton]
  have s1 : w {i} * share ({i} : W n) = 6 * k1 w i := by simp [share, k1, mul_comm]
  have s2 : ∑ u ∈ Finset.univ.filter (fun u : W n => i ∈ u ∧ u.card = 2), w u * share u = 3 * k2 w i := by
    unfold k2; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u hu
    have hc := (Finset.mem_filter.mp hu).2.2
    simp [share, hc, mul_comm]
  have s3 : ∑ u ∈ Finset.univ.filter (fun u : W n => i ∈ u ∧ u.card = 3), w u * share u = 2 * k3 w i := by
    unfold k3; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u hu
    have hc := (Finset.mem_filter.mp hu).2.2
    simp [share, hc, mul_comm]
  have s4 : ∑ u ∈ Finset.univ.filter (fun u : W n => i ∈ u ∧ 4 ≤ u.card), w u * share u = 0 := by
    apply Finset.sum_eq_zero; intro u hu
    have hc := (Finset.mem_filter.mp hu).2.2
    have h1 : u.card ≠ 1 := by omega
    have h2 : u.card ≠ 2 := by omega
    have h3 : u.card ≠ 3 := by omega
    simp [share, h1, h2, h3]
  rw [s1, s2, s3, s4]; omega

theorem double_count_Tcharge {n : Nat} (w : W n → Nat) :
    (∑ i : Fin n, Tcharge w i) + 6 * ∑ u ∈ Finset.univ.filter (fun u : W n => 4 ≤ u.card), w u =
      6 * (mass w - w ∅) := by
  have h1 : ∑ i : Fin n, Tcharge w i = ∑ u : W n, w u * (u.card * share u) := by
    unfold Tcharge
    calc ∑ i : Fin n, ∑ u ∈ Finset.univ.filter (fun u : W n => i ∈ u), w u * share u
        = ∑ i : Fin n, ∑ u : W n, if i ∈ u then w u * share u else 0 := by
          apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_filter]
      _ = ∑ u : W n, ∑ i : Fin n, if i ∈ u then w u * share u else 0 := Finset.sum_comm
      _ = ∑ u : W n, w u * (u.card * share u) := by
          apply Finset.sum_congr rfl; intro u _
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
          have : (Finset.univ.filter (fun i : Fin n => i ∈ u)).card = u.card := by
            convert rfl; ext i; simp
          rw [this]; ring
  have h2 : ∀ u : W n, u ≠ ∅ →
      w u * (u.card * share u) + (if 4 ≤ u.card then 6 * w u else 0) = 6 * w u := by
    intro u hne
    have hpos : 1 ≤ u.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    by_cases h1 : u.card = 1
    · simp [share, h1]; omega
    · by_cases h2 : u.card = 2
      · simp [share, h2]; omega
      · by_cases h3 : u.card = 3
        · simp [share, h3]; omega
        · have h4 : 4 ≤ u.card := by omega
          simp [share, h1, h2, h3, h4]
  have h3 : (∑ u : W n, w u * (u.card * share u)) +
      6 * ∑ u ∈ Finset.univ.filter (fun u : W n => 4 ≤ u.card), w u =
      ∑ u ∈ Finset.univ.erase (∅ : W n), 6 * w u := by
    rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : W n))]
    have hz : w ∅ * ((∅ : W n).card * share (∅ : W n)) + (if 4 ≤ (∅ : W n).card then 6 * w ∅ else 0) = 0 := by
      simp [share]
    rw [hz, zero_add]
    apply Finset.sum_congr rfl
    intro u hu
    exact h2 u (Finset.mem_erase.mp hu).1
  rw [h1, h3, ← Finset.mul_sum]
  have hm : ∑ u ∈ Finset.univ.erase (∅ : W n), w u = mass w - w ∅ := by
    unfold mass
    have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ (∅ : W n))
    omega
  rw [hm]

theorem local_Tcharge_bounds {n : Nat} {w : W n → Nat} (hd : DownClosed w) (i : Fin n)
    (h4 : 4 ≤ degSum w i) :
    14 ≤ Tcharge w i ∧
    (k3 w i = 0 → k4 w i = 0 → 15 ≤ Tcharge w i) ∧
    (k3 w i = 1 → (k1 w i = 1 ∧ k2 w i = 2 ∧ k4 w i = 0) ∨ 17 ≤ Tcharge w i) ∧
    (2 ≤ k3 w i ∨ 1 ≤ k4 w i → 19 ≤ Tcharge w i) := by
  have hdec := degSum_decomp w i
  have hTf := Tcharge_formula w i
  have hk1_pos : 1 ≤ k1 w i := by
    by_contra! h0
    have hzero : w {i} = 0 := by unfold k1 at h0; omega
    have hall : ∀ u ∈ Finset.univ.filter (fun u : W n => i ∈ u), w u = 0 := by
      intro u hu
      have hsub : ({i} : W n) ⊆ u := Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hu).2
      have := downClosed_mono hd hsub
      omega
    have : degSum w i = 0 := Finset.sum_eq_zero hall
    omega
  have hbig_imp : 1 ≤ k4 w i → 3 ≤ k2 w i ∧ 3 ≤ k3 w i := by
    intro hk4
    have hex : ∃ u ∈ Finset.univ.filter (fun u : W n => i ∈ u ∧ 4 ≤ u.card), 1 ≤ w u := by
      by_contra! hall
      have hz : k4 w i = 0 := Finset.sum_eq_zero (fun u hu => Nat.lt_one_iff.mp (hall u hu))
      omega
    obtain ⟨u, hu, hwu⟩ := hex
    have ⟨hiu, hc4⟩ := (Finset.mem_filter.mp hu).2
    let r := u.erase i
    have hrc : 3 ≤ r.card := by rw [Finset.card_erase_of_mem hiu]; omega
    obtain ⟨s, hs_sub, hsc⟩ := Finset.exists_subset_card_eq hrc
    have hni_s : i ∉ s := fun h => Finset.notMem_erase i u (hs_sub h)
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hsc
    have hia : i ≠ a := fun h => hni_s (h ▸ by simp)
    have hib : i ≠ b := fun h => hni_s (h ▸ by simp)
    have hic : i ≠ c := fun h => hni_s (h ▸ by simp)
    have hau : a ∈ u := Finset.mem_of_mem_erase (hs_sub (by simp))
    have hbu : b ∈ u := Finset.mem_of_mem_erase (hs_sub (by simp))
    have hcu : c ∈ u := Finset.mem_of_mem_erase (hs_sub (by simp))
    have hp2 : ({({i, a} : W n), {i, b}, {i, c}} : Finset (W n)) ⊆
        Finset.univ.filter (fun v : W n => i ∈ v ∧ v.card = 2) := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;>
        simp [Finset.card_pair hia, Finset.card_pair hib, Finset.card_pair hic]
    have hcard2 : ({({i, a} : W n), {i, b}, {i, c}} : Finset (W n)).card = 3 := by
      have d1 : ({i, a} : W n) ≠ {i, b} := by
        intro h; have : a ∈ ({i, b} : W n) := by rw [← h]; simp
        simp [hia.symm, hab] at this
      have d2 : ({i, a} : W n) ≠ {i, c} := by
        intro h; have : a ∈ ({i, c} : W n) := by rw [← h]; simp
        simp [hia.symm, hac] at this
      have d3 : ({i, b} : W n) ≠ {i, c} := by
        intro h; have : b ∈ ({i, c} : W n) := by rw [← h]; simp
        simp [hib.symm, hbc] at this
      rw [Finset.card_insert_of_notMem (by simp [d1, d2]), Finset.card_pair d3]
    have hk2_ge : 3 ≤ k2 w i := by
      calc 3 = ({({i, a} : W n), {i, b}, {i, c}} : Finset (W n)).card := hcard2.symm
        _ = ∑ v ∈ ({({i, a} : W n), {i, b}, {i, c}} : Finset (W n)), 1 := by simp
        _ ≤ ∑ v ∈ ({({i, a} : W n), {i, b}, {i, c}} : Finset (W n)), w v := by
            apply Finset.sum_le_sum; intro v hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            have hvu : v ⊆ u := by
              rcases hv with rfl | rfl | rfl <;> intro z hz <;> simp at hz <;> rcases hz with rfl | rfl <;> assumption
            exact hwu.trans (downClosed_mono hd hvu)
        _ ≤ k2 w i := Finset.sum_le_sum_of_subset hp2
    have hcard_iab : ({i, a, b} : W n).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hia, hib]), Finset.card_pair hab]
    have hcard_iac : ({i, a, c} : W n).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hia, hic]), Finset.card_pair hac]
    have hcard_ibc : ({i, b, c} : W n).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hib, hic]), Finset.card_pair hbc]
    have hp3 : ({({i, a, b} : W n), {i, a, c}, {i, b, c}} : Finset (W n)) ⊆
        Finset.univ.filter (fun v : W n => i ∈ v ∧ v.card = 3) := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · simp [hcard_iab]
      · simp [hcard_iac]
      · simp [hcard_ibc]
    have hcard3 : ({({i, a, b} : W n), {i, a, c}, {i, b, c}} : Finset (W n)).card = 3 := by
      have d1 : ({i, a, b} : W n) ≠ {i, a, c} := by
        intro h; have : b ∈ ({i, a, c} : W n) := by rw [← h]; simp
        simp [hib.symm, hab.symm, hbc] at this
      have d2 : ({i, a, b} : W n) ≠ {i, b, c} := by
        intro h; have : a ∈ ({i, b, c} : W n) := by rw [← h]; simp
        simp [hia.symm, hab, hac] at this
      have d3 : ({i, a, c} : W n) ≠ {i, b, c} := by
        intro h; have : a ∈ ({i, b, c} : W n) := by rw [← h]; simp
        simp [hia.symm, hab, hac] at this
      rw [Finset.card_insert_of_notMem (by simp [d1, d2]), Finset.card_pair d3]
    have hk3_ge : 3 ≤ k3 w i := by
      calc 3 = ({({i, a, b} : W n), {i, a, c}, {i, b, c}} : Finset (W n)).card := hcard3.symm
        _ = ∑ v ∈ ({({i, a, b} : W n), {i, a, c}, {i, b, c}} : Finset (W n)), 1 := by simp
        _ ≤ ∑ v ∈ ({({i, a, b} : W n), {i, a, c}, {i, b, c}} : Finset (W n)), w v := by
            apply Finset.sum_le_sum; intro v hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            have hvu : v ⊆ u := by
              rcases hv with rfl | rfl | rfl <;> intro z hz <;> simp at hz <;> rcases hz with rfl | rfl | rfl <;> assumption
            exact hwu.trans (downClosed_mono hd hvu)
        _ ≤ k3 w i := Finset.sum_le_sum_of_subset hp3
    exact ⟨hk2_ge, hk3_ge⟩
  have hk3_one_imp : 1 ≤ k3 w i → 2 ≤ k2 w i := by
    intro hk3
    have hex : ∃ u ∈ Finset.univ.filter (fun u : W n => i ∈ u ∧ u.card = 3), 1 ≤ w u := by
      by_contra! hall
      have hz : k3 w i = 0 := Finset.sum_eq_zero (fun u hu => Nat.lt_one_iff.mp (hall u hu))
      omega
    obtain ⟨u, hu, hwu⟩ := hex
    have ⟨hiu, hc3⟩ := (Finset.mem_filter.mp hu).2
    have hrc : (u.erase i).card = 2 := by rw [Finset.card_erase_of_mem hiu]; omega
    obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hrc
    have ha_er : a ∈ u.erase i := by rw [heq]; simp
    have hb_er : b ∈ u.erase i := by rw [heq]; simp
    have hia : i ≠ a := (Finset.mem_erase.mp ha_er).1.symm
    have hib : i ≠ b := (Finset.mem_erase.mp hb_er).1.symm
    have hau : a ∈ u := Finset.mem_of_mem_erase ha_er
    have hbu : b ∈ u := Finset.mem_of_mem_erase hb_er
    have d1 : ({i, a} : W n) ≠ {i, b} := by
      intro h; have : a ∈ ({i, b} : W n) := by rw [← h]; simp
      simp [hia.symm, hab] at this
    have hsub : ({({i, a} : W n), {i, b}} : Finset (W n)) ⊆
        Finset.univ.filter (fun v : W n => i ∈ v ∧ v.card = 2) := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp [Finset.card_pair hia, Finset.card_pair hib]
    calc 2 = ({({i, a} : W n), {i, b}} : Finset (W n)).card := (Finset.card_pair d1).symm
      _ = ∑ v ∈ ({({i, a} : W n), {i, b}} : Finset (W n)), 1 := by simp
      _ ≤ ∑ v ∈ ({({i, a} : W n), {i, b}} : Finset (W n)), w v := by
          apply Finset.sum_le_sum; intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          have hvu : v ⊆ u := by
            rcases hv with rfl | rfl <;> intro z hz <;> simp at hz <;> rcases hz with rfl | rfl <;> assumption
          exact hwu.trans (downClosed_mono hd hvu)
      _ ≤ k2 w i := Finset.sum_le_sum_of_subset hsub
  have hk3_two_imp : 2 ≤ k3 w i → 19 ≤ Tcharge w i := by
    intro hk3
    let S3 := (Finset.univ.filter (fun u : W n => i ∈ u ∧ u.card = 3)).filter (fun u => 1 ≤ w u)
    by_cases hbig : ∃ u ∈ S3, 2 ≤ w u
    · obtain ⟨u, hu, hwu⟩ := hbig
      have hu' := (Finset.mem_filter.mp hu).1
      have ⟨hiu, hc3⟩ := (Finset.mem_filter.mp hu').2
      have hrc : (u.erase i).card = 2 := by rw [Finset.card_erase_of_mem hiu]; omega
      obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hrc
      have ha_er : a ∈ u.erase i := by rw [heq]; simp
      have hb_er : b ∈ u.erase i := by rw [heq]; simp
      have hia : i ≠ a := (Finset.mem_erase.mp ha_er).1.symm
      have hib : i ≠ b := (Finset.mem_erase.mp hb_er).1.symm
      have hau : a ∈ u := Finset.mem_of_mem_erase ha_er
      have hbu : b ∈ u := Finset.mem_of_mem_erase hb_er
      have hk1_2 : 2 ≤ k1 w i := hwu.trans (downClosed_mono hd (Finset.singleton_subset_iff.mpr hiu))
      have d1 : ({i, a} : W n) ≠ {i, b} := by
        intro h; have : a ∈ ({i, b} : W n) := by rw [← h]; simp
        simp [hia.symm, hab] at this
      have hsub : ({({i, a} : W n), {i, b}} : Finset (W n)) ⊆
          Finset.univ.filter (fun v : W n => i ∈ v ∧ v.card = 2) := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> simp [Finset.card_pair hia, Finset.card_pair hib]
      have hk2_4 : 4 ≤ k2 w i := by
        calc 4 = ∑ v ∈ ({({i, a} : W n), {i, b}} : Finset (W n)), 2 := by simp [Finset.card_pair d1]
          _ ≤ ∑ v ∈ ({({i, a} : W n), {i, b}} : Finset (W n)), w v := by
              apply Finset.sum_le_sum; intro v hv
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              have hvu : v ⊆ u := by
                rcases hv with rfl | rfl <;> intro z hz <;> simp at hz <;> rcases hz with rfl | rfl <;> assumption
              exact hwu.trans (downClosed_mono hd hvu)
          _ ≤ k2 w i := Finset.sum_le_sum_of_subset hsub
      omega
    · push Not at hbig
      have hS3_card : 2 ≤ S3.card := by
        have hsum : k3 w i = ∑ u ∈ S3, w u := by
          unfold k3 S3
          symm
          exact Finset.sum_filter_of_ne (fun u _ hne => by omega)
        have hle : ∑ u ∈ S3, w u ≤ S3.card := by
          calc ∑ u ∈ S3, w u ≤ ∑ _u ∈ S3, 1 := Finset.sum_le_sum (fun u hu => by have := hbig u hu; omega)
            _ = S3.card := by simp
        omega
      obtain ⟨u1, hu1, u2, hu2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S3.card)
      have ⟨hu1f, hw1⟩ := Finset.mem_filter.mp hu1
      have ⟨hu2f, hw2⟩ := Finset.mem_filter.mp hu2
      have ⟨hi1, hc1⟩ := (Finset.mem_filter.mp hu1f).2
      have ⟨hi2, hc2⟩ := (Finset.mem_filter.mp hu2f).2
      let U := (u1.erase i) ∪ (u2.erase i)
      have hUc : 3 ≤ U.card := by
        have hc1' : (u1.erase i).card = 2 := by rw [Finset.card_erase_of_mem hi1]; omega
        have hc2' : (u2.erase i).card = 2 := by rw [Finset.card_erase_of_mem hi2]; omega
        have hne' : u1.erase i ≠ u2.erase i := by
          intro h; exact hne (by rw [← Finset.insert_erase hi1, ← Finset.insert_erase hi2, h])
        have hlt : (u1.erase i).card < U.card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_union_left, fun heq => hne' ?_⟩
          have hsub : u2.erase i ⊆ u1.erase i := heq ▸ Finset.subset_union_right
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        omega
      have hk2_3 : 3 ≤ k2 w i := by
        let P := U.image (fun x => ({i, x} : W n))
        have hPinj : Set.InjOn (fun x => ({i, x} : W n)) U := by
          intro a ha b _ heq
          dsimp only at heq
          have hia : a ≠ i := by intro h; subst h; simp [U] at ha
          have ha_in : a ∈ ({i, b} : W n) := by rw [← heq]; simp
          simp [hia] at ha_in; exact ha_in
        have hPsub : P ⊆ Finset.univ.filter (fun v : W n => i ∈ v ∧ v.card = 2) := by
          intro v hv
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
          have hia : i ≠ a := by intro h; subst h; simp [U] at ha
          simp [Finset.card_pair hia]
        calc 3 ≤ U.card := hUc
          _ = P.card := (Finset.card_image_of_injOn hPinj).symm
          _ = ∑ _v ∈ P, 1 := by simp
          _ ≤ ∑ v ∈ P, w v := by
              apply Finset.sum_le_sum; intro v hv
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
              rcases Finset.mem_union.mp ha with ha1 | ha2
              · have hsub : ({i, a} : W n) ⊆ u1 := by
                  intro z hz; simp at hz; rcases hz with rfl | rfl
                  · exact hi1
                  · exact Finset.mem_of_mem_erase ha1
                exact hw1.trans (downClosed_mono hd hsub)
              · have hsub : ({i, a} : W n) ⊆ u2 := by
                  intro z hz; simp at hz; rcases hz with rfl | rfl
                  · exact hi2
                  · exact Finset.mem_of_mem_erase ha2
                exact hw2.trans (downClosed_mono hd hsub)
          _ ≤ k2 w i := Finset.sum_le_sum_of_subset hPsub
      omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hk3 : k3 w i = 0
    · by_cases hk4 : k4 w i = 0
      · omega
      · have ⟨_, h3⟩ := hbig_imp (by omega); omega
    · have := hk3_one_imp (by omega); omega
  · intro hk3 hk4; omega
  · intro hk3
    by_cases hk4 : k4 w i = 0
    · have h2 := hk3_one_imp (by omega)
      by_cases h1 : k1 w i = 1 ∧ k2 w i = 2
      · exact Or.inl ⟨h1.1, h1.2, hk4⟩
      · exact Or.inr (by omega)
    · have ⟨_, h3⟩ := hbig_imp (by omega); omega
  · rintro (h3 | h4)
    · exact hk3_two_imp h3
    · have ⟨h2, h3⟩ := hbig_imp h4; omega

theorem mass_lower_bound {n q : Nat} (hn : n = 4 + 3 * q) {w : W n → Nat}
    (hd : DownClosed w) (h4 : ∀ i : Fin n, 4 ≤ edgeCount w i) :
    11 + 7 * q ≤ mass w := by
  have hdeg : ∀ i : Fin n, 4 ≤ degSum w i := fun i => by
    unfold degSum; rw [← edgeCount_of_downClosed hd i]; exact h4 i
  have hT : ∀ i : Fin n, 14 ≤ Tcharge w i := fun i => (local_Tcharge_bounds hd i (hdeg i)).1
  have hsumT : 14 * n ≤ ∑ i : Fin n, Tcharge w i := by
    calc 14 * n = ∑ _i : Fin n, 14 := by simp [mul_comm]
      _ ≤ ∑ i : Fin n, Tcharge w i := Finset.sum_le_sum (fun i _ => hT i)
  have hdc := double_count_Tcharge w
  have hw0 : 1 ≤ w ∅ := by
    let i0 : Fin n := ⟨0, by omega⟩
    have hk1 : 1 ≤ w {i0} := by
      by_contra! h0
      have hall : ∀ u ∈ Finset.univ.filter (fun u : W n => i0 ∈ u), w u = 0 := by
        intro u hu
        have := downClosed_mono hd (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hu).2)
        omega
      have : degSum w i0 = 0 := Finset.sum_eq_zero hall
      have := hdeg i0; omega
    exact hk1.trans (downClosed_mono hd (Finset.empty_subset _))
  have hm_ge : w ∅ ≤ mass w := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ ∅)
  omega

def cube {n : Nat} (root axes : W n) : Finset (W n) :=
  Finset.univ.filter (fun x : W n => ∀ i : Fin n, i ∉ axes → (i ∈ x ↔ i ∈ root))

theorem mem_cube {n : Nat} {root axes x : W n} :
    x ∈ cube root axes ↔ ∀ i : Fin n, i ∉ axes → (i ∈ x ↔ i ∈ root) := by
  simp [cube]

theorem root_mem_cube {n : Nat} (root axes : W n) : root ∈ cube root axes := by
  simp [cube]

theorem cube_eq_of_mem {n : Nat} {root axes x : W n} (hx : x ∈ cube root axes) :
    cube x axes = cube root axes := by
  ext y; simp only [mem_cube]
  constructor <;> intro h i hi
  · exact (h i hi).trans (mem_cube.mp hx i hi)
  · exact (h i hi).trans (mem_cube.mp hx i hi).symm

theorem card_cube {n : Nat} (root axes : W n) : (cube root axes).card = 2 ^ axes.card := by
  have hbij : (cube root axes).card = axes.powerset.card := by
    refine Finset.card_bij (fun x _ => x ∩ axes) ?_ ?_ ?_
    · intro x _; simp [Finset.mem_powerset]
    · intro x hx y hy heq
      ext i
      by_cases hi : i ∈ axes
      · have h1 : i ∈ x ∩ axes ↔ i ∈ y ∩ axes := by rw [heq]
        simpa [hi] using h1
      · exact (mem_cube.mp hx i hi).trans (mem_cube.mp hy i hi).symm
    · intro s hs
      have hsub : s ⊆ axes := Finset.mem_powerset.mp hs
      refine ⟨s ∪ (root \ axes), ?_, ?_⟩
      · rw [mem_cube]; intro i hi
        have hns : i ∉ s := fun h => hi (hsub h)
        simp [hi, hns]
      · ext i; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨h1 | ⟨_, h2⟩, ha⟩
          · exact h1
          · exact absurd ha h2
        · intro h; exact ⟨Or.inl h, hsub h⟩
  rw [hbij, Finset.card_powerset]

theorem cube_flip_mem {n : Nat} {root axes x : W n} (hx : x ∈ cube root axes) {k : Fin n} (hk : k ∈ axes) :
    (if k ∈ x then x.erase k else insert k x) ∈ cube root axes := by
  rw [mem_cube]
  intro i hi
  have hik : i ≠ k := fun h => hi (h ▸ hk)
  split_ifs <;> simp [hik, mem_cube.mp hx i hi]

theorem cube_edge_count {n : Nat} (root axes : W n) {k : Fin n} (hk : k ∈ axes) :
    ((cube root axes).filter (fun x => k ∉ x ∧ insert k x ∈ cube root axes)).card = 2 ^ (axes.card - 1) := by
  have hsub : (cube root axes).filter (fun x => k ∉ x ∧ insert k x ∈ cube root axes) =
      cube (root.erase k) (axes.erase k) := by
    ext x
    simp only [Finset.mem_filter, mem_cube]
    constructor
    · rintro ⟨hx, hnk, _⟩ i hi
      by_cases hik : i = k
      · subst hik; simp [hnk]
      · have hia : i ∉ axes := fun h => hi (Finset.mem_erase.mpr ⟨hik, h⟩)
        simpa [hik] using hx i hia
    · intro hx
      have hnk : k ∉ x := by
        have := hx k (Finset.notMem_erase k axes)
        simpa using this
      have hx' : ∀ i, i ∉ axes → (i ∈ x ↔ i ∈ root) := by
        intro i hi
        have hik : i ≠ k := fun h => hi (h ▸ hk)
        have := hx i (by simp [hi])
        simpa [hik] using this
      refine ⟨hx', hnk, fun i hi => ?_⟩
      have hik : i ≠ k := fun h => hi (h ▸ hk)
      simpa [hik] using hx' i hi
  rw [hsub, card_cube, Finset.card_erase_of_mem hk]

theorem four_cube_retained_edges {n : Nat} {base axes : W n} (ha : axes.card = 4)
    {holes : Finset (W n)} (hsub : holes ⊆ cube base axes) (hcard : holes.card = 5)
    {k : Fin n} (hk : k ∈ axes) :
    ((cube base axes \ holes).filter (fun x => k ∉ x ∧ insert k x ∈ cube base axes \ holes)).card =
      3 + (holes.filter (fun x => k ∉ x ∧ insert k x ∈ holes)).card := by
  let Q := cube base axes
  let Q0 := Q.filter (fun x => k ∉ x)
  have hQ0_card : Q0.card = 8 := by
    have h1 := cube_edge_count base axes hk
    have heq : Q.filter (fun x => k ∉ x ∧ insert k x ∈ Q) = Q0 := by
      ext x; simp only [Q, Q0, Finset.mem_filter]
      constructor
      · rintro ⟨hx, hnk, _⟩; exact ⟨hx, hnk⟩
      · rintro ⟨hx, hnk⟩
        refine ⟨hx, hnk, ?_⟩
        have := cube_flip_mem hx hk; simpa [hnk] using this
    rw [heq] at h1; rw [h1, ha]; decide
  have hsum : ∑ x ∈ Q0, ((if x ∈ holes then 1 else 0) + (if insert k x ∈ holes then 1 else 0)) = 5 := by
    rw [Finset.sum_add_distrib]
    have s1 : ∑ x ∈ Q0, (if x ∈ holes then 1 else 0) = (holes.filter (fun x => k ∉ x)).card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext x; simp only [Q0, Q, Finset.mem_filter]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨hsub h1, h2⟩, h1⟩⟩
    have s2 : ∑ x ∈ Q0, (if insert k x ∈ holes then 1 else 0) = (holes.filter (fun x => k ∈ x)).card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      refine Finset.card_bij (fun x _ => insert k x) ?_ ?_ ?_
      · intro x hx
        have hi : insert k x ∈ holes := (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr ⟨hi, Finset.mem_insert_self _ _⟩
      · intro x hx y hy heq
        have hnx : k ∉ x := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
        have hny : k ∉ y := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
        rw [← Finset.erase_insert hnx, ← Finset.erase_insert hny, heq]
      · intro y hy
        have ⟨hyh, hyk⟩ := Finset.mem_filter.mp hy
        have hyQ : y ∈ Q := hsub hyh
        have herQ : y.erase k ∈ Q := by
          have := cube_flip_mem hyQ hk; simpa [hyk] using this
        refine ⟨y.erase k, ?_, Finset.insert_erase hyk⟩
        simp [Q0, herQ, Finset.insert_erase hyk, hyh]
    rw [s1, s2]
    have hsplit := Finset.card_filter_add_card_filter_not (s := holes) (p := fun x => k ∉ x)
    have hneg : holes.filter (fun x => ¬k ∉ x) = holes.filter (fun x => k ∈ x) := by
      ext x; simp
    rw [hneg] at hsplit; omega
  have hpoint : ∀ x ∈ Q0,
      (if x ∉ holes ∧ insert k x ∉ holes then 1 else 0) +
      ((if x ∈ holes then 1 else 0) + (if insert k x ∈ holes then 1 else 0)) =
      1 + (if x ∈ holes ∧ insert k x ∈ holes then 1 else 0) := by
    intro x _
    by_cases h1 : x ∈ holes <;> by_cases h2 : insert k x ∈ holes <;> simp [h1, h2]
  have htot := Finset.sum_congr (s₁ := Q0) (s₂ := Q0) rfl hpoint
  rw [Finset.sum_add_distrib, hsum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hQ0_card] at htot
  have hret : ∑ x ∈ Q0, (if x ∉ holes ∧ insert k x ∉ holes then 1 else 0) =
      ((Q \ holes).filter (fun x => k ∉ x ∧ insert k x ∈ Q \ holes)).card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext x
    simp only [Q0, Q, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hxQ, hnk⟩, h1, h2⟩
      have hixQ : insert k x ∈ cube base axes := by have := cube_flip_mem hxQ hk; simpa [hnk] using this
      exact ⟨⟨hxQ, h1⟩, hnk, hixQ, h2⟩
    · rintro ⟨⟨hxQ, h1⟩, hnk, _, h2⟩
      exact ⟨⟨hxQ, hnk⟩, h1, h2⟩
  have hhol : ∑ x ∈ Q0, (if x ∈ holes ∧ insert k x ∈ holes then 1 else 0) =
      (holes.filter (fun x => k ∉ x ∧ insert k x ∈ holes)).card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext x
    simp only [Q0, Q, Finset.mem_filter]
    constructor
    · rintro ⟨⟨_, hnk⟩, h1, h2⟩; exact ⟨h1, hnk, h2⟩
    · rintro ⟨h1, hnk, h2⟩; exact ⟨⟨hsub h1, hnk⟩, h1, h2⟩
  rw [hret, hhol] at htot
  dsimp only [Q] at htot
  omega

def CubeAdj {n : Nat} (x y : W n) : Prop :=
  ∃ k : Fin n, (k ∉ x ∧ y = insert k x) ∨ (k ∉ y ∧ x = insert k y)

theorem cubeAdj_symm {n : Nat} {x y : W n} (h : CubeAdj x y) : CubeAdj y x := by
  obtain ⟨k, h1 | h2⟩ := h
  · exact ⟨k, Or.inr h1⟩
  · exact ⟨k, Or.inl h2⟩

inductive AdjReach {n : Nat} (P : W n → Prop) : W n → W n → Prop
  | refl {x : W n} (hx : P x) : AdjReach P x x
  | step {x y z : W n} (hx : P x) (hadj : CubeAdj x y) (hrest : AdjReach P y z) : AdjReach P x z

theorem adjReach_trans {n : Nat} {P : W n → Prop} {x y z : W n}
    (h1 : AdjReach P x y) (h2 : AdjReach P y z) : AdjReach P x z := by
  induction h1 with
  | refl _ => exact h2
  | step hx hadj _ ih => exact AdjReach.step hx hadj (ih h2)

theorem adjReach_end {n : Nat} {P : W n → Prop} {x y : W n} (h : AdjReach P x y) : P y := by
  induction h with
  | refl hx => exact hx
  | step _ _ _ ih => exact ih

theorem adjReach_symm {n : Nat} {P : W n → Prop} {x y : W n} (h : AdjReach P x y) :
    AdjReach P y x := by
  induction h with
  | refl hx => exact AdjReach.refl hx
  | step hx hadj hrest ih =>
    exact adjReach_trans ih (AdjReach.step (by cases hrest <;> assumption) (cubeAdj_symm hadj) (AdjReach.refl hx))

theorem q3_two_connected {n : Nat} {root dirs : W n} (hd : dirs.card = 3)
    {a : W n} (ha : a ∈ cube root dirs) :
    (∃ y ∈ cube root dirs, y ≠ a ∧ CubeAdj a y) ∧
    ∀ x y : W n, x ∈ cube root dirs → x ≠ a → y ∈ cube root dirs → y ≠ a →
      AdjReach (fun z => z ∈ cube root dirs ∧ z ≠ a) x y := by
  let opp : W n := symmDiff a dirs
  have hopp_mem : opp ∈ cube root dirs := by
    rw [mem_cube]; intro i hi
    have : i ∈ opp ↔ i ∈ a := by simp [opp, Finset.mem_symmDiff, hi]
    exact this.trans (mem_cube.mp ha i hi)
  have hreach_opp : ∀ x : W n, x ∈ cube root dirs → x ≠ a →
      AdjReach (fun z => z ∈ cube root dirs ∧ z ≠ a) x opp := by
    suffices ∀ m : Nat, ∀ x : W n, x ∈ cube root dirs → x ≠ a → (symmDiff x opp).card ≤ m →
        AdjReach (fun z => z ∈ cube root dirs ∧ z ≠ a) x opp from
      fun x hx hxa => this (symmDiff x opp).card x hx hxa le_rfl
    intro m
    induction m with
    | zero =>
      intro x hx hxa hcard
      have hsd : symmDiff x opp = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      have hxe : x = opp := symmDiff_eq_bot.mp hsd
      subst hxe; exact AdjReach.refl ⟨hx, hxa⟩
    | succ m ih =>
      intro x hx hxa hcard
      by_cases hxe : x = opp
      · subst hxe; exact AdjReach.refl ⟨hx, hxa⟩
      · have hne : (symmDiff x opp).Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => hxe (symmDiff_eq_bot.mp h))
        obtain ⟨k, hk⟩ := hne
        have hk_dirs : k ∈ dirs := by
          by_contra hnk
          have h1 := mem_cube.mp hx k hnk
          have h2 := mem_cube.mp hopp_mem k hnk
          simp [Finset.mem_symmDiff, h1, h2] at hk
        let x' : W n := if k ∈ x then x.erase k else insert k x
        have hx'_mem : x' ∈ cube root dirs := cube_flip_mem hx hk_dirs
        have hx'_adj : CubeAdj x x' := by
          by_cases hkx : k ∈ x
          · have hx'_eq : x' = x.erase k := by simp [x', hkx]
            refine ⟨k, Or.inr ⟨by rw [hx'_eq]; exact Finset.notMem_erase k x, ?_⟩⟩
            rw [hx'_eq, Finset.insert_erase hkx]
          · refine ⟨k, Or.inl ⟨hkx, by simp [x', hkx]⟩⟩
        have hx'_ne : x' ≠ a := by
          intro hxa'
          have hkx_opp : k ∈ x' ↔ k ∈ opp := by
            by_cases hkx : k ∈ x <;> simp [x', hkx] <;> simp [Finset.mem_symmDiff, hkx] at hk <;> tauto
          have hk_opp_a : ¬(k ∈ opp ↔ k ∈ a) := by
            simp [opp, Finset.mem_symmDiff, hk_dirs]
          rw [hxa'] at hkx_opp
          exact hk_opp_a hkx_opp.symm
        have hsd' : symmDiff x' opp = (symmDiff x opp).erase k := by
          ext j
          by_cases hjk : j = k
          · subst hjk
            simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, iff_false]
            by_cases hkx : j ∈ x <;> simp [x', hkx, Finset.mem_symmDiff] at hk ⊢ <;> tauto
          · by_cases hkx : k ∈ x <;> simp [x', hkx, Finset.mem_symmDiff, hjk]
        have hcard' : (symmDiff x' opp).card ≤ m := by
          rw [hsd', Finset.card_erase_of_mem hk]; omega
        exact AdjReach.step ⟨hx, hxa⟩ hx'_adj (ih x' hx'_mem hx'_ne hcard')
  constructor
  · obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < dirs.card)
    let y := if k ∈ a then a.erase k else insert k a
    refine ⟨y, cube_flip_mem ha hk, ?_, ?_⟩
    · intro h
      by_cases hka : k ∈ a
      · have : k ∈ y := h ▸ hka; simp [y, hka] at this
      · have : k ∈ a := h ▸ (by simp [y, hka]); exact hka this
    · by_cases hka : k ∈ a
      · have hy_eq : y = a.erase k := by simp [y, hka]
        exact ⟨k, Or.inr ⟨by rw [hy_eq]; exact Finset.notMem_erase k a, by rw [hy_eq, Finset.insert_erase hka]⟩⟩
      · exact ⟨k, Or.inl ⟨hka, by simp [y, hka]⟩⟩
  · intro x y hx hxa hy hya
    exact adjReach_trans (hreach_opp x hx hxa) (adjReach_symm (hreach_opp y hy hya))

def q4EdgeCountDir (H : Nat) (d : Nat) : Nat :=
  let step := 1 <<< d
  (List.range 16).countP (fun x =>
    (x &&& step) == 0 && H.testBit x && H.testBit (x ^^^ step))

def q4Step (mask s : Nat) : Nat :=
  let s0 := ((s &&& 0x5555) <<< 1) ||| ((s &&& 0xAAAA) >>> 1)
  let s1 := ((s &&& 0x3333) <<< 2) ||| ((s &&& 0xCCCC) >>> 2)
  let s2 := ((s &&& 0x0F0F) <<< 4) ||| ((s &&& 0xF0F0) >>> 4)
  let s3 := ((s &&& 0x00FF) <<< 8) ||| ((s &&& 0xFF00) >>> 8)
  (s ||| s0 ||| s1 ||| s2 ||| s3) &&& mask

def q4Reach (mask s : Nat) : Nat → Nat
  | 0 => s
  | k + 1 => q4Reach mask (q4Step mask s) k

def q4FirstBit (mask : Nat) : Nat :=
  match (List.range 16).find? (fun x => mask.testBit x) with
  | some x => x
  | none => 0

def q4CheckH (H : Nat) : Bool :=
  if q4EdgeCountDir H 0 == 1 && q4EdgeCountDir H 1 == 1 &&
     q4EdgeCountDir H 2 == 1 && q4EdgeCountDir H 3 == 1 then
    let mask := 0xFFFE ^^^ H
    let hasNbr0 := (List.range 4).any (fun d => !(H.testBit (1 <<< d)))
    hasNbr0 && (q4Reach mask (1 <<< q4FirstBit mask) 9 == mask)
  else true

def q4All5 (k lo acc : Nat) : Bool :=
  match k with
  | 0 => q4CheckH acc
  | k + 1 =>
    (List.range (16 - lo)).all (fun off =>
      let v := lo + off
      q4All5 k (v + 1) (acc ||| (1 <<< v)))

set_option maxHeartbeats 0 in
theorem q4All5_true : q4All5 5 1 0 = true := by decide +kernel

theorem q4All5_spec (k lo acc : Nat) (h : q4All5 k lo acc = true)
    (l : List Nat) (hlen : l.length = k) (hsorted : l.Pairwise (· < ·))
    (hlo : ∀ x ∈ l, lo ≤ x ∧ x < 16) :
    q4CheckH (l.foldl (fun a v => a ||| (1 <<< v)) acc) = true := by
  induction k generalizing lo acc l with
  | zero =>
    cases l with
    | nil => simpa [q4All5] using h
    | cons _ _ => simp at hlen
  | succ k ih =>
    cases l with
    | nil => simp at hlen
    | cons v tl =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.pairwise_cons] at hsorted
      have hv := hlo v (by simp)
      simp only [q4All5, List.all_eq_true, List.mem_range] at h
      have hstep := h (v - lo) (by omega)
      rw [show lo + (v - lo) = v by omega] at hstep
      exact ih (v + 1) (acc ||| (1 <<< v)) hstep tl hlen hsorted.2 (fun x hx =>
        ⟨by have := hsorted.1 x hx; omega, (hlo x (by simp [hx])).2⟩)

theorem foldl_or_testBit (l : List Nat) (p : Nat → Bool) (acc : Nat) (y : Nat) :
    (l.foldl (fun a x => if p x then a ||| (1 <<< x) else a) acc).testBit y =
      (acc.testBit y || (y ∈ l ∧ p y)) := by
  induction l generalizing acc with
  | nil => simp
  | cons x tl ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases hpx : p x = true
    · simp only [hpx, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hyx : y = x
      · subst hyx; simp [hpx]
      · have hbit : (decide (x ≤ y) && Nat.testBit 1 (y - x)) = false := by
          rw [Bool.and_eq_false_iff, decide_eq_false_iff_not]
          by_cases hle : x ≤ y
          · right
            have hpos : 0 < y - x := by omega
            cases hk : y - x with
            | zero => omega
            | succ k => simp [Nat.testBit_succ]
          · exact Or.inl hle
        rw [hbit, Bool.or_false]; simp [hyx]
    · have hpx' : p x = false := Bool.eq_false_iff.mpr hpx
      simp only [hpx', Bool.false_eq_true, ↓reduceIte]
      by_cases hyx : y = x
      · subst hyx; simp [hpx']
      · simp [hyx]

theorem q4Step_testBit (mask s y : Nat) (hy : y < 16) :
    (q4Step mask s).testBit y =
      (mask.testBit y && (s.testBit y || (List.range 4).any (fun d => s.testBit (y ^^^ (1 <<< d))))) := by
  have h4 : (List.range 4).any (fun d => s.testBit (y ^^^ (1 <<< d))) =
      (s.testBit (y ^^^ 1) || s.testBit (y ^^^ 2) || s.testBit (y ^^^ 4) || s.testBit (y ^^^ 8)) := by
    simp [List.range_succ, Bool.or_assoc]
  rw [h4]
  unfold q4Step
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  interval_cases y <;> norm_num <;> grind

theorem q4_two_connected {n : Nat} {base axes : W n} (ha : axes.card = 4)
    {holes : Finset (W n)} (hsub : holes ⊆ cube base axes) (hcard : holes.card = 5)
    (hedges : ∀ i ∈ axes, (holes.filter (fun x => i ∉ x ∧ insert i x ∈ holes)).card = 1)
    {a : W n} (ha_mem : a ∈ cube base axes) (ha_nh : a ∉ holes) :
    (∃ y ∈ cube base axes \ holes, y ≠ a ∧ CubeAdj a y) ∧
    ∀ x y : W n, x ∈ cube base axes \ holes → x ≠ a → y ∈ cube base axes \ holes → y ≠ a →
      AdjReach (fun z => z ∈ cube base axes \ holes ∧ z ≠ a) x y := by
  let e : Fin 4 ≃ axes := (Fintype.equivFinOfCardEq (by simp [ha])).symm
  let enc (x : W n) : Nat := ∑ d : Fin 4, if (e d).1 ∈ symmDiff x a then 1 <<< d.val else 0
  let dec (m : Nat) : W n :=
    symmDiff a ((Finset.univ.filter (fun d : Fin 4 => m.testBit d.val)).image (fun d => (e d).1))
  have henc_lt : ∀ x : W n, enc x < 16 := by
    intro x
    have h1 : enc x ≤ ∑ d : Fin 4, (1 <<< d.val) := by
      apply Finset.sum_le_sum; intro d _
      split_ifs
      · exact le_rfl
      · exact Nat.zero_le _
    have h2 : ∑ d : Fin 4, (1 <<< d.val) = 15 := by decide
    omega
  have henc_bit : ∀ (x : W n) (d : Fin 4), (enc x).testBit d.val = decide ((e d).1 ∈ symmDiff x a) := by
    intro x d
    have hsum : enc x =
        ((if (e 0).1 ∈ symmDiff x a then 1 else 0) +
         2 * (if (e 1).1 ∈ symmDiff x a then 1 else 0) +
         4 * (if (e 2).1 ∈ symmDiff x a then 1 else 0) +
         8 * (if (e 3).1 ∈ symmDiff x a then 1 else 0)) := by
      unfold enc
      rw [Fin.sum_univ_four]
      simp [Nat.shiftLeft_eq]
    rw [hsum]
    fin_cases d <;>
      by_cases h0 : (e 0).1 ∈ symmDiff x a <;>
      by_cases h1 : (e 1).1 ∈ symmDiff x a <;>
      by_cases h2 : (e 2).1 ∈ symmDiff x a <;>
      by_cases h3 : (e 3).1 ∈ symmDiff x a <;>
      simp [h0, h1, h2, h3] <;> decide
  have hdec_mem : ∀ m < 16, dec m ∈ cube base axes := by
    intro m _
    rw [mem_cube]; intro i hi
    have hni : i ∉ ((Finset.univ.filter (fun d : Fin 4 => m.testBit d.val)).image (fun d => (e d).1)) := by
      intro hm; obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hm; exact hi (e d).2
    have h1 : i ∈ dec m ↔ i ∈ a := by simp [dec, Finset.mem_symmDiff, hni]
    exact h1.trans (mem_cube.mp ha_mem i hi)
  have hdec_enc : ∀ x ∈ cube base axes, dec (enc x) = x := by
    intro x hx
    ext i
    by_cases hi : i ∈ axes
    · obtain ⟨d, hd⟩ := e.surjective ⟨i, hi⟩
      have hdi : (e d).1 = i := congrArg Subtype.val hd
      have him : i ∈ (Finset.univ.filter (fun d' : Fin 4 => (enc x).testBit d'.val)).image (fun d' => (e d').1) ↔
          i ∈ symmDiff x a := by
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨d', hb, heq⟩
          have hd' : d' = d := e.injective (Subtype.ext (heq.trans hdi.symm))
          subst hd'
          rw [henc_bit, decide_eq_true_eq, hdi] at hb
          exact hb
        · intro hsd
          refine ⟨d, ?_, hdi⟩
          rw [henc_bit, hdi, decide_eq_true_eq]; exact hsd
      simp only [dec, Finset.mem_symmDiff, him]
      tauto
    · have hni : i ∉ ((Finset.univ.filter (fun d : Fin 4 => (enc x).testBit d.val)).image (fun d => (e d).1)) := by
        intro hm; obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hm; exact hi (e d).2
      have h1 : i ∈ dec (enc x) ↔ i ∈ a := by simp [dec, Finset.mem_symmDiff, hni]
      exact h1.trans ((mem_cube.mp ha_mem i hi).trans (mem_cube.mp hx i hi).symm)
  have henc_dec : ∀ m < 16, enc (dec m) = m := by
    intro m hm
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 4
    · let d : Fin 4 := ⟨k, hk⟩
      have hsd : (e d).1 ∈ symmDiff (dec m) a ↔ m.testBit d.val = true := by
        have h1 : symmDiff (dec m) a =
            (Finset.univ.filter (fun d' : Fin 4 => m.testBit d'.val)).image (fun d' => (e d').1) := by
          ext j; simp only [dec, Finset.mem_symmDiff]; tauto
        rw [h1]
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨d', hb, heq⟩
          have : d' = d := e.injective (Subtype.ext heq)
          rwa [← this]
        · intro hb; exact ⟨d, hb, rfl⟩
      have hbt := henc_bit (dec m) d
      simp only [hsd] at hbt
      simpa [d] using hbt
    · have hpow : 16 ≤ 2 ^ k := by
        calc 16 = 2 ^ 4 := by decide
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      have h1 : (enc (dec m)).testBit k = false :=
        Nat.testBit_lt_two_pow ((henc_lt (dec m)).trans_le hpow)
      have h2 : m.testBit k = false :=
        Nat.testBit_lt_two_pow (hm.trans_le hpow)
      rw [h1, h2]
  have henc_a : enc a = 0 := by
    unfold enc; simp
  have henc_xor : ∀ (m : Nat), m < 16 → ∀ (d : Fin 4),
      CubeAdj (dec m) (dec (m ^^^ (1 <<< d.val))) := by
    intro m hm d
    have hdiff : ∀ i : Fin n, i ≠ (e d).1 → (i ∈ dec (m ^^^ (1 <<< d.val)) ↔ i ∈ dec m) := by
      intro i hi
      simp only [dec, Finset.mem_symmDiff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      have him : (∃ d' : Fin 4, (m ^^^ (1 <<< d.val)).testBit d'.val = true ∧ (e d').1 = i) ↔
          (∃ d' : Fin 4, m.testBit d'.val = true ∧ (e d').1 = i) := by
        constructor <;> rintro ⟨d', hb, rfl⟩
        · have hne : d' ≠ d := fun h => hi (by rw [h])
          have hbit : (1 <<< d.val).testBit d'.val = false := by
            revert hne; fin_cases d <;> fin_cases d' <;> decide
          rw [Nat.testBit_xor, hbit, Bool.xor_false] at hb
          exact ⟨d', hb, rfl⟩
        · have hne : d' ≠ d := fun h => hi (by rw [h])
          have hbit : (1 <<< d.val).testBit d'.val = false := by
            revert hne; fin_cases d <;> fin_cases d' <;> decide
          refine ⟨d', ?_, rfl⟩
          rw [Nat.testBit_xor, hbit, Bool.xor_false]; exact hb
      rw [him]
    have hflip : ((e d).1 ∈ dec (m ^^^ (1 <<< d.val))) ↔ (e d).1 ∉ dec m := by
      simp only [dec, Finset.mem_symmDiff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : (∃ d' : Fin 4, (m ^^^ (1 <<< d.val)).testBit d'.val = true ∧ (e d').1 = (e d).1) ↔
          m.testBit d.val = false := by
        constructor
        · rintro ⟨d', hb, heq⟩
          have hd' : d' = d := e.injective (Subtype.ext heq)
          subst hd'
          have hbit : (1 <<< d'.val).testBit d'.val = true := by fin_cases d' <;> decide
          rw [Nat.testBit_xor, hbit] at hb; cases h : m.testBit d'.val <;> simp_all
        · intro hb
          refine ⟨d, ?_, rfl⟩
          have hbit : (1 <<< d.val).testBit d.val = true := by fin_cases d <;> decide
          rw [Nat.testBit_xor, hbit, hb]; rfl
      have h2 : (∃ d' : Fin 4, m.testBit d'.val = true ∧ (e d').1 = (e d).1) ↔ m.testBit d.val = true := by
        constructor
        · rintro ⟨d', hb, heq⟩; have : d' = d := e.injective (Subtype.ext heq); rwa [← this]
        · intro hb; exact ⟨d, hb, rfl⟩
      rw [h1, h2]
      cases m.testBit d.val <;> by_cases hia : (e d).1 ∈ a <;> simp [hia]
    by_cases hmem : (e d).1 ∈ dec m
    · refine ⟨(e d).1, Or.inr ⟨fun h => (hflip.mp h) hmem, ?_⟩⟩
      ext i; by_cases hi : i = (e d).1
      · subst hi; simp [hmem]
      · simp [hi, hdiff i hi]
    · refine ⟨(e d).1, Or.inl ⟨hmem, ?_⟩⟩
      ext i; by_cases hi : i = (e d).1
      · subst hi; simp [hflip.mpr hmem]
      · simp [hi, hdiff i hi]

  let Hset : Finset Nat := holes.image enc
  have henc_inj : Set.InjOn enc holes := by
    intro x hx y hy hxy
    rw [← hdec_enc x (hsub hx), ← hdec_enc y (hsub hy), hxy]
  have hHset_card : Hset.card = 5 := by
    rw [Finset.card_image_of_injOn henc_inj, hcard]
  have hHset_bounds : ∀ v ∈ Hset, 1 ≤ v ∧ v < 16 := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    refine ⟨?_, henc_lt x⟩
    by_contra! h0
    have hz : enc x = 0 := by omega
    have hxa : x = a := by rw [← hdec_enc x (hsub hx), hz, ← henc_a, hdec_enc a ha_mem]
    exact ha_nh (hxa ▸ hx)
  let l : List Nat := Hset.sort (· ≤ ·)
  have hl_len : l.length = 5 := by simp [l, hHset_card]
  have hl_mem : ∀ v, v ∈ l ↔ v ∈ Hset := fun v => Finset.mem_sort (· ≤ ·)
  have hl_sorted : l.Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort Hset (· ≤ ·)
    have hnd := Finset.sort_nodup Hset (· ≤ ·)
    rw [List.pairwise_iff_getElem] at hle ⊢
    intro i j hi hj hij
    have h1 : l[i] ≤ l[j] := hle i j hi hj hij
    have h2 : l[i] ≠ l[j] := fun h => absurd ((List.Nodup.getElem_inj_iff hnd).mp h) (by omega)
    omega
  let Hmask : Nat := l.foldl (fun acc v => acc ||| (1 <<< v)) 0
  have hHmask_bit : ∀ v : Nat, Hmask.testBit v = decide (v ∈ Hset) := by
    intro v
    have h1 := foldl_or_testBit l (fun _ => true) 0 v
    have hfold : l.foldl (fun a x => if true then a ||| (1 <<< x) else a) 0 = Hmask := by
      simp [Hmask]
    rw [hfold] at h1
    rw [h1]; simp [hl_mem]
  have hchk : q4CheckH Hmask = true :=
    q4All5_spec 5 1 0 q4All5_true l hl_len hl_sorted (fun x hx => hHset_bounds x ((hl_mem x).mp hx))

  have hedge_eq : ∀ d : Fin 4, q4EdgeCountDir Hmask d.val = 1 := by
    intro d
    let i := (e d).1
    have hi_ax : i ∈ axes := (e d).2
    have h1 := hedges i hi_ax
    suffices hsu : q4EdgeCountDir Hmask d.val = (holes.filter (fun x => i ∉ x ∧ insert i x ∈ holes)).card by
      omega
    unfold q4EdgeCountDir
    dsimp only
    have hcnt : (List.range 16).countP (fun x =>
        (x &&& (1 <<< d.val)) == 0 && Hmask.testBit x && Hmask.testBit (x ^^^ (1 <<< d.val))) =
        ((Finset.range 16).filter (fun x =>
          (x &&& (1 <<< d.val)) = 0 ∧ x ∈ Hset ∧ (x ^^^ (1 <<< d.val)) ∈ Hset)).card := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      congr 1; ext x
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter, Finset.mem_range,
        Bool.and_eq_true, beq_iff_eq, hHmask_bit, decide_eq_true_eq, and_assoc]
    rw [hcnt]

    refine Finset.card_bij (fun x _ => if i ∈ dec x then dec (x ^^^ (1 <<< d.val)) else dec x) ?_ ?_ ?_
    · intro x hx
      have ⟨hx16, hx0, hxH, hxxH⟩ := Finset.mem_filter.mp hx
      have hx16' : x < 16 := Finset.mem_range.mp hx16
      have hxx16' : x ^^^ (1 <<< d.val) < 16 := by
        apply Nat.xor_lt_two_pow (n := 4) hx16'; fin_cases d <;> decide
      have hdxH : dec x ∈ holes := by
        obtain ⟨u, hu, heu⟩ := Finset.mem_image.mp hxH
        rwa [← heu, hdec_enc u (hsub hu)]
      have hdxxH : dec (x ^^^ (1 <<< d.val)) ∈ holes := by
        obtain ⟨u, hu, heu⟩ := Finset.mem_image.mp hxxH
        rwa [← heu, hdec_enc u (hsub hu)]
      have hadj := henc_xor x hx16' d

      have hflip : (i ∈ dec (x ^^^ (1 <<< d.val))) ↔ i ∉ dec x := by
        obtain ⟨k, ⟨hnk, heq⟩ | ⟨hnk, heq⟩⟩ := hadj
        ·
          by_cases hki : k = i
          · subst hki; rw [heq]; simp [hnk]
          · exfalso
            have hbit1 := henc_bit (dec x) d
            have hbit2 := henc_bit (dec (x ^^^ (1 <<< d.val))) d
            rw [henc_dec x hx16'] at hbit1
            rw [henc_dec _ hxx16'] at hbit2
            have heqi : i ∈ dec (x ^^^ (1 <<< d.val)) ↔ i ∈ dec x := by rw [heq]; simp [Ne.symm hki]
            have hsd_eq : (i ∈ symmDiff (dec (x ^^^ (1 <<< d.val))) a) ↔ (i ∈ symmDiff (dec x) a) := by
              simp [Finset.mem_symmDiff, heqi]
            have hbd : (1 <<< d.val).testBit d.val = true := by fin_cases d <;> decide
            rw [Nat.testBit_xor, hbd] at hbit2
            change (x.testBit d.val ^^ true) = decide (i ∈ symmDiff (dec (x ^^^ (1 <<< d.val))) a) at hbit2
            change x.testBit d.val = decide (i ∈ symmDiff (dec x) a) at hbit1
            simp only [hsd_eq] at hbit2
            cases x.testBit d.val <;> simp_all
        · by_cases hki : k = i
          · subst hki; rw [heq]; simp [hnk]
          · exfalso
            have hbit1 := henc_bit (dec x) d
            have hbit2 := henc_bit (dec (x ^^^ (1 <<< d.val))) d
            rw [henc_dec x hx16'] at hbit1
            rw [henc_dec _ hxx16'] at hbit2
            have heqi : i ∈ dec x ↔ i ∈ dec (x ^^^ (1 <<< d.val)) := by rw [heq]; simp [Ne.symm hki]
            have hsd_eq : (i ∈ symmDiff (dec (x ^^^ (1 <<< d.val))) a) ↔ (i ∈ symmDiff (dec x) a) := by
              simp [Finset.mem_symmDiff, heqi]
            have hbd : (1 <<< d.val).testBit d.val = true := by fin_cases d <;> decide
            rw [Nat.testBit_xor, hbd] at hbit2
            change (x.testBit d.val ^^ true) = decide (i ∈ symmDiff (dec (x ^^^ (1 <<< d.val))) a) at hbit2
            change x.testBit d.val = decide (i ∈ symmDiff (dec x) a) at hbit1
            simp only [hsd_eq] at hbit2
            cases x.testBit d.val <;> simp_all
      have hpair_eq : ∀ u v : W n, CubeAdj u v → (i ∈ v ↔ i ∉ u) →
          (i ∉ u → insert i u = v) ∧ (i ∈ u → insert i v = u) := by
        intro u v huv hfl
        obtain ⟨k, ⟨hnk, heq⟩ | ⟨hnk, heq⟩⟩ := huv
        · have hki : k = i := by
            by_contra hne; have : i ∈ v ↔ i ∈ u := by rw [heq]; simp [Ne.symm hne]
            tauto
          subst hki; exact ⟨fun _ => heq.symm, fun h => absurd h hnk⟩
        · have hki : k = i := by
            by_contra hne; have : i ∈ u ↔ i ∈ v := by rw [heq]; simp [Ne.symm hne]
            tauto
          subst hki; exact ⟨fun h => absurd (heq ▸ Finset.mem_insert_self _ _) h, fun _ => heq.symm⟩
      have ⟨hins1, hins2⟩ := hpair_eq (dec x) (dec (x ^^^ (1 <<< d.val))) hadj hflip
      split_ifs with hix
      · simp only [Finset.mem_filter]
        exact ⟨hdxxH, fun h => (hflip.mp h) hix, (hins2 hix).symm ▸ hdxH⟩
      · simp only [Finset.mem_filter]
        exact ⟨hdxH, hix, (hins1 hix).symm ▸ hdxxH⟩
    · intro x hx y hy heq
      have hx16' : x < 16 := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      have hy16' : y < 16 := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
      have hx0 : (x &&& (1 <<< d.val)) = 0 := (Finset.mem_filter.mp hx).2.1
      have hy0 : (y &&& (1 <<< d.val)) = 0 := (Finset.mem_filter.mp hy).2.1
      have hxb : x.testBit d.val = false := by
        have := congrArg (fun z => z.testBit d.val) hx0
        have hbd : (1 <<< d.val).testBit d.val = true := by fin_cases d <;> decide
        rw [Nat.testBit_and, hbd, Bool.and_true, Nat.zero_testBit] at this; exact this
      have hyb : y.testBit d.val = false := by
        have := congrArg (fun z => z.testBit d.val) hy0
        have hbd : (1 <<< d.val).testBit d.val = true := by fin_cases d <;> decide
        rw [Nat.testBit_and, hbd, Bool.and_true, Nat.zero_testBit] at this; exact this
      have hxx16' : x ^^^ (1 <<< d.val) < 16 := by
        apply Nat.xor_lt_two_pow (n := 4) hx16'; fin_cases d <;> decide
      have hyy16' : y ^^^ (1 <<< d.val) < 16 := by
        apply Nat.xor_lt_two_pow (n := 4) hy16'; fin_cases d <;> decide
      have hbi : ∀ z < 16, z.testBit d.val = false → (i ∈ dec z ↔ i ∈ a) := by
        intro z hz hzb
        have h1 := henc_bit (dec z) d
        rw [henc_dec z hz, hzb] at h1
        have h2 : ¬(i ∈ symmDiff (dec z) a) := by
          intro hm; change false = decide (i ∈ symmDiff (dec z) a) at h1
          simp [hm] at h1
        simp only [Finset.mem_symmDiff] at h2; tauto
      have hxi : i ∈ dec x ↔ i ∈ a := hbi x hx16' hxb
      have hyi : i ∈ dec y ↔ i ∈ a := hbi y hy16' hyb
      by_cases h1 : i ∈ dec x <;> by_cases h2 : i ∈ dec y
      · simp only [h1, h2, ↓reduceIte] at heq
        have h3 := congrArg enc heq
        rw [henc_dec _ hxx16', henc_dec _ hyy16'] at h3
        have := congrArg (fun z => z ^^^ (1 <<< d.val)) h3
        simpa [Nat.xor_assoc] using this
      · exfalso; exact h2 (hyi.mpr (hxi.mp h1))
      · exfalso; exact h1 (hxi.mpr (hyi.mp h2))
      · simp only [h1, h2, ↓reduceIte] at heq
        have h3 := congrArg enc heq
        rwa [henc_dec x hx16', henc_dec y hy16'] at h3
    · intro u hu
      have ⟨huh, hni, hiuh⟩ := Finset.mem_filter.mp hu
      let m1 := enc u
      let m2 := enc (insert i u)
      have hm1 : m1 < 16 := henc_lt u
      have hm2 : m2 < 16 := henc_lt (insert i u)
      have hm_xor : m2 = m1 ^^^ (1 <<< d.val) := by
        apply Nat.eq_of_testBit_eq; intro k
        by_cases hk : k < 4
        · let d' : Fin 4 := ⟨k, hk⟩
          have hb1 := henc_bit u d'
          have hb2 := henc_bit (insert i u) d'
          change m2.testBit d'.val = (m1 ^^^ (1 <<< d.val)).testBit d'.val
          rw [hb2, Nat.testBit_xor, hb1]
          by_cases hdd : d' = d
          · subst hdd
            have hbd : (1 <<< d'.val).testBit d'.val = true := by
              rw [Nat.testBit_shiftLeft]; simp
            rw [hbd]
            have : (e d').1 = i := rfl
            rw [this]
            by_cases hia : i ∈ a <;> simp [Finset.mem_symmDiff, hni, hia]
          · have hbd : (1 <<< d.val).testBit d'.val = false := by
              rw [Nat.testBit_shiftLeft, Bool.and_eq_false_iff, decide_eq_false_iff_not]
              by_cases hle : d.val ≤ d'.val
              · right
                have hne : d'.val ≠ d.val := Fin.val_ne_of_ne hdd
                cases hk' : d'.val - d.val with
                | zero => omega
                | succ m => simp [Nat.testBit_succ]
              · exact Or.inl hle
            rw [hbd, Bool.xor_false]
            have hne : (e d').1 ≠ i := fun h => hdd (e.injective (Subtype.ext h))
            simp [Finset.mem_symmDiff, hne]
        · have hpow : 16 ≤ 2 ^ k := by
            calc 16 = 2 ^ 4 := by decide
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          have h1 : m2.testBit k = false := Nat.testBit_lt_two_pow (hm2.trans_le hpow)
          have h2 : (m1 ^^^ (1 <<< d.val)).testBit k = false := by
            have : m1 ^^^ (1 <<< d.val) < 16 := by
              apply Nat.xor_lt_two_pow (n := 4) hm1; fin_cases d <;> decide
            exact Nat.testBit_lt_two_pow (this.trans_le hpow)
          rw [h1, h2]
      by_cases hb1 : m1.testBit d.val = false
      · refine ⟨m1, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_range]
          refine ⟨hm1, ?_, Finset.mem_image_of_mem _ huh, hm_xor ▸ Finset.mem_image_of_mem _ hiuh⟩
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.testBit_and, Nat.zero_testBit]
          by_cases hkd : k = d.val
          · subst hkd; simp [hb1]
          · have hbd : (1 <<< d.val).testBit k = false := by
              rw [Nat.testBit_shiftLeft, Bool.and_eq_false_iff, decide_eq_false_iff_not]
              by_cases hle : d.val ≤ k
              · right
                cases hk' : k - d.val with
                | zero => omega
                | succ m => simp [Nat.testBit_succ]
              · exact Or.inl hle
            simp [hbd]
        · rw [hdec_enc u (hsub huh)]; simp [hni]
      · have hb1' : m1.testBit d.val = true := Bool.eq_true_of_not_eq_false hb1
        have hb2 : m2.testBit d.val = false := by
          rw [hm_xor, Nat.testBit_xor, hb1']
          have hbd : (1 <<< d.val).testBit d.val = true := by fin_cases d <;> decide
          rw [hbd]; rfl
        have hm1_eq : m2 ^^^ (1 <<< d.val) = m1 := by
          rw [hm_xor]; simp
        refine ⟨m2, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_range]
          refine ⟨hm2, ?_, Finset.mem_image_of_mem _ hiuh, hm1_eq ▸ Finset.mem_image_of_mem _ huh⟩
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.testBit_and, Nat.zero_testBit]
          by_cases hkd : k = d.val
          · subst hkd; simp [hb2]
          · have hbd : (1 <<< d.val).testBit k = false := by
              rw [Nat.testBit_shiftLeft, Bool.and_eq_false_iff, decide_eq_false_iff_not]
              by_cases hle : d.val ≤ k
              · right
                cases hk' : k - d.val with
                | zero => omega
                | succ m => simp [Nat.testBit_succ]
              · exact Or.inl hle
            simp [hbd]
        · rw [hdec_enc (insert i u) (hsub hiuh), hm1_eq, hdec_enc u (hsub huh)]
          simp

  have h0 : q4EdgeCountDir Hmask 0 = 1 := hedge_eq 0
  have h1 : q4EdgeCountDir Hmask 1 = 1 := hedge_eq 1
  have h2 : q4EdgeCountDir Hmask 2 = 1 := hedge_eq 2
  have h3 : q4EdgeCountDir Hmask 3 = 1 := hedge_eq 3
  unfold q4CheckH at hchk
  simp only [h0, h1, h2, h3, beq_self_eq_true, Bool.and_self, ↓reduceIte, Bool.and_eq_true] at hchk
  obtain ⟨hnbr, hreach⟩ := hchk
  have hreach_eq : q4Reach (0xFFFE ^^^ Hmask) (1 <<< q4FirstBit (0xFFFE ^^^ Hmask)) 9 = 0xFFFE ^^^ Hmask :=
    beq_iff_eq.mp hreach
  let mask := 0xFFFE ^^^ Hmask
  have h0n : 0 ∉ Hset := fun h => by have := (hHset_bounds 0 h).1; omega
  have hmask_bit : ∀ m < 16, mask.testBit m = decide (m ≠ 0 ∧ m ∉ Hset) := by
    intro m hm
    unfold mask
    rw [Nat.testBit_xor, hHmask_bit]
    have hff : (0xFFFE : Nat).testBit m = decide (m ≠ 0) := by
      interval_cases m <;> decide
    rw [hff]
    by_cases h0m : m = 0
    · subst h0m; simp [h0n]
    · by_cases hH : m ∈ Hset <;> simp [h0m, hH]
  have hdec_good : ∀ m < 16, mask.testBit m = true ↔ dec m ∈ cube base axes \ holes ∧ dec m ≠ a := by
    intro m hm
    rw [hmask_bit m hm, decide_eq_true_eq]
    constructor
    · rintro ⟨hm0, hmn⟩
      refine ⟨Finset.mem_sdiff.mpr ⟨hdec_mem m hm, fun h => hmn (by rw [← henc_dec m hm]; exact Finset.mem_image_of_mem _ h)⟩, ?_⟩
      intro ha_eq; exact hm0 (by rw [← henc_dec m hm, ha_eq, henc_a])
    · rintro ⟨hmem, hne⟩
      have ⟨_, hnh⟩ := Finset.mem_sdiff.mp hmem
      refine ⟨fun h => hne (by rw [h, ← henc_a, hdec_enc a ha_mem]), fun hH => ?_⟩
      obtain ⟨u, hu, heu⟩ := Finset.mem_image.mp hH
      have : dec m = u := by rw [← heu, hdec_enc u (hsub hu)]
      exact hnh (this ▸ hu)
  constructor
  ·
    rw [List.any_eq_true] at hnbr
    obtain ⟨d, hd, hnb⟩ := hnbr
    have hd4 : d < 4 := List.mem_range.mp hd
    have hlt : 1 <<< d < 16 := by interval_cases d <;> decide
    have hne0 : 1 <<< d ≠ 0 := by interval_cases d <;> decide
    have hmn : 1 <<< d ∉ Hset := by
      rw [hHmask_bit] at hnb; simpa using hnb
    have hgood := (hdec_good (1 <<< d) hlt).mp (by rw [hmask_bit _ hlt]; simp [hne0, hmn])
    have hadj := henc_xor 0 (by omega) ⟨d, hd4⟩
    have hdec0 : dec 0 = a := by rw [← henc_a, hdec_enc a ha_mem]
    have hxor0 : 0 ^^^ (1 <<< d) = 1 <<< d := by simp
    dsimp only at hadj
    rw [hdec0, hxor0] at hadj
    exact ⟨dec (1 <<< d), hgood.1, hgood.2, hadj⟩
  ·
    have hfb_lt : q4FirstBit mask < 16 := by
      unfold q4FirstBit
      cases h : (List.range 16).find? (fun x => mask.testBit x) with
      | none => dsimp only; omega
      | some v => exact List.mem_range.mp (List.mem_of_find?_eq_some h)
    have hfb_good : mask.testBit (q4FirstBit mask) = true := by
      have hex : ∃ m < 16, mask.testBit m = true := by
        rw [List.any_eq_true] at hnbr
        obtain ⟨d, hd, hnb⟩ := hnbr
        have hd4 : d < 4 := List.mem_range.mp hd
        have hlt : 1 <<< d < 16 := by interval_cases d <;> decide
        have hne0 : 1 <<< d ≠ 0 := by interval_cases d <;> decide
        have hmn : 1 <<< d ∉ Hset := by rw [hHmask_bit] at hnb; simpa using hnb
        exact ⟨1 <<< d, hlt, by rw [hmask_bit _ hlt]; simp [hne0, hmn]⟩
      unfold q4FirstBit
      cases h : (List.range 16).find? (fun x => mask.testBit x) with
      | some v => exact List.find?_some h
      | none =>
        exfalso
        obtain ⟨m, hm, hbm⟩ := hex
        have := List.find?_eq_none.mp h m (List.mem_range.mpr hm)
        exact this hbm
    let s0 := dec (q4FirstBit mask)
    have hs0_good : s0 ∈ cube base axes \ holes ∧ s0 ≠ a := (hdec_good _ hfb_lt).mp hfb_good
    have hstep_inv : ∀ k : Nat, ∀ m < 16, (q4Reach mask (1 <<< q4FirstBit mask) k).testBit m = true →
        AdjReach (fun z => z ∈ cube base axes \ holes ∧ z ≠ a) s0 (dec m) := by
      intro k
      induction k with
      | zero =>
        intro m hm hb
        simp only [q4Reach, Nat.testBit_shiftLeft, Nat.testBit_one_eq_true_iff_self_eq_zero,
          Bool.and_eq_true, decide_eq_true_eq] at hb
        have hmeq : m = q4FirstBit mask := by omega
        subst hmeq
        exact AdjReach.refl hs0_good
      | succ k ih =>
        intro m hm hb
        have hrec : q4Reach mask (1 <<< q4FirstBit mask) (k + 1) =
            q4Step mask (q4Reach mask (1 <<< q4FirstBit mask) k) := by
          clear hb ih
          suffices ∀ s, q4Reach mask s (k + 1) = q4Step mask (q4Reach mask s k) from this _
          induction k with
          | zero => intro s; rfl
          | succ k' ihk => intro s; exact ihk (q4Step mask s)
        rw [hrec, q4Step_testBit mask _ m hm, Bool.and_eq_true, Bool.or_eq_true] at hb
        obtain ⟨hmk, hself | hnbrs⟩ := hb
        · exact ih m hm hself
        · rw [List.any_eq_true] at hnbrs
          obtain ⟨d, hd, hbd⟩ := hnbrs
          have hd4 : d < 4 := List.mem_range.mp hd
          have hxm_lt : m ^^^ (1 <<< d) < 16 := by
            apply Nat.xor_lt_two_pow (n := 4) hm; interval_cases d <;> decide
          have hpre := ih (m ^^^ (1 <<< d)) hxm_lt hbd
          have hadj := cubeAdj_symm (henc_xor m hm ⟨d, hd4⟩)
          have hdm_good := (hdec_good m hm).mp hmk
          exact adjReach_trans hpre (AdjReach.step (adjReach_end hpre) hadj (AdjReach.refl hdm_good))
    intro x y hx hxa hy hya
    have hx_q : x ∈ cube base axes := (Finset.mem_sdiff.mp hx).1
    have hy_q : y ∈ cube base axes := (Finset.mem_sdiff.mp hy).1
    have hrx := hstep_inv 9 (enc x) (henc_lt x) (by
      rw [hreach_eq, hdec_good _ (henc_lt x), hdec_enc x hx_q]; exact ⟨hx, hxa⟩)
    have hry := hstep_inv 9 (enc y) (henc_lt y) (by
      rw [hreach_eq, hdec_good _ (henc_lt y), hdec_enc y hy_q]; exact ⟨hy, hya⟩)
    rw [hdec_enc x hx_q] at hrx
    rw [hdec_enc y hy_q] at hry
    exact adjReach_trans (adjReach_symm hrx) hry

def HasDecomp {n : Nat} (q : Nat) (A : Finset (W n)) : Prop :=
  ∃ (base axes : W n) (holes : Finset (W n)) (dirs roots : Fin q → W n),
    axes.card = 4 ∧ holes ⊆ cube base axes ∧ holes.card = 5 ∧
    (∀ i ∈ axes, (holes.filter (fun x => i ∉ x ∧ insert i x ∈ holes)).card = 1) ∧
    (∀ j, (dirs j).card = 3 ∧ Disjoint (dirs j) axes) ∧
    (∀ j h, j ≠ h → Disjoint (dirs j) (dirs h)) ∧
    (∀ i : Fin n, i ∈ axes ∨ ∃ j, i ∈ dirs j) ∧
    (∀ j, roots j ∈ cube base axes \ holes ∨ ∃ h, h < j ∧ roots j ∈ cube (roots h) (dirs h)) ∧
    (∀ x : W n, x ∈ A ↔ x ∈ cube base axes \ holes ∨ ∃ j, x ∈ cube (roots j) (dirs j))

theorem edgeCount_ind {n : Nat} (A : Finset (W n)) (i : Fin n) :
    edgeCount (ind A) i = (A.filter (fun x => i ∉ x ∧ insert i x ∈ A)).card := by
  unfold edgeCount ind
  have h1 : ∀ u : W n, min (if u ∈ A then 1 else 0) (if insert i u ∈ A then 1 else 0) =
      if u ∈ A ∧ insert i u ∈ A then 1 else 0 := by
    intro u; by_cases h1 : u ∈ A <;> by_cases h2 : insert i u ∈ A <;> simp [h1, h2]
  simp_rw [h1]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  congr 1; ext x; simp; tauto

theorem hasDecomp_card_and_edges {n q : Nat} {A : Finset (W n)} (hd : HasDecomp q A) :
    A.card = 11 + 7 * q ∧ ∀ i : Fin n, 4 ≤ edgeCount (ind A) i := by
  obtain ⟨base, axes, holes, dirs, roots, haxes, hholes_sub, hholes_card, hholes_edges,
    hdirs_ax, hdirs_disj, hcover, hroots, hA⟩ := hd
  let core : Finset (W n) := cube base axes \ holes
  have hcore_card : core.card = 11 := by
    rw [Finset.card_sdiff_of_subset hholes_sub, card_cube, haxes, hholes_card]; decide
  let S (k : Nat) : Finset (W n) :=
    core ∪ (Finset.univ.filter (fun j : Fin q => j.val < k)).biUnion (fun j => cube (roots j) (dirs j))
  have hS_inv : ∀ k ≤ q, (S k).card = 11 + 7 * k ∧
      ∀ x ∈ S k, ∀ j : Fin q, k ≤ j.val → ∀ i ∈ dirs j, (i ∈ x ↔ i ∈ base) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hS0 : S 0 = core := by simp [S]
      rw [hS0]
      refine ⟨by simpa using hcore_card, ?_⟩
      intro x hx j _ i hi
      have hxQ : x ∈ cube base axes := (Finset.mem_sdiff.mp hx).1
      have hni : i ∉ axes := Finset.disjoint_left.mp (hdirs_ax j).2 hi
      exact mem_cube.mp hxQ i hni
    | succ k ih =>
      intro hkq
      obtain ⟨hcard_k, hagree_k⟩ := ih (by omega)
      let j0 : Fin q := ⟨k, by omega⟩
      have hSk1 : S (k + 1) = S k ∪ cube (roots j0) (dirs j0) := by
        ext x
        simp only [S, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (hc | ⟨j, hj, hxj⟩)
          · exact Or.inl (Or.inl hc)
          · by_cases hjk : j.val < k
            · exact Or.inl (Or.inr ⟨j, hjk, hxj⟩)
            · have hjeq : j = j0 := Fin.ext (by dsimp only [j0]; omega)
              subst hjeq; exact Or.inr hxj
        · rintro ((hc | ⟨j, hj, hxj⟩) | hx0)
          · exact Or.inl hc
          · exact Or.inr ⟨j, by omega, hxj⟩
          · exact Or.inr ⟨j0, by simp [j0], hx0⟩
      have hroot_in_Sk : roots j0 ∈ S k := by
        simp only [S, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hroots j0 with hc | ⟨h, hh, hrh⟩
        · exact Or.inl hc
        · exact Or.inr ⟨h, hh, hrh⟩
      have hinter : S k ∩ cube (roots j0) (dirs j0) = {roots j0} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨hxS, hxC⟩
          ext i
          by_cases hi : i ∈ dirs j0
          · exact (hagree_k x hxS j0 (le_rfl) i hi).trans (hagree_k (roots j0) hroot_in_Sk j0 (le_rfl) i hi).symm
          · exact mem_cube.mp hxC i hi
        · rintro rfl
          exact ⟨hroot_in_Sk, root_mem_cube _ _⟩
      have hcard_k1 : (S (k + 1)).card = 11 + 7 * (k + 1) := by
        rw [hSk1]
        have hu := Finset.card_union_add_card_inter (S k) (cube (roots j0) (dirs j0))
        rw [hinter, Finset.card_singleton, hcard_k, card_cube, (hdirs_ax j0).1] at hu
        omega
      refine ⟨hcard_k1, ?_⟩
      intro x hx j hj i hi
      rw [hSk1] at hx
      rcases Finset.mem_union.mp hx with hxS | hxC
      · exact hagree_k x hxS j (by omega) i hi
      · have hne : j ≠ j0 := fun h => by subst h; simp [j0] at hj
        have hni : i ∉ dirs j0 := Finset.disjoint_left.mp (hdirs_disj j j0 hne) hi
        exact (mem_cube.mp hxC i hni).trans (hagree_k (roots j0) hroot_in_Sk j (by omega) i hi)
  have hSq : S q = A := by
    ext x
    rw [hA]
    simp [S, core]
  refine ⟨by rw [← hSq]; exact (hS_inv q le_rfl).1, ?_⟩
  intro i
  rw [edgeCount_ind]
  rcases hcover i with hiax | ⟨j, hij⟩
  · have hsub : core ⊆ A := fun x hx => (hA x).mpr (Or.inl hx)
    have h4 := four_cube_retained_edges haxes hholes_sub hholes_card hiax
    rw [hholes_edges i hiax] at h4
    have hle : (core.filter (fun x => i ∉ x ∧ insert i x ∈ core)).card ≤
        (A.filter (fun x => i ∉ x ∧ insert i x ∈ A)).card :=
      Finset.card_le_card (fun x hx => by
        have ⟨hx1, hx2, hx3⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hsub hx1, hx2, hsub hx3⟩)
    dsimp only [core] at hle; omega
  · have hsub : cube (roots j) (dirs j) ⊆ A := fun x hx => (hA x).mpr (Or.inr ⟨j, hx⟩)
    have h4 := cube_edge_count (roots j) (dirs j) hij
    rw [(hdirs_ax j).1] at h4
    have hle : ((cube (roots j) (dirs j)).filter (fun x => i ∉ x ∧ insert i x ∈ cube (roots j) (dirs j))).card ≤
        (A.filter (fun x => i ∉ x ∧ insert i x ∈ A)).card :=
      Finset.card_le_card (fun x hx => by
        have ⟨hx1, hx2, hx3⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hsub hx1, hx2, hsub hx3⟩)
    omega

theorem sorted_optimum_structure {n q : Nat} (hn : n = 4 + 3 * q) {w : W n → Nat}
    (hd : DownClosed w) (h4 : ∀ i : Fin n, 4 ≤ edgeCount w i) (hmass : mass w = 11 + 7 * q) :
    (∀ u, w u ≤ 1) ∧
    (∀ i : Fin n, edgeCount w i = 4) ∧
    HasDecomp q (Finset.univ.filter (fun u : W n => w u = 1)) := by
  have hdeg : ∀ i : Fin n, 4 ≤ degSum w i := fun i => by
    unfold degSum; rw [← edgeCount_of_downClosed hd i]; exact h4 i
  have hT : ∀ i : Fin n, 14 ≤ Tcharge w i := fun i => (local_Tcharge_bounds hd i (hdeg i)).1
  have hsumT : 14 * n ≤ ∑ i : Fin n, Tcharge w i := by
    calc 14 * n = ∑ _i : Fin n, 14 := by simp [mul_comm]
      _ ≤ ∑ i : Fin n, Tcharge w i := Finset.sum_le_sum (fun i _ => hT i)
  have hdc := double_count_Tcharge w
  have hw0_pos : 1 ≤ w ∅ := by
    let i0 : Fin n := ⟨0, by omega⟩
    have hk1 : 1 ≤ w {i0} := by
      by_contra! h0
      have hall : ∀ u ∈ Finset.univ.filter (fun u : W n => i0 ∈ u), w u = 0 := by
        intro u hu
        have := downClosed_mono hd (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hu).2)
        omega
      have : degSum w i0 = 0 := Finset.sum_eq_zero hall
      have := hdeg i0; omega
    exact hk1.trans (downClosed_mono hd (Finset.empty_subset _))
  have hw0 : w ∅ = 1 := by omega
  have hle1 : ∀ u : W n, w u ≤ 1 := fun u => by
    have := downClosed_mono hd (Finset.empty_subset u); omega
  have hno4_sum : ∑ u ∈ Finset.univ.filter (fun u : W n => 4 ≤ u.card), w u = 0 := by omega
  have hno4 : ∀ u : W n, 4 ≤ u.card → w u = 0 := by
    intro u hu
    have hle := Finset.single_le_sum (s := Finset.univ.filter (fun u : W n => 4 ≤ u.card))
      (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)
    omega
  have hk4_zero : ∀ i : Fin n, k4 w i = 0 := by
    intro i; unfold k4
    exact Finset.sum_eq_zero (fun u hu => hno4 u (Finset.mem_filter.mp hu).2.2)
  have hexcess : ∑ i : Fin n, (Tcharge w i - 14) = 4 := by
    have hadd : (∑ i : Fin n, (Tcharge w i - 14)) + ∑ _i : Fin n, 14 = ∑ i : Fin n, Tcharge w i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; have := hT i; omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hadd
    omega
  have hT_le : ∀ i : Fin n, Tcharge w i ≤ 18 := by
    intro i
    have hle := Finset.single_le_sum (f := fun j => Tcharge w j - 14)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have := hT i; omega
  have hk3_le : ∀ i : Fin n, k3 w i ≤ 1 := by
    intro i
    by_contra! hgt
    have := (local_Tcharge_bounds hd i (hdeg i)).2.2.2 (Or.inl hgt)
    have := hT_le i; omega
  let T3 : Finset (W n) := Finset.univ.filter (fun u : W n => u.card = 3 ∧ w u = 1)
  let U3 : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => k3 w i = 1)
  let U0 : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => k3 w i = 0)
  have hU_part : U0.card + U3.card = n := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i => k3 w i = 0)
    have h2 : Finset.univ.filter (fun i : Fin n => ¬k3 w i = 0) = U3 := by
      ext i; simp only [U3, Finset.mem_filter, Finset.mem_univ, true_and]
      have := hk3_le i; omega
    rw [h2] at h1; simpa [U0] using h1
  have hk3_eq_card : ∀ i : Fin n, k3 w i = (T3.filter (fun u => i ∈ u)).card := by
    intro i
    unfold k3
    calc ∑ u ∈ Finset.univ.filter (fun u : W n => i ∈ u ∧ u.card = 3), w u
        = ∑ u ∈ T3.filter (fun u => i ∈ u), w u := by
          symm
          rw [Finset.sum_filter, Finset.sum_filter]
          simp only [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro u _
          have := hle1 u
          by_cases h1 : u.card = 3 <;> by_cases h2 : w u = 1 <;> by_cases h3 : i ∈ u <;> simp [h1, h2, h3]; omega
      _ = ∑ _u ∈ T3.filter (fun u => i ∈ u), 1 := by
          apply Finset.sum_congr rfl; intro u hu
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.2
      _ = (T3.filter (fun u => i ∈ u)).card := by simp
  have hT3_disj : Set.PairwiseDisjoint (T3 : Set (W n)) id := by
    intro t1 ht1 t2 ht2 hne
    change Disjoint t1 t2
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have hsub : ({t1, t2} : Finset (W n)) ⊆ T3.filter (fun u => i ∈ u) := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨ht1, hi1⟩
      · exact Finset.mem_filter.mpr ⟨ht2, hi2⟩
    have h2 : 2 ≤ (T3.filter (fun u => i ∈ u)).card := by
      calc 2 = ({t1, t2} : Finset (W n)).card := (Finset.card_pair hne).symm
        _ ≤ _ := Finset.card_le_card hsub
    have := hk3_le i; rw [hk3_eq_card] at this; omega
  have hU3_eq : U3 = T3.biUnion id := by
    ext i
    simp only [U3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, id]
    rw [hk3_eq_card]
    constructor
    · intro h1
      obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < (T3.filter (fun u => i ∈ u)).card)
      exact ⟨t, (Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2⟩
    · rintro ⟨t, ht, hit⟩
      have hpos : 1 ≤ (T3.filter (fun u => i ∈ u)).card :=
        Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hit⟩⟩
      have hle := hk3_le i; rw [hk3_eq_card] at hle; omega
  have hU3_card : U3.card = 3 * T3.card := by
    rw [hU3_eq, Finset.card_biUnion hT3_disj]
    calc ∑ t ∈ T3, t.card = ∑ _t ∈ T3, 3 :=
          Finset.sum_congr rfl (fun t ht => (Finset.mem_filter.mp ht).2.1)
      _ = 3 * T3.card := by simp [mul_comm]
  have hU0_ex : ∀ i ∈ U0, 1 ≤ Tcharge w i - 14 := by
    intro i hi
    have hk3 : k3 w i = 0 := (Finset.mem_filter.mp hi).2
    have := (local_Tcharge_bounds hd i (hdeg i)).2.1 hk3 (hk4_zero i)
    omega
  have hU0_le4 : U0.card ≤ 4 := by
    calc U0.card = ∑ _i ∈ U0, 1 := by simp
      _ ≤ ∑ i ∈ U0, (Tcharge w i - 14) := Finset.sum_le_sum hU0_ex
      _ ≤ ∑ i : Fin n, (Tcharge w i - 14) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = 4 := hexcess

  have hU0_ne1 : U0.card ≠ 1 := by
    intro h1
    obtain ⟨i0, hU0_eq⟩ := Finset.card_eq_one.mp h1
    have hi0_U0 : i0 ∈ U0 := by rw [hU0_eq]; simp
    have hk3_0 : k3 w i0 = 0 := (Finset.mem_filter.mp hi0_U0).2
    have hdec0 := degSum_decomp w i0
    have hk1_0 : k1 w i0 ≤ 1 := hle1 {i0}
    have hk2_0 : 3 ≤ k2 w i0 := by have := hdeg i0; have := hk4_zero i0; omega
    let N0 : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j ≠ i0 ∧ w {i0, j} = 1)
    have hN0_card : 3 ≤ N0.card := by
      have hbij : k2 w i0 = N0.card := by
        unfold k2
        calc ∑ u ∈ Finset.univ.filter (fun u : W n => i0 ∈ u ∧ u.card = 2), w u
            = (Finset.univ.filter (fun u : W n => i0 ∈ u ∧ u.card = 2 ∧ w u = 1)).card := by
              rw [Finset.card_eq_sum_ones]
              symm
              rw [Finset.sum_filter, Finset.sum_filter]
              apply Finset.sum_congr rfl; intro u _
              have := hle1 u
              by_cases h1 : i0 ∈ u <;> by_cases h2 : u.card = 2 <;> by_cases h3 : w u = 1 <;> simp [h1, h2, h3]; omega
          _ = N0.card := by
              symm
              refine Finset.card_bij (fun j _ => ({i0, j} : W n)) ?_ ?_ ?_
              · intro j hj
                have ⟨hji, hwj⟩ := (Finset.mem_filter.mp hj).2
                simp [Finset.card_pair hji.symm, hwj]
              · intro a ha b _ heq
                have hai : a ≠ i0 := (Finset.mem_filter.mp ha).2.1
                have : a ∈ ({i0, b} : W n) := by rw [← heq]; simp
                simp [hai] at this; exact this
              · intro u hu
                have ⟨hiu, hcu, hwu⟩ := (Finset.mem_filter.mp hu).2
                have her : (u.erase i0).card = 1 := by rw [Finset.card_erase_of_mem hiu, hcu]
                obtain ⟨j, hjeq⟩ := Finset.card_eq_one.mp her
                have hj_er : j ∈ u.erase i0 := by rw [hjeq]; simp
                have hji : j ≠ i0 := (Finset.mem_erase.mp hj_er).1
                have hu_eq : u = {i0, j} := by rw [← Finset.insert_erase hiu, hjeq]
                exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, hu_eq ▸ hwu⟩, hu_eq.symm⟩
      omega
    have hN0_ex : ∀ j ∈ N0, 3 ≤ Tcharge w j - 14 := by
      intro j hj
      have ⟨hji, hwj⟩ := (Finset.mem_filter.mp hj).2
      have hjU0 : j ∉ U0 := by rw [hU0_eq]; simpa using hji
      have hk3j : k3 w j = 1 := by
        have hne0 : k3 w j ≠ 0 := fun h => hjU0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have := hk3_le j; omega
      have hjU3 : j ∈ T3.biUnion id := by
        rw [← hU3_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk3j⟩
      obtain ⟨t, ht, hjt⟩ := Finset.mem_biUnion.mp hjU3
      have hwt : w t = 1 := (Finset.mem_filter.mp ht).2.2
      have hct : t.card = 3 := (Finset.mem_filter.mp ht).2.1
      have hni0_t : i0 ∉ t := by
        intro hit
        have hi0_U3 : i0 ∈ U3 := hU3_eq.symm ▸ Finset.mem_biUnion.mpr ⟨t, ht, hit⟩
        have := (Finset.mem_filter.mp hi0_U3).2; omega
      have hjt' : j ∈ t := hjt
      have hrc : (t.erase j).card = 2 := by rw [Finset.card_erase_of_mem hjt', hct]
      obtain ⟨p, r, hpr, hteq⟩ := Finset.card_eq_two.mp hrc
      have hp_er : p ∈ t.erase j := by rw [hteq]; simp
      have hr_er : r ∈ t.erase j := by rw [hteq]; simp
      have hjp : j ≠ p := (Finset.mem_erase.mp hp_er).1.symm
      have hjr : j ≠ r := (Finset.mem_erase.mp hr_er).1.symm
      have hi0p : i0 ≠ p := fun h => hni0_t (h ▸ Finset.mem_of_mem_erase hp_er)
      have hi0r : i0 ≠ r := fun h => hni0_t (h ▸ Finset.mem_of_mem_erase hr_er)
      have d1 : ({j, i0} : W n) ≠ {j, p} := by
        intro h; have : i0 ∈ ({j, p} : W n) := by rw [← h]; simp
        simp [hji.symm, hi0p] at this
      have d2 : ({j, i0} : W n) ≠ {j, r} := by
        intro h; have : i0 ∈ ({j, r} : W n) := by rw [← h]; simp
        simp [hji.symm, hi0r] at this
      have d3 : ({j, p} : W n) ≠ {j, r} := by
        intro h; have : p ∈ ({j, r} : W n) := by rw [← h]; simp
        simp [hjp.symm, hpr] at this
      have hsub3 : ({({j, i0} : W n), {j, p}, {j, r}} : Finset (W n)) ⊆
          Finset.univ.filter (fun v : W n => j ∈ v ∧ v.card = 2) := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [Finset.card_pair hji, Finset.card_pair hjp, Finset.card_pair hjr]
      have hk2_3 : 3 ≤ k2 w j := by
        calc 3 = ({({j, i0} : W n), {j, p}, {j, r}} : Finset (W n)).card := by
              rw [Finset.card_insert_of_notMem (by simp [d1, d2]), Finset.card_pair d3]
          _ = ∑ _v ∈ ({({j, i0} : W n), {j, p}, {j, r}} : Finset (W n)), 1 := by simp
          _ ≤ ∑ v ∈ ({({j, i0} : W n), {j, p}, {j, r}} : Finset (W n)), w v := by
              apply Finset.sum_le_sum; intro v hv
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl
              · rw [Finset.pair_comm]; exact le_of_eq hwj.symm
              · have hsubt : ({j, p} : W n) ⊆ t := by intro z hz; simp at hz; rcases hz with rfl | rfl; exact hjt; exact Finset.mem_of_mem_erase hp_er
                have := downClosed_mono hd hsubt; omega
              · have hsubt : ({j, r} : W n) ⊆ t := by intro z hz; simp at hz; rcases hz with rfl | rfl; exact hjt; exact Finset.mem_of_mem_erase hr_er
                have := downClosed_mono hd hsubt; omega
          _ ≤ k2 w j := Finset.sum_le_sum_of_subset hsub3
      have := (local_Tcharge_bounds hd j (hdeg j)).2.2.1 hk3j
      rcases this with ⟨_, h2, _⟩ | h17 <;> omega
    have hbig_ex : 9 ≤ ∑ i : Fin n, (Tcharge w i - 14) := by
      calc 9 ≤ 3 * N0.card := by omega
        _ = ∑ _j ∈ N0, 3 := by simp [mul_comm]
        _ ≤ ∑ j ∈ N0, (Tcharge w j - 14) := Finset.sum_le_sum hN0_ex
        _ ≤ ∑ i : Fin n, (Tcharge w i - 14) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  have hU0_card : U0.card = 4 := by omega
  have hT3_card : T3.card = q := by omega

  have hsum_U0_U3 : (∑ i ∈ U0, (Tcharge w i - 14)) + (∑ i ∈ U3, (Tcharge w i - 14)) = 4 := by
    have h1 := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i => k3 w i = 0) (f := fun i => Tcharge w i - 14)
    have h2 : Finset.univ.filter (fun i : Fin n => ¬k3 w i = 0) = U3 := by
      ext i; simp only [U3, Finset.mem_filter, Finset.mem_univ, true_and]
      have := hk3_le i; omega
    rw [h2] at h1; rw [h1]; exact hexcess
  have hU0_sum_ge : 4 ≤ ∑ i ∈ U0, (Tcharge w i - 14) := by
    calc 4 = U0.card := hU0_card.symm
      _ = ∑ _i ∈ U0, 1 := by simp
      _ ≤ ∑ i ∈ U0, (Tcharge w i - 14) := Finset.sum_le_sum hU0_ex
  have hU0_sum_eq : ∑ i ∈ U0, (Tcharge w i - 14) = 4 := by omega
  have hU3_sum_eq : ∑ i ∈ U3, (Tcharge w i - 14) = 0 := by omega
  have hU0_T : ∀ i ∈ U0, Tcharge w i = 15 := by
    intro i hi
    have h1 := (Finset.sum_eq_sum_iff_of_le (s := U0) (f := fun _ => 1) (g := fun j => Tcharge w j - 14) hU0_ex).mp
      (by simpa [hU0_card] using hU0_sum_eq.symm) i hi
    have := hT i; omega
  have hU3_T : ∀ i ∈ U3, Tcharge w i = 14 := by
    intro i hi
    have h1 := (Finset.sum_eq_zero_iff.mp hU3_sum_eq) i hi
    have := hT i; omega
  have hk1_pos : ∀ i : Fin n, 1 ≤ k1 w i := by
    intro i; by_contra h0
    have hwi : w {i} = 0 := by unfold k1 at h0; omega
    have hdeg0 : degSum w i = 0 := by
      unfold degSum; apply Finset.sum_eq_zero; intro u hu
      have hsub : ({i} : W n) ⊆ u := Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hu).2
      have := downClosed_mono hd hsub; omega
    have := hdeg i; omega
  have hedge4 : ∀ i : Fin n, edgeCount w i = 4 := by
    intro i
    rw [edgeCount_of_downClosed hd i]
    change degSum w i = 4
    have hdec := degSum_decomp w i
    have hTf := Tcharge_formula w i
    have hk4 := hk4_zero i
    have hk1_le : k1 w i ≤ 1 := hle1 {i}
    have hk1_ge : 1 ≤ k1 w i := hk1_pos i
    by_cases hi : k3 w i = 0
    · have hTi := hU0_T i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      have := hdeg i; omega
    · have hk3_1 : k3 w i = 1 := by have := hk3_le i; omega
      have hTi := hU3_T i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk3_1⟩)
      have := (local_Tcharge_bounds hd i (hdeg i)).2.2.1 hk3_1
      rcases this with ⟨h1, h2, _⟩ | h17
      · omega
      · omega

  let A : Finset (W n) := Finset.univ.filter (fun u : W n => w u = 1)
  let e3 : Fin q ≃ T3 := (Fintype.equivFinOfCardEq (by simp [hT3_card])).symm
  let dirs : Fin q → W n := fun j => (e3 j).1
  let holes : Finset (W n) := (cube ∅ U0).filter (fun x : W n => 3 ≤ x.card)
  have hcube0 : ∀ x : W n, x ∈ cube ∅ U0 ↔ x ⊆ U0 := by
    intro x; rw [mem_cube, Finset.subset_iff]
    constructor <;> intro h i hi
    · by_contra hni; have := (h i hni).mp hi; simp at this
    · by_cases hx : i ∈ x
      · exact absurd (h hx) hi
      · simp [hx]
  have hholes_sub : holes ⊆ cube ∅ U0 := Finset.filter_subset _ _
  have hholes_eq : holes = insert U0 (U0.image (fun i => U0.erase i)) := by
    ext x
    simp only [holes, Finset.mem_filter, hcube0, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨hsub, hc3⟩
      have hle : x.card ≤ 4 := (Finset.card_le_card hsub).trans_eq hU0_card
      by_cases hc4 : x.card = 4
      · left; exact Finset.eq_of_subset_of_card_le hsub (by omega)
      · right
        have hsd : (U0 \ x).card = 1 := by rw [Finset.card_sdiff_of_subset hsub]; omega
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hsd
        have hiU0 : i ∈ U0 := (Finset.mem_sdiff.mp (hi ▸ Finset.mem_singleton_self i)).1
        refine ⟨i, hiU0, ?_⟩
        ext y
        have hy : y ∈ U0 \ x ↔ y = i := by rw [hi]; simp
        simp only [Finset.mem_erase, Finset.mem_sdiff] at hy ⊢
        constructor
        · intro ⟨hyi, hyU⟩; by_contra hnx; exact hyi (hy.mp ⟨hyU, hnx⟩)
        · intro hyx; refine ⟨fun h => ?_, hsub hyx⟩; subst h; exact (Finset.mem_sdiff.mp (hi ▸ Finset.mem_singleton_self y)).2 hyx
    · rintro (rfl | ⟨i, hiU0, rfl⟩)
      · exact ⟨le_rfl, by omega⟩
      · exact ⟨Finset.erase_subset _ _, by rw [Finset.card_erase_of_mem hiU0, hU0_card]⟩
  have hholes_card : holes.card = 5 := by
    rw [hholes_eq, Finset.card_insert_of_notMem]
    · have hinj : Set.InjOn (fun i => U0.erase i) U0 := by
        intro a ha b hb heq
        dsimp only at heq
        by_contra hne
        have : a ∈ U0.erase b := Finset.mem_erase.mpr ⟨hne, ha⟩
        rw [← heq] at this; exact Finset.notMem_erase a U0 this
      rw [Finset.card_image_of_injOn hinj, hU0_card]
    · intro hm
      obtain ⟨i, hiU0, heq⟩ := Finset.mem_image.mp hm
      have : i ∈ U0.erase i := heq.symm ▸ hiU0
      exact Finset.notMem_erase i U0 this
  have hholes_edges : ∀ i ∈ U0, (holes.filter (fun x => i ∉ x ∧ insert i x ∈ holes)).card = 1 := by
    intro i hiU0
    have hf : holes.filter (fun x => i ∉ x ∧ insert i x ∈ holes) = {U0.erase i} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hni, _⟩
        rw [hholes_eq] at hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact absurd hiU0 hni
        · obtain ⟨j, hjU0, rfl⟩ := Finset.mem_image.mp hm
          by_cases hij : i = j
          · subst hij; rfl
          · exfalso; exact hni (Finset.mem_erase.mpr ⟨hij, hiU0⟩)
      · rintro rfl
        refine ⟨?_, Finset.notMem_erase i U0, ?_⟩
        · rw [hholes_eq]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hiU0)
        · rw [Finset.insert_erase hiU0, hholes_eq]; exact Finset.mem_insert_self _ _
    rw [hf, Finset.card_singleton]

  let B : Finset (W n) := (cube ∅ U0 \ holes) ∪ Finset.univ.biUnion (fun j : Fin q => cube ∅ (dirs j))
  have hB_decomp : HasDecomp q B := by
    refine ⟨∅, U0, holes, dirs, fun _ => ∅, hU0_card, hholes_sub, hholes_card, hholes_edges,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      refine ⟨(Finset.mem_filter.mp (e3 j).2).2.1, ?_⟩
      rw [Finset.disjoint_left]
      intro i hij hiU0
      have hiU3 : i ∈ U3 := by rw [hU3_eq]; exact Finset.mem_biUnion.mpr ⟨dirs j, (e3 j).2, hij⟩
      have h1 : k3 w i = 1 := (Finset.mem_filter.mp hiU3).2
      have h0 : k3 w i = 0 := (Finset.mem_filter.mp hiU0).2
      omega
    · intro j h hjh
      exact hT3_disj (e3 j).2 (e3 h).2 (fun heq => hjh (e3.injective (Subtype.ext heq)))
    · intro i
      by_cases hi : k3 w i = 0
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      · right
        have hiU3 : i ∈ U3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := hk3_le i; omega⟩
        rw [hU3_eq] at hiU3
        obtain ⟨t, ht, hit⟩ := Finset.mem_biUnion.mp hiU3
        obtain ⟨j, hj⟩ := e3.surjective ⟨t, ht⟩
        exact ⟨j, by simpa [dirs, hj] using hit⟩
    · intro j; left
      rw [Finset.mem_sdiff, hcube0]
      exact ⟨Finset.empty_subset _, by simp [holes]⟩
    · intro x; simp [B]
  have hB_card : B.card = 11 + 7 * q := (hasDecomp_card_and_edges hB_decomp).1
  have hA_card : A.card = 11 + 7 * q := by
    have : mass w = A.card := by
      unfold mass
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro u _
      have := hle1 u; by_cases h : w u = 1 <;> simp [h]; omega
    omega

  have hB_sub_A : B ⊆ A := by
    intro x hx
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨hxQ, hxnH⟩ | ⟨j, hxj⟩
    · have hxU0 : x ⊆ U0 := (hcube0 x).mp hxQ
      have hxc : x.card ≤ 2 := by
        by_contra! hgt
        exact hxnH (Finset.mem_filter.mpr ⟨hxQ, hgt⟩)
      by_cases hc0 : x.card = 0
      · rw [Finset.card_eq_zero.mp hc0]; exact hw0
      · by_cases hc1 : x.card = 1
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc1
          have hiU0 : i ∈ U0 := hxU0 (by simp)
          have hTi := hU0_T i hiU0
          have hTf := Tcharge_formula w i
          have hdec := degSum_decomp w i
          have hk3 : k3 w i = 0 := (Finset.mem_filter.mp hiU0).2
          have hk4 := hk4_zero i
          have := hdeg i; have := hle1 {i}; have := hk1_pos i
          unfold k1 at hTf hdec this; omega
        · have hc2 : x.card = 2 := by omega
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc2
          have haU0 : a ∈ U0 := hxU0 (by simp)
          have hbU0 : b ∈ U0 := hxU0 (by simp)

          have hno_cross : ∀ i ∈ U0, ∀ j ∈ U3, w {i, j} = 0 := by
            intro i hiU0 j hjU3
            by_contra hne
            have hw1 : w {i, j} = 1 := by have := hle1 {i, j}; omega
            have hjU3' : j ∈ T3.biUnion id := hU3_eq ▸ hjU3
            obtain ⟨t, ht, hjt⟩ := Finset.mem_biUnion.mp hjU3'
            have hwt : w t = 1 := (Finset.mem_filter.mp ht).2.2
            have hct : t.card = 3 := (Finset.mem_filter.mp ht).2.1
            have hni_t : i ∉ t := by
              intro hit
              have hiU3 : i ∈ U3 := hU3_eq.symm ▸ Finset.mem_biUnion.mpr ⟨t, ht, hit⟩
              have h1 := (Finset.mem_filter.mp hiU3).2
              have h0 := (Finset.mem_filter.mp hiU0).2
              omega
            have hjt' : j ∈ t := hjt
            have hrc : (t.erase j).card = 2 := by rw [Finset.card_erase_of_mem hjt', hct]
            obtain ⟨p, r, hpr, hteq⟩ := Finset.card_eq_two.mp hrc
            have hp_er : p ∈ t.erase j := by rw [hteq]; simp
            have hr_er : r ∈ t.erase j := by rw [hteq]; simp
            have hjp : j ≠ p := (Finset.mem_erase.mp hp_er).1.symm
            have hjr : j ≠ r := (Finset.mem_erase.mp hr_er).1.symm
            have hji : j ≠ i := fun h => hni_t (h ▸ hjt)
            have hip : i ≠ p := fun h => hni_t (h ▸ Finset.mem_of_mem_erase hp_er)
            have hir : i ≠ r := fun h => hni_t (h ▸ Finset.mem_of_mem_erase hr_er)
            have d1 : ({j, i} : W n) ≠ {j, p} := by
              intro h; have : i ∈ ({j, p} : W n) := by rw [← h]; simp
              simp [hji.symm, hip] at this
            have d2 : ({j, i} : W n) ≠ {j, r} := by
              intro h; have : i ∈ ({j, r} : W n) := by rw [← h]; simp
              simp [hji.symm, hir] at this
            have d3 : ({j, p} : W n) ≠ {j, r} := by
              intro h; have : p ∈ ({j, r} : W n) := by rw [← h]; simp
              simp [hjp.symm, hpr] at this
            have hsub3 : ({({j, i} : W n), {j, p}, {j, r}} : Finset (W n)) ⊆
                Finset.univ.filter (fun v : W n => j ∈ v ∧ v.card = 2) := by
              intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl <;> simp [Finset.card_pair hji, Finset.card_pair hjp, Finset.card_pair hjr]
            have hk2_3 : 3 ≤ k2 w j := by
              calc 3 = ({({j, i} : W n), {j, p}, {j, r}} : Finset (W n)).card := by
                    rw [Finset.card_insert_of_notMem (by simp [d1, d2]), Finset.card_pair d3]
                _ = ∑ _v ∈ ({({j, i} : W n), {j, p}, {j, r}} : Finset (W n)), 1 := by simp
                _ ≤ ∑ v ∈ ({({j, i} : W n), {j, p}, {j, r}} : Finset (W n)), w v := by
                    apply Finset.sum_le_sum; intro v hv
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                    rcases hv with rfl | rfl | rfl
                    · rw [Finset.pair_comm]; exact le_of_eq hw1.symm
                    · have hsubt : ({j, p} : W n) ⊆ t := by intro z hz; simp at hz; rcases hz with rfl | rfl; exact hjt; exact Finset.mem_of_mem_erase hp_er
                      have := downClosed_mono hd hsubt; omega
                    · have hsubt : ({j, r} : W n) ⊆ t := by intro z hz; simp at hz; rcases hz with rfl | rfl; exact hjt; exact Finset.mem_of_mem_erase hr_er
                      have := downClosed_mono hd hsubt; omega
                _ ≤ k2 w j := Finset.sum_le_sum_of_subset hsub3
            have hTj := hU3_T j hjU3
            have := (local_Tcharge_bounds hd j (hdeg j)).2.2.1 (Finset.mem_filter.mp hjU3).2
            rcases this with ⟨_, h2, _⟩ | h17 <;> omega

          have hk2_a : k2 w a = 3 := by
            have hTa := hU0_T a haU0
            have hTf := Tcharge_formula w a
            have hdec := degSum_decomp w a
            have hk3 : k3 w a = 0 := (Finset.mem_filter.mp haU0).2
            have hk4 := hk4_zero a
            have := hdeg a; have := hle1 {a}; have := hk1_pos a
            unfold k1 at hTf hdec this; omega
          let Pa : Finset (W n) := (U0.erase a).image (fun c => ({a, c} : W n))
          have hPa_card : Pa.card = 3 := by
            have hinj : Set.InjOn (fun c => ({a, c} : W n)) (U0.erase a) := by
              intro c hc d _ heq
              dsimp only at heq
              have hca : c ≠ a := (Finset.mem_erase.mp hc).1
              have : c ∈ ({a, d} : W n) := by rw [← heq]; simp
              simp [hca] at this; exact this
            rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem haU0, hU0_card]
          have hk2_eq_Pa : k2 w a = ∑ v ∈ Pa, w v := by
            unfold k2
            have hsub : Pa ⊆ Finset.univ.filter (fun v : W n => a ∈ v ∧ v.card = 2) := by
              intro v hv; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hv
              have hac : a ≠ c := (Finset.mem_erase.mp hc).1.symm
              simp [Finset.card_pair hac]
            symm
            apply Finset.sum_subset hsub
            intro v hv hv_not
            have ⟨hav, hcv⟩ := (Finset.mem_filter.mp hv).2
            have her : (v.erase a).card = 1 := by rw [Finset.card_erase_of_mem hav, hcv]
            obtain ⟨c, hceq⟩ := Finset.card_eq_one.mp her
            have hc_er : c ∈ v.erase a := by rw [hceq]; simp
            have hca : c ≠ a := (Finset.mem_erase.mp hc_er).1
            have hv_eq : v = {a, c} := by rw [← Finset.insert_erase hav, hceq]
            rw [hv_eq]
            by_cases hcU0 : c ∈ U0
            · exfalso; exact hv_not (hv_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hca, hcU0⟩))
            · have hcU3 : c ∈ U3 := by
                have hk3c : k3 w c ≠ 0 := fun h => hcU0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := hk3_le c; omega⟩
              exact hno_cross a haU0 c hcU3
          have hsum_Pa : ∑ v ∈ Pa, w v = ∑ _v ∈ Pa, 1 := by simp [← hk2_eq_Pa, hk2_a, hPa_card]
          have hall1 := (Finset.sum_eq_sum_iff_of_le (fun v _ => hle1 v)).mp hsum_Pa
          exact hall1 {a, b} (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hab.symm, hbU0⟩))
    ·
      have hsub : x ⊆ dirs j := by
        intro i hi; by_contra hni; have := (mem_cube.mp hxj i hni).mp hi; simp at this
      have hwd : w (dirs j) = 1 := (Finset.mem_filter.mp (e3 j).2).2.2
      have h1 := downClosed_mono hd hsub
      have h2 := hle1 x
      omega
  have hBA : B = A := Finset.eq_of_subset_of_card_le hB_sub_A (by omega)
  refine ⟨hle1, hedge4, ?_⟩
  change HasDecomp q A
  rw [← hBA]; exact hB_decomp

structure RootedTree {n : Nat} (q : Nat) (r : Fin (q + 1)) (A : Finset (W n)) where
  base : W n
  axes : W n
  holes : Finset (W n)
  dirs : Fin q → W n
  roots : Fin q → W n
  haxes : axes.card = 4
  hholes_sub : holes ⊆ cube base axes
  hholes_card : holes.card = 5
  hholes_edges : ∀ i ∈ axes, (holes.filter (fun x => i ∉ x ∧ insert i x ∈ holes)).card = 1
  hdirs_card : ∀ j, (dirs j).card = 3
  hdirs_disj_axes : ∀ j, Disjoint (dirs j) axes
  hdirs_disj : ∀ j h, j ≠ h → Disjoint (dirs j) (dirs h)
  hcover : ∀ i : Fin n, i ∈ axes ∨ ∃ j, i ∈ dirs j
  par : Fin (q + 1) → Fin (q + 1)
  dep : Fin (q + 1) → Nat
  hpar_r : par r = r
  hdep_r : dep r = 0
  hdep_step : ∀ u, u ≠ r → dep u = dep (par u) + 1
  hattach : ∀ u, u ≠ r →
    ((Fin.cases (motive := fun _ => Finset (W n)) (cube base axes \ holes) (fun j => cube (roots j) (dirs j)) u) ∩
     (Fin.cases (motive := fun _ => Finset (W n)) (cube base axes \ holes) (fun j => cube (roots j) (dirs j)) (par u))).Nonempty
  hunion : A = Finset.univ.biUnion (fun u => Fin.cases (motive := fun _ => Finset (W n)) (cube base axes \ holes) (fun j => cube (roots j) (dirs j)) u)

def RootedTree.piece {n q : Nat} {r : Fin (q + 1)} {A : Finset (W n)} (T : RootedTree q r A) :
    Fin (q + 1) → Finset (W n) :=
  Fin.cases (motive := fun _ => Finset (W n)) (cube T.base T.axes \ T.holes) (fun j => cube (T.roots j) (T.dirs j))

def RootedTree.dirSet {n q : Nat} {r : Fin (q + 1)} {A : Finset (W n)} (T : RootedTree q r A) :
    Fin (q + 1) → W n :=
  Fin.cases (motive := fun _ => W n) T.axes T.dirs

theorem RootedTree.piece_nonempty {n q : Nat} {r : Fin (q + 1)} {A : Finset (W n)} (T : RootedTree q r A)
    (u : Fin (q + 1)) : (T.piece u).Nonempty := by
  rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨j, rfl⟩
  · change (cube T.base T.axes \ T.holes).Nonempty
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset T.hholes_sub, card_cube, T.haxes, T.hholes_card]; decide
  · exact ⟨T.roots j, root_mem_cube _ _⟩

theorem RootedTree.piece_zero_eq {n q : Nat} {r : Fin (q + 1)} {A : Finset (W n)} (T : RootedTree q r A)
    (hr : r = 0) : T.piece r = cube T.base T.axes \ T.holes := by
  subst hr; rfl

theorem RootedTree.dirSet_zero_eq {n q : Nat} {r : Fin (q + 1)} {A : Finset (W n)} (T : RootedTree q r A)
    (hr : r = 0) : T.dirSet r = T.axes := by
  subst hr; rfl

theorem RootedTree.piece_succ_eq {n q : Nat} {r : Fin (q + 1)} {A : Finset (W n)} (T : RootedTree q r A)
    {j : Fin q} (hr : r = j.succ) : T.piece r = cube (T.roots j) (T.dirs j) := by
  subst hr; rfl

theorem RootedTree.dirSet_succ_eq {n q : Nat} {r : Fin (q + 1)} {A : Finset (W n)} (T : RootedTree q r A)
    {j : Fin q} (hr : r = j.succ) : T.dirSet r = T.dirs j := by
  subst hr; rfl

theorem RootedTree.dirSet_disj {n q : Nat} {r : Fin (q + 1)} {A : Finset (W n)} (T : RootedTree q r A)
    {u v : Fin (q + 1)} (huv : u ≠ v) : Disjoint (T.dirSet u) (T.dirSet v) := by
  rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨j, rfl⟩ <;> rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨h, rfl⟩
  · exact absurd rfl huv
  · exact (T.hdirs_disj_axes h).symm
  · exact T.hdirs_disj_axes j
  · exact T.hdirs_disj j h (fun heq => huv (by rw [heq]))

theorem RootedTree.piece_const_outside {n q : Nat} {r : Fin (q + 1)} {A : Finset (W n)} (T : RootedTree q r A)
    (u : Fin (q + 1)) {x y : W n} (hx : x ∈ T.piece u) (hy : y ∈ T.piece u)
    {k : Fin n} (hk : k ∉ T.dirSet u) : k ∈ x ↔ k ∈ y := by
  refine Fin.cases ?_ (fun j => ?_) u hx hy hk
  · intro hx hy hk
    have hx' := (Finset.mem_sdiff.mp hx).1
    have hy' := (Finset.mem_sdiff.mp hy).1
    exact (mem_cube.mp hx' k hk).trans (mem_cube.mp hy' k hk).symm
  · intro hx hy hk
    exact (mem_cube.mp hx k hk).trans (mem_cube.mp hy k hk).symm

theorem RootedTree.piece_two_connected {n q : Nat} {r : Fin (q + 1)} {A : Finset (W n)} (T : RootedTree q r A)
    (u : Fin (q + 1)) {a : W n} (ha : a ∈ T.piece u) :
    (∃ y ∈ T.piece u, y ≠ a ∧ CubeAdj a y) ∧
    ∀ x y : W n, x ∈ T.piece u → x ≠ a → y ∈ T.piece u → y ≠ a →
      AdjReach (fun z => z ∈ T.piece u ∧ z ≠ a) x y := by
  refine Fin.cases ?_ (fun j => ?_) u ha
  · intro ha
    have ⟨haQ, haH⟩ := Finset.mem_sdiff.mp ha
    exact q4_two_connected T.haxes T.hholes_sub T.hholes_card T.hholes_edges haQ haH
  · intro ha
    exact q3_two_connected (T.hdirs_card j) ha

theorem RootedTree.cover_piece {n q : Nat} {r : Fin (q + 1)} {A : Finset (W n)} (T : RootedTree q r A)
    (i : Fin n) : ∃ v : Fin (q + 1), i ∈ T.dirSet v := by
  rcases T.hcover i with h | ⟨j, hj⟩
  · exact ⟨0, h⟩
  · exact ⟨j.succ, hj⟩

theorem RootedTree.dep_eq_zero_iff {n q : Nat} {r : Fin (q + 1)} {A : Finset (W n)} (T : RootedTree q r A)
    (u : Fin (q + 1)) : T.dep u = 0 ↔ u = r := by
  constructor
  · intro h; by_contra hne; have := T.hdep_step u hne; omega
  · rintro rfl; exact T.hdep_r

def RootedTree.inSub {n q : Nat} {r : Fin (q + 1)} {A : Finset (W n)} (T : RootedTree q r A)
    (c u : Fin (q + 1)) : Prop :=
  ∃ k : Nat, T.par^[k] u = c

theorem RootedTree.inSub_refl {n q : Nat} {r : Fin (q + 1)} {A : Finset (W n)} (T : RootedTree q r A)
    (c : Fin (q + 1)) : T.inSub c c := ⟨0, rfl⟩

theorem RootedTree.inSub_of_par {n q : Nat} {r : Fin (q + 1)} {A : Finset (W n)} (T : RootedTree q r A)
    {c u : Fin (q + 1)} (h : T.inSub c (T.par u)) : T.inSub c u := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩

theorem RootedTree.dep_iter_par {n q : Nat} {r : Fin (q + 1)} {A : Finset (W n)} (T : RootedTree q r A)
    (u : Fin (q + 1)) (k : Nat) :
    T.dep (T.par^[k] u) ≤ T.dep u ∧ (T.par^[k] u ≠ r → T.dep (T.par^[k] u) + k = T.dep u) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases hur : u = r
    · rw [hur]
      have hfix : T.par^[k] r = r := by
        clear ih
        induction k with
        | zero => rfl
        | succ k' ihk => rw [Function.iterate_succ_apply, T.hpar_r, ihk]
      rw [T.hpar_r, hfix]; simp [T.hdep_r]
    · have hst := T.hdep_step u hur
      have ⟨h1, h2⟩ := ih (T.par u)
      refine ⟨by omega, fun hne => ?_⟩
      have := h2 hne; omega

theorem RootedTree.inSub_dep_le {n q : Nat} {r : Fin (q + 1)} {A : Finset (W n)} (T : RootedTree q r A)
    {c u : Fin (q + 1)} (h : T.inSub c u) : T.dep c ≤ T.dep u := by
  obtain ⟨k, rfl⟩ := h; exact (T.dep_iter_par u k).1

theorem RootedTree.inSub_ne_par {n q : Nat} {r : Fin (q + 1)} {A : Finset (W n)} (T : RootedTree q r A)
    {c u : Fin (q + 1)} (h : T.inSub c u) (hne : u ≠ c) : T.inSub c (T.par u) := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero => exact absurd hk hne
  | succ k' => exact ⟨k', by rw [Function.iterate_succ_apply] at hk; exact hk⟩

theorem RootedTree.not_inSub_r {n q : Nat} {r : Fin (q + 1)} {A : Finset (W n)} (T : RootedTree q r A)
    {c : Fin (q + 1)} (hc : c ≠ r) : ¬T.inSub c r := by
  intro h
  have hle := T.inSub_dep_le h
  rw [T.hdep_r] at hle
  have := T.hdep_step c hc
  omega

def RootedTree.rerootStep {n q : Nat} {r : Fin (q + 1)} {A : Finset (W n)} (T : RootedTree q r A)
    (c : Fin (q + 1)) (hcr : c ≠ r) (hpar_c : T.par c = r) : RootedTree q c A where
  base := T.base
  axes := T.axes
  holes := T.holes
  dirs := T.dirs
  roots := T.roots
  haxes := T.haxes
  hholes_sub := T.hholes_sub
  hholes_card := T.hholes_card
  hholes_edges := T.hholes_edges
  hdirs_card := T.hdirs_card
  hdirs_disj_axes := T.hdirs_disj_axes
  hdirs_disj := T.hdirs_disj
  hcover := T.hcover
  par := fun u => if u = c then c else if u = r then c else T.par u
  dep := fun u => if T.inSub c u then T.dep u - 1 else T.dep u + 1
  hpar_r := by simp
  hdep_r := by
    have h1 := T.hdep_step c hcr
    rw [hpar_c, T.hdep_r] at h1
    simp [T.inSub_refl c, h1]
  hdep_step := by
    intro u huc
    by_cases hur : u = r
    · subst hur
      have h1 := T.hdep_step c hcr
      rw [hpar_c, T.hdep_r] at h1
      simp [huc, T.not_inSub_r hcr, T.inSub_refl c, T.hdep_r, h1]
    · by_cases hsub : T.inSub c u
      · have hpsub : T.inSub c (T.par u) := T.inSub_ne_par hsub huc
        have h1 := T.hdep_step u hur
        have h2 : 1 ≤ T.dep (T.par u) := by
          have := T.inSub_dep_le hpsub
          have := T.hdep_step c hcr
          rw [hpar_c, T.hdep_r] at this; omega
        simp only [huc, hur, ↓reduceIte, hsub, hpsub]
        omega
      · have hpsub : ¬T.inSub c (T.par u) := fun h => hsub (T.inSub_of_par h)
        have h1 := T.hdep_step u hur
        simp only [huc, hur, ↓reduceIte, hsub, hpsub]
        omega
  hattach := by
    intro u huc
    by_cases hur : u = r
    · subst hur
      simp only [huc, ↓reduceIte]
      have h := T.hattach c hcr
      rw [hpar_c] at h
      simpa [Finset.inter_comm] using h
    · simp only [huc, hur, ↓reduceIte]
      exact T.hattach u hur
  hunion := T.hunion

def RootedTree.rerootAux {n q : Nat} {A : Finset (W n)} (v : Fin (q + 1)) :
    ∀ (d : Nat) (r' : Fin (q + 1)) (T' : RootedTree q r' A), T'.dep v ≤ d → RootedTree q v A
  | 0, r', T', hd =>
    have heq : v = r' := (T'.dep_eq_zero_iff v).mp (Nat.le_zero.mp hd)
    heq ▸ T'
  | d + 1, r', T', hd =>
    if hvr : v = r' then hvr ▸ T'
    else
      let k := T'.dep v - 1
      let c := T'.par^[k] v
      have hdep_v : 1 ≤ T'.dep v := by have := T'.hdep_step v hvr; omega
      have hcr : c ≠ r' := by
        intro hc
        have hle_k : ∀ m : Nat, ∀ x : Fin (q + 1), T'.par^[m] x = r' → T'.dep x ≤ m := by
          intro m; induction m with
          | zero => intro x hx; rw [show x = r' from hx, T'.hdep_r]
          | succ m ihm =>
            intro x hx
            rw [Function.iterate_succ_apply] at hx
            by_cases hxr : x = r'
            · rw [hxr, T'.hdep_r]; exact Nat.zero_le _
            · have := T'.hdep_step x hxr; have := ihm (T'.par x) hx; omega
        have := hle_k k v hc
        omega
      have hdep_c : T'.dep c = 1 := by
        have h1 := (T'.dep_iter_par v k).2 hcr
        change T'.dep c + k = T'.dep v at h1
        omega
      have hpar_c : T'.par c = r' := by
        have := T'.hdep_step c hcr
        exact (T'.dep_eq_zero_iff (T'.par c)).mp (by omega)
      let T'' := T'.rerootStep c hcr hpar_c
      have hsub_cv : T'.inSub c v := ⟨k, rfl⟩
      have hdep'' : T''.dep v ≤ d := by
        change (if T'.inSub c v then T'.dep v - 1 else T'.dep v + 1) ≤ d
        simp [hsub_cv]; omega
      RootedTree.rerootAux v d c T'' hdep''

theorem RootedTree.rerootAux_dirSet {n q : Nat} {A : Finset (W n)} (v u : Fin (q + 1)) :
    ∀ (d : Nat) (r' : Fin (q + 1)) (T' : RootedTree q r' A) (hd : T'.dep v ≤ d),
      (RootedTree.rerootAux v d r' T' hd).dirSet u = T'.dirSet u
  | 0, r', T', hd => by
    unfold RootedTree.rerootAux
    have heq : v = r' := (T'.dep_eq_zero_iff v).mp (Nat.le_zero.mp hd)
    subst heq; rfl
  | d + 1, r', T', hd => by
    unfold RootedTree.rerootAux
    split_ifs with hvr
    · subst hvr; rfl
    · exact RootedTree.rerootAux_dirSet v u d _ _ _

def RootedTree.reroot {n q : Nat} {r : Fin (q + 1)} {A : Finset (W n)} (T : RootedTree q r A)
    (v : Fin (q + 1)) : RootedTree q v A :=
  RootedTree.rerootAux v (T.dep v) r T le_rfl

theorem RootedTree.reroot_dirSet {n q : Nat} {r : Fin (q + 1)} {A : Finset (W n)} (T : RootedTree q r A)
    (v u : Fin (q + 1)) : (T.reroot v).dirSet u = T.dirSet u :=
  RootedTree.rerootAux_dirSet v u (T.dep v) r T le_rfl

def hopDep {q : Nat} (r : Fin (q + 1)) (par : Fin (q + 1) → Fin (q + 1))
    (rk : Fin (q + 1) → Nat) (hlt : ∀ u, u ≠ r → rk (par u) < rk u) (u : Fin (q + 1)) : Nat :=
  if h : u = r then 0
  else hopDep r par rk hlt (par u) + 1
termination_by rk u
decreasing_by exact hlt u h

theorem hopDep_r {q : Nat} (r : Fin (q + 1)) (par : Fin (q + 1) → Fin (q + 1))
    (rk : Fin (q + 1) → Nat) (hlt : ∀ u, u ≠ r → rk (par u) < rk u) :
    hopDep r par rk hlt r = 0 := by
  rw [hopDep]; simp

theorem hopDep_step {q : Nat} (r : Fin (q + 1)) (par : Fin (q + 1) → Fin (q + 1))
    (rk : Fin (q + 1) → Nat) (hlt : ∀ u, u ≠ r → rk (par u) < rk u)
    (u : Fin (q + 1)) (hu : u ≠ r) :
    hopDep r par rk hlt u = hopDep r par rk hlt (par u) + 1 := by
  rw [hopDep]; simp [hu]

theorem hasDecomp_to_rootedTree {n q : Nat} {A : Finset (W n)} (hd : HasDecomp q A) :
    Nonempty (RootedTree q 0 A) := by
  obtain ⟨base, axes, holes, dirs, roots, haxes, hholes_sub, hholes_card, hholes_edges,
    hdirs_ax, hdirs_disj, hcover, hroots, hA⟩ := hd
  let piece : Fin (q + 1) → Finset (W n) :=
    Fin.cases (motive := fun _ => Finset (W n)) (cube base axes \ holes) (fun j => cube (roots j) (dirs j))
  have hex_par : ∀ j : Fin q, ∃ p : Fin (q + 1), p.val < j.succ.val ∧ roots j ∈ piece p := by
    intro j
    rcases hroots j with hc | ⟨h, hh, hrh⟩
    · exact ⟨0, by simp, hc⟩
    · exact ⟨h.succ, by rw [Fin.lt_def] at hh; simp; omega, hrh⟩
  let par' : Fin (q + 1) → Fin (q + 1) :=
    Fin.cases 0 (fun j => (hex_par j).choose)
  have hlt' : ∀ u : Fin (q + 1), u ≠ 0 → (par' u).val < u.val := by
    intro u hu
    rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨j, rfl⟩
    · exact absurd rfl hu
    · exact (hex_par j).choose_spec.1
  refine ⟨{
    base := base
    axes := axes
    holes := holes
    dirs := dirs
    roots := roots
    haxes := haxes
    hholes_sub := hholes_sub
    hholes_card := hholes_card
    hholes_edges := hholes_edges
    hdirs_card := fun j => (hdirs_ax j).1
    hdirs_disj_axes := fun j => (hdirs_ax j).2
    hdirs_disj := hdirs_disj
    hcover := hcover
    par := par'
    dep := hopDep 0 par' (fun u => u.val) hlt'
    hpar_r := rfl
    hdep_r := hopDep_r 0 par' _ hlt'
    hdep_step := hopDep_step 0 par' _ hlt'
    hattach := by
      intro u hu
      rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨j, rfl⟩
      · exact absurd rfl hu
      · refine ⟨roots j, Finset.mem_inter.mpr ⟨root_mem_cube _ _, ?_⟩⟩
        exact (hex_par j).choose_spec.2
    hunion := by
      ext x
      rw [hA]
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro (hc | ⟨j, hj⟩)
        · exact ⟨0, hc⟩
        · exact ⟨j.succ, hj⟩
      · rintro ⟨u, hu⟩
        rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨j, rfl⟩
        · exact Or.inl hu
        · exact Or.inr ⟨j, hu⟩
  }⟩

theorem rootedTree_to_hasDecomp {n q : Nat} {A : Finset (W n)} (T : RootedTree q 0 A) :
    HasDecomp q A := by
  let cmp : Fin q → Fin q → Bool := fun a b => decide (T.dep a.succ ≤ T.dep b.succ)
  let l : List (Fin q) := (List.finRange q).mergeSort cmp
  have hperm : l.Perm (List.finRange q) := List.mergeSort_perm _ _
  have hl_len : l.length = q := by rw [hperm.length_eq, List.length_finRange]
  have hl_nd : l.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange q)
  have hl_pw : l.Pairwise (fun a b => cmp a b = true) :=
    List.pairwise_mergeSort
      (trans := fun a b c h1 h2 => by simp only [cmp, decide_eq_true_eq] at h1 h2 ⊢; omega)
      (total := fun a b => by simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]; omega)
      (l := List.finRange q)
  let σ : Fin q → Fin q := fun k => l[k.val]'(by omega)
  have hσ_inj : Function.Injective σ := by
    intro a b hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hl_nd).mp hab)
  have hσ_bij : Function.Bijective σ := (Finite.injective_iff_bijective).mp hσ_inj
  have hσ_mono : ∀ a b : Fin q, a < b → T.dep (σ a).succ ≤ T.dep (σ b).succ := by
    intro a b hab
    have hle := (List.pairwise_iff_getElem.mp hl_pw) a.val b.val (by omega) (by omega) hab
    simpa [cmp, σ] using hle
  let dirs' : Fin q → W n := fun k => T.dirs (σ k)
  let roots' : Fin q → W n := fun k => (T.hattach (σ k).succ (Fin.succ_ne_zero _)).choose
  have hroot_mem : ∀ k : Fin q, roots' k ∈ T.piece (σ k).succ ∧ roots' k ∈ T.piece (T.par (σ k).succ) :=
    fun k => Finset.mem_inter.mp (T.hattach (σ k).succ (Fin.succ_ne_zero _)).choose_spec
  have hcube_eq : ∀ k : Fin q, cube (roots' k) (dirs' k) = T.piece (σ k).succ :=
    fun k => cube_eq_of_mem (hroot_mem k).1
  refine ⟨T.base, T.axes, T.holes, dirs', roots', T.haxes, T.hholes_sub, T.hholes_card, T.hholes_edges,
    fun k => ⟨T.hdirs_card (σ k), T.hdirs_disj_axes (σ k)⟩,
    fun a b hab => T.hdirs_disj (σ a) (σ b) (fun heq => hab (hσ_inj heq)),
    fun i => by
      rcases T.hcover i with h | ⟨j, hj⟩
      · exact Or.inl h
      · obtain ⟨k, rfl⟩ := hσ_bij.2 j; exact Or.inr ⟨k, hj⟩,
    ?_, ?_⟩
  · intro k
    have hp := (hroot_mem k).2
    have hlt : T.dep (T.par (σ k).succ) < T.dep (σ k).succ := by
      have := T.hdep_step (σ k).succ (Fin.succ_ne_zero _); omega
    rcases Fin.eq_zero_or_eq_succ (T.par (σ k).succ) with hpar | ⟨j, hpar⟩
    · rw [hpar] at hp; exact Or.inl hp
    · rw [hpar] at hp hlt
      obtain ⟨h, rfl⟩ := hσ_bij.2 j
      have hhk : h < k := by
        by_contra! hkh
        rcases eq_or_lt_of_le hkh with rfl | hk_lt
        · omega
        · have := hσ_mono k h hk_lt; omega
      exact Or.inr ⟨h, hhk, (hcube_eq h).symm ▸ hp⟩
  · intro x
    conv_lhs => rw [T.hunion]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu⟩
      rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨j, rfl⟩
      · exact Or.inl hu
      · obtain ⟨k, rfl⟩ := hσ_bij.2 j
        exact Or.inr ⟨k, (hcube_eq k).symm ▸ hu⟩
    · rintro (hc | ⟨k, hk⟩)
      · exact ⟨0, hc⟩
      · exact ⟨(σ k).succ, by change x ∈ T.piece (σ k).succ; rw [← hcube_eq k]; exact hk⟩

theorem RootedTree.coord_iso {n q : Nat} {r : Fin (q + 1)} {A : Finset (W n)} (T : RootedTree q r A)
    {u : Fin (q + 1)} (hur : u ≠ r) {a : W n} (ha_u : a ∈ T.piece u) (ha_p : a ∈ T.piece (T.par u)) :
    let subDirs : W n := (Finset.univ.filter (fun v => T.inSub u v)).biUnion T.dirSet
    (∀ v : Fin (q + 1), T.inSub u v → ∀ x ∈ T.piece v, ∀ k : Fin n, k ∉ subDirs → (k ∈ x ↔ k ∈ a)) ∧
    (∀ v : Fin (q + 1), ¬T.inSub u v → ∀ y ∈ T.piece v, ∀ k : Fin n, k ∈ subDirs → (k ∈ y ↔ k ∈ a)) := by
  intro subDirs
  constructor
  ·
    suffices ∀ d : Nat, ∀ v : Fin (q + 1), T.dep v ≤ d → T.inSub u v →
        ∀ x ∈ T.piece v, ∀ k : Fin n, k ∉ subDirs → (k ∈ x ↔ k ∈ a) from
      fun v hv => this (T.dep v) v le_rfl hv
    intro d
    induction d with
    | zero =>
      intro v hd hv x hx k hk
      have hvr : v = r := (T.dep_eq_zero_iff v).mp (Nat.le_zero.mp hd)
      subst hvr
      exact absurd hv (T.not_inSub_r hur)
    | succ d ih =>
      intro v hd hv x hx k hk
      by_cases hvu : v = u
      · subst hvu
        have hnk : k ∉ T.dirSet v := fun h =>
          hk (Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.inSub_refl v⟩, h⟩)
        exact T.piece_const_outside v hx ha_u hnk
      · have hvr : v ≠ r := fun h => T.not_inSub_r hur (h ▸ hv)
        have hpv : T.inSub u (T.par v) := T.inSub_ne_par hv hvu
        have hdp : T.dep (T.par v) ≤ d := by have := T.hdep_step v hvr; omega
        obtain ⟨z, hz⟩ := T.hattach v hvr
        have ⟨hzv, hzp⟩ := Finset.mem_inter.mp hz
        have hnk : k ∉ T.dirSet v := fun h =>
          hk (Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, h⟩)
        exact (T.piece_const_outside v hx hzv hnk).trans (ih (T.par v) hdp hpv z hzp k hk)
  ·
    obtain ⟨xr, hxr⟩ := T.piece_nonempty r
    have hagree_r : ∀ d : Nat, ∀ v : Fin (q + 1), T.dep v ≤ d → ¬T.inSub u v →
        ∀ y ∈ T.piece v, ∀ k : Fin n, k ∈ subDirs → (k ∈ y ↔ k ∈ xr) := by
      intro d
      induction d with
      | zero =>
        intro v hd _ y hy k hk
        have hvr : v = r := (T.dep_eq_zero_iff v).mp (Nat.le_zero.mp hd)
        rw [hvr] at hy
        have hnk : k ∉ T.dirSet r := by
          obtain ⟨w, hw, hkw⟩ := Finset.mem_biUnion.mp hk
          have hwu : T.inSub u w := (Finset.mem_filter.mp hw).2
          have hwr : w ≠ r := fun h => T.not_inSub_r hur (h ▸ hwu)
          exact Finset.disjoint_left.mp (T.dirSet_disj hwr) hkw
        exact T.piece_const_outside r hy hxr hnk
      | succ d ih =>
        intro v hd hv y hy k hk
        by_cases hvr : v = r
        · rw [hvr] at hy
          have hnk : k ∉ T.dirSet r := by
            obtain ⟨w, hw, hkw⟩ := Finset.mem_biUnion.mp hk
            have hwu : T.inSub u w := (Finset.mem_filter.mp hw).2
            have hwr : w ≠ r := fun h => T.not_inSub_r hur (h ▸ hwu)
            exact Finset.disjoint_left.mp (T.dirSet_disj hwr) hkw
          exact T.piece_const_outside r hy hxr hnk
        · have hpv : ¬T.inSub u (T.par v) := fun h => hv (T.inSub_of_par h)
          have hdp : T.dep (T.par v) ≤ d := by have := T.hdep_step v hvr; omega
          obtain ⟨z, hz⟩ := T.hattach v hvr
          have ⟨hzv, hzp⟩ := Finset.mem_inter.mp hz
          have hnk : k ∉ T.dirSet v := by
            obtain ⟨w, hw, hkw⟩ := Finset.mem_biUnion.mp hk
            have hwu : T.inSub u w := (Finset.mem_filter.mp hw).2
            have hvw : w ≠ v := fun h => hv (h ▸ hwu)
            exact Finset.disjoint_left.mp (T.dirSet_disj hvw) hkw
          exact (T.piece_const_outside v hy hzv hnk).trans (ih (T.par v) hdp hpv z hzp k hk)
    have hpu_out : ¬T.inSub u (T.par u) := by
      intro h
      have h1 := T.inSub_dep_le h
      have h2 := T.hdep_step u hur
      omega
    intro v hv y hy k hk
    exact (hagree_r (T.dep v) v le_rfl hv y hy k hk).trans
      (hagree_r (T.dep (T.par u)) (T.par u) le_rfl hpu_out a ha_p k hk).symm

theorem RootedTree.singleton_fiber_outside_root {n q : Nat} {r : Fin (q + 1)} {A : Finset (W n)}
    (T : RootedTree q r A) {i : Fin n} (hi : i ∈ T.dirSet r)
    {u : Fin (q + 1)} (hur : u ≠ r) {a : W n} (ha_u : a ∈ T.piece u) (ha_p : a ∈ T.piece (T.par u))
    {x : W n} (hx : x ∈ T.piece u) (hxa : x ≠ a) :
    ∀ y ∈ A, (∀ k : Fin n, k ≠ i → (k ∈ x ↔ k ∈ y)) → y = x := by
  have ⟨h1, h2⟩ := T.coord_iso hur ha_u ha_p
  let subDirs : W n := (Finset.univ.filter (fun v => T.inSub u v)).biUnion T.dirSet
  have hni_sub : i ∉ subDirs := by
    intro h
    obtain ⟨w, hw, hiw⟩ := Finset.mem_biUnion.mp h
    have hwu : T.inSub u w := (Finset.mem_filter.mp hw).2
    have hwr : w ≠ r := fun h => T.not_inSub_r hur (h ▸ hwu)
    exact Finset.disjoint_left.mp (T.dirSet_disj hwr) hiw hi
  intro y hy hagree
  rw [T.hunion] at hy
  obtain ⟨v, _, hyv⟩ := Finset.mem_biUnion.mp hy
  by_cases hv : T.inSub u v
  · ext k
    by_cases hki : k = i
    · subst hki
      exact (h1 v hv y hyv k hni_sub).trans (h1 u (T.inSub_refl u) x hx k hni_sub).symm
    · exact (hagree k hki).symm
  · exfalso
    apply hxa
    ext k
    by_cases hk : k ∈ subDirs
    · have hki : k ≠ i := fun h => hni_sub (h ▸ hk)
      exact (hagree k hki).trans (h2 v hv y hyv k hk)
    · exact h1 u (T.inSub_refl u) x hx k hk

theorem RootedTree.edges_in_rt_piece {n q : Nat} {r : Fin (q + 1)} {A : Finset (W n)}
    (T : RootedTree q r A) {i : Fin n} (hi : i ∈ T.dirSet r)
    {x : W n} (hx : x ∈ A) (hni : i ∉ x) (hix : insert i x ∈ A) :
    x ∈ T.piece r ∧ insert i x ∈ T.piece r := by

  have hmem_r : ∀ z ∈ A, (∃ y ∈ A, y ≠ z ∧ ∀ k : Fin n, k ≠ i → (k ∈ z ↔ k ∈ y)) → z ∈ T.piece r := by
    intro z hz ⟨y, hy, hyz, hag⟩
    suffices ∀ d : Nat, ∀ u : Fin (q + 1), T.dep u ≤ d → z ∈ T.piece u → z ∈ T.piece r by
      rw [T.hunion] at hz
      obtain ⟨u, _, hzu⟩ := Finset.mem_biUnion.mp hz
      exact this (T.dep u) u le_rfl hzu
    intro d
    induction d with
    | zero =>
      intro u hd hzu
      have hur : u = r := (T.dep_eq_zero_iff u).mp (Nat.le_zero.mp hd)
      rw [hur] at hzu; exact hzu
    | succ d ih =>
      intro u hd hzu
      by_cases hur : u = r
      · rw [hur] at hzu; exact hzu
      · obtain ⟨a, ha⟩ := T.hattach u hur
        have ⟨hau, hap⟩ := Finset.mem_inter.mp ha
        by_cases hza : z = a
        · subst hza
          have hdp : T.dep (T.par u) ≤ d := by have := T.hdep_step u hur; omega
          exact ih (T.par u) hdp hap
        · exfalso
          exact hyz (T.singleton_fiber_outside_root hi hur hau hap hzu hza y hy hag)
  refine ⟨hmem_r x hx ⟨insert i x, hix, fun h => hni (h ▸ Finset.mem_insert_self _ _),
      fun k hki => by simp [hki]⟩,
    hmem_r (insert i x) hix ⟨x, hx, fun h => hni (h.symm ▸ Finset.mem_insert_self _ _),
      fun k hki => by simp [hki]⟩⟩

theorem inverse_sort_step {n q : Nat} {r : Fin (q + 1)} {A A' : Finset (W n)} {i : Fin n}
    (hsort : sortCoord i (ind A) = ind A')
    (heq : ∀ j : Fin n, edgeCount (ind A) j = edgeCount (ind A') j)
    (T' : RootedTree q r A') (hi : i ∈ T'.dirSet r) :
    Nonempty (RootedTree q r A) := by

  have hfiber : ∀ u : W n, i ∉ u →
      ((u ∈ A' ∧ insert i u ∈ A') ↔ (u ∈ A ∧ insert i u ∈ A)) ∧
      ((u ∈ A' ∧ insert i u ∉ A') ↔ ((u ∈ A ∧ insert i u ∉ A) ∨ (u ∉ A ∧ insert i u ∈ A))) ∧
      ((u ∉ A' ∧ insert i u ∉ A') ↔ (u ∉ A ∧ insert i u ∉ A)) ∧
      (insert i u ∈ A' → u ∈ A') := by
    intro u hni
    have h0 := congrFun hsort u
    have h1 := congrFun hsort (insert i u)
    rw [sortCoord_notMem i (ind A) hni] at h0
    rw [sortCoord_insert i (ind A) hni] at h1
    unfold ind at h0 h1
    by_cases ha : u ∈ A <;> by_cases hb : insert i u ∈ A <;>
      by_cases ha' : u ∈ A' <;> by_cases hb' : insert i u ∈ A' <;>
      simp [ha, hb, ha', hb'] at h0 h1 ⊢

  have hadj_move : ∀ x y : W n,
      i ∉ x → x ∈ A' → insert i x ∉ A' →
      i ∉ y → y ∈ A' → insert i y ∉ A' →
      CubeAdj x y → (x ∈ A ↔ y ∈ A) := by
    intro x y hnix hxA' hnixA' hniy hyA' hniyA' hadj
    obtain ⟨j, ⟨hnj, rfl⟩ | ⟨hnj, rfl⟩⟩ := hadj
    · have hij : i ≠ j := fun h => hniy (h ▸ Finset.mem_insert_self _ _)
      have hface := edgeCount_sortCoord_eq_face hij (by rw [hsort]; exact heq j) hnix hnj
      have hfx := (hfiber x hnix).2.1.mp ⟨hxA', hnixA'⟩
      have hfy := (hfiber (insert j x) hniy).2.1.mp ⟨hyA', hniyA'⟩
      unfold ind at hface
      rcases hfx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hfy with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        simp [h1, h2, h3, h4] at hface ⊢
    · have hij : i ≠ j := fun h => hnix (h ▸ Finset.mem_insert_self _ _)
      have hface := edgeCount_sortCoord_eq_face hij (by rw [hsort]; exact heq j) hniy hnj
      have hfx := (hfiber (insert j y) hnix).2.1.mp ⟨hxA', hnixA'⟩
      have hfy := (hfiber y hniy).2.1.mp ⟨hyA', hniyA'⟩
      unfold ind at hface
      rcases hfx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hfy with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        simp [h1, h2, h3, h4] at hface ⊢

  have hreach_move : ∀ {P : W n → Prop},
      (∀ z, P z → i ∉ z ∧ z ∈ A' ∧ insert i z ∉ A') →
      ∀ {x y : W n}, AdjReach P x y → (x ∈ A ↔ y ∈ A) := by
    intro P hP x y hr
    induction hr with
    | refl _ => rfl
    | @step x y _ hx hadj hrest ih =>
      have ⟨h1, h2, h3⟩ := hP x hx
      have hy : P y := by cases hrest <;> assumption
      have ⟨h4, h5, h6⟩ := hP y hy
      exact (hadj_move x y h1 h2 h3 h4 h5 h6 hadj).trans ih

  let att (u : Fin (q + 1)) (hu : u ≠ r) : W n := (T'.hattach u hu).choose
  have hatt_mem : ∀ (u : Fin (q + 1)) (hu : u ≠ r),
      att u hu ∈ T'.piece u ∧ att u hu ∈ T'.piece (T'.par u) :=
    fun u hu => Finset.mem_inter.mp (T'.hattach u hu).choose_spec

  have hsing : ∀ (u : Fin (q + 1)) (hu : u ≠ r) (x : W n),
      x ∈ T'.piece u → x ≠ att u hu → i ∉ x ∧ x ∈ A' ∧ insert i x ∉ A' := by
    intro u hu x hx hxa
    have hxA' : x ∈ A' := by rw [T'.hunion]; exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, hx⟩
    have hnix : i ∉ x := by
      intro hix
      have hx_er : x.erase i ∈ A' := by
        have h := (hfiber (x.erase i) (Finset.notMem_erase i x)).2.2.2
        rw [Finset.insert_erase hix] at h; exact h hxA'
      have hne : x.erase i ≠ x := fun h => Finset.notMem_erase i x (h.symm ▸ hix)
      exact hne (T'.singleton_fiber_outside_root hi hu (hatt_mem u hu).1 (hatt_mem u hu).2 hx hxa
        (x.erase i) hx_er (fun k hki => by simp [hki]))
    have hni_ins : insert i x ∉ A' := by
      intro hins
      have hne : insert i x ≠ x := fun h => hnix (h ▸ Finset.mem_insert_self _ _)
      exact hne (T'.singleton_fiber_outside_root hi hu (hatt_mem u hu).1 (hatt_mem u hu).2 hx hxa
        (insert i x) hins (fun k hki => by simp [hki]))
    exact ⟨hnix, hxA', hni_ins⟩

  have hpiece_ni : ∀ (u : Fin (q + 1)) (hu : u ≠ r) (x : W n), x ∈ T'.piece u → i ∉ x := by
    intro u hu x hx
    obtain ⟨y, hy, hya, _⟩ := (T'.piece_two_connected u (hatt_mem u hu).1).1
    have hniy := (hsing u hu y hy hya).1
    have hni_d : i ∉ T'.dirSet u := Finset.disjoint_right.mp (T'.dirSet_disj hu) hi
    exact fun hix => hniy ((T'.piece_const_outside u hx hy hni_d).mp hix)

  let repPt (u : Fin (q + 1)) (hu : u ≠ r) : W n :=
    (T'.piece_two_connected u (hatt_mem u hu).1).1.choose
  have hrep_spec : ∀ (u : Fin (q + 1)) (hu : u ≠ r),
      repPt u hu ∈ T'.piece u ∧ repPt u hu ≠ att u hu ∧ CubeAdj (att u hu) (repPt u hu) :=
    fun u hu => (T'.piece_two_connected u (hatt_mem u hu).1).1.choose_spec
  let flipBit (u : Fin (q + 1)) : Bool :=
    if hu : u = r then false else decide (repPt u hu ∉ A)
  have hflip_spec : ∀ (u : Fin (q + 1)) (hu : u ≠ r) (x : W n),
      x ∈ T'.piece u → x ≠ att u hu →
      (flipBit u = false → x ∈ A) ∧ (flipBit u = true → insert i x ∈ A) := by
    intro u hu x hx hxa
    have hreach := (T'.piece_two_connected u (hatt_mem u hu).1).2
      x (repPt u hu) hx hxa (hrep_spec u hu).1 (hrep_spec u hu).2.1
    have hiff : x ∈ A ↔ repPt u hu ∈ A :=
      hreach_move (fun z ⟨hz1, hz2⟩ => hsing u hu z hz1 hz2) hreach
    have hxs := hsing u hu x hx hxa
    have hxf := (hfiber x hxs.1).2.1.mp ⟨hxs.2.1, hxs.2.2⟩
    constructor
    · intro hf
      have : repPt u hu ∈ A := by
        simp [flipBit, hu] at hf; exact hf
      exact hiff.mpr this
    · intro ht
      have : repPt u hu ∉ A := by
        simp [flipBit, hu] at ht; exact ht
      have hnx : x ∉ A := fun h => this (hiff.mp h)
      rcases hxf with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1 hnx
      · exact h2

  let liftPt (b : Bool) (x : W n) : W n := if b then insert i x else x

  have hex_anc : ∀ (u : Fin (q + 1)) (hu : u ≠ r),
      ∃ w : Fin (q + 1), T'.dep w < T'.dep u ∧ att u hu ∈ T'.piece w ∧
        (∀ hw : w ≠ r, att u hu ≠ att w hw) := by
    intro u hu
    suffices ∀ d : Nat, ∀ w : Fin (q + 1), T'.dep w ≤ d → T'.dep w < T'.dep u →
        att u hu ∈ T'.piece w →
        ∃ w' : Fin (q + 1), T'.dep w' < T'.dep u ∧ att u hu ∈ T'.piece w' ∧
          (∀ hw' : w' ≠ r, att u hu ≠ att w' hw') from
      this (T'.dep (T'.par u)) (T'.par u) le_rfl (by have := T'.hdep_step u hu; omega) (hatt_mem u hu).2
    intro d
    induction d with
    | zero =>
      intro w hd hlt hmem
      have hwr : w = r := (T'.dep_eq_zero_iff w).mp (Nat.le_zero.mp hd)
      exact ⟨w, hlt, hmem, fun hw => absurd hwr hw⟩
    | succ d ih =>
      intro w hd hlt hmem
      by_cases hwr : w = r
      · exact ⟨w, hlt, hmem, fun hw => absurd hwr hw⟩
      · by_cases heq_a : att u hu = att w hwr
        · have hdp : T'.dep (T'.par w) ≤ d := by have := T'.hdep_step w hwr; omega
          have hlt' : T'.dep (T'.par w) < T'.dep u := by have := T'.hdep_step w hwr; omega
          exact ih (T'.par w) hdp hlt' (heq_a ▸ (hatt_mem w hwr).2)
        · exact ⟨w, hlt, hmem, fun _ => heq_a⟩
  let newPar (u : Fin (q + 1)) : Fin (q + 1) :=
    if hu : u = r then r else (hex_anc u hu).choose
  have hnewPar_lt : ∀ u : Fin (q + 1), u ≠ r → T'.dep (newPar u) < T'.dep u := by
    intro u hu; simp [newPar, hu]; exact (hex_anc u hu).choose_spec.1
  have hnewPar_mem : ∀ (u : Fin (q + 1)) (hu : u ≠ r), att u hu ∈ T'.piece (newPar u) := by
    intro u hu; simp [newPar, hu]; exact (hex_anc u hu).choose_spec.2.1
  have hnewPar_ne : ∀ (u : Fin (q + 1)) (hu : u ≠ r) (hw : newPar u ≠ r),
      att u hu ≠ att (newPar u) hw := by
    intro u hu hw; simp only [newPar, hu, ↓reduceDIte] at hw ⊢
    exact (hex_anc u hu).choose_spec.2.2 hw

  have hflip_eq_par : ∀ (u : Fin (q + 1)) (hu : u ≠ r), newPar u ≠ r →
      flipBit u = flipBit (newPar u) := by
    intro u hu hw
    have ha_in := hnewPar_mem u hu
    have ha_ne := hnewPar_ne u hu hw
    have has := hsing (newPar u) hw (att u hu) ha_in ha_ne
    have hys := hsing u hu (repPt u hu) (hrep_spec u hu).1 (hrep_spec u hu).2.1
    have hiff := hadj_move (att u hu) (repPt u hu) has.1 has.2.1 has.2.2 hys.1 hys.2.1 hys.2.2 (hrep_spec u hu).2.2
    have hreach := (T'.piece_two_connected (newPar u) (hatt_mem (newPar u) hw).1).2
      (att u hu) (repPt (newPar u) hw) ha_in ha_ne (hrep_spec (newPar u) hw).1 (hrep_spec (newPar u) hw).2.1
    have hiff2 := hreach_move (fun z ⟨hz1, hz2⟩ => hsing (newPar u) hw z hz1 hz2) hreach
    have htot : repPt u hu ∈ A ↔ repPt (newPar u) hw ∈ A := hiff.symm.trans hiff2
    simp [flipBit, hu, hw, htot]

  have hatt_rt_in_A : ∀ (u : Fin (q + 1)) (hu : u ≠ r), newPar u = r →
      liftPt (flipBit u) (att u hu) ∈ A := by
    intro u hu hpr
    have ha_r : att u hu ∈ T'.piece r := by have h := hnewPar_mem u hu; rw [hpr] at h; exact h
    have hnia : i ∉ att u hu := hpiece_ni u hu (att u hu) (hatt_mem u hu).1
    have ha_A' : att u hu ∈ A' := by rw [T'.hunion]; exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, ha_r⟩
    by_cases hfull : insert i (att u hu) ∈ A'
    · have ⟨h1, h2⟩ := (hfiber (att u hu) hnia).1.mp ⟨ha_A', hfull⟩
      unfold liftPt; cases flipBit u <;> simp [h1, h2]
    ·
      have hys := hsing u hu (repPt u hu) (hrep_spec u hu).1 (hrep_spec u hu).2.1
      have hiff := hadj_move (att u hu) (repPt u hu) hnia ha_A' hfull hys.1 hys.2.1 hys.2.2 (hrep_spec u hu).2.2
      have haf := (hfiber (att u hu) hnia).2.1.mp ⟨ha_A', hfull⟩
      unfold liftPt
      cases hfb : flipBit u
      · have hrepA : repPt u hu ∈ A := by simp [flipBit, hu] at hfb; exact hfb
        exact hiff.mpr hrepA
      · have hrepnA : repPt u hu ∉ A := by simp [flipBit, hu] at hfb; exact hfb
        have hanA : att u hu ∉ A := fun h => hrepnA (hiff.mp h)
        rcases haf with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1 hanA
        · exact h2

  let newBase : W n := liftPt (flipBit 0) T'.base
  let newHoles : Finset (W n) :=
    if r = 0 then cube T'.base T'.axes \ A
    else T'.holes.image (liftPt (flipBit 0))
  let newRoots : Fin q → W n := fun j => liftPt (flipBit j.succ) (T'.roots j)
  let newPiece : Fin (q + 1) → Finset (W n) :=
    Fin.cases (cube newBase T'.axes \ newHoles) (fun j => cube (newRoots j) (T'.dirs j))

  have hlift_cube : ∀ (b : Bool) (rt ds : W n), i ∉ ds → (∀ x ∈ cube rt ds, i ∉ x) →
      cube (liftPt b rt) ds = (cube rt ds).image (liftPt b) := by
    intro b rt ds hni hall
    ext x
    simp only [mem_cube, Finset.mem_image]
    constructor
    · intro hx
      refine ⟨x.erase i, ?_, ?_⟩
      · intro k hk
        by_cases hki : k = i
        · rw [hki]
          have hni_rt : i ∉ rt := hall rt (root_mem_cube rt ds)
          simp [hni_rt]
        · have := hx k hk
          simp only [Finset.mem_erase, ne_eq, hki, not_false_eq_true, true_and]
          unfold liftPt at this; cases b <;> simp [hki] at this ⊢ <;> exact this
      · have hxi : i ∈ x ↔ b = true := by
          have := hx i hni
          have hni_rt : i ∉ rt := hall rt (root_mem_cube rt ds)
          unfold liftPt at this; cases b <;> simp [hni_rt] at this ⊢ <;> exact this
        unfold liftPt; cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hnix : i ∉ x := by simp at hxi; exact hxi
          exact Finset.erase_eq_of_notMem hnix
        · simp only [↓reduceIte]
          have hix : i ∈ x := by simp at hxi; exact hxi
          exact Finset.insert_erase hix
    · rintro ⟨y, hy, rfl⟩ k hk
      unfold liftPt; cases b
      · exact hy k hk
      · by_cases hki : k = i
        · subst hki; simp
        · simp [hki, hy k hk]
  have hnewPiece_ne : ∀ (u : Fin (q + 1)) (hu : u ≠ r),
      newPiece u = (T'.piece u).image (liftPt (flipBit u)) := by
    intro u hu
    have hni_u : i ∉ T'.dirSet u := Finset.disjoint_right.mp (T'.dirSet_disj hu) hi
    rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨j, rfl⟩
    · have hr0 : r ≠ 0 := hu.symm
      change cube (liftPt (flipBit 0) T'.base) T'.axes \ (if r = 0 then _ else _) =
        (cube T'.base T'.axes \ T'.holes).image (liftPt (flipBit 0))
      simp only [hr0, ↓reduceIte]
      have hni_base : i ∉ T'.base := by
        obtain ⟨x0, hx0⟩ := T'.piece_nonempty 0
        have h1 := hpiece_ni 0 hu x0 hx0
        have h2 := mem_cube.mp (Finset.mem_sdiff.mp hx0).1 i hni_u
        tauto
      have hall_q : ∀ x ∈ cube T'.base T'.axes, i ∉ x := fun x hx =>
        fun h => hni_base ((mem_cube.mp hx i hni_u).mp h)
      rw [hlift_cube (flipBit 0) T'.base T'.axes hni_u hall_q]
      have hinj : Set.InjOn (liftPt (flipBit 0)) (cube T'.base T'.axes) := by
        intro x hx y hy hxy
        unfold liftPt at hxy; cases hfb : flipBit 0 <;> simp only [hfb, Bool.false_eq_true, ↓reduceIte] at hxy
        · exact hxy
        · have h1 := hall_q x hx; have h2 := hall_q y hy
          rw [← Finset.erase_insert h1, ← Finset.erase_insert h2, hxy]
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hnh⟩
        exact ⟨x, ⟨hx, fun hxH => hnh ⟨x, hxH, rfl⟩⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hxH⟩, rfl⟩
        refine ⟨⟨x, hx, rfl⟩, ?_⟩
        rintro ⟨y, hyH, heq⟩
        have : y = x := hinj (T'.hholes_sub hyH) hx heq
        exact hxH (this ▸ hyH)
    · change cube (liftPt (flipBit j.succ) (T'.roots j)) (T'.dirs j) =
        (cube (T'.roots j) (T'.dirs j)).image (liftPt (flipBit j.succ))
      exact hlift_cube (flipBit j.succ) (T'.roots j) (T'.dirs j) hni_u (hpiece_ni j.succ hu)

  have hnewPiece_r : newPiece r = if r = 0 then cube T'.base T'.axes ∩ A else T'.piece r := by
    rcases Fin.eq_zero_or_eq_succ r with hr0 | ⟨j, hrj⟩
    · simp only [hr0, ↓reduceIte]
      have hfb0 : flipBit 0 = false := by simp [flipBit, hr0]
      have hnb : newBase = T'.base := by simp [newBase, hfb0, liftPt]
      have hnh : newHoles = cube T'.base T'.axes \ A := by simp [newHoles, hr0]
      change cube newBase T'.axes \ newHoles = cube T'.base T'.axes ∩ A
      rw [hnb, hnh]
      ext x; simp
    · have hne : r ≠ 0 := by rw [hrj]; exact Fin.succ_ne_zero j
      simp only [hne, ↓reduceIte]
      rw [T'.piece_succ_eq hrj]
      have hfb : flipBit r = false := by simp [flipBit]
      have : newPiece r = cube (newRoots j) (T'.dirs j) := by
        have h := congrArg newPiece hrj; rw [h]; rfl
      rw [this]; dsimp only [newRoots]; rw [← hrj, hfb]; rfl

  have hnewPiece_r_sub : newPiece r ⊆ A := by
    rw [hnewPiece_r]
    split_ifs with hr0
    · exact Finset.inter_subset_right
    · intro x hx
      rcases Fin.eq_zero_or_eq_succ r with h0 | ⟨j, hrj⟩
      · exact absurd h0 hr0
      · have hxA' : x ∈ A' := by rw [T'.hunion]; exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hx⟩
        have hx_cube : x ∈ cube (T'.roots j) (T'.dirs j) := (T'.piece_succ_eq hrj) ▸ hx
        have hi_dir : i ∈ T'.dirs j := (T'.dirSet_succ_eq hrj) ▸ hi
        have hfl : (if i ∈ x then x.erase i else insert i x) ∈ T'.piece r := by
          rw [T'.piece_succ_eq hrj]; exact cube_flip_mem hx_cube hi_dir
        have hflA' : (if i ∈ x then x.erase i else insert i x) ∈ A' := by
          rw [T'.hunion]; exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hfl⟩
        by_cases hix : i ∈ x
        · simp only [hix, ↓reduceIte] at hflA'
          have h := (hfiber (x.erase i) (Finset.notMem_erase i x)).1.mp ⟨hflA', by rwa [Finset.insert_erase hix]⟩
          rw [Finset.insert_erase hix] at h; exact h.2
        · simp only [hix, ↓reduceIte] at hflA'
          exact ((hfiber x hix).1.mp ⟨hxA', hflA'⟩).1

  have hnewAttach : ∀ (u : Fin (q + 1)) (hu : u ≠ r),
      liftPt (flipBit u) (att u hu) ∈ newPiece u ∩ newPiece (newPar u) := by
    intro u hu
    rw [Finset.mem_inter]
    constructor
    · rw [hnewPiece_ne u hu]
      exact Finset.mem_image_of_mem _ (hatt_mem u hu).1
    · by_cases hpr : newPar u = r
      · rw [hpr, hnewPiece_r]
        have ha_r : att u hu ∈ T'.piece r := by have h := hnewPar_mem u hu; rw [hpr] at h; exact h
        have ha_A : liftPt (flipBit u) (att u hu) ∈ A := hatt_rt_in_A u hu hpr
        split_ifs with hr0
        · rw [Finset.mem_inter]
          refine ⟨?_, ha_A⟩
          have ha_Q : att u hu ∈ cube T'.base T'.axes :=
            (Finset.mem_sdiff.mp ((T'.piece_zero_eq hr0) ▸ ha_r)).1
          have hi_ax : i ∈ T'.axes := (T'.dirSet_zero_eq hr0) ▸ hi
          unfold liftPt; cases flipBit u
          · exact ha_Q
          · have hnia := hpiece_ni u hu (att u hu) (hatt_mem u hu).1
            have := cube_flip_mem ha_Q hi_ax; simpa [hnia] using this
        · rcases Fin.eq_zero_or_eq_succ r with h0 | ⟨j, hrj⟩
          · exact absurd h0 hr0
          · unfold liftPt; cases flipBit u
            · exact ha_r
            · have hnia := hpiece_ni u hu (att u hu) (hatt_mem u hu).1
              rw [T'.piece_succ_eq hrj] at ha_r ⊢
              have hi_dir : i ∈ T'.dirs j := (T'.dirSet_succ_eq hrj) ▸ hi
              have := cube_flip_mem ha_r hi_dir; simpa [hnia] using this
      · rw [hnewPiece_ne (newPar u) hpr, ← hflip_eq_par u hu hpr]
        exact Finset.mem_image_of_mem _ (hnewPar_mem u hu)

  have hnewPiece_sub : ∀ u : Fin (q + 1), newPiece u ⊆ A := by
    suffices ∀ d : Nat, ∀ u : Fin (q + 1), T'.dep u ≤ d → newPiece u ⊆ A from
      fun u => this (T'.dep u) u le_rfl
    intro d
    induction d with
    | zero =>
      intro u hd
      have hur : u = r := (T'.dep_eq_zero_iff u).mp (Nat.le_zero.mp hd)
      rwa [hur]
    | succ d ih =>
      intro u hd
      by_cases hur : u = r
      · rwa [hur]
      · rw [hnewPiece_ne u hur]
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        by_cases hxa : x = att u hur
        · subst hxa
          have h1 := (Finset.mem_inter.mp (hnewAttach u hur)).2
          have hlt := hnewPar_lt u hur
          exact ih (newPar u) (by omega) h1
        · have ⟨hf, ht⟩ := hflip_spec u hur x hx hxa
          unfold liftPt; cases hfb : flipBit u
          · exact hf hfb
          · exact ht hfb

  have hunion_A : A = Finset.univ.biUnion newPiece := by
    apply Finset.Subset.antisymm
    · intro y hyA

      let y0 := y.erase i
      have hy0_ni : i ∉ y0 := Finset.notMem_erase i y
      have hy0_A' : y0 ∈ A' := by
        have h := (hfiber y0 hy0_ni).2.2.1
        by_contra hny0
        have hny1 : insert i y0 ∉ A' := fun h1 => hny0 ((hfiber y0 hy0_ni).2.2.2 h1)
        have ⟨h1, h2⟩ := h.mp ⟨hny0, hny1⟩
        by_cases hiy : i ∈ y
        · exact h2 (by dsimp only [y0]; rwa [Finset.insert_erase hiy])
        · exact h1 (by dsimp only [y0]; rwa [Finset.erase_eq_of_notMem hiy])

      have hex_u : ∃ u : Fin (q + 1), y0 ∈ T'.piece u := by
        rw [T'.hunion] at hy0_A'
        obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hy0_A'
        exact ⟨u, hu⟩
      let U := Finset.univ.filter (fun u : Fin (q + 1) => y0 ∈ T'.piece u)
      have hUne : U.Nonempty := by obtain ⟨u, hu⟩ := hex_u; exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
      obtain ⟨u, huU, hmin⟩ := Finset.exists_min_image U T'.dep hUne
      have hy0_u : y0 ∈ T'.piece u := (Finset.mem_filter.mp huU).2
      refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, ?_⟩
      by_cases hur : u = r
      · rw [hur] at hy0_u ⊢
        rw [hnewPiece_r]
        split_ifs with hr0
        · rw [Finset.mem_inter]; refine ⟨?_, hyA⟩
          have hy0_Q : y0 ∈ cube T'.base T'.axes :=
            (Finset.mem_sdiff.mp ((T'.piece_zero_eq hr0) ▸ hy0_u)).1
          have hi_ax : i ∈ T'.axes := (T'.dirSet_zero_eq hr0) ▸ hi
          by_cases hiy : i ∈ y
          · have := cube_flip_mem hy0_Q hi_ax
            simp only [hy0_ni, ↓reduceIte, y0, Finset.insert_erase hiy] at this; exact this
          · dsimp only [y0] at hy0_Q; rwa [Finset.erase_eq_of_notMem hiy] at hy0_Q
        · rcases Fin.eq_zero_or_eq_succ r with h0 | ⟨j, hrj⟩
          · exact absurd h0 hr0
          · rw [T'.piece_succ_eq hrj] at hy0_u ⊢
            have hi_dir : i ∈ T'.dirs j := (T'.dirSet_succ_eq hrj) ▸ hi
            by_cases hiy : i ∈ y
            · have := cube_flip_mem hy0_u hi_dir
              simp only [hy0_ni, ↓reduceIte, y0, Finset.insert_erase hiy] at this; exact this
            · dsimp only [y0] at hy0_u; rwa [Finset.erase_eq_of_notMem hiy] at hy0_u
      ·
        have hne_att : y0 ≠ att u hur := by
          intro heq
          have hp_in : T'.par u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ (hatt_mem u hur).2⟩
          have hle := hmin (T'.par u) hp_in
          have hst := T'.hdep_step u hur
          omega
        have hys := hsing u hur y0 hy0_u hne_att
        have hy_eq : y = liftPt (flipBit u) y0 := by
          have ⟨hf, ht⟩ := hflip_spec u hur y0 hy0_u hne_att
          have hyf := (hfiber y0 hy0_ni).2.1.mp ⟨hys.2.1, hys.2.2⟩
          unfold liftPt
          cases hfb : flipBit u
          · have h0A := hf hfb
            have h1nA : insert i y0 ∉ A := by rcases hyf with ⟨_, h⟩ | ⟨h, _⟩; exact h; exact absurd h0A h
            by_cases hiy : i ∈ y
            · exfalso; exact h1nA (by dsimp only [y0]; rwa [Finset.insert_erase hiy])
            · exact (Finset.erase_eq_of_notMem hiy).symm
          · have h1A := ht hfb
            have h0nA : y0 ∉ A := by rcases hyf with ⟨_, h⟩ | ⟨h, _⟩; exact absurd h1A h; exact h
            by_cases hiy : i ∈ y
            · exact (Finset.insert_erase hiy).symm
            · exfalso; exact h0nA (by dsimp only [y0]; rwa [Finset.erase_eq_of_notMem hiy])
        rw [hnewPiece_ne u hur, hy_eq]
        exact Finset.mem_image_of_mem _ hy0_u
    · exact Finset.biUnion_subset.mpr (fun u _ => hnewPiece_sub u)

  have hholes_sub' : newHoles ⊆ cube newBase T'.axes := by
    unfold newHoles newBase
    split_ifs with hr0
    · have hfb0 : flipBit 0 = false := by simp [flipBit, hr0]
      rw [hfb0]; simp only [liftPt, Bool.false_eq_true, ↓reduceIte]; exact Finset.sdiff_subset
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      have hni_ax : i ∉ T'.axes := Finset.disjoint_right.mp (T'.dirSet_disj (Ne.symm hr0)) hi
      have hni_base : i ∉ T'.base := by
        obtain ⟨x0, hx0⟩ := T'.piece_nonempty 0
        have h1 := hpiece_ni 0 (Ne.symm hr0) x0 hx0
        have h2 := mem_cube.mp (Finset.mem_sdiff.mp hx0).1 i hni_ax
        tauto
      have hall_q : ∀ y ∈ cube T'.base T'.axes, i ∉ y := fun y hy =>
        fun h => hni_base ((mem_cube.mp hy i hni_ax).mp h)
      rw [hlift_cube (flipBit 0) T'.base T'.axes hni_ax hall_q]
      exact Finset.mem_image_of_mem _ (T'.hholes_sub hx)
  have hholes_card' : newHoles.card = 5 := by
    unfold newHoles
    split_ifs with hr0
    ·
      have hi_ax : i ∈ T'.axes := by rw [← T'.dirSet_zero_eq hr0]; exact hi
      have hQ_card : (cube T'.base T'.axes ∩ A).card = (cube T'.base T'.axes ∩ A').card := by
        let Q := cube T'.base T'.axes
        let Q0 := Q.filter (fun u => i ∉ u)
        have hcnt : ∀ (X : Finset (W n)), (Q ∩ X).card =
            ∑ u ∈ Q0, (ind X u + ind X (insert i u)) := by
          intro X
          have h1 : (Q ∩ X).card = ∑ u ∈ Q, ind X u := by
            symm; unfold ind; rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            refine congrArg Finset.card ?_; ext x; simp
          rw [h1]
          have hpart : ∑ u ∈ Q, ind X u = (∑ u ∈ Q0, ind X u) + (∑ u ∈ Q.filter (fun u => i ∈ u), ind X u) := by
            rw [← Finset.sum_filter_add_sum_filter_not Q (fun u => i ∉ u) (ind X)]
            congr 2; ext u; simp
          have hbij : ∑ u ∈ Q.filter (fun u => i ∈ u), ind X u = ∑ u ∈ Q0, ind X (insert i u) := by
            refine Finset.sum_nbij (fun u => u.erase i) ?_ ?_ ?_ ?_
            · intro u hu
              have ⟨huQ, hui⟩ := Finset.mem_filter.mp hu
              have herQ : u.erase i ∈ Q := by have := cube_flip_mem huQ hi_ax; simpa [hui] using this
              simp [Q0, herQ]
            · intro u hu v hv h; dsimp only at h
              have hui := (Finset.mem_filter.mp hu).2
              have hvi := (Finset.mem_filter.mp hv).2
              rw [← Finset.insert_erase hui, ← Finset.insert_erase hvi, h]
            · intro u hu
              have ⟨huQ, hni⟩ := Finset.mem_filter.mp hu
              have hinsQ : insert i u ∈ Q := by have := cube_flip_mem huQ hi_ax; simpa [hni] using this
              exact ⟨insert i u, Finset.mem_filter.mpr ⟨hinsQ, Finset.mem_insert_self _ _⟩, Finset.erase_insert hni⟩
            · intro u hu; rw [Finset.insert_erase (Finset.mem_filter.mp hu).2]
          rw [hpart, hbij, ← Finset.sum_add_distrib]
        rw [hcnt A, hcnt A']
        apply Finset.sum_congr rfl
        intro u hu
        have hni : i ∉ u := (Finset.mem_filter.mp hu).2
        have h0 := congrFun hsort u
        have h1 := congrFun hsort (insert i u)
        rw [sortCoord_notMem i (ind A) hni] at h0
        rw [sortCoord_insert i (ind A) hni] at h1
        rw [← h0, ← h1]; omega
      have hQ_A' : cube T'.base T'.axes ∩ A' = cube T'.base T'.axes \ T'.holes := by
        ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro ⟨hxQ, hxA'⟩
          refine ⟨hxQ, fun hxH => ?_⟩
          rw [T'.hunion] at hxA'
          obtain ⟨u, _, hxu⟩ := Finset.mem_biUnion.mp hxA'
          have hxr : x ∈ T'.piece r := by
            suffices ∀ d : Nat, ∀ w : Fin (q + 1), T'.dep w ≤ d → x ∈ T'.piece w → x ∈ T'.piece r from
              this (T'.dep u) u le_rfl hxu
            intro d; induction d with
            | zero =>
              intro w hd hxw
              have hwr : w = r := (T'.dep_eq_zero_iff w).mp (Nat.le_zero.mp hd)
              rw [hwr] at hxw; exact hxw
            | succ d ih =>
              intro w hd hxw
              by_cases hwr : w = r
              · rw [hwr] at hxw; exact hxw
              · have ⟨h1, h2⟩ := T'.coord_iso hwr (hatt_mem w hwr).1 (hatt_mem w hwr).2
                have hxa : x = att w hwr := by
                  ext k
                  by_cases hk : k ∈ (Finset.univ.filter (fun v => T'.inSub w v)).biUnion T'.dirSet
                  · have hnk_ax : k ∉ T'.axes := by
                      obtain ⟨v, hv, hkv⟩ := Finset.mem_biUnion.mp hk
                      have hvr : v ≠ r := fun h => T'.not_inSub_r hwr (h ▸ (Finset.mem_filter.mp hv).2)
                      rw [← T'.dirSet_zero_eq hr0]
                      exact Finset.disjoint_left.mp (T'.dirSet_disj hvr) hkv
                    obtain ⟨x0, hx0⟩ := T'.piece_nonempty r
                    have hx0_Q : x0 ∈ cube T'.base T'.axes :=
                      (Finset.mem_sdiff.mp (by rw [T'.piece_zero_eq hr0] at hx0; exact hx0)).1
                    exact ((mem_cube.mp hxQ k hnk_ax).trans (mem_cube.mp hx0_Q k hnk_ax).symm).trans
                      (h2 r (T'.not_inSub_r hwr) x0 hx0 k hk)
                  · exact h1 w (T'.inSub_refl w) x hxw k hk
                have hdp : T'.dep (T'.par w) ≤ d := by have := T'.hdep_step w hwr; omega
                exact ih (T'.par w) hdp (hxa ▸ (hatt_mem w hwr).2)
          rw [T'.piece_zero_eq hr0] at hxr
          exact (Finset.mem_sdiff.mp hxr).2 hxH
        · rintro ⟨hxQ, hxnH⟩
          refine ⟨hxQ, ?_⟩
          rw [T'.hunion]
          exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hxQ, hxnH⟩⟩
      have hcard_inter : (cube T'.base T'.axes ∩ A).card = 11 := by
        rw [hQ_card, hQ_A', Finset.card_sdiff_of_subset T'.hholes_sub, card_cube, T'.haxes, T'.hholes_card]; decide
      have hsplit := Finset.card_sdiff_add_card_inter (cube T'.base T'.axes) A
      rw [card_cube, T'.haxes, hcard_inter] at hsplit; omega
    ·
      have hni_ax : i ∉ T'.axes := Finset.disjoint_right.mp (T'.dirSet_disj (Ne.symm hr0)) hi
      have hni_base : i ∉ T'.base := by
        obtain ⟨x0, hx0⟩ := T'.piece_nonempty 0
        have h1 := hpiece_ni 0 (Ne.symm hr0) x0 hx0
        have h2 := mem_cube.mp (Finset.mem_sdiff.mp hx0).1 i hni_ax
        tauto
      have hall_q : ∀ y ∈ cube T'.base T'.axes, i ∉ y := fun y hy =>
        fun h => hni_base ((mem_cube.mp hy i hni_ax).mp h)
      have hinj : Set.InjOn (liftPt (flipBit 0)) T'.holes := by
        intro x hx y hy hxy
        unfold liftPt at hxy; cases hfb : flipBit 0 <;> simp only [hfb, Bool.false_eq_true, ↓reduceIte] at hxy
        · exact hxy
        · have h1 := hall_q x (T'.hholes_sub hx); have h2 := hall_q y (T'.hholes_sub hy)
          rw [← Finset.erase_insert h1, ← Finset.erase_insert h2, hxy]
      rw [Finset.card_image_of_injOn hinj, T'.hholes_card]

  have hholes_edges' : ∀ k ∈ T'.axes,
      (newHoles.filter (fun x => k ∉ x ∧ insert k x ∈ newHoles)).card = 1 := by
    intro k hk_ax
    by_cases hr0 : r = 0
    ·
      have hbase_eq : newBase = T'.base := by simp [newBase, hr0, flipBit, liftPt]

      have hret : ((cube newBase T'.axes \ newHoles).filter (fun x => k ∉ x ∧ insert k x ∈ cube newBase T'.axes \ newHoles)).card =
          edgeCount (ind A) k := by
        rw [edgeCount_ind]
        congr 1; ext x
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hx0, hnk, hix0⟩
          have hsub0 : cube newBase T'.axes \ newHoles ⊆ A := hnewPiece_sub 0
          exact ⟨hsub0 hx0, hnk, hsub0 hix0⟩
        · rintro ⟨hxA, hnk, hixA⟩

          have hdep_k : ∀ z ∈ A, (∃ y ∈ A, y ≠ z ∧ ∀ m : Fin n, m ≠ k → (m ∈ z ↔ m ∈ y)) →
              z ∈ newPiece 0 := by
            intro z hz ⟨y, hy, hyz, hag⟩

            let dp := hopDep r newPar T'.dep hnewPar_lt
            have hdp_step : ∀ v : Fin (q + 1), v ≠ r → dp v = dp (newPar v) + 1 :=
              hopDep_step r newPar T'.dep hnewPar_lt
            have hnew_iso : ∀ (u : Fin (q + 1)) (hu : u ≠ r),
                let a0 := liftPt (flipBit u) (att u hu)
                let subD : W n := (Finset.univ.filter (fun v => ∃ m : Nat, newPar^[m] v = u)).biUnion T'.dirSet
                (∀ v, (∃ m : Nat, newPar^[m] v = u) → ∀ p ∈ newPiece v, ∀ m : Fin n, m ∉ subD → (m ∈ p ↔ m ∈ a0)) ∧
                (∀ v, ¬(∃ m : Nat, newPar^[m] v = u) → ∀ p ∈ newPiece v, ∀ m : Fin n, m ∈ subD → (m ∈ p ↔ m ∈ a0)) := by
              intro u hu a0 subD
              have hpc : ∀ v : Fin (q + 1), ∀ p1 ∈ newPiece v, ∀ p2 ∈ newPiece v,
                  ∀ m : Fin n, m ∉ T'.dirSet v → (m ∈ p1 ↔ m ∈ p2) := by
                intro v p1 hp1 p2 hp2 m hm
                rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨j, rfl⟩
                · exact (mem_cube.mp (Finset.mem_sdiff.mp hp1).1 m hm).trans (mem_cube.mp (Finset.mem_sdiff.mp hp2).1 m hm).symm
                · exact (mem_cube.mp hp1 m hm).trans (mem_cube.mp hp2 m hm).symm
              have hnot_r : ∀ w, (∃ m : Nat, newPar^[m] w = u) → w ≠ r := by
                intro w ⟨m, hm⟩ hwr; rw [hwr] at hm
                have hfix : ∀ t : Nat, newPar^[t] r = r := by
                  intro t; induction t with
                  | zero => rfl
                  | succ t iht => rw [Function.iterate_succ_apply]; simp [newPar, iht]
                rw [hfix m] at hm; exact hu hm.symm
              constructor
              · suffices ∀ d : Nat, ∀ v, dp v ≤ d → (∃ m, newPar^[m] v = u) →
                    ∀ p ∈ newPiece v, ∀ m, m ∉ subD → (m ∈ p ↔ m ∈ a0) from
                  fun v hv => this (dp v) v le_rfl hv
                intro d; induction d with
                | zero =>
                  intro v hd hv
                  have hvr : v = r := by
                    by_contra hne; have := hdp_step v hne; omega
                  exact absurd hvr (hnot_r v hv)
                | succ d ih =>
                  intro v hd hv p hp m hm
                  by_cases hvu : v = u
                  · subst hvu
                    have ha0_u : a0 ∈ newPiece v := (Finset.mem_inter.mp (hnewAttach v hu)).1
                    have hnm : m ∉ T'.dirSet v := fun h => hm (Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, rfl⟩⟩, h⟩)
                    exact hpc v p hp a0 ha0_u m hnm
                  · have hvr : v ≠ r := hnot_r v hv
                    obtain ⟨t, ht⟩ := hv
                    have hpv : ∃ t', newPar^[t'] (newPar v) = u := by
                      cases t with
                      | zero => exact absurd ht hvu
                      | succ t' => exact ⟨t', by rw [Function.iterate_succ_apply] at ht; exact ht⟩
                    have hdp : dp (newPar v) ≤ d := by have := hdp_step v hvr; omega
                    have ha_v := Finset.mem_inter.mp (hnewAttach v hvr)
                    have hnm : m ∉ T'.dirSet v := fun h => hm (Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t, ht⟩⟩, h⟩)
                    exact (hpc v p hp _ ha_v.1 m hnm).trans (ih (newPar v) hdp hpv _ ha_v.2 m hm)
              · have hr_ne : (newPiece r).Nonempty := by
                  have hpr : newPiece r = cube T'.base T'.axes ∩ A := by
                    rw [hnewPiece_r]; simp only [hr0, ↓reduceIte]
                  rw [hpr]
                  have : (cube T'.base T'.axes ∩ A).card = 11 := by
                    have hsp := Finset.card_sdiff_add_card_inter (cube T'.base T'.axes) A
                    have hc5 : (cube T'.base T'.axes \ A).card = 5 := by simpa [newHoles, hr0] using hholes_card'
                    rw [card_cube, T'.haxes, hc5] at hsp; omega
                  exact Finset.card_pos.mp (by omega)
                obtain ⟨xr, hxr⟩ := hr_ne
                have hagr : ∀ d : Nat, ∀ v, dp v ≤ d → ¬(∃ m, newPar^[m] v = u) →
                    ∀ p ∈ newPiece v, ∀ m, m ∈ subD → (m ∈ p ↔ m ∈ xr) := by
                  intro d; induction d with
                  | zero =>
                    intro v hd _ p hp m hm
                    have hvr : v = r := by
                      by_contra hne; have := hdp_step v hne; omega
                    rw [hvr] at hp
                    have hnm : m ∉ T'.dirSet r := by
                      obtain ⟨w, hw, hmw⟩ := Finset.mem_biUnion.mp hm
                      exact Finset.disjoint_left.mp (T'.dirSet_disj (hnot_r w (Finset.mem_filter.mp hw).2)) hmw
                    exact hpc r p hp xr hxr m hnm
                  | succ d ih =>
                    intro v hd hv p hp m hm
                    by_cases hvr : v = r
                    · rw [hvr] at hp
                      have hnm : m ∉ T'.dirSet r := by
                        obtain ⟨w, hw, hmw⟩ := Finset.mem_biUnion.mp hm
                        exact Finset.disjoint_left.mp (T'.dirSet_disj (hnot_r w (Finset.mem_filter.mp hw).2)) hmw
                      exact hpc r p hp xr hxr m hnm
                    · have hpv : ¬(∃ t, newPar^[t] (newPar v) = u) := fun ⟨t, ht⟩ =>
                        hv ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩
                      have hdp : dp (newPar v) ≤ d := by have := hdp_step v hvr; omega
                      have ha_v := Finset.mem_inter.mp (hnewAttach v hvr)
                      have hnm : m ∉ T'.dirSet v := by
                        obtain ⟨w, hw, hmw⟩ := Finset.mem_biUnion.mp hm
                        have hne : w ≠ v := fun h => hv (h ▸ (Finset.mem_filter.mp hw).2)
                        exact Finset.disjoint_left.mp (T'.dirSet_disj hne) hmw
                      exact (hpc v p hp _ ha_v.1 m hnm).trans (ih (newPar v) hdp hpv _ ha_v.2 m hm)
                have hpu_out : ¬(∃ t, newPar^[t] (newPar u) = u) := by
                  rintro ⟨t, ht⟩
                  have hlt_iter : ∀ m : Nat, ∀ x : Fin (q + 1), T'.dep (newPar^[m] x) ≤ T'.dep x := by
                    intro m; induction m with
                    | zero => intro x; exact le_rfl
                    | succ m ihm =>
                      intro x; rw [Function.iterate_succ_apply]
                      by_cases hxr : x = r
                      · rw [hxr]; simp only [newPar, ↓reduceDIte]; exact ihm r
                      · exact (ihm (newPar x)).trans (le_of_lt (hnewPar_lt x hxr))
                  have := hlt_iter t (newPar u)
                  rw [ht] at this
                  have := hnewPar_lt u hu; omega
                intro v hv p hp m hm
                exact (hagr (dp v) v le_rfl hv p hp m hm).trans
                  (hagr (dp (newPar u)) (newPar u) le_rfl hpu_out a0 (Finset.mem_inter.mp (hnewAttach u hu)).2 m hm).symm

            suffices ∀ d : Nat, ∀ u, dp u ≤ d → z ∈ newPiece u → z ∈ newPiece r by
              rw [hunion_A] at hz
              obtain ⟨u, _, hzu⟩ := Finset.mem_biUnion.mp hz
              have hpr0 : newPiece 0 = newPiece r := congrArg newPiece hr0.symm
              rw [hpr0]; exact this (dp u) u le_rfl hzu
            intro d; induction d with
            | zero =>
              intro u hd hzu
              have hur : u = r := by
                by_contra hne; have := hdp_step u hne; omega
              rw [hur] at hzu; exact hzu
            | succ d ih =>
              intro u hd hzu
              by_cases hur : u = r
              · rw [hur] at hzu; exact hzu
              · have ⟨h1, h2⟩ := hnew_iso u hur
                let a0 := liftPt (flipBit u) (att u hur)
                by_cases hza : z = a0
                · have hdp : dp (newPar u) ≤ d := by have := hdp_step u hur; omega
                  exact ih (newPar u) hdp (hza ▸ (Finset.mem_inter.mp (hnewAttach u hur)).2)
                · exfalso
                  rw [hunion_A] at hy
                  obtain ⟨v, _, hyv⟩ := Finset.mem_biUnion.mp hy
                  let subD : W n := (Finset.univ.filter (fun w => ∃ m, newPar^[m] w = u)).biUnion T'.dirSet
                  have hnk_sub : k ∉ subD := by
                    intro h; obtain ⟨w, hw, hkw⟩ := Finset.mem_biUnion.mp h
                    have hw_ne : w ≠ r := by
                      intro hwr
                      obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hw).2
                      rw [hwr] at ht
                      have hfix : ∀ s, newPar^[s] r = r := by
                        intro s; induction s with
                        | zero => rfl
                        | succ s ihs => rw [Function.iterate_succ_apply]; simp [newPar, ihs]
                      rw [hfix t] at ht; exact hur ht.symm
                    have hk_r : k ∈ T'.dirSet r := by rw [T'.dirSet_zero_eq hr0]; exact hk_ax
                    exact Finset.disjoint_left.mp (T'.dirSet_disj hw_ne) hkw hk_r
                  by_cases hv : ∃ m, newPar^[m] v = u
                  · apply hyz; ext m
                    by_cases hmk : m = k
                    · subst hmk; exact (h1 v hv y hyv m hnk_sub).trans (h1 u ⟨0, rfl⟩ z hzu m hnk_sub).symm
                    · exact (hag m hmk).symm
                  · apply hza; ext m
                    by_cases hm : m ∈ subD
                    · have hmk : m ≠ k := fun h => hnk_sub (h ▸ hm)
                      exact (hag m hmk).trans (h2 v hv y hyv m hm)
                    · exact h1 u ⟨0, rfl⟩ z hzu m hm
          refine ⟨hdep_k x hxA ⟨insert k x, hixA, fun h => hnk (h ▸ Finset.mem_insert_self _ _), fun m hm => by simp [hm]⟩,
            hnk,
            hdep_k (insert k x) hixA ⟨x, hxA, fun h => hnk (h.symm ▸ Finset.mem_insert_self _ _), fun m hm => by simp [hm]⟩⟩
      have he_A : edgeCount (ind A) k = 4 := by
        rw [heq k, edgeCount_ind]
        have h4 := four_cube_retained_edges T'.haxes T'.hholes_sub T'.hholes_card hk_ax
        rw [T'.hholes_edges k hk_ax] at h4
        have hsub : ((cube T'.base T'.axes \ T'.holes).filter (fun x => k ∉ x ∧ insert k x ∈ cube T'.base T'.axes \ T'.holes)) =
            (A'.filter (fun x => k ∉ x ∧ insert k x ∈ A')) := by
          ext x; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hx0, hnk, hix0⟩
            have hsub0 : T'.piece 0 ⊆ A' := fun z hz => by rw [T'.hunion]; exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, hz⟩
            exact ⟨hsub0 hx0, hnk, hsub0 hix0⟩
          · rintro ⟨hxA', hnk, hixA'⟩
            have hk_r : k ∈ T'.dirSet r := by rw [T'.dirSet_zero_eq hr0]; exact hk_ax
            have ⟨h1, h2⟩ := T'.edges_in_rt_piece hk_r hxA' hnk hixA'
            rw [T'.piece_zero_eq hr0] at h1 h2; exact ⟨h1, hnk, h2⟩
        rw [← hsub, h4]
      have hform := four_cube_retained_edges T'.haxes hholes_sub' hholes_card' hk_ax
      rw [hret, he_A] at hform
      omega
    ·
      have hni_ax : i ∉ T'.axes := Finset.disjoint_right.mp (T'.dirSet_disj (Ne.symm hr0)) hi
      have hki : k ≠ i := fun h => hni_ax (h ▸ hk_ax)
      have hni_base : i ∉ T'.base := by
        obtain ⟨x0, hx0⟩ := T'.piece_nonempty 0
        have h1 := hpiece_ni 0 (Ne.symm hr0) x0 hx0
        have h2 := mem_cube.mp (Finset.mem_sdiff.mp hx0).1 i hni_ax
        tauto
      have hall_q : ∀ y ∈ cube T'.base T'.axes, i ∉ y := fun y hy =>
        fun h => hni_base ((mem_cube.mp hy i hni_ax).mp h)
      have hnh : newHoles = T'.holes.image (liftPt (flipBit 0)) := by simp [newHoles, hr0]
      rw [hnh]
      trans (T'.holes.filter (fun x => k ∉ x ∧ insert k x ∈ T'.holes)).card
      swap
      · exact T'.hholes_edges k hk_ax
      refine Finset.card_bij (fun z _ => z.erase i) ?_ ?_ ?_
      · intro z hz
        have ⟨hz1, hnk, hz2⟩ := Finset.mem_filter.mp hz
        obtain ⟨x, hxH, rfl⟩ := Finset.mem_image.mp hz1
        obtain ⟨y, hyH, hy_eq⟩ := Finset.mem_image.mp hz2
        have hnx_i : i ∉ x := hall_q x (T'.hholes_sub hxH)
        have hny_i : i ∉ y := hall_q y (T'.hholes_sub hyH)
        have her_x : (liftPt (flipBit 0) x).erase i = x := by
          unfold liftPt; cases flipBit 0
          · exact Finset.erase_eq_of_notMem hnx_i
          · exact Finset.erase_insert hnx_i
        have hnk_x : k ∉ x := by
          intro hkx; apply hnk; unfold liftPt; cases flipBit 0 <;> simp [hkx]
        have hy_eq' : y = insert k x := by
          have := congrArg (fun s => s.erase i) hy_eq
          have h1 : (liftPt (flipBit 0) y).erase i = y := by
            unfold liftPt; cases flipBit 0
            · exact Finset.erase_eq_of_notMem hny_i
            · exact Finset.erase_insert hny_i
          have h2 : (insert k (liftPt (flipBit 0) x)).erase i = insert k x := by
            rw [Finset.erase_insert_of_ne hki, her_x]
          rw [h1, h2] at this; exact this
        rw [her_x]; exact Finset.mem_filter.mpr ⟨hxH, hnk_x, hy_eq' ▸ hyH⟩
      · intro z1 hz1 z2 hz2 heq
        obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hz1).1
        obtain ⟨x2, hx2, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hz2).1
        have h1 : (liftPt (flipBit 0) x1).erase i = x1 := by
          unfold liftPt; cases flipBit 0
          · exact Finset.erase_eq_of_notMem (hall_q x1 (T'.hholes_sub hx1))
          · exact Finset.erase_insert (hall_q x1 (T'.hholes_sub hx1))
        have h2 : (liftPt (flipBit 0) x2).erase i = x2 := by
          unfold liftPt; cases flipBit 0
          · exact Finset.erase_eq_of_notMem (hall_q x2 (T'.hholes_sub hx2))
          · exact Finset.erase_insert (hall_q x2 (T'.hholes_sub hx2))
        rw [h1, h2] at heq; rw [heq]
      · intro x hx
        have ⟨hxH, hnk, hikx⟩ := Finset.mem_filter.mp hx
        refine ⟨liftPt (flipBit 0) x, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hxH, ?_, ?_⟩
          · unfold liftPt; cases flipBit 0 <;> simp [hnk, hki]
          · have hcomm : insert k (liftPt (flipBit 0) x) = liftPt (flipBit 0) (insert k x) := by
              unfold liftPt; cases flipBit 0
              · rfl
              · exact Finset.insert_comm k i x
            rw [hcomm]; exact Finset.mem_image_of_mem _ hikx
        · unfold liftPt; cases flipBit 0
          · exact Finset.erase_eq_of_notMem (hall_q x (T'.hholes_sub hxH))
          · exact Finset.erase_insert (hall_q x (T'.hholes_sub hxH))
  exact ⟨{
    base := newBase
    axes := T'.axes
    holes := newHoles
    dirs := T'.dirs
    roots := newRoots
    haxes := T'.haxes
    hholes_sub := hholes_sub'
    hholes_card := hholes_card'
    hholes_edges := hholes_edges'
    hdirs_card := T'.hdirs_card
    hdirs_disj_axes := T'.hdirs_disj_axes
    hdirs_disj := T'.hdirs_disj
    hcover := T'.hcover
    par := newPar
    dep := hopDep r newPar T'.dep hnewPar_lt
    hpar_r := by simp [newPar]
    hdep_r := hopDep_r r newPar T'.dep hnewPar_lt
    hdep_step := hopDep_step r newPar T'.dep hnewPar_lt
    hattach := fun u hu => ⟨liftPt (flipBit u) (att u hu), hnewAttach u hu⟩
    hunion := hunion_A
  }⟩

theorem lift_sortReach {n q : Nat} {w w' : W n → Nat} (hr : SortReach w w')
    (hle : ∀ u, w' u ≤ 1)
    (heq : ∀ j : Fin n, edgeCount w j = edgeCount w' j)
    (hdec' : HasDecomp q (Finset.univ.filter (fun u => w' u = 1))) :
    HasDecomp q (Finset.univ.filter (fun u => w u = 1)) := by
  induction hr with
  | refl _ => exact hdec'
  | @step i w1 w2 hrest ih =>
    have hle_step : ∀ u, sortCoord i w1 u ≤ 1 := (sortReach_le_one_iff hrest).mp hle
    have hle1 : ∀ u, w1 u ≤ 1 := (le_one_sortCoord_iff i w1).mp hle_step
    have heq_step : ∀ j, edgeCount (sortCoord i w1) j = edgeCount w2 j := fun j =>
      le_antisymm (sortReach_edgeCount_le hrest j) (heq j ▸ edgeCount_sortCoord_le i j w1)
    have heq_one : ∀ j, edgeCount w1 j = edgeCount (sortCoord i w1) j := fun j =>
      le_antisymm (edgeCount_sortCoord_le i j w1) ((heq j).symm ▸ sortReach_edgeCount_le hrest j)
    have hdec_mid := ih hle heq_step hdec'
    let A1 := Finset.univ.filter (fun u => w1 u = 1)
    let A_mid := Finset.univ.filter (fun u => sortCoord i w1 u = 1)
    have hw1_ind : w1 = ind A1 := by
      funext u; unfold ind A1; have := hle1 u
      by_cases h : w1 u = 1
      · simp [h]
      · simp [h]; omega
    have hwm_ind : sortCoord i w1 = ind A_mid := by
      funext u; unfold ind A_mid; have := hle_step u
      by_cases h : sortCoord i w1 u = 1
      · simp [h]
      · simp [h]; omega
    obtain ⟨T0⟩ := hasDecomp_to_rootedTree hdec_mid
    obtain ⟨r, hir⟩ := T0.cover_piece i
    let Tr := T0.reroot r
    have hir' : i ∈ Tr.dirSet r := by rw [T0.reroot_dirSet r r]; exact hir
    have hsort_ind : sortCoord i (ind A1) = ind A_mid := by rw [← hw1_ind, hwm_ind]
    have heq_ind : ∀ j, edgeCount (ind A1) j = edgeCount (ind A_mid) j := by
      rw [← hw1_ind, ← hwm_ind]; exact heq_one
    obtain ⟨Tr1⟩ := inverse_sort_step hsort_ind heq_ind Tr hir'
    exact rootedTree_to_hasDecomp (Tr1.reroot 0)

theorem existence_of_minimal {n q : Nat} (hn : n = 4 + 3 * q) :
    ∃ (k : Nat) (other : Fin k → W n), k = 11 + 7 * q ∧ keepsRow n k other := by
  let e : Fin (4 + 3 * q) ≃ Fin n := finCongr hn.symm
  let U0 : W n := (Finset.univ : Finset (Fin 4)).image (fun a => e ⟨a.val, by omega⟩)
  let dirs : Fin q → W n := fun j =>
    (Finset.univ : Finset (Fin 3)).image (fun a => e ⟨4 + 3 * j.val + a.val, by omega⟩)
  let holes : Finset (W n) := (cube ∅ U0).filter (fun x : W n => 3 ≤ x.card)
  let A : Finset (W n) := (cube ∅ U0 \ holes) ∪ Finset.univ.biUnion (fun j => cube ∅ (dirs j))
  have hU0_card : U0.card = 4 := by
    have hinj : Set.InjOn (fun a : Fin 4 => e ⟨a.val, by omega⟩) (Finset.univ : Finset (Fin 4)) := by
      intro a _ b _ h; have := e.injective h; exact Fin.ext (by simpa using congrArg Fin.val this)
    rw [Finset.card_image_of_injOn hinj]; simp
  have hcube0 : ∀ x : W n, x ∈ cube ∅ U0 ↔ x ⊆ U0 := by
    intro x; rw [mem_cube, Finset.subset_iff]
    constructor <;> intro h i hi
    · by_contra hni; have := (h i hni).mp hi; simp at this
    · by_cases hx : i ∈ x
      · exact absurd (h hx) hi
      · simp [hx]
  have hholes_sub : holes ⊆ cube ∅ U0 := Finset.filter_subset _ _
  have hholes_eq : holes = insert U0 (U0.image (fun i => U0.erase i)) := by
    ext x; simp only [holes, Finset.mem_filter, hcube0, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨hsub, hc3⟩
      have hle : x.card ≤ 4 := (Finset.card_le_card hsub).trans_eq hU0_card
      by_cases hc4 : x.card = 4
      · left; exact Finset.eq_of_subset_of_card_le hsub (by omega)
      · right
        have hsd : (U0 \ x).card = 1 := by rw [Finset.card_sdiff_of_subset hsub]; omega
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hsd
        have hiU0 : i ∈ U0 := (Finset.mem_sdiff.mp (hi ▸ Finset.mem_singleton_self i)).1
        refine ⟨i, hiU0, ?_⟩
        ext y
        have hy : y ∈ U0 \ x ↔ y = i := by rw [hi]; simp
        simp only [Finset.mem_erase, Finset.mem_sdiff] at hy ⊢
        constructor
        · intro ⟨hyi, hyU⟩; by_contra hnx; exact hyi (hy.mp ⟨hyU, hnx⟩)
        · intro hyx; refine ⟨fun h => ?_, hsub hyx⟩; subst h; exact (Finset.mem_sdiff.mp (hi ▸ Finset.mem_singleton_self y)).2 hyx
    · rintro (rfl | ⟨i, hiU0, rfl⟩)
      · exact ⟨le_rfl, by omega⟩
      · exact ⟨Finset.erase_subset _ _, by rw [Finset.card_erase_of_mem hiU0, hU0_card]⟩
  have hholes_card : holes.card = 5 := by
    rw [hholes_eq, Finset.card_insert_of_notMem]
    · have hinj : Set.InjOn (fun i => U0.erase i) U0 := by
        intro a ha b _ heq; dsimp only at heq; by_contra hne
        have : a ∈ U0.erase b := Finset.mem_erase.mpr ⟨hne, ha⟩
        rw [← heq] at this; exact Finset.notMem_erase a U0 this
      rw [Finset.card_image_of_injOn hinj, hU0_card]
    · intro hm; obtain ⟨i, hiU0, heq⟩ := Finset.mem_image.mp hm
      exact Finset.notMem_erase i U0 (heq.symm ▸ hiU0)
  have hholes_edges : ∀ i ∈ U0, (holes.filter (fun x => i ∉ x ∧ insert i x ∈ holes)).card = 1 := by
    intro i hiU0
    have hf : holes.filter (fun x => i ∉ x ∧ insert i x ∈ holes) = {U0.erase i} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hni, _⟩
        rw [hholes_eq] at hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact absurd hiU0 hni
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
          by_cases hij : i = j
          · subst hij; rfl
          · exfalso; exact hni (Finset.mem_erase.mpr ⟨hij, hiU0⟩)
      · rintro rfl
        refine ⟨?_, Finset.notMem_erase i U0, ?_⟩
        · rw [hholes_eq]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hiU0)
        · rw [Finset.insert_erase hiU0, hholes_eq]; exact Finset.mem_insert_self _ _
    rw [hf, Finset.card_singleton]
  have hdec : HasDecomp q A := by
    refine ⟨∅, U0, holes, dirs, fun _ => ∅, hU0_card, hholes_sub, hholes_card, hholes_edges,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      refine ⟨?_, ?_⟩
      · have hinj : Set.InjOn (fun a : Fin 3 => e ⟨4 + 3 * j.val + a.val, by omega⟩) (Finset.univ : Finset (Fin 3)) := by
          intro a _ b _ h; have := congrArg Fin.val (e.injective h); exact Fin.ext (by dsimp at this; omega)
        rw [Finset.card_image_of_injOn hinj]; simp
      · rw [Finset.disjoint_left]; intro i hi1 hi2
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi1
        obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hi2
        have := congrArg Fin.val (e.injective hb); dsimp at this; omega
    · intro j h hjh
      rw [Finset.disjoint_left]; intro i hi1 hi2
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi1
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hi2
      have := congrArg Fin.val (e.injective hb); dsimp at this
      have : j.val = h.val := by omega
      exact hjh (Fin.ext this)
    · intro i
      let idx := (e.symm i).val
      by_cases h4 : idx < 4
      · left; refine Finset.mem_image.mpr ⟨⟨idx, h4⟩, Finset.mem_univ _, ?_⟩
        simp [idx]
      · right
        have hlt : idx < 4 + 3 * q := (e.symm i).isLt
        let j : Fin q := ⟨(idx - 4) / 3, by omega⟩
        let a : Fin 3 := ⟨(idx - 4) % 3, by omega⟩
        refine ⟨j, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ?_⟩⟩
        have hval : 4 + 3 * j.val + a.val = idx := by simp [j, a]; omega
        have heq : (⟨4 + 3 * j.val + a.val, by omega⟩ : Fin (4 + 3 * q)) = e.symm i := Fin.ext hval
        rw [heq]; exact e.apply_symm_apply i
    · intro j; left; rw [Finset.mem_sdiff, hcube0]; exact ⟨Finset.empty_subset _, by simp [holes]⟩
    · intro x; simp [A]
  have ⟨hcard, hedges⟩ := hasDecomp_card_and_edges hdec
  let eqv : Fin (11 + 7 * q) ≃ A := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  let other : Fin (11 + 7 * q) → W n := fun k => (eqv k).1
  have hinj : Function.Injective other := fun a b h => eqv.injective (Subtype.ext h)
  have himg : Finset.univ.image other = A := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩; exact (eqv k).2
    · intro hx; obtain ⟨k, hk⟩ := eqv.surjective ⟨x, hx⟩; exact ⟨k, congrArg Subtype.val hk⟩
  refine ⟨11 + 7 * q, other, rfl, ?_⟩
  rw [keepsRow_iff_edgeCount, mult_eq_ind_of_inj hinj, himg]
  exact hedges

theorem main_theorem (n q : Nat) (hn : n = 4 + 3 * q) (m : Nat) (row : Fin m → W n) :
    (keepsRow n m row ∧ (∀ (k : Nat) (other : Fin k → W n), keepsRow n k other → m ≤ k)) ↔
    Function.Injective row ∧ HasDecomp q (Finset.univ.image row) := by
  constructor
  · rintro ⟨hk, hmin⟩
    have h4 : ∀ i : Fin n, 4 ≤ edgeCount (mult row) i := (keepsRow_iff_edgeCount row).mp hk
    obtain ⟨w', hr, hd'⟩ := exists_sortReach_downClosed (mult row)
    have h4' : ∀ i : Fin n, 4 ≤ edgeCount w' i := fun i => (h4 i).trans (sortReach_edgeCount_le hr i)
    have hlb : 11 + 7 * q ≤ m := by
      have := mass_lower_bound hn hd' h4'
      rw [sortReach_mass hr, mass_mult] at this
      exact this
    obtain ⟨k0, other0, hk0, hok0⟩ := existence_of_minimal hn
    have hub : m ≤ 11 + 7 * q := hk0 ▸ hmin k0 other0 hok0
    have hm_eq : m = 11 + 7 * q := le_antisymm hub hlb
    have hmass' : mass w' = 11 + 7 * q := by rw [sortReach_mass hr, mass_mult, hm_eq]
    obtain ⟨hle', he4', hdec'⟩ := sorted_optimum_structure hn hd' h4' hmass'
    have hle : ∀ u, mult row u ≤ 1 := (sortReach_le_one_iff hr).mp hle'
    have hinj : Function.Injective row := (injective_iff_mult_le_one row).mpr hle
    have heq : ∀ i, edgeCount (mult row) i = edgeCount w' i := fun i =>
      le_antisymm (sortReach_edgeCount_le hr i) (he4' i ▸ h4 i)
    have hdec := lift_sortReach hr hle' heq hdec'
    have himg : Finset.univ.filter (fun u => mult row u = 1) = Finset.univ.image row := by
      rw [mult_eq_ind_of_inj hinj]
      ext u; unfold ind; by_cases h : u ∈ Finset.univ.image row <;> simp [h]
    exact ⟨hinj, himg ▸ hdec⟩
  · rintro ⟨hinj, hdec⟩
    have ⟨hcard, hedges⟩ := hasDecomp_card_and_edges hdec
    have hm_eq : m = 11 + 7 * q := by
      rw [← mass_mult row, mult_eq_ind_of_inj hinj, mass_ind, hcard]
    refine ⟨?_, ?_⟩
    · rw [keepsRow_iff_edgeCount, mult_eq_ind_of_inj hinj]; exact hedges
    · intro k other hok
      have h4 := (keepsRow_iff_edgeCount other).mp hok
      obtain ⟨w', hr, hd'⟩ := exists_sortReach_downClosed (mult other)
      have h4' : ∀ i, 4 ≤ edgeCount w' i := fun i => (h4 i).trans (sortReach_edgeCount_le hr i)
      have hlb := mass_lower_bound hn hd' h4'
      rw [sortReach_mass hr, mass_mult] at hlb
      omega

end
end PEqualNP.Outside.L_meta_57338

theorem PEqualNP.Outside.L_meta_57338 : (∀ n q : Nat, n = 4+3*q →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let keeps := fun (m : Nat) (row : Fin m → W) =>
    ∀ (lost : Finset (Fin m)), lost.card < 4 → ∀ (S : W) (p : Nat),
      let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
      let neg := fun (i : Fin n) (x : W) => !(bit i x)
      let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
      let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ i : Fin n, ∃ j < L.length+C.size,
          ∀ k : Fin m, k ∉ lost → (C.wires (L.map (fun g => g (row k)))).getD j false = neg i (row k)) ↔
        S = Finset.univ
  let cube := fun (root axes : W) => Finset.univ.filter (fun x : W =>
    ∀ i : Fin n, i ∉ axes → (i ∈ x ↔ i ∈ root))
  ∀ (m : Nat) (row : Fin m → W),
    (keeps m row ∧ (∀ (k : Nat) (other : Fin k → W), keeps k other → m ≤ k)) ↔
    Function.Injective row ∧ ∃ (base axes : W) (holes : Finset W) (dirs roots : Fin q → W),
      axes.card = 4 ∧ holes ⊆ cube base axes ∧ holes.card = 5 ∧
      (∀ i ∈ axes, (holes.filter (fun x => i ∉ x ∧ insert i x ∈ holes)).card = 1) ∧
      (∀ j, (dirs j).card = 3 ∧ Disjoint (dirs j) axes) ∧
      (∀ j h, j ≠ h → Disjoint (dirs j) (dirs h)) ∧
      (∀ i : Fin n, i ∈ axes ∨ ∃ j, i ∈ dirs j) ∧
      (∀ j, roots j ∈ cube base axes \ holes ∨ ∃ h, h < j ∧ roots j ∈ cube (roots h) (dirs h)) ∧
      (∀ x : W, (∃ a, row a = x) ↔ x ∈ cube base axes \ holes ∨ ∃ j, x ∈ cube (roots j) (dirs j))) := by
  intro n q hn W keeps cube m row
  have hkeeps : ∀ (k : Nat) (r : Fin k → W), keeps k r ↔ PEqualNP.Outside.L_meta_57338.keepsRow n k r := by
    intro k r
    dsimp only [keeps, PEqualNP.Outside.L_meta_57338.keepsRow, PEqualNP.Outside.L_meta_57338.bankList,
      PEqualNP.Outside.L_meta_57338.rawSet, PEqualNP.Outside.L_meta_57338.negFn, PEqualNP.Outside.L_meta_57338.bitFn]
    convert Iff.rfl
    all_goals
      simp only [PEqualNP.Outside.L_meta_57338.negFn, PEqualNP.Outside.L_meta_57338.bitFn]
      try apply congrArg Bool.not
      exact congrArg (@decide _) (Subsingleton.elim _ _)
  simp_rw [hkeeps]
  rw [PEqualNP.Outside.L_meta_57338.main_theorem n q hn m row]
  unfold PEqualNP.Outside.L_meta_57338.HasDecomp PEqualNP.Outside.L_meta_57338.cube
  dsimp only [cube]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  convert Iff.rfl

