import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2138

open Finset

noncomputable section

variable {J I V : Type*} [Fintype J]

def cnt (p : J → Prop) : Nat := by
  classical
  exact (univ.filter p).card

lemma cnt_le {p q : J → Prop} (h : ∀ j, p j → q j) : cnt p ≤ cnt q := by
  classical
  exact card_le_card fun j hj => mem_filter.mpr ⟨mem_univ _, h j (mem_filter.mp hj).2⟩

lemma cnt_congr {p q : J → Prop} (h : ∀ j, p j ↔ q j) : cnt p = cnt q :=
  le_antisymm (cnt_le fun j => (h j).mp) (cnt_le fun j => (h j).mpr)

lemma cnt_union {p q : J → Prop} (hd : ∀ j, p j → ¬q j) :
    cnt (fun j => p j ∨ q j) = cnt p + cnt q := by
  classical
  unfold cnt
  rw [← card_union_of_disjoint]
  · congr 1
    ext j
    simp
  · exact disjoint_left.mpr fun j hj hk => hd j (mem_filter.mp hj).2 (mem_filter.mp hk).2

lemma cnt_false : cnt (fun _ : J => False) = 0 := by
  classical
  simp [cnt]

lemma cnt_single (j : J) : cnt (fun k => k = j) = 1 := by
  classical
  have h : univ.filter (fun k => k = j) = {j} := by ext k; simp
  simp [cnt, h]

lemma cnt_at_max (ρ : J → Nat) (hi : Function.Injective ρ) {p : J → Prop}
    (j : J) (hj : p j) (hm : ∀ k, p k → ρ k ≤ ρ j) :
    cnt p = cnt (fun k => ρ k < ρ j ∧ p k) + 1 := by
  rw [← cnt_single j, ← cnt_union (fun k hk he => (Nat.ne_of_lt hk.1) (congrArg ρ he))]
  apply cnt_congr
  intro k
  constructor
  · intro hk
    by_cases he : ρ k = ρ j
    · exact Or.inr (hi he)
    · exact Or.inl ⟨lt_of_le_of_ne (hm k hk) he, hk⟩
  · rintro (hk | rfl)
    · exact hk.2
    · exact hj

lemma cnt_bound_max (ρ : J → Nat) (hi : Function.Injective ρ) (n b : Nat)
    (p : J → Prop)
    (h : ∀ j, p j → n ≤ ρ j → cnt (fun k => ρ k < ρ j ∧ p k) < b)
    (h₀ : cnt (fun j => ρ j < n ∧ p j) ≤ b) : cnt p ≤ b := by
  classical
  by_cases hex : ∃ j, p j ∧ n ≤ ρ j
  · have hn : (univ.filter p).Nonempty := by
      obtain ⟨j, hj, _⟩ := hex
      exact ⟨j, by simp [hj]⟩
    obtain ⟨j, hj, hm⟩ := exists_max_image _ ρ hn
    have hp : p j := (mem_filter.mp hj).2
    have hh : ∀ k, p k → ρ k ≤ ρ j := fun k hk => hm k (by simp [hk])
    obtain ⟨k, hk, hkn⟩ := hex
    rw [cnt_at_max ρ hi j hp hh]
    exact h j hp (hkn.trans (hh k hk))
  · refine (le_of_eq (cnt_congr ?_)).trans h₀
    exact fun j => ⟨fun hj => ⟨Nat.lt_of_not_ge (fun hh => hex ⟨j,hj,hh⟩), hj⟩, And.right⟩

abbrev Reply (J V : Type*) := J → Option V

variable (ρ : J → Nat) (f : J → Reply J V → Option I)

def Agree (n : Nat) (p q : Reply J V) := ∀ j, ρ j < n → p j = q j

def Stable (n : Nat) (g : Reply J V → α) :=
  ∀ p q, Agree ρ n p q → g p = g q

lemma agree_mono {n l : Nat} (h : n ≤ l) {p q : Reply J V} (ha : Agree ρ l p q) :
    Agree ρ n p q := fun j hj => ha j (hj.trans_le h)

lemma fill (g : J → Reply J V → Option V)
    (hg : ∀ j, Stable ρ (ρ j) (g j))
    (n l : Nat) (hl : n ≤ l) (p : Reply J V) :
    ∃ q, Agree ρ n q p ∧ ∀ j, n ≤ ρ j → ρ j < l → q j = g j q := by
  classical
  induction l, hl using Nat.le_induction with
  | base =>
      exact ⟨p, fun _ _ => rfl, fun _ h₁ h₂ => (Nat.not_lt_of_ge h₁ h₂).elim⟩
  | succ l hl ih =>
      obtain ⟨q, hq, hstep⟩ := ih
      let q' j := if ρ j = l then g j q else q j
      have ha : Agree ρ l q' q := fun j hj => if_neg (Nat.ne_of_lt hj)
      refine ⟨q', fun j hj => (ha j (hj.trans_le hl)).trans (hq j hj), ?_⟩
      intro j hj hj'
      by_cases he : ρ j = l
      · have hs := hg j q' q (he ▸ ha)
        simpa only [q', if_pos he] using hs.symm
      · have hlt : ρ j < l := by omega
        exact (ha j hlt).trans ((hstep j hj hlt).trans (hg j q' q (agree_mono ρ hlt.le ha)).symm)

def queried (p : Reply J V) (j : J) : Prop := (f j p).isSome

def erased (p : Reply J V) (j : J) : Prop := queried f p j ∧ (p j).isNone

def tops (top : I → V) (p : Reply J V) (i : I) (j : J) : Prop :=
  f j p = some i ∧ p j = some (top i)

def flipped (runner : I → V) (p : Reply J V) (i : I) (j : J) : Prop :=
  f j p = some i ∧ p j = some (runner i)

def valid (p : Reply J V) : Prop := ∀ j, f j p = none → p j = none

def leader (top : I → V) (p : Reply J V) (n : Nat) : Prop :=
  (∀ j, ρ j < n → f j p = none → p j = none) ∧
  ∀ j i, ρ j < n → f j p = some i → p j = none ∨ p j = some (top i)

def before (n : Nat) (P : J → Prop) : Nat := cnt (fun j => ρ j < n ∧ P j)

lemma before_mono {n l : Nat} (h : n ≤ l) (P : J → Prop) :
    before ρ n P ≤ before ρ l P := cnt_le fun _ hj => ⟨hj.1.trans_le h, hj.2⟩

lemma before_congr {n : Nat} {P Q : J → Prop} (h : ∀ j, ρ j < n → (P j ↔ Q j)) :
    before ρ n P = before ρ n Q := by
  apply cnt_congr
  intro j
  by_cases hj : ρ j < n
  · simp [hj, h j hj]
  · simp [hj]

lemma before_full {n : Nat} (h : ∀ j, ρ j < n) (P : J → Prop) :
    before ρ n P = cnt P := cnt_congr fun j => and_iff_right (h j)

def honest (top : I → V) (j : J) (p : Reply J V) : Option V := (f j p).map top

variable {ρ f}

lemma query_agree (hf : ∀ j, Stable ρ (ρ j) (f j)) {n : Nat}
    {p q : Reply J V} (ha : Agree ρ n p q) (j : J) (hj : ρ j ≤ n) :
    f j p = f j q := hf j p q (agree_mono ρ hj ha)

lemma erased_agree (hf : ∀ j, Stable ρ (ρ j) (f j)) {n : Nat}
    {p q : Reply J V} (ha : Agree ρ n p q) :
    before ρ n (erased f p) = before ρ n (erased f q) := by
  apply before_congr
  intro j hj
  simp only [erased, queried, ha j hj, query_agree hf ha j hj.le]

lemma tops_agree (hf : ∀ j, Stable ρ (ρ j) (f j)) {n : Nat}
    {p q : Reply J V} (ha : Agree ρ n p q) (top : I → V) (i : I) :
    before ρ n (tops f top p i) = before ρ n (tops f top q i) := by
  apply before_congr
  intro j hj
  simp only [tops, ha j hj, query_agree hf ha j hj.le]

lemma leader_agree (hf : ∀ j, Stable ρ (ρ j) (f j)) {n : Nat}
    {p q : Reply J V} (ha : Agree ρ n p q) (top : I → V)
    (hp : leader ρ f top q n) : leader ρ f top p n := by
  constructor
  · intro j hj hh
    exact (ha j hj).trans (hp.1 j hj ((query_agree hf ha j hj.le).symm.trans hh))
  · intro j i hj hh
    rw [ha j hj]
    exact hp.2 j i hj ((query_agree hf ha j hj.le).symm.trans hh)

lemma honest_fill (hf : ∀ j, Stable ρ (ρ j) (f j))
    (top : I → V) (n l : Nat) (hnl : n ≤ l) (p : Reply J V) :
    ∃ q, Agree ρ n q p ∧ ∀ j, n ≤ ρ j → ρ j < l → q j = honest f top j q := by
  apply fill ρ (honest f top) _ n l hnl p
  intro j p q hh
  simp only [honest, hf j p q hh]


def bad (f : J → Reply J V → Option I) (x : I → V) (p : Reply J V) (j : J) : Prop :=
  (p j).isSome ∧ ∃ i, f j p = some i ∧ p j ≠ some (x i)

lemma leader_extend {top : I → V} {n l : Nat} {p : Reply J V}
    (hp : leader ρ f top p n)
    (hh : ∀ j, n ≤ ρ j → ρ j < l → p j = honest f top j p) :
    leader ρ f top p l := by
  constructor
  · intro j hj hq
    by_cases hn : ρ j < n
    · exact hp.1 j hn hq
    · simpa [honest, hq] using hh j (by omega) hj
  · intro j i hj hq
    by_cases hn : ρ j < n
    · exact hp.2 j i hn hq
    · exact Or.inr (by simpa [honest, hq] using hh j (by omega) hj)

lemma erased_extend {top : I → V} {n l : Nat} {p : Reply J V}
    (hnl : n ≤ l)
    (hh : ∀ j, n ≤ ρ j → ρ j < l → p j = honest f top j p) :
    before ρ l (erased f p) = before ρ n (erased f p) := by
  apply cnt_congr
  intro j
  constructor
  · rintro ⟨hj, he⟩
    refine ⟨?_, he⟩
    by_contra hn
    cases heq : f j p with
    | none => simp [erased, queried, heq] at he
    | some i =>
      have hr := hh j (by omega) hj
      simp [honest, heq] at hr
      simp [erased, queried, heq, hr] at he
  · exact fun h => ⟨h.1.trans_le hnl, h.2⟩

def strike (ρ : J → Nat) (f : J → Reply J V → Option I) (top runner : I → V) [DecidableEq I] (i : I) (E z : Nat)
    (j : J) (p : Reply J V) : Option V :=
  match f j p with
  | none => none
  | some k =>
    if k = i then
      if before ρ (ρ j) (erased f p) < z then none
      else if before ρ (ρ j) (flipped f runner p i) < E then some (runner i)
      else some (top i)
    else some (top k)

lemma strike_stable [DecidableEq I] (hf : ∀ j, Stable ρ (ρ j) (f j))
    (top runner : I → V) (i : I) (E z : Nat) (j : J) :
    Stable ρ (ρ j) (strike ρ f top runner i E z j) := by
  intro p q ha
  have hflip : before ρ (ρ j) (flipped f runner p i) =
      before ρ (ρ j) (flipped f runner q i) := by
    apply before_congr
    intro k hk
    simp only [flipped, ha k hk, query_agree hf ha k hk.le]
  simp only [strike, hf j p q ha, erased_agree hf ha, hflip]

lemma attack [DecidableEq I] (hi : Function.Injective ρ)
    (hf : ∀ j, Stable ρ (ρ j) (f j)) (top runner : I → V) (i : I)
    (hne : top i ≠ runner i) (E z n N : Nat) (hnN : n ≤ N)
    (hN : ∀ j, ρ j < N) (p : Reply J V)
    (hp : leader ρ f top p n) (hz : before ρ n (erased f p) ≤ z) :
    ∃ q, Agree ρ n q p ∧ valid f q ∧
      (∀ j k, f j q = some k → q j = none ∨ q j = some (top k) ∨
        k = i ∧ q j = some (runner i)) ∧
      cnt (erased f q) ≤ z ∧ cnt (flipped f runner q i) ≤ E ∧
      (∀ j, n ≤ ρ j → tops f top q i j →
        cnt (erased f q) = z ∧ cnt (flipped f runner q i) = E) ∧
      (∀ j, n ≤ ρ j → erased f q j ∨ flipped f runner q i j → f j q = some i) := by
  obtain ⟨q, ha, hs⟩ := fill ρ (strike ρ f top runner i E z)
    (strike_stable hf top runner i E z) n N hnN p
  have hpre := leader_agree hf ha top hp
  have hstep j (hj : n ≤ ρ j) := hs j hj (hN j)
  have hcase j k (hj : n ≤ ρ j) (hq : f j q = some k) :
      q j = if k = i then
        if before ρ (ρ j) (erased f q) < z then none
        else if before ρ (ρ j) (flipped f runner q i) < E then some (runner i)
        else some (top i)
      else some (top k) := by simpa only [strike, hq] using hstep j hj
  have hzlt j (he : erased f q j) (hj : n ≤ ρ j) :
      f j q = some i ∧ before ρ (ρ j) (erased f q) < z := by
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp he.1
    have hnone : q j = none := Option.isNone_iff_eq_none.mp he.2
    have hr := hcase j k hj hk
    split at hr
    next h =>
      subst k
      refine ⟨hk, ?_⟩
      by_contra hh
      rw [if_neg hh, hnone] at hr
      split at hr <;> contradiction
    next => rw [hnone] at hr; contradiction
  have hflt j (he : flipped f runner q i j) (hj : n ≤ ρ j) :
      before ρ (ρ j) (flipped f runner q i) < E := by
    have hr := hcase j i hj he.1
    rw [if_pos rfl, he.2] at hr
    split at hr
    · contradiction
    · split at hr
      · assumption
      · exact (hne (Option.some.inj hr).symm).elim
  have hz' : cnt (erased f q) ≤ z :=
    cnt_bound_max ρ hi n z _ (fun j he hj => (hzlt j he hj).2)
      ((erased_agree hf ha).trans_le hz)
  have hf' : cnt (flipped f runner q i) ≤ E := by
    apply cnt_bound_max ρ hi n E _ hflt
    have hzero : before ρ n (flipped f runner q i) = 0 := by
      rw [← cnt_false (J := J)]
      apply cnt_congr
      intro j
      refine ⟨fun ⟨hj,hj'⟩ => ?_, False.elim⟩
      rcases hpre.2 j i hj hj'.1 with h | h
      · simp [flipped, h] at hj'
      · exact hne (Option.some.inj (h.symm.trans hj'.2))
    change before ρ n (flipped f runner q i) ≤ E
    rw [hzero]
    exact Nat.zero_le _
  refine ⟨q, ha, ?_, ?_, hz', hf', ?_, ?_⟩
  · intro j hj
    by_cases hn : ρ j < n
    · exact hpre.1 j hn hj
    · simpa only [strike, hj] using hstep j (by omega)
  · intro j k hj
    by_cases hn : ρ j < n
    · exact (hpre.2 j k hn hj).imp_right Or.inl
    · have hr := hcase j k (by omega) hj
      split at hr
      next he =>
        subst k
        split at hr
        · exact Or.inl hr
        · split at hr
          · exact Or.inr (Or.inr ⟨rfl, hr⟩)
          · exact Or.inr (Or.inl hr)
      next => exact Or.inr (Or.inl hr)
  · intro j hj ht
    have hr := hcase j i hj ht.1
    rw [if_pos rfl, ht.2] at hr
    split at hr
    · contradiction
    next hzneg =>
      split at hr
      · exact (hne (Option.some.inj hr)).elim
      next hfneg =>
        exact ⟨le_antisymm hz' ((Nat.le_of_not_gt hzneg).trans (cnt_le fun _ h => h.2)),
          le_antisymm hf' ((Nat.le_of_not_gt hfneg).trans (cnt_le fun _ h => h.2))⟩
  · intro j hj he
    exact he.elim (fun he => (hzlt j he hj).1) And.left


lemma choose_small [DecidableEq I] (S : Finset I) (w : I → Nat) (k s : Nat)
    (hu : 2 ≤ S.card) (hk : k ≤ S.card)
    (h : ∀ i ∈ S, (S.erase i).sum w ≤ s) :
    ∃ K ⊆ S, K.card = k ∧
      K.sum (fun i => 1 + w i) ≤ k * (1 + s / (S.card - 1)) + (k + s % (S.card - 1) - S.card) := by
  classical
  let u := S.card
  let q := s / (u-1)
  let r := s % (u-1)
  have hqr : (u-1)*q + r = s := Nat.div_add_mod _ _
  have hrr : r < u-1 := Nat.mod_lt _ (by omega)
  obtain ⟨A, hAS, hAc⟩ := exists_subset_card_eq hk
  have hex : (S.powersetCard k).Nonempty := ⟨A, mem_powersetCard.mpr ⟨hAS,hAc⟩⟩
  obtain ⟨K, hK, hmin⟩ := exists_min_image _ (fun B => B.sum w) hex
  obtain ⟨hKS, hKc⟩ := mem_powersetCard.mp hK
  have horder : ∀ i ∈ K, ∀ j ∈ S, j ∉ K → w i ≤ w j := by
    intro i hi j hj hj'
    have hj'' : j ∉ K.erase i := fun hh => hj' (mem_of_mem_erase hh)
    have hK' : insert j (K.erase i) ∈ S.powersetCard k := by
      apply mem_powersetCard.mpr
      refine ⟨insert_subset hj ((erase_subset _ _).trans hKS), ?_⟩
      rw [card_insert_of_notMem hj'', card_erase_of_mem hi, ← hKc]
      have hp := card_pos.mpr ⟨i,hi⟩
      omega
    have hh := hmin _ hK'
    simp only [sum_insert hj''] at hh
    have he := sum_erase_add K w hi
    change (K.erase i).sum w + w i = K.sum w at he
    change K.sum w ≤ w j + (K.erase i).sum w at hh
    omega
  refine ⟨K, hKS, hKc, ?_⟩
  change K.sum (fun i => 1 + w i) ≤ k*(1+q) + (k+r-u)
  rw [sum_add_distrib, sum_const_nat (fun _ _ => rfl : ∀ i ∈ K, (1 : Nat) = 1),
    hKc, Nat.mul_add, Nat.mul_one]
  by_cases hlow : ∀ i ∈ K, w i ≤ q
  · have hl := sum_le_sum (fun i hi => hlow i hi)
    rw [sum_const_nat (fun _ _ => rfl : ∀ i ∈ K, q = q), hKc] at hl
    omega
  · push Not at hlow
    obtain ⟨i, hi, hiq⟩ := hlow
    have hminq : ∃ j ∈ S, w j ≤ q := by
      by_contra hn
      push Not at hn
      have hl : ∑ j ∈ S.erase i, (q+1) ≤ (S.erase i).sum w :=
        sum_le_sum fun j hj => hn j (mem_of_mem_erase hj)
      rw [sum_const_nat (fun _ _ => rfl : ∀ j ∈ S.erase i, q+1 = q+1),
        card_erase_of_mem (hKS hi), Nat.mul_add, Nat.mul_one] at hl
      have hb := h i (hKS hi)
      change (u-1)*q + (u-1) ≤ _ at hl
      omega
    obtain ⟨j, hj, hjq⟩ := hminq
    have hx : ∑ l ∈ S \ K, (q+1) ≤ (S \ K).sum w := by
      apply sum_le_sum
      intro l hl
      obtain ⟨hls, hlk⟩ := mem_sdiff.mp hl
      have := horder i hi l hls hlk
      omega
    have hc : (S \ K).card = u-k := by
      rw [card_sdiff, inter_eq_left.mpr hKS, hKc]
    rw [sum_const_nat (fun _ _ => rfl : ∀ l ∈ S \ K, q+1 = q+1),
      hc, Nat.mul_add, Nat.mul_one, Nat.sub_mul] at hx
    have hmul : (u-1)*q + q = u*q := by
      calc
        _ = (u-1+1)*q := by rw [Nat.add_mul, Nat.one_mul]
        _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ u)]
    have hmul' : k*q ≤ u*q := Nat.mul_le_mul_right q hk
    have hsum := sum_sdiff (f := w) hKS
    change (S \ K).sum w + K.sum w = S.sum w at hsum
    have he := sum_erase_add S w hj
    change (S.erase j).sum w + w j = S.sum w at he
    change k + K.sum w ≤ k + k*q + (k+r-u)
    have hb := h j hj
    omega


lemma sum_cnt [DecidableEq I] (S : Finset I) (P : I → J → Prop)
    (hd : ∀ j i k, P i j → P k j → i = k) :
    S.sum (fun i => cnt (P i)) = cnt (fun j => ∃ i ∈ S, P i j) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    rw [← cnt_false (J := J)]
    exact cnt_congr (by simp)
  | insert i S hi ih =>
    rw [sum_insert hi, ih, ← cnt_union]
    · apply cnt_congr
      intro j
      constructor
      · rintro (h | ⟨k,hk,h⟩)
        · exact ⟨i,mem_insert_self _ _,h⟩
        · exact ⟨k,mem_insert_of_mem hk,h⟩
      · rintro ⟨k,hk,h⟩
        rcases mem_insert.mp hk with rfl | hk
        · exact Or.inl h
        · exact Or.inr ⟨k,hk,h⟩
    · rintro j hj ⟨k,hk,h⟩
      exact hi (hd j i k hj h ▸ hk)

lemma budget [DecidableEq I] (U : Finset I) (top : I → V) (p : Reply J V)
    (P : J → Prop) (hP : ∀ j, P j → queried f p j ∧ ¬erased f p j ∧
      ∀ i, ¬tops f top p i j) :
    U.sum (fun i => cnt (tops f top p i)) + cnt (erased f p) + cnt P ≤
      cnt (queried f p) := by
  rw [sum_cnt U _ (fun _ _ _ h k => Option.some.inj (h.1.symm.trans k.1))]
  rw [← cnt_union, ← cnt_union]
  · apply cnt_le
    rintro j ((⟨i,_,hi⟩ | he) | hp)
    · simp [queried, hi.1]
    · exact he.1
    · exact (hP j hp).1
  · rintro j (⟨i,_,hi⟩ | he) hp
    · exact (hP j hp).2.2 i hi
    · exact (hP j hp).2.1 he
  · rintro j ⟨i,_,hi⟩ he
    simp [erased, hi.2] at he

lemma flip_budget [DecidableEq I] (U : Finset I) (top runner : I → V)
    (p : Reply J V) (i : I) (hne : top i ≠ runner i) :
    U.sum (fun k => cnt (tops f top p k)) + cnt (erased f p) +
      cnt (flipped f runner p i) ≤ cnt (queried f p) := by
  apply budget U top p
  intro j hj
  refine ⟨by simp [queried,hj.1], by simp [erased,hj.2], ?_⟩
  intro k hk
  have he : k = i := Option.some.inj (hk.1.symm.trans hj.1)
  subst k
  exact hne (Option.some.inj (hk.2.symm.trans hj.2))

lemma top_budget [DecidableEq I] (U : Finset I) (top : I → V) (p : Reply J V) :
    U.sum (fun k => cnt (tops f top p k)) + cnt (erased f p) ≤ cnt (queried f p) := by
  have h := budget (f := f) U top p (fun _ => False) (fun _ => False.elim)
  simpa only [cnt_false, Nat.add_zero] using h

lemma bad_alter [DecidableEq I] (top runner : I → V) (p : Reply J V) (i : I)
    (hne : top i ≠ runner i)
    (h : ∀ j k, f j p = some k → p j = none ∨ p j = some (top k) ∨
        k = i ∧ p j = some (runner i)) :
    cnt (bad f (Function.update top i (runner i)) p) = cnt (tops f top p i) := by
  apply cnt_congr
  intro j
  constructor
  · rintro ⟨hj, k,hk,hr⟩
    rcases h j k hk with hnone | ht | ⟨rfl,hr'⟩
    · simp [hnone] at hj
    · by_cases he : k = i
      · exact ⟨he ▸ hk, he ▸ ht⟩
      · exact (hr (by simpa [Function.update_of_ne he] using ht)).elim
    · exact (hr (by simpa using hr')).elim
  · rintro ⟨hj,hp⟩
    refine ⟨by simp [hp], i,hj,?_⟩
    simpa [hp] using hne

lemma bad_le_flip (top runner : I → V) (p : Reply J V) (i : I)
    (h : ∀ j k, f j p = some k → p j = none ∨ p j = some (top k) ∨
        k = i ∧ p j = some (runner i)) :
    cnt (bad f top p) ≤ cnt (flipped f runner p i) := by
  apply cnt_le
  rintro j ⟨hj,k,hk,hr⟩
  rcases h j k hk with hnone | ht | ⟨rfl,hr'⟩
  · simp [hnone] at hj
  · exact (hr ht).elim
  · exact ⟨hk,hr'⟩

def Certificate (f : J → Reply J V → Option I) [DecidableEq I] (U : Finset I) (δ : I → Nat) (top runner : I → V)
    (E z : Nat) : Prop :=
  ∀ p i, i ∈ U → valid f p → cnt (erased f p) ≤ z → cnt (bad f top p) ≤ E →
    δ i ≤ cnt (bad f (Function.update top i (runner i)) p)

lemma leader_finish [DecidableEq I] {U : Finset I} {δ : I → Nat}
    {top runner : I → V} {E z N : Nat}
    (hc : Certificate f U δ top runner E z) (hne : ∀ i, top i ≠ runner i)
    (hN : ∀ j, ρ j < N) {p : Reply J V} (hp : leader ρ f top p N)
    (hz : before ρ N (erased f p) ≤ z) :
    ∀ i ∈ U, δ i ≤ cnt (tops f top p i) := by
  rw [before_full ρ hN] at hz
  have hv : valid f p := fun j hj => hp.1 j (hN j) hj
  have hb : cnt (bad f top p) = 0 := by
    rw [← cnt_false (J := J)]
    apply cnt_congr
    intro j
    refine ⟨fun ⟨hj,k,hk,hr⟩ => ?_, False.elim⟩
    rcases hp.2 j k (hN j) hk with hnone | ht
    · simp [hnone] at hj
    · exact hr ht
  intro i hi
  have h := hc p i hi hv hz (hb ▸ Nat.zero_le E)
  rw [bad_alter top runner p i (hne i)
    (fun j k hj => (hp.2 j k (hN j) hj).imp_right Or.inl)] at h
  exact h

lemma strike_finish [DecidableEq I] {U : Finset I} {δ : I → Nat}
    {top runner : I → V} {E z n N : Nat}
    (hc : Certificate f U δ top runner E z) (hne : ∀ i, top i ≠ runner i)
    (hr : Function.Injective ρ) (hf : ∀ j, Stable ρ (ρ j) (f j))
    (hN : ∀ j, ρ j < N) (hnN : n ≤ N) {p : Reply J V}
    (hp : leader ρ f top p n) (hz : before ρ n (erased f p) ≤ z)
    {i : I} (hi : i ∈ U) (hu : before ρ n (tops f top p i) < δ i) :
    ∃ q, Agree ρ n q p ∧ δ i ≤ cnt (tops f top q i) ∧
      cnt (erased f q) = z ∧ cnt (flipped f runner q i) = E ∧
      (∀ j, n ≤ ρ j → erased f q j ∨ flipped f runner q i j → f j q = some i) ∧
      (∀ j k, f j q = some k → q j = none ∨ q j = some (top k) ∨
        k = i ∧ q j = some (runner i)) := by
  obtain ⟨q, ha, hv, hvals, hz', hf', hs, hloc⟩ :=
    attack hr hf top runner i (hne i) E z n N hnN hN p hp hz
  have hqi := hc q i hi hv hz' ((bad_le_flip top runner q i hvals).trans hf')
  rw [bad_alter top runner q i (hne i) hvals] at hqi
  have hx : ∃ j, n ≤ ρ j ∧ tops f top q i j := by
    by_contra hh
    have hh' : cnt (tops f top q i) ≤ before ρ n (tops f top q i) :=
      cnt_le fun j hj => ⟨Nat.lt_of_not_ge fun hn => hh ⟨j,hn,hj⟩,hj⟩
    rw [tops_agree hf ha] at hh'
    omega
  obtain ⟨j,hj,hjt⟩ := hx
  obtain ⟨hes,hfs⟩ := hs j hj hjt
  exact ⟨q,ha,hqi,hes,hfs,hloc,hvals⟩


variable [DecidableEq I]

def SameBatch (cut : Nat → Nat) : Prop :=
  ∀ n p q, Agree ρ (cut n) p q → ∀ j, ρ j < cut (n+1) → f j p = f j q

def ReadCap (C : Nat) : Prop := ∀ p, cnt (queried f p) ≤ C

lemma strike_keeps {cut : Nat → Nat} (hb : SameBatch (ρ := ρ) (f := f) cut)
    {l : Nat} {p q : Reply J V} {top : I → V} {runner : I → V} {i k : I}
    (ha : Agree ρ (cut l) q p) (hne : k ≠ i)
    (hh : ∀ j a, f j q = some a → q j = none ∨ q j = some (top a) ∨
        a = i ∧ q j = some (runner i))
    (hloc : ∀ j, cut l ≤ ρ j → erased f q j ∨ flipped f runner q i j → f j q = some i) :
    before ρ (cut (l+1)) (tops f top p k) ≤ cnt (tops f top q k) := by
  apply cnt_le
  rintro j ⟨hj,hq,ht⟩
  have hq' : f j q = some k := (hb l q p ha j hj).trans hq
  refine ⟨hq', ?_⟩
  by_cases he : ρ j < cut l
  · exact (ha j he).trans ht
  · rcases hh j k hq' with hn | ht' | ⟨hki,_⟩
    · exact (hne (Option.some.inj (hq'.symm.trans (hloc j (by omega)
        (Or.inl ⟨by simp [queried,hq'], by simp [hn]⟩))))).elim
    · exact ht'
    · exact (hne hki).elim

lemma step_excess {cut : Nat → Nat} {R C E z s : Nat}
    {U S : Finset I} {δ : I → Nat} {top runner : I → V}
    (hr : Function.Injective ρ) (hf : ∀ j, Stable ρ (ρ j) (f j))
    (hb : SameBatch (ρ := ρ) (f := f) cut) (hcM : Monotone cut)
    (hN : ∀ j, ρ j < cut R) (hcap : ReadCap (f := f) C)
    (hC : C = U.sum δ + E + z + s)
    (hc : Certificate f U δ top runner E z) (hne : ∀ i, top i ≠ runner i)
    (hSU : S ⊆ U) {n : Nat} (hn : n < R) {p : Reply J V}
    (hp : leader ρ f top p (cut n)) (hz : before ρ (cut n) (erased f p) ≤ z)
    (hu : ∀ i ∈ S, before ρ (cut n) (tops f top p i) < δ i)
    {v : Reply J V} (hv : Agree ρ (cut n) v p)
    (hh : ∀ j, cut n ≤ ρ j → ρ j < cut R → v j = honest f top j v) :
    ∀ i ∈ S, (S.erase i).sum (fun k => before ρ (cut (n+1)) (tops f top v k) - δ k) ≤ s := by
  classical
  have hvpre := leader_agree hf hv top hp
  have hl (l : Nat) (hlR : l ≤ R) : leader ρ f top v (cut l) :=
    leader_extend hvpre fun j hj hj' => hh j hj (hj'.trans_le (hcM hlR))
  have hzv (l : Nat) (hnl : n ≤ l) (hlR : l ≤ R) :
      before ρ (cut l) (erased f v) ≤ z :=
    (erased_extend (hcM hnl) (fun j hj hj' => hh j hj (hj'.trans_le (hcM hlR)))).trans_le
      ((erased_agree hf hv).trans_le hz)
  intro i hi
  let P l := n+1 ≤ l ∧ ∀ k ∈ U, δ k ≤ before ρ (cut l) (tops f top v k)
  have hex : ∃ l, P l := by
    refine ⟨R, by omega, ?_⟩
    intro k hk
    rw [before_full ρ hN]
    exact leader_finish hc hne hN (hl R le_rfl) (hzv R hn.le le_rfl) k hk
  let L := Nat.find hex
  let l := L-1
  have hL : P L := Nat.find_spec hex
  have hLR : L ≤ R := Nat.find_min' hex (⟨by omega,fun k hk => by
    rw [before_full ρ hN]
    exact leader_finish hc hne hN (hl R le_rfl) (hzv R hn.le le_rfl) k hk⟩ : P R)
  have hnl : n ≤ l := by have := hL.1; dsimp [l]; omega
  have hlR : l ≤ R := by dsimp [l]; omega
  have hlL : l+1 = L := by have := hL.1; dsimp [l]; omega
  have hlast : ∀ k ∈ U, δ k ≤ before ρ (cut (l+1)) (tops f top v k) := by
    rw [hlL]
    exact hL.2
  obtain ⟨a, haU, hau, hae⟩ : ∃ a ∈ U, before ρ (cut l) (tops f top v a) < δ a ∧
      (l = n → a = i) := by
    by_cases he : l = n
    · refine ⟨i, hSU hi, ?_, fun _ => rfl⟩
      rw [he, tops_agree hf hv]
      exact hu i hi
    · have hno : ¬P l := Nat.find_min hex (show l < L by omega)
      have hex' : ∃ a ∈ U, before ρ (cut l) (tops f top v a) < δ a := by
        by_contra h
        push Not at h
        exact hno ⟨by omega, h⟩
      obtain ⟨a, ha, h⟩ := hex'
      exact ⟨a, ha, h, fun h' => (he h').elim⟩
  obtain ⟨q, hq, hqa, hqz, hqE, hloc, hvals⟩ :=
    strike_finish hc hne hr hf hN (hcM hlR) (hl l hlR) (hzv l hnl hlR) haU hau
  let w k := before ρ (cut (n+1)) (tops f top v k) - δ k
  have hsum : ∀ k ∈ U, δ k + (if k ∈ S.erase i then w k else 0) ≤ cnt (tops f top q k) := by
    intro k hk
    by_cases he : k = a
    · subst k
      by_cases hln : l = n
      · rw [hae hln, if_neg (notMem_erase _ _), Nat.add_zero]
        simpa only [hae hln] using hqa
      · have hm := before_mono ρ (hcM (show n+1 ≤ l by omega)) (tops f top v a)
        have hzero : w a = 0 := by dsimp [w]; omega
        simpa only [hzero, ite_self, Nat.add_zero] using hqa
    · have hm := strike_keeps hb hq he hvals hloc
      have hprev := before_mono ρ (hcM (Nat.succ_le_succ hnl)) (tops f top v k)
      have hlast' := hlast k hk
      change before ρ (cut (n+1)) (tops f top v k) ≤ before ρ (cut (l+1)) (tops f top v k) at hprev
      split
      · dsimp [w]; omega
      · omega
  have H := sum_le_sum hsum
  rw [sum_add_distrib, ← sum_filter] at H
  have heq : U.filter (fun k => k ∈ S.erase i) = S.erase i := by
    ext k
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun hk => hSU (mem_of_mem_erase hk)
  rw [heq] at H
  have H' := (flip_budget U top runner q a (hne a)).trans (hcap q)
  rw [hqz, hqE, hC] at H'
  change U.sum δ + (S.erase i).sum w ≤ U.sum (fun k => cnt (tops f top q k)) at H
  change (S.erase i).sum w ≤ s
  omega

lemma last_reads {cut : Nat → Nat} {R C E z s : Nat} {U S : Finset I} {δ : I → Nat}
    {top runner : I → V}
    (hr : Function.Injective ρ) (hf : ∀ j, Stable ρ (ρ j) (f j))
    (hb : SameBatch (ρ := ρ) (f := f) cut) (hcM : Monotone cut)
    (hN : ∀ j, ρ j < cut (R+1)) (hcap : ReadCap (f := f) C)
    (hC : C = U.sum δ + E + z + s)
    (hc : Certificate f U δ top runner E z) (hne : ∀ i, top i ≠ runner i)
    (hSU : S ⊆ U) {p : Reply J V}
    (hp : leader ρ f top p (cut R)) (hz : before ρ (cut R) (erased f p) ≤ z)
    (hu : ∀ i ∈ S, before ρ (cut R) (tops f top p i) < δ i) :
    (S.card-1)*(E+(z-before ρ (cut R) (erased f p))) ≤ s := by
  classical
  let d := before ρ (cut R) (erased f p)
  obtain ⟨v, hv, hh⟩ := honest_fill hf top (cut R) (cut (R+1)) (hcM (by omega)) p
  have hvpre := leader_agree hf hv top hp
  have hvend := leader_extend hvpre hh
  have hzv : cnt (erased f v) = d := by
    rw [← before_full ρ hN, erased_extend (hcM (by omega)) hh, erased_agree hf hv]
  have hres := leader_finish hc hne hN hvend (by simpa only [before_full ρ hN, hzv] using hz)
  have hmany : ∀ i ∈ S, δ i + (E+(z-d)) ≤ cnt (tops f top v i) := by
    intro i hi
    obtain ⟨q, hq, hqi, hqz, hqE, hloc, _⟩ :=
      strike_finish hc hne hr hf hN (hcM (by omega)) hp hz (hSU hi) (hu i hi)
    let P j := cut R ≤ ρ j ∧ erased f q j
    have hpart : d + cnt P = z := by
      change before ρ (cut R) (erased f p) + cnt P = z
      rw [← erased_agree hf hq, ← hqz, before, ← cnt_union]
      · apply cnt_congr
        intro j
        constructor
        · exact fun h => h.elim And.right And.right
        · intro h
          by_cases hj : ρ j < cut R
          · exact Or.inl ⟨hj,h⟩
          · exact Or.inr ⟨by omega,h⟩
      · exact fun _ hj hk => (Nat.not_le_of_lt hj.1) hk.1
    have hdisj : ∀ j, (tops f top q i j ∨ P j) → ¬ flipped f runner q i j := by
      rintro j (h | h) hf'
      · exact hne i (Option.some.inj (h.2.symm.trans hf'.2))
      · simp [P, erased, hf'.2] at h
    have hcount := calc
      cnt (tops f top q i) + cnt P + cnt (flipped f runner q i) =
          cnt (fun j => (tops f top q i j ∨ P j) ∨ flipped f runner q i j) := by
        rw [cnt_union hdisj, cnt_union]
        exact fun j ht hp => by simp [P, erased, ht.2] at hp
      _ ≤ cnt (tops f top v i) := by
        apply cnt_le
        intro j hj
        have hsame := (hb R q p hq j (hN j)).trans (hb R v p hv j (hN j)).symm
        have query : f j q = some i := by
          rcases hj with (ht | he) | hflip
          · exact ht.1
          · exact hloc j he.1 (Or.inl he.2)
          · exact hflip.1
        have hquery := hsame.symm.trans query
        refine ⟨hquery, ?_⟩
        by_cases hj' : ρ j < cut R
        · have hval := (hv j hj').trans (hq j hj').symm
          rcases hj with (ht | he) | hflip
          · exact hval.trans ht.2
          · exact (Nat.not_le_of_lt hj' he.1).elim
          · have hqpre := leader_agree hf hq top hp
            rcases hqpre.2 j i hj' query with hnone | ht
            · simp [flipped, hnone] at hflip
            · exact (hne i (Option.some.inj (ht.symm.trans hflip.2))).elim
        · simpa [honest,hquery] using hh j (by omega) (hN j)
    rw [hqE] at hcount
    omega
  have hs : ∀ i ∈ U, δ i + (if i ∈ S then E+(z-d) else 0) ≤ cnt (tops f top v i) := by
    intro i hi
    split
    · exact hmany i (by assumption)
    · simpa only [Nat.add_zero] using hres i hi
  have H := sum_le_sum hs
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hSU] at H
  rw [sum_const_nat (fun _ _ => rfl : ∀ i ∈ S, E+(z-d) = E+(z-d))] at H
  have H' := (top_budget U top v).trans (hcap v)
  rw [hzv, hC] at H'
  have hz' : d ≤ z := hz
  have ht : S.card * (E+(z-d)) ≤ E+(z-d)+s := by
    change U.sum δ + S.card * (E+(z-d)) ≤ U.sum (fun i => cnt (tops f top v i)) at H
    omega
  change (S.card-1)*(E+(z-d)) ≤ s
  rw [Nat.sub_mul, Nat.one_mul]
  omega


lemma cnt_mem (A : Finset J) : cnt (fun j => j ∈ A) = A.card := by
  classical
  have h : univ.filter (fun j => j ∈ A) = A := by ext j; simp
  simp [cnt,h]

lemma erase_batch {cut : Nat → Nat} {K : Finset I} {δ : I → Nat} {top : I → V}
    (hf : ∀ j, Stable ρ (ρ j) (f j)) (hb : SameBatch (ρ := ρ) (f := f) cut)
    (hcM : Monotone cut) {n : Nat} {v : Reply J V}
    (hv : leader ρ f top v (cut n))
    (hh : ∀ j, cut n ≤ ρ j → ρ j < cut (n+1) → v j = honest f top j v)
    (hu : ∀ i ∈ K, before ρ (cut n) (tops f top v i) < δ i) :
    ∃ p, leader ρ f top p (cut (n+1)) ∧
      (∀ i ∈ K, before ρ (cut (n+1)) (tops f top p i) < δ i) ∧
      before ρ (cut (n+1)) (erased f p) ≤ before ρ (cut n) (erased f v) +
        K.sum (fun i => 1 + (before ρ (cut (n+1)) (tops f top v i) - δ i)) := by
  classical
  let B (i : I) := (univ : Finset J).filter (fun j =>
    (cut n ≤ ρ j ∧ ρ j < cut (n+1)) ∧ tops f top v i j)
  let needed i := if i ∈ K then before ρ (cut (n+1)) (tops f top v i) + 1 - δ i else 0
  have hsize (i : I) : needed i ≤ (B i).card := by
    by_cases hi : i ∈ K
    · have hsplit : before ρ (cut (n+1)) (tops f top v i) =
          before ρ (cut n) (tops f top v i) + (B i).card := by
        rw [← cnt_mem]
        unfold before
        rw [← cnt_union]
        · apply cnt_congr
          intro j
          simp only [B, mem_filter, mem_univ, true_and]
          have hm := hcM (show n ≤ n+1 by omega)
          constructor
          · rintro ⟨hj,ht⟩
            by_cases he : ρ j < cut n
            · exact Or.inl ⟨he,ht⟩
            · exact Or.inr ⟨⟨by omega,hj⟩,ht⟩
          · rintro (⟨hj,ht⟩ | ⟨⟨_,hj⟩,ht⟩)
            · exact ⟨hj.trans_le hm,ht⟩
            · exact ⟨hj,ht⟩
        · intro j hj hk
          exact (Nat.not_le_of_lt hj.1) ((mem_filter.mp hk).2.1.1)
      have hup := hu i hi
      simp only [needed, if_pos hi]
      omega
    · simp [needed,hi]
  choose A hAB hAc using fun i => exists_subset_card_eq (hsize i)
  let P j := ∃ i ∈ K, j ∈ A i
  let p j := if P j then none else v j
  have hmember {i j} (hj : j ∈ A i) :
      (cut n ≤ ρ j ∧ ρ j < cut (n+1)) ∧ tops f top v i j :=
    (mem_filter.mp (hAB i hj)).2
  have hap : Agree ρ (cut n) p v := by
    intro j hj
    apply if_neg
    rintro ⟨i,hi,hij⟩
    exact (Nat.not_le_of_lt hj) (hmember hij).1.1
  have hb' := hb n p v hap
  have hl := leader_extend hv hh
  have herr : before ρ (cut (n+1)) (erased f p) =
      before ρ (cut (n+1)) (erased f v) + cnt P := by
    unfold before
    rw [← cnt_union]
    · apply cnt_congr
      intro j
      constructor
      · rintro ⟨hj,he⟩
        by_cases hpj : P j
        · exact Or.inr hpj
        · exact Or.inl ⟨hj, by simpa [erased, queried, hb' j hj, p, hpj] using he⟩
      · rintro (⟨hj,he⟩ | hpj)
        · have hn : ¬ P j := by
            rintro ⟨i,hi,hij⟩
            have ht := (hmember hij).2.2
            simp [erased,ht] at he
          exact ⟨hj, by simpa [erased,queried,hb' j hj,p,hn] using he⟩
        · obtain ⟨i,hi,hij⟩ := hpj
          have h := hmember hij
          have hpj' : P j := ⟨i,hi,hij⟩
          exact ⟨h.1.2, by simp [erased,queried,hb' j h.1.2,h.2.1,p,hpj']⟩
    · rintro j ⟨hj,he⟩ ⟨i,hi,hij⟩
      have ht := (hmember hij).2.2
      simp [erased,ht] at he
  have hPc : cnt P = K.sum needed := by
    rw [← sum_cnt K (fun i j => j ∈ A i)
      (fun j i k hi hk => Option.some.inj ((hmember hi).2.1.symm.trans (hmember hk).2.1))]
    exact sum_congr rfl fun i _ => (cnt_mem (A i)).trans (hAc i)
  refine ⟨p, ⟨?_,?_⟩, ?_, ?_⟩
  · intro j hj hq
    by_cases h : P j
    · simp [p,h]
    · simpa [p,h] using hl.1 j hj ((hb' j hj).symm.trans hq)
  · intro j i hj hq
    by_cases h : P j
    · exact Or.inl (by simp [p,h])
    · simpa [p,h] using hl.2 j i hj ((hb' j hj).symm.trans hq)
  · intro i hi
    have hsplit : before ρ (cut (n+1)) (tops f top v i) =
        before ρ (cut (n+1)) (tops f top p i) + (A i).card := by
      rw [← cnt_mem]
      unfold before
      rw [← cnt_union]
      · apply cnt_congr
        intro j
        constructor
        · rintro ⟨hj,hq,ht⟩
          by_cases hx : P j
          · obtain ⟨k,hk,hkj⟩ := hx
            have he := Option.some.inj ((hmember hkj).2.1.symm.trans hq)
            exact Or.inr (he ▸ hkj)
          · exact Or.inl ⟨hj,(hb' j hj).trans hq,by simpa [p,hx] using ht⟩
        · rintro (⟨hj,hq,ht⟩ | hx)
          · have hn : ¬P j := by
              intro he
              simp [p,he] at ht
            exact ⟨hj,(hb' j hj).symm.trans hq,by simpa [p,hn] using ht⟩
          · exact ⟨(hmember hx).1.2, (hmember hx).2⟩
      · rintro j ⟨hj,hq,ht⟩ hx
        have h : P j := ⟨i,hi,hx⟩
        simp [p,h] at ht
    rw [hAc] at hsplit
    simp only [needed, if_pos hi] at hsplit
    omega
  · rw [herr, hPc, erased_extend (hcM (by omega)) hh]
    refine Nat.add_le_add_left (sum_le_sum ?_) _
    intro i hi
    simp only [needed, if_pos hi]
    omega

lemma iterate {cut : Nat → Nat} {R C E z s t : Nat} {U : Finset I} {δ : I → Nat}
    {top runner : I → V}
    (hr : Function.Injective ρ) (hf : ∀ j, Stable ρ (ρ j) (f j))
    (hb : SameBatch (ρ := ρ) (f := f) cut) (hcM : Monotone cut)
    (h0 : cut 0 = 0) (hR : t+1 = R)
    (hN : ∀ j, ρ j < cut R) (hcap : ReadCap (f := f) C)
    (hC : C = U.sum δ + E + z + s)
    (hc : Certificate f U δ top runner E z) (hne : ∀ i, top i ≠ runner i)
    (hδ : ∀ i ∈ U, 0 < δ i) (hU : 2 ≤ U.card)
    (h : Nat → Nat) (hinit : h 0 = U.card)
    (hnext : ∀ j, j < t → 2 ≤ h (j+1) ∧ h (j+1) ≤ h j)
    (hD : (range t).sum (fun j =>
      h (j+1)*(1+s/(h j-1)) + (h (j+1)+s%(h j-1)-h j)) ≤ z) :
    (h t-1)*(E+(z-(range t).sum (fun j =>
      h (j+1)*(1+s/(h j-1)) + (h (j+1)+s%(h j-1)-h j)))) ≤ s := by
  classical
  let fee j := h (j+1)*(1+s/(h j-1)) + (h (j+1)+s%(h j-1)-h j)
  let D n := (range n).sum fee
  have hD' (n) (hn : n ≤ t) : D n ≤ z :=
    (sum_le_sum_of_subset (f := fee) (range_mono hn)).trans hD
  have hsz n (hn : n ≤ t) : 2 ≤ h n := by
    cases n with
    | zero => simpa only [hinit] using hU
    | succ n => exact (hnext n (by omega)).1
  have inv (n : Nat) (hn : n ≤ t) :
      ∃ S ⊆ U, S.card = h n ∧ ∃ p : Reply J V, leader ρ f top p (cut n) ∧
        before ρ (cut n) (erased f p) ≤ D n ∧
        ∀ i ∈ S, before ρ (cut n) (tops f top p i) < δ i := by
    induction n with
    | zero =>
      refine ⟨U, Subset.rfl, hinit.symm, fun _ => none, ?_, ?_, ?_⟩
      · rw [h0]
        exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim,
          fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
      · have hh : before ρ (cut 0) (erased f (fun _ => none)) = 0 := by
          rw [h0]
          exact (cnt_congr (q := fun _ : J => False) (by simp)).trans cnt_false
        rw [hh]
        exact Nat.zero_le _
      · intro i hi
        have hh : before ρ (cut 0) (tops f top (fun _ => none) i) = 0 := by
          rw [h0]
          exact (cnt_congr (q := fun _ : J => False) (by simp)).trans cnt_false
        simpa only [hh] using hδ i hi
    | succ n ih =>
      have hn' : n < t := by omega
      have hnR : n < R := by omega
      obtain ⟨S,hSU,hS,p,hp,hzp,hu⟩ := ih hn'.le
      have hz := hzp.trans (hD' n hn'.le)
      obtain ⟨v,hv,hh⟩ := honest_fill hf top (cut n) (cut R) (hcM hnR.le) p
      let w i := before ρ (cut (n+1)) (tops f top v i) - δ i
      have hw : ∀ i ∈ S, (S.erase i).sum w ≤ s :=
        step_excess hr hf hb hcM hN hcap hC hc hne hSU hnR hp hz hu hv hh
      obtain ⟨K,hKS,hK,hfee⟩ := choose_small S w (h (n+1)) s
        (hS.symm ▸ hsz n hn'.le) (hS.symm ▸ (hnext n hn').2) hw
      rw [hS] at hfee
      have hvu : ∀ i ∈ K, before ρ (cut n) (tops f top v i) < δ i := by
        intro i hi
        rw [tops_agree hf hv]
        exact hu i (hKS hi)
      obtain ⟨q,hq,hqu,hqz⟩ :=
        erase_batch hf hb hcM (leader_agree hf hv top hp)
          (fun j hj hj' => hh j hj (hj'.trans_le (hcM (by omega)))) hvu
      refine ⟨K,hKS.trans hSU,hK,q,hq,?_,hqu⟩
      rw [erased_agree hf hv] at hqz
      exact hqz.trans (by
        change _ ≤ (range (n+1)).sum fee
        rw [sum_range_succ]
        exact Nat.add_le_add hzp hfee)
  obtain ⟨S,hSU,hS,p,hp,hzp,hu⟩ := inv t le_rfl
  rw [← hR] at hN
  have hh := last_reads hr hf hb hcM hN hcap hC hc hne hSU hp (hzp.trans hD) hu
  rw [hS] at hh
  exact le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.sub_le_sub_left hzp z) E)) hh


end

end PEqualNP.Outside.L_lib_2138

open PEqualNP.Outside.L_lib_2138 in
theorem PEqualNP.Outside.L_lib_2138 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m a e z : Nat, 0 < m → 2 ≤ a →
let I := Fin m
let V := Fin a
let Word := I → V
∀ (c : I → V → Nat) (top runner : Word),
(∀ i, top i ≠ runner i ∧ (∀ v, c i v ≤ c i (top i)) ∧
  ∀ v, v ≠ top i → c i v ≤ c i (runner i)) →
let past := fun x : Word => Finset.univ.sum (fun i : I => Finset.univ.sum (c i) - c i (x i))
past top ≤ e →
let E := e-past top
let gap := fun i => c i (top i)-c i (runner i)
let solve := fun (rounds cap : Nat) =>
  let J := Fin rounds × Fin cap
  let T := J → Option V
  ∃ (f : J → T → Option I) (decode : T → Word),
    (∀ j : J, ∀ s t : T, (∀ h : J, h.1 < j.1 → s h = t h) → f j s = f j t) ∧
    (∀ t : T, ((Finset.univ : Finset J).filter (fun j => (f j t).isSome)).card ≤ cap) ∧
    ∀ x : Word, ∀ t : T, (∀ j, f j t = none → t j = none) →
      ((Finset.univ : Finset J).filter (fun j => (f j t).isSome ∧ (t j).isNone)).card ≤ z →
      past x + ((Finset.univ : Finset J).filter (fun j => (t j).isSome ∧
        ∃ i, f j t = some i ∧ t j ≠ some (x i))).card ≤ e →
      decode t = x
let U := (Finset.univ : Finset I).filter (fun i => gap i ≤ E)
let price := if U.Nonempty then U.sum (fun i => E+1-gap i) + E+z else 0
∀ t s : Nat, 2 ≤ U.card → solve (t+1) (price+s) →
∀ h : Nat → Nat, h 0 = U.card →
(∀ j : Nat, j < t → 2 ≤ h (j+1) ∧ h (j+1) ≤ h j) →
let fee := fun (u k : Nat) =>
  k*(1+s/(u-1)) + (k + s % (u-1) - u)
let D := (Finset.range t).sum (fun j => fee (h j) (h (j+1)))
D ≤ z → (h t-1)*(E+(z-D)) ≤ s := by
  classical
  intro m a e z hm ha I V Word c top runner htop past hpast E gap solve U price
    t s hU hsolve h hinit hnext fee D hD
  obtain ⟨f, decode, hf, hcap, hdecode⟩ := hsolve
  let C := price+s
  let J := Fin (t+1) × Fin C
  let ρ (j : J) := j.1.val * C + j.2.val
  let cut n := n*C
  let δ i := E+1-gap i
  have hmem (i : I) : i ∈ U ↔ gap i ≤ E := by simp [U]
  have hδ (i : I) (hi : i ∈ U) : 0 < δ i := by
    have := (hmem i).mp hi
    dsimp [δ]
    omega
  have hN' (j : J) : ρ j < cut (j.1.val+1) := by
    change j.1.val*C+j.2.val < (j.1.val+1)*C
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left j.2.isLt _
  have hcM : Monotone cut := fun _ _ hh => Nat.mul_le_mul_right C hh
  have hlt {j k : J} (hh : j.1 < k.1) : ρ j < ρ k :=
    (hN' j).trans_le ((hcM (show j.1.val+1 ≤ k.1.val from hh)).trans (Nat.le_add_right _ _))
  have hr : Function.Injective ρ := by
    intro j k hj
    have hh : j.1 = k.1 := by
      rcases lt_trichotomy j.1 k.1 with hh | hh | hh
      · exact (ne_of_lt (hlt hh) hj).elim
      · exact hh
      · exact (ne_of_lt (hlt hh) hj.symm).elim
    apply Prod.ext hh
    apply Fin.ext
    dsimp [ρ] at hj
    rw [hh] at hj
    exact Nat.add_left_cancel hj
  have hcut (j : J) (n : Nat) : ρ j < cut n ↔ j.1.val < n := by
    constructor
    · intro hj
      by_contra hh
      exact (Nat.not_lt_of_ge ((hcM (Nat.le_of_not_gt hh)).trans (Nat.le_add_right _ _))) hj
    · intro hj
      exact (hN' j).trans_le (hcM hj)
  have hN (j : J) : ρ j < cut (t+1) := (hcut j _).mpr j.1.isLt
  have hstable (j : J) : Stable ρ (ρ j) (f j) := by
    intro p q hp
    exact hf j p q fun k hk => hp k (hlt hk)
  have hbatch : SameBatch (ρ := ρ) (f := f) cut := by
    intro n p q hp j hj
    apply hf j p q
    intro k hk
    apply hp
    have h₁ := (hcut j _).mp hj
    exact (hcut k _).mpr (show k.1.val < n by have h₂ : k.1.val < j.1.val := hk; omega)
  have hcap' : ReadCap (f := f) C := by
    intro p
    convert hcap p using 1
    unfold cnt
    congr 1
  have hC : C = U.sum δ + E + z + s := by
    have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    simp [C,price,hne,δ,Nat.add_assoc]
  have cert : Certificate f U δ top runner E z := by
    intro p i hi hv hz hb
    let x := Function.update top i (runner i)
    have hne : top i ≠ runner i := (htop i).1
    have heq : past x = past top + gap i := by
      let A (k : I) := (Finset.univ : Finset V).sum (c k)
      let rest := (Finset.univ : Finset I).erase i
      have hrest : rest.sum (fun k => A k - c k (x k)) =
          rest.sum (fun k => A k - c k (top k)) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hk' : k ≠ i := (Finset.mem_erase.mp hk).1
        simp [x, Function.update_of_ne hk']
      have hx := Finset.sum_erase_add (Finset.univ : Finset I)
        (fun k => A k - c k (x k)) (Finset.mem_univ i)
      have ht := Finset.sum_erase_add (Finset.univ : Finset I)
        (fun k => A k - c k (top k)) (Finset.mem_univ i)
      change rest.sum (fun k => A k-c k (x k)) + (A i-c i (x i)) = past x at hx
      change rest.sum (fun k => A k-c k (top k)) + (A i-c i (top i)) = past top at ht
      have hxi : x i = runner i := by simp [x]
      rw [hrest, hxi] at hx
      have hle : c i (top i) ≤ A i :=
        Finset.single_le_sum (fun v _ => Nat.zero_le (c i v)) (Finset.mem_univ (top i))
      have hle' := (htop i).2.1 (runner i)
      dsimp [gap]
      omega
    have ht' : past top + cnt (bad f top p) ≤ e := by
      have he : E = e-past top := rfl
      omega
    have hdec (x : Word) (hx : past x + cnt (bad f x p) ≤ e) : decode p = x := by
      apply hdecode x p hv
      · convert hz using 1
        unfold cnt
        congr 1
      · convert hx using 1
        congr 1
    have htdec : decode p = top := hdec top ht'
    by_contra hbad
    have hb' : past x + cnt (bad f x p) ≤ e := by
      change ¬ δ i ≤ cnt (bad f x p) at hbad
      have he : E = e-past top := rfl
      have hgi := (hmem i).mp hi
      have hdi : δ i = E+1-gap i := rfl
      omega
    have hxdec : decode p = x := hdec x hb'
    have hxi := congrFun (htdec.symm.trans hxdec) i
    exact hne (by simpa [x] using hxi)
  exact iterate hr hstable hbatch hcM (Nat.zero_mul C) rfl hN hcap' hC cert
    (fun i => (htop i).1) hδ hU h hinit hnext hD
