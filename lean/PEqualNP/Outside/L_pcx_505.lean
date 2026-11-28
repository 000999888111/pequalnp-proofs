import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_505

noncomputable section

private def anc {m : Nat} (par : Fin (m + 1) → Fin (m + 1)) (x u : Fin (m + 1)) : Prop :=
  ∃ d : Nat, (par^[d]) x = u

private noncomputable def subRows {n m : Nat} (par : Fin (m + 1) → Fin (m + 1)) (home : Fin n → Fin (m + 1))
    (u : Fin (m + 1)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => anc par (home i) u)

private def countVal (n a b : Nat) : Nat :=
  (if 0 < a then 1 else 0) + (if 0 < b then 1 else 0) +
    (Finset.univ : Finset (Fin a)).sum (fun i =>
      (Finset.univ : Finset (Fin b)).sum (fun j => n.choose (i.val + j.val + 1)))

private noncomputable def widthVal {n m : Nat} (par : Fin (m + 1) → Fin (m + 1)) (home : Fin n → Fin (m + 1))
    (u : Fin (m + 1)) : Nat :=
  if u = 0 then 0 else Nat.clog 3 (countVal n (subRows par home u).card (n - (subRows par home u).card))

private theorem par_iter_le {m : Nat} (par : Fin (m + 1) → Fin (m + 1))
    (hpar0 : par 0 = 0) (hpar_lt : ∀ u, u ≠ 0 → par u < u) :
    ∀ d x, ((par^[d]) x).val ≤ x.val := by
  intro d
  induction d with
  | zero => intro x; exact le_rfl
  | succ d ih =>
    intro x
    rw [Function.iterate_succ_apply']
    have h1 := ih x
    by_cases h0 : (par^[d]) x = 0
    · rw [h0, hpar0]; exact Nat.zero_le _
    · have h2 := hpar_lt ((par^[d]) x) h0
      exact le_trans (le_of_lt h2) h1

private theorem anc_val_le {m : Nat} (par : Fin (m + 1) → Fin (m + 1))
    (hpar0 : par 0 = 0) (hpar_lt : ∀ u, u ≠ 0 → par u < u) {x u : Fin (m + 1)} :
    anc par x u → u.val ≤ x.val := by
  rintro ⟨d, rfl⟩
  exact par_iter_le par hpar0 hpar_lt d x

private theorem anc_trans {m : Nat} (par : Fin (m + 1) → Fin (m + 1)) {x y z : Fin (m + 1)} :
    anc par x y → anc par y z → anc par x z := by
  rintro ⟨d1, rfl⟩ ⟨d2, rfl⟩
  exact ⟨d2 + d1, by rw [Function.iterate_add_apply]⟩

private theorem anc_total_of_common {m : Nat} (par : Fin (m + 1) → Fin (m + 1))
    {x u v : Fin (m + 1)} (hu : anc par x u) (hv : anc par x v) :
    anc par u v ∨ anc par v u := by
  rcases hu with ⟨d1, rfl⟩
  rcases hv with ⟨d2, rfl⟩
  by_cases h : d1 ≤ d2
  · left
    refine ⟨d2 - d1, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]
  · right
    refine ⟨d1 - d2, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_not_ge h)]

private theorem anc_par_of_ne {m : Nat} (par : Fin (m + 1) → Fin (m + 1))
    {x u : Fin (m + 1)} (h : anc par x u) (hne : x ≠ u) : anc par (par x) u := by
  rcases h with ⟨d, hd⟩
  cases d with
  | zero => exact absurd hd hne
  | succ d =>
    rw [Function.iterate_succ_apply] at hd
    exact ⟨d, hd⟩

private theorem subRows_subset_of_par {n m : Nat} (par : Fin (m + 1) → Fin (m + 1))
    (home : Fin n → Fin (m + 1)) {u v : Fin (m + 1)} (h : par v = u) :
    subRows par home v ⊆ subRows par home u := by
  classical
  intro i hi
  simp only [subRows, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact anc_trans par hi ⟨1, by simpa using h⟩

private theorem subRows_disjoint_frontier {n m : Nat} (par : Fin (m + 1) → Fin (m + 1))
    (home : Fin n → Fin (m + 1))
    (hpar0 : par 0 = 0) (hpar_lt : ∀ u, u ≠ 0 → par u < u)
    {u v : Fin (m + 1)} (huv : u.val < v.val) (hpv : (par v).val < u.val) :
    Disjoint (subRows par home u) (subRows par home v) := by
  classical
  rw [Finset.disjoint_left]
  intro i hiu hiv
  simp only [subRows, Finset.mem_filter, Finset.mem_univ, true_and] at hiu hiv
  rcases anc_total_of_common par hiu hiv with h1 | h2
  · have := anc_val_le par hpar0 hpar_lt h1; omega
  · have hne : v ≠ u := fun heq => by subst heq; omega
    have h3 := anc_par_of_ne par h2 hne
    have h4 := anc_val_le par hpar0 hpar_lt h3
    omega

private def colex (n : Nat) (D : Finset (Fin n)) : Nat :=
  Finset.univ.sum fun t : Fin n =>
    if t ∈ D then Nat.choose t.val (D.filter (fun u => u ≤ t)).card else 0

private def dropFin {n : Nat} (D : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter (fun t : Fin n => t.castSucc ∈ D)

private theorem card_dropFin_of_not_mem {n : Nat} (D : Finset (Fin (n + 1))) (h : Fin.last n ∉ D) :
    (dropFin D).card = D.card := by
  refine Finset.card_bij (fun t _ => t.castSucc) ?_ ?_ ?_
  · intro t ht; exact (Finset.mem_filter.mp ht).2
  · intro a _ b _ hab; exact Fin.castSucc_injective n hab
  · intro x hx
    have hne : x ≠ Fin.last n := fun heq => h (heq ▸ hx)
    have hlt : x.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp x.isLt) (fun heq => hne (Fin.ext heq))
    have hcast : (⟨x.val, hlt⟩ : Fin n).castSucc = x := Fin.ext rfl
    exact ⟨⟨x.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcast.symm ▸ hx⟩, hcast⟩

private theorem card_dropFin_of_mem {n : Nat} (D : Finset (Fin (n + 1))) (h : Fin.last n ∈ D) :
    (dropFin D).card + 1 = D.card := by
  have h1 : (dropFin D).card = (D.erase (Fin.last n)).card := by
    refine Finset.card_bij (fun t _ => t.castSucc) ?_ ?_ ?_
    · intro t ht
      exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last t, (Finset.mem_filter.mp ht).2⟩
    · intro a _ b _ hab; exact Fin.castSucc_injective n hab
    · intro x hx
      obtain ⟨hne, hxD⟩ := Finset.mem_erase.mp hx
      have hlt : x.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp x.isLt) (fun heq => hne (Fin.ext heq))
      have hcast : (⟨x.val, hlt⟩ : Fin n).castSucc = x := Fin.ext rfl
      exact ⟨⟨x.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcast.symm ▸ hxD⟩, hcast⟩
  rw [h1, Finset.card_erase_add_one h]

private theorem colex_succ_eq {n : Nat} (D : Finset (Fin (n + 1))) :
    colex (n + 1) D = colex n (dropFin D) + (if Fin.last n ∈ D then Nat.choose n D.card else 0) := by
  unfold colex
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t.castSucc ∈ D
    · have ht' : t ∈ dropFin D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
      rw [ite_eq_left ht, ite_eq_left ht']
      congr 1
      symm
      refine Finset.card_bij (fun u _ => u.castSucc) ?_ ?_ ?_
      · intro u hu
        obtain ⟨huD, hule⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp huD).2, Fin.castSucc_le_castSucc_iff.mpr hule⟩
      · intro a _ b _ hab; exact Fin.castSucc_injective n hab
      · intro x hx
        obtain ⟨hxD, hxle⟩ := Finset.mem_filter.mp hx
        have hlt : x.val < n := lt_of_le_of_lt hxle t.isLt
        have hcast : (⟨x.val, hlt⟩ : Fin n).castSucc = x := Fin.ext rfl
        exact ⟨⟨x.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcast.symm ▸ hxD⟩, hxle⟩, hcast⟩
    · have ht' : t ∉ dropFin D := fun h => ht (Finset.mem_filter.mp h).2
      rw [ite_eq_right ht, ite_eq_right ht']
  · by_cases hlast : Fin.last n ∈ D
    · rw [ite_eq_left hlast, ite_eq_left hlast]
      have hfilt : D.filter (fun u => u ≤ Fin.last n) = D := by
        ext u; simp [Fin.le_last]
      rw [hfilt]; rfl
    · rw [ite_eq_right hlast, ite_eq_right hlast]

private theorem colex_lt (n : Nat) (D : Finset (Fin n)) : colex n D < Nat.choose n D.card := by
  induction n with
  | zero =>
    have hD : D = ∅ := Finset.eq_empty_of_isEmpty D
    subst hD
    simp [colex]
  | succ n ih =>
    rw [colex_succ_eq]
    by_cases hlast : Fin.last n ∈ D
    · rw [ite_eq_left hlast]
      have hcard := card_dropFin_of_mem D hlast
      have hih := ih (dropFin D)
      rw [← hcard, Nat.choose_succ_succ]
      simp only [Nat.succ_eq_add_one]
      omega
    · rw [ite_eq_right hlast, add_zero]
      have hcard := card_dropFin_of_not_mem D hlast
      have hih := ih (dropFin D)
      rw [← hcard]
      have hle : Nat.choose n (dropFin D).card ≤ Nat.choose (n + 1) (dropFin D).card := by
        cases h : (dropFin D).card with
        | zero => simp
        | succ k => rw [Nat.choose_succ_succ]; simp only [Nat.succ_eq_add_one]; omega
      omega

private theorem dropFin_ext {n : Nat} {D1 D2 : Finset (Fin (n + 1))}
    (hdrop : dropFin D1 = dropFin D2) (hlast : Fin.last n ∈ D1 ↔ Fin.last n ∈ D2) : D1 = D2 := by
  ext x
  by_cases hx : x = Fin.last n
  · subst hx; exact hlast
  · have hlt : x.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp x.isLt) (fun heq => hx (Fin.ext heq))
    have hcast : (⟨x.val, hlt⟩ : Fin n).castSucc = x := Fin.ext rfl
    have h1 : (⟨x.val, hlt⟩ : Fin n) ∈ dropFin D1 ↔ x ∈ D1 := by
      simp [dropFin, hcast]
    have h2 : (⟨x.val, hlt⟩ : Fin n) ∈ dropFin D2 ↔ x ∈ D2 := by
      simp [dropFin, hcast]
    rw [← h1, ← h2, hdrop]

private theorem colex_inj (n : Nat) (D1 D2 : Finset (Fin n))
    (hcard : D1.card = D2.card) (heq : colex n D1 = colex n D2) : D1 = D2 := by
  induction n with
  | zero => ext x; exact x.elim0
  | succ n ih =>
    rw [colex_succ_eq, colex_succ_eq] at heq
    by_cases h1 : Fin.last n ∈ D1 <;> by_cases h2 : Fin.last n ∈ D2
    · rw [ite_eq_left h1, ite_eq_left h2, hcard] at heq
      have hc1 := card_dropFin_of_mem D1 h1
      have hc2 := card_dropFin_of_mem D2 h2
      have hdrop := ih (dropFin D1) (dropFin D2) (by omega) (by omega)
      exact dropFin_ext hdrop (by simp [h1, h2])
    · rw [ite_eq_left h1, ite_eq_right h2, add_zero] at heq
      have hc2 := card_dropFin_of_not_mem D2 h2
      have hlt := colex_lt n (dropFin D2)
      rw [hc2, ← hcard] at hlt
      omega
    · rw [ite_eq_right h1, ite_eq_left h2, add_zero] at heq
      have hc1 := card_dropFin_of_not_mem D1 h1
      have hlt := colex_lt n (dropFin D1)
      rw [hc1, hcard] at hlt
      omega
    · rw [ite_eq_right h1, ite_eq_right h2, add_zero, add_zero] at heq
      have hc1 := card_dropFin_of_not_mem D1 h1
      have hc2 := card_dropFin_of_not_mem D2 h2
      have hdrop := ih (dropFin D1) (dropFin D2) (by omega) heq
      exact dropFin_ext hdrop (by simp [h1, h2])

private def blockStart (n b p0 q0 : Nat) : Nat :=
  (Finset.range p0).sum (fun i => (Finset.range b).sum (fun j => n.choose (i + j + 1))) +
    (Finset.range q0).sum (fun j => n.choose (p0 + j + 1))

private theorem sum_range_mono {f : Nat → Nat} {a b : Nat} (h : a ≤ b) :
    (Finset.range a).sum f ≤ (Finset.range b).sum f :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

private theorem blockStart_add_le_total (n a b p0 q0 : Nat) (hp : p0 < a) (hq : q0 < b) :
    blockStart n b p0 q0 + n.choose (p0 + q0 + 1) ≤
      (Finset.range a).sum (fun i => (Finset.range b).sum (fun j => n.choose (i + j + 1))) := by
  unfold blockStart
  have hq_le : (Finset.range q0).sum (fun j => n.choose (p0 + j + 1)) + n.choose (p0 + q0 + 1) ≤
      (Finset.range b).sum (fun j => n.choose (p0 + j + 1)) := by
    rw [← Finset.sum_range_succ (fun j => n.choose (p0 + j + 1)) q0]
    exact sum_range_mono (Nat.succ_le_of_lt hq)
  have hp_le : (Finset.range p0).sum (fun i => (Finset.range b).sum (fun j => n.choose (i + j + 1))) +
      (Finset.range b).sum (fun j => n.choose (p0 + j + 1)) ≤
      (Finset.range a).sum (fun i => (Finset.range b).sum (fun j => n.choose (i + j + 1))) := by
    rw [← Finset.sum_range_succ (fun i => (Finset.range b).sum (fun j => n.choose (i + j + 1))) p0]
    exact sum_range_mono (Nat.succ_le_of_lt hp)
  omega

private theorem blockStart_lt_step (n b p0 q0 p1 q1 : Nat) (hq0 : q0 < b)
    (hlt : p0 < p1 ∨ (p0 = p1 ∧ q0 < q1)) :
    blockStart n b p0 q0 + n.choose (p0 + q0 + 1) ≤ blockStart n b p1 q1 := by
  rcases hlt with hp | ⟨rfl, hq⟩
  · have h1 := blockStart_add_le_total n p1 b p0 q0 hp hq0
    unfold blockStart at h1 ⊢
    omega
  · unfold blockStart
    have hq_le : (Finset.range q0).sum (fun j => n.choose (p0 + j + 1)) + n.choose (p0 + q0 + 1) ≤
        (Finset.range q1).sum (fun j => n.choose (p0 + j + 1)) := by
      rw [← Finset.sum_range_succ (fun j => n.choose (p0 + j + 1)) q0]
      exact sum_range_mono (Nat.succ_le_of_lt hq)
    omega

private theorem countVal_eq_range (n a b : Nat) :
    countVal n a b = (if 0 < a then 1 else 0) + (if 0 < b then 1 else 0) +
      (Finset.range a).sum (fun i => (Finset.range b).sum (fun j => n.choose (i + j + 1))) := by
  unfold countVal
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i => (Finset.univ : Finset (Fin b)).sum (fun j => n.choose (i + j.val + 1))) a]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Fin.sum_univ_eq_sum_range (fun j => n.choose (i + j + 1)) b

private def offsetPQ (n a b p q : Nat) : Nat :=
  if q = 0 then 0
  else if p = 0 then (if 0 < a then 1 else 0)
  else (if 0 < a then 1 else 0) + (if 0 < b then 1 else 0) + blockStart n b (p - 1) (q - 1)

private def labelIdx (n : Nat) (R I C : Finset (Fin n)) : Nat :=
  let a := R.card
  let b := n - a
  let p := (I ∩ R).card
  let q := (I \ R).card
  offsetPQ n a b p q + if 0 < p ∧ 0 < q then colex n (Finset.univ \ C) else 0

private theorem card_inter_add_sdiff {n : Nat} (I R : Finset (Fin n)) :
    (I ∩ R).card + (I \ R).card = I.card := by
  have h := Finset.card_sdiff_add_card_inter I R
  omega

private theorem card_sdiff_le_compl {n : Nat} (I R : Finset (Fin n)) :
    (I \ R).card ≤ n - R.card := by
  have hsub : I \ R ⊆ Finset.univ \ R := Finset.sdiff_subset_sdiff (Finset.subset_univ I) (subset_refl R)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ, Fintype.card_fin] at hle
  exact hle

private theorem card_inter_le_right {n : Nat} (I R : Finset (Fin n)) :
    (I ∩ R).card ≤ R.card :=
  Finset.card_le_card Finset.inter_subset_right

private theorem card_compl_eq {n : Nat} (C : Finset (Fin n)) :
    (Finset.univ \ C).card = n - C.card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, Fintype.card_fin]

private theorem labelIdx_lt {n : Nat} (R I C : Finset (Fin n)) (hIC : I.card + C.card = n + 1) :
    labelIdx n R I C < countVal n R.card (n - R.card) := by
  rw [countVal_eq_range]
  dsimp only [labelIdx, offsetPQ]
  set a := R.card
  set b := n - a
  set p := (I ∩ R).card
  set q := (I \ R).card
  have hpq : p + q = I.card := card_inter_add_sdiff I R
  have hI_le : I.card ≤ n := by
    calc I.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  have hC_le : C.card ≤ n := by
    calc C.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  have hpa : p ≤ a := card_inter_le_right I R
  have hqb : q ≤ b := card_sdiff_le_compl I R
  by_cases hq0 : q = 0
  · have hp_pos : 0 < p := by omega
    have ha_pos : 0 < a := by omega
    have hnot : ¬(0 < p ∧ 0 < q) := by omega
    rw [ite_eq_left hq0, ite_eq_right hnot, ite_eq_left ha_pos]
    omega
  · rw [ite_eq_right hq0]
    by_cases hp0 : p = 0
    · have hq_pos : 0 < q := by omega
      have hb_pos : 0 < b := by omega
      have hnot : ¬(0 < p ∧ 0 < q) := by omega
      rw [ite_eq_left hp0, ite_eq_right hnot, ite_eq_left hb_pos]
      omega
    · rw [ite_eq_right hp0]
      have hpos : 0 < p ∧ 0 < q := ⟨by omega, by omega⟩
      rw [ite_eq_left hpos]
      have hlt_c := colex_lt n (Finset.univ \ C)
      rw [card_compl_eq C] at hlt_c
      have hsub_eq : n - C.card = (p - 1) + (q - 1) + 1 := by omega
      rw [hsub_eq] at hlt_c
      have htot := blockStart_add_le_total n a b (p - 1) (q - 1) (by omega) (by omega)
      omega

private theorem labelIdx_eq_cases {n : Nat} (R I1 C1 I2 C2 : Finset (Fin n))
    (h1 : I1.card + C1.card = n + 1) (h2 : I2.card + C2.card = n + 1)
    (heq : labelIdx n R I1 C1 = labelIdx n R I2 C2) :
    (I1 ⊆ R ∧ I2 ⊆ R) ∨
    (Disjoint I1 R ∧ Disjoint I2 R) ∨
    ((I1 ∩ R).card = (I2 ∩ R).card ∧ (I1 \ R).card = (I2 \ R).card ∧ C1 = C2 ∧
      0 < (I1 ∩ R).card ∧ 0 < (I1 \ R).card) := by
  dsimp only [labelIdx, offsetPQ] at heq
  set a := R.card
  set b := n - a
  set p1 := (I1 ∩ R).card
  set q1 := (I1 \ R).card
  set p2 := (I2 ∩ R).card
  set q2 := (I2 \ R).card
  have hpq1 : p1 + q1 = I1.card := card_inter_add_sdiff I1 R
  have hpq2 : p2 + q2 = I2.card := card_inter_add_sdiff I2 R
  have hC1_le : C1.card ≤ n := by
    calc C1.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  have hC2_le : C2.card ≤ n := by
    calc C2.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  have hI1_le : I1.card ≤ n := by
    calc I1.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  have hI2_le : I2.card ≤ n := by
    calc I2.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  have hp1a : p1 ≤ a := card_inter_le_right I1 R
  have hq1b : q1 ≤ b := card_sdiff_le_compl I1 R
  have hp2a : p2 ≤ a := card_inter_le_right I2 R
  have hq2b : q2 ≤ b := card_sdiff_le_compl I2 R
  by_cases hq10 : q1 = 0 <;> by_cases hq20 : q2 = 0
  · left
    exact ⟨Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hq10),
           Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hq20)⟩
  · exfalso
    have ha_pos : 0 < a := by omega
    have hnot1 : ¬(0 < p1 ∧ 0 < q1) := by omega
    rw [ite_eq_left hq10, ite_eq_right hnot1, ite_eq_right hq20] at heq
    by_cases hp20 : p2 = 0
    · have hnot2 : ¬(0 < p2 ∧ 0 < q2) := by omega
      rw [ite_eq_left hp20, ite_eq_right hnot2, ite_eq_left ha_pos] at heq
      omega
    · rw [ite_eq_right hp20, ite_eq_left ha_pos] at heq
      omega
  · exfalso
    have ha_pos : 0 < a := by omega
    have hnot2 : ¬(0 < p2 ∧ 0 < q2) := by omega
    rw [ite_eq_right hq10, ite_eq_left hq20, ite_eq_right hnot2] at heq
    by_cases hp10 : p1 = 0
    · have hnot1 : ¬(0 < p1 ∧ 0 < q1) := by omega
      rw [ite_eq_left hp10, ite_eq_right hnot1, ite_eq_left ha_pos] at heq
      omega
    · rw [ite_eq_right hp10, ite_eq_left ha_pos] at heq
      omega
  · rw [ite_eq_right hq10, ite_eq_right hq20] at heq
    by_cases hp10 : p1 = 0 <;> by_cases hp20 : p2 = 0
    · right; left
      exact ⟨Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hp10),
             Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hp20)⟩
    · exfalso
      have hb_pos : 0 < b := by omega
      have hnot1 : ¬(0 < p1 ∧ 0 < q1) := by omega
      rw [ite_eq_left hp10, ite_eq_right hnot1, ite_eq_right hp20, ite_eq_left hb_pos] at heq
      omega
    · exfalso
      have hb_pos : 0 < b := by omega
      have hnot2 : ¬(0 < p2 ∧ 0 < q2) := by omega
      rw [ite_eq_right hp10, ite_eq_left hp20, ite_eq_right hnot2, ite_eq_left hb_pos] at heq
      omega
    · right; right
      have hpos1 : 0 < p1 ∧ 0 < q1 := ⟨by omega, by omega⟩
      have hpos2 : 0 < p2 ∧ 0 < q2 := ⟨by omega, by omega⟩
      rw [ite_eq_right hp10, ite_eq_right hp20, ite_eq_left hpos1, ite_eq_left hpos2] at heq
      have hlt1 := colex_lt n (Finset.univ \ C1)
      have hlt2 := colex_lt n (Finset.univ \ C2)
      rw [card_compl_eq C1] at hlt1
      rw [card_compl_eq C2] at hlt2
      have hs1 : n - C1.card = (p1 - 1) + (q1 - 1) + 1 := by omega
      have hs2 : n - C2.card = (p2 - 1) + (q2 - 1) + 1 := by omega
      rw [hs1] at hlt1
      rw [hs2] at hlt2
      have hpeq : p1 = p2 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := blockStart_lt_step n b (p1 - 1) (q1 - 1) (p2 - 1) (q2 - 1) (by omega) (Or.inl (by omega))
          omega
        · have := blockStart_lt_step n b (p2 - 1) (q2 - 1) (p1 - 1) (q1 - 1) (by omega) (Or.inl (by omega))
          omega
      have hqeq : q1 = q2 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := blockStart_lt_step n b (p1 - 1) (q1 - 1) (p2 - 1) (q2 - 1) (by omega) (Or.inr ⟨by omega, by omega⟩)
          omega
        · have := blockStart_lt_step n b (p2 - 1) (q2 - 1) (p1 - 1) (q1 - 1) (by omega) (Or.inr ⟨by omega, by omega⟩)
          omega
      have hcolex_eq : colex n (Finset.univ \ C1) = colex n (Finset.univ \ C2) := by
        rw [hpeq, hqeq] at heq; omega
      have hcompl_card : (Finset.univ \ C1).card = (Finset.univ \ C2).card := by
        rw [card_compl_eq C1, card_compl_eq C2]; omega
      have hcompl_eq := colex_inj n (Finset.univ \ C1) (Finset.univ \ C2) hcompl_card hcolex_eq
      have hCeq : C1 = C2 := by
        ext j
        have := Finset.ext_iff.mp hcompl_eq j
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at this
        tauto
      exact ⟨hpeq, hqeq, hCeq, hpos1.1, hpos1.2⟩

private theorem labelIdx_eq_of_parts {n : Nat} (R I1 C1 I2 C2 : Finset (Fin n))
    (hp : (I1 ∩ R).card = (I2 ∩ R).card) (hq : (I1 \ R).card = (I2 \ R).card) (hC : C1 = C2) :
    labelIdx n R I1 C1 = labelIdx n R I2 C2 := by
  dsimp only [labelIdx]
  rw [hp, hq, hC]

private theorem countVal_le_pow3 (n a b : Nat) (ha : a ≤ n) (_hb : b ≤ n) :
    countVal n a b ≤ 3 ^ (n + 2) := by
  rw [countVal_eq_range]
  have hinner : ∀ i, (Finset.range b).sum (fun j => n.choose (i + j + 1)) ≤ 2 ^ n := by
    intro i
    calc (Finset.range b).sum (fun j => n.choose (i + j + 1))
        ≤ (Finset.range (n + 1)).sum (fun k => n.choose k) := by
          have hsub : (Finset.range b).image (fun j => i + j + 1) ⊆ Finset.range (n + 1) ∪ (Finset.range b).image (fun j => i + j + 1) :=
            Finset.subset_union_right
          have h1 : (Finset.range b).sum (fun j => n.choose (i + j + 1)) =
              ((Finset.range b).image (fun j => i + j + 1)).sum (fun k => n.choose k) := by
            rw [Finset.sum_image]
            intro x _ y _ hxy; dsimp only at hxy; omega
          rw [h1]
          have hzero : ∀ k ∈ (Finset.range b).image (fun j => i + j + 1), k ∉ Finset.range (n + 1) → n.choose k = 0 := by
            intro k _ hk
            rw [Finset.mem_range] at hk
            exact Nat.choose_eq_zero_of_lt (by omega)
          calc ((Finset.range b).image (fun j => i + j + 1)).sum (fun k => n.choose k)
              = (((Finset.range b).image (fun j => i + j + 1)).filter (fun k => k ∈ Finset.range (n + 1))).sum (fun k => n.choose k) := by
                symm
                refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hkf => ?_
                exact hzero k hk (fun hmem => hkf (Finset.mem_filter.mpr ⟨hk, hmem⟩))
            _ ≤ (Finset.range (n + 1)).sum (fun k => n.choose k) := by
                refine Finset.sum_le_sum_of_subset fun k hk => (Finset.mem_filter.mp hk).2
      _ = 2 ^ n := Nat.sum_range_choose n
  have hsum : (Finset.range a).sum (fun i => (Finset.range b).sum (fun j => n.choose (i + j + 1))) ≤ a * 2 ^ n := by
    calc (Finset.range a).sum (fun i => (Finset.range b).sum (fun j => n.choose (i + j + 1)))
        ≤ (Finset.range a).sum (fun _ => 2 ^ n) := Finset.sum_le_sum fun i _ => hinner i
      _ = a * 2 ^ n := by simp
  have ha2 : a * 2 ^ n ≤ n * 2 ^ n := Nat.mul_le_mul_right _ ha
  have hpow : ∀ t : Nat, 2 + t * 2 ^ t ≤ 3 ^ (t + 2) := by
    intro t
    induction t with
    | zero => norm_num
    | succ k ih =>
      cases k with
      | zero => norm_num
      | succ r =>
        cases r with
        | zero => norm_num
        | succ s =>
          have hstep : 2 + (s + 3) * 2 ^ (s + 3) ≤ 3 * (2 + (s + 2) * 2 ^ (s + 2)) := by
            have h2p : 2 ^ (s + 3) = 2 * 2 ^ (s + 2) := by rw [Nat.pow_succ]; ring
            rw [h2p]
            have hle : 2 * 2 ^ (s + 2) ≤ (s + 2) * 2 ^ (s + 2) := Nat.mul_le_mul_right _ (by omega)
            linarith
          calc 2 + (s + 3) * 2 ^ (s + 3) ≤ 3 * (2 + (s + 2) * 2 ^ (s + 2)) := hstep
            _ ≤ 3 * 3 ^ (s + 4) := Nat.mul_le_mul_left 3 ih
            _ = 3 ^ (s + 5) := by rw [Nat.pow_succ]; ring
  have h1 : (if 0 < a then 1 else 0) + (if 0 < b then 1 else 0) ≤ 2 := by split_ifs <;> omega
  have hpn := hpow n
  omega

private theorem widthVal_le {n m : Nat} (par : Fin (m + 1) → Fin (m + 1)) (home : Fin n → Fin (m + 1))
    (u : Fin (m + 1)) : widthVal par home u ≤ n + 2 := by
  dsimp only [widthVal]
  split_ifs
  · exact Nat.zero_le _
  · have ha : (subRows par home u).card ≤ n := by
      calc (subRows par home u).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    exact (Nat.clog_le_iff_le_pow (by omega : 1 < 3)).mpr (countVal_le_pow3 n _ _ ha (Nat.sub_le _ _))

private theorem splice_tree {n m : Nat} (par : Fin (m + 1) → Fin (m + 1)) (home : Fin n → Fin (m + 1))
    (hpar0 : par 0 = 0) (hpar_lt : ∀ u, u ≠ 0 → par u < u)
    (I_u C_u : Fin (m + 1) → Finset (Fin n))
    (hcard : ∀ u, (I_u u).card + (C_u u).card = n + 1)
    (hedge : ∀ u, u ≠ 0 → labelIdx n (subRows par home u) (I_u u) (C_u u) =
      labelIdx n (subRows par home u) (I_u (par u)) (C_u (par u))) :
    ∃ I C : Finset (Fin n), I.card + C.card = n + 1 ∧
      ∀ i j, (i ∈ I ∧ j ∈ C) ↔ (i ∈ I_u (home i) ∧ j ∈ C_u (home i)) := by
  classical
  have hstep : ∀ k ≤ m + 1, 1 ≤ k →
      ∃ I C : Finset (Fin n), I.card + C.card = n + 1 ∧
        (∀ i j, (home i).val < k → ((i ∈ I ∧ j ∈ C) ↔ (i ∈ I_u (home i) ∧ j ∈ C_u (home i)))) ∧
        (∀ v : Fin (m + 1), k ≤ v.val → (par v).val < k →
          labelIdx n (subRows par home v) I C = labelIdx n (subRows par home v) (I_u v) (C_u v)) := by
    intro k hk h1k
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨I_u 0, C_u 0, hcard 0, ?_, ?_⟩
        · intro i j hi
          have h0 : home i = 0 := Fin.ext (by change (home i).val = 0; omega)
          rw [h0]
        · intro v hv hpv
          have hp0 : par v = 0 := Fin.ext (by change (par v).val = 0; omega)
          have hne : v ≠ 0 := fun h => by subst h; simp at hv
          rw [← hp0]
          exact (hedge v hne).symm
      · obtain ⟨I, C, hIC, hmatch, hfront⟩ := ih (by omega) (by omega)
        let u : Fin (m + 1) := ⟨k, by omega⟩
        have hu_ne : u ≠ 0 := fun h => hk0 (congrArg Fin.val h)
        have hpu_lt : (par u).val < k := hpar_lt u hu_ne
        have heq_u : labelIdx n (subRows par home u) I C =
            labelIdx n (subRows par home u) (I_u u) (C_u u) :=
          hfront u (le_rfl) hpu_lt
        have hcases := labelIdx_eq_cases (subRows par home u) I C (I_u u) (C_u u) hIC (hcard u) heq_u
        have hUk_not_Ru : ∀ i : Fin n, (home i).val < k → i ∉ subRows par home u := by
          intro i hi hmem
          simp only [subRows, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          have := anc_val_le par hpar0 hpar_lt hmem
          dsimp only [u] at this
          omega
        have hu_in_Ru : ∀ i : Fin n, home i = u → i ∈ subRows par home u := by
          intro i hi
          simp only [subRows, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨0, hi⟩
        rcases hcases with ⟨hI_sub, hIu_sub⟩ | ⟨hI_disj, hIu_disj⟩ | ⟨hp_eq, hq_eq, hC_eq, hp_pos, hq_pos⟩
        · refine ⟨I_u u, C_u u, hcard u, ?_, ?_⟩
          · intro i j hi
            by_cases hlt : (home i).val < k
            · have hnotR := hUk_not_Ru i hlt
              have hnotI : i ∉ I := fun h => hnotR (hI_sub h)
              have hnotIu : i ∉ I_u u := fun h => hnotR (hIu_sub h)
              rw [← hmatch i j hlt]
              simp [hnotI, hnotIu]
            · have heqi : home i = u := Fin.ext (by dsimp only [u]; omega)
              rw [heqi]
          · intro v hv hpv
            by_cases hparv : par v = u
            · have hv_ne : v ≠ 0 := fun h => by subst h; simp at hv
              rw [← hparv]
              exact (hedge v hv_ne).symm
            · have hpv_lt : (par v).val < k := by
                have : (par v).val ≠ k := fun h => hparv (Fin.ext h)
                omega
              have hdisj := subRows_disjoint_frontier par home hpar0 hpar_lt (u := u) (v := v) (by dsimp only [u]; omega) (by dsimp only [u]; omega)
              have hdisj_I : Disjoint I (subRows par home v) := Finset.disjoint_of_subset_left hI_sub hdisj
              have hdisj_Iu : Disjoint (I_u u) (subRows par home v) := Finset.disjoint_of_subset_left hIu_sub hdisj
              have hlab_eq : labelIdx n (subRows par home v) (I_u u) (C_u u) =
                  labelIdx n (subRows par home v) I C := by
                dsimp only [labelIdx, offsetPQ]
                have hp1 : (I_u u ∩ subRows par home v).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdisj_Iu)
                have hp2 : (I ∩ subRows par home v).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdisj_I)
                have hq1 : (I_u u \ subRows par home v).card ≠ 0 := by
                  have h1 := card_inter_add_sdiff (I_u u) (subRows par home v)
                  have hC_le : (C_u u).card ≤ n := by
                    calc (C_u u).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
                      _ = n := by simp
                  have := hcard u; omega
                have hq2 : (I \ subRows par home v).card ≠ 0 := by
                  have h1 := card_inter_add_sdiff I (subRows par home v)
                  have hC_le : C.card ≤ n := by
                    calc C.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
                      _ = n := by simp
                  omega
                simp [hp1, hp2, hq1, hq2]
              rw [hlab_eq]
              exact hfront v (by omega) hpv_lt
        · refine ⟨I, C, hIC, ?_, ?_⟩
          · intro i j hi
            by_cases hlt : (home i).val < k
            · exact hmatch i j hlt
            · have heqi : home i = u := Fin.ext (by dsimp only [u]; omega)
              have hinR := hu_in_Ru i heqi
              have hnotI : i ∉ I := Finset.disjoint_right.mp hI_disj hinR
              have hnotIu : i ∉ I_u u := Finset.disjoint_right.mp hIu_disj hinR
              rw [heqi]
              simp [hnotI, hnotIu]
          · intro v hv hpv
            by_cases hparv : par v = u
            · have hv_ne : v ≠ 0 := fun h => by subst h; simp at hv
              have hsub := subRows_subset_of_par par home hparv
              have hdisj_I : Disjoint I (subRows par home v) := Finset.disjoint_of_subset_right hsub hI_disj
              have hdisj_Iu : Disjoint (I_u u) (subRows par home v) := Finset.disjoint_of_subset_right hsub hIu_disj
              have hlab_eq : labelIdx n (subRows par home v) I C =
                  labelIdx n (subRows par home v) (I_u u) (C_u u) := by
                dsimp only [labelIdx, offsetPQ]
                have hp1 : (I ∩ subRows par home v).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdisj_I)
                have hp2 : (I_u u ∩ subRows par home v).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdisj_Iu)
                have hq1 : (I \ subRows par home v).card ≠ 0 := by
                  have h1 := card_inter_add_sdiff I (subRows par home v)
                  have hC_le : C.card ≤ n := by
                    calc C.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
                      _ = n := by simp
                  omega
                have hq2 : (I_u u \ subRows par home v).card ≠ 0 := by
                  have h1 := card_inter_add_sdiff (I_u u) (subRows par home v)
                  have hC_le : (C_u u).card ≤ n := by
                    calc (C_u u).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
                      _ = n := by simp
                  have := hcard u; omega
                simp [hp1, hp2, hq1, hq2]
              rw [hlab_eq, ← hparv]
              exact (hedge v hv_ne).symm
            · have hpv_lt : (par v).val < k := by
                have : (par v).val ≠ k := fun h => hparv (Fin.ext h)
                omega
              exact hfront v (by omega) hpv_lt
        · let I' := (I \ subRows par home u) ∪ (I_u u ∩ subRows par home u)
          have hdisj_I' : Disjoint (I \ subRows par home u) (I_u u ∩ subRows par home u) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
          have hI'_card : I'.card = I.card := by
            rw [Finset.card_union_of_disjoint hdisj_I', ← hp_eq]
            have := card_inter_add_sdiff I (subRows par home u)
            omega
          have hI'_card_u : I'.card = (I_u u).card := by
            rw [Finset.card_union_of_disjoint hdisj_I', hq_eq]
            have := card_inter_add_sdiff (I_u u) (subRows par home u)
            omega
          refine ⟨I', C, by omega, ?_, ?_⟩
          · intro i j hi
            by_cases hlt : (home i).val < k
            · have hnotR := hUk_not_Ru i hlt
              have hmem : i ∈ I' ↔ i ∈ I := by
                simp only [I', Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, hnotR, not_false_eq_true,
                  and_true, and_false, or_false]
              rw [hmem]
              exact hmatch i j hlt
            · have heqi : home i = u := Fin.ext (by dsimp only [u]; omega)
              have hinR := hu_in_Ru i heqi
              have hmem : i ∈ I' ↔ i ∈ I_u u := by
                simp only [I', Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, hinR, not_true_eq_false,
                  and_false, and_true, false_or]
              rw [heqi, hmem, hC_eq]
          · intro v hv hpv
            by_cases hparv : par v = u
            · have hv_ne : v ≠ 0 := fun h => by subst h; simp at hv
              have hsub := subRows_subset_of_par par home hparv
              have hinter : I' ∩ subRows par home v = I_u u ∩ subRows par home v := by
                ext x
                simp only [I', Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
                constructor
                · rintro ⟨⟨hx1, hx2⟩ | ⟨hx1, _⟩, hxv⟩
                  · exact absurd (hsub hxv) hx2
                  · exact ⟨hx1, hxv⟩
                · rintro ⟨hx1, hxv⟩
                  exact ⟨Or.inr ⟨hx1, hsub hxv⟩, hxv⟩
              have hpv_eq : (I' ∩ subRows par home v).card = (I_u u ∩ subRows par home v).card :=
                congrArg Finset.card hinter
              have hqv_eq : (I' \ subRows par home v).card = (I_u u \ subRows par home v).card := by
                have h1 := card_inter_add_sdiff I' (subRows par home v)
                have h2 := card_inter_add_sdiff (I_u u) (subRows par home v)
                omega
              rw [labelIdx_eq_of_parts (subRows par home v) I' C (I_u u) (C_u u) hpv_eq hqv_eq hC_eq, ← hparv]
              exact (hedge v hv_ne).symm
            · have hpv_lt : (par v).val < k := by
                have : (par v).val ≠ k := fun h => hparv (Fin.ext h)
                omega
              have hdisj := subRows_disjoint_frontier par home hpar0 hpar_lt (u := u) (v := v) (by dsimp only [u]; omega) (by dsimp only [u]; omega)
              have hinter : I' ∩ subRows par home v = I ∩ subRows par home v := by
                ext x
                simp only [I', Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
                constructor
                · rintro ⟨⟨hx1, _⟩ | ⟨_, hxu⟩, hxv⟩
                  · exact ⟨hx1, hxv⟩
                  · exact absurd hxv (Finset.disjoint_left.mp hdisj hxu)
                · rintro ⟨hx1, hxv⟩
                  exact ⟨Or.inl ⟨hx1, Finset.disjoint_right.mp hdisj hxv⟩, hxv⟩
              have hpv_eq : (I' ∩ subRows par home v).card = (I ∩ subRows par home v).card :=
                congrArg Finset.card hinter
              have hqv_eq : (I' \ subRows par home v).card = (I \ subRows par home v).card := by
                have h1 := card_inter_add_sdiff I' (subRows par home v)
                have h2 := card_inter_add_sdiff I (subRows par home v)
                omega
              rw [labelIdx_eq_of_parts (subRows par home v) I' C I C hpv_eq hqv_eq rfl]
              exact hfront v (by omega) hpv_lt
  obtain ⟨I, C, hIC, hmatch, _⟩ := hstep (m + 1) le_rfl (by omega)
  exact ⟨I, C, hIC, fun i j => hmatch i j (home i).isLt⟩

private def boolColor (b : Bool) : Fin 3 := if b then 1 else 0

private def tritVal (p nq : Bool) : Fin 3 := if !nq then 2 else if p then 1 else 0

private theorem boolColor_ne_two (b : Bool) : boolColor b ≠ 2 := by
  cases b <;> decide

private theorem eq_boolColor_of_ne_two {c : Fin 3} (h : c ≠ 2) : c = boolColor (decide (c = 1)) := by
  fin_cases c <;> simp_all [boolColor]

private theorem boolColor_inj {a b : Bool} (h : boolColor a = boolColor b) : a = b := by
  cases a <;> cases b <;> simp_all [boolColor]

private theorem boolColor_ne_iff {a b : Bool} : boolColor a ≠ boolColor b ↔ a = !b := by
  cases a <;> cases b <;> decide

private theorem c2_sound {a b : Bool} {cu cv cw : Fin 3}
    (h1 : cu ≠ boolColor a) (h2 : cv ≠ boolColor b)
    (h3 : cu ≠ cv) (h4 : cu ≠ cw) (h5 : cv ≠ cw) (h6 : cw ≠ 0) :
    a = true ∨ b = true := by
  cases a <;> cases b <;> fin_cases cu <;> fin_cases cv <;> fin_cases cw <;> simp_all [boolColor]

private theorem c2_complete {a b : Bool} (h : a = true ∨ b = true) :
    ∃ cu cv cw : Fin 3, cu ≠ boolColor a ∧ cv ≠ boolColor b ∧
      cu ≠ cv ∧ cu ≠ cw ∧ cv ≠ cw ∧ cw ≠ 0 := by
  cases a <;> cases b
  · cases h <;> contradiction
  · exact ⟨2, 0, 1, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 2, 1, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 2, 1, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem c3_sound {a b c : Bool} {u1 v1 w1 u2 v2 w2 : Fin 3}
    (h1 : u1 ≠ boolColor a) (h2 : v1 ≠ boolColor b) (h3 : u1 ≠ v1) (h4 : u1 ≠ w1) (h5 : v1 ≠ w1)
    (h6 : u2 ≠ w1) (h7 : v2 ≠ boolColor c) (h8 : u2 ≠ v2) (h9 : u2 ≠ w2) (h10 : v2 ≠ w2) (h11 : w2 ≠ 0) :
    a = true ∨ b = true ∨ c = true := by
  cases a <;> cases b <;> cases c
  · exfalso
    have hw1 : w1 = 0 := by fin_cases u1 <;> fin_cases v1 <;> fin_cases w1 <;> simp_all [boolColor]
    subst hw1
    fin_cases u2 <;> fin_cases v2 <;> fin_cases w2 <;> simp_all [boolColor]
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

private theorem c3_complete {a b c : Bool} (h : a = true ∨ b = true ∨ c = true) :
    ∃ u1 v1 w1 u2 v2 w2 : Fin 3,
      u1 ≠ boolColor a ∧ v1 ≠ boolColor b ∧ u1 ≠ v1 ∧ u1 ≠ w1 ∧ v1 ≠ w1 ∧
      u2 ≠ w1 ∧ v2 ≠ boolColor c ∧ u2 ≠ v2 ∧ u2 ≠ w2 ∧ v2 ≠ w2 ∧ w2 ≠ 0 := by
  cases a <;> cases b <;> cases c
  · rcases h with h | h | h <;> contradiction
  · exact ⟨1, 2, 0, 2, 0, 1, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨2, 0, 1, 0, 2, 1, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨2, 0, 1, 2, 0, 1, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 2, 1, 0, 2, 1, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 2, 1, 2, 0, 1, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 2, 1, 0, 2, 1, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 2, 1, 2, 0, 1, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem trit_sound {na p nq : Bool} {ca cb cy ct : Fin 3}
    (hna : na = (p || !nq)) (hvalid : p = false ∨ nq = true)
    (h1 : ca ≠ 2) (h2 : ca ≠ boolColor na) (h3 : ca ≠ cb) (h4 : ca ≠ ct)
    (h5 : cb ≠ ct) (h6 : cb ≠ boolColor p) (h7 : cb ≠ cy)
    (h8 : cy ≠ 1) (h9 : cy ≠ boolColor nq) :
    ct = tritVal p nq := by
  subst hna
  cases p <;> cases nq
  · fin_cases ca <;> fin_cases cb <;> fin_cases cy <;> fin_cases ct <;> simp_all [boolColor, tritVal]
  · fin_cases ca <;> fin_cases cb <;> fin_cases cy <;> fin_cases ct <;> simp_all [boolColor, tritVal]
  · cases hvalid <;> contradiction
  · fin_cases ca <;> fin_cases cb <;> fin_cases cy <;> fin_cases ct <;> simp_all [boolColor, tritVal]

private theorem trit_complete {na p nq : Bool} {ct : Fin 3}
    (hna : na = (p || !nq)) (hvalid : p = false ∨ nq = true) (hct : ct = tritVal p nq) :
    ∃ ca cb cy : Fin 3,
      ca ≠ 2 ∧ ca ≠ boolColor na ∧ ca ≠ cb ∧ ca ≠ ct ∧
      cb ≠ ct ∧ cb ≠ boolColor p ∧ cb ≠ cy ∧ cy ≠ 1 ∧ cy ≠ boolColor nq := by
  subst hna hct
  cases p <;> cases nq
  · exact ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1, 2, 0, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · cases hvalid <;> contradiction
  · exact ⟨0, 2, 0, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private structure ShoreSpec {n m : Nat} (par : Fin (m + 1) → Fin (m + 1))
    (home : Fin n → Fin (m + 1)) (width : Fin (m + 1) → Nat) (u : Fin (m + 1)) where
  W : Nat
  nots : List (Fin W × Fin W)
  assertT : List (Fin W)
  assertF : List (Fin W)
  c2s : List (Fin W × Fin W)
  c3s : List (Fin W × Fin W × Fin W)
  viewW : { i : Fin n // home i = u } → Fin n → Fin W
  selfT : Fin (width u) → Fin W × Fin W × Fin W
  childT : (v : { v : Fin (m + 1) // par v = u ∧ v ≠ 0 }) → Fin (width v.1) → Fin W × Fin W × Fin W

private inductive Term {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat} {u : Fin (m + 1)}
    (S : ShoreSpec par home width u) where
| notT (p : Fin 2) (i : Fin S.nots.length)
| atT (i : Fin S.assertT.length)
| atF (i : Fin S.assertF.length)
| c2T (p : Fin 2) (i : Fin S.c2s.length)
| c3T (p : Fin 3) (i : Fin S.c3s.length)
| vw (i : { i : Fin n // home i = u }) (j : Fin n)
| sT (p : Fin 3) (k : Fin (width u))
| chT (p : Fin 3) (v : { v : Fin (m + 1) // par v = u ∧ v ≠ 0 }) (k : Fin (width v.1))
deriving DecidableEq

private def termEquivSum {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat} {u : Fin (m + 1)}
    (S : ShoreSpec par home width u) :
    Term S ≃
      (Fin 2 × Fin S.nots.length) ⊕
      Fin S.assertT.length ⊕
      Fin S.assertF.length ⊕
      (Fin 2 × Fin S.c2s.length) ⊕
      (Fin 3 × Fin S.c3s.length) ⊕
      ({ i : Fin n // home i = u } × Fin n) ⊕
      (Fin 3 × Fin (width u)) ⊕
      (Fin 3 × Σ v : { v : Fin (m + 1) // par v = u ∧ v ≠ 0 }, Fin (width v.1)) where
  toFun
    | .notT p i => Sum.inl (p, i)
    | .atT i => Sum.inr (Sum.inl i)
    | .atF i => Sum.inr (Sum.inr (Sum.inl i))
    | .c2T p i => Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, i))))
    | .c3T p i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, i)))))
    | .vw i j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j))))))
    | .sT p k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, k)))))))
    | .chT p v k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (p, ⟨v, k⟩)))))))
  invFun
    | Sum.inl (p, i) => .notT p i
    | Sum.inr (Sum.inl i) => .atT i
    | Sum.inr (Sum.inr (Sum.inl i)) => .atF i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, i)))) => .c2T p i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, i))))) => .c3T p i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))))) => .vw i j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, k))))))) => .sT p k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (p, ⟨v, k⟩))))))) => .chT p v k
  left_inv t := by cases t <;> rfl
  right_inv s := by
    rcases s with ⟨p, i⟩ | i | i | ⟨p, i⟩ | ⟨p, i⟩ | ⟨i, j⟩ | ⟨p, k⟩ | ⟨p, ⟨v, k⟩⟩ <;> rfl

private noncomputable instance instFintypeTerm {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat} {u : Fin (m + 1)}
    (S : ShoreSpec par home width u) : Fintype (Term S) :=
  Fintype.ofEquiv _ (termEquivSum S).symm

private def wireOf {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat} {u : Fin (m + 1)}
    (S : ShoreSpec par home width u) : Term S → Fin S.W
  | .notT p i => if p = 0 then (S.nots.get i).1 else (S.nots.get i).2
  | .atT i => S.assertT.get i
  | .atF i => S.assertF.get i
  | .c2T p i => if p = 0 then (S.c2s.get i).1 else (S.c2s.get i).2
  | .c3T p i => if p = 0 then (S.c3s.get i).1 else if p = 1 then (S.c3s.get i).2.1 else (S.c3s.get i).2.2
  | .vw i j => S.viewW i j
  | .sT p k => if p = 0 then (S.selfT k).1 else if p = 1 then (S.selfT k).2.1 else (S.selfT k).2.2
  | .chT p v k => if p = 0 then (S.childT v k).1 else if p = 1 then (S.childT v k).2.1 else (S.childT v k).2.2

private noncomputable def fiberCard {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat} {u : Fin (m + 1)}
    (S : ShoreSpec par home width u) (w : Fin S.W) : Nat :=
  Fintype.card { t : Term S // wireOf S t = w }

private noncomputable def fiberEquiv {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat} {u : Fin (m + 1)}
    (S : ShoreSpec par home width u) (w : Fin S.W) :
    { t : Term S // wireOf S t = w } ≃ Fin (fiberCard S w) :=
  Fintype.equivFin _

private abbrev Link {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat} {u : Fin (m + 1)}
    (S : ShoreSpec par home width u) : Type :=
  Σ w : Fin S.W, Fin (fiberCard S w - 1)

private noncomputable def linkLeftTerm {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat} {u : Fin (m + 1)}
    (S : ShoreSpec par home width u) (l : Link S) : Term S :=
  ((fiberEquiv S l.1).symm ⟨l.2.val, by have := l.2.isLt; omega⟩).1

private noncomputable def linkRightTerm {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat} {u : Fin (m + 1)}
    (S : ShoreSpec par home width u) (l : Link S) : Term S :=
  ((fiberEquiv S l.1).symm ⟨l.2.val + 1, by have := l.2.isLt; omega⟩).1

private inductive ShoreVert {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat} {u : Fin (m + 1)}
    (S : ShoreSpec par home width u) where
| term (t : Term S)
| termPin (t : Term S)
| link (l : Link S)
| linkPin (l : Link S)
| port (i : { i : Fin n // home i = u }) (j : Fin n)
| atT (p : Fin 3) (i : Fin S.assertT.length)
| atF (i : Fin S.assertF.length)
| c2 (p : Fin 6) (i : Fin S.c2s.length)
| c3 (p : Fin 9) (i : Fin S.c3s.length)
| sTrit (p : Fin 5) (k : Fin (width u))
| chTrit (p : Fin 5) (v : { v : Fin (m + 1) // par v = u ∧ v ≠ 0 }) (k : Fin (width v.1))

private noncomputable instance instDecEqShoreVert {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat} {u : Fin (m + 1)}
    (S : ShoreSpec par home width u) : DecidableEq (ShoreVert S) :=
  Classical.decEq _

private def shoreVertEquivSum {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat} {u : Fin (m + 1)}
    (S : ShoreSpec par home width u) :
    ShoreVert S ≃
      Term S ⊕ Term S ⊕ Link S ⊕ Link S ⊕
      ({ i : Fin n // home i = u } × Fin n) ⊕
      (Fin 3 × Fin S.assertT.length) ⊕
      Fin S.assertF.length ⊕
      (Fin 6 × Fin S.c2s.length) ⊕
      (Fin 9 × Fin S.c3s.length) ⊕
      (Fin 5 × Fin (width u)) ⊕
      (Fin 5 × Σ v : { v : Fin (m + 1) // par v = u ∧ v ≠ 0 }, Fin (width v.1)) where
  toFun
    | .term t => Sum.inl t
    | .termPin t => Sum.inr (Sum.inl t)
    | .link l => Sum.inr (Sum.inr (Sum.inl l))
    | .linkPin l => Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))
    | .port i j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))))
    | .atT p i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, i))))))
    | .atF i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))
    | .c2 p i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, i))))))))
    | .c3 p i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, i)))))))))
    | .sTrit p k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, k))))))))))
    | .chTrit p v k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (p, ⟨v, k⟩))))))))))
  invFun
    | Sum.inl t => .term t
    | Sum.inr (Sum.inl t) => .termPin t
    | Sum.inr (Sum.inr (Sum.inl l)) => .link l
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl l))) => .linkPin l
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j))))) => .port i j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, i)))))) => .atT p i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))) => .atF i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, i)))))))) => .c2 p i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, i))))))))) => .c3 p i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, k)))))))))) => .sTrit p k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (p, ⟨v, k⟩)))))))))) => .chTrit p v k
  left_inv x := by cases x <;> rfl
  right_inv s := by
    rcases s with t | t | l | l | ⟨i, j⟩ | ⟨p, i⟩ | i | ⟨p, i⟩ | ⟨p, i⟩ | ⟨p, k⟩ | ⟨p, ⟨v, k⟩⟩ <;> rfl

private noncomputable instance instFintypeShoreVert {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat} {u : Fin (m + 1)}
    (S : ShoreSpec par home width u) : Fintype (ShoreVert S) :=
  Fintype.ofEquiv _ (shoreVertEquivSum S).symm

private inductive Vert {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat}
    (specs : ∀ u, ShoreSpec par home width u) where
| cut (u : Fin (m + 1)) (k : Fin (width u))
| shore (u : Fin (m + 1)) (x : ShoreVert (specs u))

private noncomputable instance instDecEqVert {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat}
    (specs : ∀ u, ShoreSpec par home width u) : DecidableEq (Vert specs) :=
  Classical.decEq _

private def vertEquivSum {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat}
    (specs : ∀ u, ShoreSpec par home width u) :
    Vert specs ≃ (Σ u, Fin (width u)) ⊕ (Σ u, ShoreVert (specs u)) where
  toFun
    | .cut u k => Sum.inl ⟨u, k⟩
    | .shore u x => Sum.inr ⟨u, x⟩
  invFun
    | Sum.inl ⟨u, k⟩ => .cut u k
    | Sum.inr ⟨u, x⟩ => .shore u x
  left_inv x := by cases x <;> rfl
  right_inv s := by rcases s with ⟨u, k⟩ | ⟨u, x⟩ <;> rfl

private noncomputable instance instFintypeVert {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat}
    (specs : ∀ u, ShoreSpec par home width u) : Fintype (Vert specs) :=
  Fintype.ofEquiv _ (vertEquivSum specs).symm

private def placeV {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat}
    {specs : ∀ u, ShoreSpec par home width u} : Vert specs → Fin (m + 1) ⊕ Fin (m + 1)
  | .cut u _ => Sum.inr u
  | .shore u _ => Sum.inl u

private def fixedSV {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat} {u : Fin (m + 1)}
    {S : ShoreSpec par home width u} : ShoreVert S → Option (Fin 3)
  | .term _ => none
  | .termPin _ => some 2
  | .link _ => none
  | .linkPin _ => some 2
  | .port _ _ => none
  | .atT p _ => if p = 1 then some 1 else if p = 2 then some 2 else none
  | .atF _ => some 1
  | .c2 p _ => if p = 4 then some 1 else if p = 5 then some 2 else none
  | .c3 p _ => if p = 7 then some 1 else if p = 8 then some 2 else none
  | .sTrit p _ => if p = 1 then some 2 else if p = 4 then some 1 else none
  | .chTrit p _ _ => if p = 1 then some 2 else if p = 4 then some 1 else none

private def fixedV {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat}
    {specs : ∀ u, ShoreSpec par home width u} : Vert specs → Option (Fin 3)
  | .cut _ _ => none
  | .shore _ x => fixedSV x

private def termExt {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat} {u : Fin (m + 1)}
    {S : ShoreSpec par home width u} : Term S → ShoreVert S
  | .notT p i => .term (.notT (if p = 0 then 1 else 0) i)
  | .atT i => .atT 0 i
  | .atF i => .atF i
  | .c2T p i => if p = 0 then .c2 0 i else .c2 1 i
  | .c3T p i => if p = 0 then .c3 0 i else if p = 1 then .c3 1 i else .c3 4 i
  | .vw i j => .port i j
  | .sT p k => if p = 0 then .sTrit 0 k else if p = 1 then .sTrit 2 k else .sTrit 3 k
  | .chT p v k => if p = 0 then .chTrit 0 v k else if p = 1 then .chTrit 2 v k else .chTrit 3 v k

private noncomputable def termLinks {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat} {u : Fin (m + 1)}
    (S : ShoreSpec par home width u) (t : Term S) : List (ShoreVert S) :=
  let w := wireOf S t
  let idx := fiberEquiv S w ⟨t, rfl⟩
  let leftL : List (ShoreVert S) :=
    if h : 0 < idx.val then [.link ⟨w, ⟨idx.val - 1, by have := idx.isLt; omega⟩⟩] else []
  let rightL : List (ShoreVert S) :=
    if h : idx.val + 1 < fiberCard S w then [.link ⟨w, ⟨idx.val, by omega⟩⟩] else []
  leftL ++ rightL

private theorem termLinks_length_le_two {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat} {u : Fin (m + 1)}
    (S : ShoreSpec par home width u) (t : Term S) : (termLinks S t).length ≤ 2 := by
  dsimp only [termLinks]
  rw [List.length_append]
  have h1 : (if h : 0 < (fiberEquiv S (wireOf S t) ⟨t, rfl⟩).val then
      [ShoreVert.link (S := S) ⟨wireOf S t, ⟨(fiberEquiv S (wireOf S t) ⟨t, rfl⟩).val - 1, by have := (fiberEquiv S (wireOf S t) ⟨t, rfl⟩).isLt; omega⟩⟩] else []).length ≤ 1 := by
    split_ifs <;> simp
  have h2 : (if h : (fiberEquiv S (wireOf S t) ⟨t, rfl⟩).val + 1 < fiberCard S (wireOf S t) then
      [ShoreVert.link (S := S) ⟨wireOf S t, ⟨(fiberEquiv S (wireOf S t) ⟨t, rfl⟩).val, by omega⟩⟩] else []).length ≤ 1 := by
    split_ifs <;> simp
  omega

private noncomputable def nbrList {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat} (hwidth0 : width 0 = 0)
    (specs : ∀ u, ShoreSpec par home width u) : Vert specs → List (Vert specs)
  | .cut v k =>
    have hv : v ≠ 0 := fun h => by subst h; have := k.isLt; omega
    [.shore v (.sTrit 0 k), .shore v (.sTrit 2 k),
     .shore (par v) (.chTrit 0 ⟨v, rfl, hv⟩ k), .shore (par v) (.chTrit 2 ⟨v, rfl, hv⟩ k)]
  | .shore u (.term t) =>
    [.shore u (.termPin t), .shore u (termExt t)] ++ (termLinks (specs u) t).map (.shore u)
  | .shore u (.termPin t) => [.shore u (.term t)]
  | .shore u (.link l) =>
    [.shore u (.linkPin l), .shore u (.term (linkLeftTerm (specs u) l)), .shore u (.term (linkRightTerm (specs u) l))]
  | .shore u (.linkPin l) => [.shore u (.link l)]
  | .shore u (.port i j) => [.shore u (.term (.vw i j))]
  | .shore u (.atT p i) =>
    match p.val with
    | 0 => [.shore u (.atT 1 i), .shore u (.atT 2 i), .shore u (.term (.atT i))]
    | _ => [.shore u (.atT 0 i)]
  | .shore u (.atF i) => [.shore u (.term (.atF i))]
  | .shore u (.c2 p i) =>
    match p.val with
    | 0 => [.shore u (.term (.c2T 0 i)), .shore u (.c2 1 i), .shore u (.c2 2 i)]
    | 1 => [.shore u (.term (.c2T 1 i)), .shore u (.c2 0 i), .shore u (.c2 2 i)]
    | 2 => [.shore u (.c2 0 i), .shore u (.c2 1 i), .shore u (.c2 3 i)]
    | 3 => [.shore u (.c2 4 i), .shore u (.c2 5 i), .shore u (.c2 2 i)]
    | _ => [.shore u (.c2 3 i)]
  | .shore u (.c3 p i) =>
    match p.val with
    | 0 => [.shore u (.term (.c3T 0 i)), .shore u (.c3 1 i), .shore u (.c3 2 i)]
    | 1 => [.shore u (.term (.c3T 1 i)), .shore u (.c3 0 i), .shore u (.c3 2 i)]
    | 2 => [.shore u (.c3 0 i), .shore u (.c3 1 i), .shore u (.c3 3 i)]
    | 3 => [.shore u (.c3 2 i), .shore u (.c3 4 i), .shore u (.c3 5 i)]
    | 4 => [.shore u (.term (.c3T 2 i)), .shore u (.c3 3 i), .shore u (.c3 5 i)]
    | 5 => [.shore u (.c3 3 i), .shore u (.c3 4 i), .shore u (.c3 6 i)]
    | 6 => [.shore u (.c3 7 i), .shore u (.c3 8 i), .shore u (.c3 5 i)]
    | _ => [.shore u (.c3 6 i)]
  | .shore u (.sTrit p k) =>
    match p.val with
    | 0 => [.shore u (.sTrit 1 k), .shore u (.term (.sT 0 k)), .shore u (.sTrit 2 k), .cut u k]
    | 1 => [.shore u (.sTrit 0 k)]
    | 2 => [.cut u k, .shore u (.sTrit 0 k), .shore u (.term (.sT 1 k)), .shore u (.sTrit 3 k)]
    | 3 => [.shore u (.sTrit 4 k), .shore u (.term (.sT 2 k)), .shore u (.sTrit 2 k)]
    | _ => [.shore u (.sTrit 3 k)]
  | .shore u (.chTrit p v k) =>
    match p.val with
    | 0 => [.shore u (.chTrit 1 v k), .shore u (.term (.chT 0 v k)), .shore u (.chTrit 2 v k), .cut v.1 k]
    | 1 => [.shore u (.chTrit 0 v k)]
    | 2 => [.cut v.1 k, .shore u (.chTrit 0 v k), .shore u (.term (.chT 1 v k)), .shore u (.chTrit 3 v k)]
    | 3 => [.shore u (.chTrit 4 v k), .shore u (.term (.chT 2 v k)), .shore u (.chTrit 2 v k)]
    | _ => [.shore u (.chTrit 3 v k)]

private theorem nbrList_length_le_four {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat} (hwidth0 : width 0 = 0)
    (specs : ∀ u, ShoreSpec par home width u) (v : Vert specs) :
    (nbrList hwidth0 specs v).length ≤ 4 := by
  cases v with
  | cut u k => simp [nbrList]
  | shore u x =>
    cases x with
    | term t =>
      simp only [nbrList, List.length_append, List.length_cons, List.length_nil, List.length_map]
      have := termLinks_length_le_two (specs u) t
      omega
    | termPin _ => simp [nbrList]
    | link _ => simp [nbrList]
    | linkPin _ => simp [nbrList]
    | port _ _ => simp [nbrList]
    | atT p _ => fin_cases p <;> simp [nbrList]
    | atF _ => simp [nbrList]
    | c2 p _ => fin_cases p <;> simp [nbrList]
    | c3 p _ => fin_cases p <;> simp [nbrList]
    | sTrit p _ => fin_cases p <;> simp [nbrList]
    | chTrit p _ _ => fin_cases p <;> simp [nbrList]

private theorem mem_termLinks_iff {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat} {u : Fin (m + 1)}
    (S : ShoreSpec par home width u) (t : Term S) (x : ShoreVert S) :
    x ∈ termLinks S t ↔ ∃ l : Link S, x = .link l ∧ (t = linkLeftTerm S l ∨ t = linkRightTerm S l) := by
  dsimp only [termLinks]
  rw [List.mem_append]
  constructor
  · rintro (hL | hR)
    · split_ifs at hL with hpos
      · simp only [List.mem_singleton] at hL
        have hilt := (fiberEquiv S (wireOf S t) ⟨t, rfl⟩).isLt
        refine ⟨⟨wireOf S t, ⟨(fiberEquiv S (wireOf S t) ⟨t, rfl⟩).val - 1, by omega⟩⟩, hL, Or.inr ?_⟩
        dsimp only [linkRightTerm]
        have heq : (⟨(fiberEquiv S (wireOf S t) ⟨t, rfl⟩).val - 1 + 1, by omega⟩ : Fin (fiberCard S (wireOf S t))) =
            fiberEquiv S (wireOf S t) ⟨t, rfl⟩ := Fin.ext (by dsimp only; omega)
        rw [heq, Equiv.symm_apply_apply]
      · simp at hL
    · split_ifs at hR with hlt
      · simp only [List.mem_singleton] at hR
        refine ⟨⟨wireOf S t, ⟨(fiberEquiv S (wireOf S t) ⟨t, rfl⟩).val, by omega⟩⟩, hR, Or.inl ?_⟩
        dsimp only [linkLeftTerm]
        have heq : (⟨(fiberEquiv S (wireOf S t) ⟨t, rfl⟩).val, by omega⟩ : Fin (fiberCard S (wireOf S t))) =
            fiberEquiv S (wireOf S t) ⟨t, rfl⟩ := Fin.ext rfl
        rw [heq, Equiv.symm_apply_apply]
      · simp at hR
  · rintro ⟨⟨w', k⟩, rfl, hlr⟩
    rcases hlr with ht | ht
    · right
      have hw : wireOf S t = w' := by
        rw [ht]
        exact ((fiberEquiv S w').symm ⟨k.val, by have := k.isLt; omega⟩).2
      subst hw
      have hidx : fiberEquiv S (wireOf S t) ⟨t, rfl⟩ = ⟨k.val, by have := k.isLt; omega⟩ := by
        have hsub : (⟨t, rfl⟩ : { t' : Term S // wireOf S t' = wireOf S t }) =
            (fiberEquiv S (wireOf S t)).symm ⟨k.val, by have := k.isLt; omega⟩ := Subtype.ext ht
        rw [hsub, Equiv.apply_symm_apply]
      have hval : (fiberEquiv S (wireOf S t) ⟨t, rfl⟩).val = k.val := congrArg Fin.val hidx
      have hklt := k.isLt
      have hlt : (fiberEquiv S (wireOf S t) ⟨t, rfl⟩).val + 1 < fiberCard S (wireOf S t) := by omega
      rw [dite_eq_left hlt]
      simp only [List.mem_singleton]
      congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
    · left
      have hw : wireOf S t = w' := by
        rw [ht]
        exact ((fiberEquiv S w').symm ⟨k.val + 1, by have := k.isLt; omega⟩).2
      subst hw
      have hidx : fiberEquiv S (wireOf S t) ⟨t, rfl⟩ = ⟨k.val + 1, by have := k.isLt; omega⟩ := by
        have hsub : (⟨t, rfl⟩ : { t' : Term S // wireOf S t' = wireOf S t }) =
            (fiberEquiv S (wireOf S t)).symm ⟨k.val + 1, by have := k.isLt; omega⟩ := Subtype.ext ht
        rw [hsub, Equiv.apply_symm_apply]
      have hval : (fiberEquiv S (wireOf S t) ⟨t, rfl⟩).val = k.val + 1 := congrArg Fin.val hidx
      have hpos : 0 < (fiberEquiv S (wireOf S t) ⟨t, rfl⟩).val := by omega
      rw [dite_eq_left hpos]
      simp only [List.mem_singleton]
      congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))

private theorem nbrList_symm {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat} (hwidth0 : width 0 = 0)
    (specs : ∀ u, ShoreSpec par home width u) :
    ∀ v w : Vert specs, w ∈ nbrList hwidth0 specs v → v ∈ nbrList hwidth0 specs w := by
  intro v w h
  cases v with
  | cut u k =>
    simp only [nbrList, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp [nbrList]
  | shore u x =>
    cases x with
    | term t =>
      simp only [nbrList, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, List.mem_map] at h
      rcases h with (rfl | rfl) | ⟨y, hy, rfl⟩
      · simp [nbrList]
      · cases t with
        | notT p i => fin_cases p <;> simp [termExt, nbrList]
        | atT i => simp [termExt, nbrList]
        | atF i => simp [termExt, nbrList]
        | c2T p i => fin_cases p <;> simp [termExt, nbrList]
        | c3T p i => fin_cases p <;> simp [termExt, nbrList]
        | vw i j => simp [termExt, nbrList]
        | sT p k => fin_cases p <;> simp [termExt, nbrList]
        | chT p v k => fin_cases p <;> simp [termExt, nbrList]
      · rw [mem_termLinks_iff] at hy
        rcases hy with ⟨l, rfl, rfl | rfl⟩ <;> simp [nbrList]
    | termPin t =>
      simp only [nbrList, List.mem_cons, List.mem_nil_iff, or_false] at h
      subst h; simp [nbrList]
    | link l =>
      simp only [nbrList, List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl | rfl
      · simp [nbrList]
      · simp only [nbrList, List.mem_append, List.mem_map]
        right; exact ⟨.link l, (mem_termLinks_iff (specs u) _ _).mpr ⟨l, rfl, Or.inl rfl⟩, rfl⟩
      · simp only [nbrList, List.mem_append, List.mem_map]
        right; exact ⟨.link l, (mem_termLinks_iff (specs u) _ _).mpr ⟨l, rfl, Or.inr rfl⟩, rfl⟩
    | linkPin l =>
      simp only [nbrList, List.mem_cons, List.mem_nil_iff, or_false] at h
      subst h; simp [nbrList]
    | port i j =>
      simp only [nbrList, List.mem_cons, List.mem_nil_iff, or_false] at h
      subst h; simp [nbrList, termExt]
    | atT p i =>
      fin_cases p <;> simp only [nbrList, List.mem_cons, List.mem_nil_iff, or_false] at h
      · rcases h with rfl | rfl | rfl <;> simp [nbrList, termExt]
      · subst h; simp [nbrList]
      · subst h; simp [nbrList]
    | atF i =>
      simp only [nbrList, List.mem_cons, List.mem_nil_iff, or_false] at h
      subst h; simp [nbrList, termExt]
    | c2 p i =>
      fin_cases p <;> simp only [nbrList, List.mem_cons, List.mem_nil_iff, or_false] at h
      · rcases h with rfl | rfl | rfl <;> simp [nbrList, termExt]
      · rcases h with rfl | rfl | rfl <;> simp [nbrList, termExt]
      · rcases h with rfl | rfl | rfl <;> simp [nbrList]
      · rcases h with rfl | rfl | rfl <;> simp [nbrList]
      · subst h; simp [nbrList]
      · subst h; simp [nbrList]
    | c3 p i =>
      fin_cases p <;> simp only [nbrList, List.mem_cons, List.mem_nil_iff, or_false] at h
      · rcases h with rfl | rfl | rfl <;> simp [nbrList, termExt]
      · rcases h with rfl | rfl | rfl <;> simp [nbrList, termExt]
      · rcases h with rfl | rfl | rfl <;> simp [nbrList]
      · rcases h with rfl | rfl | rfl <;> simp [nbrList]
      · rcases h with rfl | rfl | rfl <;> simp [nbrList, termExt]
      · rcases h with rfl | rfl | rfl <;> simp [nbrList]
      · rcases h with rfl | rfl | rfl <;> simp [nbrList]
      · subst h; simp [nbrList]
      · subst h; simp [nbrList]
    | sTrit p k =>
      fin_cases p <;> simp only [nbrList, List.mem_cons, List.mem_nil_iff, or_false] at h
      · rcases h with rfl | rfl | rfl | rfl <;> simp [nbrList, termExt]
      · subst h; simp [nbrList]
      · rcases h with rfl | rfl | rfl | rfl <;> simp [nbrList, termExt]
      · rcases h with rfl | rfl | rfl <;> simp [nbrList, termExt]
      · subst h; simp [nbrList]
    | chTrit p v k =>
      fin_cases p <;> simp only [nbrList, List.mem_cons, List.mem_nil_iff, or_false] at h
      · rcases h with rfl | rfl | rfl | rfl
        · simp [nbrList]
        · simp [nbrList, termExt]
        · simp [nbrList]
        · rcases v with ⟨v0, hvpar, hvne⟩
          subst hvpar
          simp [nbrList]
      · subst h; simp [nbrList]
      · rcases h with rfl | rfl | rfl | rfl
        · rcases v with ⟨v0, hvpar, hvne⟩
          subst hvpar
          simp [nbrList]
        · simp [nbrList]
        · simp [nbrList, termExt]
        · simp [nbrList]
      · rcases h with rfl | rfl | rfl <;> simp [nbrList, termExt]
      · subst h; simp [nbrList]

private theorem nbrList_loopless {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat} (hwidth0 : width 0 = 0)
    (specs : ∀ u, ShoreSpec par home width u) :
    ∀ v : Vert specs, v ∉ nbrList hwidth0 specs v := by
  intro v h
  cases v with
  | cut u k => simp [nbrList] at h
  | shore u x =>
    cases x with
    | term t =>
      simp only [nbrList, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, List.mem_map] at h
      rcases h with (h1 | h2) | ⟨y, hy, heq⟩
      · simp at h1
      · cases t with
        | notT p i => fin_cases p <;> simp [termExt] at h2
        | atT i => simp [termExt] at h2
        | atF i => simp [termExt] at h2
        | c2T p i => fin_cases p <;> simp [termExt] at h2
        | c3T p i => fin_cases p <;> simp [termExt] at h2
        | vw i j => simp [termExt] at h2
        | sT p k => fin_cases p <;> simp [termExt] at h2
        | chT p v k => fin_cases p <;> simp [termExt] at h2
      · rw [mem_termLinks_iff] at hy
        rcases hy with ⟨l, rfl, _⟩
        simp at heq
    | termPin _ => simp [nbrList] at h
    | link _ => simp [nbrList] at h
    | linkPin _ => simp [nbrList] at h
    | port _ _ => simp [nbrList] at h
    | atT p _ => fin_cases p <;> simp [nbrList] at h
    | atF _ => simp [nbrList] at h
    | c2 p _ => fin_cases p <;> simp [nbrList] at h
    | c3 p _ => fin_cases p <;> simp [nbrList] at h
    | sTrit p _ => fin_cases p <;> simp [nbrList] at h
    | chTrit p _ _ => fin_cases p <;> simp [nbrList] at h

private noncomputable def graphV {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat} (hwidth0 : width 0 = 0)
    (specs : ∀ u, ShoreSpec par home width u) : SimpleGraph (Vert specs) where
  Adj v w := w ∈ nbrList hwidth0 specs v
  symm := ⟨fun v w h => nbrList_symm hwidth0 specs v w h⟩
  loopless := ⟨fun v => nbrList_loopless hwidth0 specs v⟩

private noncomputable instance instDecRelGraphV {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat} (hwidth0 : width 0 = 0)
    (specs : ∀ u, ShoreSpec par home width u) : DecidableRel (graphV hwidth0 specs).Adj :=
  fun _ _ => Classical.propDecidable _

private theorem degV_eq_toFinset {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat} (hwidth0 : width 0 = 0)
    (specs : ∀ u, ShoreSpec par home width u) (v : Vert specs) :
    (Finset.univ.filter (fun w => (graphV hwidth0 specs).Adj v w)).card =
      (nbrList hwidth0 specs v).toFinset.card := by
  congr 1; ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
  rfl

private theorem degV_le_four {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat} (hwidth0 : width 0 = 0)
    (specs : ∀ u, ShoreSpec par home width u) (v : Vert specs) :
    (Finset.univ.filter (fun w => (graphV hwidth0 specs).Adj v w)).card ≤ 4 := by
  rw [degV_eq_toFinset]
  exact le_trans (List.toFinset_card_le _) (nbrList_length_le_four hwidth0 specs v)

private theorem degV_of_singleton {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat} (hwidth0 : width 0 = 0)
    (specs : ∀ u, ShoreSpec par home width u) {v w : Vert specs}
    (h : nbrList hwidth0 specs v = [w]) :
    (Finset.univ.filter (fun x => (graphV hwidth0 specs).Adj v x)).card = 1 := by
  rw [degV_eq_toFinset, h]; simp

private theorem degV_cut {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    (hpar_lt : ∀ u, u ≠ 0 → par u < u)
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat} (hwidth0 : width 0 = 0)
    (specs : ∀ u, ShoreSpec par home width u) (v : Fin (m + 1)) (k : Fin (width v)) :
    (Finset.univ.filter (fun w => (graphV hwidth0 specs).Adj (.cut v k) w)).card = 4 := by
  have hv : v ≠ 0 := fun h => by subst h; have := k.isLt; omega
  have hne : par v ≠ v := ne_of_lt (hpar_lt v hv)
  rw [degV_eq_toFinset]
  dsimp only [nbrList]
  have hnodup : ([Vert.shore v (.sTrit 0 k), Vert.shore v (.sTrit 2 k),
      Vert.shore (par v) (.chTrit 0 ⟨v, rfl, hv⟩ k),
      Vert.shore (par v) (.chTrit 2 ⟨v, rfl, hv⟩ k)] : List (Vert specs)).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or, List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, not_false⟩⟩
    · intro h; injection h with _ h2; injection h2 with hp; exact absurd hp (by decide)
    · intro h; injection h with h1 _; exact hne h1.symm
    · intro h; injection h with h1 _; exact hne h1.symm
    · intro h; injection h with h1 _; exact hne h1.symm
    · intro h; injection h with h1 _; exact hne h1.symm
    · intro h; injection h with _ h2; injection h2 with hp; exact absurd hp (by decide)
  rw [List.toFinset_card_of_nodup hnodup]
  rfl

private theorem fixedV_spec {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat} (hwidth0 : width 0 = 0)
    (specs : ∀ u, ShoreSpec par home width u) (v : Vert specs) (a : Fin 3)
    (h : fixedV v = some a) :
    (Finset.univ.filter (fun w => (graphV hwidth0 specs).Adj v w)).card = 1 ∧ a ≠ 0 := by
  cases v with
  | cut _ _ => simp [fixedV] at h
  | shore u x =>
    cases x with
    | term _ => simp [fixedV, fixedSV] at h
    | termPin t =>
      simp [fixedV, fixedSV] at h; subst h
      exact ⟨degV_of_singleton hwidth0 specs rfl, by decide⟩
    | link _ => simp [fixedV, fixedSV] at h
    | linkPin l =>
      simp [fixedV, fixedSV] at h; subst h
      exact ⟨degV_of_singleton hwidth0 specs rfl, by decide⟩
    | port _ _ => simp [fixedV, fixedSV] at h
    | atT p i =>
      fin_cases p <;> simp [fixedV, fixedSV] at h
      · subst h; exact ⟨degV_of_singleton hwidth0 specs (w := .shore u (.atT 0 i)) (by simp [nbrList]), by decide⟩
      · subst h; exact ⟨degV_of_singleton hwidth0 specs (w := .shore u (.atT 0 i)) (by simp [nbrList]), by decide⟩
    | atF i =>
      simp [fixedV, fixedSV] at h; subst h
      exact ⟨degV_of_singleton hwidth0 specs rfl, by decide⟩
    | c2 p i =>
      fin_cases p <;> simp [fixedV, fixedSV] at h
      · subst h; exact ⟨degV_of_singleton hwidth0 specs (w := .shore u (.c2 3 i)) (by simp [nbrList]), by decide⟩
      · subst h; exact ⟨degV_of_singleton hwidth0 specs (w := .shore u (.c2 3 i)) (by simp [nbrList]), by decide⟩
    | c3 p i =>
      fin_cases p <;> simp [fixedV, fixedSV] at h
      · subst h; exact ⟨degV_of_singleton hwidth0 specs (w := .shore u (.c3 6 i)) (by simp [nbrList]), by decide⟩
      · subst h; exact ⟨degV_of_singleton hwidth0 specs (w := .shore u (.c3 6 i)) (by simp [nbrList]), by decide⟩
    | sTrit p k =>
      fin_cases p <;> simp [fixedV, fixedSV] at h
      · subst h; exact ⟨degV_of_singleton hwidth0 specs (w := .shore u (.sTrit 0 k)) (by simp [nbrList]), by decide⟩
      · subst h; exact ⟨degV_of_singleton hwidth0 specs (w := .shore u (.sTrit 3 k)) (by simp [nbrList]), by decide⟩
    | chTrit p v k =>
      fin_cases p <;> simp [fixedV, fixedSV] at h
      · subst h; exact ⟨degV_of_singleton hwidth0 specs (w := .shore u (.chTrit 0 v k)) (by simp [nbrList]), by decide⟩
      · subst h; exact ⟨degV_of_singleton hwidth0 specs (w := .shore u (.chTrit 3 v k)) (by simp [nbrList]), by decide⟩

private theorem adjV_near {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat} (hwidth0 : width 0 = 0)
    (specs : ∀ u, ShoreSpec par home width u) (v w : Vert specs)
    (h : (graphV hwidth0 specs).Adj v w) :
    (∃ u, placeV v = Sum.inl u ∧ placeV w = Sum.inl u) ∨
    ∃ u z, (u = z ∨ u = par z) ∧
      ((placeV v = Sum.inl u ∧ placeV w = Sum.inr z) ∨ (placeV w = Sum.inl u ∧ placeV v = Sum.inr z)) := by
  dsimp only [graphV] at h
  cases v with
  | cut u k =>
    simp only [nbrList, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · right; exact ⟨u, u, Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩
    · right; exact ⟨u, u, Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩
    · right; exact ⟨par u, u, Or.inr rfl, Or.inr ⟨rfl, rfl⟩⟩
    · right; exact ⟨par u, u, Or.inr rfl, Or.inr ⟨rfl, rfl⟩⟩
  | shore u x =>
    cases x with
    | term t =>
      simp only [nbrList, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, List.mem_map] at h
      rcases h with (rfl | rfl) | ⟨y, _, rfl⟩
      · left; exact ⟨u, rfl, rfl⟩
      · left; exact ⟨u, rfl, rfl⟩
      · left; exact ⟨u, rfl, rfl⟩
    | termPin _ => simp only [nbrList, List.mem_cons, List.mem_nil_iff, or_false] at h; subst h; left; exact ⟨u, rfl, rfl⟩
    | link _ =>
      simp only [nbrList, List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl | rfl <;> (left; exact ⟨u, rfl, rfl⟩)
    | linkPin _ => simp only [nbrList, List.mem_cons, List.mem_nil_iff, or_false] at h; subst h; left; exact ⟨u, rfl, rfl⟩
    | port _ _ => simp only [nbrList, List.mem_cons, List.mem_nil_iff, or_false] at h; subst h; left; exact ⟨u, rfl, rfl⟩
    | atT p _ =>
      fin_cases p <;> simp only [nbrList, List.mem_cons, List.mem_nil_iff, or_false] at h
      · rcases h with rfl | rfl | rfl <;> (left; exact ⟨u, rfl, rfl⟩)
      · subst h; left; exact ⟨u, rfl, rfl⟩
      · subst h; left; exact ⟨u, rfl, rfl⟩
    | atF _ => simp only [nbrList, List.mem_cons, List.mem_nil_iff, or_false] at h; subst h; left; exact ⟨u, rfl, rfl⟩
    | c2 p _ =>
      fin_cases p <;> simp only [nbrList, List.mem_cons, List.mem_nil_iff, or_false] at h
      · rcases h with rfl | rfl | rfl <;> (left; exact ⟨u, rfl, rfl⟩)
      · rcases h with rfl | rfl | rfl <;> (left; exact ⟨u, rfl, rfl⟩)
      · rcases h with rfl | rfl | rfl <;> (left; exact ⟨u, rfl, rfl⟩)
      · rcases h with rfl | rfl | rfl <;> (left; exact ⟨u, rfl, rfl⟩)
      · subst h; left; exact ⟨u, rfl, rfl⟩
      · subst h; left; exact ⟨u, rfl, rfl⟩
    | c3 p _ =>
      fin_cases p <;> simp only [nbrList, List.mem_cons, List.mem_nil_iff, or_false] at h
      · rcases h with rfl | rfl | rfl <;> (left; exact ⟨u, rfl, rfl⟩)
      · rcases h with rfl | rfl | rfl <;> (left; exact ⟨u, rfl, rfl⟩)
      · rcases h with rfl | rfl | rfl <;> (left; exact ⟨u, rfl, rfl⟩)
      · rcases h with rfl | rfl | rfl <;> (left; exact ⟨u, rfl, rfl⟩)
      · rcases h with rfl | rfl | rfl <;> (left; exact ⟨u, rfl, rfl⟩)
      · rcases h with rfl | rfl | rfl <;> (left; exact ⟨u, rfl, rfl⟩)
      · rcases h with rfl | rfl | rfl <;> (left; exact ⟨u, rfl, rfl⟩)
      · subst h; left; exact ⟨u, rfl, rfl⟩
      · subst h; left; exact ⟨u, rfl, rfl⟩
    | sTrit p k =>
      fin_cases p <;> simp only [nbrList, List.mem_cons, List.mem_nil_iff, or_false] at h
      · rcases h with rfl | rfl | rfl | rfl
        · left; exact ⟨u, rfl, rfl⟩
        · left; exact ⟨u, rfl, rfl⟩
        · left; exact ⟨u, rfl, rfl⟩
        · right; exact ⟨u, u, Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
      · subst h; left; exact ⟨u, rfl, rfl⟩
      · rcases h with rfl | rfl | rfl | rfl
        · right; exact ⟨u, u, Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
        · left; exact ⟨u, rfl, rfl⟩
        · left; exact ⟨u, rfl, rfl⟩
        · left; exact ⟨u, rfl, rfl⟩
      · rcases h with rfl | rfl | rfl <;> (left; exact ⟨u, rfl, rfl⟩)
      · subst h; left; exact ⟨u, rfl, rfl⟩
    | chTrit p v k =>
      fin_cases p <;> simp only [nbrList, List.mem_cons, List.mem_nil_iff, or_false] at h
      · rcases h with rfl | rfl | rfl | rfl
        · left; exact ⟨u, rfl, rfl⟩
        · left; exact ⟨u, rfl, rfl⟩
        · left; exact ⟨u, rfl, rfl⟩
        · right; exact ⟨u, v.1, Or.inr v.2.1.symm, Or.inl ⟨rfl, rfl⟩⟩
      · subst h; left; exact ⟨u, rfl, rfl⟩
      · rcases h with rfl | rfl | rfl | rfl
        · right; exact ⟨u, v.1, Or.inr v.2.1.symm, Or.inl ⟨rfl, rfl⟩⟩
        · left; exact ⟨u, rfl, rfl⟩
        · left; exact ⟨u, rfl, rfl⟩
        · left; exact ⟨u, rfl, rfl⟩
      · rcases h with rfl | rfl | rfl <;> (left; exact ⟨u, rfl, rfl⟩)
      · subst h; left; exact ⟨u, rfl, rfl⟩

private def portV {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat}
    {specs : ∀ u, ShoreSpec par home width u} (e : Fin n × Fin n) : Vert specs :=
  .shore (home e.1) (.port ⟨e.1, rfl⟩ e.2)

private def viewV {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat}
    {specs : ∀ u, ShoreSpec par home width u} (e : Fin n × Fin n) : Vert specs :=
  .shore (home e.1) (.term (.vw ⟨e.1, rfl⟩ e.2))

private def ShoreSat {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat} {u : Fin (m + 1)}
    (S : ShoreSpec par home width u) (val : Fin S.W → Bool) : Prop :=
  (∀ i : Fin S.nots.length, val (S.nots.get i).2 = !val (S.nots.get i).1) ∧
  (∀ i : Fin S.assertT.length, val (S.assertT.get i) = true) ∧
  (∀ i : Fin S.assertF.length, val (S.assertF.get i) = false) ∧
  (∀ i : Fin S.c2s.length, val (S.c2s.get i).1 = true ∨ val (S.c2s.get i).2 = true) ∧
  (∀ i : Fin S.c3s.length, val (S.c3s.get i).1 = true ∨ val (S.c3s.get i).2.1 = true ∨ val (S.c3s.get i).2.2 = true) ∧
  (∀ k : Fin (width u),
    val (S.selfT k).1 = (val (S.selfT k).2.1 || !val (S.selfT k).2.2) ∧
    (val (S.selfT k).2.1 = false ∨ val (S.selfT k).2.2 = true)) ∧
  (∀ v k,
    val (S.childT v k).1 = (val (S.childT v k).2.1 || !val (S.childT v k).2.2) ∧
    (val (S.childT v k).2.1 = false ∨ val (S.childT v k).2.2 = true))

private theorem shore_trits_self_sound {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat} (hwidth0 : width 0 = 0)
    (specs : ∀ u, ShoreSpec par home width u)
    (htrit_self : ∀ u (val : Fin (specs u).W → Bool),
      (∀ i : Fin (specs u).nots.length, val ((specs u).nots.get i).2 = !val ((specs u).nots.get i).1) →
      (∀ i : Fin (specs u).assertT.length, val ((specs u).assertT.get i) = true) →
      (∀ i : Fin (specs u).assertF.length, val ((specs u).assertF.get i) = false) →
      (∀ i : Fin (specs u).c2s.length, val ((specs u).c2s.get i).1 = true ∨ val ((specs u).c2s.get i).2 = true) →
      (∀ i : Fin (specs u).c3s.length, val ((specs u).c3s.get i).1 = true ∨ val ((specs u).c3s.get i).2.1 = true ∨ val ((specs u).c3s.get i).2.2 = true) →
      (∀ k, val ((specs u).selfT k).1 = (val ((specs u).selfT k).2.1 || !val ((specs u).selfT k).2.2) ∧
            (val ((specs u).selfT k).2.1 = false ∨ val ((specs u).selfT k).2.2 = true)) ∧
      (∀ v k, val ((specs u).childT v k).1 = (val ((specs u).childT v k).2.1 || !val ((specs u).childT v k).2.2) ∧
            (val ((specs u).childT v k).2.1 = false ∨ val ((specs u).childT v k).2.2 = true)))
    (x z : Fin n × Fin n → Bool) :
    (∃ c : Vert specs → Fin 3,
      (∀ v w, (graphV hwidth0 specs).Adj v w → c v ≠ c w) ∧
      (∀ v a, fixedV v = some a → c v = a) ∧
      (∀ e, x e = false → c (portV e) = 1) ∧
      (∀ e, c (viewV e) = if z e then 1 else 0)) ↔
    ((∀ e, z e = true → x e = true) ∧
      ∃ vals : ∀ u, Fin (specs u).W → Bool,
        (∀ u, ShoreSat (specs u) (vals u)) ∧
        (∀ i j, vals (home i) ((specs (home i)).viewW ⟨i, rfl⟩ j) = z (i, j)) ∧
        (∀ (v : Fin (m + 1)) (hv : v ≠ 0) (k : Fin (width v)),
          tritVal (vals v ((specs v).selfT k).2.1) (vals v ((specs v).selfT k).2.2) =
          tritVal (vals (par v) ((specs (par v)).childT ⟨v, rfl, hv⟩ k).2.1)
                  (vals (par v) ((specs (par v)).childT ⟨v, rfl, hv⟩ k).2.2))) := by
  classical
  constructor
  · rintro ⟨c, hprop, hfix, hport, hview⟩
    have hzx : ∀ e, z e = true → x e = true := by
      intro e hze
      by_contra hxe
      have hxf : x e = false := Bool.eq_false_iff.mpr hxe
      have hp1 : c (portV e) = 1 := hport e hxf
      have hv1 : c (viewV e) = 1 := by rw [hview e, hze]; rfl
      have hadj : (graphV hwidth0 specs).Adj (portV e) (viewV e) := by
        simp [graphV, portV, viewV, nbrList]
      exact hprop _ _ hadj (hp1.trans hv1.symm)
    have hterm_ne2 : ∀ u (t : Term (specs u)), c (.shore u (.term t)) ≠ 2 := by
      intro u t
      have hadj : (graphV hwidth0 specs).Adj (.shore u (.term t)) (.shore u (.termPin t)) := by
        simp [graphV, nbrList]
      have hpin : c (.shore u (.termPin t)) = 2 := hfix _ 2 rfl
      rw [← hpin]; exact hprop _ _ hadj
    have hchain : ∀ u (w : Fin (specs u).W) (k : Fin (fiberCard (specs u) w)),
        c (.shore u (.term ((fiberEquiv (specs u) w).symm k).1)) =
        c (.shore u (.term ((fiberEquiv (specs u) w).symm ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩).1)) := by
      intro u w ⟨kv, hkv⟩
      induction kv with
      | zero => rfl
      | succ kv ih =>
        have ih' := ih (by omega)
        let l : Link (specs u) := ⟨w, ⟨kv, by omega⟩⟩
        have hpin : c (.shore u (.linkPin l)) = 2 := hfix _ 2 rfl
        have hl_ne2 : c (.shore u (.link l)) ≠ 2 := by
          rw [← hpin]; exact hprop _ _ (by simp [graphV, nbrList])
        have hadjL : (graphV hwidth0 specs).Adj (.shore u (.link l)) (.shore u (.term (linkLeftTerm (specs u) l))) := by
          simp [graphV, nbrList]
        have hadjR : (graphV hwidth0 specs).Adj (.shore u (.link l)) (.shore u (.term (linkRightTerm (specs u) l))) := by
          simp [graphV, nbrList]
        have hneL := hprop _ _ hadjL
        have hneR := hprop _ _ hadjR
        have hL2 := hterm_ne2 u (linkLeftTerm (specs u) l)
        have hR2 := hterm_ne2 u (linkRightTerm (specs u) l)
        have hLR : c (.shore u (.term (linkRightTerm (specs u) l))) = c (.shore u (.term (linkLeftTerm (specs u) l))) := by
          revert hl_ne2 hneL hneR hL2 hR2
          generalize c (.shore u (.link l)) = cl
          generalize c (.shore u (.term (linkLeftTerm (specs u) l))) = cL
          generalize c (.shore u (.term (linkRightTerm (specs u) l))) = cR
          fin_cases cl <;> fin_cases cL <;> fin_cases cR <;> simp
        exact hLR.trans ih'
    let vals : ∀ u, Fin (specs u).W → Bool := fun u w =>
      if h : 0 < fiberCard (specs u) w then
        decide (c (.shore u (.term ((fiberEquiv (specs u) w).symm ⟨0, h⟩).1)) = 1)
      else false
    have hterm_val : ∀ u (t : Term (specs u)),
        c (.shore u (.term t)) = boolColor (vals u (wireOf (specs u) t)) := by
      intro u t
      set w := wireOf (specs u) t
      set idx := fiberEquiv (specs u) w ⟨t, rfl⟩
      have hpos : 0 < fiberCard (specs u) w := Nat.lt_of_le_of_lt (Nat.zero_le _) idx.isLt
      have h1 := hchain u w idx
      have hsymm : ((fiberEquiv (specs u) w).symm idx).1 = t := by
        dsimp only [idx]; rw [Equiv.symm_apply_apply]
      rw [hsymm] at h1
      rw [h1]
      dsimp only [vals]
      rw [dite_eq_left hpos]
      exact eq_boolColor_of_ne_two (hterm_ne2 u _)
    have hsat : ∀ u, ShoreSat (specs u) (vals u) := by
      intro u
      have hnots : ∀ i : Fin (specs u).nots.length,
          vals u ((specs u).nots.get i).2 = !vals u ((specs u).nots.get i).1 := by
        intro i
        have hadj : (graphV hwidth0 specs).Adj (.shore u (.term (.notT 0 i))) (.shore u (.term (.notT 1 i))) := by
          simp [graphV, nbrList, termExt]
        have hne := hprop _ _ hadj
        rw [hterm_val u (.notT 0 i), hterm_val u (.notT 1 i)] at hne
        simp only [wireOf, ite_eq_left rfl, show (1 : Fin 2) ≠ 0 by decide, ite_false] at hne
        exact (boolColor_ne_iff.mp hne.symm)
      have hatT : ∀ i : Fin (specs u).assertT.length, vals u ((specs u).assertT.get i) = true := by
        intro i
        have hp1 : c (.shore u (.atT 1 i)) = 1 := hfix _ 1 (by simp [fixedV, fixedSV])
        have hp2 : c (.shore u (.atT 2 i)) = 2 := hfix _ 2 (by simp [fixedV, fixedSV])
        have hz0_ne1 : c (.shore u (.atT 0 i)) ≠ 1 := by
          rw [← hp1]; exact hprop _ _ (by simp [graphV, nbrList])
        have hz0_ne2 : c (.shore u (.atT 0 i)) ≠ 2 := by
          rw [← hp2]; exact hprop _ _ (by simp [graphV, nbrList])
        have hz0 : c (.shore u (.atT 0 i)) = 0 := by
          revert hz0_ne1 hz0_ne2; generalize c (.shore u (.atT 0 i)) = z0; fin_cases z0 <;> simp
        have hne := hprop _ _ (show (graphV hwidth0 specs).Adj (.shore u (.atT 0 i)) (.shore u (.term (.atT i))) by simp [graphV, nbrList])
        rw [hz0, hterm_val u (.atT i)] at hne
        simp only [wireOf] at hne
        cases hb : vals u ((specs u).assertT.get i)
        · rw [hb] at hne; exact absurd rfl hne
        · rfl
      have hatF : ∀ i : Fin (specs u).assertF.length, vals u ((specs u).assertF.get i) = false := by
        intro i
        have hp1 : c (.shore u (.atF i)) = 1 := hfix _ 1 rfl
        have hne := hprop _ _ (show (graphV hwidth0 specs).Adj (.shore u (.atF i)) (.shore u (.term (.atF i))) by simp [graphV, nbrList])
        rw [hp1, hterm_val u (.atF i)] at hne
        simp only [wireOf] at hne
        cases hb : vals u ((specs u).assertF.get i)
        · rfl
        · rw [hb] at hne; exact absurd rfl hne
      have hc2s : ∀ i : Fin (specs u).c2s.length,
          vals u ((specs u).c2s.get i).1 = true ∨ vals u ((specs u).c2s.get i).2 = true := by
        intro i
        have hp1 : c (.shore u (.c2 4 i)) = 1 := hfix _ 1 (by simp [fixedV, fixedSV])
        have hp2 : c (.shore u (.c2 5 i)) = 2 := hfix _ 2 (by simp [fixedV, fixedSV])
        have hz0 : c (.shore u (.c2 3 i)) = 0 := by
          have h1 : c (.shore u (.c2 3 i)) ≠ 1 := by rw [← hp1]; exact hprop _ _ (by simp [graphV, nbrList])
          have h2 : c (.shore u (.c2 3 i)) ≠ 2 := by rw [← hp2]; exact hprop _ _ (by simp [graphV, nbrList])
          revert h1 h2; generalize c (.shore u (.c2 3 i)) = z0; fin_cases z0 <;> simp
        have hU := hprop _ _ (show (graphV hwidth0 specs).Adj (.shore u (.c2 0 i)) (.shore u (.term (.c2T 0 i))) by simp [graphV, nbrList])
        have hV := hprop _ _ (show (graphV hwidth0 specs).Adj (.shore u (.c2 1 i)) (.shore u (.term (.c2T 1 i))) by simp [graphV, nbrList])
        rw [hterm_val u (.c2T 0 i)] at hU
        rw [hterm_val u (.c2T 1 i)] at hV
        simp only [wireOf, ite_eq_left rfl, show (1 : Fin 2) ≠ 0 by decide, ite_false] at hU hV
        exact c2_sound hU hV
          (hprop (.shore u (.c2 0 i)) (.shore u (.c2 1 i)) (by simp [graphV, nbrList]))
          (hprop (.shore u (.c2 0 i)) (.shore u (.c2 2 i)) (by simp [graphV, nbrList]))
          (hprop (.shore u (.c2 1 i)) (.shore u (.c2 2 i)) (by simp [graphV, nbrList]))
          (by rw [← hz0]; exact hprop (.shore u (.c2 2 i)) (.shore u (.c2 3 i)) (by simp [graphV, nbrList]))
      have hc3s : ∀ i : Fin (specs u).c3s.length,
          vals u ((specs u).c3s.get i).1 = true ∨ vals u ((specs u).c3s.get i).2.1 = true ∨ vals u ((specs u).c3s.get i).2.2 = true := by
        intro i
        have hp1 : c (.shore u (.c3 7 i)) = 1 := hfix _ 1 (by simp [fixedV, fixedSV])
        have hp2 : c (.shore u (.c3 8 i)) = 2 := hfix _ 2 (by simp [fixedV, fixedSV])
        have hz0 : c (.shore u (.c3 6 i)) = 0 := by
          have h1 : c (.shore u (.c3 6 i)) ≠ 1 := by rw [← hp1]; exact hprop _ _ (by simp [graphV, nbrList])
          have h2 : c (.shore u (.c3 6 i)) ≠ 2 := by rw [← hp2]; exact hprop _ _ (by simp [graphV, nbrList])
          revert h1 h2; generalize c (.shore u (.c3 6 i)) = z0; fin_cases z0 <;> simp
        have hA := hprop _ _ (show (graphV hwidth0 specs).Adj (.shore u (.c3 0 i)) (.shore u (.term (.c3T 0 i))) by simp [graphV, nbrList])
        have hB := hprop _ _ (show (graphV hwidth0 specs).Adj (.shore u (.c3 1 i)) (.shore u (.term (.c3T 1 i))) by simp [graphV, nbrList])
        have hC := hprop _ _ (show (graphV hwidth0 specs).Adj (.shore u (.c3 4 i)) (.shore u (.term (.c3T 2 i))) by simp [graphV, nbrList])
        rw [hterm_val u (.c3T 0 i)] at hA
        rw [hterm_val u (.c3T 1 i)] at hB
        rw [hterm_val u (.c3T 2 i)] at hC
        simp only [wireOf, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 1 by decide, ite_false, ite_true] at hA hB hC
        exact c3_sound hA hB
          (hprop (.shore u (.c3 0 i)) (.shore u (.c3 1 i)) (by simp [graphV, nbrList]))
          (hprop (.shore u (.c3 0 i)) (.shore u (.c3 2 i)) (by simp [graphV, nbrList]))
          (hprop (.shore u (.c3 1 i)) (.shore u (.c3 2 i)) (by simp [graphV, nbrList]))
          (hprop (.shore u (.c3 3 i)) (.shore u (.c3 2 i)) (by simp [graphV, nbrList]))
          hC
          (hprop (.shore u (.c3 3 i)) (.shore u (.c3 4 i)) (by simp [graphV, nbrList]))
          (hprop (.shore u (.c3 3 i)) (.shore u (.c3 5 i)) (by simp [graphV, nbrList]))
          (hprop (.shore u (.c3 4 i)) (.shore u (.c3 5 i)) (by simp [graphV, nbrList]))
          (by rw [← hz0]; exact hprop (.shore u (.c3 5 i)) (.shore u (.c3 6 i)) (by simp [graphV, nbrList]))
      have ht := htrit_self u (vals u) hnots hatT hatF hc2s hc3s
      exact ⟨hnots, hatT, hatF, hc2s, hc3s, ht.1, ht.2⟩
    refine ⟨hzx, vals, hsat, ?_, ?_⟩
    · intro i j
      have hv1 := hview (i, j)
      have hv2 := hterm_val (home i) (.vw ⟨i, rfl⟩ j)
      dsimp only [viewV, wireOf] at hv1 hv2
      rw [hv2] at hv1
      exact boolColor_inj hv1
    · intro v hv k
      have hts := (hsat v).2.2.2.2.2.1 k
      have htc := (hsat (par v)).2.2.2.2.2.2 ⟨v, rfl, hv⟩ k
      have hs_eq : c (.cut v k) = tritVal (vals v ((specs v).selfT k).2.1) (vals v ((specs v).selfT k).2.2) := by
        have hA2 : c (.shore v (.sTrit 0 k)) ≠ 2 := by
          rw [← hfix (.shore v (.sTrit 1 k)) 2 (by simp [fixedV, fixedSV])]
          exact hprop _ _ (by simp [graphV, nbrList])
        have hAna : c (.shore v (.sTrit 0 k)) ≠ boolColor (vals v ((specs v).selfT k).1) := by
          have := hprop _ _ (show (graphV hwidth0 specs).Adj (.shore v (.sTrit 0 k)) (.shore v (.term (.sT 0 k))) by simp [graphV, nbrList])
          rwa [hterm_val v (.sT 0 k)] at this
        have hBp : c (.shore v (.sTrit 2 k)) ≠ boolColor (vals v ((specs v).selfT k).2.1) := by
          have := hprop _ _ (show (graphV hwidth0 specs).Adj (.shore v (.sTrit 2 k)) (.shore v (.term (.sT 1 k))) by simp [graphV, nbrList])
          rw [hterm_val v (.sT 1 k)] at this
          simpa [wireOf] using this
        have hY1 : c (.shore v (.sTrit 3 k)) ≠ 1 := by
          rw [← hfix (.shore v (.sTrit 4 k)) 1 (by simp [fixedV, fixedSV])]
          exact hprop _ _ (by simp [graphV, nbrList])
        have hYnq : c (.shore v (.sTrit 3 k)) ≠ boolColor (vals v ((specs v).selfT k).2.2) := by
          have := hprop _ _ (show (graphV hwidth0 specs).Adj (.shore v (.sTrit 3 k)) (.shore v (.term (.sT 2 k))) by simp [graphV, nbrList])
          rw [hterm_val v (.sT 2 k)] at this
          simpa [wireOf] using this
        exact trit_sound hts.1 hts.2 hA2 hAna
          (hprop _ _ (by simp [graphV, nbrList]))
          (hprop _ _ (by simp [graphV, nbrList]))
          (hprop _ _ (by simp [graphV, nbrList]))
          hBp
          (hprop _ _ (by simp [graphV, nbrList]))
          hY1 hYnq
      have hc_eq : c (.cut v k) = tritVal (vals (par v) ((specs (par v)).childT ⟨v, rfl, hv⟩ k).2.1)
          (vals (par v) ((specs (par v)).childT ⟨v, rfl, hv⟩ k).2.2) := by
        let cv : { w : Fin (m + 1) // par w = par v ∧ w ≠ 0 } := ⟨v, rfl, hv⟩
        have hA2 : c (.shore (par v) (.chTrit 0 cv k)) ≠ 2 := by
          rw [← hfix (.shore (par v) (.chTrit 1 cv k)) 2 (by simp [fixedV, fixedSV])]
          exact hprop _ _ (by simp [graphV, nbrList])
        have hAna : c (.shore (par v) (.chTrit 0 cv k)) ≠ boolColor (vals (par v) ((specs (par v)).childT cv k).1) := by
          have := hprop _ _ (show (graphV hwidth0 specs).Adj (.shore (par v) (.chTrit 0 cv k)) (.shore (par v) (.term (.chT 0 cv k))) by simp [graphV, nbrList])
          rwa [hterm_val (par v) (.chT 0 cv k)] at this
        have hBp : c (.shore (par v) (.chTrit 2 cv k)) ≠ boolColor (vals (par v) ((specs (par v)).childT cv k).2.1) := by
          have := hprop _ _ (show (graphV hwidth0 specs).Adj (.shore (par v) (.chTrit 2 cv k)) (.shore (par v) (.term (.chT 1 cv k))) by simp [graphV, nbrList])
          rw [hterm_val (par v) (.chT 1 cv k)] at this
          simpa [wireOf] using this
        have hY1 : c (.shore (par v) (.chTrit 3 cv k)) ≠ 1 := by
          rw [← hfix (.shore (par v) (.chTrit 4 cv k)) 1 (by simp [fixedV, fixedSV])]
          exact hprop _ _ (by simp [graphV, nbrList])
        have hYnq : c (.shore (par v) (.chTrit 3 cv k)) ≠ boolColor (vals (par v) ((specs (par v)).childT cv k).2.2) := by
          have := hprop _ _ (show (graphV hwidth0 specs).Adj (.shore (par v) (.chTrit 3 cv k)) (.shore (par v) (.term (.chT 2 cv k))) by simp [graphV, nbrList])
          rw [hterm_val (par v) (.chT 2 cv k)] at this
          simpa [wireOf] using this
        exact trit_sound htc.1 htc.2 hA2 hAna
          (hprop (.shore (par v) (.chTrit 0 cv k)) (.shore (par v) (.chTrit 2 cv k)) (by simp [graphV, nbrList]))
          (hprop (.shore (par v) (.chTrit 0 cv k)) (.cut v k) (by simp [graphV, nbrList, cv]))
          (hprop (.shore (par v) (.chTrit 2 cv k)) (.cut v k) (by simp [graphV, nbrList, cv]))
          hBp
          (hprop (.shore (par v) (.chTrit 2 cv k)) (.shore (par v) (.chTrit 3 cv k)) (by simp [graphV, nbrList]))
          hY1 hYnq
      rw [← hs_eq, hc_eq]
  · rintro ⟨hzx, vals, hsat, hvw, hcut_eq⟩
    have hc2_ex : ∀ u (i : Fin (specs u).c2s.length),
        ∃ cu cv cw : Fin 3,
          cu ≠ boolColor (vals u ((specs u).c2s.get i).1) ∧
          cv ≠ boolColor (vals u ((specs u).c2s.get i).2) ∧
          cu ≠ cv ∧ cu ≠ cw ∧ cv ≠ cw ∧ cw ≠ 0 :=
      fun u i => c2_complete ((hsat u).2.2.2.1 i)
    have hc3_ex : ∀ u (i : Fin (specs u).c3s.length),
        ∃ u1 v1 w1 u2 v2 w2 : Fin 3,
          u1 ≠ boolColor (vals u ((specs u).c3s.get i).1) ∧
          v1 ≠ boolColor (vals u ((specs u).c3s.get i).2.1) ∧
          u1 ≠ v1 ∧ u1 ≠ w1 ∧ v1 ≠ w1 ∧
          u2 ≠ w1 ∧ v2 ≠ boolColor (vals u ((specs u).c3s.get i).2.2) ∧
          u2 ≠ v2 ∧ u2 ≠ w2 ∧ v2 ≠ w2 ∧ w2 ≠ 0 :=
      fun u i => c3_complete ((hsat u).2.2.2.2.1 i)
    have hsT_ex : ∀ u (k : Fin (width u)),
        ∃ ca cb cy : Fin 3,
          ca ≠ 2 ∧ ca ≠ boolColor (vals u ((specs u).selfT k).1) ∧ ca ≠ cb ∧
          ca ≠ tritVal (vals u ((specs u).selfT k).2.1) (vals u ((specs u).selfT k).2.2) ∧
          cb ≠ tritVal (vals u ((specs u).selfT k).2.1) (vals u ((specs u).selfT k).2.2) ∧
          cb ≠ boolColor (vals u ((specs u).selfT k).2.1) ∧ cb ≠ cy ∧
          cy ≠ 1 ∧ cy ≠ boolColor (vals u ((specs u).selfT k).2.2) :=
      fun u k => trit_complete ((hsat u).2.2.2.2.2.1 k).1 ((hsat u).2.2.2.2.2.1 k).2 rfl
    have hchT_ex : ∀ u (v : { v : Fin (m + 1) // par v = u ∧ v ≠ 0 }) (k : Fin (width v.1)),
        ∃ ca cb cy : Fin 3,
          ca ≠ 2 ∧ ca ≠ boolColor (vals u ((specs u).childT v k).1) ∧ ca ≠ cb ∧
          ca ≠ tritVal (vals v.1 ((specs v.1).selfT k).2.1) (vals v.1 ((specs v.1).selfT k).2.2) ∧
          cb ≠ tritVal (vals v.1 ((specs v.1).selfT k).2.1) (vals v.1 ((specs v.1).selfT k).2.2) ∧
          cb ≠ boolColor (vals u ((specs u).childT v k).2.1) ∧ cb ≠ cy ∧
          cy ≠ 1 ∧ cy ≠ boolColor (vals u ((specs u).childT v k).2.2) := by
      intro u v k
      rcases v with ⟨v0, hvpar, hvne⟩
      subst hvpar
      exact trit_complete ((hsat (par v0)).2.2.2.2.2.2 ⟨v0, rfl, hvne⟩ k).1
        ((hsat (par v0)).2.2.2.2.2.2 ⟨v0, rfl, hvne⟩ k).2 (hcut_eq v0 hvne k)
    let c : Vert specs → Fin 3 := fun vert =>
      match vert with
      | .cut v k => tritVal (vals v ((specs v).selfT k).2.1) (vals v ((specs v).selfT k).2.2)
      | .shore u sv =>
        match sv with
        | .term t => boolColor (vals u (wireOf (specs u) t))
        | .termPin _ => 2
        | .link l => boolColor (!vals u l.1)
        | .linkPin _ => 2
        | .port i j => if x (i.1, j) then 2 else 1
        | .atT p _ => if p = 0 then 0 else if p = 1 then 1 else 2
        | .atF _ => 1
        | .c2 p i =>
          let w := Classical.choose (hc2_ex u i)
          let w2 := Classical.choose (Classical.choose_spec (hc2_ex u i))
          let w3 := Classical.choose (Classical.choose_spec (Classical.choose_spec (hc2_ex u i)))
          match p.val with
          | 0 => w
          | 1 => w2
          | 2 => w3
          | 3 => 0
          | 4 => 1
          | _ => 2
        | .c3 p i =>
          let h1 := Classical.choose_spec (hc3_ex u i)
          let h2 := Classical.choose_spec h1
          let h3 := Classical.choose_spec h2
          let h4 := Classical.choose_spec h3
          let h5 := Classical.choose_spec h4
          match p.val with
          | 0 => Classical.choose (hc3_ex u i)
          | 1 => Classical.choose h1
          | 2 => Classical.choose h2
          | 3 => Classical.choose h3
          | 4 => Classical.choose h4
          | 5 => Classical.choose h5
          | 6 => 0
          | 7 => 1
          | _ => 2
        | .sTrit p k =>
          let h1 := Classical.choose_spec (hsT_ex u k)
          let h2 := Classical.choose_spec h1
          match p.val with
          | 0 => Classical.choose (hsT_ex u k)
          | 1 => 2
          | 2 => Classical.choose h1
          | 3 => Classical.choose h2
          | _ => 1
        | .chTrit p v k =>
          let h1 := Classical.choose_spec (hchT_ex u v k)
          let h2 := Classical.choose_spec h1
          match p.val with
          | 0 => Classical.choose (hchT_ex u v k)
          | 1 => 2
          | 2 => Classical.choose h1
          | 3 => Classical.choose h2
          | _ => 1
    refine ⟨c, ?_, ?_, ?_, ?_⟩
    · intro v w hadj
      dsimp only [graphV] at hadj
      cases v with
      | cut u k =>
        simp only [nbrList, List.mem_cons, List.mem_nil_iff, or_false] at hadj
        rcases hadj with rfl | rfl | rfl | rfl
        · have hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hsT_ex u k)))
          exact hs.2.2.2.1.symm
        · have hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hsT_ex u k)))
          exact hs.2.2.2.2.1.symm
        · have hc := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
            (hchT_ex (par u) ⟨u, rfl, fun h => by subst h; have := k.isLt; omega⟩ k)))
          exact hc.2.2.2.1.symm
        · have hc := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
            (hchT_ex (par u) ⟨u, rfl, fun h => by subst h; have := k.isLt; omega⟩ k)))
          exact hc.2.2.2.2.1.symm
      | shore u y =>
        cases y with
        | term t =>
          simp only [nbrList, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, List.mem_map] at hadj
          rcases hadj with (rfl | rfl) | ⟨y', hy', rfl⟩
          · exact boolColor_ne_two _
          · cases t with
            | notT p i =>
              fin_cases p
              · simp only [c, termExt, wireOf, Fin.zero_eta, Fin.mk_one, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
                exact boolColor_ne_iff.mpr (by rw [(hsat u).1 i]; simp)
              · simp only [c, termExt, wireOf, Fin.zero_eta, Fin.mk_one, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
                exact boolColor_ne_iff.mpr ((hsat u).1 i)
            | atT i =>
              dsimp only [c, termExt, wireOf]
              rw [(hsat u).2.1 i]; decide
            | atF i =>
              dsimp only [c, termExt, wireOf]
              rw [(hsat u).2.2.1 i]; decide
            | c2T p i =>
              have hc := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hc2_ex u i)))
              fin_cases p
              · exact hc.1.symm
              · exact hc.2.1.symm
            | c3T p i =>
              have hc := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
                (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hc3_ex u i))))))
              fin_cases p
              · exact hc.1.symm
              · exact hc.2.1.symm
              · exact hc.2.2.2.2.2.2.1.symm
            | vw i j =>
              dsimp only [c, termExt, wireOf]
              rcases i with ⟨i0, hi0⟩; subst hi0
              rw [hvw i0 j]
              cases hxe : x (i0, j)
              · have hzf : z (i0, j) = false := by
                  by_contra hne
                  have hzt : z (i0, j) = true := Bool.eq_true_of_not_eq_false hne
                  have := hzx (i0, j) hzt; rw [hxe] at this; contradiction
                rw [hzf]; decide
              · cases z (i0, j) <;> decide
            | sT p k =>
              have hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hsT_ex u k)))
              fin_cases p
              · exact hs.2.1.symm
              · exact hs.2.2.2.2.2.1.symm
              · exact hs.2.2.2.2.2.2.2.2.symm
            | chT p v k =>
              have hc := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hchT_ex u v k)))
              fin_cases p
              · exact hc.2.1.symm
              · exact hc.2.2.2.2.2.1.symm
              · exact hc.2.2.2.2.2.2.2.2.symm
          · rw [mem_termLinks_iff] at hy'
            rcases hy' with ⟨l, rfl, rfl | rfl⟩
            · dsimp only [c]
              have hw : wireOf (specs u) (linkLeftTerm (specs u) l) = l.1 :=
                ((fiberEquiv (specs u) l.1).symm _).2
              rw [hw]
              exact boolColor_ne_iff.mpr (by simp)
            · dsimp only [c]
              have hw : wireOf (specs u) (linkRightTerm (specs u) l) = l.1 :=
                ((fiberEquiv (specs u) l.1).symm _).2
              rw [hw]
              exact boolColor_ne_iff.mpr (by simp)
        | termPin t =>
          simp only [nbrList, List.mem_cons, List.mem_nil_iff, or_false] at hadj; subst hadj
          exact (boolColor_ne_two _).symm
        | link l =>
          simp only [nbrList, List.mem_cons, List.mem_nil_iff, or_false] at hadj
          rcases hadj with rfl | rfl | rfl
          · exact boolColor_ne_two _
          · dsimp only [c]
            have hw : wireOf (specs u) (linkLeftTerm (specs u) l) = l.1 :=
              ((fiberEquiv (specs u) l.1).symm _).2
            rw [hw]
            exact boolColor_ne_iff.mpr rfl
          · dsimp only [c]
            have hw : wireOf (specs u) (linkRightTerm (specs u) l) = l.1 :=
              ((fiberEquiv (specs u) l.1).symm _).2
            rw [hw]
            exact boolColor_ne_iff.mpr rfl
        | linkPin l =>
          simp only [nbrList, List.mem_cons, List.mem_nil_iff, or_false] at hadj; subst hadj
          exact (boolColor_ne_two _).symm
        | port i j =>
          simp only [nbrList, List.mem_cons, List.mem_nil_iff, or_false] at hadj; subst hadj
          dsimp only [c, wireOf]
          rcases i with ⟨i0, hi0⟩; subst hi0
          rw [hvw i0 j]
          cases hxe : x (i0, j)
          · have hzf : z (i0, j) = false := by
              by_contra hne
              have hzt : z (i0, j) = true := Bool.eq_true_of_not_eq_false hne
              have := hzx (i0, j) hzt; rw [hxe] at this; contradiction
            rw [hzf]; decide
          · cases z (i0, j) <;> decide
        | atT p i =>
          fin_cases p <;> simp only [nbrList, List.mem_cons, List.mem_nil_iff, or_false] at hadj
          · rcases hadj with rfl | rfl | rfl
            · simp only [c]; decide
            · simp only [c]; decide
            · dsimp only [c, wireOf]; rw [(hsat u).2.1 i]; decide
          · subst hadj; simp only [c]; decide
          · subst hadj; simp only [c]; decide
        | atF i =>
          simp only [nbrList, List.mem_cons, List.mem_nil_iff, or_false] at hadj; subst hadj
          dsimp only [c, wireOf]; rw [(hsat u).2.2.1 i]; decide
        | c2 p i =>
          have hc := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hc2_ex u i)))
          fin_cases p <;> simp only [nbrList, List.mem_cons, List.mem_nil_iff, or_false] at hadj
          · rcases hadj with rfl | rfl | rfl
            · exact hc.1
            · exact hc.2.2.1
            · exact hc.2.2.2.1
          · rcases hadj with rfl | rfl | rfl
            · exact hc.2.1
            · exact hc.2.2.1.symm
            · exact hc.2.2.2.2.1
          · rcases hadj with rfl | rfl | rfl
            · exact hc.2.2.2.1.symm
            · exact hc.2.2.2.2.1.symm
            · exact hc.2.2.2.2.2
          · rcases hadj with rfl | rfl | rfl
            · change (0 : Fin 3) ≠ 1; decide
            · change (0 : Fin 3) ≠ 2; decide
            · exact hc.2.2.2.2.2.symm
          · subst hadj; change (1 : Fin 3) ≠ 0; decide
          · subst hadj; change (2 : Fin 3) ≠ 0; decide
        | c3 p i =>
          have hc := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
            (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hc3_ex u i))))))
          fin_cases p <;> simp only [nbrList, List.mem_cons, List.mem_nil_iff, or_false] at hadj
          · rcases hadj with rfl | rfl | rfl
            · exact hc.1
            · exact hc.2.2.1
            · exact hc.2.2.2.1
          · rcases hadj with rfl | rfl | rfl
            · exact hc.2.1
            · exact hc.2.2.1.symm
            · exact hc.2.2.2.2.1
          · rcases hadj with rfl | rfl | rfl
            · exact hc.2.2.2.1.symm
            · exact hc.2.2.2.2.1.symm
            · exact hc.2.2.2.2.2.1.symm
          · rcases hadj with rfl | rfl | rfl
            · exact hc.2.2.2.2.2.1
            · exact hc.2.2.2.2.2.2.2.1
            · exact hc.2.2.2.2.2.2.2.2.1
          · rcases hadj with rfl | rfl | rfl
            · exact hc.2.2.2.2.2.2.1
            · exact hc.2.2.2.2.2.2.2.1.symm
            · exact hc.2.2.2.2.2.2.2.2.2.1
          · rcases hadj with rfl | rfl | rfl
            · exact hc.2.2.2.2.2.2.2.2.1.symm
            · exact hc.2.2.2.2.2.2.2.2.2.1.symm
            · exact hc.2.2.2.2.2.2.2.2.2.2
          · rcases hadj with rfl | rfl | rfl
            · change (0 : Fin 3) ≠ 1; decide
            · change (0 : Fin 3) ≠ 2; decide
            · exact hc.2.2.2.2.2.2.2.2.2.2.symm
          · subst hadj; change (1 : Fin 3) ≠ 0; decide
          · subst hadj; change (2 : Fin 3) ≠ 0; decide
        | sTrit p k =>
          have hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hsT_ex u k)))
          fin_cases p <;> simp only [nbrList, List.mem_cons, List.mem_nil_iff, or_false] at hadj
          · rcases hadj with rfl | rfl | rfl | rfl
            · exact hs.1
            · exact hs.2.1
            · exact hs.2.2.1
            · exact hs.2.2.2.1
          · subst hadj; exact hs.1.symm
          · rcases hadj with rfl | rfl | rfl | rfl
            · exact hs.2.2.2.2.1
            · exact hs.2.2.1.symm
            · exact hs.2.2.2.2.2.1
            · exact hs.2.2.2.2.2.2.1
          · rcases hadj with rfl | rfl | rfl
            · exact hs.2.2.2.2.2.2.2.1
            · exact hs.2.2.2.2.2.2.2.2
            · exact hs.2.2.2.2.2.2.1.symm
          · subst hadj; exact hs.2.2.2.2.2.2.2.1.symm
        | chTrit p v k =>
          have hc := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hchT_ex u v k)))
          fin_cases p <;> simp only [nbrList, List.mem_cons, List.mem_nil_iff, or_false] at hadj
          · rcases hadj with rfl | rfl | rfl | rfl
            · exact hc.1
            · exact hc.2.1
            · exact hc.2.2.1
            · exact hc.2.2.2.1
          · subst hadj; exact hc.1.symm
          · rcases hadj with rfl | rfl | rfl | rfl
            · exact hc.2.2.2.2.1
            · exact hc.2.2.1.symm
            · exact hc.2.2.2.2.2.1
            · exact hc.2.2.2.2.2.2.1
          · rcases hadj with rfl | rfl | rfl
            · exact hc.2.2.2.2.2.2.2.1
            · exact hc.2.2.2.2.2.2.2.2
            · exact hc.2.2.2.2.2.2.1.symm
          · subst hadj; exact hc.2.2.2.2.2.2.2.1.symm
    · intro v a hfix
      cases v with
      | cut _ _ => simp [fixedV] at hfix
      | shore u y =>
        cases y with
        | term _ => simp [fixedV, fixedSV] at hfix
        | termPin _ => simp [fixedV, fixedSV] at hfix; subst hfix; rfl
        | link _ => simp [fixedV, fixedSV] at hfix
        | linkPin _ => simp [fixedV, fixedSV] at hfix; subst hfix; rfl
        | port _ _ => simp [fixedV, fixedSV] at hfix
        | atT p _ => fin_cases p <;> simp [fixedV, fixedSV] at hfix <;> (subst hfix; rfl)
        | atF _ => simp [fixedV, fixedSV] at hfix; subst hfix; rfl
        | c2 p _ => fin_cases p <;> simp [fixedV, fixedSV] at hfix <;> (subst hfix; rfl)
        | c3 p _ => fin_cases p <;> simp [fixedV, fixedSV] at hfix <;> (subst hfix; rfl)
        | sTrit p _ => fin_cases p <;> simp [fixedV, fixedSV] at hfix <;> (subst hfix; rfl)
        | chTrit p _ _ => fin_cases p <;> simp [fixedV, fixedSV] at hfix <;> (subst hfix; rfl)
    · intro e hxe
      dsimp only [c, portV]
      rw [hxe]; rfl
    · intro e
      dsimp only [c, viewV, wireOf, boolColor]
      rw [hvw e.1 e.2]

private theorem card_Link_le_Term {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat} {u : Fin (m + 1)}
    (S : ShoreSpec par home width u) :
    Fintype.card (Link S) ≤ Fintype.card (Term S) := by
  classical
  rw [Fintype.card_sigma]
  have h1 : (Finset.univ : Finset (Fin S.W)).sum (fun w => Fintype.card (Fin (fiberCard S w - 1))) ≤
      (Finset.univ : Finset (Fin S.W)).sum (fun w => fiberCard S w) := by
    refine Finset.sum_le_sum fun w _ => ?_
    rw [Fintype.card_fin]; omega
  have h2 : (Finset.univ : Finset (Fin S.W)).sum (fun w => fiberCard S w) = Fintype.card (Term S) := by
    unfold fiberCard
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr
      { toFun := fun ⟨_, t⟩ => t.1
        invFun := fun t => ⟨wireOf S t, ⟨t, rfl⟩⟩
        left_inv := fun ⟨w, ⟨t, ht⟩⟩ => by subst ht; rfl
        right_inv := fun t => rfl }
  omega

private theorem card_ShoreVert_le {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat} {u : Fin (m + 1)}
    (S : ShoreSpec par home width u) :
    Fintype.card (ShoreVert S) ≤
      25 * (S.nots.length + S.assertT.length + S.assertF.length + S.c2s.length + S.c3s.length) +
      5 * (Fintype.card { i : Fin n // home i = u } * n) +
      17 * (width u + (Finset.univ : Finset { v : Fin (m + 1) // par v = u ∧ v ≠ 0 }).sum (fun v => width v.1)) := by
  classical
  have hT : Fintype.card (Term S) =
      2 * S.nots.length + S.assertT.length + S.assertF.length + 2 * S.c2s.length + 3 * S.c3s.length +
      Fintype.card { i : Fin n // home i = u } * n + 3 * width u +
      3 * (Finset.univ : Finset { v : Fin (m + 1) // par v = u ∧ v ≠ 0 }).sum (fun v => width v.1) := by
    rw [Fintype.card_congr (termEquivSum S)]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma]
    ring
  have hL : (Finset.univ : Finset (Fin S.W)).sum (fun x => fiberCard S x - 1) ≤ Fintype.card (Term S) := by
    have := card_Link_le_Term S
    simpa [Link, Fintype.card_sigma, Fintype.card_fin] using this
  rw [Fintype.card_congr (shoreVertEquivSum S)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma]
  omega

private theorem card_Vert_le {n m : Nat} {par : Fin (m + 1) → Fin (m + 1)}
    {home : Fin n → Fin (m + 1)} {width : Fin (m + 1) → Nat}
    (specs : ∀ u, ShoreSpec par home width u) :
    Fintype.card (Vert specs) ≤
      25 * (Finset.univ : Finset (Fin (m + 1))).sum (fun u =>
        (specs u).nots.length + (specs u).assertT.length + (specs u).assertF.length +
        (specs u).c2s.length + (specs u).c3s.length) +
      5 * n * n + 35 * (Finset.univ : Finset (Fin (m + 1))).sum width := by
  classical
  rw [Fintype.card_congr (vertEquivSum specs), Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum_sv : (Finset.univ : Finset (Fin (m + 1))).sum (fun u => Fintype.card (ShoreVert (specs u))) ≤
      25 * (Finset.univ : Finset (Fin (m + 1))).sum (fun u =>
        (specs u).nots.length + (specs u).assertT.length + (specs u).assertF.length +
        (specs u).c2s.length + (specs u).c3s.length) +
      5 * (Finset.univ : Finset (Fin (m + 1))).sum (fun u => Fintype.card { i : Fin n // home i = u } * n) +
      17 * (Finset.univ : Finset (Fin (m + 1))).sum width +
      17 * (Finset.univ : Finset (Fin (m + 1))).sum (fun u =>
        (Finset.univ : Finset { v : Fin (m + 1) // par v = u ∧ v ≠ 0 }).sum (fun v => width v.1)) := by
    calc (Finset.univ : Finset (Fin (m + 1))).sum (fun u => Fintype.card (ShoreVert (specs u)))
        ≤ (Finset.univ : Finset (Fin (m + 1))).sum (fun u =>
            25 * ((specs u).nots.length + (specs u).assertT.length + (specs u).assertF.length +
              (specs u).c2s.length + (specs u).c3s.length) +
            5 * (Fintype.card { i : Fin n // home i = u } * n) +
            17 * (width u + (Finset.univ : Finset { v : Fin (m + 1) // par v = u ∧ v ≠ 0 }).sum (fun v => width v.1))) :=
          Finset.sum_le_sum fun u _ => card_ShoreVert_le (specs u)
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
          ring
  have hhome : (Finset.univ : Finset (Fin (m + 1))).sum (fun u => Fintype.card { i : Fin n // home i = u } * n) = n * n := by
    rw [← Finset.sum_mul]
    have h1 : (Finset.univ : Finset (Fin (m + 1))).sum (fun u => Fintype.card { i : Fin n // home i = u }) = n := by
      rw [← Fintype.card_sigma]
      have h2 := Fintype.card_congr
        (show (Σ u : Fin (m + 1), { i : Fin n // home i = u }) ≃ Fin n from
          { toFun := fun ⟨_, i⟩ => i.1
            invFun := fun i => ⟨home i, ⟨i, rfl⟩⟩
            left_inv := fun ⟨u, ⟨i, hi⟩⟩ => by subst hi; rfl
            right_inv := fun i => rfl })
      simpa using h2
    rw [h1]
  have hch : (Finset.univ : Finset (Fin (m + 1))).sum (fun u =>
      (Finset.univ : Finset { v : Fin (m + 1) // par v = u ∧ v ≠ 0 }).sum (fun v => width v.1)) ≤
      (Finset.univ : Finset (Fin (m + 1))).sum width := by
    have h1 : (Finset.univ : Finset (Fin (m + 1))).sum (fun u =>
        (Finset.univ : Finset { v : Fin (m + 1) // par v = u ∧ v ≠ 0 }).sum (fun v => width v.1)) =
        (Finset.univ : Finset (Fin (m + 1))).sum (fun u =>
          ((Finset.univ : Finset (Fin (m + 1))).filter (fun v => par v = u ∧ v ≠ 0)).sum width) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_subtype ((Finset.univ : Finset (Fin (m + 1))).filter (fun v => par v = u ∧ v ≠ 0)) (fun _ => by simp)]
    rw [h1]
    have h2 : (Finset.univ : Finset (Fin (m + 1))).sum (fun u =>
        ((Finset.univ : Finset (Fin (m + 1))).filter (fun v => par v = u ∧ v ≠ 0)).sum width) ≤
        (Finset.univ : Finset (Fin (m + 1))).sum (fun u =>
          ((Finset.univ : Finset (Fin (m + 1))).filter (fun v => par v = u)).sum width) := by
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum_of_subset fun v hv => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact hv.1
    have h3 : (Finset.univ : Finset (Fin (m + 1))).sum (fun u =>
        ((Finset.univ : Finset (Fin (m + 1))).filter (fun v => par v = u)).sum width) =
        (Finset.univ : Finset (Fin (m + 1))).sum width :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) width
    omega
  rw [hhome] at hsum_sv
  have h5n : 5 * (n * n) = 5 * n * n := by ring
  have hw_eq : (Finset.univ : Finset (Fin (m + 1))).sum (fun x => width x) = (Finset.univ : Finset (Fin (m + 1))).sum width := rfl
  omega

private structure CBuild where
  W : Nat
  nots : List (Nat × Nat)
  assertT : List Nat
  assertF : List Nat
  c2s : List (Nat × Nat)
  c3s : List (Nat × Nat × Nat)

private def CBuild.empty (W : Nat) : CBuild := ⟨W, [], [], [], [], []⟩

private def CBuild.csize (b : CBuild) : Nat :=
  b.nots.length + b.assertT.length + b.assertF.length + b.c2s.length + b.c3s.length

private def CBuild.WF (b : CBuild) : Prop :=
  (∀ p ∈ b.nots, p.1 < b.W ∧ p.2 < b.W) ∧
  (∀ x ∈ b.assertT, x < b.W) ∧
  (∀ x ∈ b.assertF, x < b.W) ∧
  (∀ p ∈ b.c2s, p.1 < b.W ∧ p.2 < b.W) ∧
  (∀ t ∈ b.c3s, t.1 < b.W ∧ t.2.1 < b.W ∧ t.2.2 < b.W)

private def CBuild.Sat (b : CBuild) (val : Nat → Bool) : Prop :=
  (∀ p ∈ b.nots, val p.2 = !val p.1) ∧
  (∀ x ∈ b.assertT, val x = true) ∧
  (∀ x ∈ b.assertF, val x = false) ∧
  (∀ p ∈ b.c2s, val p.1 = true ∨ val p.2 = true) ∧
  (∀ t ∈ b.c3s, val t.1 = true ∨ val t.2.1 = true ∨ val t.2.2 = true)

private theorem CBuild.sat_congr {b : CBuild} (hwf : b.WF) {v1 v2 : Nat → Bool}
    (heq : ∀ w < b.W, v1 w = v2 w) : b.Sat v1 ↔ b.Sat v2 := by
  refine and_congr (forall₂_congr fun p hp => ?_) (and_congr (forall₂_congr fun x hx => ?_)
    (and_congr (forall₂_congr fun x hx => ?_) (and_congr (forall₂_congr fun p hp => ?_)
      (forall₂_congr fun t ht => ?_))))
  · have h := hwf.1 p hp; rw [heq p.1 h.1, heq p.2 h.2]
  · rw [heq x (hwf.2.1 x hx)]
  · rw [heq x (hwf.2.2.1 x hx)]
  · have h := hwf.2.2.2.1 p hp; rw [heq p.1 h.1, heq p.2 h.2]
  · have h := hwf.2.2.2.2 t ht; rw [heq t.1 h.1, heq t.2.1 h.2.1, heq t.2.2 h.2.2]

private def Extends (b b' : CBuild) (P : (Nat → Bool) → Prop) : Prop :=
  b.W ≤ b'.W ∧ b'.WF ∧
  (∀ val, b'.Sat val → b.Sat val ∧ P val) ∧
  (∀ val, b.Sat val → ∃ val', (∀ w < b.W, val' w = val w) ∧ b'.Sat val')

private theorem Extends.refl {b : CBuild} (hwf : b.WF) : Extends b b (fun _ => True) :=
  ⟨le_rfl, hwf, fun _ hs => ⟨hs, trivial⟩, fun val hs => ⟨val, fun _ _ => rfl, hs⟩⟩

private theorem Extends.trans {b1 b2 b3 : CBuild} {P Q : (Nat → Bool) → Prop}
    (h1 : Extends b1 b2 P) (h2 : Extends b2 b3 Q) :
    Extends b1 b3 (fun val => P val ∧ Q val) := by
  refine ⟨le_trans h1.1 h2.1, h2.2.1, ?_, ?_⟩
  · intro val hs3
    obtain ⟨hs2, hq⟩ := h2.2.2.1 val hs3
    obtain ⟨hs1, hp⟩ := h1.2.2.1 val hs2
    exact ⟨hs1, hp, hq⟩
  · intro val hs1
    obtain ⟨val2, heq2, hs2⟩ := h1.2.2.2 val hs1
    obtain ⟨val3, heq3, hs3⟩ := h2.2.2.2 val2 hs2
    exact ⟨val3, fun w hw => (heq3 w (lt_of_lt_of_le hw h1.1)).trans (heq2 w hw), hs3⟩

private theorem Extends.weaken {b1 b2 : CBuild} {P Q : (Nat → Bool) → Prop}
    (h : Extends b1 b2 P) (himp : ∀ val, b2.Sat val → P val → Q val) : Extends b1 b2 Q :=
  ⟨h.1, h.2.1, fun val hs => let ⟨h1, hp⟩ := h.2.2.1 val hs; ⟨h1, himp val hs hp⟩, h.2.2.2⟩

private def upd (val : Nat → Bool) (w : Nat) (v : Bool) : Nat → Bool :=
  fun x => if x = w then v else val x

private def mkNot (b : CBuild) (x : Nat) : CBuild × Nat :=
  (⟨b.W + 1, (x, b.W) :: b.nots, b.assertT, b.assertF, b.c2s, b.c3s⟩, b.W)

private theorem mkNot_spec (b : CBuild) (hwf : b.WF) (x : Nat) (hx : x < b.W) :
    let res := mkNot b x
    res.2 < res.1.W ∧ res.1.csize = b.csize + 1 ∧
    Extends b res.1 (fun val => val res.2 = !val x) := by
  refine ⟨Nat.lt_succ_self b.W, by dsimp [mkNot, CBuild.csize]; omega, ?_, ?_, ?_, ?_⟩
  · exact Nat.le_succ b.W
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [mkNot, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨Nat.lt_succ_of_lt hx, Nat.lt_succ_self b.W⟩
      · have h := hwf.1 p hp; exact ⟨Nat.lt_succ_of_lt h.1, Nat.lt_succ_of_lt h.2⟩
    · intro y hy; exact Nat.lt_succ_of_lt (hwf.2.1 y hy)
    · intro y hy; exact Nat.lt_succ_of_lt (hwf.2.2.1 y hy)
    · intro p hp; have h := hwf.2.2.2.1 p hp; exact ⟨Nat.lt_succ_of_lt h.1, Nat.lt_succ_of_lt h.2⟩
    · intro t ht; have h := hwf.2.2.2.2 t ht; exact ⟨Nat.lt_succ_of_lt h.1, Nat.lt_succ_of_lt h.2.1, Nat.lt_succ_of_lt h.2.2⟩
  · intro val hs
    refine ⟨⟨fun p hp => hs.1 p (List.mem_cons_of_mem _ hp), hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩,
      hs.1 (x, b.W) (List.mem_cons_self ..)⟩
  · intro val hs
    let val' := upd val b.W (!val x)
    have heq : ∀ w < b.W, val' w = val w := fun w hw => ite_eq_right (ne_of_lt hw)
    have hsat_old : b.Sat val' := (CBuild.sat_congr hwf heq).mpr hs
    refine ⟨val', heq, ?_, hsat_old.2.1, hsat_old.2.2.1, hsat_old.2.2.2.1, hsat_old.2.2.2.2⟩
    intro p hp
    simp only [mkNot, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp [val', upd, ne_of_lt hx]
    · exact hsat_old.1 p hp

private def mkConst (b : CBuild) (c : Bool) : CBuild × Nat :=
  if c then
    (⟨b.W + 1, b.nots, b.W :: b.assertT, b.assertF, b.c2s, b.c3s⟩, b.W)
  else
    (⟨b.W + 1, b.nots, b.assertT, b.W :: b.assertF, b.c2s, b.c3s⟩, b.W)

private theorem mkConst_spec (b : CBuild) (hwf : b.WF) (c : Bool) :
    let res := mkConst b c
    res.2 < res.1.W ∧ res.1.csize = b.csize + 1 ∧
    Extends b res.1 (fun val => val res.2 = c) := by
  cases c
  · refine ⟨Nat.lt_succ_self b.W, by dsimp [mkConst, CBuild.csize]; omega, Nat.le_succ b.W, ?_, ?_, ?_⟩
    · refine ⟨fun p hp => let h := hwf.1 p hp; ⟨Nat.lt_succ_of_lt h.1, Nat.lt_succ_of_lt h.2⟩,
        fun y hy => Nat.lt_succ_of_lt (hwf.2.1 y hy), ?_,
        fun p hp => let h := hwf.2.2.2.1 p hp; ⟨Nat.lt_succ_of_lt h.1, Nat.lt_succ_of_lt h.2⟩,
        fun t ht => let h := hwf.2.2.2.2 t ht; ⟨Nat.lt_succ_of_lt h.1, Nat.lt_succ_of_lt h.2.1, Nat.lt_succ_of_lt h.2.2⟩⟩
      intro y hy; simp only [mkConst, Bool.false_eq_true, ite_false, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact Nat.lt_succ_self b.W
      · exact Nat.lt_succ_of_lt (hwf.2.2.1 y hy)
    · intro val hs
      exact ⟨⟨hs.1, hs.2.1, fun y hy => hs.2.2.1 y (List.mem_cons_of_mem _ hy), hs.2.2.2.1, hs.2.2.2.2⟩,
        hs.2.2.1 b.W (List.mem_cons_self ..)⟩
    · intro val hs
      let val' := upd val b.W false
      have heq : ∀ w < b.W, val' w = val w := fun w hw => ite_eq_right (ne_of_lt hw)
      have hsat_old : b.Sat val' := (CBuild.sat_congr hwf heq).mpr hs
      refine ⟨val', heq, hsat_old.1, hsat_old.2.1, ?_, hsat_old.2.2.2.1, hsat_old.2.2.2.2⟩
      intro y hy; simp only [mkConst, Bool.false_eq_true, ite_false, List.mem_cons] at hy
      rcases hy with rfl | hy
      · simp [val', upd]
      · exact hsat_old.2.2.1 y hy
  · refine ⟨Nat.lt_succ_self b.W, by dsimp [mkConst, CBuild.csize]; omega, Nat.le_succ b.W, ?_, ?_, ?_⟩
    · refine ⟨fun p hp => let h := hwf.1 p hp; ⟨Nat.lt_succ_of_lt h.1, Nat.lt_succ_of_lt h.2⟩, ?_,
        fun y hy => Nat.lt_succ_of_lt (hwf.2.2.1 y hy),
        fun p hp => let h := hwf.2.2.2.1 p hp; ⟨Nat.lt_succ_of_lt h.1, Nat.lt_succ_of_lt h.2⟩,
        fun t ht => let h := hwf.2.2.2.2 t ht; ⟨Nat.lt_succ_of_lt h.1, Nat.lt_succ_of_lt h.2.1, Nat.lt_succ_of_lt h.2.2⟩⟩
      intro y hy; simp only [mkConst, ite_true, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact Nat.lt_succ_self b.W
      · exact Nat.lt_succ_of_lt (hwf.2.1 y hy)
    · intro val hs
      exact ⟨⟨hs.1, fun y hy => hs.2.1 y (List.mem_cons_of_mem _ hy), hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩,
        hs.2.1 b.W (List.mem_cons_self ..)⟩
    · intro val hs
      let val' := upd val b.W true
      have heq : ∀ w < b.W, val' w = val w := fun w hw => ite_eq_right (ne_of_lt hw)
      have hsat_old : b.Sat val' := (CBuild.sat_congr hwf heq).mpr hs
      refine ⟨val', heq, hsat_old.1, ?_, hsat_old.2.2.1, hsat_old.2.2.2.1, hsat_old.2.2.2.2⟩
      intro y hy; simp only [mkConst, ite_true, List.mem_cons] at hy
      rcases hy with rfl | hy
      · simp [val', upd]
      · exact hsat_old.2.1 y hy

private def mkAnd (b : CBuild) (x y : Nat) : CBuild × Nat :=
  let (b1, nx) := mkNot b x
  let (b2, ny) := mkNot b1 y
  let z := b2.W
  let b3 : CBuild := ⟨b2.W + 1, b2.nots, b2.assertT, b2.assertF, b2.c2s, b2.c3s⟩
  let (b4, nz) := mkNot b3 z
  (⟨b4.W, b4.nots, b4.assertT, b4.assertF, (x, nz) :: (y, nz) :: b4.c2s, (nx, ny, z) :: b4.c3s⟩, z)

private theorem mkAnd_spec (b : CBuild) (hwf : b.WF) (x y : Nat) (hx : x < b.W) (hy : y < b.W) :
    let res := mkAnd b x y
    res.2 < res.1.W ∧ res.1.csize = b.csize + 6 ∧
    Extends b res.1 (fun val => val res.2 = (val x && val y)) := by
  dsimp only [mkAnd]
  set b1 := (mkNot b x).1
  set nx := (mkNot b x).2
  have h1 := mkNot_spec b hwf x hx
  set b2 := (mkNot b1 y).1
  set ny := (mkNot b1 y).2
  have h2 := mkNot_spec b1 h1.2.2.2.1 y (lt_of_lt_of_le hy h1.2.2.1)
  set z := b2.W
  set b3 : CBuild := ⟨b2.W + 1, b2.nots, b2.assertT, b2.assertF, b2.c2s, b2.c3s⟩
  have hwf3 : b3.WF := by
    have hwf2 := h2.2.2.2.1
    exact ⟨fun p hp => let h := hwf2.1 p hp; ⟨Nat.lt_succ_of_lt h.1, Nat.lt_succ_of_lt h.2⟩,
      fun w hw => Nat.lt_succ_of_lt (hwf2.2.1 w hw),
      fun w hw => Nat.lt_succ_of_lt (hwf2.2.2.1 w hw),
      fun p hp => let h := hwf2.2.2.2.1 p hp; ⟨Nat.lt_succ_of_lt h.1, Nat.lt_succ_of_lt h.2⟩,
      fun t ht => let h := hwf2.2.2.2.2 t ht; ⟨Nat.lt_succ_of_lt h.1, Nat.lt_succ_of_lt h.2.1, Nat.lt_succ_of_lt h.2.2⟩⟩
  set b4 := (mkNot b3 z).1
  set nz := (mkNot b3 z).2
  have h4 := mkNot_spec b3 hwf3 z (Nat.lt_succ_self b2.W)
  have hx4 : x < b4.W := lt_of_lt_of_le hx (le_trans h1.2.2.1 (le_trans h2.2.2.1 (le_trans (Nat.le_succ _) h4.2.2.1)))
  have hy4 : y < b4.W := lt_of_lt_of_le hy (le_trans h1.2.2.1 (le_trans h2.2.2.1 (le_trans (Nat.le_succ _) h4.2.2.1)))
  have hnx4 : nx < b4.W := lt_of_lt_of_le h1.1 (le_trans h2.2.2.1 (le_trans (Nat.le_succ _) h4.2.2.1))
  have hny4 : ny < b4.W := lt_of_lt_of_le h2.1 (le_trans (Nat.le_succ _) h4.2.2.1)
  have hz4 : z < b4.W := lt_of_lt_of_le (Nat.lt_succ_self b2.W) h4.2.2.1
  have hnz4 : nz < b4.W := h4.1
  have hcs : (⟨b4.W, b4.nots, b4.assertT, b4.assertF, (x, nz) :: (y, nz) :: b4.c2s, (nx, ny, z) :: b4.c3s⟩ : CBuild).csize = b.csize + 6 := by
    have h4c : b4.csize = b3.csize + 1 := h4.2.1
    have h3c : b3.csize = b2.csize := rfl
    have h2c : b2.csize = b1.csize + 1 := h2.2.1
    have h1c : b1.csize = b.csize + 1 := h1.2.1
    have hgoal : (⟨b4.W, b4.nots, b4.assertT, b4.assertF, (x, nz) :: (y, nz) :: b4.c2s, (nx, ny, z) :: b4.c3s⟩ : CBuild).csize = b4.csize + 3 := by
      dsimp only [CBuild.csize]; simp only [List.length_cons]; omega
    omega
  refine ⟨hz4, hcs, le_trans h1.2.2.1 (le_trans h2.2.2.1 (le_trans (Nat.le_succ _) h4.2.2.1)), ?_, ?_, ?_⟩
  · have hwf4 := h4.2.2.2.1
    refine ⟨hwf4.1, hwf4.2.1, hwf4.2.2.1, ?_, ?_⟩
    · intro p hp; simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | hp
      · exact ⟨hx4, hnz4⟩
      · exact ⟨hy4, hnz4⟩
      · exact hwf4.2.2.2.1 p hp
    · intro t ht; simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact ⟨hnx4, hny4, hz4⟩
      · exact hwf4.2.2.2.2 t ht
  · intro val hs
    have hs4 : b4.Sat val := ⟨hs.1, hs.2.1, hs.2.2.1,
      fun p hp => hs.2.2.2.1 p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)),
      fun t ht => hs.2.2.2.2 t (List.mem_cons_of_mem _ ht)⟩
    obtain ⟨hs3, hnz_eq⟩ := h4.2.2.2.2.1 val hs4
    have hs2 : b2.Sat val := hs3
    obtain ⟨hs1, hny_eq⟩ := h2.2.2.2.2.1 val hs2
    obtain ⟨hs0, hnx_eq⟩ := h1.2.2.2.2.1 val hs1
    have hc1 := hs.2.2.2.1 (x, nz) (List.mem_cons_self ..)
    have hc2 := hs.2.2.2.1 (y, nz) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hc3 := hs.2.2.2.2 (nx, ny, z) (List.mem_cons_self ..)
    refine ⟨hs0, ?_⟩
    rw [hnz_eq] at hc1 hc2
    rw [hnx_eq, hny_eq] at hc3
    cases hx' : val x <;> cases hy' : val y <;> cases hz' : val z <;> simp_all
  · intro val hs0
    obtain ⟨val1, heq1, hs1⟩ := h1.2.2.2.2.2 val hs0
    obtain ⟨val2, heq2, hs2⟩ := h2.2.2.2.2.2 val1 hs1
    let val3 := upd val2 z (val2 x && val2 y)
    have heq3 : ∀ w < b2.W, val3 w = val2 w := fun w hw => ite_eq_right (ne_of_lt hw)
    have hs3 : b3.Sat val3 := (CBuild.sat_congr h2.2.2.2.1 heq3).mpr hs2
    obtain ⟨val4, heq4, hs4⟩ := h4.2.2.2.2.2 val3 hs3
    have hval_x : val4 x = val2 x := (heq4 x (Nat.lt_succ_of_lt (lt_of_lt_of_le hx (le_trans h1.2.2.1 h2.2.2.1)))).trans
      (heq3 x (lt_of_lt_of_le hx (le_trans h1.2.2.1 h2.2.2.1)))
    have hval_y : val4 y = val2 y := (heq4 y (Nat.lt_succ_of_lt (lt_of_lt_of_le hy (le_trans h1.2.2.1 h2.2.2.1)))).trans
      (heq3 y (lt_of_lt_of_le hy (le_trans h1.2.2.1 h2.2.2.1)))
    have hval_z : val4 z = (val2 x && val2 y) := by
      rw [heq4 z (Nat.lt_succ_self b2.W)]; simp [val3, upd]
    obtain ⟨hs3', hnz_eq⟩ := h4.2.2.2.2.1 val4 hs4
    obtain ⟨hs1', hny_eq⟩ := h2.2.2.2.2.1 val4 hs3'
    obtain ⟨_, hnx_eq⟩ := h1.2.2.2.2.1 val4 hs1'
    refine ⟨val4, ?_, hs4.1, hs4.2.1, hs4.2.2.1, ?_, ?_⟩
    · intro w hw
      have hw1 : w < b1.W := lt_of_lt_of_le hw h1.2.2.1
      have hw2 : w < b2.W := lt_of_lt_of_le hw1 h2.2.2.1
      exact (heq4 w (Nat.lt_succ_of_lt hw2)).trans ((heq3 w hw2).trans ((heq2 w hw1).trans (heq1 w hw)))
    · intro p hp; simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | hp
      · rw [hnz_eq, hval_x, hval_z]; cases val2 x <;> cases val2 y <;> simp
      · rw [hnz_eq, hval_y, hval_z]; cases val2 x <;> cases val2 y <;> simp
      · exact hs4.2.2.2.1 p hp
    · intro t ht; simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · rw [hnx_eq, hny_eq, hval_x, hval_y, hval_z]; cases val2 x <;> cases val2 y <;> simp
      · exact hs4.2.2.2.2 t ht

private def mkOr (b : CBuild) (x y : Nat) : CBuild × Nat :=
  let (b1, nx) := mkNot b x
  let (b2, ny) := mkNot b1 y
  let (b3, w) := mkAnd b2 nx ny
  mkNot b3 w

private theorem mkOr_spec (b : CBuild) (hwf : b.WF) (x y : Nat) (hx : x < b.W) (hy : y < b.W) :
    let res := mkOr b x y
    res.2 < res.1.W ∧ res.1.csize = b.csize + 9 ∧
    Extends b res.1 (fun val => val res.2 = (val x || val y)) := by
  dsimp only [mkOr]
  have h1 := mkNot_spec b hwf x hx
  have h2 := mkNot_spec (mkNot b x).1 h1.2.2.2.1 y (lt_of_lt_of_le hy h1.2.2.1)
  have h3 := mkAnd_spec (mkNot (mkNot b x).1 y).1 h2.2.2.2.1 (mkNot b x).2 (mkNot (mkNot b x).1 y).2
    (lt_of_lt_of_le h1.1 h2.2.2.1) h2.1
  have h4 := mkNot_spec (mkAnd (mkNot (mkNot b x).1 y).1 (mkNot b x).2 (mkNot (mkNot b x).1 y).2).1
    h3.2.2.2.1 (mkAnd (mkNot (mkNot b x).1 y).1 (mkNot b x).2 (mkNot (mkNot b x).1 y).2).2 h3.1
  refine ⟨h4.1, by omega, ?_⟩
  have hcomp := (h1.2.2.trans h2.2.2).trans (h3.2.2.trans h4.2.2)
  refine hcomp.weaken fun val _ ⟨⟨hnx, hny⟩, hand, hout⟩ => ?_
  rw [hout, hand, hnx, hny]
  cases val x <;> cases val y <;> rfl

private def mkOrList (b : CBuild) : List Nat → CBuild × Nat
  | [] => mkConst b false
  | x :: xs =>
    let (b1, r) := mkOrList b xs
    mkOr b1 x r

private theorem mkOrList_spec (b : CBuild) (hwf : b.WF) (xs : List Nat) (hxs : ∀ x ∈ xs, x < b.W) :
    let res := mkOrList b xs
    res.2 < res.1.W ∧ res.1.csize ≤ b.csize + 1 + 9 * xs.length ∧
    Extends b res.1 (fun val => val res.2 = xs.any val) := by
  induction xs generalizing b with
  | nil =>
    dsimp only [mkOrList]
    have h := mkConst_spec b hwf false
    exact ⟨h.1, by simp; omega, h.2.2.weaken fun val _ hv => by simpa using hv⟩
  | cons x rest ih =>
    dsimp only [mkOrList]
    have h1 := ih b hwf (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx : x < (mkOrList b rest).1.W := lt_of_lt_of_le (hxs x (List.mem_cons_self ..)) h1.2.2.1
    have h2 := mkOr_spec (mkOrList b rest).1 h1.2.2.2.1 x (mkOrList b rest).2 hx h1.1
    refine ⟨h2.1, by simp only [List.length_cons]; omega, (h1.2.2.trans h2.2.2).weaken fun val _ ⟨hr, ho⟩ => ?_⟩
    simp only [List.any_cons, ho, hr]

private def mkCountStep (b : CBuild) (x nx : Nat) (prev : List Nat) : CBuild × List Nat :=
  let rec go (b0 : CBuild) (s : Nat) : CBuild × List Nat :=
    match s with
    | 0 =>
      let (b1, w0) := mkAnd b0 nx (prev.getD 0 0)
      (b1, [w0])
    | k + 1 =>
      let (b1, pref) := go b0 k
      if k + 1 < prev.length then
        let (b2, t1) := mkAnd b1 x (prev.getD k 0)
        let (b3, t2) := mkAnd b2 nx (prev.getD (k + 1) 0)
        let (b4, w) := mkOr b3 t1 t2
        (b4, pref ++ [w])
      else
        let (b2, w) := mkAnd b1 x (prev.getD k 0)
        (b2, pref ++ [w])
  go b prev.length

private theorem mkCountStep_go_spec (b : CBuild) (hwf : b.WF) (x nx : Nat)
    (hx : x < b.W) (hnx : nx < b.W) (prev : List Nat) (hprev : ∀ w ∈ prev, w < b.W) (hlen : 0 < prev.length)
    (s : Nat) (hs : s ≤ prev.length) :
    let res := mkCountStep.go x nx prev b s
    res.2.length = s + 1 ∧
    (∀ w ∈ res.2, w < res.1.W) ∧
    res.1.csize ≤ b.csize + 21 * (s + 1) ∧
    Extends b res.1 (fun val =>
      val nx = !val x →
      ∀ j : Nat, j ≤ s →
        val (res.2.getD j 0) =
          if j = 0 then (!val x && val (prev.getD 0 0))
          else if j < prev.length then ((val x && val (prev.getD (j - 1) 0)) || (!val x && val (prev.getD j 0)))
          else (val x && val (prev.getD (j - 1) 0))) := by
  have hgetD_lt : ∀ idx < prev.length, prev.getD idx 0 < b.W := fun idx hidx => by
    have hmem : prev[idx] ∈ prev := List.getElem_mem hidx
    have heq : prev.getD idx 0 = prev[idx] := by simp [List.getD, List.getElem?_eq_getElem hidx]
    rw [heq]; exact hprev _ hmem
  induction s with
  | zero =>
    dsimp only [mkCountStep.go]
    have h1 := mkAnd_spec b hwf nx (prev.getD 0 0) hnx (hgetD_lt 0 hlen)
    refine ⟨rfl, fun w hw => by simp at hw; subst hw; exact h1.1, by omega, ?_⟩
    refine h1.2.2.weaken fun val _ hw hnx_eq j hj => ?_
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [List.getD_cons_zero, ite_true, hw, hnx_eq]
  | succ k ih =>
    dsimp only [mkCountStep.go]
    have hih := ih (by omega)
    set b1 := (mkCountStep.go x nx prev b k).1
    set pref := (mkCountStep.go x nx prev b k).2
    have hlen_p : pref.length = k + 1 := hih.1
    have hW1 : b.W ≤ b1.W := hih.2.2.2.1
    have hwf1 : b1.WF := hih.2.2.2.2.1
    by_cases hlt : k + 1 < prev.length
    · rw [ite_eq_left hlt]
      have h2 := mkAnd_spec b1 hwf1 x (prev.getD k 0) (lt_of_lt_of_le hx hW1) (lt_of_lt_of_le (hgetD_lt k (by omega)) hW1)
      set b2 := (mkAnd b1 x (prev.getD k 0)).1
      set t1 := (mkAnd b1 x (prev.getD k 0)).2
      have h3 := mkAnd_spec b2 h2.2.2.2.1 nx (prev.getD (k + 1) 0)
        (lt_of_lt_of_le hnx (le_trans hW1 h2.2.2.1))
        (lt_of_lt_of_le (hgetD_lt (k + 1) hlt) (le_trans hW1 h2.2.2.1))
      set b3 := (mkAnd b2 nx (prev.getD (k + 1) 0)).1
      set t2 := (mkAnd b2 nx (prev.getD (k + 1) 0)).2
      have h4 := mkOr_spec b3 h3.2.2.2.1 t1 t2 (lt_of_lt_of_le h2.1 h3.2.2.1) h3.1
      set b4 := (mkOr b3 t1 t2).1
      set w := (mkOr b3 t1 t2).2
      have hcs4 : b4.csize ≤ b.csize + 21 * (k + 1 + 1) := by
        have hc1 : b1.csize ≤ b.csize + 21 * (k + 1) := hih.2.2.1
        have hc2 : b2.csize = b1.csize + 6 := h2.2.1
        have hc3 : b3.csize = b2.csize + 6 := h3.2.1
        have hc4 : b4.csize = b3.csize + 9 := h4.2.1
        omega
      refine ⟨by simp [hlen_p], ?_, hcs4, ?_⟩
      · intro y hy
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact lt_of_lt_of_le (hih.2.1 y hy) (le_trans h2.2.2.1 (le_trans h3.2.2.1 h4.2.2.1))
        · exact h4.1
      · refine (hih.2.2.2.trans (h2.2.2.trans (h3.2.2.trans h4.2.2))).weaken fun val _ ⟨hpref, ht1, ht2, hw⟩ hnx_eq j hj => ?_
        by_cases hjk : j ≤ k
        · have hget : (pref ++ [w]).getD j 0 = pref.getD j 0 := by
            simp only [List.getD, List.getElem?_append_left (by omega : j < pref.length)]
          rw [hget]
          exact hpref hnx_eq j hjk
        · have hj_eq : j = k + 1 := by omega
          subst hj_eq
          have hget : (pref ++ [w]).getD (k + 1) 0 = w := by
            simp only [List.getD, List.getElem?_append_right (by omega : pref.length ≤ k + 1), hlen_p, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          rw [hget, hw, ht1, ht2, hnx_eq]
          simp [hlt]
    · rw [ite_eq_right hlt]
      have h2 := mkAnd_spec b1 hwf1 x (prev.getD k 0) (lt_of_lt_of_le hx hW1) (lt_of_lt_of_le (hgetD_lt k (by omega)) hW1)
      set b2 := (mkAnd b1 x (prev.getD k 0)).1
      set w := (mkAnd b1 x (prev.getD k 0)).2
      have hcs2 : b2.csize ≤ b.csize + 21 * (k + 1 + 1) := by
        have hc1 : b1.csize ≤ b.csize + 21 * (k + 1) := hih.2.2.1
        have hc2 : b2.csize = b1.csize + 6 := h2.2.1
        omega
      refine ⟨by simp [hlen_p], ?_, hcs2, ?_⟩
      · intro y hy
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact lt_of_lt_of_le (hih.2.1 y hy) h2.2.2.1
        · exact h2.1
      · refine (hih.2.2.2.trans h2.2.2).weaken fun val _ ⟨hpref, hw⟩ hnx_eq j hj => ?_
        by_cases hjk : j ≤ k
        · have hget : (pref ++ [w]).getD j 0 = pref.getD j 0 := by
            simp only [List.getD, List.getElem?_append_left (by omega : j < pref.length)]
          rw [hget]
          exact hpref hnx_eq j hjk
        · have hj_eq : j = k + 1 := by omega
          subst hj_eq
          have hget : (pref ++ [w]).getD (k + 1) 0 = w := by
            simp only [List.getD, List.getElem?_append_right (by omega : pref.length ≤ k + 1), hlen_p, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          rw [hget, hw]
          simp [hlt]

private def mkCountDP (b : CBuild) : List Nat → CBuild × List Nat
  | [] =>
    let (b1, w0) := mkConst b true
    (b1, [w0])
  | x :: rest =>
    let (b1, prev) := mkCountDP b rest
    let (b2, nx) := mkNot b1 x
    mkCountStep b2 x nx prev

private theorem mkCountDP_spec (b : CBuild) (hwf : b.WF) (bits : List Nat) (hbits : ∀ w ∈ bits, w < b.W) :
    let res := mkCountDP b bits
    res.2.length = bits.length + 1 ∧
    (∀ w ∈ res.2, w < res.1.W) ∧
    res.1.csize ≤ b.csize + 1 + 22 * (bits.length + 1) ^ 2 ∧
    Extends b res.1 (fun val => ∀ j ≤ bits.length,
      val (res.2.getD j 0) = decide ((bits.filter val).length = j)) := by
  induction bits generalizing b with
  | nil =>
    dsimp only [mkCountDP]
    have h1 := mkConst_spec b hwf true
    refine ⟨rfl, fun w hw => by simp at hw; subst hw; exact h1.1, by simp; omega, ?_⟩
    refine h1.2.2.weaken fun val _ hw j hj => ?_
    simp only [List.length_nil] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp [hw]
  | cons x rest ih =>
    dsimp only [mkCountDP]
    have h1 := ih b hwf (fun y hy => hbits y (List.mem_cons_of_mem _ hy))
    set b1 := (mkCountDP b rest).1
    set prev := (mkCountDP b rest).2
    have hx1 : x < b1.W := lt_of_lt_of_le (hbits x (List.mem_cons_self ..)) h1.2.2.2.1
    have h2 := mkNot_spec b1 h1.2.2.2.2.1 x hx1
    set b2 := (mkNot b1 x).1
    set nx := (mkNot b1 x).2
    have hlen1 : prev.length = rest.length + 1 := h1.1
    have h3 := mkCountStep_go_spec b2 h2.2.2.2.1 x nx (lt_of_lt_of_le hx1 h2.2.2.1) h2.1 prev
      (fun w hw => lt_of_lt_of_le (h1.2.1 w hw) h2.2.2.1) (by omega) prev.length le_rfl
    have hcs_bound : (mkCountStep b2 x nx prev).1.csize ≤ b.csize + 1 + 22 * (rest.length + 2) ^ 2 := by
      have hc1 : b1.csize ≤ b.csize + 1 + 22 * (rest.length + 1) ^ 2 := h1.2.2.1
      have hc2 : b2.csize = b1.csize + 1 := h2.2.1
      have hc3 : (mkCountStep b2 x nx prev).1.csize ≤ b2.csize + 21 * (prev.length + 1) := h3.2.2.1
      have hsq : (rest.length + 2) ^ 2 = (rest.length + 1) ^ 2 + 2 * (rest.length + 1) + 1 := by ring
      omega
    refine ⟨by dsimp only [mkCountStep]; rw [h3.1, hlen1]; rfl, h3.2.1, hcs_bound, ?_⟩
    refine (h1.2.2.2.trans (h2.2.2.trans h3.2.2.2)).weaken fun val _ ⟨hprev, hnx_eq, hstep⟩ j hj => ?_
    have hstep_j := hstep hnx_eq j (by rw [hlen1]; exact hj)
    dsimp only [mkCountStep]
    rw [hstep_j, hlen1]
    have hfilt : ((x :: rest).filter val).length = (rest.filter val).length + (if val x then 1 else 0) := by
      simp [List.filter_cons]
      split_ifs <;> simp <;> omega
    rw [hfilt]
    cases hx' : val x
    · simp only [Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_false, add_zero]
      by_cases hj0 : j = 0
      · subst hj0
        rw [ite_eq_left rfl]
        exact hprev 0 (Nat.zero_le _)
      · rw [ite_eq_right hj0]
        by_cases hjlt : j < rest.length + 1
        · rw [ite_eq_left hjlt, hprev j (by omega)]
        · rw [ite_eq_right hjlt]
          have hlen_le : (rest.filter val).length ≤ rest.length := List.length_filter_le _ _
          have hne : (rest.filter val).length ≠ j := by omega
          simp [hne]
    · simp only [Bool.not_true, Bool.false_and, Bool.true_and, Bool.or_false, ite_true]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · rw [ite_eq_right hj0]
        have hj_le : j - 1 ≤ rest.length := by simp only [List.length_cons] at hj; omega
        have hprev_jm1 := hprev (j - 1) hj_le
        by_cases hjlt : j < rest.length + 1
        · rw [ite_eq_left hjlt, hprev_jm1]
          by_cases h : (rest.filter val).length = j - 1
          · rw [decide_eq_true h, decide_eq_true (by omega)]
          · rw [decide_eq_false h, decide_eq_false (by omega)]
        · rw [ite_eq_right hjlt, hprev_jm1]
          by_cases h : (rest.filter val).length = j - 1
          · rw [decide_eq_true h, decide_eq_true (by omega)]
          · rw [decide_eq_false h, decide_eq_false (by omega)]

private def isValidTrit (p q : Bool) : Prop := ¬(p = true ∧ q = true)

private def tritNat (p q : Bool) : Nat := if q then 2 else if p then 1 else 0

private def natTrit0 (x k : Nat) : Bool := decide ((x / 3 ^ k) % 3 = 1)

private def natTrit1 (x k : Nat) : Bool := decide ((x / 3 ^ k) % 3 = 2)

private theorem isValidTrit_nat (x k : Nat) : isValidTrit (natTrit0 x k) (natTrit1 x k) := by
  simp only [isValidTrit, natTrit0, natTrit1, decide_eq_true_eq]
  omega

private theorem tritNat_nat (x k : Nat) : tritNat (natTrit0 x k) (natTrit1 x k) = (x / 3 ^ k) % 3 := by
  simp only [tritNat, natTrit0, natTrit1, decide_eq_true_eq]
  have hlt : (x / 3 ^ k) % 3 < 3 := Nat.mod_lt _ (by omega)
  split_ifs <;> omega

private def tritVecVal (W : Nat) (f : Fin W → Bool × Bool) : Nat :=
  (Finset.univ : Finset (Fin W)).sum fun k => tritNat (f k).1 (f k).2 * 3 ^ k.val

private theorem tritVecVal_of_nat (W x : Nat) (hx : x < 3 ^ W) :
    tritVecVal W (fun k => (natTrit0 x k.val, natTrit1 x k.val)) = x := by
  induction W generalizing x with
  | zero =>
    simp only [Nat.pow_zero] at hx
    simp only [tritVecVal, Finset.univ_eq_empty, Finset.sum_empty]
    omega
  | succ W ih =>
    unfold tritVecVal
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.pow_zero, Nat.div_one, mul_one, tritNat_nat, Fin.val_succ]
    have hdiv_lt : x / 3 < 3 ^ W := by
      rw [Nat.pow_succ] at hx
      omega
    have hsum : (Finset.univ : Finset (Fin W)).sum (fun k => (x / 3 ^ (k.val + 1)) % 3 * 3 ^ (k.val + 1)) =
        3 * tritVecVal W (fun k => (natTrit0 (x / 3) k.val, natTrit1 (x / 3) k.val)) := by
      rw [tritVecVal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [tritNat_nat, Nat.pow_succ, Nat.div_div_eq_div_mul, mul_comm 3 (3 ^ k.val)]
      ring
    rw [hsum, ih (x / 3) hdiv_lt]
    omega

private theorem tritVecVal_digit (W : Nat) (f : Fin W → Bool × Bool)
    (hf : ∀ k, isValidTrit (f k).1 (f k).2) (k : Fin W) :
    (tritVecVal W f / 3 ^ k.val) % 3 = tritNat (f k).1 (f k).2 := by
  induction W with
  | zero => exact k.elim0
  | succ W ih =>
    have hlt0 : tritNat (f 0).1 (f 0).2 < 3 := by
      unfold tritNat; split_ifs <;> omega
    have hsplit : tritVecVal (W + 1) f = tritNat (f 0).1 (f 0).2 + 3 * tritVecVal W (fun j => f j.succ) := by
      unfold tritVecVal
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, Nat.pow_zero, mul_one, Fin.val_succ, Nat.pow_succ]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    cases k using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, Nat.pow_zero, Nat.div_one]
      omega
    | succ j =>
      simp only [Fin.val_succ, Nat.pow_succ, mul_comm (3 ^ j.val) 3, ← Nat.div_div_eq_div_mul]
      have hdiv : (tritNat (f 0).1 (f 0).2 + 3 * tritVecVal W (fun r => f r.succ)) / 3 =
          tritVecVal W (fun r => f r.succ) := by omega
      rw [hdiv]
      exact ih (fun r => f r.succ) (fun r => hf r.succ) j

private def mkTritZero (b : CBuild) (a0 a1 : Nat) : CBuild × Nat :=
  let (b1, a01) := mkOr b a0 a1
  mkNot b1 a01

private theorem mkTritZero_spec (b : CBuild) (hwf : b.WF) (a0 a1 : Nat) (ha0 : a0 < b.W) (ha1 : a1 < b.W) :
    let res := mkTritZero b a0 a1
    res.2 < res.1.W ∧ res.1.csize = b.csize + 10 ∧
    Extends b res.1 (fun val => val res.2 = !(val a0 || val a1)) := by
  dsimp only [mkTritZero]
  have h1 := mkOr_spec b hwf a0 a1 ha0 ha1
  have h2 := mkNot_spec (mkOr b a0 a1).1 h1.2.2.2.1 (mkOr b a0 a1).2 h1.1
  exact ⟨h2.1, by omega, (h1.2.2.trans h2.2.2).weaken fun val _ ⟨ho, hn⟩ => by rw [hn, ho]⟩

private def mkOr3 (b : CBuild) (x y z : Nat) : CBuild × Nat :=
  let (b1, xy) := mkOr b x y
  mkOr b1 xy z

private theorem mkOr3_spec (b : CBuild) (hwf : b.WF) (x y z : Nat)
    (hx : x < b.W) (hy : y < b.W) (hz : z < b.W) :
    let res := mkOr3 b x y z
    res.2 < res.1.W ∧ res.1.csize = b.csize + 18 ∧
    Extends b res.1 (fun val => val res.2 = (val x || val y || val z)) := by
  dsimp only [mkOr3]
  have h1 := mkOr_spec b hwf x y hx hy
  have h2 := mkOr_spec (mkOr b x y).1 h1.2.2.2.1 (mkOr b x y).2 z h1.1 (lt_of_lt_of_le hz h1.2.2.1)
  exact ⟨h2.1, by omega, (h1.2.2.trans h2.2.2).weaken fun val _ ⟨hxy, hxyz⟩ => by rw [hxyz, hxy]⟩

private def mkTritE (b : CBuild) (a0 a1 b0 b1 : Nat) : CBuild × Nat × Nat × Nat × Nat × Nat :=
  let (b1', az) := mkTritZero b a0 a1
  let (b2', bz) := mkTritZero b1' b0 b1
  let (b3', p00) := mkAnd b2' az bz
  let (b4', p01) := mkAnd b3' az b0
  let (b5', p02) := mkAnd b4' az b1
  let (b6', p10) := mkAnd b5' a0 bz
  let (b7', p11) := mkAnd b6' a0 b0
  let (b8', p12) := mkAnd b7' a0 b1
  let (b9', p20) := mkAnd b8' a1 bz
  let (b10', p21) := mkAnd b9' a1 b0
  let (b11', p22) := mkAnd b10' a1 b1
  let (b12', e1) := mkOr b11' p01 p10
  let (b13', e2) := mkOr3 b12' p02 p11 p20
  let (b14', e3) := mkOr b13' p12 p21
  (b14', p00, e1, e2, e3, p22)

private theorem mkTritE_spec (b : CBuild) (hwf : b.WF) (a0 a1 b0 b1 : Nat)
    (ha0 : a0 < b.W) (ha1 : a1 < b.W) (hb0 : b0 < b.W) (hb1 : b1 < b.W) :
    let res := mkTritE b a0 a1 b0 b1
    res.2.1 < res.1.W ∧ res.2.2.1 < res.1.W ∧ res.2.2.2.1 < res.1.W ∧ res.2.2.2.2.1 < res.1.W ∧ res.2.2.2.2.2 < res.1.W ∧
    res.1.csize ≤ b.csize + 120 ∧
    Extends b res.1 (fun val =>
      let az := !(val a0 || val a1)
      let bz := !(val b0 || val b1)
      val res.2.1 = (az && bz) ∧
      val res.2.2.1 = ((az && val b0) || (val a0 && bz)) ∧
      val res.2.2.2.1 = ((az && val b1) || (val a0 && val b0) || (val a1 && bz)) ∧
      val res.2.2.2.2.1 = ((val a0 && val b1) || (val a1 && val b0)) ∧
      val res.2.2.2.2.2 = (val a1 && val b1)) := by
  dsimp only [mkTritE]
  set r1 := mkTritZero b a0 a1
  have h1 := mkTritZero_spec b hwf a0 a1 ha0 ha1
  have h1w : r1.2 < r1.1.W := h1.1; have h1W : b.W ≤ r1.1.W := h1.2.2.1; have h1c : r1.1.csize = b.csize + 10 := h1.2.1
  set r2 := mkTritZero r1.1 b0 b1
  have h2 := mkTritZero_spec r1.1 h1.2.2.2.1 b0 b1 (by omega) (by omega)
  have h2w : r2.2 < r2.1.W := h2.1; have h2W : r1.1.W ≤ r2.1.W := h2.2.2.1; have h2c : r2.1.csize = r1.1.csize + 10 := h2.2.1
  set r3 := mkAnd r2.1 r1.2 r2.2
  have h3 := mkAnd_spec r2.1 h2.2.2.2.1 r1.2 r2.2 (by omega) (by omega)
  have h3w : r3.2 < r3.1.W := h3.1; have h3W : r2.1.W ≤ r3.1.W := h3.2.2.1; have h3c : r3.1.csize = r2.1.csize + 6 := h3.2.1
  set r4 := mkAnd r3.1 r1.2 b0
  have h4 := mkAnd_spec r3.1 h3.2.2.2.1 r1.2 b0 (by omega) (by omega)
  have h4w : r4.2 < r4.1.W := h4.1; have h4W : r3.1.W ≤ r4.1.W := h4.2.2.1; have h4c : r4.1.csize = r3.1.csize + 6 := h4.2.1
  set r5 := mkAnd r4.1 r1.2 b1
  have h5 := mkAnd_spec r4.1 h4.2.2.2.1 r1.2 b1 (by omega) (by omega)
  have h5w : r5.2 < r5.1.W := h5.1; have h5W : r4.1.W ≤ r5.1.W := h5.2.2.1; have h5c : r5.1.csize = r4.1.csize + 6 := h5.2.1
  set r6 := mkAnd r5.1 a0 r2.2
  have h6 := mkAnd_spec r5.1 h5.2.2.2.1 a0 r2.2 (by omega) (by omega)
  have h6w : r6.2 < r6.1.W := h6.1; have h6W : r5.1.W ≤ r6.1.W := h6.2.2.1; have h6c : r6.1.csize = r5.1.csize + 6 := h6.2.1
  set r7 := mkAnd r6.1 a0 b0
  have h7 := mkAnd_spec r6.1 h6.2.2.2.1 a0 b0 (by omega) (by omega)
  have h7w : r7.2 < r7.1.W := h7.1; have h7W : r6.1.W ≤ r7.1.W := h7.2.2.1; have h7c : r7.1.csize = r6.1.csize + 6 := h7.2.1
  set r8 := mkAnd r7.1 a0 b1
  have h8 := mkAnd_spec r7.1 h7.2.2.2.1 a0 b1 (by omega) (by omega)
  have h8w : r8.2 < r8.1.W := h8.1; have h8W : r7.1.W ≤ r8.1.W := h8.2.2.1; have h8c : r8.1.csize = r7.1.csize + 6 := h8.2.1
  set r9 := mkAnd r8.1 a1 r2.2
  have h9 := mkAnd_spec r8.1 h8.2.2.2.1 a1 r2.2 (by omega) (by omega)
  have h9w : r9.2 < r9.1.W := h9.1; have h9W : r8.1.W ≤ r9.1.W := h9.2.2.1; have h9c : r9.1.csize = r8.1.csize + 6 := h9.2.1
  set r10 := mkAnd r9.1 a1 b0
  have h10 := mkAnd_spec r9.1 h9.2.2.2.1 a1 b0 (by omega) (by omega)
  have h10w : r10.2 < r10.1.W := h10.1; have h10W : r9.1.W ≤ r10.1.W := h10.2.2.1; have h10c : r10.1.csize = r9.1.csize + 6 := h10.2.1
  set r11 := mkAnd r10.1 a1 b1
  have h11 := mkAnd_spec r10.1 h10.2.2.2.1 a1 b1 (by omega) (by omega)
  have h11w : r11.2 < r11.1.W := h11.1; have h11W : r10.1.W ≤ r11.1.W := h11.2.2.1; have h11c : r11.1.csize = r10.1.csize + 6 := h11.2.1
  set r12 := mkOr r11.1 r4.2 r6.2
  have h12 := mkOr_spec r11.1 h11.2.2.2.1 r4.2 r6.2 (by omega) (by omega)
  have h12w : r12.2 < r12.1.W := h12.1; have h12W : r11.1.W ≤ r12.1.W := h12.2.2.1; have h12c : r12.1.csize = r11.1.csize + 9 := h12.2.1
  set r13 := mkOr3 r12.1 r5.2 r7.2 r9.2
  have h13 := mkOr3_spec r12.1 h12.2.2.2.1 r5.2 r7.2 r9.2 (by omega) (by omega) (by omega)
  have h13w : r13.2 < r13.1.W := h13.1; have h13W : r12.1.W ≤ r13.1.W := h13.2.2.1; have h13c : r13.1.csize = r12.1.csize + 18 := h13.2.1
  set r14 := mkOr r13.1 r8.2 r10.2
  have h14 := mkOr_spec r13.1 h13.2.2.2.1 r8.2 r10.2 (by omega) (by omega)
  have h14w : r14.2 < r14.1.W := h14.1; have h14W : r13.1.W ≤ r14.1.W := h14.2.2.1; have h14c : r14.1.csize = r13.1.csize + 9 := h14.2.1
  refine ⟨by omega, by omega, by omega, h14w, by omega, by omega, ?_⟩
  have hcomp := (((h1.2.2.trans h2.2.2).trans (h3.2.2.trans h4.2.2)).trans
    ((h5.2.2.trans h6.2.2).trans (h7.2.2.trans h8.2.2))).trans
    (((h9.2.2.trans h10.2.2).trans (h11.2.2.trans h12.2.2)).trans (h13.2.2.trans h14.2.2))
  refine hcomp.weaken fun val _ hp => ?_
  rcases hp with ⟨⟨⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩, ⟨⟨e5, e6⟩, ⟨e7, e8⟩⟩⟩, ⟨⟨⟨e9, e10⟩, ⟨e11, e12⟩⟩, ⟨e13, e14⟩⟩⟩
  exact ⟨by rw [e3, e1, e2], by rw [e12, e4, e6, e1, e2], by rw [e13, e5, e7, e9, e1, e2],
    by rw [e14, e8, e10], e11⟩

private def mkTritOut (b : CBuild) (e0 e1 e2 e3 e4 cin : Nat) : CBuild × Nat × Nat × Nat :=
  let (b1', ncin) := mkNot b cin
  let (b2', e14) := mkOr b1' e1 e4
  let (b3', e03) := mkOr b2' e0 e3
  let (b4', s0a) := mkAnd b3' e14 ncin
  let (b5', s0b) := mkAnd b4' e03 cin
  let (b6', s0) := mkOr b5' s0a s0b
  let (b7', s1a) := mkAnd b6' e2 ncin
  let (b8', s1b) := mkAnd b7' e14 cin
  let (b9', s1) := mkOr b8' s1a s1b
  let (b10', e34) := mkOr b9' e3 e4
  let (b11', e2c) := mkAnd b10' e2 cin
  let (b12', cout) := mkOr b11' e34 e2c
  (b12', s0, s1, cout)

private theorem mkTritOut_spec (b : CBuild) (hwf : b.WF) (e0 e1 e2 e3 e4 cin : Nat)
    (h0 : e0 < b.W) (h1' : e1 < b.W) (h2' : e2 < b.W) (h3' : e3 < b.W) (h4' : e4 < b.W) (hcin : cin < b.W) :
    let res := mkTritOut b e0 e1 e2 e3 e4 cin
    res.2.1 < res.1.W ∧ res.2.2.1 < res.1.W ∧ res.2.2.2 < res.1.W ∧
    res.1.csize ≤ b.csize + 90 ∧
    Extends b res.1 (fun val =>
      val res.2.1 = (((val e1 || val e4) && !val cin) || ((val e0 || val e3) && val cin)) ∧
      val res.2.2.1 = ((val e2 && !val cin) || ((val e1 || val e4) && val cin)) ∧
      val res.2.2.2 = ((val e3 || val e4) || (val e2 && val cin))) := by
  dsimp only [mkTritOut]
  set r1 := mkNot b cin
  have h1 := mkNot_spec b hwf cin hcin
  have h1w : r1.2 < r1.1.W := h1.1; have h1W : b.W ≤ r1.1.W := h1.2.2.1; have h1c : r1.1.csize = b.csize + 1 := h1.2.1
  set r2 := mkOr r1.1 e1 e4
  have h2 := mkOr_spec r1.1 h1.2.2.2.1 e1 e4 (by omega) (by omega)
  have h2w : r2.2 < r2.1.W := h2.1; have h2W : r1.1.W ≤ r2.1.W := h2.2.2.1; have h2c : r2.1.csize = r1.1.csize + 9 := h2.2.1
  set r3 := mkOr r2.1 e0 e3
  have h3 := mkOr_spec r2.1 h2.2.2.2.1 e0 e3 (by omega) (by omega)
  have h3w : r3.2 < r3.1.W := h3.1; have h3W : r2.1.W ≤ r3.1.W := h3.2.2.1; have h3c : r3.1.csize = r2.1.csize + 9 := h3.2.1
  set r4 := mkAnd r3.1 r2.2 r1.2
  have h4 := mkAnd_spec r3.1 h3.2.2.2.1 r2.2 r1.2 (by omega) (by omega)
  have h4w : r4.2 < r4.1.W := h4.1; have h4W : r3.1.W ≤ r4.1.W := h4.2.2.1; have h4c : r4.1.csize = r3.1.csize + 6 := h4.2.1
  set r5 := mkAnd r4.1 r3.2 cin
  have h5 := mkAnd_spec r4.1 h4.2.2.2.1 r3.2 cin (by omega) (by omega)
  have h5w : r5.2 < r5.1.W := h5.1; have h5W : r4.1.W ≤ r5.1.W := h5.2.2.1; have h5c : r5.1.csize = r4.1.csize + 6 := h5.2.1
  set r6 := mkOr r5.1 r4.2 r5.2
  have h6 := mkOr_spec r5.1 h5.2.2.2.1 r4.2 r5.2 (by omega) (by omega)
  have h6w : r6.2 < r6.1.W := h6.1; have h6W : r5.1.W ≤ r6.1.W := h6.2.2.1; have h6c : r6.1.csize = r5.1.csize + 9 := h6.2.1
  set r7 := mkAnd r6.1 e2 r1.2
  have h7 := mkAnd_spec r6.1 h6.2.2.2.1 e2 r1.2 (by omega) (by omega)
  have h7w : r7.2 < r7.1.W := h7.1; have h7W : r6.1.W ≤ r7.1.W := h7.2.2.1; have h7c : r7.1.csize = r6.1.csize + 6 := h7.2.1
  set r8 := mkAnd r7.1 r2.2 cin
  have h8 := mkAnd_spec r7.1 h7.2.2.2.1 r2.2 cin (by omega) (by omega)
  have h8w : r8.2 < r8.1.W := h8.1; have h8W : r7.1.W ≤ r8.1.W := h8.2.2.1; have h8c : r8.1.csize = r7.1.csize + 6 := h8.2.1
  set r9 := mkOr r8.1 r7.2 r8.2
  have h9 := mkOr_spec r8.1 h8.2.2.2.1 r7.2 r8.2 (by omega) (by omega)
  have h9w : r9.2 < r9.1.W := h9.1; have h9W : r8.1.W ≤ r9.1.W := h9.2.2.1; have h9c : r9.1.csize = r8.1.csize + 9 := h9.2.1
  set r10 := mkOr r9.1 e3 e4
  have h10 := mkOr_spec r9.1 h9.2.2.2.1 e3 e4 (by omega) (by omega)
  have h10w : r10.2 < r10.1.W := h10.1; have h10W : r9.1.W ≤ r10.1.W := h10.2.2.1; have h10c : r10.1.csize = r9.1.csize + 9 := h10.2.1
  set r11 := mkAnd r10.1 e2 cin
  have h11 := mkAnd_spec r10.1 h10.2.2.2.1 e2 cin (by omega) (by omega)
  have h11w : r11.2 < r11.1.W := h11.1; have h11W : r10.1.W ≤ r11.1.W := h11.2.2.1; have h11c : r11.1.csize = r10.1.csize + 6 := h11.2.1
  set r12 := mkOr r11.1 r10.2 r11.2
  have h12 := mkOr_spec r11.1 h11.2.2.2.1 r10.2 r11.2 (by omega) (by omega)
  have h12w : r12.2 < r12.1.W := h12.1; have h12W : r11.1.W ≤ r12.1.W := h12.2.2.1; have h12c : r12.1.csize = r11.1.csize + 9 := h12.2.1
  refine ⟨by omega, by omega, h12w, by omega, ?_⟩
  have hcomp := (((h1.2.2.trans h2.2.2).trans (h3.2.2.trans h4.2.2)).trans
    ((h5.2.2.trans h6.2.2).trans (h7.2.2.trans h8.2.2))).trans
    ((h9.2.2.trans h10.2.2).trans (h11.2.2.trans h12.2.2))
  refine hcomp.weaken fun val _ hp => ?_
  rcases hp with ⟨⟨⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩, ⟨⟨x5, x6⟩, ⟨x7, x8⟩⟩⟩, ⟨⟨x9, x10⟩, ⟨x11, x12⟩⟩⟩
  exact ⟨by rw [x6, x4, x5, x2, x3, x1], by rw [x9, x7, x8, x2, x1], by rw [x12, x10, x11]⟩

private def mkTritAdd1 (b : CBuild) (a0 a1 b0 b1 cin : Nat) : CBuild × Nat × Nat × Nat :=
  let (b1', e0, e1, e2, e3, e4) := mkTritE b a0 a1 b0 b1
  mkTritOut b1' e0 e1 e2 e3 e4 cin

private theorem mkTritAdd1_spec (b : CBuild) (hwf : b.WF) (a0 a1 b0 b1 cin : Nat)
    (ha0 : a0 < b.W) (ha1 : a1 < b.W) (hb0 : b0 < b.W) (hb1 : b1 < b.W) (hcin : cin < b.W) :
    let res := mkTritAdd1 b a0 a1 b0 b1 cin
    res.2.1 < res.1.W ∧ res.2.2.1 < res.1.W ∧ res.2.2.2 < res.1.W ∧
    res.1.csize ≤ b.csize + 210 ∧
    Extends b res.1 (fun val =>
      isValidTrit (val a0) (val a1) → isValidTrit (val b0) (val b1) →
        isValidTrit (val res.2.1) (val res.2.2.1) ∧
        tritNat (val res.2.1) (val res.2.2.1) + 3 * (val res.2.2.2).toNat =
          tritNat (val a0) (val a1) + tritNat (val b0) (val b1) + (val cin).toNat) := by
  dsimp only [mkTritAdd1]
  set rE := mkTritE b a0 a1 b0 b1
  have hE := mkTritE_spec b hwf a0 a1 b0 b1 ha0 ha1 hb0 hb1
  have hEW : b.W ≤ rE.1.W := hE.2.2.2.2.2.2.1
  have hEc : rE.1.csize ≤ b.csize + 120 := hE.2.2.2.2.2.1
  have hO := mkTritOut_spec rE.1 hE.2.2.2.2.2.2.2.1 rE.2.1 rE.2.2.1 rE.2.2.2.1 rE.2.2.2.2.1 rE.2.2.2.2.2 cin
    hE.1 hE.2.1 hE.2.2.1 hE.2.2.2.1 hE.2.2.2.2.1 (lt_of_lt_of_le hcin hEW)
  refine ⟨hO.1, hO.2.1, hO.2.2.1, le_trans hO.2.2.2.1 (by omega), ?_⟩
  refine (hE.2.2.2.2.2.2.trans hO.2.2.2.2).weaken fun val _ ⟨⟨he0, he1, he2, he3, he4⟩, ⟨hs0, hs1, hco⟩⟩ hva hvb => ?_
  rw [hs0, hs1, hco, he0, he1, he2, he3, he4]
  revert hva hvb
  cases val a0 <;> cases val a1 <;> cases val b0 <;> cases val b1 <;> cases val cin <;> simp [isValidTrit, tritNat]

private def mkTritAddW (b : CBuild) : (W : Nat) → (Fin W → Nat × Nat) → (Fin W → Nat × Nat) → Nat → CBuild × (Fin W → Nat × Nat) × Nat
  | 0, _, _, cin => (b, Fin.elim0, cin)
  | W + 1, A, B, cin =>
    let (b1, s0, s1, c1) := mkTritAdd1 b (A 0).1 (A 0).2 (B 0).1 (B 0).2 cin
    let (b2, rest, cout) := mkTritAddW b1 W (fun k => A k.succ) (fun k => B k.succ) c1
    (b2, Fin.cases (s0, s1) rest, cout)

private theorem mkTritAddW_spec (b : CBuild) (hwf : b.WF) (W : Nat)
    (A B : Fin W → Nat × Nat) (cin : Nat)
    (hA : ∀ k, (A k).1 < b.W ∧ (A k).2 < b.W) (hB : ∀ k, (B k).1 < b.W ∧ (B k).2 < b.W) (hcin : cin < b.W) :
    let res := mkTritAddW b W A B cin
    (∀ k, (res.2.1 k).1 < res.1.W ∧ (res.2.1 k).2 < res.1.W) ∧
    res.2.2 < res.1.W ∧
    res.1.csize ≤ b.csize + 210 * W ∧
    Extends b res.1 (fun val =>
      (∀ k, isValidTrit (val (A k).1) (val (A k).2)) →
      (∀ k, isValidTrit (val (B k).1) (val (B k).2)) →
        (∀ k, isValidTrit (val (res.2.1 k).1) (val (res.2.1 k).2)) ∧
        tritVecVal W (fun k => (val (res.2.1 k).1, val (res.2.1 k).2)) + 3 ^ W * (val res.2.2).toNat =
          tritVecVal W (fun k => (val (A k).1, val (A k).2)) +
          tritVecVal W (fun k => (val (B k).1, val (B k).2)) + (val cin).toNat) := by
  induction W generalizing b cin with
  | zero =>
    dsimp only [mkTritAddW]
    refine ⟨fun k => k.elim0, hcin, by simp, (Extends.refl hwf).weaken fun val _ _ _ _ => ?_⟩
    exact ⟨fun k => k.elim0, by simp [tritVecVal]⟩
  | succ W ih =>
    dsimp only [mkTritAddW]
    have h1 := mkTritAdd1_spec b hwf (A 0).1 (A 0).2 (B 0).1 (B 0).2 cin (hA 0).1 (hA 0).2 (hB 0).1 (hB 0).2 hcin
    set b1 := (mkTritAdd1 b (A 0).1 (A 0).2 (B 0).1 (B 0).2 cin).1
    set s0 := (mkTritAdd1 b (A 0).1 (A 0).2 (B 0).1 (B 0).2 cin).2.1
    set s1 := (mkTritAdd1 b (A 0).1 (A 0).2 (B 0).1 (B 0).2 cin).2.2.1
    set c1 := (mkTritAdd1 b (A 0).1 (A 0).2 (B 0).1 (B 0).2 cin).2.2.2
    have h2 := ih b1 h1.2.2.2.2.2.1 (fun k => A k.succ) (fun k => B k.succ) c1
      (fun k => ⟨lt_of_lt_of_le (hA k.succ).1 h1.2.2.2.2.1, lt_of_lt_of_le (hA k.succ).2 h1.2.2.2.2.1⟩)
      (fun k => ⟨lt_of_lt_of_le (hB k.succ).1 h1.2.2.2.2.1, lt_of_lt_of_le (hB k.succ).2 h1.2.2.2.2.1⟩)
      h1.2.2.1
    have hcs_w : (mkTritAddW b1 W (fun k => A k.succ) (fun k => B k.succ) c1).1.csize ≤ b.csize + 210 * (W + 1) := by
      have hc1 : b1.csize ≤ b.csize + 210 := h1.2.2.2.1
      have hc2 := h2.2.2.1
      omega
    refine ⟨?_, h2.2.1, hcs_w, ?_⟩
    · intro k
      cases k using Fin.cases with
      | zero => exact ⟨lt_of_lt_of_le h1.1 h2.2.2.2.1, lt_of_lt_of_le h1.2.1 h2.2.2.2.1⟩
      | succ j => exact h2.1 j
    · refine (h1.2.2.2.2.trans h2.2.2.2).weaken fun val _ ⟨hs_head, hs_tail⟩ hAv hBv => ?_
      obtain ⟨hvalid0, hsum0⟩ := hs_head (hAv 0) (hBv 0)
      obtain ⟨hvalid_tail, hsum_tail⟩ := hs_tail (fun j => hAv j.succ) (fun j => hBv j.succ)
      refine ⟨?_, ?_⟩
      · intro k
        cases k using Fin.cases with
        | zero => exact hvalid0
        | succ j => exact hvalid_tail j
      · have hsplit : ∀ f : Fin (W + 1) → Bool × Bool,
            tritVecVal (W + 1) f = tritNat (f 0).1 (f 0).2 + 3 * tritVecVal W (fun j => f j.succ) := by
          intro f; unfold tritVecVal; rw [Fin.sum_univ_succ, Finset.mul_sum]
          simp only [Fin.val_zero, Nat.pow_zero, mul_one, Fin.val_succ, Nat.pow_succ]
          congr 1; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsplit, hsplit, hsplit]
        simp only [Fin.cases_zero, Fin.cases_succ]
        rw [Nat.pow_succ]
        linarith

private def mkAddTrits (b : CBuild) (W : Nat) (A B : Fin W → Nat × Nat) : CBuild × (Fin W → Nat × Nat) :=
  let (b1, z0) := mkConst b false
  let (b2, S, _) := mkTritAddW b1 W A B z0
  (b2, S)

private theorem mkAddTrits_spec (b : CBuild) (hwf : b.WF) (W : Nat)
    (A B : Fin W → Nat × Nat)
    (hA : ∀ k, (A k).1 < b.W ∧ (A k).2 < b.W) (hB : ∀ k, (B k).1 < b.W ∧ (B k).2 < b.W) :
    let res := mkAddTrits b W A B
    (∀ k, (res.2 k).1 < res.1.W ∧ (res.2 k).2 < res.1.W) ∧
    res.1.csize ≤ b.csize + 1 + 210 * W ∧
    Extends b res.1 (fun val =>
      (∀ k, isValidTrit (val (A k).1) (val (A k).2)) →
      (∀ k, isValidTrit (val (B k).1) (val (B k).2)) →
      tritVecVal W (fun k => (val (A k).1, val (A k).2)) +
        tritVecVal W (fun k => (val (B k).1, val (B k).2)) < 3 ^ W →
        (∀ k, isValidTrit (val (res.2 k).1) (val (res.2 k).2)) ∧
        tritVecVal W (fun k => (val (res.2 k).1, val (res.2 k).2)) =
          tritVecVal W (fun k => (val (A k).1, val (A k).2)) +
          tritVecVal W (fun k => (val (B k).1, val (B k).2))) := by
  dsimp only [mkAddTrits]
  have h1 := mkConst_spec b hwf false
  have h2 := mkTritAddW_spec (mkConst b false).1 h1.2.2.2.1 W A B (mkConst b false).2
    (fun k => ⟨lt_of_lt_of_le (hA k).1 h1.2.2.1, lt_of_lt_of_le (hA k).2 h1.2.2.1⟩)
    (fun k => ⟨lt_of_lt_of_le (hB k).1 h1.2.2.1, lt_of_lt_of_le (hB k).2 h1.2.2.1⟩) h1.1
  refine ⟨h2.1, by have := h1.2.1; have := h2.2.2.1; omega, ?_⟩
  refine (h1.2.2.trans h2.2.2.2).weaken fun val _ ⟨hz0, hadd⟩ hAv hBv hlt => ?_
  obtain ⟨hvalS, hsum⟩ := hadd hAv hBv
  rw [hz0] at hsum
  simp only [Bool.toNat_false, add_zero] at hsum
  have hcout0 : (val (mkTritAddW (mkConst b false).1 W A B (mkConst b false).2).2.2).toNat = 0 := by
    by_contra hne
    have hge1 : 1 ≤ (val (mkTritAddW (mkConst b false).1 W A B (mkConst b false).2).2.2).toNat := by omega
    have hmul : 3 ^ W ≤ 3 ^ W * (val (mkTritAddW (mkConst b false).1 W A B (mkConst b false).2).2.2).toNat := by
      calc 3 ^ W = 3 ^ W * 1 := (mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ hge1
    omega
  rw [hcout0, mul_zero, add_zero] at hsum
  exact ⟨hvalS, hsum⟩

private def mkMuxTrits (b : CBuild) (W : Nat) (entries : List (Nat × Nat)) : CBuild × (Fin W → Nat × Nat) :=
  let rec go (b0 : CBuild) (k : Nat) : CBuild × (Fin k → Nat × Nat) :=
    match k with
    | 0 => (b0, Fin.elim0)
    | k + 1 =>
      let (b1, prev) := go b0 k
      let l0 := entries.filterMap (fun e => if natTrit0 e.2 k then some e.1 else none)
      let l1 := entries.filterMap (fun e => if natTrit1 e.2 k then some e.1 else none)
      let (b2, w0) := mkOrList b1 l0
      let (b3, w1) := mkOrList b2 l1
      (b3, Fin.snoc prev (w0, w1))
  go b W

private theorem any_filterMap_unique {entries : List (Nat × Nat)} {val : Nat → Bool} {f : Nat → Bool}
    (huniq : ∀ e1 ∈ entries, ∀ e2 ∈ entries, val e1.1 = true → val e2.1 = true → e1.2 = e2.2) :
    (entries.filterMap (fun e => if f e.2 then some e.1 else none)).any val =
      if h : ∃ e ∈ entries, val e.1 = true then f (Classical.choose h).2 else false := by
  by_cases hex : ∃ e ∈ entries, val e.1 = true
  · rw [dite_eq_left hex]
    have hspec := Classical.choose_spec hex
    cases hf : f (Classical.choose hex).2
    · rw [Bool.eq_false_iff]
      intro htrue
      rw [List.any_eq_true] at htrue
      rcases htrue with ⟨w, hw, hvw⟩
      rw [List.mem_filterMap] at hw
      rcases hw with ⟨e, he, hfe⟩
      split_ifs at hfe with hfe'
      · injection hfe with hwe; subst hwe
        have heq := huniq e he (Classical.choose hex) hspec.1 hvw hspec.2
        rw [heq, hf] at hfe'; contradiction
    · rw [List.any_eq_true]
      refine ⟨(Classical.choose hex).1, ?_, hspec.2⟩
      rw [List.mem_filterMap]
      exact ⟨Classical.choose hex, hspec.1, by simp [hf]⟩
  · rw [dite_eq_right hex, Bool.eq_false_iff]
    intro htrue
    rw [List.any_eq_true] at htrue
    rcases htrue with ⟨w, hw, hvw⟩
    rw [List.mem_filterMap] at hw
    rcases hw with ⟨e, he, hfe⟩
    split_ifs at hfe with hfe'
    · injection hfe with hwe; subst hwe
      exact hex ⟨e, he, hvw⟩

private theorem mkMuxTrits_spec (b : CBuild) (hwf : b.WF) (W : Nat) (entries : List (Nat × Nat))
    (hent : ∀ e ∈ entries, e.1 < b.W) :
    let res := mkMuxTrits b W entries
    (∀ k, (res.2 k).1 < res.1.W ∧ (res.2 k).2 < res.1.W) ∧
    res.1.csize ≤ b.csize + W * (2 + 18 * entries.length) ∧
    Extends b res.1 (fun val =>
      (∀ e1 ∈ entries, ∀ e2 ∈ entries, val e1.1 = true → val e2.1 = true → e1.2 = e2.2) →
      (∀ k, isValidTrit (val (res.2 k).1) (val (res.2 k).2)) ∧
      (∀ e ∈ entries, val e.1 = true → e.2 < 3 ^ W →
        tritVecVal W (fun k => (val (res.2 k).1, val (res.2 k).2)) = e.2) ∧
      ((∀ e ∈ entries, val e.1 = false) →
        tritVecVal W (fun k => (val (res.2 k).1, val (res.2 k).2)) = 0)) := by
  have hgo : ∀ k : Nat,
      let res := mkMuxTrits.go entries b k
      (∀ j : Fin k, (res.2 j).1 < res.1.W ∧ (res.2 j).2 < res.1.W) ∧
      res.1.csize ≤ b.csize + k * (2 + 18 * entries.length) ∧
      Extends b res.1 (fun val =>
        (∀ e1 ∈ entries, ∀ e2 ∈ entries, val e1.1 = true → val e2.1 = true → e1.2 = e2.2) →
        ∀ j : Fin k,
          val (res.2 j).1 = (if h : ∃ e ∈ entries, val e.1 = true then natTrit0 (Classical.choose h).2 j.val else false) ∧
          val (res.2 j).2 = (if h : ∃ e ∈ entries, val e.1 = true then natTrit1 (Classical.choose h).2 j.val else false)) := by
    intro k
    induction k with
    | zero =>
      dsimp only [mkMuxTrits.go]
      exact ⟨fun j => j.elim0, by simp, (Extends.refl hwf).weaken fun _ _ _ _ j => j.elim0⟩
    | succ k ih =>
      dsimp only [mkMuxTrits.go]
      set b1 := (mkMuxTrits.go entries b k).1
      set prev := (mkMuxTrits.go entries b k).2
      have hlen_fm : ∀ f : Nat → Bool, (entries.filterMap (fun e => if f e.2 then some e.1 else none)).length ≤ entries.length := by
        intro f
        exact List.length_filterMap_le _ _
      have hmem_fm : ∀ (f : Nat → Bool) (w : Nat),
          w ∈ entries.filterMap (fun e => if f e.2 then some e.1 else none) → w < b.W := by
        intro f w hw
        rw [List.mem_filterMap] at hw
        rcases hw with ⟨e, he, hfe⟩
        split_ifs at hfe with hfe'
        · injection hfe with hwe; subst hwe; exact hent e he
      set l0 := entries.filterMap (fun e => if natTrit0 e.2 k then some e.1 else none)
      set l1 := entries.filterMap (fun e => if natTrit1 e.2 k then some e.1 else none)
      have h2 := mkOrList_spec b1 ih.2.2.2.1 l0 (fun w hw => lt_of_lt_of_le (hmem_fm (fun x => natTrit0 x k) w hw) ih.2.2.1)
      have h3 := mkOrList_spec (mkOrList b1 l0).1 h2.2.2.2.1 l1
        (fun w hw => lt_of_lt_of_le (hmem_fm (fun x => natTrit1 x k) w hw) (le_trans ih.2.2.1 h2.2.2.1))
      refine ⟨?_, ?_, ?_⟩
      · intro j
        cases j using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last]
          exact ⟨lt_of_lt_of_le h2.1 h3.2.2.1, h3.1⟩
        | cast j =>
          simp only [Fin.snoc_castSucc]
          exact ⟨lt_of_lt_of_le (ih.1 j).1 (le_trans h2.2.2.1 h3.2.2.1),
                 lt_of_lt_of_le (ih.1 j).2 (le_trans h2.2.2.1 h3.2.2.1)⟩
      · have hc1 : b1.csize ≤ b.csize + k * (2 + 18 * entries.length) := ih.2.1
        have hc2 : (mkOrList b1 l0).1.csize ≤ b1.csize + 1 + 9 * l0.length := h2.2.1
        have hc3 : (mkOrList (mkOrList b1 l0).1 l1).1.csize ≤ (mkOrList b1 l0).1.csize + 1 + 9 * l1.length := h3.2.1
        have hl0 : l0.length ≤ entries.length := hlen_fm (fun x => natTrit0 x k)
        have hl1 : l1.length ≤ entries.length := hlen_fm (fun x => natTrit1 x k)
        have hmul : (k + 1) * (2 + 18 * entries.length) = k * (2 + 18 * entries.length) + (2 + 18 * entries.length) := by ring
        omega
      · refine (ih.2.2.trans (h2.2.2.trans h3.2.2)).weaken fun val _ ⟨hprev, hw0, hw1⟩ huniq j => ?_
        cases j using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last, Fin.val_last]
          rw [hw0, hw1]
          exact ⟨any_filterMap_unique (f := fun x => natTrit0 x k) huniq,
                 any_filterMap_unique (f := fun x => natTrit1 x k) huniq⟩
        | cast j =>
          simp only [Fin.snoc_castSucc, Fin.val_castSucc]
          exact hprev huniq j
  have hW := hgo W
  refine ⟨hW.1, hW.2.1, hW.2.2.weaken fun val _ hj huniq => ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro k
    have ⟨h0, h1⟩ := hj huniq k
    dsimp only [mkMuxTrits]
    rw [h0, h1]
    split_ifs
    · exact isValidTrit_nat _ _
    · simp [isValidTrit]
  · intro e he hve hlt
    have hex : ∃ e' ∈ entries, val e'.1 = true := ⟨e, he, hve⟩
    have hch : (Classical.choose hex).2 = e.2 :=
      huniq _ (Classical.choose_spec hex).1 e he (Classical.choose_spec hex).2 hve
    have hfun : (fun k : Fin W => (val ((mkMuxTrits b W entries).2 k).1, val ((mkMuxTrits b W entries).2 k).2)) =
        fun k : Fin W => (natTrit0 e.2 k.val, natTrit1 e.2 k.val) := by
      funext k
      have ⟨h0, h1⟩ := hj huniq k
      dsimp only [mkMuxTrits]
      rw [h0, h1, dite_eq_left hex, dite_eq_left hex, hch]
    rw [hfun]
    exact tritVecVal_of_nat W e.2 hlt
  · intro hall
    have hno : ¬∃ e ∈ entries, val e.1 = true := by
      rintro ⟨e, he, hve⟩; have := hall e he; rw [this] at hve; contradiction
    unfold tritVecVal
    refine Finset.sum_eq_zero fun k _ => ?_
    have ⟨h0, h1⟩ := hj huniq k
    dsimp only [mkMuxTrits]
    rw [h0, h1, dite_eq_right hno, dite_eq_right hno]
    simp [tritNat]

private def mkPairsY (x p : Nat) : CBuild → Nat → List Nat → CBuild × List (Nat × Nat × Nat)
  | b1, _, [] => (b1, [])
  | b1, q, y :: yrest =>
    let (b2, w) := mkAnd b1 x y
    let (b3, tail) := mkPairsY x p b2 (q + 1) yrest
    (b3, (w, p, q) :: tail)

private def mkPairsX (ys : List Nat) : CBuild → Nat → List Nat → CBuild × List (Nat × Nat × Nat)
  | b0, _, [] => (b0, [])
  | b0, p, x :: xrest =>
    let (b1, row) := mkPairsY x p b0 0 ys
    let (b2, rest) := mkPairsX ys b1 (p + 1) xrest
    (b2, row ++ rest)

private def mkPairs (b : CBuild) (xs ys : List Nat) : CBuild × List (Nat × Nat × Nat) :=
  mkPairsX ys b 0 xs

private theorem mkPairsY_spec (b : CBuild) (hwf : b.WF) (x : Nat) (hx : x < b.W)
    (p q0 : Nat) (ys : List Nat) (hys : ∀ y ∈ ys, y < b.W) :
    let res := mkPairsY x p b q0 ys
    res.2.length = ys.length ∧
    (∀ t ∈ res.2, t.1 < res.1.W ∧ t.2.1 = p ∧ q0 ≤ t.2.2 ∧ t.2.2 < q0 + ys.length) ∧
    res.1.csize ≤ b.csize + 6 * ys.length ∧
    Extends b res.1 (fun val =>
      (∀ t ∈ res.2, val t.1 = (val x && val (ys.getD (t.2.2 - q0) 0))) ∧
      (∀ j < ys.length, ∃ t ∈ res.2, t.2.1 = p ∧ t.2.2 = q0 + j)) := by
  induction ys generalizing b q0 with
  | nil =>
    dsimp only [mkPairsY]
    exact ⟨rfl, fun _ h => by simp at h, by simp, (Extends.refl hwf).weaken fun _ _ _ =>
      ⟨fun _ h => by simp at h, fun j hj => by simp at hj⟩⟩
  | cons y yrest ih =>
    dsimp only [mkPairsY]
    have h1 := mkAnd_spec b hwf x y hx (hys y (List.mem_cons_self ..))
    set b1 := (mkAnd b x y).1
    set w := (mkAnd b x y).2
    have h2 := ih b1 h1.2.2.2.1 (lt_of_lt_of_le hx h1.2.2.1) (q0 + 1)
      (fun z hz => lt_of_lt_of_le (hys z (List.mem_cons_of_mem _ hz)) h1.2.2.1)
    have hcs_y : (mkPairsY x p b1 (q0 + 1) yrest).1.csize ≤ b.csize + 6 * (y :: yrest).length := by
      have hc1 : b1.csize = b.csize + 6 := h1.2.1
      have hc2 := h2.2.2.1
      simp only [List.length_cons]; omega
    refine ⟨by simp [h2.1], ?_, hcs_y, ?_⟩
    · intro t ht; simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact ⟨lt_of_lt_of_le h1.1 h2.2.2.2.1, rfl, le_rfl, by simp only [List.length_cons]; omega⟩
      · have h := h2.2.1 t ht; exact ⟨h.1, h.2.1, by omega, by simp; omega⟩
    · refine (h1.2.2.trans h2.2.2.2).weaken fun val _ ⟨hw, ht_sat, ht_ex⟩ => ⟨?_, ?_⟩
      · intro t ht; simp only [List.mem_cons] at ht
        rcases ht with rfl | ht
        · simp [List.getD]; exact hw
        · have hmem := h2.2.1 t ht
          have hsub : t.2.2 - q0 = (t.2.2 - (q0 + 1)) + 1 := by omega
          rw [hsub, List.getD_cons_succ]
          exact ht_sat t ht
      · intro j hj
        cases j with
        | zero => exact ⟨(w, p, q0), List.mem_cons_self .., rfl, by simp⟩
        | succ j =>
          obtain ⟨t, ht, hp, hq⟩ := ht_ex j (by simp at hj; omega)
          exact ⟨t, List.mem_cons_of_mem _ ht, hp, by omega⟩

private theorem mkPairs_spec (b : CBuild) (hwf : b.WF) (xs ys : List Nat)
    (hxs : ∀ x ∈ xs, x < b.W) (hys : ∀ y ∈ ys, y < b.W) :
    let res := mkPairs b xs ys
    res.2.length = xs.length * ys.length ∧
    (∀ t ∈ res.2, t.1 < res.1.W ∧ t.2.1 < xs.length ∧ t.2.2 < ys.length) ∧
    res.1.csize ≤ b.csize + 6 * xs.length * ys.length ∧
    Extends b res.1 (fun val =>
      (∀ t ∈ res.2, val t.1 = (val (xs.getD t.2.1 0) && val (ys.getD t.2.2 0))) ∧
      (∀ p < xs.length, ∀ q < ys.length, ∃ t ∈ res.2, t.2.1 = p ∧ t.2.2 = q)) := by
  have hgo : ∀ (b0 : CBuild) (hwf0 : b0.WF) (p0 : Nat) (xs' : List Nat)
      (hxs' : ∀ x ∈ xs', x < b0.W) (hys' : ∀ y ∈ ys, y < b0.W),
      let res := mkPairsX ys b0 p0 xs'
      res.2.length = xs'.length * ys.length ∧
      (∀ t ∈ res.2, t.1 < res.1.W ∧ p0 ≤ t.2.1 ∧ t.2.1 < p0 + xs'.length ∧ t.2.2 < ys.length) ∧
      res.1.csize ≤ b0.csize + 6 * xs'.length * ys.length ∧
      Extends b0 res.1 (fun val =>
        (∀ t ∈ res.2, val t.1 = (val (xs'.getD (t.2.1 - p0) 0) && val (ys.getD t.2.2 0))) ∧
        (∀ p < xs'.length, ∀ q < ys.length, ∃ t ∈ res.2, t.2.1 = p0 + p ∧ t.2.2 = q)) := by
    intro b0 hwf0 p0 xs'
    induction xs' generalizing b0 p0 with
    | nil =>
      intro _ _
      dsimp only [mkPairsX]
      exact ⟨by simp, fun _ h => by simp at h, by simp, (Extends.refl hwf0).weaken fun _ _ _ =>
        ⟨fun _ h => by simp at h, fun p hp => by simp at hp⟩⟩
    | cons x xrest ih =>
      intro hxs' hys'
      dsimp only [mkPairsX]
      have h1 := mkPairsY_spec b0 hwf0 x (hxs' x (List.mem_cons_self ..)) p0 0 ys hys'
      set b1 := (mkPairsY x p0 b0 0 ys).1
      set row := (mkPairsY x p0 b0 0 ys).2
      have h2 := ih b1 h1.2.2.2.2.1 (p0 + 1)
        (fun z hz => lt_of_lt_of_le (hxs' z (List.mem_cons_of_mem _ hz)) h1.2.2.2.1)
        (fun y hy => lt_of_lt_of_le (hys' y hy) h1.2.2.2.1)
      have hcs_x : (mkPairsX ys b1 (p0 + 1) xrest).1.csize ≤ b0.csize + 6 * (x :: xrest).length * ys.length := by
        have hc1 : b1.csize ≤ b0.csize + 6 * ys.length := h1.2.2.1
        have hc2 := h2.2.2.1
        have hmul : 6 * (xrest.length + 1) * ys.length = 6 * ys.length + 6 * xrest.length * ys.length := by ring
        simp only [List.length_cons]; omega
      refine ⟨?_, ?_, hcs_x, ?_⟩
      · have hlen1 : row.length = ys.length := h1.1
        simp only [List.length_append, hlen1, h2.1, List.length_cons]; ring
      · intro t ht; simp only [List.mem_append] at ht
        rcases ht with ht | ht
        · have h := h1.2.1 t ht; exact ⟨lt_of_lt_of_le h.1 h2.2.2.2.1, by omega, by simp; omega, by omega⟩
        · have h := h2.2.1 t ht; exact ⟨h.1, by omega, by simp; omega, h.2.2.2⟩
      · refine (h1.2.2.2.trans h2.2.2.2).weaken fun val _ ⟨⟨hr_sat, hr_ex⟩, ⟨hx_sat, hx_ex⟩⟩ => ⟨?_, ?_⟩
        · intro t ht; simp only [List.mem_append] at ht
          rcases ht with ht | ht
          · have hmem := h1.2.1 t ht
            have hsub : t.2.1 - p0 = 0 := by omega
            rw [hsub, List.getD_cons_zero]
            have := hr_sat t ht; simpa using this
          · have hmem := h2.2.1 t ht
            have hsub : t.2.1 - p0 = (t.2.1 - (p0 + 1)) + 1 := by omega
            rw [hsub, List.getD_cons_succ]
            exact hx_sat t ht
        · intro p hp q hq
          cases p with
          | zero =>
            obtain ⟨t, ht, hp', hq'⟩ := hr_ex q hq
            exact ⟨t, List.mem_append_left _ ht, by omega, by omega⟩
          | succ p =>
            obtain ⟨t, ht, hp', hq'⟩ := hx_ex p (by simp at hp; omega) q hq
            exact ⟨t, List.mem_append_right _ ht, by omega, hq'⟩
  have h0 := hgo b hwf 0 xs hxs hys
  refine ⟨h0.1, fun t ht => let h := h0.2.1 t ht; ⟨h.1, by omega, h.2.2.2⟩, h0.2.2.1,
    h0.2.2.2.weaken fun val _ ⟨hsat, hex⟩ => ⟨fun t ht => by simpa [mkPairs] using hsat t ht, fun p hp q hq => by simpa [mkPairs] using hex p hp q hq⟩⟩

private def mkTritWrap (b : CBuild) (p q : Nat) : CBuild × (Nat × Nat × Nat) :=
  let (b1, na) := mkOr b p q
  let (b2, nq) := mkNot b1 q
  let (b3, np) := mkNot b2 p
  (⟨b3.W, b3.nots, b3.assertT, b3.assertF, (np, nq) :: b3.c2s, b3.c3s⟩, (na, p, nq))

private theorem mkTritWrap_spec (b : CBuild) (hwf : b.WF) (p q : Nat) (hp : p < b.W) (hq : q < b.W) :
    let res := mkTritWrap b p q
    res.2.1 < res.1.W ∧ res.2.2.1 < res.1.W ∧ res.2.2.2 < res.1.W ∧
    res.1.WF ∧ b.W ≤ res.1.W ∧ res.1.csize = b.csize + 12 ∧
    (∀ val, res.1.Sat val → b.Sat val ∧
      val res.2.1 = (val res.2.2.1 || !val res.2.2.2) ∧
      (val res.2.2.1 = false ∨ val res.2.2.2 = true) ∧
      val res.2.2.2 = !val q) ∧
    (∀ val, b.Sat val → isValidTrit (val p) (val q) →
      ∃ val', (∀ w < b.W, val' w = val w) ∧ res.1.Sat val') := by
  dsimp only [mkTritWrap]
  set r1 := mkOr b p q
  have h1 := mkOr_spec b hwf p q hp hq
  set r2 := mkNot r1.1 q
  have h2 := mkNot_spec r1.1 h1.2.2.2.1 q (lt_of_lt_of_le hq h1.2.2.1)
  set r3 := mkNot r2.1 p
  have h3 := mkNot_spec r2.1 h2.2.2.2.1 p (lt_of_lt_of_le hp (le_trans h1.2.2.1 h2.2.2.1))
  have hcomp := h1.2.2.trans (h2.2.2.trans h3.2.2)
  have hwf3 := hcomp.2.1
  have hna_lt : r1.2 < r3.1.W := lt_of_lt_of_le h1.1 (le_trans h2.2.2.1 h3.2.2.1)
  have hp_lt : p < r3.1.W := lt_of_lt_of_le hp hcomp.1
  have hnq_lt : r2.2 < r3.1.W := lt_of_lt_of_le h2.1 h3.2.2.1
  have hnp_lt : r3.2 < r3.1.W := h3.1
  have hcs : (⟨r3.1.W, r3.1.nots, r3.1.assertT, r3.1.assertF, (r3.2, r2.2) :: r3.1.c2s, r3.1.c3s⟩ : CBuild).csize = b.csize + 12 := by
    have hc1 : r1.1.csize = b.csize + 9 := h1.2.1
    have hc2 : r2.1.csize = r1.1.csize + 1 := h2.2.1
    have hc3 : r3.1.csize = r2.1.csize + 1 := h3.2.1
    have hstep : (⟨r3.1.W, r3.1.nots, r3.1.assertT, r3.1.assertF, (r3.2, r2.2) :: r3.1.c2s, r3.1.c3s⟩ : CBuild).csize = r3.1.csize + 1 := by
      dsimp only [CBuild.csize]; simp only [List.length_cons]; omega
    omega
  refine ⟨hna_lt, hp_lt, hnq_lt, ?_, hcomp.1, hcs, ?_, ?_⟩
  · refine ⟨hwf3.1, hwf3.2.1, hwf3.2.2.1, ?_, hwf3.2.2.2.2⟩
    intro r hr; simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact ⟨hnp_lt, hnq_lt⟩
    · exact hwf3.2.2.2.1 r hr
  · intro val hs
    have hs3 : r3.1.Sat val :=
      ⟨hs.1, hs.2.1, hs.2.2.1, fun r hr => hs.2.2.2.1 r (List.mem_cons_of_mem _ hr), hs.2.2.2.2⟩
    obtain ⟨hs0, hna, hnq, hnp⟩ := hcomp.2.2.1 val hs3
    have hc2 := hs.2.2.2.1 _ (List.mem_cons_self ..)
    rw [hnp, hnq] at hc2
    refine ⟨hs0, ?_, ?_, hnq⟩
    · rw [hna, hnq]; simp
    · rw [hnq]; cases hp' : val p <;> cases hq' : val q <;> simp_all
  · intro val hs0 hvt
    obtain ⟨val', heq, hs3⟩ := hcomp.2.2.2 val hs0
    obtain ⟨_, hna, hnq, hnp⟩ := hcomp.2.2.1 val' hs3
    refine ⟨val', heq, hs3.1, hs3.2.1, hs3.2.2.1, ?_, hs3.2.2.2.2⟩
    intro r hr; simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · rw [hnp, hnq, heq p hp, heq q hq]
      cases hvp : val p <;> cases hvq : val q <;> simp_all [isValidTrit]
    · exact hs3.2.2.2.1 r hr

private def mkTritWrapVec (b : CBuild) : (W : Nat) → (Fin W → Nat × Nat) → CBuild × (Fin W → Nat × Nat × Nat)
  | 0, _ => (b, Fin.elim0)
  | W + 1, f =>
    let (b1, t0) := mkTritWrap b (f 0).1 (f 0).2
    let (b2, rest) := mkTritWrapVec b1 W (fun k => f k.succ)
    (b2, Fin.cases t0 rest)

private theorem mkTritWrapVec_spec (b : CBuild) (hwf : b.WF) (W : Nat) (f : Fin W → Nat × Nat)
    (hf : ∀ k, (f k).1 < b.W ∧ (f k).2 < b.W) :
    let res := mkTritWrapVec b W f
    (∀ k, (res.2 k).1 < res.1.W ∧ (res.2 k).2.1 < res.1.W ∧ (res.2 k).2.2 < res.1.W) ∧
    res.1.WF ∧ b.W ≤ res.1.W ∧ res.1.csize ≤ b.csize + 12 * W ∧
    (∀ val, res.1.Sat val → b.Sat val ∧
      ∀ k, val (res.2 k).1 = (val (res.2 k).2.1 || !val (res.2 k).2.2) ∧
        (val (res.2 k).2.1 = false ∨ val (res.2 k).2.2 = true) ∧
        val (res.2 k).2.1 = val (f k).1 ∧ val (res.2 k).2.2 = !val (f k).2) ∧
    (∀ val, b.Sat val → (∀ k, isValidTrit (val (f k).1) (val (f k).2)) →
      ∃ val', (∀ w < b.W, val' w = val w) ∧ res.1.Sat val') := by
  induction W generalizing b with
  | zero =>
    dsimp only [mkTritWrapVec]
    exact ⟨fun k => k.elim0, hwf, le_rfl, by simp, fun val hs => ⟨hs, fun k => k.elim0⟩,
      fun val hs _ => ⟨val, fun _ _ => rfl, hs⟩⟩
  | succ W ih =>
    dsimp only [mkTritWrapVec]
    have h1 := mkTritWrap_spec b hwf (f 0).1 (f 0).2 (hf 0).1 (hf 0).2
    set b1 := (mkTritWrap b (f 0).1 (f 0).2).1
    set t0 := (mkTritWrap b (f 0).1 (f 0).2).2
    have h2 := ih b1 h1.2.2.2.1 (fun k => f k.succ)
      (fun k => ⟨lt_of_lt_of_le (hf k.succ).1 h1.2.2.2.2.1, lt_of_lt_of_le (hf k.succ).2 h1.2.2.2.2.1⟩)
    have hcs_v : (mkTritWrapVec b1 W (fun k => f k.succ)).1.csize ≤ b.csize + 12 * (W + 1) := by
      have hc1 : b1.csize = b.csize + 12 := h1.2.2.2.2.2.1
      have hc2 := h2.2.2.2.1
      omega
    refine ⟨?_, h2.2.1, le_trans h1.2.2.2.2.1 h2.2.2.1, hcs_v, ?_, ?_⟩
    · intro k
      cases k using Fin.cases with
      | zero =>
        exact ⟨lt_of_lt_of_le h1.1 h2.2.2.1, lt_of_lt_of_le h1.2.1 h2.2.2.1, lt_of_lt_of_le h1.2.2.1 h2.2.2.1⟩
      | succ j => exact h2.1 j
    · intro val hs2
      obtain ⟨hs1, htail⟩ := h2.2.2.2.2.1 val hs2
      obtain ⟨hs0, hna0, hval0, hnq0⟩ := h1.2.2.2.2.2.2.1 val hs1
      refine ⟨hs0, fun k => ?_⟩
      cases k using Fin.cases with
      | zero => exact ⟨hna0, hval0, rfl, hnq0⟩
      | succ j => exact htail j
    · intro val hs0 hvt
      obtain ⟨val1, heq1, hs1⟩ := h1.2.2.2.2.2.2.2 val hs0 (hvt 0)
      have hvt1 : ∀ j : Fin W, isValidTrit (val1 (f j.succ).1) (val1 (f j.succ).2) := by
        intro j; rw [heq1 _ (hf j.succ).1, heq1 _ (hf j.succ).2]; exact hvt j.succ
      obtain ⟨val2, heq2, hs2⟩ := h2.2.2.2.2.2 val1 hs1 hvt1
      exact ⟨val2, fun w hw => (heq2 w (lt_of_lt_of_le hw h1.2.2.2.2.1)).trans (heq1 w hw), hs2⟩

private def mkNotVec (b : CBuild) : (n : Nat) → (Fin n → Nat) → CBuild × (Fin n → Nat)
  | 0, _ => (b, Fin.elim0)
  | n + 1, xs =>
    let (b1, y0) := mkNot b (xs 0)
    let (b2, rest) := mkNotVec b1 n (fun i => xs i.succ)
    (b2, Fin.cases y0 rest)

private theorem mkNotVec_spec (b : CBuild) (hwf : b.WF) (n : Nat) (xs : Fin n → Nat)
    (hxs : ∀ i, xs i < b.W) :
    let res := mkNotVec b n xs
    (∀ i, res.2 i < res.1.W) ∧ res.1.csize ≤ b.csize + n ∧
    Extends b res.1 (fun val => ∀ i, val (res.2 i) = !val (xs i)) := by
  induction n generalizing b with
  | zero =>
    dsimp only [mkNotVec]
    exact ⟨fun i => i.elim0, by simp, (Extends.refl hwf).weaken fun _ _ _ i => i.elim0⟩
  | succ n ih =>
    dsimp only [mkNotVec]
    set r1 := mkNot b (xs 0)
    have h1 := mkNot_spec b hwf (xs 0) (hxs 0)
    have h1w : r1.2 < r1.1.W := h1.1; have h1W : b.W ≤ r1.1.W := h1.2.2.1; have h1c : r1.1.csize = b.csize + 1 := h1.2.1
    have h2 := ih r1.1 h1.2.2.2.1 (fun i => xs i.succ) (fun i => lt_of_lt_of_le (hxs i.succ) h1W)
    refine ⟨?_, by have := h2.2.1; omega, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact lt_of_lt_of_le h1w h2.2.2.1
      | succ j => exact h2.1 j
    · refine (h1.2.2.trans h2.2.2).weaken fun val _ ⟨hy0, hrest⟩ i => ?_
      cases i using Fin.cases with
      | zero => exact hy0
      | succ j => exact hrest j

private def mkRowAnd (b : CBuild) (x : Nat) : (k : Nat) → (Fin k → Nat) → CBuild × (Fin k → Nat)
  | 0, _ => (b, Fin.elim0)
  | k + 1, ys =>
    let (b1, w0) := mkAnd b x (ys 0)
    let (b2, rest) := mkRowAnd b1 x k (fun j => ys j.succ)
    (b2, Fin.cases w0 rest)

private theorem mkRowAnd_spec (b : CBuild) (hwf : b.WF) (x : Nat) (hx : x < b.W) (k : Nat)
    (ys : Fin k → Nat) (hys : ∀ j, ys j < b.W) :
    let res := mkRowAnd b x k ys
    (∀ j, res.2 j < res.1.W) ∧ res.1.csize ≤ b.csize + 6 * k ∧
    Extends b res.1 (fun val => ∀ j, val (res.2 j) = (val x && val (ys j))) := by
  induction k generalizing b with
  | zero =>
    dsimp only [mkRowAnd]
    exact ⟨fun j => j.elim0, by simp, (Extends.refl hwf).weaken fun _ _ _ j => j.elim0⟩
  | succ k ih =>
    dsimp only [mkRowAnd]
    set r1 := mkAnd b x (ys 0)
    have h1 := mkAnd_spec b hwf x (ys 0) hx (hys 0)
    have h1w : r1.2 < r1.1.W := h1.1; have h1W : b.W ≤ r1.1.W := h1.2.2.1; have h1c : r1.1.csize = b.csize + 6 := h1.2.1
    have h2 := ih r1.1 h1.2.2.2.1 (lt_of_lt_of_le hx h1W) (fun j => ys j.succ) (fun j => lt_of_lt_of_le (hys j.succ) h1W)
    refine ⟨?_, by have := h2.2.1; omega, ?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact lt_of_lt_of_le h1w h2.2.2.1
      | succ j => exact h2.1 j
    · refine (h1.2.2.trans h2.2.2).weaken fun val _ ⟨hw0, hrest⟩ j => ?_
      cases j using Fin.cases with
      | zero => exact hw0
      | succ j => exact hrest j

private def mkViewMat (b : CBuild) : (r : Nat) → (Fin r → Nat) → (c : Nat) → (Fin c → Nat) → CBuild × (Fin r → Fin c → Nat)
  | 0, _, _, _ => (b, Fin.elim0)
  | r + 1, xs, c, ys =>
    let (b1, row0) := mkRowAnd b (xs 0) c ys
    let (b2, rest) := mkViewMat b1 r (fun i => xs i.succ) c ys
    (b2, Fin.cases row0 rest)

private theorem mkViewMat_spec (b : CBuild) (hwf : b.WF) (r : Nat) (xs : Fin r → Nat) (c : Nat) (ys : Fin c → Nat)
    (hxs : ∀ i, xs i < b.W) (hys : ∀ j, ys j < b.W) :
    let res := mkViewMat b r xs c ys
    (∀ i j, res.2 i j < res.1.W) ∧ res.1.csize ≤ b.csize + 6 * r * c ∧
    Extends b res.1 (fun val => ∀ i j, val (res.2 i j) = (val (xs i) && val (ys j))) := by
  induction r generalizing b with
  | zero =>
    dsimp only [mkViewMat]
    exact ⟨fun i => i.elim0, by simp, (Extends.refl hwf).weaken fun _ _ _ i => i.elim0⟩
  | succ r ih =>
    dsimp only [mkViewMat]
    set r1 := mkRowAnd b (xs 0) c ys
    have h1 := mkRowAnd_spec b hwf (xs 0) (hxs 0) c ys hys
    have h1W : b.W ≤ r1.1.W := h1.2.2.1
    have h1c : r1.1.csize ≤ b.csize + 6 * c := h1.2.1
    have h2 := ih r1.1 h1.2.2.2.1 (fun i => xs i.succ) (fun i => lt_of_lt_of_le (hxs i.succ) h1W)
      (fun j => lt_of_lt_of_le (hys j) h1W)
    have hcs : (mkViewMat r1.1 r (fun i => xs i.succ) c ys).1.csize ≤ b.csize + 6 * (r + 1) * c := by
      have h2c := h2.2.1
      have hmul : 6 * (r + 1) * c = 6 * c + 6 * r * c := by ring
      omega
    refine ⟨?_, hcs, ?_⟩
    · intro i j
      cases i using Fin.cases with
      | zero => exact lt_of_lt_of_le (h1.1 j) h2.2.2.1
      | succ i => exact h2.1 i j
    · refine (h1.2.2.trans h2.2.2).weaken fun val _ ⟨hr0, hrest⟩ i j => ?_
      cases i using Fin.cases with
      | zero => exact hr0 j
      | succ i => exact hrest i j

private theorem list_filter_finRange_card (n : Nat) (P : Fin n → Bool) (f : Fin n → Nat) (val : Nat → Bool) :
    ((((List.finRange n).filter P).map f).filter val).length =
      (Finset.univ.filter (fun i : Fin n => P i = true ∧ val (f i) = true)).card := by
  rw [List.filter_map, List.length_map, List.filter_filter]
  have hnodup : ((List.finRange n).filter (fun a => (val ∘ f) a && P a)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1; ext i
  simp [List.mem_toFinset, List.mem_filter, List.mem_finRange, and_comm]

private theorem list_filter_finRange_len (n : Nat) (P : Fin n → Bool) :
    ((List.finRange n).filter P).length = (Finset.univ.filter (fun i : Fin n => P i = true)).card := by
  have hnodup : ((List.finRange n).filter P).Nodup := (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1; ext i
  simp [List.mem_toFinset, List.mem_filter, List.mem_finRange]

private def mkColexTerm (b : CBuild) (n W : Nat) (t : Fin n) (mixed : Nat) (D_w : Fin n → Nat) :
    CBuild × (Fin W → Nat × Nat) :=
  let prefBits := ((List.finRange n).filter (fun u => decide (u < t))).map D_w
  let (b1, pref) := mkCountDP b prefBits
  let (b2, act) := mkAnd b1 mixed (D_w t)
  let (b3, hitPairs) := mkPairsY act 0 b2 0 pref
  let entries := hitPairs.map (fun e => (e.1, Nat.choose t.val (e.2.2 + 1)))
  mkMuxTrits b3 W entries

private theorem mkColexTerm_spec (b : CBuild) (hwf : b.WF) (n W : Nat) (t : Fin n)
    (mixed : Nat) (D_w : Fin n → Nat) (hmixed : mixed < b.W) (hDw : ∀ i, D_w i < b.W) :
    let res := mkColexTerm b n W t mixed D_w
    (∀ k, (res.2 k).1 < res.1.W ∧ (res.2 k).2 < res.1.W) ∧
    res.1.csize ≤ b.csize + 30 * (n + 1) ^ 2 + 20 * W * (n + 1) ∧
    Extends b res.1 (fun val =>
      let D : Finset (Fin n) := Finset.univ.filter (fun i => val (D_w i) = true)
      (val mixed = true → t ∈ D → Nat.choose t.val (D.filter (fun u => u ≤ t)).card < 3 ^ W) →
        (∀ k, isValidTrit (val (res.2 k).1) (val (res.2 k).2)) ∧
        tritVecVal W (fun k => (val (res.2 k).1, val (res.2 k).2)) =
          if val mixed = true ∧ t ∈ D then Nat.choose t.val (D.filter (fun u => u ≤ t)).card else 0) := by
  dsimp only [mkColexTerm]
  let prefBits := ((List.finRange n).filter (fun u => decide (u < t))).map D_w
  have hplen_le : prefBits.length ≤ n := by
    dsimp only [prefBits]; rw [List.length_map, list_filter_finRange_len]
    calc (Finset.univ.filter (fun u : Fin n => decide (u < t) = true)).card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  have hpbits_lt : ∀ w ∈ prefBits, w < b.W := by
    intro w hw; simp only [prefBits, List.mem_map] at hw
    rcases hw with ⟨u, _, rfl⟩; exact hDw u
  set r1 := mkCountDP b prefBits
  have h1 := mkCountDP_spec b hwf prefBits hpbits_lt
  have h1len : r1.2.length = prefBits.length + 1 := h1.1
  have h1W : b.W ≤ r1.1.W := h1.2.2.2.1
  have h1c : r1.1.csize ≤ b.csize + 1 + 22 * (prefBits.length + 1) ^ 2 := h1.2.2.1
  set r2 := mkAnd r1.1 mixed (D_w t)
  have h2 := mkAnd_spec r1.1 h1.2.2.2.2.1 mixed (D_w t) (lt_of_lt_of_le hmixed h1W) (lt_of_lt_of_le (hDw t) h1W)
  have h2w : r2.2 < r2.1.W := h2.1; have h2W : r1.1.W ≤ r2.1.W := h2.2.2.1; have h2c : r2.1.csize = r1.1.csize + 6 := h2.2.1
  set r3 := mkPairsY r2.2 0 r2.1 0 r1.2
  have h3 := mkPairsY_spec r2.1 h2.2.2.2.1 r2.2 h2w 0 0 r1.2 (fun w hw => lt_of_lt_of_le (h1.2.1 w hw) h2W)
  have h3len : r3.2.length = r1.2.length := h3.1
  have h3W : r2.1.W ≤ r3.1.W := h3.2.2.2.1
  have h3c : r3.1.csize ≤ r2.1.csize + 6 * r1.2.length := h3.2.2.1
  let entries := r3.2.map (fun e => (e.1, Nat.choose t.val (e.2.2 + 1)))
  have hent_lt : ∀ e ∈ entries, e.1 < r3.1.W := by
    intro e he; simp only [entries, List.mem_map] at he
    rcases he with ⟨p, hp, rfl⟩; exact (h3.2.1 p hp).1
  have h4 := mkMuxTrits_spec r3.1 h3.2.2.2.2.1 W entries hent_lt
  have hcs : (mkMuxTrits r3.1 W entries).1.csize ≤ b.csize + 30 * (n + 1) ^ 2 + 20 * W * (n + 1) := by
    have h4c := h4.2.1
    have helen : entries.length ≤ n + 1 := by simp only [entries, List.length_map, h3len, h1len]; omega
    have hsq : (prefBits.length + 1) ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hmul : W * (2 + 18 * entries.length) ≤ 20 * W * (n + 1) := by
      have : 2 + 18 * entries.length ≤ 20 * (n + 1) := by omega
      calc W * (2 + 18 * entries.length) ≤ W * (20 * (n + 1)) := Nat.mul_le_mul_left W this
        _ = 20 * W * (n + 1) := by ring
    have hlin : 1 + 6 + 6 * (n + 1) ≤ 8 * (n + 1) ^ 2 := by
      have hn1 : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt
      nlinarith
    omega
  refine ⟨h4.1, hcs, ?_⟩
  refine ((h1.2.2.2.trans (h2.2.2.trans h3.2.2.2)).trans h4.2.2).weaken fun val _ ⟨⟨hdp, hact, hpsat, hpex⟩, hmux⟩ hlt => ?_
  set D : Finset (Fin n) := Finset.univ.filter (fun i => val (D_w i) = true)
  have hcnt_eq : (prefBits.filter val).length = (D.filter (fun u => u < t)).card := by
    dsimp only [prefBits]
    rw [list_filter_finRange_card]
    congr 1; ext u; simp [D, and_comm]
  have huniq : ∀ e1 ∈ entries, ∀ e2 ∈ entries, val e1.1 = true → val e2.1 = true → e1.2 = e2.2 := by
    intro e1 he1 e2 he2 hv1 hv2
    simp only [entries, List.mem_map] at he1 he2
    rcases he1 with ⟨p1, hp1, rfl⟩
    rcases he2 with ⟨p2, hp2, rfl⟩
    have hm1 := h3.2.1 p1 hp1
    have hm2 := h3.2.1 p2 hp2
    have hs1 : (val r2.2 && val (r1.2.getD p1.2.2 0)) = true := by
      have := (hpsat p1 hp1).symm.trans hv1; simpa only [Nat.sub_zero] using this
    have hs2 : (val r2.2 && val (r1.2.getD p2.2.2 0)) = true := by
      have := (hpsat p2 hp2).symm.trans hv2; simpa only [Nat.sub_zero] using this
    rw [Bool.and_eq_true] at hs1 hs2
    have hd1 := hdp p1.2.2 (by omega)
    have hd2 := hdp p2.2.2 (by omega)
    rw [hs1.2] at hd1; rw [hs2.2] at hd2
    have heq1 : (prefBits.filter val).length = p1.2.2 := of_decide_eq_true hd1.symm
    have heq2 : (prefBits.filter val).length = p2.2.2 := of_decide_eq_true hd2.symm
    rw [← heq1, heq2]
  obtain ⟨hvt, hhit, hzero⟩ := hmux huniq
  refine ⟨hvt, ?_⟩
  by_cases hcond : val mixed = true ∧ t ∈ D
  · rw [ite_eq_left hcond]
    have hDt : val (D_w t) = true := (Finset.mem_filter.mp hcond.2).2
    have hle_eq : (D.filter (fun u => u ≤ t)).card = (D.filter (fun u => u < t)).card + 1 := by
      have hpart : D.filter (fun u => u ≤ t) = insert t (D.filter (fun u => u < t)) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨huD, hule⟩
          rcases eq_or_lt_of_le hule with rfl | hlt'
          · exact Or.inl rfl
          · exact Or.inr ⟨huD, hlt'⟩
        · rintro (rfl | ⟨huD, hlt'⟩)
          · exact ⟨hcond.2, le_rfl⟩
          · exact ⟨huD, le_of_lt hlt'⟩
      rw [hpart, Finset.card_insert_of_notMem]
      simp
    have hs_lt : (prefBits.filter val).length < r1.2.length := by
      have := List.length_filter_le val prefBits; omega
    obtain ⟨p, hp, _, hps⟩ := hpex (prefBits.filter val).length hs_lt
    have hps0 : p.2.2 = (prefBits.filter val).length := by omega
    have hvp : val p.1 = true := by
      rw [hpsat p hp, hact, hcond.1, hDt]
      simp only [Nat.sub_zero, Bool.and_true, Bool.true_and, hps0]
      rw [hdp (prefBits.filter val).length (List.length_filter_le val prefBits)]
      simp
    have hmem_e : (p.1, Nat.choose t.val (p.2.2 + 1)) ∈ entries :=
      List.mem_map.mpr ⟨p, hp, rfl⟩
    have hchoose_eq : Nat.choose t.val (p.2.2 + 1) = Nat.choose t.val (D.filter (fun u => u ≤ t)).card := by
      rw [hps0, hcnt_eq, hle_eq]
    rw [hhit _ hmem_e hvp (by rw [hchoose_eq]; exact hlt hcond.1 hcond.2), hchoose_eq]
  · rw [ite_eq_right hcond]
    refine hzero fun e he => ?_
    simp only [entries, List.mem_map] at he
    rcases he with ⟨p, hp, rfl⟩
    rw [hpsat p hp, hact]
    cases hm : val mixed
    · simp
    · cases hdt : val (D_w t)
      · simp
      · exfalso; exact hcond ⟨hm, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hdt⟩⟩

private def mkColexSum (b : CBuild) (n W : Nat) (mixed : Nat) (D_w : Fin n → Nat)
    (acc : Fin W → Nat × Nat) : (k : Nat) → k ≤ n → CBuild × (Fin W → Nat × Nat)
  | 0, _ => (b, acc)
  | k + 1, hk =>
    let (b1, acc1) := mkColexSum b n W mixed D_w acc k (by omega)
    let (b2, term) := mkColexTerm b1 n W ⟨k, hk⟩ mixed D_w
    mkAddTrits b2 W acc1 term

private theorem mkColexSum_spec (b : CBuild) (hwf : b.WF) (n W : Nat) (mixed : Nat) (D_w : Fin n → Nat)
    (acc : Fin W → Nat × Nat) (hmixed : mixed < b.W) (hDw : ∀ i, D_w i < b.W)
    (hacc : ∀ j, (acc j).1 < b.W ∧ (acc j).2 < b.W) (k : Nat) (hk : k ≤ n) :
    let res := mkColexSum b n W mixed D_w acc k hk
    (∀ j, (res.2 j).1 < res.1.W ∧ (res.2 j).2 < res.1.W) ∧
    res.1.csize ≤ b.csize + k * (30 * (n + 1) ^ 2 + 20 * W * (n + 1) + 1 + 210 * W) ∧
    Extends b res.1 (fun val =>
      let D : Finset (Fin n) := Finset.univ.filter (fun i => val (D_w i) = true)
      (∀ j, isValidTrit (val (acc j).1) (val (acc j).2)) →
      tritVecVal W (fun j => (val (acc j).1, val (acc j).2)) +
        (if val mixed = true then colex n D else 0) < 3 ^ W →
        (∀ j, isValidTrit (val (res.2 j).1) (val (res.2 j).2)) ∧
        tritVecVal W (fun j => (val (res.2 j).1, val (res.2 j).2)) =
          tritVecVal W (fun j => (val (acc j).1, val (acc j).2)) +
            if val mixed = true then
              (Finset.univ.filter (fun t : Fin n => t.val < k)).sum
                (fun t => if t ∈ D then Nat.choose t.val (D.filter (fun u => u ≤ t)).card else 0)
            else 0) := by
  induction k with
  | zero =>
    dsimp only [mkColexSum]
    refine ⟨hacc, by simp, (Extends.refl hwf).weaken fun val _ _ hvt _ => ⟨hvt, ?_⟩⟩
    have hempty : (Finset.univ.filter (fun t : Fin n => t.val < 0)) = ∅ := by ext t; simp
    rw [hempty]; simp
  | succ k ih =>
    dsimp only [mkColexSum]
    set r1 := mkColexSum b n W mixed D_w acc k (by omega)
    have h1 := ih (by omega)
    have h1W : b.W ≤ r1.1.W := h1.2.2.1
    have h1c : r1.1.csize ≤ b.csize + k * (30 * (n + 1) ^ 2 + 20 * W * (n + 1) + 1 + 210 * W) := h1.2.1
    set r2 := mkColexTerm r1.1 n W ⟨k, hk⟩ mixed D_w
    have h2 := mkColexTerm_spec r1.1 h1.2.2.2.1 n W ⟨k, hk⟩ mixed D_w
      (lt_of_lt_of_le hmixed h1W) (fun i => lt_of_lt_of_le (hDw i) h1W)
    have h2W : r1.1.W ≤ r2.1.W := h2.2.2.1
    have h2c : r2.1.csize ≤ r1.1.csize + 30 * (n + 1) ^ 2 + 20 * W * (n + 1) := h2.2.1
    have h3 := mkAddTrits_spec r2.1 h2.2.2.2.1 W r1.2 r2.2
      (fun j => ⟨lt_of_lt_of_le (h1.1 j).1 h2W, lt_of_lt_of_le (h1.1 j).2 h2W⟩) h2.1
    have hcs : (mkAddTrits r2.1 W r1.2 r2.2).1.csize ≤
        b.csize + (k + 1) * (30 * (n + 1) ^ 2 + 20 * W * (n + 1) + 1 + 210 * W) := by
      have h3c := h3.2.1
      have hmul : (k + 1) * (30 * (n + 1) ^ 2 + 20 * W * (n + 1) + 1 + 210 * W) =
          k * (30 * (n + 1) ^ 2 + 20 * W * (n + 1) + 1 + 210 * W) +
          (30 * (n + 1) ^ 2 + 20 * W * (n + 1) + 1 + 210 * W) := by ring
      omega
    refine ⟨h3.1, hcs, ?_⟩
    refine ((h1.2.2.trans h2.2.2).trans h3.2.2).weaken fun val _ ⟨⟨hsum1, hterm⟩, hadd⟩ hvt hlt => ?_
    set D : Finset (Fin n) := Finset.univ.filter (fun i => val (D_w i) = true)
    obtain ⟨hvt1, hval1⟩ := hsum1 hvt hlt
    have hterm_lt : val mixed = true → (⟨k, hk⟩ : Fin n) ∈ D →
        Nat.choose k (D.filter (fun u => u ≤ ⟨k, hk⟩)).card < 3 ^ W := by
      intro hm hmem
      have hle : Nat.choose k (D.filter (fun u => u ≤ ⟨k, hk⟩)).card ≤ colex n D := by
        unfold colex
        have hsingle := Finset.single_le_sum (f := fun t : Fin n => if t ∈ D then Nat.choose t.val (D.filter (fun u => u ≤ t)).card else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨k, hk⟩ : Fin n))
        rw [ite_eq_left hmem] at hsingle
        exact hsingle
      rw [ite_eq_left hm] at hlt
      omega
    obtain ⟨hvt2, hval2⟩ := hterm hterm_lt
    have hpart_split : (Finset.univ.filter (fun t : Fin n => t.val < k + 1)).sum
          (fun t => if t ∈ D then Nat.choose t.val (D.filter (fun u => u ≤ t)).card else 0) =
        (Finset.univ.filter (fun t : Fin n => t.val < k)).sum
          (fun t => if t ∈ D then Nat.choose t.val (D.filter (fun u => u ≤ t)).card else 0) +
        (if (⟨k, hk⟩ : Fin n) ∈ D then Nat.choose k (D.filter (fun u => u ≤ ⟨k, hk⟩)).card else 0) := by
      have hset : Finset.univ.filter (fun t : Fin n => t.val < k + 1) =
          insert (⟨k, hk⟩ : Fin n) (Finset.univ.filter (fun t : Fin n => t.val < k)) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro ht
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp ht) with heq | hlt'
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr hlt'
        · rintro (rfl | hlt')
          · exact Nat.lt_succ_self k
          · omega
      rw [hset, Finset.sum_insert (by simp)]
      ring
    have hsum_le_colex : (Finset.univ.filter (fun t : Fin n => t.val < k + 1)).sum
        (fun t => if t ∈ D then Nat.choose t.val (D.filter (fun u => u ≤ t)).card else 0) ≤ colex n D := by
      unfold colex
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hadd_lt : tritVecVal W (fun j => (val (r1.2 j).1, val (r1.2 j).2)) +
        tritVecVal W (fun j => (val (r2.2 j).1, val (r2.2 j).2)) < 3 ^ W := by
      rw [hval1, hval2]
      by_cases hm : val mixed = true
      · rw [ite_eq_left hm] at hlt ⊢
        have hcond : (val mixed = true ∧ (⟨k, hk⟩ : Fin n) ∈ D) ↔ (⟨k, hk⟩ : Fin n) ∈ D := by simp [hm]
        simp only [hcond]
        omega
      · rw [ite_eq_right hm] at hlt ⊢
        have hcond : ¬(val mixed = true ∧ (⟨k, hk⟩ : Fin n) ∈ D) := fun h => hm h.1
        rw [ite_eq_right hcond]
        omega
    obtain ⟨hvt3, hval3⟩ := hadd hvt1 hvt2 hadd_lt
    refine ⟨hvt3, ?_⟩
    rw [hval3, hval1, hval2]
    by_cases hm : val mixed = true
    · rw [ite_eq_left hm, ite_eq_left hm, hpart_split]
      have hcond : (val mixed = true ∧ (⟨k, hk⟩ : Fin n) ∈ D) ↔ (⟨k, hk⟩ : Fin n) ∈ D := by simp [hm]
      simp only [hcond]
      omega
    · rw [ite_eq_right hm, ite_eq_right hm]
      have hcond : ¬(val mixed = true ∧ (⟨k, hk⟩ : Fin n) ∈ D) := fun h => hm h.1
      rw [ite_eq_right hcond]

private def mkEdgeOffset (b : CBuild) (n : Nat) (R : Finset (Fin n)) (W : Nat)
    (I_w : Fin n → Nat) : CBuild × (Fin W → Nat × Nat) × Nat × Nat :=
  let inList := ((List.finRange n).filter (fun i => decide (i ∈ R))).map I_w
  let outList := ((List.finRange n).filter (fun i => decide (i ∉ R))).map I_w
  let (b1, isP) := mkCountDP b inList
  let (b2, isQ) := mkCountDP b1 outList
  let (b3, pqList) := mkPairs b2 isP isQ
  let offEntries := pqList.map (fun t => (t.1, offsetPQ n R.card (n - R.card) t.2.1 t.2.2))
  let (b4, offTrits) := mkMuxTrits b3 W offEntries
  (b4, offTrits, isP.getD 0 0, isQ.getD 0 0)

private theorem mkEdgeOffset_spec (b : CBuild) (hwf : b.WF) (n : Nat) (hn : 1 ≤ n)
    (R : Finset (Fin n)) (W : Nat) (hW_le : W ≤ n + 2)
    (I_w : Fin n → Nat) (hIw : ∀ i, I_w i < b.W) :
    let res := mkEdgeOffset b n R W I_w
    (∀ j, (res.2.1 j).1 < res.1.W ∧ (res.2.1 j).2 < res.1.W) ∧
    res.2.2.1 < res.1.W ∧ res.2.2.2 < res.1.W ∧
    res.1.csize ≤ b.csize + 100 * (n + 1) ^ 3 ∧
    Extends b res.1 (fun val =>
      let I := Finset.univ.filter (fun i : Fin n => val (I_w i) = true)
      let p := (I ∩ R).card
      let q := (I \ R).card
      val res.2.2.1 = decide (p = 0) ∧
      val res.2.2.2 = decide (q = 0) ∧
      (∀ j, isValidTrit (val (res.2.1 j).1) (val (res.2.1 j).2)) ∧
      (offsetPQ n R.card (n - R.card) p q < 3 ^ W →
        tritVecVal W (fun j => (val (res.2.1 j).1, val (res.2.1 j).2)) =
          offsetPQ n R.card (n - R.card) p q)) := by
  dsimp only [mkEdgeOffset]
  let inList := ((List.finRange n).filter (fun i => decide (i ∈ R))).map I_w
  let outList := ((List.finRange n).filter (fun i => decide (i ∉ R))).map I_w
  have hin_len : inList.length = R.card := by
    dsimp only [inList]; rw [List.length_map, list_filter_finRange_len]
    congr 1; ext i; simp
  have hout_len : outList.length = n - R.card := by
    dsimp only [outList]; rw [List.length_map, list_filter_finRange_len]
    have hsub : Finset.univ.filter (fun i : Fin n => decide (i ∉ R) = true) = Finset.univ \ R := by
      ext i; simp
    rw [hsub, Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ, Fintype.card_fin]
  have hR_le : R.card ≤ n := by
    calc R.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  have hin_lt : ∀ w ∈ inList, w < b.W := by
    intro w hw; simp only [inList, List.mem_map] at hw; rcases hw with ⟨i, _, rfl⟩; exact hIw i
  have hout_lt : ∀ w ∈ outList, w < b.W := by
    intro w hw; simp only [outList, List.mem_map] at hw; rcases hw with ⟨i, _, rfl⟩; exact hIw i
  set r1 := mkCountDP b inList
  have h1 := mkCountDP_spec b hwf inList hin_lt
  have h1len : r1.2.length = R.card + 1 := by rw [h1.1, hin_len]
  have h1W : b.W ≤ r1.1.W := h1.2.2.2.1
  have h1c : r1.1.csize ≤ b.csize + 1 + 22 * (R.card + 1) ^ 2 := by rw [← hin_len]; exact h1.2.2.1
  set r2 := mkCountDP r1.1 outList
  have h2 := mkCountDP_spec r1.1 h1.2.2.2.2.1 outList (fun w hw => lt_of_lt_of_le (hout_lt w hw) h1W)
  have h2len : r2.2.length = n - R.card + 1 := by rw [h2.1, hout_len]
  have h2W : r1.1.W ≤ r2.1.W := h2.2.2.2.1
  have h2c : r2.1.csize ≤ r1.1.csize + 1 + 22 * (n - R.card + 1) ^ 2 := by rw [← hout_len]; exact h2.2.2.1
  set r3 := mkPairs r2.1 r1.2 r2.2
  have h3 := mkPairs_spec r2.1 h2.2.2.2.2.1 r1.2 r2.2
    (fun w hw => lt_of_lt_of_le (h1.2.1 w hw) h2W) h2.2.1
  have h3len : r3.2.length = (R.card + 1) * (n - R.card + 1) := by rw [h3.1, h1len, h2len]
  have h3W : r2.1.W ≤ r3.1.W := h3.2.2.2.1
  have h3c : r3.1.csize ≤ r2.1.csize + 6 * (R.card + 1) * (n - R.card + 1) := by
    have := h3.2.2.1; rw [h1len, h2len] at this; exact this
  let offEntries := r3.2.map (fun t => (t.1, offsetPQ n R.card (n - R.card) t.2.1 t.2.2))
  set r4 := mkMuxTrits r3.1 W offEntries
  have h4 := mkMuxTrits_spec r3.1 h3.2.2.2.2.1 W offEntries (fun e he => by
    simp only [offEntries, List.mem_map] at he; rcases he with ⟨t, ht, rfl⟩; exact (h3.2.1 t ht).1)
  have h4W : r3.1.W ≤ r4.1.W := h4.2.2.1
  have h4c : r4.1.csize ≤ r3.1.csize + W * (2 + 18 * offEntries.length) := h4.2.1
  have hp0_lt : r1.2.getD 0 0 < r4.1.W := by
    have h0 : 0 < r1.2.length := by omega
    have hm : r1.2[0] ∈ r1.2 := List.getElem_mem h0
    have heq : r1.2.getD 0 0 = r1.2[0] := by simp [List.getD, List.getElem?_eq_getElem h0]
    rw [heq]; exact lt_of_lt_of_le (h1.2.1 _ hm) (le_trans h2W (le_trans h3W h4W))
  have hq0_lt : r2.2.getD 0 0 < r4.1.W := by
    have h0 : 0 < r2.2.length := by omega
    have hm : r2.2[0] ∈ r2.2 := List.getElem_mem h0
    have heq : r2.2.getD 0 0 = r2.2[0] := by simp [List.getD, List.getElem?_eq_getElem h0]
    rw [heq]; exact lt_of_lt_of_le (h2.2.1 _ hm) (le_trans h3W h4W)
  have hcs : r4.1.csize ≤ b.csize + 100 * (n + 1) ^ 3 := by
    have h1sq : (R.card + 1) ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2sq : (n - R.card + 1) ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h3prod : (R.card + 1) * (n - R.card + 1) ≤ (n + 1) ^ 2 := by
      calc (R.card + 1) * (n - R.card + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ = (n + 1) ^ 2 := by ring
    have hoff_len : offEntries.length ≤ (n + 1) ^ 2 := by
      simp only [offEntries, List.length_map, h3len]; exact h3prod
    have hW3 : W ≤ 2 * (n + 1) := by omega
    have h1_le_sq : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (by omega)
    have hsq_le_cu : (n + 1) ^ 2 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    have h4b : W * (2 + 18 * offEntries.length) ≤ 40 * (n + 1) ^ 3 := by
      have : 2 + 18 * offEntries.length ≤ 20 * (n + 1) ^ 2 := by omega
      calc W * (2 + 18 * offEntries.length) ≤ (2 * (n + 1)) * (20 * (n + 1) ^ 2) := Nat.mul_le_mul hW3 this
        _ = 40 * (n + 1) ^ 3 := by ring
    have hsmall : 1 + 22 * (n + 1) ^ 2 + 1 + 22 * (n + 1) ^ 2 + 6 * (n + 1) ^ 2 ≤ 60 * (n + 1) ^ 3 := by
      omega
    have h3mul : 6 * (R.card + 1) * (n - R.card + 1) = 6 * ((R.card + 1) * (n - R.card + 1)) := by ring
    omega
  refine ⟨h4.1, hp0_lt, hq0_lt, hcs, ?_⟩
  refine ((h1.2.2.2.trans h2.2.2.2).trans (h3.2.2.2.trans h4.2.2)).weaken fun val _ ⟨⟨hdpP, hdpQ⟩, ⟨hpq_sat, hpq_ex⟩, hmux⟩ => ?_
  set I := Finset.univ.filter (fun i : Fin n => val (I_w i) = true)
  set p := (I ∩ R).card
  set q := (I \ R).card
  have hp_eq : (inList.filter val).length = p := by
    dsimp only [inList]; rw [list_filter_finRange_card]
    congr 1; ext i; simp [I, and_comm]
  have hq_eq : (outList.filter val).length = q := by
    dsimp only [outList]; rw [list_filter_finRange_card]
    congr 1; ext i; simp [I, and_comm]
  have hpa : p ≤ R.card := card_inter_le_right I R
  have hqb : q ≤ n - R.card := card_sdiff_le_compl I R
  have huniq : ∀ e1 ∈ offEntries, ∀ e2 ∈ offEntries, val e1.1 = true → val e2.1 = true → e1.2 = e2.2 := by
    intro e1 he1 e2 he2 hv1 hv2
    simp only [offEntries, List.mem_map] at he1 he2
    rcases he1 with ⟨t1, ht1, rfl⟩
    rcases he2 with ⟨t2, ht2, rfl⟩
    have hm1 := h3.2.1 t1 ht1; have hm2 := h3.2.1 t2 ht2
    have hs1 := (hpq_sat t1 ht1).symm.trans hv1
    have hs2 := (hpq_sat t2 ht2).symm.trans hv2
    rw [Bool.and_eq_true] at hs1 hs2
    have hp1 := hdpP t1.2.1 (by omega); have hq1 := hdpQ t1.2.2 (by omega)
    have hp2 := hdpP t2.2.1 (by omega); have hq2 := hdpQ t2.2.2 (by omega)
    rw [hs1.1] at hp1; rw [hs1.2] at hq1; rw [hs2.1] at hp2; rw [hs2.2] at hq2
    have ep1 : p = t1.2.1 := by rw [← hp_eq]; exact of_decide_eq_true hp1.symm
    have eq1 : q = t1.2.2 := by rw [← hq_eq]; exact of_decide_eq_true hq1.symm
    have ep2 : p = t2.2.1 := by rw [← hp_eq]; exact of_decide_eq_true hp2.symm
    have eq2 : q = t2.2.2 := by rw [← hq_eq]; exact of_decide_eq_true hq2.symm
    rw [← ep1, ← eq1, ← ep2, ← eq2]
  obtain ⟨hvt_off, hhit_off, _⟩ := hmux huniq
  refine ⟨by rw [hdpP 0 (Nat.zero_le _), hp_eq], by rw [hdpQ 0 (Nat.zero_le _), hq_eq], hvt_off, fun hoff_lt => ?_⟩
  obtain ⟨t, ht, htp, htq⟩ := hpq_ex p (by omega) q (by omega)
  have hvt_t : val t.1 = true := by
    rw [hpq_sat t ht, htp, htq, hdpP p (by omega), hdpQ q (by omega), hp_eq, hq_eq]
    simp
  have hmem : (t.1, offsetPQ n R.card (n - R.card) t.2.1 t.2.2) ∈ offEntries :=
    List.mem_map.mpr ⟨t, ht, rfl⟩
  rw [hhit_off _ hmem hvt_t (by rw [htp, htq]; exact hoff_lt), htp, htq]

private def mkEdgeEncoder (b : CBuild) (n : Nat) (R : Finset (Fin n)) (W : Nat)
    (I_w C_w : Fin n → Nat) : CBuild × (Fin W → Nat × Nat × Nat) :=
  if hW : W = 0 then
    (b, fun k => (hW ▸ k).elim0)
  else
    let (b4, offTrits, p0, q0) := mkEdgeOffset b n R W I_w
    let (b5, np0) := mkNot b4 p0
    let (b6, nq0) := mkNot b5 q0
    let (b7, mixed) := mkAnd b6 np0 nq0
    let (b8, D_w) := mkNotVec b7 n C_w
    let (b9, sumTrits) := mkColexSum b8 n W mixed D_w offTrits n le_rfl
    mkTritWrapVec b9 W sumTrits

private theorem mkEdgeEncoder_spec (b : CBuild) (hwf : b.WF) (n : Nat) (hn : 1 ≤ n)
    (R : Finset (Fin n)) (W : Nat) (hW_le : W ≤ n + 2)
    (hW_pow : W ≠ 0 → countVal n R.card (n - R.card) ≤ 3 ^ W)
    (I_w C_w : Fin n → Nat) (hIw : ∀ i, I_w i < b.W) (hCw : ∀ j, C_w j < b.W) :
    let res := mkEdgeEncoder b n R W I_w C_w
    (∀ k, (res.2 k).1 < res.1.W ∧ (res.2 k).2.1 < res.1.W ∧ (res.2 k).2.2 < res.1.W) ∧
    res.1.WF ∧ b.W ≤ res.1.W ∧
    res.1.csize ≤ b.csize + 1000 * (n + 1) ^ 3 ∧
    (∀ val, res.1.Sat val →
      b.Sat val ∧
      (∀ k, val (res.2 k).1 = (val (res.2 k).2.1 || !val (res.2 k).2.2) ∧
            (val (res.2 k).2.1 = false ∨ val (res.2 k).2.2 = true)) ∧
      let I := Finset.univ.filter (fun i : Fin n => val (I_w i) = true)
      let C := Finset.univ.filter (fun j : Fin n => val (C_w j) = true)
      I.card + C.card = n + 1 →
        ∀ k : Fin W, (tritVal (val (res.2 k).2.1) (val (res.2 k).2.2)).val =
          (labelIdx n R I C / 3 ^ k.val) % 3) ∧
    (∀ val, b.Sat val →
      (Finset.univ.filter (fun i : Fin n => val (I_w i) = true)).card +
      (Finset.univ.filter (fun j : Fin n => val (C_w j) = true)).card = n + 1 →
      ∃ val', (∀ w < b.W, val' w = val w) ∧ res.1.Sat val') := by
  by_cases hW0 : W = 0
  · subst hW0
    dsimp only [mkEdgeEncoder]
    rw [dite_eq_left rfl]
    exact ⟨fun k => k.elim0, hwf, le_rfl, Nat.le_add_right _ _,
      fun val hs => ⟨hs, fun k => k.elim0, fun _ k => k.elim0⟩,
      fun val hs _ => ⟨val, fun _ _ => rfl, hs⟩⟩
  · dsimp only [mkEdgeEncoder]
    rw [dite_eq_right hW0]
    set r4 := mkEdgeOffset b n R W I_w
    have h4 := mkEdgeOffset_spec b hwf n hn R W hW_le I_w hIw
    have h4W : b.W ≤ r4.1.W := h4.2.2.2.2.1
    have h4c : r4.1.csize ≤ b.csize + 100 * (n + 1) ^ 3 := h4.2.2.2.1
    set r5 := mkNot r4.1 r4.2.2.1
    have h5 := mkNot_spec r4.1 h4.2.2.2.2.2.1 r4.2.2.1 h4.2.1
    have h5w : r5.2 < r5.1.W := h5.1; have h5W : r4.1.W ≤ r5.1.W := h5.2.2.1; have h5c : r5.1.csize = r4.1.csize + 1 := h5.2.1
    set r6 := mkNot r5.1 r4.2.2.2
    have h6 := mkNot_spec r5.1 h5.2.2.2.1 r4.2.2.2 (lt_of_lt_of_le h4.2.2.1 h5W)
    have h6w : r6.2 < r6.1.W := h6.1; have h6W : r5.1.W ≤ r6.1.W := h6.2.2.1; have h6c : r6.1.csize = r5.1.csize + 1 := h6.2.1
    set r7 := mkAnd r6.1 r5.2 r6.2
    have h7 := mkAnd_spec r6.1 h6.2.2.2.1 r5.2 r6.2 (lt_of_lt_of_le h5w h6W) h6w
    have h7w : r7.2 < r7.1.W := h7.1; have h7W : r6.1.W ≤ r7.1.W := h7.2.2.1; have h7c : r7.1.csize = r6.1.csize + 6 := h7.2.1
    set r8 := mkNotVec r7.1 n C_w
    have h8 := mkNotVec_spec r7.1 h7.2.2.2.1 n C_w (fun j => lt_of_lt_of_le (hCw j) (le_trans h4W (le_trans h5W (le_trans h6W h7W))))
    have h8W : r7.1.W ≤ r8.1.W := h8.2.2.1; have h8c : r8.1.csize ≤ r7.1.csize + n := h8.2.1
    set r9 := mkColexSum r8.1 n W r7.2 r8.2 r4.2.1 n le_rfl
    have h9 := mkColexSum_spec r8.1 h8.2.2.2.1 n W r7.2 r8.2 r4.2.1
      (lt_of_lt_of_le h7w h8W) h8.1
      (fun j => ⟨lt_of_lt_of_le (h4.1 j).1 (le_trans h5W (le_trans h6W (le_trans h7W h8W))),
                 lt_of_lt_of_le (h4.1 j).2 (le_trans h5W (le_trans h6W (le_trans h7W h8W)))⟩) n le_rfl
    have h9W : r8.1.W ≤ r9.1.W := h9.2.2.1
    have h9c : r9.1.csize ≤ r8.1.csize + n * (30 * (n + 1) ^ 2 + 20 * W * (n + 1) + 1 + 210 * W) := h9.2.1
    have h10 := mkTritWrapVec_spec r9.1 h9.2.2.2.1 W r9.2 h9.1
    have hW_all : b.W ≤ (mkTritWrapVec r9.1 W r9.2).1.W :=
      le_trans h4W (le_trans h5W (le_trans h6W (le_trans h7W (le_trans h8W (le_trans h9W h10.2.2.1)))))
    have hcs_all : (mkTritWrapVec r9.1 W r9.2).1.csize ≤ b.csize + 1000 * (n + 1) ^ 3 := by
      have h10c := h10.2.2.2.1
      have hW3 : W ≤ 2 * (n + 1) := by omega
      have h9b : n * (30 * (n + 1) ^ 2 + 20 * W * (n + 1) + 1 + 210 * W) ≤ 600 * (n + 1) ^ 3 := by
        have hstep : 30 * (n + 1) ^ 2 + 20 * W * (n + 1) + 1 + 210 * W ≤ 600 * (n + 1) ^ 2 := by nlinarith
        calc n * (30 * (n + 1) ^ 2 + 20 * W * (n + 1) + 1 + 210 * W)
            ≤ (n + 1) * (600 * (n + 1) ^ 2) := Nat.mul_le_mul (by omega) hstep
          _ = 600 * (n + 1) ^ 3 := by ring
      have hsmall : 8 + n + 12 * W ≤ 300 * (n + 1) ^ 3 := by nlinarith
      nlinarith
    have hcomp9 : Extends b r9.1 (fun val =>
        let I := Finset.univ.filter (fun i : Fin n => val (I_w i) = true)
        let C := Finset.univ.filter (fun j : Fin n => val (C_w j) = true)
        I.card + C.card = n + 1 →
          (∀ j, isValidTrit (val (r9.2 j).1) (val (r9.2 j).2)) ∧
          tritVecVal W (fun j => (val (r9.2 j).1, val (r9.2 j).2)) = labelIdx n R I C) := by
      have hraw := ((h4.2.2.2.2.trans (h5.2.2.trans h6.2.2)).trans ((h7.2.2.trans h8.2.2).trans h9.2.2))
      refine hraw.weaken fun val _ ⟨⟨⟨hp0, hq0, hvt_off, hoff_eq⟩, ⟨hnp0, hnq0⟩⟩, ⟨⟨hmixed, hD⟩, hcolex⟩⟩ hIC => ?_
      set I := Finset.univ.filter (fun i : Fin n => val (I_w i) = true)
      set C := Finset.univ.filter (fun j : Fin n => val (C_w j) = true)
      set p := (I ∩ R).card
      set q := (I \ R).card
      have hlab_lt : labelIdx n R I C < 3 ^ W := lt_of_lt_of_le (labelIdx_lt R I C hIC) (hW_pow hW0)
      have hoff_le : offsetPQ n R.card (n - R.card) p q ≤ labelIdx n R I C :=
        Nat.le_add_right _ _
      have hoff_val : tritVecVal W (fun j => (val (r4.2.1 j).1, val (r4.2.1 j).2)) =
          offsetPQ n R.card (n - R.card) p q := hoff_eq (by omega)
      have hD_eq : Finset.univ.filter (fun i : Fin n => val (r8.2 i) = true) = Finset.univ \ C := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, C]
        rw [show val (r8.2 i) = !val (C_w i) from hD i]
        cases val (C_w i) <;> simp
      have hmixed_eq : val r7.2 = decide (0 < p ∧ 0 < q) := by
        rw [hmixed, hnp0, hnq0, hp0, hq0]
        by_cases hpz : p = 0 <;> by_cases hqz : q = 0 <;> simp [hpz, hqz] <;> omega
      have hsum_lt : tritVecVal W (fun j => (val (r4.2.1 j).1, val (r4.2.1 j).2)) +
          (if val r7.2 = true then colex n (Finset.univ.filter (fun i : Fin n => val (r8.2 i) = true)) else 0) < 3 ^ W := by
        rw [hoff_val, hD_eq, hmixed_eq]
        simp only [decide_eq_true_eq]
        exact hlab_lt
      obtain ⟨hvt9, hval9⟩ := hcolex hvt_off hsum_lt
      refine ⟨hvt9, ?_⟩
      rw [hval9, hoff_val, hD_eq, hmixed_eq]
      have hall : Finset.univ.filter (fun t : Fin n => t.val < n) = Finset.univ := by
        ext t; simp [t.isLt]
      rw [hall]
      simp only [decide_eq_true_eq]
      rfl
    refine ⟨h10.1, h10.2.1, hW_all, hcs_all, ?_, ?_⟩
    · intro val hs10
      obtain ⟨hs9, hwrap⟩ := h10.2.2.2.2.1 val hs10
      obtain ⟨hs0, hlab⟩ := hcomp9.2.2.1 val hs9
      refine ⟨hs0, fun k => ⟨(hwrap k).1, (hwrap k).2.1⟩, fun hIC k => ?_⟩
      obtain ⟨hvt9, hval9⟩ := hlab hIC
      have htrit : (tritVal (val ((mkTritWrapVec r9.1 W r9.2).2 k).2.1)
          (val ((mkTritWrapVec r9.1 W r9.2).2 k).2.2)).val =
          tritNat (val (r9.2 k).1) (val (r9.2 k).2) := by
        rw [(hwrap k).2.2.1, (hwrap k).2.2.2]
        unfold tritVal tritNat
        cases val (r9.2 k).1 <;> cases val (r9.2 k).2 <;> decide
      rw [htrit, ← hval9]
      exact (tritVecVal_digit W (fun j => (val (r9.2 j).1, val (r9.2 j).2)) hvt9 k).symm
    · intro val hs0 hIC
      obtain ⟨val9, heq9, hs9⟩ := hcomp9.2.2.2 val hs0
      have hI_eq : Finset.univ.filter (fun i : Fin n => val9 (I_w i) = true) =
          Finset.univ.filter (fun i : Fin n => val (I_w i) = true) := by
        ext i; simp [heq9 _ (hIw i)]
      have hC_eq : Finset.univ.filter (fun j : Fin n => val9 (C_w j) = true) =
          Finset.univ.filter (fun j : Fin n => val (C_w j) = true) := by
        ext j; simp [heq9 _ (hCw j)]
      have hvt9 := ((hcomp9.2.2.1 val9 hs9).2 (by rw [hI_eq, hC_eq]; exact hIC)).1
      obtain ⟨val10, heq10, hs10⟩ := h10.2.2.2.2.2 val9 hs9 hvt9
      exact ⟨val10, fun w hw => (heq10 w (lt_of_lt_of_le hw hcomp9.1)).trans (heq9 w hw), hs10⟩

private def mkChildEncoders {n m : Nat} (par : Fin (m + 1) → Fin (m + 1)) (home : Fin n → Fin (m + 1))
    (u : Fin (m + 1)) (b : CBuild) (I_w C_w : Fin n → Nat)
    (chCard : Nat) (chEnum : Fin chCard → { v : Fin (m + 1) // par v = u ∧ v ≠ 0 }) :
    (r : Nat) → r ≤ chCard →
    CBuild × (∀ (j : Fin chCard), j.val < r → Fin (widthVal par home (chEnum j).1) → Nat × Nat × Nat)
  | 0, _ => (b, fun _ hj => False.elim (Nat.not_lt_zero _ hj))
  | r + 1, hr =>
    let (b1, prev) := mkChildEncoders par home u b I_w C_w chCard chEnum r (by omega)
    let v := (chEnum ⟨r, hr⟩).1
    let (b2, tr) := mkEdgeEncoder b1 n (subRows par home v) (widthVal par home v) I_w C_w
    (b2, fun j hj =>
      if hlt : j.val < r then prev j hlt
      else
        have heq : j = ⟨r, hr⟩ := Fin.ext (by dsimp only; omega)
        fun k => tr ((congrArg (fun x => Fin (widthVal par home (chEnum x).1)) heq) ▸ k))

private theorem mkChildEncoders_spec {n m : Nat} (hn : 1 ≤ n)
    (par : Fin (m + 1) → Fin (m + 1)) (home : Fin n → Fin (m + 1))
    (u : Fin (m + 1)) (b : CBuild) (hwf : b.WF) (I_w C_w : Fin n → Nat)
    (hIw : ∀ i, I_w i < b.W) (hCw : ∀ j, C_w j < b.W)
    (chCard : Nat) (chEnum : Fin chCard → { v : Fin (m + 1) // par v = u ∧ v ≠ 0 })
    (r : Nat) (hr : r ≤ chCard) :
    let res := mkChildEncoders par home u b I_w C_w chCard chEnum r hr
    (∀ j (hj : j.val < r) k,
      (res.2 j hj k).1 < res.1.W ∧ (res.2 j hj k).2.1 < res.1.W ∧ (res.2 j hj k).2.2 < res.1.W) ∧
    res.1.WF ∧ b.W ≤ res.1.W ∧
    res.1.csize ≤ b.csize + r * (1000 * (n + 1) ^ 3) ∧
    (∀ val, res.1.Sat val →
      b.Sat val ∧
      (∀ j (hj : j.val < r) k,
        val (res.2 j hj k).1 = (val (res.2 j hj k).2.1 || !val (res.2 j hj k).2.2) ∧
        (val (res.2 j hj k).2.1 = false ∨ val (res.2 j hj k).2.2 = true)) ∧
      let I := Finset.univ.filter (fun i : Fin n => val (I_w i) = true)
      let C := Finset.univ.filter (fun j : Fin n => val (C_w j) = true)
      I.card + C.card = n + 1 →
        ∀ j (hj : j.val < r) (k : Fin (widthVal par home (chEnum j).1)),
          (tritVal (val (res.2 j hj k).2.1) (val (res.2 j hj k).2.2)).val =
            (labelIdx n (subRows par home (chEnum j).1) I C / 3 ^ k.val) % 3) ∧
    (∀ val, b.Sat val →
      (Finset.univ.filter (fun i : Fin n => val (I_w i) = true)).card +
      (Finset.univ.filter (fun j : Fin n => val (C_w j) = true)).card = n + 1 →
      ∃ val', (∀ w < b.W, val' w = val w) ∧ res.1.Sat val') := by
  induction r with
  | zero =>
    dsimp only [mkChildEncoders]
    exact ⟨fun _ hj => False.elim (Nat.not_lt_zero _ hj), hwf, le_rfl, by simp,
      fun val hs => ⟨hs, fun _ hj => False.elim (Nat.not_lt_zero _ hj), fun _ _ hj => False.elim (Nat.not_lt_zero _ hj)⟩,
      fun val hs _ => ⟨val, fun _ _ => rfl, hs⟩⟩
  | succ r ih =>
    dsimp only [mkChildEncoders]
    set r1 := mkChildEncoders par home u b I_w C_w chCard chEnum r (by omega)
    have h1 := ih (by omega)
    have h1W : b.W ≤ r1.1.W := h1.2.2.1
    have h1c : r1.1.csize ≤ b.csize + r * (1000 * (n + 1) ^ 3) := h1.2.2.2.1
    set v := (chEnum ⟨r, hr⟩).1
    have hv_ne : v ≠ 0 := (chEnum ⟨r, hr⟩).2.2
    have hW_pow : countVal n (subRows par home v).card (n - (subRows par home v).card) ≤ 3 ^ widthVal par home v := by
      dsimp only [widthVal]; rw [ite_eq_right hv_ne]
      exact Nat.le_pow_clog (by omega : 1 < 3) _
    have h2 := mkEdgeEncoder_spec r1.1 h1.2.1 n hn (subRows par home v) (widthVal par home v)
      (widthVal_le par home v) (fun _ => hW_pow) I_w C_w
      (fun i => lt_of_lt_of_le (hIw i) h1W) (fun j => lt_of_lt_of_le (hCw j) h1W)
    have h2W : r1.1.W ≤ (mkEdgeEncoder r1.1 n (subRows par home v) (widthVal par home v) I_w C_w).1.W := h2.2.2.1
    have h2c : (mkEdgeEncoder r1.1 n (subRows par home v) (widthVal par home v) I_w C_w).1.csize ≤
        r1.1.csize + 1000 * (n + 1) ^ 3 := h2.2.2.2.1
    have hcs : (mkEdgeEncoder r1.1 n (subRows par home v) (widthVal par home v) I_w C_w).1.csize ≤
        b.csize + (r + 1) * (1000 * (n + 1) ^ 3) := by
      have hmul : (r + 1) * (1000 * (n + 1) ^ 3) = r * (1000 * (n + 1) ^ 3) + 1000 * (n + 1) ^ 3 := by ring
      omega
    refine ⟨?_, h2.2.1, le_trans h1W h2W, hcs, ?_, ?_⟩
    · intro j hj k
      by_cases hlt : j.val < r
      · rw [dite_eq_left hlt]
        have := h1.1 j hlt k
        exact ⟨lt_of_lt_of_le this.1 h2W, lt_of_lt_of_le this.2.1 h2W, lt_of_lt_of_le this.2.2 h2W⟩
      · rw [dite_eq_right hlt]
        exact h2.1 _
    · intro val hs2
      obtain ⟨hs1, htr2, hlab2⟩ := h2.2.2.2.2.1 val hs2
      obtain ⟨hs0, htr1, hlab1⟩ := h1.2.2.2.2.1 val hs1
      refine ⟨hs0, ?_, ?_⟩
      · intro j hj k
        by_cases hlt : j.val < r
        · rw [dite_eq_left hlt]; exact htr1 j hlt k
        · rw [dite_eq_right hlt]; exact htr2 _
      · intro hIC j hj k
        by_cases hlt : j.val < r
        · rw [dite_eq_left hlt]; exact hlab1 hIC j hlt k
        · rw [dite_eq_right hlt]
          have heq : j = ⟨r, hr⟩ := Fin.ext (by dsimp only; omega)
          subst heq
          exact hlab2 hIC k
    · intro val hs0 hIC
      obtain ⟨val1, heq1, hs1⟩ := h1.2.2.2.2.2 val hs0 hIC
      have hI_eq : Finset.univ.filter (fun i : Fin n => val1 (I_w i) = true) =
          Finset.univ.filter (fun i : Fin n => val (I_w i) = true) := by
        ext i; simp [heq1 _ (hIw i)]
      have hC_eq : Finset.univ.filter (fun j : Fin n => val1 (C_w j) = true) =
          Finset.univ.filter (fun j : Fin n => val (C_w j) = true) := by
        ext j; simp [heq1 _ (hCw j)]
      obtain ⟨val2, heq2, hs2⟩ := h2.2.2.2.2.2 val1 hs1 (by rw [hI_eq, hC_eq]; exact hIC)
      exact ⟨val2, fun w hw => (heq2 w (lt_of_lt_of_le hw h1W)).trans (heq1 w hw), hs2⟩

private def buildShoreRaw {n m : Nat} (par : Fin (m + 1) → Fin (m + 1)) (home : Fin n → Fin (m + 1))
    (u : Fin (m + 1)) :
    CBuild × (Fin n → Fin n → Nat) × (Fin (widthVal par home u) → Nat × Nat × Nat) ×
      (∀ v : { v : Fin (m + 1) // par v = u ∧ v ≠ 0 }, Fin (widthVal par home v.1) → Nat × Nat × Nat) :=
  let I_w : Fin n → Nat := fun i => i.val
  let C_w : Fin n → Nat := fun j => n + j.val
  let b0 := CBuild.empty (2 * n)
  let allBits := (List.finRange n).map I_w ++ (List.finRange n).map C_w
  let (b1, totDP) := mkCountDP b0 allBits
  let b2 : CBuild := ⟨b1.W, b1.nots, totDP.getD (n + 1) 0 :: b1.assertT, b1.assertF, b1.c2s, b1.c3s⟩
  let (b3, viewM) := mkViewMat b2 n I_w n C_w
  let (b4, selfT) := mkEdgeEncoder b3 n (subRows par home u) (widthVal par home u) I_w C_w
  let chCard := Fintype.card { v : Fin (m + 1) // par v = u ∧ v ≠ 0 }
  let chEquiv : Fin chCard ≃ { v : Fin (m + 1) // par v = u ∧ v ≠ 0 } := (Fintype.equivFin _).symm
  let (b5, childFn) := mkChildEncoders par home u b4 I_w C_w chCard chEquiv chCard le_rfl
  let childT : ∀ v : { v : Fin (m + 1) // par v = u ∧ v ≠ 0 }, Fin (widthVal par home v.1) → Nat × Nat × Nat :=
    fun v k =>
      let j := chEquiv.symm v
      childFn j j.isLt ((congrArg (fun x => Fin (widthVal par home x.1)) (chEquiv.apply_symm_apply v).symm) ▸ k)
  (b5, viewM, selfT, childT)

private theorem buildShoreRaw_spec {n m : Nat} (hn : 1 ≤ n)
    (par : Fin (m + 1) → Fin (m + 1)) (home : Fin n → Fin (m + 1)) (u : Fin (m + 1)) :
    let res := buildShoreRaw par home u
    let b := res.1
    let viewM := res.2.1
    let selfT := res.2.2.1
    let childT := res.2.2.2
    b.WF ∧ 2 * n ≤ b.W ∧
    (∀ i j, viewM i j < b.W) ∧
    (∀ k, (selfT k).1 < b.W ∧ (selfT k).2.1 < b.W ∧ (selfT k).2.2 < b.W) ∧
    (∀ v k, (childT v k).1 < b.W ∧ (childT v k).2.1 < b.W ∧ (childT v k).2.2 < b.W) ∧
    b.csize ≤ (1200 + 1000 * Fintype.card { v : Fin (m + 1) // par v = u ∧ v ≠ 0 }) * (n + 1) ^ 3 ∧
    (∀ val, b.Sat val →
      let I := Finset.univ.filter (fun i : Fin n => val i.val = true)
      let C := Finset.univ.filter (fun j : Fin n => val (n + j.val) = true)
      I.card + C.card = n + 1 ∧
      (∀ i j, val (viewM i j) = decide (i ∈ I ∧ j ∈ C)) ∧
      (∀ k, val (selfT k).1 = (val (selfT k).2.1 || !val (selfT k).2.2) ∧
            (val (selfT k).2.1 = false ∨ val (selfT k).2.2 = true) ∧
            (tritVal (val (selfT k).2.1) (val (selfT k).2.2)).val =
              (labelIdx n (subRows par home u) I C / 3 ^ k.val) % 3) ∧
      (∀ v k, val (childT v k).1 = (val (childT v k).2.1 || !val (childT v k).2.2) ∧
            (val (childT v k).2.1 = false ∨ val (childT v k).2.2 = true) ∧
            (tritVal (val (childT v k).2.1) (val (childT v k).2.2)).val =
              (labelIdx n (subRows par home v.1) I C / 3 ^ k.val) % 3)) ∧
    (∀ I C : Finset (Fin n), I.card + C.card = n + 1 →
      ∃ val : Nat → Bool, b.Sat val ∧
        (∀ i : Fin n, val i.val = decide (i ∈ I)) ∧
        (∀ j : Fin n, val (n + j.val) = decide (j ∈ C))) := by
  dsimp only [buildShoreRaw]
  let I_w : Fin n → Nat := fun i => i.val
  let C_w : Fin n → Nat := fun j => n + j.val
  let b0 := CBuild.empty (2 * n)
  have hwf0 : b0.WF := by simp [b0, CBuild.empty, CBuild.WF]
  let allBits := (List.finRange n).map I_w ++ (List.finRange n).map C_w
  have hall_len : allBits.length = 2 * n := by simp [allBits]; omega
  have hall_lt : ∀ w ∈ allBits, w < b0.W := by
    intro w hw; simp only [allBits, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨i, _, rfl⟩ | ⟨j, _, rfl⟩ <;> dsimp only [b0, CBuild.empty, I_w, C_w] <;> omega
  set r1 := mkCountDP b0 allBits
  have h1 := mkCountDP_spec b0 hwf0 allBits hall_lt
  have h1len : r1.2.length = 2 * n + 1 := by rw [h1.1, hall_len]
  have h1W : 2 * n ≤ r1.1.W := h1.2.2.2.1
  have h1c : r1.1.csize ≤ 1 + 22 * (2 * n + 1) ^ 2 := by
    have ht := h1.2.2.1
    have hb0 : b0.csize = 0 := rfl
    rw [hall_len, hb0, zero_add] at ht
    exact ht
  have hdp_n1_lt : r1.2.getD (n + 1) 0 < r1.1.W := by
    have hlt : n + 1 < r1.2.length := by omega
    have hm : r1.2[n + 1] ∈ r1.2 := List.getElem_mem hlt
    have heq : r1.2.getD (n + 1) 0 = r1.2[n + 1] := by simp [List.getD, List.getElem?_eq_getElem hlt]
    rw [heq]; exact h1.2.1 _ hm
  set b2 : CBuild := ⟨r1.1.W, r1.1.nots, r1.2.getD (n + 1) 0 :: r1.1.assertT, r1.1.assertF, r1.1.c2s, r1.1.c3s⟩
  have hwf2 : b2.WF := by
    have hw := h1.2.2.2.2.1
    refine ⟨hw.1, ?_, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2⟩
    intro x hx; simp only [b2, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hdp_n1_lt
    · exact hw.2.1 x hx
  have hb2c : b2.csize = r1.1.csize + 1 := by dsimp only [b2, CBuild.csize]; simp only [List.length_cons]; omega
  have hall_cnt : ∀ val : Nat → Bool, (allBits.filter val).length =
      (Finset.univ.filter (fun i : Fin n => val i.val = true)).card +
      (Finset.univ.filter (fun j : Fin n => val (n + j.val) = true)).card := by
    intro val
    simp only [allBits, List.filter_append, List.length_append]
    have hA : (((List.finRange n).map I_w).filter val).length =
        (Finset.univ.filter (fun i : Fin n => val i.val = true)).card := by
      have := list_filter_finRange_card n (fun _ => true) I_w val
      simpa [I_w] using this
    have hB : (((List.finRange n).map C_w).filter val).length =
        (Finset.univ.filter (fun j : Fin n => val (n + j.val) = true)).card := by
      have := list_filter_finRange_card n (fun _ => true) C_w val
      simpa [C_w] using this
    rw [hA, hB]
  set r3 := mkViewMat b2 n I_w n C_w
  have h3 := mkViewMat_spec b2 hwf2 n I_w n C_w (fun i => by dsimp only [b2, I_w]; omega) (fun j => by dsimp only [b2, C_w]; omega)
  have h3W : r1.1.W ≤ r3.1.W := h3.2.2.1
  have h3c : r3.1.csize ≤ b2.csize + 6 * n * n := h3.2.1
  have hW_pow_u : widthVal par home u ≠ 0 → countVal n (subRows par home u).card (n - (subRows par home u).card) ≤ 3 ^ widthVal par home u := by
    intro hne
    by_cases hu0 : u = 0
    · exfalso; apply hne; simp [widthVal, hu0]
    · dsimp only [widthVal]; rw [ite_eq_right hu0]
      exact Nat.le_pow_clog (by omega : 1 < 3) _
  set r4 := mkEdgeEncoder r3.1 n (subRows par home u) (widthVal par home u) I_w C_w
  have h4 := mkEdgeEncoder_spec r3.1 h3.2.2.2.1 n hn (subRows par home u) (widthVal par home u)
    (widthVal_le par home u) hW_pow_u I_w C_w
    (fun i => by dsimp only [I_w]; omega) (fun j => by dsimp only [C_w]; omega)
  have h4W : r3.1.W ≤ r4.1.W := h4.2.2.1
  have h4c : r4.1.csize ≤ r3.1.csize + 1000 * (n + 1) ^ 3 := h4.2.2.2.1
  let chCard := Fintype.card { v : Fin (m + 1) // par v = u ∧ v ≠ 0 }
  let chEquiv : Fin chCard ≃ { v : Fin (m + 1) // par v = u ∧ v ≠ 0 } := (Fintype.equivFin _).symm
  set r5 := mkChildEncoders par home u r4.1 I_w C_w chCard chEquiv chCard le_rfl
  have h5 := mkChildEncoders_spec hn par home u r4.1 h4.2.1 I_w C_w
    (fun i => by dsimp only [I_w]; omega) (fun j => by dsimp only [C_w]; omega) chCard chEquiv chCard le_rfl
  have h5W : r4.1.W ≤ r5.1.W := h5.2.2.1
  have h5c : r5.1.csize ≤ r4.1.csize + chCard * (1000 * (n + 1) ^ 3) := h5.2.2.2.1
  have hcs_tot : r5.1.csize ≤ (1200 + 1000 * chCard) * (n + 1) ^ 3 := by
    have hbase : 1 + 22 * (2 * n + 1) ^ 2 + 1 + 6 * n * n ≤ 200 * (n + 1) ^ 3 := by nlinarith
    have hexp : (1200 + 1000 * chCard) * (n + 1) ^ 3 =
        200 * (n + 1) ^ 3 + 1000 * (n + 1) ^ 3 + chCard * (1000 * (n + 1) ^ 3) := by ring
    omega
  refine ⟨h5.2.1, by omega, ?_, ?_, ?_, hcs_tot, ?_, ?_⟩
  · intro i j; exact lt_of_lt_of_le (h3.1 i j) (le_trans h4W h5W)
  · intro k
    have := h4.1 k
    exact ⟨lt_of_lt_of_le this.1 h5W, lt_of_lt_of_le this.2.1 h5W, lt_of_lt_of_le this.2.2 h5W⟩
  · intro v k
    exact h5.1 (chEquiv.symm v) (chEquiv.symm v).isLt _
  · intro val hs5
    obtain ⟨hs4, hch_tr, hch_lab⟩ := h5.2.2.2.2.1 val hs5
    obtain ⟨hs3, hs_tr, hs_lab⟩ := h4.2.2.2.2.1 val hs4
    obtain ⟨hs2, hvw⟩ := h3.2.2.2.2.1 val hs3
    have hs1 : r1.1.Sat val := ⟨hs2.1, fun x hx => hs2.2.1 x (List.mem_cons_of_mem _ hx), hs2.2.2.1, hs2.2.2.2.1, hs2.2.2.2.2⟩
    obtain ⟨_, hdp⟩ := h1.2.2.2.2.2.1 val hs1
    have hdp_true : val (r1.2.getD (n + 1) 0) = true := hs2.2.1 _ (List.mem_cons_self ..)
    have hdp_eq := hdp (n + 1) (by rw [hall_len]; omega)
    rw [hdp_true, hall_cnt val] at hdp_eq
    have hIC : (Finset.univ.filter (fun i : Fin n => val i.val = true)).card +
        (Finset.univ.filter (fun j : Fin n => val (n + j.val) = true)).card = n + 1 :=
      of_decide_eq_true hdp_eq.symm
    refine ⟨hIC, ?_, ?_, ?_⟩
    · intro i j
      rw [hvw i j]
      dsimp only [I_w, C_w]
      cases hi : val i.val <;> cases hj : val (n + j.val) <;> simp [hi, hj]
    · intro k
      exact ⟨(hs_tr k).1, (hs_tr k).2, hs_lab hIC k⟩
    · intro v k
      have h1' := hch_tr (chEquiv.symm v) (chEquiv.symm v).isLt
        ((congrArg (fun (x : { w : Fin (m + 1) // par w = u ∧ w ≠ 0 }) => Fin (widthVal par home x.1)) (chEquiv.apply_symm_apply v).symm) ▸ k)
      have h2' := hch_lab hIC (chEquiv.symm v) (chEquiv.symm v).isLt
        ((congrArg (fun (x : { w : Fin (m + 1) // par w = u ∧ w ≠ 0 }) => Fin (widthVal par home x.1)) (chEquiv.apply_symm_apply v).symm) ▸ k)
      have hcast : ∀ (v1 v2 : { w : Fin (m + 1) // par w = u ∧ w ≠ 0 }) (heq : v1 = v2)
          (k0 : Fin (widthVal par home v2.1)),
          (labelIdx n (subRows par home v1.1)
            (Finset.univ.filter (fun i : Fin n => val i.val = true))
            (Finset.univ.filter (fun j : Fin n => val (n + j.val) = true)) /
            3 ^ ((congrArg (fun (x : { w : Fin (m + 1) // par w = u ∧ w ≠ 0 }) => Fin (widthVal par home x.1)) heq.symm) ▸ k0).val) % 3 =
          (labelIdx n (subRows par home v2.1)
            (Finset.univ.filter (fun i : Fin n => val i.val = true))
            (Finset.univ.filter (fun j : Fin n => val (n + j.val) = true)) / 3 ^ k0.val) % 3 := by
        rintro v1 _ rfl k0; rfl
      refine ⟨h1'.1, h1'.2, ?_⟩
      exact h2'.trans (hcast (chEquiv (chEquiv.symm v)) v (chEquiv.apply_symm_apply v) k)
  · intro I C hIC
    let val0 : Nat → Bool := fun w =>
      if h1 : w < n then decide (⟨w, h1⟩ ∈ I)
      else if h2 : w < 2 * n then decide (⟨w - n, by omega⟩ ∈ C)
      else false
    have hsat0 : b0.Sat val0 := by simp [b0, CBuild.empty, CBuild.Sat]
    have hval0_I : ∀ i : Fin n, val0 i.val = decide (i ∈ I) := by
      intro i; dsimp only [val0]; rw [dite_eq_left i.isLt]
    have hval0_C : ∀ j : Fin n, val0 (n + j.val) = decide (j ∈ C) := by
      intro j; dsimp only [val0]
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      have heq : (⟨n + j.val - n, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
      rw [heq]
    obtain ⟨val1, heq1, hs1⟩ := h1.2.2.2.2.2.2 val0 hsat0
    have hI1 : Finset.univ.filter (fun i : Fin n => val1 i.val = true) = I := by
      ext i; simp [heq1 i.val (by dsimp only [b0, CBuild.empty]; omega), hval0_I i]
    have hC1 : Finset.univ.filter (fun j : Fin n => val1 (n + j.val) = true) = C := by
      ext j; simp [heq1 (n + j.val) (by dsimp only [b0, CBuild.empty]; omega), hval0_C j]
    have hs2 : b2.Sat val1 := by
      refine ⟨hs1.1, ?_, hs1.2.2.1, hs1.2.2.2.1, hs1.2.2.2.2⟩
      intro x hx; simp only [b2, List.mem_cons] at hx
      rcases hx with rfl | hx
      · have hdp := (h1.2.2.2.2.2.1 val1 hs1).2 (n + 1) (by rw [hall_len]; omega)
        rw [hdp, hall_cnt val1, hI1, hC1, hIC]; simp
      · exact hs1.2.1 x hx
    obtain ⟨val3, heq3, hs3⟩ := h3.2.2.2.2.2 val1 hs2
    have hb2W : b2.W = r1.1.W := rfl
    have hI3 : Finset.univ.filter (fun i : Fin n => val3 (I_w i) = true) = I := by
      ext i; simp [I_w, heq3 i.val (by rw [hb2W]; omega), heq1 i.val (by dsimp only [b0, CBuild.empty]; omega), hval0_I i]
    have hC3 : Finset.univ.filter (fun j : Fin n => val3 (C_w j) = true) = C := by
      ext j; simp [C_w, heq3 (n + j.val) (by rw [hb2W]; omega), heq1 (n + j.val) (by dsimp only [b0, CBuild.empty]; omega), hval0_C j]
    obtain ⟨val4, heq4, hs4⟩ := h4.2.2.2.2.2 val3 hs3 (by rw [hI3, hC3]; exact hIC)
    have hI4 : Finset.univ.filter (fun i : Fin n => val4 (I_w i) = true) = I := by
      ext i; simp [I_w, heq4 i.val (by omega), heq3 i.val (by rw [hb2W]; omega), heq1 i.val (by dsimp only [b0, CBuild.empty]; omega), hval0_I i]
    have hC4 : Finset.univ.filter (fun j : Fin n => val4 (C_w j) = true) = C := by
      ext j; simp [C_w, heq4 (n + j.val) (by omega), heq3 (n + j.val) (by rw [hb2W]; omega), heq1 (n + j.val) (by dsimp only [b0, CBuild.empty]; omega), hval0_C j]
    obtain ⟨val5, heq5, hs5⟩ := h5.2.2.2.2.2 val4 hs4 (by rw [hI4, hC4]; exact hIC)
    refine ⟨val5, hs5, ?_, ?_⟩
    · intro i
      rw [heq5 i.val (by omega), heq4 i.val (by omega), heq3 i.val (by rw [hb2W]; omega),
        heq1 i.val (by dsimp only [b0, CBuild.empty]; omega), hval0_I i]
    · intro j
      rw [heq5 (n + j.val) (by omega), heq4 (n + j.val) (by omega), heq3 (n + j.val) (by rw [hb2W]; omega),
        heq1 (n + j.val) (by dsimp only [b0, CBuild.empty]; omega), hval0_C j]

private def mkShoreSpec {n m : Nat} (hn : 1 ≤ n)
    (par : Fin (m + 1) → Fin (m + 1)) (home : Fin n → Fin (m + 1)) (u : Fin (m + 1)) :
    ShoreSpec par home (widthVal par home) u :=
  let res := buildShoreRaw par home u
  let hsp := buildShoreRaw_spec hn par home u
  let b := res.1
  let hwf := hsp.1
  { W := b.W
    nots := b.nots.pmap (fun p hp => (⟨p.1, (hwf.1 p hp).1⟩, ⟨p.2, (hwf.1 p hp).2⟩)) (fun _ h => h)
    assertT := b.assertT.pmap (fun x hx => ⟨x, hwf.2.1 x hx⟩) (fun _ h => h)
    assertF := b.assertF.pmap (fun x hx => ⟨x, hwf.2.2.1 x hx⟩) (fun _ h => h)
    c2s := b.c2s.pmap (fun p hp => (⟨p.1, (hwf.2.2.2.1 p hp).1⟩, ⟨p.2, (hwf.2.2.2.1 p hp).2⟩)) (fun _ h => h)
    c3s := b.c3s.pmap (fun t ht => (⟨t.1, (hwf.2.2.2.2 t ht).1⟩, ⟨t.2.1, (hwf.2.2.2.2 t ht).2.1⟩, ⟨t.2.2, (hwf.2.2.2.2 t ht).2.2⟩)) (fun _ h => h)
    viewW := fun i j => ⟨res.2.1 i.1 j, hsp.2.2.1 i.1 j⟩
    selfT := fun k => (⟨(res.2.2.1 k).1, (hsp.2.2.2.1 k).1⟩, ⟨(res.2.2.1 k).2.1, (hsp.2.2.2.1 k).2.1⟩, ⟨(res.2.2.1 k).2.2, (hsp.2.2.2.1 k).2.2⟩)
    childT := fun v k => (⟨(res.2.2.2 v k).1, (hsp.2.2.2.2.1 v k).1⟩, ⟨(res.2.2.2 v k).2.1, (hsp.2.2.2.2.1 v k).2.1⟩, ⟨(res.2.2.2 v k).2.2, (hsp.2.2.2.2.1 v k).2.2⟩) }

private theorem mkShoreSpec_sat_iff {n m : Nat} (hn : 1 ≤ n)
    (par : Fin (m + 1) → Fin (m + 1)) (home : Fin n → Fin (m + 1)) (u : Fin (m + 1))
    (val : Fin (mkShoreSpec hn par home u).W → Bool) :
    ((∀ i : Fin (mkShoreSpec hn par home u).nots.length, val ((mkShoreSpec hn par home u).nots.get i).2 = !val ((mkShoreSpec hn par home u).nots.get i).1) ∧
     (∀ i : Fin (mkShoreSpec hn par home u).assertT.length, val ((mkShoreSpec hn par home u).assertT.get i) = true) ∧
     (∀ i : Fin (mkShoreSpec hn par home u).assertF.length, val ((mkShoreSpec hn par home u).assertF.get i) = false) ∧
     (∀ i : Fin (mkShoreSpec hn par home u).c2s.length, val ((mkShoreSpec hn par home u).c2s.get i).1 = true ∨ val ((mkShoreSpec hn par home u).c2s.get i).2 = true) ∧
     (∀ i : Fin (mkShoreSpec hn par home u).c3s.length, val ((mkShoreSpec hn par home u).c3s.get i).1 = true ∨ val ((mkShoreSpec hn par home u).c3s.get i).2.1 = true ∨ val ((mkShoreSpec hn par home u).c3s.get i).2.2 = true)) ↔
    (buildShoreRaw par home u).1.Sat (fun w => if h : w < (buildShoreRaw par home u).1.W then val ⟨w, h⟩ else false) := by
  set b := (buildShoreRaw par home u).1
  set hwf := (buildShoreRaw_spec hn par home u).1
  let vN : Nat → Bool := fun w => if h : w < b.W then val ⟨w, h⟩ else false
  have hvN : ∀ (w : Nat) (h : w < b.W), vN w = val ⟨w, h⟩ := fun w h => dite_eq_left h
  have hpmap : ∀ {α β : Type} {P : α → Prop} (f : ∀ a, P a → β) (l : List α) (hl : ∀ a ∈ l, P a) (Q : β → Prop),
      (∀ i : Fin (l.pmap f hl).length, Q ((l.pmap f hl).get i)) ↔ (∀ a (ha : a ∈ l), Q (f a (hl a ha))) := by
    intro α β P f l hl Q
    constructor
    · intro h a ha
      have hmem : f a (hl a ha) ∈ l.pmap f hl := List.mem_pmap.mpr ⟨a, ha, rfl⟩
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
      rw [← hi]; exact h i
    · intro h i
      have hmem : (l.pmap f hl).get i ∈ l.pmap f hl := List.get_mem _ _
      obtain ⟨a, ha, heq⟩ := List.mem_pmap.mp hmem
      rw [← heq]; exact h a ha
  dsimp only [mkShoreSpec, CBuild.Sat]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · refine (hpmap _ _ _ (fun p : Fin b.W × Fin b.W => val p.2 = !val p.1)).trans (forall₂_congr fun p hp => ?_)
    dsimp only; rw [dite_eq_left (hwf.1 p hp).1, dite_eq_left (hwf.1 p hp).2]
  · refine (hpmap _ _ _ (fun x : Fin b.W => val x = true)).trans (forall₂_congr fun x hx => ?_)
    rw [dite_eq_left (hwf.2.1 x hx)]
  · refine (hpmap _ _ _ (fun x : Fin b.W => val x = false)).trans (forall₂_congr fun x hx => ?_)
    rw [dite_eq_left (hwf.2.2.1 x hx)]
  · refine (hpmap _ _ _ (fun p : Fin b.W × Fin b.W => val p.1 = true ∨ val p.2 = true)).trans (forall₂_congr fun p hp => ?_)
    dsimp only; rw [dite_eq_left (hwf.2.2.2.1 p hp).1, dite_eq_left (hwf.2.2.2.1 p hp).2]
  · refine (hpmap _ _ _ (fun t : Fin b.W × Fin b.W × Fin b.W => val t.1 = true ∨ val t.2.1 = true ∨ val t.2.2 = true)).trans (forall₂_congr fun t ht => ?_)
    dsimp only; rw [dite_eq_left (hwf.2.2.2.2 t ht).1, dite_eq_left (hwf.2.2.2.2 t ht).2.1, dite_eq_left (hwf.2.2.2.2 t ht).2.2]

private theorem eq_of_trit_digits {W a b : Nat} (ha : a < 3 ^ W) (hb : b < 3 ^ W)
    (h : ∀ k : Fin W, (a / 3 ^ k.val) % 3 = (b / 3 ^ k.val) % 3) : a = b := by
  rw [← tritVecVal_of_nat W a ha, ← tritVecVal_of_nat W b hb]
  unfold tritVecVal
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tritNat_nat, tritNat_nat, h k]

end

end PEqualNP.Outside.L_pcx_505

theorem PEqualNP.Outside.L_pcx_505 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∃ K : Nat, ∀ n m : Nat, 1 ≤ n →
  let J := Fin (m+1)
  ∀ (par : J → J) (home : Fin n → J), par 0 = 0 → (∀ u, u ≠ 0 → par u < u) →
    let rows := fun u : J => (Finset.univ.filter
      (fun i : Fin n => ∃ d : Nat, (par^[d]) (home i) = u)).card
    let count := fun a b : Nat => (if 0 < a then 1 else 0) + (if 0 < b then 1 else 0) +
      (Finset.univ : Finset (Fin a)).sum (fun i =>
        (Finset.univ : Finset (Fin b)).sum (fun j => n.choose (i.val+j.val+1)))
    let width := fun u : J => if u = 0 then 0 else Nat.clog 3 (count (rows u) (n-rows u))
    ∃ (N : Nat) (G : SimpleGraph (Fin N)) (place : Fin N → J ⊕ J)
      (port view : (Fin n × Fin n) ↪ Fin N) (fixed : Fin N → Option (Fin 3)),
      let deg := fun v : Fin N => (Finset.univ.filter (fun w => G.Adj v w)).card
      let proper := fun c : Fin N → Fin 3 => ∀ v w, G.Adj v w → c v ≠ c w
      let near := fun (a b : J ⊕ J) =>
        (∃ u, a = Sum.inl u ∧ b = Sum.inl u) ∨
        ∃ u v, (u = v ∨ u = par v) ∧
          ((a = Sum.inl u ∧ b = Sum.inr v) ∨ (b = Sum.inl u ∧ a = Sum.inr v))
      N ≤ K*(m+1)*(n+1)^3 ∧ (∀ v, deg v ≤ 4) ∧ (∃ c, proper c) ∧
      (∀ v w, G.Adj v w → near (place v) (place w)) ∧
      (∀ u : J, (Finset.univ.filter (fun v => place v = Sum.inr u)).card = width u) ∧
      (∀ v u, place v = Sum.inr u → deg v = 4) ∧ (∀ e e', port e ≠ view e') ∧
      (∀ e, place (port e) = Sum.inl (home e.1) ∧ place (view e) = Sum.inl (home e.1) ∧
        deg (port e) = 1 ∧ fixed (port e) = none) ∧
      (∀ v a, fixed v = some a → deg v = 1 ∧ a ≠ 0) ∧
      (∀ c, proper c → (∀ v a, fixed v = some a → c v = a) → ∀ e, c (view e) ≠ 2) ∧
      ∀ x z : Fin n × Fin n → Bool,
        (∃ c, proper c ∧ (∀ v a, fixed v = some a → c v = a) ∧
          (∀ e, x e = false → c (port e) = 1) ∧
          ∀ e, c (view e) = (if z e then 1 else 0)) ↔
        ((∀ e, z e = true → x e = true) ∧
          ∃ I C : Finset (Fin n), I.card + C.card = n+1 ∧
            ∀ i j, z (i,j) = true ↔ i ∈ I ∧ j ∈ C)) := by
  classical
  refine ⟨60000, fun n m hn par home hpar0 hpar_lt => ?_⟩
  let J := Fin (m + 1)
  have hrows_eq : ∀ u : J,
      (@Finset.filter (Fin n) (fun i => ∃ d : Nat, (par^[d]) (home i) = u) (fun _ => Classical.propDecidable _) Finset.univ).card =
      (PEqualNP.Outside.L_pcx_505.subRows par home u).card := by
    intro u; congr 1
  have hwidth_eq : ∀ u : J,
      (if u = 0 then 0 else Nat.clog 3 (PEqualNP.Outside.L_pcx_505.countVal n
        (@Finset.filter (Fin n) (fun i => ∃ d : Nat, (par^[d]) (home i) = u) (fun _ => Classical.propDecidable _) Finset.univ).card
        (n - (@Finset.filter (Fin n) (fun i => ∃ d : Nat, (par^[d]) (home i) = u) (fun _ => Classical.propDecidable _) Finset.univ).card))) =
      PEqualNP.Outside.L_pcx_505.widthVal par home u := by
    intro u; dsimp only [PEqualNP.Outside.L_pcx_505.widthVal]; rw [hrows_eq u]
  have hw0 : PEqualNP.Outside.L_pcx_505.widthVal par home 0 = 0 := by
    simp [PEqualNP.Outside.L_pcx_505.widthVal]
  let specs := PEqualNP.Outside.L_pcx_505.mkShoreSpec hn par home
  let V := PEqualNP.Outside.L_pcx_505.Vert specs
  let N := Fintype.card V
  let eV : V ≃ Fin N := Fintype.equivFin V
  let GV := PEqualNP.Outside.L_pcx_505.graphV hw0 specs
  let G : SimpleGraph (Fin N) :=
    { Adj := fun a b => GV.Adj (eV.symm a) (eV.symm b)
      symm := ⟨fun a b h => GV.symm.symm _ _ h⟩
      loopless := ⟨fun a => GV.loopless.irrefl (eV.symm a)⟩ }
  let place : Fin N → J ⊕ J := fun a => PEqualNP.Outside.L_pcx_505.placeV (eV.symm a)
  let fixed : Fin N → Option (Fin 3) := fun a => PEqualNP.Outside.L_pcx_505.fixedV (eV.symm a)
  let port : (Fin n × Fin n) ↪ Fin N :=
    ⟨fun e => eV (PEqualNP.Outside.L_pcx_505.portV e), by
      have hinj : ∀ {u1 u2 : J} (x1 : { i : Fin n // home i = u1 }) (j1 : Fin n)
          (x2 : { i : Fin n // home i = u2 }) (j2 : Fin n),
          PEqualNP.Outside.L_pcx_505.Vert.shore (specs := specs) u1 (.port x1 j1) =
          PEqualNP.Outside.L_pcx_505.Vert.shore (specs := specs) u2 (.port x2 j2) →
          x1.1 = x2.1 ∧ j1 = j2 := by
        intro u1 u2 x1 j1 x2 j2 h; cases h; exact ⟨rfl, rfl⟩
      intro e1 e2 h
      have hsub := hinj ⟨e1.1, rfl⟩ e1.2 ⟨e2.1, rfl⟩ e2.2 (eV.injective h)
      exact Prod.ext hsub.1 hsub.2⟩
  let view : (Fin n × Fin n) ↪ Fin N :=
    ⟨fun e => eV (PEqualNP.Outside.L_pcx_505.viewV e), by
      have hinj : ∀ {u1 u2 : J} (x1 : { i : Fin n // home i = u1 }) (j1 : Fin n)
          (x2 : { i : Fin n // home i = u2 }) (j2 : Fin n),
          PEqualNP.Outside.L_pcx_505.Vert.shore (specs := specs) u1 (.term (.vw x1 j1)) =
          PEqualNP.Outside.L_pcx_505.Vert.shore (specs := specs) u2 (.term (.vw x2 j2)) →
          x1.1 = x2.1 ∧ j1 = j2 := by
        intro u1 u2 x1 j1 x2 j2 h; cases h; exact ⟨rfl, rfl⟩
      intro e1 e2 h
      have hsub := hinj ⟨e1.1, rfl⟩ e1.2 ⟨e2.1, rfl⟩ e2.2 (eV.injective h)
      exact Prod.ext hsub.1 hsub.2⟩
  have hport : ∀ e, port e = eV (PEqualNP.Outside.L_pcx_505.portV e) := fun _ => rfl
  have hview : ∀ e, view e = eV (PEqualNP.Outside.L_pcx_505.viewV e) := fun _ => rfl
  have hdeg_eq : ∀ a : Fin N,
      (@Finset.filter (Fin N) (fun b => G.Adj a b) (fun _ => Classical.propDecidable _) Finset.univ).card =
      (Finset.univ.filter (fun w => GV.Adj (eV.symm a) w)).card := by
    intro a
    refine Finset.card_bij (fun b _ => eV.symm b) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact hb
    · intro b1 _ b2 _ h; exact eV.symm.injective h
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨eV w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [G] using hw⟩, eV.symm_apply_apply w⟩
  have hN_le : N ≤ 60000 * (m + 1) * (n + 1) ^ 3 := by
    have hV : N ≤ 25 * (Finset.univ : Finset J).sum (fun u =>
        (specs u).nots.length + (specs u).assertT.length + (specs u).assertF.length +
        (specs u).c2s.length + (specs u).c3s.length) +
      5 * n * n + 35 * (Finset.univ : Finset J).sum (PEqualNP.Outside.L_pcx_505.widthVal par home) :=
      PEqualNP.Outside.L_pcx_505.card_Vert_le specs
    have hcs_sum : (Finset.univ : Finset J).sum (fun u =>
        (specs u).nots.length + (specs u).assertT.length + (specs u).assertF.length +
        (specs u).c2s.length + (specs u).c3s.length) ≤ 2200 * (m + 1) * (n + 1) ^ 3 := by
      have hterm : ∀ u : J,
          (specs u).nots.length + (specs u).assertT.length + (specs u).assertF.length +
          (specs u).c2s.length + (specs u).c3s.length ≤
          (1200 + 1000 * Fintype.card { v : J // par v = u ∧ v ≠ 0 }) * (n + 1) ^ 3 := by
        intro u
        have hlen : (specs u).nots.length + (specs u).assertT.length + (specs u).assertF.length +
            (specs u).c2s.length + (specs u).c3s.length = (PEqualNP.Outside.L_pcx_505.buildShoreRaw par home u).1.csize := by
          simp [specs, PEqualNP.Outside.L_pcx_505.mkShoreSpec, PEqualNP.Outside.L_pcx_505.CBuild.csize]
        rw [hlen]
        exact (PEqualNP.Outside.L_pcx_505.buildShoreRaw_spec hn par home u).2.2.2.2.2.1
      calc (Finset.univ : Finset J).sum (fun u =>
              (specs u).nots.length + (specs u).assertT.length + (specs u).assertF.length +
              (specs u).c2s.length + (specs u).c3s.length)
          ≤ (Finset.univ : Finset J).sum (fun u =>
              (1200 + 1000 * Fintype.card { v : J // par v = u ∧ v ≠ 0 }) * (n + 1) ^ 3) :=
            Finset.sum_le_sum fun u _ => hterm u
        _ = (1200 * (m + 1) + 1000 * (Finset.univ : Finset J).sum (fun u => Fintype.card { v : J // par v = u ∧ v ≠ 0 })) * (n + 1) ^ 3 := by
            rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
            simp [J]; ring
        _ ≤ (1200 * (m + 1) + 1000 * (m + 1)) * (n + 1) ^ 3 := by
            have hch_card : (Finset.univ : Finset J).sum (fun u => Fintype.card { v : J // par v = u ∧ v ≠ 0 }) ≤ m + 1 := by
              rw [← Fintype.card_sigma]
              have hle : Fintype.card (Σ u : J, { v : J // par v = u ∧ v ≠ 0 }) ≤ Fintype.card J :=
                Fintype.card_le_of_injective (fun x => x.2.1) (fun a b h => by
                  rcases a with ⟨u1, ⟨v1, hp1, _⟩⟩; rcases b with ⟨u2, ⟨v2, hp2, _⟩⟩
                  dsimp only at h; subst h
                  have hu : u1 = u2 := hp1.symm.trans hp2
                  subst hu; rfl)
              simpa [J] using hle
            exact Nat.mul_le_mul_right _ (by omega)
        _ = 2200 * (m + 1) * (n + 1) ^ 3 := by ring
    have hwidth_sum : (Finset.univ : Finset J).sum (PEqualNP.Outside.L_pcx_505.widthVal par home) ≤ (m + 1) * (n + 2) := by
      calc (Finset.univ : Finset J).sum (PEqualNP.Outside.L_pcx_505.widthVal par home)
          ≤ (Finset.univ : Finset J).sum (fun _ => n + 2) :=
            Finset.sum_le_sum fun u _ => PEqualNP.Outside.L_pcx_505.widthVal_le par home u
        _ = (m + 1) * (n + 2) := by simp [J]
    have hsmall : 5 * n * n + 35 * ((m + 1) * (n + 2)) ≤ 5000 * (m + 1) * (n + 1) ^ 3 := by
      have h1 : n * n ≤ (m + 1) * (n + 1) ^ 3 := by nlinarith
      have h2 : (m + 1) * (n + 2) ≤ 2 * (m + 1) * (n + 1) ^ 3 := by nlinarith
      nlinarith
    have hbig : 25 * (2200 * (m + 1) * (n + 1) ^ 3) + 5000 * (m + 1) * (n + 1) ^ 3 = 60000 * (m + 1) * (n + 1) ^ 3 := by ring
    omega
  have hiff : ∀ x z : Fin n × Fin n → Bool,
      (∃ c : Fin N → Fin 3, (∀ v w, G.Adj v w → c v ≠ c w) ∧
        (∀ v a, fixed v = some a → c v = a) ∧
        (∀ e, x e = false → c (port e) = 1) ∧
        ∀ e, c (view e) = (if z e then 1 else 0)) ↔
      ((∀ e, z e = true → x e = true) ∧
        ∃ I C : Finset (Fin n), I.card + C.card = n + 1 ∧
          ∀ i j, z (i, j) = true ↔ i ∈ I ∧ j ∈ C) := by
    intro x z
    have htrit_self : ∀ u (val : Fin (specs u).W → Bool),
        (∀ i : Fin (specs u).nots.length, val ((specs u).nots.get i).2 = !val ((specs u).nots.get i).1) →
        (∀ i : Fin (specs u).assertT.length, val ((specs u).assertT.get i) = true) →
        (∀ i : Fin (specs u).assertF.length, val ((specs u).assertF.get i) = false) →
        (∀ i : Fin (specs u).c2s.length, val ((specs u).c2s.get i).1 = true ∨ val ((specs u).c2s.get i).2 = true) →
        (∀ i : Fin (specs u).c3s.length, val ((specs u).c3s.get i).1 = true ∨ val ((specs u).c3s.get i).2.1 = true ∨ val ((specs u).c3s.get i).2.2 = true) →
        (∀ k, val ((specs u).selfT k).1 = (val ((specs u).selfT k).2.1 || !val ((specs u).selfT k).2.2) ∧
              (val ((specs u).selfT k).2.1 = false ∨ val ((specs u).selfT k).2.2 = true)) ∧
        (∀ v k, val ((specs u).childT v k).1 = (val ((specs u).childT v k).2.1 || !val ((specs u).childT v k).2.2) ∧
              (val ((specs u).childT v k).2.1 = false ∨ val ((specs u).childT v k).2.2 = true)) := by
      intro u val h1 h2 h3 h4 h5
      have hsat := (PEqualNP.Outside.L_pcx_505.mkShoreSpec_sat_iff hn par home u val).mp ⟨h1, h2, h3, h4, h5⟩
      have hsp := PEqualNP.Outside.L_pcx_505.buildShoreRaw_spec hn par home u
      obtain ⟨_, _, hsT, hchT⟩ := hsp.2.2.2.2.2.2.1 _ hsat
      refine ⟨fun k => ?_, fun v k => ?_⟩
      · have hk := hsT k
        simp only [dite_eq_left (hsp.2.2.2.1 k).1, dite_eq_left (hsp.2.2.2.1 k).2.1, dite_eq_left (hsp.2.2.2.1 k).2.2] at hk
        exact ⟨hk.1, hk.2.1⟩
      · have hk := hchT v k
        simp only [dite_eq_left (hsp.2.2.2.2.1 v k).1, dite_eq_left (hsp.2.2.2.2.1 v k).2.1, dite_eq_left (hsp.2.2.2.2.1 v k).2.2] at hk
        exact ⟨hk.1, hk.2.1⟩
    have hV_iff : (∃ c : Fin N → Fin 3, (∀ v w, G.Adj v w → c v ≠ c w) ∧
        (∀ v a, fixed v = some a → c v = a) ∧
        (∀ e, x e = false → c (port e) = 1) ∧
        ∀ e, c (view e) = (if z e then 1 else 0)) ↔
        (∃ c : V → Fin 3, (∀ v w, GV.Adj v w → c v ≠ c w) ∧
          (∀ v a, PEqualNP.Outside.L_pcx_505.fixedV v = some a → c v = a) ∧
          (∀ e, x e = false → c (PEqualNP.Outside.L_pcx_505.portV e) = 1) ∧
          ∀ e, c (PEqualNP.Outside.L_pcx_505.viewV e) = (if z e then 1 else 0)) := by
      constructor
      · rintro ⟨c, h1, h2, h3, h4⟩
        refine ⟨fun v => c (eV v), ?_, ?_, h3, h4⟩
        · intro v w hadj; exact h1 (eV v) (eV w) (by simpa [G] using hadj)
        · intro v a hf; exact h2 (eV v) a (by simpa [fixed] using hf)
      · rintro ⟨c, h1, h2, h3, h4⟩
        refine ⟨fun a => c (eV.symm a), ?_, ?_, ?_, ?_⟩
        · intro a b hadj; exact h1 (eV.symm a) (eV.symm b) hadj
        · intro a v hf; exact h2 (eV.symm a) v hf
        · intro e hxe; rw [hport]; dsimp only; rw [eV.symm_apply_apply]; exact h3 e hxe
        · intro e; rw [hview]; dsimp only; rw [eV.symm_apply_apply]; exact h4 e
    rw [hV_iff, PEqualNP.Outside.L_pcx_505.shore_trits_self_sound hw0 specs htrit_self x z]
    refine and_congr Iff.rfl ?_
    constructor
    · rintro ⟨vals, hsat, hvw, hcut_eq⟩
      let valN : J → Nat → Bool := fun u w =>
        if h : w < (PEqualNP.Outside.L_pcx_505.buildShoreRaw par home u).1.W then vals u ⟨w, h⟩ else false
      let I_u : J → Finset (Fin n) := fun u => Finset.univ.filter (fun i : Fin n => valN u i.val = true)
      let C_u : J → Finset (Fin n) := fun u => Finset.univ.filter (fun j : Fin n => valN u (n + j.val) = true)
      have hraw_sat : ∀ u, (PEqualNP.Outside.L_pcx_505.buildShoreRaw par home u).1.Sat (valN u) := fun u =>
        (PEqualNP.Outside.L_pcx_505.mkShoreSpec_sat_iff hn par home u (vals u)).mp
          ⟨(hsat u).1, (hsat u).2.1, (hsat u).2.2.1, (hsat u).2.2.2.1, (hsat u).2.2.2.2.1⟩
      have hIC_u : ∀ u, (I_u u).card + (C_u u).card = n + 1 := fun u =>
        ((PEqualNP.Outside.L_pcx_505.buildShoreRaw_spec hn par home u).2.2.2.2.2.2.1 (valN u) (hraw_sat u)).1
      have hvw_u : ∀ i j, z (i, j) = true ↔ i ∈ I_u (home i) ∧ j ∈ C_u (home i) := by
        intro i j
        have hsp := PEqualNP.Outside.L_pcx_505.buildShoreRaw_spec hn par home (home i)
        have h1 := ((hsp.2.2.2.2.2.2.1 (valN (home i)) (hraw_sat (home i))).2.1 i j)
        have h2 := hvw i j
        dsimp only [valN] at h1
        rw [dite_eq_left (hsp.2.2.1 i j)] at h1
        change vals (home i) ((specs (home i)).viewW ⟨i, rfl⟩ j) = _ at h1
        rw [h2] at h1
        rw [h1]
        exact decide_eq_true_iff
      have hedge : ∀ v : J, v ≠ 0 →
          PEqualNP.Outside.L_pcx_505.labelIdx n (PEqualNP.Outside.L_pcx_505.subRows par home v) (I_u v) (C_u v) =
          PEqualNP.Outside.L_pcx_505.labelIdx n (PEqualNP.Outside.L_pcx_505.subRows par home v) (I_u (par v)) (C_u (par v)) := by
        intro v hv
        have hpow : PEqualNP.Outside.L_pcx_505.countVal n (PEqualNP.Outside.L_pcx_505.subRows par home v).card
            (n - (PEqualNP.Outside.L_pcx_505.subRows par home v).card) ≤
            3 ^ PEqualNP.Outside.L_pcx_505.widthVal par home v := by
          dsimp only [PEqualNP.Outside.L_pcx_505.widthVal]; rw [ite_eq_right hv]
          exact Nat.le_pow_clog (by omega : 1 < 3) _
        have hlt1 := lt_of_lt_of_le (PEqualNP.Outside.L_pcx_505.labelIdx_lt _ (I_u v) (C_u v) (hIC_u v)) hpow
        have hlt2 := lt_of_lt_of_le (PEqualNP.Outside.L_pcx_505.labelIdx_lt _ (I_u (par v)) (C_u (par v)) (hIC_u (par v))) hpow
        refine PEqualNP.Outside.L_pcx_505.eq_of_trit_digits hlt1 hlt2 fun k => ?_
        have hsp_v := PEqualNP.Outside.L_pcx_505.buildShoreRaw_spec hn par home v
        have hsp_p := PEqualNP.Outside.L_pcx_505.buildShoreRaw_spec hn par home (par v)
        have h1 := ((hsp_v.2.2.2.2.2.2.1 (valN v) (hraw_sat v)).2.2.1 k).2.2
        have h2 := ((hsp_p.2.2.2.2.2.2.1 (valN (par v)) (hraw_sat (par v))).2.2.2 ⟨v, rfl, hv⟩ k).2.2
        have h3 := congrArg Fin.val (hcut_eq v hv k)
        dsimp only [valN] at h1 h2
        rw [dite_eq_left (hsp_v.2.2.2.1 k).2.1, dite_eq_left (hsp_v.2.2.2.1 k).2.2] at h1
        rw [dite_eq_left (hsp_p.2.2.2.2.1 ⟨v, rfl, hv⟩ k).2.1, dite_eq_left (hsp_p.2.2.2.2.1 ⟨v, rfl, hv⟩ k).2.2] at h2
        rw [← h1, ← h2]
        exact h3
      obtain ⟨I, C, hIC, hmatch⟩ := PEqualNP.Outside.L_pcx_505.splice_tree par home hpar0 hpar_lt I_u C_u hIC_u hedge
      exact ⟨I, C, hIC, fun i j => (hvw_u i j).trans (hmatch i j).symm⟩
    · rintro ⟨I, C, hIC, hzIC⟩
      have hex_u : ∀ u : J, ∃ val : Nat → Bool,
          (PEqualNP.Outside.L_pcx_505.buildShoreRaw par home u).1.Sat val ∧
          (∀ i : Fin n, val i.val = decide (i ∈ I)) ∧
          (∀ j : Fin n, val (n + j.val) = decide (j ∈ C)) := fun u =>
        (PEqualNP.Outside.L_pcx_505.buildShoreRaw_spec hn par home u).2.2.2.2.2.2.2 I C hIC
      let valN : J → Nat → Bool := fun u => Classical.choose (hex_u u)
      let vals : ∀ u : J, Fin (specs u).W → Bool := fun u w => valN u w.val
      have hsatN : ∀ u, (PEqualNP.Outside.L_pcx_505.buildShoreRaw par home u).1.Sat (valN u) := fun u =>
        (Classical.choose_spec (hex_u u)).1
      have hsat_vals : ∀ u, PEqualNP.Outside.L_pcx_505.ShoreSat (specs u) (vals u) := by
        intro u
        have hwf := (PEqualNP.Outside.L_pcx_505.buildShoreRaw_spec hn par home u).1
        have hsat_if : (PEqualNP.Outside.L_pcx_505.buildShoreRaw par home u).1.Sat
            (fun w => if h : w < (PEqualNP.Outside.L_pcx_505.buildShoreRaw par home u).1.W then vals u ⟨w, h⟩ else false) :=
          (PEqualNP.Outside.L_pcx_505.CBuild.sat_congr hwf
            (v1 := fun w => if h : w < (PEqualNP.Outside.L_pcx_505.buildShoreRaw par home u).1.W then vals u ⟨w, h⟩ else false)
            (v2 := valN u) (fun w hw => dite_eq_left hw)).mpr (hsatN u)
        have h5 := (PEqualNP.Outside.L_pcx_505.mkShoreSpec_sat_iff hn par home u (vals u)).mpr hsat_if
        have ht := htrit_self u (vals u) h5.1 h5.2.1 h5.2.2.1 h5.2.2.2.1 h5.2.2.2.2
        exact ⟨h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2, ht.1, ht.2⟩
      have hI_eq : ∀ u, Finset.univ.filter (fun i : Fin n => valN u i.val = true) = I := by
        intro u; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [valN]
        rw [(Classical.choose_spec (hex_u u)).2.1 i]
        exact decide_eq_true_iff
      have hC_eq : ∀ u, Finset.univ.filter (fun j : Fin n => valN u (n + j.val) = true) = C := by
        intro u; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [valN]
        rw [(Classical.choose_spec (hex_u u)).2.2 j]
        exact decide_eq_true_iff
      refine ⟨vals, hsat_vals, ?_, ?_⟩
      · intro i j
        have h1 := ((PEqualNP.Outside.L_pcx_505.buildShoreRaw_spec hn par home (home i)).2.2.2.2.2.2.1 (valN (home i)) (hsatN (home i))).2.1 i j
        rw [hI_eq (home i), hC_eq (home i)] at h1
        change valN (home i) ((PEqualNP.Outside.L_pcx_505.buildShoreRaw par home (home i)).2.1 i j) = z (i, j)
        rw [h1]
        cases hz : z (i, j)
        · rw [decide_eq_false_iff_not]; intro h; have := (hzIC i j).mpr h; rw [hz] at this; contradiction
        · exact decide_eq_true ((hzIC i j).mp hz)
      · intro v hv k
        have h1 := (((PEqualNP.Outside.L_pcx_505.buildShoreRaw_spec hn par home v).2.2.2.2.2.2.1 (valN v) (hsatN v)).2.2.1 k).2.2
        have h2 := (((PEqualNP.Outside.L_pcx_505.buildShoreRaw_spec hn par home (par v)).2.2.2.2.2.2.1 (valN (par v)) (hsatN (par v))).2.2.2 ⟨v, rfl, hv⟩ k).2.2
        rw [hI_eq v, hC_eq v] at h1
        rw [hI_eq (par v), hC_eq (par v)] at h2
        exact Fin.ext (h1.trans h2.symm)
  have hex_proper : ∃ c : Fin N → Fin 3, ∀ v w, G.Adj v w → c v ≠ c w := by
    let x0 : Fin n × Fin n → Bool := fun _ => true
    let z0 : Fin n × Fin n → Bool := fun e => decide (e.2 = ⟨0, hn⟩)
    have hrhs : (∀ e, z0 e = true → x0 e = true) ∧
        ∃ I C : Finset (Fin n), I.card + C.card = n + 1 ∧ ∀ i j, z0 (i, j) = true ↔ i ∈ I ∧ j ∈ C :=
      ⟨fun _ _ => rfl, Finset.univ, {⟨0, hn⟩}, by simp, fun i j => by simp [z0]⟩
    obtain ⟨c, hprop, _, _, _⟩ := (hiff x0 z0).mpr hrhs
    exact ⟨c, hprop⟩
  refine ⟨N, G, place, port, view, fixed, hN_le, ?_, hex_proper, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v; dsimp only; rw [hdeg_eq v]; exact PEqualNP.Outside.L_pcx_505.degV_le_four hw0 specs (eV.symm v)
  · intro v w hadj; exact PEqualNP.Outside.L_pcx_505.adjV_near hw0 specs (eV.symm v) (eV.symm w) hadj
  · intro u
    dsimp only
    trans PEqualNP.Outside.L_pcx_505.widthVal par home u
    · symm
      refine Eq.trans (by simp : PEqualNP.Outside.L_pcx_505.widthVal par home u = (Finset.univ : Finset (Fin (PEqualNP.Outside.L_pcx_505.widthVal par home u))).card) ?_
      refine Finset.card_bij (fun k _ => eV (.cut u k)) ?_ ?_ ?_
      · intro k _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [place]
        rw [eV.symm_apply_apply]
        rfl
      · intro k1 _ k2 _ h
        have h' := eV.injective h
        cases h'
        rfl
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        cases hx : eV.symm v with
        | cut u' k =>
          dsimp only [place] at hv
          rw [hx] at hv
          dsimp only [PEqualNP.Outside.L_pcx_505.placeV] at hv
          injection hv with hu
          subst hu
          exact ⟨k, Finset.mem_univ k, by rw [← hx, eV.apply_symm_apply]⟩
        | shore _ _ =>
          dsimp only [place] at hv
          rw [hx] at hv
          simp [PEqualNP.Outside.L_pcx_505.placeV] at hv
    · dsimp only [PEqualNP.Outside.L_pcx_505.widthVal]
      rw [← hrows_eq u]
      have hcount_eq : ∀ a b : Nat,
          PEqualNP.Outside.L_pcx_505.countVal n a b =
          ((@ite Nat (0 < a) (Classical.propDecidable _) 1 0) + (@ite Nat (0 < b) (Classical.propDecidable _) 1 0)) +
            (Finset.univ : Finset (Fin a)).sum (fun i =>
              (Finset.univ : Finset (Fin b)).sum (fun j => n.choose (i.val + j.val + 1))) := by
        intro a b; dsimp only [PEqualNP.Outside.L_pcx_505.countVal]; split_ifs <;> rfl
      rw [hcount_eq]
      split_ifs <;> rfl
  · intro v u hpu
    dsimp only
    rw [hdeg_eq v]
    cases hx : eV.symm v with
    | cut u' k =>
      dsimp only [place] at hpu; rw [hx] at hpu
      exact PEqualNP.Outside.L_pcx_505.degV_cut hpar_lt hw0 specs u' k
    | shore _ _ =>
      dsimp only [place] at hpu; rw [hx] at hpu; simp [PEqualNP.Outside.L_pcx_505.placeV] at hpu
  · intro e e' h
    have hdisj : ∀ {u1 u2 : J} (x1 : { i : Fin n // home i = u1 }) (j1 : Fin n)
        (x2 : { i : Fin n // home i = u2 }) (j2 : Fin n),
        PEqualNP.Outside.L_pcx_505.Vert.shore (specs := specs) u1 (.port x1 j1) ≠
        PEqualNP.Outside.L_pcx_505.Vert.shore (specs := specs) u2 (.term (.vw x2 j2)) := by
      intro u1 u2 x1 j1 x2 j2 heq; cases heq
    exact hdisj ⟨e.1, rfl⟩ e.2 ⟨e'.1, rfl⟩ e'.2 (eV.injective h)
  · intro e
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [place]; rw [hport, eV.symm_apply_apply]; rfl
    · dsimp only [place]; rw [hview, eV.symm_apply_apply]; rfl
    · dsimp only; rw [hdeg_eq, hport, eV.symm_apply_apply]
      exact PEqualNP.Outside.L_pcx_505.degV_of_singleton hw0 specs rfl
    · dsimp only [fixed]; rw [hport, eV.symm_apply_apply]; rfl
  · intro v a hfa
    dsimp only
    rw [hdeg_eq v]
    exact PEqualNP.Outside.L_pcx_505.fixedV_spec hw0 specs (eV.symm v) a hfa
  · intro c hprop hfix e
    have hpin := hfix (eV (.shore (home e.1) (.termPin (.vw ⟨e.1, rfl⟩ e.2)))) 2 (by simp [fixed, PEqualNP.Outside.L_pcx_505.fixedV, PEqualNP.Outside.L_pcx_505.fixedSV])
    have hadj : G.Adj (view e) (eV (.shore (home e.1) (.termPin (.vw ⟨e.1, rfl⟩ e.2)))) := by
      dsimp only [G]
      rw [hview, eV.symm_apply_apply, eV.symm_apply_apply]
      simp [GV, PEqualNP.Outside.L_pcx_505.viewV, PEqualNP.Outside.L_pcx_505.graphV, PEqualNP.Outside.L_pcx_505.nbrList]
    rw [← hpin]
    exact hprop _ _ hadj
  · intro x z
    dsimp only
    exact Iff.trans (exists_congr fun c => and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
      (forall_congr' fun e => by split_ifs <;> rfl)))) (hiff x z)
