import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_666_aux

open Finset


def pc {N : ℕ} (Q : Finset (Fin N) → Prop) [DecidablePred Q] (A : Finset (Fin N)) : ℕ :=
  (A.powerset.filter (fun e => e.card = 2 ∧ Q e)).card

theorem pc_eq {N : ℕ} (Q : Finset (Fin N) → Prop) [DecidablePred Q] (A : Finset (Fin N)) :
    pc Q A = ((A.powersetCard 2).filter Q).card := by
  unfold pc
  congr 1
  ext e
  simp only [mem_filter, mem_powerset, mem_powersetCard, and_assoc]

theorem pc_insert {N : ℕ} (Q : Finset (Fin N) → Prop) [DecidablePred Q] (y : Fin N) (A : Finset (Fin N))
    (hy : y ∉ A) :
    pc Q (insert y A) = pc Q A + (A.filter (fun z => Q {y, z})).card := by
  rw [pc_eq, pc_eq, powersetCard_succ_insert hy 1, filter_union, card_union_of_disjoint]
  · congr 1
    rw [powersetCard_one, map_eq_image, image_image, filter_image, card_image_of_injOn]
    · rfl
    · intro a ha b hb hab
      have ha' := (mem_filter.1 (mem_coe.1 ha)).1
      have hab' : insert y ({a} : Finset (Fin N)) = insert y {b} := hab
      have hya : a ≠ y := fun hh => hy (hh ▸ ha')
      have hm : a ∈ insert y ({b} : Finset (Fin N)) := by rw [← hab']; simp
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with hm | hm
      · exact absurd hm hya
      · exact hm
  · rw [disjoint_left]
    intro e he1 he2
    rw [mem_filter, mem_powersetCard] at he1
    rw [mem_filter, mem_image] at he2
    obtain ⟨⟨w, _, rfl⟩, _⟩ := he2
    exact hy (he1.1.1 (mem_insert_self y w))

theorem pc_add_not {N : ℕ} (P : Finset (Fin N) → Prop) [DecidablePred P] (A : Finset (Fin N)) :
    pc P A + pc (fun e => ¬ P e) A = A.card.choose 2 := by
  rw [pc_eq, pc_eq, card_filter_add_card_filter_not, card_powersetCard]

theorem pc_empty {N : ℕ} (Q : Finset (Fin N) → Prop) [DecidablePred Q] : pc Q ∅ = 0 := by
  rw [pc_eq]
  simp

theorem pc_mono {N : ℕ} (Q : Finset (Fin N) → Prop) [DecidablePred Q] {A B : Finset (Fin N)} (hAB : A ⊆ B) :
    pc Q A ≤ pc Q B := by
  unfold pc
  exact card_le_card (filter_subset_filter _ (powerset_mono.2 hAB))

theorem nbr_le {N : ℕ} (G : Finset (Finset (Fin N))) (Δ : ℕ)
    (hdeg : ∀ v : Fin N, ((Finset.univ : Finset (Fin N)).filter
      (fun w => ({v,w} : Finset (Fin N)) ∈ G)).card ≤ Δ) (y : Fin N) (A : Finset (Fin N)) :
    (A.filter (fun z => ({y, z} : Finset (Fin N)) ∈ G)).card ≤ Δ :=
  le_trans (card_le_card (filter_subset_filter _ (subset_univ A))) (hdeg y)

theorem ed_le {N : ℕ} (G : Finset (Finset (Fin N))) (Δ : ℕ)
    (hdeg : ∀ v : Fin N, ((Finset.univ : Finset (Fin N)).filter
      (fun w => ({v,w} : Finset (Fin N)) ∈ G)).card ≤ Δ) (A : Finset (Fin N)) :
    pc (fun e => e ∈ G) A ≤ Δ * A.card := by
  induction A using Finset.induction_on with
  | empty => rw [pc_empty]; simp
  | insert y A hy ih =>
    rw [pc_insert _ y A hy, card_insert_of_notMem hy, Nat.mul_succ]
    have := nbr_le G Δ hdeg y A
    omega

theorem ne_ge {N : ℕ} (G : Finset (Finset (Fin N))) (Δ : ℕ)
    (hdeg : ∀ v : Fin N, ((Finset.univ : Finset (Fin N)).filter
      (fun w => ({v,w} : Finset (Fin N)) ∈ G)).card ≤ Δ) (A : Finset (Fin N)) :
    (A.card - Δ).choose 2 ≤ pc (fun e => e ∉ G) A := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert y A hy ih =>
    rw [pc_insert _ y A hy, card_insert_of_notMem hy]
    have h1 := nbr_le G Δ hdeg y A
    have h2 : (A.filter (fun z => ({y, z} : Finset (Fin N)) ∈ G)).card +
        (A.filter (fun z => ({y, z} : Finset (Fin N)) ∉ G)).card = A.card :=
      card_filter_add_card_filter_not _
    have key : (A.card + 1 - Δ).choose 2 ≤ (A.card - Δ).choose 2 + (A.card - Δ) := by
      rcases Nat.lt_or_ge A.card Δ with hc | hc
      · rw [show A.card + 1 - Δ = 0 by omega]
        simp
      · rw [show A.card + 1 - Δ = (A.card - Δ) + 1 by omega]
        show ((A.card - Δ) + 1).choose (1 + 1) ≤ _
        rw [Nat.choose_succ_succ', Nat.choose_one_right]
        have e3 : (A.card - Δ).choose (1 + 1) = (A.card - Δ).choose 2 := rfl
        omega
    omega

theorem price_big {N : ℕ} (G : Finset (Finset (Fin N))) (Δ : ℕ)
    (hdeg : ∀ v : Fin N, ((Finset.univ : Finset (Fin N)).filter
      (fun w => ({v,w} : Finset (Fin N)) ∈ G)).card ≤ Δ) (s : ℕ) (X : Finset (Fin N))
    (hX : s + Δ + 1 < X.card) :
    s * (s + 1) / 2 < 1 + X.card + pc (fun e => e ∉ G) X := by
  have h1 := ne_ge G Δ hdeg X
  have h2 : (s + 2).choose 2 ≤ (X.card - Δ).choose 2 := Nat.choose_le_choose 2 (by omega)
  have h3 : s * (s + 1) / 2 = (s + 1).choose 2 := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]
  have h4 : (s + 1).choose 2 ≤ (s + 2).choose 2 := Nat.choose_le_choose 2 (by omega)
  omega

def cr {N : ℕ} (G : Finset (Finset (Fin N))) (X Y : Finset (Fin N)) : ℕ :=
  ∑ y ∈ Y, (X.filter (fun x => ({x, y} : Finset (Fin N)) ∈ G)).card

theorem cross_id {N : ℕ} (G : Finset (Finset (Fin N))) (X Y : Finset (Fin N))
    (hXY : Disjoint X Y) :
    pc (fun e => e ∉ G) (X ∪ Y) + cr G X Y =
      pc (fun e => e ∉ G) X + pc (fun e => e ∉ G) Y + X.card * Y.card := by
  induction Y using Finset.induction_on with
  | empty => simp [cr, pc_empty]
  | insert y Y hy ih =>
    have hyX : y ∉ X := fun hh => disjoint_left.1 hXY hh (mem_insert_self y Y)
    have hXY' : Disjoint X Y := disjoint_of_subset_right (subset_insert y Y) hXY
    have hyU : y ∉ X ∪ Y := by
      rw [mem_union]
      tauto
    rw [union_insert, pc_insert _ y _ hyU, pc_insert _ y _ hy, card_insert_of_notMem hy,
      filter_union, card_union_of_disjoint (disjoint_filter_filter hXY')]
    have hc : cr G X (insert y Y) =
        (X.filter (fun x => ({x, y} : Finset (Fin N)) ∈ G)).card + cr G X Y := by
      unfold cr
      rw [sum_insert hy]
    have hswap : (X.filter (fun x => ({x, y} : Finset (Fin N)) ∈ G)) =
        X.filter (fun z => ({y, z} : Finset (Fin N)) ∈ G) := by
      apply filter_congr
      intro z _
      rw [pair_comm]
    have h2 : (X.filter (fun z => ({y, z} : Finset (Fin N)) ∈ G)).card +
        (X.filter (fun z => ({y, z} : Finset (Fin N)) ∉ G)).card = X.card :=
      card_filter_add_card_filter_not _
    rw [hc, hswap]
    have ih' := ih hXY'
    rw [Nat.mul_succ]
    omega

def Inc {N : ℕ} (G : Finset (Finset (Fin N))) (X : Finset (Fin N)) : Finset (Fin N × Fin N) :=
  (X ×ˢ (univ : Finset (Fin N))).filter (fun p => ({p.1, p.2} : Finset (Fin N)) ∈ G)

theorem inc_card {N : ℕ} (G : Finset (Finset (Fin N))) (Δ : ℕ)
    (hdeg : ∀ v : Fin N, ((Finset.univ : Finset (Fin N)).filter
      (fun w => ({v,w} : Finset (Fin N)) ∈ G)).card ≤ Δ) (X : Finset (Fin N)) :
    (Inc G X).card ≤ Δ * X.card := by
  unfold Inc
  rw [card_filter, sum_product]
  calc ∑ x ∈ X, ∑ y ∈ (univ : Finset (Fin N)),
        (if ({(x, y).1, (x, y).2} : Finset (Fin N)) ∈ G then 1 else 0)
      = ∑ x ∈ X, ((univ : Finset (Fin N)).filter
          (fun w => ({x, w} : Finset (Fin N)) ∈ G)).card := by
        apply sum_congr rfl
        intro x _
        rw [card_filter]
    _ ≤ ∑ x ∈ X, Δ := sum_le_sum (fun x _ => hdeg x)
    _ = Δ * X.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]

def exc {N h : ℕ} (G : Finset (Finset (Fin N))) (f : Fin N → Fin h) (X Y : Finset (Fin N)) : ℕ :=
  ∑ y ∈ Y, ((Inc G X).filter (fun p => p.2 ≠ y ∧ f p.2 = f y)).card

theorem est_split {N h : ℕ} (G : Finset (Finset (Fin N))) (f : Fin N → Fin h)
    (X : Finset (Fin N)) (y : Fin N) :
    ((Inc G X).filter (fun p => f p.2 = f y)).card =
      (X.filter (fun x => ({x, y} : Finset (Fin N)) ∈ G)).card +
        ((Inc G X).filter (fun p => p.2 ≠ y ∧ f p.2 = f y)).card := by
  have h1 := card_filter_add_card_filter_not (s := (Inc G X).filter (fun p => f p.2 = f y))
    (fun p => p.2 = y)
  rw [filter_filter, filter_filter] at h1
  have e1 : (Inc G X).filter (fun p => f p.2 = f y ∧ p.2 = y) =
      (X.filter (fun x => ({x, y} : Finset (Fin N)) ∈ G)).image (fun x => (x, y)) := by
    ext ⟨a, b⟩
    simp only [Inc, mem_filter, mem_product, mem_univ, and_true, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hG⟩, -, rfl⟩
      exact ⟨a, ⟨ha, hG⟩, rfl, rfl⟩
    · rintro ⟨x, ⟨hx, hG⟩, rfl, rfl⟩
      exact ⟨⟨hx, hG⟩, rfl, rfl⟩
  have e2 : (Inc G X).filter (fun p => f p.2 = f y ∧ ¬ p.2 = y) =
      (Inc G X).filter (fun p => p.2 ≠ y ∧ f p.2 = f y) := by
    apply filter_congr
    intro p _
    exact and_comm
  rw [e1, e2, card_image_of_injective _ (fun a b hab => congrArg Prod.fst hab)] at h1
  omega

def mset {N h : ℕ} (G : Finset (Finset (Fin N))) (D : ℕ) (f : Fin N → Fin h)
    (X : Finset (Fin N)) : Multiset (Fin (h + 1)) :=
  (Inc G X).val.map (fun p => (f p.2).castSucc) +
    Multiset.replicate (D - (Inc G X).card) (Fin.last h)

theorem mset_card {N h : ℕ} (G : Finset (Finset (Fin N))) (D : ℕ) (f : Fin N → Fin h)
    (X : Finset (Fin N)) (hD : (Inc G X).card ≤ D) : Multiset.card (mset G D f X) = D := by
  unfold mset
  rw [Multiset.card_add, Multiset.card_map, Multiset.card_replicate]
  show (Inc G X).card + (D - (Inc G X).card) = D
  omega

theorem mset_count {N h : ℕ} (G : Finset (Finset (Fin N))) (D : ℕ) (f : Fin N → Fin h)
    (X : Finset (Fin N)) (y : Fin N) :
    (mset G D f X).count ((f y).castSucc) = ((Inc G X).filter (fun p => f p.2 = f y)).card := by
  unfold mset
  rw [Multiset.count_add, Multiset.count_map, Multiset.count_replicate,
    if_neg (Fin.castSucc_lt_last _).ne', Nat.add_zero]
  show Multiset.card (Multiset.filter _ (Inc G X).val) =
    Multiset.card (Multiset.filter _ (Inc G X).val)
  congr 1
  apply Multiset.filter_congr
  intro p _
  rw [Fin.castSucc_inj, eq_comm]

theorem est_eq {N h : ℕ} (G : Finset (Finset (Fin N))) (D : ℕ) (f : Fin N → Fin h)
    (X Y : Finset (Fin N)) :
    ∑ y ∈ Y, (mset G D f X).count ((f y).castSucc) = cr G X Y + exc G f X Y := by
  unfold cr exc
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  rw [mset_count, est_split]

theorem card_eq_le {N h : ℕ} (a b : Fin N) (hab : a ≠ b) :
    ((univ : Finset (Fin N → Fin h)).filter (fun f => f a = f b)).card ≤ h ^ (N - 1) := by
  have hc : Fintype.card ({j : Fin N // ¬ j = a} → Fin h) = h ^ (N - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    congr 1
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  rw [← hc, ← card_univ]
  apply card_le_card_of_injOn (fun f j => f j.1)
  · intro f _
    exact mem_coe.2 (mem_univ _)
  · intro f hf f' hf' he
    have hf1 := (mem_filter.1 (mem_coe.1 hf)).2
    have hf2 := (mem_filter.1 (mem_coe.1 hf')).2
    funext j
    by_cases hj : j = a
    · subst hj
      rw [hf1, hf2]
      exact congrFun he ⟨b, fun hh => hab hh.symm⟩
    · exact congrFun he ⟨j, hj⟩

theorem sum_exc_le {N h : ℕ} (G : Finset (Finset (Fin N))) (X Y : Finset (Fin N)) :
    ∑ f : Fin N → Fin h, exc G f X Y ≤ Y.card * (Inc G X).card * h ^ (N - 1) := by
  unfold exc
  simp only [card_filter]
  rw [sum_comm]
  calc ∑ y ∈ Y, ∑ f : Fin N → Fin h, ∑ p ∈ Inc G X, (if p.2 ≠ y ∧ f p.2 = f y then 1 else 0)
      = ∑ y ∈ Y, ∑ p ∈ Inc G X, ∑ f : Fin N → Fin h,
          (if p.2 ≠ y ∧ f p.2 = f y then 1 else 0) := by
        apply sum_congr rfl
        intro y _
        rw [sum_comm]
    _ ≤ ∑ y ∈ Y, ∑ p ∈ Inc G X, h ^ (N - 1) := by
        apply sum_le_sum
        intro y _
        apply sum_le_sum
        intro p _
        rw [← card_filter]
        by_cases hp : p.2 = y
        · simp [hp]
        · calc _ ≤ ((univ : Finset (Fin N → Fin h)).filter (fun f => f p.2 = f y)).card := by
                apply card_le_card
                intro f hf
                rw [mem_filter] at hf ⊢
                exact ⟨hf.1, hf.2.2⟩
            _ ≤ h ^ (N - 1) := card_eq_le p.2 y hp
    _ = Y.card * (Inc G X).card * h ^ (N - 1) := by
        simp only [sum_const, smul_eq_mul]
        ring

theorem single_bad {N : ℕ} (G : Finset (Finset (Fin N))) (Δ : ℕ)
    (hdeg : ∀ v : Fin N, ((Finset.univ : Finset (Fin N)).filter
      (fun w => ({v,w} : Finset (Fin N)) ∈ G)).card ≤ Δ) {h t g : ℕ} (hg : 0 < g)
    (hh : 256 * Δ * t ^ 2 < g * h) (X Y : Finset (Fin N)) (hX : X.card ≤ t) (hY : Y.card ≤ t) :
    256 * ((univ : Finset (Fin N → Fin h)).filter (fun f => g ≤ exc G f X Y)).card ≤ h ^ N := by
  set bad := (univ : Finset (Fin N → Fin h)).filter (fun f => g ≤ exc G f X Y)
  have hm : bad.card * g ≤ ∑ f : Fin N → Fin h, exc G f X Y := by
    calc bad.card * g = ∑ f ∈ bad, g := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ f ∈ bad, exc G f X Y := sum_le_sum (fun f hf => (mem_filter.1 hf).2)
      _ ≤ ∑ f : Fin N → Fin h, exc G f X Y := sum_le_sum_of_subset (filter_subset _ _)
  have hs := sum_exc_le (h := h) G X Y
  have hi := inc_card G Δ hdeg X
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have hX0 : X = ∅ := by
      ext x
      exact x.elim0
    have h0 : (Inc G X).card = 0 := by
      rw [hX0]
      simp [Inc]
    rw [h0, Nat.mul_zero, Nat.zero_mul] at hs
    have hb0 : bad.card * g = 0 := by omega
    have : bad.card = 0 := by
      rcases Nat.mul_eq_zero.1 hb0 with h1 | h1
      · exact h1
      · omega
    omega
  · have hpow : h ^ N = h * h ^ (N - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have h1 : Y.card * (Inc G X).card ≤ t * (Δ * t) :=
      Nat.mul_le_mul hY (le_trans hi (Nat.mul_le_mul_left _ hX))
    have h2 : bad.card * g ≤ t * (Δ * t) * h ^ (N - 1) :=
      le_trans hm (le_trans hs (Nat.mul_le_mul_right _ h1))
    have h3 : 256 * (t * (Δ * t)) ≤ g * h := by
      have : 256 * (t * (Δ * t)) = 256 * Δ * t ^ 2 := by ring
      omega
    have h4 : (256 * bad.card) * g ≤ h ^ N * g := by
      calc (256 * bad.card) * g = 256 * (bad.card * g) := by ring
        _ ≤ 256 * (t * (Δ * t) * h ^ (N - 1)) := Nat.mul_le_mul_left _ h2
        _ = (256 * (t * (Δ * t))) * h ^ (N - 1) := by ring
        _ ≤ (g * h) * h ^ (N - 1) := Nat.mul_le_mul_right _ h3
        _ = h ^ N * g := by rw [hpow]; ring
    exact Nat.le_of_mul_le_mul_right h4 hg

theorem fam_arith (C a T k R : ℕ) (hk : R < 4 * k) (hC : C ≤ 2 ^ R) (hA : 256 * a ≤ T) (hkR : k ≤ R) :
    C * a ^ k * T ^ (R - k) * 2 ^ R ≤ T ^ R := by
  have e2 : (256 * a) ^ k ≤ T ^ k := Nat.pow_le_pow_left hA k
  have e3 : 4 ^ R ≤ 256 ^ k := by
    rw [show (256 : ℕ) = 4 ^ 4 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have e4 : T ^ k * T ^ (R - k) = T ^ R := by
    rw [← pow_add]
    congr 1
    omega
  have hpos : 0 < 256 ^ k := by positivity
  have key : C * a ^ k * T ^ (R - k) * 2 ^ R * 256 ^ k ≤ T ^ R * 256 ^ k := by
    calc C * a ^ k * T ^ (R - k) * 2 ^ R * 256 ^ k
        = C * 2 ^ R * ((256 * a) ^ k * T ^ (R - k)) := by rw [mul_pow]; ring
      _ ≤ 2 ^ R * 2 ^ R * (T ^ k * T ^ (R - k)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hC) (Nat.mul_le_mul_right _ e2)
      _ = 4 ^ R * T ^ R := by rw [e4, ← mul_pow]; norm_num
      _ ≤ 256 ^ k * T ^ R := Nat.mul_le_mul_right _ e3
      _ = T ^ R * 256 ^ k := by ring
  exact Nat.le_of_mul_le_mul_right key hpos

theorem fam_bound {T : Type} [Fintype T] [DecidableEq T] (A : Finset T)
    (hA : 256 * A.card ≤ Fintype.card T) (R : ℕ) :
    ((univ : Finset (Fin R → T)).filter
      (fun F => R < 4 * ((univ : Finset (Fin R)).filter (fun u => F u ∈ A)).card)).card * 2 ^ R
      ≤ (Fintype.card T) ^ R := by
  set k := R / 4 + 1 with hk
  have hsub : (univ : Finset (Fin R → T)).filter
      (fun F => R < 4 * ((univ : Finset (Fin R)).filter (fun u => F u ∈ A)).card) ⊆
      ((univ : Finset (Fin R)).powersetCard k).biUnion
        (fun S => (univ : Finset (Fin R → T)).filter (fun F => ∀ u ∈ S, F u ∈ A)) := by
    intro F hF
    rw [mem_filter] at hF
    obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq
      (s := (univ : Finset (Fin R)).filter (fun u => F u ∈ A)) (n := k) (by omega)
    rw [mem_biUnion]
    exact ⟨S, mem_powersetCard.2 ⟨subset_univ _, hSc⟩,
      mem_filter.2 ⟨mem_univ _, fun u hu => (mem_filter.1 (hS hu)).2⟩⟩
  have hcardS : ∀ S ∈ (univ : Finset (Fin R)).powersetCard k,
      ((univ : Finset (Fin R → T)).filter (fun F => ∀ u ∈ S, F u ∈ A)).card =
        A.card ^ k * (Fintype.card T) ^ (R - k) := by
    intro S hS
    rw [mem_powersetCard] at hS
    have e : (univ : Finset (Fin R → T)).filter (fun F => ∀ u ∈ S, F u ∈ A) =
        Fintype.piFinset (fun u => if u ∈ S then A else univ) := by
      ext F
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro hF u
        split_ifs with hu
        · exact hF u hu
        · exact mem_univ _
      · intro hF u hu
        have := hF u
        rwa [if_pos hu] at this
    rw [e, Fintype.card_piFinset]
    have e2 : ∀ u : Fin R, (if u ∈ S then A else (univ : Finset T)).card =
        if u ∈ S then A.card else Fintype.card T := by
      intro u
      split_ifs <;> simp
    rw [prod_congr rfl (fun u _ => e2 u), prod_ite, prod_const, prod_const]
    have e3 : ((univ : Finset (Fin R)).filter (fun u => u ∈ S)).card = k := by
      rw [filter_mem_eq_inter, univ_inter, hS.2]
    have e4 := card_filter_add_card_filter_not (s := (univ : Finset (Fin R))) (fun u => u ∈ S)
    rw [card_univ, Fintype.card_fin, e3] at e4
    rw [e3, show ((univ : Finset (Fin R)).filter (fun u => ¬ u ∈ S)).card = R - k by omega]
  calc _ ≤ (((univ : Finset (Fin R)).powersetCard k).biUnion
        (fun S => (univ : Finset (Fin R → T)).filter (fun F => ∀ u ∈ S, F u ∈ A))).card * 2 ^ R :=
        Nat.mul_le_mul_right _ (card_le_card hsub)
    _ ≤ (∑ S ∈ (univ : Finset (Fin R)).powersetCard k,
        ((univ : Finset (Fin R → T)).filter (fun F => ∀ u ∈ S, F u ∈ A)).card) * 2 ^ R :=
        Nat.mul_le_mul_right _ card_biUnion_le
    _ = (R.choose k * (A.card ^ k * (Fintype.card T) ^ (R - k))) * 2 ^ R := by
        rw [sum_congr rfl hcardS, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
          smul_eq_mul]
    _ ≤ (Fintype.card T) ^ R := by
        rcases Nat.lt_or_ge R k with hRk | hRk
        · rw [Nat.choose_eq_zero_of_lt hRk]
          simp
        · rw [← Nat.mul_assoc]
          exact fam_arith _ _ _ _ _ (by omega) (Nat.choose_le_two_pow R k) hA hRk

theorem geom (N t : ℕ) : ∑ k ∈ range (t + 1), N ^ k ≤ (N + 1) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, pow_succ (N + 1), Nat.mul_succ]
    have : N ^ (t + 1) ≤ (N + 1) ^ t * N := by
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ N) t)
    omega

theorem small_card (N t : ℕ) :
    ((univ : Finset (Finset (Fin N))).filter (fun X => X.card ≤ t)).card ≤ (N + 1) ^ t := by
  calc _ ≤ ((range (t + 1)).biUnion (fun k => (univ : Finset (Fin N)).powersetCard k)).card := by
        apply card_le_card
        intro X hX
        rw [mem_filter] at hX
        rw [mem_biUnion]
        exact ⟨X.card, mem_range.2 (by omega), mem_powersetCard.2 ⟨subset_univ _, rfl⟩⟩
    _ ≤ ∑ k ∈ range (t + 1), ((univ : Finset (Fin N)).powersetCard k).card := card_biUnion_le
    _ = ∑ k ∈ range (t + 1), N.choose k := by
        apply sum_congr rfl
        intro k _
        rw [card_powersetCard, card_univ, Fintype.card_fin]
    _ ≤ ∑ k ∈ range (t + 1), N ^ k := sum_le_sum (fun k _ => Nat.choose_le_pow N k)
    _ ≤ (N + 1) ^ t := geom N t

theorem family_exists {N : ℕ} (G : Finset (Finset (Fin N))) (Δ : ℕ)
    (hdeg : ∀ v : Fin N, ((Finset.univ : Finset (Fin N)).filter
      (fun w => ({v,w} : Finset (Fin N)) ∈ G)).card ≤ Δ) {h t g R : ℕ} (hg : 0 < g)
    (hh0 : 0 < h) (hh : 256 * Δ * t ^ 2 < g * h) (hR : (N + 1) ^ (2 * t) < 2 ^ R) :
    ∃ F : Fin R → Fin N → Fin h, ∀ X Y : Finset (Fin N), X.card ≤ t → Y.card ≤ t →
      4 * ((univ : Finset (Fin R)).filter (fun u => g ≤ exc G (F u) X Y)).card ≤ R := by
  set S := (univ : Finset (Finset (Fin N))).filter (fun X => X.card ≤ t)
  set bad1 : Finset (Fin N) × Finset (Fin N) → Finset (Fin N → Fin h) :=
    fun P => (univ : Finset (Fin N → Fin h)).filter (fun f => g ≤ exc G f P.1 P.2)
  set badF : Finset (Fin N) × Finset (Fin N) → Finset (Fin R → Fin N → Fin h) :=
    fun P => (univ : Finset (Fin R → Fin N → Fin h)).filter
      (fun F => R < 4 * ((univ : Finset (Fin R)).filter (fun u => F u ∈ bad1 P)).card)
  have hT : Fintype.card (Fin N → Fin h) = h ^ N := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hb : ∀ P ∈ S ×ˢ S, (badF P).card * 2 ^ R ≤ (h ^ N) ^ R := by
    intro P hP
    rw [mem_product] at hP
    have h1 := single_bad G Δ hdeg hg hh P.1 P.2 (mem_filter.1 hP.1).2 (mem_filter.1 hP.2).2
    rw [← hT] at h1 ⊢
    exact fam_bound (bad1 P) h1 R
  have e2 : (S ×ˢ S).card ≤ (N + 1) ^ (2 * t) := by
    rw [card_product]
    have := small_card N t
    calc S.card * S.card ≤ (N + 1) ^ t * (N + 1) ^ t := Nat.mul_le_mul this this
      _ = (N + 1) ^ (2 * t) := by ring
  have e1 : ((S ×ˢ S).biUnion badF).card * 2 ^ R ≤ (S ×ˢ S).card * (h ^ N) ^ R := by
    calc _ ≤ (∑ P ∈ S ×ˢ S, (badF P).card) * 2 ^ R := Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ P ∈ S ×ˢ S, (badF P).card * 2 ^ R := sum_mul _ _ _
      _ ≤ ∑ P ∈ S ×ˢ S, (h ^ N) ^ R := sum_le_sum hb
      _ = (S ×ˢ S).card * (h ^ N) ^ R := by rw [sum_const, smul_eq_mul]
  have hU : ((S ×ˢ S).biUnion badF).card < (univ : Finset (Fin R → Fin N → Fin h)).card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, hT]
    have hpos : 0 < (h ^ N) ^ R := by positivity
    by_contra hc0
    have hc := not_lt.1 hc0
    have h5 : (h ^ N) ^ R * 2 ^ R ≤ (N + 1) ^ (2 * t) * (h ^ N) ^ R :=
      le_trans (Nat.mul_le_mul_right _ hc) (le_trans e1 (Nat.mul_le_mul_right _ e2))
    have h6 : (N + 1) ^ (2 * t) * (h ^ N) ^ R < 2 ^ R * (h ^ N) ^ R :=
      Nat.mul_lt_mul_of_pos_right hR hpos
    have h7 : (h ^ N) ^ R * 2 ^ R = 2 ^ R * (h ^ N) ^ R := Nat.mul_comm _ _
    omega
  obtain ⟨F, -, hF⟩ := exists_mem_notMem_of_card_lt_card hU
  refine ⟨F, fun X Y hX hY => ?_⟩
  have hXY : (X, Y) ∈ S ×ˢ S :=
    mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, hX⟩, mem_filter.2 ⟨mem_univ _, hY⟩⟩
  have hn : F ∉ badF (X, Y) := fun hm => hF (mem_biUnion.2 ⟨_, hXY, hm⟩)
  simp only [badF, bad1, mem_filter, mem_univ, true_and, not_lt] at hn
  exact hn

def rd {N : ℕ} (G : Finset (Finset (Fin N))) (t Δ h : ℕ) (f : Fin N → Fin h)
    (Y : Finset (Fin N)) (b : ℕ) :
    Option (Fin (t + 1) × Fin (Δ * t + 1) × Sym (Fin (h + 1)) (Δ * t)) → Prop
  | none => False
  | some z => Y.card ≤ t ∧ 1 + (z.1 : ℕ) + Y.card + (z.1 : ℕ).choose 2 + pc (fun e => e ∉ G) Y +
      (z.1 : ℕ) * Y.card ≤ b + (z.2.1 : ℕ) +
        ∑ y ∈ Y, Multiset.count ((f y).castSucc) (z.2.2 : Multiset (Fin (h + 1)))

theorem union_eq {α : Type} (inst1 inst2 : DecidableEq α) (X Y : Finset α) :
    (letI := inst1; X ∪ Y) = (letI := inst2; X ∪ Y) := by
  ext z
  rw [@Finset.mem_union _ inst1, @Finset.mem_union _ inst2]

theorem card_filter_ge {α : Type} [Fintype α] {p q : α → Prop} [DecidablePred q]
    {ip : DecidablePred p} (hqp : ∀ x, q x → p x) :
    ((univ : Finset α).filter q).card ≤ (@Finset.filter α p ip univ).card := by
  apply card_le_card
  intro x hx
  rw [mem_filter] at hx
  exact (@Finset.mem_filter α p ip univ x).2 ⟨mem_univ _, hqp x hx.2⟩

theorem card_filter_all {α : Type} [Fintype α] {p : α → Prop} {ip : DecidablePred p}
    (hp : ∀ x, p x) : (@Finset.filter α p ip univ).card = Fintype.card α := by
  rw [@Finset.filter_true_of_mem α p ip univ (fun x _ => hp x), card_univ]

end PEqualNP.Outside.L_pcx_666_aux

open PEqualNP.Outside.L_pcx_666_aux Finset in
theorem PEqualNP.Outside.L_pcx_666 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ N Δ s g : ℕ, 0 < g →
  ∀ G : Finset (Finset (Fin N)), (∀ e ∈ G, e.card = 2) →
    (∀ v : Fin N, ((Finset.univ : Finset (Fin N)).filter
      (fun w => ({v,w} : Finset (Fin N)) ∈ G)).card ≤ Δ) →
    let V := Fin N
    let price := fun A : Finset V => 1 + A.card +
      (A.powerset.filter (fun e => e.card = 2 ∧ e ∉ G)).card
    let t := s+Δ+1
    let h := 1 + 256*Δ*t^2/g
    let R := 1 + 2*t*(1 + Nat.log 2 (N+1))
    let B := 1 + (t+1)*(Δ*t+1)*(h+Δ*t).choose (Δ*t)
    ∃ (send : Finset V → Fin R → Fin B)
      (readout : Finset V → Fin R → Fin B → ℕ → Prop),
      ∀ X Y : Finset V, Disjoint X Y →
        (∀ u : Fin R, ∀ b : ℕ, b ≤ s*(s+1)/2 → price (X ∪ Y) ≤ b →
          readout Y u (send X u) b) ∧
        3*R ≤ 4*((Finset.univ : Finset (Fin R)).filter (fun u =>
          ∀ b : ℕ, b ≤ s*(s+1)/2 → b+g ≤ price (X ∪ Y) →
            ¬readout Y u (send X u) b)).card) := by
  intro N Δ s g hg G hG hdeg V price t h R B
  have hdeg' : ∀ v : Fin N, ((Finset.univ : Finset (Fin N)).filter
      (fun w => ({v,w} : Finset (Fin N)) ∈ G)).card ≤ Δ := by
    intro v
    convert hdeg v
  have hprice : ∀ A : Finset (Fin N), price A = 1 + A.card + pc (fun e => e ∉ G) A := by
    intro A
    show 1 + A.card + _ = _
    unfold pc
    rw [Finset.filter_congr_decidable]
  have hh0 : 0 < h := by
    show 0 < 1 + 256 * Δ * t ^ 2 / g
    positivity
  have hh : 256 * Δ * t ^ 2 < g * h := by
    show 256 * Δ * t ^ 2 < g * (1 + 256 * Δ * t ^ 2 / g)
    have h1 := Nat.div_add_mod (256 * Δ * t ^ 2) g
    have h2 := Nat.mod_lt (256 * Δ * t ^ 2) hg
    rw [Nat.mul_add, Nat.mul_one]
    linarith
  have hR : (N + 1) ^ (2 * t) < 2 ^ R := by
    show (N + 1) ^ (2 * t) < 2 ^ (1 + 2 * t * (1 + Nat.log 2 (N + 1)))
    have h1 : N + 1 < 2 ^ (Nat.log 2 (N + 1)).succ := Nat.lt_pow_succ_log_self (by norm_num) _
    calc (N + 1) ^ (2 * t) ≤ (2 ^ (Nat.log 2 (N + 1)).succ) ^ (2 * t) :=
          Nat.pow_le_pow_left h1.le _
      _ = 2 ^ (2 * t * (1 + Nat.log 2 (N + 1))) := by
          rw [← pow_mul]
          congr 1
          rw [Nat.succ_eq_add_one]
          ring
      _ < 2 ^ (1 + 2 * t * (1 + Nat.log 2 (N + 1))) :=
          Nat.pow_lt_pow_right (by norm_num) (by omega)
  obtain ⟨F, hF⟩ := family_exists G Δ hdeg' (h := h) (t := t) (R := R) hg hh0 hh hR
  have hMsg : Fintype.card (Option (Fin (t + 1) × Fin (Δ * t + 1) × Sym (Fin (h + 1)) (Δ * t))) = B := by
    show _ = 1 + (t + 1) * (Δ * t + 1) * (h + Δ * t).choose (Δ * t)
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Sym.card_sym_eq_choose, Fintype.card_fin,
      show h + 1 + Δ * t - 1 = h + Δ * t by omega]
    ring
  let e := Fintype.equivFinOfCardEq hMsg
  let send : Finset V → Fin R → Fin B := fun X u =>
    e (if hX : X.card ≤ t then
        some (⟨X.card, Nat.lt_succ_of_le hX⟩,
          ⟨pc (fun e => e ∈ G) X,
            Nat.lt_succ_of_le (le_trans (ed_le G Δ hdeg' X) (Nat.mul_le_mul_left Δ hX))⟩,
          Sym.mk (mset G (Δ * t) (F u) X) (mset_card G (Δ * t) (F u) X
            (le_trans (inc_card G Δ hdeg' X) (Nat.mul_le_mul_left Δ hX))))
      else none)
  let readout : Finset V → Fin R → Fin B → ℕ → Prop :=
    fun Y u m b => rd G t Δ h (F u) Y b (e.symm m)
  refine ⟨send, readout, ?_⟩
  intro X Y hXY
  have hUc : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable; X ∪ Y) = X ∪ Y :=
    union_eq _ _ X Y
  rw [hUc, hprice]
  have hbigX : t < X.card →
      s * (s + 1) / 2 < 1 + (X ∪ Y).card + pc (fun e => e ∉ G) (X ∪ Y) := by
    intro hX
    have h1 := price_big G Δ hdeg' s X (by omega)
    have h2 := card_le_card (subset_union_left (s₁ := X) (s₂ := Y))
    have h3 := pc_mono (fun e => e ∉ G) (subset_union_left (s₁ := X) (s₂ := Y))
    omega
  have hbigY : t < Y.card →
      s * (s + 1) / 2 < 1 + (X ∪ Y).card + pc (fun e => e ∉ G) (X ∪ Y) := by
    intro hY
    have h1 := price_big G Δ hdeg' s Y (by omega)
    have h2 := card_le_card (subset_union_right (s₁ := X) (s₂ := Y))
    have h3 := pc_mono (fun e => e ∉ G) (subset_union_right (s₁ := X) (s₂ := Y))
    omega
  by_cases hX : X.card ≤ t
  · have hrd : ∀ u b, (readout Y u (send X u) b ↔ Y.card ≤ t ∧
        1 + X.card + Y.card + X.card.choose 2 + pc (fun e => e ∉ G) Y + X.card * Y.card ≤
          b + pc (fun e => e ∈ G) X + (cr G X Y + exc G (F u) X Y)) := by
      intro u b
      show rd G t Δ h (F u) Y b (e.symm (send X u)) ↔ _
      simp only [send, Equiv.symm_apply_apply, dif_pos hX, rd, Sym.coe_mk, est_eq]
    have i1 := cross_id G X Y hXY
    have i2 := pc_add_not (fun e => e ∈ G) X
    have i3 := card_union_of_disjoint hXY
    by_cases hY : Y.card ≤ t
    · refine ⟨fun u b _ hp => (hrd u b).2 ⟨hY, by omega⟩, ?_⟩
      have hgood : ∀ u, ¬ (g ≤ exc G (F u) X Y) → (∀ b : ℕ, b ≤ s * (s + 1) / 2 →
          b + g ≤ 1 + (X ∪ Y).card + pc (fun e => e ∉ G) (X ∪ Y) → ¬ readout Y u (send X u) b) := by
        intro u hu b _ hb hr
        have := ((hrd u b).1 hr).2
        omega
      refine le_trans ?_ (Nat.mul_le_mul_left 4 (card_filter_ge hgood))
      have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin R)))
        (fun u => g ≤ exc G (F u) X Y)
      rw [card_univ, Fintype.card_fin] at hc
      have := hF X Y hX hY
      omega
    · have hfalse : ∀ u b, ¬ readout Y u (send X u) b := by
        intro u b hr
        exact hY ((hrd u b).1 hr).1
      refine ⟨fun u b hb hp => absurd (hbigY (by omega)) (by omega), ?_⟩
      rw [card_filter_all, Fintype.card_fin]
      · omega
      · intro u b _ _ hr
        exact hfalse u b hr
  · have hfalse : ∀ u b, ¬ readout Y u (send X u) b := by
      intro u b hr
      change rd G t Δ h (F u) Y b (e.symm (send X u)) at hr
      simp only [send, Equiv.symm_apply_apply, dif_neg hX, rd] at hr
    refine ⟨fun u b hb hp => absurd (hbigX (by omega)) (by omega), ?_⟩
    rw [card_filter_all, Fintype.card_fin]
    · omega
    · intro u b _ _ hr
      exact hfalse u b hr
