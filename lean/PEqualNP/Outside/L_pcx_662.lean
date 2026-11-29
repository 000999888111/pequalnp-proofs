import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_662

open Finset

noncomputable section
open Classical

variable {N : ℕ} (G : Finset (Finset (Fin N)))

def NE (A : Finset (Fin N)) : ℕ := (A.powerset.filter (fun e => e.card = 2 ∧ e ∉ G)).card

def nb (v : Fin N) (A : Finset (Fin N)) : ℕ := (A.filter (fun u => ({v, u} : Finset (Fin N)) ∉ G)).card

theorem pc2 (B : Finset (Fin N)) :
    B.powerset.filter (fun e => e.card = 2 ∧ e ∉ G) = (B.powersetCard 2).filter (fun e => e ∉ G) := by
  rw [Finset.powersetCard_eq_filter, Finset.filter_filter]

theorem NE_insert (v : Fin N) (A : Finset (Fin N)) (hv : v ∉ A) :
    NE G (insert v A) = NE G A + nb G v A := by
  unfold NE nb
  rw [pc2, pc2, show (2:ℕ) = Nat.succ 1 from rfl, Finset.powersetCard_succ_insert hv,
    Finset.filter_union, Finset.card_union_of_disjoint]
  · congr 1
    rw [Finset.filter_image, Finset.card_image_of_injOn, Finset.powersetCard_one, Finset.filter_map,
      Finset.card_map]
    · rfl
    · intro x hx y hy hxy
      simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard] at hx hy
      obtain ⟨⟨hxA, hx1⟩, -⟩ := hx
      obtain ⟨⟨hyA, hy1⟩, -⟩ := hy
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hx1
      obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hy1
      have ha : a ∈ A := hxA (mem_singleton_self a)
      have hav : a ≠ v := fun h => hv (h ▸ ha)
      have : a ∈ insert v ({c} : Finset (Fin N)) := hxy ▸ (by simp)
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h
      · exact absurd h hav
      · rw [h]
  · rw [Finset.disjoint_left]
    intro e he he'
    simp only [mem_filter, mem_powersetCard, mem_image] at he he'
    obtain ⟨⟨heA, -⟩, -⟩ := he
    obtain ⟨⟨f, -, rfl⟩, -⟩ := he'
    exact hv (heA (mem_insert_self v f))

def CN (X Y : Finset (Fin N)) : ℕ := ∑ y ∈ Y, nb G y X

theorem nb_union (v : Fin N) (X Y : Finset (Fin N)) (h : Disjoint X Y) :
    nb G v (X ∪ Y) = nb G v X + nb G v Y := by
  unfold nb
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter h

theorem NE_union (X Y : Finset (Fin N)) (h : Disjoint X Y) :
    NE G (X ∪ Y) = NE G X + NE G Y + CN G X Y := by
  induction Y using Finset.induction_on with
  | empty => simp [CN, NE]
  | insert y Y hy ih =>
    have hXY : Disjoint X Y := Finset.disjoint_of_subset_right (subset_insert y Y) h
    have hyX : y ∉ X := fun hm => Finset.disjoint_left.mp h hm (mem_insert_self y Y)
    have hyXY : y ∉ X ∪ Y := by simp [hy, hyX]
    rw [Finset.union_insert, NE_insert G y _ hyXY, ih hXY, NE_insert G y _ hy, nb_union G y X Y hXY]
    unfold CN
    rw [Finset.sum_insert hy]
    ring

end

open Finset

noncomputable section
open Classical

variable {N : ℕ} (G : Finset (Finset (Fin N)))

theorem nb_ge (Δ : ℕ) (hdeg : ∀ v : Fin N, (univ.filter (fun w => ({v, w} : Finset (Fin N)) ∈ G)).card ≤ Δ)
    (v : Fin N) (A : Finset (Fin N)) : A.card - Δ ≤ nb G v A := by
  unfold nb
  have h1 := Finset.card_filter_add_card_filter_not (s := A) (fun u => ({v, u} : Finset (Fin N)) ∈ G)
  have h2 : (A.filter (fun u => ({v, u} : Finset (Fin N)) ∈ G)).card ≤ Δ :=
    le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (subset_univ A))) (hdeg v)
  omega

theorem NE_lb (Δ : ℕ) (hdeg : ∀ v : Fin N, (univ.filter (fun w => ({v, w} : Finset (Fin N)) ∈ G)).card ≤ Δ)
    (A : Finset (Fin N)) : ∑ j ∈ range A.card, (j - Δ) ≤ NE G A := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert v A hv ih =>
    rw [Finset.card_insert_of_notMem hv, Finset.sum_range_succ, NE_insert G v A hv]
    have := nb_ge G Δ hdeg v A
    omega

theorem big (Δ s b : ℕ) (hb : b ≤ s * (s + 1) / 2)
    (hdeg : ∀ v : Fin N, (univ.filter (fun w => ({v, w} : Finset (Fin N)) ∈ G)).card ≤ Δ)
    (A : Finset (Fin N)) (hA : s + Δ + 1 ≤ A.card) : b < 1 + A.card + NE G A := by
  have h1 := NE_lb G Δ hdeg A
  have h2 : ∑ j ∈ range (Δ + (s + 1)), (j - Δ) ≤ ∑ j ∈ range A.card, (j - Δ) :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
  rw [Finset.sum_range_add] at h2
  have h3 : ∑ x ∈ range (s + 1), (Δ + x - Δ) = ∑ x ∈ range (s + 1), x :=
    Finset.sum_congr rfl (fun x _ => by omega)
  have h4 := Finset.sum_range_id_mul_two (s + 1)
  have h5 : s * (s + 1) / 2 ≤ ∑ x ∈ range (s + 1), x := by
    rw [Nat.div_le_iff_le_mul_add_pred (by norm_num)]
    have : (s + 1) * (s + 1 - 1) = s * (s + 1) := by
      rw [Nat.add_sub_cancel, Nat.mul_comm]
    omega
  omega

end

open Finset

noncomputable section
open Classical

theorem df (m : ℕ) : ∀ j, j ≤ m → (2 * m) ^ j ≤ 2 ^ j * (2 * m).descFactorial j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h := ih (by omega)
    rw [Nat.descFactorial_succ, pow_succ, pow_succ]
    have h2 : 2 * m ≤ 2 * (2 * m - j) := by omega
    calc (2 * m) ^ j * (2 * m) ≤ (2 ^ j * (2 * m).descFactorial j) * (2 * (2 * m - j)) :=
          Nat.mul_le_mul h h2
      _ = 2 ^ j * 2 * ((2 * m - j) * (2 * m).descFactorial j) := by ring

theorem good_count {N : ℕ} (m : ℕ) (A : Finset (Fin N)) (hA : A.card ≤ m) :
    (2 * m) ^ N ≤ 2 ^ m * (univ.filter (fun h : Fin N → Fin (2 * m) => Set.InjOn h A)).card := by
  let α := {x // x ∈ A}
  let β := {x // x ∉ A}
  let C := Fin (2 * m)
  have e1 : {h : Fin N → C // Set.InjOn h A} ≃ {p : (α → C) × (β → C) // Function.Injective p.1} :=
    Equiv.subtypeEquiv (Equiv.piEquivPiSubtypeProd (· ∈ A) (fun _ => C)) (by
      intro h
      constructor
      · intro hi a b hab
        exact Subtype.ext (hi a.2 b.2 hab)
      · intro hi a ha b hb hab
        have := @hi ⟨a, ha⟩ ⟨b, hb⟩ hab
        exact congrArg Subtype.val this)
  have e2 : {p : (α → C) × (β → C) // Function.Injective p.1} ≃ (α ↪ C) × (β → C) :=
    Equiv.prodSubtypeFstEquivSubtypeProd.trans
      (Equiv.prodCongr (Equiv.subtypeInjectiveEquivEmbedding α C) (Equiv.refl _))
  have hc1 : (univ.filter (fun h : Fin N → C => Set.InjOn h A)).card =
      (2 * m).descFactorial A.card * Fintype.card (β → C) := by
    rw [← Fintype.card_subtype, Fintype.card_congr (e1.trans e2), Fintype.card_prod,
      Fintype.card_embedding_eq]
    simp [α, C]
  have hc2 : (2 * m) ^ N = (2 * m) ^ A.card * Fintype.card (β → C) := by
    have := Fintype.card_congr (Equiv.piEquivPiSubtypeProd (· ∈ A) (fun _ => C))
    rw [Fintype.card_prod] at this
    simp only [Fintype.card_pi, Fintype.card_fin, prod_const, card_univ] at this
    rw [Fintype.card_pi]
    simpa [α, β, C] using this
  rw [hc1, hc2]
  have h3 := df m A.card hA
  have h4 : 2 ^ A.card ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hA
  calc (2 * m) ^ A.card * Fintype.card (β → C)
      ≤ (2 ^ A.card * (2 * m).descFactorial A.card) * Fintype.card (β → C) := Nat.mul_le_mul_right _ h3
    _ ≤ (2 ^ m * (2 * m).descFactorial A.card) * Fintype.card (β → C) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4)
    _ = 2 ^ m * ((2 * m).descFactorial A.card * Fintype.card (β → C)) := by ring

theorem bern (k : ℕ) : ∀ n, k ^ (n + 1) + (n + 1) * k ^ n ≤ (k + 1) ^ (n + 1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : (k + 1) ^ (n + 1 + 1) = (k + 1) ^ (n + 1) * (k + 1) := pow_succ _ _
    have e2 : k ^ (n + 1 + 1) = k ^ (n + 1) * k := pow_succ _ _
    have e3 : k ^ (n + 1) = k ^ n * k := pow_succ _ _
    rw [e1, e2]
    nlinarith [Nat.zero_le (k ^ n), Nat.zero_le k]

theorem bern2 (n : ℕ) (hn : 1 ≤ n) : 2 * (n - 1) ^ n ≤ n ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h := bern k k
  have : k ^ (k + 1) = k * k ^ k := by rw [pow_succ, Nat.mul_comm]
  nlinarith [Nat.zero_le (k ^ k)]

end

open Finset

noncomputable section
open Classical

def Tg {N m : ℕ} (g : Fin m → Option (Fin N)) : Finset (Fin N) :=
  univ.filter (fun x => some x ∈ univ.image g)

theorem Tg_card {N m : ℕ} (g : Fin m → Option (Fin N)) : (Tg g).card ≤ m := by
  have : (Tg g).card ≤ (univ.image g).card :=
    Finset.card_le_card_of_injOn some (by
      intro x hx
      simp only [Tg, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
      exact hx) (by intro a _ b _ h; exact Option.some_injective _ h)
  exact le_trans this (le_trans Finset.card_image_le (by simp))

theorem cover {N m : ℕ} (T : Finset (Fin N)) (hT : T.card ≤ m) : ∃ g : Fin m → Option (Fin N), T ⊆ Tg g := by
  let e := T.equivFin
  refine ⟨fun i => if hi : i.val < T.card then some (e.symm ⟨i.val, hi⟩).val else none, ?_⟩
  intro x hx
  simp only [Tg, mem_filter, mem_univ, true_and, mem_image]
  refine ⟨⟨(e ⟨x, hx⟩).val, lt_of_lt_of_le (e ⟨x, hx⟩).isLt hT⟩, ?_⟩
  simp

theorem phf {N : ℕ} (m : ℕ) (hm : 1 ≤ m) :
    ∃ F : Fin (2 ^ m * (m * (Nat.log 2 (N + 1) + 1))) → Fin N → Fin (2 * m),
      ∀ T : Finset (Fin N), T.card ≤ m → ∃ i, Set.InjOn (F i) T := by
  set j := m * (Nat.log 2 (N + 1) + 1) with hj
  set n := 2 ^ m with hn
  set r := n * j with hr
  set Q := (2 * m) ^ N with hQ
  by_contra hcon
  push Not at hcon
  let bad := fun g : Fin m → Option (Fin N) =>
    univ.filter (fun h : Fin N → Fin (2 * m) => ¬ Set.InjOn h (Tg g))
  have hsub : (univ : Finset (Fin r → Fin N → Fin (2 * m))) ⊆
      univ.biUnion (fun g => Fintype.piFinset (fun _ : Fin r => bad g)) := by
    intro F _
    obtain ⟨T, hT, hF⟩ := hcon F
    obtain ⟨g, hg⟩ := cover T hT
    simp only [mem_biUnion, mem_univ, true_and, Fintype.mem_piFinset]
    refine ⟨g, fun i => ?_⟩
    simp only [bad, mem_filter, mem_univ, true_and]
    exact fun h => hF i (h.mono (by exact_mod_cast hg))
  have hcard := Finset.card_le_card hsub
  rw [card_univ, Fintype.card_pi] at hcard
  simp only [Fintype.card_pi, Fintype.card_fin, prod_const, card_univ] at hcard
  have hbad : ∀ g, n * (bad g).card ≤ (n - 1) * Q := by
    intro g
    have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin N → Fin (2 * m))))
      (fun h => Set.InjOn h (Tg g))
    have h2 := good_count m (Tg g) (Tg_card g)
    rw [card_univ, Fintype.card_pi] at h1
    simp only [Fintype.card_fin, prod_const, card_univ] at h1
    have h3 : n * ((univ.filter (fun h : Fin N → Fin (2 * m) => Set.InjOn h (Tg g))).card + (bad g).card) = n * Q := by
      rw [h1]
    rw [Nat.mul_add] at h3
    rw [← hn] at h2
    rw [Nat.sub_one_mul]
    apply Nat.le_sub_of_add_le
    omega
  have hsum := le_trans hcard (Finset.card_biUnion_le)

  have hsum2 : (Q ^ r) * n ^ r ≤ ((N + 1) ^ m) * (((n - 1) * Q) ^ r) := by
    have : ∑ g : Fin m → Option (Fin N), (Fintype.piFinset (fun _ : Fin r => bad g)).card * n ^ r ≤
        ∑ g : Fin m → Option (Fin N), ((n - 1) * Q) ^ r := by
      apply Finset.sum_le_sum
      intro g _
      rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, ← mul_pow, Nat.mul_comm]
      exact Nat.pow_le_pow_left (hbad g) r
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin,
      smul_eq_mul] at this
    calc Q ^ r * n ^ r ≤ (∑ g : Fin m → Option (Fin N), (Fintype.piFinset (fun _ : Fin r => bad g)).card) * n ^ r :=
          Nat.mul_le_mul_right _ (by simpa [hQ] using hsum)
      _ = ∑ g : Fin m → Option (Fin N), (Fintype.piFinset (fun _ : Fin r => bad g)).card * n ^ r := by
          rw [Finset.sum_mul]
      _ ≤ _ := this
  have hQpos : 0 < Q ^ r := by
    apply pow_pos; rw [hQ]; apply pow_pos; omega
  have hmain : n ^ r ≤ (N + 1) ^ m * (n - 1) ^ r := by
    apply Nat.le_of_mul_le_mul_right _ hQpos
    calc n ^ r * Q ^ r = Q ^ r * n ^ r := by ring
      _ ≤ (N + 1) ^ m * ((n - 1) * Q) ^ r := hsum2
      _ = (N + 1) ^ m * (n - 1) ^ r * Q ^ r := by rw [mul_pow]; ring
  have hn2 : 2 ≤ n := by
    rw [hn]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hb := bern2 n (by omega)
  have hb2 : 2 ^ j * (n - 1) ^ r ≤ n ^ r := by
    rw [show (n - 1) ^ r = ((n - 1) ^ n) ^ j by rw [hr, pow_mul],
      show n ^ r = (n ^ n) ^ j by rw [hr, pow_mul], ← mul_pow]
    exact Nat.pow_le_pow_left hb j
  have hpos : 0 < (n - 1) ^ r := pow_pos (by omega) r
  have h2j : 2 ^ j ≤ (N + 1) ^ m := by
    apply Nat.le_of_mul_le_mul_right _ hpos
    exact le_trans hb2 hmain
  have hlt : (N + 1) ^ m < 2 ^ j := by
    rw [hj, Nat.mul_comm, pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by norm_num) (N + 1)) (by omega)
  omega

end

open Finset

noncomputable section
open Classical

variable {N : ℕ} (G : Finset (Finset (Fin N)))

def pairs (X : Finset (Fin N)) : Finset (Fin N × Fin N) :=
  (X ×ˢ (univ : Finset (Fin N))).filter (fun p => ({p.1, p.2} : Finset (Fin N)) ∈ G)

def NX (X : Finset (Fin N)) : Finset (Fin N) := (pairs G X).image Prod.snd

def hist {C : ℕ} (h : Fin N → Fin C) (X : Finset (Fin N)) : Multiset (Fin C) :=
  (pairs G X).val.map (fun p => h p.2)

theorem count_hist {C : ℕ} (h : Fin N → Fin C) (X : Finset (Fin N)) (κ : Fin C) :
    Multiset.count κ (hist G h X) = ((pairs G X).filter (fun p => κ = h p.2)).card := by
  unfold hist
  rw [Multiset.count_map]
  rfl

theorem pairs_card (Δ : ℕ) (hdeg : ∀ v : Fin N, (univ.filter (fun w => ({v, w} : Finset (Fin N)) ∈ G)).card ≤ Δ)
    (X : Finset (Fin N)) : (pairs G X).card ≤ Δ * X.card := by
  apply Finset.card_le_mul_card_image_of_maps_to (f := Prod.fst)
  · intro p hp
    simp only [pairs, mem_filter, mem_product] at hp
    exact hp.1.1
  · intro x _
    refine le_trans (Finset.card_le_card_of_injOn Prod.snd ?_ ?_) (hdeg x)
    · intro p hp
      simp only [pairs, coe_filter, mem_filter, mem_product, Set.mem_ofPred_eq] at hp
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      rw [← hp.2]; exact hp.1.2
    · intro p hp q hq hpq
      simp only [pairs, coe_filter, mem_filter, mem_product, Set.mem_ofPred_eq] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) hpq

theorem cross_le {C : ℕ} (h : Fin N → Fin C) (X : Finset (Fin N)) (y : Fin N) :
    (X.filter (fun u => ({y, u} : Finset (Fin N)) ∈ G)).card ≤ Multiset.count (h y) (hist G h X) := by
  rw [count_hist]
  apply Finset.card_le_card_of_injOn (fun u => (u, y))
  · intro u hu
    simp only [coe_filter, Set.mem_ofPred_eq] at hu
    simp only [pairs, coe_filter, mem_filter, mem_product, mem_univ, and_true, Set.mem_ofPred_eq]
    exact ⟨hu.1, by rw [Finset.pair_comm]; exact hu.2⟩
  · intro a _ c _ hac
    exact congrArg Prod.fst hac

theorem cross_eq {C : ℕ} (h : Fin N → Fin C) (X Y : Finset (Fin N)) (y : Fin N) (hy : y ∈ Y)
    (hinj : Set.InjOn h ↑(NX G X ∪ Y)) :
    Multiset.count (h y) (hist G h X) = (X.filter (fun u => ({y, u} : Finset (Fin N)) ∈ G)).card := by
  apply le_antisymm _ (cross_le G h X y)
  rw [count_hist]
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro p hp
    simp only [coe_filter, Set.mem_ofPred_eq] at hp
    have hp1 := hp.1
    simp only [pairs, mem_filter, mem_product] at hp1
    have hw : p.2 = y := by
      apply hinj
      · simp only [coe_union, Set.mem_union, mem_coe, NX, mem_image]
        exact Or.inl ⟨p, hp.1, rfl⟩
      · simp only [coe_union, Set.mem_union, mem_coe]
        exact Or.inr hy
      · exact hp.2.symm
    simp only [coe_filter, Set.mem_ofPred_eq]
    refine ⟨hp1.1.1, ?_⟩
    rw [Finset.pair_comm, ← hw]; exact hp1.2
  · intro p hp q hq hpq
    simp only [coe_filter, Set.mem_ofPred_eq] at hp hq
    have hp1 := hp.1
    have hq1 := hq.1
    simp only [pairs, mem_filter, mem_product] at hp1 hq1
    have hpw : p.2 = y := by
      apply hinj
      · simp only [coe_union, Set.mem_union, mem_coe, NX, mem_image]
        exact Or.inl ⟨p, hp.1, rfl⟩
      · simp only [coe_union, Set.mem_union, mem_coe]; exact Or.inr hy
      · exact hp.2.symm
    have hqw : q.2 = y := by
      apply hinj
      · simp only [coe_union, Set.mem_union, mem_coe, NX, mem_image]
        exact Or.inl ⟨q, hq.1, rfl⟩
      · simp only [coe_union, Set.mem_union, mem_coe]; exact Or.inr hy
      · exact hq.2.symm
    exact Prod.ext hpq (hpw.trans hqw.symm)

theorem nb_eq (X : Finset (Fin N)) (y : Fin N) :
    nb G y X = X.card - (X.filter (fun u => ({y, u} : Finset (Fin N)) ∈ G)).card := by
  unfold nb
  have := Finset.card_filter_add_card_filter_not (s := X) (fun u => ({y, u} : Finset (Fin N)) ∈ G)
  omega

theorem NE_le (X : Finset (Fin N)) : NE G X ≤ X.card * X.card := by
  unfold NE
  rw [pc2]
  calc ((X.powersetCard 2).filter (fun e => e ∉ G)).card ≤ (X.powersetCard 2).card := card_filter_le _ _
    _ = X.card.choose 2 := card_powersetCard 2 X
    _ ≤ X.card * X.card := by
      rw [Nat.choose_two_right]
      exact le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

theorem pw (m : ℕ) : m * (m * m + 1) ≤ 4 ^ m := by
  rcases Nat.lt_or_ge m 2 with h | h
  · obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · norm_num
    · norm_num
  · induction m, h using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ]
      nlinarith

end

open Finset

noncomputable section
open Classical

theorem main_core (N Δ s b : ℕ) (hb : b ≤ s * (s + 1) / 2) (G : Finset (Finset (Fin N)))
    (hdeg : ∀ v : Fin N, (univ.filter (fun w => ({v, w} : Finset (Fin N)) ∈ G)).card ≤ Δ)
    (price : Finset (Fin N) → ℕ) (hprice : ∀ A, price A = 1 + A.card + NE G A) (S : Finset (Fin N)) :
    ∃ M : ℕ, M ≤ 2 + 2 ^ (6 * ((Δ + 1) * (s + Δ + 1))) * (1 + ((Δ + 1) * (s + Δ + 1)) * (1 + Nat.log 2 (N + 1))) ∧
      ∃ L R : Fin M → Finset (Fin N) → Prop,
        ∀ X Y : Finset (Fin N), X ⊆ S → Disjoint S Y →
          (b < price (X ∪ Y) ↔ ∃ i, L i X ∧ R i Y) := by
  obtain ⟨t, ht⟩ : ∃ t, t = s + Δ + 1 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (Δ + 1) * (s + Δ + 1) := ⟨_, rfl⟩
  rw [← hm]
  have hmt : m = (Δ + 1) * t := by rw [hm, ht]
  have ht1 : 1 ≤ t := by omega
  have htm : t ≤ m := by rw [hmt]; nlinarith
  have hm1 : 1 ≤ m := by omega
  obtain ⟨F, hF⟩ := phf (N := N) m hm1
  let r := 2 ^ m * (m * (Nat.log 2 (N + 1) + 1))
  let T' := Fin r × Sym (Option (Fin (2 * m))) (m - 1) × Fin t × Fin (m * m + 1)
  let U := Option (Option T')
  let pad : (Fin N → Fin (2 * m)) → Finset (Fin N) → Multiset (Option (Fin (2 * m))) := fun h X =>
    (hist G h X).map some + Multiset.replicate (m - 1 - Multiset.card (hist G h X)) none
  have hpad : ∀ h X κ, Multiset.count (some κ) (pad h X) = Multiset.count κ (hist G h X) := by
    intro h X κ
    simp only [pad, Multiset.count_add, Multiset.count_map_eq_count' _ _ (Option.some_injective _),
      Multiset.count_replicate]
    simp
  let LU : U → Finset (Fin N) → Prop := fun u X => match u with
    | none => t ≤ X.card
    | some none => True
    | some (some (i, c, a, p)) => X.card = a.val ∧ price X = p.val ∧ (c : Multiset _) = pad (F i) X
  let RU : U → Finset (Fin N) → Prop := fun u Y => match u with
    | none => True
    | some none => t ≤ Y.card
    | some (some (i, c, a, p)) =>
        b < p.val + price Y - 1 + ∑ y ∈ Y, (a.val - Multiset.count (some (F i y)) (c : Multiset _))
  let e := (Fintype.equivFin U).symm
  refine ⟨Fintype.card U, ?_, fun i => LU (e i), fun i => RU (e i), ?_⟩
  · have hS : Fintype.card (Sym (Option (Fin (2 * m))) (m - 1)) ≤ 2 ^ (3 * m) := by
      rw [Sym.card_sym_eq_choose]
      refine le_trans (Nat.choose_le_two_pow _ _) (Nat.pow_le_pow_right (by norm_num) ?_)
      simp only [Fintype.card_option, Fintype.card_fin]
      omega
    have hU : Fintype.card U =
        r * Fintype.card (Sym (Option (Fin (2 * m))) (m - 1)) * (t * (m * m + 1)) + 2 := by
      simp only [U, T', Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
      ring
    rw [hU]
    have h1 : t * (m * m + 1) ≤ 2 ^ (2 * m) := by
      have := le_trans (Nat.mul_le_mul_right (m * m + 1) htm) (pw m)
      rwa [show (4:ℕ) ^ m = 2 ^ (2 * m) by rw [pow_mul]; norm_num] at this
    have h2 : r * Fintype.card (Sym (Option (Fin (2 * m))) (m - 1)) * (t * (m * m + 1)) ≤
        r * 2 ^ (3 * m) * 2 ^ (2 * m) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left r hS) h1
    have h3 : r * 2 ^ (3 * m) * 2 ^ (2 * m) = 2 ^ (6 * m) * (m * (Nat.log 2 (N + 1) + 1)) := by
      simp only [r]
      rw [show 6 * m = m + 3 * m + 2 * m by ring, pow_add, pow_add]
      ring
    have h4 : m * (Nat.log 2 (N + 1) + 1) ≤ 1 + m * (1 + Nat.log 2 (N + 1)) := by
      rw [Nat.add_comm (Nat.log 2 (N + 1)) 1]; omega
    have h5 := Nat.mul_le_mul_left (2 ^ (6 * m)) h4
    omega
  · intro X Y hX hY
    have hXY : Disjoint X Y := Finset.disjoint_of_subset_left hX hY
    have hunion : price (X ∪ Y) + 1 = price X + price Y + CN G X Y := by
      rw [hprice, hprice, hprice, NE_union G X Y hXY, Finset.card_union_of_disjoint hXY]
      ring
    have hpY : 1 ≤ price Y := by rw [hprice]; omega
    constructor
    · intro hov
      by_cases hXb : t ≤ X.card
      · refine ⟨Fintype.equivFin U none, ?_, ?_⟩
        · show LU (e (Fintype.equivFin U none)) X
          rw [Equiv.symm_apply_apply]
          exact hXb
        · show RU (e (Fintype.equivFin U none)) Y
          rw [Equiv.symm_apply_apply]
          trivial
      by_cases hYb : t ≤ Y.card
      · refine ⟨Fintype.equivFin U (some none), ?_, ?_⟩
        · show LU (e (Fintype.equivFin U (some none))) X
          rw [Equiv.symm_apply_apply]
          trivial
        · show RU (e (Fintype.equivFin U (some none))) Y
          rw [Equiv.symm_apply_apply]
          exact hYb
      push Not at hXb hYb
      have hpc := pairs_card G Δ hdeg X
      have hXd : Δ * X.card ≤ Δ * (t - 1) := Nat.mul_le_mul_left Δ (by omega)
      have hkey : Δ * (t - 1) + (t - 1) + 1 ≤ m := by
        rw [hmt]
        obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        nlinarith
      have hT : (NX G X ∪ Y).card ≤ m := by
        have := Finset.card_union_le (NX G X) Y
        have h7 : (NX G X).card ≤ (pairs G X).card := by unfold NX; exact Finset.card_image_le
        omega
      obtain ⟨i, hi⟩ := hF (NX G X ∪ Y) hT
      have hhc : Multiset.card (hist G (F i) X) ≤ m - 1 := by
        simp only [hist, Multiset.card_map, Finset.card_val]
        omega
      have hcard : Multiset.card (pad (F i) X) = m - 1 := by
        simp only [pad, Multiset.card_add, Multiset.card_map, Multiset.card_replicate]
        omega
      have hpX : price X < m * m + 1 := by
        rw [hprice]
        have := NE_le G X
        have : X.card + 1 ≤ m := by omega
        nlinarith
      refine ⟨Fintype.equivFin U (some (some (i, ⟨pad (F i) X, hcard⟩, ⟨X.card, hXb⟩, ⟨price X, hpX⟩))),
        ?_, ?_⟩
      · show LU (e (Fintype.equivFin U _)) X
        rw [Equiv.symm_apply_apply]
        exact ⟨rfl, rfl, rfl⟩
      · show RU (e (Fintype.equivFin U _)) Y
        rw [Equiv.symm_apply_apply]
        show b < price X + price Y - 1 + ∑ y ∈ Y, (X.card - Multiset.count (some (F i y)) (pad (F i) X))
        have hsum : ∑ y ∈ Y, (X.card - Multiset.count (some (F i y)) (pad (F i) X)) = CN G X Y := by
          unfold CN
          apply Finset.sum_congr rfl
          intro y hy
          rw [hpad, cross_eq G (F i) X Y y hy hi, nb_eq]
        rw [hsum]
        omega
    · rintro ⟨i, hL, hR⟩
      generalize e i = u at hL hR
      rcases u with _ | _ | ⟨i, c, a, p⟩
      · have hL' : t ≤ X.card := hL
        have := big G Δ s b hb hdeg (X ∪ Y)
          (by rw [← ht]; exact le_trans hL' (Finset.card_le_card Finset.subset_union_left))
        rw [hprice]; exact this
      · have hR' : t ≤ Y.card := hR
        have := big G Δ s b hb hdeg (X ∪ Y)
          (by rw [← ht]; exact le_trans hR' (Finset.card_le_card Finset.subset_union_right))
        rw [hprice]; exact this
      · obtain ⟨ha, hp, hc⟩ := hL
        have hR' : b < p.val + price Y - 1 +
            ∑ y ∈ Y, (a.val - Multiset.count (some (F i y)) (c : Multiset _)) := hR
        have hle : ∑ y ∈ Y, (a.val - Multiset.count (some (F i y)) (c : Multiset _)) ≤ CN G X Y := by
          unfold CN
          apply Finset.sum_le_sum
          intro y _
          rw [hc, hpad, nb_eq, ← ha]
          exact Nat.sub_le_sub_left (cross_le G (F i) X y) _
        omega

end

end PEqualNP.Outside.L_pcx_662

theorem PEqualNP.Outside.L_pcx_662 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ N Δ s b : ℕ, b ≤ s*(s+1)/2 →
  ∀ G : Finset (Finset (Fin N)), (∀ e ∈ G, e.card = 2) →
    (∀ v : Fin N, ((Finset.univ : Finset (Fin N)).filter
      (fun w => ({v,w} : Finset (Fin N)) ∈ G)).card ≤ Δ) →
    let price := fun A : Finset (Fin N) => 1 + A.card +
      (A.powerset.filter (fun e => e.card = 2 ∧ e ∉ G)).card
    let m := (Δ+1)*(s+Δ+1)
    ∀ S : Finset (Fin N), ∃ M : ℕ,
      M ≤ 2 + 2^(6*m)*(1 + m*(1 + Nat.log 2 (N+1))) ∧
      ∃ L R : Fin M → Finset (Fin N) → Prop,
        ∀ X Y : Finset (Fin N), X ⊆ S → Disjoint S Y →
          (b < price (X ∪ Y) ↔ ∃ i, L i X ∧ R i Y)) := by
  intro N Δ s b hb G _ hdeg price m S
  convert PEqualNP.Outside.L_pcx_662.main_core N Δ s b hb G (fun v => by convert hdeg v) price
    (fun A => by
      show 1 + A.card + _ = _
      unfold PEqualNP.Outside.L_pcx_662.NE
      congr 2
      ext x
      simp only [Finset.mem_filter]) S
