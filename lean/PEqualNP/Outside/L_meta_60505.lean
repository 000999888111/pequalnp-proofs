import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60505_aux

open Finset
open scoped Classical

noncomputable section

def cyl {v : Nat} (U : Finset (Fin v)) (p : Fin v → Bool) : Finset (Fin v → Bool) :=
  univ.filter fun s => ∀ i ∈ U, s i = p i

lemma mem_cyl {v : Nat} {U : Finset (Fin v)} {p s : Fin v → Bool} :
    s ∈ cyl U p ↔ ∀ i ∈ U, s i = p i := by
  simp [cyl]

lemma card_cyl {v : Nat} (U : Finset (Fin v)) (p : Fin v → Bool) :
    (cyl U p).card = 2 ^ (v - U.card) := by
  let e : ↥(cyl U p) ≃ (↥(Uᶜ) → Bool) :=
    { toFun := fun s i => s.val i.val
      invFun := fun w =>
        ⟨fun i => if hi : i ∈ U then p i else w ⟨i, mem_compl.mpr hi⟩,
          mem_cyl.mpr fun i hi => dif_pos hi⟩
      left_inv := by
        intro s
        apply Subtype.ext
        funext i
        by_cases hi : i ∈ U
        · simpa only [dif_pos hi] using ((mem_cyl.mp s.property) i hi).symm
        · simp only [dif_neg hi]
      right_inv := by
        intro w
        funext i
        exact dif_neg (mem_compl.mp i.property) }
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, card_compl, Fintype.card_fin]
    using Fintype.card_congr e

lemma bool_aux {b c : Bool} (h1 : c ≠ b) (h2 : (!c) ≠ b) : False := by
  cases b <;> cases c <;> simp_all

lemma bool_aux2 {c : Bool} (h : (!c) = c) : False := by
  cases c <;> simp at h

def rows {v m : Nat} (enc : (Fin v → Bool) → Finset (Fin m)) (l : Fin m) :
    Finset (Fin v → Bool) :=
  univ.filter fun s => l ∈ enc s

lemma mem_rows {v m : Nat} {enc : (Fin v → Bool) → Finset (Fin m)} {l : Fin m}
    {s : Fin v → Bool} : s ∈ rows enc l ↔ l ∈ enc s := by
  simp [rows]

def center {v m : Nat} (enc : (Fin v → Bool) → Finset (Fin m)) (l : Fin m) : Fin v → Bool :=
  if h : (rows enc l).Nonempty then h.choose else fun _ => false

def scope {v m : Nat} (enc : (Fin v → Bool) → Finset (Fin m)) (l : Fin m) : Finset (Fin v) :=
  univ.filter fun i => ∀ s ∈ rows enc l, s i = center enc l i

lemma center_mem {v m : Nat} (enc : (Fin v → Bool) → Finset (Fin m)) (l : Fin m)
    (h : (rows enc l).Nonempty) : center enc l ∈ rows enc l := by
  simpa only [center, dif_pos h] using h.choose_spec

lemma center_cyl {v m : Nat} (enc : (Fin v → Bool) → Finset (Fin m)) (l : Fin m) :
    center enc l ∈ cyl (scope enc l) (center enc l) :=
  mem_cyl.mpr fun _ _ => rfl

lemma rows_sub {v m : Nat} (enc : (Fin v → Bool) → Finset (Fin m)) (l : Fin m) :
    rows enc l ⊆ cyl (scope enc l) (center enc l) := by
  intro s hs
  apply mem_cyl.mpr
  intro i hi
  exact (mem_filter.mp hi).2 s hs

lemma scope_sup {v m : Nat} (enc : (Fin v → Bool) → Finset (Fin m)) (l : Fin m)
    (X : Finset (Fin v)) (p : Fin v → Bool)
    (hne : (rows enc l).Nonempty) (h : rows enc l ⊆ cyl X p) : X ⊆ scope enc l := by
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _, fun s hs => ?_⟩
  exact (mem_cyl.mp (h hs) i hi).trans (mem_cyl.mp (h (center_mem enc l hne)) i hi).symm

lemma bad_sub {v m : Nat} {enc : (Fin v → Bool) → Finset (Fin m)} {X : Finset (Fin v)}
    {pat : Fin v → Bool} {B : Finset (Fin m)}
    (hmatch : ∀ s : Fin v → Bool, (∀ i ∈ X, s i = pat i) ↔ ¬ Disjoint (enc s) B)
    {k : Fin m} (hk : k ∈ B) : rows enc k ⊆ cyl X pat := by
  intro t ht
  exact mem_cyl.mpr ((hmatch t).mpr (not_disjoint_iff.mpr ⟨k, mem_rows.mp ht, hk⟩))

lemma bad_cover {v m : Nat} {enc : (Fin v → Bool) → Finset (Fin m)} {X : Finset (Fin v)}
    {pat : Fin v → Bool} {B : Finset (Fin m)}
    (hmatch : ∀ s : Fin v → Bool, (∀ i ∈ X, s i = pat i) ↔ ¬ Disjoint (enc s) B)
    {t : Fin v → Bool} (ht : ∀ i ∈ X, t i = pat i) : ∃ k ∈ B, t ∈ rows enc k := by
  obtain ⟨k, hkt, hkB⟩ := not_disjoint_iff.mp ((hmatch t).mp ht)
  exact ⟨k, hkB, mem_rows.mpr hkt⟩

def good {v m : Nat} (enc : (Fin v → Bool) → Finset (Fin m)) (r : Nat) (l : Fin m) : Prop :=
  (rows enc l).Nonempty ∧ ((scope enc l).card = r ∨ (scope enc l).card = r+1)

def active {v m : Nat} (enc : (Fin v → Bool) → Finset (Fin m)) (r : Nat) (s : Fin v → Bool) :
    Finset (Fin m) :=
  univ.filter fun l => good enc r l ∧ s ∈ cyl (scope enc l) (center enc l)

def cost {v m : Nat} (enc : (Fin v → Bool) → Finset (Fin m)) (r : Nat) (s : Fin v → Bool) : Nat :=
  ∑ l ∈ active enc r s, 2 ^ (scope enc l).card

lemma hcover {v m r : Nat} (enc : (Fin v → Bool) → Finset (Fin m)) (s : Fin v → Bool)
    (X : Finset (Fin v)) (hxcard : X.card = r) (B : Finset (Fin m)) (hB : B.card ≤ 2)
    (hmatch : ∀ t : Fin v → Bool, (∀ i ∈ X, t i = s i) ↔ ¬ Disjoint (enc t) B) :
    ∃ l ∈ active enc r s, X ⊆ scope enc l := by
  have hsub (l : Fin m) (hl : l ∈ B) : rows enc l ⊆ cyl X s := bad_sub hmatch hl
  have hmin (l : Fin m) (hl : l ∈ B) (hne : (rows enc l).Nonempty) :
      r ≤ (scope enc l).card := by
    rw [← hxcard]
    exact card_le_card (scope_sup enc l X s hne (hsub l hl))
  by_cases hex : ∃ l ∈ B, (rows enc l).Nonempty ∧ (scope enc l).card = r
  · obtain ⟨l, hl, hne, hc⟩ := hex
    have hs := scope_sup enc l X s hne (hsub l hl)
    have heq : X = scope enc l := eq_of_subset_of_card_le hs (by omega)
    refine ⟨l, mem_filter.mpr ⟨mem_univ _, ⟨hne, Or.inl hc⟩, ?_⟩, hs⟩
    exact mem_cyl.mpr (fun i hi =>
      (mem_cyl.mp (hsub l hl (center_mem enc l hne)) i (heq ▸ hi)).symm)
  obtain ⟨l, hls, hlB⟩ := not_disjoint_iff.mp ((hmatch s).mp (fun _ _ => rfl))
  have hls' : s ∈ rows enc l := mem_rows.mpr hls
  have hlne : (rows enc l).Nonempty := ⟨s, hls'⟩
  have hlarge (k : Fin m) (hk : k ∈ B) (hne : (rows enc k).Nonempty) :
      r+1 ≤ (scope enc k).card := by
    have := hmin k hk hne
    have : (scope enc k).card ≠ r := fun h => hex ⟨k, hk, hne, h⟩
    omega
  have hsv (k : Fin m) : (scope enc k).card ≤ v := by
    simpa using card_le_card (subset_univ (scope enc k))
  have hc : (scope enc l).card = r+1 := by
    by_contra hne
    have hlbig := hlarge l hlB hlne
    have hlv := hsv l
    let K := 2 ^ (v - (r+1))
    have hbound (k : Fin m) (hk : k ∈ B) : (rows enc k).card ≤ K := by
      by_cases hn : (rows enc k).Nonempty
      · calc
          (rows enc k).card ≤ (cyl (scope enc k) (center enc k)).card := card_le_card (rows_sub enc k)
          _ = 2 ^ (v - (scope enc k).card) := card_cyl _ _
          _ ≤ K := Nat.pow_le_pow_right (by omega) (by have := hlarge k hk hn; omega)
      · simp [not_nonempty_iff_eq_empty.mp hn]
    have hstrict : (rows enc l).card < K := by
      calc
        (rows enc l).card ≤ (cyl (scope enc l) (center enc l)).card := card_le_card (rows_sub enc l)
        _ = 2 ^ (v - (scope enc l).card) := card_cyl _ _
        _ < K := Nat.pow_lt_pow_right (by omega) (by omega)
    have hu : cyl X s ⊆ B.biUnion (rows enc) := by
      intro t ht
      obtain ⟨k, hkB, hkt⟩ := bad_cover hmatch (mem_cyl.mp ht)
      exact mem_biUnion.mpr ⟨k, hkB, hkt⟩
    have hpow : 2 ^ (v-r) = 2 * K := by
      have he : v-r = (v-(r+1))+1 := by omega
      rw [he, pow_succ, Nat.mul_comm]
    have hcontr : 2 * K < 2 * K := calc
      2 * K = (cyl X s).card := by rw [card_cyl, hxcard, hpow]
      _ ≤ (B.biUnion (rows enc)).card := card_le_card hu
      _ ≤ ∑ k ∈ B, (rows enc k).card := card_biUnion_le
      _ < ∑ _k ∈ B, K := sum_lt_sum hbound ⟨l, hlB, hstrict⟩
      _ = B.card * K := by simp
      _ ≤ 2 * K := Nat.mul_le_mul_right _ hB
    exact (Nat.lt_irrefl _) hcontr
  exact ⟨l, mem_filter.mpr ⟨mem_univ _, ⟨hlne, Or.inr hc⟩, rows_sub enc l hls'⟩,
    scope_sup enc l X s hlne (hsub l hlB)⟩

lemma sum_cost {v m : Nat} (enc : (Fin v → Bool) → Finset (Fin m)) (r : Nat) :
    ∑ s : Fin v → Bool, cost enc r s = ∑ l : Fin m, if good enc r l then 2^v else 0 := by
  have hcalc : ∑ s : Fin v → Bool, cost enc r s =
      ∑ l : Fin m, ∑ s : Fin v → Bool,
        if good enc r l ∧ s ∈ cyl (scope enc l) (center enc l) then 2^(scope enc l).card else 0 := by
    simp only [cost, active, sum_filter]
    exact sum_comm
  rw [hcalc]
  apply sum_congr rfl
  intro l _
  by_cases hg : good enc r l
  · simp only [hg, true_and, if_true]
    rw [← sum_filter]
    simp only [filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul, card_cyl]
    have hle : (scope enc l).card ≤ v := by
      simpa using card_le_card (subset_univ (scope enc l))
    rw [← pow_add, Nat.sub_add_cancel hle]
  · simp [hg]

lemma filter_sub_eq {v : Nat} (r : Nat) (U : Finset (Fin v)) :
    ((univ : Finset (Fin v)).powersetCard r).filter (fun X => X ⊆ U) = U.powersetCard r := by
  ext X
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
  tauto

lemma cnt_sum {v m : Nat} (enc : (Fin v → Bool) → Finset (Fin m)) (r : Nat) (s : Fin v → Bool) :
    ∑ X ∈ (univ : Finset (Fin v)).powersetCard r,
        ((active enc r s).filter (fun l => X ⊆ scope enc l)).card
      = ∑ l ∈ active enc r s, ((scope enc l).card).choose r := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [← card_filter, filter_sub_eq, card_powersetCard]

lemma choose_bound {r u : Nat} (hr : 1 ≤ r) (hu : u = r ∨ u = r+1) :
    2^(r+1) * u.choose r ≤ (r+1) * 2^u := by
  rcases hu with rfl | rfl
  · rw [Nat.choose_self, pow_succ, mul_one, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [Nat.choose_succ_self_right, Nat.mul_comm]

lemma choose_strict {r u : Nat} (hr : 2 ≤ r) (hu : u = r ∨ u = r+1)
    (h : 2^(r+1) * u.choose r = (r+1) * 2^u) : u = r+1 := by
  rcases hu with rfl | rfl
  · exfalso
    rw [Nat.choose_self, pow_succ, mul_one] at h
    have hp : 0 < 2^u := by positivity
    nlinarith
  · rfl

theorem forward {v r m : Nat} (hr : 2 ≤ r)
    (enc : (Fin v → Bool) → Finset (Fin m))
    (henc : ∀ X ∈ (univ : Finset (Fin v)).powersetCard r, ∀ pat : Fin v → Bool,
      ∃ bad : Finset (Fin m), bad.card ≤ 2 ∧
        ∀ s : Fin v → Bool, (∀ i ∈ X, s i = pat i) ↔ ¬ Disjoint (enc s) bad) :
    2^(r+1) * ((univ : Finset (Fin v)).powersetCard r).card ≤ (r+1) * m ∧
    ((r+1) * m = 2^(r+1) * ((univ : Finset (Fin v)).powersetCard r).card →
      (∀ l, good enc r l) ∧
      (∀ s, ∀ X ∈ (univ : Finset (Fin v)).powersetCard r,
        ((active enc r s).filter (fun l => X ⊆ scope enc l)).card = 1) ∧
      (∀ s, ∀ l ∈ active enc r s, (scope enc l).card = r+1)) := by
  have hcnt : ∀ s, ∀ X ∈ (univ : Finset (Fin v)).powersetCard r,
      1 ≤ ((active enc r s).filter (fun l => X ⊆ scope enc l)).card := by
    intro s X hX
    obtain ⟨B, hB, hmatch⟩ := henc X hX s
    obtain ⟨l, hl, hsub⟩ := hcover enc s X (mem_powersetCard.mp hX).2 B hB hmatch
    exact card_pos.mpr ⟨l, mem_filter.mpr ⟨hl, hsub⟩⟩
  have hA : ∀ s, ((univ : Finset (Fin v)).powersetCard r).card ≤
      ∑ l ∈ active enc r s, ((scope enc l).card).choose r := by
    intro s
    rw [← cnt_sum enc r s]
    calc ((univ : Finset (Fin v)).powersetCard r).card
        = ∑ X ∈ (univ : Finset (Fin v)).powersetCard r, 1 := by simp
      _ ≤ _ := sum_le_sum (hcnt s)
  have hB' : ∀ s, ∑ l ∈ active enc r s, 2^(r+1) * ((scope enc l).card).choose r ≤
      ∑ l ∈ active enc r s, (r+1) * 2^(scope enc l).card := by
    intro s
    apply sum_le_sum
    intro l hl
    exact choose_bound (by omega) (mem_filter.mp hl).2.1.2
  have hcostmul : ∀ s, (r+1) * cost enc r s = ∑ l ∈ active enc r s, (r+1) * 2^(scope enc l).card := by
    intro s
    rw [cost, mul_sum]
  have hper : ∀ s, 2^(r+1) * ((univ : Finset (Fin v)).powersetCard r).card ≤ (r+1) * cost enc r s := by
    intro s
    calc 2^(r+1) * ((univ : Finset (Fin v)).powersetCard r).card
        ≤ 2^(r+1) * ∑ l ∈ active enc r s, ((scope enc l).card).choose r :=
          Nat.mul_le_mul_left _ (hA s)
      _ = ∑ l ∈ active enc r s, 2^(r+1) * ((scope enc l).card).choose r := by rw [mul_sum]
      _ ≤ _ := hB' s
      _ = _ := (hcostmul s).symm
  have hg : ∀ l : Fin m, (if good enc r l then 2^v else 0) ≤ 2^v := fun l => by
    split_ifs
    exacts [le_rfl, Nat.zero_le _]
  have hgood_le : ∑ l : Fin m, (if good enc r l then 2^v else 0) ≤ m * 2^v := by
    calc _ ≤ ∑ _l : Fin m, 2^v := sum_le_sum (fun l _ => hg l)
      _ = m * 2^v := by simp
  have htot : ∑ s, (r+1) * cost enc r s = (r+1) * ∑ l : Fin m, (if good enc r l then 2^v else 0) := by
    rw [← mul_sum, sum_cost]
  have hconst : ∑ _s : Fin v → Bool, 2^(r+1) * ((univ : Finset (Fin v)).powersetCard r).card =
      2^v * (2^(r+1) * ((univ : Finset (Fin v)).powersetCard r).card) := by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, smul_eq_mul]
  have hlow : ∑ s : Fin v → Bool, 2^(r+1) * ((univ : Finset (Fin v)).powersetCard r).card ≤
      ∑ s, (r+1) * cost enc r s :=
    sum_le_sum (fun s _ => hper s)
  have hpos : 0 < 2^v := by positivity
  refine ⟨?_, ?_⟩
  · have h1 : 2^v * (2^(r+1) * ((univ : Finset (Fin v)).powersetCard r).card) ≤
        2^v * ((r+1) * m) := by
      calc 2^v * (2^(r+1) * ((univ : Finset (Fin v)).powersetCard r).card)
          = ∑ _s : Fin v → Bool, 2^(r+1) * ((univ : Finset (Fin v)).powersetCard r).card := hconst.symm
        _ ≤ ∑ s, (r+1) * cost enc r s := hlow
        _ = (r+1) * ∑ l : Fin m, (if good enc r l then 2^v else 0) := htot
        _ ≤ (r+1) * (m * 2^v) := Nat.mul_le_mul_left _ hgood_le
        _ = 2^v * ((r+1) * m) := by ring
    exact Nat.le_of_mul_le_mul_left h1 hpos
  · intro heq
    have hup : ∑ s, (r+1) * cost enc r s ≤
        ∑ _s : Fin v → Bool, 2^(r+1) * ((univ : Finset (Fin v)).powersetCard r).card := by
      calc ∑ s, (r+1) * cost enc r s
          = (r+1) * ∑ l : Fin m, (if good enc r l then 2^v else 0) := htot
        _ ≤ (r+1) * (m * 2^v) := Nat.mul_le_mul_left _ hgood_le
        _ = 2^v * ((r+1) * m) := by ring
        _ = _ := by rw [heq, hconst]
    have hsumeq := le_antisymm hlow hup
    have hterm : ∀ s, 2^(r+1) * ((univ : Finset (Fin v)).powersetCard r).card =
        (r+1) * cost enc r s := fun s =>
      (sum_eq_sum_iff_of_le (fun s _ => hper s)).mp hsumeq s (mem_univ s)
    have hgoodsum : ∑ l : Fin m, (if good enc r l then 2^v else 0) = ∑ _l : Fin m, 2^v := by
      have h2 : (r+1) * ∑ l : Fin m, (if good enc r l then 2^v else 0) = (r+1) * (m * 2^v) := by
        rw [← htot, ← hsumeq, hconst, ← heq]
        ring
      have h3 := Nat.eq_of_mul_eq_mul_left (by omega) h2
      rw [h3]
      simp
    have hgoodall : ∀ l, good enc r l := by
      intro l
      have := (sum_eq_sum_iff_of_le (fun l _ => hg l)).mp hgoodsum l (mem_univ l)
      by_contra hn
      rw [if_neg hn] at this
      exact (pow_ne_zero v two_ne_zero) this.symm
    refine ⟨hgoodall, ?_, ?_⟩
    · intro s X hX
      have e1 : ((univ : Finset (Fin v)).powersetCard r).card =
          ∑ l ∈ active enc r s, ((scope enc l).card).choose r := by
        apply le_antisymm (hA s)
        have : 2^(r+1) * ∑ l ∈ active enc r s, ((scope enc l).card).choose r ≤
            2^(r+1) * ((univ : Finset (Fin v)).powersetCard r).card := by
          rw [mul_sum, hterm s, hcostmul s]
          exact hB' s
        exact Nat.le_of_mul_le_mul_left this (by positivity)
      have e2 : ∑ X ∈ (univ : Finset (Fin v)).powersetCard r, 1 =
          ∑ X ∈ (univ : Finset (Fin v)).powersetCard r,
            ((active enc r s).filter (fun l => X ⊆ scope enc l)).card := by
        rw [cnt_sum enc r s, ← e1]
        simp
      exact ((sum_eq_sum_iff_of_le (hcnt s)).mp e2 X hX).symm
    · intro s l hl
      have e3 : ∑ l ∈ active enc r s, 2^(r+1) * ((scope enc l).card).choose r =
          ∑ l ∈ active enc r s, (r+1) * 2^(scope enc l).card := by
        apply le_antisymm (hB' s)
        calc ∑ l ∈ active enc r s, (r+1) * 2^(scope enc l).card
            = (r+1) * cost enc r s := (hcostmul s).symm
          _ = 2^(r+1) * ((univ : Finset (Fin v)).powersetCard r).card := (hterm s).symm
          _ ≤ 2^(r+1) * ∑ l ∈ active enc r s, ((scope enc l).card).choose r :=
              Nat.mul_le_mul_left _ (hA s)
          _ = _ := by rw [mul_sum]
      have hle : ∀ l ∈ active enc r s, 2^(r+1) * ((scope enc l).card).choose r ≤
          (r+1) * 2^(scope enc l).card := fun l hl =>
        choose_bound (by omega) (mem_filter.mp hl).2.1.2
      exact choose_strict hr (mem_filter.mp hl).2.1.2 ((sum_eq_sum_iff_of_le hle).mp e3 l hl)

theorem rigid {v r m : Nat} (hr : 2 ≤ r)
    (enc : (Fin v → Bool) → Finset (Fin m))
    (henc : ∀ X ∈ (univ : Finset (Fin v)).powersetCard r, ∀ pat : Fin v → Bool,
      ∃ bad : Finset (Fin m), bad.card ≤ 2 ∧
        ∀ s : Fin v → Bool, (∀ i ∈ X, s i = pat i) ↔ ¬ Disjoint (enc s) bad)
    (heq : (r+1) * m = 2^(r+1) * ((univ : Finset (Fin v)).powersetCard r).card) :
    ∃ (D : Finset (Finset (Fin v))) (sc : Fin m → Finset (Fin v)) (p : Fin m → Fin v → Bool),
      ((∀ U ∈ D, U.card = r+1) ∧
        ∀ X ∈ (univ : Finset (Fin v)).powersetCard r, ∃! U : Finset (Fin v), U ∈ D ∧ X ⊆ U) ∧
      (∀ j : Fin m, sc j ∈ D) ∧
      (∀ (j : Fin m) (s : Fin v → Bool), j ∈ enc s ↔ ∀ i ∈ sc j, s i = p j i) ∧
      ∀ U ∈ D, ∀ a : Fin v → Bool, ∃! j : Fin m, sc j = U ∧ ∀ i ∈ U, p j i = a i := by
  obtain ⟨-, htight⟩ := forward hr enc henc
  obtain ⟨hgood, hone, hsc0⟩ := htight heq
  have hne : ∀ l, (rows enc l).Nonempty := fun l => (hgood l).1
  have hact : ∀ s l, s ∈ cyl (scope enc l) (center enc l) → l ∈ active enc r s :=
    fun s l h => mem_filter.mpr ⟨mem_univ _, hgood l, h⟩
  have hsc : ∀ l, (scope enc l).card = r+1 := fun l =>
    hsc0 (center enc l) l (hact _ _ (center_cyl enc l))
  have huniq : ∀ s X, X ∈ (univ : Finset (Fin v)).powersetCard r → ∀ l1 l2,
      s ∈ cyl (scope enc l1) (center enc l1) → s ∈ cyl (scope enc l2) (center enc l2) →
      X ⊆ scope enc l1 → X ⊆ scope enc l2 → l1 = l2 := by
    intro s X hX l1 l2 h1 h2 hx1 hx2
    exact card_le_one.mp (hone s X hX).le l1 (mem_filter.mpr ⟨hact s l1 h1, hx1⟩) l2
      (mem_filter.mpr ⟨hact s l2 h2, hx2⟩)
  have hXmem : ∀ l, ∀ i0 ∈ scope enc l,
      (scope enc l).erase i0 ∈ (univ : Finset (Fin v)).powersetCard r := by
    intro l i0 hi0
    rw [mem_powersetCard]
    refine ⟨subset_univ _, ?_⟩
    rw [card_erase_of_mem hi0, hsc l]
    rfl
  have hsome : ∀ l, ∃ i0, i0 ∈ scope enc l := by
    intro l
    have : 0 < (scope enc l).card := by rw [hsc l]; omega
    exact card_pos.mp this
  have hrows : ∀ l, rows enc l = cyl (scope enc l) (center enc l) := by
    intro l
    apply Subset.antisymm (rows_sub enc l)
    intro t ht
    obtain ⟨i0, hi0⟩ := hsome l
    have hX := hXmem l i0 hi0
    obtain ⟨B, hB, hmatch⟩ := henc _ hX (center enc l)
    have htX : ∀ i ∈ (scope enc l).erase i0, t i = center enc l i := fun i hi =>
      mem_cyl.mp ht i (mem_of_mem_erase hi)
    obtain ⟨k, hkB, htk⟩ := bad_cover hmatch htX
    have hXk : (scope enc l).erase i0 ⊆ scope enc k :=
      scope_sup enc k _ _ (hne k) (bad_sub hmatch hkB)
    have hlk : l = k := huniq t _ hX l k ht (rows_sub enc k htk) (erase_subset _ _) hXk
    rw [hlk]
    exact htk
  have hflip : ∀ l, ∀ i0 ∈ scope enc l, ∃ k, scope enc k = scope enc l ∧
      ∀ i ∈ scope enc l, center enc k i = Function.update (center enc l) i0 (!center enc l i0) i := by
    intro l i0 hi0
    have hX := hXmem l i0 hi0
    obtain ⟨B, hB, hmatch⟩ := henc _ hX (center enc l)
    obtain ⟨t, ht⟩ : ∃ t, t = Function.update (center enc l) i0 (!center enc l i0) := ⟨_, rfl⟩
    have htX : ∀ i ∈ (scope enc l).erase i0, t i = center enc l i := by
      intro i hi
      rw [ht, Function.update_of_ne (ne_of_mem_erase hi)]
    obtain ⟨k, hkB, htk⟩ := bad_cover hmatch htX
    have htk' : ∀ i ∈ scope enc k, t i = center enc k i := mem_cyl.mp (rows_sub enc k htk)
    obtain ⟨k0, hk0B, hs0k0⟩ := bad_cover hmatch
      (fun i _ => rfl : ∀ i ∈ (scope enc l).erase i0, center enc l i = center enc l i)
    have hk0 : l = k0 := huniq (center enc l) _ hX l k0 (center_cyl enc l) (rows_sub enc k0 hs0k0)
      (erase_subset _ _) (scope_sup enc k0 _ _ (hne k0) (bad_sub hmatch hk0B))
    have hlB : l ∈ B := by rw [hk0]; exact hk0B
    have hti0 : t i0 = !center enc l i0 := by rw [ht, Function.update_self]
    have hkl : k ≠ l := by
      intro h
      rw [h] at htk
      have := mem_cyl.mp (rows_sub enc l htk) i0 hi0
      rw [hti0] at this
      exact bool_aux2 this
    have hsub : scope enc k ⊆ scope enc l := by
      intro i1 hi1
      by_contra hi1l
      have hi10 : i1 ≠ i0 := fun h => hi1l (by rw [h]; exact hi0)
      have hi1X : i1 ∉ (scope enc l).erase i0 := fun h => hi1l (mem_of_mem_erase h)
      obtain ⟨t', ht'⟩ : ∃ t', t' = Function.update t i1 (!t i1) := ⟨_, rfl⟩
      have ht'X : ∀ i ∈ (scope enc l).erase i0, t' i = center enc l i := by
        intro i hi
        have hne1 : i ≠ i1 := fun h => hi1X (by rw [← h]; exact hi)
        rw [ht', Function.update_of_ne hne1]
        exact htX i hi
      obtain ⟨k', hk'B, ht'k'⟩ := bad_cover hmatch ht'X
      have ht'i0 : t' i0 = !center enc l i0 := by
        rw [ht', Function.update_of_ne (Ne.symm hi10)]
        exact hti0
      have ht'i1 : t' i1 = !t i1 := by rw [ht', Function.update_self]
      have hk'l : k' ≠ l := by
        intro h
        rw [h] at ht'k'
        have := mem_cyl.mp (rows_sub enc l ht'k') i0 hi0
        rw [ht'i0] at this
        exact bool_aux2 this
      have hk'k : k' ≠ k := by
        intro h
        rw [h] at ht'k'
        have := mem_cyl.mp (rows_sub enc k ht'k') i1 hi1
        rw [ht'i1, ← htk' i1 hi1] at this
        exact bool_aux2 this
      have h3 : 2 < B.card :=
        two_lt_card.mpr ⟨l, hlB, k, hkB, k', hk'B, hkl.symm, hk'l.symm, hk'k.symm⟩
      omega
    have hkeq : scope enc k = scope enc l :=
      eq_of_subset_of_card_le hsub (by rw [hsc k, hsc l])
    refine ⟨k, hkeq, fun i hi => ?_⟩
    rw [← ht]
    exact (htk' i (by rw [hkeq]; exact hi)).symm
  have hreal : ∀ (a : Fin v → Bool) (d : Nat) (l : Fin m),
      ((scope enc l).filter (fun i => center enc l i ≠ a i)).card = d →
      ∃ j, scope enc j = scope enc l ∧ ∀ i ∈ scope enc l, center enc j i = a i := by
    intro a d
    induction d with
    | zero =>
      intro l hl
      refine ⟨l, rfl, fun i hi => ?_⟩
      by_contra hne'
      have hmem : i ∈ (scope enc l).filter (fun i => center enc l i ≠ a i) :=
        mem_filter.mpr ⟨hi, hne'⟩
      rw [card_eq_zero.mp hl] at hmem
      exact notMem_empty i hmem
    | succ d ih =>
      intro l hl
      have hpos : 0 < ((scope enc l).filter (fun i => center enc l i ≠ a i)).card := by
        rw [hl]; omega
      obtain ⟨i0, hi0⟩ := card_pos.mp hpos
      obtain ⟨hi0s, hi0a⟩ := mem_filter.mp hi0
      obtain ⟨k, hks, hkc⟩ := hflip l i0 hi0s
      have hfilt : (scope enc k).filter (fun i => center enc k i ≠ a i) =
          ((scope enc l).filter (fun i => center enc l i ≠ a i)).erase i0 := by
        ext i
        simp only [mem_filter, mem_erase, hks]
        constructor
        · rintro ⟨his, hia⟩
          have hii0 : i ≠ i0 := by
            intro hii
            rw [hii, hkc i0 hi0s, Function.update_self] at hia
            exact bool_aux hi0a hia
          refine ⟨hii0, his, ?_⟩
          rwa [hkc i his, Function.update_of_ne hii0] at hia
        · rintro ⟨hii0, his, hia⟩
          refine ⟨his, ?_⟩
          rwa [hkc i his, Function.update_of_ne hii0]
      obtain ⟨j, hjs, hjc⟩ := ih k (by rw [hfilt, card_erase_of_mem hi0, hl]; rfl)
      exact ⟨j, hjs.trans hks, fun i hi => hjc i (by rw [hks]; exact hi)⟩
  have hpatu : ∀ j1 j2 (a : Fin v → Bool), scope enc j1 = scope enc j2 →
      (∀ i ∈ scope enc j1, center enc j1 i = a i) →
      (∀ i ∈ scope enc j2, center enc j2 i = a i) → j1 = j2 := by
    intro j1 j2 a hs h1 h2
    obtain ⟨i0, hi0⟩ := hsome j1
    have hX := hXmem j1 i0 hi0
    refine huniq (center enc j1) _ hX j1 j2 (center_cyl enc j1) ?_ (erase_subset _ _)
      (by rw [← hs]; exact erase_subset _ _)
    exact mem_cyl.mpr fun i hi => (h1 i (by rw [hs]; exact hi)).trans (h2 i hi).symm
  have hstu : ∀ X ∈ (univ : Finset (Fin v)).powersetCard r, ∀ l1 l2,
      X ⊆ scope enc l1 → X ⊆ scope enc l2 → scope enc l1 = scope enc l2 := by
    intro X hX l1 l2 h1 h2
    obtain ⟨j, hjs, hjc⟩ := hreal (center enc l1) _ l2 rfl
    have hl1j : l1 = j := huniq (center enc l1) X hX l1 j (center_cyl enc l1)
      (mem_cyl.mpr fun i hi => (hjc i (by rw [← hjs]; exact hi)).symm) h1
      (by rw [hjs]; exact h2)
    rw [hl1j, hjs]
  refine ⟨univ.image (scope enc), scope enc, center enc, ⟨?_, ?_⟩,
    fun j => mem_image_of_mem _ (mem_univ j), ?_, ?_⟩
  · intro U hU
    obtain ⟨l, -, rfl⟩ := mem_image.mp hU
    exact hsc l
  · intro X hX
    have hpos : 0 < ((active enc r (fun _ => false)).filter (fun l => X ⊆ scope enc l)).card := by
      rw [hone (fun _ => false) X hX]
      omega
    obtain ⟨l, hl⟩ := card_pos.mp hpos
    refine ⟨scope enc l, ⟨mem_image_of_mem _ (mem_univ l), (mem_filter.mp hl).2⟩, ?_⟩
    rintro U ⟨hU, hXU⟩
    obtain ⟨l', -, rfl⟩ := mem_image.mp hU
    exact hstu X hX l' l hXU (mem_filter.mp hl).2
  · intro j s
    rw [← mem_rows, hrows j, mem_cyl]
  · intro U hU a
    obtain ⟨l, -, rfl⟩ := mem_image.mp hU
    obtain ⟨j, hjs, hjc⟩ := hreal a _ l rfl
    refine ⟨j, ⟨hjs, fun i hi => hjc i hi⟩, ?_⟩
    rintro j' ⟨hj's, hj'c⟩
    exact hpatu j' j a (hj's.trans hjs.symm) (fun i hi => hj'c i (by rw [← hj's]; exact hi))
      (fun i hi => hjc i (by rw [← hjs]; exact hi))

theorem backward {v r m : Nat} (D : Finset (Finset (Fin v))) (sc : Fin m → Finset (Fin v))
    (p : Fin m → Fin v → Bool)
    (hD : ∀ U ∈ D, U.card = r+1)
    (hst : ∀ X ∈ (univ : Finset (Fin v)).powersetCard r, ∃! U : Finset (Fin v), U ∈ D ∧ X ⊆ U)
    (hsD : ∀ j, sc j ∈ D)
    (hpat : ∀ U ∈ D, ∀ a : Fin v → Bool, ∃! j : Fin m, sc j = U ∧ ∀ i ∈ U, p j i = a i) :
    (r+1) * m = 2^(r+1) * ((univ : Finset (Fin v)).powersetCard r).card := by
  have hfib : ∀ U ∈ D, (univ.filter (fun j : Fin m => sc j = U)).card = 2^(r+1) := by
    intro U hU
    rw [← hD U hU]
    have hc : (univ : Finset (↥U → Bool)).card = 2^U.card := by
      simp [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    rw [← hc]
    apply card_bij (fun j _ => fun i : ↥U => p j i.val)
    · intro j _
      exact mem_univ _
    · intro j1 hj1 j2 hj2 h
      have hj1' := (mem_filter.mp hj1).2
      have hj2' := (mem_filter.mp hj2).2
      obtain ⟨j0, _, hj0u⟩ := hpat U hU (p j1)
      have e1 := hj0u j1 ⟨hj1', fun i _ => rfl⟩
      have e2 := hj0u j2 ⟨hj2', fun i hi => (congrFun h ⟨i, hi⟩).symm⟩
      rw [e1, e2]
    · intro w _
      obtain ⟨j, ⟨hjs, hjc⟩, _⟩ := hpat U hU (fun i => if h : i ∈ U then w ⟨i, h⟩ else false)
      refine ⟨j, mem_filter.mpr ⟨mem_univ _, hjs⟩, ?_⟩
      funext i
      rw [hjc i.val i.property, dif_pos i.property]
  have hm : m = ∑ U ∈ D, (univ.filter (fun j : Fin m => sc j = U)).card := by
    have := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin m))) (t := D) (f := sc)
      (fun j _ => hsD j)
    rw [card_univ, Fintype.card_fin] at this
    exact this
  have hm2 : m = D.card * 2^(r+1) := by
    rw [hm, sum_congr rfl hfib, sum_const, smul_eq_mul]
  have h1 : ∀ X ∈ (univ : Finset (Fin v)).powersetCard r, (D.filter (fun U => X ⊆ U)).card = 1 := by
    intro X hX
    obtain ⟨U, ⟨hU, hXU⟩, hu⟩ := hst X hX
    rw [card_eq_one]
    refine ⟨U, ?_⟩
    ext U'
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      exact hu U' ⟨h1, h2⟩
    · rintro rfl
      exact ⟨hU, hXU⟩
  have hL : ((univ : Finset (Fin v)).powersetCard r).card = D.card * (r+1) := by
    calc ((univ : Finset (Fin v)).powersetCard r).card
        = ∑ X ∈ (univ : Finset (Fin v)).powersetCard r, (D.filter (fun U => X ⊆ U)).card := by
          rw [sum_congr rfl h1]
          simp
      _ = ∑ U ∈ D, (((univ : Finset (Fin v)).powersetCard r).filter (fun X => X ⊆ U)).card := by
          simp only [card_filter]
          exact sum_comm
      _ = ∑ _U ∈ D, (r+1) := by
          apply sum_congr rfl
          intro U hU
          rw [filter_sub_eq, card_powersetCard, hD U hU, Nat.choose_succ_self_right]
      _ = D.card * (r+1) := by simp
  rw [hm2, hL]
  ring

end

end PEqualNP.Outside.L_meta_60505_aux

theorem PEqualNP.Outside.L_meta_60505 : (∀ v r : Nat,
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  2 ≤ r → r ≤ v →
  let I := Fin v
  let layer := (Finset.univ : Finset I).powersetCard r
  let steiner := fun D : Finset (Finset I) =>
    (∀ U ∈ D, U.card = r+1) ∧ ∀ X ∈ layer, ∃! U : Finset I, U ∈ D ∧ X ⊆ U
  ∀ (m : Nat) (enc : (I → Bool) → Finset (Fin m)),
    (∀ X ∈ layer, ∀ pat : I → Bool, ∃ bad : Finset (Fin m), bad.card ≤ 2 ∧
      ∀ s : I → Bool, (∀ i ∈ X, s i = pat i) ↔ ¬ Disjoint (enc s) bad) →
    2^(r+1)*layer.card ≤ (r+1)*m ∧
    ((r+1)*m = 2^(r+1)*layer.card ↔
      ∃ (D : Finset (Finset I)) (scope : Fin m → Finset I) (p : Fin m → I → Bool),
        steiner D ∧ (∀ j : Fin m, scope j ∈ D) ∧
        (∀ (j : Fin m) (s : I → Bool), j ∈ enc s ↔ ∀ i ∈ scope j, s i = p j i) ∧
        ∀ U ∈ D, ∀ a : I → Bool, ∃! j : Fin m, scope j = U ∧ ∀ i ∈ U, p j i = a i)) := by
  intro v r hr hrv I layer steiner m enc henc
  obtain ⟨hineq, -⟩ := PEqualNP.Outside.L_meta_60505_aux.forward hr enc henc
  refine ⟨hineq, ⟨fun heq => ?_, fun h => ?_⟩⟩
  · exact PEqualNP.Outside.L_meta_60505_aux.rigid hr enc henc heq
  · obtain ⟨D, sc, p, ⟨hD, hst⟩, hsD, -, hpat⟩ := h
    exact PEqualNP.Outside.L_meta_60505_aux.backward D sc p hD hst hsD hpat
