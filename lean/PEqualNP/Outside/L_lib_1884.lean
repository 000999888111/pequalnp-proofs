import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1884

def shiftF (n : Nat) (U : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n => ∃ y ∈ U, x.val = (y.val + 1) % n)

def shiftPt (n : Nat) (hn : 0 < n) (y : Fin n) : Fin n :=
  ⟨(y.val + 1) % n, Nat.mod_lt _ hn⟩

def predPt (n : Nat) (hn : 0 < n) (x : Fin n) : Fin n :=
  ⟨(x.val + n - 1) % n, Nat.mod_lt _ hn⟩

lemma shiftPt_predPt (n : Nat) (hn : 0 < n) (x : Fin n) :
    shiftPt n hn (predPt n hn x) = x := by
  apply Fin.ext
  simp only [shiftPt, predPt]
  have hx := x.isLt
  by_cases h0 : x.val = 0
  · simp [h0]
    have h2 : n - 1 + 1 = n := by omega
    rw [h2, Nat.mod_self]
  · have h1 : (x.val + n - 1) % n = x.val - 1 := by
      have : x.val + n - 1 = (x.val - 1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : x.val - 1 + 1 = x.val := by omega
    rw [h2, Nat.mod_eq_of_lt hx]

lemma predPt_shiftPt (n : Nat) (hn : 0 < n) (y : Fin n) :
    predPt n hn (shiftPt n hn y) = y := by
  apply Fin.ext
  simp only [shiftPt, predPt]
  have hy := y.isLt
  by_cases h1 : y.val + 1 = n
  · rw [h1, Nat.mod_self]
    have : 0 + n - 1 = n - 1 := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : y.val + 1 < n)]
    have : y.val + 1 + n - 1 = y.val + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy]

lemma shiftPt_inj (n : Nat) (hn : 0 < n) : Function.Injective (shiftPt n hn) := by
  intro a b h
  have := congrArg (predPt n hn) h
  simpa [predPt_shiftPt] using this

lemma mem_shiftF_iff (n : Nat) (hn : 0 < n) (U : Finset (Fin n)) (x : Fin n) :
    x ∈ shiftF n U ↔ predPt n hn x ∈ U := by
  simp only [shiftF, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have : shiftPt n hn y = x := Fin.ext hxy.symm
    rw [← this, predPt_shiftPt]
    exact hy
  · intro hx
    refine ⟨predPt n hn x, hx, ?_⟩
    have := congrArg Fin.val (shiftPt_predPt n hn x)
    exact this.symm

lemma shiftF_eq_image (n : Nat) (hn : 0 < n) (U : Finset (Fin n)) :
    shiftF n U = U.image (shiftPt n hn) := by
  ext x
  rw [mem_shiftF_iff n hn, Finset.mem_image]
  constructor
  · intro hx
    exact ⟨predPt n hn x, hx, shiftPt_predPt n hn x⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [predPt_shiftPt] using hy

lemma card_shiftF (n : Nat) (hn : 0 < n) (U : Finset (Fin n)) :
    (shiftF n U).card = U.card := by
  rw [shiftF_eq_image n hn, Finset.card_image_of_injective _ (shiftPt_inj n hn)]

lemma card_sdiff_shiftF_eq (n : Nat) (hn : 0 < n) (A : Finset (Fin n)) :
    (shiftF n A \ A).card = (A \ shiftF n A).card := by
  have h1 := Finset.card_sdiff_add_card_inter (shiftF n A) A
  have h2 := Finset.card_sdiff_add_card_inter A (shiftF n A)
  rw [Finset.inter_comm] at h1
  rw [card_shiftF n hn] at h1
  omega

lemma card_diff_adjacent_le_two (n : Nat) (hn : 0 < n) (A : Finset (Fin n))
    (hA : (A \ shiftF n A).card ≤ 1) :
    (Finset.univ.filter (fun x : Fin n => (x ∈ A) ≠ (shiftPt n hn x ∈ A))).card ≤ 2 := by
  have hsub : Finset.univ.filter (fun x : Fin n => (x ∈ A) ≠ (shiftPt n hn x ∈ A)) ⊆
      (A \ shiftF n A).image (predPt n hn) ∪ (shiftF n A \ A).image (predPt n hn) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    by_cases h1 : x ∈ A
    · right
      have h2 : shiftPt n hn x ∉ A := fun h => hx (by simp [h1, h])
      refine ⟨shiftPt n hn x, Finset.mem_sdiff.mpr ⟨?_, h2⟩, predPt_shiftPt n hn x⟩
      rw [mem_shiftF_iff n hn, predPt_shiftPt]
      exact h1
    · left
      have h2 : shiftPt n hn x ∈ A := by
        by_contra h2
        exact hx (by simp [h1, h2])
      refine ⟨shiftPt n hn x, Finset.mem_sdiff.mpr ⟨h2, ?_⟩, predPt_shiftPt n hn x⟩
      rw [mem_shiftF_iff n hn, predPt_shiftPt]
      exact h1
  have hle := Finset.card_le_card hsub
  have hu := Finset.card_union_le ((A \ shiftF n A).image (predPt n hn)) ((shiftF n A \ A).image (predPt n hn))
  have hi1 := Finset.card_image_le (s := A \ shiftF n A) (f := predPt n hn)
  have hi2 := Finset.card_image_le (s := shiftF n A \ A) (f := predPt n hn)
  have heq := card_sdiff_shiftF_eq n hn A
  omega

def arc (n : Nat) (hn : 0 < n) (x1 x2 : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun z : Fin n => (z.val + n - x1.val) % n < (x2.val + n - x1.val) % n)

lemma mem_arc_self (n : Nat) (hn : 0 < n) (x1 x2 : Fin n) (hne : x1 ≠ x2) :
    x1 ∈ arc n hn x1 x2 := by
  simp only [arc, Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 : (x1.val + n - x1.val) % n = 0 := by
    have : x1.val + n - x1.val = n := by omega
    rw [this, Nat.mod_self]
  rw [h1]
  have h2 : (x2.val + n - x1.val) % n ≠ 0 := by
    intro hz
    have hlt1 := x1.isLt
    have hlt2 := x2.isLt
    by_cases hle : x1.val ≤ x2.val
    · have : x2.val + n - x1.val = (x2.val - x1.val) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hz
      exact hne (Fin.ext (by omega))
    · have : (x2.val + n - x1.val) % n = x2.val + n - x1.val := Nat.mod_eq_of_lt (by omega)
      rw [this] at hz
      omega
  omega

lemma not_mem_arc_right (n : Nat) (hn : 0 < n) (x1 x2 : Fin n) :
    x2 ∉ arc n hn x1 x2 := by
  simp [arc]

lemma arc_shift_symmDiff (n : Nat) (hn : 0 < n) (x1 x2 : Fin n) (hne : x1 ≠ x2) (z : Fin n)
    (hz1 : z ≠ x1) (hz2 : z ≠ x2) :
    (z ∈ arc n hn x1 x2) ↔ (z ∈ shiftF n (arc n hn x1 x2)) := by
  rw [mem_shiftF_iff n hn]
  simp only [arc, Finset.mem_filter, Finset.mem_univ, true_and]
  have hdist : ∀ a b : Fin n, a ≠ b → (a.val + n - b.val) % n ≠ 0 := by
    intro a b hab hz
    have ha := a.isLt; have hb := b.isLt
    by_cases hle : b.val ≤ a.val
    · have : a.val + n - b.val = (a.val - b.val) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hz
      exact hab (Fin.ext (by omega))
    · rw [Nat.mod_eq_of_lt (by omega)] at hz; omega
  have hdz1 : (z.val + n - x1.val) % n ≠ 0 := hdist z x1 hz1
  have hpred : ((predPt n hn z).val + n - x1.val) % n = (z.val + n - x1.val) % n - 1 := by
    have hz := z.isLt; have hx1 := x1.isLt
    have hmod_pred : (predPt n hn z).val = if z.val = 0 then n - 1 else z.val - 1 := by
      simp only [predPt]
      split_ifs with hz0
      · rw [hz0]; simp
      · have : z.val + n - 1 = (z.val - 1) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod_pred]
    split_ifs with hz0
    · rw [hz0]
      have hx1_pos : 0 < x1.val := by
        by_contra h0; exact hz1 (Fin.ext (by omega))
      have hL : (n - 1 + n - x1.val) % n = n - x1.val - 1 := by
        have : n - 1 + n - x1.val = (n - x1.val - 1) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hR : (0 + n - x1.val) % n = n - x1.val := by rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [hL, hR]
    · by_cases hle : x1.val < z.val
      · have hL : (z.val - 1 + n - x1.val) % n = z.val - 1 - x1.val := by
          have : z.val - 1 + n - x1.val = (z.val - 1 - x1.val) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hR : (z.val + n - x1.val) % n = z.val - x1.val := by
          have : z.val + n - x1.val = (z.val - x1.val) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hL, hR]; omega
      · have hlt : z.val < x1.val := by
          by_contra hge; exact hz1 (Fin.ext (by omega))
        have hL : (z.val - 1 + n - x1.val) % n = z.val - 1 + n - x1.val := Nat.mod_eq_of_lt (by omega)
        have hR : (z.val + n - x1.val) % n = z.val + n - x1.val := Nat.mod_eq_of_lt (by omega)
        rw [hL, hR]; omega
  rw [hpred]
  have hneq : (z.val + n - x1.val) % n ≠ (x2.val + n - x1.val) % n := by
    intro heq
    have hz := z.isLt; have hx1 := x1.isLt; have hx2 := x2.isLt
    have hval : ∀ a : Fin n, (a.val + n - x1.val) % n = if x1.val ≤ a.val then a.val - x1.val else a.val + n - x1.val := by
      intro a; have ha := a.isLt
      split_ifs with hle
      · have : a.val + n - x1.val = (a.val - x1.val) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [hval z, hval x2] at heq
    split_ifs at heq <;> exact hz2 (Fin.ext (by omega))
  omega

lemma parity_gap_lemma (u k : Nat) (hu : 2 ≤ u) (hk : 0 < k)
    (P : Fin ((2 * k + 1) * u) → Finset (Fin (2 * u))) (live : Finset (Fin (2 * u)))
    (h1 : ∀ j, (P j \ shiftF (2 * u) (P j)).card ≤ 1)
    (h2 : ∀ x, (Finset.univ.filter (fun j => x ∈ P j)).card ≤ k + 1 + (if x ∈ live then 1 else 0))
    (h3 : ∀ U : Finset (Fin (2 * u)), U.Nonempty → U ≠ Finset.univ →
      2 * k + 1 ≤ (Finset.univ.filter (fun j =>
        (U ∩ P j).card % 2 ≠ (shiftF (2 * u) U ∩ P j).card % 2)).card) :
    ∃ c : Fin (2 * u), ∀ x : Fin (2 * u), x.val % 2 = c.val % 2 → x ≠ c → x ∈ live := by
  let n := 2 * u
  let r := 2 * k + 1
  have hn : 0 < n := by omega
  let load : Fin n → Nat := fun x => (Finset.univ.filter (fun j => x ∈ P j)).card
  have hsum_deg : ∑ x : Fin n, (Finset.univ.filter (fun j => (x ∈ P j) ≠ (shiftPt n hn x ∈ P j))).card ≤ r * n := by
    have hswap : ∑ x : Fin n, (Finset.univ.filter (fun j => (x ∈ P j) ≠ (shiftPt n hn x ∈ P j))).card =
        ∑ j : Fin (r * u), (Finset.univ.filter (fun x : Fin n => (x ∈ P j) ≠ (shiftPt n hn x ∈ P j))).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hswap]
    have hle : ∑ j : Fin (r * u), (Finset.univ.filter (fun x : Fin n => (x ∈ P j) ≠ (shiftPt n hn x ∈ P j))).card ≤
        ∑ _j : Fin (r * u), 2 :=
      Finset.sum_le_sum fun j _ => card_diff_adjacent_le_two n hn (P j) (h1 j)
    simpa [Finset.sum_const, n, r, mul_comm, mul_left_comm, mul_assoc] using hle
  have hdeg_ge : ∀ x : Fin n, r ≤ (Finset.univ.filter (fun j => (x ∈ P j) ≠ (shiftPt n hn x ∈ P j))).card := by
    intro x
    have hne : ({x} : Finset (Fin n)) ≠ Finset.univ := by
      intro heq
      have hc := congrArg Finset.card heq
      simp [n] at hc
      omega
    have hcut := h3 {x} (Finset.singleton_nonempty x) hne
    have hshift : shiftF n {x} = {shiftPt n hn x} := by
      rw [shiftF_eq_image n hn, Finset.image_singleton]
    rw [hshift] at hcut
    refine le_trans hcut (le_of_eq ?_)
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hx : x ∈ P j <;> by_cases hs : shiftPt n hn x ∈ P j <;> simp [hx, hs]
  have hdeg_eq : ∀ x : Fin n, (Finset.univ.filter (fun j => (x ∈ P j) ≠ (shiftPt n hn x ∈ P j))).card = r := by
    intro x
    by_contra hne
    have hgt : r < (Finset.univ.filter (fun j => (x ∈ P j) ≠ (shiftPt n hn x ∈ P j))).card :=
      lt_of_le_of_ne (hdeg_ge x) (Ne.symm hne)
    have hstrict : ∑ _y : Fin n, r < ∑ y : Fin n, (Finset.univ.filter (fun j => (y ∈ P j) ≠ (shiftPt n hn y ∈ P j))).card :=
      Finset.sum_lt_sum (fun y _ => hdeg_ge y) ⟨x, Finset.mem_univ x, hgt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hstrict
    rw [mul_comm] at hstrict
    omega
  have hparity_step : ∀ x : Fin n, load x % 2 ≠ load (shiftPt n hn x) % 2 := by
    intro x
    have hcount : load x + load (shiftPt n hn x) =
        (Finset.univ.filter (fun j => (x ∈ P j) ≠ (shiftPt n hn x ∈ P j))).card +
        2 * (Finset.univ.filter (fun j => x ∈ P j ∧ shiftPt n hn x ∈ P j)).card := by
      simp only [load, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      ext j
      by_cases hx : x ∈ P j <;> by_cases hs : shiftPt n hn x ∈ P j <;> simp [hx, hs]
    rw [hdeg_eq x] at hcount
    omega
  have hparity_all : ∀ x : Fin n, load x % 2 = (load ⟨0, hn⟩ + x.val) % 2 := by
    intro ⟨m, hm⟩
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : m < n := by omega
      have hstep := hparity_step ⟨m, hm'⟩
      have hsh : shiftPt n hn ⟨m, hm'⟩ = ⟨m + 1, hm⟩ := by
        apply Fin.ext; simp only [shiftPt]; exact Nat.mod_eq_of_lt hm
      rw [hsh] at hstep
      have hih := ih hm'
      dsimp only at hih ⊢
      omega
  have hpair : ∀ x1 x2 : Fin n, x1 ≠ x2 → r ≤ load x1 + load x2 := by
    intro x1 x2 hne
    let V := arc n hn x1 x2
    have hVne : V.Nonempty := ⟨x1, mem_arc_self n hn x1 x2 hne⟩
    have hVnu : V ≠ Finset.univ := fun heq => not_mem_arc_right n hn x1 x2 (by rw [show arc n hn x1 x2 = V from rfl, heq]; exact Finset.mem_univ x2)
    have hcut := h3 V hVne hVnu
    have hsub : Finset.univ.filter (fun j => (V ∩ P j).card % 2 ≠ (shiftF n V ∩ P j).card % 2) ⊆
        Finset.univ.filter (fun j => x1 ∈ P j) ∪ Finset.univ.filter (fun j => x2 ∈ P j) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hj ⊢
      by_contra hneither
      push_neg at hneither
      have heq : V ∩ P j = shiftF n V ∩ P j := by
        ext z
        simp only [Finset.mem_inter]
        constructor
        · rintro ⟨hzV, hzP⟩
          have hz1 : z ≠ x1 := fun h => hneither.1 (h ▸ hzP)
          have hz2 : z ≠ x2 := fun h => hneither.2 (h ▸ hzP)
          exact ⟨(arc_shift_symmDiff n hn x1 x2 hne z hz1 hz2).mp hzV, hzP⟩
        · rintro ⟨hzS, hzP⟩
          have hz1 : z ≠ x1 := fun h => hneither.1 (h ▸ hzP)
          have hz2 : z ≠ x2 := fun h => hneither.2 (h ▸ hzP)
          exact ⟨(arc_shift_symmDiff n hn x1 x2 hne z hz1 hz2).mpr hzS, hzP⟩
      rw [heq] at hj
      exact hj rfl
    exact le_trans hcut (le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _))
  let p : Nat := if load ⟨0, hn⟩ % 2 = (k + 2) % 2 then 0 else 1
  have hp_heavy : ∀ x : Fin n, x.val % 2 = p → load x % 2 = (k + 2) % 2 := by
    intro x hxp
    have := hparity_all x
    dsimp only [p] at hxp
    split_ifs at hxp with h0 <;> omega
  by_cases hex : ∃ c : Fin n, c.val % 2 = p ∧ c ∉ live
  · obtain ⟨c, hcp, hcl⟩ := hex
    refine ⟨c, fun x hxp hne => ?_⟩
    by_contra hxl
    have hc_le : load c ≤ k + 1 := by simpa [load, hcl] using h2 c
    have hx_le : load x ≤ k + 1 := by simpa [load, hxl] using h2 x
    have hc_par : load c % 2 = (k + 2) % 2 := hp_heavy c hcp
    have hx_par : load x % 2 = (k + 2) % 2 := hp_heavy x (hxp.trans hcp)
    have hsum := hpair c x hne.symm
    omega
  · push_neg at hex
    have hp_lt : p < n := by dsimp only [p]; split_ifs <;> omega
    refine ⟨⟨p, hp_lt⟩, fun x hxp _ => hex x (by dsimp only [p] at hxp ⊢; split_ifs at hxp ⊢ <;> omega)⟩

def canonSchedule (u k : Nat) (hu : 2 ≤ u) (c : Fin (2 * u)) :
    Fin ((2 * k + 1) * u) → Finset (Fin (2 * u)) :=
  fun j =>
    let n := 2 * u
    let hn : 0 < n := by omega
    let shiftBy : Finset (Fin n) → Finset (Fin n) := fun A =>
      A.image (fun x : Fin n => ⟨(x.val + c.val) % n, Nat.mod_lt _ hn⟩)
    if j.val < 2 * k * u then
      shiftBy {⟨j.val % n, Nat.mod_lt _ hn⟩}
    else
      let t := j.val - 2 * k * u
      if t = 0 then
        shiftBy {⟨1, by omega⟩, ⟨2, by omega⟩}
      else if ht1 : t + 1 < u then
        shiftBy {⟨2 * t, by omega⟩, ⟨2 * t + 1, by omega⟩, ⟨2 * t + 2, by omega⟩}
      else
        shiftBy {⟨2 * u - 2, by omega⟩, ⟨2 * u - 1, by omega⟩}

lemma canonSchedule_fits_zero (u k : Nat) (hu : 2 ≤ u) (hk : 0 < k) :
    let n := 2 * u
    let r := 2 * k + 1
    let P := canonSchedule u k hu ⟨0, by omega⟩
    let live : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x.val % 2 = 0 ∧ x.val ≠ 0)
    (∀ j, (P j \ shiftF n (P j)).card ≤ 1) ∧
    (∀ x, (Finset.univ.filter (fun j => x ∈ P j)).card ≤ k + 1 + (if x ∈ live then 1 else 0)) ∧
    (∀ U : Finset (Fin n), U.Nonempty → U ≠ Finset.univ →
      r ≤ (Finset.univ.filter (fun j =>
        (U ∩ P j).card % 2 ≠ (shiftF n U ∩ P j).card % 2)).card) := by
  intro n r P live
  have hn : 0 < n := by omega
  have hru : (2 * k + 1) * u = 2 * k * u + u := by ring
  have hru' : r * u = 2 * k * u + u := hru
  have hshift0 : ∀ A : Finset (Fin n),
      A.image (fun x : Fin n => (⟨(x.val + 0) % n, Nat.mod_lt _ hn⟩ : Fin n)) = A := by
    intro A; ext x; simp only [Finset.mem_image, add_zero]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have heq : (⟨y.val % n, Nat.mod_lt _ hn⟩ : Fin n) = y := Fin.ext (Nat.mod_eq_of_lt y.isLt)
      rwa [heq]
    · intro hx; exact ⟨x, hx, Fin.ext (Nat.mod_eq_of_lt x.isLt)⟩
  have hP_lt : ∀ j : Fin (r * u), j.val < 2 * k * u → P j = {⟨j.val % n, Nat.mod_lt _ hn⟩} := by
    intro j hj; simp only [P, canonSchedule, hj, ite_true]; exact hshift0 _
  have hP_ge : ∀ (t : Nat) (ht : t < u),
      P ⟨2 * k * u + t, by omega⟩ =
        if t = 0 then {⟨1, by omega⟩, ⟨2, by omega⟩}
        else if ht1 : t + 1 < u then {⟨2 * t, by omega⟩, ⟨2 * t + 1, by omega⟩, ⟨2 * t + 2, by omega⟩}
        else {⟨2 * u - 2, by omega⟩, ⟨2 * u - 1, by omega⟩} := by
    intro t ht
    simp only [P, canonSchedule]
    have hnot : ¬ (2 * k * u + t < 2 * k * u) := by omega
    simp only [hnot, ite_false, Nat.add_sub_cancel_left]
    split_ifs <;> exact hshift0 _
  refine ⟨?_, ?_, ?_⟩
  · intro j
    by_cases hj : j.val < 2 * k * u
    · rw [hP_lt j hj]
      exact le_trans (Finset.card_le_card Finset.sdiff_subset) (by simp)
    · let t := j.val - 2 * k * u
      have ht : t < u := by have := j.isLt; omega
      have hjeq : j = ⟨2 * k * u + t, by omega⟩ := Fin.ext (by dsimp only [t]; omega)
      rw [hjeq, hP_ge t ht]
      split_ifs with h0 h1
      · have hsub : ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)) \ shiftF n {⟨1, by omega⟩, ⟨2, by omega⟩} ⊆ {⟨1, by omega⟩} := by
          intro x hx
          rw [Finset.mem_sdiff, mem_shiftF_iff n hn] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx.1 with rfl | rfl
          · rfl
          · exfalso; apply hx.2; left; apply Fin.ext
            simp only [predPt]; have : 2 + n - 1 = 1 + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        exact le_trans (Finset.card_le_card hsub) (by simp)
      · have hsub : ({⟨2 * t, by omega⟩, ⟨2 * t + 1, by omega⟩, ⟨2 * t + 2, by omega⟩} : Finset (Fin n)) \
            shiftF n {⟨2 * t, by omega⟩, ⟨2 * t + 1, by omega⟩, ⟨2 * t + 2, by omega⟩} ⊆ {⟨2 * t, by omega⟩} := by
          intro x hx
          rw [Finset.mem_sdiff, mem_shiftF_iff n hn] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx.1 with rfl | rfl | rfl
          · rfl
          · exfalso; apply hx.2; left; apply Fin.ext
            simp only [predPt]; have : 2 * t + 1 + n - 1 = 2 * t + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · exfalso; apply hx.2; right; left; apply Fin.ext
            simp only [predPt]; have : 2 * t + 2 + n - 1 = (2 * t + 1) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        exact le_trans (Finset.card_le_card hsub) (by simp)
      · have hsub : ({⟨2 * u - 2, by omega⟩, ⟨2 * u - 1, by omega⟩} : Finset (Fin n)) \
            shiftF n {⟨2 * u - 2, by omega⟩, ⟨2 * u - 1, by omega⟩} ⊆ {⟨2 * u - 2, by omega⟩} := by
          intro x hx
          rw [Finset.mem_sdiff, mem_shiftF_iff n hn] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx.1 with rfl | rfl
          · rfl
          · exfalso; apply hx.2; left; apply Fin.ext
            simp only [predPt]; have : 2 * u - 1 + n - 1 = (2 * u - 2) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        exact le_trans (Finset.card_le_card hsub) (by simp)
  · intro x
    let S1 := Finset.univ.filter (fun j : Fin (r * u) => j.val < 2 * k * u ∧ x ∈ P j)
    let S2 := Finset.univ.filter (fun j : Fin (r * u) => 2 * k * u ≤ j.val ∧ x ∈ P j)
    have hsplit : (Finset.univ.filter (fun j => x ∈ P j)).card = S1.card + S2.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext j; simp only [S1, S2, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
        by_cases h : j.val < 2 * k * u <;> simp [h, Nat.le_of_not_lt]
      · rw [Finset.disjoint_left]; intro j h1 h2
        simp only [S1, S2, Finset.mem_filter] at h1 h2; omega
    have hS1 : S1.card = k := by
      have hbij : S1.card = (Finset.univ : Finset (Fin k)).card := by
        refine Finset.card_bij (fun (j : Fin (r * u)) hj => (⟨j.val / n, by
          have h := (Finset.mem_filter.mp hj).2.1
          rw [Nat.div_lt_iff_lt_mul hn]; dsimp only [n]; nlinarith⟩ : Fin k)) ?_ ?_ ?_
        · intro j _; exact Finset.mem_univ _
        · intro j1 hj1 j2 hj2 heq
          have h1 := (Finset.mem_filter.mp hj1).2
          have h2 := (Finset.mem_filter.mp hj2).2
          rw [hP_lt j1 h1.1, Finset.mem_singleton] at h1
          rw [hP_lt j2 h2.1, Finset.mem_singleton] at h2
          have hm1 : j1.val % n = x.val := (congrArg Fin.val h1.2).symm
          have hm2 : j2.val % n = x.val := (congrArg Fin.val h2.2).symm
          have hd : j1.val / n = j2.val / n := congrArg Fin.val heq
          have hdm1 := Nat.div_add_mod j1.val n
          have hdm2 := Nat.div_add_mod j2.val n
          rw [hd, hm1] at hdm1
          rw [hm2] at hdm2
          exact Fin.ext (by omega)
        · intro q _
          have hlt : q.val * n + x.val < r * u := by
            have hq := q.isLt; have hx := x.isLt; dsimp only [n, r] at hx ⊢; nlinarith
          refine ⟨⟨q.val * n + x.val, hlt⟩, ?_, ?_⟩
          · simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
            have hlt1 : q.val * n + x.val < 2 * k * u := by
              have := q.isLt; have := x.isLt; dsimp only [n]; nlinarith
            refine ⟨hlt1, ?_⟩
            rw [hP_lt _ hlt1, Finset.mem_singleton]
            apply Fin.ext; simp only [Nat.mul_add_mod_self_right]
            exact (Nat.mod_eq_of_lt x.isLt).symm
          · apply Fin.ext; simp only
            rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt x.isLt, add_zero]
      simpa using hbij
    have hS2 : S2.card ≤ 1 + (if x ∈ live then 1 else 0) := by
      have hsub : S2 ⊆ Finset.univ.filter (fun j : Fin (r * u) =>
          2 * k * u ≤ j.val ∧ (j.val - 2 * k * u = x.val / 2 ∨ j.val - 2 * k * u + 1 = x.val / 2)) := by
        intro j hj
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        refine ⟨hj.1, ?_⟩
        let t := j.val - 2 * k * u
        have ht : t < u := by have := j.isLt; omega
        have hjeq : j = ⟨2 * k * u + t, by omega⟩ := Fin.ext (by dsimp only [t]; omega)
        have hmem := hj.2
        rw [hjeq, hP_ge t ht] at hmem
        split_ifs at hmem with h0 h1
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with hx | hx <;> (have := congrArg Fin.val hx; dsimp only at this; omega)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with hx | hx | hx <;> (have := congrArg Fin.val hx; dsimp only at this; omega)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with hx | hx <;> (have := congrArg Fin.val hx; dsimp only at this; omega)
      by_cases hxl : x ∈ live
      · simp only [hxl, ite_true]
        have hsub2 : S2 ⊆ {⟨2 * k * u + x.val / 2, by have := x.isLt; omega⟩,
            ⟨2 * k * u + (x.val / 2 - 1), by have := x.isLt; omega⟩} := by
          intro j hj
          have h := hsub hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases h.2 with h1 | h2
          · left; exact Fin.ext (by dsimp only; omega)
          · right; exact Fin.ext (by dsimp only; omega)
        exact le_trans (Finset.card_le_card hsub2) (by exact le_trans (Finset.card_insert_le _ _) (by simp))
      · simp only [hxl, ite_false, add_zero]
        by_cases hx0 : x.val = 0
        · have hemp : S2 = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro j hj
            have h := (Finset.mem_filter.mp hj).2
            let t := j.val - 2 * k * u
            have ht : t < u := by have := j.isLt; omega
            have hjeq : j = ⟨2 * k * u + t, by omega⟩ := Fin.ext (by dsimp only [t]; omega)
            have hmem := h.2
            rw [hjeq, hP_ge t ht] at hmem
            split_ifs at hmem with h0 h1
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with hx | hx <;> (have := congrArg Fin.val hx; dsimp only at this; omega)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with hx | hx | hx <;> (have := congrArg Fin.val hx; dsimp only at this; omega)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with hx | hx <;> (have := congrArg Fin.val hx; dsimp only at this; omega)
          rw [hemp]; simp
        · have hxodd : x.val % 2 = 1 := by
            simp only [live, Finset.mem_filter, Finset.mem_univ, true_and] at hxl
            omega
          have hsub1 : S2 ⊆ {⟨2 * k * u + x.val / 2, by have := x.isLt; omega⟩} := by
            intro j hj
            have h := (Finset.mem_filter.mp hj).2
            let t := j.val - 2 * k * u
            have ht : t < u := by have := j.isLt; omega
            have hjeq : j = ⟨2 * k * u + t, by omega⟩ := Fin.ext (by dsimp only [t]; omega)
            have hmem := h.2
            rw [hjeq, hP_ge t ht] at hmem
            rw [Finset.mem_singleton]
            split_ifs at hmem with h0 h1
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with hx | hx <;> (have := congrArg Fin.val hx; dsimp only at this; exact Fin.ext (by dsimp only [t]; omega))
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with hx | hx | hx <;> (have := congrArg Fin.val hx; dsimp only at this; exact Fin.ext (by dsimp only [t]; omega))
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with hx | hx <;> (have := congrArg Fin.val hx; dsimp only at this; exact Fin.ext (by dsimp only [t]; omega))
          exact le_trans (Finset.card_le_card hsub1) (by simp)
    omega
  · intro U hUne hUnu
    let C1 := Finset.univ.filter (fun j : Fin (r * u) => j.val < 2 * k * u ∧
      (U ∩ P j).card % 2 ≠ (shiftF n U ∩ P j).card % 2)
    let C2 := Finset.univ.filter (fun j : Fin (r * u) => 2 * k * u ≤ j.val ∧
      (U ∩ P j).card % 2 ≠ (shiftF n U ∩ P j).card % 2)
    have hsplit : (Finset.univ.filter (fun j => (U ∩ P j).card % 2 ≠ (shiftF n U ∩ P j).card % 2)).card =
        C1.card + C2.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext j; simp only [C1, C2, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
        by_cases h : j.val < 2 * k * u <;> simp [h, Nat.le_of_not_lt]
      · rw [Finset.disjoint_left]; intro j h1 h2
        simp only [C1, C2, Finset.mem_filter] at h1 h2; omega
    let B := Finset.univ.filter (fun x : Fin n => (x ∈ U) ≠ (x ∈ shiftF n U))
    have hC1 : C1.card = k * B.card := by
      have hbij : C1.card = ((Finset.univ : Finset (Fin k)) ×ˢ B).card := by
        refine Finset.card_bij (fun (j : Fin (r * u)) hj => ((⟨j.val / n, by
          have h := (Finset.mem_filter.mp hj).2.1
          rw [Nat.div_lt_iff_lt_mul hn]; dsimp only [n]; nlinarith⟩ : Fin k), (⟨j.val % n, Nat.mod_lt _ hn⟩ : Fin n))) ?_ ?_ ?_
        · intro j hj
          have h := (Finset.mem_filter.mp hj).2
          rw [Finset.mem_product]
          refine ⟨Finset.mem_univ _, ?_⟩
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
          have hne := h.2
          rw [hP_lt j h.1] at hne
          by_cases hu1 : (⟨j.val % n, Nat.mod_lt _ hn⟩ : Fin n) ∈ U <;>
            by_cases hu2 : (⟨j.val % n, Nat.mod_lt _ hn⟩ : Fin n) ∈ shiftF n U <;>
            simp [hu1, hu2] at hne ⊢
        · intro j1 _ j2 _ heq
          have hd : j1.val / n = j2.val / n := congrArg (fun p => p.1.val) heq
          have hm : j1.val % n = j2.val % n := congrArg (fun p => p.2.val) heq
          have hdm1 := Nat.div_add_mod j1.val n
          have hdm2 := Nat.div_add_mod j2.val n
          rw [hd, hm] at hdm1
          exact Fin.ext (by omega)
        · intro ⟨q, x⟩ hqx
          rw [Finset.mem_product] at hqx
          have hB := (Finset.mem_filter.mp hqx.2).2
          have hlt : q.val * n + x.val < r * u := by
            have hq := q.isLt; have hx := x.isLt; dsimp only [n, r] at hx ⊢; nlinarith
          have hlt1 : q.val * n + x.val < 2 * k * u := by
            have hq := q.isLt; have hx := x.isLt; dsimp only [n] at hx ⊢; nlinarith
          refine ⟨⟨q.val * n + x.val, hlt⟩, ?_, ?_⟩
          · simp only [C1, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨hlt1, ?_⟩
            rw [hP_lt _ hlt1]
            have hmod : (⟨(q.val * n + x.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = x :=
              Fin.ext (by dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt x.isLt])
            rw [hmod]
            by_cases hu1 : x ∈ U <;> by_cases hu2 : x ∈ shiftF n U <;> simp [hu1, hu2] at hB ⊢
          · apply Prod.ext
            · apply Fin.ext; simp only; rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt x.isLt, add_zero]
            · apply Fin.ext; simp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt x.isLt]
      simpa [Finset.card_product] using hbij
    have hB_even : B.card % 2 = 0 := by
      have h1 : B = (U \ shiftF n U) ∪ (shiftF n U \ U) := by
        ext x; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff]
        by_cases h1 : x ∈ U <;> by_cases h2 : x ∈ shiftF n U <;> simp [h1, h2]
      rw [h1, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1),
        card_sdiff_shiftF_eq n hn]
      omega
    have hB_pos : 0 < B.card := by
      by_contra h0
      have hBe : B = ∅ := Finset.card_eq_zero.mp (by omega)
      have hall : ∀ x : Fin n, x ∈ U ↔ shiftPt n hn x ∈ U := by
        intro x
        have hnot : shiftPt n hn x ∉ B := by rw [hBe]; simp
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_not, mem_shiftF_iff n hn, predPt_shiftPt] at hnot
        exact Iff.of_eq hnot.symm
      obtain ⟨x0, hx0⟩ := hUne
      have hwalk : ∀ m : Nat, (⟨(x0.val + m) % n, Nat.mod_lt _ hn⟩ : Fin n) ∈ U := by
        intro m
        induction m with
        | zero =>
          have heq : (⟨(x0.val + 0) % n, Nat.mod_lt _ hn⟩ : Fin n) = x0 := Fin.ext (by simp [Nat.mod_eq_of_lt x0.isLt])
          exact heq.symm ▸ hx0
        | succ m ih =>
          have h := (hall ⟨(x0.val + m) % n, Nat.mod_lt _ hn⟩).mp ih
          have heq : shiftPt n hn ⟨(x0.val + m) % n, Nat.mod_lt _ hn⟩ = ⟨(x0.val + (m + 1)) % n, Nat.mod_lt _ hn⟩ := by
            apply Fin.ext; simp only [shiftPt]; rw [Nat.mod_add_mod, add_assoc]
          exact heq ▸ h
      apply hUnu
      ext y
      simp only [Finset.mem_univ, iff_true]
      have h := hwalk (y.val + n - x0.val)
      have heq : (⟨(x0.val + (y.val + n - x0.val)) % n, Nat.mod_lt _ hn⟩ : Fin n) = y := by
        apply Fin.ext; dsimp only
        have hx0lt := x0.isLt; have hylt := y.isLt
        have : x0.val + (y.val + n - x0.val) = y.val + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hylt]
      exact heq ▸ h
    by_cases hB4 : 4 ≤ B.card
    · rw [hsplit, hC1]; dsimp only [r]; nlinarith
    · have hB2 : B.card = 2 := by omega
      have hC2_pos : 0 < C2.card := by
        have hmem_t : ∀ (t : Nat) (ht : t < u),
            let j : Fin (r * u) := ⟨2 * k * u + t, by omega⟩
            let e1 : Fin n := if t = 0 then ⟨0, hn⟩ else ⟨2 * t - 1, by omega⟩
            let e2 : Fin n := if t = 0 then ⟨2, by omega⟩ else if ht1 : t + 1 < u then ⟨2 * t + 2, by omega⟩ else ⟨2 * u - 1, by omega⟩
            ((U ∩ P j).card % 2 ≠ (shiftF n U ∩ P j).card % 2) ↔ ((e1 ∈ U) ≠ (e2 ∈ U)) := by
          intro t ht
          dsimp only
          have hcard : ∀ (a b c : Fin n), a ≠ b → b ≠ c → a ≠ c →
              predPt n hn b = a → predPt n hn c = b →
              (((U ∩ {a, b, c}).card % 2 ≠ (shiftF n U ∩ {a, b, c}).card % 2) ↔ ((predPt n hn a ∈ U) ≠ (c ∈ U))) := by
            intro a b c hab hbc hac hpa hpb
            have ha1 : a ∈ shiftF n U ↔ predPt n hn a ∈ U := mem_shiftF_iff n hn U a
            have hb1 : b ∈ shiftF n U ↔ a ∈ U := by rw [mem_shiftF_iff n hn, hpa]
            have hc1 : c ∈ shiftF n U ↔ b ∈ U := by rw [mem_shiftF_iff n hn, hpb]
            have h1 : (U ∩ {a, b, c}).card = (if a ∈ U then 1 else 0) + (if b ∈ U then 1 else 0) + (if c ∈ U then 1 else 0) := by
              rw [Finset.inter_comm]
              by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> by_cases hc : c ∈ U <;>
                simp [ha, hb, hc, hab, hbc, hac, Finset.insert_inter_of_mem, Finset.insert_inter_of_notMem]
            have h2 : (shiftF n U ∩ {a, b, c}).card =
                (if predPt n hn a ∈ U then 1 else 0) + (if a ∈ U then 1 else 0) + (if b ∈ U then 1 else 0) := by
              rw [Finset.inter_comm]
              by_cases hp : predPt n hn a ∈ U <;> by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;>
                simp [ha1, hb1, hc1, hp, ha, hb, hab, hbc, hac, Finset.insert_inter_of_mem, Finset.insert_inter_of_notMem]
            rw [h1, h2]
            by_cases hp : predPt n hn a ∈ U <;> by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> by_cases hc : c ∈ U <;>
              simp [hp, ha, hb, hc]
          have hcard2 : ∀ (a b : Fin n), a ≠ b → predPt n hn b = a →
              (((U ∩ {a, b}).card % 2 ≠ (shiftF n U ∩ {a, b}).card % 2) ↔ ((predPt n hn a ∈ U) ≠ (b ∈ U))) := by
            intro a b hab hpa
            have ha1 : a ∈ shiftF n U ↔ predPt n hn a ∈ U := mem_shiftF_iff n hn U a
            have hb1 : b ∈ shiftF n U ↔ a ∈ U := by rw [mem_shiftF_iff n hn, hpa]
            have h1 : (U ∩ {a, b}).card = (if a ∈ U then 1 else 0) + (if b ∈ U then 1 else 0) := by
              rw [Finset.inter_comm]
              by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;>
                simp [ha, hb, hab, Finset.insert_inter_of_mem, Finset.insert_inter_of_notMem]
            have h2 : (shiftF n U ∩ {a, b}).card = (if predPt n hn a ∈ U then 1 else 0) + (if a ∈ U then 1 else 0) := by
              rw [Finset.inter_comm]
              by_cases hp : predPt n hn a ∈ U <;> by_cases ha : a ∈ U <;>
                simp [ha1, hb1, hp, ha, hab, Finset.insert_inter_of_mem, Finset.insert_inter_of_notMem]
            rw [h1, h2]
            by_cases hp : predPt n hn a ∈ U <;> by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> simp [hp, ha, hb]
          rw [hP_ge t ht]
          split_ifs with h0 h1
          · rw [hcard2 ⟨1, by omega⟩ ⟨2, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
              (by apply Fin.ext; simp only [predPt]; have h' : 2 + n - 1 = 1 + n := (by omega); rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])]
            have hp0 : predPt n hn ⟨1, by omega⟩ = ⟨0, hn⟩ := by
              apply Fin.ext; simp only [predPt]; have h' : 1 + n - 1 = n := (by omega); rw [h', Nat.mod_self]
            rw [hp0]
          · rw [hcard ⟨2 * t, by omega⟩ ⟨2 * t + 1, by omega⟩ ⟨2 * t + 2, by omega⟩
              (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
              (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
              (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
              (by apply Fin.ext; simp only [predPt]; have h' : 2 * t + 1 + n - 1 = 2 * t + n := (by omega); rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
              (by apply Fin.ext; simp only [predPt]; have h' : 2 * t + 2 + n - 1 = (2 * t + 1) + n := (by omega); rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])]
            have hp : predPt n hn ⟨2 * t, by omega⟩ = ⟨2 * t - 1, by omega⟩ := by
              apply Fin.ext; simp only [predPt]; have h' : 2 * t + n - 1 = (2 * t - 1) + n := (by omega); rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hp]
          · rw [hcard2 ⟨2 * u - 2, by omega⟩ ⟨2 * u - 1, by omega⟩
              (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
              (by apply Fin.ext; simp only [predPt]; have h' : 2 * u - 1 + n - 1 = (2 * u - 2) + n := (by omega); rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])]
            have hp : predPt n hn ⟨2 * u - 2, by omega⟩ = ⟨2 * t - 1, by omega⟩ := by
              apply Fin.ext; simp only [predPt]; have h' : 2 * u - 2 + n - 1 = (2 * t - 1) + n := (by omega); rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hp]
        by_contra hC2_0
        have hall_eq : ∀ (t : Nat) (ht : t < u),
            let e1 : Fin n := if t = 0 then ⟨0, hn⟩ else ⟨2 * t - 1, by omega⟩
            let e2 : Fin n := if t = 0 then ⟨2, by omega⟩ else if ht1 : t + 1 < u then ⟨2 * t + 2, by omega⟩ else ⟨2 * u - 1, by omega⟩
            (e1 ∈ U) ↔ (e2 ∈ U) := by
          intro t ht
          by_contra hne
          have hmem : (⟨2 * k * u + t, by omega⟩ : Fin (r * u)) ∈ C2 := by
            simp only [C2, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨by omega, (hmem_t t ht).mpr (by simpa using hne)⟩
          have : 0 < C2.card := Finset.card_pos.mpr ⟨_, hmem⟩
          omega
        let W : Finset (Fin n) := if (⟨0, hn⟩ : Fin n) ∈ U then Finset.univ \ U else U
        have hWne : W.Nonempty := by
          dsimp only [W]; split_ifs with h0
          · by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
            apply hUnu; ext x; simp only [Finset.mem_univ, iff_true]
            by_contra hx; exact Finset.notMem_empty x (he ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)
          · exact hUne
        have hW0 : (⟨0, hn⟩ : Fin n) ∉ W := by
          dsimp only [W]; split_ifs with h0 <;> simp [h0]
        have hW_eq : ∀ (t : Nat) (ht : t < u),
            let e1 : Fin n := if t = 0 then ⟨0, hn⟩ else ⟨2 * t - 1, by omega⟩
            let e2 : Fin n := if t = 0 then ⟨2, by omega⟩ else if ht1 : t + 1 < u then ⟨2 * t + 2, by omega⟩ else ⟨2 * u - 1, by omega⟩
            (e1 ∈ W) ↔ (e2 ∈ W) := by
          intro t ht; have h := hall_eq t ht
          by_cases h0 : (⟨0, hn⟩ : Fin n) ∈ U
          · simp only [W, h0, ite_true, Finset.mem_sdiff, Finset.mem_univ, true_and]; exact not_iff_not.mpr h
          · simp only [W, h0, ite_false]; exact h
        have hW_int : ∀ a b c : Fin n, a.val < b.val → b.val < c.val → a ∈ W → c ∈ W → b ∈ W := by
          intro a b c hab hbc haW hcW
          by_contra hbW
          have hBW : (Finset.univ.filter (fun x : Fin n => (x ∈ W) ≠ (x ∈ shiftF n W))).card = 2 := by
            convert hB2 using 2; ext x
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
            dsimp only [W]; split_ifs with h0
            · rw [mem_shiftF_iff n hn, mem_shiftF_iff n hn]
              by_cases h1 : x ∈ U <;> by_cases h2 : predPt n hn x ∈ U <;> simp [h1, h2]
            · rfl
          have hex_trans : ∀ (p q : Nat) (hp : p < q) (hq : q < n),
              ((⟨p, by omega⟩ : Fin n) ∈ W) ≠ ((⟨q, hq⟩ : Fin n) ∈ W) →
              ∃ (m : Nat) (hm : p < m ∧ m ≤ q), (⟨m, by omega⟩ : Fin n) ∈ Finset.univ.filter (fun x : Fin n => (x ∈ W) ≠ (x ∈ shiftF n W)) := by
            intro p q hp hq hneq
            by_contra hnone
            push_neg at hnone
            have hconst : ∀ (m : Nat) (hpm : p ≤ m) (hmq : m ≤ q), (((⟨m, by omega⟩ : Fin n) ∈ W) ↔ ((⟨p, by omega⟩ : Fin n) ∈ W)) := by
              intro m hpm hmq
              induction m with
              | zero => have hp0 : p = 0 := (by omega); subst hp0; rfl
              | succ m ih =>
                by_cases hm : p = m + 1
                · subst hm; rfl
                · have hnot := hnone (m + 1) ⟨by omega, hmq⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, mem_shiftF_iff n hn] at hnot
                  have hpr : predPt n hn ⟨m + 1, by omega⟩ = ⟨m, by omega⟩ := by
                    apply Fin.ext; simp only [predPt]; have h' : m + 1 + n - 1 = m + n := (by omega)
                    rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [hpr] at hnot
                  exact (Iff.of_eq hnot).trans (ih (by omega) (by omega))
            exact hneq (propext (hconst q (le_of_lt hp) (le_refl q)).symm)
          obtain ⟨m1, ⟨hm1a, hm1b⟩, hm1⟩ := hex_trans 0 a.val
            (by by_contra h0; exact hW0 ((Fin.ext (by dsimp only; omega) : (⟨0, hn⟩ : Fin n) = a) ▸ haW)) a.isLt (by simp [hW0, haW])
          obtain ⟨m2, ⟨hm2a, hm2b⟩, hm2⟩ := hex_trans a.val b.val hab b.isLt (by simp [haW, hbW])
          obtain ⟨m3, ⟨hm3a, hm3b⟩, hm3⟩ := hex_trans b.val c.val hbc c.isLt (by simp [hbW, hcW])
          have hsub3 : ({⟨m1, by omega⟩, ⟨m2, by omega⟩, ⟨m3, by omega⟩} : Finset (Fin n)) ⊆
              Finset.univ.filter (fun x : Fin n => (x ∈ W) ≠ (x ∈ shiftF n W)) := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hcard3 : ({⟨m1, by omega⟩, ⟨m2, by omega⟩, ⟨m3, by omega⟩} : Finset (Fin n)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp only [Finset.mem_singleton]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
            · simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h) <;> (have := congrArg Fin.val h; dsimp only at this; omega)
          have := Finset.card_le_card hsub3
          omega
        let mFin := W.min' hWne
        have hmW : mFin ∈ W := Finset.min'_mem W hWne
        have hm_min : ∀ y ∈ W, mFin.val ≤ y.val := fun y hy => Finset.min'_le W y hy
        have hm_pos : 0 < mFin.val := by
          by_contra h0; exact hW0 ((Fin.ext (by dsimp only; omega) : (⟨0, hn⟩ : Fin n) = mFin) ▸ hmW)
        have h2_not : (⟨2, by omega⟩ : Fin n) ∉ W := fun h2 => hW0 ((hW_eq 0 (by omega)).mpr h2)
        by_cases hm_even : mFin.val % 2 = 0
        · by_cases hm2 : mFin.val = 2
          · exact h2_not ((Fin.ext hm2.symm : (⟨2, by omega⟩ : Fin n) = mFin) ▸ hmW)
          · let t := mFin.val / 2 - 1
            have ht : t < u := by have := mFin.isLt; omega
            have ht0 : t ≠ 0 := by omega
            have ht1 : t + 1 < u := by have := mFin.isLt; omega
            have hmatch := hW_eq t ht
            simp only [ht0, ite_false, ht1, dite_true] at hmatch
            have h2t2 : (⟨2 * t + 2, by omega⟩ : Fin n) = mFin := Fin.ext (by dsimp only [t]; omega)
            rw [h2t2] at hmatch
            have hle := hm_min ⟨2 * t - 1, by omega⟩ (hmatch.mpr hmW)
            dsimp only [t] at hle; omega
        · by_cases hm_last : mFin.val = 2 * u - 1
          · have hmatch := hW_eq (u - 1) (by omega)
            have hu0 : u - 1 ≠ 0 := by omega
            have hu1 : ¬ (u - 1 + 1 < u) := by omega
            simp only [hu0, ite_false, hu1, dite_false] at hmatch
            have hlast : (⟨2 * u - 1, by omega⟩ : Fin n) = mFin := Fin.ext (by dsimp only; omega)
            rw [hlast] at hmatch
            have hle := hm_min ⟨2 * (u - 1) - 1, by omega⟩ (hmatch.mpr hmW)
            dsimp only at hle; omega
          · let t := (mFin.val + 1) / 2
            have ht : t < u := by have := mFin.isLt; omega
            have ht0 : t ≠ 0 := by omega
            have hmatch := hW_eq t ht
            simp only [ht0, ite_false] at hmatch
            have h2t1 : (⟨2 * t - 1, by omega⟩ : Fin n) = mFin := Fin.ext (by dsimp only [t]; omega)
            rw [h2t1] at hmatch
            split_ifs at hmatch with ht1
            · have h2t2W : (⟨2 * t + 2, by omega⟩ : Fin n) ∈ W := hmatch.mp hmW
              have h2tW : (⟨2 * t, by omega⟩ : Fin n) ∈ W :=
                hW_int mFin ⟨2 * t, by omega⟩ ⟨2 * t + 2, by omega⟩ (by dsimp only [t]; omega) (by dsimp only [t]; omega) hmW h2t2W
              by_cases ht1' : t = 1
              · exact h2_not ((Fin.ext (by dsimp only [t] at ht1' ⊢; omega) : (⟨2, by omega⟩ : Fin n) = ⟨2 * t, by omega⟩) ▸ h2tW)
              · have hmatch2 := hW_eq (t - 1) (by omega)
                have htm0 : t - 1 ≠ 0 := by omega
                have htm1 : t - 1 + 1 < u := by omega
                simp only [htm0, ite_false, htm1, dite_true] at hmatch2
                have h2tm : (⟨2 * (t - 1) + 2, by omega⟩ : Fin n) = ⟨2 * t, by omega⟩ := Fin.ext (by dsimp only [t]; omega)
                rw [h2tm] at hmatch2
                have hle := hm_min ⟨2 * (t - 1) - 1, by omega⟩ (hmatch2.mpr h2tW)
                dsimp only [t] at hle; omega
            · have hlastW : (⟨2 * u - 1, by omega⟩ : Fin n) ∈ W := hmatch.mp hmW
              have h2tW : (⟨2 * t, by omega⟩ : Fin n) ∈ W :=
                hW_int mFin ⟨2 * t, by omega⟩ ⟨2 * u - 1, by omega⟩ (by dsimp only [t]; omega) (by dsimp only [t]; omega) hmW hlastW
              by_cases ht1' : t = 1
              · exact h2_not ((Fin.ext (by dsimp only [t] at ht1' ⊢; omega) : (⟨2, by omega⟩ : Fin n) = ⟨2 * t, by omega⟩) ▸ h2tW)
              · have hmatch2 := hW_eq (t - 1) (by omega)
                have htm0 : t - 1 ≠ 0 := by omega
                have htm1 : t - 1 + 1 < u := by omega
                simp only [htm0, ite_false, htm1, dite_true] at hmatch2
                have h2tm : (⟨2 * (t - 1) + 2, by omega⟩ : Fin n) = ⟨2 * t, by omega⟩ := Fin.ext (by dsimp only [t]; omega)
                rw [h2tm] at hmatch2
                have hle := hm_min ⟨2 * (t - 1) - 1, by omega⟩ (hmatch2.mpr h2tW)
                dsimp only [t] at hle; omega
      rw [hsplit, hC1, hB2]; dsimp only [r]; omega

lemma canonSchedule_fits (u k : Nat) (hu : 2 ≤ u) (hk : 0 < k) (c : Fin (2 * u)) :
    let n := 2 * u
    let r := 2 * k + 1
    let P := canonSchedule u k hu c
    let live : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x.val % 2 = c.val % 2 ∧ x ≠ c)
    (∀ j, (P j \ shiftF n (P j)).card ≤ 1) ∧
    (∀ x, (Finset.univ.filter (fun j => x ∈ P j)).card ≤ k + 1 + (if x ∈ live then 1 else 0)) ∧
    (∀ U : Finset (Fin n), U.Nonempty → U ≠ Finset.univ →
      r ≤ (Finset.univ.filter (fun j =>
        (U ∩ P j).card % 2 ≠ (shiftF n U ∩ P j).card % 2)).card) := by
  intro n r P live
  have hn : 0 < n := by omega
  let rot : Fin n → Fin n := fun x => ⟨(x.val + c.val) % n, Nat.mod_lt _ hn⟩
  let unrot : Fin n → Fin n := fun x => ⟨(x.val + n - c.val) % n, Nat.mod_lt _ hn⟩
  have hrot_unrot : ∀ x : Fin n, rot (unrot x) = x := by
    intro x; apply Fin.ext; dsimp only [rot, unrot]
    have hx := x.isLt; have hc := c.isLt
    by_cases hle : c.val ≤ x.val
    · have h1 : (x.val + n - c.val) % n = x.val - c.val := by
        have : x.val + n - c.val = (x.val - c.val) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]; have : x.val - c.val + c.val = x.val := by omega
      rw [this, Nat.mod_eq_of_lt hx]
    · have h1 : (x.val + n - c.val) % n = x.val + n - c.val := Nat.mod_eq_of_lt (by omega)
      rw [h1]; have : x.val + n - c.val + c.val = x.val + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  have hunrot_rot : ∀ x : Fin n, unrot (rot x) = x := by
    intro x; apply Fin.ext; dsimp only [rot, unrot]
    have hx := x.isLt; have hc := c.isLt
    by_cases hlt : x.val + c.val < n
    · rw [Nat.mod_eq_of_lt hlt]
      have : x.val + c.val + n - c.val = x.val + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    · have h1 : (x.val + c.val) % n = x.val + c.val - n := by
        have h' : x.val + c.val = (x.val + c.val - n) + n := by omega
        conv_lhs => rw [h']
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]; have : x.val + c.val - n + n - c.val = x.val := by omega
      rw [this, Nat.mod_eq_of_lt hx]
  have hrot_inj : Function.Injective rot := fun a b h => by
    have := congrArg unrot h; simpa [hunrot_rot] using this
  have hrot_shift : ∀ A : Finset (Fin n), shiftF n (A.image rot) = (shiftF n A).image rot := by
    intro A
    rw [shiftF_eq_image n hn, shiftF_eq_image n hn, Finset.image_image, Finset.image_image]
    congr 1; funext x; apply Fin.ext
    simp only [Function.comp_apply, shiftPt, rot]
    rw [Nat.mod_add_mod, Nat.mod_add_mod]
    congr 1; ring
  have hP_rot : ∀ j, P j = (canonSchedule u k hu ⟨0, hn⟩ j).image rot := by
    intro j
    simp only [P, canonSchedule]
    have hshift0 : ∀ A : Finset (Fin n),
        A.image (fun x : Fin n => (⟨(x.val + 0) % n, Nat.mod_lt _ hn⟩ : Fin n)) = A := by
      intro A; ext x; simp only [Finset.mem_image, add_zero]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have heq : (⟨y.val % n, Nat.mod_lt _ hn⟩ : Fin n) = y := Fin.ext (Nat.mod_eq_of_lt y.isLt)
        rwa [heq]
      · intro hx; exact ⟨x, hx, Fin.ext (Nat.mod_eq_of_lt x.isLt)⟩
    split_ifs <;> rw [hshift0]
  obtain ⟨hf1, hf2, hf3⟩ := canonSchedule_fits_zero u k hu hk
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have himg : (canonSchedule u k hu ⟨0, hn⟩ j).image rot \ (shiftF n (canonSchedule u k hu ⟨0, hn⟩ j)).image rot =
        (canonSchedule u k hu ⟨0, hn⟩ j \ shiftF n (canonSchedule u k hu ⟨0, hn⟩ j)).image rot := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hnot⟩
        exact ⟨y, ⟨hy, fun h => hnot ⟨y, h, rfl⟩⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hnot⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, fun ⟨z, hz, heq⟩ => hnot (hrot_inj heq ▸ hz)⟩
    rw [hP_rot j, hrot_shift, himg, Finset.card_image_of_injective _ hrot_inj]
    exact hf1 j
  · intro x
    have hmem : ∀ j, x ∈ P j ↔ unrot x ∈ canonSchedule u k hu ⟨0, hn⟩ j := by
      intro j; rw [hP_rot j, Finset.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa [hunrot_rot] using hy
      · intro hx; exact ⟨unrot x, hx, hrot_unrot x⟩
    simp_rw [hmem]
    have hlive : (unrot x ∈ Finset.univ.filter (fun y : Fin n => y.val % 2 = 0 ∧ y.val ≠ 0)) ↔ x ∈ live := by
      simp only [live, Finset.mem_filter, Finset.mem_univ, true_and, unrot]
      have hx := x.isLt; have hc := c.isLt
      have hne : (x.val + n - c.val) % n ≠ 0 ↔ x ≠ c := by
        constructor
        · intro h heq; subst heq; exact h (by have h' : x.val + n - x.val = n := (by omega); rw [h', Nat.mod_self])
        · intro h hz
          by_cases hle : c.val ≤ x.val
          · have : x.val + n - c.val = (x.val - c.val) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hz
            exact h (Fin.ext (by omega))
          · rw [Nat.mod_eq_of_lt (by omega)] at hz; omega
      have hpar : (x.val + n - c.val) % n % 2 = 0 ↔ x.val % 2 = c.val % 2 := by
        have h2n : 2 ∣ n := ⟨u, rfl⟩
        rw [Nat.mod_mod_of_dvd _ h2n]
        omega
      exact and_congr hpar hne
    have h2 := hf2 (unrot x)
    rw [if_congr hlive rfl rfl] at h2
    exact h2
  · intro U hUne hUnu
    let U0 := U.image unrot
    have hU0ne : U0.Nonempty := hUne.image unrot
    have hU0nu : U0 ≠ Finset.univ := by
      intro heq; apply hUnu
      have h : U0.image rot = Finset.univ.image rot := congrArg (Finset.image rot) heq
      have hL : U0.image rot = U := by
        ext x; simp only [U0, Finset.image_image, Finset.mem_image]
        constructor
        · rintro ⟨y, hy, rfl⟩; simpa [hrot_unrot] using hy
        · intro hx; exact ⟨x, hx, hrot_unrot x⟩
      have hR : Finset.univ.image rot = Finset.univ := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact ⟨unrot x, hrot_unrot x⟩
      rw [hL, hR] at h; exact h
    have hU_eq : U = U0.image rot := by
      ext x; simp only [U0, Finset.image_image, Finset.mem_image]
      constructor
      · intro hx; exact ⟨x, hx, hrot_unrot x⟩
      · rintro ⟨y, hy, rfl⟩; simpa [hrot_unrot] using hy
    have hcard_eq : ∀ j, (U ∩ P j).card = (U0 ∩ canonSchedule u k hu ⟨0, hn⟩ j).card ∧
        (shiftF n U ∩ P j).card = (shiftF n U0 ∩ canonSchedule u k hu ⟨0, hn⟩ j).card := by
      have himg_inter : ∀ A B : Finset (Fin n), A.image rot ∩ B.image rot = (A ∩ B).image rot := by
        intro A B; ext x; simp only [Finset.mem_inter, Finset.mem_image]
        constructor
        · rintro ⟨⟨y, hy, rfl⟩, ⟨z, hz, heq⟩⟩
          exact ⟨y, ⟨hy, hrot_inj heq ▸ hz⟩, rfl⟩
        · rintro ⟨y, ⟨hyA, hyB⟩, rfl⟩
          exact ⟨⟨y, hyA, rfl⟩, ⟨y, hyB, rfl⟩⟩
      intro j
      constructor
      · rw [hU_eq, hP_rot j, himg_inter, Finset.card_image_of_injective _ hrot_inj]
      · rw [hU_eq, hrot_shift, hP_rot j, himg_inter, Finset.card_image_of_injective _ hrot_inj]
    have h3 := hf3 U0 hU0ne hU0nu
    convert h3 using 2
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [(hcard_eq j).1, (hcard_eq j).2]

lemma main_proof :
∀ (u k a b f : Nat), 2 ≤ u → 0 < k → a ≤ 2*u →
  let n := 2*u
  let r := 2*k+1
  let h := r*u
  let Col := Finset (Fin n)
  let shift := fun U : Col => Finset.univ.filter (fun x : Fin n =>
    ∃ y ∈ U, x.val = (y.val+1) % n)
  let fits := fun (P : Fin h → Col) (live : Col) =>
    (∀ j, ((P j) \ shift (P j)).card ≤ 1) ∧
    (∀ x, (Finset.univ.filter (fun j => x ∈ P j)).card ≤ k+1+(if x ∈ live then 1 else 0)) ∧
    ∀ U : Col, U.Nonempty → U ≠ Finset.univ →
      r ≤ (Finset.univ.filter (fun j =>
        (U ∩ P j).card % 2 ≠ (shift U ∩ P j).card % 2)).card
  (∃ S : Col, S.card = a ∧ ∃ book : Fin b → Fin h → Col,
    ∀ D ∈ S.powerset, D.card ≤ f → ∃ i, fits (book i) (S \ D)) ↔
    ∃ x y : Nat, x+y ≤ 2 ∧ f+1 ≤ x+2*y ∧
      x*(u-1)+y*u ≤ a ∧ x+y*u ≤ b := by
  intro u k a b f hu hk ha n r h Col shift fits
  have hn : 0 < n := by omega
  have hfits_mono : ∀ (P : Fin h → Col) (A B : Col), A ⊆ B → fits P A → fits P B := by
    intro P A B hAB ⟨h1, h2, h3⟩
    refine ⟨h1, fun x => ?_, h3⟩
    have hx := h2 x
    by_cases hxA : x ∈ A
    · have hxB : x ∈ B := hAB hxA
      simpa [hxA, hxB] using hx
    · by_cases hxB : x ∈ B <;> simp [hxA, hxB] at hx ⊢ <;> omega
  constructor
  · rintro ⟨S, hSa, book, hbook⟩
    let usable : Finset (Fin b) := Finset.univ.filter (fun i => fits (book i) S)
    have homit : ∀ i : Fin b, i ∈ usable →
        ∃ c : Fin n, ∀ x : Fin n, x.val % 2 = c.val % 2 → x ≠ c → x ∈ S := by
      intro i hi
      have hfi : fits (book i) S := (Finset.mem_filter.mp hi).2
      exact PEqualNP.Outside.L_lib_1884.parity_gap_lemma u k hu hk (book i) S hfi.1 hfi.2.1 hfi.2.2
    have hgap_all : ∀ (i : Fin b) (D : Col), fits (book i) (S \ D) →
        ∃ c : Fin n, ∀ x : Fin n, x.val % 2 = c.val % 2 → x ≠ c → x ∈ S \ D := by
      intro i D hfi
      exact PEqualNP.Outside.L_lib_1884.parity_gap_lemma u k hu hk (book i) (S \ D) hfi.1 hfi.2.1 hfi.2.2
    let req : Fin n → Col := fun c => Finset.univ.filter (fun x : Fin n => x.val % 2 = c.val % 2 ∧ x ≠ c)
    let goodC : Fin b → Col := fun i => Finset.univ.filter (fun c : Fin n =>
      ∀ D : Col, fits (book i) (S \ D) → req c ⊆ S \ D)
    have hgood_nonempty : ∀ i ∈ usable, (goodC i).Nonempty := by
      intro i hi
      have hfi : fits (book i) S := (Finset.mem_filter.mp hi).2
      let liveMin : Col := Finset.univ.filter (fun x : Fin n =>
        k + 2 ≤ (Finset.univ.filter (fun j => x ∈ book i j)).card)
      have hfi_min : fits (book i) liveMin := by
        refine ⟨hfi.1, fun x => ?_, hfi.2.2⟩
        have hx := hfi.2.1 x
        by_cases hxm : x ∈ liveMin
        · simp only [hxm, ite_true]; by_cases hxS : x ∈ S <;> simp [hxS] at hx <;> omega
        · simp only [hxm, ite_false]
          have hlt : ¬ (k + 2 ≤ (Finset.univ.filter (fun j => x ∈ book i j)).card) :=
            fun h => hxm (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
          omega
      obtain ⟨c, hc⟩ := PEqualNP.Outside.L_lib_1884.parity_gap_lemma u k hu hk (book i) liveMin
        hfi_min.1 hfi_min.2.1 hfi_min.2.2
      refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, fun D hD x hx => ?_⟩⟩
      simp only [req, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hxm : k + 2 ≤ (Finset.univ.filter (fun j => x ∈ book i j)).card :=
        (Finset.mem_filter.mp (hc x hx.1 hx.2)).2
      have hxD := hD.2.1 x
      by_contra hnot
      simp only [hnot, ite_false] at hxD
      omega
    let pickC : Fin b → Fin n := fun i =>
      if h : i ∈ usable then Classical.choose (hgood_nonempty i h) else ⟨0, hn⟩
    have hpickC_spec : ∀ i ∈ usable, ∀ D : Col, fits (book i) (S \ D) → req (pickC i) ⊆ S \ D := by
      intro i hi
      simp only [pickC, hi, dite_true]
      exact (Finset.mem_filter.mp (Classical.choose_spec (hgood_nonempty i hi))).2
    have hparity_price : ∀ p : Nat, p < 2 →
        let Ip := usable.filter (fun i => (pickC i).val % 2 = p)
        let Ep := S.filter (fun x => x.val % 2 = p)
        ∃ (dp : Nat) (Dp : Col), dp ≤ 2 ∧ Dp ⊆ Ep ∧ Dp.card = dp ∧
          (∀ i ∈ Ip, ¬ fits (book i) (S \ Dp)) ∧
          (if dp = 0 then 0 else if dp = 1 then u - 1 else u) ≤ Ep.card ∧
          (if dp = 0 then 0 else if dp = 1 then 1 else u) ≤ Ip.card := by
      intro p hp Ip Ep
      by_cases hIp : Ip = ∅
      · refine ⟨0, ∅, by omega, Finset.empty_subset _, Finset.card_empty, ?_, by simp, by simp⟩
        intro i hi; rw [hIp] at hi; exact (Finset.notMem_empty i hi).elim
      · have hIp_ne : Ip.Nonempty := Finset.nonempty_iff_ne_empty.mpr hIp
        let Op := Ip.image pickC
        let allP : Col := Finset.univ.filter (fun x : Fin n => x.val % 2 = p)
        have hallP_card : allP.card = u := by
          have hbij : allP.card = (Finset.univ : Finset (Fin u)).card := by
            refine Finset.card_bij (fun (x : Fin n) _ => (⟨x.val / 2, by have := x.isLt; omega⟩ : Fin u)) ?_ ?_ ?_
            · intro x _; exact Finset.mem_univ _
            · intro x1 hx1 x2 hx2 heq
              have h1 := (Finset.mem_filter.mp hx1).2
              have h2 := (Finset.mem_filter.mp hx2).2
              have hd : x1.val / 2 = x2.val / 2 := congrArg Fin.val heq
              exact Fin.ext (by omega)
            · intro q _
              refine ⟨⟨2 * q.val + p, by have := q.isLt; omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
              simp only [allP, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          simpa using hbij
        have hOp_sub : Op ⊆ allP := by
          intro c hc
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        by_cases hlt : Op.card < u
        · have hdiff : (allP \ Op).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            have : allP ⊆ Op := Finset.sdiff_eq_empty_iff_subset.mp hemp
            have := Finset.card_le_card this
            omega
          obtain ⟨w, hw⟩ := hdiff
          obtain ⟨hwP, hwO⟩ := Finset.mem_sdiff.mp hw
          have hw_par : w.val % 2 = p := (Finset.mem_filter.mp hwP).2
          have hw_in_S : w ∈ Ep := by
            obtain ⟨i0, hi0⟩ := hIp_ne
            have hi0u : i0 ∈ usable := (Finset.mem_filter.mp hi0).1
            have hi0p : (pickC i0).val % 2 = p := (Finset.mem_filter.mp hi0).2
            have hne : w ≠ pickC i0 := fun heq => hwO (heq ▸ Finset.mem_image_of_mem pickC hi0)
            have hsub := hpickC_spec i0 hi0u ∅ (by rw [Finset.sdiff_empty]; exact (Finset.mem_filter.mp hi0u).2)
            have hwS : w ∈ S := by
              have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_par.trans hi0p.symm, hne⟩)
              rw [Finset.sdiff_empty] at this; exact this
            exact Finset.mem_filter.mpr ⟨hwS, hw_par⟩
          refine ⟨1, {w}, by omega, Finset.singleton_subset_iff.mpr hw_in_S, Finset.card_singleton w, ?_, ?_, ?_⟩
          · intro i hi hfit
            have hiu : i ∈ usable := (Finset.mem_filter.mp hi).1
            have hip : (pickC i).val % 2 = p := (Finset.mem_filter.mp hi).2
            have hne : w ≠ pickC i := fun heq => hwO (heq ▸ Finset.mem_image_of_mem pickC hi)
            have hsub := hpickC_spec i hiu {w} hfit
            have hmem := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_par.trans hip.symm, hne⟩)
            exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_singleton_self w)
          · simp only [Nat.one_ne_zero, ite_false, ite_true]
            obtain ⟨i0, hi0⟩ := hIp_ne
            have hi0u : i0 ∈ usable := (Finset.mem_filter.mp hi0).1
            have hi0p : (pickC i0).val % 2 = p := (Finset.mem_filter.mp hi0).2
            have hsub := hpickC_spec i0 hi0u ∅ (by rw [Finset.sdiff_empty]; exact (Finset.mem_filter.mp hi0u).2)
            have hreq_sub : req (pickC i0) ⊆ Ep := fun x hx => by
              have hxS : x ∈ S := by have := hsub hx; rw [Finset.sdiff_empty] at this; exact this
              have hxp : x.val % 2 = p := (Finset.mem_filter.mp hx).2.1.trans hi0p
              exact Finset.mem_filter.mpr ⟨hxS, hxp⟩
            have hreq_eq : req (pickC i0) = allP.erase (pickC i0) := by
              ext x; simp only [req, allP, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, hi0p]
              tauto
            have hmem_allP : pickC i0 ∈ allP := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0p⟩
            have hcard_req : (req (pickC i0)).card = u - 1 := by
              rw [hreq_eq, Finset.card_erase_of_mem hmem_allP, hallP_card]
            exact hcard_req ▸ Finset.card_le_card hreq_sub
          · simp only [Nat.one_ne_zero, ite_false, ite_true]
            exact Finset.card_pos.mpr hIp_ne
        · have hOp_card : Op.card = u := le_antisymm (hallP_card ▸ Finset.card_le_card hOp_sub) (by omega)
          have hOp_eq : Op = allP := Finset.eq_of_subset_of_card_le hOp_sub (by omega)
          have hallP_sub_Ep : allP ⊆ Ep := by
            intro x hx
            have hxp : x.val % 2 = p := (Finset.mem_filter.mp hx).2
            have hex2 : ∃ c ∈ Op, c ≠ x := by
              have hne : (Op.erase x).Nonempty := by
                rw [← Finset.card_pos, Finset.card_erase_of_mem (hOp_eq.symm ▸ hx), hOp_card]; omega
              obtain ⟨c, hc⟩ := hne
              exact ⟨c, Finset.mem_of_mem_erase hc, Finset.ne_of_mem_erase hc⟩
            obtain ⟨c, hcOp, hcx⟩ := hex2
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hcOp
            have hiu : i ∈ usable := (Finset.mem_filter.mp hi).1
            have hip : (pickC i).val % 2 = p := (Finset.mem_filter.mp hi).2
            have hsub := hpickC_spec i hiu ∅ (by rw [Finset.sdiff_empty]; exact (Finset.mem_filter.mp hiu).2)
            have hxS : x ∈ S := by
              have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxp.trans hip.symm, hcx.symm⟩)
              rw [Finset.sdiff_empty] at this; exact this
            exact Finset.mem_filter.mpr ⟨hxS, hxp⟩
          let w1 : Fin n := ⟨p, by omega⟩
          let w2 : Fin n := ⟨2 + p, by omega⟩
          have hw1 : w1 ∈ Ep := hallP_sub_Ep (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [w1]; omega⟩)
          have hw2 : w2 ∈ Ep := hallP_sub_Ep (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [w2]; omega⟩)
          have hw12 : w1 ≠ w2 := fun h => by have := congrArg Fin.val h; dsimp only [w1, w2] at this; omega
          refine ⟨2, {w1, w2}, by omega, ?_, ?_, ?_, ?_, ?_⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx2
            · exact hw1
            · rw [Finset.mem_singleton.mp hx2]; exact hw2
          · rw [Finset.card_insert_of_notMem (fun h => hw12 (Finset.mem_singleton.mp h)), Finset.card_singleton]
          · intro i hi hfit
            have hiu : i ∈ usable := (Finset.mem_filter.mp hi).1
            have hip : (pickC i).val % 2 = p := (Finset.mem_filter.mp hi).2
            have hsub := hpickC_spec i hiu {w1, w2} hfit
            by_cases h1 : w1 = pickC i
            · have h2 : w2 ≠ pickC i := fun heq => hw12 (h1.trans heq.symm)
              have hmem := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ w2, by dsimp only [w2]; omega, h2⟩)
              exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self w2))
            · have hmem := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ w1, by dsimp only [w1]; omega, h1⟩)
              exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_insert_self w1 {w2})
          · simp only [show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega, ite_false]
            exact hallP_card ▸ Finset.card_le_card hallP_sub_Ep
          · simp only [show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega, ite_false]
            exact hOp_card ▸ Finset.card_image_le
    obtain ⟨d0, D0, hd0_le, hD0_sub, hD0_card, hD0_dis, hE0, hI0⟩ := hparity_price 0 (by omega)
    obtain ⟨d1, D1, hd1_le, hD1_sub, hD1_card, hD1_dis, hE1, hI1⟩ := hparity_price 1 (by omega)
    have hD_disj : Disjoint D0 D1 := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      have h0 := (Finset.mem_filter.mp (hD0_sub hx0)).2
      have h1 := (Finset.mem_filter.mp (hD1_sub hx1)).2
      omega
    have hD_sub_S : D0 ∪ D1 ⊆ S := Finset.union_subset
      (hD0_sub.trans (Finset.filter_subset _ _)) (hD1_sub.trans (Finset.filter_subset _ _))
    have hD_card : (D0 ∪ D1).card = d0 + d1 := by
      rw [Finset.card_union_of_disjoint hD_disj, hD0_card, hD1_card]
    have hnone : ∀ i : Fin b, ¬ fits (book i) (S \ (D0 ∪ D1)) := by
      intro i hfit
      have hiu : i ∈ usable := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfits_mono (book i) _ S Finset.sdiff_subset hfit⟩
      by_cases hp0 : (pickC i).val % 2 = 0
      · exact hD0_dis i (Finset.mem_filter.mpr ⟨hiu, hp0⟩)
          (hfits_mono (book i) _ _ (Finset.sdiff_subset_sdiff (Finset.Subset.refl S) Finset.subset_union_left) hfit)
      · have hp1 : (pickC i).val % 2 = 1 := by omega
        exact hD1_dis i (Finset.mem_filter.mpr ⟨hiu, hp1⟩)
          (hfits_mono (book i) _ _ (Finset.sdiff_subset_sdiff (Finset.Subset.refl S) Finset.subset_union_right) hfit)
    have hf_lt : f + 1 ≤ d0 + d1 := by
      by_contra hle
      obtain ⟨i, hi⟩ := hbook (D0 ∪ D1) (Finset.mem_powerset.mpr hD_sub_S) (by omega)
      exact hnone i hi
    have hE_sum : (S.filter (fun x => x.val % 2 = 0)).card + (S.filter (fun x => x.val % 2 = 1)).card = a := by
      rw [← Finset.card_union_of_disjoint]
      · rw [← hSa]; congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases hp : x.val % 2 = 0
          · left; exact ⟨h, hp⟩
          · right; exact ⟨h, by omega⟩
      · rw [Finset.disjoint_left]; intro x h0 h1
        simp only [Finset.mem_filter] at h0 h1; omega
    have hI_sum : (usable.filter (fun i => (pickC i).val % 2 = 0)).card +
        (usable.filter (fun i => (pickC i).val % 2 = 1)).card ≤ b := by
      rw [← Finset.card_union_of_disjoint]
      · exact le_trans (Finset.card_le_univ _) (by simp)
      · rw [Finset.disjoint_left]; intro i h0 h1
        simp only [Finset.mem_filter] at h0 h1; omega
    let x := (if d0 = 1 then 1 else 0) + (if d1 = 1 then 1 else 0)
    let y := (if d0 = 2 then 1 else 0) + (if d1 = 2 then 1 else 0)
    refine ⟨x, y, ?_, ?_, ?_, ?_⟩
    · dsimp only [x, y]; split_ifs <;> omega
    · dsimp only [x, y]; split_ifs <;> omega
    · dsimp only [x, y]
      have : (if d0 = 1 then 1 else 0) * (u - 1) + (if d0 = 2 then 1 else 0) * u ≤
          (if d0 = 0 then 0 else if d0 = 1 then u - 1 else u) := by
        split_ifs <;> omega
      have : (if d1 = 1 then 1 else 0) * (u - 1) + (if d1 = 2 then 1 else 0) * u ≤
          (if d1 = 0 then 0 else if d1 = 1 then u - 1 else u) := by
        split_ifs <;> omega
      nlinarith
    · dsimp only [x, y]
      have : (if d0 = 1 then 1 else 0) + (if d0 = 2 then 1 else 0) * u ≤
          (if d0 = 0 then 0 else if d0 = 1 then 1 else u) := by
        split_ifs <;> omega
      have : (if d1 = 1 then 1 else 0) + (if d1 = 2 then 1 else 0) * u ≤
          (if d1 = 0 then 0 else if d1 = 1 then 1 else u) := by
        split_ifs <;> omega
      nlinarith
  · rintro ⟨x, y, hxy, hf, ha_lb, hb_lb⟩
    let d0 : Nat := if 1 ≤ y then 2 else if 1 ≤ x then 1 else 0
    let d1 : Nat := if 2 ≤ y then 2 else if 2 ≤ x + y then 1 else 0
    have hd_sum : d0 + d1 = x + 2 * y := by dsimp only [d0, d1]; split_ifs <;> omega
    have hreq_size : (if d0 = 0 then 0 else if d0 = 1 then u - 1 else u) +
        (if d1 = 0 then 0 else if d1 = 1 then u - 1 else u) = x * (u - 1) + y * u := by
      dsimp only [d0, d1]
      have : x = 0 ∨ x = 1 ∨ x = 2 := by omega
      have : y = 0 ∨ y = 1 ∨ y = 2 := by omega
      rcases ‹x = 0 ∨ x = 1 ∨ x = 2› with rfl | rfl | rfl <;>
        rcases ‹y = 0 ∨ y = 1 ∨ y = 2› with rfl | rfl | rfl <;> simp <;> omega
    have hbook_size : (if d0 = 0 then 0 else if d0 = 1 then 1 else u) +
        (if d1 = 0 then 0 else if d1 = 1 then 1 else u) = x + y * u := by
      dsimp only [d0, d1]
      have : x = 0 ∨ x = 1 ∨ x = 2 := by omega
      have : y = 0 ∨ y = 1 ∨ y = 2 := by omega
      rcases ‹x = 0 ∨ x = 1 ∨ x = 2› with rfl | rfl | rfl <;>
        rcases ‹y = 0 ∨ y = 1 ∨ y = 2› with rfl | rfl | rfl <;> simp <;> omega
    let E0 : Col := if d0 = 0 then ∅
      else if d0 = 1 then Finset.univ.filter (fun z : Fin n => z.val % 2 = 0 ∧ z.val ≠ 0)
      else Finset.univ.filter (fun z : Fin n => z.val % 2 = 0)
    let E1 : Col := if d1 = 0 then ∅
      else if d1 = 1 then Finset.univ.filter (fun z : Fin n => z.val % 2 = 1 ∧ z.val ≠ 1)
      else Finset.univ.filter (fun z : Fin n => z.val % 2 = 1)
    have hcard_par : ∀ p : Nat, p < 2 → (Finset.univ.filter (fun z : Fin n => z.val % 2 = p)).card = u := by
      intro p hp
      have hbij : (Finset.univ.filter (fun z : Fin n => z.val % 2 = p)).card = (Finset.univ : Finset (Fin u)).card := by
        refine Finset.card_bij (fun (z : Fin n) _ => (⟨z.val / 2, by have := z.isLt; omega⟩ : Fin u)) ?_ ?_ ?_
        · intro z _; exact Finset.mem_univ _
        · intro z1 hz1 z2 hz2 heq
          have h1 := (Finset.mem_filter.mp hz1).2
          have h2 := (Finset.mem_filter.mp hz2).2
          have hd : z1.val / 2 = z2.val / 2 := congrArg Fin.val heq
          exact Fin.ext (by omega)
        · intro q _
          refine ⟨⟨2 * q.val + p, by have := q.isLt; omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      simpa using hbij
    have hE0_card : E0.card = if d0 = 0 then 0 else if d0 = 1 then u - 1 else u := by
      dsimp only [E0]
      split_ifs with h0 h1
      · simp
      · have heq : Finset.univ.filter (fun z : Fin n => z.val % 2 = 0 ∧ z.val ≠ 0) =
            (Finset.univ.filter (fun z : Fin n => z.val % 2 = 0)).erase ⟨0, hn⟩ := by
          ext z; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]; tauto
        rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩), hcard_par 0 (by omega)]
      · exact hcard_par 0 (by omega)
    have hE1_card : E1.card = if d1 = 0 then 0 else if d1 = 1 then u - 1 else u := by
      dsimp only [E1]
      split_ifs with h0 h1
      · simp
      · have heq : Finset.univ.filter (fun z : Fin n => z.val % 2 = 1 ∧ z.val ≠ 1) =
            (Finset.univ.filter (fun z : Fin n => z.val % 2 = 1)).erase ⟨1, by omega⟩ := by
          ext z; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]; tauto
        rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩), hcard_par 1 (by omega)]
      · exact hcard_par 1 (by omega)
    have hE_disj : Disjoint E0 E1 := by
      rw [Finset.disjoint_left]; intro z hz0 hz1
      dsimp only [E0, E1] at hz0 hz1
      split_ifs at hz0
      · exact Finset.notMem_empty z hz0
      · split_ifs at hz1
        · exact Finset.notMem_empty z hz1
        · have h0 := (Finset.mem_filter.mp hz0).2.1; have h1 := (Finset.mem_filter.mp hz1).2.1; omega
        · have h0 := (Finset.mem_filter.mp hz0).2.1; have h1 := (Finset.mem_filter.mp hz1).2; omega
      · split_ifs at hz1
        · exact Finset.notMem_empty z hz1
        · have h0 := (Finset.mem_filter.mp hz0).2; have h1 := (Finset.mem_filter.mp hz1).2.1; omega
        · have h0 := (Finset.mem_filter.mp hz0).2; have h1 := (Finset.mem_filter.mp hz1).2; omega
    have hE_card : (E0 ∪ E1).card ≤ a := by
      rw [Finset.card_union_of_disjoint hE_disj, hE0_card, hE1_card, hreq_size]; exact ha_lb
    have hex_S : ∃ S : Col, E0 ∪ E1 ⊆ S ∧ S.card = a := by
      have hrem : a - (E0 ∪ E1).card ≤ (Finset.univ \ (E0 ∪ E1)).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrem
      refine ⟨(E0 ∪ E1) ∪ T, Finset.subset_union_left, ?_⟩
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun z h1 h2 => (Finset.mem_sdiff.mp (hTsub h2)).2 h1), hTcard]
      omega
    obtain ⟨S, hES, hSa⟩ := hex_S
    let b0 : Nat := if d0 = 0 then 0 else if d0 = 1 then 1 else u
    let b1 : Nat := if d1 = 0 then 0 else if d1 = 1 then 1 else u
    have hb01 : b0 + b1 ≤ b := by rw [show b0 + b1 = x + y * u from hbook_size]; exact hb_lb
    let book : Fin b → Fin h → Col := fun i =>
      if h0 : i.val < b0 then
        PEqualNP.Outside.L_lib_1884.canonSchedule u k hu ⟨2 * i.val, by
          dsimp only [b0] at h0; split_ifs at h0 <;> omega⟩
      else if h1 : i.val < b0 + b1 then
        PEqualNP.Outside.L_lib_1884.canonSchedule u k hu ⟨2 * (i.val - b0) + 1, by
          dsimp only [b1] at h1; split_ifs at h1 <;> omega⟩
      else
        PEqualNP.Outside.L_lib_1884.canonSchedule u k hu ⟨0, hn⟩
    refine ⟨S, hSa, book, fun D hDS hDf => ?_⟩
    let D0 := D.filter (fun z : Fin n => z.val % 2 = 0)
    let D1 := D.filter (fun z : Fin n => z.val % 2 = 1)
    have hD_sum : D0.card + D1.card = D.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext z; simp only [D0, D1, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases hp : z.val % 2 = 0
          · left; exact ⟨h, hp⟩
          · right; exact ⟨h, by omega⟩
      · rw [Finset.disjoint_left]; intro z h0 h1; simp only [D0, D1, Finset.mem_filter] at h0 h1; omega
    have hgood : D0.card < d0 ∨ D1.card < d1 := by omega
    rcases hgood with h0 | h1
    · by_cases hd01 : d0 = 1
      · have hD0e : D0 = ∅ := Finset.card_eq_zero.mp (by omega)
        have hi_lt : 0 < b := by dsimp only [b0] at hb01; rw [hd01] at hb01; simp at hb01; omega
        have hi0 : 0 < b0 := by dsimp only [b0]; rw [hd01]; simp
        refine ⟨⟨0, hi_lt⟩, ?_⟩
        have hbk : book ⟨0, hi_lt⟩ = PEqualNP.Outside.L_lib_1884.canonSchedule u k hu ⟨0, hn⟩ := by
          simp only [book, hi0, dite_true]
        rw [hbk]
        have hfit := PEqualNP.Outside.L_lib_1884.canonSchedule_fits u k hu hk ⟨0, hn⟩
        dsimp only at hfit
        refine hfits_mono _ _ _ (fun z hz => ?_) hfit
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        have hzE0 : z ∈ E0 := by
          dsimp only [E0]; rw [hd01]; simp only [Nat.one_ne_zero, ite_false, ite_true]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz.1, fun h => hz.2 (Fin.ext h)⟩
        have hzD : z ∉ D := fun h => Finset.notMem_empty z (hD0e ▸ Finset.mem_filter.mpr ⟨h, hz.1⟩)
        exact Finset.mem_sdiff.mpr ⟨hES (Finset.mem_union_left E1 hzE0), hzD⟩
      · have hd02 : d0 = 2 := by dsimp only [d0] at h0 hd01 ⊢; split_ifs at h0 hd01 ⊢ <;> omega
        have hD0_le1 : D0.card ≤ 1 := by omega
        let c0 : Fin n := if hne : D0.Nonempty then D0.min' hne else ⟨0, hn⟩
        have hc0_even : c0.val % 2 = 0 := by
          dsimp only [c0]; split_ifs with hne
          · exact (Finset.mem_filter.mp (Finset.min'_mem D0 hne)).2
          · rfl
        have hi0 : c0.val / 2 < b0 := by dsimp only [b0]; rw [hd02]; simp; have := c0.isLt; omega
        have hi_lt : c0.val / 2 < b := lt_of_lt_of_le hi0 (by omega)
        refine ⟨⟨c0.val / 2, hi_lt⟩, ?_⟩
        have hbk : book ⟨c0.val / 2, hi_lt⟩ = PEqualNP.Outside.L_lib_1884.canonSchedule u k hu c0 := by
          simp only [book, hi0, dite_true]
          congr 1; exact Fin.ext (by dsimp only; omega)
        rw [hbk]
        have hfit := PEqualNP.Outside.L_lib_1884.canonSchedule_fits u k hu hk c0
        dsimp only at hfit
        refine hfits_mono _ _ _ (fun z hz => ?_) hfit
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc0_even] at hz
        have hzE0 : z ∈ E0 := by
          dsimp only [E0]; rw [hd02]; simp only [show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega, ite_false]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz.1⟩
        have hzD : z ∉ D := by
          intro hzD
          have hzD0 : z ∈ D0 := Finset.mem_filter.mpr ⟨hzD, hz.1⟩
          have hne : D0.Nonempty := ⟨z, hzD0⟩
          have hc0_eq : c0 = D0.min' hne := by simp only [c0, hne, dite_true]
          have hc0_in : c0 ∈ D0 := hc0_eq ▸ Finset.min'_mem D0 hne
          have hcard2 : ({z, c0} : Finset (Fin n)).card = 2 := by
            rw [Finset.card_insert_of_notMem (by simp [hz.2]), Finset.card_singleton]
          have hsub : ({z, c0} : Finset (Fin n)) ⊆ D0 := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> assumption
          have := Finset.card_le_card hsub; omega
        exact Finset.mem_sdiff.mpr ⟨hES (Finset.mem_union_left E1 hzE0), hzD⟩
    · by_cases hd11 : d1 = 1
      · have hD1e : D1 = ∅ := Finset.card_eq_zero.mp (by omega)
        have hi1 : b0 < b0 + b1 := by dsimp only [b1]; rw [hd11]; simp
        have hi_lt : b0 < b := lt_of_lt_of_le hi1 hb01
        refine ⟨⟨b0, hi_lt⟩, ?_⟩
        have hbk : book ⟨b0, hi_lt⟩ = PEqualNP.Outside.L_lib_1884.canonSchedule u k hu ⟨1, by omega⟩ := by
          simp only [book, lt_irrefl, dite_false, hi1, dite_true, Nat.sub_self]
        rw [hbk]
        have hfit := PEqualNP.Outside.L_lib_1884.canonSchedule_fits u k hu hk ⟨1, by omega⟩
        dsimp only at hfit
        refine hfits_mono _ _ _ (fun z hz => ?_) hfit
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        have hzE1 : z ∈ E1 := by
          dsimp only [E1]; rw [hd11]; simp only [Nat.one_ne_zero, ite_false, ite_true]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz.1, fun h => hz.2 (Fin.ext h)⟩
        have hzD : z ∉ D := fun h => Finset.notMem_empty z (hD1e ▸ Finset.mem_filter.mpr ⟨h, hz.1⟩)
        exact Finset.mem_sdiff.mpr ⟨hES (Finset.mem_union_right E0 hzE1), hzD⟩
      · have hd12 : d1 = 2 := by dsimp only [d1] at h1 hd11 ⊢; split_ifs at h1 hd11 ⊢ <;> omega
        have hD1_le1 : D1.card ≤ 1 := by omega
        let c1 : Fin n := if hne : D1.Nonempty then D1.min' hne else ⟨1, by omega⟩
        have hc1_odd : c1.val % 2 = 1 := by
          dsimp only [c1]; split_ifs with hne
          · exact (Finset.mem_filter.mp (Finset.min'_mem D1 hne)).2
          · rfl
        have hi1 : b0 + c1.val / 2 < b0 + b1 := by dsimp only [b1]; rw [hd12]; simp; have := c1.isLt; omega
        have hi_lt : b0 + c1.val / 2 < b := lt_of_lt_of_le hi1 hb01
        refine ⟨⟨b0 + c1.val / 2, hi_lt⟩, ?_⟩
        have hbk : book ⟨b0 + c1.val / 2, hi_lt⟩ = PEqualNP.Outside.L_lib_1884.canonSchedule u k hu c1 := by
          have hnot0 : ¬ (b0 + c1.val / 2 < b0) := by omega
          simp only [book, hnot0, dite_false, hi1, dite_true, Nat.add_sub_cancel_left]
          congr 1; exact Fin.ext (by dsimp only; omega)
        rw [hbk]
        have hfit := PEqualNP.Outside.L_lib_1884.canonSchedule_fits u k hu hk c1
        dsimp only at hfit
        refine hfits_mono _ _ _ (fun z hz => ?_) hfit
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc1_odd] at hz
        have hzE1 : z ∈ E1 := by
          dsimp only [E1]; rw [hd12]; simp only [show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega, ite_false]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz.1⟩
        have hzD : z ∉ D := by
          intro hzD
          have hzD1 : z ∈ D1 := Finset.mem_filter.mpr ⟨hzD, hz.1⟩
          have hne : D1.Nonempty := ⟨z, hzD1⟩
          have hc1_eq : c1 = D1.min' hne := by simp only [c1, hne, dite_true]
          have hc1_in : c1 ∈ D1 := hc1_eq ▸ Finset.min'_mem D1 hne
          have hcard2 : ({z, c1} : Finset (Fin n)).card = 2 := by
            rw [Finset.card_insert_of_notMem (by simp [hz.2]), Finset.card_singleton]
          have hsub : ({z, c1} : Finset (Fin n)) ⊆ D1 := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> assumption
          have := Finset.card_le_card hsub; omega
        exact Finset.mem_sdiff.mpr ⟨hES (Finset.mem_union_right E0 hzE1), hzD⟩

end PEqualNP.Outside.L_lib_1884

theorem PEqualNP.Outside.L_lib_1884 : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (u k a b f : Nat), 2 ≤ u → 0 < k → a ≤ 2*u →
  let n := 2*u
  let r := 2*k+1
  let h := r*u
  let Col := Finset (Fin n)
  let shift := fun U : Col => Finset.univ.filter (fun x : Fin n =>
    ∃ y ∈ U, x.val = (y.val+1) % n)
  let fits := fun (P : Fin h → Col) (live : Col) =>
    (∀ j, ((P j) \ shift (P j)).card ≤ 1) ∧
    (∀ x, (Finset.univ.filter (fun j => x ∈ P j)).card ≤ k+1+(if x ∈ live then 1 else 0)) ∧
    ∀ U : Col, U.Nonempty → U ≠ Finset.univ →
      r ≤ (Finset.univ.filter (fun j =>
        (U ∩ P j).card % 2 ≠ (shift U ∩ P j).card % 2)).card
  (∃ S : Col, S.card = a ∧ ∃ book : Fin b → Fin h → Col,
    ∀ D ∈ S.powerset, D.card ≤ f → ∃ i, fits (book i) (S \ D)) ↔
    ∃ x y : Nat, x+y ≤ 2 ∧ f+1 ≤ x+2*y ∧
      x*(u-1)+y*u ≤ a ∧ x+y*u ≤ b := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  intro u k a b f hu hk ha
  have hmp := PEqualNP.Outside.L_lib_1884.main_proof u k a b f hu hk ha
  dsimp only at hmp ⊢
  exact (iff_of_eq (by congr!)).mpr hmp
