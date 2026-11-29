import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_2888

open Finset

def Wit (n : ℕ) (G : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
  ∃ (k : ℕ) (e : Fin k → Fin n → Fin 3), (∀ i a b, G.Adj a b → e i a ≠ e i b) ∧ 0 < k ∧
    ∀ m : Fin n → Fin 3, r * (univ.filter (fun i => ∀ a, e i a ≠ m a)).card ≤ k

def E2 : Fin 6 → Fin 2 → Fin 3 :=
  ![![0, 1], ![0, 2], ![1, 0], ![1, 2], ![2, 0], ![2, 1]]

def E3 : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]

def E4 : Fin 24 → Fin 4 → Fin 3 :=
  ![![0, 1, 0, 2], ![0, 1, 2, 0], ![0, 1, 2, 0], ![0, 1, 2, 1], ![0, 2, 0, 1], ![0, 2, 1, 0],
    ![0, 2, 1, 0], ![0, 2, 1, 2], ![1, 0, 1, 2], ![1, 0, 2, 0], ![1, 0, 2, 1], ![1, 0, 2, 1],
    ![1, 2, 0, 1], ![1, 2, 0, 1], ![1, 2, 0, 2], ![1, 2, 1, 0], ![2, 0, 1, 0], ![2, 0, 1, 2],
    ![2, 0, 1, 2], ![2, 0, 2, 1], ![2, 1, 0, 1], ![2, 1, 0, 2], ![2, 1, 0, 2], ![2, 1, 2, 0]]

theorem E2_bound : ∀ m : Fin 2 → Fin 3,
    2 * (univ.filter (fun i => ∀ a, E2 i a ≠ m a)).card ≤ 6 := by
  decide

theorem E3_bound : ∀ m : Fin 3 → Fin 3,
    3 * (univ.filter (fun i => ∀ a, E3 i a ≠ m a)).card ≤ 6 := by
  decide

theorem E4_bound : ∀ m : Fin 4 → Fin 3,
    4 * (univ.filter (fun i => ∀ a, E4 i a ≠ m a)).card ≤ 24 := by
  decide

theorem E2_inj : ∀ i, ∀ a b : Fin 2, a ≠ b → E2 i a ≠ E2 i b := by decide

theorem E3_adj : ∀ i, E3 i 0 ≠ E3 i 1 ∧ E3 i 1 ≠ E3 i 2 := by decide

theorem E4_adj : ∀ i, E4 i 0 ≠ E4 i 1 ∧ E4 i 1 ≠ E4 i 2 ∧ E4 i 2 ≠ E4 i 3 := by decide


theorem bool_pig : ∀ x y z : Bool, y ≠ x → z ≠ x → z = y := by decide

theorem prod_lt_aux {h : ℕ} (b l : Fin h → ℕ) (hb : ∀ j, 0 < b j) (hle : ∀ j, b j ≤ l j)
    (j0 : Fin h) (hlt : b j0 < l j0) : ∏ j, b j < ∏ j, l j := by
  rw [← mul_prod_erase univ _ (mem_univ j0), ← mul_prod_erase univ _ (mem_univ j0)]
  calc _ < l j0 * ∏ j ∈ univ.erase j0, b j :=
        Nat.mul_lt_mul_of_pos_right hlt (prod_pos (fun j _ => hb j))
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      gcongr with j hj
      exact hle j

theorem bool3 : ∀ x y z : Bool, x ≠ y → y ≠ z → x ≠ z → False := by decide

theorem pair_cover : ∀ x : Fin 2 → Fin 3, x 0 ≠ x 1 →
    ∃ t : Fin 2, ∀ a, x a ≠ (![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → Fin 3) t a := by decide

theorem sets_cover : ∀ A B : Fin 3 → Bool, (∃ c, A c = true) → (∃ c, B c = true) →
    (∀ c, A c = true → B c = false) → ∃ c, A c = false ∧ B (c + 1) = false := by decide

theorem exists_adj_of_ne {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected) (x y : Fin n)
    (hxy : x ≠ y) : ∃ z, G.Adj x z := by
  obtain ⟨wk⟩ := hc.preconnected x y
  cases wk with
  | nil => exact absurd rfl hxy
  | cons h _ => exact ⟨_, h⟩

theorem lower_core (h s : ℕ) (n : Fin h → ℕ) (G : ∀ j, SimpleGraph (Fin (n j))) (r : Fin h → ℕ)
    (hw : ∀ j, Wit (n j) (G j) (r j)) (P : (Fin s → Fin 3) → Prop) (f : ℕ)
    (hf : ∀ k, (∃ miss : Fin k → Fin s → Fin 3, ∀ x, P x → ∃ i, ∀ u, x u ≠ miss i u) ↔ f ≤ k)
    (N : ℕ) (miss : Fin N → ((j : Fin h) × Fin (n j)) ⊕ Fin s → Fin 3)
    (hm : ∀ x : ((j : Fin h) × Fin (n j)) ⊕ Fin s → Fin 3,
      (P (fun v => x (.inr v)) ∧ ∀ j a b, (G j).Adj a b → x (.inl ⟨j, a⟩) ≠ x (.inl ⟨j, b⟩)) →
      ∃ i, ∀ u, x u ≠ miss i u) :
    (∏ j, r j) * f ≤ N := by
  classical
  choose k e he hk hb using hw
  have hA : ∀ ι : (∀ j, Fin (k j)),
      f ≤ (univ.filter (fun i => ∀ j a, e j (ι j) a ≠ miss i (.inl ⟨j, a⟩))).card := by
    intro ι
    set S := univ.filter (fun i => ∀ j a, e j (ι j) a ≠ miss i (.inl ⟨j, a⟩)) with hS
    apply (hf S.card).1
    refine ⟨fun t v => miss (S.equivFin.symm t).1 (.inr v), ?_⟩
    intro y hy
    obtain ⟨i, hi⟩ := hm (Sum.elim (fun p => e p.1 (ι p.1) p.2) y)
      ⟨hy, fun j a b hab => he j (ι j) a b hab⟩
    have hiS : i ∈ S := by
      rw [hS, mem_filter]
      exact ⟨mem_univ _, fun j a => hi (.inl ⟨j, a⟩)⟩
    refine ⟨S.equivFin ⟨i, hiS⟩, fun u => ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact hi (.inr u)
  have hB : ∀ i, (∏ j, r j) *
      (univ.filter (fun ι : (∀ j, Fin (k j)) => ∀ j a, e j (ι j) a ≠ miss i (.inl ⟨j, a⟩))).card
        ≤ ∏ j, k j := by
    intro i
    have hpi : (univ.filter (fun ι : (∀ j, Fin (k j)) => ∀ j a, e j (ι j) a ≠ miss i (.inl ⟨j, a⟩)))
        = Fintype.piFinset (fun j => univ.filter (fun t => ∀ a, e j t a ≠ miss i (.inl ⟨j, a⟩))) := by
      ext ι
      simp [Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset, ← prod_mul_distrib]
    gcongr with j hj
    exact hb j (fun a => miss i (.inl ⟨j, a⟩))
  have hsum : ∑ ι : (∀ j, Fin (k j)),
      (univ.filter (fun i => ∀ j a, e j (ι j) a ≠ miss i (.inl ⟨j, a⟩))).card =
      ∑ i, (univ.filter (fun ι : (∀ j, Fin (k j)) =>
        ∀ j a, e j (ι j) a ≠ miss i (.inl ⟨j, a⟩))).card := by
    simp only [card_filter]
    exact Finset.sum_comm
  have h1 : (∏ j, k j) * f ≤ ∑ ι : (∀ j, Fin (k j)),
      (univ.filter (fun i => ∀ j a, e j (ι j) a ≠ miss i (.inl ⟨j, a⟩))).card := by
    have := Finset.card_nsmul_le_sum univ
      (fun ι : (∀ j, Fin (k j)) =>
        (univ.filter (fun i => ∀ j a, e j (ι j) a ≠ miss i (.inl ⟨j, a⟩))).card) f
      (fun ι _ => hA ι)
    simpa [Fintype.card_pi] using this
  have h2 : (∏ j, r j) * ∑ i, (univ.filter (fun ι : (∀ j, Fin (k j)) =>
        ∀ j a, e j (ι j) a ≠ miss i (.inl ⟨j, a⟩))).card ≤ N * ∏ j, k j := by
    rw [mul_sum]
    have := Finset.sum_le_card_nsmul univ _ (∏ j, k j) (fun i _ => hB i)
    simpa using this
  have hK : 0 < ∏ j, k j := prod_pos (fun j _ => hk j)
  apply Nat.le_of_mul_le_mul_left _ hK
  calc (∏ j, k j) * ((∏ j, r j) * f) = (∏ j, r j) * ((∏ j, k j) * f) := by ring
    _ ≤ (∏ j, r j) * ∑ ι : (∀ j, Fin (k j)),
      (univ.filter (fun i => ∀ j a, e j (ι j) a ≠ miss i (.inl ⟨j, a⟩))).card :=
        Nat.mul_le_mul_left _ h1
    _ = (∏ j, r j) * ∑ i, (univ.filter (fun ι : (∀ j, Fin (k j)) =>
        ∀ j a, e j (ι j) a ≠ miss i (.inl ⟨j, a⟩))).card := by rw [hsum]
    _ ≤ N * ∏ j, k j := h2
    _ = (∏ j, k j) * N := by ring

theorem wit_of_small {n t k r : ℕ} (G : SimpleGraph (Fin n)) (E : Fin k → Fin t → Fin 3)
    (hk : 0 < k) (hE : ∀ m : Fin t → Fin 3, r * (univ.filter (fun i => ∀ a, E i a ≠ m a)).card ≤ k)
    (φ : Fin n → Fin t) (p : Fin t → Fin n) (hφ : ∀ s, φ (p s) = s)
    (hadj : ∀ i a b, G.Adj a b → E i (φ a) ≠ E i (φ b)) : Wit n G r := by
  refine ⟨k, fun i a => E i (φ a), hadj, hk, fun m => ?_⟩
  refine le_trans (Nat.mul_le_mul_left r (card_le_card ?_)) (hE (fun s => m (p s)))
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  intro s
  have := hi (p s)
  rwa [hφ] at this

theorem p4_of_walk {n : ℕ} (G : SimpleGraph (Fin n)) (side : Fin n → Bool)
    (hs : ∀ a b, G.Adj a b → side a ≠ side b) :
    ∀ (L : ℕ) (u v : Fin n) (w : G.Walk u v), w.length = L → side u ≠ side v → ¬ G.Adj u v →
      ∃ a b c d, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ ¬ G.Adj a d := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro u v w hL huv hnadj
    cases w with
    | nil => exact absurd rfl huv
    | cons h1 w1 =>
      cases w1 with
      | nil => exact absurd h1 hnadj
      | cons h2 w2 =>
        cases w2 with
        | nil => exact (bool3 _ _ _ (hs _ _ h1) (hs _ _ h2) huv).elim
        | cons h3 w3 =>
          rename_i p1 p2 p3
          by_cases had : G.Adj u p3
          · exact ih (w3.length + 1) (by simp at hL; omega) u v (.cons had w3) (by simp) huv hnadj
          · exact ⟨u, p1, p2, p3, h1, h2, h3, had⟩

theorem adj01 (G : SimpleGraph (Fin 2)) (hc : G.Connected) : G.Adj 0 1 := by
  obtain ⟨z, hz⟩ := exists_adj_of_ne hc 0 1 (by decide)
  have h01 : G.Adj 0 1 := by
    have hz0 : z ≠ 0 := fun e => by subst e; exact G.irrefl hz
    fin_cases z
    · exact absurd rfl hz0
    · exact hz
  exact h01

theorem full_of_two {n : ℕ} (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (hn : n = 2)
    (hc : G.Connected) : ∀ a b, side a ≠ side b → G.Adj a b := by
  subst hn
  have h01 := adj01 G hc
  intro a b hab
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · exact h01
  · exact h01.symm
  · exact absurd rfl hab

theorem wit_full {n : ℕ} (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (h3 : 3 ≤ n)
    (hc : G.Connected) (hs : ∀ a b, G.Adj a b → side a ≠ side b)
    (hfull : ∀ a b, side a ≠ side b → G.Adj a b) : Wit n G 3 := by
  have hnb : ∀ x : Fin n, ∃ y, G.Adj x y := by
    intro x
    by_cases hx : x = ⟨0, by omega⟩
    · exact exists_adj_of_ne hc x ⟨1, by omega⟩ (by rw [hx]; simp [Fin.ext_iff])
    · exact exists_adj_of_ne hc x ⟨0, by omega⟩ hx
  obtain ⟨u, w, huw, hsw⟩ : ∃ u w : Fin n, u ≠ w ∧ side w = side u := by
    have e01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have e02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    have e12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    by_cases h1 : side ⟨1, by omega⟩ = side ⟨0, by omega⟩
    · exact ⟨_, _, e01, h1⟩
    by_cases h2 : side ⟨2, by omega⟩ = side ⟨0, by omega⟩
    · exact ⟨_, _, e02, h2⟩
    · exact ⟨_, _, e12, bool_pig _ _ _ h1 h2⟩
  obtain ⟨v, huv⟩ := hnb u
  have hsv : side v ≠ side u := fun e => hs u v huv e.symm
  have hvw : v ≠ w := fun e => hsv (by rw [e]; exact hsw)
  refine wit_of_small G E3 (by norm_num) E3_bound
    (fun x => if x = w then 2 else if side x = side u then 0 else 1) ![u, v, w] ?_ ?_
  · intro s
    fin_cases s <;> simp [huw, hvw, hsv]
  · intro i a b hab
    have hsab := hs a b hab
    have hne := G.ne_of_adj hab
    obtain ⟨q1, q2⟩ := E3_adj i
    try dsimp only
    split_ifs <;> first
      | exact q1
      | exact q1.symm
      | exact q2
      | exact q2.symm
      | (exfalso; simp_all; done)
      | (exfalso; rcases Bool.eq_false_or_eq_true (side a) with h5 | h5 <;>
        rcases Bool.eq_false_or_eq_true (side b) with h6 | h6 <;>
        rcases Bool.eq_false_or_eq_true (side u) with h7 | h7 <;> simp_all)

theorem wit_nonfull {n : ℕ} (G : SimpleGraph (Fin n)) (side : Fin n → Bool)
    (hc : G.Connected) (hs : ∀ a b, G.Adj a b → side a ≠ side b)
    (hfull : ¬ ∀ a b, side a ≠ side b → G.Adj a b) : Wit n G 4 := by
  simp only [not_forall] at hfull
  obtain ⟨a0, d0, hsad, hnad⟩ := hfull
  obtain ⟨wk⟩ := hc.preconnected a0 d0
  obtain ⟨a, b, c, d, hab, hbc, hcd, had⟩ := p4_of_walk G side hs _ a0 d0 wk rfl hsad hnad
  have sab := hs a b hab
  have sbc := hs b c hbc
  have scd := hs c d hcd
  have sac : side c = side a := bool_pig (side b) (side a) (side c) sab sbc.symm
  have sdb : side d = side b := bool_pig (side c) (side b) (side d) sbc scd.symm
  have hda : side d ≠ side a := fun e => sab (by rw [← e, sdb])
  have hba : b ≠ a := (G.ne_of_adj hab).symm
  have hbd : b ≠ d := fun e => had (e ▸ hab)
  have hca : c ≠ a := fun e => had (e ▸ hcd)
  have hcd' : c ≠ d := G.ne_of_adj hcd
  have hda' : d ≠ a := fun e => hda (by rw [e])
  refine wit_of_small G E4 (by norm_num) E4_bound
    (fun x => if x = a then 0 else if x = d then 3 else if side x = side a then 2 else 1)
    ![a, b, c, d] ?_ ?_
  · intro s
    fin_cases s <;> simp [hba, hbd, hca, hcd', hda', Ne.symm sab, sac]
  · intro i x y hxy
    have hsxy := hs x y hxy
    have hne := G.ne_of_adj hxy
    obtain ⟨q1, q2, q3⟩ := E4_adj i
    try dsimp only
    split_ifs <;> first
      | exact q1
      | exact q1.symm
      | exact q2
      | exact q2.symm
      | exact q3
      | exact q3.symm
      | (exfalso; simp_all; done)
      | (exfalso; subst_vars; exact had hxy.symm)
      | (exfalso; rcases Bool.eq_false_or_eq_true (side x) with h5 | h5 <;>
        rcases Bool.eq_false_or_eq_true (side y) with h6 | h6 <;>
        rcases Bool.eq_false_or_eq_true (side a) with h7 | h7 <;> simp_all)

theorem comp_wit {n : ℕ} (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (h2 : 2 ≤ n)
    (hc : G.Connected) (hs : ∀ a b, G.Adj a b → side a ≠ side b)
    [Decidable (n = 2)] [Decidable (∀ a b, side a ≠ side b → G.Adj a b)] :
    Wit n G (if n = 2 then 2 else if (∀ a b, side a ≠ side b → G.Adj a b) then 3 else 4) := by
  split_ifs with hn hfull
  · subst hn
    exact wit_of_small G E2 (by norm_num) E2_bound id id (fun _ => rfl)
      (fun i a b hab => E2_inj i a b (G.ne_of_adj hab))
  · exact wit_full G side (by omega) hc hs hfull
  · exact wit_nonfull G side hc hs hfull

theorem comp_cover {n : ℕ} (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (h2 : 2 ≤ n)
    (hc : G.Connected) (hs : ∀ a b, G.Adj a b → side a ≠ side b)
    (hfull : ∀ a b, side a ≠ side b → G.Adj a b) [Decidable (n = 2)] :
    ∃ box : Fin (if n = 2 then 2 else 3) → Fin n → Fin 3,
      ∀ x : Fin n → Fin 3, (∀ a b, G.Adj a b → x a ≠ x b) → ∃ t, ∀ a, x a ≠ box t a := by
  split_ifs with hn
  · subst hn
    rw [if_pos rfl]
    exact ⟨![![0, 1], ![1, 0]], fun x hx => pair_cover x (hx 0 1 (adj01 G hc))⟩
  · rw [if_neg hn]
    refine ⟨fun c a => if side a then c else c + 1, fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := exists_adj_of_ne hc ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
    have hsy := hs _ _ hy
    obtain ⟨p, q, hp, hq⟩ : ∃ p q : Fin n, side p = true ∧ side q = false := by
      rcases Bool.eq_false_or_eq_true (side ⟨0, by omega⟩) with h0 | h0
      · exact ⟨_, _, h0, by cases hh : side y <;> simp_all⟩
      · exact ⟨_, _, by cases hh : side y <;> simp_all, h0⟩
    obtain ⟨c, hcA, hcB⟩ := sets_cover (fun c => decide (∃ a, side a = true ∧ x a = c))
      (fun c => decide (∃ a, side a = false ∧ x a = c))
      ⟨x p, by simp only [decide_eq_true_eq]; exact ⟨p, hp, rfl⟩⟩
      ⟨x q, by simp only [decide_eq_true_eq]; exact ⟨q, hq, rfl⟩⟩
      (by
        intro c hc
        simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc ⊢
        rintro ⟨b, hb, hbc⟩
        obtain ⟨a, ha, hac⟩ := hc
        exact hx a b (hfull a b (by rw [ha, hb]; decide)) (hac.trans hbc.symm))
    simp only [decide_eq_false_iff_not] at hcA hcB
    refine ⟨c, fun a => ?_⟩
    cases hsa : side a
    · show x a ≠ (if side a = true then c else c + 1)
      rw [if_neg (by rw [hsa]; decide)]
      exact fun e => hcB ⟨a, hsa, e⟩
    · show x a ≠ (if side a = true then c else c + 1)
      rw [if_pos hsa]
      exact fun e => hcA ⟨a, hsa, e⟩

end PEqualNP.Outside.L_lib_2888

theorem PEqualNP.Outside.L_lib_2888 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (h s : Nat) (n : Fin h → Nat) (G : (j : Fin h) → SimpleGraph (Fin (n j)))
  (side : (j : Fin h) → Fin (n j) → Bool),
  (∀ j, 2 ≤ n j) → (∀ j, (G j).Connected) →
  (∀ j a b, (G j).Adj a b → side j a ≠ side j b) →
  let Q := Fin 3
  let F := Fin s
  let V := (j : Fin h) × Fin (n j)
  let X := V ⊕ F
  let full := fun j => ∀ a b, side j a ≠ side j b → (G j).Adj a b
  let base := Finset.univ.prod (fun j => if n j = 2 then (2 : Nat) else 3)
  let lower := Finset.univ.prod (fun j => if n j = 2 then (2 : Nat) else if full j then 3 else 4)
  let covers := fun (U : Type) (k : Nat) (ok : (U → Q) → Prop) =>
    ∃ miss : Fin k → U → Q, ∀ x, ok x → ∃ i, ∀ u, x u ≠ miss i u
  ∀ (P : (F → Q) → Prop) (f : Nat), (∀ k, covers F k P ↔ f ≤ k) →
    let ok := fun x : X → Q => P (fun v => x (.inr v)) ∧
      ∀ j a b, (G j).Adj a b → x (.inl ⟨j,a⟩) ≠ x (.inl ⟨j,b⟩)
    (∀ N, covers X N ok → lower * f ≤ N) ∧
      (covers X (base * f) ok ↔ f = 0 ∨ ∀ j, full j) := by
  intro h s n G side h2 hconn hside Q F V X full base lower covers P f hf ok
  have hlow : ∀ N, covers X N ok → lower * f ≤ N := by
    rintro N ⟨miss, hm⟩
    exact PEqualNP.Outside.L_lib_2888.lower_core h s n G _
      (fun j => @PEqualNP.Outside.L_lib_2888.comp_wit (n j) (G j) (side j) (h2 j) (hconn j)
        (hside j) (Classical.propDecidable _) (Classical.propDecidable _))
      P f hf N miss hm
  refine ⟨hlow, ⟨fun hcov => ?_, fun hor => ?_⟩⟩
  · by_contra hcon
    push_neg at hcon
    obtain ⟨hf0, j0, hj0⟩ := hcon
    have hlt : base < lower := by
      refine PEqualNP.Outside.L_lib_2888.prod_lt_aux _ _ ?_ ?_ j0 ?_
      · intro j
        split_ifs <;> norm_num
      · intro j
        split_ifs <;> norm_num
      · have hn2 : n j0 ≠ 2 := fun e =>
          hj0 (PEqualNP.Outside.L_lib_2888.full_of_two (G j0) (side j0) e (hconn j0))
        rw [if_neg hn2, if_neg hn2]
        split_ifs <;> first | (exfalso; contradiction) | norm_num
    have h1 := hlow _ hcov
    have h2' : base * f < lower * f := Nat.mul_lt_mul_of_pos_right hlt (Nat.pos_of_ne_zero hf0)
    omega
  · rcases hor with hf0 | hall
    · obtain ⟨m0, hm0⟩ := (hf 0).2 (by omega)
      refine ⟨fun _ _ => 0, fun x hx => ?_⟩
      obtain ⟨i, _⟩ := hm0 _ hx.1
      exact i.elim0
    · obtain ⟨mF, hmF⟩ := (hf f).2 le_rfl
      have hbox := fun j => @PEqualNP.Outside.L_lib_2888.comp_cover (n j) (G j) (side j) (h2 j)
        (hconn j) (hside j) (hall j) (Classical.propDecidable _)
      choose box hbox using hbox
      have hcard : Fintype.card ((∀ j, Fin (@ite ℕ (n j = 2) (Classical.propDecidable _) 2 3)) × Fin f)
          = base * f := by
        simp [Fintype.card_pi, base]
      let eq := Fintype.equivFinOfCardEq hcard
      refine ⟨fun t => Sum.elim (fun p => box p.1 ((eq.symm t).1 p.1) p.2) (mF (eq.symm t).2), ?_⟩
      intro x hx
      obtain ⟨q, hq⟩ := hmF _ hx.1
      choose tt htt using fun j => hbox j (fun a => x (.inl ⟨j, a⟩)) (fun a b hab => hx.2 j a b hab)
      refine ⟨eq (tt, q), ?_⟩
      rintro (⟨j, a⟩ | v)
      · simp only [Equiv.symm_apply_apply, Sum.elim_inl]
        exact htt j a
      · simp only [Equiv.symm_apply_apply, Sum.elim_inr]
        exact hq v
