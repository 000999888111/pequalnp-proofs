import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_613

def col {n : ℕ} (f : Fin n → Fin 3) (v : Fin n) (h : ℤ) : Fin 3 :=
  Fin.ofNat 3 (((((f v).val : ℤ) + 2 * h) % 3).toNat)

lemma col_val {n : ℕ} (f : Fin n → Fin 3) (v : Fin n) (h : ℤ) :
    ((col f v h).val : ℤ) = (((f v).val : ℤ) + 2 * h) % 3 := by
  unfold col
  have h1 : 0 ≤ (((f v).val : ℤ) + 2 * h) % 3 := Int.emod_nonneg _ (by omega)
  have h2 : (((f v).val : ℤ) + 2 * h) % 3 < 3 := Int.emod_lt_of_pos _ (by omega)
  simp only [Fin.val_ofNat]
  omega

lemma col_zero {n : ℕ} (f : Fin n → Fin 3) (v : Fin n) : col f v 0 = f v := by
  ext
  have h := col_val f v 0
  have hv : (f v).val < 3 := (f v).isLt
  omega

lemma col_add_mul_three {n : ℕ} (f : Fin n → Fin 3) (v : Fin n) (h t : ℤ) :
    col f v (h + 3 * t) = col f v h := by
  ext
  have h1 := col_val f v (h + 3 * t)
  have h2 := col_val f v h
  have hmod : (((f v).val : ℤ) + 2 * (h + 3 * t)) % 3 = (((f v).val : ℤ) + 2 * h) % 3 := by
    have : ((f v).val : ℤ) + 2 * (h + 3 * t) = ((f v).val : ℤ) + 2 * h + 3 * (2 * t) := by ring
    rw [this, Int.add_mul_emod_self_left]
  omega

lemma col_ne_of_zeroEdge {n : ℕ} (f : Fin n → Fin 3) {u v : Fin n}
    (hf : (f v).val = ((f u).val + 1) % 3) {hu hv : ℤ}
    (h1 : hv ≤ hu) (h2 : hu ≤ hv + 1) : col f u hu ≠ col f v hv := by
  intro heq
  have hu' := col_val f u hu
  have hv' := col_val f v hv
  rw [heq] at hu'
  omega

lemma col_step_exists {n : ℕ} (f : Fin n → Fin 3) (v : Fin n) (h : ℤ) (c : Fin 3)
    (hne : col f v h ≠ c) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ col f v (h + d) = c := by
  have h0 := col_val f v h
  have h1 := col_val f v (h + 1)
  have hm := col_val f v (h + -1)
  have hc : c.val < 3 := c.isLt
  have hne' : (col f v h).val ≠ c.val := fun heq => hne (Fin.ext heq)
  by_cases hcase : (col f v (h + 1)).val = c.val
  · exact ⟨1, Or.inl rfl, Fin.ext hcase⟩
  · refine ⟨-1, Or.inr rfl, Fin.ext ?_⟩
    omega

lemma col_ne_step {n : ℕ} (f : Fin n → Fin 3) (v : Fin n) (h d : ℤ) (hd : d = 1 ∨ d = -1) :
    col f v h ≠ col f v (h + d) := by
  intro heq
  have h0 := col_val f v h
  have h1 := col_val f v (h + d)
  rw [heq] at h0
  rcases hd with rfl | rfl <;> omega

lemma edge_zero_of_ne {n : ℕ} (f : Fin n → Fin 3) {u v : Fin n} (hne : f u ≠ f v) :
    ((f v).val = ((f u).val + 1) % 3) ∨ ((f u).val = ((f v).val + 1) % 3) := by
  have hu : (f u).val < 3 := (f u).isLt
  have hv : (f v).val < 3 := (f v).isLt
  have hne' : (f u).val ≠ (f v).val := fun h => hne (Fin.ext h)
  omega

def zeroEdge {n : ℕ} (E : Fin n → Fin n → Prop) (f : Fin n → Fin 3) (u v : Fin n) : Prop :=
  E u v ∧ (f v).val = ((f u).val + 1) % 3

inductive ZeroPath {n : ℕ} (E : Fin n → Fin n → Prop) (f : Fin n → Fin 3) : Fin n → Fin n → Prop
  | single {u v : Fin n} : zeroEdge E f u v → ZeroPath E f u v
  | step {u v w : Fin n} : zeroEdge E f u v → ZeroPath E f v w → ZeroPath E f u w

lemma ZeroPath.trans {n : ℕ} {E : Fin n → Fin n → Prop} {f : Fin n → Fin 3}
    {u v w : Fin n} (h1 : ZeroPath E f u v) (h2 : ZeroPath E f v w) : ZeroPath E f u w := by
  induction h1 with
  | single he => exact ZeroPath.step he h2
  | step he _ ih => exact ZeroPath.step he (ih h2)

def onZeroCycle {n : ℕ} (E : Fin n → Fin n → Prop) (f : Fin n → Fin 3) (v : Fin n) : Prop :=
  ZeroPath E f v v

def graphEdge {n : ℕ} (E : Fin n → Fin n → Prop) (f : Fin n → Fin 3)
    (base : Fin n → Fin 3 → Bool) (x y : Fin (n + 1)) (c : ℕ) : Prop :=
  (∃ u v : Fin n, x = u.succ ∧ y = v.succ ∧
    ((zeroEdge E f u v ∧ c = 0) ∨ (zeroEdge E f v u ∧ c = 1))) ∨
  (∃ v : Fin n, x = 0 ∧ y = v.succ ∧
    ((base v (col f v 1) = false ∧ c = 0) ∨
     (base v (col f v 2) = false ∧ c = 1) ∨
     (onZeroCycle E f v ∧ c = 0))) ∨
  (∃ v : Fin n, x = v.succ ∧ y = 0 ∧
    ((base v (col f v (-1)) = false ∧ c = 0) ∨
     (base v (col f v (-2)) = false ∧ c = 1) ∨
     (onZeroCycle E f v ∧ c = 0)))

inductive Reach {n : ℕ} (edge : Fin (n + 1) → Fin (n + 1) → ℕ → Prop) :
    Fin (n + 1) → Fin (n + 1) → ℕ → Prop
  | refl (x : Fin (n + 1)) : Reach edge x x 0
  | step {x y z : Fin (n + 1)} {c d : ℕ} :
      edge x y c → Reach edge y z d → Reach edge x z (c + d)

lemma Reach.trans {n : ℕ} {edge : Fin (n + 1) → Fin (n + 1) → ℕ → Prop}
    {x y z : Fin (n + 1)} {c d : ℕ}
    (h1 : Reach edge x y c) (h2 : Reach edge y z d) : Reach edge x z (c + d) := by
  induction h1 with
  | refl _ => simpa using h2
  | step he _ ih =>
    rw [Nat.add_assoc]
    exact Reach.step he (ih h2)

lemma Reach.single {n : ℕ} {edge : Fin (n + 1) → Fin (n + 1) → ℕ → Prop}
    {x y : Fin (n + 1)} {c : ℕ} (h : edge x y c) : Reach edge x y c := by
  simpa using Reach.step h (Reach.refl y)

noncomputable def dist {n : ℕ} (edge : Fin (n + 1) → Fin (n + 1) → ℕ → Prop)
    (x y : Fin (n + 1)) : WithTop ℕ :=
  open Classical in
  if h : ∃ d : ℕ, Reach edge x y d then (Nat.find h : WithTop ℕ) else ⊤

lemma dist_le_of_reach {n : ℕ} {edge : Fin (n + 1) → Fin (n + 1) → ℕ → Prop}
    {x y : Fin (n + 1)} {d : ℕ} (h : Reach edge x y d) :
    dist edge x y ≤ (d : WithTop ℕ) := by
  classical
  unfold dist
  have hex : ∃ d', Reach edge x y d' := ⟨d, h⟩
  rw [dif_pos hex]
  exact WithTop.coe_le_coe.mpr (Nat.find_min' hex h)

lemma dist_self {n : ℕ} (edge : Fin (n + 1) → Fin (n + 1) → ℕ → Prop) (x : Fin (n + 1)) :
    dist edge x x = 0 := by
  have h := dist_le_of_reach (Reach.refl x : Reach edge x x 0)
  exact le_antisymm h (bot_le)

lemma reach_of_dist_ne_top {n : ℕ} {edge : Fin (n + 1) → Fin (n + 1) → ℕ → Prop}
    {x y : Fin (n + 1)} (h : dist edge x y ≠ ⊤) :
    ∃ d : ℕ, dist edge x y = (d : WithTop ℕ) ∧ Reach edge x y d := by
  classical
  unfold dist at h ⊢
  by_cases hex : ∃ d : ℕ, Reach edge x y d
  · rw [dif_pos hex]
    exact ⟨Nat.find hex, rfl, Nat.find_spec hex⟩
  · rw [dif_neg hex] at h
    exact False.elim (h rfl)

lemma dist_triangle {n : ℕ} (edge : Fin (n + 1) → Fin (n + 1) → ℕ → Prop)
    (x y z : Fin (n + 1)) :
    dist edge x z ≤ dist edge x y + dist edge y z := by
  by_cases hxy : dist edge x y = ⊤
  · simp [hxy]
  by_cases hyz : dist edge y z = ⊤
  · simp [hyz]
  obtain ⟨d1, hd1, hr1⟩ := reach_of_dist_ne_top hxy
  obtain ⟨d2, hd2, hr2⟩ := reach_of_dist_ne_top hyz
  rw [hd1, hd2]
  exact_mod_cast dist_le_of_reach (hr1.trans hr2)

lemma potential_diff_le_of_reach {n : ℕ} {edge : Fin (n + 1) → Fin (n + 1) → ℕ → Prop}
    {H : Fin (n + 1) → ℤ}
    (hH : ∀ x y c, edge x y c → H y - H x ≤ (c : ℤ))
    {x y : Fin (n + 1)} {d : ℕ} (hr : Reach edge x y d) :
    H y - H x ≤ (d : ℤ) := by
  induction hr with
  | refl _ => omega
  | step he _ ih =>
    have h1 := hH _ _ _ he
    omega

lemma potential_diff_le_dist {n : ℕ} {edge : Fin (n + 1) → Fin (n + 1) → ℕ → Prop}
    {H : Fin (n + 1) → ℤ}
    (hH : ∀ x y c, edge x y c → H y - H x ≤ (c : ℤ))
    {x y : Fin (n + 1)} {d : ℕ} (hd : dist edge x y = (d : WithTop ℕ)) :
    H y - H x ≤ (d : ℤ) := by
  obtain ⟨d', hd', hr⟩ := reach_of_dist_ne_top (by rw [hd]; exact WithTop.coe_ne_top)
  rw [hd] at hd'
  have heq : d = d' := WithTop.coe_injective hd'
  subst heq
  exact potential_diff_le_of_reach hH hr

lemma zeroPath_potential_le {n : ℕ} {E : Fin n → Fin n → Prop} {f : Fin n → Fin 3}
    {H : Fin n → ℤ} (hH : ∀ u v, zeroEdge E f u v → H v ≤ H u)
    {u v : Fin n} (hp : ZeroPath E f u v) : H v ≤ H u := by
  induction hp with
  | single he => exact hH _ _ he
  | step he _ ih => exact le_trans ih (hH _ _ he)

lemma zeroCycle_const {n : ℕ} {E : Fin n → Fin n → Prop} {f : Fin n → Fin 3}
    {m : ℕ} (H : ℕ → Fin n → ℤ) (hH0 : ∀ v, H 0 v = 0)
    (hstep : ∀ t ≤ m, ∀ u v, zeroEdge E f u v → H t v ≤ H t u)
    (hsingle : ∀ t < m, ∃ v, ∀ u, u ≠ v → H (t + 1) u = H t u)
    (hirr : ∀ v, ¬ E v v)
    (v : Fin n) (hcyc : onZeroCycle E f v) :
    ∀ t ≤ m, H t v = 0 := by
  intro t ht
  induction t with
  | zero => exact hH0 v
  | succ t ih =>
    have ht' : t < m := Nat.lt_of_succ_le ht
    obtain ⟨w, hw⟩ := hsingle t ht'
    by_cases hvw : v = w
    · subst hvw
      rcases hcyc with he | ⟨he, hp⟩
      · exact False.elim (hirr v he.1)
      · rename_i u
        have huv : u ≠ v := fun h => hirr v (h ▸ he.1)
        have h1 : H (t + 1) u ≤ H (t + 1) v := hstep (t + 1) ht v u he
        have h2 : H (t + 1) v ≤ H (t + 1) u := zeroPath_potential_le (hstep (t + 1) ht) hp
        have h3 : H (t + 1) u = H t u := hw u huv
        have h4 : H t u ≤ H t v := hstep t (Nat.le_of_lt ht') v u he
        have h5 : H t v ≤ H t u := zeroPath_potential_le (hstep t (Nat.le_of_lt ht')) hp
        have h6 : H t v = 0 := ih (Nat.le_of_lt ht')
        omega
    · rw [hw v hvw, ih (Nat.le_of_lt ht')]

lemma discrete_ivt {m : ℕ} (a : ℕ → ℤ)
    (hstep : ∀ t < m, |a (t + 1) - a t| ≤ 1)
    (z : ℤ) (hlo : min (a 0) (a m) ≤ z) (hhi : z ≤ max (a 0) (a m)) :
    ∃ t ≤ m, a t = z := by
  induction m with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    omega
  | succ m ih =>
    have hlast := hstep m (Nat.lt_succ_self m)
    rw [abs_le] at hlast
    by_cases hz : z = a (m + 1)
    · exact ⟨m + 1, le_rfl, hz.symm⟩
    · have hlo' : min (a 0) (a m) ≤ z := by omega
      have hhi' : z ≤ max (a 0) (a m) := by omega
      obtain ⟨t, ht, hat⟩ := ih (fun s hs => hstep s (Nat.lt_succ_of_lt hs)) hlo' hhi'
      exact ⟨t, Nat.le_succ_of_le ht, hat⟩

lemma compress_heights {k : ℕ} (D : Fin (k + 1) → Fin (k + 1) → WithTop ℕ)
    (h : Fin (k + 1) → ℤ) (h0 : h 0 = 0)
    (hdiff : ∀ i j (d : ℕ), D i j = (d : WithTop ℕ) → h j - h i ≤ (d : ℤ)) :
    ∃ h' : Fin (k + 1) → ℤ,
      h' 0 = 0 ∧
      (∀ i, |h' i| ≤ (2 * k : ℕ)) ∧
      (∀ i j (d : ℕ), D i j = (d : WithTop ℕ) → h' j - h' i ≤ (d : ℤ)) ∧
      (∀ i, ∃ q : ℤ, h' i = h i + 3 * q) ∧
      (∀ i, min 0 (h i) ≤ h' i ∧ h' i ≤ max 0 (h i)) := by
  classical
  let P : (Fin (k + 1) → ℤ) → Prop := fun g =>
    g 0 = 0 ∧
    (∀ i j (d : ℕ), D i j = (d : WithTop ℕ) → g j - g i ≤ (d : ℤ)) ∧
    (∀ i, ∃ q : ℤ, g i = h i + 3 * q) ∧
    (∀ i, min 0 (h i) ≤ g i ∧ g i ≤ max 0 (h i))
  have hP0 : P h := ⟨h0, hdiff, fun i => ⟨0, by ring⟩, fun i => ⟨min_le_right _ _, le_max_right _ _⟩⟩
  let weight : (Fin (k + 1) → ℤ) → ℕ := fun g => ∑ i : Fin (k + 1), (g i).natAbs
  have hex : ∃ n : ℕ, ∃ g, P g ∧ weight g = n := ⟨weight h, h, hP0, rfl⟩
  let m := Nat.find hex
  obtain ⟨g, hgP, hgm⟩ := Nat.find_spec hex
  have hmin : ∀ g', P g' → m ≤ weight g' := fun g' hg' => Nat.find_min' hex ⟨g', hg', rfl⟩
  refine ⟨g, hgP.1, ?_, hgP.2.1, hgP.2.2.1, hgP.2.2.2⟩
  intro i0
  rw [abs_le]
  constructor
  · by_contra hlt
    push_neg at hlt
    have hgap : ∃ a : ℤ, -((2 * k : ℕ) : ℤ) - 1 ≤ a ∧ a ≤ -3 ∧
        ∀ j : Fin (k + 1), g j ≤ a ∨ a + 3 ≤ g j := by
      by_contra hnogap
      push_neg at hnogap
      have hbad : ∀ t : Fin k, ∃ j : Fin (k + 1),
          -((2 * t.val + 2 : ℕ) : ℤ) ≤ g j ∧ g j ≤ -((2 * t.val + 1 : ℕ) : ℤ) := by
        intro t
        have ha1 : -((2 * k : ℕ) : ℤ) - 1 ≤ -((2 * t.val + 3 : ℕ) : ℤ) := by omega
        have ha2 : -((2 * t.val + 3 : ℕ) : ℤ) ≤ -3 := by omega
        obtain ⟨j, hj1, hj2⟩ := hnogap (-((2 * t.val + 3 : ℕ) : ℤ)) ha1 ha2
        exact ⟨j, by omega, by omega⟩
      choose f_idx hf_idx using hbad
      let S : Finset (Fin (k + 1)) := Finset.univ.image f_idx
      have hcard_S : S.card = k := by
        rw [Finset.card_image_of_injective]
        · exact Fintype.card_fin k
        · intro t1 t2 heq
          have h1 := hf_idx t1
          have h2 := hf_idx t2
          rw [heq] at h1
          ext
          omega
      have h0_notin : (0 : Fin (k + 1)) ∉ S := by
        intro hmem
        rw [Finset.mem_image] at hmem
        obtain ⟨t, _, ht⟩ := hmem
        have h1 := hf_idx t
        rw [ht, hgP.1] at h1
        omega
      have hi0_notin : i0 ∉ S := by
        intro hmem
        rw [Finset.mem_image] at hmem
        obtain ⟨t, _, ht⟩ := hmem
        have h1 := hf_idx t
        rw [ht] at h1
        omega
      have h0_ne_i0 : (0 : Fin (k + 1)) ≠ i0 := by
        intro heq
        rw [← heq, hgP.1] at hlt
        omega
      have hle : (insert (0 : Fin (k + 1)) (insert i0 S)).card ≤ Fintype.card (Fin (k + 1)) :=
        Finset.card_le_univ _
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hi0_notin, hcard_S, Fintype.card_fin] at hle
      · omega
      · simp [h0_ne_i0, h0_notin]
    obtain ⟨a, ha1, ha2, hsplit⟩ := hgap
    let g' : Fin (k + 1) → ℤ := fun j => if g j ≤ a then g j + 3 else g j
    have hg'P : P g' := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [g', hgP.1]
        rw [if_neg (by omega)]
      · intro i j d hd
        have hij := hgP.2.1 i j d hd
        have hi := hsplit i
        have hj := hsplit j
        simp only [g']
        split_ifs <;> omega
      · intro j
        obtain ⟨q, hq⟩ := hgP.2.2.1 j
        simp only [g']
        split_ifs
        · exact ⟨q + 1, by omega⟩
        · exact ⟨q, hq⟩
      · intro j
        have hj := hgP.2.2.2 j
        simp only [g']
        split_ifs <;> omega
    have hlt_w : weight g' < weight g := by
      apply Finset.sum_lt_sum
      · intro j _
        simp only [g']
        split_ifs <;> omega
      · refine ⟨i0, Finset.mem_univ _, ?_⟩
        simp only [g']
        rw [if_pos (by omega)]
        omega
    have := hmin g' hg'P
    omega
  · by_contra hgt
    push_neg at hgt
    have hgap : ∃ a : ℤ, 3 ≤ a ∧ a ≤ ((2 * k : ℕ) : ℤ) + 1 ∧
        ∀ j : Fin (k + 1), g j ≤ a - 3 ∨ a ≤ g j := by
      by_contra hnogap
      push_neg at hnogap
      have hbad : ∀ t : Fin k, ∃ j : Fin (k + 1),
          ((2 * t.val + 1 : ℕ) : ℤ) ≤ g j ∧ g j ≤ ((2 * t.val + 2 : ℕ) : ℤ) := by
        intro t
        have ha1 : (3 : ℤ) ≤ ((2 * t.val + 3 : ℕ) : ℤ) := by omega
        have ha2 : ((2 * t.val + 3 : ℕ) : ℤ) ≤ ((2 * k : ℕ) : ℤ) + 1 := by omega
        obtain ⟨j, hj1, hj2⟩ := hnogap ((2 * t.val + 3 : ℕ) : ℤ) ha1 ha2
        exact ⟨j, by omega, by omega⟩
      choose f_idx hf_idx using hbad
      let S : Finset (Fin (k + 1)) := Finset.univ.image f_idx
      have hcard_S : S.card = k := by
        rw [Finset.card_image_of_injective]
        · exact Fintype.card_fin k
        · intro t1 t2 heq
          have h1 := hf_idx t1
          have h2 := hf_idx t2
          rw [heq] at h1
          ext
          omega
      have h0_notin : (0 : Fin (k + 1)) ∉ S := by
        intro hmem
        rw [Finset.mem_image] at hmem
        obtain ⟨t, _, ht⟩ := hmem
        have h1 := hf_idx t
        rw [ht, hgP.1] at h1
        omega
      have hi0_notin : i0 ∉ S := by
        intro hmem
        rw [Finset.mem_image] at hmem
        obtain ⟨t, _, ht⟩ := hmem
        have h1 := hf_idx t
        rw [ht] at h1
        omega
      have h0_ne_i0 : (0 : Fin (k + 1)) ≠ i0 := by
        intro heq
        rw [← heq, hgP.1] at hgt
        omega
      have hle : (insert (0 : Fin (k + 1)) (insert i0 S)).card ≤ Fintype.card (Fin (k + 1)) :=
        Finset.card_le_univ _
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hi0_notin, hcard_S, Fintype.card_fin] at hle
      · omega
      · simp [h0_ne_i0, h0_notin]
    obtain ⟨a, ha1, ha2, hsplit⟩ := hgap
    let g' : Fin (k + 1) → ℤ := fun j => if a ≤ g j then g j - 3 else g j
    have hg'P : P g' := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [g', hgP.1]
        rw [if_neg (by omega)]
      · intro i j d hd
        have hij := hgP.2.1 i j d hd
        have hi := hsplit i
        have hj := hsplit j
        simp only [g']
        split_ifs <;> omega
      · intro j
        obtain ⟨q, hq⟩ := hgP.2.2.1 j
        simp only [g']
        split_ifs
        · exact ⟨q - 1, by omega⟩
        · exact ⟨q, hq⟩
      · intro j
        have hj := hgP.2.2.2 j
        simp only [g']
        split_ifs <;> omega
    have hlt_w : weight g' < weight g := by
      apply Finset.sum_lt_sum
      · intro j _
        simp only [g']
        split_ifs <;> omega
      · refine ⟨i0, Finset.mem_univ _, ?_⟩
        simp only [g']
        rw [if_pos (by omega)]
        omega
    have := hmin g' hg'P
    omega

lemma exists_zero_source {n : ℕ} {E : Fin n → Fin n → Prop} {f : Fin n → Fin 3}
    (S : Finset (Fin n)) (hSne : S.Nonempty)
    (hnocyc : ∀ v ∈ S, ¬ onZeroCycle E f v) :
    ∃ v ∈ S, ∀ u ∈ S, ¬ zeroEdge E f u v := by
  by_contra h
  push_neg at h
  choose prev hprevS hpreve using h
  obtain ⟨v0, hv0⟩ := hSne
  let seq : ℕ → Fin n := fun t => Nat.rec v0 (fun _ acc => if hacc : acc ∈ S then prev acc hacc else v0) t
  have hseqS : ∀ t, seq t ∈ S := by
    intro t
    induction t with
    | zero => exact hv0
    | succ t ih =>
      simp only [seq, dif_pos ih]
      exact hprevS (seq t) ih
  have hseqE : ∀ t, zeroEdge E f (seq (t + 1)) (seq t) := by
    intro t
    have ih := hseqS t
    simp only [seq, dif_pos ih]
    exact hpreve (seq t) ih
  have hpath : ∀ a b, a < b → ZeroPath E f (seq b) (seq a) := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    induction d with
    | zero => exact ZeroPath.single (hseqE a)
    | succ d ih =>
      have he : zeroEdge E f (seq (a + (d + 1) + 1)) (seq (a + d + 1)) := by
        have h1 : a + (d + 1) + 1 = a + d + 1 + 1 := by omega
        rw [h1]
        exact hseqE (a + d + 1)
      exact ZeroPath.step he (ih (by omega))
  have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (n + 1) => seq t.val) hcard
  have hlt : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hij)
  rcases hlt with h1 | h1
  · have hp := hpath i.val j.val h1
    rw [← heq] at hp
    exact hnocyc (seq i.val) (hseqS i.val) hp
  · have hp := hpath j.val i.val h1
    rw [heq] at hp
    exact hnocyc (seq j.val) (hseqS j.val) hp

lemma exists_zero_sink {n : ℕ} {E : Fin n → Fin n → Prop} {f : Fin n → Fin 3}
    (S : Finset (Fin n)) (hSne : S.Nonempty)
    (hnocyc : ∀ v ∈ S, ¬ onZeroCycle E f v) :
    ∃ v ∈ S, ∀ u ∈ S, ¬ zeroEdge E f v u := by
  by_contra h
  push_neg at h
  choose nxt hnxtS hnxte using h
  obtain ⟨v0, hv0⟩ := hSne
  let seq : ℕ → Fin n := fun t => Nat.rec v0 (fun _ acc => if hacc : acc ∈ S then nxt acc hacc else v0) t
  have hseqS : ∀ t, seq t ∈ S := by
    intro t
    induction t with
    | zero => exact hv0
    | succ t ih =>
      simp only [seq, dif_pos ih]
      exact hnxtS (seq t) ih
  have hseqE : ∀ t, zeroEdge E f (seq t) (seq (t + 1)) := by
    intro t
    have ih := hseqS t
    simp only [seq, dif_pos ih]
    exact hnxte (seq t) ih
  have hpath : ∀ a b, a < b → ZeroPath E f (seq a) (seq b) := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    induction d with
    | zero => exact ZeroPath.single (hseqE a)
    | succ d ih =>
      have he : zeroEdge E f (seq (a + d + 1)) (seq (a + (d + 1) + 1)) := by
        have h1 : a + (d + 1) + 1 = a + d + 1 + 1 := by omega
        rw [h1]
        exact hseqE (a + d + 1)
      exact (ih (by omega)).trans (ZeroPath.single he)
  have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (n + 1) => seq t.val) hcard
  have hlt : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hij)
  rcases hlt with h1 | h1
  · have hp := hpath i.val j.val h1
    rw [heq] at hp
    exact hnocyc (seq j.val) (hseqS j.val) hp
  · have hp := hpath j.val i.val h1
    rw [← heq] at hp
    exact hnocyc (seq i.val) (hseqS i.val) hp

lemma walk_up {n : ℕ} {E : Fin n → Fin n → Prop} {f : Fin n → Fin 3}
    (M : ℕ) :
    ∀ (H_cur H_goal : Fin n → ℤ),
      (∀ v, H_cur v ≤ H_goal v) →
      (∑ v : Fin n, (H_goal v - H_cur v).toNat) = M →
      (∀ u v, zeroEdge E f u v → H_cur v ≤ H_cur u ∧ H_cur u ≤ H_cur v + 1) →
      (∀ u v, zeroEdge E f u v → H_goal v ≤ H_goal u ∧ H_goal u ≤ H_goal v + 1) →
      (∀ v, onZeroCycle E f v → H_cur v = H_goal v) →
      ∃ seq : ℕ → Fin n → ℤ,
        seq 0 = H_cur ∧ seq M = H_goal ∧
        (∀ t ≤ M, (∀ u v, zeroEdge E f u v → seq t v ≤ seq t u ∧ seq t u ≤ seq t v + 1) ∧
          ∀ v, H_cur v ≤ seq t v ∧ seq t v ≤ H_goal v) ∧
        (∀ t < M, ∃ v, seq (t + 1) v = seq t v + 1 ∧ ∀ u, u ≠ v → seq (t + 1) u = seq t u) := by
  induction M with
  | zero =>
    intro H_cur H_goal hle hsum hcur _ _
    have heq : H_cur = H_goal := by
      funext v
      have h0 : (H_goal v - H_cur v).toNat = 0 := by
        have := Finset.sum_eq_zero_iff.mp hsum v (Finset.mem_univ v)
        exact this
      have := hle v
      omega
    subst heq
    exact ⟨fun _ => H_cur, rfl, rfl, fun _ _ => ⟨hcur, fun v => ⟨le_rfl, le_rfl⟩⟩, fun t ht => by omega⟩
  | succ M ih =>
    intro H_cur H_goal hle hsum hcur hgoal hcyc
    classical
    let U : Finset (Fin n) := Finset.univ.filter (fun v => H_cur v < H_goal v)
    have hUne : U.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : ∑ v : Fin n, (H_goal v - H_cur v).toNat = 0 := by
        apply Finset.sum_eq_zero
        intro v _
        have hnot : v ∉ U := by rw [hemp]; simp
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        have := hle v
        omega
      omega
    obtain ⟨v_min, hv_minU, hv_min⟩ := U.exists_min_image H_cur hUne
    let S : Finset (Fin n) := U.filter (fun v => H_cur v = H_cur v_min)
    have hSne : S.Nonempty := ⟨v_min, Finset.mem_filter.mpr ⟨hv_minU, rfl⟩⟩
    have hnocyc : ∀ v ∈ S, ¬ onZeroCycle E f v := by
      intro v hv hc
      have hvU : v ∈ U := (Finset.mem_filter.mp hv).1
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hvU
      have := hcyc v hc
      omega
    obtain ⟨v0, hv0S, hv0src⟩ := exists_zero_source S hSne hnocyc
    have hv0U : v0 ∈ U := (Finset.mem_filter.mp hv0S).1
    have hv0eq : H_cur v0 = H_cur v_min := (Finset.mem_filter.mp hv0S).2
    have hv0lt : H_cur v0 < H_goal v0 := (Finset.mem_filter.mp hv0U).2
    let H_next : Fin n → ℤ := Function.update H_cur v0 (H_cur v0 + 1)
    have hle' : ∀ v, H_next v ≤ H_goal v := by
      intro v
      by_cases h : v = v0
      · subst h; simp only [H_next, Function.update_self]; omega
      · simp only [H_next, Function.update_of_ne h]; exact hle v
    have hsum' : ∑ v : Fin n, (H_goal v - H_next v).toNat = M := by
      have hdiff : (∑ v : Fin n, (H_goal v - H_next v).toNat) + 1 = ∑ v : Fin n, (H_goal v - H_cur v).toNat := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0)]
        have hrest : ∑ x ∈ Finset.univ.erase v0, (H_goal x - H_next x).toNat =
            ∑ x ∈ Finset.univ.erase v0, (H_goal x - H_cur x).toNat := by
          apply Finset.sum_congr rfl
          intro x hx
          have hne : x ≠ v0 := (Finset.mem_erase.mp hx).1
          simp [H_next, Function.update, hne]
        rw [hrest]
        simp only [H_next, Function.update_self]
        omega
      omega
    have hnext_edge : ∀ u v, zeroEdge E f u v → H_next v ≤ H_next u ∧ H_next u ≤ H_next v + 1 := by
      intro u v he
      have hc := hcur u v he
      have hg := hgoal u v he
      by_cases hu : u = v0
      · subst hu
        by_cases hv : v = u
        · subst hv; omega
        · simp only [H_next, Function.update_self, Function.update_of_ne hv]
          constructor
          · omega
          · by_contra hgt
            push_neg at hgt
            have heq_uv : H_cur u = H_cur v + 1 := by omega
            have hvnotU : v ∉ U := by
              intro hvU
              have := hv_min v hvU
              omega
            simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hvnotU
            omega
      · by_cases hv : v = v0
        · subst hv
          simp only [H_next, Function.update_self, Function.update_of_ne hu]
          constructor
          · by_contra hgt
            push_neg at hgt
            have heq_uv : H_cur v = H_cur u := by omega
            have huU : u ∈ U := by
              simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
              omega
            have huS : u ∈ S := Finset.mem_filter.mpr ⟨huU, by omega⟩
            exact hv0src u huS he
          · omega
        · simp only [H_next, Function.update_of_ne hu, Function.update_of_ne hv]
          exact hc
    have hcyc' : ∀ v, onZeroCycle E f v → H_next v = H_goal v := by
      intro v hc
      have hne : v ≠ v0 := fun heq => hnocyc v0 hv0S (heq ▸ hc)
      simp only [H_next, Function.update_of_ne hne]
      exact hcyc v hc
    obtain ⟨seq', hseq0, hseqM, hseq_inv, hseq_step⟩ := ih H_next H_goal hle' hsum' hnext_edge hgoal hcyc'
    let seq : ℕ → Fin n → ℤ := fun t => match t with | 0 => H_cur | t + 1 => seq' t
    refine ⟨seq, rfl, hseqM, ?_, ?_⟩
    · intro t ht
      cases t with
      | zero => exact ⟨hcur, fun v => ⟨le_rfl, hle v⟩⟩
      | succ t =>
        have hinv := hseq_inv t (Nat.le_of_succ_le_succ ht)
        refine ⟨hinv.1, fun v => ⟨?_, (hinv.2 v).2⟩⟩
        have hle_next : H_cur v ≤ H_next v := by
          by_cases h : v = v0
          · subst h; simp only [H_next, Function.update_self]; omega
          · simp only [H_next, Function.update_of_ne h]; exact le_rfl
        exact le_trans hle_next (hinv.2 v).1
    · intro t ht
      cases t with
      | zero =>
        refine ⟨v0, ?_, ?_⟩
        · simp only [seq, hseq0, H_next, Function.update_self]
        · intro u hu
          simp only [seq, hseq0, H_next, Function.update_of_ne hu]
      | succ t =>
        exact hseq_step t (Nat.lt_of_succ_lt_succ ht)

lemma walk_down {n : ℕ} {E : Fin n → Fin n → Prop} {f : Fin n → Fin 3}
    (M : ℕ) :
    ∀ (H_cur H_goal : Fin n → ℤ),
      (∀ v, H_goal v ≤ H_cur v) →
      (∑ v : Fin n, (H_cur v - H_goal v).toNat) = M →
      (∀ u v, zeroEdge E f u v → H_cur v ≤ H_cur u ∧ H_cur u ≤ H_cur v + 1) →
      (∀ u v, zeroEdge E f u v → H_goal v ≤ H_goal u ∧ H_goal u ≤ H_goal v + 1) →
      (∀ v, onZeroCycle E f v → H_cur v = H_goal v) →
      ∃ seq : ℕ → Fin n → ℤ,
        seq 0 = H_cur ∧ seq M = H_goal ∧
        (∀ t ≤ M, (∀ u v, zeroEdge E f u v → seq t v ≤ seq t u ∧ seq t u ≤ seq t v + 1) ∧
          ∀ v, H_goal v ≤ seq t v ∧ seq t v ≤ H_cur v) ∧
        (∀ t < M, ∃ v, seq (t + 1) v = seq t v - 1 ∧ ∀ u, u ≠ v → seq (t + 1) u = seq t u) := by
  induction M with
  | zero =>
    intro H_cur H_goal hle hsum hcur _ _
    have heq : H_cur = H_goal := by
      funext v
      have h0 : (H_cur v - H_goal v).toNat = 0 := Finset.sum_eq_zero_iff.mp hsum v (Finset.mem_univ v)
      have := hle v
      omega
    subst heq
    exact ⟨fun _ => H_cur, rfl, rfl, fun _ _ => ⟨hcur, fun v => ⟨le_rfl, le_rfl⟩⟩, fun t ht => by omega⟩
  | succ M ih =>
    intro H_cur H_goal hle hsum hcur hgoal hcyc
    classical
    let D : Finset (Fin n) := Finset.univ.filter (fun v => H_goal v < H_cur v)
    have hDne : D.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : ∑ v : Fin n, (H_cur v - H_goal v).toNat = 0 := by
        apply Finset.sum_eq_zero
        intro v _
        have hnot : v ∉ D := by rw [hemp]; simp
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        have := hle v
        omega
      omega
    obtain ⟨v_max, hv_maxD, hv_max⟩ := D.exists_max_image H_cur hDne
    let S : Finset (Fin n) := D.filter (fun v => H_cur v = H_cur v_max)
    have hSne : S.Nonempty := ⟨v_max, Finset.mem_filter.mpr ⟨hv_maxD, rfl⟩⟩
    have hnocyc : ∀ v ∈ S, ¬ onZeroCycle E f v := by
      intro v hv hc
      have hvD : v ∈ D := (Finset.mem_filter.mp hv).1
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hvD
      have := hcyc v hc
      omega
    obtain ⟨v0, hv0S, hv0snk⟩ := exists_zero_sink S hSne hnocyc
    have hv0D : v0 ∈ D := (Finset.mem_filter.mp hv0S).1
    have hv0eq : H_cur v0 = H_cur v_max := (Finset.mem_filter.mp hv0S).2
    have hv0gt : H_goal v0 < H_cur v0 := (Finset.mem_filter.mp hv0D).2
    let H_next : Fin n → ℤ := Function.update H_cur v0 (H_cur v0 - 1)
    have hle' : ∀ v, H_goal v ≤ H_next v := by
      intro v
      by_cases h : v = v0
      · subst h; simp only [H_next, Function.update_self]; omega
      · simp only [H_next, Function.update_of_ne h]; exact hle v
    have hsum' : ∑ v : Fin n, (H_next v - H_goal v).toNat = M := by
      have hdiff : (∑ v : Fin n, (H_next v - H_goal v).toNat) + 1 = ∑ v : Fin n, (H_cur v - H_goal v).toNat := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0)]
        have hrest : ∑ x ∈ Finset.univ.erase v0, (H_next x - H_goal x).toNat =
            ∑ x ∈ Finset.univ.erase v0, (H_cur x - H_goal x).toNat := by
          apply Finset.sum_congr rfl
          intro x hx
          have hne : x ≠ v0 := (Finset.mem_erase.mp hx).1
          simp [H_next, Function.update, hne]
        rw [hrest]
        simp only [H_next, Function.update_self]
        omega
      omega
    have hnext_edge : ∀ u v, zeroEdge E f u v → H_next v ≤ H_next u ∧ H_next u ≤ H_next v + 1 := by
      intro u v he
      have hc := hcur u v he
      have hg := hgoal u v he
      by_cases hu : u = v0
      · subst hu
        by_cases hv : v = u
        · subst hv; omega
        · simp only [H_next, Function.update_self, Function.update_of_ne hv]
          constructor
          · by_contra hgt
            push_neg at hgt
            have heq_uv : H_cur v = H_cur u := by omega
            have hvD : v ∈ D := by
              simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
              omega
            have hvS : v ∈ S := Finset.mem_filter.mpr ⟨hvD, by omega⟩
            exact hv0snk v hvS he
          · omega
      · by_cases hv : v = v0
        · subst hv
          simp only [H_next, Function.update_self, Function.update_of_ne hu]
          constructor
          · omega
          · by_contra hgt
            push_neg at hgt
            have heq_uv : H_cur u = H_cur v + 1 := by omega
            have hunotD : u ∉ D := by
              intro huD
              have := hv_max u huD
              omega
            simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hunotD
            omega
        · simp only [H_next, Function.update_of_ne hu, Function.update_of_ne hv]
          exact hc
    have hcyc' : ∀ v, onZeroCycle E f v → H_next v = H_goal v := by
      intro v hc
      have hne : v ≠ v0 := fun heq => hnocyc v0 hv0S (heq ▸ hc)
      simp only [H_next, Function.update_of_ne hne]
      exact hcyc v hc
    obtain ⟨seq', hseq0, hseqM, hseq_inv, hseq_step⟩ := ih H_next H_goal hle' hsum' hnext_edge hgoal hcyc'
    let seq : ℕ → Fin n → ℤ := fun t => match t with | 0 => H_cur | t + 1 => seq' t
    refine ⟨seq, rfl, hseqM, ?_, ?_⟩
    · intro t ht
      cases t with
      | zero => exact ⟨hcur, fun v => ⟨hle v, le_rfl⟩⟩
      | succ t =>
        have hinv := hseq_inv t (Nat.le_of_succ_le_succ ht)
        refine ⟨hinv.1, fun v => ⟨(hinv.2 v).1, ?_⟩⟩
        have hle_next : H_next v ≤ H_cur v := by
          by_cases h : v = v0
          · subst h; simp only [H_next, Function.update_self]; omega
          · simp only [H_next, Function.update_of_ne h]; exact le_rfl
        exact le_trans (hinv.2 v).2 hle_next
    · intro t ht
      cases t with
      | zero =>
        refine ⟨v0, ?_, ?_⟩
        · simp only [seq, hseq0, H_next, Function.update_self]
        · intro u hu
          simp only [seq, hseq0, H_next, Function.update_of_ne hu]
      | succ t =>
        exact hseq_step t (Nat.lt_of_succ_lt_succ ht)

lemma base_of_bounds {n : ℕ} (f : Fin n → Fin 3) (base : Fin n → Fin 3 → Bool)
    (v : Fin n) (hb0 : base v (f v) = true) (z : ℤ)
    (h1 : base v (col f v 1) = false → z ≤ 0)
    (h2 : base v (col f v 2) = false → z ≤ 1)
    (hm1 : base v (col f v (-1)) = false → 0 ≤ z)
    (hm2 : base v (col f v (-2)) = false → -1 ≤ z) :
    base v (col f v z) = true := by
  have hmod : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
  rcases hmod with h | h | h
  · have hcol : col f v z = f v := by
      have : z = 0 + 3 * (z / 3) := by omega
      rw [this, col_add_mul_three, col_zero]
    rw [hcol]; exact hb0
  · by_contra hfalse
    have hf : base v (col f v z) = false := by
      cases hval : base v (col f v z)
      · rfl
      · exact False.elim (hfalse hval)
    have hcol1 : col f v z = col f v 1 := by
      have : z = 1 + 3 * ((z - 1) / 3) := by omega
      rw [this, col_add_mul_three]
    have hcolm2 : col f v z = col f v (-2) := by
      have : z = (-2) + 3 * ((z + 2) / 3) := by omega
      rw [this, col_add_mul_three]
    have := h1 (hcol1 ▸ hf)
    have := hm2 (hcolm2 ▸ hf)
    omega
  · by_contra hfalse
    have hf : base v (col f v z) = false := by
      cases hval : base v (col f v z)
      · rfl
      · exact False.elim (hfalse hval)
    have hcol2 : col f v z = col f v 2 := by
      have : z = 2 + 3 * ((z - 2) / 3) := by omega
      rw [this, col_add_mul_three]
    have hcolm1 : col f v z = col f v (-1) := by
      have : z = (-1) + 3 * ((z + 1) / 3) := by omega
      rw [this, col_add_mul_three]
    have := h2 (hcol2 ▸ hf)
    have := hm1 (hcolm1 ▸ hf)
    omega

def liftWalk {n : ℕ} (f : Fin n → Fin 3) (g : ℕ → Fin n → Fin 3) : ℕ → Fin n → ℤ
  | 0, _ => 0
  | s + 1, v =>
    let prev := liftWalk f g s v
    if col f v prev = g (s + 1) v then prev
    else if col f v (prev + 1) = g (s + 1) v then prev + 1
    else prev - 1

end PEqualNP.Outside.L_pcx_613

theorem PEqualNP.Outside.L_pcx_613 :
∀ (n k : ℕ) (E : Fin n → Fin n → Prop),
  (∀ u v, E u v ↔ E v u) → (∀ v, ¬ E v v) →
  ∀ (port : Fin k → Fin n) (f : Fin n → Fin 3) (base : Fin n → Fin 3 → Bool),
  let proper := fun g : Fin n → Fin 3 => ∀ u v, E u v → g u ≠ g v
  proper f → (∀ v, base v (f v) = true) →
  let walk := fun (P Q : Fin k → Fin 3 → Bool) (m : ℕ) =>
    ∃ g : ℕ → Fin n → Fin 3, g 0 = f ∧
      (∀ t ≤ m, proper (g t) ∧ (∀ v, base v (g t v) = true) ∧
        ∀ i, P i (g t (port i)) = true) ∧
      (∀ t < m, ∃ v, g t v ≠ g (t+1) v ∧ ∀ u, u ≠ v → g t u = g (t+1) u) ∧
      ∀ i, Q i (g m (port i)) = true
  let color := fun (i : Fin k) (h : ℤ) =>
    Fin.ofNat 3 (((((f (port i)).val : ℤ) + 2*h) % 3).toNat)
  ∃ d : Fin (k+1) → Fin (k+1) → Fin (4*k+1),
    ∀ P Q : Fin k → Fin 3 → Bool,
      let test := ∃ h : Fin (k+1) → ℤ, h 0 = 0 ∧
        (∀ i, |h i| ≤ (2*k : ℕ)) ∧
        (∀ i j, h j - h i ≤ ((d i j).val : ℤ)) ∧
        ∀ i, Q i (color i (h i.succ)) = true ∧
          ∀ t : ℤ, min 0 (h i.succ) ≤ t → t ≤ max 0 (h i.succ) → P i (color i t) = true
      ((∃ m, walk P Q m) ↔ test) ∧ (test → ∃ m ≤ 2*k*n, walk P Q m) := by
  intro n k E hsym hirr port f base proper hpf hbase walk color
  classical
  let edge := PEqualNP.Outside.L_pcx_613.graphEdge E f base
  let emb : Fin (k + 1) → Fin (n + 1) := Fin.cases 0 (fun i => (port i).succ)
  let D : Fin (k + 1) → Fin (k + 1) → WithTop ℕ := fun i j => PEqualNP.Outside.L_pcx_613.dist edge (emb i) (emb j)
  let d : Fin (k + 1) → Fin (k + 1) → Fin (4 * k + 1) := fun i j =>
    match D i j with
    | ⊤ => ⟨4 * k, by omega⟩
    | (w : ℕ) => ⟨min w (4 * k), by omega⟩
  refine ⟨d, fun P Q => ?_⟩
  intro test
  have hrev : test → ∃ m ≤ 2 * k * n, walk P Q m := by
    rintro ⟨h, hh0, hhabs, hhdiff, hPQ⟩
    have hhdist : ∀ i j (w : ℕ), D i j = (w : WithTop ℕ) → h j - h i ≤ (w : ℤ) := by
      intro i j w hw
      have h1 := hhdiff i j
      have hdval : (d i j).val = min w (4 * k) := by
        simp only [d, hw]
        rfl
      rw [hdval] at h1
      have hi := abs_le.mp (hhabs i)
      have hj := abs_le.mp (hhabs j)
      omega
    let S : Fin n → Finset (Fin (k + 1)) := fun v =>
      Finset.univ.filter (fun i => PEqualNP.Outside.L_pcx_613.dist edge (emb i) v.succ ≠ ⊤)
    let H_ext : Fin n → ℤ := fun v =>
      if hS : (S v).Nonempty then
        (S v).inf' hS (fun i => h i + (((PEqualNP.Outside.L_pcx_613.dist edge (emb i) v.succ).untopD 0 : ℕ) : ℤ))
      else 0
    have hHext_le : ∀ v i (w : ℕ), PEqualNP.Outside.L_pcx_613.dist edge (emb i) v.succ = (w : WithTop ℕ) →
        H_ext v ≤ h i + (w : ℤ) := by
      intro v i w hw
      have hiS : i ∈ S v := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hw]
        exact WithTop.coe_ne_top
      have hSne : (S v).Nonempty := ⟨i, hiS⟩
      simp only [H_ext, dif_pos hSne]
      have hle := Finset.inf'_le (f := fun i => h i + (((PEqualNP.Outside.L_pcx_613.dist edge (emb i) v.succ).untopD 0 : ℕ) : ℤ)) hiS
      have huntop : WithTop.untopD 0 (w : WithTop ℕ) = w := rfl
      rw [hw, huntop] at hle
      exact hle
    have hHext_port : ∀ i : Fin k, H_ext (port i) = h i.succ := by
      intro i
      apply le_antisymm
      · have h0 : PEqualNP.Outside.L_pcx_613.dist edge (emb i.succ) (port i).succ = (0 : WithTop ℕ) :=
          PEqualNP.Outside.L_pcx_613.dist_self edge (port i).succ
        have := hHext_le (port i) i.succ 0 h0
        omega
      · have hiS : i.succ ∈ S (port i) := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, emb, Fin.cases_succ,
            PEqualNP.Outside.L_pcx_613.dist_self, ne_eq, WithTop.zero_ne_top, not_false_eq_true]
        have hSne : (S (port i)).Nonempty := ⟨i.succ, hiS⟩
        simp only [H_ext, dif_pos hSne]
        rw [Finset.le_inf'_iff]
        intro j hjS
        have hjne : PEqualNP.Outside.L_pcx_613.dist edge (emb j) (port i).succ ≠ ⊤ :=
          (Finset.mem_filter.mp hjS).2
        obtain ⟨w, hw, _⟩ := PEqualNP.Outside.L_pcx_613.reach_of_dist_ne_top hjne
        have hle := hhdist j i.succ w (by simpa [D, emb] using hw)
        have huntop : WithTop.untopD 0 (w : WithTop ℕ) = w := rfl
        simp only [hw, huntop]
        omega
    have hHext_edge : ∀ u v c, edge u.succ v.succ c → H_ext v - H_ext u ≤ (c : ℤ) := by
      intro u v c he
      by_cases hSu : (S u).Nonempty
      · obtain ⟨i, hiS, hieq⟩ := Finset.exists_mem_eq_inf' hSu
          (fun i => h i + (((PEqualNP.Outside.L_pcx_613.dist edge (emb i) u.succ).untopD 0 : ℕ) : ℤ))
        have hu_eq : H_ext u = h i + (((PEqualNP.Outside.L_pcx_613.dist edge (emb i) u.succ).untopD 0 : ℕ) : ℤ) := by
          simp only [H_ext, dif_pos hSu, hieq]
        have hine : PEqualNP.Outside.L_pcx_613.dist edge (emb i) u.succ ≠ ⊤ :=
          (Finset.mem_filter.mp hiS).2
        obtain ⟨w, hw, hr⟩ := PEqualNP.Outside.L_pcx_613.reach_of_dist_ne_top hine
        have hreach_v : PEqualNP.Outside.L_pcx_613.Reach edge (emb i) v.succ (w + c) :=
          hr.trans (PEqualNP.Outside.L_pcx_613.Reach.single he)
        have hdv_ne : PEqualNP.Outside.L_pcx_613.dist edge (emb i) v.succ ≠ ⊤ := by
          intro htop
          have := PEqualNP.Outside.L_pcx_613.dist_le_of_reach hreach_v
          rw [htop] at this
          exact WithTop.top_ne_coe (le_antisymm this le_top)
        obtain ⟨wv, hwv, _⟩ := PEqualNP.Outside.L_pcx_613.reach_of_dist_ne_top hdv_ne
        have hwv_le : wv ≤ w + c := by
          have := PEqualNP.Outside.L_pcx_613.dist_le_of_reach hreach_v
          rw [hwv] at this
          exact WithTop.coe_le_coe.mp this
        have hv_le := hHext_le v i wv hwv
        have huntop : WithTop.untopD 0 (w : WithTop ℕ) = w := rfl
        rw [hw, huntop] at hu_eq
        omega
      · by_cases hSv : (S v).Nonempty
        · -- Wait: every E-edge is bidirectional in graphEdge, so S u is nonempty iff S v is nonempty!
          obtain ⟨i, hiS⟩ := hSv
          have hine : PEqualNP.Outside.L_pcx_613.dist edge (emb i) v.succ ≠ ⊤ :=
            (Finset.mem_filter.mp hiS).2
          obtain ⟨w, _, hr⟩ := PEqualNP.Outside.L_pcx_613.reach_of_dist_ne_top hine
          have hrev_e : ∃ c', edge v.succ u.succ c' := by
            rcases he with ⟨u', v', hu', hv', h1 | h1⟩ | ⟨v', h0, _⟩ | ⟨v', _, h0, _⟩
            · have hu'' : u' = u := Fin.succ_injective _ hu'.symm
              have hv'' : v' = v := Fin.succ_injective _ hv'.symm
              subst hu''; subst hv''
              exact ⟨1, Or.inl ⟨v', u', rfl, rfl, Or.inr ⟨h1.1, rfl⟩⟩⟩
            · have hu'' : u' = u := Fin.succ_injective _ hu'.symm
              have hv'' : v' = v := Fin.succ_injective _ hv'.symm
              subst hu''; subst hv''
              exact ⟨0, Or.inl ⟨v', u', rfl, rfl, Or.inl ⟨h1.1, rfl⟩⟩⟩
            · exact False.elim (Fin.succ_ne_zero u h0)
            · exact False.elim (Fin.succ_ne_zero v h0)
          obtain ⟨c', hc'⟩ := hrev_e
          have hru : PEqualNP.Outside.L_pcx_613.Reach edge (emb i) u.succ (w + c') :=
            hr.trans (PEqualNP.Outside.L_pcx_613.Reach.single hc')
          have hdu_ne : PEqualNP.Outside.L_pcx_613.dist edge (emb i) u.succ ≠ ⊤ := by
            intro htop
            have := PEqualNP.Outside.L_pcx_613.dist_le_of_reach hru
            rw [htop] at this
            exact WithTop.top_ne_coe (le_antisymm this le_top)
          exact False.elim (hSu ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdu_ne⟩⟩)
        · simp only [H_ext, dif_neg hSu, dif_neg hSv]
          omega
    have hHext_from0 : ∀ v c, edge 0 v.succ c → H_ext v ≤ (c : ℤ) := by
      intro v c he
      have hreach : PEqualNP.Outside.L_pcx_613.Reach edge (emb 0) v.succ c :=
        PEqualNP.Outside.L_pcx_613.Reach.single he
      have hne : PEqualNP.Outside.L_pcx_613.dist edge (emb 0) v.succ ≠ ⊤ := by
        intro htop
        have := PEqualNP.Outside.L_pcx_613.dist_le_of_reach hreach
        rw [htop] at this
        exact WithTop.top_ne_coe (le_antisymm this le_top)
      obtain ⟨w, hw, _⟩ := PEqualNP.Outside.L_pcx_613.reach_of_dist_ne_top hne
      have hw_le : w ≤ c := by
        have := PEqualNP.Outside.L_pcx_613.dist_le_of_reach hreach
        rw [hw] at this
        exact WithTop.coe_le_coe.mp this
      have := hHext_le v 0 w hw
      omega
    have hHext_to0 : ∀ v c, edge v.succ 0 c → -(c : ℤ) ≤ H_ext v := by
      intro v c he
      by_cases hSv : (S v).Nonempty
      · simp only [H_ext, dif_pos hSv]
        rw [Finset.le_inf'_iff]
        intro i hiS
        have hine : PEqualNP.Outside.L_pcx_613.dist edge (emb i) v.succ ≠ ⊤ :=
          (Finset.mem_filter.mp hiS).2
        obtain ⟨w, hw, hr⟩ := PEqualNP.Outside.L_pcx_613.reach_of_dist_ne_top hine
        have hr0 : PEqualNP.Outside.L_pcx_613.Reach edge (emb i) (emb 0) (w + c) :=
          hr.trans (PEqualNP.Outside.L_pcx_613.Reach.single he)
        have hd0_ne : D i 0 ≠ ⊤ := by
          intro htop
          have := PEqualNP.Outside.L_pcx_613.dist_le_of_reach hr0
          rw [show PEqualNP.Outside.L_pcx_613.dist edge (emb i) (emb 0) = D i 0 from rfl, htop] at this
          exact WithTop.top_ne_coe (le_antisymm this le_top)
        obtain ⟨w0, hw0, _⟩ := PEqualNP.Outside.L_pcx_613.reach_of_dist_ne_top hd0_ne
        have hw0_le : w0 ≤ w + c := by
          have := PEqualNP.Outside.L_pcx_613.dist_le_of_reach hr0
          rw [hw0] at this
          exact WithTop.coe_le_coe.mp this
        have hle := hhdist i 0 w0 hw0
        have huntop : WithTop.untopD 0 (w : WithTop ℕ) = w := rfl
        simp only [hw, huntop]
        omega
      · simp only [H_ext, dif_neg hSv]
        omega
    let M2k : ℤ := (2 * k : ℕ)
    let H_tgt : Fin n → ℤ := fun v => max (-M2k) (min M2k (H_ext v))
    have hHtgt_port : ∀ i : Fin k, H_tgt (port i) = h i.succ := by
      intro i
      simp only [H_tgt, hHext_port i]
      have habs := abs_le.mp (hhabs i.succ)
      omega
    have hHtgt_abs : ∀ v, |H_tgt v| ≤ M2k := by
      intro v
      rw [abs_le]
      simp only [H_tgt]
      omega
    have hHtgt_edge : ∀ u v, PEqualNP.Outside.L_pcx_613.zeroEdge E f u v →
        H_tgt v ≤ H_tgt u ∧ H_tgt u ≤ H_tgt v + 1 := by
      intro u v he
      have h1 := hHext_edge u v 0 (Or.inl ⟨u, v, rfl, rfl, Or.inl ⟨he, rfl⟩⟩)
      have h2 := hHext_edge v u 1 (Or.inl ⟨v, u, rfl, rfl, Or.inr ⟨he, rfl⟩⟩)
      simp only [H_tgt]
      omega
    have hHtgt_base : ∀ v,
        (base v (PEqualNP.Outside.L_pcx_613.col f v 1) = false → H_tgt v ≤ 0) ∧
        (base v (PEqualNP.Outside.L_pcx_613.col f v 2) = false → H_tgt v ≤ 1) ∧
        (base v (PEqualNP.Outside.L_pcx_613.col f v (-1)) = false → 0 ≤ H_tgt v) ∧
        (base v (PEqualNP.Outside.L_pcx_613.col f v (-2)) = false → -1 ≤ H_tgt v) := by
      intro v
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hb
        have := hHext_from0 v 0 (Or.inr (Or.inl ⟨v, rfl, rfl, Or.inl ⟨hb, rfl⟩⟩))
        simp only [H_tgt]; omega
      · intro hb
        have := hHext_from0 v 1 (Or.inr (Or.inl ⟨v, rfl, rfl, Or.inr (Or.inl ⟨hb, rfl⟩)⟩))
        simp only [H_tgt]; omega
      · intro hb
        have := hHext_to0 v 0 (Or.inr (Or.inr ⟨v, rfl, rfl, Or.inl ⟨hb, rfl⟩⟩))
        simp only [H_tgt]; omega
      · intro hb
        have := hHext_to0 v 1 (Or.inr (Or.inr ⟨v, rfl, rfl, Or.inr (Or.inl ⟨hb, rfl⟩)⟩))
        simp only [H_tgt]; omega
    have hHtgt_cyc : ∀ v, PEqualNP.Outside.L_pcx_613.onZeroCycle E f v → H_tgt v = 0 := by
      intro v hc
      have h1 := hHext_from0 v 0 (Or.inr (Or.inl ⟨v, rfl, rfl, Or.inr (Or.inr ⟨hc, rfl⟩)⟩))
      have h2 := hHext_to0 v 0 (Or.inr (Or.inr ⟨v, rfl, rfl, Or.inr (Or.inr ⟨hc, rfl⟩)⟩))
      simp only [H_tgt]; omega
    let H_mid : Fin n → ℤ := fun v => max 0 (H_tgt v)
    have hHmid_edge : ∀ u v, PEqualNP.Outside.L_pcx_613.zeroEdge E f u v →
        H_mid v ≤ H_mid u ∧ H_mid u ≤ H_mid v + 1 := by
      intro u v he
      have := hHtgt_edge u v he
      simp only [H_mid]; omega
    let M1 : ℕ := ∑ v : Fin n, (H_mid v - 0).toNat
    let M2 : ℕ := ∑ v : Fin n, (H_mid v - H_tgt v).toNat
    obtain ⟨seq1, hseq1_0, hseq1_M, hseq1_inv, hseq1_step⟩ :=
      PEqualNP.Outside.L_pcx_613.walk_up M1 (fun _ => 0) H_mid
        (fun v => le_max_left 0 (H_tgt v)) rfl
        (fun _ _ _ => ⟨le_rfl, by omega⟩) hHmid_edge
        (fun v hc => by simp only [H_mid, hHtgt_cyc v hc, max_self])
    obtain ⟨seq2, hseq2_0, hseq2_M, hseq2_inv, hseq2_step⟩ :=
      PEqualNP.Outside.L_pcx_613.walk_down M2 H_mid H_tgt
        (fun v => le_max_right 0 (H_tgt v)) rfl
        hHmid_edge hHtgt_edge
        (fun v hc => by simp only [H_mid, hHtgt_cyc v hc, max_self])
    let seq : ℕ → Fin n → ℤ := fun t => if t ≤ M1 then seq1 t else seq2 (t - M1)
    have hseq_len : M1 + M2 ≤ 2 * k * n := by
      have hsum_eq : M1 + M2 = ∑ v : Fin n, (H_tgt v).natAbs := by
        simp only [M1, M2, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro v _
        simp only [H_mid]
        omega
      rw [hsum_eq]
      calc ∑ v : Fin n, (H_tgt v).natAbs
          ≤ ∑ _v : Fin n, 2 * k := by
            apply Finset.sum_le_sum
            intro v _
            have := abs_le.mp (hHtgt_abs v)
            omega
        _ = 2 * k * n := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    refine ⟨M1 + M2, hseq_len, fun t v => PEqualNP.Outside.L_pcx_613.col f v (seq t v), ?_, ?_, ?_, ?_⟩
    · funext v
      simp only [seq, Nat.zero_le, ite_true, hseq1_0, PEqualNP.Outside.L_pcx_613.col_zero]
    · intro t ht
      have hrange : ∀ v, min 0 (H_tgt v) ≤ seq t v ∧ seq t v ≤ max 0 (H_tgt v) := by
        intro v
        simp only [seq]
        split_ifs with h1
        · have := (hseq1_inv t h1).2 v
          simp only [H_mid] at this
          omega
        · have := (hseq2_inv (t - M1) (by omega)).2 v
          simp only [H_mid] at this
          omega
      have hedge_t : ∀ u v, PEqualNP.Outside.L_pcx_613.zeroEdge E f u v →
          seq t v ≤ seq t u ∧ seq t u ≤ seq t v + 1 := by
        intro u v he
        simp only [seq]
        split_ifs with h1
        · exact (hseq1_inv t h1).1 u v he
        · exact (hseq2_inv (t - M1) (by omega)).1 u v he
      refine ⟨?_, ?_, ?_⟩
      · intro u v huv
        rcases PEqualNP.Outside.L_pcx_613.edge_zero_of_ne f (hpf u v huv) with hfv | hfu
        · have h1 := hedge_t u v ⟨huv, hfv⟩
          exact PEqualNP.Outside.L_pcx_613.col_ne_of_zeroEdge f hfv h1.1 h1.2
        · have h1 := hedge_t v u ⟨(hsym u v).mp huv, hfu⟩
          exact (PEqualNP.Outside.L_pcx_613.col_ne_of_zeroEdge f hfu h1.1 h1.2).symm
      · intro v
        have hrv := hrange v
        have hbv := hHtgt_base v
        exact PEqualNP.Outside.L_pcx_613.base_of_bounds f base v (hbase v) (seq t v)
          (fun h => by have := hbv.1 h; omega)
          (fun h => by have := hbv.2.1 h; omega)
          (fun h => by have := hbv.2.2.1 h; omega)
          (fun h => by have := hbv.2.2.2 h; omega)
      · intro i
        have hri := hrange (port i)
        rw [hHtgt_port i] at hri
        exact (hPQ i).2 (seq t (port i)) hri.1 hri.2
    · intro t ht
      by_cases h1 : t < M1
      · obtain ⟨v, hv1, hv2⟩ := hseq1_step t h1
        refine ⟨v, ?_, ?_⟩
        · simp only [seq, Nat.le_of_lt h1, ite_true, Nat.succ_le_of_lt h1, hv1]
          exact PEqualNP.Outside.L_pcx_613.col_ne_step f v (seq1 t v) 1 (Or.inl rfl)
        · intro u hu
          simp only [seq, Nat.le_of_lt h1, ite_true, Nat.succ_le_of_lt h1, hv2 u hu]
      · have ht2 : t - M1 < M2 := by omega
        obtain ⟨v, hv1, hv2⟩ := hseq2_step (t - M1) ht2
        have hseq_t : seq t = seq2 (t - M1) := by
          simp only [seq]
          split_ifs with hle
          · have heq : t = M1 := by omega
            subst heq
            simp [hseq1_M, hseq2_0]
          · rfl
        have hseq_t1 : seq (t + 1) = seq2 (t - M1 + 1) := by
          simp only [seq]
          rw [if_neg (by omega)]
          have : t + 1 - M1 = t - M1 + 1 := by omega
          rw [this]
        refine ⟨v, ?_, ?_⟩
        · dsimp only
          rw [hseq_t, hseq_t1, hv1]
          have : seq2 (t - M1) v - 1 = seq2 (t - M1) v + (-1) := by ring
          rw [this]
          exact PEqualNP.Outside.L_pcx_613.col_ne_step f v (seq2 (t - M1) v) (-1) (Or.inr rfl)
        · intro u hu
          dsimp only
          rw [hseq_t, hseq_t1, hv2 u hu]
    · intro i
      have hseq_end : seq (M1 + M2) = H_tgt := by
        simp only [seq]
        split_ifs with h1
        · have hM2 : M2 = 0 := by omega
          rw [hM2, Nat.add_zero, hseq1_M, ← hseq2_0, ← hM2, hseq2_M]
        · rw [Nat.add_sub_cancel_left, hseq2_M]
      dsimp only
      rw [hseq_end, hHtgt_port i]
      exact (hPQ i).1
  refine ⟨⟨?_, fun ht => let ⟨m, _, hm⟩ := hrev ht; ⟨m, hm⟩⟩, hrev⟩
  rintro ⟨m, g, hg0, hginv, hgstep, hgQ⟩
  let H : ℕ → Fin n → ℤ := PEqualNP.Outside.L_pcx_613.liftWalk f g
  have hHcol : ∀ t ≤ m, ∀ v, PEqualNP.Outside.L_pcx_613.col f v (H t v) = g t v := by
    intro t ht
    induction t with
    | zero =>
      intro v
      simp only [H, PEqualNP.Outside.L_pcx_613.liftWalk, hg0, PEqualNP.Outside.L_pcx_613.col_zero]
    | succ t ih =>
      intro v
      have ihv := ih (Nat.le_of_succ_le ht) v
      simp only [H, PEqualNP.Outside.L_pcx_613.liftWalk]
      split_ifs with h1 h2
      · exact h1
      · exact h2
      · obtain ⟨d, hd, hcd⟩ := PEqualNP.Outside.L_pcx_613.col_step_exists f v (H t v) (g (t + 1) v) h1
        rcases hd with rfl | rfl
        · exact False.elim (h2 hcd)
        · simpa [sub_eq_add_neg] using hcd
  have hHstep1 : ∀ t < m, ∀ v, |H (t + 1) v - H t v| ≤ 1 := by
    intro t _ v
    simp only [H, PEqualNP.Outside.L_pcx_613.liftWalk]
    split_ifs <;> rw [abs_le] <;> omega
  have hHsingle : ∀ t < m, ∃ v, ∀ u, u ≠ v → H (t + 1) u = H t u := by
    intro t ht
    obtain ⟨v, _, hv⟩ := hgstep t ht
    refine ⟨v, fun u hu => ?_⟩
    have h1 : PEqualNP.Outside.L_pcx_613.col f u (H t u) = g (t + 1) u := by
      rw [hHcol t (Nat.le_of_lt ht) u, hv u hu]
    simp only [H, PEqualNP.Outside.L_pcx_613.liftWalk, h1, ite_true]
  have hHedge : ∀ t ≤ m, ∀ u v, PEqualNP.Outside.L_pcx_613.zeroEdge E f u v →
      H t v ≤ H t u ∧ H t u ≤ H t v + 1 := by
    intro t ht
    induction t with
    | zero =>
      intro u v _
      simp only [H, PEqualNP.Outside.L_pcx_613.liftWalk]; omega
    | succ t ih =>
      intro u v he
      have ht' : t < m := Nat.lt_of_succ_le ht
      have hprev := ih (Nat.le_of_lt ht') u v he
      have hne : g (t + 1) u ≠ g (t + 1) v := (hginv (t + 1) ht).1 u v he.1
      rw [← hHcol (t + 1) ht u, ← hHcol (t + 1) ht v] at hne
      have hu1 := abs_le.mp (hHstep1 t ht' u)
      have hv1 := abs_le.mp (hHstep1 t ht' v)
      obtain ⟨w, hw⟩ := hHsingle t ht'
      have hor : H (t + 1) u = H t u ∨ H (t + 1) v = H t v := by
        by_cases huw : u = w
        · subst huw
          have hvw : v ≠ u := fun h => hirr u (h ▸ he.1)
          exact Or.inr (hw v hvw)
        · exact Or.inl (hw u huw)
      have hmod_ne : (((f u).val : ℤ) + 2 * H (t + 1) u) % 3 ≠ (((f v).val : ℤ) + 2 * H (t + 1) v) % 3 := by
        intro hmod
        apply hne
        ext
        have hcu := PEqualNP.Outside.L_pcx_613.col_val f u (H (t + 1) u)
        have hcv := PEqualNP.Outside.L_pcx_613.col_val f v (H (t + 1) v)
        omega
      have hfv := he.2
      rcases hor with h | h <;> omega
  have hHbase : ∀ t ≤ m, ∀ v,
      (base v (PEqualNP.Outside.L_pcx_613.col f v 1) = false → H t v ≤ 0) ∧
      (base v (PEqualNP.Outside.L_pcx_613.col f v 2) = false → H t v ≤ 1) ∧
      (base v (PEqualNP.Outside.L_pcx_613.col f v (-1)) = false → 0 ≤ H t v) ∧
      (base v (PEqualNP.Outside.L_pcx_613.col f v (-2)) = false → -1 ≤ H t v) := by
    intro t ht
    induction t with
    | zero =>
      intro v
      simp only [H, PEqualNP.Outside.L_pcx_613.liftWalk]
      exact ⟨fun _ => le_rfl, fun _ => by omega, fun _ => le_rfl, fun _ => by omega⟩
    | succ t ih =>
      intro v
      have ht' : t < m := Nat.lt_of_succ_le ht
      have hprev := ih (Nat.le_of_lt ht') v
      have hstep := abs_le.mp (hHstep1 t ht' v)
      have hb_ok : base v (PEqualNP.Outside.L_pcx_613.col f v (H (t + 1) v)) = true := by
        rw [hHcol (t + 1) ht v]
        exact (hginv (t + 1) ht).2.1 v
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hf
        have hne : H (t + 1) v ≠ 1 := fun h => by rw [h, hf] at hb_ok; exact Bool.false_ne_true hb_ok
        have := hprev.1 hf; omega
      · intro hf
        have hne : H (t + 1) v ≠ 2 := fun h => by rw [h, hf] at hb_ok; exact Bool.false_ne_true hb_ok
        have := hprev.2.1 hf; omega
      · intro hf
        have hne : H (t + 1) v ≠ -1 := fun h => by rw [h, hf] at hb_ok; exact Bool.false_ne_true hb_ok
        have := hprev.2.2.1 hf; omega
      · intro hf
        have hne : H (t + 1) v ≠ -2 := fun h => by rw [h, hf] at hb_ok; exact Bool.false_ne_true hb_ok
        have := hprev.2.2.2 hf; omega
  have hHcyc : ∀ v, PEqualNP.Outside.L_pcx_613.onZeroCycle E f v → H m v = 0 := by
    intro v hc
    exact PEqualNP.Outside.L_pcx_613.zeroCycle_const H (fun _ => rfl)
      (fun t ht u w he => (hHedge t ht u w he).1) hHsingle hirr v hc m le_rfl
  let H_all : Fin (n + 1) → ℤ := Fin.cases 0 (fun v => H m v)
  have hHall_edge : ∀ x y c, edge x y c → H_all y - H_all x ≤ (c : ℤ) := by
    intro x y c he
    rcases he with ⟨u, v, rfl, rfl, ⟨hze, rfl⟩ | ⟨hze, rfl⟩⟩ |
      ⟨v, rfl, rfl, ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hc, rfl⟩⟩ |
      ⟨v, rfl, rfl, ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hc, rfl⟩⟩
    · have := (hHedge m le_rfl u v hze).1; simp only [H_all, Fin.cases_succ]; omega
    · have := (hHedge m le_rfl v u hze).2; simp only [H_all, Fin.cases_succ]; omega
    · have := (hHbase m le_rfl v).1 hb; simp only [H_all, Fin.cases_zero, Fin.cases_succ]; omega
    · have := (hHbase m le_rfl v).2.1 hb; simp only [H_all, Fin.cases_zero, Fin.cases_succ]; omega
    · have := hHcyc v hc; simp only [H_all, Fin.cases_zero, Fin.cases_succ]; omega
    · have := (hHbase m le_rfl v).2.2.1 hb; simp only [H_all, Fin.cases_zero, Fin.cases_succ]; omega
    · have := (hHbase m le_rfl v).2.2.2 hb; simp only [H_all, Fin.cases_zero, Fin.cases_succ]; omega
    · have := hHcyc v hc; simp only [H_all, Fin.cases_zero, Fin.cases_succ]; omega
  let h_raw : Fin (k + 1) → ℤ := fun i => H_all (emb i)
  have hhraw_diff : ∀ i j (w : ℕ), D i j = (w : WithTop ℕ) → h_raw j - h_raw i ≤ (w : ℤ) := by
    intro i j w hw
    exact PEqualNP.Outside.L_pcx_613.potential_diff_le_dist hHall_edge hw
  obtain ⟨h', hh'0, hh'abs, hh'diff, hh'mod, hh'range⟩ :=
    PEqualNP.Outside.L_pcx_613.compress_heights D h_raw rfl hhraw_diff
  refine ⟨h', hh'0, hh'abs, ?_, ?_⟩
  · intro i j
    cases hD : D i j with
    | top =>
      simp only [d, hD]
      have hi := abs_le.mp (hh'abs i)
      have hj := abs_le.mp (hh'abs j)
      omega
    | coe w =>
      simp only [d, hD]
      have h1 := hh'diff i j w hD
      have hi := abs_le.mp (hh'abs i)
      have hj := abs_le.mp (hh'abs j)
      omega
  · intro i
    obtain ⟨q, hq⟩ := hh'mod i.succ
    have hcol_eq : color i (h' i.succ) = g m (port i) := by
      change PEqualNP.Outside.L_pcx_613.col f (port i) (h' i.succ) = g m (port i)
      rw [hq, PEqualNP.Outside.L_pcx_613.col_add_mul_three]
      exact hHcol m le_rfl (port i)
    refine ⟨by rw [hcol_eq]; exact hgQ i, ?_⟩
    intro z hlo hhi
    have hri := hh'range i.succ
    have hlo' : min (H 0 (port i)) (H m (port i)) ≤ z := by
      simp only [H, PEqualNP.Outside.L_pcx_613.liftWalk, h_raw, emb, Fin.cases_succ, H_all] at hri ⊢
      omega
    have hhi' : z ≤ max (H 0 (port i)) (H m (port i)) := by
      simp only [H, PEqualNP.Outside.L_pcx_613.liftWalk, h_raw, emb, Fin.cases_succ, H_all] at hri ⊢
      omega
    obtain ⟨t, ht, htz⟩ := PEqualNP.Outside.L_pcx_613.discrete_ivt (fun s => H s (port i))
      (fun s hs => hHstep1 s hs (port i)) z hlo' hhi'
    have hcol_t : color i z = g t (port i) := by
      change PEqualNP.Outside.L_pcx_613.col f (port i) z = g t (port i)
      rw [← htz]
      exact hHcol t ht (port i)
    rw [hcol_t]
    exact (hginv t ht).2.2 i
