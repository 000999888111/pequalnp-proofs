import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_pcx_614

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

lemma terminal_table :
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
  let edge := PEqualNP.Outside.L_pcx_614.graphEdge E f base
  let emb : Fin (k + 1) → Fin (n + 1) := Fin.cases 0 (fun i => (port i).succ)
  let D : Fin (k + 1) → Fin (k + 1) → WithTop ℕ := fun i j => PEqualNP.Outside.L_pcx_614.dist edge (emb i) (emb j)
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
      Finset.univ.filter (fun i => PEqualNP.Outside.L_pcx_614.dist edge (emb i) v.succ ≠ ⊤)
    let H_ext : Fin n → ℤ := fun v =>
      if hS : (S v).Nonempty then
        (S v).inf' hS (fun i => h i + (((PEqualNP.Outside.L_pcx_614.dist edge (emb i) v.succ).untopD 0 : ℕ) : ℤ))
      else 0
    have hHext_le : ∀ v i (w : ℕ), PEqualNP.Outside.L_pcx_614.dist edge (emb i) v.succ = (w : WithTop ℕ) →
        H_ext v ≤ h i + (w : ℤ) := by
      intro v i w hw
      have hiS : i ∈ S v := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hw]
        exact WithTop.coe_ne_top
      have hSne : (S v).Nonempty := ⟨i, hiS⟩
      simp only [H_ext, dif_pos hSne]
      have hle := Finset.inf'_le (f := fun i => h i + (((PEqualNP.Outside.L_pcx_614.dist edge (emb i) v.succ).untopD 0 : ℕ) : ℤ)) hiS
      have huntop : WithTop.untopD 0 (w : WithTop ℕ) = w := rfl
      rw [hw, huntop] at hle
      exact hle
    have hHext_port : ∀ i : Fin k, H_ext (port i) = h i.succ := by
      intro i
      apply le_antisymm
      · have h0 : PEqualNP.Outside.L_pcx_614.dist edge (emb i.succ) (port i).succ = (0 : WithTop ℕ) :=
          PEqualNP.Outside.L_pcx_614.dist_self edge (port i).succ
        have := hHext_le (port i) i.succ 0 h0
        omega
      · have hiS : i.succ ∈ S (port i) := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, emb, Fin.cases_succ,
            PEqualNP.Outside.L_pcx_614.dist_self, ne_eq, WithTop.zero_ne_top, not_false_eq_true]
        have hSne : (S (port i)).Nonempty := ⟨i.succ, hiS⟩
        simp only [H_ext, dif_pos hSne]
        rw [Finset.le_inf'_iff]
        intro j hjS
        have hjne : PEqualNP.Outside.L_pcx_614.dist edge (emb j) (port i).succ ≠ ⊤ :=
          (Finset.mem_filter.mp hjS).2
        obtain ⟨w, hw, _⟩ := PEqualNP.Outside.L_pcx_614.reach_of_dist_ne_top hjne
        have hle := hhdist j i.succ w (by simpa [D, emb] using hw)
        have huntop : WithTop.untopD 0 (w : WithTop ℕ) = w := rfl
        simp only [hw, huntop]
        omega
    have hHext_edge : ∀ u v c, edge u.succ v.succ c → H_ext v - H_ext u ≤ (c : ℤ) := by
      intro u v c he
      by_cases hSu : (S u).Nonempty
      · obtain ⟨i, hiS, hieq⟩ := Finset.exists_mem_eq_inf' hSu
          (fun i => h i + (((PEqualNP.Outside.L_pcx_614.dist edge (emb i) u.succ).untopD 0 : ℕ) : ℤ))
        have hu_eq : H_ext u = h i + (((PEqualNP.Outside.L_pcx_614.dist edge (emb i) u.succ).untopD 0 : ℕ) : ℤ) := by
          simp only [H_ext, dif_pos hSu, hieq]
        have hine : PEqualNP.Outside.L_pcx_614.dist edge (emb i) u.succ ≠ ⊤ :=
          (Finset.mem_filter.mp hiS).2
        obtain ⟨w, hw, hr⟩ := PEqualNP.Outside.L_pcx_614.reach_of_dist_ne_top hine
        have hreach_v : PEqualNP.Outside.L_pcx_614.Reach edge (emb i) v.succ (w + c) :=
          hr.trans (PEqualNP.Outside.L_pcx_614.Reach.single he)
        have hdv_ne : PEqualNP.Outside.L_pcx_614.dist edge (emb i) v.succ ≠ ⊤ := by
          intro htop
          have := PEqualNP.Outside.L_pcx_614.dist_le_of_reach hreach_v
          rw [htop] at this
          exact WithTop.top_ne_coe (le_antisymm this le_top)
        obtain ⟨wv, hwv, _⟩ := PEqualNP.Outside.L_pcx_614.reach_of_dist_ne_top hdv_ne
        have hwv_le : wv ≤ w + c := by
          have := PEqualNP.Outside.L_pcx_614.dist_le_of_reach hreach_v
          rw [hwv] at this
          exact WithTop.coe_le_coe.mp this
        have hv_le := hHext_le v i wv hwv
        have huntop : WithTop.untopD 0 (w : WithTop ℕ) = w := rfl
        rw [hw, huntop] at hu_eq
        omega
      · by_cases hSv : (S v).Nonempty
        · -- Wait: every E-edge is bidirectional in graphEdge, so S u is nonempty iff S v is nonempty!
          obtain ⟨i, hiS⟩ := hSv
          have hine : PEqualNP.Outside.L_pcx_614.dist edge (emb i) v.succ ≠ ⊤ :=
            (Finset.mem_filter.mp hiS).2
          obtain ⟨w, _, hr⟩ := PEqualNP.Outside.L_pcx_614.reach_of_dist_ne_top hine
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
          have hru : PEqualNP.Outside.L_pcx_614.Reach edge (emb i) u.succ (w + c') :=
            hr.trans (PEqualNP.Outside.L_pcx_614.Reach.single hc')
          have hdu_ne : PEqualNP.Outside.L_pcx_614.dist edge (emb i) u.succ ≠ ⊤ := by
            intro htop
            have := PEqualNP.Outside.L_pcx_614.dist_le_of_reach hru
            rw [htop] at this
            exact WithTop.top_ne_coe (le_antisymm this le_top)
          exact False.elim (hSu ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdu_ne⟩⟩)
        · simp only [H_ext, dif_neg hSu, dif_neg hSv]
          omega
    have hHext_from0 : ∀ v c, edge 0 v.succ c → H_ext v ≤ (c : ℤ) := by
      intro v c he
      have hreach : PEqualNP.Outside.L_pcx_614.Reach edge (emb 0) v.succ c :=
        PEqualNP.Outside.L_pcx_614.Reach.single he
      have hne : PEqualNP.Outside.L_pcx_614.dist edge (emb 0) v.succ ≠ ⊤ := by
        intro htop
        have := PEqualNP.Outside.L_pcx_614.dist_le_of_reach hreach
        rw [htop] at this
        exact WithTop.top_ne_coe (le_antisymm this le_top)
      obtain ⟨w, hw, _⟩ := PEqualNP.Outside.L_pcx_614.reach_of_dist_ne_top hne
      have hw_le : w ≤ c := by
        have := PEqualNP.Outside.L_pcx_614.dist_le_of_reach hreach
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
        have hine : PEqualNP.Outside.L_pcx_614.dist edge (emb i) v.succ ≠ ⊤ :=
          (Finset.mem_filter.mp hiS).2
        obtain ⟨w, hw, hr⟩ := PEqualNP.Outside.L_pcx_614.reach_of_dist_ne_top hine
        have hr0 : PEqualNP.Outside.L_pcx_614.Reach edge (emb i) (emb 0) (w + c) :=
          hr.trans (PEqualNP.Outside.L_pcx_614.Reach.single he)
        have hd0_ne : D i 0 ≠ ⊤ := by
          intro htop
          have := PEqualNP.Outside.L_pcx_614.dist_le_of_reach hr0
          rw [show PEqualNP.Outside.L_pcx_614.dist edge (emb i) (emb 0) = D i 0 from rfl, htop] at this
          exact WithTop.top_ne_coe (le_antisymm this le_top)
        obtain ⟨w0, hw0, _⟩ := PEqualNP.Outside.L_pcx_614.reach_of_dist_ne_top hd0_ne
        have hw0_le : w0 ≤ w + c := by
          have := PEqualNP.Outside.L_pcx_614.dist_le_of_reach hr0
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
    have hHtgt_edge : ∀ u v, PEqualNP.Outside.L_pcx_614.zeroEdge E f u v →
        H_tgt v ≤ H_tgt u ∧ H_tgt u ≤ H_tgt v + 1 := by
      intro u v he
      have h1 := hHext_edge u v 0 (Or.inl ⟨u, v, rfl, rfl, Or.inl ⟨he, rfl⟩⟩)
      have h2 := hHext_edge v u 1 (Or.inl ⟨v, u, rfl, rfl, Or.inr ⟨he, rfl⟩⟩)
      simp only [H_tgt]
      omega
    have hHtgt_base : ∀ v,
        (base v (PEqualNP.Outside.L_pcx_614.col f v 1) = false → H_tgt v ≤ 0) ∧
        (base v (PEqualNP.Outside.L_pcx_614.col f v 2) = false → H_tgt v ≤ 1) ∧
        (base v (PEqualNP.Outside.L_pcx_614.col f v (-1)) = false → 0 ≤ H_tgt v) ∧
        (base v (PEqualNP.Outside.L_pcx_614.col f v (-2)) = false → -1 ≤ H_tgt v) := by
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
    have hHtgt_cyc : ∀ v, PEqualNP.Outside.L_pcx_614.onZeroCycle E f v → H_tgt v = 0 := by
      intro v hc
      have h1 := hHext_from0 v 0 (Or.inr (Or.inl ⟨v, rfl, rfl, Or.inr (Or.inr ⟨hc, rfl⟩)⟩))
      have h2 := hHext_to0 v 0 (Or.inr (Or.inr ⟨v, rfl, rfl, Or.inr (Or.inr ⟨hc, rfl⟩)⟩))
      simp only [H_tgt]; omega
    let H_mid : Fin n → ℤ := fun v => max 0 (H_tgt v)
    have hHmid_edge : ∀ u v, PEqualNP.Outside.L_pcx_614.zeroEdge E f u v →
        H_mid v ≤ H_mid u ∧ H_mid u ≤ H_mid v + 1 := by
      intro u v he
      have := hHtgt_edge u v he
      simp only [H_mid]; omega
    let M1 : ℕ := ∑ v : Fin n, (H_mid v - 0).toNat
    let M2 : ℕ := ∑ v : Fin n, (H_mid v - H_tgt v).toNat
    obtain ⟨seq1, hseq1_0, hseq1_M, hseq1_inv, hseq1_step⟩ :=
      PEqualNP.Outside.L_pcx_614.walk_up M1 (fun _ => 0) H_mid
        (fun v => le_max_left 0 (H_tgt v)) rfl
        (fun _ _ _ => ⟨le_rfl, by omega⟩) hHmid_edge
        (fun v hc => by simp only [H_mid, hHtgt_cyc v hc, max_self])
    obtain ⟨seq2, hseq2_0, hseq2_M, hseq2_inv, hseq2_step⟩ :=
      PEqualNP.Outside.L_pcx_614.walk_down M2 H_mid H_tgt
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
    refine ⟨M1 + M2, hseq_len, fun t v => PEqualNP.Outside.L_pcx_614.col f v (seq t v), ?_, ?_, ?_, ?_⟩
    · funext v
      simp only [seq, Nat.zero_le, ite_true, hseq1_0, PEqualNP.Outside.L_pcx_614.col_zero]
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
      have hedge_t : ∀ u v, PEqualNP.Outside.L_pcx_614.zeroEdge E f u v →
          seq t v ≤ seq t u ∧ seq t u ≤ seq t v + 1 := by
        intro u v he
        simp only [seq]
        split_ifs with h1
        · exact (hseq1_inv t h1).1 u v he
        · exact (hseq2_inv (t - M1) (by omega)).1 u v he
      refine ⟨?_, ?_, ?_⟩
      · intro u v huv
        rcases PEqualNP.Outside.L_pcx_614.edge_zero_of_ne f (hpf u v huv) with hfv | hfu
        · have h1 := hedge_t u v ⟨huv, hfv⟩
          exact PEqualNP.Outside.L_pcx_614.col_ne_of_zeroEdge f hfv h1.1 h1.2
        · have h1 := hedge_t v u ⟨(hsym u v).mp huv, hfu⟩
          exact (PEqualNP.Outside.L_pcx_614.col_ne_of_zeroEdge f hfu h1.1 h1.2).symm
      · intro v
        have hrv := hrange v
        have hbv := hHtgt_base v
        exact PEqualNP.Outside.L_pcx_614.base_of_bounds f base v (hbase v) (seq t v)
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
          exact PEqualNP.Outside.L_pcx_614.col_ne_step f v (seq1 t v) 1 (Or.inl rfl)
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
          exact PEqualNP.Outside.L_pcx_614.col_ne_step f v (seq2 (t - M1) v) (-1) (Or.inr rfl)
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
  let H : ℕ → Fin n → ℤ := PEqualNP.Outside.L_pcx_614.liftWalk f g
  have hHcol : ∀ t ≤ m, ∀ v, PEqualNP.Outside.L_pcx_614.col f v (H t v) = g t v := by
    intro t ht
    induction t with
    | zero =>
      intro v
      simp only [H, PEqualNP.Outside.L_pcx_614.liftWalk, hg0, PEqualNP.Outside.L_pcx_614.col_zero]
    | succ t ih =>
      intro v
      have ihv := ih (Nat.le_of_succ_le ht) v
      simp only [H, PEqualNP.Outside.L_pcx_614.liftWalk]
      split_ifs with h1 h2
      · exact h1
      · exact h2
      · obtain ⟨d, hd, hcd⟩ := PEqualNP.Outside.L_pcx_614.col_step_exists f v (H t v) (g (t + 1) v) h1
        rcases hd with rfl | rfl
        · exact False.elim (h2 hcd)
        · simpa [sub_eq_add_neg] using hcd
  have hHstep1 : ∀ t < m, ∀ v, |H (t + 1) v - H t v| ≤ 1 := by
    intro t _ v
    simp only [H, PEqualNP.Outside.L_pcx_614.liftWalk]
    split_ifs <;> rw [abs_le] <;> omega
  have hHsingle : ∀ t < m, ∃ v, ∀ u, u ≠ v → H (t + 1) u = H t u := by
    intro t ht
    obtain ⟨v, _, hv⟩ := hgstep t ht
    refine ⟨v, fun u hu => ?_⟩
    have h1 : PEqualNP.Outside.L_pcx_614.col f u (H t u) = g (t + 1) u := by
      rw [hHcol t (Nat.le_of_lt ht) u, hv u hu]
    simp only [H, PEqualNP.Outside.L_pcx_614.liftWalk, h1, ite_true]
  have hHedge : ∀ t ≤ m, ∀ u v, PEqualNP.Outside.L_pcx_614.zeroEdge E f u v →
      H t v ≤ H t u ∧ H t u ≤ H t v + 1 := by
    intro t ht
    induction t with
    | zero =>
      intro u v _
      simp only [H, PEqualNP.Outside.L_pcx_614.liftWalk]; omega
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
        have hcu := PEqualNP.Outside.L_pcx_614.col_val f u (H (t + 1) u)
        have hcv := PEqualNP.Outside.L_pcx_614.col_val f v (H (t + 1) v)
        omega
      have hfv := he.2
      rcases hor with h | h <;> omega
  have hHbase : ∀ t ≤ m, ∀ v,
      (base v (PEqualNP.Outside.L_pcx_614.col f v 1) = false → H t v ≤ 0) ∧
      (base v (PEqualNP.Outside.L_pcx_614.col f v 2) = false → H t v ≤ 1) ∧
      (base v (PEqualNP.Outside.L_pcx_614.col f v (-1)) = false → 0 ≤ H t v) ∧
      (base v (PEqualNP.Outside.L_pcx_614.col f v (-2)) = false → -1 ≤ H t v) := by
    intro t ht
    induction t with
    | zero =>
      intro v
      simp only [H, PEqualNP.Outside.L_pcx_614.liftWalk]
      exact ⟨fun _ => le_rfl, fun _ => by omega, fun _ => le_rfl, fun _ => by omega⟩
    | succ t ih =>
      intro v
      have ht' : t < m := Nat.lt_of_succ_le ht
      have hprev := ih (Nat.le_of_lt ht') v
      have hstep := abs_le.mp (hHstep1 t ht' v)
      have hb_ok : base v (PEqualNP.Outside.L_pcx_614.col f v (H (t + 1) v)) = true := by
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
  have hHcyc : ∀ v, PEqualNP.Outside.L_pcx_614.onZeroCycle E f v → H m v = 0 := by
    intro v hc
    exact PEqualNP.Outside.L_pcx_614.zeroCycle_const H (fun _ => rfl)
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
    exact PEqualNP.Outside.L_pcx_614.potential_diff_le_dist hHall_edge hw
  obtain ⟨h', hh'0, hh'abs, hh'diff, hh'mod, hh'range⟩ :=
    PEqualNP.Outside.L_pcx_614.compress_heights D h_raw rfl hhraw_diff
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
      change PEqualNP.Outside.L_pcx_614.col f (port i) (h' i.succ) = g m (port i)
      rw [hq, PEqualNP.Outside.L_pcx_614.col_add_mul_three]
      exact hHcol m le_rfl (port i)
    refine ⟨by rw [hcol_eq]; exact hgQ i, ?_⟩
    intro z hlo hhi
    have hri := hh'range i.succ
    have hlo' : min (H 0 (port i)) (H m (port i)) ≤ z := by
      simp only [H, PEqualNP.Outside.L_pcx_614.liftWalk, h_raw, emb, Fin.cases_succ, H_all] at hri ⊢
      omega
    have hhi' : z ≤ max (H 0 (port i)) (H m (port i)) := by
      simp only [H, PEqualNP.Outside.L_pcx_614.liftWalk, h_raw, emb, Fin.cases_succ, H_all] at hri ⊢
      omega
    obtain ⟨t, ht, htz⟩ := PEqualNP.Outside.L_pcx_614.discrete_ivt (fun s => H s (port i))
      (fun s hs => hHstep1 s hs (port i)) z hlo' hhi'
    have hcol_t : color i z = g t (port i) := by
      change PEqualNP.Outside.L_pcx_614.col f (port i) z = g t (port i)
      rw [← htz]
      exact hHcol t ht (port i)
    rw [hcol_t]
    exact (hginv t ht).2.2 i

lemma log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · exact Nat.le_of_lt_succ ((Nat.log2_lt ha).mpr (lt_of_le_of_lt h Nat.lt_log2_self))

lemma list_all_congr {α : Type*} (l : List α) (f g : α → Bool) (h : ∀ x ∈ l, f x = g x) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.all_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

-- Part A: Dual reachability equivalence for bounded difference constraints with unary domains

abbrev Node (k : ℕ) := Fin (k + 1) × Fin (4 * k + 2)

def initMat {k : ℕ} (ok : Fin (k + 1) → Fin (4 * k + 1) → Bool)
    (d : Fin (k + 1) → Fin (k + 1) → Fin (4 * k + 1)) (x y : Node k) : Bool :=
  if x = y then false
  else if hax : x.2.val ≤ 4 * k then
    if y.2.val = x.2.val - (d y.1 x.1).val then false
    else if x.1 = y.1 ∧ y.2.val = x.2.val + 1 then ok x.1 ⟨x.2.val, by omega⟩
    else true
  else true

def matSq {k : ℕ} (M : Node k → Node k → Bool) (x y : Node k) : Bool :=
  decide (∀ z : Node k, M x z = true ∨ M z y = true)

def matPow {k : ℕ} (M : Node k → Node k → Bool) : ℕ → Node k → Node k → Bool
  | 0 => M
  | r + 1 => matSq (matPow M r)

inductive EdgePath {V : Type*} (R : V → V → Prop) : ℕ → V → V → Prop
  | zero (x : V) : EdgePath R 0 x x
  | step {m : ℕ} {x y z : V} : R x y → EdgePath R m y z → EdgePath R (m + 1) x z

lemma EdgePath.trans {V : Type*} {R : V → V → Prop} {m1 m2 : ℕ} {x y z : V}
    (h1 : EdgePath R m1 x y) (h2 : EdgePath R m2 y z) : EdgePath R (m1 + m2) x z := by
  induction h1 with
  | zero _ => simpa using h2
  | step hr _ ih =>
    have := EdgePath.step hr (ih h2)
    rwa [Nat.succ_add]

lemma EdgePath.shorten {V : Type*} [Fintype V] {R : V → V → Prop}
    {m : ℕ} {x y : V} (hp : EdgePath R m x y) :
    ∃ m' ≤ Fintype.card V, EdgePath R m' x y := by
  classical
  have hex : ∃ n : ℕ, EdgePath R n x y := ⟨m, hp⟩
  let m0 := Nat.find hex
  have hm0 : EdgePath R m0 x y := Nat.find_spec hex
  have hmin : ∀ n, EdgePath R n x y → m0 ≤ n := fun n hn => Nat.find_min' hex hn
  refine ⟨m0, ?_, hm0⟩
  by_contra hgt
  push Not at hgt
  -- Extract vertices along hm0
  have hverts : ∀ {len : ℕ} {a b : V}, EdgePath R len a b →
      ∃ f : Fin (len + 1) → V, f ⟨0, by omega⟩ = a ∧ f ⟨len, by omega⟩ = b ∧
        ∀ i j : Fin (len + 1), i.val ≤ j.val → EdgePath R (j.val - i.val) (f i) (f j) := by
    intro len
    induction len with
    | zero =>
      intro a b q
      cases q
      refine ⟨fun _ => a, rfl, rfl, fun i j hij => ?_⟩
      have : j.val - i.val = 0 := by omega
      rw [this]; exact EdgePath.zero a
    | succ len ih =>
      intro a b q
      cases q with
      | @step _ _ mid _ hr q' =>
        obtain ⟨f', hf'0, hf'end, hf'path⟩ := ih q'
        let f : Fin (len + 2) → V := fun i =>
          if h0 : i.val = 0 then a else f' ⟨i.val - 1, by omega⟩
        refine ⟨f, by simp [f], ?_, ?_⟩
        · simp only [f, Nat.add_eq_zero_iff, one_ne_zero, and_false, dite_false]
          have hsub : len + 1 - 1 = len := by omega
          simpa [hsub] using hf'end
        · intro i j hij
          by_cases hi0 : i.val = 0
          · by_cases hj0 : j.val = 0
            · have : j.val - i.val = 0 := by omega
              rw [this]; simp only [f, hi0, hj0, dite_true]; exact EdgePath.zero a
            · have hp1 := hf'path ⟨0, by omega⟩ ⟨j.val - 1, by omega⟩ (Nat.zero_le _)
              rw [hf'0] at hp1
              have hstep := EdgePath.step hr hp1
              have hlen : j.val - 1 - 0 + 1 = j.val - 0 := by omega
              simp only [f, hi0, hj0, dite_true, dite_false]
              rw [hlen] at hstep
              exact hstep
          · have hj0 : j.val ≠ 0 := by omega
            have hp1 := hf'path ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by dsimp only; omega)
            have hlen : j.val - 1 - (i.val - 1) = j.val - i.val := by omega
            simp only [f, hi0, hj0, dite_false]
            rw [hlen] at hp1
            exact hp1
  obtain ⟨f, hf0, hfend, hfpath⟩ := hverts hm0
  have hcard : Fintype.card V < Fintype.card (Fin (m0 + 1)) := by simp; omega
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hlt : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hij)
  rcases hlt with h1 | h1
  · have p1 := hfpath ⟨0, by omega⟩ i (Nat.zero_le _)
    have p2 := hfpath j ⟨m0, by omega⟩ (by dsimp only; have := j.isLt; omega)
    rw [hf0] at p1; rw [hfend, ← heq] at p2
    have p3 := p1.trans p2
    have hmin3 := hmin _ p3
    have hi_lt : i.val < m0 + 1 := i.isLt
    have hj_lt : j.val < m0 + 1 := j.isLt
    dsimp only at hmin3
    omega
  · have p1 := hfpath ⟨0, by omega⟩ j (Nat.zero_le _)
    have p2 := hfpath i ⟨m0, by omega⟩ (by dsimp only; have := i.isLt; omega)
    rw [hf0] at p1; rw [hfend, heq] at p2
    have p3 := p1.trans p2
    have hmin3 := hmin _ p3
    have hi_lt : i.val < m0 + 1 := i.isLt
    have hj_lt : j.val < m0 + 1 := j.isLt
    dsimp only at hmin3
    omega

lemma matPow_eq_false_iff {k : ℕ} (M : Node k → Node k → Bool)
    (hrefl : ∀ x, M x x = false) (r : ℕ) (x y : Node k) :
    matPow M r x y = false ↔ ∃ m ≤ 2 ^ r, EdgePath (fun u v => M u v = false) m x y := by
  induction r generalizing x y with
  | zero =>
    simp only [matPow, pow_zero]
    constructor
    · intro h
      exact ⟨1, le_rfl, EdgePath.step h (EdgePath.zero y)⟩
    · rintro ⟨m, hm, hp⟩
      cases hp with
      | zero _ => exact hrefl x
      | @step m' _ z _ hr hp' =>
        have hm' : m' = 0 := by omega
        subst hm'
        cases hp'
        exact hr
  | succ r ih =>
    simp only [matPow, matSq, decide_eq_false_iff_not, not_forall, not_or]
    constructor
    · rintro ⟨z, hz1, hz2⟩
      have h1 : matPow M r x z = false := Bool.eq_false_iff.mpr hz1
      have h2 : matPow M r z y = false := Bool.eq_false_iff.mpr hz2
      obtain ⟨m1, hm1, hp1⟩ := (ih x z).mp h1
      obtain ⟨m2, hm2, hp2⟩ := (ih z y).mp h2
      refine ⟨m1 + m2, ?_, hp1.trans hp2⟩
      have : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
      omega
    · rintro ⟨m, hm, hp⟩
      have hsplit : ∀ {len : ℕ} {a b : Node k}, EdgePath (fun u v => M u v = false) len a b →
          len ≤ 2 ^ r + 2 ^ r →
          ∃ z, (∃ m1 ≤ 2 ^ r, EdgePath (fun u v => M u v = false) m1 a z) ∧
               (∃ m2 ≤ 2 ^ r, EdgePath (fun u v => M u v = false) m2 z b) := by
        intro len a b q hlen
        by_cases hle : len ≤ 2 ^ r
        · exact ⟨b, ⟨len, hle, q⟩, ⟨0, Nat.zero_le _, EdgePath.zero b⟩⟩
        · have htake : ∀ {l : ℕ} {u v : Node k} (s : ℕ), s ≤ l →
              EdgePath (fun u v => M u v = false) l u v →
              ∃ z, EdgePath (fun u v => M u v = false) s u z ∧
                   EdgePath (fun u v => M u v = false) (l - s) z v := by
            intro l u v s
            induction s generalizing l u with
            | zero => intro _ q'; exact ⟨u, EdgePath.zero u, by simpa using q'⟩
            | succ s ihs =>
              intro hs q'
              cases q' with
              | zero _ => omega
              | @step l' _ mid _ hr q'' =>
                obtain ⟨z, hz1, hz2⟩ := ihs (by omega) q''
                refine ⟨z, EdgePath.step hr hz1, ?_⟩
                have : l' + 1 - (s + 1) = l' - s := by omega
                rw [this]; exact hz2
          obtain ⟨z, hz1, hz2⟩ := htake (2 ^ r) (by omega) q
          exact ⟨z, ⟨2 ^ r, le_rfl, hz1⟩, ⟨len - 2 ^ r, by omega, hz2⟩⟩
      have hm' : m ≤ 2 ^ r + 2 ^ r := by
        have : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
        omega
      obtain ⟨z, hz1, hz2⟩ := hsplit hp hm'
      refine ⟨z, ?_, ?_⟩
      · rw [(ih x z).mpr hz1]; decide
      · rw [(ih z y).mpr hz2]; decide

lemma dualReach_iff_feasible {k : ℕ}
    (ok : Fin (k + 1) → Fin (4 * k + 1) → Bool)
    (d : Fin (k + 1) → Fin (k + 1) → Fin (4 * k + 1))
    (r : ℕ) (hr : Fintype.card (Node k) ≤ 2 ^ r) :
    (∀ i j : Fin (k + 1),
      matPow (initMat ok d) r (i, ⟨0, by omega⟩) (j, ⟨4 * k + 1, by omega⟩) = true) ↔
    ∃ h : Fin (k + 1) → Fin (4 * k + 1),
      (∀ i, ok i (h i) = true) ∧
      (∀ i j, ((h j).val : ℤ) - ((h i).val : ℤ) ≤ ((d i j).val : ℤ)) := by
  have hrefl : ∀ x : Node k, initMat ok d x x = false := fun x => by simp [initMat]
  constructor
  · intro htrue
    classical
    have hno_bad : ∀ i j : Fin (k + 1), ∀ m,
        ¬ EdgePath (fun u v => initMat ok d u v = false) m (i, ⟨0, by omega⟩) (j, ⟨4 * k + 1, by omega⟩) := by
      intro i j m hp
      obtain ⟨m', hm', hp'⟩ := hp.shorten
      have hfalse := (matPow_eq_false_iff (initMat ok d) hrefl r _ _).mpr ⟨m', le_trans hm' hr, hp'⟩
      rw [htrue i j] at hfalse
      exact absurd hfalse (by decide)
    let reach : Node k → Prop := fun y =>
      ∃ i : Fin (k + 1), ∃ m, EdgePath (fun u v => initMat ok d u v = false) m (i, ⟨0, by omega⟩) y
    let S : Fin (k + 1) → Finset (Fin (4 * k + 1)) := fun j =>
      Finset.univ.filter (fun a => reach (j, ⟨a.val, by omega⟩))
    have hSne : ∀ j, (S j).Nonempty := by
      intro j
      refine ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, 0, EdgePath.zero _⟩⟩
    let h : Fin (k + 1) → Fin (4 * k + 1) := fun j => (S j).max' (hSne j)
    have hh_reach : ∀ j, reach (j, ⟨(h j).val, by omega⟩) := fun j =>
      (Finset.mem_filter.mp (Finset.max'_mem (S j) (hSne j))).2
    have hh_max : ∀ j (a : Fin (4 * k + 1)), reach (j, ⟨a.val, by omega⟩) → a.val ≤ (h j).val := by
      intro j a ha
      exact Finset.le_max' (S j) a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
    refine ⟨h, ?_, ?_⟩
    · intro j
      by_contra hnot
      have hfalse : ok j (h j) = false := Bool.eq_false_iff.mpr hnot
      obtain ⟨i0, m, hp⟩ := hh_reach j
      have hedge : initMat ok d (j, ⟨(h j).val, by omega⟩) (j, ⟨(h j).val + 1, by omega⟩) = false := by
        have hne : (j, (⟨(h j).val, by omega⟩ : Fin (4 * k + 2))) ≠ (j, ⟨(h j).val + 1, by omega⟩) := by
          intro heq; have := congrArg (fun p => p.2.val) heq; simp at this
        have hle : (h j).val ≤ 4 * k := by omega
        have hsub : (h j).val + 1 ≠ (h j).val - (d j j).val := by omega
        simp only [initMat, hne, ite_false, hle, dite_true, hsub, true_and]
        exact hfalse
      have hp' := hp.trans (EdgePath.step hedge (EdgePath.zero _))
      by_cases htop : (h j).val = 4 * k
      · have hbad : EdgePath (fun u v => initMat ok d u v = false) (m + 1)
            (i0, ⟨0, by omega⟩) (j, ⟨4 * k + 1, by omega⟩) := by
          convert hp' using 2; ext <;> simp [htop]
        exact hno_bad i0 j (m + 1) hbad
      · have hlt : (h j).val + 1 < 4 * k + 1 := by omega
        have hle' := hh_max j ⟨(h j).val + 1, hlt⟩ ⟨i0, m + 1, hp'⟩
        dsimp only at hle'; omega
    · intro j i
      obtain ⟨i0, m, hp⟩ := hh_reach i
      let b_val := (h i).val - (d j i).val
      have hb_lt : b_val < 4 * k + 1 := by omega
      have hedge : initMat ok d (i, ⟨(h i).val, by omega⟩) (j, ⟨b_val, by omega⟩) = false := by
        by_cases heq : (i, (⟨(h i).val, by omega⟩ : Fin (4 * k + 2))) = (j, ⟨b_val, by omega⟩)
        · rw [heq]; exact hrefl _
        · have hle : (h i).val ≤ 4 * k := by omega
          simp only [initMat, heq, ite_false, hle, dite_true, b_val, ite_true]
      have hp' := hp.trans (EdgePath.step hedge (EdgePath.zero _))
      have hle' := hh_max j ⟨b_val, hb_lt⟩ ⟨i0, m + 1, hp'⟩
      dsimp only [b_val] at hle'; omega
  · rintro ⟨h, hok, hdiff⟩ i j
    by_contra hnot
    have hfalse : matPow (initMat ok d) r (i, ⟨0, by omega⟩) (j, ⟨4 * k + 1, by omega⟩) = false :=
      Bool.eq_false_iff.mpr hnot
    obtain ⟨m, _, hp⟩ := (matPow_eq_false_iff (initMat ok d) hrefl r _ _).mp hfalse
    have hinv : ∀ {len : ℕ} {x y : Node k},
        EdgePath (fun u v => initMat ok d u v = false) len x y →
        x.2.val ≤ (h x.1).val → y.2.val ≤ (h y.1).val := by
      intro len x y q
      induction q with
      | zero _ => exact id
      | @step _ a b c hab _ ih =>
        intro ha
        apply ih
        by_cases heq : a = b
        · rw [← heq]; exact ha
        · have hle : a.2.val ≤ 4 * k := by omega
          simp only [initMat, heq, ite_false, hle, dite_true] at hab
          split_ifs at hab with h1 h2
          · have hd := hdiff b.1 a.1
            omega
          · rcases h2 with ⟨h1eq, h2eq⟩
            have hne : a.2.val ≠ (h a.1).val := by
              intro hval
              have hok_a := hok a.1
              have : (⟨a.2.val, by omega⟩ : Fin (4 * k + 1)) = h a.1 := Fin.ext hval
              rw [this, hok_a] at hab
              exact absurd hab (by decide)
            rw [← h1eq]
            omega
    have hbad := hinv hp (Nat.zero_le _)
    have hlt := (h j).isLt
    dsimp only at hbad
    omega

-- Part B: Monotone binary AND/OR circuit builder

def GoodGates (I : ℕ) (gs : List PEqualNP.CircuitLowerBounds.Gate) : Prop :=
  (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧
  (∀ j < gs.length, ∀ w ∈ (gs.getD j { op := .and, inputs := [] }).inputs, w < I + j)

def evalW (x : List Bool) (gs : List PEqualNP.CircuitLowerBounds.Gate) (w : ℕ) : Bool :=
  (PEqualNP.CircuitLowerBounds.Circuit.wires ⟨gs, 0⟩ x).getD w false

def depthW (I : ℕ) (gs : List PEqualNP.CircuitLowerBounds.Gate) (w : ℕ) : ℕ :=
  (PEqualNP.CircuitLowerBounds.Circuit.depths ⟨gs, 0⟩ I).getD w 0

lemma wires_length (x : List Bool) (gs : List PEqualNP.CircuitLowerBounds.Gate) :
    (PEqualNP.CircuitLowerBounds.Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := by
  unfold PEqualNP.CircuitLowerBounds.Circuit.wires
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    simp; omega

lemma depths_length (I : ℕ) (gs : List PEqualNP.CircuitLowerBounds.Gate) :
    (PEqualNP.CircuitLowerBounds.Circuit.depths ⟨gs, 0⟩ I).length = I + gs.length := by
  unfold PEqualNP.CircuitLowerBounds.Circuit.depths
  have hgen : ∀ (d : List ℕ) (l : List PEqualNP.CircuitLowerBounds.Gate),
      (l.foldl (fun d g => d ++ [(g.inputs.map fun i => d.getD i 0).foldr max 0 + 1]) d).length = d.length + l.length := by
    intro d l
    induction l generalizing d with
    | nil => simp
    | cons g l ih =>
      simp only [List.foldl_cons, List.length_cons]
      rw [ih]; simp; omega
  rw [hgen, List.length_replicate]

lemma wires_append_getD (x : List Bool) (gs1 gs2 : List PEqualNP.CircuitLowerBounds.Gate)
    (w : ℕ) (hw : w < x.length + gs1.length) :
    evalW x (gs1 ++ gs2) w = evalW x gs1 w := by
  unfold evalW PEqualNP.CircuitLowerBounds.Circuit.wires
  simp only [List.foldl_append]
  have hgen : ∀ (acc : List Bool) (l : List PEqualNP.CircuitLowerBounds.Gate),
      w < acc.length →
      (l.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) acc).getD w false = acc.getD w false := by
    intro acc l
    induction l generalizing acc with
    | nil => intro _; rfl
    | cons g l ih =>
      intro hlt
      simp only [List.foldl_cons]
      rw [ih _ (by simp; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
  apply hgen
  have h1 := wires_length x gs1
  unfold PEqualNP.CircuitLowerBounds.Circuit.wires at h1
  rw [h1]; exact hw

lemma depths_append_getD (I : ℕ) (gs1 gs2 : List PEqualNP.CircuitLowerBounds.Gate)
    (w : ℕ) (hw : w < I + gs1.length) :
    depthW I (gs1 ++ gs2) w = depthW I gs1 w := by
  unfold depthW PEqualNP.CircuitLowerBounds.Circuit.depths
  simp only [List.foldl_append]
  have hgen : ∀ (acc : List ℕ) (l : List PEqualNP.CircuitLowerBounds.Gate),
      w < acc.length →
      (l.foldl (fun d g => d ++ [(g.inputs.map fun i => d.getD i 0).foldr max 0 + 1]) acc).getD w 0 = acc.getD w 0 := by
    intro acc l
    induction l generalizing acc with
    | nil => intro _; rfl
    | cons g l ih =>
      intro hlt
      simp only [List.foldl_cons]
      rw [ih _ (by simp; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
  apply hgen
  have h1 := depths_length I gs1
  unfold PEqualNP.CircuitLowerBounds.Circuit.depths at h1
  rw [h1]; exact hw

lemma evalW_snoc_and (x : List Bool) (gs : List PEqualNP.CircuitLowerBounds.Gate) (a b : ℕ) :
    evalW x (gs ++ [{ op := .and, inputs := [a, b] }]) (x.length + gs.length) =
      (evalW x gs a && evalW x gs b) := by
  unfold evalW PEqualNP.CircuitLowerBounds.Circuit.wires
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen : (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x).length = x.length + gs.length :=
    wires_length x gs
  simp only [List.getD_eq_getElem?_getD, ← hlen, List.getElem?_append_right (le_rfl), Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]
  simp [PEqualNP.CircuitLowerBounds.GateOp.eval]

lemma evalW_snoc_or (x : List Bool) (gs : List PEqualNP.CircuitLowerBounds.Gate) (a b : ℕ) :
    evalW x (gs ++ [{ op := .or, inputs := [a, b] }]) (x.length + gs.length) =
      (evalW x gs a || evalW x gs b) := by
  unfold evalW PEqualNP.CircuitLowerBounds.Circuit.wires
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen : (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x).length = x.length + gs.length :=
    wires_length x gs
  simp only [List.getD_eq_getElem?_getD, ← hlen, List.getElem?_append_right (le_rfl), Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]
  simp [PEqualNP.CircuitLowerBounds.GateOp.eval]

lemma depthW_snoc_bin (I : ℕ) (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (op : PEqualNP.CircuitLowerBounds.GateOp) (a b : ℕ) :
    depthW I (gs ++ [{ op := op, inputs := [a, b] }]) (I + gs.length) =
      max (depthW I gs a) (depthW I gs b) + 1 := by
  unfold depthW PEqualNP.CircuitLowerBounds.Circuit.depths
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen : (gs.foldl (fun d g => d ++ [(g.inputs.map fun i => d.getD i 0).foldr max 0 + 1]) (List.replicate I 0)).length = I + gs.length :=
    depths_length I gs
  simp only [List.getD_eq_getElem?_getD, ← hlen, List.getElem?_append_right (le_rfl), Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]
  simp

lemma GoodGates_snoc {I : ℕ} {gs : List PEqualNP.CircuitLowerBounds.Gate}
    (hgood : GoodGates I gs) {op : PEqualNP.CircuitLowerBounds.GateOp}
    (hop : op = .and ∨ op = .or) {a b : ℕ} (ha : a < I + gs.length) (hb : b < I + gs.length) :
    GoodGates I (gs ++ [{ op := op, inputs := [a, b] }]) := by
  refine ⟨?_, ?_⟩
  · intro g hg
    rw [List.mem_append] at hg
    rcases hg with hg | hg
    · exact hgood.1 g hg
    · simp only [List.mem_singleton] at hg; subst hg; exact ⟨hop, by simp⟩
  · intro j hj w hw
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · have hget : (gs ++ [({ op := op, inputs := [a, b] } : PEqualNP.CircuitLowerBounds.Gate)]).getD j ({ op := .and, inputs := [] } : PEqualNP.CircuitLowerBounds.Gate) =
          gs.getD j { op := .and, inputs := [] } := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      rw [hget] at hw
      exact hgood.2 j hlt w hw
    · have heq : j = gs.length := by omega
      subst heq
      have hget : (gs ++ [({ op := op, inputs := [a, b] } : PEqualNP.CircuitLowerBounds.Gate)]).getD gs.length ({ op := .and, inputs := [] } : PEqualNP.CircuitLowerBounds.Gate) =
          { op := op, inputs := [a, b] } := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
      rw [hget] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> omega

lemma andTree_exists (I : ℕ) (defaultW : ℕ) (hdef : defaultW < I) :
    ∀ (ws : List ℕ) (gs : List PEqualNP.CircuitLowerBounds.Gate),
      GoodGates I gs →
      (∀ w ∈ ws, w < I + gs.length) →
      ∃ (extra : List PEqualNP.CircuitLowerBounds.Gate) (outW : ℕ),
        GoodGates I (gs ++ extra) ∧
        extra.length ≤ ws.length - 1 ∧
        outW < I + (gs ++ extra).length ∧
        (∀ x : List Bool, x.length = I →
          evalW x (gs ++ extra) outW =
            if ws = [] then evalW x gs defaultW else ws.all (fun w => evalW x gs w)) ∧
        depthW I (gs ++ extra) outW ≤
          (if ws = [] then depthW I gs defaultW else ws.foldr (fun w acc => max (depthW I gs w) acc) 0) +
          (if ws.length ≤ 1 then 0 else Nat.log2 (ws.length - 1) + 1) := by
  intro ws
  induction hlen : ws.length using Nat.strong_induction_on generalizing ws with
  | ind m ih =>
    intro gs hgood hws
    by_cases h0 : m = 0
    · have hnil : ws = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      refine ⟨[], defaultW, by simpa using hgood, by simp, by simp; omega, ?_, ?_⟩
      · intro x _; simp
      · simp
    · by_cases h1 : m = 1
      · rcases ws with _ | ⟨w0, _ | _⟩
        · simp at hlen; omega
        · refine ⟨[], w0, by simpa using hgood, by simp, by simpa using hws w0 (by simp), ?_, ?_⟩
          · intro x _; simp
          · simp
        · simp at hlen; omega
      · have hm2 : 2 ≤ m := by omega
        let half := m / 2
        let ws1 := ws.take half
        let ws2 := ws.drop half
        have hws1_len : ws1.length = half := by simp [ws1, List.length_take, hlen]; omega
        have hws2_len : ws2.length = m - half := by simp [ws2, List.length_drop, hlen]
        have hws1_ne : ws1 ≠ [] := by intro h; rw [h] at hws1_len; simp at hws1_len; omega
        have hws2_ne : ws2 ≠ [] := by intro h; rw [h] at hws2_len; simp at hws2_len; omega
        obtain ⟨ex1, w1, hgood1, hex1_len, hw1_lt, heval1, hdep1⟩ :=
          ih half (by omega) ws1 hws1_len gs hgood (fun w hw => hws w (List.mem_of_mem_take hw))
        obtain ⟨ex2, w2, hgood2, hex2_len, hw2_lt, heval2, hdep2⟩ :=
          ih (m - half) (by omega) ws2 hws2_len (gs ++ ex1) hgood1
            (fun w hw => by
              have := hws w (List.mem_of_mem_drop hw)
              simp only [List.length_append]; omega)
        let ex := ex1 ++ ex2 ++ [{ op := .and, inputs := [w1, w2] }]
        let outW := I + (gs ++ ex1 ++ ex2).length
        have hassoc : gs ++ ex = (gs ++ ex1 ++ ex2) ++ [{ op := .and, inputs := [w1, w2] }] := by
          simp [ex, List.append_assoc]
        have hw1_lt' : w1 < I + (gs ++ ex1 ++ ex2).length := by
          simp only [List.length_append] at hw1_lt ⊢; omega
        have hw2_lt' : w2 < I + (gs ++ ex1 ++ ex2).length := by
          simp only [List.length_append] at hw2_lt ⊢; omega
        refine ⟨ex, outW, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hassoc]
          exact GoodGates_snoc (by simpa [List.append_assoc] using hgood2) (Or.inl rfl) hw1_lt' hw2_lt'
        · simp only [ex, List.length_append, List.length_singleton]
          omega
        · rw [hassoc]; simp only [outW, List.length_append, List.length_singleton]; omega
        · intro x hx
          have hws_ne : ws ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
          rw [if_neg hws_ne, hassoc]
          have hout : outW = x.length + (gs ++ ex1 ++ ex2).length := by rw [hx]
          rw [hout, evalW_snoc_and]
          have he1 : evalW x (gs ++ ex1 ++ ex2) w1 = ws1.all (fun w => evalW x gs w) := by
            rw [wires_append_getD x (gs ++ ex1) ex2 w1 (by rw [hx]; exact hw1_lt)]
            rw [heval1 x hx, if_neg hws1_ne]
          have he2 : evalW x (gs ++ ex1 ++ ex2) w2 = ws2.all (fun w => evalW x gs w) := by
            have h2 := heval2 x hx
            rw [if_neg hws2_ne] at h2
            rw [h2]
            apply list_all_congr
            intro w hw
            rw [wires_append_getD x gs ex1 w (by rw [hx]; exact hws w (List.mem_of_mem_drop hw))]
          rw [he1, he2]
          have hcat : ws = ws1 ++ ws2 := (List.take_append_drop half ws).symm
          rw [hcat, List.all_append]
        · have hws_ne : ws ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
          rw [if_neg hws_ne, if_neg (by omega), hassoc]
          rw [depthW_snoc_bin]
          have hd1 : depthW I (gs ++ ex1 ++ ex2) w1 = depthW I (gs ++ ex1) w1 :=
            depths_append_getD I (gs ++ ex1) ex2 w1 hw1_lt
          have hd2 : depthW I (gs ++ ex1 ++ ex2) w2 ≤
              (ws2.foldr (fun w acc => max (depthW I gs w) acc) 0) +
              (if ws2.length ≤ 1 then 0 else Nat.log2 (ws2.length - 1) + 1) := by
            rw [if_neg hws2_ne] at hdep2
            have hfold : ws2.foldr (fun w acc => max (depthW I (gs ++ ex1) w) acc) 0 =
                ws2.foldr (fun w acc => max (depthW I gs w) acc) 0 := by
              have hcongr : ∀ l : List ℕ, (∀ w ∈ l, w < I + gs.length) →
                  l.foldr (fun w acc => max (depthW I (gs ++ ex1) w) acc) 0 =
                  l.foldr (fun w acc => max (depthW I gs w) acc) 0 := by
                intro l hl
                induction l with
                | nil => rfl
                | cons a t iht =>
                  simp only [List.foldr_cons]
                  rw [depths_append_getD I gs ex1 a (hl a (by simp)), iht (fun w hw => hl w (by simp [hw]))]
              exact hcongr ws2 (fun w hw => hws w (List.mem_of_mem_drop hw))
            rw [hfold, ← hws2_len] at hdep2
            exact hdep2
          rw [if_neg hws1_ne, ← hws1_len] at hdep1
          have hfold_split : ws.foldr (fun w acc => max (depthW I gs w) acc) 0 =
              max (ws1.foldr (fun w acc => max (depthW I gs w) acc) 0)
                  (ws2.foldr (fun w acc => max (depthW I gs w) acc) 0) := by
            have hcat : ws = ws1 ++ ws2 := (List.take_append_drop half ws).symm
            rw [hcat, List.foldr_append]
            have hgen : ∀ l : List ℕ, ∀ c : ℕ,
                l.foldr (fun w acc => max (depthW I gs w) acc) c =
                max (l.foldr (fun w acc => max (depthW I gs w) acc) 0) c := by
              intro l c
              induction l with
              | nil => simp
              | cons a t iht => simp only [List.foldr_cons, iht, max_assoc]
            exact hgen ws1 _
          have hlog1 : (if ws1.length ≤ 1 then 0 else Nat.log2 (ws1.length - 1) + 1) + 1 ≤ Nat.log2 (m - 1) + 1 := by
            split_ifs with hle1
            · omega
            · have hm3 : 2 ≤ m - 1 := by omega
              have hdiv : Nat.log2 (m - 1) = Nat.log2 ((m - 1) / 2) + 1 := by
                rw [Nat.log2_def]; simp [hm3]
              have hle : ws1.length - 1 ≤ (m - 1) / 2 := by omega
              have hmono := log2_mono hle
              omega
          have hlog2 : (if ws2.length ≤ 1 then 0 else Nat.log2 (ws2.length - 1) + 1) + 1 ≤ Nat.log2 (m - 1) + 1 := by
            split_ifs with hle2
            · omega
            · have hm3 : 2 ≤ m - 1 := by omega
              have hdiv : Nat.log2 (m - 1) = Nat.log2 ((m - 1) / 2) + 1 := by
                rw [Nat.log2_def]; simp [hm3]
              have hle : ws2.length - 1 ≤ (m - 1) / 2 := by omega
              have hmono := log2_mono hle
              omega
          rw [hd1, hfold_split]
          have hmax_le : max (depthW I (gs ++ ex1) w1) (depthW I (gs ++ ex1 ++ ex2) w2) + 1 ≤
              max (ws1.foldr (fun w acc => max (depthW I gs w) acc) 0)
                  (ws2.foldr (fun w acc => max (depthW I gs w) acc) 0) + (Nat.log2 (m - 1) + 1) := by
            omega
          exact hmax_le

lemma matSq_entry_exists {k : ℕ} (I : ℕ) (defaultW : ℕ) (hdef : defaultW < I)
    (gs : List PEqualNP.CircuitLowerBounds.Gate) (hgood : GoodGates I gs)
    (M : Node k → Node k → ℕ) (hMlt : ∀ a b, M a b < I + gs.length)
    (D : ℕ) (hMdep : ∀ a b, depthW I gs (M a b) ≤ D) (u v : Node k) :
    ∃ (extra : List PEqualNP.CircuitLowerBounds.Gate) (outW : ℕ),
      GoodGates I (gs ++ extra) ∧
      extra.length ≤ 2 * Fintype.card (Node k) ∧
      outW < I + (gs ++ extra).length ∧
      (∀ x : List Bool, x.length = I →
        evalW x (gs ++ extra) outW = matSq (fun a b => evalW x gs (M a b)) u v) ∧
      depthW I (gs ++ extra) outW ≤ D + Nat.log2 (Fintype.card (Node k)) + 2 := by
  let nodes : List (Node k) := (Finset.univ : Finset (Node k)).toList
  have hnodes_len : nodes.length = Fintype.card (Node k) := by
    simp [nodes, Finset.length_toList]
  have hnodes_mem : ∀ z : Node k, z ∈ nodes := fun z => Finset.mem_toList.mpr (Finset.mem_univ z)
  -- Build one OR gate per z in nodes
  have hor_list : ∀ (l : List (Node k)) (gs0 : List PEqualNP.CircuitLowerBounds.Gate),
      GoodGates I gs0 → (∀ a b, M a b < I + gs0.length) →
      (∀ a b, depthW I gs0 (M a b) ≤ D) →
      ∃ (ex : List PEqualNP.CircuitLowerBounds.Gate) (ws : List ℕ),
        GoodGates I (gs0 ++ ex) ∧ ex.length = l.length ∧ ws.length = l.length ∧
        (∀ w ∈ ws, w < I + (gs0 ++ ex).length) ∧
        (∀ w ∈ ws, depthW I (gs0 ++ ex) w ≤ D + 1) ∧
        (∀ x : List Bool, x.length = I →
          ws.all (fun w => evalW x (gs0 ++ ex) w) =
            l.all (fun z => evalW x gs0 (M u z) || evalW x gs0 (M z v))) := by
    intro l
    induction l with
    | nil =>
      intro gs0 hgood0 _ _
      exact ⟨[], [], by simpa using hgood0, rfl, rfl, by simp, by simp, fun _ _ => by simp⟩
    | cons z t ih =>
      intro gs0 hgood0 hlt0 hdep0
      let g_or : PEqualNP.CircuitLowerBounds.Gate := { op := .or, inputs := [M u z, M z v] }
      let w_or := I + gs0.length
      have hgood1 : GoodGates I (gs0 ++ [g_or]) :=
        GoodGates_snoc hgood0 (Or.inr rfl) (hlt0 u z) (hlt0 z v)
      have hlt1 : ∀ a b, M a b < I + (gs0 ++ [g_or]).length := by
        intro a b; simp only [List.length_append, List.length_singleton]; have := hlt0 a b; omega
      have hdep1 : ∀ a b, depthW I (gs0 ++ [g_or]) (M a b) ≤ D := by
        intro a b; rw [depths_append_getD I gs0 [g_or] (M a b) (hlt0 a b)]; exact hdep0 a b
      obtain ⟨ex, ws, hgood2, hex_len, hws_len, hws_lt, hws_dep, hws_eval⟩ := ih (gs0 ++ [g_or]) hgood1 hlt1 hdep1
      refine ⟨[g_or] ++ ex, w_or :: ws, by simpa [List.append_assoc] using hgood2,
        by simp [hex_len], by simp [hws_len], ?_, ?_, ?_⟩
      · intro w hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · simp only [w_or, List.length_append, List.length_singleton]; omega
        · have := hws_lt w hw; simpa [List.append_assoc] using this
      · intro w hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · rw [← List.append_assoc, depths_append_getD I (gs0 ++ [g_or]) ex w_or (by simp [w_or])]
          simp only [w_or, g_or, depthW_snoc_bin]
          have := hdep0 u z; have := hdep0 z v; omega
        · have := hws_dep w hw; simpa [List.append_assoc] using this
      · intro x hx
        simp only [List.all_cons]
        have he1 : evalW x (gs0 ++ ([g_or] ++ ex)) w_or = (evalW x gs0 (M u z) || evalW x gs0 (M z v)) := by
          rw [← List.append_assoc, wires_append_getD x (gs0 ++ [g_or]) ex w_or (by rw [hx]; simp [w_or])]
          have : w_or = x.length + gs0.length := by rw [hx]
          rw [this, evalW_snoc_or]
        have he2 : ws.all (fun w => evalW x (gs0 ++ ([g_or] ++ ex)) w) =
            t.all (fun z' => evalW x gs0 (M u z') || evalW x gs0 (M z' v)) := by
          rw [← List.append_assoc, hws_eval x hx]
          apply list_all_congr
          intro z' _
          rw [wires_append_getD x gs0 [g_or] (M u z') (by rw [hx]; exact hlt0 u z'),
              wires_append_getD x gs0 [g_or] (M z' v) (by rw [hx]; exact hlt0 z' v)]
        rw [he1, he2]
  obtain ⟨ex_or, ws, hgood_or, hex_or_len, hws_len, hws_lt, hws_dep, hws_eval⟩ := hor_list nodes gs hgood hMlt hMdep
  obtain ⟨ex_and, outW, hgood_and, hex_and_len, hout_lt, hout_eval, hout_dep⟩ :=
    andTree_exists I defaultW hdef ws (gs ++ ex_or) hgood_or hws_lt
  have hws_ne : ws ≠ [] := by
    intro h; rw [h] at hws_len; simp at hws_len; rw [hnodes_len] at hws_len
    have : 0 < Fintype.card (Node k) := by simp [Node]
    omega
  refine ⟨ex_or ++ ex_and, outW, by simpa [List.append_assoc] using hgood_and,
    by simp only [List.length_append]; omega, by simpa [List.append_assoc] using hout_lt, ?_, ?_⟩
  · intro x hx
    rw [← List.append_assoc, hout_eval x hx, if_neg hws_ne, hws_eval x hx]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, matSq, decide_eq_true_eq, Bool.or_eq_true]
    exact ⟨fun h z => h z (hnodes_mem z), fun h z _ => h z⟩
  · rw [← List.append_assoc]
    rw [if_neg hws_ne] at hout_dep
    have hfold_le : ws.foldr (fun w acc => max (depthW I (gs ++ ex_or) w) acc) 0 ≤ D + 1 := by
      have hgen : ∀ l : List ℕ, (∀ w ∈ l, depthW I (gs ++ ex_or) w ≤ D + 1) →
          l.foldr (fun w acc => max (depthW I (gs ++ ex_or) w) acc) 0 ≤ D + 1 := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t iht =>
          simp only [List.foldr_cons]
          exact max_le (hl a (by simp)) (iht (fun w hw => hl w (by simp [hw])))
      exact hgen ws hws_dep
    have hlog_le : (if ws.length ≤ 1 then 0 else Nat.log2 (ws.length - 1) + 1) ≤ Nat.log2 (Fintype.card (Node k)) + 1 := by
      split_ifs
      · omega
      · have := log2_mono (by omega : ws.length - 1 ≤ Fintype.card (Node k))
        omega
    omega

lemma matSq_layer_exists {k : ℕ} (I : ℕ) (defaultW : ℕ) (hdef : defaultW < I)
    (gs : List PEqualNP.CircuitLowerBounds.Gate) (hgood : GoodGates I gs)
    (M : Node k → Node k → ℕ) (hMlt : ∀ a b, M a b < I + gs.length)
    (D : ℕ) (hMdep : ∀ a b, depthW I gs (M a b) ≤ D) :
    ∃ (extra : List PEqualNP.CircuitLowerBounds.Gate) (M' : Node k → Node k → ℕ),
      GoodGates I (gs ++ extra) ∧
      extra.length ≤ 2 * (Fintype.card (Node k)) ^ 3 ∧
      (∀ u v, M' u v < I + (gs ++ extra).length) ∧
      (∀ x : List Bool, x.length = I → ∀ u v,
        evalW x (gs ++ extra) (M' u v) = matSq (fun a b => evalW x gs (M a b)) u v) ∧
      (∀ u v, depthW I (gs ++ extra) (M' u v) ≤ D + Nat.log2 (Fintype.card (Node k)) + 2) := by
  let pairs : List (Node k × Node k) := (Finset.univ : Finset (Node k × Node k)).toList
  have hpairs_len : pairs.length = (Fintype.card (Node k)) ^ 2 := by
    simp [pairs, Finset.length_toList, sq]
  have hbuild : ∀ (l : List (Node k × Node k)) (gs0 : List PEqualNP.CircuitLowerBounds.Gate),
      GoodGates I gs0 → (∀ a b, M a b < I + gs0.length) →
      (∀ a b, depthW I gs0 (M a b) ≤ D) →
      ∃ (ex : List PEqualNP.CircuitLowerBounds.Gate) (M' : Node k → Node k → ℕ),
        GoodGates I (gs0 ++ ex) ∧
        ex.length ≤ l.length * (2 * Fintype.card (Node k)) ∧
        (∀ p ∈ l, M' p.1 p.2 < I + (gs0 ++ ex).length) ∧
        (∀ x : List Bool, x.length = I → ∀ p ∈ l,
          evalW x (gs0 ++ ex) (M' p.1 p.2) = matSq (fun a b => evalW x gs0 (M a b)) p.1 p.2) ∧
        (∀ p ∈ l, depthW I (gs0 ++ ex) (M' p.1 p.2) ≤ D + Nat.log2 (Fintype.card (Node k)) + 2) := by
    intro l
    induction l with
    | nil =>
      intro gs0 hgood0 _ _
      exact ⟨[], fun _ _ => 0, by simpa using hgood0, by simp, by simp, by simp, by simp⟩
    | cons p t ih =>
      intro gs0 hgood0 hlt0 hdep0
      obtain ⟨ex1, w1, hgood1, hex1_len, hw1_lt, hw1_eval, hw1_dep⟩ :=
        matSq_entry_exists I defaultW hdef gs0 hgood0 M hlt0 D hdep0 p.1 p.2
      have hlt1 : ∀ a b, M a b < I + (gs0 ++ ex1).length := by
        intro a b; simp only [List.length_append]; have := hlt0 a b; omega
      have hdep1 : ∀ a b, depthW I (gs0 ++ ex1) (M a b) ≤ D := by
        intro a b; rw [depths_append_getD I gs0 ex1 (M a b) (hlt0 a b)]; exact hdep0 a b
      obtain ⟨ex2, M2, hgood2, hex2_len, hM2_lt, hM2_eval, hM2_dep⟩ := ih (gs0 ++ ex1) hgood1 hlt1 hdep1
      let M' : Node k → Node k → ℕ := fun u v => if u = p.1 ∧ v = p.2 then w1 else M2 u v
      refine ⟨ex1 ++ ex2, M', by simpa [List.append_assoc] using hgood2, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_cons]
        have : (t.length + 1) * (2 * Fintype.card (Node k)) = t.length * (2 * Fintype.card (Node k)) + 2 * Fintype.card (Node k) := by ring
        omega
      · intro q hq
        simp only [M']
        split_ifs with hqp
        · simp only [List.length_append] at hw1_lt ⊢; omega
        · simp only [List.mem_cons] at hq
          rcases hq with rfl | hqt
          · exact False.elim (hqp ⟨rfl, rfl⟩)
          · have := hM2_lt q hqt; simpa [List.append_assoc] using this
      · intro x hx q hq
        simp only [M']
        split_ifs with hqp
        · rcases hqp with ⟨h1, h2⟩
          rw [h1, h2, ← List.append_assoc, wires_append_getD x (gs0 ++ ex1) ex2 w1 (by rw [hx]; exact hw1_lt)]
          exact hw1_eval x hx
        · simp only [List.mem_cons] at hq
          rcases hq with rfl | hqt
          · exact False.elim (hqp ⟨rfl, rfl⟩)
          · rw [← List.append_assoc, hM2_eval x hx q hqt]
            have hcongr : (fun a b => evalW x (gs0 ++ ex1) (M a b)) = (fun a b => evalW x gs0 (M a b)) := by
              funext a b; exact wires_append_getD x gs0 ex1 (M a b) (by rw [hx]; exact hlt0 a b)
            rw [hcongr]
      · intro q hq
        simp only [M']
        split_ifs with hqp
        · rw [← List.append_assoc, depths_append_getD I (gs0 ++ ex1) ex2 w1 hw1_lt]; exact hw1_dep
        · simp only [List.mem_cons] at hq
          rcases hq with rfl | hqt
          · exact False.elim (hqp ⟨rfl, rfl⟩)
          · have := hM2_dep q hqt; simpa [List.append_assoc] using this
  obtain ⟨ex, M', hgood', hex_len, hM'_lt, hM'_eval, hM'_dep⟩ := hbuild pairs gs hgood hMlt hMdep
  have hmem : ∀ u v : Node k, (u, v) ∈ pairs := fun u v => Finset.mem_toList.mpr (Finset.mem_univ (u, v))
  refine ⟨ex, M', hgood', ?_, fun u v => hM'_lt (u, v) (hmem u v),
    fun x hx u v => hM'_eval x hx (u, v) (hmem u v),
    fun u v => hM'_dep (u, v) (hmem u v)⟩
  rw [hpairs_len] at hex_len
  have : (Fintype.card (Node k)) ^ 2 * (2 * Fintype.card (Node k)) = 2 * (Fintype.card (Node k)) ^ 3 := by ring
  omega

lemma matPow_circuit_exists {k : ℕ} (I : ℕ) (defaultW : ℕ) (hdef : defaultW < I)
    (r : ℕ) :
    ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate),
      GoodGates I gs →
      ∀ (M : Node k → Node k → ℕ),
        (∀ a b, M a b < I + gs.length) →
        ∀ (D : ℕ), (∀ a b, depthW I gs (M a b) ≤ D) →
        ∃ (extra : List PEqualNP.CircuitLowerBounds.Gate) (M' : Node k → Node k → ℕ),
          GoodGates I (gs ++ extra) ∧
          extra.length ≤ r * (2 * (Fintype.card (Node k)) ^ 3) ∧
          (∀ u v, M' u v < I + (gs ++ extra).length) ∧
          (∀ x : List Bool, x.length = I → ∀ u v,
            evalW x (gs ++ extra) (M' u v) = matPow (fun a b => evalW x gs (M a b)) r u v) ∧
          (∀ u v, depthW I (gs ++ extra) (M' u v) ≤ D + r * (Nat.log2 (Fintype.card (Node k)) + 2)) := by
  induction r with
  | zero =>
    intro gs hgood M hMlt D hMdep
    exact ⟨[], M, by simpa using hgood, by simp, by simpa using hMlt, fun _ _ _ _ => by simp [matPow], by simpa using hMdep⟩
  | succ r ih =>
    intro gs hgood M hMlt D hMdep
    obtain ⟨ex1, M1, hgood1, hex1_len, hM1_lt, hM1_eval, hM1_dep⟩ := ih gs hgood M hMlt D hMdep
    obtain ⟨ex2, M2, hgood2, hex2_len, hM2_lt, hM2_eval, hM2_dep⟩ :=
      matSq_layer_exists I defaultW hdef (gs ++ ex1) hgood1 M1 hM1_lt (D + r * (Nat.log2 (Fintype.card (Node k)) + 2)) hM1_dep
    refine ⟨ex1 ++ ex2, M2, by simpa [List.append_assoc] using hgood2, ?_,
      by simpa [List.append_assoc] using hM2_lt, ?_, ?_⟩
    · simp only [List.length_append]
      have : (r + 1) * (2 * (Fintype.card (Node k)) ^ 3) = r * (2 * (Fintype.card (Node k)) ^ 3) + 2 * (Fintype.card (Node k)) ^ 3 := by ring
      omega
    · intro x hx u v
      rw [← List.append_assoc, hM2_eval x hx u v]
      have hcongr : (fun a b => evalW x (gs ++ ex1) (M1 a b)) = matPow (fun a b => evalW x gs (M a b)) r := by
        funext a b; exact hM1_eval x hx a b
      rw [hcongr]; rfl
    · intro u v
      have := hM2_dep u v
      rw [List.append_assoc] at this
      have hring : D + r * (Nat.log2 (Fintype.card (Node k)) + 2) + Nat.log2 (Fintype.card (Node k)) + 2 =
          D + (r + 1) * (Nat.log2 (Fintype.card (Node k)) + 2) := by ring
      omega

lemma bits_length {k : ℕ} (R : Fin k → Fin 3 → Bool) :
    ((List.ofFn (fun i => List.ofFn (R i))).flatten).length = 3 * k := by
  rw [List.length_flatten, List.map_ofFn]
  have h1 : (List.ofFn (List.length ∘ fun i : Fin k => List.ofFn (R i))) = List.replicate k 3 := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2; simp
  rw [h1, List.sum_replicate, smul_eq_mul, mul_comm]

lemma bits_getD {k : ℕ} (R : Fin k → Fin 3 → Bool) (i : Fin k) (c : Fin 3) :
    ((List.ofFn (fun j => List.ofFn (R j))).flatten).getD (3 * i.val + c.val) false = R i c := by
  have hlen : ∀ m (g : Fin m → Fin 3 → Bool) (j : Fin m) (d : Fin 3),
      ((List.ofFn (fun r => List.ofFn (g r))).flatten).getD (3 * j.val + d.val) false = g j d := by
    intro m
    induction m with
    | zero => intro _ j; exact Fin.elim0 j
    | succ m ih =>
      intro g j d
      rw [List.ofFn_succ, List.flatten_cons]
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_add]
        have hlt : d.val < (List.ofFn (g 0)).length := by simp
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, List.getElem?_ofFn, d.isLt, dite_true, Option.getD_some]
      | succ j =>
        simp only [Fin.val_succ]
        have hlen0 : (List.ofFn (g 0)).length = 3 := by simp
        have hge : (List.ofFn (g 0)).length ≤ 3 * (j.val + 1) + d.val := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hlen0]
        have hsub : 3 * (j.val + 1) + d.val - 3 = 3 * j.val + d.val := by omega
        rw [hsub]
        exact ih (fun r => g r.succ) j d
  exact hlen k R i c

end PEqualNP.Outside.L_pcx_614

set_option maxHeartbeats 1600000 in
theorem PEqualNP.Outside.L_pcx_614 :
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
  let I := 6*k+2
  let bits := fun R : Fin k → Fin 3 → Bool => (List.ofFn (fun i => List.ofFn (R i))).flatten
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack I C ∧
    C.output < I+C.size ∧ C.size ≤ (16*(k+1))^8 ∧
    C.depth I ≤ 64*(Nat.log2 (k+1)+1)^2 ∧
    ∀ P Q : Fin k → Fin 3 → Bool,
      ((C.wires (bits P ++ bits Q ++ [false,true])).getD C.output false = true ↔ ∃ m, walk P Q m) := by
  intro n k E hsym hirr port f base proper hpf hbase walk I bits
  obtain ⟨d, hd⟩ := PEqualNP.Outside.L_pcx_614.terminal_table n k E hsym hirr port f base hpf hbase
  let color : Fin k → ℤ → Fin 3 := fun i h => Fin.ofNat 3 (((((f (port i)).val : ℤ) + 2 * h) % 3).toNat)
  let okFn : (Fin k → Fin 3 → Bool) → (Fin k → Fin 3 → Bool) → Fin (k + 1) → Fin (4 * k + 1) → Bool :=
    fun P Q i a =>
      Fin.cases (decide (a.val = 2 * k))
        (fun j =>
          let h : ℤ := (a.val : ℤ) - (2 * k : ℕ)
          Q j (color j h) &&
            decide (∀ t : Fin (4 * k + 1),
              min 0 h ≤ (t.val : ℤ) - (2 * k : ℕ) →
              (t.val : ℤ) - (2 * k : ℕ) ≤ max 0 h →
              P j (color j ((t.val : ℤ) - (2 * k : ℕ))) = true)) i
  let xOf : (Fin k → Fin 3 → Bool) → (Fin k → Fin 3 → Bool) → List Bool :=
    fun P Q => bits P ++ bits Q ++ [false, true]
  have hxlen : ∀ P Q, (xOf P Q).length = I := by
    intro P Q
    simp only [xOf, bits, List.length_append, PEqualNP.Outside.L_pcx_614.bits_length, List.length_cons, List.length_nil, I]
    omega
  have hxP : ∀ P Q (j : Fin k) (c : Fin 3), (xOf P Q).getD (3 * j.val + c.val) false = P j c := by
    intro P Q j c
    have hlt : 3 * j.val + c.val < (bits P).length := by
      rw [PEqualNP.Outside.L_pcx_614.bits_length]; omega
    simp only [xOf, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    exact PEqualNP.Outside.L_pcx_614.bits_getD P j c
  have hxQ : ∀ P Q (j : Fin k) (c : Fin 3), (xOf P Q).getD (3 * k + 3 * j.val + c.val) false = Q j c := by
    intro P Q j c
    have hlenP : (bits P).length = 3 * k := PEqualNP.Outside.L_pcx_614.bits_length P
    have hlenQ : (bits Q).length = 3 * k := PEqualNP.Outside.L_pcx_614.bits_length Q
    have hge : (bits P).length ≤ 3 * k + 3 * j.val + c.val := by omega
    have hlt : 3 * j.val + c.val < (bits Q).length := by omega
    simp only [xOf, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hlenP]
    have hsub : 3 * k + 3 * j.val + c.val - 3 * k = 3 * j.val + c.val := by omega
    rw [hsub, List.getElem?_append_left hlt]
    exact PEqualNP.Outside.L_pcx_614.bits_getD Q j c
  have hxFalse : ∀ P Q, (xOf P Q).getD (6 * k) false = false := by
    intro P Q
    have hlenPQ : (bits P ++ bits Q).length = 6 * k := by
      simp only [bits, List.length_append, PEqualNP.Outside.L_pcx_614.bits_length]; omega
    simp only [xOf, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : (bits P ++ bits Q).length ≤ 6 * k),
      hlenPQ, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  have hxTrue : ∀ P Q, (xOf P Q).getD (6 * k + 1) false = true := by
    intro P Q
    have hlenPQ : (bits P ++ bits Q).length = 6 * k := by
      simp only [bits, List.length_append, PEqualNP.Outside.L_pcx_614.bits_length]; omega
    simp only [xOf, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : (bits P ++ bits Q).length ≤ 6 * k + 1),
      hlenPQ, Nat.add_sub_cancel_left, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  -- Build okW : Fin (k + 1) → Fin (4 * k + 1) → ℕ
  let okList : Fin k → Fin (4 * k + 1) → List ℕ := fun j a =>
    let h : ℤ := (a.val : ℤ) - (2 * k : ℕ)
    let pColors : List (Fin 3) := [0, 1, 2].filter (fun c =>
      decide (∃ t : Fin (4 * k + 1),
        min 0 h ≤ (t.val : ℤ) - (2 * k : ℕ) ∧
        (t.val : ℤ) - (2 * k : ℕ) ≤ max 0 h ∧
        color j ((t.val : ℤ) - (2 * k : ℕ)) = c))
    (3 * k + 3 * j.val + (color j h).val) :: pColors.map (fun c => 3 * j.val + c.val)
  have hokList_len : ∀ j a, (okList j a).length ≤ 4 := by
    intro j a
    simp only [okList, List.length_cons, List.length_map]
    have h1 := List.length_filter_le (p := fun c : Fin 3 =>
      decide (∃ t : Fin (4 * k + 1),
        min 0 ((a.val : ℤ) - (2 * k : ℕ)) ≤ (t.val : ℤ) - (2 * k : ℕ) ∧
        (t.val : ℤ) - (2 * k : ℕ) ≤ max 0 ((a.val : ℤ) - (2 * k : ℕ)) ∧
        color j ((t.val : ℤ) - (2 * k : ℕ)) = c)) [0, 1, 2]
    simp only [List.length_cons, List.length_nil] at h1; omega
  have hokList_lt : ∀ j a, ∀ w ∈ okList j a, w < I := by
    intro j a w hw
    simp only [okList, List.mem_cons, List.mem_map] at hw
    rcases hw with rfl | ⟨c, _, rfl⟩
    · have := j.isLt; have := (color j ((a.val : ℤ) - (2 * k : ℕ))).isLt; simp only [I]; omega
    · have := j.isLt; have := c.isLt; simp only [I]; omega
  have hokList_eval : ∀ P Q j a,
      (okList j a).all (fun w => (xOf P Q).getD w false) = okFn P Q j.succ a := by
    intro P Q j a
    simp only [okList, okFn, Fin.cases_succ, List.all_cons, List.all_map, hxQ]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, Function.comp_apply, List.mem_filter, List.mem_cons, List.not_mem_nil,
      or_false, decide_eq_true_eq]
    constructor
    · intro hall t ht1 ht2
      have hmem : color j ((t.val : ℤ) - (2 * k : ℕ)) = 0 ∨
          color j ((t.val : ℤ) - (2 * k : ℕ)) = 1 ∨
          color j ((t.val : ℤ) - (2 * k : ℕ)) = 2 := by
        generalize color j ((t.val : ℤ) - (2 * k : ℕ)) = c0
        fin_cases c0 <;> simp
      have h1 := hall (color j ((t.val : ℤ) - (2 * k : ℕ))) ⟨hmem, t, ht1, ht2, rfl⟩
      rwa [hxP] at h1
    · rintro hall c ⟨_, t, ht1, ht2, rfl⟩
      rw [hxP]
      exact hall t ht1 ht2
  -- Build all ok wires for (j, a) in Fin k × Fin (4*k+1)
  have hok_layer : ∃ (gs0 : List PEqualNP.CircuitLowerBounds.Gate) (okW : Fin (k + 1) → Fin (4 * k + 1) → ℕ),
      PEqualNP.Outside.L_pcx_614.GoodGates I gs0 ∧
      gs0.length ≤ 4 * k * (4 * k + 1) ∧
      (∀ i a, okW i a < I + gs0.length) ∧
      (∀ P Q i a, PEqualNP.Outside.L_pcx_614.evalW (xOf P Q) gs0 (okW i a) = okFn P Q i a) ∧
      (∀ i a, PEqualNP.Outside.L_pcx_614.depthW I gs0 (okW i a) ≤ 2) := by
    let pairs : List (Fin k × Fin (4 * k + 1)) := (Finset.univ : Finset (Fin k × Fin (4 * k + 1))).toList
    have hbuild : ∀ (l : List (Fin k × Fin (4 * k + 1))) (gs : List PEqualNP.CircuitLowerBounds.Gate),
        PEqualNP.Outside.L_pcx_614.GoodGates I gs →
        ∃ (ex : List PEqualNP.CircuitLowerBounds.Gate) (W : Fin k → Fin (4 * k + 1) → ℕ),
          PEqualNP.Outside.L_pcx_614.GoodGates I (gs ++ ex) ∧
          ex.length ≤ 4 * l.length ∧
          (∀ p ∈ l, W p.1 p.2 < I + (gs ++ ex).length) ∧
          (∀ P Q, ∀ p ∈ l, PEqualNP.Outside.L_pcx_614.evalW (xOf P Q) (gs ++ ex) (W p.1 p.2) = okFn P Q p.1.succ p.2) ∧
          (∀ p ∈ l, PEqualNP.Outside.L_pcx_614.depthW I (gs ++ ex) (W p.1 p.2) ≤ 2) := by
      intro l
      induction l with
      | nil =>
        intro gs hgood
        exact ⟨[], fun _ _ => 0, by simpa using hgood, by simp, by simp, by simp, by simp⟩
      | cons p t ih =>
        intro gs hgood
        obtain ⟨ex1, w1, hgood1, hex1_len, hw1_lt, hw1_eval, hw1_dep⟩ :=
          PEqualNP.Outside.L_pcx_614.andTree_exists I (6 * k + 1) (by omega) (okList p.1 p.2) gs hgood
            (fun w hw => by have := hokList_lt p.1 p.2 w hw; omega)
        obtain ⟨ex2, W2, hgood2, hex2_len, hW2_lt, hW2_eval, hW2_dep⟩ := ih (gs ++ ex1) hgood1
        let W : Fin k → Fin (4 * k + 1) → ℕ := fun j a => if j = p.1 ∧ a = p.2 then w1 else W2 j a
        refine ⟨ex1 ++ ex2, W, by simpa [List.append_assoc] using hgood2, ?_, ?_, ?_, ?_⟩
        · simp only [List.length_append, List.length_cons]
          have := hokList_len p.1 p.2; omega
        · intro q hq
          simp only [W]
          split_ifs with hqp
          · simp only [List.length_append] at hw1_lt ⊢; omega
          · simp only [List.mem_cons] at hq
            rcases hq with rfl | hqt
            · exact False.elim (hqp ⟨rfl, rfl⟩)
            · have := hW2_lt q hqt; simpa [List.append_assoc] using this
        · intro P Q q hq
          simp only [W]
          split_ifs with hqp
          · rcases hqp with ⟨h1, h2⟩
            rw [h1, h2, ← List.append_assoc,
              PEqualNP.Outside.L_pcx_614.wires_append_getD (xOf P Q) (gs ++ ex1) ex2 w1 (by rw [hxlen]; exact hw1_lt),
              hw1_eval (xOf P Q) (hxlen P Q)]
            have hne : okList p.1 p.2 ≠ [] := by simp [okList]
            rw [if_neg hne]
            have hcongr : (okList p.1 p.2).all (fun w => PEqualNP.Outside.L_pcx_614.evalW (xOf P Q) gs w) =
                (okList p.1 p.2).all (fun w => (xOf P Q).getD w false) := by
              apply PEqualNP.Outside.L_pcx_614.list_all_congr
              intro w hw
              have hlt := hokList_lt p.1 p.2 w hw
              have := PEqualNP.Outside.L_pcx_614.wires_append_getD (xOf P Q) [] gs w (by rw [hxlen]; simp; exact hlt)
              simpa [PEqualNP.Outside.L_pcx_614.evalW, PEqualNP.CircuitLowerBounds.Circuit.wires] using this
            rw [hcongr, hokList_eval]
          · simp only [List.mem_cons] at hq
            rcases hq with rfl | hqt
            · exact False.elim (hqp ⟨rfl, rfl⟩)
            · rw [← List.append_assoc]; exact hW2_eval P Q q hqt
        · intro q hq
          simp only [W]
          split_ifs with hqp
          · rw [← List.append_assoc, PEqualNP.Outside.L_pcx_614.depths_append_getD I (gs ++ ex1) ex2 w1 hw1_lt]
            have hne : okList p.1 p.2 ≠ [] := by simp [okList]
            rw [if_neg hne] at hw1_dep
            have hfold0 : (okList p.1 p.2).foldr (fun w acc => max (PEqualNP.Outside.L_pcx_614.depthW I gs w) acc) 0 = 0 := by
              have hgen : ∀ l : List ℕ, (∀ w ∈ l, w < I) →
                  l.foldr (fun w acc => max (PEqualNP.Outside.L_pcx_614.depthW I gs w) acc) 0 = 0 := by
                intro l hl
                induction l with
                | nil => rfl
                | cons a t iht =>
                  simp only [List.foldr_cons]
                  have hd0 : PEqualNP.Outside.L_pcx_614.depthW I gs a = 0 := by
                    have := PEqualNP.Outside.L_pcx_614.depths_append_getD I [] gs a (by simp; exact hl a (by simp))
                    simpa [PEqualNP.Outside.L_pcx_614.depthW, PEqualNP.CircuitLowerBounds.Circuit.depths] using this
                  rw [hd0, iht (fun w hw => hl w (by simp [hw]))]; simp
              exact hgen (okList p.1 p.2) (hokList_lt p.1 p.2)
            rw [hfold0] at hw1_dep
            have hlen4 := hokList_len p.1 p.2
            split_ifs at hw1_dep with hle1
            · omega
            · have hlog : Nat.log2 ((okList p.1 p.2).length - 1) ≤ 1 := by
                have := PEqualNP.Outside.L_pcx_614.log2_mono (by omega : (okList p.1 p.2).length - 1 ≤ 3)
                have h3 : Nat.log2 3 = 1 := by decide
                omega
              omega
          · simp only [List.mem_cons] at hq
            rcases hq with rfl | hqt
            · exact False.elim (hqp ⟨rfl, rfl⟩)
            · have := hW2_dep q hqt; simpa [List.append_assoc] using this
    obtain ⟨gs0, W, hgood0, hgs0_len, hW_lt, hW_eval, hW_dep⟩ := hbuild pairs [] ⟨by simp, by simp⟩
    simp only [List.nil_append] at hgood0 hW_lt hW_eval hW_dep
    let okW : Fin (k + 1) → Fin (4 * k + 1) → ℕ := fun i a =>
      Fin.cases (if a.val = 2 * k then 6 * k + 1 else 6 * k) (fun j => W j a) i
    have hmem : ∀ j a, (j, a) ∈ pairs := fun j a => Finset.mem_toList.mpr (Finset.mem_univ (j, a))
    have hdep_input : ∀ w < I, PEqualNP.Outside.L_pcx_614.depthW I gs0 w = 0 := by
      intro w hw
      have h1 := PEqualNP.Outside.L_pcx_614.depths_append_getD I [] gs0 w (by simp; exact hw)
      simp only [List.nil_append] at h1
      rw [h1]
      simp [PEqualNP.Outside.L_pcx_614.depthW, PEqualNP.CircuitLowerBounds.Circuit.depths, hw]
    have heval_input : ∀ P Q w, w < I → PEqualNP.Outside.L_pcx_614.evalW (xOf P Q) gs0 w = (xOf P Q).getD w false := by
      intro P Q w hw
      have h1 := PEqualNP.Outside.L_pcx_614.wires_append_getD (xOf P Q) [] gs0 w (by rw [hxlen]; simp; exact hw)
      simp only [List.nil_append] at h1
      rw [h1]
      rfl
    refine ⟨gs0, okW, hgood0, ?_, ?_, ?_, ?_⟩
    · have hpairs_len : pairs.length = k * (4 * k + 1) := by simp [pairs, Finset.length_toList]
      rw [hpairs_len] at hgs0_len; linarith
    · intro i a
      cases i using Fin.cases with
      | zero => simp only [okW, Fin.cases_zero, I]; split_ifs <;> omega
      | succ j => exact hW_lt (j, a) (hmem j a)
    · intro P Q i a
      cases i using Fin.cases with
      | zero =>
        simp only [okW, okFn, Fin.cases_zero]
        split_ifs with h
        · rw [heval_input P Q (6 * k + 1) (by simp [I]), hxTrue]; simp [h]
        · rw [heval_input P Q (6 * k) (by simp [I]), hxFalse]; simp [h]
      | succ j => exact hW_eval P Q (j, a) (hmem j a)
    · intro i a
      cases i using Fin.cases with
      | zero =>
        simp only [okW, Fin.cases_zero]
        split_ifs
        · rw [hdep_input (6 * k + 1) (by simp [I])]; omega
        · rw [hdep_input (6 * k) (by simp [I])]; omega
      | succ j => exact hW_dep (j, a) (hmem j a)
  obtain ⟨gs0, okW, hgood0, hgs0_len, hokW_lt, hokW_eval, hokW_dep⟩ := hok_layer
  have hdep_in0 : ∀ w < I, PEqualNP.Outside.L_pcx_614.depthW I gs0 w = 0 := by
    intro w hw
    have h1 := PEqualNP.Outside.L_pcx_614.depths_append_getD I [] gs0 w (by simp; exact hw)
    simp only [List.nil_append] at h1
    rw [h1]
    simp [PEqualNP.Outside.L_pcx_614.depthW, PEqualNP.CircuitLowerBounds.Circuit.depths, hw]
  have heval_in0 : ∀ P Q w, w < I → PEqualNP.Outside.L_pcx_614.evalW (xOf P Q) gs0 w = (xOf P Q).getD w false := by
    intro P Q w hw
    have h1 := PEqualNP.Outside.L_pcx_614.wires_append_getD (xOf P Q) [] gs0 w (by rw [hxlen]; simp; exact hw)
    simp only [List.nil_append] at h1
    rw [h1]
    rfl
  -- Define initial matrix wire map M0
  let M0 : PEqualNP.Outside.L_pcx_614.Node k → PEqualNP.Outside.L_pcx_614.Node k → ℕ := fun x y =>
    if x = y then 6 * k
    else if hax : x.2.val ≤ 4 * k then
      if y.2.val = x.2.val - (d y.1 x.1).val then 6 * k
      else if x.1 = y.1 ∧ y.2.val = x.2.val + 1 then okW x.1 ⟨x.2.val, by omega⟩
      else 6 * k + 1
    else 6 * k + 1
  have hM0_lt : ∀ x y, M0 x y < I + gs0.length := by
    intro x y; simp only [M0]; split_ifs <;> try (simp only [I]; omega)
    exact hokW_lt x.1 ⟨x.2.val, by omega⟩
  have hM0_dep : ∀ x y, PEqualNP.Outside.L_pcx_614.depthW I gs0 (M0 x y) ≤ 2 := by
    intro x y; simp only [M0]
    split_ifs
    · rw [hdep_in0 (6 * k) (by simp [I])]; omega
    · rw [hdep_in0 (6 * k) (by simp [I])]; omega
    · exact hokW_dep x.1 ⟨x.2.val, by omega⟩
    · rw [hdep_in0 (6 * k + 1) (by simp [I])]; omega
    · rw [hdep_in0 (6 * k + 1) (by simp [I])]; omega
  have hM0_eval : ∀ P Q x y, PEqualNP.Outside.L_pcx_614.evalW (xOf P Q) gs0 (M0 x y) =
      PEqualNP.Outside.L_pcx_614.initMat (okFn P Q) d x y := by
    intro P Q x y
    simp only [M0, PEqualNP.Outside.L_pcx_614.initMat]
    split_ifs
    · rw [heval_in0 P Q (6 * k) (by simp [I]), hxFalse]
    · rw [heval_in0 P Q (6 * k) (by simp [I]), hxFalse]
    · exact hokW_eval P Q x.1 ⟨x.2.val, by omega⟩
    · rw [heval_in0 P Q (6 * k + 1) (by simp [I]), hxTrue]
    · rw [heval_in0 P Q (6 * k + 1) (by simp [I]), hxTrue]
  -- Run r = Nat.log2 (Fintype.card (Node k)) + 1 rounds of matrix squaring
  let N_mat := Fintype.card (PEqualNP.Outside.L_pcx_614.Node k)
  let r := Nat.log2 N_mat + 1
  obtain ⟨ex1, M1, hgood1, hex1_len, hM1_lt, hM1_eval, hM1_dep⟩ :=
    PEqualNP.Outside.L_pcx_614.matPow_circuit_exists I (6 * k + 1) (by omega) r gs0 hgood0 M0 hM0_lt 2 hM0_dep
  -- Final AND tree over all (i, j) in Fin (k + 1) × Fin (k + 1)
  let finalWs : List ℕ :=
    ((Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))).toList).map
      (fun p => M1 (p.1, ⟨0, by omega⟩) (p.2, ⟨4 * k + 1, by omega⟩))
  have hfinalWs_lt : ∀ w ∈ finalWs, w < I + (gs0 ++ ex1).length := by
    intro w hw; simp only [finalWs, List.mem_map] at hw
    obtain ⟨p, _, rfl⟩ := hw; exact hM1_lt _ _
  obtain ⟨ex2, outW, hgood2, hex2_len, hout_lt, hout_eval, hout_dep⟩ :=
    PEqualNP.Outside.L_pcx_614.andTree_exists I (6 * k + 1) (by omega) finalWs (gs0 ++ ex1) hgood1 hfinalWs_lt
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨gs0 ++ ex1 ++ ex2, outW⟩
  -- Size and depth arithmetic
  have hN_card : N_mat = (k + 1) * (4 * k + 2) := by simp [N_mat, PEqualNP.Outside.L_pcx_614.Node]
  have hN_le : N_mat ≤ 4 * (k + 1) ^ 2 := by rw [hN_card]; nlinarith
  have hlogN_le : Nat.log2 N_mat ≤ 3 * (Nat.log2 (k + 1) + 1) := by
    have h1 : N_mat < 2 ^ (2 * (Nat.log2 (k + 1) + 1) + 2) := by
      have hk_lt : k + 1 < 2 ^ (Nat.log2 (k + 1) + 1) := Nat.lt_log2_self
      have hsq : (k + 1) ^ 2 < (2 ^ (Nat.log2 (k + 1) + 1)) ^ 2 := by nlinarith
      have hpow : 4 * (2 ^ (Nat.log2 (k + 1) + 1)) ^ 2 = 2 ^ (2 * (Nat.log2 (k + 1) + 1) + 2) := by
        rw [← pow_mul, mul_comm (Nat.log2 (k + 1) + 1) 2, pow_add]; ring
      nlinarith
    have hlt := (Nat.log2_lt (by rw [hN_card]; positivity)).mpr h1
    omega
  refine ⟨C, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Monotone2 C
    intro g hg
    exact hgood2.1 g (by simpa [C, List.append_assoc] using hg)
  · -- ReadsBack I C
    intro j hj w hw
    have hget : PEqualNP.MetaComplexity.NestedCover.gateAt C j =
        (gs0 ++ ex1 ++ ex2).getD j { op := .and, inputs := [] } := by
      unfold PEqualNP.MetaComplexity.NestedCover.gateAt
      simp only [C, List.getD_eq_getElem?_getD]
      have hsome : (gs0 ++ ex1 ++ ex2)[j]? = some (gs0 ++ ex1 ++ ex2)[j] := List.getElem?_eq_getElem hj
      rw [hsome]; rfl
    rw [hget] at hw
    exact hgood2.2 j hj w hw
  · -- C.output < I + C.size
    simpa [C, PEqualNP.CircuitLowerBounds.Circuit.size, List.append_assoc] using hout_lt
  · -- C.size ≤ (16 * (k + 1)) ^ 8
    have hfinal_len : finalWs.length = (k + 1) * (k + 1) := by
      simp [finalWs, Finset.length_toList]
    have hr_le : r ≤ 4 * (k + 1) := by
      have hlog_k : Nat.log2 (k + 1) ≤ k := by
        by_cases hk0 : k = 0
        · subst hk0; decide
        · have hpow : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
          exact Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr hpow)
      have hrdef : r = Nat.log2 N_mat + 1 := rfl
      omega
    have hsz : C.size ≤ 4 * k * (4 * k + 1) + r * (2 * N_mat ^ 3) + (k + 1) * (k + 1) := by
      simp only [C, PEqualNP.CircuitLowerBounds.Circuit.size, List.length_append]
      have hex1' : ex1.length ≤ r * (2 * N_mat ^ 3) := hex1_len
      have hex2' : ex2.length ≤ (k + 1) * (k + 1) := by omega
      omega
    have h1 : 4 * k * (4 * k + 1) ≤ 16 * (k + 1) ^ 2 := by nlinarith
    have h2 : N_mat ^ 3 ≤ 64 * (k + 1) ^ 6 := by
      have : N_mat ^ 3 ≤ (4 * (k + 1) ^ 2) ^ 3 := Nat.pow_le_pow_left hN_le 3
      nlinarith
    have h3 : r * (2 * N_mat ^ 3) ≤ 512 * (k + 1) ^ 7 := by
      calc r * (2 * N_mat ^ 3) ≤ (4 * (k + 1)) * (2 * (64 * (k + 1) ^ 6)) :=
            Nat.mul_le_mul hr_le (Nat.mul_le_mul_left 2 h2)
        _ = 512 * (k + 1) ^ 7 := by ring
    have h4 : (16 * (k + 1)) ^ 8 = 16 ^ 8 * (k + 1) ^ 8 := by ring
    have hk1 : 1 ≤ k + 1 := by omega
    have hpow2 : (k + 1) ^ 2 ≤ (k + 1) ^ 8 := Nat.pow_le_pow_right hk1 (by omega)
    have hpow7 : (k + 1) ^ 7 ≤ (k + 1) ^ 8 := Nat.pow_le_pow_right hk1 (by omega)
    nlinarith
  · -- C.depth I ≤ 64 * (Nat.log2 (k + 1) + 1) ^ 2
    have hfinal_ne : finalWs ≠ [] := by
      intro h; have := congrArg List.length h; simp [finalWs, Finset.length_toList] at this
    rw [if_neg hfinal_ne] at hout_dep
    have hfold_le : finalWs.foldr (fun w acc => max (PEqualNP.Outside.L_pcx_614.depthW I (gs0 ++ ex1) w) acc) 0 ≤
        2 + r * (Nat.log2 N_mat + 2) := by
      have hgen : ∀ l : List ℕ, (∀ w ∈ l, PEqualNP.Outside.L_pcx_614.depthW I (gs0 ++ ex1) w ≤ 2 + r * (Nat.log2 N_mat + 2)) →
          l.foldr (fun w acc => max (PEqualNP.Outside.L_pcx_614.depthW I (gs0 ++ ex1) w) acc) 0 ≤ 2 + r * (Nat.log2 N_mat + 2) := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t iht => exact max_le (hl a (by simp)) (iht (fun w hw => hl w (by simp [hw])))
      apply hgen finalWs
      intro w hw; simp only [finalWs, List.mem_map] at hw
      obtain ⟨p, _, rfl⟩ := hw; exact hM1_dep _ _
    have hfinal_len : finalWs.length = (k + 1) * (k + 1) := by simp [finalWs, Finset.length_toList]
    have hlog_f : (if finalWs.length ≤ 1 then 0 else Nat.log2 (finalWs.length - 1) + 1) ≤ Nat.log2 N_mat + 1 := by
      split_ifs
      · omega
      · have hle_n : finalWs.length - 1 ≤ N_mat := by
          rw [hfinal_len, hN_card]
          exact le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_left _ (by omega))
        have := PEqualNP.Outside.L_pcx_614.log2_mono hle_n
        omega
    have hdep_C : C.depth I = PEqualNP.Outside.L_pcx_614.depthW I ((gs0 ++ ex1) ++ ex2) outW := rfl
    rw [hdep_C]
    have hrdef : r = Nat.log2 N_mat + 1 := rfl
    nlinarith
  · -- Correctness: C.wires (xOf P Q) .getD C.output false = true ↔ ∃ m, walk P Q m
    intro P Q
    have hfinal_ne : finalWs ≠ [] := by
      intro h; have := congrArg List.length h; simp [finalWs, Finset.length_toList] at this
    have hev : (C.wires (xOf P Q)).getD C.output false =
        finalWs.all (fun w => PEqualNP.Outside.L_pcx_614.evalW (xOf P Q) (gs0 ++ ex1) w) := by
      have h1 := hout_eval (xOf P Q) (hxlen P Q)
      rw [if_neg hfinal_ne] at h1
      exact h1
    rw [hev]
    have hall_iff : (finalWs.all (fun w => PEqualNP.Outside.L_pcx_614.evalW (xOf P Q) (gs0 ++ ex1) w) = true) ↔
        ∀ i j : Fin (k + 1),
          PEqualNP.Outside.L_pcx_614.matPow (PEqualNP.Outside.L_pcx_614.initMat (okFn P Q) d) r
            (i, ⟨0, by omega⟩) (j, ⟨4 * k + 1, by omega⟩) = true := by
      simp only [finalWs, List.all_map, List.all_eq_true, Function.comp_apply, Finset.mem_toList, Finset.mem_univ, forall_true_left]
      constructor
      · intro h i j
        have h1 := h (i, j)
        rw [hM1_eval (xOf P Q) (hxlen P Q)] at h1
        have hcongr : (fun a b => PEqualNP.Outside.L_pcx_614.evalW (xOf P Q) gs0 (M0 a b)) =
            PEqualNP.Outside.L_pcx_614.initMat (okFn P Q) d := by
          funext a b; exact hM0_eval P Q a b
        rwa [hcongr] at h1
      · intro h p
        rw [hM1_eval (xOf P Q) (hxlen P Q)]
        have hcongr : (fun a b => PEqualNP.Outside.L_pcx_614.evalW (xOf P Q) gs0 (M0 a b)) =
            PEqualNP.Outside.L_pcx_614.initMat (okFn P Q) d := by
          funext a b; exact hM0_eval P Q a b
        rw [hcongr]; exact h p.1 p.2
    rw [hall_iff, PEqualNP.Outside.L_pcx_614.dualReach_iff_feasible (okFn P Q) d r (le_of_lt Nat.lt_log2_self)]
    rw [(hd P Q).1]
    constructor
    · rintro ⟨h, hok, hdiff⟩
      refine ⟨fun i => ((h i).val : ℤ) - (2 * k : ℕ), ?_, ?_, ?_, ?_⟩
      · have h0 := hok 0
        simp only [okFn, Fin.cases_zero, decide_eq_true_eq] at h0
        dsimp only; omega
      · intro i; dsimp only; rw [abs_le]; have := (h i).isLt; omega
      · intro i j; dsimp only; have := hdiff i j; omega
      · intro j
        have hj := hok j.succ
        simp only [okFn, Fin.cases_succ, Bool.and_eq_true, decide_eq_true_eq] at hj
        dsimp only
        refine ⟨hj.1, fun t ht1 ht2 => ?_⟩
        have hbounds : -(2 * k : ℕ) ≤ t ∧ t ≤ (2 * k : ℕ) := by
          have := (h j.succ).isLt; omega
        let tfin : Fin (4 * k + 1) := ⟨(t + (2 * k : ℕ)).toNat, by omega⟩
        have htval : (tfin.val : ℤ) - (2 * k : ℕ) = t := by simp [tfin]; omega
        have hres := hj.2 tfin (by rw [htval]; exact ht1) (by rw [htval]; exact ht2)
        rwa [htval] at hres
    · rintro ⟨h, hh0, hhabs, hhdiff, hPQ⟩
      let hf : Fin (k + 1) → Fin (4 * k + 1) := fun i =>
        ⟨(h i + (2 * k : ℕ)).toNat, by have := abs_le.mp (hhabs i); omega⟩
      have hfv : ∀ i, ((hf i).val : ℤ) = h i + (2 * k : ℕ) := fun i => by
        have := abs_le.mp (hhabs i); simp [hf]; omega
      refine ⟨hf, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero =>
          simp only [okFn, Fin.cases_zero, decide_eq_true_eq]
          have := hfv 0; omega
        | succ j =>
          simp only [okFn, Fin.cases_succ, Bool.and_eq_true, decide_eq_true_eq]
          have hj := hfv j.succ
          have hsub : ((hf j.succ).val : ℤ) - (2 * k : ℕ) = h j.succ := by omega
          rw [hsub]
          exact ⟨(hPQ j).1, fun t ht1 ht2 => (hPQ j).2 _ ht1 ht2⟩
      · intro i j
        have := hfv i; have := hfv j; have := hhdiff i j; omega



