import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_625

def col {V : Type*} (f : V → Fin 3) (v : V) (h : ℤ) : Fin 3 :=
  Fin.ofNat 3 (((((f v).val : ℤ) + 2 * h) % 3).toNat)

lemma col_val {V : Type*} (f : V → Fin 3) (v : V) (h : ℤ) :
    ((col f v h).val : ℤ) = (((f v).val : ℤ) + 2 * h) % 3 := by
  unfold col
  have h1 : 0 ≤ (((f v).val : ℤ) + 2 * h) % 3 := Int.emod_nonneg _ (by omega)
  have h2 : (((f v).val : ℤ) + 2 * h) % 3 < 3 := Int.emod_lt_of_pos _ (by omega)
  simp only [Fin.val_ofNat]
  omega

lemma col_zero {V : Type*} (f : V → Fin 3) (v : V) : col f v 0 = f v := by
  ext
  have h := col_val f v 0
  have hv : (f v).val < 3 := (f v).isLt
  omega

lemma col_add_mul_three {V : Type*} (f : V → Fin 3) (v : V) (h t : ℤ) :
    col f v (h + 3 * t) = col f v h := by
  ext
  have h1 := col_val f v (h + 3 * t)
  have h2 := col_val f v h
  have hmod : (((f v).val : ℤ) + 2 * (h + 3 * t)) % 3 = (((f v).val : ℤ) + 2 * h) % 3 := by
    have : ((f v).val : ℤ) + 2 * (h + 3 * t) = ((f v).val : ℤ) + 2 * h + 3 * (2 * t) := by ring
    rw [this, Int.add_mul_emod_self_left]
  omega

lemma col_ne_of_zeroEdge {V : Type*} (f : V → Fin 3) {u v : V}
    (hf : (f v).val = ((f u).val + 1) % 3) {hu hv : ℤ}
    (h1 : hv ≤ hu) (h2 : hu ≤ hv + 1) : col f u hu ≠ col f v hv := by
  intro heq
  have hu' := col_val f u hu
  have hv' := col_val f v hv
  rw [heq] at hu'
  omega

lemma col_step_exists {V : Type*} (f : V → Fin 3) (v : V) (h : ℤ) (c : Fin 3)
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

lemma col_ne_step {V : Type*} (f : V → Fin 3) (v : V) (h d : ℤ) (hd : d = 1 ∨ d = -1) :
    col f v h ≠ col f v (h + d) := by
  intro heq
  have h0 := col_val f v h
  have h1 := col_val f v (h + d)
  rw [heq] at h0
  rcases hd with rfl | rfl <;> omega

lemma edge_zero_of_ne {V : Type*} (f : V → Fin 3) {u v : V} (hne : f u ≠ f v) :
    ((f v).val = ((f u).val + 1) % 3) ∨ ((f u).val = ((f v).val + 1) % 3) := by
  have hu : (f u).val < 3 := (f u).isLt
  have hv : (f v).val < 3 := (f v).isLt
  have hne' : (f u).val ≠ (f v).val := fun h => hne (Fin.ext h)
  omega

def zeroEdge {V : Type*} (E : V → V → Prop) (f : V → Fin 3) (u v : V) : Prop :=
  E u v ∧ (f v).val = ((f u).val + 1) % 3

inductive ZeroPath {V : Type*} (E : V → V → Prop) (f : V → Fin 3) : V → V → Prop
  | single {u v : V} : zeroEdge E f u v → ZeroPath E f u v
  | step {u v w : V} : zeroEdge E f u v → ZeroPath E f v w → ZeroPath E f u w

lemma ZeroPath.trans {V : Type*} {E : V → V → Prop} {f : V → Fin 3}
    {u v w : V} (h1 : ZeroPath E f u v) (h2 : ZeroPath E f v w) : ZeroPath E f u w := by
  induction h1 with
  | single he => exact ZeroPath.step he h2
  | step he _ ih => exact ZeroPath.step he (ih h2)

def onZeroCycle {V : Type*} (E : V → V → Prop) (f : V → Fin 3) (v : V) : Prop :=
  ZeroPath E f v v

lemma zeroPath_potential_le {V : Type*} {E : V → V → Prop} {f : V → Fin 3}
    {H : V → ℤ} (hH : ∀ u v, zeroEdge E f u v → H v ≤ H u)
    {u v : V} (hp : ZeroPath E f u v) : H v ≤ H u := by
  induction hp with
  | single he => exact hH _ _ he
  | step he _ ih => exact le_trans ih (hH _ _ he)

lemma zeroCycle_const {V : Type*} {E : V → V → Prop} {f : V → Fin 3}
    {m : ℕ} (H : ℕ → V → ℤ) (hH0 : ∀ v, H 0 v = 0)
    (hstep : ∀ t ≤ m, ∀ u v, zeroEdge E f u v → H t v ≤ H t u)
    (hsingle : ∀ t < m, ∃ v, ∀ u, u ≠ v → H (t + 1) u = H t u)
    (hirr : ∀ v, ¬ E v v)
    (v : V) (hcyc : onZeroCycle E f v) :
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

def liftWalk {V : Type*} (f0 : V → Fin 3) (g : ℕ → V → Fin 3) : ℕ → V → ℤ
  | 0, _ => 0
  | s + 1, v =>
    let prev := liftWalk f0 g s v
    if col f0 v prev = g (s + 1) v then prev
    else if col f0 v (prev + 1) = g (s + 1) v then prev + 1
    else prev - 1

lemma exists_zero_source {V : Type*} [Fintype V] [DecidableEq V]
    {E : V → V → Prop} {f : V → Fin 3}
    (S : Finset V) (hSne : S.Nonempty)
    (hnocyc : ∀ v ∈ S, ¬ onZeroCycle E f v) :
    ∃ v ∈ S, ∀ u ∈ S, ¬ zeroEdge E f u v := by
  by_contra h
  push Not at h
  choose prev hprevS hpreve using h
  obtain ⟨v0, hv0⟩ := hSne
  let seq : ℕ → V := fun t => Nat.rec v0 (fun _ acc => if hacc : acc ∈ S then prev acc hacc else v0) t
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
  have hcard : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by simp
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (Fintype.card V + 1) => seq t.val) hcard
  have hlt : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hij)
  rcases hlt with h1 | h1
  · have hp := hpath i.val j.val h1
    rw [← heq] at hp
    exact hnocyc (seq i.val) (hseqS i.val) hp
  · have hp := hpath j.val i.val h1
    rw [heq] at hp
    exact hnocyc (seq j.val) (hseqS j.val) hp

lemma exists_zero_sink {V : Type*} [Fintype V] [DecidableEq V]
    {E : V → V → Prop} {f : V → Fin 3}
    (S : Finset V) (hSne : S.Nonempty)
    (hnocyc : ∀ v ∈ S, ¬ onZeroCycle E f v) :
    ∃ v ∈ S, ∀ u ∈ S, ¬ zeroEdge E f v u := by
  by_contra h
  push Not at h
  choose nxt hnxtS hnxte using h
  obtain ⟨v0, hv0⟩ := hSne
  let seq : ℕ → V := fun t => Nat.rec v0 (fun _ acc => if hacc : acc ∈ S then nxt acc hacc else v0) t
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
  have hcard : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by simp
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (Fintype.card V + 1) => seq t.val) hcard
  have hlt : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hij)
  rcases hlt with h1 | h1
  · have hp := hpath i.val j.val h1
    rw [heq] at hp
    exact hnocyc (seq j.val) (hseqS j.val) hp
  · have hp := hpath j.val i.val h1
    rw [← heq] at hp
    exact hnocyc (seq i.val) (hseqS i.val) hp

lemma walk_up {V : Type*} [Fintype V] [DecidableEq V]
    {E : V → V → Prop} {f : V → Fin 3} (M : ℕ) :
    ∀ (H_cur H_goal : V → ℤ),
      (∀ v, H_cur v ≤ H_goal v) →
      (∑ v : V, (H_goal v - H_cur v).toNat) = M →
      (∀ u v, zeroEdge E f u v → H_cur v ≤ H_cur u ∧ H_cur u ≤ H_cur v + 1) →
      (∀ u v, zeroEdge E f u v → H_goal v ≤ H_goal u ∧ H_goal u ≤ H_goal v + 1) →
      (∀ v, onZeroCycle E f v → H_cur v = H_goal v) →
      ∃ seq : ℕ → V → ℤ,
        seq 0 = H_cur ∧ seq M = H_goal ∧
        (∀ t ≤ M, (∀ u v, zeroEdge E f u v → seq t v ≤ seq t u ∧ seq t u ≤ seq t v + 1) ∧
          ∀ v, H_cur v ≤ seq t v ∧ seq t v ≤ H_goal v) ∧
        (∀ t < M, ∃ v, seq (t + 1) v = seq t v + 1 ∧ ∀ u, u ≠ v → seq (t + 1) u = seq t u) := by
  induction M with
  | zero =>
    intro H_cur H_goal hle hsum hcur _ _
    have heq : H_cur = H_goal := by
      funext v
      have h0 : (H_goal v - H_cur v).toNat = 0 := Finset.sum_eq_zero_iff.mp hsum v (Finset.mem_univ v)
      have := hle v
      omega
    subst heq
    exact ⟨fun _ => H_cur, rfl, rfl, fun _ _ => ⟨hcur, fun v => ⟨le_rfl, le_rfl⟩⟩, fun t ht => by omega⟩
  | succ M ih =>
    intro H_cur H_goal hle hsum hcur hgoal hcyc
    classical
    let U : Finset V := Finset.univ.filter (fun v => H_cur v < H_goal v)
    have hUne : U.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : ∑ v : V, (H_goal v - H_cur v).toNat = 0 := by
        apply Finset.sum_eq_zero
        intro v _
        have hnot : v ∉ U := by rw [hemp]; simp
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        have := hle v
        omega
      omega
    obtain ⟨v_min, hv_minU, hv_min⟩ := U.exists_min_image H_cur hUne
    let S : Finset V := U.filter (fun v => H_cur v = H_cur v_min)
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
    let H_next : V → ℤ := Function.update H_cur v0 (H_cur v0 + 1)
    have hle' : ∀ v, H_next v ≤ H_goal v := by
      intro v
      by_cases h : v = v0
      · subst h; simp only [H_next, Function.update_self]; omega
      · simp only [H_next, Function.update_of_ne h]; exact hle v
    have hsum' : ∑ v : V, (H_goal v - H_next v).toNat = M := by
      have hdiff : (∑ v : V, (H_goal v - H_next v).toNat) + 1 = ∑ v : V, (H_goal v - H_cur v).toNat := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0)]
        have hrest : ∑ x ∈ Finset.univ.erase v0, (H_goal x - H_next x).toNat =
            ∑ x ∈ Finset.univ.erase v0, (H_goal x - H_cur x).toNat := by
          apply Finset.sum_congr rfl
          intro x hx
          have hne : x ≠ v0 := (Finset.mem_erase.mp hx).1
          simp [H_next, hne]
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
            push Not at hgt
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
            push Not at hgt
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
    let seq : ℕ → V → ℤ := fun t => match t with | 0 => H_cur | t + 1 => seq' t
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

lemma walk_down {V : Type*} [Fintype V] [DecidableEq V]
    {E : V → V → Prop} {f : V → Fin 3} (M : ℕ) :
    ∀ (H_cur H_goal : V → ℤ),
      (∀ v, H_goal v ≤ H_cur v) →
      (∑ v : V, (H_cur v - H_goal v).toNat) = M →
      (∀ u v, zeroEdge E f u v → H_cur v ≤ H_cur u ∧ H_cur u ≤ H_cur v + 1) →
      (∀ u v, zeroEdge E f u v → H_goal v ≤ H_goal u ∧ H_goal u ≤ H_goal v + 1) →
      (∀ v, onZeroCycle E f v → H_cur v = H_goal v) →
      ∃ seq : ℕ → V → ℤ,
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
    let D : Finset V := Finset.univ.filter (fun v => H_goal v < H_cur v)
    have hDne : D.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : ∑ v : V, (H_cur v - H_goal v).toNat = 0 := by
        apply Finset.sum_eq_zero
        intro v _
        have hnot : v ∉ D := by rw [hemp]; simp
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        have := hle v
        omega
      omega
    obtain ⟨v_max, hv_maxD, hv_max⟩ := D.exists_max_image H_cur hDne
    let S : Finset V := D.filter (fun v => H_cur v = H_cur v_max)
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
    let H_next : V → ℤ := Function.update H_cur v0 (H_cur v0 - 1)
    have hle' : ∀ v, H_goal v ≤ H_next v := by
      intro v
      by_cases h : v = v0
      · subst h; simp only [H_next, Function.update_self]; omega
      · simp only [H_next, Function.update_of_ne h]; exact hle v
    have hsum' : ∑ v : V, (H_next v - H_goal v).toNat = M := by
      have hdiff : (∑ v : V, (H_next v - H_goal v).toNat) + 1 = ∑ v : V, (H_cur v - H_goal v).toNat := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0)]
        have hrest : ∑ x ∈ Finset.univ.erase v0, (H_next x - H_goal x).toNat =
            ∑ x ∈ Finset.univ.erase v0, (H_cur x - H_goal x).toNat := by
          apply Finset.sum_congr rfl
          intro x hx
          have hne : x ≠ v0 := (Finset.mem_erase.mp hx).1
          simp [H_next, hne]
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
            push Not at hgt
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
            push Not at hgt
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
    let seq : ℕ → V → ℤ := fun t => match t with | 0 => H_cur | t + 1 => seq' t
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

lemma monotone_walk_of_delta {V : Type*} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) (hsym : ∀ u v, E u v ↔ E v u)
    (f0 : V → Fin 3) (hpf0 : ∀ u v, E u v → f0 u ≠ f0 v)
    (Δ : V → ℤ)
    (hΔedge : ∀ u v, zeroEdge E f0 u v → Δ v ≤ Δ u ∧ Δ u ≤ Δ v + 1)
    (hΔcyc : ∀ v, onZeroCycle E f0 v → Δ v = 0) :
    ∃ g : ℕ → V → Fin 3,
      g 0 = f0 ∧
      (∀ v, g (∑ w : V, (Δ w).natAbs) v = col f0 v (Δ v)) ∧
      (∀ h ≤ ∑ w : V, (Δ w).natAbs, ∀ u v, E u v → g h u ≠ g h v) ∧
      (∀ h < ∑ w : V, (Δ w).natAbs, ∃ v, g h v ≠ g (h + 1) v ∧ ∀ u, u ≠ v → g h u = g (h + 1) u) := by
  let H_mid : V → ℤ := fun v => max 0 (Δ v)
  have hHmid_edge : ∀ u v, zeroEdge E f0 u v → H_mid v ≤ H_mid u ∧ H_mid u ≤ H_mid v + 1 := by
    intro u v he
    have := hΔedge u v he
    simp only [H_mid]; omega
  let M1 : ℕ := ∑ v : V, (H_mid v - 0).toNat
  let M2 : ℕ := ∑ v : V, (H_mid v - Δ v).toNat
  have hMsum : M1 + M2 = ∑ v : V, (Δ v).natAbs := by
    simp only [M1, M2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    simp only [H_mid]; omega
  obtain ⟨seq1, hseq1_0, hseq1_M, hseq1_inv, hseq1_step⟩ :=
    walk_up M1 (fun _ => 0) H_mid (fun v => le_max_left 0 (Δ v)) rfl
      (fun _ _ _ => ⟨le_rfl, by omega⟩) hHmid_edge
      (fun v hc => by simp only [H_mid, hΔcyc v hc, max_self])
  obtain ⟨seq2, hseq2_0, hseq2_M, hseq2_inv, hseq2_step⟩ :=
    walk_down M2 H_mid Δ (fun v => le_max_right 0 (Δ v)) rfl
      hHmid_edge hΔedge
      (fun v hc => by simp only [H_mid, hΔcyc v hc, max_self])
  let seq : ℕ → V → ℤ := fun t => if t ≤ M1 then seq1 t else seq2 (t - M1)
  refine ⟨fun t v => col f0 v (seq t v), ?_, ?_, ?_, ?_⟩
  · funext v
    simp only [seq, Nat.zero_le, ite_true, hseq1_0, col_zero]
  · intro v
    have hseq_end : seq (M1 + M2) = Δ := by
      simp only [seq]
      split_ifs with h1
      · have hM2 : M2 = 0 := by omega
        rw [hM2, Nat.add_zero, hseq1_M, ← hseq2_0, ← hM2, hseq2_M]
      · rw [Nat.add_sub_cancel_left, hseq2_M]
    dsimp only
    rw [← hMsum, hseq_end]
  · intro t ht u v huv
    have hedge_t : ∀ a b, zeroEdge E f0 a b → seq t b ≤ seq t a ∧ seq t a ≤ seq t b + 1 := by
      intro a b he
      simp only [seq]
      split_ifs with h1
      · exact (hseq1_inv t h1).1 a b he
      · exact (hseq2_inv (t - M1) (by omega)).1 a b he
    rcases edge_zero_of_ne f0 (hpf0 u v huv) with hfv | hfu
    · have h1 := hedge_t u v ⟨huv, hfv⟩
      exact col_ne_of_zeroEdge f0 hfv h1.1 h1.2
    · have h1 := hedge_t v u ⟨(hsym u v).mp huv, hfu⟩
      exact (col_ne_of_zeroEdge f0 hfu h1.1 h1.2).symm
  · intro t ht
    rw [← hMsum] at ht
    by_cases h1 : t < M1
    · obtain ⟨v, hv1, hv2⟩ := hseq1_step t h1
      refine ⟨v, ?_, ?_⟩
      · dsimp only
        simp only [seq, Nat.le_of_lt h1, ite_true, Nat.succ_le_of_lt h1, hv1]
        exact col_ne_step f0 v (seq1 t v) 1 (Or.inl rfl)
      · intro u hu
        dsimp only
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
        exact col_ne_step f0 v (seq2 (t - M1) v) (-1) (Or.inr rfl)
      · intro u hu
        dsimp only
        rw [hseq_t, hseq_t1, hv2 u hu]

lemma walk_lift_props {V : Type*} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) (hirr : ∀ v, ¬ E v v)
    (t : ℕ) (g : ℕ → V → Fin 3)
    (hprop : ∀ h ≤ t, ∀ u v, E u v → g h u ≠ g h v)
    (hstep : ∀ h < t, ∃ v, g h v ≠ g (h + 1) v ∧ ∀ u, u ≠ v → g h u = g (h + 1) u) :
    let Δ := liftWalk (g 0) g t
    (∀ v, col (g 0) v (Δ v) = g t v) ∧
    (∀ u v, zeroEdge E (g 0) u v → Δ v ≤ Δ u ∧ Δ u ≤ Δ v + 1) ∧
    (∀ v, onZeroCycle E (g 0) v → Δ v = 0) ∧
    (∑ v : V, (Δ v).natAbs ≤ t) := by
  let H := liftWalk (g 0) g
  have hHcol : ∀ s ≤ t, ∀ v, col (g 0) v (H s v) = g s v := by
    intro s hs
    induction s with
    | zero => intro v; simp only [H, liftWalk, col_zero]
    | succ s ih =>
      intro v
      have ihv := ih (Nat.le_of_succ_le hs) v
      simp only [H, liftWalk]
      split_ifs with h1 h2
      · exact h1
      · exact h2
      · obtain ⟨d, hd, hcd⟩ := col_step_exists (g 0) v (H s v) (g (s + 1) v) h1
        rcases hd with rfl | rfl
        · exact False.elim (h2 hcd)
        · simpa [sub_eq_add_neg] using hcd
  have hHstep1 : ∀ s < t, ∀ v, |H (s + 1) v - H s v| ≤ 1 := by
    intro s _ v
    simp only [H, liftWalk]
    split_ifs <;> rw [abs_le] <;> omega
  have hHsingle : ∀ s < t, ∃ v, ∀ u, u ≠ v → H (s + 1) u = H s u := by
    intro s hs
    obtain ⟨v, _, hv⟩ := hstep s hs
    refine ⟨v, fun u hu => ?_⟩
    have h1 : col (g 0) u (H s u) = g (s + 1) u := by
      rw [hHcol s (Nat.le_of_lt hs) u, hv u hu]
    simp only [H, liftWalk, h1, ite_true]
  have hHedge : ∀ s ≤ t, ∀ u v, zeroEdge E (g 0) u v → H s v ≤ H s u ∧ H s u ≤ H s v + 1 := by
    intro s hs
    induction s with
    | zero => intro u v _; simp only [H, liftWalk]; omega
    | succ s ih =>
      intro u v he
      have hs' : s < t := Nat.lt_of_succ_le hs
      have hprev := ih (Nat.le_of_lt hs') u v he
      have hne : g (s + 1) u ≠ g (s + 1) v := hprop (s + 1) hs u v he.1
      rw [← hHcol (s + 1) hs u, ← hHcol (s + 1) hs v] at hne
      have hu1 := abs_le.mp (hHstep1 s hs' u)
      have hv1 := abs_le.mp (hHstep1 s hs' v)
      obtain ⟨w, hw⟩ := hHsingle s hs'
      have hor : H (s + 1) u = H s u ∨ H (s + 1) v = H s v := by
        by_cases huw : u = w
        · subst huw
          have hvw : v ≠ u := fun h => hirr u (h ▸ he.1)
          exact Or.inr (hw v hvw)
        · exact Or.inl (hw u huw)
      have hmod_ne : (((g 0 u).val : ℤ) + 2 * H (s + 1) u) % 3 ≠ (((g 0 v).val : ℤ) + 2 * H (s + 1) v) % 3 := by
        intro hmod
        apply hne
        ext
        have hcu := col_val (g 0) u (H (s + 1) u)
        have hcv := col_val (g 0) v (H (s + 1) v)
        omega
      have hfv := he.2
      rcases hor with h | h <;> omega
  have hHcyc : ∀ v, onZeroCycle E (g 0) v → H t v = 0 := by
    intro v hc
    exact zeroCycle_const H (fun _ => rfl) (fun s hs u w he => (hHedge s hs u w he).1) hHsingle hirr v hc t le_rfl
  have hHsum : ∀ s ≤ t, ∑ v : V, (H s v).natAbs ≤ s := by
    intro s hs
    induction s with
    | zero => simp [H, liftWalk]
    | succ s ih =>
      have hs' : s < t := Nat.lt_of_succ_le hs
      obtain ⟨w, hw⟩ := hHsingle s hs'
      have hw1 := abs_le.mp (hHstep1 s hs' w)
      have hstep_sum : ∑ v : V, (H (s + 1) v).natAbs ≤ (∑ v : V, (H s v).natAbs) + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
        have hrest : ∑ x ∈ Finset.univ.erase w, (H (s + 1) x).natAbs =
            ∑ x ∈ Finset.univ.erase w, (H s x).natAbs := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [hw x (Finset.mem_erase.mp hx).1]
        rw [hrest]
        omega
      have := ih (Nat.le_of_lt hs')
      omega
  exact ⟨hHcol t le_rfl, hHedge t le_rfl, hHcyc, hHsum t le_rfl⟩

-- Slack definitions for a connected rooted graph (G, o, H) with |H u - H v| = 1 on edges
noncomputable def gDist {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : ℕ :=
  G.dist u v

lemma walk_height_parity_and_bound {n : ℕ} {G : SimpleGraph (Fin n)} {H : Fin n → ℤ}
    (hH : ∀ u v, G.Adj u v → |H u - H v| = 1)
    {u v : Fin n} (p : G.Walk u v) :
    |H v - H u| ≤ (p.length : ℤ) ∧ (H v - H u) % 2 = (p.length : ℤ) % 2 := by
  induction p with
  | nil => simp
  | cons hadj _ ih =>
    have h1 := hH _ _ hadj
    rw [abs_eq (by omega)] at h1
    rw [abs_le] at ih ⊢
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    rcases h1 with h | h <;> omega

lemma dist_height_props {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (o : Fin n) {H : Fin n → ℤ} (hHo : H o = 0)
    (hH : ∀ u v, G.Adj u v → |H u - H v| = 1) (v : Fin n) :
    |H v| ≤ (G.dist o v : ℤ) ∧ (H v) % 2 = (G.dist o v : ℤ) % 2 ∧ G.dist o v < n := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist o v
  have h1 := walk_height_parity_and_bound hH p
  rw [hHo, sub_zero, hp] at h1
  refine ⟨h1.1, h1.2, ?_⟩
  have hpath := p.toPath
  have hle : G.dist o v ≤ hpath.val.length := by
    exact SimpleGraph.dist_le hpath.val
  have hlt : hpath.val.length < Fintype.card (Fin n) := SimpleGraph.Walk.IsPath.length_lt hpath.prop
  rw [Fintype.card_fin] at hlt
  omega

noncomputable def upSlack {n : ℕ} (G : SimpleGraph (Fin n)) (o : Fin n) (H : Fin n → ℤ) (v : Fin n) : ℕ :=
  (((G.dist o v : ℤ) + H v) / 2).toNat

noncomputable def downSlack {n : ℕ} (G : SimpleGraph (Fin n)) (o : Fin n) (H : Fin n → ℤ) (v : Fin n) : ℕ :=
  (((G.dist o v : ℤ) - H v) / 2).toNat

lemma upSlack_self {n : ℕ} (G : SimpleGraph (Fin n)) (o : Fin n) (H : Fin n → ℤ) (hHo : H o = 0) :
    upSlack G o H o = 0 := by
  simp [upSlack, hHo]

lemma downSlack_self {n : ℕ} (G : SimpleGraph (Fin n)) (o : Fin n) (H : Fin n → ℤ) (hHo : H o = 0) :
    downSlack G o H o = 0 := by
  simp [downSlack, hHo]

lemma upSlack_lt_n {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (o : Fin n) {H : Fin n → ℤ} (hHo : H o = 0)
    (hH : ∀ u v, G.Adj u v → |H u - H v| = 1) (v : Fin n) :
    upSlack G o H v < n := by
  have hd := dist_height_props hconn o hHo hH v
  have habs := abs_le.mp hd.1
  unfold upSlack
  omega

lemma downSlack_lt_n {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (o : Fin n) {H : Fin n → ℤ} (hHo : H o = 0)
    (hH : ∀ u v, G.Adj u v → |H u - H v| = 1) (v : Fin n) :
    downSlack G o H v < n := by
  have hd := dist_height_props hconn o hHo hH v
  have habs := abs_le.mp hd.1
  unfold downSlack
  omega

lemma upSlack_adj {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (o : Fin n) {H : Fin n → ℤ} (hHo : H o = 0)
    (hH : ∀ u v, G.Adj u v → |H u - H v| = 1)
    {u v : Fin n} (hadj : G.Adj u v) (huv : H v = H u + 1) :
    upSlack G o H u ≤ upSlack G o H v ∧ upSlack G o H v ≤ upSlack G o H u + 1 := by
  have hdu := dist_height_props hconn o hHo hH u
  have hdv := dist_height_props hconn o hHo hH v
  have htri1 : G.dist o v ≤ G.dist o u + 1 := by
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist o u
    have hle := G.dist_le (p.append (SimpleGraph.Walk.cons hadj .nil))
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle
    omega
  have htri2 : G.dist o u ≤ G.dist o v + 1 := by
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist o v
    have hle := G.dist_le (p.append (SimpleGraph.Walk.cons hadj.symm .nil))
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle
    omega
  unfold upSlack
  omega

lemma downSlack_adj {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (o : Fin n) {H : Fin n → ℤ} (hHo : H o = 0)
    (hH : ∀ u v, G.Adj u v → |H u - H v| = 1)
    {u v : Fin n} (hadj : G.Adj u v) (huv : H v = H u + 1) :
    downSlack G o H v ≤ downSlack G o H u ∧ downSlack G o H u ≤ downSlack G o H v + 1 := by
  have hdu := dist_height_props hconn o hHo hH u
  have hdv := dist_height_props hconn o hHo hH v
  have htri1 : G.dist o v ≤ G.dist o u + 1 := by
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist o u
    have hle := G.dist_le (p.append (SimpleGraph.Walk.cons hadj .nil))
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle
    omega
  have htri2 : G.dist o u ≤ G.dist o v + 1 := by
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist o v
    have hle := G.dist_le (p.append (SimpleGraph.Walk.cons hadj.symm .nil))
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle
    omega
  unfold downSlack
  omega

lemma delta_lower_upSlack {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (o : Fin n) {H : Fin n → ℤ} (hHo : H o = 0)
    (hH : ∀ u v, G.Adj u v → |H u - H v| = 1)
    {Δ : Fin n → ℤ}
    (hΔ : ∀ u v, G.Adj u v → H v = H u + 1 → Δ v ≤ Δ u ∧ Δ u ≤ Δ v + 1)
    (v : Fin n) :
    Δ o - (upSlack G o H v : ℤ) ≤ Δ v ∧ Δ v ≤ Δ o + (downSlack G o H v : ℤ) := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist o v
  have hwalk : ∀ {a b : Fin n} (q : G.Walk a b),
      2 * (Δ a - Δ b) ≤ (q.length : ℤ) + (H b - H a) ∧
      2 * (Δ b - Δ a) ≤ (q.length : ℤ) - (H b - H a) := by
    intro a b q
    induction q with
    | nil => simp
    | cons hadj _ ih =>
      have h1 := hH _ _ hadj
      rw [abs_eq (by omega)] at h1
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      rcases h1 with h | h
      · have hd := hΔ _ _ hadj.symm (by omega)
        omega
      · have hd := hΔ _ _ hadj (by omega)
        omega
  have hw := hwalk p
  rw [hHo, sub_zero, hp] at hw
  have hdv := dist_height_props hconn o hHo hH v
  have habs := abs_le.mp hdv.1
  unfold upSlack downSlack
  omega

lemma host_no_zeroCycle {n : ℕ} {G : SimpleGraph (Fin n)} {H : Fin n → ℤ}
    (hH : ∀ u v, G.Adj u v → |H u - H v| = 1)
    (f0 : Fin n → Fin 3) (hf0 : ∀ v, f0 v = Fin.ofNat 3 (((H v) % 3).toNat))
    {u v : Fin n} (hp : ZeroPath G.Adj f0 u v) : H u < H v := by
  induction hp with
  | @single a b he =>
    have h1 := hH a b he.1
    rw [abs_eq (by omega)] at h1
    have ha : ((f0 a).val : ℤ) = (H a) % 3 := by
      rw [hf0]; simp only [Fin.val_ofNat]
      have := Int.emod_nonneg (H a) (by omega : (3 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos (H a) (by omega : (0 : ℤ) < 3)
      omega
    have hb : ((f0 b).val : ℤ) = (H b) % 3 := by
      rw [hf0]; simp only [Fin.val_ofNat]
      have := Int.emod_nonneg (H b) (by omega : (3 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos (H b) (by omega : (0 : ℤ) < 3)
      omega
    have he2 := he.2
    rcases h1 with h | h <;> omega
  | @step a b c he _ ih =>
    have h1 := hH a b he.1
    rw [abs_eq (by omega)] at h1
    have ha : ((f0 a).val : ℤ) = (H a) % 3 := by
      rw [hf0]; simp only [Fin.val_ofNat]
      have := Int.emod_nonneg (H a) (by omega : (3 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos (H a) (by omega : (0 : ℤ) < 3)
      omega
    have hb : ((f0 b).val : ℤ) = (H b) % 3 := by
      rw [hf0]; simp only [Fin.val_ofNat]
      have := Int.emod_nonneg (H b) (by omega : (3 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos (H b) (by omega : (0 : ℤ) < 3)
      omega
    have he2 := he.2
    rcases h1 with h | h <;> omega

def gluedAdj {n m : ℕ} (G : SimpleGraph (Fin n)) (o : Fin n)
    (edge : Option (Fin m) → Option (Fin m) → Prop)
    (x y : Sum (Fin n) (Fin m)) : Prop :=
  (∃ u v : Fin n, x = .inl u ∧ y = .inl v ∧ G.Adj u v) ∨
  (∃ i j : Option (Fin m), x = i.elim (.inl o) Sum.inr ∧ y = j.elim (.inl o) Sum.inr ∧ edge i j)

lemma gluedAdj_symm {n m : ℕ} (G : SimpleGraph (Fin n)) (o : Fin n)
    (edge : Option (Fin m) → Option (Fin m) → Prop)
    (hsym : ∀ i j, edge i j ↔ edge j i) (x y : Sum (Fin n) (Fin m)) :
    gluedAdj G o edge x y ↔ gluedAdj G o edge y x := by
  constructor <;> rintro (⟨u, v, rfl, rfl, h⟩ | ⟨i, j, rfl, rfl, h⟩)
  · exact Or.inl ⟨v, u, rfl, rfl, h.symm⟩
  · exact Or.inr ⟨j, i, rfl, rfl, (hsym i j).mp h⟩
  · exact Or.inl ⟨v, u, rfl, rfl, h.symm⟩
  · exact Or.inr ⟨j, i, rfl, rfl, (hsym i j).mp h⟩

lemma gluedAdj_irrefl {n m : ℕ} (G : SimpleGraph (Fin n)) (o : Fin n)
    (edge : Option (Fin m) → Option (Fin m) → Prop)
    (hirr : ∀ i, ¬ edge i i) (x : Sum (Fin n) (Fin m)) :
    ¬ gluedAdj G o edge x x := by
  rintro (⟨u, v, h1, h2, h⟩ | ⟨i, j, h1, h2, h⟩)
  · have : u = v := Sum.inl.inj (h1.symm.trans h2)
    subst this; exact G.loopless.irrefl u h
  · have hij : i = j := by
      cases i <;> cases j <;> simp at h1 h2
      · rfl
      · rw [h1] at h2; cases h2
      · rw [h1] at h2; cases h2
      · rw [h1] at h2; exact congrArg some (Sum.inr.inj h2)
    subst hij; exact hirr i h

lemma zeroPath_glued_classify {n m : ℕ} {G : SimpleGraph (Fin n)} {o : Fin n}
    {E : Option (Fin m) → Option (Fin m) → Prop} {H : Fin n → ℤ}
    (hH : ∀ u v, G.Adj u v → |H u - H v| = 1)
    {f0 : Sum (Fin n) (Fin m) → Fin 3}
    (hf0 : ∀ v, f0 (.inl v) = Fin.ofNat 3 (((H v) % 3).toNat))
    {x y : Sum (Fin n) (Fin m)} (hp : ZeroPath (gluedAdj G o E) f0 x y) :
    (∃ u v, x = .inl u ∧ y = .inl v ∧ H u < H v) ∨
    (∃ i j : Option (Fin m),
      (x = i.elim (.inl o) Sum.inr ∨ (i = none ∧ ∃ u, x = .inl u ∧ H u < H o)) ∧
      (y = j.elim (.inl o) Sum.inr ∨ (j = none ∧ ∃ v, y = .inl v ∧ H o < H v)) ∧
      ZeroPath E (fun k => f0 (k.elim (.inl o) Sum.inr)) i j) := by
  let c : Option (Fin m) → Fin 3 := fun k => f0 (k.elim (.inl o) Sum.inr)
  have hsingle : ∀ {a b}, zeroEdge (gluedAdj G o E) f0 a b →
      (∃ u v, a = .inl u ∧ b = .inl v ∧ H u < H v) ∨
      (∃ i j : Option (Fin m), a = i.elim (.inl o) Sum.inr ∧ b = j.elim (.inl o) Sum.inr ∧
        zeroEdge E c i j) := by
    rintro a b ⟨⟨u, v, rfl, rfl, hadj⟩ | ⟨i, j, rfl, rfl, he⟩, hcol⟩
    · left
      exact ⟨u, v, rfl, rfl, host_no_zeroCycle hH (fun w => f0 (.inl w)) hf0 (ZeroPath.single ⟨hadj, hcol⟩)⟩
    · right
      exact ⟨i, j, rfl, rfl, he, hcol⟩
  induction hp with
  | single he =>
    rcases hsingle he with h | ⟨i, j, hx, hy, heE⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, j, Or.inl hx, Or.inl hy, ZeroPath.single heE⟩
  | step he _ ih =>
    rcases hsingle he with ⟨u, v, rfl, rfl, huv⟩ | ⟨i, j, rfl, rfl, heE⟩
    · rcases ih with ⟨v', w, hv, rfl, hvw⟩ | ⟨i, j, hvi, hyj, hE⟩
      · have : v = v' := Sum.inl.inj hv; subst this
        exact Or.inl ⟨u, w, rfl, rfl, lt_trans huv hvw⟩
      · right
        refine ⟨i, j, ?_, hyj, hE⟩
        rcases hvi with h1 | ⟨rfl, v', hv, hvlt⟩
        · cases i with
          | none =>
            have : v = o := Sum.inl.inj h1; subst this
            exact Or.inr ⟨rfl, u, rfl, huv⟩
          | some _ => cases h1
        · have : v = v' := Sum.inl.inj hv; subst this
          exact Or.inr ⟨rfl, u, rfl, lt_trans huv hvlt⟩
    · rcases ih with ⟨v, w, hv, rfl, hvw⟩ | ⟨i', j', hji', hyj', hE⟩
      · right
        cases j with
        | none =>
          have : o = v := Sum.inl.inj hv; subst this
          exact ⟨i, none, Or.inl rfl, Or.inr ⟨rfl, w, rfl, hvw⟩, ZeroPath.single heE⟩
        | some _ => cases hv
      · right
        have hji : j = i' := by
          rcases hji' with h1 | ⟨rfl, u, hu, hult⟩
          · cases j <;> cases i' <;> simp at h1
            · rfl
            · exact congrArg some h1
          · cases j with
            | none => have : o = u := Sum.inl.inj hu; subst this; omega
            | some _ => cases hu
        subst hji
        exact ⟨i, j', Or.inl rfl, hyj', ZeroPath.step heE hE⟩

lemma onZeroCycle_glued_to_E {n m : ℕ} {G : SimpleGraph (Fin n)} {o : Fin n}
    {E : Option (Fin m) → Option (Fin m) → Prop} {H : Fin n → ℤ}
    (hH : ∀ u v, G.Adj u v → |H u - H v| = 1)
    {f0 : Sum (Fin n) (Fin m) → Fin 3}
    (hf0 : ∀ v, f0 (.inl v) = Fin.ofNat 3 (((H v) % 3).toNat))
    {x : Sum (Fin n) (Fin m)} (hc : onZeroCycle (gluedAdj G o E) f0 x) :
    (∀ v, x = .inl v → onZeroCycle E (fun k => f0 (k.elim (.inl o) Sum.inr)) none) ∧
    (∀ k, x = .inr k → onZeroCycle E (fun k => f0 (k.elim (.inl o) Sum.inr)) (some k)) := by
  rcases zeroPath_glued_classify hH hf0 hc with ⟨u, v, h1, h2, hlt⟩ | ⟨i, j, hi, hj, hE⟩
  · have : u = v := Sum.inl.inj (h1.symm.trans h2); subst this; omega
  · constructor
    · intro v hv; subst hv
      have hi' : i = none := by
        rcases hi with h1 | ⟨rfl, _⟩
        · cases i with | none => rfl | some _ => cases h1
        · rfl
      have hj' : j = none := by
        rcases hj with h1 | ⟨rfl, _⟩
        · cases j with | none => rfl | some _ => cases h1
        · rfl
      subst hi'; subst hj'; exact hE
    · intro k hk; subst hk
      have hi' : i = some k := by
        rcases hi with h1 | ⟨_, _, h2, _⟩
        · cases i with | none => cases h1 | some k' => exact congrArg some (Sum.inr.inj h1).symm
        · cases h2
      have hj' : j = some k := by
        rcases hj with h1 | ⟨_, _, h2, _⟩
        · cases j with | none => cases h1 | some k' => exact congrArg some (Sum.inr.inj h1).symm
        · cases h2
      subst hi'; subst hj'; exact hE

lemma onZeroCycle_E_to_glued {n m : ℕ} {G : SimpleGraph (Fin n)} {o : Fin n}
    {E : Option (Fin m) → Option (Fin m) → Prop}
    {f0 : Sum (Fin n) (Fin m) → Fin 3}
    {i j : Option (Fin m)} (hp : ZeroPath E (fun k => f0 (k.elim (.inl o) Sum.inr)) i j) :
    ZeroPath (gluedAdj G o E) f0 (i.elim (.inl o) Sum.inr) (j.elim (.inl o) Sum.inr) := by
  induction hp with
  | single he => exact ZeroPath.single ⟨Or.inr ⟨_, _, rfl, rfl, he.1⟩, he.2⟩
  | step he _ ih => exact ZeroPath.step ⟨Or.inr ⟨_, _, rfl, rfl, he.1⟩, he.2⟩ ih

lemma sum_slack_eq_all_k {n₁ n₂ N : ℕ} (hn₁ : n₁ ≤ N) (hn₂ : n₂ ≤ N)
    (o₁ : Fin n₁) (o₂ : Fin n₂)
    (s₁ : Fin n₁ → ℕ) (s₂ : Fin n₂ → ℕ)
    (hs₁ : ∀ v, s₁ v < n₁) (hs₂ : ∀ v, s₂ v < n₂)
    (heq : ∀ k, 1 ≤ k → k ≤ N → ∑ v : Fin n₁, (k - s₁ v) = ∑ v : Fin n₂, (k - s₂ v)) :
    ∀ k : ℕ, ∑ v : Fin n₁, (k - s₁ v) = ∑ v : Fin n₂, (k - s₂ v) := by
  have hn_eq : n₁ = n₂ := by
    by_cases hN : N ≤ 1
    · have h1 : 0 < n₁ := Fin.pos o₁
      have h2 : 0 < n₂ := Fin.pos o₂
      omega
    · have hN2 : 2 ≤ N := by omega
      have hA := heq N (by omega) le_rfl
      have hB := heq (N - 1) (by omega) (by omega)
      have hdiff1 : ∑ v : Fin n₁, (N - s₁ v) = (∑ v : Fin n₁, (N - 1 - s₁ v)) + n₁ := by
        have : ∑ v : Fin n₁, (N - s₁ v) = ∑ v : Fin n₁, ((N - 1 - s₁ v) + 1) := by
          apply Finset.sum_congr rfl; intro v _; have := hs₁ v; omega
        rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      have hdiff2 : ∑ v : Fin n₂, (N - s₂ v) = (∑ v : Fin n₂, (N - 1 - s₂ v)) + n₂ := by
        have : ∑ v : Fin n₂, (N - s₂ v) = ∑ v : Fin n₂, ((N - 1 - s₂ v) + 1) := by
          apply Finset.sum_congr rfl; intro v _; have := hs₂ v; omega
        rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      omega
  intro k
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases hkN : k ≤ N
    · exact heq k (by omega) hkN
    · have hN1 : 1 ≤ N := by have := Fin.pos o₁; omega
      have hA := heq N hN1 le_rfl
      have h1 : ∑ v : Fin n₁, (k - s₁ v) = (∑ v : Fin n₁, (N - s₁ v)) + n₁ * (k - N) := by
        have : ∑ v : Fin n₁, (k - s₁ v) = ∑ v : Fin n₁, ((N - s₁ v) + (k - N)) := by
          apply Finset.sum_congr rfl; intro v _; have := hs₁ v; omega
        rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have h2 : ∑ v : Fin n₂, (k - s₂ v) = (∑ v : Fin n₂, (N - s₂ v)) + n₂ * (k - N) := by
        have : ∑ v : Fin n₂, (k - s₂ v) = ∑ v : Fin n₂, ((N - s₂ v) + (k - N)) := by
          apply Finset.sum_congr rfl; intro v _; have := hs₂ v; omega
        rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [h1, h2, hA, hn_eq]

end PEqualNP.Outside.L_pcx_625

set_option maxHeartbeats 1600000 in
theorem PEqualNP.Outside.L_pcx_625 :
∀ (N n₁ n₂ : ℕ) (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂))
  (o₁ : Fin n₁) (o₂ : Fin n₂) (H₁ : Fin n₁ → ℤ) (H₂ : Fin n₂ → ℤ),
  n₁ ≤ N → n₂ ≤ N → G₁.Connected → G₂.Connected → H₁ o₁ = 0 → H₂ o₂ = 0 →
  (∀ v w, G₁.Adj v w → |H₁ v - H₁ w| = 1) →
  (∀ v w, G₂.Adj v w → |H₂ v - H₂ w| = 1) →
  let test := fun (n : ℕ) (G : SimpleGraph (Fin n)) (o : Fin n) (H : Fin n → ℤ)
    (m : ℕ) (edge : Option (Fin m) → Option (Fin m) → Prop)
    (c goal : Option (Fin m) → Fin 3) (B : ℕ) =>
    let port : Option (Fin m) → Sum (Fin n) (Fin m) := fun i => i.elim (.inl o) Sum.inr
    ∃ t ≤ B, ∃ f : ℕ → Sum (Fin n) (Fin m) → Fin 3,
      (∀ v, f 0 (.inl v) = Fin.ofNat 3 (((H v) % 3).toNat)) ∧
      (∀ i, f 0 (port i) = c i ∧ f t (port i) = goal i) ∧
      (∀ h ≤ t, (∀ v w, G.Adj v w → f h (.inl v) ≠ f h (.inl w)) ∧
        ∀ i j, edge i j → f h (port i) ≠ f h (port j)) ∧
      ∀ h < t, ∃ v, f h v ≠ f (h+1) v ∧ ∀ w, w ≠ v → f h w = f (h+1) w
  let idx := fun i : Option (Fin (3*N)) => i.elim 0 (fun j => j.val+1)
  let path := fun i j => Nat.dist (idx i) (idx j) = 1
  let colour := fun (up : Bool) (x : ℕ) =>
    Fin.ofNat 3 (((if up then (x : ℤ) else -(x : ℤ)) % 3).toNat)
  (∀ (up : Bool) (k : ℕ), 1 ≤ k → k ≤ N → ∀ B ≤ 2*N*N,
    let c := fun i => colour up (idx i)
    let goal := fun i => colour up (idx i + 2*(k-idx i))
    (test n₁ G₁ o₁ H₁ (3*N) path c goal B ↔ test n₂ G₂ o₂ H₂ (3*N) path c goal B)) ↔
  ∀ m (E : SimpleGraph (Option (Fin m))) c goal B, c none = 0 →
    (test n₁ G₁ o₁ H₁ m E.Adj c goal B ↔ test n₂ G₂ o₂ H₂ m E.Adj c goal B) := by
  intro N n₁ n₂ G₁ G₂ o₁ o₂ H₁ H₂ hn₁ hn₂ hc₁ hc₂ hHo₁ hHo₂ hH₁ hH₂ test idx path colour
  constructor
  · intro hpath
    -- Helper: exact threshold for the 3N-path test on any host (n, G, o, H)
    have hpath_char : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (o : Fin n) (H : Fin n → ℤ),
        n ≤ N → G.Connected → H o = 0 → (∀ v w, G.Adj v w → |H v - H w| = 1) →
        ∀ (up : Bool) (k : ℕ), 1 ≤ k → k ≤ N → ∀ B : ℕ,
          let c := fun i => colour up (idx i)
          let goal := fun i => colour up (idx i + 2 * (k - idx i))
          let slack := fun v => if up then PEqualNP.Outside.L_pcx_625.upSlack G o H v
            else PEqualNP.Outside.L_pcx_625.downSlack G o H v
          test n G o H (3 * N) path c goal B ↔
            (∑ j : Fin (3 * N), (k - (j.val + 1))) + (∑ v : Fin n, (k - slack v)) ≤ B := by
      intro n G o H hn hc hHo hH up k hk1 hkN B c goal slack
      have hpath_sym : ∀ i j, path i j ↔ path j i := fun i j => by simp [path, Nat.dist_comm]
      have hpath_irr : ∀ i, ¬ path i i := fun i => by simp [path]
      constructor
      · rintro ⟨t, htB, f, hf0, hfport, hfprop, hfstep⟩
        let E_g := PEqualNP.Outside.L_pcx_625.gluedAdj G o path
        have hprop_g : ∀ h ≤ t, ∀ x y, E_g x y → f h x ≠ f h y := by
          intro h hh x y hxy
          rcases hxy with ⟨u, v, rfl, rfl, hadj⟩ | ⟨i, j, rfl, rfl, hp⟩
          · exact (hfprop h hh).1 u v hadj
          · exact (hfprop h hh).2 i j hp
        obtain ⟨hcol, hedge, _, hsum⟩ := PEqualNP.Outside.L_pcx_625.walk_lift_props E_g
          (PEqualNP.Outside.L_pcx_625.gluedAdj_irrefl G o path hpath_irr) t f hprop_g hfstep
        let Δ := PEqualNP.Outside.L_pcx_625.liftWalk (f 0) f t
        -- Along the path, compute Δ on Option (Fin (3*N))
        let Δp : ℕ → ℤ := fun s =>
          if hs : s = 0 then Δ (.inl o)
          else if hlt : s - 1 < 3 * N then Δ (.inr ⟨s - 1, hlt⟩)
          else 0
        have hΔp_eq : ∀ i : Option (Fin (3 * N)), Δp (idx i) = Δ (i.elim (.inl o) Sum.inr) := by
          intro i
          cases i with
          | none => simp [Δp, idx]
          | some j =>
            simp [Δp, idx]
        have hΔp_step : ∀ s < 3 * N,
            if up then (Δp (s + 1) ≤ Δp s ∧ Δp s ≤ Δp (s + 1) + 1)
            else (Δp s ≤ Δp (s + 1) ∧ Δp (s + 1) ≤ Δp s + 1) := by
          intro s hs
          let i1 : Option (Fin (3 * N)) := if h0 : s = 0 then none else some ⟨s - 1, by omega⟩
          let i2 : Option (Fin (3 * N)) := some ⟨s, hs⟩
          have hi1 : idx i1 = s := by
            simp only [i1]; split_ifs with h0
            · simp [idx, h0]
            · simp [idx]; omega
          have hi2 : idx i2 = s + 1 := by simp [i2, idx]
          have hpadj : path i1 i2 := by simp [path, hi1, hi2, Nat.dist]
          have hpadj' : path i2 i1 := (hpath_sym i1 i2).mp hpadj
          have hfc1 : f 0 (i1.elim (.inl o) Sum.inr) = colour up s := by
            rw [(hfport i1).1]; simp [c, hi1]
          have hfc2 : f 0 (i2.elim (.inl o) Sum.inr) = colour up (s + 1) := by
            rw [(hfport i2).1]; simp [c, hi2]
          cases up with
          | true =>
            have hze : PEqualNP.Outside.L_pcx_625.zeroEdge E_g (f 0) (i1.elim (.inl o) Sum.inr) (i2.elim (.inl o) Sum.inr) := by
              refine ⟨Or.inr ⟨i1, i2, rfl, rfl, hpadj⟩, ?_⟩
              rw [hfc1, hfc2]; simp [colour]; omega
            have h1 : Δ (i2.elim (.inl o) Sum.inr) ≤ Δ (i1.elim (.inl o) Sum.inr) ∧
                Δ (i1.elim (.inl o) Sum.inr) ≤ Δ (i2.elim (.inl o) Sum.inr) + 1 := hedge _ _ hze
            rw [← hΔp_eq i1, ← hΔp_eq i2, hi1, hi2] at h1
            exact h1
          | false =>
            have hze : PEqualNP.Outside.L_pcx_625.zeroEdge E_g (f 0) (i2.elim (.inl o) Sum.inr) (i1.elim (.inl o) Sum.inr) := by
              refine ⟨Or.inr ⟨i2, i1, rfl, rfl, hpadj'⟩, ?_⟩
              rw [hfc1, hfc2]; simp [colour]; omega
            have h1 : Δ (i1.elim (.inl o) Sum.inr) ≤ Δ (i2.elim (.inl o) Sum.inr) ∧
                Δ (i2.elim (.inl o) Sum.inr) ≤ Δ (i1.elim (.inl o) Sum.inr) + 1 := hedge _ _ hze
            rw [← hΔp_eq i1, ← hΔp_eq i2, hi1, hi2] at h1
            exact h1
        have hΔp_mod : ∀ s ≤ 3 * N,
            if up then (Δp s - ((k - s : ℕ) : ℤ)) % 3 = 0
            else (Δp s + ((k - s : ℕ) : ℤ)) % 3 = 0 := by
          intro s hs
          let i : Option (Fin (3 * N)) := if h0 : s = 0 then none else some ⟨s - 1, by omega⟩
          have hi : idx i = s := by
            simp only [i]; split_ifs with h0
            · simp [idx, h0]
            · simp [idx]; omega
          have h1 : PEqualNP.Outside.L_pcx_625.col (f 0) (i.elim (.inl o) Sum.inr) (Δ (i.elim (.inl o) Sum.inr)) = goal i := by
            rw [← (hfport i).2]; exact hcol (i.elim (.inl o) Sum.inr)
          have hv := PEqualNP.Outside.L_pcx_625.col_val (f 0) (i.elim (.inl o) Sum.inr) (Δ (i.elim (.inl o) Sum.inr))
          rw [h1, (hfport i).1, ← hΔp_eq i, hi] at hv
          simp only [c, goal, hi, colour] at hv
          cases up with
          | true =>
            simp only [ite_true] at hv ⊢
            have hmod1 : ((((s : ℤ) + 2 * ((k - s : ℕ) : ℤ)) % 3).toNat : ℤ) = ((s : ℤ) + 2 * ((k - s : ℕ) : ℤ)) % 3 := by
              have := Int.emod_nonneg ((s : ℤ) + 2 * ((k - s : ℕ) : ℤ)) (by omega : (3 : ℤ) ≠ 0); omega
            have hmod2 : (((s : ℤ) % 3).toNat : ℤ) = (s : ℤ) % 3 := by
              have := Int.emod_nonneg (s : ℤ) (by omega : (3 : ℤ) ≠ 0); omega
            simp only [Fin.val_ofNat] at hv
            omega
          | false =>
            simp only [Bool.false_eq_true, ite_false] at hv ⊢
            have hmod1 : (((-((s : ℤ) + 2 * ((k - s : ℕ) : ℤ))) % 3).toNat : ℤ) = (-((s : ℤ) + 2 * ((k - s : ℕ) : ℤ))) % 3 := by
              have := Int.emod_nonneg (-((s : ℤ) + 2 * ((k - s : ℕ) : ℤ))) (by omega : (3 : ℤ) ≠ 0); omega
            have hmod2 : (((-(s : ℤ)) % 3).toNat : ℤ) = (-(s : ℤ)) % 3 := by
              have := Int.emod_nonneg (-(s : ℤ)) (by omega : (3 : ℤ) ≠ 0); omega
            simp only [Fin.val_ofNat] at hv
            omega
        let r : ℤ := Δp (3 * N)
        have hr_mod : r % 3 = 0 := by
          have := hΔp_mod (3 * N) le_rfl
          have h0 : k - 3 * N = 0 := by omega
          cases up <;> simp [r, h0] at this ⊢ <;> omega
        have hΔp_formula : ∀ s ≤ 3 * N,
            Δp s = if up then r + ((k - s : ℕ) : ℤ) else r - ((k - s : ℕ) : ℤ) := by
          intro s hs
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hs
          have : s = 3 * N - d := by omega
          subst this
          clear hs hd
          induction d with
          | zero =>
            simp only [Nat.sub_zero]
            have : k - 3 * N = 0 := by omega
            cases up <;> simp [r, this]
          | succ d ih =>
            by_cases hle : d + 1 ≤ 3 * N
            · have ih' := ih
              have hstep := hΔp_step (3 * N - (d + 1)) (by omega)
              have hmod := hΔp_mod (3 * N - (d + 1)) (by omega)
              have hsucc : 3 * N - (d + 1) + 1 = 3 * N - d := by omega
              rw [hsucc, ih'] at hstep
              cases up <;> simp only [ite_true, Bool.false_eq_true, ite_false] at hstep hmod ⊢ <;> omega
            · have : 3 * N - (d + 1) = 0 := by omega
              have h0 : 3 * N - d = 0 := by omega
              rw [this, ← h0]; exact ih
        have hG_lower : ∀ v : Fin n,
            (if up then Δ (.inl o) - (PEqualNP.Outside.L_pcx_625.upSlack G o H v : ℤ) ≤ Δ (.inl v)
             else Δ (.inl v) ≤ Δ (.inl o) + (PEqualNP.Outside.L_pcx_625.downSlack G o H v : ℤ)) := by
          intro v
          have hΔG : ∀ u w, G.Adj u w → H w = H u + 1 → Δ (.inl w) ≤ Δ (.inl u) ∧ Δ (.inl u) ≤ Δ (.inl w) + 1 := by
            intro u w hadj huw
            apply hedge (.inl u) (.inl w)
            refine ⟨Or.inl ⟨u, w, rfl, rfl, hadj⟩, ?_⟩
            rw [hf0 u, hf0 w]; simp only [Fin.val_ofNat]
            have := Int.emod_nonneg (H u) (by omega : (3 : ℤ) ≠ 0)
            have := Int.emod_lt_of_pos (H u) (by omega : (0 : ℤ) < 3)
            have := Int.emod_nonneg (H w) (by omega : (3 : ℤ) ≠ 0)
            have := Int.emod_lt_of_pos (H w) (by omega : (0 : ℤ) < 3)
            omega
          have hdl := PEqualNP.Outside.L_pcx_625.delta_lower_upSlack hc o hHo hH hΔG v
          cases up <;> simp [hdl]
        have hsum_split : ∑ x : Sum (Fin n) (Fin (3 * N)), (Δ x).natAbs =
            (∑ v : Fin n, (Δ (.inl v)).natAbs) + (∑ j : Fin (3 * N), (Δ (.inr j)).natAbs) := by
          rw [Fintype.sum_sum_type]
        have hr_mod : r % 3 = 0 := by
          have := hΔp_mod (3 * N) le_rfl
          have h0 : k - 3 * N = 0 := by omega
          cases up <;> simp [r, h0] at this ⊢ <;> omega
        have hDo : Δ (.inl o) = if up then r + k else r - k := by
          have := hΔp_formula 0 (Nat.zero_le _)
          have h0 : Δp 0 = Δ (.inl o) := by simp [Δp]
          rw [h0] at this
          simpa using this
        have hDj : ∀ j : Fin (3 * N), Δ (.inr j) = if up then r + ((k - (j.val + 1) : ℕ) : ℤ) else r - ((k - (j.val + 1) : ℕ) : ℤ) := by
          intro j
          have := hΔp_formula (j.val + 1) (by omega)
          have hj := hΔp_eq (some j)
          simp only [idx, Option.elim_some] at hj
          rw [hj] at this
          exact this
        -- Compare total cost for any r against r = 0
        have hcost_ge : (∑ j : Fin (3 * N), (k - (j.val + 1))) + (∑ v : Fin n, (k - slack v)) ≤
            (∑ v : Fin n, (Δ (.inl v)).natAbs) + (∑ j : Fin (3 * N), (Δ (.inr j)).natAbs) := by
          have hG_part : ∀ v : Fin n, ((k - slack v : ℕ) : ℤ) ≤ (Δ (.inl v)).natAbs + |r| := by
            intro v
            have h1 := hG_lower v
            rw [hDo] at h1
            have hr1 : r ≤ |r| := le_abs_self r
            have hr2 : -r ≤ |r| := neg_le_abs r
            have hd1 : Δ (.inl v) ≤ ((Δ (.inl v)).natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact le_abs_self _
            have hd2 : -Δ (.inl v) ≤ ((Δ (.inl v)).natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact neg_le_abs _
            cases up <;> simp only [slack, ite_true, Bool.false_eq_true, ite_false] at h1 ⊢ <;> omega
          have hG_sum : (∑ v : Fin n, (k - slack v)) ≤ (∑ v : Fin n, (Δ (.inl v)).natAbs) + n * r.natAbs := by
            have h1 : (∑ v : Fin n, ((k - slack v : ℕ) : ℤ)) ≤ ∑ v : Fin n, (((Δ (.inl v)).natAbs : ℤ) + |r|) :=
              Finset.sum_le_sum (fun v _ => hG_part v)
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
            rw [← Nat.cast_sum, ← Nat.cast_sum] at h1
            have hrabs : |r| = (r.natAbs : ℤ) := (Int.natCast_natAbs r).symm
            rw [hrabs] at h1
            exact_mod_cast h1
          have hP_sum : (∑ j : Fin (3 * N), (k - (j.val + 1))) + n * r.natAbs ≤ ∑ j : Fin (3 * N), (Δ (.inr j)).natAbs := by
            let A : Finset (Fin (3 * N)) := Finset.univ.filter (fun j => j.val + 1 < k)
            let Bset : Finset (Fin (3 * N)) := Finset.univ.filter (fun j => k ≤ j.val + 1)
            have hdisj : Disjoint A Bset := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
            have hunion : A ∪ Bset = Finset.univ := by
              ext j; simp only [A, Bset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact lt_or_ge _ _
            have hA_card : A.card ≤ k := by
              have hsub : A.image (fun j => j.val) ⊆ Finset.range k := by
                intro x hx
                rw [Finset.mem_image] at hx; obtain ⟨j, hj, rfl⟩ := hx
                simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                rw [Finset.mem_range]; omega
              have h1 := Finset.card_le_card hsub
              rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at h1
              exact h1
            have hB_card : 2 * N ≤ Bset.card := by
              have htot : A.card + Bset.card = 3 * N := by
                rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
              omega
            have hsum_A : ∑ j ∈ A, (k - (j.val + 1)) ≤ (∑ j ∈ A, (Δ (.inr j)).natAbs) + A.card * r.natAbs := by
              have h1 : ∑ j ∈ A, ((k - (j.val + 1) : ℕ) : ℤ) ≤ ∑ j ∈ A, (((Δ (.inr j)).natAbs : ℤ) + |r|) := by
                apply Finset.sum_le_sum; intro j _
                have hr1 : r ≤ |r| := le_abs_self r
                have hr2 : -r ≤ |r| := neg_le_abs r
                have hd1 : Δ (.inr j) ≤ ((Δ (.inr j)).natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact le_abs_self _
                have hd2 : -Δ (.inr j) ≤ ((Δ (.inr j)).natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact neg_le_abs _
                have hdj := hDj j
                cases up <;> simp only [ite_true, Bool.false_eq_true, ite_false] at hdj <;> omega
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum, ← Nat.cast_sum] at h1
              have hrabs : |r| = (r.natAbs : ℤ) := (Int.natCast_natAbs r).symm
              rw [hrabs] at h1
              exact_mod_cast h1
            have hsum_B_lhs : ∑ j ∈ Bset, (k - (j.val + 1)) = 0 := by
              apply Finset.sum_eq_zero; intro j hj
              simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega
            have hsum_B_rhs : ∑ j ∈ Bset, (Δ (.inr j)).natAbs = Bset.card * r.natAbs := by
              have h1 : ∑ j ∈ Bset, (Δ (.inr j)).natAbs = ∑ _j ∈ Bset, r.natAbs := by
                apply Finset.sum_congr rfl; intro j hj
                simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                rw [hDj j]; have h0 : k - (j.val + 1) = 0 := by omega
                cases up <;> simp [h0]
              rw [h1, Finset.sum_const, smul_eq_mul]
            rw [← hunion, Finset.sum_union hdisj, Finset.sum_union hdisj, hsum_B_lhs, hsum_B_rhs, Nat.add_zero]
            have hmul : (A.card + n) * r.natAbs ≤ Bset.card * r.natAbs := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul] at hmul
            omega
          omega
        have hsum_le : (∑ v : Fin n, (Δ (.inl v)).natAbs) + (∑ j : Fin (3 * N), (Δ (.inr j)).natAbs) ≤ t := by
          rw [← hsum_split]; exact hsum
        omega
      · intro hle
        -- Construct the monotone walk of exact length (∑ j, (k - (j.val + 1))) + (∑ v, (k - slack v))
        let f0 : Sum (Fin n) (Fin (3 * N)) → Fin 3 := fun x =>
          match x with
          | .inl v => Fin.ofNat 3 (((H v) % 3).toNat)
          | .inr j => c (some j)
        let Δ : Sum (Fin n) (Fin (3 * N)) → ℤ := fun x =>
          match x with
          | .inl v => if up then ((k - PEqualNP.Outside.L_pcx_625.upSlack G o H v : ℕ) : ℤ)
                      else -((k - PEqualNP.Outside.L_pcx_625.downSlack G o H v : ℕ) : ℤ)
          | .inr j => if up then ((k - (j.val + 1) : ℕ) : ℤ) else -((k - (j.val + 1) : ℕ) : ℤ)
        let E_g := PEqualNP.Outside.L_pcx_625.gluedAdj G o path
        have hf0_o : f0 (.inl o) = c none := by
          simp [f0, hHo, c, idx, colour]
        have hpf0 : ∀ x y, E_g x y → f0 x ≠ f0 y := by
          rintro x y (⟨u, v, rfl, rfl, hadj⟩ | ⟨i, j, rfl, rfl, hp⟩)
          · have h1 := hH u v hadj
            rw [abs_eq (by omega)] at h1
            intro heq
            have hu : ((f0 (.inl u)).val : ℤ) = (H u) % 3 := by
              simp only [f0, Fin.val_ofNat]
              have := Int.emod_nonneg (H u) (by omega : (3 : ℤ) ≠ 0)
              have := Int.emod_lt_of_pos (H u) (by omega : (0 : ℤ) < 3); omega
            have hv : ((f0 (.inl v)).val : ℤ) = (H v) % 3 := by
              simp only [f0, Fin.val_ofNat]
              have := Int.emod_nonneg (H v) (by omega : (3 : ℤ) ≠ 0)
              have := Int.emod_lt_of_pos (H v) (by omega : (0 : ℤ) < 3); omega
            rw [heq] at hu; rcases h1 with h | h <;> omega
          · have hfi : f0 (i.elim (.inl o) Sum.inr) = c i := by cases i with | none => exact hf0_o | some _ => rfl
            have hfj : f0 (j.elim (.inl o) Sum.inr) = c j := by cases j with | none => exact hf0_o | some _ => rfl
            rw [hfi, hfj]; intro heq
            simp only [path, Nat.dist] at hp
            have hci := congrArg Fin.val heq
            simp only [c, colour, Fin.val_ofNat] at hci
            cases up <;> simp only [ite_true, Bool.false_eq_true, ite_false] at hci <;> omega
        have hΔedge : ∀ x y, PEqualNP.Outside.L_pcx_625.zeroEdge E_g f0 x y → Δ y ≤ Δ x ∧ Δ x ≤ Δ y + 1 := by
          rintro x y ⟨⟨u, v, rfl, rfl, hadj⟩ | ⟨i, j, rfl, rfl, hp⟩, hcol⟩
          · have h1 := hH u v hadj
            rw [abs_eq (by omega)] at h1
            have hu : ((f0 (.inl u)).val : ℤ) = (H u) % 3 := by
              simp only [f0, Fin.val_ofNat]
              have := Int.emod_nonneg (H u) (by omega : (3 : ℤ) ≠ 0)
              have := Int.emod_lt_of_pos (H u) (by omega : (0 : ℤ) < 3); omega
            have hv : ((f0 (.inl v)).val : ℤ) = (H v) % 3 := by
              simp only [f0, Fin.val_ofNat]
              have := Int.emod_nonneg (H v) (by omega : (3 : ℤ) ≠ 0)
              have := Int.emod_lt_of_pos (H v) (by omega : (0 : ℤ) < 3); omega
            have huv : H v = H u + 1 := by rcases h1 with h | h <;> omega
            cases up with
            | true =>
              have hs := PEqualNP.Outside.L_pcx_625.upSlack_adj hc o hHo hH hadj huv
              simp only [Δ, ite_true]; omega
            | false =>
              have hs := PEqualNP.Outside.L_pcx_625.downSlack_adj hc o hHo hH hadj huv
              simp only [Δ, Bool.false_eq_true, ite_false]; omega
          · have hfi : f0 (i.elim (.inl o) Sum.inr) = c i := by cases i with | none => exact hf0_o | some _ => rfl
            have hfj : f0 (j.elim (.inl o) Sum.inr) = c j := by cases j with | none => exact hf0_o | some _ => rfl
            rw [hfi, hfj] at hcol
            have hDi : Δ (i.elim (.inl o) Sum.inr) = if up then ((k - idx i : ℕ) : ℤ) else -((k - idx i : ℕ) : ℤ) := by
              cases i <;> simp [Δ, idx, PEqualNP.Outside.L_pcx_625.upSlack_self G o H hHo,
                PEqualNP.Outside.L_pcx_625.downSlack_self G o H hHo]
            have hDj : Δ (j.elim (.inl o) Sum.inr) = if up then ((k - idx j : ℕ) : ℤ) else -((k - idx j : ℕ) : ℤ) := by
              cases j <;> simp [Δ, idx, PEqualNP.Outside.L_pcx_625.upSlack_self G o H hHo,
                PEqualNP.Outside.L_pcx_625.downSlack_self G o H hHo]
            rw [hDi, hDj]
            simp only [path, Nat.dist] at hp
            simp only [c, colour, Fin.val_ofNat] at hcol
            cases up <;> simp only [ite_true, Bool.false_eq_true, ite_false] at hcol ⊢ <;> omega
        have hΔcyc : ∀ x, PEqualNP.Outside.L_pcx_625.onZeroCycle E_g f0 x → Δ x = 0 := by
          intro x hcyc
          -- The path has no zeroCycle because idx strictly increases (or decreases) along zeroEdges!
          have hpath_no_cyc : ∀ i : Option (Fin (3 * N)), ¬ PEqualNP.Outside.L_pcx_625.onZeroCycle path (fun j => f0 (j.elim (.inl o) Sum.inr)) i := by
            intro i hp
            have hmono : ∀ a b, PEqualNP.Outside.L_pcx_625.ZeroPath path (fun j => f0 (j.elim (.inl o) Sum.inr)) a b →
                if up then idx a < idx b else idx b < idx a := by
              intro a b q
              induction q with
              | @single a b he =>
                have hfa : f0 (a.elim (.inl o) Sum.inr) = c a := by cases a with | none => exact hf0_o | some _ => rfl
                have hfb : f0 (b.elim (.inl o) Sum.inr) = c b := by cases b with | none => exact hf0_o | some _ => rfl
                have hcol := he.2; dsimp only at hcol; rw [hfa, hfb] at hcol
                have hp1 := he.1; simp only [path, Nat.dist] at hp1
                simp only [c, colour, Fin.val_ofNat] at hcol
                cases up <;> simp only [ite_true, Bool.false_eq_true, ite_false] at hcol ⊢ <;> omega
              | @step a b _ he _ ih =>
                have hfa : f0 (a.elim (.inl o) Sum.inr) = c a := by cases a with | none => exact hf0_o | some _ => rfl
                have hfb : f0 (b.elim (.inl o) Sum.inr) = c b := by cases b with | none => exact hf0_o | some _ => rfl
                have hcol := he.2; dsimp only at hcol; rw [hfa, hfb] at hcol
                have hp1 := he.1; simp only [path, Nat.dist] at hp1
                simp only [c, colour, Fin.val_ofNat] at hcol
                cases up <;> simp only [ite_true, Bool.false_eq_true, ite_false] at hcol ih ⊢ <;> omega
            have := hmono i i hp
            cases up <;> simp at this
          have h1 := PEqualNP.Outside.L_pcx_625.onZeroCycle_glued_to_E hH (fun v => rfl) hcyc
          cases x with
          | inl v => exact False.elim (hpath_no_cyc none (h1.1 v rfl))
          | inr j => exact False.elim (hpath_no_cyc (some j) (h1.2 j rfl))
        obtain ⟨g, hg0, hgend, hgprop, hgstep⟩ := PEqualNP.Outside.L_pcx_625.monotone_walk_of_delta E_g
          (PEqualNP.Outside.L_pcx_625.gluedAdj_symm G o path hpath_sym) f0 hpf0 Δ hΔedge hΔcyc
        have hlen : ∑ x : Sum (Fin n) (Fin (3 * N)), (Δ x).natAbs =
            (∑ j : Fin (3 * N), (k - (j.val + 1))) + (∑ v : Fin n, (k - slack v)) := by
          rw [Fintype.sum_sum_type, Nat.add_comm]
          congr 1
          · apply Finset.sum_congr rfl; intro j _; cases up <;> simp [Δ]
          · apply Finset.sum_congr rfl; intro v _; cases up <;> simp [Δ, slack]
        refine ⟨∑ x : Sum (Fin n) (Fin (3 * N)), (Δ x).natAbs, hlen ▸ hle, g, ?_, ?_, ?_, hgstep⟩
        · intro v; rw [hg0]
        · intro i
          refine ⟨?_, ?_⟩
          · rw [hg0]; cases i with | none => exact hf0_o | some _ => rfl
          · rw [hgend]
            have hfi : f0 (i.elim (.inl o) Sum.inr) = c i := by cases i with | none => exact hf0_o | some _ => rfl
            have hDi : Δ (i.elim (.inl o) Sum.inr) = if up then ((k - idx i : ℕ) : ℤ) else -((k - idx i : ℕ) : ℤ) := by
              cases i <;> simp [Δ, idx, PEqualNP.Outside.L_pcx_625.upSlack_self G o H hHo,
                PEqualNP.Outside.L_pcx_625.downSlack_self G o H hHo]
            ext
            have hv := PEqualNP.Outside.L_pcx_625.col_val f0 (i.elim (.inl o) Sum.inr) (Δ (i.elim (.inl o) Sum.inr))
            rw [hfi, hDi] at hv
            simp only [c, goal, colour, Fin.val_ofNat] at hv ⊢
            have hmod_nat : ∀ z : ℤ, (((z % 3).toNat % 3 : ℕ) : ℤ) = z % 3 := fun z => by
              have h1 := Int.emod_nonneg z (by omega : (3 : ℤ) ≠ 0)
              have h2 := Int.emod_lt_of_pos z (by omega : (0 : ℤ) < 3)
              have h3 : (z % 3).toNat < 3 := by omega
              rw [Nat.mod_eq_of_lt h3]; omega
            have hcast : ((idx i + 2 * (k - idx i) : ℕ) : ℤ) = (idx i : ℤ) + 2 * ((k - idx i : ℕ) : ℤ) := by
              push_cast; ring
            cases up <;> simp only [ite_true, Bool.false_eq_true, ite_false] at hv hDi ⊢
            · rw [hmod_nat (-(idx i : ℤ))] at hv
              apply Int.ofNat.inj
              change ((PEqualNP.Outside.L_pcx_625.col f0 (i.elim (.inl o) Sum.inr) (Δ (i.elim (.inl o) Sum.inr))).val : ℤ) =
                ((((-((idx i + 2 * (k - idx i) : ℕ) : ℤ)) % 3).toNat % 3 : ℕ) : ℤ)
              rw [hDi, hv, hmod_nat (-((idx i + 2 * (k - idx i) : ℕ) : ℤ)), hcast]
              omega
            · rw [hmod_nat (idx i : ℤ)] at hv
              apply Int.ofNat.inj
              change ((PEqualNP.Outside.L_pcx_625.col f0 (i.elim (.inl o) Sum.inr) (Δ (i.elim (.inl o) Sum.inr))).val : ℤ) =
                ((((((idx i + 2 * (k - idx i) : ℕ) : ℤ)) % 3).toNat % 3 : ℕ) : ℤ)
              rw [hDi, hv, hmod_nat ((idx i + 2 * (k - idx i) : ℕ) : ℤ), hcast]
              omega
        · intro h hh
          refine ⟨fun u v hadj => hgprop h hh (.inl u) (.inl v) (Or.inl ⟨u, v, rfl, rfl, hadj⟩),
            fun i j hp => hgprop h hh _ _ (Or.inr ⟨i, j, rfl, rfl, hp⟩)⟩
    -- Extract equal upSlack and downSlack sums for all k : ℕ
    have hslack_eq : ∀ (up : Bool) (k : ℕ),
        (∑ v : Fin n₁, (k - if up then PEqualNP.Outside.L_pcx_625.upSlack G₁ o₁ H₁ v
                            else PEqualNP.Outside.L_pcx_625.downSlack G₁ o₁ H₁ v)) =
        (∑ v : Fin n₂, (k - if up then PEqualNP.Outside.L_pcx_625.upSlack G₂ o₂ H₂ v
                            else PEqualNP.Outside.L_pcx_625.downSlack G₂ o₂ H₂ v)) := by
      intro up
      apply PEqualNP.Outside.L_pcx_625.sum_slack_eq_all_k hn₁ hn₂ o₁ o₂
      · intro v; cases up
        · exact PEqualNP.Outside.L_pcx_625.downSlack_lt_n hc₁ o₁ hHo₁ hH₁ v
        · exact PEqualNP.Outside.L_pcx_625.upSlack_lt_n hc₁ o₁ hHo₁ hH₁ v
      · intro v; cases up
        · exact PEqualNP.Outside.L_pcx_625.downSlack_lt_n hc₂ o₂ hHo₂ hH₂ v
        · exact PEqualNP.Outside.L_pcx_625.upSlack_lt_n hc₂ o₂ hHo₂ hH₂ v
      · intro k hk1 hkN
        let S1 := (∑ j : Fin (3 * N), (k - (j.val + 1))) + (∑ v : Fin n₁, (k - if up then PEqualNP.Outside.L_pcx_625.upSlack G₁ o₁ H₁ v else PEqualNP.Outside.L_pcx_625.downSlack G₁ o₁ H₁ v))
        let S2 := (∑ j : Fin (3 * N), (k - (j.val + 1))) + (∑ v : Fin n₂, (k - if up then PEqualNP.Outside.L_pcx_625.upSlack G₂ o₂ H₂ v else PEqualNP.Outside.L_pcx_625.downSlack G₂ o₂ H₂ v))
        have hP_le : ∑ j : Fin (3 * N), (k - (j.val + 1)) ≤ N * N := by
          calc ∑ j : Fin (3 * N), (k - (j.val + 1))
              ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (3 * N) => j.val + 1 < k), (k - (j.val + 1)) := by
                rw [Finset.sum_filter]
                apply Finset.sum_le_sum; intro j _
                split_ifs with h <;> omega
            _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin (3 * N) => j.val + 1 < k), k :=
                Finset.sum_le_sum (fun _ _ => Nat.sub_le _ _)
            _ ≤ k * k := by
                rw [Finset.sum_const, smul_eq_mul]
                apply Nat.mul_le_mul_right
                have hsub : (Finset.univ.filter (fun j : Fin (3 * N) => j.val + 1 < k)).image Fin.val ⊆ Finset.range k := by
                  intro x hx; rw [Finset.mem_image] at hx; obtain ⟨j, hj, rfl⟩ := hx
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                  rw [Finset.mem_range]; omega
                have h1 := Finset.card_le_card hsub
                rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at h1
                exact h1
            _ ≤ N * N := Nat.mul_le_mul hkN hkN
        have h2NN : N * N + N * N = 2 * N * N := by ring
        have hS1_le : S1 ≤ 2 * N * N := by
          have hG1 : ∑ v : Fin n₁, (k - if up then PEqualNP.Outside.L_pcx_625.upSlack G₁ o₁ H₁ v else PEqualNP.Outside.L_pcx_625.downSlack G₁ o₁ H₁ v) ≤ N * N := by
            calc _ ≤ ∑ _v : Fin n₁, k := Finset.sum_le_sum (fun _ _ => Nat.sub_le _ _)
              _ = n₁ * k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
              _ ≤ N * N := Nat.mul_le_mul hn₁ hkN
          omega
        have hS2_le : S2 ≤ 2 * N * N := by
          have hG2 : ∑ v : Fin n₂, (k - if up then PEqualNP.Outside.L_pcx_625.upSlack G₂ o₂ H₂ v else PEqualNP.Outside.L_pcx_625.downSlack G₂ o₂ H₂ v) ≤ N * N := by
            calc _ ≤ ∑ _v : Fin n₂, k := Finset.sum_le_sum (fun _ _ => Nat.sub_le _ _)
              _ = n₂ * k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
              _ ≤ N * N := Nat.mul_le_mul hn₂ hkN
          omega
        have h12 := (hpath up k hk1 hkN S1 hS1_le).mp ((hpath_char n₁ G₁ o₁ H₁ hn₁ hc₁ hHo₁ hH₁ up k hk1 hkN S1).mpr le_rfl)
        have hle21 : S2 ≤ S1 := (hpath_char n₂ G₂ o₂ H₂ hn₂ hc₂ hHo₂ hH₂ up k hk1 hkN S1).mp h12
        have h21 := (hpath up k hk1 hkN S2 hS2_le).mpr ((hpath_char n₂ G₂ o₂ H₂ hn₂ hc₂ hHo₂ hH₂ up k hk1 hkN S2).mpr le_rfl)
        have hle12 : S1 ≤ S2 := (hpath_char n₁ G₁ o₁ H₁ hn₁ hc₁ hHo₁ hH₁ up k hk1 hkN S2).mp h21
        omega
    -- Now transfer any glued context walk between (G₁, o₁, H₁) and (G₂, o₂, H₂)!
    have htransfer : ∀ (nA nB : ℕ) (GA : SimpleGraph (Fin nA)) (GB : SimpleGraph (Fin nB))
        (oA : Fin nA) (oB : Fin nB) (HA : Fin nA → ℤ) (HB : Fin nB → ℤ),
        GA.Connected → GB.Connected → HA oA = 0 → HB oB = 0 →
        (∀ v w, GA.Adj v w → |HA v - HA w| = 1) →
        (∀ v w, GB.Adj v w → |HB v - HB w| = 1) →
        (∀ k : ℕ, ∑ v : Fin nA, (k - PEqualNP.Outside.L_pcx_625.upSlack GA oA HA v) =
                  ∑ v : Fin nB, (k - PEqualNP.Outside.L_pcx_625.upSlack GB oB HB v)) →
        (∀ k : ℕ, ∑ v : Fin nA, (k - PEqualNP.Outside.L_pcx_625.downSlack GA oA HA v) =
                  ∑ v : Fin nB, (k - PEqualNP.Outside.L_pcx_625.downSlack GB oB HB v)) →
        ∀ m (E : SimpleGraph (Option (Fin m))) c goal B,
          test nA GA oA HA m E.Adj c goal B → test nB GB oB HB m E.Adj c goal B := by
      intro nA nB GA GB oA oB HA HB hcA hcB hHoA hHoB hHA hHB hupEq hdnEq m E c goal B
      rintro ⟨t, htB, f, hf0, hfport, hfprop, hfstep⟩
      let EA := PEqualNP.Outside.L_pcx_625.gluedAdj GA oA E.Adj
      let EB := PEqualNP.Outside.L_pcx_625.gluedAdj GB oB E.Adj
      have hpropA : ∀ h ≤ t, ∀ x y, EA x y → f h x ≠ f h y := by
        intro h hh x y hxy
        rcases hxy with ⟨u, v, rfl, rfl, hadj⟩ | ⟨i, j, rfl, rfl, he⟩
        · exact (hfprop h hh).1 u v hadj
        · exact (hfprop h hh).2 i j he
      obtain ⟨hcolA, hedgeA, hcycA, hsumA⟩ := PEqualNP.Outside.L_pcx_625.walk_lift_props EA
        (PEqualNP.Outside.L_pcx_625.gluedAdj_irrefl GA oA E.Adj E.loopless.irrefl) t f hpropA hfstep
      let ΔA := PEqualNP.Outside.L_pcx_625.liftWalk (f 0) f t
      let k0 : ℤ := ΔA (.inl oA)
      let f0B : Sum (Fin nB) (Fin m) → Fin 3 := fun x =>
        match x with
        | .inl v => Fin.ofNat 3 (((HB v) % 3).toNat)
        | .inr j => c (some j)
      have hf0B_o : f0B (.inl oB) = c none := by
        have h1 : f 0 (.inl oA) = c none := (hfport none).1
        rw [hf0 oA, hHoA] at h1
        simpa [f0B, hHoB] using h1
      have hpf0B : ∀ x y, EB x y → f0B x ≠ f0B y := by
        rintro x y (⟨u, v, rfl, rfl, hadj⟩ | ⟨i, j, rfl, rfl, he⟩)
        · have h1 := hHB u v hadj; rw [abs_eq (by omega)] at h1
          intro heq
          have hu : ((f0B (.inl u)).val : ℤ) = (HB u) % 3 := by
            simp only [f0B, Fin.val_ofNat]
            have := Int.emod_nonneg (HB u) (by omega : (3 : ℤ) ≠ 0)
            have := Int.emod_lt_of_pos (HB u) (by omega : (0 : ℤ) < 3); omega
          have hv : ((f0B (.inl v)).val : ℤ) = (HB v) % 3 := by
            simp only [f0B, Fin.val_ofNat]
            have := Int.emod_nonneg (HB v) (by omega : (3 : ℤ) ≠ 0)
            have := Int.emod_lt_of_pos (HB v) (by omega : (0 : ℤ) < 3); omega
          rw [heq] at hu; rcases h1 with h | h <;> omega
        · have hfi : f0B (i.elim (.inl oB) Sum.inr) = c i := by cases i with | none => exact hf0B_o | some _ => rfl
          have hfj : f0B (j.elim (.inl oB) Sum.inr) = c j := by cases j with | none => exact hf0B_o | some _ => rfl
          rw [hfi, hfj, ← (hfport i).1, ← (hfport j).1]
          exact (hfprop 0 (Nat.zero_le t)).2 i j he
      let ΔB : Sum (Fin nB) (Fin m) → ℤ := fun x =>
        match x with
        | .inl v => if 0 ≤ k0 then ((k0.toNat - PEqualNP.Outside.L_pcx_625.upSlack GB oB HB v : ℕ) : ℤ)
                    else -(((-k0).toNat - PEqualNP.Outside.L_pcx_625.downSlack GB oB HB v : ℕ) : ℤ)
        | .inr j => ΔA (.inr j)
      have hΔB_o : ΔB (.inl oB) = k0 := by
        simp only [ΔB, PEqualNP.Outside.L_pcx_625.upSlack_self GB oB HB hHoB,
          PEqualNP.Outside.L_pcx_625.downSlack_self GB oB HB hHoB, Nat.sub_zero]
        split_ifs <;> omega
      have hΔBedge : ∀ x y, PEqualNP.Outside.L_pcx_625.zeroEdge EB f0B x y → ΔB y ≤ ΔB x ∧ ΔB x ≤ ΔB y + 1 := by
        rintro x y ⟨⟨u, v, rfl, rfl, hadj⟩ | ⟨i, j, rfl, rfl, he⟩, hcol⟩
        · have h1 := hHB u v hadj; rw [abs_eq (by omega)] at h1
          have hu : ((f0B (.inl u)).val : ℤ) = (HB u) % 3 := by
            simp only [f0B, Fin.val_ofNat]
            have := Int.emod_nonneg (HB u) (by omega : (3 : ℤ) ≠ 0)
            have := Int.emod_lt_of_pos (HB u) (by omega : (0 : ℤ) < 3); omega
          have hv : ((f0B (.inl v)).val : ℤ) = (HB v) % 3 := by
            simp only [f0B, Fin.val_ofNat]
            have := Int.emod_nonneg (HB v) (by omega : (3 : ℤ) ≠ 0)
            have := Int.emod_lt_of_pos (HB v) (by omega : (0 : ℤ) < 3); omega
          have huv : HB v = HB u + 1 := by rcases h1 with h | h <;> omega
          simp only [ΔB]
          split_ifs
          · have hs := PEqualNP.Outside.L_pcx_625.upSlack_adj hcB oB hHoB hHB hadj huv; omega
          · have hs := PEqualNP.Outside.L_pcx_625.downSlack_adj hcB oB hHoB hHB hadj huv; omega
        · have hfi : f0B (i.elim (.inl oB) Sum.inr) = f 0 (i.elim (.inl oA) Sum.inr) := by
            rw [(hfport i).1]; cases i with | none => exact hf0B_o | some _ => rfl
          have hfj : f0B (j.elim (.inl oB) Sum.inr) = f 0 (j.elim (.inl oA) Sum.inr) := by
            rw [(hfport j).1]; cases j with | none => exact hf0B_o | some _ => rfl
          rw [hfi, hfj] at hcol
          have h1 := hedgeA (i.elim (.inl oA) Sum.inr) (j.elim (.inl oA) Sum.inr) ⟨Or.inr ⟨i, j, rfl, rfl, he⟩, hcol⟩
          have hDi : ΔB (i.elim (.inl oB) Sum.inr) = ΔA (i.elim (.inl oA) Sum.inr) := by
            cases i <;> simp [ΔB, hΔB_o, k0]
          have hDj : ΔB (j.elim (.inl oB) Sum.inr) = ΔA (j.elim (.inl oA) Sum.inr) := by
            cases j <;> simp [ΔB, hΔB_o, k0]
          rw [hDi, hDj]; exact h1
      have hΔBcyc : ∀ x, PEqualNP.Outside.L_pcx_625.onZeroCycle EB f0B x → ΔB x = 0 := by
        intro x hcyc
        have h1 := PEqualNP.Outside.L_pcx_625.onZeroCycle_glued_to_E hHB (fun _ => rfl) hcyc
        have hfeq : (fun k : Option (Fin m) => f0B (k.elim (.inl oB) Sum.inr)) =
            (fun k : Option (Fin m) => f 0 (k.elim (.inl oA) Sum.inr)) := by
          funext k; rw [(hfport k).1]; cases k with | none => exact hf0B_o | some _ => rfl
        cases x with
        | inl v =>
          have hEcyc := h1.1 v rfl
          rw [hfeq] at hEcyc
          have hAcyc : PEqualNP.Outside.L_pcx_625.onZeroCycle EA (f 0) (.inl oA) :=
            PEqualNP.Outside.L_pcx_625.onZeroCycle_E_to_glued hEcyc
          have hk0_zero : k0 = 0 := hcycA (.inl oA) hAcyc
          simp [ΔB, hk0_zero]
        | inr j =>
          have hEcyc := h1.2 j rfl
          rw [hfeq] at hEcyc
          have hAcyc : PEqualNP.Outside.L_pcx_625.onZeroCycle EA (f 0) (.inr j) :=
            PEqualNP.Outside.L_pcx_625.onZeroCycle_E_to_glued hEcyc
          exact hcycA (.inr j) hAcyc
      obtain ⟨g, hg0, hgend, hgprop, hgstep⟩ := PEqualNP.Outside.L_pcx_625.monotone_walk_of_delta EB
        (PEqualNP.Outside.L_pcx_625.gluedAdj_symm GB oB E.Adj (fun i j => E.adj_comm i j)) f0B hpf0B ΔB hΔBedge hΔBcyc
      have hsumB_le : ∑ x : Sum (Fin nB) (Fin m), (ΔB x).natAbs ≤ t := by
        rw [Fintype.sum_sum_type] at hsumA ⊢
        have hG_le : ∑ v : Fin nB, (ΔB (.inl v)).natAbs ≤ ∑ v : Fin nA, (ΔA (.inl v)).natAbs := by
          have hΔGA : ∀ u w, GA.Adj u w → HA w = HA u + 1 → ΔA (.inl w) ≤ ΔA (.inl u) ∧ ΔA (.inl u) ≤ ΔA (.inl w) + 1 := by
            intro u w hadj huw
            apply hedgeA (.inl u) (.inl w)
            refine ⟨Or.inl ⟨u, w, rfl, rfl, hadj⟩, ?_⟩
            rw [hf0 u, hf0 w]; simp only [Fin.val_ofNat]
            have := Int.emod_nonneg (HA u) (by omega : (3 : ℤ) ≠ 0)
            have := Int.emod_lt_of_pos (HA u) (by omega : (0 : ℤ) < 3)
            have := Int.emod_nonneg (HA w) (by omega : (3 : ℤ) ≠ 0)
            have := Int.emod_lt_of_pos (HA w) (by omega : (0 : ℤ) < 3); omega
          by_cases hk0 : 0 ≤ k0
          · have h1 : ∑ v : Fin nB, (ΔB (.inl v)).natAbs = ∑ v : Fin nB, (k0.toNat - PEqualNP.Outside.L_pcx_625.upSlack GB oB HB v) := by
              apply Finset.sum_congr rfl; intro v _; simp [ΔB, hk0]
            rw [h1, ← hupEq k0.toNat]
            apply Finset.sum_le_sum; intro v _
            have hdl := (PEqualNP.Outside.L_pcx_625.delta_lower_upSlack hcA oA hHoA hHA hΔGA v).1
            omega
          · have h1 : ∑ v : Fin nB, (ΔB (.inl v)).natAbs = ∑ v : Fin nB, ((-k0).toNat - PEqualNP.Outside.L_pcx_625.downSlack GB oB HB v) := by
              apply Finset.sum_congr rfl; intro v _; simp [ΔB, hk0]
            rw [h1, ← hdnEq (-k0).toNat]
            apply Finset.sum_le_sum; intro v _
            have hdl := (PEqualNP.Outside.L_pcx_625.delta_lower_upSlack hcA oA hHoA hHA hΔGA v).2
            omega
        have hE_eq : ∑ j : Fin m, (ΔB (.inr j)).natAbs = ∑ j : Fin m, (ΔA (.inr j)).natAbs := rfl
        have hsumA' : (∑ v : Fin nA, (ΔA (.inl v)).natAbs) + (∑ j : Fin m, (ΔA (.inr j)).natAbs) ≤ t := hsumA
        omega
      refine ⟨∑ x : Sum (Fin nB) (Fin m), (ΔB x).natAbs, le_trans hsumB_le htB, g, ?_, ?_, ?_, hgstep⟩
      · intro v; rw [hg0]
      · intro i
        refine ⟨?_, ?_⟩
        · rw [hg0]; cases i with | none => exact hf0B_o | some _ => rfl
        · rw [hgend]
          have hfi : f0B (i.elim (.inl oB) Sum.inr) = f 0 (i.elim (.inl oA) Sum.inr) := by
            rw [(hfport i).1]; cases i with | none => exact hf0B_o | some _ => rfl
          have hDi : ΔB (i.elim (.inl oB) Sum.inr) = ΔA (i.elim (.inl oA) Sum.inr) := by
            cases i <;> simp [ΔB, hΔB_o, k0]
          have hcol_eq : PEqualNP.Outside.L_pcx_625.col f0B (i.elim (.inl oB) Sum.inr) (ΔB (i.elim (.inl oB) Sum.inr)) =
              PEqualNP.Outside.L_pcx_625.col (f 0) (i.elim (.inl oA) Sum.inr) (ΔA (i.elim (.inl oA) Sum.inr)) := by
            unfold PEqualNP.Outside.L_pcx_625.col; rw [hfi, hDi]
          rw [hcol_eq, hcolA, (hfport i).2]
      · intro h hh
        exact ⟨fun u v hadj => hgprop h hh (.inl u) (.inl v) (Or.inl ⟨u, v, rfl, rfl, hadj⟩),
          fun i j he => hgprop h hh _ _ (Or.inr ⟨i, j, rfl, rfl, he⟩)⟩
    intro m E c goal B _
    exact ⟨htransfer n₁ n₂ G₁ G₂ o₁ o₂ H₁ H₂ hc₁ hc₂ hHo₁ hHo₂ hH₁ hH₂
        (fun k => hslack_eq true k) (fun k => hslack_eq false k) m E c goal B,
      htransfer n₂ n₁ G₂ G₁ o₂ o₁ H₂ H₁ hc₂ hc₁ hHo₂ hHo₁ hH₂ hH₁
        (fun k => (hslack_eq true k).symm) (fun k => (hslack_eq false k).symm) m E c goal B⟩
  · intro hall up k _ _ B _
    let E : SimpleGraph (Option (Fin (3 * N))) :=
      { Adj := path
        symm := ⟨fun i j h => by simp [path, Nat.dist_comm] at h ⊢; exact h⟩
        loopless := ⟨fun i h => by simp [path] at h⟩ }
    exact hall (3 * N) E (fun i => colour up (idx i)) (fun i => colour up (idx i + 2 * (k - idx i))) B
      (by cases up <;> simp [colour, idx])


