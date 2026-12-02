import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_626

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

def pv (u : ℕ) : ℕ := if u = 2 then 1 else if u = 3 then 2 else 0

def dep (u : ℕ) : ℕ := if u = 0 then 0 else if u = 2 then 2 else if u = 3 then 3 else 1

def tree (r : ℕ) : SimpleGraph (Fin (4*r+4)) where
  Adj u w := (u.val ≠ 0 ∧ w.val = pv u.val) ∨ (w.val ≠ 0 ∧ u.val = pv w.val)
  symm := ⟨fun u w h => by tauto⟩
  loopless := ⟨fun u h => by
    unfold pv at h
    split_ifs at h <;> omega⟩

lemma tree_adj {r : ℕ} (u w : Fin (4*r+4)) :
    (tree r).Adj u w ↔ (u.val ≠ 0 ∧ w.val = pv u.val) ∨ (w.val ≠ 0 ∧ u.val = pv w.val) := Iff.rfl

def hgt (r : ℕ) (w : ℤ) (u : ℕ) : ℤ :=
  if u = 0 then 0 else if u = 1 then 1 else if u = 2 then 0 else if u = 3 then w
  else if u < 2*r+4 then -1 else 1

def upS (r : ℕ) (w : ℤ) (u : ℕ) : ℤ :=
  if u = 0 then 0 else if u = 1 then 1 else if u = 2 then 1 else if u = 3 then (3+w)/2
  else if u < 2*r+4 then 0 else 1

def dnS (r : ℕ) (w : ℤ) (u : ℕ) : ℤ :=
  if u = 0 then 0 else if u = 1 then 0 else if u = 2 then 1 else if u = 3 then (3-w)/2
  else if u < 2*r+4 then 1 else 0

def kap (k a b : ℤ) : ℕ := (k-a).toNat + (-k-b).toNat

def Dk (r : ℕ) (w k : ℤ) (u : Fin (4*r+4)) : ℤ :=
  max (k - upS r w u.val) (min (k + dnS r w u.val) 0)

def Sk (r : ℕ) (k w : ℤ) : ℕ := ∑ u : Fin (4*r+4), kap k (upS r w u.val) (dnS r w u.val)

lemma hgt_adj {r : ℕ} {w : ℤ} (hw : w = -1 ∨ w = 1) {a b : ℕ} (hab : (a ≠ 0 ∧ b = pv a) ∨ (b ≠ 0 ∧ a = pv b)) :
    hgt r w a - hgt r w b = 1 ∨ hgt r w a - hgt r w b = -1 := by
  unfold hgt pv at *
  split_ifs at * <;> omega

lemma slack_step {r : ℕ} {w : ℤ} (hw : w = -1 ∨ w = 1) {a b : ℕ}
    (hab : (a ≠ 0 ∧ b = pv a) ∨ (b ≠ 0 ∧ a = pv b)) (hh : hgt r w b = hgt r w a + 1) :
    (upS r w b = upS r w a + 1 ∧ dnS r w b = dnS r w a) ∨
    (upS r w b = upS r w a ∧ dnS r w b + 1 = dnS r w a) := by
  unfold hgt pv upS dnS at *
  split_ifs at * <;> omega

lemma slack_nonneg {r : ℕ} {w : ℤ} (hw : w = -1 ∨ w = 1) (a : ℕ) :
    0 ≤ upS r w a ∧ 0 ≤ dnS r w a := by
  unfold upS dnS
  split_ifs <;> omega

lemma Dk_edge {r : ℕ} {w : ℤ} (hw : w = -1 ∨ w = 1) (k : ℤ) {u v : Fin (4*r+4)}
    (hadj : (tree r).Adj u v) (hh : hgt r w v.val = hgt r w u.val + 1) :
    Dk r w k v ≤ Dk r w k u ∧ Dk r w k u ≤ Dk r w k v + 1 := by
  have := slack_step (r := r) hw hadj hh
  unfold Dk
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

lemma Dk_abs {r : ℕ} {w : ℤ} (hw : w = -1 ∨ w = 1) (k : ℤ) (u : Fin (4*r+4)) :
    (Dk r w k u).natAbs = kap k (upS r w u.val) (dnS r w u.val) := by
  have := slack_nonneg (r := r) hw u.val
  unfold Dk kap
  omega

lemma Dk_o {r : ℕ} (w k : ℤ) : Dk r w k ⟨0, by omega⟩ = k := by
  unfold Dk upS dnS
  simp only [ite_true]
  omega

lemma kap_le {k a b d : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : k - a ≤ d) (h2 : d ≤ k + b) :
    kap k a b ≤ d.natAbs := by
  unfold kap; omega

lemma Sk_eq (r : ℕ) (k w : ℤ) :
    Sk r k w = kap k 0 0 + kap k 1 0 + kap k 1 1 + kap k ((3+w)/2) ((3-w)/2)
      + 2*r*kap k 0 1 + 2*r*kap k 1 0 := by
  unfold Sk
  rw [Fin.sum_univ_eq_sum_range (fun i => kap k (upS r w i) (dnS r w i)) (4*r+4)]
  rw [show 4*r+4 = (4+2*r)+2*r by ring, Finset.sum_range_add, Finset.sum_range_add]
  have hA : ∑ x ∈ Finset.range 4, kap k (upS r w x) (dnS r w x) =
      kap k 0 0 + kap k 1 0 + kap k 1 1 + kap k ((3+w)/2) ((3-w)/2) := by
    simp [Finset.sum_range_succ, upS, dnS]
  have hB : ∑ x ∈ Finset.range (2*r), kap k (upS r w (4+x)) (dnS r w (4+x)) = 2*r*kap k 0 1 := by
    rw [Finset.sum_congr rfl (g := fun _ => kap k 0 1)]
    · simp
    · intro x hx
      rw [Finset.mem_range] at hx
      unfold upS dnS
      split_ifs <;> first | rfl | omega
  have hC : ∑ x ∈ Finset.range (2*r), kap k (upS r w (4+2*r+x)) (dnS r w (4+2*r+x)) = 2*r*kap k 1 0 := by
    rw [Finset.sum_congr rfl (g := fun _ => kap k 1 0)]
    · simp
    · intro x hx
      unfold upS dnS
      split_ifs <;> first | rfl | omega
  rw [hA, hB, hC]

lemma Sk_two_H (r : ℕ) : Sk r 2 (-1) = 6*r+5 := by
  rw [Sk_eq]; simp [kap]; ring

lemma Sk_two_J (r : ℕ) : Sk r 2 1 = 6*r+4 := by
  rw [Sk_eq]; simp [kap]; ring

lemma tree_mk {r : ℕ} {a b : Fin (4*r+4)} (h1 : a.val ≠ 0) (h2 : b.val = pv a.val) :
    (tree r).Adj a b ∧ (tree r).Adj b a := ⟨Or.inl ⟨h1, h2⟩, Or.inr ⟨h1, h2⟩⟩

lemma tree_reach (r : ℕ) (u : Fin (4*r+4)) : (tree r).Reachable ⟨0, by omega⟩ u := by
  have hq := (tree_mk (r := r) (a := ⟨1, by omega⟩) (b := ⟨0, by omega⟩) (by simp) (by simp [pv])).2
  have hp := (tree_mk (r := r) (a := ⟨2, by omega⟩) (b := ⟨1, by omega⟩) (by simp) (by simp [pv])).2
  have hv := (tree_mk (r := r) (a := ⟨3, by omega⟩) (b := ⟨2, by omega⟩) (by simp) (by simp [pv])).2
  by_cases h0 : u.val = 0
  · have : u = ⟨0, by omega⟩ := Fin.ext h0
    rw [this]
  by_cases h2 : u.val = 2
  · have : u = ⟨2, by omega⟩ := Fin.ext h2
    rw [this]; exact hq.reachable.trans hp.reachable
  by_cases h3 : u.val = 3
  · have : u = ⟨3, by omega⟩ := Fin.ext h3
    rw [this]; exact (hq.reachable.trans hp.reachable).trans hv.reachable
  · exact (tree_mk (r := r) (a := u) (b := ⟨0, by omega⟩) h0 (by simp [pv, h2, h3])).2.reachable

lemma tree_conn (r : ℕ) : (tree r).Connected := by
  have : Nonempty (Fin (4*r+4)) := ⟨⟨0, by omega⟩⟩
  exact ⟨fun a b => (tree_reach r a).symm.trans (tree_reach r b)⟩

lemma pv_lt (r : ℕ) (x : ℕ) : pv x < 4*r+4 := by unfold pv; split_ifs <;> omega

lemma tree_card (r : ℕ) : Nat.card (tree r).edgeSet + 1 = Nat.card (Fin (4*r+4)) := by
  let o : Fin (4*r+4) := ⟨0, by omega⟩
  let φ : {u : Fin (4*r+4) // u ≠ o} → (tree r).edgeSet := fun u =>
    ⟨s(u.1, ⟨pv u.1.val, pv_lt r _⟩), (SimpleGraph.mem_edgeSet _).mpr
      (Or.inl ⟨fun h => u.2 (Fin.ext h), rfl⟩)⟩
  have hφ : Function.Bijective φ := by
    constructor
    · intro a b hab
      have h := congrArg Subtype.val hab
      simp only [φ, Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Subtype.ext h1
      · exfalso
        have e1 := congrArg Fin.val h1
        have e2 := congrArg Fin.val h2
        have na : a.1.val ≠ 0 := fun h => a.2 (Fin.ext h)
        have nb : b.1.val ≠ 0 := fun h => b.2 (Fin.ext h)
        simp only at e1 e2
        unfold pv at e1 e2
        split_ifs at e1 e2 <;> omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | h x y =>
        rw [SimpleGraph.mem_edgeSet] at he
        rcases he with ⟨hx, hy⟩ | ⟨hy, hx⟩
        · refine ⟨⟨x, fun h => hx (by rw [h])⟩, ?_⟩
          apply Subtype.ext
          simp only [φ]
          congr 1
          exact Fin.ext hy.symm
        · refine ⟨⟨y, fun h => hy (by rw [h])⟩, ?_⟩
          apply Subtype.ext
          simp only [φ]
          rw [Sym2.eq_swap]
          congr 1
          exact Fin.ext hx.symm
  rw [← Nat.card_congr (Equiv.ofBijective φ hφ), Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  omega

lemma tree_isTree (r : ℕ) : (tree r).IsTree :=
  SimpleGraph.isTree_iff_connected_and_card.mpr ⟨tree_conn r, tree_card r⟩

lemma dep_adj {r : ℕ} {a b : Fin (4*r+4)} (h : (tree r).Adj a b) : dep b.val ≤ dep a.val + 1 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> unfold dep pv at * <;> split_ifs at * <;> omega

lemma dep_walk {r : ℕ} {a b : Fin (4*r+4)} (p : (tree r).Walk a b) :
    dep b.val ≤ dep a.val + p.length := by
  induction p with
  | nil => simp
  | @cons x y z h p ih =>
    have := dep_adj h
    simp only [SimpleGraph.Walk.length_cons]
    omega

lemma tree_dist_le (r : ℕ) (u : Fin (4*r+4)) : (tree r).dist ⟨0, by omega⟩ u ≤ 3 := by
  have hq := (tree_mk (r := r) (a := ⟨1, by omega⟩) (b := ⟨0, by omega⟩) (by simp) (by simp [pv])).2
  have hp := (tree_mk (r := r) (a := ⟨2, by omega⟩) (b := ⟨1, by omega⟩) (by simp) (by simp [pv])).2
  have hv := (tree_mk (r := r) (a := ⟨3, by omega⟩) (b := ⟨2, by omega⟩) (by simp) (by simp [pv])).2
  by_cases h0 : u.val = 0
  · have : u = ⟨0, by omega⟩ := Fin.ext h0
    rw [this]; simp
  by_cases h2 : u.val = 2
  · have : u = ⟨2, by omega⟩ := Fin.ext h2
    rw [this]
    exact le_trans (SimpleGraph.dist_le (SimpleGraph.Walk.cons hq (SimpleGraph.Walk.cons hp .nil))) (by show 2 ≤ 3; omega)
  by_cases h3 : u.val = 3
  · have : u = ⟨3, by omega⟩ := Fin.ext h3
    rw [this]
    exact le_trans (SimpleGraph.dist_le (SimpleGraph.Walk.cons hq (SimpleGraph.Walk.cons hp
      (SimpleGraph.Walk.cons hv .nil)))) (by show 3 ≤ 3; omega)
  · have ha := (tree_mk (r := r) (a := u) (b := ⟨0, by omega⟩) h0 (by simp [pv, h2, h3])).2
    exact le_trans (SimpleGraph.dist_le (SimpleGraph.Walk.cons ha .nil))
      (by show 1 ≤ 3; omega)

lemma tree_dist_v (r : ℕ) : (tree r).dist ⟨0, by omega⟩ ⟨3, by omega⟩ = 3 := by
  apply le_antisymm (tree_dist_le r _)
  obtain ⟨p, hp⟩ := (tree_conn r).exists_walk_length_eq_dist (⟨0, by omega⟩ : Fin (4*r+4)) ⟨3, by omega⟩
  have h := dep_walk p
  have e3 : dep (⟨3, by omega⟩ : Fin (4*r+4)).val = 3 := rfl
  have e0 : dep (⟨0, by omega⟩ : Fin (4*r+4)).val = 0 := rfl
  rw [e3, e0, hp] at h
  omega

lemma tree_leaf (r : ℕ) : ∃! w, (tree r).Adj ⟨3, by omega⟩ w := by
  refine ⟨⟨2, by omega⟩, Or.inl ⟨by simp, by simp [pv]⟩, ?_⟩
  intro y hy
  apply Fin.ext
  rcases hy with ⟨_, h⟩ | ⟨_, h⟩
  · simp [pv] at h; simpa using h
  · simp only at h; unfold pv at h; split_ifs at h <;> omega

lemma hgt_unit {r : ℕ} {w : ℤ} (hw : w = -1 ∨ w = 1) (u v : Fin (4*r+4)) (h : (tree r).Adj u v) :
    |hgt r w u.val - hgt r w v.val| = 1 := by
  rcases hgt_adj (r := r) hw h with e | e <;> rw [e] <;> norm_num

lemma host_bounds {r : ℕ} {w : ℤ} (hw : w = -1 ∨ w = 1) (D : Fin (4*r+4) → ℤ)
    (hD : ∀ u v, (tree r).Adj u v → hgt r w v.val = hgt r w u.val + 1 → D v ≤ D u ∧ D u ≤ D v + 1)
    (u : Fin (4*r+4)) :
    D ⟨0, by omega⟩ - upS r w u.val ≤ D u ∧ D u ≤ D ⟨0, by omega⟩ + dnS r w u.val := by
  have hq := hD ⟨0, by omega⟩ ⟨1, by omega⟩
    (tree_mk (r := r) (a := ⟨1, by omega⟩) (b := ⟨0, by omega⟩) (by simp) (by simp [pv])).2
    (by simp [hgt])
  have hp := hD ⟨2, by omega⟩ ⟨1, by omega⟩
    (tree_mk (r := r) (a := ⟨2, by omega⟩) (b := ⟨1, by omega⟩) (by simp) (by simp [pv])).1
    (by simp [hgt])
  have hpq := hp
  by_cases h0 : u.val = 0
  · have e : D u = D ⟨0, by omega⟩ := congrArg D (Fin.ext h0)
    unfold upS dnS; split_ifs <;> omega
  by_cases h1 : u.val = 1
  · have := hD ⟨0, by omega⟩ u (tree_mk (r := r) (a := u) (b := ⟨0, by omega⟩) h0 (by simp [pv, h1])).2
      (by simp [hgt, h1])
    unfold upS dnS; split_ifs <;> omega
  by_cases h2 : u.val = 2
  · have := hD u ⟨1, by omega⟩ (tree_mk (r := r) (a := u) (b := ⟨1, by omega⟩) h0 (by simp [pv, h2])).1
      (by simp [hgt, h2])
    unfold upS dnS; split_ifs <;> omega
  by_cases h3 : u.val = 3
  · rcases hw with rfl | rfl
    · have := hD u ⟨2, by omega⟩ (tree_mk (r := r) (a := u) (b := ⟨2, by omega⟩) h0 (by simp [pv, h3])).1
        (by simp [hgt, h3])
      unfold upS dnS; split_ifs <;> omega
    · have := hD ⟨2, by omega⟩ u (tree_mk (r := r) (a := u) (b := ⟨2, by omega⟩) h0 (by simp [pv, h3])).2
        (by simp [hgt, h3])
      unfold upS dnS; split_ifs <;> omega
  have hadj := tree_mk (r := r) (a := u) (b := ⟨0, by omega⟩) h0 (by simp [pv, h2, h3])
  by_cases hl : u.val < 2*r+4
  · have := hD u ⟨0, by omega⟩ hadj.1 (by simp [hgt, h0, h1, h2, h3, hl])
    unfold upS dnS; split_ifs <;> omega
  · have := hD ⟨0, by omega⟩ u hadj.2 (by simp [hgt, h0, h1, h2, h3, hl])
    unfold upS dnS; split_ifs <;> omega

lemma ineq_HJ (r : ℕ) (hr : 1 ≤ r) (k0 : ℤ) :
    ∃ s : ℤ, s.natAbs ≤ 1 ∧ Sk r (k0 - 3*s) 1 + 3*(r-1)*s.natAbs ≤ Sk r k0 (-1) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r-1, by omega⟩
  by_cases hk : k0 ≤ -2
  · refine ⟨-1, by norm_num, ?_⟩
    rw [Sk_eq, Sk_eq]
    have hb : kap (k0 - 3*(-1)) 0 1 + kap (k0 - 3*(-1)) 1 0 + 2 ≤ kap k0 0 1 + kap k0 1 0 := by
      unfold kap; omega
    have hc : kap (k0 - 3*(-1)) 0 0 + kap (k0 - 3*(-1)) 1 0 + kap (k0 - 3*(-1)) 1 1 +
        kap (k0 - 3*(-1)) ((3+1)/2) ((3-1)/2) ≤
        kap k0 0 0 + kap k0 1 0 + kap k0 1 1 + kap k0 ((3+(-1))/2) ((3-(-1))/2) + 4 := by
      unfold kap; norm_num; omega
    have hm := Nat.mul_le_mul_left (2*(r'+1)) hb
    simp only [Int.natAbs_neg, Int.natAbs_one, mul_one, Nat.add_sub_cancel] at hm ⊢
    nlinarith
  · refine ⟨0, by norm_num, ?_⟩
    simp only [mul_zero, sub_zero, Int.natAbs_zero, add_zero]
    rw [Sk_eq, Sk_eq]
    have : kap k0 ((3+1)/2) ((3-1)/2) ≤ kap k0 ((3+(-1))/2) ((3-(-1))/2) := by
      unfold kap; norm_num; omega
    omega

lemma ineq_JH (r : ℕ) (hr : 1 ≤ r) (k0 : ℤ) :
    ∃ s : ℤ, s.natAbs ≤ 1 ∧ Sk r (k0 - 3*s) (-1) + 3*(r-1)*s.natAbs ≤ Sk r k0 1 := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r-1, by omega⟩
  by_cases hk : 2 ≤ k0
  · refine ⟨1, by norm_num, ?_⟩
    rw [Sk_eq, Sk_eq]
    have hb : kap (k0 - 3*1) 0 1 + kap (k0 - 3*1) 1 0 + 2 ≤ kap k0 0 1 + kap k0 1 0 := by
      unfold kap; omega
    have hc : kap (k0 - 3*1) 0 0 + kap (k0 - 3*1) 1 0 + kap (k0 - 3*1) 1 1 +
        kap (k0 - 3*1) ((3+(-1))/2) ((3-(-1))/2) ≤
        kap k0 0 0 + kap k0 1 0 + kap k0 1 1 + kap k0 ((3+1)/2) ((3-1)/2) + 4 := by
      unfold kap; norm_num; omega
    have hm := Nat.mul_le_mul_left (2*(r'+1)) hb
    simp only [Int.natAbs_one, mul_one, Nat.add_sub_cancel] at hm hb hc ⊢
    nlinarith
  · refine ⟨0, by norm_num, ?_⟩
    simp only [mul_zero, sub_zero, Int.natAbs_zero, add_zero]
    rw [Sk_eq, Sk_eq]
    have : kap k0 ((3+(-1))/2) ((3-(-1))/2) ≤ kap k0 ((3+1)/2) ((3-1)/2) := by
      unfold kap; norm_num; omega
    omega

def testP (n : ℕ) (G : SimpleGraph (Fin n)) (o : Fin n) (H : Fin n → ℤ)
    (m : ℕ) (edge : Option (Fin m) → Option (Fin m) → Prop)
    (c goal : Option (Fin m) → Fin 3) (B : ℕ) : Prop :=
  let port : Option (Fin m) → Sum (Fin n) (Fin m) := fun i => i.elim (.inl o) Sum.inr
  ∃ t ≤ B, ∃ f : ℕ → Sum (Fin n) (Fin m) → Fin 3,
    (∀ v, f 0 (.inl v) = Fin.ofNat 3 (((H v) % 3).toNat)) ∧
    (∀ i, f 0 (port i) = c i ∧ f t (port i) = goal i) ∧
    (∀ h ≤ t, (∀ v w, G.Adj v w → f h (.inl v) ≠ f h (.inl w)) ∧
      ∀ i j, edge i j → f h (port i) ≠ f h (port j)) ∧
    ∀ h < t, ∃ v, f h v ≠ f (h+1) v ∧ ∀ w, w ≠ v → f h w = f (h+1) w

lemma host_zero {n m : ℕ} {G : SimpleGraph (Fin n)} {o : Fin n}
    {E : Option (Fin m) → Option (Fin m) → Prop} {Hh : Fin n → ℤ}
    {f0 : Sum (Fin n) (Fin m) → Fin 3}
    (hf0 : ∀ v, f0 (.inl v) = Fin.ofNat 3 (((Hh v) % 3).toNat)) {u w : Fin n}
    (hadj : G.Adj u w) (huw : Hh w = Hh u + 1) :
    zeroEdge (gluedAdj G o E) f0 (.inl u) (.inl w) := by
  refine ⟨Or.inl ⟨u, w, rfl, rfl, hadj⟩, ?_⟩
  rw [hf0 u, hf0 w]; simp only [Fin.val_ofNat]
  have := Int.emod_nonneg (Hh u) (by omega : (3 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos (Hh u) (by omega : (0 : ℤ) < 3)
  have := Int.emod_nonneg (Hh w) (by omega : (3 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos (Hh w) (by omega : (0 : ℤ) < 3)
  omega

lemma col_rel {a b : ℤ} (hab : |a - b| = 1)
    (hcol : (Fin.ofNat 3 ((b % 3).toNat)).val = ((Fin.ofNat 3 ((a % 3).toNat)).val + 1) % 3) :
    b = a + 1 := by
  simp only [Fin.val_ofNat] at hcol
  rw [abs_eq (by omega)] at hab
  have := Int.emod_nonneg a (by omega : (3 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos a (by omega : (0 : ℤ) < 3)
  have := Int.emod_nonneg b (by omega : (3 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos b (by omega : (0 : ℤ) < 3)
  omega

lemma col_ne_host {a b : ℤ} (hab : |a - b| = 1) :
    (Fin.ofNat 3 ((a % 3).toNat) : Fin 3) ≠ Fin.ofNat 3 ((b % 3).toNat) := by
  intro heq
  have h := congrArg Fin.val heq
  simp only [Fin.val_ofNat] at h
  rw [abs_eq (by omega)] at hab
  have := Int.emod_nonneg a (by omega : (3 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos a (by omega : (0 : ℤ) < 3)
  have := Int.emod_nonneg b (by omega : (3 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos b (by omega : (0 : ℤ) < 3)
  omega

lemma pot_path {V : Type*} {E : V → V → Prop} {f : V → Fin 3} (P : V → ℕ) (K : ℕ)
    (h : ∀ a b, zeroEdge E f a b → P a ≤ P b ∧ (P a < K → P a < P b))
    {a b : V} (hp : ZeroPath E f a b) : P a ≤ P b ∧ (P a < K → P a < P b) := by
  induction hp with
  | single he => exact h _ _ he
  | step he _ ih =>
    have h1 := h _ _ he
    exact ⟨le_trans h1.1 ih.1, fun hk => lt_of_lt_of_le (h1.2 hk) ih.1⟩

lemma rank_path {m : ℕ} {E : Option (Fin m) → Option (Fin m) → Prop} {c : Option (Fin m) → Fin 3}
    (rank : Option (Fin m) → ℕ)
    (hr : ∀ i j, E i j → ((c i).val + 1) % 3 = (c j).val → rank i < rank j)
    {a b : Option (Fin m)} (hp : ZeroPath E c a b) : rank a < rank b := by
  induction hp with
  | single he => exact hr _ _ he.1 he.2.symm
  | step he _ ih => exact lt_trans (hr _ _ he.1 he.2.symm) ih

def idx5 (i : Option (Fin 4)) : ℕ := i.elim 0 (fun j => j.val+1)
def five (i j : Option (Fin 4)) : Prop :=
  Nat.dist (idx5 i) (idx5 j) = 1 ∨ (idx5 i = 2 ∧ idx5 j = 4) ∨ (idx5 i = 4 ∧ idx5 j = 2)
def c5 (i : Option (Fin 4)) : Fin 3 := Fin.ofNat 3 (idx5 i)
def goal5 (i : Option (Fin 4)) : Fin 3 := Fin.ofNat 3 (idx5 i + 2*(2-idx5 i))
def g5 (i : Option (Fin 4)) : ℤ := i.elim 2 (fun j => if j.val = 0 then 1 else 0)
def P5 (i : Option (Fin 4)) : ℕ := i.elim 0 (fun j => if j.val = 0 then 1 else 2)

lemma five_symm : ∀ i j, five i j ↔ five j i := by unfold five idx5; decide
lemma five_irr : ∀ i, ¬ five i i := by unfold five idx5; decide
lemma five_proper : ∀ i j, five i j → c5 i ≠ c5 j := by unfold five idx5 c5; decide
lemma five_g5 : ∀ i j, five i j → (c5 j).val = ((c5 i).val + 1) % 3 →
    g5 j ≤ g5 i ∧ g5 i ≤ g5 j + 1 := by unfold five idx5 c5 g5; decide
lemma five_P5 : ∀ i j, five i j → (c5 j).val = ((c5 i).val + 1) % 3 →
    P5 i ≤ P5 j ∧ (P5 i < 2 → P5 i < P5 j) := by unfold five idx5 c5 P5; decide
lemma five_end : ∀ i, (Fin.ofNat 3 (((((c5 i).val : ℤ) + 2 * g5 i) % 3).toNat) : Fin 3) = goal5 i := by
  unfold c5 g5 goal5 idx5; decide

lemma five_nocyc_none : ¬ onZeroCycle five c5 none := by
  intro h
  have := (pot_path P5 2 (fun a b he => five_P5 a b he.1 he.2) h).2 (by decide)
  omega

lemma five_nocyc_x1 : ¬ onZeroCycle five c5 (some 0) := by
  intro h
  have := (pot_path P5 2 (fun a b he => five_P5 a b he.1 he.2) h).2 (by decide)
  omega

lemma gadget (r : ℕ) (w : ℤ) (hw : w = -1 ∨ w = 1) (B : ℕ) :
    testP (4*r+4) (tree r) ⟨0, by omega⟩ (fun u => hgt r w u.val) 4 five c5 goal5 B ↔
      Sk r 2 w + 1 ≤ B := by
  have hunit : ∀ u v, (tree r).Adj u v →
      |(fun u : Fin (4*r+4) => hgt r w u.val) u - (fun u : Fin (4*r+4) => hgt r w u.val) v| = 1 :=
    fun u v h => hgt_unit hw u v h
  constructor
  · rintro ⟨t, htB, f, hf0, hfport, hfprop, hfstep⟩
    let EG := gluedAdj (tree r) ⟨0, by omega⟩ five
    have hprop : ∀ h ≤ t, ∀ x y, EG x y → f h x ≠ f h y := by
      intro h hh x y hxy
      rcases hxy with ⟨u, v, rfl, rfl, hadj⟩ | ⟨i, j, rfl, rfl, hp⟩
      · exact (hfprop h hh).1 u v hadj
      · exact (hfprop h hh).2 i j hp
    obtain ⟨hcol, hedge, hcyc, hsum⟩ := walk_lift_props EG
      (gluedAdj_irrefl _ _ five five_irr) t f hprop hfstep
    generalize hΔ : liftWalk (f 0) f t = Δ at hcol hedge hcyc hsum
    have hc0 : ∀ i : Option (Fin 4), f 0 (i.elim (.inl ⟨0, by omega⟩) Sum.inr) = c5 i := fun i => (hfport i).1
    have hcT : ∀ i : Option (Fin 4), f t (i.elim (.inl ⟨0, by omega⟩) Sum.inr) = goal5 i := fun i => (hfport i).2
    have zE : ∀ i j, five i j → (c5 j).val = ((c5 i).val + 1) % 3 →
        zeroEdge EG (f 0) (i.elim (.inl ⟨0, by omega⟩) Sum.inr) (j.elim (.inl ⟨0, by omega⟩) Sum.inr) := by
      intro i j hij hc
      refine ⟨Or.inr ⟨i, j, rfl, rfl, hij⟩, ?_⟩
      rw [hc0 i, hc0 j]; exact hc
    have z1 := zE none (some 0) (by unfold five idx5; decide) (by unfold c5 idx5; decide)
    have z2 := zE (some 0) (some 1) (by unfold five idx5; decide) (by unfold c5 idx5; decide)
    have z3 := zE (some 1) (some 2) (by unfold five idx5; decide) (by unfold c5 idx5; decide)
    have z4 := zE (some 2) (some 3) (by unfold five idx5; decide) (by unfold c5 idx5; decide)
    have z5 := zE (some 3) (some 1) (by unfold five idx5; decide) (by unfold c5 idx5; decide)
    have hx2 : Δ (.inr 1) = 0 := hcyc _ (ZeroPath.step z3 (ZeroPath.step z4 (ZeroPath.single z5)))
    have e1 := hedge _ _ z1
    have e2 := hedge _ _ z2
    have v1 := col_val (f 0) (.inr 0) (Δ (.inr 0))
    have hT1 : f t (.inr 0) = goal5 (some 0) := hcT (some 0)
    have hC1 : f 0 (.inr 0) = c5 (some 0) := hc0 (some 0)
    have hT0 : f t (.inl ⟨0, by omega⟩) = goal5 none := hcT none
    have hC0 : f 0 (.inl ⟨0, by omega⟩) = c5 none := hc0 none
    rw [hcol, hT1, hC1] at v1
    have v0 := col_val (f 0) (.inl ⟨0, by omega⟩) (Δ (.inl ⟨0, by omega⟩))
    rw [hcol, hT0, hC0] at v0
    have g1 : (goal5 (some 0)).val = 0 := by unfold goal5 idx5; decide
    have g0 : (goal5 none).val = 1 := by unfold goal5 idx5; decide
    have k1 : (c5 (some 0)).val = 1 := by unfold c5 idx5; decide
    have k0 : (c5 none).val = 0 := by unfold c5 idx5; decide
    rw [g1, k1] at v1
    rw [g0, k0] at v0
    simp only [Option.elim] at e1 e2
    have hD1 : Δ (.inr 0) = 1 := by push_cast at v1; omega
    have hDo : Δ (.inl ⟨0, by omega⟩) = 2 := by push_cast at v0; omega
    have hb := host_bounds hw (fun u => Δ (.inl u)) (fun u v hadj huv =>
      hedge _ _ (host_zero (E := five) hf0 hadj huv))
    have hhost : Sk r 2 w ≤ ∑ u : Fin (4*r+4), (Δ (.inl u)).natAbs := by
      unfold Sk
      apply Finset.sum_le_sum
      intro u _
      have := hb u
      have := slack_nonneg (r := r) hw u.val
      simp only at *
      rw [hDo] at *
      exact kap_le (by omega) (by omega) (by omega) (by omega)
    have hext : 1 ≤ ∑ j : Fin 4, (Δ (.inr j)).natAbs := by
      have := Finset.single_le_sum (f := fun j : Fin 4 => (Δ (.inr j)).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
      simp only [hD1] at this
      simpa using this
    have hsplit : ∑ x : Sum (Fin (4*r+4)) (Fin 4), (Δ x).natAbs =
        (∑ u : Fin (4*r+4), (Δ (.inl u)).natAbs) + ∑ j : Fin 4, (Δ (.inr j)).natAbs :=
      Fintype.sum_sum_type _
    have : ∑ x : Sum (Fin (4*r+4)) (Fin 4), (Δ x).natAbs ≤ t := hsum
    omega
  · intro hle
    let o : Fin (4*r+4) := ⟨0, by omega⟩
    let EG := gluedAdj (tree r) o five
    let f0B : Sum (Fin (4*r+4)) (Fin 4) → Fin 3 := fun x =>
      match x with
      | .inl v => Fin.ofNat 3 (((hgt r w v.val) % 3).toNat)
      | .inr j => c5 (some j)
    let ΔB : Sum (Fin (4*r+4)) (Fin 4) → ℤ := fun x =>
      match x with
      | .inl u => Dk r w 2 u
      | .inr j => g5 (some j)
    have hfp : ∀ i, f0B (i.elim (.inl o) Sum.inr) = c5 i := by
      intro i; cases i with
      | none => simp [f0B, o, hgt, c5, idx5]
      | some j => rfl
    have hΔp : ∀ i, ΔB (i.elim (.inl o) Sum.inr) = g5 i := by
      intro i; cases i with
      | none => exact Dk_o w 2
      | some j => rfl
    have hpf0 : ∀ x y, EG x y → f0B x ≠ f0B y := by
      rintro x y (⟨u, v, rfl, rfl, hadj⟩ | ⟨i, j, rfl, rfl, he⟩)
      · exact col_ne_host (hgt_unit hw u v hadj)
      · rw [hfp i, hfp j]; exact five_proper i j he
    have hΔedge : ∀ x y, zeroEdge EG f0B x y → ΔB y ≤ ΔB x ∧ ΔB x ≤ ΔB y + 1 := by
      rintro x y ⟨⟨u, v, rfl, rfl, hadj⟩ | ⟨i, j, rfl, rfl, he⟩, hcolz⟩
      · exact Dk_edge hw 2 hadj (col_rel (hgt_unit hw u v hadj) hcolz)
      · rw [hfp i, hfp j] at hcolz
        rw [hΔp i, hΔp j]
        exact five_g5 i j he hcolz
    have hΔcyc : ∀ x, onZeroCycle EG f0B x → ΔB x = 0 := by
      intro x hx
      have h := onZeroCycle_glued_to_E (fun u v h => hgt_unit (r := r) hw u v h) (f0 := f0B)
        (fun v => rfl) hx
      have hfe : (fun k : Option (Fin 4) => f0B (k.elim (.inl o) Sum.inr)) = c5 := funext hfp
      cases x with
      | inl v => exact absurd (hfe ▸ h.1 v rfl) five_nocyc_none
      | inr j =>
        have hj := hfe ▸ h.2 j rfl
        by_cases j0 : j = 0
        · subst j0; exact absurd hj five_nocyc_x1
        · show g5 (some j) = 0
          simp [g5, j0]
    obtain ⟨g, hg0, hgend, hgprop, hgstep⟩ := monotone_walk_of_delta EG
      (gluedAdj_symm _ _ five five_symm) f0B hpf0 ΔB hΔedge hΔcyc
    have hcost : ∑ x : Sum (Fin (4*r+4)) (Fin 4), (ΔB x).natAbs = Sk r 2 w + 1 := by
      rw [Fintype.sum_sum_type]
      have h1 : ∑ u : Fin (4*r+4), (ΔB (.inl u)).natAbs = Sk r 2 w := by
        unfold Sk
        exact Finset.sum_congr rfl (fun u _ => Dk_abs hw 2 u)
      rw [h1]
      simp [ΔB, Fin.sum_univ_four, g5]
    refine ⟨_, hcost ▸ hle, g, ?_, ?_, ?_, hgstep⟩
    · intro v; rw [hg0]
    · intro i
      refine ⟨by rw [hg0]; exact hfp i, ?_⟩
      rw [hgend]
      unfold col
      rw [hfp i, hΔp i]
      exact five_end i
    · intro h hh
      exact ⟨fun u v hadj => hgprop h hh (.inl u) (.inl v) (Or.inl ⟨u, v, rfl, rfl, hadj⟩),
        fun i j hp => hgprop h hh _ _ (Or.inr ⟨i, j, rfl, rfl, hp⟩)⟩

lemma transfer (r : ℕ) (wA wB : ℤ) (hwA : wA = -1 ∨ wA = 1) (hwB : wB = -1 ∨ wB = 1)
    (hineq : ∀ k0 : ℤ, ∃ s : ℤ, s.natAbs ≤ 1 ∧
      Sk r (k0 - 3*s) wB + 3*(r-1)*s.natAbs ≤ Sk r k0 wA)
    (m : ℕ) (hm : m + 1 ≤ r) (E : SimpleGraph (Option (Fin m)))
    (c goal : Option (Fin m) → Fin 3) (B : ℕ) (hc : c none = 0)
    (hrank : ∃ rank : Option (Fin m) → ℕ, ∀ i j, E.Adj i j →
      ((c i).val+1)%3 = (c j).val → rank i < rank j) :
    testP (4*r+4) (tree r) ⟨0, by omega⟩ (fun u => hgt r wA u.val) m E.Adj c goal B →
    testP (4*r+4) (tree r) ⟨0, by omega⟩ (fun u => hgt r wB u.val) m E.Adj c goal B := by
  obtain ⟨rank, hrk⟩ := hrank
  rintro ⟨t, htB, f, hf0, hfport, hfprop, hfstep⟩
  let o : Fin (4*r+4) := ⟨0, by omega⟩
  have hfport' : ∀ i : Option (Fin m), f 0 (i.elim (.inl o) Sum.inr) = c i ∧ f t (i.elim (.inl o) Sum.inr) = goal i :=
    hfport
  have hfprop' : ∀ h ≤ t, (∀ v w, (tree r).Adj v w → f h (.inl v) ≠ f h (.inl w)) ∧
      ∀ i j, E.Adj i j → f h (i.elim (.inl o) Sum.inr) ≠ f h (j.elim (.inl o) Sum.inr) := hfprop
  let EA := gluedAdj (tree r) o E.Adj
  have hpropA : ∀ h ≤ t, ∀ x y, EA x y → f h x ≠ f h y := by
    intro h hh x y hxy
    rcases hxy with ⟨u, v, rfl, rfl, hadj⟩ | ⟨i, j, rfl, rfl, he⟩
    · exact (hfprop' h hh).1 u v hadj
    · exact (hfprop' h hh).2 i j he
  obtain ⟨hcolA, hedgeA, _, hsumA⟩ := walk_lift_props EA
    (gluedAdj_irrefl _ o E.Adj E.loopless.irrefl) t f hpropA hfstep
  generalize hΔA : liftWalk (f 0) f t = ΔA at hcolA hedgeA hsumA
  let k0 : ℤ := ΔA (.inl o)
  obtain ⟨s, hs1, hs⟩ := hineq k0
  let f0B : Sum (Fin (4*r+4)) (Fin m) → Fin 3 := fun x =>
    match x with
    | .inl v => Fin.ofNat 3 (((hgt r wB v.val) % 3).toNat)
    | .inr j => c (some j)
  let ΔB : Sum (Fin (4*r+4)) (Fin m) → ℤ := fun x =>
    match x with
    | .inl u => Dk r wB (k0 - 3*s) u
    | .inr j => ΔA (.inr j) - 3*s
  let EB := gluedAdj (tree r) o E.Adj
  have hfp : ∀ i : Option (Fin m), f0B (i.elim (.inl o) Sum.inr) = f 0 (i.elim (.inl o) Sum.inr) := by
    intro i
    rw [(hfport' i).1]
    cases i with
    | none => simp [f0B, o, hgt, hc]
    | some j => rfl
  have hΔp : ∀ i : Option (Fin m), ΔB (i.elim (.inl o) Sum.inr) = ΔA (i.elim (.inl o) Sum.inr) - 3*s := by
    intro i
    cases i with
    | none => exact Dk_o wB _
    | some j => rfl
  have hpf0 : ∀ x y, EB x y → f0B x ≠ f0B y := by
    rintro x y (⟨u, v, rfl, rfl, hadj⟩ | ⟨i, j, rfl, rfl, he⟩)
    · exact col_ne_host (hgt_unit hwB u v hadj)
    · rw [hfp i, hfp j]; exact (hfprop' 0 (Nat.zero_le t)).2 i j he
  have hΔedge : ∀ x y, zeroEdge EB f0B x y → ΔB y ≤ ΔB x ∧ ΔB x ≤ ΔB y + 1 := by
    rintro x y ⟨⟨u, v, rfl, rfl, hadj⟩ | ⟨i, j, rfl, rfl, he⟩, hcolz⟩
    · exact Dk_edge hwB _ hadj (col_rel (hgt_unit hwB u v hadj) hcolz)
    · rw [hfp i, hfp j] at hcolz
      rw [hΔp i, hΔp j]
      have := hedgeA _ _ ⟨Or.inr ⟨i, j, rfl, rfl, he⟩, hcolz⟩
      omega
  have hΔcyc : ∀ x, onZeroCycle EB f0B x → ΔB x = 0 := by
    intro x hx
    exfalso
    have h := onZeroCycle_glued_to_E (fun u v h => hgt_unit (r := r) hwB u v h) (f0 := f0B)
      (fun v => rfl) hx
    have hfe : (fun k : Option (Fin m) => f0B (k.elim (.inl o) Sum.inr)) = c :=
      funext (fun k => (hfp k).trans (hfport' k).1)
    cases x with
    | inl v => exact lt_irrefl _ (rank_path rank hrk (hfe ▸ h.1 v rfl))
    | inr j => exact lt_irrefl _ (rank_path rank hrk (hfe ▸ h.2 j rfl))
  obtain ⟨g, hg0, hgend, hgprop, hgstep⟩ := monotone_walk_of_delta EB
    (gluedAdj_symm _ o E.Adj (fun i j => E.adj_comm i j)) f0B hpf0 ΔB hΔedge hΔcyc

  have hB : ∑ u : Fin (4*r+4), (ΔB (.inl u)).natAbs = Sk r (k0 - 3*s) wB := by
    unfold Sk
    exact Finset.sum_congr rfl (fun u _ => Dk_abs hwB _ u)
  have hb := host_bounds hwA (fun u => ΔA (.inl u)) (fun u v hadj huv =>
    hedgeA _ _ (host_zero (E := E.Adj) hf0 hadj huv))
  have hA : Sk r k0 wA ≤ ∑ u : Fin (4*r+4), (ΔA (.inl u)).natAbs := by
    unfold Sk
    apply Finset.sum_le_sum
    intro u _
    have h1 := hb u
    have h2 := slack_nonneg (r := r) hwA u.val
    exact kap_le h2.1 h2.2 h1.1 h1.2
  have hE : ∑ j : Fin m, (ΔB (.inr j)).natAbs ≤ ∑ j : Fin m, (ΔA (.inr j)).natAbs + m * (3 * s.natAbs) := by
    calc ∑ j : Fin m, (ΔB (.inr j)).natAbs ≤ ∑ j : Fin m, ((ΔA (.inr j)).natAbs + 3 * s.natAbs) := by
          apply Finset.sum_le_sum
          intro j _
          show (ΔA (.inr j) - 3*s).natAbs ≤ (ΔA (.inr j)).natAbs + 3 * s.natAbs
          omega
      _ = ∑ j : Fin m, (ΔA (.inr j)).natAbs + m * (3 * s.natAbs) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hm3 : m * (3 * s.natAbs) ≤ 3*(r-1)*s.natAbs := by
    have h1 : m ≤ r - 1 := by omega
    calc m * (3 * s.natAbs) ≤ (r-1) * (3 * s.natAbs) := Nat.mul_le_mul_right _ h1
      _ = 3*(r-1)*s.natAbs := by ring
  have hsplitA : ∑ x : Sum (Fin (4*r+4)) (Fin m), (ΔA x).natAbs =
      (∑ u : Fin (4*r+4), (ΔA (.inl u)).natAbs) + ∑ j : Fin m, (ΔA (.inr j)).natAbs :=
    Fintype.sum_sum_type _
  have hsplitB : ∑ x : Sum (Fin (4*r+4)) (Fin m), (ΔB x).natAbs =
      (∑ u : Fin (4*r+4), (ΔB (.inl u)).natAbs) + ∑ j : Fin m, (ΔB (.inr j)).natAbs :=
    Fintype.sum_sum_type _
  have hsA : ∑ x : Sum (Fin (4*r+4)) (Fin m), (ΔA x).natAbs ≤ t := hsumA
  have hcost : ∑ x : Sum (Fin (4*r+4)) (Fin m), (ΔB x).natAbs ≤ t := by omega
  refine ⟨_, le_trans hcost htB, g, ?_, ?_, ?_, hgstep⟩
  · intro v; rw [hg0]
  · intro i
    refine ⟨by rw [hg0]; exact (hfp i).trans (hfport' i).1, ?_⟩
    show g _ (i.elim (.inl o) Sum.inr) = goal i
    rw [hgend, hΔp i,
      show ΔA (i.elim (.inl o) Sum.inr) - 3*s = ΔA (i.elim (.inl o) Sum.inr) + 3*(-s) by ring,
      col_add_mul_three]
    have e : col f0B (i.elim (.inl o) Sum.inr) (ΔA (i.elim (.inl o) Sum.inr)) =
        col (f 0) (i.elim (.inl o) Sum.inr) (ΔA (i.elim (.inl o) Sum.inr)) := by
      unfold col; rw [hfp i]
    rw [e, hcolA, (hfport' i).2]
  · intro h hh
    exact ⟨fun u v hadj => hgprop h hh (.inl u) (.inl v) (Or.inl ⟨u, v, rfl, rfl, hadj⟩),
      fun i j he => hgprop h hh _ _ (Or.inr ⟨i, j, rfl, rfl, he⟩)⟩

lemma J_eq {r : ℕ} (u : Fin (4*r+4)) (hu : u ≠ ⟨3, by omega⟩) : hgt r 1 u.val = hgt r (-1) u.val := by
  have : u.val ≠ 3 := fun h => hu (Fin.ext h)
  unfold hgt
  split_ifs <;> omega

end PEqualNP.Outside.L_pcx_626

open PEqualNP.Outside.L_pcx_626

theorem PEqualNP.Outside.L_pcx_626 : (∀ r : ℕ, 1 ≤ r →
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
  let n := 4*r+4
  let idx := fun i : Option (Fin 4) => i.elim 0 (fun j => j.val+1)
  let five := fun i j => Nat.dist (idx i) (idx j) = 1 ∨
    (idx i = 2 ∧ idx j = 4) ∨ (idx i = 4 ∧ idx j = 2)
  let c₅ := fun i => Fin.ofNat 3 (idx i)
  let goal₅ := fun i => Fin.ofNat 3 (idx i + 2*(2-idx i))
  ∃ (G : SimpleGraph (Fin n)) (o v : Fin n) (H J : Fin n → ℤ),
    G.IsTree ∧ (∀ u, G.dist o u ≤ 3) ∧ G.dist o v = 3 ∧ (∃! w, G.Adj v w) ∧
    H o = 0 ∧ J o = 0 ∧ (∀ u w, G.Adj u w → |H u - H w| = 1 ∧ |J u - J w| = 1) ∧
    J v = H v+2 ∧ (∀ u, u ≠ v → J u = H u) ∧
    (∀ m, m+1 ≤ r → ∀ (E : SimpleGraph (Option (Fin m))) (c goal : Option (Fin m) → Fin 3) B,
      c none = 0 → (∃ rank : Option (Fin m) → ℕ, ∀ i j, E.Adj i j →
        ((c i).val+1)%3 = (c j).val → rank i < rank j) →
      (test n G o H m E.Adj c goal B ↔ test n G o J m E.Adj c goal B)) ∧
    (∀ B, test n G o H 4 five c₅ goal₅ B ↔ 6*r+6 ≤ B) ∧
    (∀ B, test n G o J 4 five c₅ goal₅ B ↔ 6*r+5 ≤ B)) := by
  intro r hr test n idx five' c₅ goal₅
  refine ⟨tree r, ⟨0, by omega⟩, ⟨3, by omega⟩, fun u => hgt r (-1) u.val, fun u => hgt r 1 u.val,
    tree_isTree r, tree_dist_le r, tree_dist_v r, tree_leaf r, by simp [hgt], by simp [hgt],
    fun u w h => ⟨hgt_unit (by norm_num) u w h, hgt_unit (by norm_num) u w h⟩,
    by simp [hgt], fun u hu => J_eq u hu, ?_, ?_, ?_⟩
  · intro m hm E c goal B hc hrank
    exact ⟨transfer r (-1) 1 (by norm_num) (by norm_num) (ineq_HJ r hr) m hm E c goal B hc hrank,
      transfer r 1 (-1) (by norm_num) (by norm_num) (ineq_JH r hr) m hm E c goal B hc hrank⟩
  · intro B
    exact Iff.trans (gadget r (-1) (by norm_num) B)
      (by rw [Sk_two_H])
  · intro B
    exact Iff.trans (gadget r 1 (by norm_num) B)
      (by rw [Sk_two_J])
