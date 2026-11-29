import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2887_aux

def wt4 (a b c d : Fin 3) : Nat :=
  if a ≠ b ∧ b ≠ c ∧ c ≠ d then
    (if a ≠ c then 1 else 0) + (if b ≠ d then 1 else 0)
  else 0

def pathWt (w : Fin 4 → Fin 3) : Nat :=
  wt4 (w 0) (w 1) (w 2) (w 3)

def vec4 (p : Fin 3 × Fin 3 × Fin 3 × Fin 3) : Fin 4 → Fin 3 :=
  fun i => match i with
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2.1
  | 3 => p.2.2.2

def equiv4 : (Fin 4 → Fin 3) ≃ Fin 3 × Fin 3 × Fin 3 × Fin 3 where
  toFun w := (w 0, w 1, w 2, w 3)
  invFun := vec4
  left_inv w := by
    ext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨a, b, c, d⟩
    rfl

lemma sum_fin4_eq (f : (Fin 4 → Fin 3) → Nat) :
    (∑ w : Fin 4 → Fin 3, f w) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, f (vec4 (a, b, c, d)) := by
  rw [← Fintype.sum_equiv equiv4.symm (fun p => f (vec4 p)) f (fun _ => rfl)]
  simp only [Fintype.sum_prod_type]

lemma sum_wt4 :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, wt4 a b c d) = 24 := by
  decide

lemma sum_pathWt : (∑ w : Fin 4 → Fin 3, pathWt w) = 24 := by
  rw [sum_fin4_eq]
  exact sum_wt4

lemma box_wt4_le (m0 m1 m2 m3 : Fin 3) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
      if a ≠ m0 ∧ b ≠ m1 ∧ c ≠ m2 ∧ d ≠ m3 then wt4 a b c d else 0) ≤ 6 := by
  revert m0 m1 m2 m3
  decide

lemma box_pathWt_le (m : Fin 4 → Fin 3) :
    (∑ w : Fin 4 → Fin 3, if ∀ t : Fin 4, w t ≠ m t then pathWt w else 0) ≤ 6 := by
  rw [sum_fin4_eq]
  have heq :
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        if ∀ t : Fin 4, vec4 (a, b, c, d) t ≠ m t then pathWt (vec4 (a, b, c, d)) else 0) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        if a ≠ m 0 ∧ b ≠ m 1 ∧ c ≠ m 2 ∧ d ≠ m 3 then wt4 a b c d else 0 := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    have hiff : (∀ t : Fin 4, vec4 (a, b, c, d) t ≠ m t) ↔
        (a ≠ m 0 ∧ b ≠ m 1 ∧ c ≠ m 2 ∧ d ≠ m 3) := by
      constructor
      · intro h
        exact ⟨h 0, h 1, h 2, h 3⟩
      · rintro ⟨h0, h1, h2, h3⟩ t
        fin_cases t <;> assumption
    by_cases h1 : a ≠ m 0 ∧ b ≠ m 1 ∧ c ≠ m 2 ∧ d ≠ m 3
    · have h2 : ∀ t : Fin 4, vec4 (a, b, c, d) t ≠ m t := hiff.mpr h1
      rw [ite_eq_left_iff.mpr (fun hc => absurd h2 hc), ite_eq_left_iff.mpr (fun hc => absurd h1 hc)]
      rfl
    · have h2 : ¬ (∀ t : Fin 4, vec4 (a, b, c, d) t ≠ m t) := fun hc => h1 (hiff.mp hc)
      rw [ite_eq_right_iff.mpr (fun hc => absurd hc h2), ite_eq_right_iff.mpr (fun hc => absurd hc h1)]
  rw [heq]
  exact box_wt4_le (m 0) (m 1) (m 2) (m 3)

lemma pathWt_pos_proper {w : Fin 4 → Fin 3} (hw : 0 < pathWt w) :
    ∀ k : Fin 3, w k.castSucc ≠ w k.succ := by
  unfold pathWt wt4 at hw
  by_cases h : w 0 ≠ w 1 ∧ w 1 ≠ w 2 ∧ w 2 ≠ w 3
  · intro k
    fin_cases k
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h)] at hw
    exact False.elim (Nat.lt_irrefl 0 hw)

def prodWt (r : Nat) (z : Fin r → Fin 4 → Fin 3) : Nat :=
  ∏ j : Fin r, pathWt (z j)

lemma prodWt_pos_proper {r : Nat} {z : Fin r → Fin 4 → Fin 3} (hz : 0 < prodWt r z) :
    ∀ j : Fin r, ∀ k : Fin 3, z j k.castSucc ≠ z j k.succ := by
  intro j
  apply pathWt_pos_proper
  exact Nat.pos_of_ne_zero ((Finset.prod_ne_zero_iff.mp hz.ne') j (Finset.mem_univ j))

lemma sum_prodWt (r : Nat) :
    (∑ z : Fin r → Fin 4 → Fin 3, prodWt r z) = 24 ^ r := by
  have h := (Fintype.prod_sum (fun (_ : Fin r) (w : Fin 4 → Fin 3) => pathWt w)).symm
  simp only [prodWt]
  rw [h]
  simp only [sum_pathWt, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma sum_prodWt_box_le (r : Nat) (m : Fin r → Fin 4 → Fin 3) :
    (∑ z : Fin r → Fin 4 → Fin 3,
      if ∀ j : Fin r, ∀ t : Fin 4, z j t ≠ m j t then prodWt r z else 0) ≤ 6 ^ r := by
  have hsplit : ∀ z : Fin r → Fin 4 → Fin 3,
      (if ∀ j : Fin r, ∀ t : Fin 4, z j t ≠ m j t then prodWt r z else 0) =
        ∏ j : Fin r, (if ∀ t : Fin 4, z j t ≠ m j t then pathWt (z j) else 0) := by
    intro z
    by_cases hz : ∀ j : Fin r, ∀ t : Fin 4, z j t ≠ m j t
    · have h1 : (if ∀ j : Fin r, ∀ t : Fin 4, z j t ≠ m j t then prodWt r z else 0) = prodWt r z :=
        ite_eq_left_iff.mpr (fun h => absurd hz h)
      have h2 : ∀ j : Fin r, (if ∀ t : Fin 4, z j t ≠ m j t then pathWt (z j) else 0) = pathWt (z j) :=
        fun j => ite_eq_left_iff.mpr (fun h => absurd (hz j) h)
      rw [h1]
      exact Finset.prod_congr rfl fun j _ => (h2 j).symm
    · have h1 : (if ∀ j : Fin r, ∀ t : Fin 4, z j t ≠ m j t then prodWt r z else 0) = 0 :=
        ite_eq_right_iff.mpr (fun h => absurd h hz)
      rw [h1]
      have hex : ∃ j0, ¬ (∀ t : Fin 4, z j0 t ≠ m j0 t) := not_forall.mp hz
      rcases hex with ⟨j0, hj0⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ j0) ?_
      exact ite_eq_right_iff.mpr (fun h => absurd h hj0)
  simp_rw [hsplit]
  rw [← Fintype.prod_sum (fun j (w : Fin 4 → Fin 3) =>
    if ∀ t : Fin 4, w t ≠ m j t then pathWt w else 0)]
  calc
    (∏ j : Fin r, ∑ w : Fin 4 → Fin 3,
        if ∀ t : Fin 4, w t ≠ m j t then pathWt w else 0)
        ≤ ∏ _j : Fin r, (6 : Nat) :=
          Finset.prod_le_prod fun j _ => box_pathWt_le (m j)
    _ = 6 ^ r := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma forward (r s N : Nat) (P : (Fin s → Fin 3) → Prop)
    (miss : Fin N → ((Fin r × Fin 4) ⊕ Fin s) → Fin 3)
    (hmiss : ∀ x : ((Fin r × Fin 4) ⊕ Fin s) → Fin 3,
      (P (fun v => x (.inr v)) ∧
        ∀ j : Fin r, ∀ k : Fin 3, x (.inl (j, k.castSucc)) ≠ x (.inl (j, k.succ))) →
      ∃ i : Fin N, ∀ u, x u ≠ miss i u) :
    ∃ missF : Fin (N / 4 ^ r) → Fin s → Fin 3,
      ∀ y : Fin s → Fin 3, P y → ∃ k : Fin (N / 4 ^ r), ∀ v : Fin s, y v ≠ missF k v := by
  let I : (Fin r → Fin 4 → Fin 3) → Finset (Fin N) := fun z =>
    Finset.univ.filter (fun i => ∀ j : Fin r, ∀ t : Fin 4, z j t ≠ miss i (.inl (j, t)))
  let Z : Finset (Fin r → Fin 4 → Fin 3) :=
    Finset.univ.filter (fun z => 0 < prodWt r z)
  have hZne : Z.Nonempty := by
    by_contra hZe
    rw [Finset.not_nonempty_iff_eq_empty] at hZe
    have hzero : ∀ z : Fin r → Fin 4 → Fin 3, prodWt r z = 0 := by
      intro z
      by_contra hnz
      have hzmem : z ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ z, Nat.pos_of_ne_zero hnz⟩
      rw [hZe] at hzmem
      exact Finset.notMem_empty z hzmem
    have hsum : (∑ z : Fin r → Fin 4 → Fin 3, prodWt r z) = 0 :=
      Finset.sum_eq_zero fun z _ => hzero z
    rw [sum_prodWt] at hsum
    have hpos : 0 < 24 ^ r := pow_pos (by decide) r
    omega
  obtain ⟨z0, hz0mem, hz0min⟩ := Finset.exists_min_image Z (fun z => (I z).card) hZne
  have hz0pos : 0 < prodWt r z0 := (Finset.mem_filter.mp hz0mem).2
  set M := (I z0).card
  have hleft : 24 ^ r * M ≤ ∑ z : Fin r → Fin 4 → Fin 3, prodWt r z * (I z).card := by
    calc
      24 ^ r * M = (∑ z : Fin r → Fin 4 → Fin 3, prodWt r z) * M := by rw [sum_prodWt]
      _ = ∑ z : Fin r → Fin 4 → Fin 3, prodWt r z * M := Finset.sum_mul _ _ _
      _ ≤ ∑ z : Fin r → Fin 4 → Fin 3, prodWt r z * (I z).card := by
        refine Finset.sum_le_sum fun z _ => ?_
        by_cases hzp : 0 < prodWt r z
        · exact Nat.mul_le_mul_left _ (hz0min z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzp⟩))
        · have hz0 : prodWt r z = 0 := Nat.eq_zero_of_not_pos hzp
          simp [hz0]
  have hswap :
      (∑ z : Fin r → Fin 4 → Fin 3, prodWt r z * (I z).card) =
        ∑ i : Fin N, ∑ z : Fin r → Fin 4 → Fin 3,
          if ∀ j : Fin r, ∀ t : Fin 4, z j t ≠ miss i (.inl (j, t)) then prodWt r z else 0 := by
    calc
      (∑ z : Fin r → Fin 4 → Fin 3, prodWt r z * (I z).card)
          = ∑ z : Fin r → Fin 4 → Fin 3,
              ∑ i : Fin N, if ∀ j : Fin r, ∀ t : Fin 4, z j t ≠ miss i (.inl (j, t)) then prodWt r z else 0 := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.card_eq_sum_ones, Finset.mul_sum]
            simp only [mul_one, Finset.sum_filter, I]
      _ = ∑ i : Fin N, ∑ z : Fin r → Fin 4 → Fin 3,
            if ∀ j : Fin r, ∀ t : Fin 4, z j t ≠ miss i (.inl (j, t)) then prodWt r z else 0 :=
          Finset.sum_comm
  have hright : (∑ z : Fin r → Fin 4 → Fin 3, prodWt r z * (I z).card) ≤ N * 6 ^ r := by
    rw [hswap]
    calc
      (∑ i : Fin N, ∑ z : Fin r → Fin 4 → Fin 3,
          if ∀ j : Fin r, ∀ t : Fin 4, z j t ≠ miss i (.inl (j, t)) then prodWt r z else 0)
          ≤ ∑ _i : Fin N, 6 ^ r :=
            Finset.sum_le_sum fun i _ => sum_prodWt_box_le r (fun j t => miss i (.inl (j, t)))
      _ = N * 6 ^ r := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hmul : 6 ^ r * (4 ^ r * M) ≤ 6 ^ r * N := by
    have h24 : 24 ^ r = 6 ^ r * 4 ^ r := by
      rw [show (24 : Nat) = 6 * 4 by decide, mul_pow]
    calc
      6 ^ r * (4 ^ r * M) = 24 ^ r * M := by rw [h24, mul_assoc]
      _ ≤ N * 6 ^ r := le_trans hleft hright
      _ = 6 ^ r * N := Nat.mul_comm _ _
  have h4M : 4 ^ r * M ≤ N := Nat.le_of_mul_le_mul_left hmul (pow_pos (by decide) r)
  have hMle : M ≤ N / 4 ^ r := (Nat.le_div_iff_mul_le (pow_pos (by decide) r)).mpr (by rw [mul_comm]; exact h4M)
  have hcoverI : ∀ y : Fin s → Fin 3, P y → ∃ i ∈ I z0, ∀ v : Fin s, y v ≠ miss i (.inr v) := by
    intro y hy
    let x : ((Fin r × Fin 4) ⊕ Fin s) → Fin 3 := Sum.elim (fun p => z0 p.1 p.2) y
    have hx : P (fun v => x (.inr v)) ∧
        ∀ j : Fin r, ∀ k : Fin 3, x (.inl (j, k.castSucc)) ≠ x (.inl (j, k.succ)) := by
      refine ⟨hy, fun j k => prodWt_pos_proper hz0pos j k⟩
    obtain ⟨i, hi⟩ := hmiss x hx
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j t => hi (.inl (j, t))⟩, fun v => hi (.inr v)⟩
  by_cases hM0 : M = 0
  · have hIempty : I z0 = ∅ := Finset.card_eq_zero.mp hM0
    refine ⟨fun _ _ => 0, fun y hy => ?_⟩
    obtain ⟨i, hi, _⟩ := hcoverI y hy
    rw [hIempty] at hi
    exact False.elim (Finset.notMem_empty i hi)
  · have hMpos : 0 < M := Nat.pos_of_ne_zero hM0
    let iso := (I z0).orderIsoOfFin (rfl : (I z0).card = M)
    let clamp : Fin (N / 4 ^ r) → Fin M := fun k =>
      if hk : k.val < M then ⟨k.val, hk⟩ else ⟨0, hMpos⟩
    refine ⟨fun k v => miss (iso (clamp k)).val (.inr v), fun y hy => ?_⟩
    obtain ⟨i, hi, hiv⟩ := hcoverI y hy
    let j : Fin M := iso.symm ⟨i, hi⟩
    let k : Fin (N / 4 ^ r) := ⟨j.val, lt_of_lt_of_le j.isLt hMle⟩
    refine ⟨k, fun v => ?_⟩
    dsimp only
    have hclamp : clamp k = j := by
      simp only [clamp, k, j.isLt, ↓reduceDIte, Fin.eta]
    have hiso : (iso (clamp k)).val = i := by
      rw [hclamp]
      exact congrArg Subtype.val (iso.apply_symm_apply ⟨i, hi⟩)
    rw [hiso]
    exact hiv v

def missPath : Fin 4 → Fin 4 → Fin 3
  | 0 => ![0, 1, 0, 1]
  | 1 => ![0, 1, 1, 0]
  | 2 => ![1, 0, 0, 1]
  | 3 => ![1, 0, 1, 0]

def choosePath (w : Fin 4 → Fin 3) : Fin 4 :=
  ⟨(if w 0 ≠ 0 ∧ w 1 ≠ 1 then 0 else 2) + (if w 2 ≠ 0 ∧ w 3 ≠ 1 then 0 else 1), by
    split_ifs <;> omega⟩

lemma covers_choose4 :
    ∀ a b c d : Fin 3, a ≠ b → c ≠ d →
      ∀ t : Fin 4, vec4 (a, b, c, d) t ≠ missPath (choosePath (vec4 (a, b, c, d))) t := by
  decide

lemma covers_missPath (w : Fin 4 → Fin 3) (hw : ∀ k : Fin 3, w k.castSucc ≠ w k.succ) :
    ∃ c : Fin 4, ∀ t : Fin 4, w t ≠ missPath c t := by
  refine ⟨choosePath w, fun t => ?_⟩
  have hvec : vec4 (w 0, w 1, w 2, w 3) = w := equiv4.left_inv w
  have h := covers_choose4 (w 0) (w 1) (w 2) (w 3) (hw 0) (hw 2) t
  rwa [hvec] at h

def missPaths : (r : Nat) → Fin (4 ^ r) → Fin r → Fin 4 → Fin 3
  | 0, _, j => Fin.elim0 j
  | r + 1, idx, j =>
      j.cases
        (missPath ⟨idx.val % 4, Nat.mod_lt _ (by decide)⟩)
        (missPaths r ⟨idx.val / 4, by rw [Nat.pow_succ] at idx; omega⟩)

lemma covers_missPaths (r : Nat) (w : Fin r → Fin 4 → Fin 3)
    (hw : ∀ j : Fin r, ∀ k : Fin 3, w j k.castSucc ≠ w j k.succ) :
    ∃ idx : Fin (4 ^ r), ∀ j : Fin r, ∀ t : Fin 4, w j t ≠ missPaths r idx j t := by
  induction r with
  | zero =>
    exact ⟨0, fun j => Fin.elim0 j⟩
  | succ r ih =>
    obtain ⟨c, hc⟩ := covers_missPath (w 0) (hw 0)
    obtain ⟨b, hb⟩ := ih (fun j => w j.succ) (fun j => hw j.succ)
    refine ⟨⟨b.val * 4 + c.val, by rw [Nat.pow_succ]; omega⟩, fun j => ?_⟩
    refine j.cases ?_ ?_
    · intro t
      have hmod : (b.val * 4 + c.val) % 4 = c.val := by omega
      have hfin : (⟨(b.val * 4 + c.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = c :=
        Fin.ext hmod
      dsimp only [missPaths]
      rw [Fin.cases_zero, hfin]
      exact hc t
    · intro j' t
      have hdiv : (b.val * 4 + c.val) / 4 = b.val := by omega
      have hfin : (⟨(b.val * 4 + c.val) / 4, by
        have hlt : b.val * 4 + c.val < 4 ^ (r + 1) := by rw [Nat.pow_succ]; omega
        rw [Nat.pow_succ] at hlt; omega⟩ : Fin (4 ^ r)) = b := Fin.ext hdiv
      dsimp only [missPaths]
      rw [Fin.cases_succ, hfin]
      exact hb j' t

lemma backward (r s N : Nat) (P : (Fin s → Fin 3) → Prop)
    (missF : Fin (N / 4 ^ r) → Fin s → Fin 3)
    (hmissF : ∀ y : Fin s → Fin 3, P y → ∃ k : Fin (N / 4 ^ r), ∀ v : Fin s, y v ≠ missF k v) :
    ∃ miss : Fin N → ((Fin r × Fin 4) ⊕ Fin s) → Fin 3,
      ∀ x : ((Fin r × Fin 4) ⊕ Fin s) → Fin 3,
        (P (fun v => x (.inr v)) ∧
          ∀ j : Fin r, ∀ k : Fin 3, x (.inl (j, k.castSucc)) ≠ x (.inl (j, k.succ))) →
        ∃ i : Fin N, ∀ u, x u ≠ miss i u := by
  by_cases hk0 : N / 4 ^ r = 0
  · refine ⟨fun _ _ => 0, fun x hx => ?_⟩
    obtain ⟨k, _⟩ := hmissF (fun v => x (.inr v)) hx.1
    rw [hk0] at k
    exact Fin.elim0 k
  · have hkpos : 0 < N / 4 ^ r := Nat.pos_of_ne_zero hk0
    have h4pos : 0 < 4 ^ r := pow_pos (by decide) r
    let qFin : Fin N → Fin (N / 4 ^ r) := fun i =>
      if h : i.val / 4 ^ r < N / 4 ^ r then ⟨i.val / 4 ^ r, h⟩ else ⟨0, hkpos⟩
    let miss : Fin N → ((Fin r × Fin 4) ⊕ Fin s) → Fin 3 := fun i u =>
      match u with
      | .inl (j, t) => missPaths r ⟨i.val % 4 ^ r, Nat.mod_lt _ h4pos⟩ j t
      | .inr v => missF (qFin i) v
    refine ⟨miss, fun x hx => ?_⟩
    obtain ⟨k, hk⟩ := hmissF (fun v => x (.inr v)) hx.1
    obtain ⟨c, hc⟩ := covers_missPaths r (fun j t => x (.inl (j, t))) hx.2
    have hmul : N / 4 ^ r * 4 ^ r ≤ N := Nat.div_mul_le_self N (4 ^ r)
    have hlt : k.val * 4 ^ r + c.val < N := by
      have hk1 : k.val + 1 ≤ N / 4 ^ r := k.isLt
      have h1 : (k.val + 1) * 4 ^ r ≤ N / 4 ^ r * 4 ^ r := Nat.mul_le_mul_right _ hk1
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    refine ⟨⟨k.val * 4 ^ r + c.val, hlt⟩, fun u => ?_⟩
    have hdiv : (k.val * 4 ^ r + c.val) / 4 ^ r = k.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ h4pos, Nat.div_eq_of_lt c.isLt, Nat.zero_add]
    have hmod : (k.val * 4 ^ r + c.val) % 4 ^ r = c.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.isLt]
    cases u with
    | inl jt =>
      rcases jt with ⟨j, t⟩
      have hcfin : (⟨(k.val * 4 ^ r + c.val) % 4 ^ r, Nat.mod_lt _ h4pos⟩ : Fin (4 ^ r)) = c :=
        Fin.ext hmod
      dsimp only [miss]
      rw [hcfin]
      exact hc j t
    | inr v =>
      have hkfin : qFin ⟨k.val * 4 ^ r + c.val, hlt⟩ = k := by
        apply Fin.ext
        simp only [qFin, hdiv, k.isLt, ↓reduceDIte]
      dsimp only [miss]
      rw [hkfin]
      exact hk v

theorem main : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ r s N : Nat, let Q := Fin 3
  let F := Fin s
  let X := (Fin r × Fin 4) ⊕ F
  let covers := fun (V : Type) (k : Nat) (R : (V → Q) → Prop) =>
    ∃ miss : Fin k → V → Q, ∀ x, R x → ∃ i, ∀ v, x v ≠ miss i v
  ∀ P : (F → Q) → Prop,
    covers X N (fun x => P (fun v => x (.inr v)) ∧
      ∀ j : Fin r, ∀ k : Fin 3,
        x (.inl (j, k.castSucc)) ≠ x (.inl (j, k.succ))) ↔
    covers F (N / 4^r) P) := by
  intro r s N
  dsimp only
  intro P
  constructor
  · rintro ⟨miss, hmiss⟩
    exact forward r s N P miss hmiss
  · rintro ⟨missF, hmissF⟩
    exact backward r s N P missF hmissF

end PEqualNP.Outside.L_lib_2887_aux

theorem PEqualNP.Outside.L_lib_2887 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ r s N : Nat, let Q := Fin 3
  let F := Fin s
  let X := (Fin r × Fin 4) ⊕ F
  let covers := fun (V : Type) (k : Nat) (R : (V → Q) → Prop) =>
    ∃ miss : Fin k → V → Q, ∀ x, R x → ∃ i, ∀ v, x v ≠ miss i v
  ∀ P : (F → Q) → Prop,
    covers X N (fun x => P (fun v => x (.inr v)) ∧
      ∀ j : Fin r, ∀ k : Fin 3,
        x (.inl (j, k.castSucc)) ≠ x (.inl (j, k.succ))) ↔
    covers F (N / 4^r) P) := by
  exact PEqualNP.Outside.L_lib_2887_aux.main
