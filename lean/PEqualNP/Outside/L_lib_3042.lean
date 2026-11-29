import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3042_aux

theorem fm_farkas : ∀ (c : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ι → Fin c → ℚ) (b : ι → ℚ),
    (∃ x : Fin c → ℚ, ∀ i, ∑ j, A i j * x j ≤ b i) ∨
    (∃ u : ι → ℚ, (∀ i, 0 ≤ u i) ∧ (∀ j, ∑ i, u i * A i j = 0) ∧ ∑ i, u i * b i < 0) := by
  intro c
  induction c with
  | zero =>
    intro ι _ _ A b
    by_cases h : ∀ i : ι, 0 ≤ b i
    · left
      exact ⟨Fin.elim0, fun i => by simpa using h i⟩
    · right
      push Not at h
      obtain ⟨i0, hi0⟩ := h
      refine ⟨fun i => if i = i0 then 1 else 0, ?_, ?_, ?_⟩
      · intro i; dsimp only; split_ifs <;> norm_num
      · intro j; exact j.elim0
      · simpa using hi0
  | succ c ih =>
    intro ι _ _ A b
    let a : ι → ℚ := fun i => A i 0
    let A' : ι → Fin c → ℚ := fun i j => A i j.succ
    let P := { i : ι // 0 < a i }
    let N := { i : ι // a i < 0 }
    let Z := { i : ι // a i = 0 }
    let ι' := Z ⊕ (P × N)
    let Anew : ι' → Fin c → ℚ := fun e j =>
      match e with
      | Sum.inl i => A' i.1 j
      | Sum.inr (i, k) => (-a k.1) * A' i.1 j + a i.1 * A' k.1 j
    let bnew : ι' → ℚ := fun e =>
      match e with
      | Sum.inl i => b i.1
      | Sum.inr (i, k) => (-a k.1) * b i.1 + a i.1 * b k.1
    rcases ih Anew bnew with ⟨x', hx'⟩ | ⟨u', hu'_nn, hu'_col, hu'_rhs⟩
    · left
      let U : P → ℚ := fun i => (b i.1 - ∑ j, A' i.1 j * x' j) / a i.1
      let L : N → ℚ := fun k => (b k.1 - ∑ j, A' k.1 j * x' j) / a k.1
      have hLU : ∀ (i : P) (k : N), L k ≤ U i := by
        intro i k
        have hpair := hx' (Sum.inr (i, k))
        simp only [Anew, bnew, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hpair
        have hai : 0 < a i.1 := i.2
        have hak : 0 < -a k.1 := by linarith [k.2]
        have hcross : (-a k.1) * (∑ j, A' i.1 j * x' j - b i.1) + a i.1 * (∑ j, A' k.1 j * x' j - b k.1) ≤ 0 := by
          linarith
        have h1 : L k = (∑ j, A' k.1 j * x' j - b k.1) / (-a k.1) := by
          dsimp [L]
          field_simp [ne_of_lt k.2, ne_of_gt hak]
          ring
        rw [h1]
        dsimp [U]
        rw [div_le_div_iff₀ hak hai]
        linarith
      have hx0 : ∃ x0 : ℚ, (∀ i : P, x0 ≤ U i) ∧ (∀ k : N, L k ≤ x0) := by
        by_cases hP : (Finset.univ : Finset P).Nonempty
        · obtain ⟨i0, _, hi0⟩ := Finset.exists_min_image (Finset.univ : Finset P) U hP
          exact ⟨U i0, fun i => hi0 i (Finset.mem_univ i), fun k => hLU i0 k⟩
        · by_cases hN : (Finset.univ : Finset N).Nonempty
          · obtain ⟨k0, _, hk0⟩ := Finset.exists_max_image (Finset.univ : Finset N) L hN
            refine ⟨L k0, fun i => (hP ⟨i, Finset.mem_univ i⟩).elim, fun k => hk0 k (Finset.mem_univ k)⟩
          · exact ⟨0, fun i => (hP ⟨i, Finset.mem_univ i⟩).elim, fun k => (hN ⟨k, Finset.mem_univ k⟩).elim⟩
      obtain ⟨x0, hx0U, hx0L⟩ := hx0
      refine ⟨Fin.cons x0 x', fun i => ?_⟩
      rw [Fin.sum_univ_succ]
      change a i * x0 + ∑ j : Fin c, A' i j * x' j ≤ b i
      rcases lt_trichotomy (a i) 0 with hneg | hzero | hpos
      · have hle := hx0L ⟨i, hneg⟩
        dsimp [L] at hle
        have hmul := mul_le_mul_of_nonpos_left hle (le_of_lt hneg)
        have hne : a i ≠ 0 := ne_of_lt hneg
        have hcancel : a i * ((b i - ∑ j, A' i j * x' j) / a i) = b i - ∑ j, A' i j * x' j :=
          mul_div_cancel₀ _ hne
        linarith
      · have hz := hx' (Sum.inl ⟨i, hzero⟩)
        dsimp [Anew, bnew] at hz
        rw [hzero, zero_mul, zero_add]
        exact hz
      · have hle := hx0U ⟨i, hpos⟩
        dsimp [U] at hle
        have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hpos)
        have hne : a i ≠ 0 := ne_of_gt hpos
        have hcancel : a i * ((b i - ∑ j, A' i j * x' j) / a i) = b i - ∑ j, A' i j * x' j :=
          mul_div_cancel₀ _ hne
        linarith
    · right
      let u : ι → ℚ := fun i =>
        if h0 : a i = 0 then u' (Sum.inl ⟨i, h0⟩)
        else if hp : 0 < a i then ∑ k : N, (-a k.1) * u' (Sum.inr (⟨i, hp⟩, k))
        else ∑ p : P, a p.1 * u' (Sum.inr (p, ⟨i, lt_of_le_of_ne (not_lt.mp hp) h0⟩))
      have hu_nn : ∀ i, 0 ≤ u i := by
        intro i
        dsimp [u]
        split_ifs with h0 hp
        · exact hu'_nn _
        · exact Finset.sum_nonneg fun k _ => mul_nonneg (by linarith [k.2]) (hu'_nn _)
        · exact Finset.sum_nonneg fun p _ => mul_nonneg (le_of_lt p.2) (hu'_nn _)
      have hsplit : ∀ f : ι → ℚ,
          ∑ i : ι, u i * f i =
            (∑ i : Z, u' (Sum.inl i) * f i.1) +
            (∑ p : P, ∑ k : N, u' (Sum.inr (p, k)) * ((-a k.1) * f p.1 + a p.1 * f k.1)) := by
        intro f
        have hpart :
            ∑ i : ι, u i * f i =
              (∑ i ∈ Finset.univ.filter (fun i : ι => a i = 0), u i * f i) +
              (∑ i ∈ Finset.univ.filter (fun i : ι => 0 < a i), u i * f i) +
              (∑ i ∈ Finset.univ.filter (fun i : ι => a i < 0), u i * f i) := by
          have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι)
            (fun i => a i = 0) (fun i => u i * f i)).symm
          rw [h1]
          have h2 := (Finset.sum_filter_add_sum_filter_not
            (Finset.univ.filter (fun i : ι => ¬a i = 0))
            (fun i => 0 < a i) (fun i => u i * f i)).symm
          rw [h2, ← add_assoc]
          congr 1
          · congr 1
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨ne_of_gt h, h⟩⟩
          · refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨h1, h2⟩ => lt_of_le_of_ne (not_lt.mp h2) h1, fun h => ⟨ne_of_lt h, not_lt.mpr (le_of_lt h)⟩⟩
        rw [hpart]
        have hZ : ∑ i ∈ Finset.univ.filter (fun i : ι => a i = 0), u i * f i =
            ∑ i : Z, u' (Sum.inl i) * f i.1 := by
          rw [Finset.sum_subtype (Finset.univ.filter (fun i : ι => a i = 0))
            (p := fun i => a i = 0) (fun i => by simp)]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [u, i.2, ↓reduceDIte]
        have hP : ∑ i ∈ Finset.univ.filter (fun i : ι => 0 < a i), u i * f i =
            ∑ p : P, ∑ k : N, u' (Sum.inr (p, k)) * ((-a k.1) * f p.1) := by
          rw [Finset.sum_subtype (Finset.univ.filter (fun i : ι => 0 < a i))
            (p := fun i => 0 < a i) (fun i => by simp)]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [u, ne_of_gt p.2, p.2, ↓reduceDIte, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
        have hN : ∑ i ∈ Finset.univ.filter (fun i : ι => a i < 0), u i * f i =
            ∑ p : P, ∑ k : N, u' (Sum.inr (p, k)) * (a p.1 * f k.1) := by
          rw [Finset.sum_subtype (Finset.univ.filter (fun i : ι => a i < 0))
            (p := fun i => a i < 0) (fun i => by simp), Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [u, ne_of_lt k.2, not_lt.mpr (le_of_lt k.2), ↓reduceDIte, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => by ring
        rw [hZ, hP, hN, add_assoc]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hcol : ∀ j : Fin (c + 1), ∑ i : ι, u i * A i j = 0 := by
        intro j
        refine Fin.cases ?_ ?_ j
        · rw [hsplit (fun i => A i 0)]
          have hz0 : ∑ i : Z, u' (Sum.inl i) * a i.1 = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [i.2, mul_zero]
          have hpn0 : ∑ p : P, ∑ k : N, u' (Sum.inr (p, k)) * ((-a k.1) * a p.1 + a p.1 * a k.1) = 0 :=
            Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun k _ => by ring
          change (∑ i : Z, u' (Sum.inl i) * a i.1) +
            (∑ p : P, ∑ k : N, u' (Sum.inr (p, k)) * ((-a k.1) * a p.1 + a p.1 * a k.1)) = 0
          rw [hz0, hpn0, add_zero]
        · intro j'
          rw [hsplit (fun i => A i j'.succ)]
          have heq := hu'_col j'
          rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at heq
          exact heq
      have hrhs : ∑ i : ι, u i * b i < 0 := by
        rw [hsplit b]
        have hlt := hu'_rhs
        rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hlt
        exact hlt
      exact ⟨u, hu_nn, hcol, hrhs⟩

theorem rational_minimax {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Nonempty β] (M : β → α → ℚ) (c : ℚ)
    (h : ∀ w : α → ℚ, (∀ x, 0 ≤ w x) → ∃ m : β, ∑ x, w x * M m x ≤ c * ∑ x, w x) :
    ∃ p : β → ℚ, (∀ m, 0 ≤ p m) ∧ (∑ m, p m = 1) ∧ ∀ x, ∑ m, p m * M m x ≤ c := by
  let e := Fintype.equivFin β
  let ι := α ⊕ β ⊕ Bool
  let A : ι → Fin (Fintype.card β) → ℚ := fun i j =>
    match i with
    | Sum.inl x => M (e.symm j) x
    | Sum.inr (Sum.inl m) => if e m = j then -1 else 0
    | Sum.inr (Sum.inr false) => 1
    | Sum.inr (Sum.inr true) => -1
  let b : ι → ℚ := fun i =>
    match i with
    | Sum.inl _ => c
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr false) => 1
    | Sum.inr (Sum.inr true) => -1
  rcases fm_farkas (Fintype.card β) A b with ⟨x, hx⟩ | ⟨u, hu_nn, hu_col, hu_rhs⟩
  · let p : β → ℚ := fun m => x (e m)
    refine ⟨p, ?_, ?_, ?_⟩
    · intro m
      have h1 := hx (Sum.inr (Sum.inl m))
      simp only [A, b, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1
      linarith
    · have h1 := hx (Sum.inr (Sum.inr false))
      have h2 := hx (Sum.inr (Sum.inr true))
      simp only [A, b, one_mul, neg_mul, Finset.sum_neg_distrib] at h1 h2
      have hsum : ∑ m : β, p m = ∑ j : Fin (Fintype.card β), x j :=
        Fintype.sum_equiv e p x (fun m => rfl)
      linarith
    · intro a
      have h1 := hx (Sum.inl a)
      dsimp [A, b] at h1
      have hsum : ∑ m : β, p m * M m a = ∑ j : Fin (Fintype.card β), M (e.symm j) a * x j :=
        Fintype.sum_equiv e (fun m => p m * M m a) (fun j => M (e.symm j) a * x j) (fun m => by
          dsimp [p]; rw [e.symm_apply_apply]; ring)
      linarith
  · exfalso
    let w : α → ℚ := fun x => u (Sum.inl x)
    have hw_nn : ∀ x, 0 ≤ w x := fun x => hu_nn (Sum.inl x)
    obtain ⟨m0, hm0⟩ := h w hw_nn
    have hcol := hu_col (e m0)
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool] at hcol
    simp only [A, e.apply_eq_iff_eq, mul_ite, mul_neg, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, e.symm_apply_apply] at hcol
    have hlam : 0 ≤ u (Sum.inr (Sum.inl m0)) := hu_nn _
    have hlb : u (Sum.inr (Sum.inr true)) - u (Sum.inr (Sum.inr false)) ≤ ∑ x : α, w x * M m0 x := by
      dsimp [w]; linarith
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool] at hu_rhs
    simp only [b, mul_zero, Finset.sum_const_zero, zero_add, mul_one, mul_neg] at hu_rhs
    have hub : c * ∑ x : α, w x < u (Sum.inr (Sum.inr true)) - u (Sum.inr (Sum.inr false)) := by
      rw [Finset.mul_sum]
      have hsw : ∑ x : α, c * w x = ∑ x : α, u (Sum.inl x) * c :=
        Finset.sum_congr rfl fun x _ => by dsimp [w]; ring
      linarith
    linarith


lemma clearDist {Menu : Type} [Fintype Menu] (p : Menu → ℚ) (hp_nn : ∀ m, 0 ≤ p m) (hp_sum : ∑ m, p m = 1) :
    ∃ (D : ℕ) (cnt : Menu → ℕ), 0 < D ∧ ∑ m, cnt m = D ∧ ∀ m, (cnt m : ℚ) = (D : ℚ) * p m := by
  classical
  let D : ℕ := ∏ m : Menu, (p m).den
  have hD_pos : 0 < D := Finset.prod_pos fun m _ => (p m).pos
  have hD_pos_q : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD_pos
  have hdiv : ∀ m : Menu, (p m).den ∣ D := fun m =>
    Finset.dvd_prod_of_mem (fun y : Menu => (p y).den) (Finset.mem_univ m)
  let cnt : Menu → ℕ := fun m => (p m).num.toNat * (D / (p m).den)
  have hcnt_eq : ∀ m : Menu, (cnt m : ℚ) = (D : ℚ) * p m := by
    intro m
    have hnum_nn : 0 ≤ (p m).num := Rat.num_nonneg.mpr (hp_nn m)
    have hcast : ((p m).num.toNat : ℚ) = ((p m).num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum_nn
    have hmul_den : ((D / (p m).den : ℕ) : ℚ) * ((p m).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (hdiv m)
    have hden_ne : ((p m).den : ℚ) ≠ 0 := by exact_mod_cast (p m).den_nz
    calc (cnt m : ℚ)
        = ((p m).num.toNat : ℚ) * ((D / (p m).den : ℕ) : ℚ) := by dsimp [cnt]; push_cast; rfl
      _ = ((p m).num : ℚ) * ((D / (p m).den : ℕ) : ℚ) := by rw [hcast]
      _ = ((p m).num : ℚ) / ((p m).den : ℚ) * (((D / (p m).den : ℕ) : ℚ) * ((p m).den : ℚ)) := by
            field_simp [hden_ne]
      _ = p m * (D : ℚ) := by rw [Rat.num_div_den, hmul_den]
      _ = (D : ℚ) * p m := mul_comm _ _
  have hcnt_sum : ∑ m : Menu, cnt m = D := by
    have hq_eq : ((∑ m : Menu, cnt m : ℕ) : ℚ) = (D : ℚ) := by
      rw [Nat.cast_sum]
      calc ∑ m : Menu, (cnt m : ℚ) = ∑ m : Menu, (D : ℚ) * p m :=
            Finset.sum_congr rfl fun m _ => hcnt_eq m
        _ = (D : ℚ) * ∑ m : Menu, p m := (Finset.mul_sum _ _ _).symm
        _ = (D : ℚ) := by rw [hp_sum, mul_one]
    exact_mod_cast hq_eq
  exact ⟨D, cnt, hD_pos, hcnt_sum, hcnt_eq⟩
lemma skewMix {I : Type} [Fintype I] [Nonempty I] (M : I → I → ℚ)
    (sk : ∀ i j, M i j = -M j i) :
    ∃ (u : I → ℕ), 0 < ∑ i, u i ∧ ∀ j, ∑ i, (u i : ℚ) * M i j ≤ 0 := by
  classical
  have hw (w : I → ℚ) (hn : ∀ i, 0 ≤ w i) :
      ∃ i, ∑ j, w j * M i j ≤ 0 * ∑ j, w j := by
    by_contra! bad
    have hpos (i) : 0 < ∑ j, w j * M i j := by simpa using bad i
    obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
      by_contra! no
      have zero (i) : w i = 0 := le_antisymm (no i) (hn i)
      simpa [zero] using hpos (Classical.arbitrary I)
    have hp : 0 < ∑ k, w k * ∑ j, w j * M k j :=
      Finset.sum_pos' (fun k _ => mul_nonneg (hn k) (hpos k).le)
        ⟨i, Finset.mem_univ _, mul_pos hi (hpos i)⟩
    have eq : (∑ k, w k * ∑ j, w j * M k j) = -(∑ k, w k * ∑ j, w j * M k j) := by
      simp_rw [Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [sk k j]
      ring
    linarith
  obtain ⟨p, hn, hs, hp⟩ := rational_minimax M 0 hw
  obtain ⟨D, u, hD, hu, he⟩ := clearDist p hn hs
  refine ⟨u, hu ▸ hD, fun j => ?_⟩
  calc
    ∑ i, (u i : ℚ) * M i j = (D : ℚ) * ∑ i, p i * M i j := by
      simp only [he, Finset.mul_sum, mul_assoc]
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (hp j)

lemma saddle {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X]
    (R : X → Y → Prop) [DecidableRel R] (covers : ∀ x, ∃ y, R x y) :
    ∃ (p : X → ℕ) (q : Y → ℕ) (b : ℕ),
      0 < b ∧ (∑ y, q y) ≤ ∑ x, p x ∧
      (∀ y, (∑ x, if R x y then p x else 0) ≤ b) ∧
      (∀ x, b ≤ ∑ y, if R x y then q y else 0) := by
  classical
  let M : (X ⊕ Y ⊕ Unit) → (X ⊕ Y ⊕ Unit) → ℚ
    | .inl x, .inr (.inl y) => if R x y then 1 else 0
    | .inr (.inl y), .inl x => -(if R x y then 1 else 0)
    | .inl _, .inr (.inr _) => -1
    | .inr (.inr _), .inl _ => 1
    | .inr (.inl _), .inr (.inr _) => 1
    | .inr (.inr _), .inr (.inl _) => -1
    | _, _ => 0
  have sk (i j : X ⊕ Y ⊕ Unit) : M i j = -M j i := by
    rcases i with i | i | i <;> rcases j with j | j | j <;> simp [M]
  obtain ⟨u, hu, h⟩ := skewMix M sk
  let p (x : X) := u (.inl x)
  let q (y : Y) := u (.inr (.inl y))
  let b := u (.inr (.inr ()))
  have hp (y) : (∑ x, if R x y then p x else 0) ≤ b := by
    have hy := h (.inr (.inl y))
    simp [Fintype.sum_sum_type, M, mul_ite] at hy
    have e : (∑ x, if R x y then (p x : ℚ) else 0) ≤ (b : ℚ) := by
      dsimp [p,b]; linarith
    exact_mod_cast e
  have hq (x) : b ≤ ∑ y, if R x y then q y else 0 := by
    have hx := h (.inl x)
    simp [Fintype.sum_sum_type, M, mul_ite] at hx
    have e : (b : ℚ) ≤ ∑ y, if R x y then (q y : ℚ) else 0 := by
      dsimp [q,b]; linarith
    exact_mod_cast e
  have hqp : (∑ y, q y) ≤ ∑ x, p x := by
    have hz := h (.inr (.inr ()))
    simp [Fintype.sum_sum_type, M] at hz
    have e : (∑ y, (q y : ℚ)) ≤ ∑ x, (p x : ℚ) := by
      dsimp [p,q]; linarith
    exact_mod_cast e
  refine ⟨p,q,b,?_,hqp,hp,hq⟩
  by_contra! no
  have hzero (x : X) : p x = 0 := by
    obtain ⟨y, hxy⟩ := covers x
    have hl := Finset.single_le_sum (f := fun x => if R x y then p x else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    simp only [hxy, ↓reduceIte] at hl
    exact Nat.eq_zero_of_le_zero (hl.trans ((hp y).trans no))
  have hsum : (∑ y, q y) = 0 := by simpa [hzero] using hqp
  change 0 < ∑ i : X ⊕ Y ⊕ Unit, u i at hu
  simp only [Fintype.sum_sum_type, Fintype.sum_unique] at hu
  change 0 < (∑ x, p x) + ((∑ y, q y) + b) at hu
  simp [hzero, hsum, Nat.eq_zero_of_le_zero no] at hu

noncomputable def countP {X : Type} [Fintype X] (P : X → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter P).card

lemma countMono {X : Type} [Fintype X] {P Q : X → Prop} (h : ∀ x, P x → Q x) :
    countP P ≤ countP Q := by
  classical
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact h x hx

lemma countExt {X : Type} [Fintype X] {P Q : X → Prop} (h : ∀ x, P x ↔ Q x) :
    countP P = countP Q := le_antisymm (countMono fun x => (h x).mp)
      (countMono fun x => (h x).mpr)

lemma countComp {X : Type} [Fintype X] (P : X → Prop) :
    countP P + countP (fun x => ¬ P x) = Fintype.card X := by
  classical
  exact (@Finset.card_filter_add_card_filter_not X Finset.univ P
    (fun x => Classical.propDecidable (P x)) (fun x => Classical.propDecidable (¬ P x))).trans Finset.card_univ

lemma countSum {X : Type} [Fintype X] (P : X → Prop) [DecidablePred P] :
    countP P = ∑ x, if P x then 1 else 0 := by
  classical
  simp only [countP, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : P x <;> simp [h]

lemma countSwap {X Y : Type} [Fintype X] [Fintype Y] (P : X → Y → Prop) :
    ∑ x, countP (P x) = ∑ y, countP (fun x => P x y) := by
  classical
  simp_rw [countSum]
  exact Finset.sum_comm

lemma countReindex {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (P : Y → Prop) :
    countP (fun x => P (e x)) = countP P := by
  classical
  simp only [countSum]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma countAny {X : Type} {Y : Type} [Fintype X] (A : Finset Y) (P : Y → X → Prop) :
    countP (fun x => ∃ y ∈ A, P y x) ≤ ∑ y ∈ A, countP (P y) := by
  classical
  unfold countP
  apply le_trans _ Finset.card_biUnion_le
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨y,hy,h⟩ := hx
  exact Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

lemma countPi {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] (P : I → X → Prop) :
    countP (fun f : I → X => ∀ i, P i (f i)) = ∏ i, countP (P i) := by
  classical
  unfold countP
  rw [← Fintype.card_piFinset]
  congr 1
  ext f
  simp

abbrev Samples {X : Type} (p : X → ℕ) := (x : X) × Fin (p x)

lemma sampleSize {X : Type} [Fintype X] (p : X → ℕ) :
    Fintype.card (Samples p) = ∑ x, p x := by simp [Samples, Fintype.card_sigma]

lemma sampleCount {X : Type} [Fintype X] (p : X → ℕ) (P : X → Prop) [DecidablePred P] :
    countP (fun u : Samples p => P u.1) = ∑ x, if P x then p x else 0 := by
  classical
  rw [countSum, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : P x <;> simp [h]

lemma mulPowBound (v h k : ℕ) : v^k * (v+k*h) ≤ (v+h)^k * v := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ ≤ (v+h) * (v^k * (v+k*h)) := by rw [pow_succ]; nlinarith [Nat.zero_le (v^k*k*h*h)]
      _ ≤ (v+h) * ((v+h)^k*v) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ]; ring

lemma halfPow {A B D h v : ℕ} (hb : 0 < B) (hba : B ≤ A) (hd : h+v=D)
    (hh : B*D ≤ A*h) : 2*v^(A/B) ≤ D^(A/B) := by
  let k := A/B
  have hk : 0 < k := Nat.div_pos hba hb
  have hab : A < (k+1)*B := by simpa [k, Nat.mul_comm B] using Nat.lt_mul_div_succ A hb
  by_cases hv : v = 0
  · change 2*v^k ≤ D^k
    simp [hv, Nat.ne_of_gt hk]
  have hdpos : 0 < D := by omega
  have hhpos : 0 < h := by
    by_contra! hh0
    have := Nat.mul_pos hb hdpos
    simp [Nat.eq_zero_of_le_zero hh0] at hh
    omega
  have e := Nat.mul_lt_mul_of_pos_right hab hhpos
  have hvk : v ≤ k*h := by
    have : B * (h+v) < B*(h+k*h) := by rw [hd]; nlinarith
    exact le_of_lt (Nat.lt_of_add_lt_add_left (Nat.lt_of_mul_lt_mul_left this))
  have ht := mulPowBound v h k
  have : (2*v^k)*v ≤ D^k*v := by
    rw [←hd, Nat.add_comm h v]
    calc
      _ = v^k*(v+v) := by ring
      _ ≤ v^k*(v+k*h) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hvk _)
      _ ≤ _ := ht
  exact Nat.le_of_mul_le_mul_right this (by omega)

lemma banks {W U : Type} [Fintype W] [Fintype U] [Nonempty U]
    (valid : W → Prop) (decode : U → W) (R : W → W → Prop)
    (A B r : ℕ) (hb : 0 < B) (hba : B ≤ A) (hr : Fintype.card W < 2^r)
    (chance : ∀ x, valid x → B * Fintype.card U ≤ A * countP (fun u => R x (decode u))) :
    (∃ (N K : ℕ) (f : Fin N → Finset W), 0 < N ∧ K*B ≤ A ∧
      (∀ j, (f j).card ≤ K) ∧ ∀ x, valid x →
        N ≤ 2 * countP (fun j => ∃ y ∈ f j, R x y)) ∧
    (∃ s : Finset W, s.card*B ≤ r*A ∧ ∀ x, valid x → ∃ y ∈ s, R x y) := by
  classical
  let K := A/B
  let J := Fin K → U
  let N := Fintype.card J
  have hn : 0 < N := Fintype.card_pos
  let bank (j : J) := Finset.univ.image (fun i => decode (j i))
  have sz (j : J) : (bank j).card ≤ K := (Finset.card_image_le).trans (by simp)
  let hit (x : W) (j : J) := ∃ y ∈ bank j, R x y
  have monoK : K*B ≤ A := Nat.div_mul_le_self _ _
  have bad (x : W) (hx : valid x) : 2 * countP (fun j => ¬ hit x j) ≤ N := by
    have he : countP (fun j => ¬ hit x j) =
        countP (fun u : U => ¬R x (decode u))^K := by
      calc
        _ = countP (fun j : Fin K → U => ∀ i, ¬R x (decode (j i))) := by
          apply countExt
          intro j
          simp [hit, bank]
        _ = _ := by rw [countPi (fun (_ : Fin K) (u : U) => ¬R x (decode u))]; simp
    rw [he]
    have := halfPow hb hba (countComp (fun u : U => R x (decode u))) (chance x hx)
    simpa [N,J,K,Fintype.card_fun] using this
  constructor
  · let e := (Fintype.equivFin J).symm
    refine ⟨N,K,fun j => bank (e j),hn,monoK,fun _ => sz _,fun x hx => ?_⟩
    change N ≤ 2 * countP (fun j => hit x (e j))
    rw [countReindex]
    have hh := countComp (hit x)
    have hh' := bad x hx
    change _ = N at hh
    omega
  · let L := Fin r → J
    let misses (x : W) (l : L) := ∀ i, ¬hit x (l i)
    have bound (x : W) (hx : valid x) :
        2^r * countP (misses x) ≤ N^r := by
      change 2^r * countP (fun l : Fin r → J => ∀ i, ¬hit x (l i)) ≤ N^r
      rw [countPi (fun (_ : Fin r) (j : J) => ¬hit x j)]
      simpa [mul_pow] using Nat.pow_le_pow_left (bad x hx) r
    let X := Finset.univ.filter valid
    obtain ⟨l,hl⟩ : ∃ l : L, ∀ x, valid x → ¬misses x l := by
      by_contra! ne
      have allMiss : countP (fun l : L => ∃ x ∈ X, misses x l) = N^r := by
        have h : (fun l : L => ∃ x ∈ X, misses x l) = (fun _ => True) := by
          funext l
          obtain ⟨x,hx,hm⟩ := ne l
          exact propext ⟨fun _ => trivial, fun _ => ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,hm⟩⟩
        rw [h]
        simp [countP,L,N]
      have union := countAny X misses
      rw [allMiss] at union
      have boundSum : 2^r*N^r ≤ X.card*N^r := by
        calc
          _ ≤ 2^r * ∑ x ∈ X, countP (misses x) := Nat.mul_le_mul_left _ union
          _ = ∑ x ∈ X, 2^r * countP (misses x) := Finset.mul_sum ..
          _ ≤ ∑ _x ∈ X, N^r := Finset.sum_le_sum fun x hx => bound x (Finset.mem_filter.mp hx).2
          _ = _ := by simp
      have := Nat.le_of_mul_le_mul_right boundSum (pow_pos hn _)
      have few := lt_of_le_of_lt (Finset.card_le_univ X) hr
      omega
    let s := Finset.univ.biUnion (fun i => bank (l i))
    refine ⟨s,?_,fun x hx => ?_⟩
    · have hsz : s.card ≤ r*K := calc
        _ ≤ ∑ i, (bank (l i)).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin r, K := Finset.sum_le_sum fun _ _ => sz _
        _ = _ := by simp
      calc
        _ ≤ (r*K)*B := Nat.mul_le_mul_right _ hsz
        _ = r*(K*B) := Nat.mul_assoc ..
        _ ≤ _ := Nat.mul_le_mul_left _ monoK
    · have hh := hl x hx
      change ¬∀ i, ¬hit x (l i) at hh
      push Not at hh
      obtain ⟨i,y,hy,hy'⟩ := hh
      exact ⟨y,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hy⟩,hy'⟩

abbrev C := Fin 3

def proper {V : Type} (G : SimpleGraph V) (c : V → C) : Prop :=
  ∀ i j, G.Adj i j → c i ≠ c j

def accepts {V : Type} (Q : Finset (V → C)) (G : SimpleGraph V) : Prop :=
  ∃ c, proper G c ∧ ∃ m ∈ Q, ∀ v, c v ≠ m v

def between {V : Type} (c : V → C) : SimpleGraph V where
  Adj i j := c i ≠ c j
  symm := by constructor; intro i j h; exact h.symm
  loopless := by constructor; intro i h; exact h rfl

theorem perm_of_between {V : Type} {c d : V → C}
    (surj : Function.Surjective c) (hd : proper (between c) d) :
    ∃ p : Equiv.Perm C, ∀ v, p (c v) = d v := by
  classical
  choose w hw using surj
  let e (i : C) := d (w i)
  have inj : Function.Injective e := by
    intro i j eq
    by_contra ne
    apply hd (w i) (w j) _ eq
    change c (w i) ≠ c (w j)
    simpa only [hw] using ne
  have onto := Finite.injective_iff_surjective.mp inj
  refine ⟨Equiv.ofBijective e ⟨inj, onto⟩, fun v => ?_⟩
  obtain ⟨i, hi⟩ := onto (d v)
  have eq : c v = i := by
    by_contra ne
    apply hd v (w i) _ hi.symm
    change c v ≠ c (w i)
    simpa only [hw] using ne
  exact (congrArg e eq).trans hi

abbrev Word (m : ℕ) := Fin m → Fin 3
abbrev WordT (t m : ℕ) := Fin t × Fin m → Fin 3
def Legal {m} (H : SimpleGraph (Fin m)) (x : Word m) := ∀ i j, H.Adj i j → x i ≠ x j
def Hit {V : Type} (x y : V → Fin 3) := ∀ i, x i ≠ y i
def Ext {m t} (H : SimpleGraph (Fin m)) (G : SimpleGraph (Fin t × Fin m)) :=
  ∀ i u v, H.Adj u v → G.Adj (i,u) (i,v)

lemma lowerBound {m t : ℕ} (H : SimpleGraph (Fin m)) (ht : 0 < t)
    (sur : ∀ x, Legal H x → Function.Surjective x)
    (X : Type) [Fintype X] (word : X → Word m) (leg : ∀ x, Legal H (word x))
    (b : ℕ) (bound : ∀ y, countP (fun x => Hit (word x) y) ≤ b)
    {N K : ℕ} (f : Fin N → Finset (WordT t m)) (hn : 0 < N)
    (sz : ∀ j, (f j).card ≤ K)
    (half : ∀ G : SimpleGraph (Fin t × Fin m), Ext H G → (∃ c, proper G c) →
      N ≤ 2 * countP (fun j => accepts (f j) G)) :
    (Fintype.card X)^t ≤ 12*K*b^t := by
  classical
  let T := Fin t → X
  let col (s : T) (v : Fin t × Fin m) := word (s v.1) v.2
  let ok (s : T) (j : Fin N) := accepts (f j) (between (col s))
  have halfCol (s : T) : N ≤ 2 * countP (ok s) :=
    half _ (fun i u v h => leg (s i) u v h) ⟨col s,fun _ _ h => h⟩
  have per (y : WordT t m) (e : Equiv.Perm C) :
      countP (fun s : T => ∀ v, e (col s v) ≠ y v) ≤ b^t := by
    calc
      _ = countP (fun s : Fin t → X => ∀ i, Hit (word (s i)) (fun v => e.symm (y (i,v)))) := by
        apply countExt
        intro s
        constructor
        · intro h i v eq
          apply h (i,v)
          simpa [col] using congrArg e eq
        · intro h v eq
          apply h v.1 v.2
          simpa [col] using congrArg e.symm eq
      _ = _ := countPi (fun (i : Fin t) (x : X) => Hit (word x) (fun v => e.symm (y (i,v))))
      _ ≤ ∏ _ : Fin t, b := Finset.prod_le_prod fun i _ => bound _
      _ = _ := by simp
  have each (j : Fin N) : countP (fun s : T => ok s j) ≤ K*(6*b^t) := by
    let E := (Finset.univ : Finset (Equiv.Perm C)).product (f j)
    let P (z : Equiv.Perm C × WordT t m) (s : T) := ∀ v, z.1 (col s v) ≠ z.2 v
    calc
      _ ≤ countP (fun s => ∃ z ∈ E, P z s) := by
        apply countMono
        rintro s ⟨c,hc,y,hy,h⟩
        have hs : Function.Surjective (col s) := by
          intro k
          obtain ⟨v,hv⟩ := sur _ (leg (s ⟨0,ht⟩)) k
          exact ⟨(⟨0,ht⟩,v),hv⟩
        obtain ⟨e,he⟩ := perm_of_between hs hc
        exact ⟨(e,y),Finset.mem_product.mpr ⟨Finset.mem_univ _,hy⟩,fun v => he v ▸ h v⟩
      _ ≤ _ := countAny E P
      _ ≤ ∑ _z ∈ E, b^t := Finset.sum_le_sum fun z _ => per z.2 z.1
      _ = (f j).card*(6*b^t) := by
        have es : Fintype.card (Equiv.Perm C) = 6 := by simp [C,Fintype.card_perm,Nat.factorial]
        simp [E,Finset.card_product,es]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (sz j)
  have chain : (Fintype.card X)^t*N ≤ (12*K*b^t)*N := calc
    _ = ∑ _s : T, N := by simp [T]
    _ ≤ ∑ s : T, 2*countP (ok s) := Finset.sum_le_sum fun s _ => halfCol s
    _ = 2*∑ j, countP (fun s : T => ok s j) := by rw [←Finset.mul_sum, countSwap]
    _ ≤ 2*∑ _j : Fin N, K*(6*b^t) := Nat.mul_le_mul_left _ (Finset.sum_le_sum fun j _ => each j)
    _ = _ := by simp; ring
  exact Nat.le_of_mul_le_mul_right chain hn

lemma shift3 (k : Fin 3) : k ≠ k+1 := by decide +revert

lemma three_le_four : 3 ≤ 2^2 := by decide

end PEqualNP.Outside.L_lib_3042_aux

open PEqualNP.Outside.L_lib_3042_aux in
set_option maxHeartbeats 1200000 in
theorem PEqualNP.Outside.L_lib_3042 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m : Nat) (H : SimpleGraph (Fin m)),
  let S := Fin m → Fin 3
  let legal := fun (x : S) => ∀ i j, H.Adj i j → x i ≠ x j
  let hit := fun (x y : S) => ∀ i, x i ≠ y i
  (∃ x, legal x) → (∀ x, legal x → Function.Surjective x) →
  ∃ (a b : Nat) (p q : S → Nat),
    0 < b ∧ b ≤ a ∧ 0 < ∑ x, p x ∧ 0 < ∑ y, q y ∧
    (∀ x, ¬ legal x → p x = 0) ∧
    (∀ y, a * (∑ x, if hit x y then p x else 0) ≤ b * ∑ x, p x) ∧
    (∀ x, legal x → b * (∑ y, q y) ≤ a * ∑ y, if hit x y then q y else 0) ∧
    ∀ t : Nat, 0 < t →
      let V := Fin t × Fin m
      let extendsH := fun (G : SimpleGraph V) => ∀ i u v, H.Adj u v → G.Adj (i,u) (i,v)
      let proper := fun (G : SimpleGraph V) (c : V → Fin 3) => ∀ u v, G.Adj u v → c u ≠ c v
      let accepts := fun (G : SimpleGraph V) (A : Finset (V → Fin 3)) =>
        ∃ c, proper G c ∧ ∃ y ∈ A, ∀ v, c v ≠ y v
      let half := fun (N : Nat) (f : Fin N → Finset (V → Fin 3)) =>
        ∀ G, extendsH G → (∃ c, proper G c) →
          N ≤ 2 * ((Finset.univ : Finset (Fin N)).filter (fun j => accepts G (f j))).card
      (∀ (N K : Nat) (f : Fin N → Finset (V → Fin 3)), 0 < N →
        (∀ j, (f j).card ≤ K) → half N f → a^t ≤ 12*K*b^t) ∧
      (∃ (N K : Nat) (f : Fin N → Finset (V → Fin 3)), 0 < N ∧
        (∀ j, (f j).card ≤ K) ∧ half N f ∧ K*b^t ≤ 2*a^t) ∧
      (∃ A : Finset (V → Fin 3), A.card*b^t ≤ (2*m*t+2)*a^t ∧
        ∀ G, extendsH G → ((∃ c, proper G c) ↔ accepts G A))) := by
  classical
  let : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro m H S legal hit hasCol sur
  let X := {x : Word m // Legal H x}
  obtain ⟨x₀,h₀⟩ := hasCol
  let : Nonempty X := ⟨⟨x₀,h₀⟩⟩
  obtain ⟨p,q,b,hb,hqp,hp,hq⟩ := saddle (X := X) (Y := Word m)
    (fun x y => Hit x.val y) (fun x => ⟨fun i => x.val i + 1, fun i => shift3 _⟩)
  let a := ∑ x, p x
  let raw (x : Word m) := if h : Legal H x then p ⟨x,h⟩ else 0
  have rawIn (x : {x : Word m // Legal H x}) : raw x.val = p x := by simp [raw,x.property]
  have rawOut (x : {x : Word m // ¬Legal H x}) : raw x.val = 0 := by simp [raw,x.property]
  have sumRaw : ∑ x, raw x = a := by
    rw [← Fintype.sum_subtype_add_sum_subtype (Legal H)]
    simp only [rawIn, rawOut, Finset.sum_const_zero, add_zero]; rfl
  have bounded (y : Word m) : (∑ x, if hit x y then raw x else 0) ≤ b := by
    rw [← Fintype.sum_subtype_add_sum_subtype (Legal H)]
    simp only [rawIn,rawOut,ite_self,Finset.sum_const_zero,add_zero]
    exact hp y
  have hqtotal : b ≤ ∑ y, q y := by
    apply (hq ⟨x₀,h₀⟩).trans
    apply Finset.sum_le_sum
    intro y _
    split <;> first | exact le_rfl | exact Nat.zero_le _
  have ba : b ≤ a := hqtotal.trans hqp
  refine ⟨a,b,raw,q,hb,ba,by rw [sumRaw]; exact hb.trans_le ba,lt_of_lt_of_le hb hqtotal,
    fun x hx => by dsimp [raw]; exact dite_eq_right hx,?_,?_,?_⟩
  · intro y
    rw [sumRaw,Nat.mul_comm b]
    exact Nat.mul_le_mul_left _ (bounded y)
  · intro x hx
    calc
      _ ≤ b*a := Nat.mul_le_mul_left _ hqp
      _ ≤ (∑ y, if hit x y then q y else 0)*a := Nat.mul_le_mul_right _ (hq ⟨x,hx⟩)
      _ = _ := Nat.mul_comm ..
  intro t ht V extendsH properG accept half
  have psize : Fintype.card (Samples p) = a := sampleSize p
  have pbound (y : Word m) :
      countP (fun s : Samples p => Hit s.1.val y) ≤ b := by
    rw [sampleCount (p := p) (P := fun x : X => Hit x.val y)]
    exact hp y
  refine ⟨?_,?_⟩
  · intro N K f hn sz hf
    have low := lowerBound H ht sur (Samples p) (fun s => s.1.val) (fun s => s.1.property)
      b pbound f hn sz (fun G hG hc => hf G hG hc)
    simpa only [psize] using low
  let U := Fin t → Samples q
  have qsize : Fintype.card (Samples q) = ∑ y, q y := sampleSize q
  have qpos : 0 < Fintype.card (Samples q) := by rw [qsize]; exact hb.trans_le hqtotal
  let : Nonempty (Samples q) := Fintype.card_pos_iff.mp qpos
  let decode (u : U) (v : Fin t × Fin m) := (u v.1).1 v.2
  let valid (x : WordT t m) := ∀ i, Legal H (fun v => x (i,v))
  have chance (x : WordT t m) (hx : valid x) :
      b^t * Fintype.card U ≤ a^t * countP (fun u => Hit x (decode u)) := by
    have upperD : Fintype.card U ≤ a^t := by
      simpa [U,Fintype.card_fun,qsize] using Nat.pow_le_pow_left hqp t
    have lowerH : b^t ≤ countP (fun u => Hit x (decode u)) := by
      have cp : countP (fun u => Hit x (decode u)) =
          ∏ i : Fin t, countP (fun s : Samples q => Hit (fun v => x (i,v)) s.1) := by
        calc
          _ = countP (fun u : Fin t → Samples q => ∀ i, Hit (fun v => x (i,v)) (u i).1) := by
            apply countExt
            intro u
            exact ⟨fun hh i v => hh (i,v),fun hh v => hh v.1 v.2⟩
          _ = _ := countPi (fun (i : Fin t) (s : Samples q) => Hit (fun v => x (i,v)) s.1)
      rw [cp]
      calc
        _ = ∏ _ : Fin t, b := by simp
        _ ≤ _ := Finset.prod_le_prod fun i _ => by
          rw [sampleCount (p := q) (P := fun y => Hit (fun v => x (i,v)) y)]
          exact hq ⟨_,hx i⟩
    calc
      _ ≤ b^t*a^t := Nat.mul_le_mul_left _ upperD
      _ = a^t*b^t := Nat.mul_comm ..
      _ ≤ _ := Nat.mul_le_mul_left _ lowerH
  let r := 2*m*t+1
  have words : Fintype.card (WordT t m) < 2^r := by
    have h : 3^(t*m) ≤ (2^2)^(t*m) := Nat.pow_le_pow_left (show 3 ≤ 2^2 from three_le_four) _
    simp only [WordT,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod] 
    dsimp [r]
    rw [← pow_mul] at h
    have hm : 2*(t*m) = 2*m*t := by ring
    rw [hm] at h
    rw [pow_succ]
    exact lt_of_le_of_lt h (by simp [Nat.mul_two])
  obtain ⟨⟨N,K,f,hn,hKB,hsz,hh⟩,⟨s,hs,hall⟩⟩ :=
    banks valid decode Hit (a^t) (b^t) r (pow_pos hb _) (Nat.pow_le_pow_left ba _) words chance
  have restriction {G : SimpleGraph (Fin t × Fin m)} (he : Ext H G) (c : WordT t m)
      (hc : proper G c) : valid c := fun i u v huv => hc (i,u) (i,v) (he i u v huv)
  refine ⟨⟨N,K,f,hn,hsz,?_,hKB.trans (Nat.le_mul_of_pos_left _ (by exact Nat.succ_pos _))⟩,s,?_,?_⟩
  · rintro G he ⟨c,hc⟩
    have mono : countP (fun j => ∃ y ∈ f j, Hit c y) ≤
        countP (fun j => accepts (f j) G) := countMono (fun j hj => ⟨c,hc,hj⟩)
    exact (hh c (restriction he c hc)).trans (Nat.mul_le_mul_left _ mono)
  · exact hs.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  · intro G he
    constructor
    · rintro ⟨c,hc⟩
      exact ⟨c,hc,hall c (restriction he c hc)⟩
    · rintro ⟨c,hc,_⟩
      exact ⟨c,hc⟩
