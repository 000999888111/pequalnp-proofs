import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_3140_aux

private def toggle {n : Nat} (S : Finset (Fin n)) (i : Fin n) : Finset (Fin n) :=
  if i ∈ S then S.erase i else insert i S

private lemma toggle_ne {n : Nat} (S : Finset (Fin n)) (i : Fin n) : toggle S i ≠ S := by
  intro h
  by_cases hi : i ∈ S
  · have hnot : i ∉ toggle S i := by simp [toggle, hi]
    exact hnot (h.symm ▸ hi)
  · have hmem : i ∈ toggle S i := by simp [toggle, hi]
    exact hi (h ▸ hmem)

private def chi {n : Nat} (S : Finset (Fin n)) (x : Fin n → Bool) : ZMod 3 :=
  ∏ i ∈ S, (if x i then (-1 : ZMod 3) else 1)

private lemma bit_sq (b : Bool) : (if b then (-1 : ZMod 3) else 1) * (if b then (-1 : ZMod 3) else 1) = 1 := by
  cases b <;> decide

private lemma chi_toggle {n : Nat} (S : Finset (Fin n)) (i : Fin n) (x : Fin n → Bool) :
    chi (toggle S i) x = chi S x * (if x i then (-1 : ZMod 3) else 1) := by
  unfold chi toggle
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    have hmul := Finset.mul_prod_erase S (fun j => if x j then (-1 : ZMod 3) else 1) hi
    rw [← hmul]
    calc (∏ j ∈ S.erase i, if x j then (-1 : ZMod 3) else 1)
        = (∏ j ∈ S.erase i, if x j then (-1 : ZMod 3) else 1) *
            ((if x i then (-1 : ZMod 3) else 1) * (if x i then (-1 : ZMod 3) else 1)) := by
          rw [bit_sq, mul_one]
      _ = (if x i then (-1 : ZMod 3) else 1) *
            (∏ j ∈ S.erase i, if x j then (-1 : ZMod 3) else 1) *
            (if x i then (-1 : ZMod 3) else 1) := by ring
  · simp only [hi, ↓reduceIte]
    rw [Finset.prod_insert hi, mul_comm]

private lemma two_pow_sq (n : Nat) : ((2 : ZMod 3) ^ n) * ((2 : ZMod 3) ^ n) = 1 := by
  rw [← mul_pow, show (2 : ZMod 3) * 2 = 1 by decide, one_pow]

private lemma chi_ortho {n : Nat} (S T : Finset (Fin n)) :
    (∑ x : Fin n → Bool, chi S x * chi T x) = if S = T then (2 : ZMod 3) ^ n else 0 := by
  have hmul : ∀ x : Fin n → Bool, chi S x * chi T x =
      ∏ i : Fin n, (if (i ∈ S ↔ i ∈ T) then (1 : ZMod 3) else if x i then -1 else 1) := by
    intro x
    have hS : chi S x = ∏ i : Fin n, if i ∈ S then (if x i then (-1 : ZMod 3) else 1) else 1 := by
      unfold chi; rw [Finset.prod_ite_mem, Finset.univ_inter]
    have hT : chi T x = ∏ i : Fin n, if i ∈ T then (if x i then (-1 : ZMod 3) else 1) else 1 := by
      unfold chi; rw [Finset.prod_ite_mem, Finset.univ_inter]
    rw [hS, hT, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro i _
    by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ T <;> cases x i <;> simp [h1, h2] <;> decide
  simp_rw [hmul]
  trans (∏ i : Fin n, ∑ b : Bool, (if (i ∈ S ↔ i ∈ T) then (1 : ZMod 3) else if b then -1 else 1))
  · exact (Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
      if (i ∈ S ↔ i ∈ T) then (1 : ZMod 3) else if b then -1 else 1)).symm
  have hterm : ∀ i : Fin n,
      (∑ b : Bool, if (i ∈ S ↔ i ∈ T) then (1 : ZMod 3) else if b then -1 else 1) =
        if (i ∈ S ↔ i ∈ T) then 2 else 0 := by
    intro i; by_cases h : (i ∈ S ↔ i ∈ T) <;> simp [h] <;> decide
  simp_rw [hterm]
  by_cases hST : S = T
  · subst hST; simp
  · rw [if_neg hST]
    have hex : ∃ i : Fin n, ¬ (i ∈ S ↔ i ∈ T) := by
      by_contra hall; push Not at hall; exact hST (Finset.ext hall)
    obtain ⟨i0, hi0⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (if_neg hi0)

private lemma chi_dual_ortho {n : Nat} (x y : Fin n → Bool) :
    (∑ S : Finset (Fin n), chi S y * chi S x) = if y = x then (2 : ZMod 3) ^ n else 0 := by
  have hmul : ∀ S : Finset (Fin n), chi S y * chi S x =
      ∏ i ∈ S, (if y i = x i then (1 : ZMod 3) else -1) := by
    intro S
    unfold chi
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro i _
    cases y i <;> cases x i <;> decide
  simp_rw [hmul]
  have hpow : (∑ S : Finset (Fin n), ∏ i ∈ S, (if y i = x i then (1 : ZMod 3) else -1)) =
      ∏ i : Fin n, (1 + if y i = x i then (1 : ZMod 3) else -1) := by
    have := Finset.prod_one_add (s := (Finset.univ : Finset (Fin n)))
      (f := fun i => if y i = x i then (1 : ZMod 3) else -1)
    rw [Finset.powerset_univ] at this
    exact this.symm
  rw [hpow]
  have hterm : ∀ i : Fin n, (1 + if y i = x i then (1 : ZMod 3) else -1) =
      if y i = x i then (2 : ZMod 3) else 0 := by
    intro i; by_cases h : y i = x i <;> simp [h] <;> decide
  simp_rw [hterm]
  by_cases hyx : y = x
  · subst hyx; simp
  · rw [if_neg hyx]
    have hex : ∃ i : Fin n, y i ≠ x i := by
      by_contra hall; push Not at hall; exact hyx (funext hall)
    obtain ⟨i0, hi0⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (if_neg hi0)

private lemma fourier_coeff_eq {n : Nat} (c : Finset (Fin n) → ZMod 3) (T : Finset (Fin n)) :
    (∑ x : Fin n → Bool, (∑ S : Finset (Fin n), c S * chi S x) * chi T x) = (2 : ZMod 3) ^ n * c T := by
  calc (∑ x : Fin n → Bool, (∑ S : Finset (Fin n), c S * chi S x) * chi T x)
      = ∑ x : Fin n → Bool, ∑ S : Finset (Fin n), c S * (chi S x * chi T x) := by
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro S _; ring
    _ = ∑ S : Finset (Fin n), c S * (∑ x : Fin n → Bool, chi S x * chi T x) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro S _; rw [← Finset.mul_sum]
    _ = (2 : ZMod 3) ^ n * c T := by
        simp_rw [chi_ortho]
        rw [Finset.sum_eq_single T]
        · simp [mul_comm]
        · intro S _ hne; simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ T))

private lemma fourier_inversion {n : Nat} (f : (Fin n → Bool) → ZMod 3) (x : Fin n → Bool) :
    (∑ S : Finset (Fin n), ((2 : ZMod 3) ^ n * (∑ y : Fin n → Bool, f y * chi S y)) * chi S x) = f x := by
  calc (∑ S : Finset (Fin n), ((2 : ZMod 3) ^ n * (∑ y : Fin n → Bool, f y * chi S y)) * chi S x)
      = (2 : ZMod 3) ^ n * ∑ S : Finset (Fin n), ∑ y : Fin n → Bool, f y * (chi S y * chi S x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro S _
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl; intro y _; ring
    _ = (2 : ZMod 3) ^ n * ∑ y : Fin n → Bool, f y * (∑ S : Finset (Fin n), chi S y * chi S x) := by
        congr 1; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro y _; rw [← Finset.mul_sum]
    _ = f x := by
        simp_rw [chi_dual_ortho]
        rw [Finset.sum_eq_single x]
        · simp only [↓reduceIte]
          calc (2 : ZMod 3) ^ n * (f x * (2 : ZMod 3) ^ n)
              = ((2 : ZMod 3) ^ n * (2 : ZMod 3) ^ n) * f x := by ring
            _ = f x := by rw [two_pow_sq, one_mul]
        · intro y _ hne; simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ x))

private lemma zmod3_perm_affine (π : Equiv.Perm (ZMod 3)) :
    ∃ a b : ZMod 3, (a = 1 ∨ a = -1) ∧ ∀ s : ZMod 3, π s = a * s + b := by
  refine ⟨π 1 - π 0, π 0, ?_, ?_⟩
  · have h01 : π 0 ≠ π 1 := π.injective.ne (by decide)
    generalize π 0 = y0 at h01
    generalize π 1 = y1 at h01
    fin_cases y0 <;> fin_cases y1 <;> first | exact absurd rfl h01 | decide
  · intro s
    have h01 : π 0 ≠ π 1 := π.injective.ne (by decide)
    have h02 : π 0 ≠ π 2 := π.injective.ne (by decide)
    have h12 : π 1 ≠ π 2 := π.injective.ne (by decide)
    fin_cases s
    · change π 0 = (π 1 - π 0) * 0 + π 0; ring
    · change π 1 = (π 1 - π 0) * 1 + π 0; ring
    · change π 2 = (π 1 - π 0) * 2 + π 0
      generalize π 0 = y0 at h01 h02 ⊢
      generalize π 1 = y1 at h01 h12 ⊢
      generalize π 2 = y2 at h02 h12 ⊢
      fin_cases y0 <;> fin_cases y1 <;> fin_cases y2 <;>
        first | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h12 | rfl

private def affPerm (a b : ZMod 3) (ha : a = 1 ∨ a = -1) : Equiv.Perm (ZMod 3) where
  toFun s := a * s + b
  invFun s := a * (s - b)
  left_inv s := by
    have ha2 : a * a = 1 := by rcases ha with rfl | rfl <;> decide
    calc a * (a * s + b - b) = (a * a) * s := by ring
      _ = s := by rw [ha2, one_mul]
  right_inv s := by
    have ha2 : a * a = 1 := by rcases ha with rfl | rfl <;> decide
    calc a * (a * (s - b)) + b = (a * a) * (s - b) + b := by ring
      _ = s := by rw [ha2, one_mul]; ring

private lemma step_fold_union {n : Nat} (move : Nat → Bool) :
    ∀ (l : List (Fin n × Nat)) (M : Finset (Fin n)) (S0 S1 : Finset (Finset (Fin n))),
      (l.foldl (fun (st : Finset (Fin n) × Finset (Finset (Fin n))) e =>
        let T := toggle st.1 e.1
        (if move e.2 then T else st.1, insert T (insert st.1 st.2))) (M, S0 ∪ S1)).2 =
      S0 ∪ (l.foldl (fun (st : Finset (Fin n) × Finset (Finset (Fin n))) e =>
        let T := toggle st.1 e.1
        (if move e.2 then T else st.1, insert T (insert st.1 st.2))) (M, S1)).2
  | [], _, _, _ => rfl
  | e :: l', M, S0, S1 => by
    simp only [List.foldl_cons]
    have hins : insert (toggle M e.1) (insert M (S0 ∪ S1)) =
        S0 ∪ insert (toggle M e.1) (insert M S1) := by
      ext X; simp only [Finset.mem_insert, Finset.mem_union]; tauto
    rw [hins]
    exact step_fold_union move l' (if move e.2 then toggle M e.1 else M) S0 _

private lemma step_fold_mem_init {n : Nat} (move : Nat → Bool) :
    ∀ (l : List (Fin n × Nat)) (M : Finset (Fin n)) (S0 : Finset (Finset (Fin n))),
      S0 ⊆ (l.foldl (fun (st : Finset (Fin n) × Finset (Finset (Fin n))) e =>
        let T := toggle st.1 e.1
        (if move e.2 then T else st.1, insert T (insert st.1 st.2))) (M, S0)).2
  | [], _, _ => Finset.Subset.refl _
  | e :: l', M, S0 => by
    simp only [List.foldl_cons]
    have hsub : S0 ⊆ insert (toggle M e.1) (insert M S0) :=
      fun X hX => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hX)
    exact Finset.Subset.trans hsub (step_fold_mem_init move l' _ _)

private lemma zipIdx_append_singleton {α : Type*} (l : List α) (a : α) :
    (l ++ [a]).zipIdx = l.zipIdx ++ [(a, l.length)] := by
  have h : ∀ (m : List α) (k : Nat), (m ++ [a]).zipIdx k = m.zipIdx k ++ [(a, k + m.length)] := by
    intro m; induction m with
    | nil => intro k; simp [List.zipIdx]
    | cons x m ih =>
      intro k
      simp only [List.cons_append, List.zipIdx_cons, List.length_cons]
      rw [ih (k + 1)]
      have hk : k + 1 + m.length = k + (m.length + 1) := by omega
      rw [hk]
  simpa using h l 0

private lemma forward_ind {n : Nat} (next : Nat → Bool → Equiv.Perm (ZMod 3))
    (move : Nat → Bool)
    (hmove : ∀ j : Nat, ∀ (a0 b0 a1 b1 : ZMod 3),
      (a0 = 1 ∨ a0 = -1) → (a1 = 1 ∨ a1 = -1) →
      (∀ s, next j false s = a0 * s + b0) → (∀ s, next j true s = a1 * s + b1) →
      move (j) = decide (a0 ≠ a1)) :
    ∀ (r : List (Fin n)) (k0 : Nat) (M : Finset (Fin n)) (cov : Finset (Finset (Fin n)))
      (α : ZMod 3), (α = 1 ∨ α = -1) →
      ∀ (start : ZMod 3),
        ∃ c : Finset (Fin n) → ZMod 3,
          (∀ S, c S ≠ 0 → S ∈ (r.zipIdx k0 |>.foldl (fun (st : Finset (Fin n) × Finset (Finset (Fin n))) e =>
            let T := toggle st.1 e.1
            (if move (r.length + k0 - 1 - e.2) then T else st.1, insert T (insert st.1 st.2)))
            (M, insert M cov)).2) ∧
          ∀ x : Fin n → Bool,
            α * chi M x * (r.reverse.zipIdx.foldl (fun s e => next e.2 (x e.1) s) start) =
              ∑ S : Finset (Fin n), c S * chi S x := by
  intro r
  induction r with
  | nil =>
    intro k0 M cov α _ start
    refine ⟨fun S => if S = M then α * start else 0, ?_, ?_⟩
    · intro S hS
      have hSM : S = M := by by_contra hne; simp [hne] at hS
      subst hSM
      simp [List.zipIdx]
    · intro x
      simp only [List.reverse_nil, List.zipIdx_nil, List.foldl_nil]
      rw [Finset.sum_eq_single M]
      · simp only [↓reduceIte]; ring
      · intro S _ hne; simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ M))
  | cons a r' ih =>
    intro k0 M cov α hα start
    obtain ⟨a0, b0, ha0, hnext0⟩ := zmod3_perm_affine (next r'.length false)
    obtain ⟨a1, b1, ha1, hnext1⟩ := zmod3_perm_affine (next r'.length true)
    have hidx : (a :: r').length + k0 - 1 - k0 = r'.length := by simp
    have hmv : move ((a :: r').length + k0 - 1 - k0) = decide (a0 ≠ a1) := by
      rw [hidx]; exact hmove r'.length a0 b0 a1 b1 ha0 ha1 hnext0 hnext1
    let T := toggle M a
    let M' := if move ((a :: r').length + k0 - 1 - k0) then T else M
    let α' : ZMod 3 := α * a0
    have hα' : α' = 1 ∨ α' = -1 := by
      rcases hα with rfl | rfl <;> rcases ha0 with rfl | rfl <;> decide
    let cov1 := insert T (insert M cov)
    have hcov_eq :
        ((a :: r').zipIdx k0 |>.foldl (fun (st : Finset (Fin n) × Finset (Finset (Fin n))) e =>
          let T := toggle st.1 e.1
          (if move ((a :: r').length + k0 - 1 - e.2) then T else st.1, insert T (insert st.1 st.2)))
          (M, insert M cov)).2 =
        (r'.zipIdx (k0 + 1) |>.foldl (fun (st : Finset (Fin n) × Finset (Finset (Fin n))) e =>
          let T := toggle st.1 e.1
          (if move (r'.length + (k0 + 1) - 1 - e.2) then T else st.1, insert T (insert st.1 st.2)))
          (M', insert M' cov1)).2 := by
      simp only [List.zipIdx_cons, List.foldl_cons]
      have hlen : ∀ j, (a :: r').length + k0 - 1 - j = r'.length + (k0 + 1) - 1 - j := by
        intro j; simp only [List.length_cons]; omega
      have hM' : (if move (r'.length + (k0 + 1) - 1 - k0) then T else M) = M' := by
        dsimp only [M']; rw [hlen k0]
      simp_rw [hlen]
      rw [hM']
      have hins : insert T (insert M (insert M cov)) = insert M' cov1 := by
        ext X; dsimp [M', cov1]; split_ifs <;> simp only [Finset.mem_insert] <;> tauto
      rw [hins]
    obtain ⟨c', hc'_supp, hc'_eq⟩ := ih (k0 + 1) M' cov1 α' hα' start
    let c0 : ZMod 3 := α * -(b0 + b1)
    let c1 : ZMod 3 := α * -(b0 - b1)
    let c : Finset (Fin n) → ZMod 3 := fun S =>
      c' S + (if S = M then c0 else 0) + (if S = T then c1 else 0)
    refine ⟨c, ?_, ?_⟩
    · intro S hS
      rw [hcov_eq]
      by_cases hSM : S = M
      · rw [hSM]
        exact step_fold_mem_init (fun j => move (r'.length + (k0 + 1) - 1 - j)) _ _ _
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self M cov)))
      · by_cases hST : S = T
        · rw [hST]
          exact step_fold_mem_init (fun j => move (r'.length + (k0 + 1) - 1 - j)) _ _ _
            (Finset.mem_insert_of_mem (Finset.mem_insert_self T _))
        · have hc'S : c' S ≠ 0 := by
            dsimp [c] at hS; simp [hSM, hST] at hS; exact hS
          exact hc'_supp S hc'S
    · intro x
      rw [List.reverse_cons, zipIdx_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
      let s' := r'.reverse.zipIdx.foldl (fun s e => next e.2 (x e.1) s) start
      have hstep : next r'.length (x a) s' =
          (a0 * (if decide (a0 ≠ a1) then (if x a then (-1 : ZMod 3) else 1) else 1)) * s' +
          (-(b0 + b1) + -(b0 - b1) * (if x a then (-1 : ZMod 3) else 1)) := by
        cases hxa : x a
        · rw [hnext0]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have h1 : (-(b0 + b1) + -(b0 - b1) * (1 : ZMod 3)) = b0 := by
            have : (-(b0 + b1) + -(b0 - b1) * (1 : ZMod 3)) = (-2 : ZMod 3) * b0 := by ring
            rw [this, show (-2 : ZMod 3) = 1 by decide, one_mul]
          rw [h1]; split_ifs <;> ring
        · rw [hnext1]
          simp only [↓reduceIte]
          have h1 : (-(b0 + b1) + -(b0 - b1) * (-1 : ZMod 3)) = b1 := by
            have : (-(b0 + b1) + -(b0 - b1) * (-1 : ZMod 3)) = (-2 : ZMod 3) * b1 := by ring
            rw [this, show (-2 : ZMod 3) = 1 by decide, one_mul]
          rw [h1]
          have hsl : a0 * (if decide (a0 ≠ a1) then (-1 : ZMod 3) else 1) = a1 := by
            rcases ha0 with rfl | rfl <;> rcases ha1 with rfl | rfl <;> decide
          rw [hsl]
      have hchiM' : chi M' x = chi M x * (if decide (a0 ≠ a1) then (if x a then (-1 : ZMod 3) else 1) else 1) := by
        dsimp only [M']
        by_cases hd : decide (a0 ≠ a1) = true
        · have hm : move ((a :: r').length + k0 - 1 - k0) = true := by rw [hmv, hd]
          simp only [hm, hd, ↓reduceIte]; exact chi_toggle M a x
        · have hm : move ((a :: r').length + k0 - 1 - k0) = false := by
            rw [hmv]; exact Bool.eq_false_iff.mpr hd
          simp only [hm, hd, Bool.false_eq_true, ↓reduceIte]; ring
      have hlhs : α * chi M x * next r'.length (x a) s' =
          α' * chi M' x * s' + c0 * chi M x + c1 * chi T x := by
        rw [hstep, hchiM', chi_toggle M a x]
        dsimp [α', c0, c1, T]
        ring
      have hrhs : (∑ S : Finset (Fin n), c S * chi S x) =
          (∑ S : Finset (Fin n), c' S * chi S x) + c0 * chi M x + c1 * chi T x := by
        have hadd : ∀ S : Finset (Fin n), c S * chi S x =
            c' S * chi S x + (if S = M then c0 * chi M x else 0) + (if S = T then c1 * chi T x else 0) := by
          intro S; dsimp [c]
          by_cases h1 : S = M
          · rw [h1]
            by_cases h2 : M = T
            · rw [h2]; simp only [↓reduceIte]; ring
            · simp only [↓reduceIte, h2]; ring
          · by_cases h2 : S = T
            · rw [h2] at h1 ⊢; simp only [h1, ↓reduceIte]; ring
            · simp only [h1, h2, ↓reduceIte]; ring
        simp_rw [hadd]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp only [List.length_reverse]
      rw [hlhs, hc'_eq x, hrhs]

private lemma backward_ind {n : Nat} (move : Nat → Bool) :
    ∀ (r : List (Fin n)) (k0 : Nat) (M : Finset (Fin n)) (α : ZMod 3), (α = 1 ∨ α = -1) →
      ∀ (want : Finset (Fin n) → ZMod 3),
        (∀ S, want S ≠ 0 → S ∈ (r.zipIdx k0 |>.foldl (fun (st : Finset (Fin n) × Finset (Finset (Fin n))) e =>
          let T := toggle st.1 e.1
          (if move e.2 then T else st.1, insert T (insert st.1 st.2))) (M, {M})).2) →
        ∃ (start : ZMod 3) (next : Nat → Bool → Equiv.Perm (ZMod 3)),
          ∀ x : Fin n → Bool,
            α * chi M x * (r.reverse.zipIdx.foldl (fun s e => next e.2 (x e.1) s) start) =
              ∑ S : Finset (Fin n), want S * chi S x := by
  intro r
  induction r with
  | nil =>
    intro k0 M α hα want hsupp
    refine ⟨α * want M, fun _ _ => 1, fun x => ?_⟩
    simp only [List.reverse_nil, List.zipIdx_nil, List.foldl_nil]
    have ha2 : α * α = 1 := by rcases hα with rfl | rfl <;> decide
    rw [Finset.sum_eq_single M]
    · calc α * chi M x * (α * want M) = (α * α) * (want M * chi M x) := by ring
        _ = want M * chi M x := by rw [ha2, one_mul]
    · intro S _ hne
      by_cases hw : want S = 0
      · simp [hw]
      · have hm := hsupp S hw
        simp [List.zipIdx] at hm
        exact False.elim (hne hm)
    · intro h; exact False.elim (h (Finset.mem_univ M))
  | cons a r' ih =>
    intro k0 M α hα want hsupp
    let T := toggle M a
    let M' := if move k0 then T else M
    let cov' := (r'.zipIdx (k0 + 1) |>.foldl (fun (st : Finset (Fin n) × Finset (Finset (Fin n))) e =>
      let T := toggle st.1 e.1
      (if move e.2 then T else st.1, insert T (insert st.1 st.2))) (M', {M'})).2
    have hcov_eq :
        ((a :: r').zipIdx k0 |>.foldl (fun (st : Finset (Fin n) × Finset (Finset (Fin n))) e =>
          let T := toggle st.1 e.1
          (if move e.2 then T else st.1, insert T (insert st.1 st.2))) (M, {M})).2 =
        insert T (insert M cov') := by
      simp only [List.zipIdx_cons, List.foldl_cons]
      have hun : insert T (insert M ({M} : Finset (Finset (Fin n)))) =
          ({T, M} : Finset (Finset (Fin n))) ∪ {M'} := by
        ext X; dsimp [M']; split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] <;> tauto
      rw [hun, step_fold_union]
      ext X; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    let c0 : ZMod 3 := if M ∈ cov' then 0 else want M
    let c1 : ZMod 3 := if T ∈ cov' then 0 else want T
    let want' : Finset (Fin n) → ZMod 3 := fun S =>
      if S = M then (if M ∈ cov' then want M else 0)
      else if S = T then (if T ∈ cov' then want T else 0)
      else want S
    have hwant'_supp : ∀ S, want' S ≠ 0 → S ∈ cov' := by
      intro S hS
      dsimp [want'] at hS
      by_cases hSM : S = M
      · subst hSM; simp only [↓reduceIte] at hS
        by_contra hnot; simp [hnot] at hS
      · simp only [hSM, ↓reduceIte] at hS
        by_cases hST : S = T
        · subst hST; simp only [↓reduceIte] at hS
          by_contra hnot; simp [hnot] at hS
        · simp only [hST, ↓reduceIte] at hS
          have hm := hsupp S hS
          rw [hcov_eq] at hm
          rcases Finset.mem_insert.mp hm with rfl | hm1
          · exact False.elim (hST rfl)
          · rcases Finset.mem_insert.mp hm1 with rfl | hm2
            · exact False.elim (hSM rfl)
            · exact hm2
    obtain ⟨start, next', hnext'⟩ := ih (k0 + 1) M' α hα want' hwant'_supp
    let b0 : ZMod 3 := α * (c0 + c1)
    let b1 : ZMod 3 := α * (c0 - c1)
    let a1 : ZMod 3 := if move k0 then -1 else 1
    have ha1 : a1 = 1 ∨ a1 = -1 := by dsimp [a1]; split_ifs <;> simp
    let next : Nat → Bool → Equiv.Perm (ZMod 3) := fun j b =>
      if j = r'.length then (if b then affPerm a1 b1 ha1 else affPerm 1 b0 (Or.inl rfl))
      else next' j b
    refine ⟨start, next, fun x => ?_⟩
    rw [List.reverse_cons, zipIdx_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hfold_eq : r'.reverse.zipIdx.foldl (fun s e => next e.2 (x e.1) s) start =
        r'.reverse.zipIdx.foldl (fun s e => next' e.2 (x e.1) s) start := by
      have hgen : ∀ (l : List (Fin n × Nat)) (s0 : ZMod 3),
          (∀ e ∈ l, e.2 < r'.length) →
          l.foldl (fun s e => next e.2 (x e.1) s) s0 =
            l.foldl (fun s e => next' e.2 (x e.1) s) s0 := by
        intro l; induction l with
        | nil => intro _ _; rfl
        | cons e l' ihl =>
          intro s0 hlt
          simp only [List.foldl_cons]
          have he : e.2 ≠ r'.length := ne_of_lt (hlt e (List.mem_cons_self ..))
          have hstep : next e.2 (x e.1) s0 = next' e.2 (x e.1) s0 := by dsimp [next]; simp [he]
          rw [hstep]
          exact ihl _ (fun e' he' => hlt e' (List.mem_cons_of_mem e he'))
      apply hgen
      intro e he
      have hlt : e.2 < r'.reverse.length := by
        have hm := List.mem_zipIdx he
        omega
      simpa using hlt
    rw [hfold_eq]
    let s' := r'.reverse.zipIdx.foldl (fun s e => next' e.2 (x e.1) s) start
    have ha2 : α * α = 1 := by rcases hα with rfl | rfl <;> decide
    have hstep_val : α * chi M x * next r'.length (x a) s' =
        α * chi M' x * s' + c0 * chi M x + c1 * chi T x := by
      dsimp [next]
      simp only [↓reduceIte]
      have hchiM' : chi M' x = chi M x * (if move k0 then (if x a then (-1 : ZMod 3) else 1) else 1) := by
        dsimp [M']
        by_cases hm : move k0 = true
        · simp only [hm, ↓reduceIte]; exact chi_toggle M a x
        · simp only [hm, Bool.false_eq_true, ↓reduceIte]; ring
      rw [hchiM', chi_toggle M a x]
      cases hxa : x a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp [affPerm, b0, a1]
        have : α * chi M x * (1 * s' + α * (c0 + c1)) =
            α * (chi M x * (if move k0 then 1 else 1)) * s' + (α * α) * (c0 * chi M x + c1 * (chi M x * 1)) := by
          split_ifs <;> ring
        rw [this, ha2, one_mul]
        split_ifs <;> ring
      · simp only [↓reduceIte]
        dsimp [affPerm, b1, a1]
        have : α * chi M x * ((if move k0 then -1 else 1) * s' + α * (c0 - c1)) =
            α * (chi M x * (if move k0 then -1 else 1)) * s' + (α * α) * (c0 * chi M x + c1 * (chi M x * -1)) := by
          split_ifs <;> ring
        rw [this, ha2, one_mul]
        ring
    simp only [List.length_reverse]
    rw [hstep_val, hnext' x]
    have hneTM : T ≠ M := toggle_ne M a
    have hsum_eq : (∑ S : Finset (Fin n), want' S * chi S x) + c0 * chi M x + c1 * chi T x =
        ∑ S : Finset (Fin n), want S * chi S x := by
      have hadd : ∀ S : Finset (Fin n), want S * chi S x =
          want' S * chi S x + (if S = M then c0 * chi M x else 0) + (if S = T then c1 * chi T x else 0) := by
        intro S
        dsimp [want', c0, c1]
        by_cases hSM : S = M
        · subst hSM
          simp only [↓reduceIte, hneTM.symm]
          split_ifs <;> ring
        · by_cases hST : S = T
          · subst hST
            simp only [hSM, ↓reduceIte]
            split_ifs <;> ring
          · simp only [hSM, hST, ↓reduceIte]; ring
      simp_rw [hadd]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hsum_eq

open Classical in
private lemma main_thm (n : Nat) (route : List (Fin n)) (f : (Fin n → Bool) → ZMod 3) :
    let Mask := Finset (Fin n)
    let toggle := fun (S : Mask) (i : Fin n) => if i ∈ S then S.erase i else insert i S
    let weight := fun (S : Mask) =>
      ∑ x : Fin n → Bool, f x * ∏ i ∈ S, (if x i then (-1 : ZMod 3) else 1)
    let covered := fun (move : Nat → Bool) =>
      (route.reverse.zipIdx.foldl (fun (st : Mask × Finset Mask) e =>
        let T := toggle st.1 e.1
        (if move e.2 then T else st.1, insert T (insert st.1 st.2)))
        ((∅ : Mask), ({∅} : Finset Mask))).2
    (∃ (start : ZMod 3) (next : Nat → Bool → Equiv.Perm (ZMod 3)),
      ∀ x, route.zipIdx.foldl (fun s e => next e.2 (x e.1) s) start = f x) ↔
      ∃ move : Nat → Bool, ∀ S : Mask, weight S ≠ 0 → S ∈ covered move := by
  intro Mask toggle' weight covered
  constructor
  · rintro ⟨start, next, hnext⟩
    let slope : Equiv.Perm (ZMod 3) → ZMod 3 := fun π => π 1 - π 0
    let moveRaw : Nat → Bool := fun j => decide (slope (next j false) ≠ slope (next j true))
    have hmove : ∀ j : Nat, ∀ (a0 b0 a1 b1 : ZMod 3),
        (a0 = 1 ∨ a0 = -1) → (a1 = 1 ∨ a1 = -1) →
        (∀ s, next j false s = a0 * s + b0) → (∀ s, next j true s = a1 * s + b1) →
        moveRaw j = decide (a0 ≠ a1) := by
      intro j a0 b0 a1 b1 _ _ h0 h1
      have hs0 : slope (next j false) = a0 := by dsimp [slope]; rw [h0 1, h0 0]; ring
      have hs1 : slope (next j true) = a1 := by dsimp [slope]; rw [h1 1, h1 0]; ring
      dsimp [moveRaw]; rw [hs0, hs1]
    obtain ⟨c, hc_supp, hc_eq⟩ := forward_ind next moveRaw hmove route.reverse 0 ∅ {∅} 1 (Or.inl rfl) start
    let move : Nat → Bool := fun j => moveRaw (route.reverse.length + 0 - 1 - j)
    refine ⟨move, fun S hS => ?_⟩
    have hf_eq : ∀ x, f x = ∑ T : Mask, c T * chi T x := by
      intro x
      have h1 := hc_eq x
      rw [List.reverse_reverse, chi, Finset.prod_empty, mul_one, one_mul, hnext x] at h1
      exact h1
    have hwt : weight S = (2 : ZMod 3) ^ n * c S := by
      dsimp [weight]
      simp_rw [hf_eq]
      exact fourier_coeff_eq c S
    have hcS : c S ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hwt; exact hS hwt
    have hmem := hc_supp S hcS
    have hins : insert (∅ : Mask) ({∅} : Finset Mask) = {∅} := by simp
    rw [hins] at hmem
    exact hmem
  · rintro ⟨move, hcov⟩
    let want : Mask → ZMod 3 := fun S => (2 : ZMod 3) ^ n * weight S
    have hwant_supp : ∀ S, want S ≠ 0 → S ∈ covered move := by
      intro S hS
      apply hcov S
      intro h0; dsimp [want] at hS; rw [h0, mul_zero] at hS; exact hS rfl
    obtain ⟨start, next, hnext⟩ := backward_ind move route.reverse 0 ∅ 1 (Or.inl rfl) want hwant_supp
    refine ⟨start, next, fun x => ?_⟩
    have h1 := hnext x
    rw [List.reverse_reverse, chi, Finset.prod_empty, mul_one, one_mul] at h1
    rw [h1]
    exact fourier_inversion f x

end PEqualNP.Outside.L_lib_3140_aux

theorem PEqualNP.Outside.L_lib_3140 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (n : Nat) (route : List (Fin n)) (f : (Fin n → Bool) → ZMod 3),
  let Mask := Finset (Fin n)
  let toggle := fun (S : Mask) (i : Fin n) => if i ∈ S then S.erase i else insert i S
  let weight := fun (S : Mask) =>
    ∑ x : Fin n → Bool, f x * ∏ i ∈ S, (if x i then (-1 : ZMod 3) else 1)
  let covered := fun (move : Nat → Bool) =>
    (route.reverse.zipIdx.foldl (fun (st : Mask × Finset Mask) e =>
      let T := toggle st.1 e.1
      (if move e.2 then T else st.1, insert T (insert st.1 st.2)))
      ((∅ : Mask), ({∅} : Finset Mask))).2
  (∃ (start : ZMod 3) (next : Nat → Bool → Equiv.Perm (ZMod 3)),
    ∀ x, route.zipIdx.foldl (fun s e => next e.2 (x e.1) s) start = f x) ↔
    ∃ move : Nat → Bool, ∀ S : Mask, weight S ≠ 0 → S ∈ covered move := by
  intro n route f
  dsimp only
  convert PEqualNP.Outside.L_lib_3140_aux.main_thm n route f
