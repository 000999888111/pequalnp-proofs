import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1855_aux

noncomputable section

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

def priceF (b : Nat) : Nat :=
  if b = 0 then 1 else if b % 2 = 1 then 2 ^ (b - 1) else 3 * 2 ^ (b - 2)

lemma priceF_pos (b : Nat) : 1 ≤ priceF b := by
  unfold priceF
  split_ifs
  · omega
  · exact Nat.one_le_two_pow
  · have : 1 ≤ 2 ^ (b - 2) := Nat.one_le_two_pow
    omega

lemma priceF_ge_pow {b : Nat} (hb : 1 ≤ b) : 2 ^ (b - 1) ≤ priceF b := by
  unfold priceF
  have hb0 : b ≠ 0 := by omega
  simp only [hb0, ↓reduceIte]
  split_ifs with hodd
  · exact le_refl _
  · have hb2 : 2 ≤ b := by omega
    have hpow : 2 ^ (b - 1) = 2 * 2 ^ (b - 2) := by
      have heq : b - 1 = (b - 2) + 1 := by omega
      rw [heq, pow_succ']
    omega

lemma priceF_lt_two_pow {r : Nat} (hr : 1 ≤ r) : priceF r < 2 ^ r := by
  unfold priceF
  have hr0 : r ≠ 0 := by omega
  simp only [hr0, ↓reduceIte]
  split_ifs with hodd
  · have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
      have heq : r = (r - 1) + 1 := by omega
      conv_lhs => rw [heq, pow_succ']
    have hpos : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
    omega
  · have hr2 : 2 ≤ r := by omega
    have hpow : 2 ^ r = 4 * 2 ^ (r - 2) := by
      have heq : r = 2 + (r - 2) := by omega
      conv_lhs => rw [heq, pow_add]
      norm_num
    have hpos : 1 ≤ 2 ^ (r - 2) := Nat.one_le_two_pow
    omega

lemma three_pow_le_nine_mul_sq {r m : Nat} (hr : 1 ≤ r) (hm : priceF (r - 1) ≤ m) :
    3 ^ r ≤ 9 * m ^ 2 := by
  have hm1 : 1 ≤ m := le_trans (priceF_pos (r - 1)) hm
  by_cases hr1 : r = 1
  · subst hr1
    have hsq : 1 ≤ m ^ 2 := by nlinarith
    omega
  · have hr2 : 2 ≤ r := by omega
    have hp : 2 ^ (r - 2) ≤ m := by
      have h1 := priceF_ge_pow (b := r - 1) (by omega)
      have h2 : r - 1 - 1 = r - 2 := by omega
      rw [h2] at h1
      exact le_trans h1 hm
    have h3le4 : 3 ^ (r - 2) ≤ 4 ^ (r - 2) := Nat.pow_le_pow_left (by omega) (r - 2)
    have h4eq : 4 ^ (r - 2) = (2 ^ (r - 2)) ^ 2 := by
      calc 4 ^ (r - 2) = (2 ^ 2) ^ (r - 2) := by norm_num
        _ = 2 ^ (2 * (r - 2)) := (pow_mul 2 2 (r - 2)).symm
        _ = 2 ^ ((r - 2) * 2) := by rw [mul_comm]
        _ = (2 ^ (r - 2)) ^ 2 := pow_mul 2 (r - 2) 2
    have hsq : (2 ^ (r - 2)) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hp 2
    have h3r : 3 ^ r = 9 * 3 ^ (r - 2) := by
      have heq : r = 2 + (r - 2) := by omega
      rw [heq, pow_add]
      norm_num
    rw [h3r]
    exact Nat.mul_le_mul_left 9 (le_trans h3le4 (h4eq ▸ hsq))

def dot3 {k : Nat} (u v : Fin k → Fin 3) : Fin 3 :=
  ∑ i : Fin k, u i * v i

lemma dot3_neg_right {k : Nat} (u v : Fin k → Fin 3) : dot3 u (-v) = -dot3 u v := by
  unfold dot3
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.neg_apply, mul_neg]

lemma dot3_add_left {k : Nat} (u1 u2 v : Fin k → Fin 3) :
    dot3 (u1 + u2) v = dot3 u1 v + dot3 u2 v := by
  unfold dot3
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply, add_mul]

lemma dot3_add_right {k : Nat} (u v1 v2 : Fin k → Fin 3) :
    dot3 u (v1 + v2) = dot3 u v1 + dot3 u v2 := by
  unfold dot3
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply, mul_add]

lemma dot3_sub_right {k : Nat} (u v1 v2 : Fin k → Fin 3) :
    dot3 u (v1 - v2) = dot3 u v1 - dot3 u v2 := by
  unfold dot3
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply, mul_sub]

def supp3 {k : Nat} (u : Fin k → Fin 3) : Finset (Fin k) :=
  Finset.univ.filter (fun i : Fin k => u i ≠ 0)

def wt3 {k : Nat} (u : Fin k → Fin 3) : Nat := (supp3 u).card

def wordsOn {k : Nat} (S : Finset (Fin k)) : Finset (Fin k → Fin 3) :=
  Finset.univ.filter (fun u : Fin k → Fin 3 => ∀ i : Fin k, i ∉ S → u i = 0)

lemma wordsOn_card {k : Nat} (S : Finset (Fin k)) : (wordsOn S).card = 3 ^ S.card := by
  let e : {u : Fin k → Fin 3 // u ∈ wordsOn S} ≃ ({i : Fin k // i ∈ S} → Fin 3) :=
    { toFun := fun u i => u.1 i.1
      invFun := fun f =>
        ⟨fun i => if h : i ∈ S then f ⟨i, h⟩ else 0, by
          simp only [wordsOn, Finset.mem_filter, Finset.mem_univ, true_and]
          intro i hi; simp [hi]⟩
      left_inv := by
        rintro ⟨u, hu⟩
        apply Subtype.ext
        funext i
        by_cases hi : i ∈ S
        · simp [hi]
        · simp only [hi, ↓reduceDIte]
          exact ((Finset.mem_filter.mp hu).2 i hi).symm
      right_inv := by
        intro f
        funext ⟨i, hi⟩
        simp [hi] }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

lemma wt3_le_of_mem_wordsOn {k : Nat} {S : Finset (Fin k)} {u : Fin k → Fin 3}
    (hu : u ∈ wordsOn S) : wt3 u ≤ S.card := by
  apply Finset.card_le_card
  intro i hi
  by_contra hnot
  have h0 := (Finset.mem_filter.mp hu).2 i hnot
  exact (Finset.mem_filter.mp hi).2 h0

def phi3 (t : Fin 3) : Int := if t = 0 then 2 else -1

def psi3 (t : Fin 3) : Int := if t = 0 then 0 else if t = 1 then 1 else -1

lemma phi3_neg (t : Fin 3) : phi3 (-t) = phi3 t := by fin_cases t <;> decide

lemma psi3_neg (t : Fin 3) : psi3 (-t) = -psi3 t := by fin_cases t <;> decide

lemma three_mul_psi3_mul (a b : Fin 3) :
    3 * (psi3 a * psi3 b) = phi3 (a - b) - phi3 (a + b) := by
  fin_cases a <;> fin_cases b <;> decide

lemma phi3_mul (a b : Fin 3) :
    phi3 a * phi3 b = phi3 (a - b) + phi3 (a + b) := by
  fin_cases a <;> fin_cases b <;> decide

lemma phi3_sum_three (t : Fin 3) : phi3 t + phi3 (t + 1) + phi3 (t + 2) = 0 := by
  fin_cases t <;> decide

lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

lemma sum_wordsOn_phi3 {k : Nat} (S : Finset (Fin k)) (a : Fin k → Fin 3) :
    (wordsOn S).sum (fun u => (phi3 (dot3 u a) : ℚ)) =
      if (∀ i ∈ S, a i = 0) then (2 * 3 ^ S.card : ℚ) else 0 := by
  by_cases hall : ∀ i ∈ S, a i = 0
  · rw [if_pos hall]
    have hconst : ∀ u ∈ wordsOn S, (phi3 (dot3 u a) : ℚ) = 2 := by
      intro u hu
      have hdot : dot3 u a = 0 := by
        unfold dot3
        apply Finset.sum_eq_zero
        intro i _
        by_cases hi : i ∈ S
        · rw [hall i hi, mul_zero]
        · rw [(Finset.mem_filter.mp hu).2 i hi, zero_mul]
      rw [hdot]; norm_num [phi3]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, wordsOn_card, nsmul_eq_mul]
    push_cast
    ring
  · simp only [hall, ↓reduceIte]
    push Not at hall
    rcases hall with ⟨i0, hi0S, ha0⟩
    let step : (Fin k → Fin 3) → (Fin k → Fin 3) := fun u => Function.update u i0 (u i0 + 1)
    have hstep_mem : ∀ u ∈ wordsOn S, step u ∈ wordsOn S := by
      intro u hu
      simp only [wordsOn, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      intro i hi
      have hne : i ≠ i0 := fun h => hi (h ▸ hi0S)
      simp only [step, Function.update_of_ne hne]
      exact hu i hi
    have hstep_bij : ∀ (f : (Fin k → Fin 3) → ℚ),
        (wordsOn S).sum (fun u => f (step u)) = (wordsOn S).sum f := by
      intro f
      apply Finset.sum_bij (fun u _ => step u)
      · exact hstep_mem
      · intro u1 _ u2 _ heq
        funext i
        by_cases hi : i = i0
        · subst hi
          have h1 := congrFun heq i
          simp only [step, Function.update_self] at h1
          exact add_right_cancel h1
        · have h1 := congrFun heq i
          simp only [step, Function.update_of_ne hi] at h1
          exact h1
      · intro u hu
        let u' : Fin k → Fin 3 := Function.update u i0 (u i0 - 1)
        refine ⟨u', ?_, ?_⟩
        · simp only [wordsOn, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          intro i hi
          have hne : i ≠ i0 := fun h => hi (h ▸ hi0S)
          simp only [u', Function.update_of_ne hne]
          exact hu i hi
        · funext i
          by_cases hi : i = i0
          · subst hi
            simp only [step, u', Function.update_self, sub_add_cancel]
          · simp only [step, u', Function.update_of_ne hi]
      · intro _ _; rfl
    have hdot_step : ∀ u : Fin k → Fin 3, dot3 (step u) a = dot3 u a + a i0 := by
      intro u
      unfold dot3
      have h1 : ∀ i : Fin k, step u i * a i = u i * a i + (if i = i0 then a i0 else 0) := by
        intro i
        by_cases hi : i = i0
        · subst hi
          simp only [step, Function.update_self, ↓reduceIte, add_mul, one_mul]
        · simp only [step, Function.update_of_ne hi, hi, ↓reduceIte, add_zero]
      simp_rw [h1]
      rw [Finset.sum_add_distrib]
      simp
    have h3 : 3 * (wordsOn S).sum (fun u => (phi3 (dot3 u a) : ℚ)) = 0 := by
      have hsum1 := hstep_bij (fun u => (phi3 (dot3 u a) : ℚ))
      have hsum2 := hstep_bij (fun u => (phi3 (dot3 (step u) a) : ℚ))
      have hcomb : 3 * (wordsOn S).sum (fun u => (phi3 (dot3 u a) : ℚ)) =
          (wordsOn S).sum (fun u =>
            (phi3 (dot3 u a) : ℚ) + (phi3 (dot3 (step u) a) : ℚ) +
            (phi3 (dot3 (step (step u)) a) : ℚ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum2, hsum1]
        ring
      rw [hcomb]
      apply Finset.sum_eq_zero
      intro u _
      rw [hdot_step (step u), hdot_step u]
      have ha12 : a i0 = 1 ∨ a i0 = 2 := by
        rcases fin3_cases (a i0) with hval | hval | hval
        · exact absurd hval ha0
        · exact Or.inl hval
        · exact Or.inr hval
      rcases ha12 with h1 | h2
      · rw [h1]
        have ha1 : dot3 u a + 1 + 1 = dot3 u a + 2 := by rw [add_assoc]; congr 1
        rw [ha1]
        exact_mod_cast phi3_sum_three (dot3 u a)
      · rw [h2]
        have ha2 : dot3 u a + 2 + 2 = dot3 u a + 1 := by rw [add_assoc]; congr 1
        rw [ha2]
        have hcomm : (phi3 (dot3 u a) : ℚ) + (phi3 (dot3 u a + 2) : ℚ) + (phi3 (dot3 u a + 1) : ℚ) =
            (phi3 (dot3 u a) : ℚ) + (phi3 (dot3 u a + 1) : ℚ) + (phi3 (dot3 u a + 2) : ℚ) := by ring
        rw [hcomm]
        exact_mod_cast phi3_sum_three (dot3 u a)
    linarith

def isPos3 {k : Nat} (v : Fin k → Fin 3) : Prop :=
  ∃ i : Fin k, v i = 1 ∧ ∀ j : Fin k, j < i → v j = 0

instance instDecidableIsPos3 {k : Nat} (v : Fin k → Fin 3) : Decidable (isPos3 v) := by
  unfold isPos3; infer_instance

lemma isPos3_not_zero {k : Nat} {v : Fin k → Fin 3} (hv : isPos3 v) : v ≠ 0 := by
  rcases hv with ⟨i, hi, _⟩
  intro h0
  rw [h0] at hi
  simp only [Pi.zero_apply] at hi
  exact absurd hi (by decide)

lemma isPos3_not_neg {k : Nat} {v : Fin k → Fin 3} (hv : isPos3 v) : ¬ isPos3 (-v) := by
  rcases hv with ⟨i, hi, hlt⟩
  rintro ⟨i', hi', hlt'⟩
  rcases lt_trichotomy i i' with h1 | rfl | h2
  · have h0 := hlt' i h1
    simp only [Pi.neg_apply, hi] at h0
    exact absurd h0 (by decide)
  · simp only [Pi.neg_apply, hi] at hi'
    exact absurd hi' (by decide)
  · have h0 := hlt i' h2
    simp only [Pi.neg_apply, h0] at hi'
    exact absurd hi' (by decide)

lemma isPos3_trichotomy {k : Nat} (v : Fin k → Fin 3) :
    v = 0 ∨ isPos3 v ∨ isPos3 (-v) := by
  by_cases hv : v = 0
  · exact Or.inl hv
  · right
    have hex : ∃ i : Fin k, v i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    let S : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => v i ≠ 0)
    have hSne : S.Nonempty := by
      rcases hex with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let i0 := S.min' hSne
    have hi0_mem : i0 ∈ S := Finset.min'_mem S hSne
    have hi0_ne : v i0 ≠ 0 := (Finset.mem_filter.mp hi0_mem).2
    have hlt0 : ∀ j : Fin k, j < i0 → v j = 0 := by
      intro j hj
      by_contra hne
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      have hle := Finset.min'_le S j hjS
      exact not_le_of_gt hj hle
    have h12 : v i0 = 1 ∨ v i0 = 2 := by
      rcases fin3_cases (v i0) with hval | hval | hval
      · exact absurd hval hi0_ne
      · exact Or.inl hval
      · exact Or.inr hval
    rcases h12 with h1 | h2
    · exact Or.inl ⟨i0, h1, hlt0⟩
    · refine Or.inr ⟨i0, ?_, ?_⟩
      · simp only [Pi.neg_apply, h2]; decide
      · intro j hj; simp only [Pi.neg_apply, hlt0 j hj, neg_zero]

lemma neg_neg_fin3_vec {k : Nat} (v : Fin k → Fin 3) : -(-v) = v := neg_neg v

def signedSum {m : Nat} (c : Fin m → Fin 3) (s : Fin m → Bool) : Fin 3 :=
  ∑ j : Fin m, if s j then c j else -c j

lemma signedSum_not {m : Nat} (c : Fin m → Fin 3) (s : Fin m → Bool) :
    signedSum c (fun j => !s j) = -signedSum c s := by
  unfold signedSum
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases hs : s j <;> simp [hs]

lemma signed_count_one_eq_two {m : Nat} (c : Fin m → Fin 3) :
    (Finset.univ.filter (fun s : Fin m → Bool => signedSum c s = 1)).card =
    (Finset.univ.filter (fun s : Fin m → Bool => signedSum c s = 2)).card := by
  apply Finset.card_bij (fun s _ => fun j => !s j)
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rw [signedSum_not, hs]; decide
  · intro s1 _ s2 _ heq
    funext j
    have h1 := congrFun heq j
    cases hs1 : s1 j <;> cases hs2 : s2 j <;> simp [hs1, hs2] at h1 ⊢
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine ⟨fun j => !s j, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [signedSum_not, hs]; decide
    · funext j; simp

lemma signed_sum_diff : ∀ (m : Nat) (c : Fin m → Fin 3),
    let N0 := (Finset.univ.filter (fun s : Fin m → Bool => signedSum c s = 0)).card
    let N1 := (Finset.univ.filter (fun s : Fin m → Bool => signedSum c s = 1)).card
    let Z := (Finset.univ.filter (fun j : Fin m => c j = 0)).card
    (N0 : Int) - (N1 : Int) = (-1 : Int) ^ (m - Z) * (2 : Int) ^ Z := by
  intro m
  induction m with
  | zero =>
    intro c
    have hN0 : (Finset.univ.filter (fun s : Fin 0 → Bool => signedSum c s = 0)).card = 1 := by
      have : Finset.univ.filter (fun s : Fin 0 → Bool => signedSum c s = 0) = Finset.univ := by
        ext s; simp [signedSum]
      rw [this]; simp
    have hN1 : (Finset.univ.filter (fun s : Fin 0 → Bool => signedSum c s = 1)).card = 0 := by
      have : Finset.univ.filter (fun s : Fin 0 → Bool => signedSum c s = 1) = ∅ := by
        ext s; simp [signedSum]
      rw [this]; simp
    have hZ : (Finset.univ.filter (fun j : Fin 0 => c j = 0)).card = 0 := by simp
    dsimp only
    rw [hN0, hN1, hZ]
    norm_num
  | succ m ih =>
    intro c
    let c' : Fin m → Fin 3 := fun j => c j.castSucc
    let lastC := c (Fin.last m)
    let fN : Fin 3 → Nat := fun t => (Finset.univ.filter (fun s : Fin m → Bool => signedSum c' s = t)).card
    have hfN12 : fN 1 = fN 2 := signed_count_one_eq_two c'
    have hsplit_card : ∀ t : Fin 3,
        (Finset.univ.filter (fun s : Fin (m + 1) → Bool => signedSum c s = t)).card =
          fN (t - lastC) + fN (t + lastC) := by
      intro t
      set S := Finset.univ.filter (fun s : Fin (m + 1) → Bool => signedSum c s = t)
      let ST := S.filter (fun s => s (Fin.last m) = true)
      let SF := S.filter (fun s => s (Fin.last m) = false)
      have hSTF : S = ST ∪ SF := by
        ext s
        simp only [ST, SF, Finset.mem_union, Finset.mem_filter]
        cases s (Fin.last m) <;> simp
      have hdisj : Disjoint ST SF := by
        rw [Finset.disjoint_left]
        intro s h1 h2
        have a1 := (Finset.mem_filter.mp h1).2
        have a2 := (Finset.mem_filter.mp h2).2
        rw [a1] at a2; exact absurd a2 (by decide)
      have hST_card : ST.card = fN (t - lastC) := by
        apply Finset.card_bij (fun s _ => fun j : Fin m => s j.castSucc)
        · intro s hs
          rcases Finset.mem_filter.mp hs with ⟨hsS, hsT⟩
          have hsum := (Finset.mem_filter.mp hsS).2
          simp only [signedSum, Fin.sum_univ_castSucc, hsT, ↓reduceIte] at hsum
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, signedSum, c', lastC]
          exact eq_sub_of_add_eq hsum
        · intro s1 h1 s2 h2 heq
          have t1 := (Finset.mem_filter.mp h1).2
          have t2 := (Finset.mem_filter.mp h2).2
          funext j
          refine Fin.lastCases ?_ (fun i => congrFun heq i) j
          rw [t1, t2]
        · intro s' hs'
          let s : Fin (m + 1) → Bool := Fin.snoc s' true
          refine ⟨s, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [s]⟩
            have hsum' := (Finset.mem_filter.mp hs').2
            simp only [signedSum, Fin.sum_univ_castSucc, s, Fin.snoc_castSucc, Fin.snoc_last, ↓reduceIte]
            change signedSum c' s' + lastC = t
            rw [hsum', sub_add_cancel]
          · funext j; simp [s]
      have hSF_card : SF.card = fN (t + lastC) := by
        apply Finset.card_bij (fun s _ => fun j : Fin m => s j.castSucc)
        · intro s hs
          rcases Finset.mem_filter.mp hs with ⟨hsS, hsF⟩
          have hsum := (Finset.mem_filter.mp hsS).2
          simp only [signedSum, Fin.sum_univ_castSucc, hsF, Bool.false_eq_true, ↓reduceIte] at hsum
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, signedSum, c', lastC]
          have : signedSum c' (fun j => s j.castSucc) + -lastC = t := hsum
          rw [← sub_eq_add_neg] at this
          exact eq_add_of_sub_eq this
        · intro s1 h1 s2 h2 heq
          have t1 := (Finset.mem_filter.mp h1).2
          have t2 := (Finset.mem_filter.mp h2).2
          funext j
          refine Fin.lastCases ?_ (fun i => congrFun heq i) j
          rw [t1, t2]
        · intro s' hs'
          let s : Fin (m + 1) → Bool := Fin.snoc s' false
          refine ⟨s, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [s]⟩
            have hsum' := (Finset.mem_filter.mp hs').2
            simp only [signedSum, Fin.sum_univ_castSucc, s, Fin.snoc_castSucc, Fin.snoc_last,
              Bool.false_eq_true, ↓reduceIte]
            change signedSum c' s' + -lastC = t
            rw [hsum', add_neg_cancel_right]
          · funext j; simp [s]
      rw [hSTF, Finset.card_union_of_disjoint hdisj, hST_card, hSF_card]
    let Z' := (Finset.univ.filter (fun j : Fin m => c' j = 0)).card
    have hZ'_le : Z' ≤ m := by
      calc Z' ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = m := by simp
    have hZ_split : (Finset.univ.filter (fun j : Fin (m + 1) => c j = 0)).card =
        Z' + if lastC = 0 then 1 else 0 := by
      have hsum : ∀ (n : Nat) (p : Fin n → Prop) [DecidablePred p],
          (Finset.univ.filter p).card = ∑ j : Fin n, if p j then 1 else 0 := by
        intro n p _; simp
      rw [hsum, Fin.sum_univ_castSucc, ← hsum]
    have hih := ih c'
    dsimp only at hih ⊢
    rw [hsplit_card 0, hsplit_card 1, hZ_split]
    rcases fin3_cases lastC with hlc | hlc | hlc
    · simp only [hlc, ↓reduceIte, sub_zero, add_zero]
      have hsub : m + 1 - (Z' + 1) = m - Z' := by omega
      rw [hsub, pow_succ]
      push_cast
      linarith
    · simp only [hlc, show ¬ ((1 : Fin 3) = 0) by decide, ↓reduceIte, Nat.add_zero]
      have h0m : (0 : Fin 3) - 1 = 2 := by decide
      have h0p : (0 : Fin 3) + 1 = 1 := by decide
      have h1m : (1 : Fin 3) - 1 = 0 := by decide
      have h1p : (1 : Fin 3) + 1 = 2 := by decide
      rw [h0m, h0p, h1m, h1p, ← hfN12]
      have hsub : m + 1 - Z' = (m - Z') + 1 := by omega
      rw [hsub, pow_succ]
      push_cast
      linarith
    · simp only [hlc, show ¬ ((2 : Fin 3) = 0) by decide, ↓reduceIte, Nat.add_zero]
      have h0m : (0 : Fin 3) - 2 = 1 := by decide
      have h0p : (0 : Fin 3) + 2 = 2 := by decide
      have h1m : (1 : Fin 3) - 2 = 2 := by decide
      have h1p : (1 : Fin 3) + 2 = 0 := by decide
      rw [h0m, h0p, h1m, h1p, ← hfN12]
      have hsub : m + 1 - Z' = (m - Z') + 1 := by omega
      rw [hsub, pow_succ]
      push_cast
      linarith

lemma signed_sum_natAbs {m : Nat} (c : Fin m → Fin 3) :
    let N0 := (Finset.univ.filter (fun s : Fin m → Bool => signedSum c s = 0)).card
    let N1 := (Finset.univ.filter (fun s : Fin m → Bool => signedSum c s = 1)).card
    let Z := (Finset.univ.filter (fun j : Fin m => c j = 0)).card
    ((N0 : Int) - (N1 : Int)).natAbs = 2 ^ Z := by
  dsimp only
  rw [signed_sum_diff m c, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow,
    one_mul, Int.natAbs_pow]
  rfl

def colOf {k m : Nat} (A : Fin k → Fin m → Fin 3) (j : Fin m) : Fin k → Fin 3 :=
  fun i => A i j

def zCount {k m : Nat} (A : Fin k → Fin m → Fin 3) (b : Fin m → Fin 3)
    (u : Fin k → Fin 3) (α : Fin 3) : Nat :=
  (Finset.univ.filter (fun j : Fin m => dot3 u (colOf A j) + α * b j = 0)).card

def histH {k m : Nat} (A : Fin k → Fin m → Fin 3) (v : Fin k → Fin 3) : Nat :=
  ∑ j : Fin m, ∑ sign : Bool, if (∀ i : Fin k, (if sign then A i j else -A i j) = v i) then 1 else 0

def freqF {k m : Nat} (A : Fin k → Fin m → Fin 3) (b : Fin m → Fin 3)
    (v : Fin k → Fin 3) (z : Fin 3) : Nat :=
  ∑ j : Fin m, ∑ sign : Bool,
    if (if sign then b j else -b j) = z ∧ (∀ i : Fin k, (if sign then A i j else -A i j) = v i)
    then 1 else 0

def oddD {k m : Nat} (A : Fin k → Fin m → Fin 3) (b : Fin m → Fin 3) (v : Fin k → Fin 3) : Int :=
  (freqF A b v 1 : Int) - (freqF A b v 2 : Int)

def pairP {k m : Nat} (A : Fin k → Fin m → Fin 3) (b : Fin m → Fin 3) (v : Fin k → Fin 3) : Nat :=
  min (freqF A b v 1) (freqF A b v 2)

lemma freqF_sum_z {k m : Nat} (A : Fin k → Fin m → Fin 3) (b : Fin m → Fin 3) (v : Fin k → Fin 3) :
    freqF A b v 0 + freqF A b v 1 + freqF A b v 2 = histH A v := by
  unfold freqF histH
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro sign _
  by_cases hv : ∀ i : Fin k, (if sign then A i j else -A i j) = v i
  · rcases fin3_cases (if sign then b j else -b j) with hbj | hbj | hbj <;> simp [hv, hbj]
  · simp [hv]

lemma freqF_neg {k m : Nat} (A : Fin k → Fin m → Fin 3) (b : Fin m → Fin 3)
    (v : Fin k → Fin 3) (z : Fin 3) :
    freqF A b (-v) (-z) = freqF A b v z := by
  unfold freqF
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_bool, Fintype.sum_bool, add_comm]
  congr 1
  · apply if_congr _ rfl rfl
    simp only [Bool.false_eq_true, ↓reduceIte, Pi.neg_apply, neg_inj]
  · apply if_congr _ rfl rfl
    simp only [Bool.false_eq_true, ↓reduceIte, Pi.neg_apply]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, neg_neg], fun i => by rw [h2 i, neg_neg]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [← h1, neg_neg], fun i => by rw [← h2 i, neg_neg]⟩

lemma histH_neg {k m : Nat} (A : Fin k → Fin m → Fin 3) (v : Fin k → Fin 3) :
    histH A (-v) = histH A v := by
  rw [← freqF_sum_z A (fun _ => 0) (-v), ← freqF_sum_z A (fun _ => 0) v]
  have h0 : -(0 : Fin 3) = 0 := by decide
  have h1 : -(1 : Fin 3) = 2 := by decide
  have h2 : -(2 : Fin 3) = 1 := by decide
  have e0 := freqF_neg A (fun _ => 0) v 0
  have e1 := freqF_neg A (fun _ => 0) v 1
  have e2 := freqF_neg A (fun _ => 0) v 2
  rw [h0] at e0; rw [h1] at e1; rw [h2] at e2
  omega

lemma oddD_neg {k m : Nat} (A : Fin k → Fin m → Fin 3) (b : Fin m → Fin 3) (v : Fin k → Fin 3) :
    oddD A b (-v) = -oddD A b v := by
  unfold oddD
  have e1 := freqF_neg A b v 1
  have e2 := freqF_neg A b v 2
  have h1 : -(1 : Fin 3) = 2 := by decide
  have h2 : -(2 : Fin 3) = 1 := by decide
  rw [h1] at e1; rw [h2] at e2
  rw [e1, e2]
  omega

lemma oddD_zero {k m : Nat} (A : Fin k → Fin m → Fin 3) (b : Fin m → Fin 3) :
    oddD A b 0 = 0 := by
  have h := oddD_neg A b 0
  rw [neg_zero] at h
  omega

lemma pairP_neg {k m : Nat} (A : Fin k → Fin m → Fin 3) (b : Fin m → Fin 3) (v : Fin k → Fin 3) :
    pairP A b (-v) = pairP A b v := by
  unfold pairP
  have e1 := freqF_neg A b v 1
  have e2 := freqF_neg A b v 2
  have h1 : -(1 : Fin 3) = 2 := by decide
  have h2 : -(2 : Fin 3) = 1 := by decide
  rw [h1] at e1; rw [h2] at e2
  rw [e1, e2, min_comm]

lemma freqF_one_add_two {k m : Nat} (A : Fin k → Fin m → Fin 3) (b : Fin m → Fin 3)
    (v : Fin k → Fin 3) :
    (freqF A b v 1 : Int) + (freqF A b v 2 : Int) =
      2 * (pairP A b v : Int) + |(oddD A b v)| := by
  unfold pairP oddD
  rcases le_total (freqF A b v 1) (freqF A b v 2) with h | h
  · rw [min_eq_left h, abs_of_nonpos (by omega)]; omega
  · rw [min_eq_right h, abs_of_nonneg (by omega)]; omega

lemma freqF_zero_eq {k m : Nat} (A : Fin k → Fin m → Fin 3) (b : Fin m → Fin 3)
    (v : Fin k → Fin 3) :
    (freqF A b v 0 : Int) = (histH A v : Int) - 2 * (pairP A b v : Int) - |(oddD A b v)| := by
  have h1 := freqF_sum_z A b v
  have h2 := freqF_one_add_two A b v
  omega

lemma freqF_one_eq {k m : Nat} (A : Fin k → Fin m → Fin 3) (b : Fin m → Fin 3)
    (v : Fin k → Fin 3) :
    freqF A b v 1 = pairP A b v + (oddD A b v).toNat := by
  unfold pairP oddD
  rcases le_total (freqF A b v 1) (freqF A b v 2) with h | h
  · rw [min_eq_left h]; omega
  · rw [min_eq_right h]; omega

lemma freqF_two_eq {k m : Nat} (A : Fin k → Fin m → Fin 3) (b : Fin m → Fin 3)
    (v : Fin k → Fin 3) :
    freqF A b v 2 = pairP A b v + (-oddD A b v).toNat := by
  unfold pairP oddD
  rcases le_total (freqF A b v 1) (freqF A b v 2) with h | h
  · rw [min_eq_left h]; omega
  · rw [min_eq_right h]; omega

lemma sum_histH {k m : Nat} (A : Fin k → Fin m → Fin 3) :
    (Finset.univ : Finset (Fin k → Fin 3)).sum (histH A) = 2 * m := by
  unfold histH
  rw [Finset.sum_comm]
  have hinner : ∀ j : Fin m, (Finset.univ : Finset (Fin k → Fin 3)).sum (fun v =>
      ∑ sign : Bool, if (∀ i : Fin k, (if sign then A i j else -A i j) = v i) then 1 else 0) = 2 := by
    intro j
    rw [Finset.sum_comm]
    rw [Fintype.sum_bool]
    have h1 : (Finset.univ : Finset (Fin k → Fin 3)).sum (fun v =>
        if (∀ i : Fin k, A i j = v i) then (1 : Nat) else 0) = 1 := by
      have heq : ∀ v : Fin k → Fin 3,
          (if (∀ i : Fin k, A i j = v i) then (1 : Nat) else 0) =
          (if colOf A j = v then 1 else 0) := by
        intro v
        apply if_congr _ rfl rfl
        exact ⟨fun h => funext h, fun h i => congrFun h i⟩
      simp_rw [heq]
      simp
    have h2 : (Finset.univ : Finset (Fin k → Fin 3)).sum (fun v =>
        if (∀ i : Fin k, -A i j = v i) then (1 : Nat) else 0) = 1 := by
      have heq : ∀ v : Fin k → Fin 3,
          (if (∀ i : Fin k, -A i j = v i) then (1 : Nat) else 0) =
          (if -colOf A j = v then 1 else 0) := by
        intro v
        apply if_congr _ rfl rfl
        exact ⟨fun h => funext h, fun h i => congrFun h i⟩
      simp_rw [heq]
      simp
    simp only [↓reduceIte, Bool.false_eq_true, h1, h2]
  rw [Finset.sum_congr rfl (fun j _ => hinner j), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_comm]

lemma oddD_eq_zero_of_histH_zero {k m : Nat} (A : Fin k → Fin m → Fin 3) (b : Fin m → Fin 3)
    {v : Fin k → Fin 3} (h0 : histH A v = 0) : oddD A b v = 0 := by
  have hs := freqF_sum_z A b v
  unfold oddD; omega

lemma pairP_eq_zero_of_histH_lt_two {k m : Nat} (A : Fin k → Fin m → Fin 3) (b : Fin m → Fin 3)
    {v : Fin k → Fin 3} (h2 : histH A v < 2) : pairP A b v = 0 := by
  have hs := freqF_sum_z A b v
  unfold pairP; omega

lemma oddD_abs_le_m {k m : Nat} (A : Fin k → Fin m → Fin 3) (b : Fin m → Fin 3)
    (v : Fin k → Fin 3) : |oddD A b v| ≤ (m : Int) := by
  have h1 := freqF_one_add_two A b v
  have h2 := freqF_sum_z A b v
  by_cases hv0 : v = 0
  · subst hv0; rw [oddD_zero]; simp
  · have hne : v ≠ -v := by
      intro heq
      apply hv0; funext i
      have hi := congrFun heq i
      simp only [Pi.neg_apply] at hi
      rcases fin3_cases (v i) with hval | hval | hval
      · exact hval
      · rw [hval] at hi; exact absurd hi (by decide)
      · rw [hval] at hi; exact absurd hi (by decide)
    have hsum := sum_histH A
    have hpair : histH A v + histH A (-v) ≤ 2 * m := by
      rw [← hsum]
      have hsub : ({v, -v} : Finset (Fin k → Fin 3)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset (f := histH A) hsub
      rw [Finset.sum_pair hne] at hle
      exact hle
    rw [histH_neg] at hpair
    omega

lemma pairP_le_m {k m : Nat} (A : Fin k → Fin m → Fin 3) (b : Fin m → Fin 3)
    (v : Fin k → Fin 3) : pairP A b v ≤ m := by
  have h2 := freqF_sum_z A b v
  have hsum := sum_histH A
  have hle : histH A v ≤ 2 * m := by
    rw [← hsum]
    exact Finset.single_le_sum (f := histH A) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  unfold pairP
  omega

lemma two_mul_zCount_eq {k m : Nat} (A : Fin k → Fin m → Fin 3) (b : Fin m → Fin 3)
    (u : Fin k → Fin 3) (α : Fin 3) :
    2 * zCount A b u α =
      ∑ v : Fin k → Fin 3, ∑ z : Fin 3, if dot3 u v + α * z = 0 then freqF A b v z else 0 := by
  unfold zCount freqF
  have hlhs : 2 * (Finset.univ.filter (fun j : Fin m => dot3 u (colOf A j) + α * b j = 0)).card =
      ∑ j : Fin m, ∑ sign : Bool,
        if dot3 u (if sign then colOf A j else -colOf A j) + α * (if sign then b j else -b j) = 0
        then 1 else 0 := by
    have hcard : (Finset.univ.filter (fun j : Fin m => dot3 u (colOf A j) + α * b j = 0)).card =
        ∑ j : Fin m, if dot3 u (colOf A j) + α * b j = 0 then 1 else 0 := by simp
    rw [hcard, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, dot3_neg_right, mul_neg]
    have hneg_iff : -dot3 u (colOf A j) + -(α * b j) = 0 ↔ dot3 u (colOf A j) + α * b j = 0 := by
      rw [← neg_add, neg_eq_zero]
    rw [if_congr hneg_iff rfl rfl]
    omega
  rw [hlhs]
  have hrhs_eval : ∀ (j : Fin m) (sign : Bool),
      (∑ v : Fin k → Fin 3, ∑ z : Fin 3,
        if dot3 u v + α * z = 0 then
          if (if sign then b j else -b j) = z ∧ (∀ i, (if sign then A i j else -A i j) = v i)
          then (1 : Nat) else 0
        else 0) =
      if dot3 u (if sign then colOf A j else -colOf A j) + α * (if sign then b j else -b j) = 0
      then 1 else 0 := by
    intro j sign
    let v0 : Fin k → Fin 3 := if sign then colOf A j else -colOf A j
    let z0 : Fin 3 := if sign then b j else -b j
    have hv_iff : ∀ v : Fin k → Fin 3, (∀ i, (if sign then A i j else -A i j) = v i) ↔ v0 = v := by
      intro v
      cases sign <;> simp [v0, colOf, funext_iff]
    have hstep : ∀ v : Fin k → Fin 3,
        (∑ z : Fin 3,
          if dot3 u v + α * z = 0 then
            if z0 = z ∧ v0 = v then (1 : Nat) else 0
          else 0) =
        if v0 = v then (if dot3 u v0 + α * z0 = 0 then 1 else 0) else 0 := by
      intro v
      by_cases hv : v0 = v
      · subst hv
        simp only [↓reduceIte, and_true]
        have h1 : ∀ z : Fin 3,
            (if dot3 u v0 + α * z = 0 then if z0 = z then (1 : Nat) else 0 else 0) =
            if z0 = z then (if dot3 u v0 + α * z0 = 0 then 1 else 0) else 0 := by
          intro z
          by_cases hz : z0 = z
          · subst hz; simp
          · simp [hz]
        simp_rw [h1]
        simp
      · simp [hv]
    simp_rw [hv_iff]
    change (∑ v : Fin k → Fin 3, ∑ z : Fin 3,
      if dot3 u v + α * z = 0 then if z0 = z ∧ v0 = v then (1 : Nat) else 0 else 0) = _
    simp_rw [hstep]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rfl
  have hrhs_eq : (∑ v : Fin k → Fin 3, ∑ z : Fin 3,
      if dot3 u v + α * z = 0 then freqF A b v z else 0) =
      ∑ j : Fin m, ∑ sign : Bool,
        if dot3 u (if sign then colOf A j else -colOf A j) + α * (if sign then b j else -b j) = 0
        then 1 else 0 := by
    have h1 : (∑ v : Fin k → Fin 3, ∑ z : Fin 3,
        if dot3 u v + α * z = 0 then freqF A b v z else 0) =
        ∑ v : Fin k → Fin 3, ∑ z : Fin 3, ∑ j : Fin m, ∑ sign : Bool,
          if dot3 u v + α * z = 0 then
            if (if sign then b j else -b j) = z ∧ (∀ i, (if sign then A i j else -A i j) = v i)
            then 1 else 0
          else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro z _
      by_cases hcond : dot3 u v + α * z = 0
      · simp [hcond, freqF]
      · simp [hcond]
    rw [h1]
    trans (∑ j : Fin m, ∑ sign : Bool, ∑ v : Fin k → Fin 3, ∑ z : Fin 3,
      if dot3 u v + α * z = 0 then
        if (if sign then b j else -b j) = z ∧ (∀ i, (if sign then A i j else -A i j) = v i)
        then 1 else 0
      else 0)
    · rw [Finset.sum_comm]
      trans (∑ v : Fin k → Fin 3, ∑ j : Fin m, ∑ z : Fin 3, ∑ sign : Bool,
        if dot3 u v + α * z = 0 then
          if (if sign then b j else -b j) = z ∧ (∀ i, (if sign then A i j else -A i j) = v i)
          then 1 else 0
        else 0)
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro v _; exact Finset.sum_comm
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        trans (∑ v : Fin k → Fin 3, ∑ sign : Bool, ∑ z : Fin 3,
          if dot3 u v + α * z = 0 then
            if (if sign then b j else -b j) = z ∧ (∀ i, (if sign then A i j else -A i j) = v i)
            then 1 else 0
          else 0)
        · apply Finset.sum_congr rfl; intro v _; exact Finset.sum_comm
        · exact Finset.sum_comm
    · apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro sign _
      exact hrhs_eval j sign
  exact hrhs_eq.symm

def posSupp1 {k m : Nat} (A : Fin k → Fin m → Fin 3) : Finset (Fin k → Fin 3) :=
  Finset.univ.filter (fun v : Fin k → Fin 3 => 1 ≤ histH A v ∧ isPos3 v)

def posSupp2 {k m : Nat} (A : Fin k → Fin m → Fin 3) : Finset (Fin k → Fin 3) :=
  Finset.univ.filter (fun v : Fin k → Fin 3 => 2 ≤ histH A v ∧ (v = 0 ∨ isPos3 v))

def multW {k : Nat} (v : Fin k → Fin 3) : Int := if v = 0 then 1 else 2

lemma posSupp1_card_le {k m : Nat} (A : Fin k → Fin m → Fin 3) :
    (posSupp1 A).card ≤ m := by
  have hdisj : Disjoint (posSupp1 A) ((posSupp1 A).image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    rcases Finset.mem_image.mp h2 with ⟨w, hw, rfl⟩
    exact isPos3_not_neg (Finset.mem_filter.mp hw).2.2 (Finset.mem_filter.mp h1).2.2
  have hinj : Function.Injective (Neg.neg : (Fin k → Fin 3) → (Fin k → Fin 3)) :=
    neg_injective
  have hsum : 2 * (posSupp1 A).card ≤ (Finset.univ : Finset (Fin k → Fin 3)).sum (histH A) := by
    have h1 : (posSupp1 A).card ≤ (posSupp1 A).sum (histH A) := by
      calc (posSupp1 A).card = (posSupp1 A).sum (fun _ => 1) := by simp
        _ ≤ (posSupp1 A).sum (histH A) :=
          Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2.1)
    have h2 : (posSupp1 A).card ≤ ((posSupp1 A).image Neg.neg).sum (histH A) := by
      rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
      calc (posSupp1 A).card = (posSupp1 A).sum (fun _ => 1) := by simp
        _ ≤ (posSupp1 A).sum (fun v => histH A (-v)) := by
          apply Finset.sum_le_sum; intro v hv; rw [histH_neg]; exact (Finset.mem_filter.mp hv).2.1
    have h3 := Finset.sum_le_sum_of_subset (f := histH A)
      (Finset.subset_univ (posSupp1 A ∪ (posSupp1 A).image Neg.neg))
    calc 2 * (posSupp1 A).card = (posSupp1 A).card + (posSupp1 A).card := by ring
      _ ≤ (posSupp1 A).sum (histH A) + ((posSupp1 A).image Neg.neg).sum (histH A) := Nat.add_le_add h1 h2
      _ = (posSupp1 A ∪ (posSupp1 A).image Neg.neg).sum (histH A) := (Finset.sum_union hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin k → Fin 3)).sum (histH A) := h3
  rw [sum_histH] at hsum
  omega

lemma posSupp2_card_le {k m : Nat} (A : Fin k → Fin m → Fin 3) :
    (posSupp2 A).card ≤ m := by
  have hsum : 2 * (posSupp2 A).card ≤ (Finset.univ : Finset (Fin k → Fin 3)).sum (histH A) := by
    calc 2 * (posSupp2 A).card = (posSupp2 A).sum (fun _ => 2) := by simp [mul_comm]
      _ ≤ (posSupp2 A).sum (histH A) :=
        Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2.1)
      _ ≤ (Finset.univ : Finset (Fin k → Fin 3)).sum (histH A) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [sum_histH] at hsum
  omega

lemma sum_univ_odd_eq_two_mul_posSupp1 {k m : Nat} (A : Fin k → Fin m → Fin 3)
    (f : (Fin k → Fin 3) → Int)
    (hodd : ∀ v, f (-v) = f v)
    (hzero : f 0 = 0)
    (hsupp : ∀ v, histH A v = 0 → f v = 0) :
    (Finset.univ : Finset (Fin k → Fin 3)).sum f = 2 * (posSupp1 A).sum f := by
  let S := posSupp1 A
  let SN := S.image Neg.neg
  have hdisj : Disjoint S SN := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    rcases Finset.mem_image.mp h2 with ⟨w, hw, rfl⟩
    exact isPos3_not_neg (Finset.mem_filter.mp hw).2.2 (Finset.mem_filter.mp h1).2.2
  have hsub : (Finset.univ : Finset (Fin k → Fin 3)).sum f = (S ∪ SN).sum f := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hvnot
    by_cases hH : histH A v = 0
    · exact hsupp v hH
    · rcases isPos3_trichotomy v with rfl | hp | hn
      · exact hzero
      · exfalso
        apply hvnot
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hp⟩)
      · exfalso
        apply hvnot
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-v, ?_, neg_neg v⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [histH_neg]; omega, hn⟩
  rw [hsub, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => neg_injective h)]
  have hneg_eq : S.sum (fun v => f (-v)) = S.sum f := Finset.sum_congr rfl (fun v _ => hodd v)
  rw [hneg_eq]
  ring

lemma sum_univ_even_eq_posSupp2 {k m : Nat} (A : Fin k → Fin m → Fin 3)
    (f : (Fin k → Fin 3) → Int)
    (heven : ∀ v, f (-v) = f v)
    (hsupp : ∀ v, histH A v < 2 → f v = 0) :
    (Finset.univ : Finset (Fin k → Fin 3)).sum f =
      (posSupp2 A).sum (fun v => multW v * f v) := by
  let S0 := (posSupp2 A).filter (fun v => v = 0)
  let SP := (posSupp2 A).filter (fun v => v ≠ 0)
  let SN := SP.image Neg.neg
  have hdisj0P : Disjoint S0 SP := by
    rw [Finset.disjoint_left]; intro v h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hdisj0N : Disjoint S0 SN := by
    rw [Finset.disjoint_left]; intro v h1 h2
    rcases Finset.mem_image.mp h2 with ⟨w, hw, rfl⟩
    have h0 := (Finset.mem_filter.mp h1).2
    have hne := (Finset.mem_filter.mp hw).2
    exact hne (by rw [← neg_neg w, h0, neg_zero])
  have hdisjPN : Disjoint SP SN := by
    rw [Finset.disjoint_left]; intro v h1 h2
    rcases Finset.mem_image.mp h2 with ⟨w, hw, rfl⟩
    have hp1 : isPos3 (-w) := by
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2 with h0 | hp
      · exact absurd h0 (Finset.mem_filter.mp h1).2
      · exact hp
    have hp2 : isPos3 w := by
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2.2 with h0 | hp
      · exact absurd h0 (Finset.mem_filter.mp hw).2
      · exact hp
    exact isPos3_not_neg hp2 hp1
  have huniv : (Finset.univ : Finset (Fin k → Fin 3)).sum f = (S0 ∪ (SP ∪ SN)).sum f := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hvnot
    by_cases hH : histH A v < 2
    · exact hsupp v hH
    · rcases isPos3_trichotomy v with rfl | hp | hn
      · exfalso; apply hvnot
        exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, Or.inl rfl⟩, rfl⟩)
      · exfalso; apply hvnot
        exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, Or.inr hp⟩,
            isPos3_not_zero hp⟩))
      · exfalso; apply hvnot
        refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-v, ?_, neg_neg v⟩))
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [histH_neg]; omega,
          Or.inr hn⟩, isPos3_not_zero hn⟩
  have hpart : posSupp2 A = S0 ∪ SP := by
    ext v; simp only [S0, SP, Finset.mem_union, Finset.mem_filter]; tauto
  rw [huniv, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj0P, hdisj0N⟩),
    Finset.sum_union hdisjPN, Finset.sum_image (fun _ _ _ _ h => neg_injective h),
    Finset.sum_congr rfl (fun v _ => heven v), hpart, Finset.sum_union hdisj0P]
  have hS0 : S0.sum (fun v => multW v * f v) = S0.sum f := by
    apply Finset.sum_congr rfl; intro v hv
    have h0 := (Finset.mem_filter.mp hv).2
    simp [multW, h0]
  have hSP : SP.sum (fun v => multW v * f v) = SP.sum f + SP.sum f := by
    have h1 : SP.sum (fun v => multW v * f v) = SP.sum (fun v => 2 * f v) := by
      apply Finset.sum_congr rfl; intro v hv
      have hne := (Finset.mem_filter.mp hv).2
      simp [multW, hne]
    rw [h1, ← Finset.mul_sum]; ring
  rw [hS0, hSP]

lemma zCount_diff_eq_sum_oddD {k m : Nat} (A : Fin k → Fin m → Fin 3) (b : Fin m → Fin 3)
    (u : Fin k → Fin 3) :
    (zCount A b u 2 : Int) - (zCount A b u 1 : Int) =
      (posSupp1 A).sum (fun v => psi3 (dot3 u v) * oddD A b v) := by
  have h1 := two_mul_zCount_eq A b u 1
  have h2 := two_mul_zCount_eq A b u 2
  have hdiff : 2 * ((zCount A b u 2 : Int) - (zCount A b u 1 : Int)) =
      (Finset.univ : Finset (Fin k → Fin 3)).sum (fun v => psi3 (dot3 u v) * oddD A b v) := by
    have h1i : (2 : Int) * (zCount A b u 1 : Int) =
        ∑ v : Fin k → Fin 3, ∑ z : Fin 3, if dot3 u v + 1 * z = 0 then (freqF A b v z : Int) else 0 := by
      exact_mod_cast h1
    have h2i : (2 : Int) * (zCount A b u 2 : Int) =
        ∑ v : Fin k → Fin 3, ∑ z : Fin 3, if dot3 u v + 2 * z = 0 then (freqF A b v z : Int) else 0 := by
      exact_mod_cast h2
    calc 2 * ((zCount A b u 2 : Int) - (zCount A b u 1 : Int))
        = (2 : Int) * (zCount A b u 2 : Int) - (2 : Int) * (zCount A b u 1 : Int) := by ring
      _ = (∑ v : Fin k → Fin 3, ∑ z : Fin 3, if dot3 u v + 2 * z = 0 then (freqF A b v z : Int) else 0) -
          (∑ v : Fin k → Fin 3, ∑ z : Fin 3, if dot3 u v + 1 * z = 0 then (freqF A b v z : Int) else 0) := by
        rw [h2i, h1i]
      _ = ∑ v : Fin k → Fin 3,
          ((∑ z : Fin 3, if dot3 u v + 2 * z = 0 then (freqF A b v z : Int) else 0) -
           (∑ z : Fin 3, if dot3 u v + 1 * z = 0 then (freqF A b v z : Int) else 0)) := by
        rw [Finset.sum_sub_distrib]
      _ = ∑ v : Fin k → Fin 3, psi3 (dot3 u v) * oddD A b v := by
        apply Finset.sum_congr rfl
        intro v _
        rw [Fin.sum_univ_three, Fin.sum_univ_three]
        unfold oddD
        rcases fin3_cases (dot3 u v) with hd | hd | hd <;> simp [hd, psi3]
  rw [sum_univ_odd_eq_two_mul_posSupp1 A] at hdiff
  · omega
  · intro v; rw [dot3_neg_right, psi3_neg, oddD_neg]; ring
  · rw [oddD_zero, mul_zero]
  · intro v h0; rw [oddD_eq_zero_of_histH_zero A b h0, mul_zero]

lemma zCount_sum_eq_sum_pairP {k m : Nat} (A : Fin k → Fin m → Fin 3) (b : Fin m → Fin 3)
    (u : Fin k → Fin 3) :
    (posSupp2 A).sum (fun v => multW v * phi3 (dot3 u v) * (pairP A b v : Int)) =
      (∑ v : Fin k → Fin 3, if dot3 u v = 0 then (histH A v : Int) else 0) -
      (posSupp1 A).sum (fun v => phi3 (dot3 u v) * |oddD A b v|) -
      ((zCount A b u 1 : Int) + (zCount A b u 2 : Int)) := by
  have h1 := two_mul_zCount_eq A b u 1
  have h2 := two_mul_zCount_eq A b u 2
  have h1i : (2 : Int) * (zCount A b u 1 : Int) =
      ∑ v : Fin k → Fin 3, ∑ z : Fin 3, if dot3 u v + 1 * z = 0 then (freqF A b v z : Int) else 0 := by
    exact_mod_cast h1
  have h2i : (2 : Int) * (zCount A b u 2 : Int) =
      ∑ v : Fin k → Fin 3, ∑ z : Fin 3, if dot3 u v + 2 * z = 0 then (freqF A b v z : Int) else 0 := by
    exact_mod_cast h2
  have hmain : 2 * ((zCount A b u 1 : Int) + (zCount A b u 2 : Int)) =
      ∑ v : Fin k → Fin 3,
        (2 * (if dot3 u v = 0 then (histH A v : Int) else 0) -
         phi3 (dot3 u v) * |oddD A b v| -
         2 * (phi3 (dot3 u v) * (pairP A b v : Int))) := by
    have hadd : 2 * ((zCount A b u 1 : Int) + (zCount A b u 2 : Int)) =
        ∑ v : Fin k → Fin 3,
          ((∑ z : Fin 3, if dot3 u v + 1 * z = 0 then (freqF A b v z : Int) else 0) +
           (∑ z : Fin 3, if dot3 u v + 2 * z = 0 then (freqF A b v z : Int) else 0)) := by
      calc 2 * ((zCount A b u 1 : Int) + (zCount A b u 2 : Int))
          = (2 : Int) * (zCount A b u 1 : Int) + (2 : Int) * (zCount A b u 2 : Int) := by ring
        _ = _ := by rw [h1i, h2i, Finset.sum_add_distrib]
    rw [hadd]
    apply Finset.sum_congr rfl
    intro v _
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have h0 := freqF_zero_eq A b v
    have h12 := freqF_one_add_two A b v
    rcases fin3_cases (dot3 u v) with hd | hd | hd <;> simp only [hd, ↓reduceIte, phi3,
      show (0 : Fin 3) + 1 * 0 = 0 by decide,
      show ¬ ((0 : Fin 3) + 1 * 1 = 0) by decide,
      show ¬ ((0 : Fin 3) + 1 * 2 = 0) by decide,
      show (0 : Fin 3) + 2 * 0 = 0 by decide,
      show ¬ ((0 : Fin 3) + 2 * 1 = 0) by decide,
      show ¬ ((0 : Fin 3) + 2 * 2 = 0) by decide,
      show ¬ ((1 : Fin 3) = 0) by decide,
      show ¬ ((1 : Fin 3) + 1 * 0 = 0) by decide,
      show ¬ ((1 : Fin 3) + 1 * 1 = 0) by decide,
      show (1 : Fin 3) + 1 * 2 = 0 by decide,
      show ¬ ((1 : Fin 3) + 2 * 0 = 0) by decide,
      show (1 : Fin 3) + 2 * 1 = 0 by decide,
      show ¬ ((1 : Fin 3) + 2 * 2 = 0) by decide,
      show ¬ ((2 : Fin 3) = 0) by decide,
      show ¬ ((2 : Fin 3) + 1 * 0 = 0) by decide,
      show (2 : Fin 3) + 1 * 1 = 0 by decide,
      show ¬ ((2 : Fin 3) + 1 * 2 = 0) by decide,
      show ¬ ((2 : Fin 3) + 2 * 0 = 0) by decide,
      show ¬ ((2 : Fin 3) + 2 * 1 = 0) by decide,
      show (2 : Fin 3) + 2 * 2 = 0 by decide] <;> omega
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hmain
  have hodd_sum := sum_univ_odd_eq_two_mul_posSupp1 A (fun v => phi3 (dot3 u v) * |oddD A b v|)
    (fun v => by rw [dot3_neg_right, phi3_neg, oddD_neg, abs_neg])
    (by rw [oddD_zero, abs_zero, mul_zero])
    (fun v h0 => by rw [oddD_eq_zero_of_histH_zero A b h0, abs_zero, mul_zero])
  have heven_sum := sum_univ_even_eq_posSupp2 A (fun v => phi3 (dot3 u v) * (pairP A b v : Int))
    (fun v => by rw [dot3_neg_right, phi3_neg, pairP_neg])
    (fun v hlt => by rw [pairP_eq_zero_of_histH_lt_two A b hlt]; simp)
  rw [hodd_sum, heven_sum] at hmain
  have hmul_assoc : (posSupp2 A).sum (fun v => multW v * (phi3 (dot3 u v) * (pairP A b v : Int))) =
      (posSupp2 A).sum (fun v => multW v * phi3 (dot3 u v) * (pairP A b v : Int)) := by
    apply Finset.sum_congr rfl; intro v _; ring
  rw [hmul_assoc] at hmain
  omega

def MarginalZero (k r : Nat) (f : (Fin k → Fin 3) → ℚ) : Prop :=
  ∀ (S : Finset (Fin k)), S.card < r → ∀ w : Fin k → Fin 3,
    (Finset.univ : Finset (Fin k → Fin 3)).sum (fun v => if (∀ i ∈ S, v i = w i) then f v else 0) = 0

def suppF {k : Nat} (f : (Fin k → Fin 3) → ℚ) : Finset (Fin k → Fin 3) :=
  Finset.univ.filter (fun v => f v ≠ 0)

def sliceF {k : Nat} (f : (Fin k → Fin 3) → ℚ) (i0 : Fin k) (c : Fin 3) : (Fin k → Fin 3) → ℚ :=
  fun v => if v i0 = c then f v else 0

lemma marginalZero_slice {k r : Nat} {f : (Fin k → Fin 3) → ℚ}
    (hm : MarginalZero k (r + 1) f) (i0 : Fin k) (c : Fin 3) :
    MarginalZero k r (sliceF f i0 c) := by
  intro S hS w
  by_cases hi0 : i0 ∈ S
  · by_cases hwc : w i0 = c
    · have heq : ∀ v : Fin k → Fin 3,
          (if (∀ i ∈ S, v i = w i) then sliceF f i0 c v else 0) =
          (if (∀ i ∈ S, v i = w i) then f v else 0) := by
        intro v
        by_cases h1 : ∀ i ∈ S, v i = w i
        · have hv0 : v i0 = c := (h1 i0 hi0).trans hwc
          simp [sliceF, h1, hv0]
        · simp [h1]
      simp_rw [heq]
      exact hm S (by omega) w
    · apply Finset.sum_eq_zero
      intro v _
      by_cases h1 : ∀ i ∈ S, v i = w i
      · have hv0 : v i0 ≠ c := fun h => hwc ((h1 i0 hi0).symm.trans h)
        simp [sliceF, h1, hv0]
      · simp [h1]
  · let S' := insert i0 S
    let w' := Function.update w i0 c
    have hS' : S'.card < r + 1 := by rw [Finset.card_insert_of_notMem hi0]; omega
    have heq : ∀ v : Fin k → Fin 3,
        (if (∀ i ∈ S, v i = w i) then sliceF f i0 c v else 0) =
        (if (∀ i ∈ S', v i = w' i) then f v else 0) := by
      intro v
      by_cases h1 : ∀ i ∈ S, v i = w i
      · by_cases h2 : v i0 = c
        · have h3 : ∀ i ∈ S', v i = w' i := by
            intro i hi
            rcases Finset.mem_insert.mp hi with rfl | hiS
            · simp [w', h2]
            · have hne : i ≠ i0 := fun h => hi0 (h ▸ hiS)
              simp [w', hne, h1 i hiS]
          rw [if_pos h1, if_pos h3]
          simp [sliceF, h2]
        · have h3 : ¬ (∀ i ∈ S', v i = w' i) := by
            intro hall
            have := hall i0 (Finset.mem_insert_self i0 S)
            simp [w'] at this
            exact h2 this
          rw [if_pos h1, if_neg h3]
          simp [sliceF, h2]
      · have h3 : ¬ (∀ i ∈ S', v i = w' i) := by
          intro hall
          apply h1
          intro i hiS
          have hne : i ≠ i0 := fun h => hi0 (h ▸ hiS)
          have := hall i (Finset.mem_insert_of_mem hiS)
          simp [w', hne] at this
          exact this
        simp [h1, h3]
    simp_rw [heq]
    exact hm S' hS' w'

lemma marginalZero_supp_ge_pow : ∀ (r k : Nat) (f : (Fin k → Fin 3) → ℚ),
    MarginalZero k r f → (suppF f).Nonempty → 2 ^ r ≤ (suppF f).card := by
  intro r
  induction r with
  | zero =>
    intro k f _ hne
    exact Finset.Nonempty.card_pos hne
  | succ r ih =>
    intro k f hm hne
    rcases hne with ⟨v0, hv0⟩
    have hf0 : f v0 ≠ 0 := (Finset.mem_filter.mp hv0).2
    have hsum0 : (Finset.univ : Finset (Fin k → Fin 3)).sum f = 0 := by
      have h := hm ∅ (by simp) (fun _ => 0)
      simpa using h
    have hex1 : ∃ v1 ∈ suppF f, v1 ≠ v0 := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset (Fin k → Fin 3)).sum f = f v0 := by
        rw [← Finset.sum_singleton f v0]
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro v _ hvne
        simp only [Finset.mem_singleton] at hvne
        by_contra hfv
        exact hvne (hall v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfv⟩))
      rw [hsub] at hsum0
      exact hf0 hsum0
    rcases hex1 with ⟨v1, hv1, hv1ne⟩
    have hf1 : f v1 ≠ 0 := (Finset.mem_filter.mp hv1).2
    have hdiff : ∃ i0 : Fin k, v0 i0 ≠ v1 i0 := by
      by_contra hall; push Not at hall
      exact hv1ne (funext (fun i => (hall i).symm))
    rcases hdiff with ⟨i0, hi0⟩
    let s0 := suppF (sliceF f i0 (v0 i0))
    let s1 := suppF (sliceF f i0 (v1 i0))
    have hs0_ne : s0.Nonempty := ⟨v0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [sliceF, hf0]⟩⟩
    have hs1_ne : s1.Nonempty := ⟨v1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [sliceF, hf1]⟩⟩
    have hs0_ge : 2 ^ r ≤ s0.card := ih k _ (marginalZero_slice hm i0 (v0 i0)) hs0_ne
    have hs1_ge : 2 ^ r ≤ s1.card := ih k _ (marginalZero_slice hm i0 (v1 i0)) hs1_ne
    have hdisj : Disjoint s0 s1 := by
      rw [Finset.disjoint_left]
      intro v h0 h1
      have ha : v i0 = v0 i0 := by
        by_contra hne
        have := (Finset.mem_filter.mp h0).2
        simp [sliceF, hne] at this
      have hb : v i0 = v1 i0 := by
        by_contra hne
        have := (Finset.mem_filter.mp h1).2
        simp [sliceF, hne] at this
      exact hi0 (ha.symm.trans hb)
    have hsub : s0 ∪ s1 ⊆ suppF f := by
      intro v hv
      rcases Finset.mem_union.mp hv with h0 | h1
      · have hne := (Finset.mem_filter.mp h0).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hfv => hne ?_⟩
        simp [sliceF, hfv]
      · have hne := (Finset.mem_filter.mp h1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hfv => hne ?_⟩
        simp [sliceF, hfv]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hcard
    rw [pow_succ']
    omega

lemma prod_one_sub_indicator {k : Nat} (S : Finset (Fin k)) (p : Fin k → Prop) [DecidablePred p] :
    (S.prod (fun i => (1 : ℚ) - if p i then 1 else 0)) =
      S.powerset.sum (fun T => (-1 : ℚ) ^ T.card * if (∀ i ∈ T, p i) then 1 else 0) := by
  have h1 : ∀ i : Fin k, (1 : ℚ) - (if p i then 1 else 0) = (-(if p i then (1 : ℚ) else 0)) + 1 := by
    intro i; ring
  simp_rw [h1]
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro T _
  rw [Finset.prod_const_one, mul_one]
  by_cases hT : ∀ i ∈ T, p i
  · rw [if_pos hT, mul_one]
    have h2 : T.prod (fun i => -(if p i then (1 : ℚ) else 0)) = T.prod (fun _ => (-1 : ℚ)) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [if_pos (hT i hi)]
    rw [h2, Finset.prod_const]
  · rw [if_neg hT, mul_zero]
    push Not at hT
    rcases hT with ⟨i0, hi0T, hnp⟩
    exact Finset.prod_eq_zero hi0T (by rw [if_neg hnp]; ring)

lemma marginalZero_odd_supp_ge_two_price {k r : Nat} {f : (Fin k → Fin 3) → ℚ}
    (hr : 1 ≤ r) (hodd : ∀ v, f (-v) = -f v)
    (hm : MarginalZero k r f) (hne : (suppF f).Nonempty) :
    2 * priceF r ≤ (suppF f).card := by
  by_cases hpar : r % 2 = 1
  · have hp : 2 * priceF r = 2 ^ r := by
      unfold priceF
      have hr0 : r ≠ 0 := by omega
      simp only [hr0, hpar, ↓reduceIte]
      have heq : r = (r - 1) + 1 := by omega
      conv_rhs => rw [heq, pow_succ']
    rw [hp]
    exact marginalZero_supp_ge_pow r k f hm hne
  · have hr2 : 2 ≤ r := by omega
    have hp : 2 * priceF r = 3 * 2 ^ (r - 1) := by
      unfold priceF
      have hr0 : r ≠ 0 := by omega
      simp only [hr0, hpar, ↓reduceIte]
      have heq : r - 1 = (r - 2) + 1 := by omega
      rw [heq, pow_succ']
      ring
    rw [hp]
    by_cases hthree : ∃ i0 : Fin k, ∀ c : Fin 3, (suppF (sliceF f i0 c)).Nonempty
    · rcases hthree with ⟨i0, hi0⟩
      have hm_eq : MarginalZero k ((r - 1) + 1) f := by
        have : (r - 1) + 1 = r := by omega
        rwa [this]
      have hc0 : 2 ^ (r - 1) ≤ (suppF (sliceF f i0 0)).card :=
        marginalZero_supp_ge_pow (r - 1) k _ (marginalZero_slice hm_eq i0 0) (hi0 0)
      have hc1 : 2 ^ (r - 1) ≤ (suppF (sliceF f i0 1)).card :=
        marginalZero_supp_ge_pow (r - 1) k _ (marginalZero_slice hm_eq i0 1) (hi0 1)
      have hc2 : 2 ^ (r - 1) ≤ (suppF (sliceF f i0 2)).card :=
        marginalZero_supp_ge_pow (r - 1) k _ (marginalZero_slice hm_eq i0 2) (hi0 2)
      have hdisj : ∀ a b : Fin 3, a ≠ b → Disjoint (suppF (sliceF f i0 a)) (suppF (sliceF f i0 b)) := by
        intro a b hab
        rw [Finset.disjoint_left]
        intro v ha hb
        have hva : v i0 = a := by
          by_contra hne'; have := (Finset.mem_filter.mp ha).2; simp [sliceF, hne'] at this
        have hvb : v i0 = b := by
          by_contra hne'; have := (Finset.mem_filter.mp hb).2; simp [sliceF, hne'] at this
        exact hab (hva.symm.trans hvb)
      have hsub : suppF (sliceF f i0 0) ∪ (suppF (sliceF f i0 1) ∪ suppF (sliceF f i0 2)) ⊆ suppF f := by
        intro v hv
        simp only [Finset.mem_union] at hv
        rcases hv with h0 | h1 | h2
        · have hne' := (Finset.mem_filter.mp h0).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hfv => hne' (by simp [sliceF, hfv])⟩
        · have hne' := (Finset.mem_filter.mp h1).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hfv => hne' (by simp [sliceF, hfv])⟩
        · have hne' := (Finset.mem_filter.mp h2).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hfv => hne' (by simp [sliceF, hfv])⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
            ⟨hdisj 0 1 (by decide), hdisj 0 2 (by decide)⟩),
          Finset.card_union_of_disjoint (hdisj 1 2 (by decide))] at hcard
      omega
    · push Not at hthree
      have hcoord : ∀ i : Fin k, (∀ v ∈ suppF f, v i = 0) ∨ (∀ v ∈ suppF f, v i ≠ 0) := by
        intro i
        rcases hthree i with ⟨c, hc⟩
        have hneg_mem : ∀ v ∈ suppF f, -v ∈ suppF f := by
          intro v hv
          have hfv := (Finset.mem_filter.mp hv).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hodd]; exact neg_ne_zero.mpr hfv⟩
        rcases fin3_cases c with hcval | hcval | hcval
        · right
          intro v hv hvi
          rw [hcval] at hc
          have hmem : v ∈ suppF (sliceF f i 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [sliceF, hvi, (Finset.mem_filter.mp hv).2]⟩
          rw [hc] at hmem; simp at hmem
        · left
          intro v hv
          rw [hcval] at hc
          rcases fin3_cases (v i) with hvi | hvi | hvi
          · exact hvi
          · exfalso
            have hmem : v ∈ suppF (sliceF f i 1) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [sliceF, hvi, (Finset.mem_filter.mp hv).2]⟩
            rw [hc] at hmem; simp at hmem
          · exfalso
            have hnv := hneg_mem v hv
            have hnvi : (-v) i = 1 := by simp [Pi.neg_apply, hvi]; decide
            have hmem : (-v) ∈ suppF (sliceF f i 1) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [sliceF, hnvi, (Finset.mem_filter.mp hnv).2]⟩
            rw [hc] at hmem; simp at hmem
        · left
          intro v hv
          rw [hcval] at hc
          rcases fin3_cases (v i) with hvi | hvi | hvi
          · exact hvi
          · exfalso
            have hnv := hneg_mem v hv
            have hnvi : (-v) i = 2 := by simp [Pi.neg_apply, hvi]; decide
            have hmem : (-v) ∈ suppF (sliceF f i 2) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [sliceF, hnvi, (Finset.mem_filter.mp hnv).2]⟩
            rw [hc] at hmem; simp at hmem
          · exfalso
            have hmem : v ∈ suppF (sliceF f i 2) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [sliceF, hvi, (Finset.mem_filter.mp hv).2]⟩
            rw [hc] at hmem; simp at hmem
      have hm_plus : MarginalZero k (r + 1) f := by
        intro S hS w
        by_cases hSlt : S.card < r
        · exact hm S hSlt w
        · have hSeq : S.card = r := by omega
          by_cases hzero_i : ∃ i0 ∈ S, ∀ v ∈ suppF f, v i0 = 0
          · rcases hzero_i with ⟨i0, hi0S, hi0_zero⟩
            by_cases hw0 : w i0 = 0
            · let S' := S.erase i0
              have hS'lt : S'.card < r := by rw [Finset.card_erase_of_mem hi0S]; omega
              have heq : ∀ v : Fin k → Fin 3,
                  (if (∀ i ∈ S, v i = w i) then f v else 0) =
                  (if (∀ i ∈ S', v i = w i) then f v else 0) := by
                intro v
                by_cases hfv : f v = 0
                · simp [hfv]
                · have hvS : v ∈ suppF f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfv⟩
                  have hvi0 : v i0 = 0 := hi0_zero v hvS
                  have hiff : (∀ i ∈ S, v i = w i) ↔ (∀ i ∈ S', v i = w i) := by
                    constructor
                    · intro h i hi; exact h i (Finset.mem_of_mem_erase hi)
                    · intro h i hi
                      by_cases hii : i = i0
                      · subst hii; rw [hvi0, hw0]
                      · exact h i (Finset.mem_erase.mpr ⟨hii, hi⟩)
                  exact if_congr hiff rfl rfl
              simp_rw [heq]
              exact hm S' hS'lt w
            · apply Finset.sum_eq_zero
              intro v _
              by_cases hfv : f v = 0
              · simp [hfv]
              · have hvS : v ∈ suppF f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfv⟩
                have hnot : ¬ (∀ i ∈ S, v i = w i) := fun h => hw0 ((h i0 hi0S).symm.trans (hi0_zero v hvS))
                simp [hnot]
          · push Not at hzero_i
            have hall_nz : ∀ i ∈ S, ∀ v ∈ suppF f, v i ≠ 0 := by
              intro i hiS
              rcases hcoord i with h0 | hnz
              · exfalso
                rcases hzero_i i hiS with ⟨v, hv, hvne⟩
                exact hvne (h0 v hv)
              · exact hnz
            by_cases hw_zero : ∃ i0 ∈ S, w i0 = 0
            · rcases hw_zero with ⟨i0, hi0S, hw0⟩
              apply Finset.sum_eq_zero
              intro v _
              by_cases hfv : f v = 0
              · simp [hfv]
              · have hvS : v ∈ suppF f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfv⟩
                have hnot : ¬ (∀ i ∈ S, v i = w i) := fun h => hall_nz i0 hi0S v hvS ((h i0 hi0S).trans hw0)
                simp [hnot]
            · push Not at hw_zero
              let gS := (Finset.univ : Finset (Fin k → Fin 3)).sum (fun v => if (∀ i ∈ S, v i = w i) then f v else 0)
              let gNeg := (Finset.univ : Finset (Fin k → Fin 3)).sum (fun v => if (∀ i ∈ S, v i = -w i) then f v else 0)
              have hneg_eq : gNeg = -gS := by
                have h1 : gNeg = (Finset.univ : Finset (Fin k → Fin 3)).sum
                    (fun v => if (∀ i ∈ S, (-v) i = -w i) then f (-v) else 0) := by
                  dsimp only [gNeg]
                  symm
                  apply Finset.sum_bij (fun v _ => -v)
                  · intro _ _; exact Finset.mem_univ _
                  · intro _ _ _ _ h; exact neg_injective h
                  · intro v _; exact ⟨-v, Finset.mem_univ _, neg_neg v⟩
                  · intro _ _; rfl
                rw [h1]
                dsimp only [gS]
                rw [← Finset.sum_neg_distrib]
                apply Finset.sum_congr rfl
                intro v _
                have hiff : (∀ i ∈ S, (-v) i = -w i) ↔ (∀ i ∈ S, v i = w i) := by
                  constructor
                  · intro h i hi; exact neg_inj.mp (h i hi)
                  · intro h i hi; simp only [Pi.neg_apply, h i hi]
                rw [if_congr hiff rfl rfl, hodd]
                split_ifs <;> ring
              have hIE : gNeg = gS := by
                have hpt : ∀ v : Fin k → Fin 3,
                    (if (∀ i ∈ S, v i = -w i) then f v else 0) =
                    S.powerset.sum (fun T => (-1 : ℚ) ^ T.card * (if (∀ i ∈ T, v i = w i) then f v else 0)) := by
                  intro v
                  by_cases hfv : f v = 0
                  · simp [hfv]
                  · have hvS : v ∈ suppF f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfv⟩
                    have hprod : (if (∀ i ∈ S, v i = -w i) then (1 : ℚ) else 0) =
                        S.prod (fun i => (1 : ℚ) - if v i = w i then 1 else 0) := by
                      by_cases hall : ∀ i ∈ S, v i = -w i
                      · rw [if_pos hall]
                        symm
                        apply Finset.prod_eq_one
                        intro i hi
                        have hne : v i ≠ w i := by
                          rw [hall i hi]
                          have hwi := hw_zero i hi
                          rcases fin3_cases (w i) with hval | hval | hval
                          · exact absurd hval hwi
                          · rw [hval]; decide
                          · rw [hval]; decide
                        simp [hne]
                      · rw [if_neg hall]
                        push Not at hall
                        rcases hall with ⟨i0, hi0S, hne⟩
                        have heq : v i0 = w i0 := by
                          have haux : ∀ a b : Fin 3, a ≠ 0 → b ≠ 0 → a ≠ -b → a = b := by decide
                          exact haux (v i0) (w i0) (hall_nz i0 hi0S v hvS) (hw_zero i0 hi0S) hne
                        symm
                        exact Finset.prod_eq_zero hi0S (by simp [heq])
                    calc (if (∀ i ∈ S, v i = -w i) then f v else 0)
                        = (if (∀ i ∈ S, v i = -w i) then (1 : ℚ) else 0) * f v := by split_ifs <;> ring
                      _ = (S.prod (fun i => (1 : ℚ) - if v i = w i then 1 else 0)) * f v := by rw [hprod]
                      _ = (S.powerset.sum (fun T => (-1 : ℚ) ^ T.card * if (∀ i ∈ T, v i = w i) then 1 else 0)) * f v := by
                        rw [prod_one_sub_indicator]
                      _ = S.powerset.sum (fun T => (-1 : ℚ) ^ T.card * (if (∀ i ∈ T, v i = w i) then f v else 0)) := by
                        rw [Finset.sum_mul]
                        apply Finset.sum_congr rfl
                        intro T _
                        split_ifs <;> ring
                dsimp only [gNeg]
                simp_rw [hpt]
                rw [Finset.sum_comm]
                have honlyS : S.powerset.sum (fun T =>
                    (Finset.univ : Finset (Fin k → Fin 3)).sum (fun v =>
                      (-1 : ℚ) ^ T.card * (if (∀ i ∈ T, v i = w i) then f v else 0))) =
                    (Finset.univ : Finset (Fin k → Fin 3)).sum (fun v =>
                      (-1 : ℚ) ^ S.card * (if (∀ i ∈ S, v i = w i) then f v else 0)) := by
                  rw [← Finset.sum_singleton (fun T =>
                    (Finset.univ : Finset (Fin k → Fin 3)).sum (fun v =>
                      (-1 : ℚ) ^ T.card * (if (∀ i ∈ T, v i = w i) then f v else 0))) S]
                  symm
                  apply Finset.sum_subset (Finset.singleton_subset_iff.mpr (Finset.mem_powerset_self S))
                  intro T hTP hTne
                  simp only [Finset.mem_singleton] at hTne
                  have hsub : T ⊆ S := Finset.mem_powerset.mp hTP
                  have hlt : T.card < r := by
                    have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hTne⟩)
                    omega
                  rw [← Finset.mul_sum, hm T hlt w, mul_zero]
                rw [honlyS, ← Finset.mul_sum, hSeq]
                have heven_pow : (-1 : ℚ) ^ r = 1 := by
                  rcases Nat.even_iff.mpr (by omega : r % 2 = 0) with ⟨t, rfl⟩
                  rw [← two_mul, pow_mul]
                  norm_num
                rw [heven_pow, one_mul]
              linarith
      have hge := marginalZero_supp_ge_pow (r + 1) k f hm_plus hne
      have hpow : 2 ^ (r + 1) = 4 * 2 ^ (r - 1) := by
        have heq : r + 1 = 2 + (r - 1) := by omega
        rw [heq, pow_add]; norm_num
      omega

lemma odd_fourier_zero_implies_marginalZero {k r : Nat} {f : (Fin k → Fin 3) → ℚ}
    (hodd : ∀ v, f (-v) = -f v)
    (hf : ∀ u : Fin k → Fin 3, wt3 u < r →
      (Finset.univ : Finset (Fin k → Fin 3)).sum (fun v => (psi3 (dot3 u v) : ℚ) * f v) = 0) :
    MarginalZero k r f := by
  intro S hS w
  let A := (Finset.univ : Finset (Fin k → Fin 3)).sum (fun v => if (∀ i ∈ S, v i = w i) then f v else 0)
  let B := (Finset.univ : Finset (Fin k → Fin 3)).sum (fun v => if (∀ i ∈ S, v i = -w i) then f v else 0)
  have hBA : B = -A := by
    have h1 : B = (Finset.univ : Finset (Fin k → Fin 3)).sum
        (fun v => if (∀ i ∈ S, (-v) i = -w i) then f (-v) else 0) := by
      dsimp only [B]; symm
      apply Finset.sum_bij (fun v _ => -v)
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact neg_injective h
      · intro v _; exact ⟨-v, Finset.mem_univ _, neg_neg v⟩
      · intro _ _; rfl
    rw [h1]; dsimp only [A]; rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro v _
    have hiff : (∀ i ∈ S, (-v) i = -w i) ↔ (∀ i ∈ S, v i = w i) :=
      ⟨fun h i hi => neg_inj.mp (h i hi), fun h i hi => by simp only [Pi.neg_apply, h i hi]⟩
    rw [if_congr hiff rfl rfl, hodd]
    split_ifs <;> ring
  have h0 : (wordsOn S).sum (fun u =>
      3 * (psi3 (dot3 u w) : ℚ) *
        (Finset.univ : Finset (Fin k → Fin 3)).sum (fun v => (psi3 (dot3 u v) : ℚ) * f v)) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    rw [hf u (lt_of_le_of_lt (wt3_le_of_mem_wordsOn hu) hS), mul_zero]
  have hcalc : (wordsOn S).sum (fun u =>
      3 * (psi3 (dot3 u w) : ℚ) *
        (Finset.univ : Finset (Fin k → Fin 3)).sum (fun v => (psi3 (dot3 u v) : ℚ) * f v)) =
      (2 * 3 ^ S.card : ℚ) * (A - B) := by
    have h1 : ∀ u : Fin k → Fin 3,
        3 * (psi3 (dot3 u w) : ℚ) *
          (Finset.univ : Finset (Fin k → Fin 3)).sum (fun v => (psi3 (dot3 u v) : ℚ) * f v) =
        (Finset.univ : Finset (Fin k → Fin 3)).sum (fun v =>
          ((phi3 (dot3 u (v - w)) : ℚ) - (phi3 (dot3 u (v + w)) : ℚ)) * f v) := by
      intro u
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      have hid : (3 : ℚ) * ((psi3 (dot3 u v) : ℚ) * (psi3 (dot3 u w) : ℚ)) =
          (phi3 (dot3 u v - dot3 u w) : ℚ) - (phi3 (dot3 u v + dot3 u w) : ℚ) := by
        exact_mod_cast three_mul_psi3_mul (dot3 u v) (dot3 u w)
      rw [dot3_sub_right, dot3_add_right]
      linear_combination hid * f v
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ v : Fin k → Fin 3,
        (wordsOn S).sum (fun u => ((phi3 (dot3 u (v - w)) : ℚ) - (phi3 (dot3 u (v + w)) : ℚ)) * f v) =
        (2 * 3 ^ S.card : ℚ) *
          ((if (∀ i ∈ S, v i = w i) then f v else 0) - (if (∀ i ∈ S, v i = -w i) then f v else 0)) := by
      intro v
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, sum_wordsOn_phi3 S (v - w),
        sum_wordsOn_phi3 S (v + w)]
      have hsub : (∀ i ∈ S, (v - w) i = 0) ↔ (∀ i ∈ S, v i = w i) := by
        constructor
        · intro h i hi; exact sub_eq_zero.mp (h i hi)
        · intro h i hi; simp [Pi.sub_apply, h i hi]
      have hadd : (∀ i ∈ S, (v + w) i = 0) ↔ (∀ i ∈ S, v i = -w i) := by
        constructor
        · intro h i hi; exact eq_neg_of_add_eq_zero_left (h i hi)
        · intro h i hi; simp [Pi.add_apply, h i hi]
      rw [if_congr hsub rfl rfl, if_congr hadd rfl rfl]
      split_ifs <;> ring
    simp_rw [h2]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [hcalc, hBA] at h0
  have hpos : (0 : ℚ) < (2 * 3 ^ S.card : ℚ) := by positivity
  nlinarith

lemma even_fourier_zero_implies_marginalZero {k r : Nat} {f : (Fin k → Fin 3) → ℚ}
    (heven : ∀ v, f (-v) = f v)
    (hf : ∀ u : Fin k → Fin 3, wt3 u < r →
      (Finset.univ : Finset (Fin k → Fin 3)).sum (fun v => (phi3 (dot3 u v) : ℚ) * f v) = 0) :
    MarginalZero k r f := by
  intro S hS w
  let A := (Finset.univ : Finset (Fin k → Fin 3)).sum (fun v => if (∀ i ∈ S, v i = w i) then f v else 0)
  let B := (Finset.univ : Finset (Fin k → Fin 3)).sum (fun v => if (∀ i ∈ S, v i = -w i) then f v else 0)
  have hBA : B = A := by
    have h1 : B = (Finset.univ : Finset (Fin k → Fin 3)).sum
        (fun v => if (∀ i ∈ S, (-v) i = -w i) then f (-v) else 0) := by
      dsimp only [B]; symm
      apply Finset.sum_bij (fun v _ => -v)
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact neg_injective h
      · intro v _; exact ⟨-v, Finset.mem_univ _, neg_neg v⟩
      · intro _ _; rfl
    rw [h1]; dsimp only [A]
    apply Finset.sum_congr rfl; intro v _
    have hiff : (∀ i ∈ S, (-v) i = -w i) ↔ (∀ i ∈ S, v i = w i) :=
      ⟨fun h i hi => neg_inj.mp (h i hi), fun h i hi => by simp only [Pi.neg_apply, h i hi]⟩
    rw [if_congr hiff rfl rfl, heven]
  have h0 : (wordsOn S).sum (fun u =>
      (phi3 (dot3 u w) : ℚ) *
        (Finset.univ : Finset (Fin k → Fin 3)).sum (fun v => (phi3 (dot3 u v) : ℚ) * f v)) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    rw [hf u (lt_of_le_of_lt (wt3_le_of_mem_wordsOn hu) hS), mul_zero]
  have hcalc : (wordsOn S).sum (fun u =>
      (phi3 (dot3 u w) : ℚ) *
        (Finset.univ : Finset (Fin k → Fin 3)).sum (fun v => (phi3 (dot3 u v) : ℚ) * f v)) =
      (2 * 3 ^ S.card : ℚ) * (A + B) := by
    have h1 : ∀ u : Fin k → Fin 3,
        (phi3 (dot3 u w) : ℚ) *
          (Finset.univ : Finset (Fin k → Fin 3)).sum (fun v => (phi3 (dot3 u v) : ℚ) * f v) =
        (Finset.univ : Finset (Fin k → Fin 3)).sum (fun v =>
          ((phi3 (dot3 u (v - w)) : ℚ) + (phi3 (dot3 u (v + w)) : ℚ)) * f v) := by
      intro u
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      have hid : (phi3 (dot3 u v) : ℚ) * (phi3 (dot3 u w) : ℚ) =
          (phi3 (dot3 u v - dot3 u w) : ℚ) + (phi3 (dot3 u v + dot3 u w) : ℚ) := by
        exact_mod_cast phi3_mul (dot3 u v) (dot3 u w)
      rw [dot3_sub_right, dot3_add_right]
      linear_combination hid * f v
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ v : Fin k → Fin 3,
        (wordsOn S).sum (fun u => ((phi3 (dot3 u (v - w)) : ℚ) + (phi3 (dot3 u (v + w)) : ℚ)) * f v) =
        (2 * 3 ^ S.card : ℚ) *
          ((if (∀ i ∈ S, v i = w i) then f v else 0) + (if (∀ i ∈ S, v i = -w i) then f v else 0)) := by
      intro v
      rw [← Finset.sum_mul, Finset.sum_add_distrib, sum_wordsOn_phi3 S (v - w),
        sum_wordsOn_phi3 S (v + w)]
      have hsub : (∀ i ∈ S, (v - w) i = 0) ↔ (∀ i ∈ S, v i = w i) :=
        ⟨fun h i hi => sub_eq_zero.mp (h i hi), fun h i hi => by simp [Pi.sub_apply, h i hi]⟩
      have hadd : (∀ i ∈ S, (v + w) i = 0) ↔ (∀ i ∈ S, v i = -w i) :=
        ⟨fun h i hi => eq_neg_of_add_eq_zero_left (h i hi), fun h i hi => by simp [Pi.add_apply, h i hi]⟩
      rw [if_congr hsub rfl rfl, if_congr hadd rfl rfl]
      split_ifs <;> ring
    simp_rw [h2]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [hcalc, hBA] at h0
  have hpos : (0 : ℚ) < (2 * 3 ^ S.card : ℚ) := by positivity
  nlinarith

lemma extract_square_invertible {α : Type*} (t : Nat) (row : α → Fin t → Int)
    (hinj : ∀ x : Fin t → ℚ, (∀ a : α, (∑ j : Fin t, (row a j : ℚ) * x j) = 0) → x = 0) :
    ∃ sel : Fin t → α,
      (Matrix.of (fun i j : Fin t => row (sel i) j)).det ≠ 0 := by
  have hbuild : ∀ n ≤ t, ∃ sel : Fin n → α,
      LinearIndependent ℚ (fun i : Fin n => (fun j : Fin t => (row (sel i) j : ℚ))) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨fun i => i.elim0, ?_⟩
      rw [Fintype.linearIndependent_iff]
      intro g _ i; exact i.elim0
    | succ n ih =>
      intro hnt
      rcases ih (by omega) with ⟨sel, hli⟩
      let L : (Fin t → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
        { toFun := fun x i => ∑ j : Fin t, (row (sel i) j : ℚ) * x j
          map_add' := fun x y => by
            funext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c x => by
            funext i
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _; ring }
      have hker_pos : 0 < Module.finrank ℚ (LinearMap.ker L) := by
        have hrr := LinearMap.finrank_range_add_finrank_ker L
        have hdom : Module.finrank ℚ (Fin t → ℚ) = t := by simp
        have hrg : Module.finrank ℚ (LinearMap.range L) ≤ n := by
          calc Module.finrank ℚ (LinearMap.range L)
              ≤ Module.finrank ℚ (Fin n → ℚ) := Submodule.finrank_le _
            _ = n := by simp
        omega
      have hker_ne : LinearMap.ker L ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hker_pos
        omega
      rcases Submodule.exists_mem_ne_zero_of_ne_bot hker_ne with ⟨x, hxker, hxne⟩
      have hex_a : ∃ a : α, (∑ j : Fin t, (row a j : ℚ) * x j) ≠ 0 := by
        by_contra hall; push Not at hall
        exact hxne (hinj x hall)
      rcases hex_a with ⟨a, ha⟩
      let sel' : Fin (n + 1) → α := Fin.snoc sel a
      refine ⟨sel', ?_⟩
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hlast : g (Fin.last n) = 0 := by
        have hdot : ∑ j : Fin t, (∑ i : Fin (n + 1), g i • (fun j' : Fin t => (row (sel' i) j' : ℚ)) ) j * x j = 0 := by
          rw [hg]; simp
        have hdot2 : ∑ i : Fin (n + 1), g i * (∑ j : Fin t, (row (sel' i) j : ℚ) * x j) = 0 := by
          rw [← hdot]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _; ring
        rw [Fin.sum_univ_castSucc] at hdot2
        have hfirst : ∑ i : Fin n, g i.castSucc * (∑ j : Fin t, (row (sel' i.castSucc) j : ℚ) * x j) = 0 := by
          apply Finset.sum_eq_zero; intro i _
          have hker_i : (L x) i = 0 := congrFun (LinearMap.mem_ker.mp hxker) i
          simp only [sel', Fin.snoc_castSucc]
          change g i.castSucc * (L x) i = 0
          rw [hker_i, mul_zero]
        rw [hfirst, zero_add] at hdot2
        simp only [sel', Fin.snoc_last] at hdot2
        exact (mul_eq_zero.mp hdot2).resolve_right ha
      have hrest : ∀ i : Fin n, g i.castSucc = 0 := by
        rw [Fintype.linearIndependent_iff] at hli
        apply hli (fun i : Fin n => g i.castSucc)
        rw [Fin.sum_univ_castSucc, hlast, zero_smul, add_zero] at hg
        simpa [sel'] using hg
      intro i
      refine Fin.lastCases hlast hrest i
  rcases hbuild t (le_refl t) with ⟨sel, hli⟩
  refine ⟨sel, ?_⟩
  let M : Matrix (Fin t) (Fin t) Int := Matrix.of (fun i j => row (sel i) j)
  intro hdet0
  let MQ : Matrix (Fin t) (Fin t) ℚ := M.map (Int.cast : Int → ℚ)
  have hdetQ : MQ.det = 0 := by
    have hmap := RingHom.map_det (Int.castRingHom ℚ) M
    have hmq : MQ = (Int.castRingHom ℚ).mapMatrix M := rfl
    rw [hmq, ← hmap, hdet0, map_zero]
  have hdetT : MQ.transpose.det = 0 := by rw [Matrix.det_transpose]; exact hdetQ
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdetT with ⟨c, hcne, hcmul⟩
  rw [Fintype.linearIndependent_iff] at hli
  have hsum0 : ∑ i : Fin t, c i • (fun j : Fin t => (row (sel i) j : ℚ)) = 0 := by
    funext j
    have hj := congrFun hcmul j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, MQ, Matrix.map_apply, M,
      Matrix.of_apply, Pi.zero_apply] at hj
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← hj]
    apply Finset.sum_congr rfl; intro i _; ring
  exact hcne (funext (hli c hsum0))

lemma det_abs_le {t : Nat} (M : Matrix (Fin t) (Fin t) Int) (B : Nat)
    (hB : ∀ i j : Fin t, |M i j| ≤ (B : Int)) :
    |M.det| ≤ (t.factorial : Int) * (B : Int) ^ t := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin t), Equiv.Perm.sign σ • ∏ i : Fin t, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin t), |Equiv.Perm.sign σ • ∏ i : Fin t, M (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin t), (B : Int) ^ t := by
        apply Finset.sum_le_sum
        intro σ _
        rw [Units.smul_def, zsmul_eq_mul, abs_mul]
        have hprod : ∀ (s : Finset (Fin t)), ∏ i ∈ s, |M (σ i) i| ≤ (B : Int) ^ s.card := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih =>
            rw [Finset.prod_cons, Finset.card_cons, pow_succ']
            exact mul_le_mul (hB (σ a) a) ih (Finset.prod_nonneg (fun i _ => abs_nonneg _)) (by positivity)
        have hpu : ∏ i : Fin t, |M (σ i) i| ≤ (B : Int) ^ t := by
          simpa using hprod Finset.univ
        have hsign : |((Equiv.Perm.sign σ : ℤˣ) : Int)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> decide
        calc |((Equiv.Perm.sign σ : ℤˣ) : Int)| * |∏ i : Fin t, M (σ i) i|
            = 1 * |∏ i : Fin t, M (σ i) i| := by rw [hsign]
          _ = ∏ i : Fin t, |M (σ i) i| := by rw [one_mul, Finset.abs_prod]
          _ ≤ (B : Int) ^ t := hpu
    _ = (t.factorial : Int) * (B : Int) ^ t := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

lemma adjugate_abs_le {t : Nat} (M : Matrix (Fin t) (Fin t) Int) (B : Nat)
    (hB1 : 1 ≤ B) (hB : ∀ i j : Fin t, |M i j| ≤ (B : Int)) (i j : Fin t) :
    |M.adjugate i j| ≤ (t.factorial : Int) * (B : Int) ^ t := by
  rw [Matrix.adjugate_apply]
  apply det_abs_le
  intro r c
  by_cases hrc : r = j
  · subst hrc
    simp only [Matrix.updateRow_self]
    by_cases hci : c = i
    · subst hci; simp only [Pi.single_eq_same, abs_one]; exact_mod_cast hB1
    · simp only [Pi.single_eq_of_ne hci, abs_zero]; positivity
  · simp only [Matrix.updateRow_ne hrc]
    exact hB r c

lemma factorial_le_two_pow_sq : ∀ m : Nat, m.factorial ≤ 2 ^ (m * m) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : m + 1 ≤ 2 ^ (2 * m + 1) := by
      have := Nat.lt_two_pow_self (n := 2 * m + 1)
      omega
    calc (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
      _ ≤ 2 ^ (2 * m + 1) * 2 ^ (m * m) := Nat.mul_le_mul h1 ih
      _ = 2 ^ ((m + 1) * (m + 1)) := by
        rw [← pow_add]
        congr 1; ring

lemma system1_exists_basis {k m r : Nat} (A : Fin k → Fin m → Fin 3)
    (hr : 0 < r) (hrk : r ≤ k + 1) (hm : r = k + 1 ∨ m < priceF r) :
    let t1 := (posSupp1 A).card
    let e1 : Fin t1 ≃ {v : Fin k → Fin 3 // v ∈ posSupp1 A} := (Fintype.equivFinOfCardEq (by simp [t1])).symm
    ∃ u1 : Fin t1 → (Fin k → Fin 3),
      (∀ l : Fin t1, wt3 (u1 l) < r) ∧
      (Matrix.of (fun l idx : Fin t1 => psi3 (dot3 (u1 l) (e1 idx).1))).det ≠ 0 := by
  intro t1 e1
  let α := {u : Fin k → Fin 3 // wt3 u < r}
  have hinj : ∀ x : Fin t1 → ℚ,
      (∀ a : α, (∑ idx : Fin t1, (psi3 (dot3 a.1 (e1 idx).1) : ℚ) * x idx) = 0) → x = 0 := by
    intro x hx
    let f : (Fin k → Fin 3) → ℚ := fun v =>
      if h1 : v ∈ posSupp1 A then x (e1.symm ⟨v, h1⟩)
      else if h2 : -v ∈ posSupp1 A then -x (e1.symm ⟨-v, h2⟩)
      else 0
    have hf_odd : ∀ v, f (-v) = -f v := by
      intro v
      by_cases h1 : v ∈ posSupp1 A
      · have hnot : -v ∉ posSupp1 A := fun hn =>
          isPos3_not_neg (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp hn).2.2
        simp only [f, h1, hnot, ↓reduceDIte, neg_neg]
      · by_cases h2 : -v ∈ posSupp1 A
        · simp only [f, h1, h2, ↓reduceDIte, neg_neg]
        · simp only [f, h1, h2, ↓reduceDIte, neg_neg, neg_zero]
    have hf_supp : suppF f ⊆ posSupp1 A ∪ (posSupp1 A).image Neg.neg := by
      intro v hv
      have hne := (Finset.mem_filter.mp hv).2
      by_cases h1 : v ∈ posSupp1 A
      · exact Finset.mem_union_left _ h1
      · by_cases h2 : -v ∈ posSupp1 A
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-v, h2, neg_neg v⟩)
        · exfalso; apply hne; simp [f, h1, h2]
    have hf_fourier : ∀ u : Fin k → Fin 3, wt3 u < r →
        (Finset.univ : Finset (Fin k → Fin 3)).sum (fun v => (psi3 (dot3 u v) : ℚ) * f v) = 0 := by
      intro u hu
      have hdisj : Disjoint (posSupp1 A) ((posSupp1 A).image Neg.neg) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        rcases Finset.mem_image.mp h2 with ⟨w, hw, rfl⟩
        exact isPos3_not_neg (Finset.mem_filter.mp hw).2.2 (Finset.mem_filter.mp h1).2.2
      have hsub : (Finset.univ : Finset (Fin k → Fin 3)).sum (fun v => (psi3 (dot3 u v) : ℚ) * f v) =
          (posSupp1 A ∪ (posSupp1 A).image Neg.neg).sum (fun v => (psi3 (dot3 u v) : ℚ) * f v) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro v _ hvnot
        by_cases hfv : f v = 0
        · rw [hfv, mul_zero]
        · exact absurd (hf_supp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfv⟩)) hvnot
      rw [hsub, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => neg_injective h)]
      have hneg : (posSupp1 A).sum (fun v => (psi3 (dot3 u (-v)) : ℚ) * f (-v)) =
          (posSupp1 A).sum (fun v => (psi3 (dot3 u v) : ℚ) * f v) := by
        apply Finset.sum_congr rfl; intro v _
        rw [dot3_neg_right, psi3_neg, hf_odd]; push_cast; ring
      rw [hneg]
      have hpos_eq : (posSupp1 A).sum (fun v => (psi3 (dot3 u v) : ℚ) * f v) =
          ∑ idx : Fin t1, (psi3 (dot3 u (e1 idx).1) : ℚ) * x idx := by
        rw [← Finset.sum_coe_sort (posSupp1 A)]
        rw [← Equiv.sum_comp e1]
        apply Finset.sum_congr rfl; intro idx _
        have hmem := (e1 idx).2
        simp only [f, hmem, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
      rw [hpos_eq, hx ⟨u, hu⟩, add_zero]
    have hm0 := odd_fourier_zero_implies_marginalZero hf_odd hf_fourier
    have hf0 : suppF f = ∅ := by
      by_contra hne
      have hne' : (suppF f).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      rcases hm with rfl | hmlt
      · rcases hne' with ⟨v0, hv0⟩
        have h0 := hm0 Finset.univ (by simp) v0
        have heq : (Finset.univ : Finset (Fin k → Fin 3)).sum
            (fun v => if (∀ i ∈ (Finset.univ : Finset (Fin k)), v i = v0 i) then f v else 0) = f v0 := by
          have h1 : ∀ v : Fin k → Fin 3,
              (if (∀ i ∈ (Finset.univ : Finset (Fin k)), v i = v0 i) then f v else 0) =
              if v = v0 then f v else 0 := by
            intro v; apply if_congr _ rfl rfl
            exact ⟨fun h => funext (fun i => h i (Finset.mem_univ _)), fun h i _ => congrFun h i⟩
          simp_rw [h1]; simp
        rw [heq] at h0
        exact (Finset.mem_filter.mp hv0).2 h0
      · have hge := marginalZero_odd_supp_ge_two_price hr hf_odd hm0 hne'
        have hle : (suppF f).card ≤ 2 * m := by
          calc (suppF f).card ≤ (posSupp1 A ∪ (posSupp1 A).image Neg.neg).card := Finset.card_le_card hf_supp
            _ ≤ (posSupp1 A).card + ((posSupp1 A).image Neg.neg).card := Finset.card_union_le _ _
            _ ≤ m + m := Nat.add_le_add (posSupp1_card_le A) (le_trans Finset.card_image_le (posSupp1_card_le A))
            _ = 2 * m := by omega
        omega
    funext idx
    have hmem := (e1 idx).2
    have hnot : (e1 idx).1 ∉ suppF f := by rw [hf0]; simp
    have hfv : f (e1 idx).1 = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    simp only [f, hmem, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply] at hfv
    exact hfv
  rcases extract_square_invertible t1 (fun (a : α) idx => psi3 (dot3 a.1 (e1 idx).1)) hinj with ⟨sel, hdet⟩
  exact ⟨fun l => (sel l).1, fun l => (sel l).2, hdet⟩

lemma system2_exists_basis {k m r : Nat} (A : Fin k → Fin m → Fin 3)
    (hr : 0 < r) (hrk : r ≤ k + 1) (hm : r = k + 1 ∨ m < priceF r) :
    let t2 := (posSupp2 A).card
    let e2 : Fin t2 ≃ {v : Fin k → Fin 3 // v ∈ posSupp2 A} := (Fintype.equivFinOfCardEq (by simp [t2])).symm
    ∃ u2 : Fin t2 → (Fin k → Fin 3),
      (∀ l : Fin t2, wt3 (u2 l) < r) ∧
      (Matrix.of (fun l idx : Fin t2 => multW (e2 idx).1 * phi3 (dot3 (u2 l) (e2 idx).1))).det ≠ 0 := by
  intro t2 e2
  let α := {u : Fin k → Fin 3 // wt3 u < r}
  have hinj : ∀ x : Fin t2 → ℚ,
      (∀ a : α, (∑ idx : Fin t2, ((multW (e2 idx).1 * phi3 (dot3 a.1 (e2 idx).1) : Int) : ℚ) * x idx) = 0) → x = 0 := by
    intro x hx
    let f : (Fin k → Fin 3) → ℚ := fun v =>
      if h1 : v ∈ posSupp2 A then x (e2.symm ⟨v, h1⟩)
      else if h2 : -v ∈ posSupp2 A then x (e2.symm ⟨-v, h2⟩)
      else 0
    have hf_even : ∀ v, f (-v) = f v := by
      intro v
      by_cases h1 : v ∈ posSupp2 A
      · by_cases hv0 : v = 0
        · subst hv0; simp [f]
        · have hpos : isPos3 v := by
            rcases (Finset.mem_filter.mp h1).2.2 with h0 | hp
            · exact absurd h0 hv0
            · exact hp
          have hnot : -v ∉ posSupp2 A := by
            intro hn
            rcases (Finset.mem_filter.mp hn).2.2 with h0 | hp
            · exact hv0 (by rw [← neg_neg v, h0, neg_zero])
            · exact isPos3_not_neg hpos hp
          simp only [f, h1, hnot, ↓reduceDIte, neg_neg]
      · by_cases h2 : -v ∈ posSupp2 A
        · simp only [f, h1, h2, ↓reduceDIte, neg_neg]
        · simp only [f, h1, h2, ↓reduceDIte, neg_neg]
    have hf_supp : suppF f ⊆ Finset.univ.filter (fun v => 2 ≤ histH A v) := by
      intro v hv
      have hne := (Finset.mem_filter.mp hv).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_cases h1 : v ∈ posSupp2 A
      · exact (Finset.mem_filter.mp h1).2.1
      · by_cases h2 : -v ∈ posSupp2 A
        · rw [← histH_neg]; exact (Finset.mem_filter.mp h2).2.1
        · exfalso; apply hne; simp [f, h1, h2]
    have hf_fourier : ∀ u : Fin k → Fin 3, wt3 u < r →
        (Finset.univ : Finset (Fin k → Fin 3)).sum (fun v => (phi3 (dot3 u v) : ℚ) * f v) = 0 := by
      intro u hu
      let S0 := (posSupp2 A).filter (fun v => v = 0)
      let SP := (posSupp2 A).filter (fun v => v ≠ 0)
      let SN := SP.image Neg.neg
      have hdisj0P : Disjoint S0 SP := by
        rw [Finset.disjoint_left]; intro v h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hdisj0N : Disjoint S0 SN := by
        rw [Finset.disjoint_left]; intro v h1 h2
        rcases Finset.mem_image.mp h2 with ⟨w, hw, rfl⟩
        exact (Finset.mem_filter.mp hw).2 (by rw [← neg_neg w, (Finset.mem_filter.mp h1).2, neg_zero])
      have hdisjPN : Disjoint SP SN := by
        rw [Finset.disjoint_left]; intro v h1 h2
        rcases Finset.mem_image.mp h2 with ⟨w, hw, rfl⟩
        have hp1 : isPos3 (-w) := by
          rcases (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2 with h0 | hp
          · exact absurd h0 (Finset.mem_filter.mp h1).2
          · exact hp
        have hp2 : isPos3 w := by
          rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2.2 with h0 | hp
          · exact absurd h0 (Finset.mem_filter.mp hw).2
          · exact hp
        exact isPos3_not_neg hp2 hp1
      have hsub : (Finset.univ : Finset (Fin k → Fin 3)).sum (fun v => (phi3 (dot3 u v) : ℚ) * f v) =
          (S0 ∪ (SP ∪ SN)).sum (fun v => (phi3 (dot3 u v) : ℚ) * f v) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro v _ hvnot
        by_cases hfv : f v = 0
        · rw [hfv, mul_zero]
        · exfalso
          have h2 := (Finset.mem_filter.mp (hf_supp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfv⟩))).2
          rcases isPos3_trichotomy v with rfl | hp | hn
          · apply hvnot; exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, Or.inl rfl⟩, rfl⟩)
          · apply hvnot; exact Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, Or.inr hp⟩,
                isPos3_not_zero hp⟩))
          · apply hvnot; exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨-v, Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [histH_neg]; exact h2, Or.inr hn⟩,
                  isPos3_not_zero hn⟩, neg_neg v⟩))
      have hpart : posSupp2 A = S0 ∪ SP := by
        ext v; simp only [S0, SP, Finset.mem_union, Finset.mem_filter]; tauto
      rw [hsub, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj0P, hdisj0N⟩),
        Finset.sum_union hdisjPN, Finset.sum_image (fun _ _ _ _ h => neg_injective h)]
      have hneg_eq : SP.sum (fun v => (phi3 (dot3 u (-v)) : ℚ) * f (-v)) =
          SP.sum (fun v => (phi3 (dot3 u v) : ℚ) * f v) := by
        apply Finset.sum_congr rfl; intro v _; rw [dot3_neg_right, phi3_neg, hf_even]
      rw [hneg_eq]
      have hcomb : S0.sum (fun v => (phi3 (dot3 u v) : ℚ) * f v) +
          (SP.sum (fun v => (phi3 (dot3 u v) : ℚ) * f v) + SP.sum (fun v => (phi3 (dot3 u v) : ℚ) * f v)) =
          (posSupp2 A).sum (fun v => ((multW v * phi3 (dot3 u v) : Int) : ℚ) * f v) := by
        rw [hpart, Finset.sum_union hdisj0P]
        have h0 : S0.sum (fun v => ((multW v * phi3 (dot3 u v) : Int) : ℚ) * f v) =
            S0.sum (fun v => (phi3 (dot3 u v) : ℚ) * f v) := by
          apply Finset.sum_congr rfl; intro v hv
          have := (Finset.mem_filter.mp hv).2; simp [multW, this]
        have hP : SP.sum (fun v => ((multW v * phi3 (dot3 u v) : Int) : ℚ) * f v) =
            SP.sum (fun v => (phi3 (dot3 u v) : ℚ) * f v) +
            SP.sum (fun v => (phi3 (dot3 u v) : ℚ) * f v) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro v hv
          have := (Finset.mem_filter.mp hv).2
          simp only [multW, this, ↓reduceIte, Int.cast_mul, Int.cast_ofNat]
          ring
        rw [h0, hP]
      rw [hcomb, ← Finset.sum_coe_sort (posSupp2 A), ← Equiv.sum_comp e2]
      have hfinal : ∑ idx : Fin t2, ((multW (e2 idx).1 * phi3 (dot3 u (e2 idx).1) : Int) : ℚ) * f (e2 idx).1 =
          ∑ idx : Fin t2, ((multW (e2 idx).1 * phi3 (dot3 u (e2 idx).1) : Int) : ℚ) * x idx := by
        apply Finset.sum_congr rfl; intro idx _
        have hmem := (e2 idx).2
        simp only [f, hmem, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
      rw [hfinal]
      exact hx ⟨u, hu⟩
    have hm0 := even_fourier_zero_implies_marginalZero hf_even hf_fourier
    have hf0 : suppF f = ∅ := by
      by_contra hne
      have hne' : (suppF f).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      rcases hm with rfl | hmlt
      · rcases hne' with ⟨v0, hv0⟩
        have h0 := hm0 Finset.univ (by simp) v0
        have heq : (Finset.univ : Finset (Fin k → Fin 3)).sum
            (fun v => if (∀ i ∈ (Finset.univ : Finset (Fin k)), v i = v0 i) then f v else 0) = f v0 := by
          have h1 : ∀ v : Fin k → Fin 3,
              (if (∀ i ∈ (Finset.univ : Finset (Fin k)), v i = v0 i) then f v else 0) =
              if v = v0 then f v else 0 := by
            intro v; apply if_congr _ rfl rfl
            exact ⟨fun h => funext (fun i => h i (Finset.mem_univ _)), fun h i _ => congrFun h i⟩
          simp_rw [h1]; simp
        rw [heq] at h0
        exact (Finset.mem_filter.mp hv0).2 h0
      · have hge := marginalZero_supp_ge_pow r k f hm0 hne'
        have hle : (suppF f).card ≤ m := by
          have hsum : 2 * (suppF f).card ≤ (Finset.univ : Finset (Fin k → Fin 3)).sum (histH A) := by
            calc 2 * (suppF f).card = (suppF f).sum (fun _ => 2) := by simp [mul_comm]
              _ ≤ (suppF f).sum (histH A) :=
                Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp (hf_supp hv)).2)
              _ ≤ (Finset.univ : Finset (Fin k → Fin 3)).sum (histH A) :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          rw [sum_histH] at hsum
          omega
        have hlt := priceF_lt_two_pow hr
        omega
    funext idx
    have hmem := (e2 idx).2
    have hnot : (e2 idx).1 ∉ suppF f := by rw [hf0]; simp
    have hfv : f (e2 idx).1 = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    simp only [f, hmem, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply] at hfv
    exact hfv
  rcases extract_square_invertible t2
      (fun (a : α) idx => multW (e2 idx).1 * phi3 (dot3 a.1 (e2 idx).1)) hinj with ⟨sel, hdet⟩
  exact ⟨fun l => (sel l).1, fun l => (sel l).2, hdet⟩

def stepWires (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]

lemma foldl_step_len_prefix (gs : List Gate) (w : List Bool) :
    (gs.foldl stepWires w).length = w.length + gs.length ∧
    ∀ i < w.length, (gs.foldl stepWires w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rcases ih (stepWires w g) with ⟨hlen, hpref⟩
    have hstep : (stepWires w g).length = w.length + 1 := by simp [stepWires]
    refine ⟨by omega, fun i hi => ?_⟩
    rw [hpref i (by omega)]
    simp only [stepWires, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

def ValidCB (N : Nat) (gs : List Gate) : Prop :=
  FanInTwo ⟨gs, 0⟩ ∧ ReadsBack N ⟨gs, 0⟩

def evalW (gs : List Gate) (x : List Bool) (w : Nat) : Bool :=
  (gs.foldl stepWires x).getD w false

def Extends (N : Nat) (gs gs' : List Gate) : Prop :=
  ValidCB N gs' ∧ gs.length ≤ gs'.length ∧
  ∀ (x : List Bool), x.length = N → ∀ w < N + gs.length, evalW gs' x w = evalW gs x w

lemma Extends.refl {N : Nat} {gs : List Gate} (hv : ValidCB N gs) : Extends N gs gs :=
  ⟨hv, le_refl _, fun _ _ _ _ => rfl⟩

lemma Extends.trans {N : Nat} {gs1 gs2 gs3 : List Gate}
    (h12 : Extends N gs1 gs2) (h23 : Extends N gs2 gs3) : Extends N gs1 gs3 :=
  ⟨h23.1, le_trans h12.2.1 h23.2.1, fun x hx w hw =>
    (h23.2.2 x hx w (by have := h12.2.1; omega)).trans (h12.2.2 x hx w hw)⟩

lemma list_getD_lt {l : List Nat} {i d B : Nat} (hl : ∀ w ∈ l, w < B) (hd : d < B) :
    l.getD i d < B := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hl _ (List.getElem_mem hi)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]
    exact hd

lemma validCB_nil (N : Nat) : ValidCB N [] :=
  ⟨fun _ hg => by simp at hg, fun _ hj => by simp at hj⟩

lemma evalW_input (N : Nat) (gs : List Gate) (x : List Bool) (hx : x.length = N)
    {w : Nat} (hw : w < N) : evalW gs x w = x.getD w false :=
  (foldl_step_len_prefix gs x).2 w (by omega)

def cbPush (N : Nat) (gs : List Gate) (g : Gate) : List Gate × Nat :=
  (gs ++ [g], N + gs.length)

lemma cbPush_spec (N : Nat) (gs : List Gate) (hv : ValidCB N gs) (g : Gate)
    (hfit : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hrb : ∀ w ∈ g.inputs, w < N + gs.length) :
    let r := cbPush N gs g
    Extends N gs r.1 ∧ r.1.length = gs.length + 1 ∧ r.2 < N + r.1.length ∧
    ∀ (x : List Bool), x.length = N →
      evalW r.1 x r.2 = g.op.eval (g.inputs.map (fun i => evalW gs x i)) := by
  dsimp only [cbPush]
  have hv' : ValidCB N (gs ++ [g]) := by
    refine ⟨?_, ?_⟩
    · intro g' hg'
      simp only [List.mem_append, List.mem_singleton] at hg'
      rcases hg' with h1 | rfl
      · exact hv.1 g' h1
      · exact hfit
    · intro j hj v hv_in
      simp only [List.length_append, List.length_singleton] at hj
      by_cases hlt : j < gs.length
      · have hgat : gateAt ⟨gs ++ [g], 0⟩ j = gateAt ⟨gs, 0⟩ j := by
          simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        rw [hgat] at hv_in
        exact hv.2 j hlt v hv_in
      · have hjeq : j = gs.length := by omega
        subst hjeq
        have hgat : gateAt ⟨gs ++ [g], 0⟩ gs.length = g := by
          simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        rw [hgat] at hv_in
        exact hrb v hv_in
  refine ⟨⟨hv', by simp, fun x hx w hw => ?_⟩, by simp, by simp, fun x hx => ?_⟩
  · unfold evalW
    rw [List.foldl_append]; dsimp only [List.foldl, stepWires]
    have hlen : (gs.foldl stepWires x).length = N + gs.length := by
      rw [(foldl_step_len_prefix gs x).1, hx]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : w < (gs.foldl stepWires x).length)]
  · unfold evalW
    rw [List.foldl_append]; dsimp only [List.foldl, stepWires]
    have hlen : (gs.foldl stepWires x).length = N + gs.length := by
      rw [(foldl_step_len_prefix gs x).1, hx]
    rw [List.getD_eq_getElem?_getD, ← hlen, List.getElem?_append_right (le_refl _)]
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

def cbAnd (N : Nat) (gs : List Gate) (a b : Nat) : List Gate × Nat :=
  cbPush N gs ⟨GateOp.and, [a, b]⟩

def cbOr (N : Nat) (gs : List Gate) (a b : Nat) : List Gate × Nat :=
  cbPush N gs ⟨GateOp.or, [a, b]⟩

def cbNot (N : Nat) (gs : List Gate) (a : Nat) : List Gate × Nat :=
  cbPush N gs ⟨GateOp.not, [a]⟩

lemma cbAnd_spec (N : Nat) (gs : List Gate) (hv : ValidCB N gs) (a b : Nat)
    (ha : a < N + gs.length) (hb : b < N + gs.length) :
    let r := cbAnd N gs a b
    Extends N gs r.1 ∧ r.1.length = gs.length + 1 ∧ r.2 < N + r.1.length ∧
    ∀ (x : List Bool), x.length = N → evalW r.1 x r.2 = (evalW gs x a && evalW gs x b) := by
  have h := cbPush_spec N gs hv ⟨GateOp.and, [a, b]⟩ (by simp) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> assumption)
  refine ⟨h.1, h.2.1, h.2.2.1, fun x hx => ?_⟩
  dsimp only [cbAnd]
  rw [h.2.2.2 x hx]
  simp [GateOp.eval]

lemma cbOr_spec (N : Nat) (gs : List Gate) (hv : ValidCB N gs) (a b : Nat)
    (ha : a < N + gs.length) (hb : b < N + gs.length) :
    let r := cbOr N gs a b
    Extends N gs r.1 ∧ r.1.length = gs.length + 1 ∧ r.2 < N + r.1.length ∧
    ∀ (x : List Bool), x.length = N → evalW r.1 x r.2 = (evalW gs x a || evalW gs x b) := by
  have h := cbPush_spec N gs hv ⟨GateOp.or, [a, b]⟩ (by simp) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> assumption)
  refine ⟨h.1, h.2.1, h.2.2.1, fun x hx => ?_⟩
  dsimp only [cbOr]
  rw [h.2.2.2 x hx]
  simp [GateOp.eval]

lemma cbNot_spec (N : Nat) (gs : List Gate) (hv : ValidCB N gs) (a : Nat)
    (ha : a < N + gs.length) :
    let r := cbNot N gs a
    Extends N gs r.1 ∧ r.1.length = gs.length + 1 ∧ r.2 < N + r.1.length ∧
    ∀ (x : List Bool), x.length = N → evalW r.1 x r.2 = !(evalW gs x a) := by
  have h := cbPush_spec N gs hv ⟨GateOp.not, [a]⟩ (by simp) (by
    intro w hw; simp only [List.mem_singleton] at hw; subst hw; exact ha)
  refine ⟨h.1, h.2.1, h.2.2.1, fun x hx => ?_⟩
  dsimp only [cbNot]
  rw [h.2.2.2 x hx]
  simp [GateOp.eval]

def cbXor (N : Nat) (gs : List Gate) (a b : Nat) : List Gate × Nat :=
  let r1 := cbOr N gs a b
  let r2 := cbAnd N r1.1 a b
  let r3 := cbNot N r2.1 r2.2
  cbAnd N r3.1 r1.2 r3.2

lemma cbXor_spec (N : Nat) (gs : List Gate) (hv : ValidCB N gs) (a b : Nat)
    (ha : a < N + gs.length) (hb : b < N + gs.length) :
    let r := cbXor N gs a b
    Extends N gs r.1 ∧ r.1.length = gs.length + 4 ∧ r.2 < N + r.1.length ∧
    ∀ (x : List Bool), x.length = N → evalW r.1 x r.2 = xor (evalW gs x a) (evalW gs x b) := by
  dsimp only [cbXor]
  rcases cbOr_spec N gs hv a b ha hb with ⟨e1, l1, w1, ev1⟩
  set r1 := cbOr N gs a b
  rcases cbAnd_spec N r1.1 e1.1 a b (by omega) (by omega) with ⟨e2, l2, w2, ev2⟩
  set r2 := cbAnd N r1.1 a b
  rcases cbNot_spec N r2.1 e2.1 r2.2 w2 with ⟨e3, l3, w3, ev3⟩
  set r3 := cbNot N r2.1 r2.2
  rcases cbAnd_spec N r3.1 e3.1 r1.2 r3.2 (by omega) w3 with ⟨e4, l4, w4, ev4⟩
  refine ⟨e1.trans (e2.trans (e3.trans e4)), by omega, w4, fun x hx => ?_⟩
  rw [ev4 x hx, e3.2.2 x hx r1.2 (by omega), e2.2.2 x hx r1.2 w1, ev1 x hx, ev3 x hx, ev2 x hx,
    e1.2.2 x hx a ha, e1.2.2 x hx b hb]
  cases evalW gs x a <;> cases evalW gs x b <;> rfl

def cbFA (N : Nat) (gs : List Gate) (a b cin : Nat) : List Gate × Nat × Nat :=
  let r1 := cbXor N gs a b
  let r2 := cbXor N r1.1 r1.2 cin
  let r3 := cbAnd N r2.1 a b
  let r4 := cbAnd N r3.1 r1.2 cin
  let r5 := cbOr N r4.1 r3.2 r4.2
  (r5.1, r2.2, r5.2)

def b2n (b : Bool) : Nat := if b then 1 else 0

lemma cbFA_spec (N : Nat) (gs : List Gate) (hv : ValidCB N gs) (a b cin : Nat)
    (ha : a < N + gs.length) (hb : b < N + gs.length) (hc : cin < N + gs.length) :
    let r := cbFA N gs a b cin
    Extends N gs r.1 ∧ r.1.length = gs.length + 11 ∧
    r.2.1 < N + r.1.length ∧ r.2.2 < N + r.1.length ∧
    ∀ (x : List Bool), x.length = N →
      b2n (evalW r.1 x r.2.1) + 2 * b2n (evalW r.1 x r.2.2) =
        b2n (evalW gs x a) + b2n (evalW gs x b) + b2n (evalW gs x cin) := by
  dsimp only [cbFA]
  rcases cbXor_spec N gs hv a b ha hb with ⟨e1, l1, w1, ev1⟩
  set r1 := cbXor N gs a b
  rcases cbXor_spec N r1.1 e1.1 r1.2 cin w1 (by omega) with ⟨e2, l2, w2, ev2⟩
  set r2 := cbXor N r1.1 r1.2 cin
  rcases cbAnd_spec N r2.1 e2.1 a b (by omega) (by omega) with ⟨e3, l3, w3, ev3⟩
  set r3 := cbAnd N r2.1 a b
  rcases cbAnd_spec N r3.1 e3.1 r1.2 cin (by omega) (by omega) with ⟨e4, l4, w4, ev4⟩
  set r4 := cbAnd N r3.1 r1.2 cin
  rcases cbOr_spec N r4.1 e4.1 r3.2 r4.2 (by omega) w4 with ⟨e5, l5, w5, ev5⟩
  set r5 := cbOr N r4.1 r3.2 r4.2
  have e12 := e1.trans e2
  have e34 := e3.trans e4
  have e35 := e34.trans e5
  have e15 := e12.trans e35
  refine ⟨e15, by omega, by omega, w5, fun x hx => ?_⟩
  have hs : evalW r5.1 x r2.2 = xor (xor (evalW gs x a) (evalW gs x b)) (evalW gs x cin) := by
    rw [e35.2.2 x hx _ w2, ev2 x hx, ev1 x hx, e1.2.2 x hx cin hc]
  have hco : evalW r5.1 x r5.2 =
      ((evalW gs x a && evalW gs x b) || (xor (evalW gs x a) (evalW gs x b) && evalW gs x cin)) := by
    rw [ev5 x hx, e4.2.2 x hx _ w3, ev3 x hx, e12.2.2 x hx a ha, e12.2.2 x hx b hb,
      ev4 x hx, (e2.trans e3).2.2 x hx _ w1, ev1 x hx, (e12.trans e3).2.2 x hx cin hc]
  rw [hs, hco]
  cases evalW gs x a <;> cases evalW gs x b <;> cases evalW gs x cin <;> rfl

lemma nat_mod_two_mul (n k : Nat) : n % (2 * k) = n % 2 + 2 * ((n / 2) % k) := by
  have h1 := Nat.div_add_mod n 2
  have h2 := Nat.div_add_mod (n / 2) k
  have h3 := Nat.mod_lt n (by omega : 0 < 2)
  by_cases hk : k = 0
  · subst hk; simp; omega
  · have h4 := Nat.mod_lt (n / 2) (by omega : 0 < k)
    have h5 : n = (2 * k) * (n / 2 / k) + (n % 2 + 2 * (n / 2 % k)) := by linarith
    have hlt : n % 2 + 2 * (n / 2 % k) < 2 * k := by omega
    calc n % (2 * k)
        = ((2 * k) * (n / 2 / k) + (n % 2 + 2 * (n / 2 % k))) % (2 * k) := by rw [← h5]
      _ = n % 2 + 2 * (n / 2 % k) := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

def bitsVal : List Bool → Nat
  | [] => 0
  | b :: bs => b2n b + 2 * bitsVal bs

lemma bitsVal_lt (bs : List Bool) : bitsVal bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsVal]
  | cons b bs ih =>
    simp only [bitsVal, List.length_cons, pow_succ']
    cases b <;> simp [b2n] <;> omega

lemma bitsVal_ofFn_testBit : ∀ (L n : Nat),
    bitsVal (List.ofFn (fun i : Fin L => n.testBit i.val)) = n % 2 ^ L := by
  intro L
  induction L with
  | zero => intro n; simp [bitsVal, Nat.mod_one]
  | succ L ih =>
    intro n
    rw [List.ofFn_succ, bitsVal]
    have hshift : (List.ofFn (fun i : Fin L => n.testBit i.succ.val)) =
        List.ofFn (fun i : Fin L => (n / 2).testBit i.val) := by
      congr 1; funext i; simp [Nat.testBit_succ]
    rw [hshift, ih (n / 2)]
    simp only [Fin.val_zero]
    have hb0 : b2n (n.testBit 0) = n % 2 := by
      simp only [b2n, Nat.testBit_zero]
      have : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases this with h | h <;> simp [h]
    rw [hb0, pow_succ', nat_mod_two_mul]

lemma bitsVal_testBit_of_lt {bs : List Bool} {i : Nat} (hi : i < bs.length) :
    (bitsVal bs).testBit i = bs[i]'hi := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero =>
      simp only [bitsVal, Nat.testBit_zero, List.getElem_cons_zero]
      cases b <;> simp [b2n]
    | succ i =>
      simp only [bitsVal, Nat.testBit_succ, List.getElem_cons_succ]
      have hdiv : (b2n b + 2 * bitsVal bs) / 2 = bitsVal bs := by
        cases b <;> simp [b2n] <;> omega
      rw [hdiv]
      exact ih (by simp at hi; omega)

lemma bitsVal_replicate_false (L : Nat) : bitsVal (List.replicate L false) = 0 := by
  induction L with
  | zero => rfl
  | succ L ih => simp [List.replicate_succ, bitsVal, b2n, ih]

lemma bitsVal_map_not (bs : List Bool) :
    bitsVal (bs.map (!·)) + bitsVal bs = 2 ^ bs.length - 1 := by
  induction bs with
  | nil => simp [bitsVal]
  | cons b bs ih =>
    simp only [List.map_cons, bitsVal, List.length_cons, pow_succ']
    have hp : 1 ≤ 2 ^ bs.length := Nat.one_le_two_pow
    cases b <;> simp [b2n] <;> omega

lemma bitsVal_append (bs1 bs2 : List Bool) :
    bitsVal (bs1 ++ bs2) = bitsVal bs1 + 2 ^ bs1.length * bitsVal bs2 := by
  induction bs1 with
  | nil => simp [bitsVal]
  | cons b bs1 ih =>
    simp only [List.cons_append, bitsVal, List.length_cons, pow_succ', ih]
    ring

def cbAddVec (N : Nat) : List Gate → List Nat → List Nat → Nat → List Gate × List Nat
  | gs, [], _, _ => (gs, [])
  | gs, _, [], _ => (gs, [])
  | gs, a :: as, b :: bs, cin =>
    let r1 := cbFA N gs a b cin
    let r2 := cbAddVec N r1.1 as bs r1.2.2
    (r2.1, r1.2.1 :: r2.2)

lemma cbAddVec_spec (N : Nat) : ∀ (xs ys : List Nat), xs.length = ys.length →
    ∀ (gs : List Gate) (cin : Nat), ValidCB N gs →
      (∀ w ∈ xs, w < N + gs.length) → (∀ w ∈ ys, w < N + gs.length) → cin < N + gs.length →
      let r := cbAddVec N gs xs ys cin
      Extends N gs r.1 ∧ r.1.length = gs.length + 11 * xs.length ∧
      r.2.length = xs.length ∧ (∀ w ∈ r.2, w < N + r.1.length) ∧
      ∀ (x : List Bool), x.length = N →
        bitsVal (r.2.map (evalW r.1 x)) =
          (bitsVal (xs.map (evalW gs x)) + bitsVal (ys.map (evalW gs x)) + b2n (evalW gs x cin)) %
            2 ^ xs.length := by
  intro xs
  induction xs with
  | nil =>
    intro ys hlen gs cin hv _ _ _
    cases ys with
    | nil =>
      refine ⟨Extends.refl hv, by simp [cbAddVec], by simp [cbAddVec], by simp [cbAddVec], fun x _ => ?_⟩
      simp [cbAddVec, bitsVal, Nat.mod_one]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    intro ys hlen gs cin hv hxs hys hcin
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := by simp at hlen; exact hlen
      dsimp only [cbAddVec]
      rcases cbFA_spec N gs hv a b cin (hxs a (by simp)) (hys b (by simp)) hcin with
        ⟨e1, l1, ws1, wc1, ev1⟩
      set r1 := cbFA N gs a b cin
      rcases ih bs hlen' r1.1 r1.2.2 e1.1
        (fun w hw => by have := hxs w (List.mem_cons_of_mem _ hw); omega)
        (fun w hw => by have := hys w (List.mem_cons_of_mem _ hw); omega)
        wc1 with ⟨e2, l2, len2, wb2, ev2⟩
      set r2 := cbAddVec N r1.1 as bs r1.2.2
      refine ⟨e1.trans e2, by simp only [List.length_cons]; omega, by simp [len2], ?_, fun x hx => ?_⟩
      · intro w hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw'
        · have := e2.2.1; omega
        · exact wb2 w hw'
      · simp only [List.map_cons, bitsVal, List.length_cons, pow_succ']
        rw [e2.2.2 x hx r1.2.1 ws1, ev2 x hx]
        have hmap_a : as.map (evalW r1.1 x) = as.map (evalW gs x) := by
          apply List.map_congr_left
          intro w hw
          exact e1.2.2 x hx w (hxs w (List.mem_cons_of_mem _ hw))
        have hmap_b : bs.map (evalW r1.1 x) = bs.map (evalW gs x) := by
          apply List.map_congr_left
          intro w hw
          exact e1.2.2 x hx w (hys w (List.mem_cons_of_mem _ hw))
        rw [hmap_a, hmap_b]
        have hfa := ev1 x hx
        set A := bitsVal (as.map (evalW gs x))
        set B := bitsVal (bs.map (evalW gs x))
        set s0 := b2n (evalW r1.1 x r1.2.1)
        set c1 := b2n (evalW r1.1 x r1.2.2)
        have hs0_lt : s0 < 2 := by cases h : evalW r1.1 x r1.2.1 <;> simp [s0, b2n, h]
        have hstep : s0 + 2 * ((A + B + c1) % 2 ^ as.length) =
            (s0 + 2 * (A + B + c1)) % (2 * 2 ^ as.length) := by
          have h1 : (s0 + 2 * (A + B + c1)) % 2 = s0 := by omega
          have h2 : (s0 + 2 * (A + B + c1)) / 2 = A + B + c1 := by omega
          rw [nat_mod_two_mul, h1, h2]
        rw [hstep]
        have hnum : s0 + 2 * (A + B + c1) =
            b2n (evalW gs x a) + 2 * A + (b2n (evalW gs x b) + 2 * B) + b2n (evalW gs x cin) := by
          omega
        rw [hnum]

def cbBitNot (N : Nat) : List Gate → List Nat → List Gate × List Nat
  | gs, [] => (gs, [])
  | gs, a :: as =>
    let r1 := cbNot N gs a
    let r2 := cbBitNot N r1.1 as
    (r2.1, r1.2 :: r2.2)

lemma cbBitNot_spec (N : Nat) : ∀ (xs : List Nat) (gs : List Gate), ValidCB N gs →
    (∀ w ∈ xs, w < N + gs.length) →
    let r := cbBitNot N gs xs
    Extends N gs r.1 ∧ r.1.length = gs.length + xs.length ∧
    r.2.length = xs.length ∧ (∀ w ∈ r.2, w < N + r.1.length) ∧
    ∀ (x : List Bool), x.length = N →
      r.2.map (evalW r.1 x) = (xs.map (evalW gs x)).map (!·) := by
  intro xs
  induction xs with
  | nil =>
    intro gs hv _
    exact ⟨Extends.refl hv, by simp [cbBitNot], by simp [cbBitNot], by simp [cbBitNot], fun _ _ => rfl⟩
  | cons a as ih =>
    intro gs hv hxs
    dsimp only [cbBitNot]
    rcases cbNot_spec N gs hv a (hxs a (by simp)) with ⟨e1, l1, w1, ev1⟩
    set r1 := cbNot N gs a
    rcases ih r1.1 e1.1 (fun w hw => by have := hxs w (List.mem_cons_of_mem _ hw); omega) with
      ⟨e2, l2, len2, wb2, ev2⟩
    set r2 := cbBitNot N r1.1 as
    refine ⟨e1.trans e2, by simp only [List.length_cons]; omega, by simp [len2], ?_, fun x hx => ?_⟩
    · intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw'
      · have := e2.2.1; omega
      · exact wb2 w hw'
    · simp only [List.map_cons]
      rw [e2.2.2 x hx r1.2 w1, ev1 x hx, ev2 x hx]
      congr 1
      congr 1
      apply List.map_congr_left
      intro w hw
      exact e1.2.2 x hx w (hxs w (List.mem_cons_of_mem _ hw))

def cbMux (N : Nat) (gs : List Gate) (s a b : Nat) : List Gate × Nat :=
  let r1 := cbNot N gs s
  let r2 := cbAnd N r1.1 s a
  let r3 := cbAnd N r2.1 r1.2 b
  cbOr N r3.1 r2.2 r3.2

lemma cbMux_spec (N : Nat) (gs : List Gate) (hv : ValidCB N gs) (s a b : Nat)
    (hs : s < N + gs.length) (ha : a < N + gs.length) (hb : b < N + gs.length) :
    let r := cbMux N gs s a b
    Extends N gs r.1 ∧ r.1.length = gs.length + 4 ∧ r.2 < N + r.1.length ∧
    ∀ (x : List Bool), x.length = N →
      evalW r.1 x r.2 = if evalW gs x s then evalW gs x a else evalW gs x b := by
  dsimp only [cbMux]
  rcases cbNot_spec N gs hv s hs with ⟨e1, l1, w1, ev1⟩
  set r1 := cbNot N gs s
  rcases cbAnd_spec N r1.1 e1.1 s a (by omega) (by omega) with ⟨e2, l2, w2, ev2⟩
  set r2 := cbAnd N r1.1 s a
  rcases cbAnd_spec N r2.1 e2.1 r1.2 b (by omega) (by omega) with ⟨e3, l3, w3, ev3⟩
  set r3 := cbAnd N r2.1 r1.2 b
  rcases cbOr_spec N r3.1 e3.1 r2.2 r3.2 (by omega) w3 with ⟨e4, l4, w4, ev4⟩
  refine ⟨e1.trans (e2.trans (e3.trans e4)), by omega, w4, fun x hx => ?_⟩
  rw [ev4 x hx, e3.2.2 x hx r2.2 w2, ev2 x hx, e1.2.2 x hx s hs, e1.2.2 x hx a ha,
    ev3 x hx, e2.2.2 x hx r1.2 w1, ev1 x hx, (e1.trans e2).2.2 x hx b hb]
  cases evalW gs x s <;> cases evalW gs x a <;> cases evalW gs x b <;> rfl

def cbMuxVec (N : Nat) (s : Nat) : List Gate → List Nat → List Nat → List Gate × List Nat
  | gs, [], _ => (gs, [])
  | gs, _, [] => (gs, [])
  | gs, a :: as, b :: bs =>
    let r1 := cbMux N gs s a b
    let r2 := cbMuxVec N s r1.1 as bs
    (r2.1, r1.2 :: r2.2)

lemma cbMuxVec_spec (N : Nat) (s : Nat) : ∀ (xs ys : List Nat), xs.length = ys.length →
    ∀ (gs : List Gate), ValidCB N gs → s < N + gs.length →
      (∀ w ∈ xs, w < N + gs.length) → (∀ w ∈ ys, w < N + gs.length) →
      let r := cbMuxVec N s gs xs ys
      Extends N gs r.1 ∧ r.1.length = gs.length + 4 * xs.length ∧
      r.2.length = xs.length ∧ (∀ w ∈ r.2, w < N + r.1.length) ∧
      ∀ (x : List Bool), x.length = N →
        r.2.map (evalW r.1 x) =
          if evalW gs x s then xs.map (evalW gs x) else ys.map (evalW gs x) := by
  intro xs
  induction xs with
  | nil =>
    intro ys hlen gs hv _ _ _
    cases ys with
    | nil =>
      refine ⟨Extends.refl hv, by simp [cbMuxVec], by simp [cbMuxVec], by simp [cbMuxVec], fun x _ => ?_⟩
      split_ifs <;> rfl
    | cons _ _ => simp at hlen
  | cons a as ih =>
    intro ys hlen gs hv hs hxs hys
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := by simp at hlen; exact hlen
      dsimp only [cbMuxVec]
      rcases cbMux_spec N gs hv s a b hs (hxs a (by simp)) (hys b (by simp)) with ⟨e1, l1, w1, ev1⟩
      set r1 := cbMux N gs s a b
      rcases ih bs hlen' r1.1 e1.1 (by omega)
        (fun w hw => by have := hxs w (List.mem_cons_of_mem _ hw); omega)
        (fun w hw => by have := hys w (List.mem_cons_of_mem _ hw); omega) with
        ⟨e2, l2, len2, wb2, ev2⟩
      set r2 := cbMuxVec N s r1.1 as bs
      refine ⟨e1.trans e2, by simp only [List.length_cons]; omega, by simp [len2], ?_, fun x hx => ?_⟩
      · intro w hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw'
        · have := e2.2.1; omega
        · exact wb2 w hw'
      · simp only [List.map_cons]
        rw [e2.2.2 x hx r1.2 w1, ev1 x hx, ev2 x hx, e1.2.2 x hx s hs]
        have hma : as.map (evalW r1.1 x) = as.map (evalW gs x) :=
          List.map_congr_left (fun w hw => e1.2.2 x hx w (hxs w (List.mem_cons_of_mem _ hw)))
        have hmb : bs.map (evalW r1.1 x) = bs.map (evalW gs x) :=
          List.map_congr_left (fun w hw => e1.2.2 x hx w (hys w (List.mem_cons_of_mem _ hw)))
        rw [hma, hmb]
        cases evalW gs x s <;> rfl

def encMod (L : Nat) (z : Int) : Nat := (z % ((2 ^ L : Nat) : Int)).toNat

lemma encMod_lt (L : Nat) (z : Int) : encMod L z < 2 ^ L := by
  unfold encMod
  have hpos : (0 : Int) < ((2 ^ L : Nat) : Int) := by positivity
  have h1 := Int.emod_nonneg z (ne_of_gt hpos)
  have h2 := Int.emod_lt_of_pos z hpos
  omega

lemma encMod_nat (L n : Nat) : encMod L (n : Int) = n % 2 ^ L := by
  unfold encMod
  have : ((n : Int) % ((2 ^ L : Nat) : Int)) = ((n % 2 ^ L : Nat) : Int) := by
    exact_mod_cast (Int.natCast_emod n (2 ^ L)).symm
  rw [this]
  exact Int.toNat_natCast _

lemma encMod_add (L : Nat) (a b : Int) :
    encMod L (a + b) = (encMod L a + encMod L b) % 2 ^ L := by
  unfold encMod
  have hpos : (0 : Int) < ((2 ^ L : Nat) : Int) := by positivity
  have ha0 := Int.emod_nonneg a (ne_of_gt hpos)
  have hb0 := Int.emod_nonneg b (ne_of_gt hpos)
  have hab0 := Int.emod_nonneg (a + b) (ne_of_gt hpos)
  have hmod : (a + b) % ((2 ^ L : Nat) : Int) =
      (a % ((2 ^ L : Nat) : Int) + b % ((2 ^ L : Nat) : Int)) % ((2 ^ L : Nat) : Int) :=
    Int.add_emod a b _
  have hcast : ((((a % ((2 ^ L : Nat) : Int)).toNat + (b % ((2 ^ L : Nat) : Int)).toNat) % 2 ^ L : Nat) : Int) =
      (a % ((2 ^ L : Nat) : Int) + b % ((2 ^ L : Nat) : Int)) % ((2 ^ L : Nat) : Int) := by
    rw [Int.natCast_emod, Int.natCast_add, Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0]
  omega

lemma encMod_sum {ι : Type*} (s : Finset ι) (L : Nat) (f : ι → Int) :
    encMod L (s.sum f) = (s.sum (fun i => encMod L (f i))) % 2 ^ L := by
  induction s using Finset.cons_induction with
  | empty => simp [encMod]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, encMod_add, ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

lemma encMod_eq_of_abs_lt {L : Nat} (hL : 1 ≤ L) {a b : Int}
    (ha : |a| < (2 ^ (L - 1) : Int)) (hb : |b| < (2 ^ (L - 1) : Int))
    (heq : encMod L a = encMod L b) : a = b := by
  unfold encMod at heq
  have hpos : (0 : Int) < ((2 ^ L : Nat) : Int) := by positivity
  have ha0 := Int.emod_nonneg a (ne_of_gt hpos)
  have hb0 := Int.emod_nonneg b (ne_of_gt hpos)
  have hmod : a % ((2 ^ L : Nat) : Int) = b % ((2 ^ L : Nat) : Int) := by omega
  have hdvd : ((2 ^ L : Nat) : Int) ∣ (a - b) := by
    refine ⟨a / ((2 ^ L : Nat) : Int) - b / ((2 ^ L : Nat) : Int), ?_⟩
    have h1 := Int.mul_ediv_add_emod a ((2 ^ L : Nat) : Int)
    have h2 := Int.mul_ediv_add_emod b ((2 ^ L : Nat) : Int)
    linarith
  have hpow : ((2 ^ L : Nat) : Int) = 2 * (2 ^ (L - 1) : Int) := by
    have h1 : 2 ^ L = 2 * 2 ^ (L - 1) := by
      have heq' : L = (L - 1) + 1 := by omega
      conv_lhs => rw [heq', pow_succ']
    exact_mod_cast h1
  rcases hdvd with ⟨q, hq⟩
  have hab : |a - b| < ((2 ^ L : Nat) : Int) := by
    have htri := abs_sub a b
    omega
  rw [hq, abs_mul, abs_of_pos hpos] at hab
  have hq0 : q = 0 := by
    by_contra hne
    have hq1 : 1 ≤ |q| := Int.one_le_abs hne
    nlinarith
  rw [hq0, mul_zero] at hq
  omega

def cbAbsDiff (N : Nat) (gs : List Gate) (w0 w1 : Nat) (xs ys : List Nat) : List Gate × List Nat :=
  let r1 := cbBitNot N gs ys
  let r2 := cbAddVec N r1.1 xs r1.2 w1
  let r3 := cbBitNot N r2.1 r2.2
  let r4 := cbAddVec N r3.1 r3.2 (List.replicate xs.length w0) w1
  let sWire := r2.2.getD (xs.length - 1) w0
  cbMuxVec N sWire r4.1 r4.2 r2.2

lemma cbAbsDiff_spec (N : Nat) (gs : List Gate) (hv : ValidCB N gs) {w0 w1 : Nat}
    (hw0 : w0 < N + gs.length) (hw1 : w1 < N + gs.length)
    (xs ys : List Nat) (hL : 1 ≤ xs.length) (hlen : xs.length = ys.length)
    (hxs : ∀ w ∈ xs, w < N + gs.length) (hys : ∀ w ∈ ys, w < N + gs.length) :
    let r := cbAbsDiff N gs w0 w1 xs ys
    Extends N gs r.1 ∧ r.1.length = gs.length + 28 * xs.length ∧
    r.2.length = xs.length ∧ (∀ w ∈ r.2, w < N + r.1.length) ∧
    ∀ (x : List Bool), x.length = N →
      evalW gs x w0 = false → evalW gs x w1 = true →
      |((bitsVal (xs.map (evalW gs x)) : Int) - (bitsVal (ys.map (evalW gs x)) : Int))| <
        (2 ^ (xs.length - 1) : Int) →
      bitsVal (r.2.map (evalW r.1 x)) =
        ((bitsVal (xs.map (evalW gs x)) : Int) - (bitsVal (ys.map (evalW gs x)) : Int)).natAbs := by
  dsimp only [cbAbsDiff]
  set L := xs.length
  rcases cbBitNot_spec N ys gs hv hys with ⟨e1, l1, len1, wb1, ev1⟩
  set r1 := cbBitNot N gs ys
  rcases cbAddVec_spec N xs r1.2 (by omega) r1.1 w1 e1.1
    (fun w hw => by have := hxs w hw; omega) wb1 (by omega) with ⟨e2, l2, len2, wb2, ev2⟩
  set r2 := cbAddVec N r1.1 xs r1.2 w1
  rcases cbBitNot_spec N r2.2 r2.1 e2.1 wb2 with ⟨e3, l3, len3, wb3, ev3⟩
  set r3 := cbBitNot N r2.1 r2.2
  rcases cbAddVec_spec N r3.2 (List.replicate L w0) (by simp [len3, len2, L]) r3.1 w1 e3.1
    wb3 (fun w hw => by simp only [List.mem_replicate] at hw; rw [hw.2]; omega) (by omega) with
    ⟨e4, l4, len4, wb4, ev4⟩
  set r4 := cbAddVec N r3.1 r3.2 (List.replicate L w0) w1
  set sWire := r2.2.getD (L - 1) w0
  have hsWire_lt : sWire < N + r2.1.length := by
    have hidx : L - 1 < r2.2.length := by omega
    have hget : sWire = r2.2[L - 1]'hidx := by
      simp only [sWire, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
    rw [hget]; exact wb2 _ (List.getElem_mem hidx)
  rcases cbMuxVec_spec N sWire r4.2 r2.2 (by omega) r4.1 e4.1 (by omega) wb4
    (fun w hw => by have := wb2 w hw; omega) with ⟨e5, l5, len5, wb5, ev5⟩
  set r5 := cbMuxVec N sWire r4.1 r4.2 r2.2
  have e12 := e1.trans e2
  have e34 := e3.trans e4
  have e14 := e12.trans e34
  refine ⟨e14.trans e5, by omega, by omega, wb5, fun x hx hew0 hew1 habs => ?_⟩
  set A := bitsVal (xs.map (evalW gs x))
  set B := bitsVal (ys.map (evalW gs x))
  set z : Int := (A : Int) - (B : Int)
  have hA_lt : A < 2 ^ L := by have := bitsVal_lt (xs.map (evalW gs x)); simpa [L] using this
  have hB_lt : B < 2 ^ L := by have := bitsVal_lt (ys.map (evalW gs x)); simpa [hlen] using this
  have hdiff_val : bitsVal (r2.2.map (evalW r2.1 x)) = encMod L z := by
    rw [ev2 x hx, ev1 x hx, e1.2.2 x hx w1 hw1, hew1]
    have hmx : xs.map (evalW r1.1 x) = xs.map (evalW gs x) :=
      List.map_congr_left (fun w hw => e1.2.2 x hx w (hxs w hw))
    rw [hmx]
    have hnotB := bitsVal_map_not (ys.map (evalW gs x))
    simp only [List.length_map, ← hlen] at hnotB
    have hsum : A + bitsVal ((ys.map (evalW gs x)).map (!·)) + b2n true = A + (2 ^ L - B) := by
      simp only [b2n, ↓reduceIte]; omega
    rw [hsum]
    change (A + (2 ^ L - B)) % 2 ^ L = encMod L z
    have hcast : (((A + (2 ^ L - B)) % 2 ^ L : Nat) : Int) = z % ((2 ^ L : Nat) : Int) := by
      rw [Int.natCast_emod, Int.natCast_add, Int.natCast_sub (le_of_lt hB_lt)]
      have heq : (A : Int) + ((2 ^ L : Nat) - (B : Int)) = z + ((2 ^ L : Nat) : Int) := by
        dsimp only [z]; ring
      rw [heq, Int.add_emod_right]
    unfold encMod
    rw [← hcast, Int.toNat_natCast]
  have hneg_val : bitsVal (r4.2.map (evalW r4.1 x)) = encMod L (-z) := by
    rw [ev4 x hx, ev3 x hx, e3.2.2 x hx w1 (by omega), e12.2.2 x hx w1 hw1, hew1]
    have hzero : (List.replicate L w0).map (evalW r3.1 x) = List.replicate L false := by
      rw [List.map_replicate, (e12.trans e3).2.2 x hx w0 hw0, hew0]
    rw [hzero, bitsVal_replicate_false, Nat.add_zero]
    have hnotD := bitsVal_map_not (r2.2.map (evalW r2.1 x))
    simp only [List.length_map, len2] at hnotD
    have hDlt : encMod L z < 2 ^ L := encMod_lt L z
    rw [hdiff_val] at hnotD
    have hLpow : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    have hnotD' : bitsVal ((r2.2.map (evalW r2.1 x)).map (!·)) + encMod L z = 2 ^ L - 1 := hnotD
    have hsum : bitsVal ((r2.2.map (evalW r2.1 x)).map (!·)) + b2n true = 2 ^ L - encMod L z := by
      simp only [b2n, ↓reduceIte]; omega
    rw [hsum, len3, len2]
    change (2 ^ L - encMod L z) % 2 ^ L = encMod L (-z)
    have hpos : (0 : Int) < ((2 ^ L : Nat) : Int) := by positivity
    have hznn := Int.emod_nonneg z (ne_of_gt hpos)
    have hcast : (((2 ^ L - encMod L z) % 2 ^ L : Nat) : Int) = (-z) % ((2 ^ L : Nat) : Int) := by
      rw [Int.natCast_emod, Int.natCast_sub (le_of_lt hDlt)]
      unfold encMod
      rw [Int.toNat_of_nonneg hznn]
      have hdiv := Int.mul_ediv_add_emod z ((2 ^ L : Nat) : Int)
      have hrel : (((2 ^ L : Nat) : Int) - z % ((2 ^ L : Nat) : Int)) =
          -z + ((2 ^ L : Nat) : Int) * (1 + z / ((2 ^ L : Nat) : Int)) := by linarith
      rw [hrel, Int.add_mul_emod_self_left]
    conv_rhs => unfold encMod
    rw [← hcast, Int.toNat_natCast]
  have hs_eval : evalW r4.1 x sWire = (encMod L z).testBit (L - 1) := by
    rw [e34.2.2 x hx sWire hsWire_lt]
    have hidx : L - 1 < (r2.2.map (evalW r2.1 x)).length := by simp [len2]; omega
    have htb := bitsVal_testBit_of_lt hidx
    rw [hdiff_val] at htb
    rw [htb]
    simp only [List.getElem_map]
    have hidx' : L - 1 < r2.2.length := by omega
    simp only [sWire, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx', Option.getD_some]
  rw [ev5 x hx, hs_eval]
  have hr2_same : r2.2.map (evalW r4.1 x) = r2.2.map (evalW r2.1 x) :=
    List.map_congr_left (fun w hw => e34.2.2 x hx w (wb2 w hw))
  rw [hr2_same]
  have hpow2 : 2 ^ L = 2 * 2 ^ (L - 1) := by
    have heq : L = (L - 1) + 1 := by omega
    conv_lhs => rw [heq, pow_succ']
  have habs' : -((2 ^ (L - 1) : Nat) : Int) < z ∧ z < ((2 ^ (L - 1) : Nat) : Int) := by
    simpa [L] using abs_lt.mp habs
  have hpow2Z : ((2 ^ L : Nat) : Int) = 2 * ((2 ^ (L - 1) : Nat) : Int) := by exact_mod_cast hpow2
  have hpos : (0 : Int) < ((2 ^ L : Nat) : Int) := by positivity
  by_cases hz : 0 ≤ z
  · have henc : encMod L z = z.natAbs := by
      unfold encMod
      have hlt : z < ((2 ^ L : Nat) : Int) := by omega
      rw [Int.emod_eq_of_lt hz hlt]
      omega
    have hlt_half : encMod L z < 2 ^ (L - 1) := by rw [henc]; omega
    have hmsb : (encMod L z).testBit (L - 1) = false := Nat.testBit_lt_two_pow hlt_half
    rw [hmsb]
    simp only [Bool.false_eq_true, ↓reduceIte, hdiff_val, henc]
  · have hneg_pos : 0 < -z := by omega
    have henc_neg : encMod L (-z) = z.natAbs := by
      unfold encMod
      have hlt : -z < ((2 ^ L : Nat) : Int) := by omega
      rw [Int.emod_eq_of_lt (by omega) hlt]
      omega
    have henc_z : encMod L z = 2 ^ L - z.natAbs := by
      unfold encMod
      have hz1 : z + ((2 ^ L : Nat) : Int) ≥ 0 := by omega
      have hz2 : z + ((2 ^ L : Nat) : Int) < ((2 ^ L : Nat) : Int) := by omega
      rw [← Int.add_emod_right, Int.emod_eq_of_lt hz1 hz2]
      omega
    have hge_half : 2 ^ (L - 1) ≤ encMod L z := by rw [henc_z]; omega
    have hlt_full : encMod L z < 2 ^ L := encMod_lt L z
    have hmsb : (encMod L z).testBit (L - 1) = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : encMod L z / 2 ^ (L - 1) = 1 := by
        have hge1 : 1 ≤ encMod L z / 2 ^ (L - 1) :=
          (Nat.le_div_iff_mul_le (Nat.two_pow_pos (L - 1))).mpr (by omega)
        have hlt2 : encMod L z / 2 ^ (L - 1) < 2 :=
          (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (L - 1))).mpr (by omega)
        omega
      rw [hdiv]; rfl
    rw [hmsb]
    simp only [↓reduceIte, hneg_val, henc_neg]

def cbAndList (N : Nat) : List Gate → Nat → List Nat → List Gate × Nat
  | gs, acc, [] => (gs, acc)
  | gs, acc, w :: ws =>
    let r1 := cbAnd N gs acc w
    cbAndList N r1.1 r1.2 ws

lemma cbAndList_spec (N : Nat) : ∀ (ws : List Nat) (gs : List Gate) (acc : Nat),
    ValidCB N gs → acc < N + gs.length → (∀ w ∈ ws, w < N + gs.length) →
    let r := cbAndList N gs acc ws
    Extends N gs r.1 ∧ r.1.length = gs.length + ws.length ∧ r.2 < N + r.1.length ∧
    ∀ (x : List Bool), x.length = N →
      evalW r.1 x r.2 = (evalW gs x acc && ws.all (fun w => evalW gs x w)) := by
  intro ws
  induction ws with
  | nil =>
    intro gs acc hv hacc _
    exact ⟨Extends.refl hv, by simp [cbAndList], hacc, fun x _ => by simp [cbAndList]⟩
  | cons w ws ih =>
    intro gs acc hv hacc hws
    dsimp only [cbAndList]
    rcases cbAnd_spec N gs hv acc w hacc (hws w (by simp)) with ⟨e1, l1, w1, ev1⟩
    set r1 := cbAnd N gs acc w
    rcases ih r1.1 r1.2 e1.1 w1 (fun u hu => by have := hws u (List.mem_cons_of_mem _ hu); omega) with
      ⟨e2, l2, w2, ev2⟩
    refine ⟨e1.trans e2, by simp only [List.length_cons]; omega, w2, fun x hx => ?_⟩
    rw [ev2 x hx, ev1 x hx]
    have hall : ws.all (fun u => evalW r1.1 x u) = ws.all (fun u => evalW gs x u) := by
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      constructor <;> (intro h u hu; have := h u hu; rw [e1.2.2 x hx u (hws u (List.mem_cons_of_mem _ hu))] at *; exact this)
    rw [hall, List.all_cons, Bool.and_assoc]

def cbOrList (N : Nat) : List Gate → Nat → List Nat → List Gate × Nat
  | gs, acc, [] => (gs, acc)
  | gs, acc, w :: ws =>
    let r1 := cbOr N gs acc w
    cbOrList N r1.1 r1.2 ws

lemma cbOrList_spec (N : Nat) : ∀ (ws : List Nat) (gs : List Gate) (acc : Nat),
    ValidCB N gs → acc < N + gs.length → (∀ w ∈ ws, w < N + gs.length) →
    let r := cbOrList N gs acc ws
    Extends N gs r.1 ∧ r.1.length = gs.length + ws.length ∧ r.2 < N + r.1.length ∧
    ∀ (x : List Bool), x.length = N →
      evalW r.1 x r.2 = (evalW gs x acc || ws.any (fun w => evalW gs x w)) := by
  intro ws
  induction ws with
  | nil =>
    intro gs acc hv hacc _
    exact ⟨Extends.refl hv, by simp [cbOrList], hacc, fun x _ => by simp [cbOrList]⟩
  | cons w ws ih =>
    intro gs acc hv hacc hws
    dsimp only [cbOrList]
    rcases cbOr_spec N gs hv acc w hacc (hws w (by simp)) with ⟨e1, l1, w1, ev1⟩
    set r1 := cbOr N gs acc w
    rcases ih r1.1 r1.2 e1.1 w1 (fun u hu => by have := hws u (List.mem_cons_of_mem _ hu); omega) with
      ⟨e2, l2, w2, ev2⟩
    refine ⟨e1.trans e2, by simp only [List.length_cons]; omega, w2, fun x hx => ?_⟩
    rw [ev2 x hx, ev1 x hx]
    have hany : ws.any (fun u => evalW r1.1 x u) = ws.any (fun u => evalW gs x u) := by
      rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      constructor
      · rintro ⟨u, hu, ht⟩; exact ⟨u, hu, by rwa [e1.2.2 x hx u (hws u (List.mem_cons_of_mem _ hu))] at ht⟩
      · rintro ⟨u, hu, ht⟩; exact ⟨u, hu, by rwa [e1.2.2 x hx u (hws u (List.mem_cons_of_mem _ hu))]⟩
    rw [hany, List.any_cons, Bool.or_assoc]

def cbEqConstAux (N : Nat) : List Gate → Nat → List Nat → Nat → List Gate × Nat
  | gs, acc, [], _ => (gs, acc)
  | gs, acc, w :: ws, c =>
    if c % 2 = 1 then
      let r1 := cbAnd N gs acc w
      cbEqConstAux N r1.1 r1.2 ws (c / 2)
    else
      let r0 := cbNot N gs w
      let r1 := cbAnd N r0.1 acc r0.2
      cbEqConstAux N r1.1 r1.2 ws (c / 2)

lemma cbEqConstAux_spec (N : Nat) : ∀ (ws : List Nat) (gs : List Gate) (acc c : Nat),
    ValidCB N gs → acc < N + gs.length → (∀ w ∈ ws, w < N + gs.length) →
    let r := cbEqConstAux N gs acc ws c
    Extends N gs r.1 ∧ r.1.length ≤ gs.length + 2 * ws.length ∧ r.2 < N + r.1.length ∧
    ∀ (x : List Bool), x.length = N →
      evalW r.1 x r.2 = (evalW gs x acc && decide (bitsVal (ws.map (evalW gs x)) = c % 2 ^ ws.length)) := by
  intro ws
  induction ws with
  | nil =>
    intro gs acc c hv hacc _
    refine ⟨Extends.refl hv, by simp [cbEqConstAux], hacc, fun x _ => ?_⟩
    simp [cbEqConstAux, bitsVal, Nat.mod_one]
  | cons w ws ih =>
    intro gs acc c hv hacc hws
    dsimp only [cbEqConstAux]
    by_cases hc : c % 2 = 1
    · simp only [hc, ↓reduceIte]
      rcases cbAnd_spec N gs hv acc w hacc (hws w (by simp)) with ⟨e1, l1, w1, ev1⟩
      set r1 := cbAnd N gs acc w
      rcases ih r1.1 r1.2 (c / 2) e1.1 w1
        (fun u hu => by have := hws u (List.mem_cons_of_mem _ hu); omega) with ⟨e2, l2, w2, ev2⟩
      refine ⟨e1.trans e2, by simp only [List.length_cons]; omega, w2, fun x hx => ?_⟩
      rw [ev2 x hx, ev1 x hx]
      have hmap : ws.map (evalW r1.1 x) = ws.map (evalW gs x) :=
        List.map_congr_left (fun u hu => e1.2.2 x hx u (hws u (List.mem_cons_of_mem _ hu)))
      rw [hmap, Bool.and_assoc]
      congr 1
      simp only [List.map_cons, bitsVal, List.length_cons, pow_succ']
      rw [nat_mod_two_mul, hc]
      cases evalW gs x w <;> simp [b2n] <;> omega
    · simp only [hc, ↓reduceIte]
      rcases cbNot_spec N gs hv w (hws w (by simp)) with ⟨e0, l0, w0, ev0⟩
      set r0 := cbNot N gs w
      rcases cbAnd_spec N r0.1 e0.1 acc r0.2 (by omega) w0 with ⟨e1, l1, w1, ev1⟩
      set r1 := cbAnd N r0.1 acc r0.2
      rcases ih r1.1 r1.2 (c / 2) e1.1 w1
        (fun u hu => by have := hws u (List.mem_cons_of_mem _ hu); omega) with ⟨e2, l2, w2, ev2⟩
      refine ⟨e0.trans (e1.trans e2), by simp only [List.length_cons]; omega, w2, fun x hx => ?_⟩
      rw [ev2 x hx, ev1 x hx, e0.2.2 x hx acc hacc, ev0 x hx]
      have hmap : ws.map (evalW r1.1 x) = ws.map (evalW gs x) :=
        List.map_congr_left (fun u hu => (e0.trans e1).2.2 x hx u (hws u (List.mem_cons_of_mem _ hu)))
      rw [hmap, Bool.and_assoc]
      congr 1
      simp only [List.map_cons, bitsVal, List.length_cons, pow_succ']
      have hc0 : c % 2 = 0 := by omega
      rw [nat_mod_two_mul, hc0]
      cases evalW gs x w <;> simp [b2n] <;> omega

def cbOneHotBits (N : Nat) (w0 : Nat) (sels : List (Nat × Nat)) : List Gate → List Nat → List Gate × List Nat
  | gs, [] => (gs, [])
  | gs, b :: bs =>
    let active := (sels.filter (fun p => p.2.testBit b)).map Prod.fst
    let r1 := cbOrList N gs w0 active
    let r2 := cbOneHotBits N w0 sels r1.1 bs
    (r2.1, r1.2 :: r2.2)

lemma cbOneHotBits_spec (N : Nat) (w0 : Nat) (sels : List (Nat × Nat)) :
    ∀ (bs : List Nat) (gs : List Gate), ValidCB N gs → w0 < N + gs.length →
      (∀ p ∈ sels, p.1 < N + gs.length) →
      let r := cbOneHotBits N w0 sels gs bs
      Extends N gs r.1 ∧ r.1.length ≤ gs.length + bs.length * sels.length ∧
      r.2.length = bs.length ∧ (∀ w ∈ r.2, w < N + r.1.length) ∧
      ∀ (x : List Bool), x.length = N → evalW gs x w0 = false →
        ∀ (k : Fin sels.length),
          (∀ i : Fin sels.length, evalW gs x (sels[i]).1 = decide (i = k)) →
          r.2.map (evalW r.1 x) = bs.map (fun b => (sels[k]).2.testBit b) := by
  intro bs
  induction bs with
  | nil =>
    intro gs hv _ _
    exact ⟨Extends.refl hv, by simp [cbOneHotBits], by simp [cbOneHotBits],
      by simp [cbOneHotBits], fun _ _ _ _ _ => rfl⟩
  | cons b bs ih =>
    intro gs hv hw0 hsels
    dsimp only [cbOneHotBits]
    let active := (sels.filter (fun p => p.2.testBit b)).map Prod.fst
    have hact_len : active.length ≤ sels.length := by
      simp only [active, List.length_map]; exact List.length_filter_le _ _
    have hact_lt : ∀ w ∈ active, w < N + gs.length := by
      intro w hw
      simp only [active, List.mem_map, List.mem_filter] at hw
      rcases hw with ⟨p, ⟨hpS, _⟩, rfl⟩
      exact hsels p hpS
    rcases cbOrList_spec N active gs w0 hv hw0 hact_lt with ⟨e1, l1, w1, ev1⟩
    set r1 := cbOrList N gs w0 active
    rcases ih r1.1 e1.1 (by omega) (fun p hp => by have := hsels p hp; omega) with
      ⟨e2, l2, len2, wb2, ev2⟩
    set r2 := cbOneHotBits N w0 sels r1.1 bs
    refine ⟨e1.trans e2, ?_, by simp [len2], ?_, fun x hx hew0 k hk => ?_⟩
    · simp only [List.length_cons]; nlinarith
    · intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw'
      · have := e2.2.1; omega
      · exact wb2 w hw'
    · simp only [List.map_cons]
      have hhead : evalW r2.1 x r1.2 = (sels[k]).2.testBit b := by
        rw [e2.2.2 x hx r1.2 w1, ev1 x hx, hew0, Bool.false_or, Bool.eq_iff_iff, List.any_eq_true]
        constructor
        · rintro ⟨w, hwA, hwt⟩
          simp only [active, List.mem_map, List.mem_filter] at hwA
          rcases hwA with ⟨p, ⟨hpS, hpt⟩, rfl⟩
          rcases List.mem_iff_getElem.mp hpS with ⟨idx, hidx, rfl⟩
          have h1 := hk ⟨idx, hidx⟩
          simp only [Fin.getElem_fin] at h1
          rw [hwt] at h1
          have heq : (⟨idx, hidx⟩ : Fin sels.length) = k := of_decide_eq_true h1.symm
          rw [← heq]; exact hpt
        · intro hkt
          refine ⟨(sels[k]).1, ?_, ?_⟩
          · simp only [active, List.mem_map, List.mem_filter]
            exact ⟨sels[k], ⟨List.getElem_mem k.isLt, hkt⟩, rfl⟩
          · have := hk k; simpa using this
      have htail : r2.2.map (evalW r2.1 x) = bs.map (fun b' => (sels[k]).2.testBit b') := by
        apply ev2 x hx (by rw [e1.2.2 x hx w0 hw0, hew0]) k
        intro i
        rw [e1.2.2 x hx (sels[i]).1 (hsels _ (List.getElem_mem i.isLt))]
        exact hk i
      rw [hhead, htail]

def cbOneHot (N : Nat) (gs : List Gate) (w0 : Nat) (L : Nat) (sels : List (Nat × Nat)) :
    List Gate × List Nat :=
  cbOneHotBits N w0 sels gs (List.range L)

lemma cbOneHot_spec (N : Nat) (gs : List Gate) (hv : ValidCB N gs) {w0 : Nat}
    (hw0 : w0 < N + gs.length) (L : Nat) (sels : List (Nat × Nat))
    (hsels : ∀ p ∈ sels, p.1 < N + gs.length) :
    let r := cbOneHot N gs w0 L sels
    Extends N gs r.1 ∧ r.1.length ≤ gs.length + L * sels.length ∧
    r.2.length = L ∧ (∀ w ∈ r.2, w < N + r.1.length) ∧
    ∀ (x : List Bool), x.length = N → evalW gs x w0 = false →
      ∀ (k : Fin sels.length),
        (∀ i : Fin sels.length, evalW gs x (sels[i]).1 = decide (i = k)) →
        bitsVal (r.2.map (evalW r.1 x)) = (sels[k]).2 % 2 ^ L := by
  dsimp only [cbOneHot]
  rcases cbOneHotBits_spec N w0 sels (List.range L) gs hv hw0 hsels with ⟨e, hl, hlen, hwb, hev⟩
  simp only [List.length_range] at hl hlen
  refine ⟨e, hl, hlen, hwb, fun x hx hew0 k hk => ?_⟩
  rw [hev x hx hew0 k hk]
  have hmap : (List.range L).map (fun b => (sels[k]).2.testBit b) =
      List.ofFn (fun i : Fin L => (sels[k]).2.testBit i.val) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2; simp
  rw [hmap, bitsVal_ofFn_testBit]

def cbSumVecsAux (N : Nat) (w0 : Nat) : List Gate → List Nat → List (List Nat) → List Gate × List Nat
  | gs, acc, [] => (gs, acc)
  | gs, acc, v :: vs =>
    let r1 := cbAddVec N gs acc v w0
    cbSumVecsAux N w0 r1.1 r1.2 vs

lemma cbSumVecsAux_spec (N : Nat) (w0 : Nat) (L : Nat) :
    ∀ (vs : List (List Nat)) (gs : List Gate) (acc : List Nat),
      ValidCB N gs → w0 < N + gs.length → acc.length = L →
      (∀ w ∈ acc, w < N + gs.length) →
      (∀ v ∈ vs, v.length = L ∧ ∀ w ∈ v, w < N + gs.length) →
      let r := cbSumVecsAux N w0 gs acc vs
      Extends N gs r.1 ∧ r.1.length = gs.length + 11 * L * vs.length ∧
      r.2.length = L ∧ (∀ w ∈ r.2, w < N + r.1.length) ∧
      ∀ (x : List Bool), x.length = N → evalW gs x w0 = false →
        bitsVal (r.2.map (evalW r.1 x)) =
          (bitsVal (acc.map (evalW gs x)) +
            (vs.map (fun v => bitsVal (v.map (evalW gs x)))).sum) % 2 ^ L := by
  intro vs
  induction vs with
  | nil =>
    intro gs acc hv _ hacc hacc_lt _
    refine ⟨Extends.refl hv, by simp [cbSumVecsAux], hacc, hacc_lt, fun x _ _ => ?_⟩
    simp only [cbSumVecsAux, List.map_nil, List.sum_nil, Nat.add_zero]
    have hlt := bitsVal_lt (acc.map (evalW gs x))
    simp only [List.length_map, hacc] at hlt
    exact (Nat.mod_eq_of_lt hlt).symm
  | cons v vs ih =>
    intro gs acc hv hw0 hacc hacc_lt hvs
    dsimp only [cbSumVecsAux]
    rcases hvs v (by simp) with ⟨hv_len, hv_lt⟩
    rcases cbAddVec_spec N acc v (by omega) gs w0 hv hacc_lt hv_lt hw0 with
      ⟨e1, l1, len1, wb1, ev1⟩
    set r1 := cbAddVec N gs acc v w0
    rcases ih r1.1 r1.2 e1.1 (by omega) (by omega) wb1
      (fun u hu => ⟨(hvs u (List.mem_cons_of_mem _ hu)).1,
        fun w hw => by have := (hvs u (List.mem_cons_of_mem _ hu)).2 w hw; omega⟩) with
      ⟨e2, l2, len2, wb2, ev2⟩
    set r2 := cbSumVecsAux N w0 r1.1 r1.2 vs
    refine ⟨e1.trans e2, by simp only [List.length_cons]; nlinarith, len2, wb2, fun x hx hew0 => ?_⟩
    rw [ev2 x hx (by rw [e1.2.2 x hx w0 hw0, hew0]), ev1 x hx, hew0, hacc]
    have hmap_vs : vs.map (fun u => bitsVal (u.map (evalW r1.1 x))) =
        vs.map (fun u => bitsVal (u.map (evalW gs x))) := by
      apply List.map_congr_left
      intro u hu
      congr 1
      apply List.map_congr_left
      intro w hw
      exact e1.2.2 x hx w ((hvs u (List.mem_cons_of_mem _ hu)).2 w hw)
    rw [hmap_vs]
    simp only [b2n, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, List.map_cons, List.sum_cons]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

def cbSumVecs (N : Nat) (gs : List Gate) (w0 : Nat) (L : Nat) (vs : List (List Nat)) :
    List Gate × List Nat :=
  cbSumVecsAux N w0 gs (List.replicate L w0) vs

lemma cbSumVecs_spec (N : Nat) (gs : List Gate) (hv : ValidCB N gs) {w0 : Nat}
    (hw0 : w0 < N + gs.length) (L : Nat) (vs : List (List Nat))
    (hvs : ∀ v ∈ vs, v.length = L ∧ ∀ w ∈ v, w < N + gs.length) :
    let r := cbSumVecs N gs w0 L vs
    Extends N gs r.1 ∧ r.1.length = gs.length + 11 * L * vs.length ∧
    r.2.length = L ∧ (∀ w ∈ r.2, w < N + r.1.length) ∧
    ∀ (x : List Bool), x.length = N → evalW gs x w0 = false →
      bitsVal (r.2.map (evalW r.1 x)) =
        (vs.map (fun v => bitsVal (v.map (evalW gs x)))).sum % 2 ^ L := by
  dsimp only [cbSumVecs]
  rcases cbSumVecsAux_spec N w0 L vs gs (List.replicate L w0) hv hw0 (by simp)
    (fun w hw => by simp only [List.mem_replicate] at hw; exact hw.2 ▸ hw0) hvs with
    ⟨e, hl, hlen, hwb, hev⟩
  refine ⟨e, hl, hlen, hwb, fun x hx hew0 => ?_⟩
  rw [hev x hx hew0, List.map_replicate, hew0, bitsVal_replicate_false, Nat.zero_add]

def constVec (w0 w1 : Nat) (L c : Nat) : List Nat :=
  List.ofFn (fun i : Fin L => if c.testBit i.val then w1 else w0)

lemma constVec_spec (N : Nat) (gs : List Gate) {w0 w1 : Nat}
    (hw0 : w0 < N + gs.length) (hw1 : w1 < N + gs.length) (L c : Nat) :
    (constVec w0 w1 L c).length = L ∧
    (∀ w ∈ constVec w0 w1 L c, w < N + gs.length) ∧
    ∀ (x : List Bool), evalW gs x w0 = false → evalW gs x w1 = true →
      bitsVal ((constVec w0 w1 L c).map (evalW gs x)) = c % 2 ^ L := by
  refine ⟨by simp [constVec], ?_, fun x hew0 hew1 => ?_⟩
  · intro w hw
    simp only [constVec, List.mem_ofFn] at hw
    rcases hw with ⟨i, rfl⟩
    split_ifs <;> assumption
  · have hmap : (constVec w0 w1 L c).map (evalW gs x) = List.ofFn (fun i : Fin L => c.testBit i.val) := by
      simp only [constVec, List.map_ofFn]
      congr 1; funext i
      cases hb : c.testBit i.val <;> simp [hb, hew0, hew1]
    rw [hmap, bitsVal_ofFn_testBit]

def probesOf {k : Nat} (S : Finset (Fin k)) : List (Finset (Fin k) × (Fin k → Fin 3) × Fin 3) :=
  ((wordsOn S).toList.map (fun w => [(S, w, (0 : Fin 3)), (S, w, 1), (S, w, 2)])).flatten

lemma probesOf_length {k : Nat} (S : Finset (Fin k)) :
    (probesOf S).length = 3 ^ (S.card + 1) := by
  unfold probesOf
  rw [List.length_flatten, List.map_map]
  have hconst : ((wordsOn S).toList.map (List.length ∘ fun w => [(S, w, (0 : Fin 3)), (S, w, 1), (S, w, 2)])) =
      List.replicate (wordsOn S).toList.length 3 := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2; simp
  rw [hconst, List.sum_replicate, smul_eq_mul, Finset.length_toList, wordsOn_card, pow_succ]

lemma probesOf_nodup {k : Nat} (S : Finset (Fin k)) : (probesOf S).Nodup := by
  unfold probesOf
  rw [List.nodup_flatten]
  constructor
  · intro l hl
    simp only [List.mem_map] at hl
    rcases hl with ⟨w, _, rfl⟩
    simp
  · rw [List.pairwise_map]
    apply List.Pairwise.imp _ (Finset.nodup_toList (wordsOn S))
    intro w1 w2 hne q h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;>
      exact hne (congrArg (fun p => p.2.1) h)

lemma mem_probesOf_iff {k : Nat} (S : Finset (Fin k)) (q : Finset (Fin k) × (Fin k → Fin 3) × Fin 3) :
    q ∈ probesOf S ↔ q.1 = S ∧ q.2.1 ∈ wordsOn S := by
  unfold probesOf
  simp only [List.mem_flatten, List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨l, ⟨w, hw, rfl⟩, hq⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> exact ⟨rfl, hw⟩
  · rintro ⟨h1, h2⟩
    refine ⟨[(S, q.2.1, 0), (S, q.2.1, 1), (S, q.2.1, 2)], ⟨q.2.1, h2, rfl⟩, ?_⟩
    rcases q with ⟨q1, q21, q22⟩
    dsimp only at h1
    subst h1
    fin_cases q22 <;> simp

def pinF {k m : Nat} (A : Fin k → Fin m → Fin 3) (b : Fin m → Fin 3)
    (q : Finset (Fin k) × (Fin k → Fin 3) × Fin 3) : Nat :=
  (Finset.univ.filter (fun s : Fin m → Bool =>
    (∑ j : Fin m, if s j then b j else -b j) = q.2.2 ∧
    ∀ i ∈ q.1, (∑ j : Fin m, if s j then A i j else -A i j) = q.2.1 i)).card

lemma sum_probesOf_eq_signed_count {k m : Nat} (A : Fin k → Fin m → Fin 3) (b : Fin m → Fin 3)
    (u : Fin k → Fin 3) (α t : Fin 3) :
    let S := supp3 u
    let c : Fin m → Fin 3 := fun j => dot3 u (colOf A j) + α * b j
    (((probesOf S).filter (fun q => decide (dot3 u q.2.1 + α * q.2.2 = t))).map (pinF A b)).sum =
      (Finset.univ.filter (fun s : Fin m → Bool => signedSum c s = t)).card := by
  intro S c
  let F := (Finset.univ : Finset (Fin m → Bool)).filter (fun s => signedSum c s = t)
  let Qset : Finset (Finset (Fin k) × (Fin k → Fin 3) × Fin 3) :=
    ((probesOf S).filter (fun q => decide (dot3 u q.2.1 + α * q.2.2 = t))).toFinset
  have hnodup : ((probesOf S).filter (fun q => decide (dot3 u q.2.1 + α * q.2.2 = t))).Nodup :=
    List.Nodup.filter _ (probesOf_nodup S)
  have hlist_to_fin : (((probesOf S).filter (fun q => decide (dot3 u q.2.1 + α * q.2.2 = t))).map (pinF A b)).sum =
      Qset.sum (pinF A b) := by
    have haux : ∀ (l : List (Finset (Fin k) × (Fin k → Fin 3) × Fin 3)), l.Nodup →
        (l.map (pinF A b)).sum = l.toFinset.sum (pinF A b) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a l ih =>
        intro hnd
        rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
        simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
        rw [Finset.sum_insert (by simp [hnot]), ih hnd']
    exact haux _ hnodup
  rw [hlist_to_fin]
  let proj : (Fin m → Bool) → (Finset (Fin k) × (Fin k → Fin 3) × Fin 3) := fun s =>
    (S, fun i => if i ∈ S then ∑ j : Fin m, if s j then A i j else -A i j else 0,
     ∑ j : Fin m, if s j then b j else -b j)
  have hdot_proj : ∀ s : Fin m → Bool, dot3 u (proj s).2.1 + α * (proj s).2.2 = signedSum c s := by
    intro s
    unfold dot3 signedSum c colOf
    simp only [proj]
    have h1 : ∑ i : Fin k, u i * (if i ∈ S then ∑ j : Fin m, if s j then A i j else -A i j else 0) =
        ∑ i : Fin k, ∑ j : Fin m, u i * (if s j then A i j else -A i j) := by
      apply Finset.sum_congr rfl; intro i _
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte, Finset.mul_sum]
      · have hui : u i = 0 := by
          by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        simp [hui]
    rw [h1, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    cases s j <;> simp only [Bool.false_eq_true, ↓reduceIte, dot3, mul_neg, Finset.sum_neg_distrib, neg_add]
  have hmaps : ∀ s ∈ F, proj s ∈ Qset := by
    intro s hs
    have hsum := (Finset.mem_filter.mp hs).2
    simp only [Qset, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_probesOf_iff]
    refine ⟨⟨rfl, ?_⟩, ?_⟩
    · simp only [wordsOn, Finset.mem_filter, Finset.mem_univ, true_and, proj]
      intro i hi; simp [hi]
    · rw [hdot_proj s, hsum]
  have hfib := Finset.card_eq_sum_card_fiberwise (f := proj) (s := F) (t := Qset) hmaps
  rw [hfib]
  apply Finset.sum_congr rfl
  intro q hq
  simp only [Qset, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_probesOf_iff] at hq
  rcases hq with ⟨⟨hq1, hq2⟩, hqt⟩
  unfold pinF
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, F]
  constructor
  · rintro ⟨hs_b, hs_A⟩
    have hpeq : proj s = q := by
      rcases q with ⟨q1, q21, q22⟩
      dsimp only at hq1 hq2 hs_b hs_A
      subst hq1
      refine Prod.ext rfl (Prod.ext ?_ hs_b)
      funext i
      by_cases hi : i ∈ S
      · simp only [proj, hi, ↓reduceIte]; exact hs_A i hi
      · simp only [proj, hi, ↓reduceIte]; exact ((Finset.mem_filter.mp hq2).2 i hi).symm
    exact ⟨by rw [← hdot_proj s, hpeq, hqt], hpeq⟩
  · rintro ⟨_, hpeq⟩
    have hb : (proj s).2.2 = q.2.2 := congrArg (fun p => p.2.2) hpeq
    have hA : ∀ i ∈ q.1, (proj s).2.1 i = q.2.1 i := fun i hi => congrFun (congrArg (fun p => p.2.1) hpeq) i
    refine ⟨hb, fun i hi => ?_⟩
    have hiS : i ∈ S := hq1 ▸ hi
    have h := hA i hi
    simp only [proj, hiS, ↓reduceIte] at h
    exact h

lemma input_bitsVal_probe {k m : Nat} (A : Fin k → Fin m → Fin 3) (b : Fin m → Fin 3)
    (Q : List (Finset (Fin k) × (Fin k → Fin 3) × Fin 3)) (idx : Nat) (hidx : idx < Q.length) :
    let inp : List Bool :=
      (Q.map (fun q => List.ofFn (fun i : Fin (m + 1) => (pinF A b q).testBit i.val))).flatten ++ [false, true]
    let vec : List Nat := List.ofFn (fun i : Fin (m + 1) => idx * (m + 1) + i.val)
    bitsVal (vec.map (fun w => inp.getD w false)) = pinF A b (Q[idx]'hidx) := by
  intro inp vec
  have hpin_lt : pinF A b (Q[idx]'hidx) < 2 ^ (m + 1) := by
    have h1 : pinF A b (Q[idx]'hidx) ≤ (Finset.univ : Finset (Fin m → Bool)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by simp
    have h3 : 2 ^ m < 2 ^ (m + 1) := by rw [pow_succ']; have := Nat.two_pow_pos m; omega
    omega
  have hchunk_len : ∀ l ∈ Q.map (fun q => List.ofFn (fun i : Fin (m + 1) => (pinF A b q).testBit i.val)),
      l.length = m + 1 := by
    intro l hl
    rcases List.mem_map.mp hl with ⟨q, _, rfl⟩
    simp
  have hflat_len : (Q.map (fun q => List.ofFn (fun i : Fin (m + 1) => (pinF A b q).testBit i.val))).flatten.length =
      Q.length * (m + 1) := by
    rw [List.length_flatten]
    have h1 : (Q.map (fun q => List.ofFn (fun i : Fin (m + 1) => (pinF A b q).testBit i.val))).map List.length =
        List.replicate Q.length (m + 1) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2; simp
    rw [h1, List.sum_replicate, smul_eq_mul]
  have hget_bit : ∀ i : Fin (m + 1),
      inp.getD (idx * (m + 1) + i.val) false = (pinF A b (Q[idx]'hidx)).testBit i.val := by
    intro i
    have hpos_lt : idx * (m + 1) + i.val < Q.length * (m + 1) := by
      have hi := i.isLt
      have hmul : (idx + 1) * (m + 1) ≤ Q.length * (m + 1) := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    simp only [inp, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [hflat_len]; exact hpos_lt)]
    have hflat_get : ∀ (L : List (Finset (Fin k) × (Fin k → Fin 3) × Fin 3)) (j : Nat) (hj : j < L.length)
        (t : Fin (m + 1)),
        ((L.map (fun q => List.ofFn (fun r : Fin (m + 1) => (pinF A b q).testBit r.val))).flatten)[j * (m + 1) + t.val]? =
          some ((pinF A b (L[j]'hj)).testBit t.val) := by
      intro L
      induction L with
      | nil => intro j hj; simp at hj
      | cons q L ih =>
        intro j hj t
        simp only [List.map_cons, List.flatten_cons]
        cases j with
        | zero =>
          simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
          rw [List.getElem?_append_left (by simp only [List.length_ofFn]; exact t.isLt),
            List.getElem?_eq_getElem (by simp only [List.length_ofFn]; exact t.isLt), List.getElem_ofFn]
        | succ j =>
          have hj' : j < L.length := by simp at hj; omega
          have hge : (List.ofFn (fun r : Fin (m + 1) => (pinF A b q).testBit r.val)).length ≤ (j + 1) * (m + 1) + t.val := by
            simp; nlinarith
          rw [List.getElem?_append_right hge]
          have hsub : (j + 1) * (m + 1) + t.val - (List.ofFn (fun r : Fin (m + 1) => (pinF A b q).testBit r.val)).length =
              j * (m + 1) + t.val := by
            simp only [List.length_ofFn]; rw [Nat.succ_mul]; omega
          rw [hsub, ih j hj' t]
          rfl
    rw [hflat_get Q idx hidx i, Option.getD_some]
  have hmap : vec.map (fun w => inp.getD w false) =
      List.ofFn (fun i : Fin (m + 1) => (pinF A b (Q[idx]'hidx)).testBit i.val) := by
    simp only [vec, List.map_ofFn]
    congr 1; funext i; exact hget_bit i
  rw [hmap, bitsVal_ofFn_testBit, Nat.mod_eq_of_lt hpin_lt]

lemma inp_len_eq {k m : Nat} (A : Fin k → Fin m → Fin 3) (b : Fin m → Fin 3)
    (Q : List (Finset (Fin k) × (Fin k → Fin 3) × Fin 3)) :
    ((Q.map (fun q => List.ofFn (fun i : Fin (m + 1) => (pinF A b q).testBit i.val))).flatten ++ [false, true]).length =
      Q.length * (m + 1) + 2 := by
  have hflat : (Q.map (fun q => List.ofFn (fun i : Fin (m + 1) => (pinF A b q).testBit i.val))).flatten.length =
      Q.length * (m + 1) := by
    rw [List.length_flatten]
    have h1 : (Q.map (fun q => List.ofFn (fun i : Fin (m + 1) => (pinF A b q).testBit i.val))).map List.length =
        List.replicate Q.length (m + 1) := by apply List.ext_getElem <;> simp
    rw [h1, List.sum_replicate, smul_eq_mul]
  simp only [List.length_append, hflat, List.length_cons, List.length_nil]

lemma inp_evalW_w0 {k m : Nat} (A : Fin k → Fin m → Fin 3) (b : Fin m → Fin 3)
    (Q : List (Finset (Fin k) × (Fin k → Fin 3) × Fin 3)) (gs : List Gate) :
    evalW gs ((Q.map (fun q => List.ofFn (fun i : Fin (m + 1) => (pinF A b q).testBit i.val))).flatten ++ [false, true])
      (Q.length * (m + 1)) = false := by
  have hflat : (Q.map (fun q => List.ofFn (fun i : Fin (m + 1) => (pinF A b q).testBit i.val))).flatten.length =
      Q.length * (m + 1) := by
    rw [List.length_flatten]
    have h1 : (Q.map (fun q => List.ofFn (fun i : Fin (m + 1) => (pinF A b q).testBit i.val))).map List.length =
        List.replicate Q.length (m + 1) := by apply List.ext_getElem <;> simp
    rw [h1, List.sum_replicate, smul_eq_mul]
  rw [evalW_input (Q.length * (m + 1) + 2) gs _ (inp_len_eq A b Q) (by omega)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hflat.le, hflat, Nat.sub_self]
  rfl

lemma inp_evalW_w1 {k m : Nat} (A : Fin k → Fin m → Fin 3) (b : Fin m → Fin 3)
    (Q : List (Finset (Fin k) × (Fin k → Fin 3) × Fin 3)) (gs : List Gate) :
    evalW gs ((Q.map (fun q => List.ofFn (fun i : Fin (m + 1) => (pinF A b q).testBit i.val))).flatten ++ [false, true])
      (Q.length * (m + 1) + 1) = true := by
  have hflat : (Q.map (fun q => List.ofFn (fun i : Fin (m + 1) => (pinF A b q).testBit i.val))).flatten.length =
      Q.length * (m + 1) := by
    rw [List.length_flatten]
    have h1 : (Q.map (fun q => List.ofFn (fun i : Fin (m + 1) => (pinF A b q).testBit i.val))).map List.length =
        List.replicate Q.length (m + 1) := by apply List.ext_getElem <;> simp
    rw [h1, List.sum_replicate, smul_eq_mul]
  rw [evalW_input (Q.length * (m + 1) + 2) gs _ (inp_len_eq A b Q) (by omega)]
  have hge : (Q.map (fun q => List.ofFn (fun i : Fin (m + 1) => (pinF A b q).testBit i.val))).flatten.length ≤ Q.length * (m + 1) + 1 := by
    rw [hflat]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hflat, Nat.add_sub_cancel_left]
  rfl

lemma list_finRange_filter_map_sum {α : Type*} (L : List α) (f : α → Bool) (g : α → Nat) :
    (((List.finRange L.length).filter (fun p => f (L[p]))).map (fun p => g (L[p]))).sum =
      ((L.filter f).map g).sum := by
  have hmap_fr : (List.finRange L.length).map (fun p => L[p]) = L := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2; simp
  have hflt : ((List.finRange L.length).filter (fun p => f (L[p]))).map (fun p => L[p]) =
      L.filter f := by
    have h : L.filter f = ((List.finRange L.length).filter (fun p => f (L[p]))).map (fun p => L[p]) := by
      conv_lhs => rw [← hmap_fr]
      rw [List.filter_map]
      rfl
    exact h.symm
  rw [← hflt, List.map_map]
  rfl

def buildChunkZ (N : Nat) (gs : List Gate) (w0 w1 : Nat) (m : Nat) (off : Nat)
    (u : Fin k → Fin 3) (α : Fin 3) : List Gate × List Nat :=
  let ps := probesOf (supp3 u)
  let L0 := m + 3
  let padVec := fun (pos : Nat) =>
    List.ofFn (fun i : Fin (m + 1) => (off + pos) * (m + 1) + i.val) ++ [w0, w0]
  let idx0 := (List.finRange ps.length).filter (fun p => decide (dot3 u (ps[p]).2.1 + α * (ps[p]).2.2 = 0))
  let idx1 := (List.finRange ps.length).filter (fun p => decide (dot3 u (ps[p]).2.1 + α * (ps[p]).2.2 = 1))
  let r0 := cbSumVecs N gs w0 L0 (idx0.map (fun p => padVec p.val))
  let r1 := cbSumVecs N r0.1 w0 L0 (idx1.map (fun p => padVec p.val))
  cbAbsDiff N r1.1 w0 w1 r0.2 r1.2

lemma buildChunkZ_spec {k m : Nat} (A : Fin k → Fin m → Fin 3)
    (Q : List (Finset (Fin k) × (Fin k → Fin 3) × Fin 3))
    (off : Nat) (u : Fin k → Fin 3) (α : Fin 3)
    (hslice_le : off + (probesOf (supp3 u)).length ≤ Q.length)
    (hslice_eq : ∀ (pos : Nat) (hp : pos < (probesOf (supp3 u)).length),
        Q[off + pos]'(by omega) = (probesOf (supp3 u))[pos]'hp)
    (gs : List Gate) (hv : ValidCB (Q.length * (m + 1) + 2) gs) :
    let N := Q.length * (m + 1) + 2
    let w0 := Q.length * (m + 1)
    let w1 := Q.length * (m + 1) + 1
    let r := buildChunkZ N gs w0 w1 m off u α
    Extends N gs r.1 ∧
    r.1.length ≤ gs.length + (22 * (probesOf (supp3 u)).length + 28) * (m + 3) ∧
    r.2.length = m + 3 ∧ (∀ w ∈ r.2, w < N + r.1.length) ∧
    ∀ (b : Fin m → Fin 3),
      let inp : List Bool :=
        (Q.map (fun q => List.ofFn (fun i : Fin (m + 1) => (pinF A b q).testBit i.val))).flatten ++ [false, true]
      ∀ t : Fin (m + 1), evalW r.1 inp (r.2.getD t.val w0) = decide (zCount A b u α = t.val) := by
  intro N w0 w1
  dsimp only [buildChunkZ]
  set ps := probesOf (supp3 u)
  set L0 := m + 3
  let padVec : Nat → List Nat := fun pos =>
    List.ofFn (fun i : Fin (m + 1) => (off + pos) * (m + 1) + i.val) ++ [w0, w0]
  let idx0 := (List.finRange ps.length).filter (fun p => decide (dot3 u (ps[p]).2.1 + α * (ps[p]).2.2 = 0))
  let idx1 := (List.finRange ps.length).filter (fun p => decide (dot3 u (ps[p]).2.1 + α * (ps[p]).2.2 = 1))
  have hw0 : w0 < N + gs.length := by dsimp only [w0, N]; omega
  have hw1 : w1 < N + gs.length := by dsimp only [w1, N]; omega
  have hpad_spec : ∀ pos < ps.length, (padVec pos).length = L0 ∧ ∀ w ∈ padVec pos, w < N := by
    intro pos hpos
    refine ⟨by simp [padVec, L0], fun w hw => ?_⟩
    simp only [padVec, List.mem_append, List.mem_ofFn, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨i, rfl⟩ | rfl | rfl
    · have hi := i.isLt
      have hle : (off + pos + 1) * (m + 1) ≤ Q.length * (m + 1) := Nat.mul_le_mul_right _ (by omega)
      dsimp only [N]; nlinarith
    · dsimp only [w0, N]; omega
    · dsimp only [w0, N]; omega
  rcases cbSumVecs_spec N gs hv (w0 := w0) hw0 L0 (idx0.map (fun p => padVec p.val))
    (fun v hv' => by
      rcases List.mem_map.mp hv' with ⟨p, _, rfl⟩
      exact ⟨(hpad_spec p.val p.isLt).1, fun w hw => lt_of_lt_of_le ((hpad_spec p.val p.isLt).2 w hw) (Nat.le_add_right _ _)⟩) with
    ⟨e0, l0, len0, wb0, ev0⟩
  set r0 := cbSumVecs N gs w0 L0 (idx0.map (fun p => padVec p.val))
  rcases cbSumVecs_spec N r0.1 e0.1 (w0 := w0) (by have := e0.2.1; omega) L0 (idx1.map (fun p => padVec p.val))
    (fun v hv' => by
      rcases List.mem_map.mp hv' with ⟨p, _, rfl⟩
      exact ⟨(hpad_spec p.val p.isLt).1, fun w hw => lt_of_lt_of_le ((hpad_spec p.val p.isLt).2 w hw) (Nat.le_add_right _ _)⟩) with
    ⟨e1, l1, len1, wb1, ev1⟩
  set r1 := cbSumVecs N r0.1 w0 L0 (idx1.map (fun p => padVec p.val))
  rcases cbAbsDiff_spec N r1.1 e1.1 (w0 := w0) (w1 := w1) (by have := e0.2.1; have := e1.2.1; omega)
    (by have := e0.2.1; have := e1.2.1; omega) r0.2 r1.2 (by omega) (by omega)
    (fun w hw => by have := wb0 w hw; have := e1.2.1; omega) wb1 with ⟨e2, l2, len2, wb2, ev2⟩
  set r2 := cbAbsDiff N r1.1 w0 w1 r0.2 r1.2
  have hidx0_le : idx0.length ≤ ps.length := by
    have := List.length_filter_le (fun p : Fin ps.length => decide (dot3 u (ps[p]).2.1 + α * (ps[p]).2.2 = 0)) (List.finRange ps.length)
    simpa [idx0] using this
  have hidx1_le : idx1.length ≤ ps.length := by
    have := List.length_filter_le (fun p : Fin ps.length => decide (dot3 u (ps[p]).2.1 + α * (ps[p]).2.2 = 1)) (List.finRange ps.length)
    simpa [idx1] using this
  refine ⟨e0.trans (e1.trans e2), ?_, by omega, wb2, fun b => ?_⟩
  · simp only [List.length_map] at l0 l1
    rw [len0] at l2
    change r2.1.length ≤ gs.length + (22 * ps.length + 28) * (m + 3)
    have h1 := Nat.mul_le_mul_left (11 * L0) hidx0_le
    have h2 := Nat.mul_le_mul_left (11 * L0) hidx1_le
    have hring : 11 * L0 * ps.length + 11 * L0 * ps.length + 28 * L0 = (22 * ps.length + 28) * (m + 3) := by
      dsimp only [L0]; ring
    omega
  · intro t
    set inp : List Bool :=
      (Q.map (fun q => List.ofFn (fun i : Fin (m + 1) => (pinF A b q).testBit i.val))).flatten ++ [false, true]
    have hinp_len : inp.length = N := inp_len_eq A b Q
    have hpad_val : ∀ (gs' : List Gate) (pos : Nat) (hp : pos < ps.length),
        bitsVal ((padVec pos).map (evalW gs' inp)) = pinF A b (ps[pos]'hp) := by
      intro gs' pos hp
      have hmap : (padVec pos).map (evalW gs' inp) =
          (List.ofFn (fun i : Fin (m + 1) => (off + pos) * (m + 1) + i.val)).map (fun w => inp.getD w false) ++ [false, false] := by
        simp only [padVec, List.map_append, List.map_cons, List.map_nil]
        congr 1
        · apply List.map_congr_left
          intro w hw
          have hlt : w < N := (hpad_spec pos hp).2 w (List.mem_append_left _ hw)
          exact evalW_input N gs' inp hinp_len hlt
        · rw [inp_evalW_w0 A b Q gs']
      rw [hmap, bitsVal_append]
      have h00 : bitsVal [false, false] = 0 := rfl
      rw [h00, mul_zero, Nat.add_zero]
      have hbv := input_bitsVal_probe A b Q (off + pos) (by omega)
      rw [hslice_eq pos hp] at hbv
      exact hbv
    have hsum_idx : ∀ (gs' : List Gate) (target : Fin 3),
        let idxL := (List.finRange ps.length).filter (fun p => decide (dot3 u (ps[p]).2.1 + α * (ps[p]).2.2 = target))
        ((idxL.map (fun p => padVec p.val)).map (fun v => bitsVal (v.map (evalW gs' inp)))).sum =
          ((ps.filter (fun q => decide (dot3 u q.2.1 + α * q.2.2 = target))).map (pinF A b)).sum := by
      intro gs' target idxL
      dsimp only [idxL]
      rw [List.map_map]
      have heq : ((List.finRange ps.length).filter (fun p => decide (dot3 u (ps[p]).2.1 + α * (ps[p]).2.2 = target))).map
          ((fun v => bitsVal (v.map (evalW gs' inp))) ∘ fun p => padVec p.val) =
          ((List.finRange ps.length).filter (fun p => decide (dot3 u (ps[p]).2.1 + α * (ps[p]).2.2 = target))).map
          (fun p => pinF A b (ps[p])) := by
        apply List.map_congr_left
        intro p _
        exact hpad_val gs' p.val p.isLt
      rw [heq]
      exact list_finRange_filter_map_sum ps (fun q => decide (dot3 u q.2.1 + α * q.2.2 = target)) (pinF A b)
    let c : Fin m → Fin 3 := fun j => dot3 u (colOf A j) + α * b j
    let N0 := (Finset.univ.filter (fun s : Fin m → Bool => signedSum c s = 0)).card
    let N1 := (Finset.univ.filter (fun s : Fin m → Bool => signedSum c s = 1)).card
    have hN0_le : N0 ≤ 2 ^ m := by
      calc N0 ≤ (Finset.univ : Finset (Fin m → Bool)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ m := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hN1_le : N1 ≤ 2 ^ m := by
      calc N1 ≤ (Finset.univ : Finset (Fin m → Bool)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ m := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hpow_lt : 2 ^ m < 2 ^ L0 := Nat.pow_lt_pow_right (show 1 < 2 by omega) (show m < L0 by dsimp only [L0]; omega)
    have hpow_half : 2 ^ m < 2 ^ (L0 - 1) := Nat.pow_lt_pow_right (show 1 < 2 by omega) (show m < L0 - 1 by dsimp only [L0]; omega)
    have hr0_val : bitsVal (r0.2.map (evalW r1.1 inp)) = N0 := by
      have hsame : r0.2.map (evalW r1.1 inp) = r0.2.map (evalW r0.1 inp) :=
        List.map_congr_left (fun w hw => e1.2.2 inp hinp_len w (wb0 w hw))
      rw [hsame, ev0 inp hinp_len (inp_evalW_w0 A b Q gs), hsum_idx gs 0, sum_probesOf_eq_signed_count A b u α 0]
      exact Nat.mod_eq_of_lt (lt_of_le_of_lt hN0_le hpow_lt)
    have hr1_val : bitsVal (r1.2.map (evalW r1.1 inp)) = N1 := by
      rw [ev1 inp hinp_len (inp_evalW_w0 A b Q r0.1), hsum_idx r0.1 1, sum_probesOf_eq_signed_count A b u α 1]
      exact Nat.mod_eq_of_lt (lt_of_le_of_lt hN1_le hpow_lt)
    have habs_lt : |((bitsVal (r0.2.map (evalW r1.1 inp)) : Int) - (bitsVal (r1.2.map (evalW r1.1 inp)) : Int))| <
        (2 ^ (r0.2.length - 1) : Int) := by
      rw [hr0_val, hr1_val, len0]
      have h1 : (N0 : Int) ≤ (2 ^ m : Int) := by exact_mod_cast hN0_le
      have h2 : (N1 : Int) ≤ (2 ^ m : Int) := by exact_mod_cast hN1_le
      have h3 : (2 ^ m : Int) < (2 ^ (L0 - 1) : Int) := by exact_mod_cast hpow_half
      rw [abs_lt]; omega
    have hr2_val := ev2 inp hinp_len (inp_evalW_w0 A b Q r1.1) (inp_evalW_w1 A b Q r1.1) habs_lt
    rw [hr0_val, hr1_val, signed_sum_natAbs c] at hr2_val
    have ht_lt : t.val < (r2.2.map (evalW r2.1 inp)).length := by
      simp only [List.length_map, len2, len0]; have := t.isLt; dsimp only [L0]; omega
    have htb := bitsVal_testBit_of_lt ht_lt
    rw [hr2_val, Nat.testBit_two_pow] at htb
    have ht_lt' : t.val < r2.2.length := by have := t.isLt; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_lt', Option.getD_some]
    rw [← List.getElem_map (f := evalW r2.1 inp) (h := ht_lt), ← htb]
    rfl

def buildAllZ {k : Nat} (N : Nat) (w0 w1 : Nat) (m : Nat) :
    List Gate → Nat → List (Fin k → Fin 3) → List Gate × List (List Nat × List Nat)
  | gs, _, [] => (gs, [])
  | gs, off, u :: us =>
    let r1 := buildChunkZ N gs w0 w1 m off u 1
    let r2 := buildChunkZ N r1.1 w0 w1 m off u 2
    let r3 := buildAllZ N w0 w1 m r2.1 (off + (probesOf (supp3 u)).length) us
    (r3.1, (r1.2, r2.2) :: r3.2)

lemma buildAllZ_snd_length {k : Nat} (N w0 w1 m : Nat) :
    ∀ (us : List (Fin k → Fin 3)) (off : Nat) (gs : List Gate),
      (buildAllZ N w0 w1 m gs off us).2.length = us.length := by
  intro us
  induction us with
  | nil => intro _ _; rfl
  | cons u us ih => intro off gs; simp [buildAllZ, ih]

lemma buildAllZ_spec {k m : Nat} (A : Fin k → Fin m → Fin 3)
    (Q : List (Finset (Fin k) × (Fin k → Fin 3) × Fin 3)) (rB : Nat) :
    ∀ (us : List (Fin k → Fin 3)) (off : Nat) (gs : List Gate),
      ValidCB (Q.length * (m + 1) + 2) gs →
      (∀ u ∈ us, wt3 u < rB) →
      (hslice_le : off + (us.map (fun u => probesOf (supp3 u))).flatten.length ≤ Q.length) →
      (∀ (i : Nat) (hi : i < (us.map (fun u => probesOf (supp3 u))).flatten.length),
          Q[off + i]'(by omega) = ((us.map (fun u => probesOf (supp3 u))).flatten)[i]'hi) →
      let N := Q.length * (m + 1) + 2
      let w0 := Q.length * (m + 1)
      let w1 := Q.length * (m + 1) + 1
      let res := buildAllZ N w0 w1 m gs off us
      Extends N gs res.1 ∧
      res.1.length ≤ gs.length + us.length * (44 * 3 ^ rB + 56) * (m + 3) ∧
      res.2.length = us.length ∧
      (∀ p ∈ res.2, (∀ w ∈ p.1, w < N + res.1.length) ∧ (∀ w ∈ p.2, w < N + res.1.length)) ∧
      ∀ (b : Fin m → Fin 3),
        let inp : List Bool :=
          (Q.map (fun q => List.ofFn (fun i : Fin (m + 1) => (pinF A b q).testBit i.val))).flatten ++ [false, true]
        ∀ (j : Fin us.length) (t : Fin (m + 1)),
          evalW res.1 inp ((res.2[j]'(by rw [buildAllZ_snd_length]; exact j.isLt)).1.getD t.val w0) = decide (zCount A b (us[j]) 1 = t.val) ∧
          evalW res.1 inp ((res.2[j]'(by rw [buildAllZ_snd_length]; exact j.isLt)).2.getD t.val w0) = decide (zCount A b (us[j]) 2 = t.val) := by
  intro us
  induction us with
  | nil =>
    intro off gs hv _ _ _
    exact ⟨Extends.refl hv, by simp [buildAllZ], by simp [buildAllZ], by simp [buildAllZ],
      fun _ j => j.elim0⟩
  | cons u us ih =>
    intro off gs hv hwt hslice_le hslice_eq N w0 w1
    have hps_le : (probesOf (supp3 u)).length ≤ 3 ^ rB := by
      rw [probesOf_length]
      exact Nat.pow_le_pow_right (by omega) (hwt u (by simp))
    have hslice_u_le : off + (probesOf (supp3 u)).length ≤ Q.length := by
      simp only [List.map_cons, List.flatten_cons, List.length_append] at hslice_le; omega
    have hslice_u_eq : ∀ (pos : Nat) (hp : pos < (probesOf (supp3 u)).length),
        Q[off + pos]'(by omega) = (probesOf (supp3 u))[pos]'hp := by
      intro pos hp
      have hp' : pos < ((u :: us).map (fun u => probesOf (supp3 u))).flatten.length := by
        simp only [List.map_cons, List.flatten_cons, List.length_append]; omega
      have h2 := hslice_eq pos hp'
      rw [h2]
      simp only [List.map_cons, List.flatten_cons, List.getElem_append_left hp]
    have hslice_us_le : off + (probesOf (supp3 u)).length + (us.map (fun u => probesOf (supp3 u))).flatten.length ≤ Q.length := by
      simp only [List.map_cons, List.flatten_cons, List.length_append] at hslice_le; omega
    have hslice_us_eq : ∀ (i : Nat) (hi : i < (us.map (fun u => probesOf (supp3 u))).flatten.length),
        Q[off + (probesOf (supp3 u)).length + i]'(by omega) = ((us.map (fun u => probesOf (supp3 u))).flatten)[i]'hi := by
      intro i hi
      have hi' : (probesOf (supp3 u)).length + i < ((u :: us).map (fun u => probesOf (supp3 u))).flatten.length := by
        simp only [List.map_cons, List.flatten_cons, List.length_append]; omega
      have h2 := hslice_eq ((probesOf (supp3 u)).length + i) hi'
      have hidx_eq : off + ((probesOf (supp3 u)).length + i) = off + (probesOf (supp3 u)).length + i := by omega
      simp only [List.map_cons, List.flatten_cons, List.getElem_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left] at h2
      simpa [hidx_eq] using h2
    rcases buildChunkZ_spec A Q off u 1 hslice_u_le hslice_u_eq gs hv with ⟨e1, l1, len1, wb1, ev1⟩
    set r1 := buildChunkZ N gs w0 w1 m off u 1
    rcases buildChunkZ_spec A Q off u 2 hslice_u_le hslice_u_eq r1.1 e1.1 with ⟨e2, l2, len2, wb2, ev2⟩
    set r2 := buildChunkZ N r1.1 w0 w1 m off u 2
    rcases ih (off + (probesOf (supp3 u)).length) r2.1 e2.1
      (fun u' hu' => hwt u' (List.mem_cons_of_mem _ hu')) hslice_us_le hslice_us_eq with ⟨e3, l3, len3, wb3, ev3⟩
    set r3 := buildAllZ N w0 w1 m r2.1 (off + (probesOf (supp3 u)).length) us
    have hres_eq : buildAllZ N w0 w1 m gs off (u :: us) = (r3.1, (r1.2, r2.2) :: r3.2) := rfl
    change Extends N gs (buildAllZ N w0 w1 m gs off (u :: us)).1 ∧
      (buildAllZ N w0 w1 m gs off (u :: us)).1.length ≤ gs.length + (u :: us).length * (44 * 3 ^ rB + 56) * (m + 3) ∧
      (buildAllZ N w0 w1 m gs off (u :: us)).2.length = (u :: us).length ∧
      (∀ p ∈ (buildAllZ N w0 w1 m gs off (u :: us)).2,
        (∀ w ∈ p.1, w < N + (buildAllZ N w0 w1 m gs off (u :: us)).1.length) ∧
        (∀ w ∈ p.2, w < N + (buildAllZ N w0 w1 m gs off (u :: us)).1.length)) ∧
      ∀ (b : Fin m → Fin 3),
        let inp : List Bool :=
          (Q.map (fun q => List.ofFn (fun i : Fin (m + 1) => (pinF A b q).testBit i.val))).flatten ++ [false, true]
        ∀ (j : Fin (u :: us).length) (t : Fin (m + 1)),
          evalW (buildAllZ N w0 w1 m gs off (u :: us)).1 inp
            (((buildAllZ N w0 w1 m gs off (u :: us)).2[j]'(by rw [buildAllZ_snd_length]; exact j.isLt)).1.getD t.val w0) =
            decide (zCount A b ((u :: us)[j]) 1 = t.val) ∧
          evalW (buildAllZ N w0 w1 m gs off (u :: us)).1 inp
            (((buildAllZ N w0 w1 m gs off (u :: us)).2[j]'(by rw [buildAllZ_snd_length]; exact j.isLt)).2.getD t.val w0) =
            decide (zCount A b ((u :: us)[j]) 2 = t.val)
    simp only [hres_eq]
    refine ⟨e1.trans (e2.trans e3), ?_, by simp [len3], ?_, fun b => ?_⟩
    · simp only [List.length_cons]
      have hps_mul : (22 * (probesOf (supp3 u)).length + 28) * (m + 3) ≤ (22 * 3 ^ rB + 28) * (m + 3) :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 22 hps_le) 28)
      have hring : (us.length + 1) * (44 * 3 ^ rB + 56) * (m + 3) =
          us.length * (44 * 3 ^ rB + 56) * (m + 3) + (22 * 3 ^ rB + 28) * (m + 3) + (22 * 3 ^ rB + 28) * (m + 3) := by ring
      omega
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact ⟨fun w hw => by have := wb1 w hw; have := e2.2.1; have := e3.2.1; omega,
               fun w hw => by have := wb2 w hw; have := e3.2.1; omega⟩
      · exact wb3 p hp'
    · intro j t
      set inp : List Bool :=
        (Q.map (fun q => List.ofFn (fun i : Fin (m + 1) => (pinF A b q).testBit i.val))).flatten ++ [false, true]
      have hflat_len : (Q.map (fun q => List.ofFn (fun i : Fin (m + 1) => (pinF A b q).testBit i.val))).flatten.length =
          Q.length * (m + 1) := by
        rw [List.length_flatten]
        have h1 : (Q.map (fun q => List.ofFn (fun i : Fin (m + 1) => (pinF A b q).testBit i.val))).map List.length =
            List.replicate Q.length (m + 1) := by
          apply List.ext_getElem <;> simp
        rw [h1, List.sum_replicate, smul_eq_mul]
      have hinp_len : inp.length = N := by
        simp only [inp, List.length_append, hflat_len, List.length_cons, List.length_nil, N]
      rcases j with ⟨j, hj⟩
      cases j with
      | zero =>
        simp only [Fin.getElem_fin, List.getElem_cons_zero]
        have ht1 : r1.2.getD t.val w0 < N + r1.1.length :=
          list_getD_lt wb1 (by dsimp only [w0, N]; omega)
        have ht2 : r2.2.getD t.val w0 < N + r2.1.length :=
          list_getD_lt wb2 (by dsimp only [w0, N]; omega)
        exact ⟨by rw [(e2.trans e3).2.2 inp hinp_len _ ht1]; exact ev1 b t,
               by rw [e3.2.2 inp hinp_len _ ht2]; exact ev2 b t⟩
      | succ j =>
        have hj' : j < us.length := by simp at hj; omega
        exact ev3 b ⟨j, hj'⟩ t

def buildOneHotD (N : Nat) (gs : List Gate) (w0 w1 : Nat) (m L1 : Nat)
    (zPairs : List (List Nat × List Nat)) (det1 : Int) (adjRow : List Int) :
    List Gate × List Nat :=
  let termVecs1 := (List.finRange zPairs.length).foldl
    (fun (st : List Gate × List (List Nat)) (l : Fin zPairs.length) =>
      let coeff := adjRow.getD l.val 0
      let zp := zPairs[l]
      let sels2 := (List.finRange (m + 1)).map (fun t => (zp.2.getD t.val w0, encMod L1 (coeff * (t.val : Int))))
      let rA := cbOneHot N st.1 w0 L1 sels2
      let sels1 := (List.finRange (m + 1)).map (fun t => (zp.1.getD t.val w0, encMod L1 (-coeff * (t.val : Int))))
      let rB := cbOneHot N rA.1 w0 L1 sels1
      (rB.1, st.2 ++ [rA.2, rB.2]))
    (gs, [])
  let rSum := cbSumVecs N termVecs1.1 w0 L1 termVecs1.2
  (List.finRange (2 * m + 1)).foldl
    (fun (st : List Gate × List Nat) (c : Fin (2 * m + 1)) =>
      let target := encMod L1 (det1 * ((c.val : Int) - (m : Int)))
      let rEq := cbEqConstAux N st.1 w1 rSum.2 target
      (rEq.1, st.2 ++ [rEq.2]))
    (rSum.1, [])

lemma buildOneHotD_spec {k m t1 : Nat} (A : Fin k → Fin m → Fin 3)
    (u1 : Fin t1 → (Fin k → Fin 3))
    (N : Nat) (gs : List Gate) (hv : ValidCB N gs) {w0 w1 : Nat}
    (hw0 : w0 < N + gs.length) (hw1 : w1 < N + gs.length)
    (L1 : Nat) (hL1 : 1 ≤ L1)
    (zPairs : List (List Nat × List Nat)) (hzLen : zPairs.length = t1)
    (hzW : ∀ p ∈ zPairs, (∀ w ∈ p.1, w < N + gs.length) ∧ (∀ w ∈ p.2, w < N + gs.length))
    (det1 : Int) (hdet1 : det1 ≠ 0) (adjRow : List Int) (hadjLen : adjRow.length = t1)
    (dVal : (Fin m → Fin 3) → Int)
    (hdRange : ∀ b, |dVal b| ≤ (m : Int))
    (hdEq : ∀ b, (∑ l : Fin t1, (adjRow[l.val]'(by omega)) * ((zCount A b (u1 l) 2 : Int) - (zCount A b (u1 l) 1 : Int))) = det1 * dVal b)
    (hbound : ∀ b, |det1 * dVal b| < (2 ^ (L1 - 1) : Int))
    (hboundC : ∀ c : Fin (2 * m + 1), |det1 * ((c.val : Int) - (m : Int))| < (2 ^ (L1 - 1) : Int)) :
    let res := buildOneHotD N gs w0 w1 m L1 zPairs det1 adjRow
    Extends N gs res.1 ∧
    res.1.length ≤ gs.length + 2 * t1 * L1 * (m + 1) + 22 * L1 * t1 + 2 * L1 * (2 * m + 1) ∧
    res.2.length = 2 * m + 1 ∧ (∀ w ∈ res.2, w < N + res.1.length) ∧
    ∀ (b : Fin m → Fin 3) (x : List Bool), x.length = N →
      evalW gs x w0 = false → evalW gs x w1 = true →
      (∀ (l : Fin t1) (t : Fin (m + 1)),
        evalW gs x ((zPairs[l.val]'(by omega)).1.getD t.val w0) = decide (zCount A b (u1 l) 1 = t.val) ∧
        evalW gs x ((zPairs[l.val]'(by omega)).2.getD t.val w0) = decide (zCount A b (u1 l) 2 = t.val)) →
      ∀ c : Fin (2 * m + 1),
        evalW res.1 x (res.2.getD c.val w0) = decide (((c.val : Int) - (m : Int)) = dVal b) := by
  dsimp only [buildOneHotD]
  let step1 : List Gate × List (List Nat) → Fin zPairs.length → List Gate × List (List Nat) :=
    fun st l =>
      let coeff := adjRow.getD l.val 0
      let zp := zPairs[l]
      let sels2 := (List.finRange (m + 1)).map (fun t => (zp.2.getD t.val w0, encMod L1 (coeff * (t.val : Int))))
      let rA := cbOneHot N st.1 w0 L1 sels2
      let sels1 := (List.finRange (m + 1)).map (fun t => (zp.1.getD t.val w0, encMod L1 (-coeff * (t.val : Int))))
      let rB := cbOneHot N rA.1 w0 L1 sels1
      (rB.1, st.2 ++ [rA.2, rB.2])
  have hfold1 : ∀ (ls : List (Fin zPairs.length)) (gs0 : List Gate) (acc : List (List Nat)),
      ValidCB N gs0 → Extends N gs gs0 →
      (∀ v ∈ acc, v.length = L1 ∧ ∀ w ∈ v, w < N + gs0.length) →
      Extends N gs0 (ls.foldl step1 (gs0, acc)).1 ∧
      (ls.foldl step1 (gs0, acc)).1.length ≤ gs0.length + 2 * ls.length * L1 * (m + 1) ∧
      (ls.foldl step1 (gs0, acc)).2.length = acc.length + 2 * ls.length ∧
      (∀ v ∈ (ls.foldl step1 (gs0, acc)).2, v.length = L1 ∧ ∀ w ∈ v, w < N + (ls.foldl step1 (gs0, acc)).1.length) ∧
      ∀ (b : Fin m → Fin 3) (x : List Bool), x.length = N →
        evalW gs x w0 = false →
        (∀ (l : Fin t1) (t : Fin (m + 1)),
          evalW gs x ((zPairs[l.val]'(by omega)).1.getD t.val w0) = decide (zCount A b (u1 l) 1 = t.val) ∧
          evalW gs x ((zPairs[l.val]'(by omega)).2.getD t.val w0) = decide (zCount A b (u1 l) 2 = t.val)) →
        ((ls.foldl step1 (gs0, acc)).2.map (fun v => bitsVal (v.map (evalW (ls.foldl step1 (gs0, acc)).1 x)))).sum % 2 ^ L1 =
          ((acc.map (fun v => bitsVal (v.map (evalW gs0 x)))).sum +
            (ls.map (fun l =>
              encMod L1 (adjRow.getD l.val 0 * (zCount A b (u1 ⟨l.val, by omega⟩) 2 : Int)) +
              encMod L1 (-(adjRow.getD l.val 0) * (zCount A b (u1 ⟨l.val, by omega⟩) 1 : Int)))).sum) % 2 ^ L1 := by
    intro ls
    induction ls with
    | nil =>
      intro gs0 acc hv0 _ _
      refine ⟨Extends.refl hv0, by simp, by simp, ‹_›, fun _ _ _ _ _ => by simp⟩
    | cons l ls ih =>
      intro gs0 acc hv0 he0 hacc
      set coeff := adjRow.getD l.val 0
      set zp := zPairs[l]
      set sels2 := (List.finRange (m + 1)).map (fun t => (zp.2.getD t.val w0, encMod L1 (coeff * (t.val : Int))))
      set sels1 := (List.finRange (m + 1)).map (fun t => (zp.1.getD t.val w0, encMod L1 (-coeff * (t.val : Int))))
      have hs2_lt : ∀ p ∈ sels2, p.1 < N + gs0.length := by
        intro p hp
        simp only [sels2, List.mem_map] at hp
        rcases hp with ⟨t, _, rfl⟩
        exact list_getD_lt (fun w hw => by have := (hzW zp (List.getElem_mem l.isLt)).2 w hw; have := he0.2.1; omega)
          (by have := he0.2.1; omega)
      have hs1_lt : ∀ p ∈ sels1, p.1 < N + gs0.length := by
        intro p hp
        simp only [sels1, List.mem_map] at hp
        rcases hp with ⟨t, _, rfl⟩
        exact list_getD_lt (fun w hw => by have := (hzW zp (List.getElem_mem l.isLt)).1 w hw; have := he0.2.1; omega)
          (by have := he0.2.1; omega)
      rcases cbOneHot_spec N gs0 hv0 (w0 := w0) (by have := he0.2.1; omega) L1 sels2 hs2_lt with
        ⟨eA, lA, lenA, wbA, evA⟩
      set rA := cbOneHot N gs0 w0 L1 sels2
      rcases cbOneHot_spec N rA.1 eA.1 (w0 := w0) (by have := he0.2.1; have := eA.2.1; omega) L1 sels1
        (fun p hp => by have := hs1_lt p hp; have := eA.2.1; omega) with
        ⟨eB, lB, lenB, wbB, evB⟩
      set rB := cbOneHot N rA.1 w0 L1 sels1
      have hstep1 : step1 (gs0, acc) l = (rB.1, acc ++ [rA.2, rB.2]) := rfl
      rw [List.foldl_cons, hstep1]
      have hacc' : ∀ v ∈ acc ++ [rA.2, rB.2], v.length = L1 ∧ ∀ w ∈ v, w < N + rB.1.length := by
        intro v hv'
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv'
        rcases hv' with h1 | rfl | rfl
        · exact ⟨(hacc v h1).1, fun w hw => by have := (hacc v h1).2 w hw; have := eA.2.1; have := eB.2.1; omega⟩
        · exact ⟨lenA, fun w hw => by have := wbA w hw; have := eB.2.1; omega⟩
        · exact ⟨lenB, wbB⟩
      rcases ih rB.1 (acc ++ [rA.2, rB.2]) eB.1 (he0.trans (eA.trans eB)) hacc' with
        ⟨eRest, lRest, lenRest, wbRest, evRest⟩
      have hs2_len : sels2.length = m + 1 := by simp [sels2]
      have hs1_len : sels1.length = m + 1 := by simp [sels1]
      refine ⟨(eA.trans eB).trans eRest, ?_, by simp only [List.length_append, List.length_cons, List.length_nil] at lenRest ⊢; omega, wbRest, fun b x hx hew0 hzEv => ?_⟩
      · rw [hs2_len] at lA; rw [hs1_len] at lB; simp only [List.length_cons]
        have hring : 2 * (ls.length + 1) * L1 * (m + 1) = 2 * ls.length * L1 * (m + 1) + L1 * (m + 1) + L1 * (m + 1) := by ring
        omega
      · rw [evRest b x hx hew0 hzEv]
        have hew0_gs0 : evalW gs0 x w0 = false := (he0.2.2 x hx w0 hw0).trans hew0
        have hew0_rA : evalW rA.1 x w0 = false := ((he0.trans eA).2.2 x hx w0 hw0).trans hew0
        have hz2_lt : zCount A b (u1 ⟨l.val, by omega⟩) 2 < m + 1 := by
          have h1 : zCount A b (u1 ⟨l.val, by omega⟩) 2 ≤ m := by
            calc zCount A b _ 2 ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = m := by simp
          omega
        have hz1_lt : zCount A b (u1 ⟨l.val, by omega⟩) 1 < m + 1 := by
          have h1 : zCount A b (u1 ⟨l.val, by omega⟩) 1 ≤ m := by
            calc zCount A b _ 1 ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = m := by simp
          omega
        have hA_val : bitsVal (rA.2.map (evalW rB.1 x)) =
            encMod L1 (coeff * (zCount A b (u1 ⟨l.val, by omega⟩) 2 : Int)) := by
          have hsame : rA.2.map (evalW rB.1 x) = rA.2.map (evalW rA.1 x) :=
            List.map_congr_left (fun w hw => eB.2.2 x hx w (wbA w hw))
          rw [hsame]
          have hkey := evA x hx hew0_gs0 ⟨zCount A b (u1 ⟨l.val, by omega⟩) 2, by rw [hs2_len]; exact hz2_lt⟩ (by
            intro i
            have hi_lt : i.val < m + 1 := by rw [← hs2_len]; exact i.isLt
            have hget : (sels2[i]).1 = zp.2.getD i.val w0 := by simp [sels2]
            rw [hget, he0.2.2 x hx _ (list_getD_lt (hzW zp (List.getElem_mem l.isLt)).2 hw0)]
            have h := (hzEv ⟨l.val, by omega⟩ ⟨i.val, hi_lt⟩).2
            dsimp only [zp]
            simp only [Fin.getElem_fin] at h ⊢
            rw [h]
            apply decide_eq_decide.mpr
            simp [Fin.ext_iff, eq_comm])
          rw [hkey]
          have hget2 : (sels2[zCount A b (u1 ⟨l.val, by omega⟩) 2]'(by rw [hs2_len]; exact hz2_lt)).2 =
              encMod L1 (coeff * (zCount A b (u1 ⟨l.val, by omega⟩) 2 : Int)) := by simp [sels2]
          simp only [Fin.getElem_fin]
          rw [hget2, Nat.mod_eq_of_lt (encMod_lt L1 _)]
        have hB_val : bitsVal (rB.2.map (evalW rB.1 x)) =
            encMod L1 (-coeff * (zCount A b (u1 ⟨l.val, by omega⟩) 1 : Int)) := by
          have hkey := evB x hx hew0_rA ⟨zCount A b (u1 ⟨l.val, by omega⟩) 1, by rw [hs1_len]; exact hz1_lt⟩ (by
            intro i
            have hi_lt : i.val < m + 1 := by rw [← hs1_len]; exact i.isLt
            have hget : (sels1[i]).1 = zp.1.getD i.val w0 := by simp [sels1]
            rw [hget, (he0.trans eA).2.2 x hx _ (list_getD_lt (hzW zp (List.getElem_mem l.isLt)).1 hw0)]
            have h := (hzEv ⟨l.val, by omega⟩ ⟨i.val, hi_lt⟩).1
            dsimp only [zp]
            simp only [Fin.getElem_fin] at h ⊢
            rw [h]
            apply decide_eq_decide.mpr
            simp [Fin.ext_iff, eq_comm])
          rw [hkey]
          have hget1 : (sels1[zCount A b (u1 ⟨l.val, by omega⟩) 1]'(by rw [hs1_len]; exact hz1_lt)).2 =
              encMod L1 (-coeff * (zCount A b (u1 ⟨l.val, by omega⟩) 1 : Int)) := by simp [sels1]
          simp only [Fin.getElem_fin]
          rw [hget1, Nat.mod_eq_of_lt (encMod_lt L1 _)]
        have hacc_same : acc.map (fun v => bitsVal (v.map (evalW rB.1 x))) =
            acc.map (fun v => bitsVal (v.map (evalW gs0 x))) := by
          apply List.map_congr_left; intro v hv'; congr 1
          apply List.map_congr_left; intro w hw
          exact (eA.trans eB).2.2 x hx w ((hacc v hv').2 w hw)
        simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
          List.sum_nil, Nat.add_zero, hacc_same, hA_val, hB_val]
        congr 1; ring
  rcases hfold1 (List.finRange zPairs.length) gs [] hv (Extends.refl hv) (by simp) with
    ⟨e1, l1, len1, wb1, ev1⟩
  set st1 := (List.finRange zPairs.length).foldl step1 (gs, [])
  simp only [List.length_finRange, List.length_nil, Nat.zero_add, hzLen] at l1 len1
  rcases cbSumVecs_spec N st1.1 e1.1 (w0 := w0) (by have := e1.2.1; omega) L1 st1.2 wb1 with
    ⟨eSum, lSum, lenSum, wbSum, evSum⟩
  set rSum := cbSumVecs N st1.1 w0 L1 st1.2
  let step2 : List Gate × List Nat → Fin (2 * m + 1) → List Gate × List Nat :=
    fun st c =>
      let target := encMod L1 (det1 * ((c.val : Int) - (m : Int)))
      let rEq := cbEqConstAux N st.1 w1 rSum.2 target
      (rEq.1, st.2 ++ [rEq.2])
  have hfold2 : ∀ (cs : List (Fin (2 * m + 1))) (gs0 : List Gate) (acc : List Nat),
      ValidCB N gs0 → Extends N rSum.1 gs0 →
      (∀ w ∈ acc, w < N + gs0.length) →
      Extends N gs0 (cs.foldl step2 (gs0, acc)).1 ∧
      (cs.foldl step2 (gs0, acc)).1.length ≤ gs0.length + 2 * L1 * cs.length ∧
      (cs.foldl step2 (gs0, acc)).2.length = acc.length + cs.length ∧
      (∀ w ∈ (cs.foldl step2 (gs0, acc)).2, w < N + (cs.foldl step2 (gs0, acc)).1.length) ∧
      (∀ (x : List Bool), x.length = N → evalW rSum.1 x w1 = true →
        ∀ (i : Nat) (hi : i < cs.length),
          evalW (cs.foldl step2 (gs0, acc)).1 x ((cs.foldl step2 (gs0, acc)).2.getD (acc.length + i) w0) =
            decide (bitsVal (rSum.2.map (evalW rSum.1 x)) =
              encMod L1 (det1 * (((cs[i]'hi).val : Int) - (m : Int))))) := by
    intro cs
    induction cs with
    | nil =>
      intro gs0 acc hv0 _ hacc
      exact ⟨Extends.refl hv0, by simp, by simp, hacc, fun _ _ _ _ hi => by simp at hi⟩
    | cons c cs ih =>
      intro gs0 acc hv0 he0 hacc
      set target := encMod L1 (det1 * ((c.val : Int) - (m : Int)))
      rcases cbEqConstAux_spec N rSum.2 gs0 w1 target hv0
        (by have := e1.2.1; have := eSum.2.1; have := he0.2.1; omega)
        (fun w hw => by have := wbSum w hw; have := he0.2.1; omega) with ⟨eEq, lEq, wEq, evEq⟩
      set rEq := cbEqConstAux N gs0 w1 rSum.2 target
      have hstep2 : step2 (gs0, acc) c = (rEq.1, acc ++ [rEq.2]) := rfl
      rw [List.foldl_cons, hstep2]
      rcases ih rEq.1 (acc ++ [rEq.2]) eEq.1 (he0.trans eEq)
        (fun w hw => by
          simp only [List.mem_append, List.mem_singleton] at hw
          rcases hw with h1 | rfl
          · have := hacc w h1; have := eEq.2.1; omega
          · exact wEq) with ⟨eRest, lRest, lenRest, wbRest, evRest⟩
      refine ⟨eEq.trans eRest, ?_, by simp only [List.length_append, List.length_cons, List.length_nil] at lenRest ⊢; omega, wbRest, fun x hx hew1 i hi => ?_⟩
      · rw [lenSum] at lEq; simp only [List.length_cons]
        have hring : 2 * L1 * (cs.length + 1) = 2 * L1 * cs.length + 2 * L1 := by ring
        omega
      · cases i with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero]
          have hst_eq : ∀ (xs : List (Fin (2 * m + 1))) (g0 : List Gate) (a0 : List Nat) (pos : Nat),
              pos < a0.length → (xs.foldl step2 (g0, a0)).2.getD pos w0 = a0.getD pos w0 := by
            intro xs; induction xs with
            | nil => intro _ _ _ _; rfl
            | cons y ys ihy =>
              intro g0 a0 pos hpos
              rw [List.foldl_cons]
              have hstep_y : step2 (g0, a0) y = ((cbEqConstAux N g0 w1 rSum.2 (encMod L1 (det1 * ((y.val : Int) - (m : Int))))).1,
                  a0 ++ [(cbEqConstAux N g0 w1 rSum.2 (encMod L1 (det1 * ((y.val : Int) - (m : Int))))).2]) := rfl
              rw [hstep_y, ihy _ (a0 ++ _) pos (by simp; omega)]
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hpos]
          have hidx_eq : (cs.foldl step2 (rEq.1, acc ++ [rEq.2])).2.getD acc.length w0 = rEq.2 := by
            rw [hst_eq cs rEq.1 (acc ++ [rEq.2]) acc.length (by simp)]
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl acc.length),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          rw [hidx_eq, eRest.2.2 x hx rEq.2 wEq, evEq x hx,
            he0.2.2 x hx w1 (by have := e1.2.1; have := eSum.2.1; omega), hew1, Bool.true_and,
            lenSum, Nat.mod_eq_of_lt (encMod_lt L1 _)]
          have hsame : rSum.2.map (evalW gs0 x) = rSum.2.map (evalW rSum.1 x) :=
            List.map_congr_left (fun w hw => he0.2.2 x hx w (wbSum w hw))
          rw [hsame]
        | succ i =>
          have hi' : i < cs.length := by simp at hi; omega
          have h := evRest x hx hew1 i hi'
          have hidx_eq : (acc ++ [rEq.2]).length + i = acc.length + (i + 1) := by simp; omega
          simpa only [hidx_eq, List.getElem_cons_succ] using h
  rcases hfold2 (List.finRange (2 * m + 1)) rSum.1 [] eSum.1 (Extends.refl eSum.1) (by simp) with
    ⟨e2, l2, len2, wb2, ev2⟩
  set rFinalD := (List.finRange (2 * m + 1)).foldl step2 (rSum.1, [])
  simp only [List.length_finRange, List.length_nil, Nat.zero_add] at l2 len2
  change Extends N gs rFinalD.1 ∧
    rFinalD.1.length ≤ gs.length + 2 * t1 * L1 * (m + 1) + 22 * L1 * t1 + 2 * L1 * (2 * m + 1) ∧
    rFinalD.2.length = 2 * m + 1 ∧ (∀ w ∈ rFinalD.2, w < N + rFinalD.1.length) ∧
    ∀ (b : Fin m → Fin 3) (x : List Bool), x.length = N →
      evalW gs x w0 = false → evalW gs x w1 = true →
      (∀ (l : Fin t1) (t : Fin (m + 1)),
        evalW gs x ((zPairs[l.val]'(by omega)).1.getD t.val w0) = decide (zCount A b (u1 l) 1 = t.val) ∧
        evalW gs x ((zPairs[l.val]'(by omega)).2.getD t.val w0) = decide (zCount A b (u1 l) 2 = t.val)) →
      ∀ c : Fin (2 * m + 1),
        evalW rFinalD.1 x (rFinalD.2.getD c.val w0) = decide (((c.val : Int) - (m : Int)) = dVal b)
  refine ⟨e1.trans (eSum.trans e2), ?_, len2, wb2, fun b x hx hew0 hew1 hzEv c => ?_⟩
  · rw [len1] at lSum
    have hring : 11 * L1 * (2 * t1) = 22 * L1 * t1 := by ring
    omega
  · have hc_lt : c.val < (List.finRange (2 * m + 1)).length := by rw [List.length_finRange]; exact c.isLt
    have hEv := ev2 x hx ((e1.trans eSum).2.2 x hx w1 hw1 |>.trans hew1) c.val hc_lt
    simp only [List.length_nil, Nat.zero_add, List.getElem_finRange, Fin.val_cast] at hEv
    rw [hEv]
    have hSumVal : bitsVal (rSum.2.map (evalW rSum.1 x)) = encMod L1 (det1 * dVal b) := by
      rw [evSum x hx ((e1.2.2 x hx w0 hw0).trans hew0), ev1 b x hx hew0 hzEv]
      simp only [List.map_nil, List.sum_nil, Nat.zero_add]
      rw [← hdEq b, encMod_sum Finset.univ L1]
      have hlist_sum : (((List.finRange zPairs.length).map (fun l =>
          encMod L1 (adjRow.getD l.val 0 * (zCount A b (u1 ⟨l.val, by omega⟩) 2 : Int)) +
          encMod L1 (-(adjRow.getD l.val 0) * (zCount A b (u1 ⟨l.val, by omega⟩) 1 : Int)))).sum) % 2 ^ L1 =
          (∑ l : Fin t1, encMod L1 ((adjRow[l.val]'(by omega)) * ((zCount A b (u1 l) 2 : Int) - (zCount A b (u1 l) 1 : Int)))) % 2 ^ L1 := by
        have hstep : ∀ (n : Nat) (f : Fin n → Nat),
            ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
          intro n f
          rw [← Fin.sum_univ_def]
        rw [hstep]
        have hmod_sum : ∀ (s : Finset (Fin t1)) (f g : Fin t1 → Nat),
            (∀ i ∈ s, f i % 2 ^ L1 = g i % 2 ^ L1) → s.sum f % 2 ^ L1 = s.sum g % 2 ^ L1 := by
          intro s f g hfg
          induction s using Finset.cons_induction with
          | empty => rfl
          | cons a s ha ihs =>
            rw [Finset.sum_cons, Finset.sum_cons, Nat.add_mod, hfg a (Finset.mem_cons_self _ _),
              ihs (fun i hi => hfg i (Finset.mem_cons_of_mem hi)), ← Nat.add_mod]
        have heq_idx : ∑ l : Fin zPairs.length,
            (encMod L1 (adjRow.getD l.val 0 * (zCount A b (u1 ⟨l.val, by omega⟩) 2 : Int)) +
             encMod L1 (-(adjRow.getD l.val 0) * (zCount A b (u1 ⟨l.val, by omega⟩) 1 : Int))) =
            ∑ l : Fin t1,
            (encMod L1 ((adjRow[l.val]'(by omega)) * (zCount A b (u1 l) 2 : Int)) +
             encMod L1 (-((adjRow[l.val]'(by omega))) * (zCount A b (u1 l) 1 : Int))) := by
          let eqv : Fin zPairs.length ≃ Fin t1 := finCongr hzLen
          rw [← Equiv.sum_comp eqv.symm]
          apply Finset.sum_congr rfl; intro l _
          have hgeta : adjRow.getD l.val 0 = adjRow[l.val]'(by omega) := by
            have hlt : l.val < adjRow.length := by omega
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          simp only [eqv, finCongr_symm, finCongr_apply, Fin.val_cast, hgeta]
        rw [heq_idx]
        apply hmod_sum
        intro l _
        have hlin : (adjRow[l.val]'(by omega)) * ((zCount A b (u1 l) 2 : Int) - (zCount A b (u1 l) 1 : Int)) =
            (adjRow[l.val]'(by omega)) * (zCount A b (u1 l) 2 : Int) +
            (-((adjRow[l.val]'(by omega))) * (zCount A b (u1 l) 1 : Int)) := by ring
        rw [hlin, encMod_add, Nat.mod_mod]
      exact hlist_sum
    rw [hSumVal]
    apply decide_eq_decide.mpr
    constructor
    · intro heq
      have hmul := encMod_eq_of_abs_lt hL1 (hbound b) (hboundC c) heq
      exact (mul_left_cancel₀ hdet1 hmul).symm
    · intro heq; rw [heq]

def buildOneHotP (N : Nat) (gs : List Gate) (w0 w1 : Nat) (m L2 : Nat)
    (dOneHots : List (List Nat)) (zPairs2 : List (List Nat × List Nat))
    (det2 constTerm : Int) (dCoeffs zCoeffs : List Int) : List Gate × List Nat :=
  let cVec := constVec w0 w1 L2 (encMod L2 constTerm)
  let stD := (List.finRange dOneHots.length).foldl
    (fun (st : List Gate × List (List Nat)) (idx : Fin dOneHots.length) =>
      let coeff := dCoeffs.getD idx.val 0
      let ws := dOneHots[idx]
      let sels := (List.finRange (2 * m + 1)).map (fun c =>
        (ws.getD c.val w0, encMod L2 (coeff * |((c.val : Int) - (m : Int))|)))
      let r1 := cbOneHot N st.1 w0 L2 sels
      (r1.1, st.2 ++ [r1.2]))
    (gs, [cVec])
  let stZ := (List.finRange zPairs2.length).foldl
    (fun (st : List Gate × List (List Nat)) (l : Fin zPairs2.length) =>
      let coeff := zCoeffs.getD l.val 0
      let zp := zPairs2[l]
      let sels1 := (List.finRange (m + 1)).map (fun t => (zp.1.getD t.val w0, encMod L2 (coeff * (t.val : Int))))
      let rA := cbOneHot N st.1 w0 L2 sels1
      let sels2 := (List.finRange (m + 1)).map (fun t => (zp.2.getD t.val w0, encMod L2 (coeff * (t.val : Int))))
      let rB := cbOneHot N rA.1 w0 L2 sels2
      (rB.1, st.2 ++ [rA.2, rB.2]))
    (stD.1, stD.2)
  let rSum := cbSumVecs N stZ.1 w0 L2 stZ.2
  (List.finRange (m + 1)).foldl
    (fun (st : List Gate × List Nat) (c : Fin (m + 1)) =>
      let target := encMod L2 (det2 * (c.val : Int))
      let rEq := cbEqConstAux N st.1 w1 rSum.2 target
      (rEq.1, st.2 ++ [rEq.2]))
    (rSum.1, [])

lemma buildOneHotP_spec {k m t1 t2 : Nat} (A : Fin k → Fin m → Fin 3)
    (u2 : Fin t2 → (Fin k → Fin 3))
    (N : Nat) (gs : List Gate) (hv : ValidCB N gs) {w0 w1 : Nat}
    (hw0 : w0 < N + gs.length) (hw1 : w1 < N + gs.length)
    (L2 : Nat) (hL2 : 1 ≤ L2)
    (dOneHots : List (List Nat)) (hdLen : dOneHots.length = t1)
    (hdW : ∀ ws ∈ dOneHots, ∀ w ∈ ws, w < N + gs.length)
    (zPairs2 : List (List Nat × List Nat)) (hzLen : zPairs2.length = t2)
    (hzW : ∀ p ∈ zPairs2, (∀ w ∈ p.1, w < N + gs.length) ∧ (∀ w ∈ p.2, w < N + gs.length))
    (det2 constTerm : Int) (hdet2 : det2 ≠ 0)
    (dCoeffs : List Int) (hdcLen : dCoeffs.length = t1)
    (zCoeffs : List Int) (hzcLen : zCoeffs.length = t2)
    (dVals : Fin t1 → (Fin m → Fin 3) → Int)
    (hdRange : ∀ idx b, |dVals idx b| ≤ (m : Int))
    (pVal : (Fin m → Fin 3) → Nat)
    (hpEq : ∀ b, constTerm +
      (∑ idx : Fin t1, (dCoeffs[idx.val]'(by omega)) * |dVals idx b|) +
      (∑ l : Fin t2, (zCoeffs[l.val]'(by omega)) * ((zCount A b (u2 l) 1 : Int) + (zCount A b (u2 l) 2 : Int))) =
      det2 * (pVal b : Int))
    (hbound : ∀ b, |det2 * (pVal b : Int)| < (2 ^ (L2 - 1) : Int))
    (hboundC : ∀ c : Fin (m + 1), |det2 * (c.val : Int)| < (2 ^ (L2 - 1) : Int)) :
    let res := buildOneHotP N gs w0 w1 m L2 dOneHots zPairs2 det2 constTerm dCoeffs zCoeffs
    Extends N gs res.1 ∧
    res.1.length ≤ gs.length + t1 * L2 * (2 * m + 1) + 2 * t2 * L2 * (m + 1) +
      11 * L2 * (1 + t1 + 2 * t2) + 2 * L2 * (m + 1) ∧
    res.2.length = m + 1 ∧ (∀ w ∈ res.2, w < N + res.1.length) ∧
    ∀ (b : Fin m → Fin 3) (x : List Bool), x.length = N →
      evalW gs x w0 = false → evalW gs x w1 = true →
      (∀ (idx : Fin t1) (c : Fin (2 * m + 1)),
        evalW gs x ((dOneHots[idx.val]'(by omega)).getD c.val w0) =
          decide (((c.val : Int) - (m : Int)) = dVals idx b)) →
      (∀ (l : Fin t2) (t : Fin (m + 1)),
        evalW gs x ((zPairs2[l.val]'(by omega)).1.getD t.val w0) = decide (zCount A b (u2 l) 1 = t.val) ∧
        evalW gs x ((zPairs2[l.val]'(by omega)).2.getD t.val w0) = decide (zCount A b (u2 l) 2 = t.val)) →
      ∀ c : Fin (m + 1),
        evalW res.1 x (res.2.getD c.val w0) = decide (c.val = pVal b) := by
  dsimp only [buildOneHotP]
  let cVec := constVec w0 w1 L2 (encMod L2 constTerm)
  have hcVec := constVec_spec N gs hw0 hw1 L2 (encMod L2 constTerm)
  let stepD : List Gate × List (List Nat) → Fin dOneHots.length → List Gate × List (List Nat) :=
    fun st idx =>
      let coeff := dCoeffs.getD idx.val 0
      let ws := dOneHots[idx]
      let sels := (List.finRange (2 * m + 1)).map (fun c =>
        (ws.getD c.val w0, encMod L2 (coeff * |((c.val : Int) - (m : Int))|)))
      let r1 := cbOneHot N st.1 w0 L2 sels
      (r1.1, st.2 ++ [r1.2])
  have hfoldD : ∀ (ls : List (Fin dOneHots.length)) (gs0 : List Gate) (acc : List (List Nat)),
      ValidCB N gs0 → Extends N gs gs0 →
      (∀ v ∈ acc, v.length = L2 ∧ ∀ w ∈ v, w < N + gs0.length) →
      Extends N gs0 (ls.foldl stepD (gs0, acc)).1 ∧
      (ls.foldl stepD (gs0, acc)).1.length ≤ gs0.length + ls.length * L2 * (2 * m + 1) ∧
      (ls.foldl stepD (gs0, acc)).2.length = acc.length + ls.length ∧
      (∀ v ∈ (ls.foldl stepD (gs0, acc)).2, v.length = L2 ∧ ∀ w ∈ v, w < N + (ls.foldl stepD (gs0, acc)).1.length) ∧
      ∀ (b : Fin m → Fin 3) (x : List Bool), x.length = N →
        evalW gs x w0 = false →
        (∀ (idx : Fin t1) (c : Fin (2 * m + 1)),
          evalW gs x ((dOneHots[idx.val]'(by omega)).getD c.val w0) =
            decide (((c.val : Int) - (m : Int)) = dVals idx b)) →
        ((ls.foldl stepD (gs0, acc)).2.map (fun v => bitsVal (v.map (evalW (ls.foldl stepD (gs0, acc)).1 x)))).sum % 2 ^ L2 =
          ((acc.map (fun v => bitsVal (v.map (evalW gs0 x)))).sum +
            (ls.map (fun idx =>
              encMod L2 (dCoeffs.getD idx.val 0 * |dVals ⟨idx.val, by omega⟩ b|))).sum) % 2 ^ L2 := by
    intro ls
    induction ls with
    | nil =>
      intro gs0 acc hv0 _ hacc
      exact ⟨Extends.refl hv0, by simp, by simp, hacc, fun _ _ _ _ _ => by simp⟩
    | cons idx ls ih =>
      intro gs0 acc hv0 he0 hacc
      set coeff := dCoeffs.getD idx.val 0
      set ws := dOneHots[idx]
      set sels := (List.finRange (2 * m + 1)).map (fun c =>
        (ws.getD c.val w0, encMod L2 (coeff * |((c.val : Int) - (m : Int))|)))
      have hs_lt : ∀ p ∈ sels, p.1 < N + gs0.length := by
        intro p hp
        simp only [sels, List.mem_map] at hp
        rcases hp with ⟨c, _, rfl⟩
        exact list_getD_lt (fun w hw => by have := hdW ws (List.getElem_mem idx.isLt) w hw; have := he0.2.1; omega)
          (by have := he0.2.1; omega)
      rcases cbOneHot_spec N gs0 hv0 (w0 := w0) (by have := he0.2.1; omega) L2 sels hs_lt with
        ⟨e1, l1, len1, wb1, ev1⟩
      set r1 := cbOneHot N gs0 w0 L2 sels
      have hstepD : stepD (gs0, acc) idx = (r1.1, acc ++ [r1.2]) := rfl
      rw [List.foldl_cons, hstepD]
      have hacc' : ∀ v ∈ acc ++ [r1.2], v.length = L2 ∧ ∀ w ∈ v, w < N + r1.1.length := by
        intro v hv'
        simp only [List.mem_append, List.mem_singleton] at hv'
        rcases hv' with h1 | rfl
        · exact ⟨(hacc v h1).1, fun w hw => by have := (hacc v h1).2 w hw; have := e1.2.1; omega⟩
        · exact ⟨len1, wb1⟩
      rcases ih r1.1 (acc ++ [r1.2]) e1.1 (he0.trans e1) hacc' with ⟨eR, lR, lenR, wbR, evR⟩
      have hs_len : sels.length = 2 * m + 1 := by simp [sels]
      refine ⟨e1.trans eR, ?_, by simp only [List.length_append, List.length_cons, List.length_nil] at lenR ⊢; omega, wbR, fun b x hx hew0 hdEv => ?_⟩
      · rw [hs_len] at l1; simp only [List.length_cons]
        have hring : (ls.length + 1) * L2 * (2 * m + 1) = ls.length * L2 * (2 * m + 1) + L2 * (2 * m + 1) := by ring
        omega
      · rw [evR b x hx hew0 hdEv]
        have hew0_gs0 : evalW gs0 x w0 = false := (he0.2.2 x hx w0 hw0).trans hew0
        have hdv_b := hdRange ⟨idx.val, by omega⟩ b
        let kNat : Nat := (dVals ⟨idx.val, by omega⟩ b + (m : Int)).toNat
        have hk_lt : kNat < 2 * m + 1 := by dsimp only [kNat]; rw [abs_le] at hdv_b; omega
        have hk_val : (kNat : Int) - (m : Int) = dVals ⟨idx.val, by omega⟩ b := by
          dsimp only [kNat]; rw [abs_le] at hdv_b; omega
        have hr1_val : bitsVal (r1.2.map (evalW r1.1 x)) =
            encMod L2 (coeff * |dVals ⟨idx.val, by omega⟩ b|) := by
          have hkey := ev1 x hx hew0_gs0 ⟨kNat, by rw [hs_len]; exact hk_lt⟩ (by
            intro i
            have hi_lt : i.val < 2 * m + 1 := by rw [← hs_len]; exact i.isLt
            have hget : (sels[i]).1 = ws.getD i.val w0 := by simp [sels]
            rw [hget, he0.2.2 x hx _ (list_getD_lt (hdW ws (List.getElem_mem idx.isLt)) hw0)]
            dsimp only [ws]
            simp only [Fin.getElem_fin]
            rw [hdEv ⟨idx.val, by omega⟩ ⟨i.val, hi_lt⟩]
            apply decide_eq_decide.mpr
            rw [← hk_val]
            simp only [Fin.ext_iff]
            omega)
          rw [hkey]
          have hget2 : (sels[kNat]'(by rw [hs_len]; exact hk_lt)).2 =
              encMod L2 (coeff * |dVals ⟨idx.val, by omega⟩ b|) := by
            simp only [sels, List.getElem_map, List.getElem_finRange, Fin.val_cast, hk_val]
          simp only [Fin.getElem_fin]
          rw [hget2, Nat.mod_eq_of_lt (encMod_lt L2 _)]
        have hacc_same : acc.map (fun v => bitsVal (v.map (evalW r1.1 x))) =
            acc.map (fun v => bitsVal (v.map (evalW gs0 x))) := by
          apply List.map_congr_left; intro v hv'; congr 1
          apply List.map_congr_left; intro w hw
          exact e1.2.2 x hx w ((hacc v hv').2 w hw)
        simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
          List.sum_nil, Nat.add_zero, hacc_same, hr1_val]
        congr 1; ring
  rcases hfoldD (List.finRange dOneHots.length) gs [cVec] hv (Extends.refl hv)
    (fun v hv' => by simp only [List.mem_singleton] at hv'; subst hv'; exact ⟨hcVec.1, hcVec.2.1⟩) with
    ⟨eD, lD, lenD, wbD, evD⟩
  set stD := (List.finRange dOneHots.length).foldl stepD (gs, [cVec])
  simp only [List.length_finRange, List.length_singleton, hdLen] at lD lenD
  let stepZ : List Gate × List (List Nat) → Fin zPairs2.length → List Gate × List (List Nat) :=
    fun st l =>
      let coeff := zCoeffs.getD l.val 0
      let zp := zPairs2[l]
      let sels1 := (List.finRange (m + 1)).map (fun t => (zp.1.getD t.val w0, encMod L2 (coeff * (t.val : Int))))
      let rA := cbOneHot N st.1 w0 L2 sels1
      let sels2 := (List.finRange (m + 1)).map (fun t => (zp.2.getD t.val w0, encMod L2 (coeff * (t.val : Int))))
      let rB := cbOneHot N rA.1 w0 L2 sels2
      (rB.1, st.2 ++ [rA.2, rB.2])
  have hfoldZ : ∀ (ls : List (Fin zPairs2.length)) (gs0 : List Gate) (acc : List (List Nat)),
      ValidCB N gs0 → Extends N gs gs0 →
      (∀ v ∈ acc, v.length = L2 ∧ ∀ w ∈ v, w < N + gs0.length) →
      Extends N gs0 (ls.foldl stepZ (gs0, acc)).1 ∧
      (ls.foldl stepZ (gs0, acc)).1.length ≤ gs0.length + 2 * ls.length * L2 * (m + 1) ∧
      (ls.foldl stepZ (gs0, acc)).2.length = acc.length + 2 * ls.length ∧
      (∀ v ∈ (ls.foldl stepZ (gs0, acc)).2, v.length = L2 ∧ ∀ w ∈ v, w < N + (ls.foldl stepZ (gs0, acc)).1.length) ∧
      ∀ (b : Fin m → Fin 3) (x : List Bool), x.length = N →
        evalW gs x w0 = false →
        (∀ (l : Fin t2) (t : Fin (m + 1)),
          evalW gs x ((zPairs2[l.val]'(by omega)).1.getD t.val w0) = decide (zCount A b (u2 l) 1 = t.val) ∧
          evalW gs x ((zPairs2[l.val]'(by omega)).2.getD t.val w0) = decide (zCount A b (u2 l) 2 = t.val)) →
        ((ls.foldl stepZ (gs0, acc)).2.map (fun v => bitsVal (v.map (evalW (ls.foldl stepZ (gs0, acc)).1 x)))).sum % 2 ^ L2 =
          ((acc.map (fun v => bitsVal (v.map (evalW gs0 x)))).sum +
            (ls.map (fun l =>
              encMod L2 (zCoeffs.getD l.val 0 * (zCount A b (u2 ⟨l.val, by omega⟩) 1 : Int)) +
              encMod L2 (zCoeffs.getD l.val 0 * (zCount A b (u2 ⟨l.val, by omega⟩) 2 : Int)))).sum) % 2 ^ L2 := by
    intro ls
    induction ls with
    | nil =>
      intro gs0 acc hv0 _ hacc
      exact ⟨Extends.refl hv0, by simp, by simp, hacc, fun _ _ _ _ _ => by simp⟩
    | cons l ls ih =>
      intro gs0 acc hv0 he0 hacc
      set coeff := zCoeffs.getD l.val 0
      set zp := zPairs2[l]
      set sels1 := (List.finRange (m + 1)).map (fun t => (zp.1.getD t.val w0, encMod L2 (coeff * (t.val : Int))))
      set sels2 := (List.finRange (m + 1)).map (fun t => (zp.2.getD t.val w0, encMod L2 (coeff * (t.val : Int))))
      have hs1_lt : ∀ p ∈ sels1, p.1 < N + gs0.length := by
        intro p hp
        simp only [sels1, List.mem_map] at hp
        rcases hp with ⟨t, _, rfl⟩
        exact list_getD_lt (fun w hw => by have := (hzW zp (List.getElem_mem l.isLt)).1 w hw; have := he0.2.1; omega)
          (by have := he0.2.1; omega)
      have hs2_lt : ∀ p ∈ sels2, p.1 < N + gs0.length := by
        intro p hp
        simp only [sels2, List.mem_map] at hp
        rcases hp with ⟨t, _, rfl⟩
        exact list_getD_lt (fun w hw => by have := (hzW zp (List.getElem_mem l.isLt)).2 w hw; have := he0.2.1; omega)
          (by have := he0.2.1; omega)
      rcases cbOneHot_spec N gs0 hv0 (w0 := w0) (by have := he0.2.1; omega) L2 sels1 hs1_lt with
        ⟨eA, lA, lenA, wbA, evA⟩
      set rA := cbOneHot N gs0 w0 L2 sels1
      rcases cbOneHot_spec N rA.1 eA.1 (w0 := w0) (by have := he0.2.1; have := eA.2.1; omega) L2 sels2
        (fun p hp => by have := hs2_lt p hp; have := eA.2.1; omega) with
        ⟨eB, lB, lenB, wbB, evB⟩
      set rB := cbOneHot N rA.1 w0 L2 sels2
      have hstepZ : stepZ (gs0, acc) l = (rB.1, acc ++ [rA.2, rB.2]) := rfl
      rw [List.foldl_cons, hstepZ]
      have hacc' : ∀ v ∈ acc ++ [rA.2, rB.2], v.length = L2 ∧ ∀ w ∈ v, w < N + rB.1.length := by
        intro v hv'
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv'
        rcases hv' with h1 | rfl | rfl
        · exact ⟨(hacc v h1).1, fun w hw => by have := (hacc v h1).2 w hw; have := eA.2.1; have := eB.2.1; omega⟩
        · exact ⟨lenA, fun w hw => by have := wbA w hw; have := eB.2.1; omega⟩
        · exact ⟨lenB, wbB⟩
      rcases ih rB.1 (acc ++ [rA.2, rB.2]) eB.1 (he0.trans (eA.trans eB)) hacc' with
        ⟨eR, lR, lenR, wbR, evR⟩
      have hs1_len : sels1.length = m + 1 := by simp [sels1]
      have hs2_len : sels2.length = m + 1 := by simp [sels2]
      refine ⟨(eA.trans eB).trans eR, ?_, by simp only [List.length_append, List.length_cons, List.length_nil] at lenR ⊢; omega, wbR, fun b x hx hew0 hzEv => ?_⟩
      · rw [hs1_len] at lA; rw [hs2_len] at lB; simp only [List.length_cons]
        have hring : 2 * (ls.length + 1) * L2 * (m + 1) = 2 * ls.length * L2 * (m + 1) + L2 * (m + 1) + L2 * (m + 1) := by ring
        omega
      · rw [evR b x hx hew0 hzEv]
        have hew0_gs0 : evalW gs0 x w0 = false := (he0.2.2 x hx w0 hw0).trans hew0
        have hew0_rA : evalW rA.1 x w0 = false := ((he0.trans eA).2.2 x hx w0 hw0).trans hew0
        have hz1_lt : zCount A b (u2 ⟨l.val, by omega⟩) 1 < m + 1 := by
          have h1 : zCount A b (u2 ⟨l.val, by omega⟩) 1 ≤ m := by
            calc zCount A b _ 1 ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = m := by simp
          omega
        have hz2_lt : zCount A b (u2 ⟨l.val, by omega⟩) 2 < m + 1 := by
          have h1 : zCount A b (u2 ⟨l.val, by omega⟩) 2 ≤ m := by
            calc zCount A b _ 2 ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = m := by simp
          omega
        have hA_val : bitsVal (rA.2.map (evalW rB.1 x)) =
            encMod L2 (coeff * (zCount A b (u2 ⟨l.val, by omega⟩) 1 : Int)) := by
          have hsame : rA.2.map (evalW rB.1 x) = rA.2.map (evalW rA.1 x) :=
            List.map_congr_left (fun w hw => eB.2.2 x hx w (wbA w hw))
          rw [hsame]
          have hkey := evA x hx hew0_gs0 ⟨zCount A b (u2 ⟨l.val, by omega⟩) 1, by rw [hs1_len]; exact hz1_lt⟩ (by
            intro i
            have hi_lt : i.val < m + 1 := by rw [← hs1_len]; exact i.isLt
            have hget : (sels1[i]).1 = zp.1.getD i.val w0 := by simp [sels1]
            rw [hget, he0.2.2 x hx _ (list_getD_lt (hzW zp (List.getElem_mem l.isLt)).1 hw0)]
            dsimp only [zp]; simp only [Fin.getElem_fin]
            rw [(hzEv ⟨l.val, by omega⟩ ⟨i.val, hi_lt⟩).1]
            apply decide_eq_decide.mpr; simp [Fin.ext_iff, eq_comm])
          rw [hkey]
          have hget1 : (sels1[zCount A b (u2 ⟨l.val, by omega⟩) 1]'(by rw [hs1_len]; exact hz1_lt)).2 =
              encMod L2 (coeff * (zCount A b (u2 ⟨l.val, by omega⟩) 1 : Int)) := by simp [sels1]
          simp only [Fin.getElem_fin]
          rw [hget1, Nat.mod_eq_of_lt (encMod_lt L2 _)]
        have hB_val : bitsVal (rB.2.map (evalW rB.1 x)) =
            encMod L2 (coeff * (zCount A b (u2 ⟨l.val, by omega⟩) 2 : Int)) := by
          have hkey := evB x hx hew0_rA ⟨zCount A b (u2 ⟨l.val, by omega⟩) 2, by rw [hs2_len]; exact hz2_lt⟩ (by
            intro i
            have hi_lt : i.val < m + 1 := by rw [← hs2_len]; exact i.isLt
            have hget : (sels2[i]).1 = zp.2.getD i.val w0 := by simp [sels2]
            rw [hget, (he0.trans eA).2.2 x hx _ (list_getD_lt (hzW zp (List.getElem_mem l.isLt)).2 hw0)]
            dsimp only [zp]; simp only [Fin.getElem_fin]
            rw [(hzEv ⟨l.val, by omega⟩ ⟨i.val, hi_lt⟩).2]
            apply decide_eq_decide.mpr; simp [Fin.ext_iff, eq_comm])
          rw [hkey]
          have hget2 : (sels2[zCount A b (u2 ⟨l.val, by omega⟩) 2]'(by rw [hs2_len]; exact hz2_lt)).2 =
              encMod L2 (coeff * (zCount A b (u2 ⟨l.val, by omega⟩) 2 : Int)) := by simp [sels2]
          simp only [Fin.getElem_fin]
          rw [hget2, Nat.mod_eq_of_lt (encMod_lt L2 _)]
        have hacc_same : acc.map (fun v => bitsVal (v.map (evalW rB.1 x))) =
            acc.map (fun v => bitsVal (v.map (evalW gs0 x))) := by
          apply List.map_congr_left; intro v hv'; congr 1
          apply List.map_congr_left; intro w hw
          exact (eA.trans eB).2.2 x hx w ((hacc v hv').2 w hw)
        simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
          List.sum_nil, Nat.add_zero, hacc_same, hA_val, hB_val]
        congr 1; ring
  rcases hfoldZ (List.finRange zPairs2.length) stD.1 stD.2 eD.1 eD wbD with
    ⟨eZ, lZ, lenZ, wbZ, evZ⟩
  set stZ := (List.finRange zPairs2.length).foldl stepZ (stD.1, stD.2)
  simp only [List.length_finRange, hzLen] at lZ lenZ
  rcases cbSumVecs_spec N stZ.1 eZ.1 (w0 := w0) (by have := eD.2.1; have := eZ.2.1; omega) L2 stZ.2 wbZ with
    ⟨eSum, lSum, lenSum, wbSum, evSum⟩
  set rSum := cbSumVecs N stZ.1 w0 L2 stZ.2
  let stepC : List Gate × List Nat → Fin (m + 1) → List Gate × List Nat :=
    fun st c =>
      let target := encMod L2 (det2 * (c.val : Int))
      let rEq := cbEqConstAux N st.1 w1 rSum.2 target
      (rEq.1, st.2 ++ [rEq.2])
  have hfoldC : ∀ (cs : List (Fin (m + 1))) (gs0 : List Gate) (acc : List Nat),
      ValidCB N gs0 → Extends N rSum.1 gs0 →
      (∀ w ∈ acc, w < N + gs0.length) →
      Extends N gs0 (cs.foldl stepC (gs0, acc)).1 ∧
      (cs.foldl stepC (gs0, acc)).1.length ≤ gs0.length + 2 * L2 * cs.length ∧
      (cs.foldl stepC (gs0, acc)).2.length = acc.length + cs.length ∧
      (∀ w ∈ (cs.foldl stepC (gs0, acc)).2, w < N + (cs.foldl stepC (gs0, acc)).1.length) ∧
      (∀ (x : List Bool), x.length = N → evalW rSum.1 x w1 = true →
        ∀ (i : Nat) (hi : i < cs.length),
          evalW (cs.foldl stepC (gs0, acc)).1 x ((cs.foldl stepC (gs0, acc)).2.getD (acc.length + i) w0) =
            decide (bitsVal (rSum.2.map (evalW rSum.1 x)) = encMod L2 (det2 * ((cs[i]'hi).val : Int)))) := by
    intro cs
    induction cs with
    | nil =>
      intro gs0 acc hv0 _ hacc
      exact ⟨Extends.refl hv0, by simp, by simp, hacc, fun _ _ _ _ hi => by simp at hi⟩
    | cons c cs ih =>
      intro gs0 acc hv0 he0 hacc
      set target := encMod L2 (det2 * (c.val : Int))
      rcases cbEqConstAux_spec N rSum.2 gs0 w1 target hv0
        (by have := eD.2.1; have := eZ.2.1; have := eSum.2.1; have := he0.2.1; omega)
        (fun w hw => by have := wbSum w hw; have := he0.2.1; omega) with ⟨eEq, lEq, wEq, evEq⟩
      set rEq := cbEqConstAux N gs0 w1 rSum.2 target
      have hstepC : stepC (gs0, acc) c = (rEq.1, acc ++ [rEq.2]) := rfl
      rw [List.foldl_cons, hstepC]
      rcases ih rEq.1 (acc ++ [rEq.2]) eEq.1 (he0.trans eEq)
        (fun w hw => by
          simp only [List.mem_append, List.mem_singleton] at hw
          rcases hw with h1 | rfl
          · have := hacc w h1; have := eEq.2.1; omega
          · exact wEq) with ⟨eR, lR, lenR, wbR, evR⟩
      refine ⟨eEq.trans eR, ?_, by simp only [List.length_append, List.length_cons, List.length_nil] at lenR ⊢; omega, wbR, fun x hx hew1 i hi => ?_⟩
      · rw [lenSum] at lEq; simp only [List.length_cons]
        have hring : 2 * L2 * (cs.length + 1) = 2 * L2 * cs.length + 2 * L2 := by ring
        omega
      · cases i with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero]
          have hst_eq : ∀ (xs : List (Fin (m + 1))) (g0 : List Gate) (a0 : List Nat) (pos : Nat),
              pos < a0.length → (xs.foldl stepC (g0, a0)).2.getD pos w0 = a0.getD pos w0 := by
            intro xs; induction xs with
            | nil => intro _ _ _ _; rfl
            | cons y ys ihy =>
              intro g0 a0 pos hpos
              rw [List.foldl_cons]
              have hstep_y : stepC (g0, a0) y = ((cbEqConstAux N g0 w1 rSum.2 (encMod L2 (det2 * (y.val : Int)))).1,
                  a0 ++ [(cbEqConstAux N g0 w1 rSum.2 (encMod L2 (det2 * (y.val : Int)))).2]) := rfl
              rw [hstep_y, ihy _ (a0 ++ _) pos (by simp; omega)]
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hpos]
          have hidx_eq : (cs.foldl stepC (rEq.1, acc ++ [rEq.2])).2.getD acc.length w0 = rEq.2 := by
            rw [hst_eq cs rEq.1 (acc ++ [rEq.2]) acc.length (by simp)]
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl acc.length),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          rw [hidx_eq, eR.2.2 x hx rEq.2 wEq, evEq x hx,
            he0.2.2 x hx w1 (by have := eD.2.1; have := eZ.2.1; have := eSum.2.1; omega), hew1,
            Bool.true_and, lenSum, Nat.mod_eq_of_lt (encMod_lt L2 _)]
          have hsame : rSum.2.map (evalW gs0 x) = rSum.2.map (evalW rSum.1 x) :=
            List.map_congr_left (fun w hw => he0.2.2 x hx w (wbSum w hw))
          rw [hsame]
        | succ i =>
          have hi' : i < cs.length := by simp at hi; omega
          have h := evR x hx hew1 i hi'
          have hidx_eq : (acc ++ [rEq.2]).length + i = acc.length + (i + 1) := by simp; omega
          simpa only [hidx_eq, List.getElem_cons_succ] using h
  rcases hfoldC (List.finRange (m + 1)) rSum.1 [] eSum.1 (Extends.refl eSum.1) (by simp) with
    ⟨eC, lC, lenC, wbC, evC⟩
  set rFinalP := (List.finRange (m + 1)).foldl stepC (rSum.1, [])
  simp only [List.length_finRange, List.length_nil, Nat.zero_add] at lC lenC
  change Extends N gs rFinalP.1 ∧
    rFinalP.1.length ≤ gs.length + t1 * L2 * (2 * m + 1) + 2 * t2 * L2 * (m + 1) +
      11 * L2 * (1 + t1 + 2 * t2) + 2 * L2 * (m + 1) ∧
    rFinalP.2.length = m + 1 ∧ (∀ w ∈ rFinalP.2, w < N + rFinalP.1.length) ∧
    ∀ (b : Fin m → Fin 3) (x : List Bool), x.length = N →
      evalW gs x w0 = false → evalW gs x w1 = true →
      (∀ (idx : Fin t1) (c : Fin (2 * m + 1)),
        evalW gs x ((dOneHots[idx.val]'(by omega)).getD c.val w0) =
          decide (((c.val : Int) - (m : Int)) = dVals idx b)) →
      (∀ (l : Fin t2) (t : Fin (m + 1)),
        evalW gs x ((zPairs2[l.val]'(by omega)).1.getD t.val w0) = decide (zCount A b (u2 l) 1 = t.val) ∧
        evalW gs x ((zPairs2[l.val]'(by omega)).2.getD t.val w0) = decide (zCount A b (u2 l) 2 = t.val)) →
      ∀ c : Fin (m + 1),
        evalW rFinalP.1 x (rFinalP.2.getD c.val w0) = decide (c.val = pVal b)
  refine ⟨eD.trans (eZ.trans (eSum.trans eC)), ?_, lenC, wbC, fun b x hx hew0 hew1 hdEv hzEv c => ?_⟩
  · rw [lenZ, lenD] at lSum; omega
  · have hc_lt : c.val < (List.finRange (m + 1)).length := by rw [List.length_finRange]; exact c.isLt
    have hEv := evC x hx ((eD.trans (eZ.trans eSum)).2.2 x hx w1 hw1 |>.trans hew1) c.val hc_lt
    simp only [List.length_nil, Nat.zero_add, List.getElem_finRange, Fin.val_cast] at hEv
    rw [hEv]
    have hSumVal : bitsVal (rSum.2.map (evalW rSum.1 x)) = encMod L2 (det2 * (pVal b : Int)) := by
      rw [evSum x hx (((eD.trans eZ).2.2 x hx w0 hw0).trans hew0), evZ b x hx hew0 hzEv,
        Nat.add_mod, evD b x hx hew0 hdEv, ← Nat.add_mod]
      have hcVal : ([cVec].map (fun v => bitsVal (v.map (evalW gs x)))).sum = encMod L2 constTerm := by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        rw [hcVec.2.2 x hew0 hew1, Nat.mod_eq_of_lt (encMod_lt L2 _)]
      rw [hcVal, ← hpEq b, encMod_add, encMod_add, encMod_sum Finset.univ L2, encMod_sum Finset.univ L2]
      have hstep : ∀ (n : Nat) (f : Fin n → Nat), ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
        intro n f; rw [← Fin.sum_univ_def]
      rw [hstep, hstep]
      have hmod_sum : ∀ (s : Finset (Fin t2)) (f g : Fin t2 → Nat),
          (∀ i ∈ s, f i % 2 ^ L2 = g i % 2 ^ L2) → s.sum f % 2 ^ L2 = s.sum g % 2 ^ L2 := by
        intro s f g hfg
        induction s using Finset.cons_induction with
        | empty => rfl
        | cons a s ha ihs =>
          rw [Finset.sum_cons, Finset.sum_cons, Nat.add_mod, hfg a (Finset.mem_cons_self _ _),
            ihs (fun i hi => hfg i (Finset.mem_cons_of_mem hi)), ← Nat.add_mod]
      have hD_eq : ∑ idx : Fin dOneHots.length, encMod L2 (dCoeffs.getD idx.val 0 * |dVals ⟨idx.val, by omega⟩ b|) =
          ∑ idx : Fin t1, encMod L2 ((dCoeffs[idx.val]'(by omega)) * |dVals idx b|) := by
        let eqv : Fin dOneHots.length ≃ Fin t1 := finCongr hdLen
        rw [← Equiv.sum_comp eqv.symm]
        apply Finset.sum_congr rfl; intro idx _
        have hg : dCoeffs.getD idx.val 0 = dCoeffs[idx.val]'(by omega) := by
          have hlt : idx.val < dCoeffs.length := by omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        simp only [eqv, finCongr_symm, finCongr_apply, Fin.val_cast, hg]
      have hZ_eq : (∑ l : Fin zPairs2.length,
          (encMod L2 (zCoeffs.getD l.val 0 * (zCount A b (u2 ⟨l.val, by omega⟩) 1 : Int)) +
           encMod L2 (zCoeffs.getD l.val 0 * (zCount A b (u2 ⟨l.val, by omega⟩) 2 : Int)))) % 2 ^ L2 =
          (∑ l : Fin t2, encMod L2 ((zCoeffs[l.val]'(by omega)) * ((zCount A b (u2 l) 1 : Int) + (zCount A b (u2 l) 2 : Int)))) % 2 ^ L2 := by
        have heq1 : ∑ l : Fin zPairs2.length,
            (encMod L2 (zCoeffs.getD l.val 0 * (zCount A b (u2 ⟨l.val, by omega⟩) 1 : Int)) +
             encMod L2 (zCoeffs.getD l.val 0 * (zCount A b (u2 ⟨l.val, by omega⟩) 2 : Int))) =
            ∑ l : Fin t2,
            (encMod L2 ((zCoeffs[l.val]'(by omega)) * (zCount A b (u2 l) 1 : Int)) +
             encMod L2 ((zCoeffs[l.val]'(by omega)) * (zCount A b (u2 l) 2 : Int))) := by
          let eqv : Fin zPairs2.length ≃ Fin t2 := finCongr hzLen
          rw [← Equiv.sum_comp eqv.symm]
          apply Finset.sum_congr rfl; intro l _
          have hg : zCoeffs.getD l.val 0 = zCoeffs[l.val]'(by omega) := by
            have hlt : l.val < zCoeffs.length := by omega
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          simp only [eqv, finCongr_symm, finCongr_apply, Fin.val_cast, hg]
        rw [heq1]
        apply hmod_sum
        intro l _
        have hlin : (zCoeffs[l.val]'(by omega)) * ((zCount A b (u2 l) 1 : Int) + (zCount A b (u2 l) 2 : Int)) =
            (zCoeffs[l.val]'(by omega)) * (zCount A b (u2 l) 1 : Int) +
            (zCoeffs[l.val]'(by omega)) * (zCount A b (u2 l) 2 : Int) := by ring
        rw [hlin, encMod_add, Nat.mod_mod]
      rw [hD_eq]
      rw [Nat.add_mod, hZ_eq, ← Nat.add_mod]
      simp only [Nat.add_mod, Nat.mod_mod]
    rw [hSumVal]
    apply decide_eq_decide.mpr
    constructor
    · intro heq
      have hmul := encMod_eq_of_abs_lt hL2 (hbound b) (hboundC c) heq
      have h1 := mul_left_cancel₀ hdet2 hmul
      omega
    · intro heq; rw [heq]

lemma finRange_getElem_fin {n : Nat} (i : Fin n) (hi : i.val < (List.finRange n).length) :
    (List.finRange n)[i.val]'hi = i := by
  apply Fin.ext
  simp

lemma adjugate_mulVec_mulVec {t : Nat} (M : Matrix (Fin t) (Fin t) Int) (v : Fin t → Int) (idx : Fin t) :
    Matrix.mulVec M.adjugate (Matrix.mulVec M v) idx = M.det * v idx := by
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul]
  simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

lemma main_size_bound (m r t1 t2 sZ1 sZ2 sD sP sF gLen : Nat)
    (hm1 : 1 ≤ m) (h3r : 3 ^ r ≤ 9 * m ^ 2) (ht1 : t1 ≤ m) (ht2 : t2 ≤ m)
    (hZ1 : sZ1 ≤ t1 * (44 * 3 ^ r + 56) * (m + 3))
    (hZ2 : sZ2 ≤ sZ1 + t2 * (44 * 3 ^ r + 56) * (m + 3))
    (hD : sD ≤ sZ2 + t1 * (2 * t1 * (m * m + 2 * m + 2) * (m + 1) + 22 * (m * m + 2 * m + 2) * t1 + 2 * (m * m + 2 * m + 2) * (2 * m + 1)))
    (hP : sP ≤ sD + t1 * (m * m + 5 * m + 6) * (2 * m + 1) + 2 * t2 * (m * m + 5 * m + 6) * (m + 1) +
      11 * (m * m + 5 * m + 6) * (1 + t1 + 2 * t2) + 2 * (m * m + 5 * m + 6) * (m + 1))
    (hF : sF = sP + 2 * gLen) (hg : gLen ≤ (2 * m + 1) * (m + 1)) :
    sF ≤ (m + 2) ^ 14 := by
  set L1 := m * m + 2 * m + 2
  set L2 := m * m + 5 * m + 6
  have hL1_le : L1 ≤ 5 * m ^ 2 := by dsimp only [L1]; nlinarith
  have hL2_le : L2 ≤ 12 * m ^ 2 := by dsimp only [L2]; nlinarith
  have hlZ1' : sZ1 ≤ 2000 * m ^ 4 := by
    have h1a : 44 * 3 ^ r + 56 ≤ 452 * m ^ 2 := by nlinarith
    have h1b : m + 3 ≤ 4 * m := by omega
    have h1 : (44 * 3 ^ r + 56) * (m + 3) ≤ 452 * m ^ 2 * (4 * m) := Nat.mul_le_mul h1a h1b
    have h2 : t1 * ((44 * 3 ^ r + 56) * (m + 3)) ≤ m * (452 * m ^ 2 * (4 * m)) := Nat.mul_le_mul ht1 h1
    have hring : m * (452 * m ^ 2 * (4 * m)) = 1808 * m ^ 4 := by ring
    have hassoc : t1 * (44 * 3 ^ r + 56) * (m + 3) = t1 * ((44 * 3 ^ r + 56) * (m + 3)) := by ring
    omega
  have hlZ2' : sZ2 ≤ sZ1 + 2000 * m ^ 4 := by
    have h1a : 44 * 3 ^ r + 56 ≤ 452 * m ^ 2 := by nlinarith
    have h1b : m + 3 ≤ 4 * m := by omega
    have h1 : (44 * 3 ^ r + 56) * (m + 3) ≤ 452 * m ^ 2 * (4 * m) := Nat.mul_le_mul h1a h1b
    have h2 : t2 * ((44 * 3 ^ r + 56) * (m + 3)) ≤ m * (452 * m ^ 2 * (4 * m)) := Nat.mul_le_mul ht2 h1
    have hring : m * (452 * m ^ 2 * (4 * m)) = 1808 * m ^ 4 := by ring
    have hassoc : t2 * (44 * 3 ^ r + 56) * (m + 3) = t2 * ((44 * 3 ^ r + 56) * (m + 3)) := by ring
    omega
  have hm34 : m ^ 3 ≤ m ^ 4 := by
    calc m ^ 3 = m ^ 3 * 1 := (mul_one _).symm
      _ ≤ m ^ 3 * m := Nat.mul_le_mul_left _ hm1
      _ = m ^ 4 := by ring
  have hlD' : sD ≤ sZ2 + 200 * m ^ 5 := by
    have h1 : 2 * t1 * L1 * (m + 1) ≤ 20 * m ^ 4 := by
      have ha : 2 * t1 * L1 ≤ 2 * m * (5 * m ^ 2) := Nat.mul_le_mul (by omega) hL1_le
      have hc := Nat.mul_le_mul ha (show m + 1 ≤ 2 * m by omega)
      have hr : 2 * m * (5 * m ^ 2) * (2 * m) = 20 * m ^ 4 := by ring
      omega
    have h2 : 22 * L1 * t1 ≤ 110 * m ^ 3 := by
      have hc := Nat.mul_le_mul (show 22 * L1 ≤ 22 * (5 * m ^ 2) by omega) ht1
      have hr : 22 * (5 * m ^ 2) * m = 110 * m ^ 3 := by ring
      omega
    have h3 : 2 * L1 * (2 * m + 1) ≤ 30 * m ^ 3 := by
      have hc := Nat.mul_le_mul (show 2 * L1 ≤ 2 * (5 * m ^ 2) by omega) (show 2 * m + 1 ≤ 3 * m by omega)
      have hr : 2 * (5 * m ^ 2) * (3 * m) = 30 * m ^ 3 := by ring
      omega
    have hsum : 2 * t1 * L1 * (m + 1) + 22 * L1 * t1 + 2 * L1 * (2 * m + 1) ≤ 160 * m ^ 4 := by omega
    have h4 : t1 * (2 * t1 * L1 * (m + 1) + 22 * L1 * t1 + 2 * L1 * (2 * m + 1)) ≤ m * (160 * m ^ 4) :=
      Nat.mul_le_mul ht1 hsum
    have hr : m * (160 * m ^ 4) = 160 * m ^ 5 := by ring
    omega
  have hlP' : sP ≤ sD + 700 * m ^ 4 := by
    have h1 : t1 * L2 * (2 * m + 1) ≤ 36 * m ^ 4 := by
      have ha : t1 * L2 ≤ m * (12 * m ^ 2) := Nat.mul_le_mul ht1 hL2_le
      have hc := Nat.mul_le_mul ha (show 2 * m + 1 ≤ 3 * m by omega)
      have hr : m * (12 * m ^ 2) * (3 * m) = 36 * m ^ 4 := by ring
      omega
    have h2 : 2 * t2 * L2 * (m + 1) ≤ 48 * m ^ 4 := by
      have ha : 2 * t2 * L2 ≤ 2 * m * (12 * m ^ 2) := Nat.mul_le_mul (by omega) hL2_le
      have hc := Nat.mul_le_mul ha (show m + 1 ≤ 2 * m by omega)
      have hr : 2 * m * (12 * m ^ 2) * (2 * m) = 48 * m ^ 4 := by ring
      omega
    have h3 : 11 * L2 * (1 + t1 + 2 * t2) ≤ 528 * m ^ 3 := by
      have hc := Nat.mul_le_mul (show 11 * L2 ≤ 11 * (12 * m ^ 2) by omega) (show 1 + t1 + 2 * t2 ≤ 4 * m by omega)
      have hr : 11 * (12 * m ^ 2) * (4 * m) = 528 * m ^ 3 := by ring
      omega
    have h4 : 2 * L2 * (m + 1) ≤ 48 * m ^ 3 := by
      have hc := Nat.mul_le_mul (show 2 * L2 ≤ 2 * (12 * m ^ 2) by omega) (show m + 1 ≤ 2 * m by omega)
      have hr : 2 * (12 * m ^ 2) * (2 * m) = 48 * m ^ 3 := by ring
      omega
    omega
  have hlF' : sF ≤ sP + 12 * m ^ 2 := by
    have h1 : (2 * m + 1) * (m + 1) ≤ 6 * m ^ 2 := by nlinarith
    omega
  have hm25 : m ^ 2 ≤ m ^ 5 := Nat.pow_le_pow_right hm1 (by omega)
  have hm45 : m ^ 4 ≤ m ^ 5 := Nat.pow_le_pow_right hm1 (by omega)
  have htot : sF ≤ 5000 * m ^ 5 := by omega
  have h3_8 : 5000 ≤ (m + 2) ^ 8 := by
    calc 5000 ≤ 3 ^ 8 := by norm_num
      _ ≤ (m + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
  have hm5 : m ^ 5 ≤ (m + 2) ^ 6 := by
    calc m ^ 5 ≤ (m + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
      _ ≤ (m + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  calc sF ≤ 5000 * m ^ 5 := htot
    _ ≤ (m + 2) ^ 8 * (m + 2) ^ 6 := Nat.mul_le_mul h3_8 hm5
    _ = (m + 2) ^ 14 := (pow_add (m + 2) 8 6).symm

lemma cramer_rhs_lin {t1 t2 : Nat} (A2 : Fin t2 → Int) (B : Fin t2 → Int)
    (C : Fin t2 → Fin t1 → Int) (D : Fin t1 → Int) (E : Fin t2 → Int) :
    (∑ l : Fin t2, A2 l * B l) +
    (∑ idx1 : Fin t1, -(∑ l : Fin t2, A2 l * C l idx1) * D idx1) +
    (∑ l : Fin t2, (-A2 l) * E l) =
    ∑ l : Fin t2, A2 l * (B l - (∑ idx1 : Fin t1, C l idx1 * D idx1) - E l) := by
  have hswap : ∑ idx1 : Fin t1, -(∑ l : Fin t2, A2 l * C l idx1) * D idx1 =
      -(∑ l : Fin t2, A2 l * (∑ idx1 : Fin t1, C l idx1 * D idx1)) := by
    simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
    apply congrArg Neg.neg
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro l _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro idx1 _; ring
  rw [hswap]
  simp_rw [mul_sub, Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib]
  ring

lemma main_core (k m r : Nat) (A : Fin k → Fin m → Fin 3)
    (hr : 0 < r) (hrk : r ≤ k + 1) (hmlo : priceF (r - 1) ≤ m) (hmhi : r = k + 1 ∨ m < priceF r) :
    ∃ Q : List (Finset (Fin k) × (Fin k → Fin 3) × Fin 3),
      Q.length ≤ (3 * m + 1) * 3 ^ r ∧ (∀ q ∈ Q, q.1.card < r) ∧
      ∀ (v : Fin k → Fin 3) (z : Fin 3) (h : Nat), ∃ C : Circuit,
        let inputs := Q.length * (m + 1) + 2
        FanInTwo C ∧ ReadsBack inputs C ∧
        C.output < inputs + C.size ∧ C.size ≤ (m + 2) ^ 14 ∧
        ∀ b : Fin m → Fin 3,
          C.eval ((Q.map (fun q => List.ofFn (fun i : Fin (m + 1) =>
            (pinF A b q).testBit i.val))).flatten ++ [false, true]) = (freqF A b v z).testBit h := by
  have hm1 : 1 ≤ m := le_trans (priceF_pos (r - 1)) hmlo
  have h3r : 3 ^ r ≤ 9 * m ^ 2 := three_pow_le_nine_mul_sq hr hmlo
  let t1 := (posSupp1 A).card
  let e1 : Fin t1 ≃ {w : Fin k → Fin 3 // w ∈ posSupp1 A} := (Fintype.equivFinOfCardEq (by simp [t1])).symm
  let t2 := (posSupp2 A).card
  let e2 : Fin t2 ≃ {w : Fin k → Fin 3 // w ∈ posSupp2 A} := (Fintype.equivFinOfCardEq (by simp [t2])).symm
  have ht1_le : t1 ≤ m := posSupp1_card_le A
  have ht2_le : t2 ≤ m := posSupp2_card_le A
  rcases system1_exists_basis A hr hrk hmhi with ⟨u1, hu1_wt, hM1_det⟩
  rcases system2_exists_basis A hr hrk hmhi with ⟨u2, hu2_wt, hM2_det⟩
  let u1List : List (Fin k → Fin 3) := (List.finRange t1).map u1
  let u2List : List (Fin k → Fin 3) := (List.finRange t2).map u2
  let Q1 : List (Finset (Fin k) × (Fin k → Fin 3) × Fin 3) := (u1List.map (fun u => probesOf (supp3 u))).flatten
  let Q2 : List (Finset (Fin k) × (Fin k → Fin 3) × Fin 3) := (u2List.map (fun u => probesOf (supp3 u))).flatten
  let Q := Q1 ++ Q2
  have hQ1_le : Q1.length ≤ t1 * 3 ^ r := by
    have haux : ∀ (us : List (Fin k → Fin 3)), (∀ u ∈ us, wt3 u < r) →
        (us.map (fun u => probesOf (supp3 u))).flatten.length ≤ us.length * 3 ^ r := by
      intro us
      induction us with
      | nil => intro _; simp
      | cons u us ih =>
        intro hw
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
        have h1 : (probesOf (supp3 u)).length ≤ 3 ^ r := by
          rw [probesOf_length]; exact Nat.pow_le_pow_right (by omega) (hw u (by simp))
        have h2 := ih (fun u' hu' => hw u' (List.mem_cons_of_mem _ hu'))
        nlinarith
    have h1 := haux u1List (fun u hu => by rcases List.mem_map.mp hu with ⟨l, _, rfl⟩; exact hu1_wt l)
    simpa [Q1, u1List] using h1
  have hQ2_le : Q2.length ≤ t2 * 3 ^ r := by
    have haux : ∀ (us : List (Fin k → Fin 3)), (∀ u ∈ us, wt3 u < r) →
        (us.map (fun u => probesOf (supp3 u))).flatten.length ≤ us.length * 3 ^ r := by
      intro us
      induction us with
      | nil => intro _; simp
      | cons u us ih =>
        intro hw
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
        have h1 : (probesOf (supp3 u)).length ≤ 3 ^ r := by
          rw [probesOf_length]; exact Nat.pow_le_pow_right (by omega) (hw u (by simp))
        have h2 := ih (fun u' hu' => hw u' (List.mem_cons_of_mem _ hu'))
        nlinarith
    have h1 := haux u2List (fun u hu => by rcases List.mem_map.mp hu with ⟨l, _, rfl⟩; exact hu2_wt l)
    simpa [Q2, u2List] using h1
  have hQ_len : Q.length ≤ (3 * m + 1) * 3 ^ r := by
    simp only [Q, List.length_append]
    have h1 : t1 * 3 ^ r ≤ m * 3 ^ r := Nat.mul_le_mul_right _ ht1_le
    have h2 : t2 * 3 ^ r ≤ m * 3 ^ r := Nat.mul_le_mul_right _ ht2_le
    have h3 : m * 3 ^ r + m * 3 ^ r ≤ (3 * m + 1) * 3 ^ r := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hQ_card : ∀ q ∈ Q, q.1.card < r := by
    intro q hq
    simp only [Q, Q1, Q2, List.mem_append, List.mem_flatten, List.mem_map] at hq
    rcases hq with ⟨_, ⟨u, hu, rfl⟩, hqp⟩ | ⟨_, ⟨u, hu, rfl⟩, hqp⟩
    · rcases List.mem_map.mp hu with ⟨l, _, rfl⟩
      rw [(mem_probesOf_iff _ q).mp hqp |>.1]
      exact hu1_wt l
    · rcases List.mem_map.mp hu with ⟨l, _, rfl⟩
      rw [(mem_probesOf_iff _ q).mp hqp |>.1]
      exact hu2_wt l
  refine ⟨Q, hQ_len, hQ_card, fun v z h => ?_⟩
  let N := Q.length * (m + 1) + 2
  let w0 := Q.length * (m + 1)
  let w1 := Q.length * (m + 1) + 1
  by_cases hHv0 : histH A v = 0
  · refine ⟨⟨[], w0⟩, validCB_nil N |>.1, validCB_nil N |>.2, by dsimp only [w0, N, Circuit.size]; omega,
      by simp [Circuit.size], fun b => ?_⟩
    have hf0 : freqF A b v z = 0 := by
      have hs := freqF_sum_z A b v
      rcases fin3_cases z with rfl | rfl | rfl <;> omega
    rw [hf0, Nat.zero_testBit]
    exact inp_evalW_w0 A b Q []
  · let M1 : Matrix (Fin t1) (Fin t1) Int := Matrix.of (fun l idx => psi3 (dot3 (u1 l) (e1 idx).1))
    let M2 : Matrix (Fin t2) (Fin t2) Int := Matrix.of (fun l idx => multW (e2 idx).1 * phi3 (dot3 (u2 l) (e2 idx).1))
    have hM1_abs : ∀ i j : Fin t1, |M1 i j| ≤ (1 : Int) := by
      intro i j; simp only [M1, Matrix.of_apply]
      rcases fin3_cases (dot3 (u1 i) (e1 j).1) with h | h | h <;> rw [h] <;> decide
    have hM2_abs : ∀ i j : Fin t2, |M2 i j| ≤ (4 : Int) := by
      intro i j; simp only [M2, Matrix.of_apply]
      unfold multW
      split_ifs <;> (rcases fin3_cases (dot3 (u2 i) (e2 j).1) with h | h | h <;> rw [h] <;> decide)
    have hM1_det_le : |M1.det| ≤ (2 ^ (m * m) : Int) := by
      have h1 := det_abs_le M1 1 hM1_abs
      have h2 : t1.factorial ≤ m.factorial := Nat.factorial_le ht1_le
      have h3 : m.factorial ≤ 2 ^ (m * m) := factorial_le_two_pow_sq m
      simp only [Nat.cast_one, one_pow, mul_one] at h1
      exact le_trans h1 (by exact_mod_cast le_trans h2 h3)
    have hM2_det_le : |M2.det| ≤ (2 ^ (m * m + 2 * m) : Int) := by
      have h1 := det_abs_le M2 4 hM2_abs
      have h2 : t2.factorial ≤ 2 ^ (m * m) := le_trans (Nat.factorial_le ht2_le) (factorial_le_two_pow_sq m)
      have h3 : (4 : Nat) ^ t2 ≤ 2 ^ (2 * m) := by
        calc 4 ^ t2 ≤ 4 ^ m := Nat.pow_le_pow_right (by omega) ht2_le
          _ = (2 ^ 2) ^ m := by norm_num
          _ = 2 ^ (2 * m) := (pow_mul 2 2 m).symm
      have h4 : t2.factorial * 4 ^ t2 ≤ 2 ^ (m * m + 2 * m) := by
        rw [pow_add]; exact Nat.mul_le_mul h2 h3
      exact le_trans h1 (by exact_mod_cast h4)
    let L1 := m * m + 2 * m + 2
    let L2 := m * m + 5 * m + 6
    have hpow_m_le : (m : Int) ≤ (2 ^ m : Int) := by exact_mod_cast le_of_lt Nat.lt_two_pow_self
    have hM1_mul_bound : ∀ c : Int, |c| ≤ (m : Int) → |M1.det * c| < (2 ^ (L1 - 1) : Int) := by
      intro c hc
      rw [abs_mul]
      have h1 : |M1.det| * |c| ≤ (2 ^ (m * m) : Int) * (m : Int) :=
        mul_le_mul hM1_det_le hc (abs_nonneg c) (by positivity)
      have h2 : (2 ^ (m * m) : Int) * (m : Int) ≤ (2 ^ (m * m) : Int) * (2 ^ (2 * m) : Int) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : m ≤ 2 ^ (2 * m) := le_trans (le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by omega) (by omega))
        exact_mod_cast this
      have h3 : (2 ^ (m * m) : Int) * (2 ^ (2 * m) : Int) = (2 ^ (m * m + 2 * m) : Int) := by rw [pow_add]
      have h4 : (2 ^ (m * m + 2 * m) : Int) < (2 ^ (L1 - 1) : Int) := by
        have : 2 ^ (m * m + 2 * m) < 2 ^ (L1 - 1) := Nat.pow_lt_pow_right (by omega) (by dsimp only [L1]; omega)
        exact_mod_cast this
      linarith
    have hM2_mul_bound : ∀ c : Int, |c| ≤ (m : Int) → |M2.det * c| < (2 ^ (L2 - 1) : Int) := by
      intro c hc
      rw [abs_mul]
      have h1 : |M2.det| * |c| ≤ (2 ^ (m * m + 2 * m) : Int) * (m : Int) :=
        mul_le_mul hM2_det_le hc (abs_nonneg c) (by positivity)
      have h2 : (2 ^ (m * m + 2 * m) : Int) * (m : Int) ≤ (2 ^ (m * m + 2 * m) : Int) * (2 ^ (3 * m) : Int) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : m ≤ 2 ^ (3 * m) := le_trans (le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by omega) (by omega))
        exact_mod_cast this
      have h3 : (2 ^ (m * m + 2 * m) : Int) * (2 ^ (3 * m) : Int) = (2 ^ (m * m + 5 * m) : Int) := by
        rw [← pow_add]; congr 1; ring
      have h4 : (2 ^ (m * m + 5 * m) : Int) < (2 ^ (L2 - 1) : Int) := by
        have : 2 ^ (m * m + 5 * m) < 2 ^ (L2 - 1) := Nat.pow_lt_pow_right (by omega) (by dsimp only [L2]; omega)
        exact_mod_cast this
      linarith
    have hslice1_le : 0 + Q1.length ≤ Q.length := by simp [Q]
    have hslice1_eq : ∀ (i : Nat) (hi : i < Q1.length), Q[0 + i]'(by omega) = Q1[i]'hi :=
      fun i hi => by simp [Q, List.getElem_append_left hi]
    have hslice2_le : Q1.length + Q2.length ≤ Q.length := by simp [Q]
    have hslice2_eq : ∀ (i : Nat) (hi : i < Q2.length), Q[Q1.length + i]'(by omega) = Q2[i]'hi :=
      fun i hi => by simp [Q, List.getElem_append_right (Nat.le_add_right _ _)]
    rcases buildAllZ_spec A Q r u1List 0 [] (validCB_nil N)
      (fun u hu => by rcases List.mem_map.mp hu with ⟨l, _, rfl⟩; exact hu1_wt l) hslice1_le hslice1_eq with
      ⟨eZ1, lZ1, lenZ1, wbZ1, evZ1⟩
    set rZ1 := buildAllZ N w0 w1 m [] 0 u1List
    rcases buildAllZ_spec A Q r u2List Q1.length rZ1.1 eZ1.1
      (fun u hu => by rcases List.mem_map.mp hu with ⟨l, _, rfl⟩; exact hu2_wt l) hslice2_le hslice2_eq with
      ⟨eZ2, lZ2, lenZ2, wbZ2, evZ2⟩
    set rZ2 := buildAllZ N w0 w1 m rZ1.1 Q1.length u2List
    have hlenZ1 : rZ1.2.length = t1 := by simpa [u1List] using lenZ1
    have hlenZ2 : rZ2.2.length = t2 := by simpa [u2List] using lenZ2
    let stepAllD : List Gate × List (List Nat) → Fin t1 → List Gate × List (List Nat) :=
      fun st idx =>
        let adjRow := (List.finRange t1).map (fun l => M1.adjugate idx l)
        let rD := buildOneHotD N st.1 w0 w1 m L1 rZ1.2 M1.det adjRow
        (rD.1, st.2 ++ [rD.2])
    have hfoldAllD : ∀ (idxs : List (Fin t1)) (gs0 : List Gate) (acc : List (List Nat)),
        ValidCB N gs0 → Extends N rZ2.1 gs0 →
        (∀ ws ∈ acc, ∀ w ∈ ws, w < N + gs0.length) →
        Extends N gs0 (idxs.foldl stepAllD (gs0, acc)).1 ∧
        (idxs.foldl stepAllD (gs0, acc)).1.length ≤ gs0.length + idxs.length * (2 * t1 * L1 * (m + 1) + 22 * L1 * t1 + 2 * L1 * (2 * m + 1)) ∧
        (idxs.foldl stepAllD (gs0, acc)).2.length = acc.length + idxs.length ∧
        (∀ ws ∈ (idxs.foldl stepAllD (gs0, acc)).2, ∀ w ∈ ws, w < N + (idxs.foldl stepAllD (gs0, acc)).1.length) ∧
        ∀ (b : Fin m → Fin 3),
          let inp : List Bool :=
            (Q.map (fun q => List.ofFn (fun i : Fin (m + 1) => (pinF A b q).testBit i.val))).flatten ++ [false, true]
          ∀ (j : Nat) (hj : j < idxs.length) (c : Fin (2 * m + 1)),
            evalW (idxs.foldl stepAllD (gs0, acc)).1 inp (((idxs.foldl stepAllD (gs0, acc)).2.getD (acc.length + j) []).getD c.val w0) =
              decide (((c.val : Int) - (m : Int)) = oddD A b (e1 (idxs[j]'hj)).1) := by
      intro idxs
      induction idxs with
      | nil =>
        intro gs0 acc hv0 _ hacc
        exact ⟨Extends.refl hv0, by simp, by simp, hacc, fun _ _ hj => by simp at hj⟩
      | cons idx idxs ih =>
        intro gs0 acc hv0 he0 hacc
        set adjRow := (List.finRange t1).map (fun l => M1.adjugate idx l)
        have hM1_cramer : ∀ b : Fin m → Fin 3,
            (∑ l : Fin t1, (adjRow[l.val]'(by simp [adjRow])) *
              ((zCount A b (u1 l) 2 : Int) - (zCount A b (u1 l) 1 : Int))) =
            M1.det * oddD A b (e1 idx).1 := by
          intro b
          have hmv : ∀ l : Fin t1, (zCount A b (u1 l) 2 : Int) - (zCount A b (u1 l) 1 : Int) =
              ∑ j : Fin t1, M1 l j * oddD A b (e1 j).1 := by
            intro l
            rw [zCount_diff_eq_sum_oddD A b (u1 l), ← Finset.sum_coe_sort (posSupp1 A), ← Equiv.sum_comp e1]
            rfl
          have h1 : ∑ l : Fin t1, (adjRow[l.val]'(by simp [adjRow])) *
              ((zCount A b (u1 l) 2 : Int) - (zCount A b (u1 l) 1 : Int)) =
              Matrix.mulVec M1.adjugate (Matrix.mulVec M1 (fun j : Fin t1 => oddD A b (e1 j).1)) idx := by
            simp only [Matrix.mulVec, dotProduct, adjRow, List.getElem_map, finRange_getElem_fin]
            apply Finset.sum_congr rfl; intro l _; rw [hmv l]
          rw [h1, adjugate_mulVec_mulVec]
        rcases buildOneHotD_spec A u1 N gs0 hv0 (w0 := w0) (w1 := w1)
          (by dsimp only [w0, N]; omega) (by dsimp only [w1, N]; omega)
          L1 (by dsimp only [L1]; omega) rZ1.2 hlenZ1
          (fun p hp => ⟨fun w hw => by have := (wbZ1 p hp).1 w hw; have := eZ2.2.1; have := he0.2.1; omega,
                        fun w hw => by have := (wbZ1 p hp).2 w hw; have := eZ2.2.1; have := he0.2.1; omega⟩)
          M1.det hM1_det adjRow (by simp [adjRow, t1]) (fun b => oddD A b (e1 idx).1)
          (fun b => oddD_abs_le_m A b (e1 idx).1) hM1_cramer
          (fun b => hM1_mul_bound _ (oddD_abs_le_m A b (e1 idx).1))
          (fun c => hM1_mul_bound _ (by rw [abs_le]; have := c.isLt; omega)) with
          ⟨eD, lD, lenD, wbD, evD⟩
        set rD := buildOneHotD N gs0 w0 w1 m L1 rZ1.2 M1.det adjRow
        have hstepD : stepAllD (gs0, acc) idx = (rD.1, acc ++ [rD.2]) := rfl
        rw [List.foldl_cons, hstepD]
        rcases ih rD.1 (acc ++ [rD.2]) eD.1 (he0.trans eD)
          (fun ws hws => by
            simp only [List.mem_append, List.mem_singleton] at hws
            rcases hws with h1 | rfl
            · exact fun w hw => by have := hacc ws h1 w hw; have := eD.2.1; omega
            · exact wbD) with ⟨eR, lR, lenR, wbR, evR⟩
        refine ⟨eD.trans eR, ?_, by simp only [List.length_append, List.length_cons, List.length_nil] at lenR ⊢; omega, wbR, fun b j hj c => ?_⟩
        · simp only [List.length_cons]
          change rD.1.length ≤ gs0.length + 2 * t1 * L1 * (m + 1) + 22 * L1 * t1 + 2 * L1 * (2 * m + 1) at lD
          have hring : (idxs.length + 1) * (2 * t1 * L1 * (m + 1) + 22 * L1 * t1 + 2 * L1 * (2 * m + 1)) =
              idxs.length * (2 * t1 * L1 * (m + 1) + 22 * L1 * t1 + 2 * L1 * (2 * m + 1)) +
              2 * t1 * L1 * (m + 1) + 22 * L1 * t1 + 2 * L1 * (2 * m + 1) := by ring
          omega
        · set inp : List Bool :=
            (Q.map (fun q => List.ofFn (fun i : Fin (m + 1) => (pinF A b q).testBit i.val))).flatten ++ [false, true]
          have hinp_len : inp.length = N := inp_len_eq A b Q
          cases j with
          | zero =>
            simp only [Nat.add_zero, List.getElem_cons_zero]
            have hst_eq : ∀ (xs : List (Fin t1)) (g0 : List Gate) (a0 : List (List Nat)) (pos : Nat),
                pos < a0.length → (xs.foldl stepAllD (g0, a0)).2.getD pos [] = a0.getD pos [] := by
              intro xs; induction xs with
              | nil => intro _ _ _ _; rfl
              | cons y ys ihy =>
                intro g0 a0 pos hpos
                rw [List.foldl_cons]
                have hstep_y : stepAllD (g0, a0) y =
                    ((buildOneHotD N g0 w0 w1 m L1 rZ1.2 M1.det ((List.finRange t1).map (fun l => M1.adjugate y l))).1,
                     a0 ++ [(buildOneHotD N g0 w0 w1 m L1 rZ1.2 M1.det ((List.finRange t1).map (fun l => M1.adjugate y l))).2]) := rfl
                rw [hstep_y, ihy _ (a0 ++ _) pos (by simp; omega)]
                simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hpos]
            have hidx_eq : (idxs.foldl stepAllD (rD.1, acc ++ [rD.2])).2.getD acc.length [] = rD.2 := by
              rw [hst_eq idxs rD.1 (acc ++ [rD.2]) acc.length (by simp)]
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl acc.length),
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            rw [hidx_eq]
            have hcw_lt : rD.2.getD c.val w0 < N + rD.1.length :=
              list_getD_lt wbD (by dsimp only [w0, N]; omega)
            rw [eR.2.2 inp hinp_len _ hcw_lt]
            apply evD b inp hinp_len (inp_evalW_w0 A b Q gs0) (inp_evalW_w1 A b Q gs0) (fun l t => ?_) c
            have hlu1 : l.val < u1List.length := by simp only [u1List, List.length_map, List.length_finRange]; exact l.isLt
            have h1 := evZ1 b ⟨l.val, hlu1⟩ t
            have hgetu : u1List[(⟨l.val, hlu1⟩ : Fin u1List.length)] = u1 l := by simp [u1List]
            have hw1_lt : (rZ1.2[l.val]'(by omega)).1.getD t.val w0 < N + rZ1.1.length :=
              list_getD_lt (wbZ1 _ (List.getElem_mem _)).1 (by dsimp only [w0, N]; omega)
            have hw2_lt : (rZ1.2[l.val]'(by omega)).2.getD t.val w0 < N + rZ1.1.length :=
              list_getD_lt (wbZ1 _ (List.getElem_mem _)).2 (by dsimp only [w0, N]; omega)
            exact ⟨by rw [(eZ2.trans he0).2.2 inp hinp_len _ hw1_lt]; exact h1.1.trans (by rw [hgetu]),
                   by rw [(eZ2.trans he0).2.2 inp hinp_len _ hw2_lt]; exact h1.2.trans (by rw [hgetu])⟩
          | succ j =>
            have hj' : j < idxs.length := by simp at hj; omega
            have h := evR b j hj' c
            have hidx_eq : (acc ++ [rD.2]).length + j = acc.length + (j + 1) := by simp; omega
            simpa only [hidx_eq, List.getElem_cons_succ] using h
    rcases hfoldAllD (List.finRange t1) rZ2.1 [] eZ2.1 (Extends.refl eZ2.1) (by simp) with
      ⟨eAllD, lAllD, lenAllD, wbAllD, evAllD⟩
    set stAllD := (List.finRange t1).foldl stepAllD (rZ2.1, [])
    simp only [List.length_finRange, List.length_nil, Nat.zero_add] at lAllD lenAllD
    let v0 : Fin k → Fin 3 := if v = 0 then 0 else if isPos3 v then v else -v
    let z0 : Fin 3 := if v = 0 then z else if isPos3 v then z else -z
    have hv0_freq : ∀ b : Fin m → Fin 3, freqF A b v z = freqF A b v0 z0 := by
      intro b
      dsimp only [v0, z0]
      split_ifs with h0 _
      · subst h0; rfl
      · rfl
      · exact (freqF_neg A b v z).symm
    have hv0_hist : histH A v0 = histH A v := by
      dsimp only [v0]; split_ifs with h0 _
      · subst h0; rfl
      · rfl
      · exact histH_neg A v
    have hv0_pos_or_zero : v0 = 0 ∨ isPos3 v0 := by
      rcases isPos3_trichotomy v with rfl | hp | hn
      · left; simp [v0]
      · right; simp [v0, isPos3_not_zero hp, hp]
      · right
        have hne : v ≠ 0 := by intro h0; subst h0; rw [neg_zero] at hn; exact isPos3_not_zero hn rfl
        have hnp : ¬ isPos3 v := fun hp => isPos3_not_neg hp hn
        simp [v0, hne, hnp, hn]
    have hP_build : ∃ (gsP : List Gate) (pOneHot : List Nat),
        Extends N stAllD.1 gsP ∧
        gsP.length ≤ stAllD.1.length + t1 * L2 * (2 * m + 1) + 2 * t2 * L2 * (m + 1) +
          11 * L2 * (1 + t1 + 2 * t2) + 2 * L2 * (m + 1) ∧
        pOneHot.length = m + 1 ∧ (∀ w ∈ pOneHot, w < N + gsP.length) ∧
        ∀ (b : Fin m → Fin 3),
          let inp : List Bool :=
            (Q.map (fun q => List.ofFn (fun i : Fin (m + 1) => (pinF A b q).testBit i.val))).flatten ++ [false, true]
          ∀ c : Fin (m + 1), evalW gsP inp (pOneHot.getD c.val w0) = decide (c.val = pairP A b v0) := by
      by_cases hv2 : v0 ∈ posSupp2 A
      · let idx2 : Fin t2 := e2.symm ⟨v0, hv2⟩
        have hidx2_eq : (e2 idx2).1 = v0 := by simp [idx2]
        let constTerm : Int := ∑ l : Fin t2, M2.adjugate idx2 l *
          (∑ w : Fin k → Fin 3, if dot3 (u2 l) w = 0 then (histH A w : Int) else 0)
        let dCoeffs : List Int := (List.finRange t1).map (fun idx1 =>
          -(∑ l : Fin t2, M2.adjugate idx2 l * phi3 (dot3 (u2 l) (e1 idx1).1)))
        let zCoeffs : List Int := (List.finRange t2).map (fun l => -M2.adjugate idx2 l)
        have hM2_cramer : ∀ b : Fin m → Fin 3,
            constTerm +
            (∑ idx1 : Fin t1, (dCoeffs[idx1.val]'(by simp [dCoeffs])) * |oddD A b (e1 idx1).1|) +
            (∑ l : Fin t2, (zCoeffs[l.val]'(by simp [zCoeffs])) *
              ((zCount A b (u2 l) 1 : Int) + (zCount A b (u2 l) 2 : Int))) =
            M2.det * (pairP A b v0 : Int) := by
          intro b
          have hmv : ∀ l : Fin t2,
              (∑ w : Fin k → Fin 3, if dot3 (u2 l) w = 0 then (histH A w : Int) else 0) -
              (∑ idx1 : Fin t1, phi3 (dot3 (u2 l) (e1 idx1).1) * |oddD A b (e1 idx1).1|) -
              ((zCount A b (u2 l) 1 : Int) + (zCount A b (u2 l) 2 : Int)) =
              ∑ j : Fin t2, M2 l j * (pairP A b (e2 j).1 : Int) := by
            intro l
            have h1 := zCount_sum_eq_sum_pairP A b (u2 l)
            rw [← Finset.sum_coe_sort (posSupp2 A), ← Equiv.sum_comp e2] at h1
            rw [← Finset.sum_coe_sort (posSupp1 A), ← Equiv.sum_comp e1] at h1
            exact h1.symm
          have hlhs : constTerm +
              (∑ idx1 : Fin t1, (dCoeffs[idx1.val]'(by simp [dCoeffs])) * |oddD A b (e1 idx1).1|) +
              (∑ l : Fin t2, (zCoeffs[l.val]'(by simp [zCoeffs])) *
                ((zCount A b (u2 l) 1 : Int) + (zCount A b (u2 l) 2 : Int))) =
              ∑ l : Fin t2, M2.adjugate idx2 l *
                ((∑ w : Fin k → Fin 3, if dot3 (u2 l) w = 0 then (histH A w : Int) else 0) -
                 (∑ idx1 : Fin t1, phi3 (dot3 (u2 l) (e1 idx1).1) * |oddD A b (e1 idx1).1|) -
                 ((zCount A b (u2 l) 1 : Int) + (zCount A b (u2 l) 2 : Int))) := by
            simp only [dCoeffs, zCoeffs, List.getElem_map, finRange_getElem_fin]
            exact cramer_rhs_lin (fun l => M2.adjugate idx2 l)
              (fun l => ∑ w : Fin k → Fin 3, if dot3 (u2 l) w = 0 then (histH A w : Int) else 0)
              (fun l idx1 => phi3 (dot3 (u2 l) (e1 idx1).1))
              (fun idx1 => |oddD A b (e1 idx1).1|)
              (fun l => (zCount A b (u2 l) 1 : Int) + (zCount A b (u2 l) 2 : Int))
          rw [hlhs]
          have h2 : ∑ l : Fin t2, M2.adjugate idx2 l * (∑ j : Fin t2, M2 l j * (pairP A b (e2 j).1 : Int)) =
              Matrix.mulVec M2.adjugate (Matrix.mulVec M2 (fun j : Fin t2 => (pairP A b (e2 j).1 : Int))) idx2 := rfl
          simp_rw [hmv]
          rw [h2, adjugate_mulVec_mulVec, hidx2_eq]
        rcases buildOneHotP_spec A u2 N stAllD.1 eAllD.1 (w0 := w0) (w1 := w1)
          (by dsimp only [w0, N]; omega) (by dsimp only [w1, N]; omega)
          L2 (by dsimp only [L2]; omega) stAllD.2 lenAllD wbAllD rZ2.2 hlenZ2
          (fun p hp => ⟨fun w hw => by have := (wbZ2 p hp).1 w hw; have := eAllD.2.1; omega,
                        fun w hw => by have := (wbZ2 p hp).2 w hw; have := eAllD.2.1; omega⟩)
          M2.det constTerm hM2_det dCoeffs (by simp [dCoeffs, t1]) zCoeffs (by simp [zCoeffs, t2])
          (fun idx1 b => oddD A b (e1 idx1).1) (fun idx1 b => oddD_abs_le_m A b (e1 idx1).1)
          (fun b => pairP A b v0) hM2_cramer
          (fun b => hM2_mul_bound _ (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast pairP_le_m A b v0))
          (fun c => hM2_mul_bound _ (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; have := c.isLt; omega)) with
          ⟨eP, lP, lenP, wbP, evP⟩
        set rP := buildOneHotP N stAllD.1 w0 w1 m L2 stAllD.2 rZ2.2 M2.det constTerm dCoeffs zCoeffs
        refine ⟨rP.1, rP.2, eP, lP, lenP, wbP, fun b c => ?_⟩
        set inp : List Bool :=
          (Q.map (fun q => List.ofFn (fun i : Fin (m + 1) => (pinF A b q).testBit i.val))).flatten ++ [false, true]
        have hinp_len : inp.length = N := inp_len_eq A b Q
        apply evP b inp hinp_len (inp_evalW_w0 A b Q stAllD.1) (inp_evalW_w1 A b Q stAllD.1)
          (fun idx1 c' => by
            have h := evAllD b idx1.val (by rw [List.length_finRange]; exact idx1.isLt) c'
            simp only [List.length_nil, Nat.zero_add, List.getElem_finRange, Fin.val_cast] at h
            have hidx : idx1.val < stAllD.2.length := by rw [lenAllD]; exact idx1.isLt
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some] at h
            exact h)
          (fun l t => by
            have hlu2 : l.val < u2List.length := by simp only [u2List, List.length_map, List.length_finRange]; exact l.isLt
            have h1 := evZ2 b ⟨l.val, hlu2⟩ t
            have hgetu : u2List[(⟨l.val, hlu2⟩ : Fin u2List.length)] = u2 l := by simp [u2List]
            have hw1_lt : (rZ2.2[l.val]'(by omega)).1.getD t.val w0 < N + rZ2.1.length :=
              list_getD_lt (wbZ2 _ (List.getElem_mem _)).1 (by dsimp only [w0, N]; omega)
            have hw2_lt : (rZ2.2[l.val]'(by omega)).2.getD t.val w0 < N + rZ2.1.length :=
              list_getD_lt (wbZ2 _ (List.getElem_mem _)).2 (by dsimp only [w0, N]; omega)
            exact ⟨by rw [eAllD.2.2 inp hinp_len _ hw1_lt]; exact h1.1.trans (by rw [hgetu]),
                   by rw [eAllD.2.2 inp hinp_len _ hw2_lt]; exact h1.2.trans (by rw [hgetu])⟩) c
      · have hv_lt2 : histH A v0 < 2 := by
          by_contra hge
          apply hv2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hv0_pos_or_zero⟩
        let pConst : List Nat := List.ofFn (fun c : Fin (m + 1) => if c.val = 0 then w1 else w0)
        refine ⟨stAllD.1, pConst, Extends.refl eAllD.1, by omega, by simp [pConst], ?_, fun b c => ?_⟩
        · intro w hw
          simp only [pConst, List.mem_ofFn] at hw
          rcases hw with ⟨c, rfl⟩
          split_ifs <;> (dsimp only [w0, w1, N]; omega)
        · have hp0 : pairP A b v0 = 0 := pairP_eq_zero_of_histH_lt_two A b hv_lt2
          rw [hp0]
          have hget : pConst.getD c.val w0 = if c.val = 0 then w1 else w0 := by
            have hcl : c.val < pConst.length := by simp only [pConst, List.length_ofFn]; exact c.isLt
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcl, Option.getD_some]
            simp only [pConst, List.getElem_ofFn]
          rw [hget]
          by_cases hc0 : c.val = 0
          · simp only [hc0, ↓reduceIte, decide_true]
            exact inp_evalW_w1 A b Q stAllD.1
          · simp only [hc0, ↓reduceIte, decide_false]
            exact inp_evalW_w0 A b Q stAllD.1
    rcases hP_build with ⟨gsP, pOneHot, eP, lP, lenP, wbP, evP⟩
    let dTarget : List Nat :=
      if hmem : v0 ∈ posSupp1 A then stAllD.2.getD (e1.symm ⟨v0, hmem⟩).val []
      else List.ofFn (fun c : Fin (2 * m + 1) => if c.val = m then w1 else w0)
    have hdTarget_wb : ∀ w ∈ dTarget, w < N + gsP.length := by
      intro w hw
      dsimp only [dTarget] at hw
      split_ifs at hw with hmem
      · have hidx : (e1.symm ⟨v0, hmem⟩).val < stAllD.2.length := by rw [lenAllD]; exact (e1.symm _).isLt
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some] at hw
        have := wbAllD _ (List.getElem_mem hidx) w hw
        have := eP.2.1; omega
      · simp only [List.mem_ofFn] at hw
        rcases hw with ⟨c, rfl⟩
        split_ifs <;> (dsimp only [w0, w1, N]; omega)
    have hdTarget_ev : ∀ (b : Fin m → Fin 3),
        let inp : List Bool :=
          (Q.map (fun q => List.ofFn (fun i : Fin (m + 1) => (pinF A b q).testBit i.val))).flatten ++ [false, true]
        ∀ c : Fin (2 * m + 1),
          evalW gsP inp (dTarget.getD c.val w0) = decide (((c.val : Int) - (m : Int)) = oddD A b v0) := by
      intro b inp c
      have hinp_len : inp.length = N := inp_len_eq A b Q
      dsimp only [dTarget]
      by_cases hmem : v0 ∈ posSupp1 A
      · simp only [hmem, ↓reduceDIte]
        set idx1 := e1.symm ⟨v0, hmem⟩
        have hidx : idx1.val < stAllD.2.length := by rw [lenAllD]; exact idx1.isLt
        have hget : stAllD.2.getD idx1.val [] = stAllD.2[idx1.val]'hidx := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
        have hwlt : (stAllD.2.getD idx1.val []).getD c.val w0 < N + stAllD.1.length := by
          rw [hget]
          exact list_getD_lt (wbAllD _ (List.getElem_mem hidx)) (by dsimp only [w0, N]; omega)
        rw [eP.2.2 inp hinp_len _ hwlt]
        have h1 := evAllD b idx1.val (by rw [List.length_finRange]; exact idx1.isLt) c
        simp only [List.length_nil, Nat.zero_add, finRange_getElem_fin] at h1
        have heq1 : (e1 idx1).1 = v0 := by simp [idx1]
        simpa only [heq1] using h1
      · simp only [hmem, ↓reduceDIte]
        have hv0_eq0 : v0 = 0 := by
          rcases hv0_pos_or_zero with h0 | hp
          · exact h0
          · exfalso; apply hmem
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hp⟩
        rw [hv0_eq0, oddD_zero]
        have hcl : c.val < (List.ofFn (fun c' : Fin (2 * m + 1) => if c'.val = m then w1 else w0)).length := by
          rw [List.length_ofFn]; exact c.isLt
        have hget : (List.ofFn (fun c' : Fin (2 * m + 1) => if c'.val = m then w1 else w0)).getD c.val w0 =
            if c.val = m then w1 else w0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcl, Option.getD_some, List.getElem_ofFn]
        rw [hget]
        by_cases hcm : c.val = m
        · simp only [hcm, ↓reduceIte, sub_self, decide_true]
          exact inp_evalW_w1 A b Q gsP
        · have hne : ¬ (((c.val : Int) - (m : Int)) = 0) := by omega
          simp only [hcm, hne, ↓reduceIte, decide_false]
          exact inp_evalW_w0 A b Q gsP
    let fFromDP : Fin (2 * m + 1) → Fin (m + 1) → Nat := fun cd cp =>
      let dv : Int := (cd.val : Int) - (m : Int)
      let pv : Nat := cp.val
      if z0 = 0 then histH A v0 - dv.natAbs - 2 * pv
      else if z0 = 1 then pv + dv.toNat
      else pv + (-dv).toNat
    let allPairs : List (Fin (2 * m + 1) × Fin (m + 1)) :=
      ((List.finRange (2 * m + 1)).map (fun cd => (List.finRange (m + 1)).map (fun cp => (cd, cp)))).flatten
    let goodPairs := allPairs.filter (fun p => (fFromDP p.1 p.2).testBit h)
    let stepOut : List Gate × Nat → Fin (2 * m + 1) × Fin (m + 1) → List Gate × Nat :=
      fun st p =>
        let rA := cbAnd N st.1 (dTarget.getD p.1.val w0) (pOneHot.getD p.2.val w0)
        let rO := cbOr N rA.1 st.2 rA.2
        (rO.1, rO.2)
    have hfoldOut : ∀ (ps : List (Fin (2 * m + 1) × Fin (m + 1))) (gs0 : List Gate) (acc : Nat),
        ValidCB N gs0 → Extends N gsP gs0 → acc < N + gs0.length →
        Extends N gs0 (ps.foldl stepOut (gs0, acc)).1 ∧
        (ps.foldl stepOut (gs0, acc)).1.length = gs0.length + 2 * ps.length ∧
        (ps.foldl stepOut (gs0, acc)).2 < N + (ps.foldl stepOut (gs0, acc)).1.length ∧
        ∀ (x : List Bool), x.length = N →
          evalW (ps.foldl stepOut (gs0, acc)).1 x (ps.foldl stepOut (gs0, acc)).2 =
            (evalW gs0 x acc ||
              ps.any (fun p => evalW gsP x (dTarget.getD p.1.val w0) && evalW gsP x (pOneHot.getD p.2.val w0))) := by
      intro ps
      induction ps with
      | nil =>
        intro gs0 acc hv0 _ hacc
        exact ⟨Extends.refl hv0, by simp, hacc, fun x _ => by simp⟩
      | cons p ps ih =>
        intro gs0 acc hv0 he0 hacc
        have hd_lt : dTarget.getD p.1.val w0 < N + gsP.length :=
          list_getD_lt hdTarget_wb (by dsimp only [w0, N]; omega)
        have hp_lt : pOneHot.getD p.2.val w0 < N + gsP.length :=
          list_getD_lt wbP (by dsimp only [w0, N]; omega)
        rcases cbAnd_spec N gs0 hv0 (dTarget.getD p.1.val w0) (pOneHot.getD p.2.val w0)
          (by have := he0.2.1; omega) (by have := he0.2.1; omega) with ⟨eA, lA, wA, evA⟩
        set rA := cbAnd N gs0 (dTarget.getD p.1.val w0) (pOneHot.getD p.2.val w0)
        rcases cbOr_spec N rA.1 eA.1 acc rA.2 (by omega) wA with ⟨eO, lO, wO, evO⟩
        set rO := cbOr N rA.1 acc rA.2
        have hstepO : stepOut (gs0, acc) p = (rO.1, rO.2) := rfl
        rw [List.foldl_cons, hstepO]
        rcases ih rO.1 rO.2 eO.1 (he0.trans (eA.trans eO)) wO with ⟨eR, lR, wR, evR⟩
        refine ⟨(eA.trans eO).trans eR, by simp only [List.length_cons]; omega, wR, fun x hx => ?_⟩
        rw [evR x hx, evO x hx, eA.2.2 x hx acc hacc, evA x hx, he0.2.2 x hx _ hd_lt, he0.2.2 x hx _ hp_lt]
        simp only [List.any_cons, Bool.or_assoc]
    rcases hfoldOut goodPairs gsP w0 eP.1 (Extends.refl eP.1) (by dsimp only [w0, N]; omega) with
      ⟨eF, lF, wF, evF⟩
    set rFinal := goodPairs.foldl stepOut (gsP, w0)
    have hgood_len : goodPairs.length ≤ (2 * m + 1) * (m + 1) := by
      have h1 : goodPairs.length ≤ allPairs.length := List.length_filter_le _ _
      have h2 : allPairs.length = (2 * m + 1) * (m + 1) := by
        unfold allPairs
        rw [List.length_flatten, List.map_map]
        have hc : ((List.finRange (2 * m + 1)).map (List.length ∘ fun cd => (List.finRange (m + 1)).map (fun cp => (cd, cp)))) =
            List.replicate (2 * m + 1) (m + 1) := by apply List.ext_getElem <;> simp
        rw [hc, List.sum_replicate, smul_eq_mul]
      omega
    have hC_size : rFinal.1.length ≤ (m + 2) ^ 14 := by
      have hlenu1 : u1List.length = t1 := by simp [u1List]
      have hlenu2 : u2List.length = t2 := by simp [u2List]
      rw [hlenu1] at lZ1; simp only [List.length_nil, Nat.zero_add] at lZ1
      rw [hlenu2] at lZ2
      exact main_size_bound m r t1 t2 rZ1.1.length rZ2.1.length stAllD.1.length gsP.length rFinal.1.length
        goodPairs.length hm1 h3r ht1_le ht2_le lZ1 lZ2 lAllD lP lF hgood_len
    refine ⟨⟨rFinal.1, rFinal.2⟩, eF.1.1, eF.1.2, wF, hC_size, fun b => ?_⟩
    set inp : List Bool :=
      (Q.map (fun q => List.ofFn (fun i : Fin (m + 1) => (pinF A b q).testBit i.val))).flatten ++ [false, true]
    have hinp_len : inp.length = N := inp_len_eq A b Q
    have hew0_P : evalW gsP inp w0 = false := inp_evalW_w0 A b Q gsP
    change evalW rFinal.1 inp rFinal.2 = (freqF A b v z).testBit h
    rw [evF inp hinp_len, hew0_P, Bool.false_or, hv0_freq b, Bool.eq_iff_iff, List.any_eq_true]
    have hd_abs := oddD_abs_le_m A b v0
    have hp_le := pairP_le_m A b v0
    let cd0 : Fin (2 * m + 1) := ⟨(oddD A b v0 + (m : Int)).toNat, by rw [abs_le] at hd_abs; omega⟩
    let cp0 : Fin (m + 1) := ⟨pairP A b v0, by omega⟩
    have hcd0_val : (cd0.val : Int) - (m : Int) = oddD A b v0 := by
      dsimp only [cd0]; rw [abs_le] at hd_abs; omega
    have hf_match : fFromDP cd0 cp0 = freqF A b v0 z0 := by
      dsimp only [fFromDP, cp0]
      rw [hcd0_val]
      rcases fin3_cases z0 with hz0 | hz0 | hz0
      · simp only [hz0, ↓reduceIte]
        have h0 := freqF_zero_eq A b v0
        have hna : ((oddD A b v0).natAbs : Int) = |oddD A b v0| := Int.natCast_natAbs _
        omega
      · simp only [hz0, show ¬ ((1 : Fin 3) = 0) by decide, ↓reduceIte]
        exact (freqF_one_eq A b v0).symm
      · simp only [hz0, show ¬ ((2 : Fin 3) = 0) by decide, show ¬ ((2 : Fin 3) = 1) by decide, ↓reduceIte]
        exact (freqF_two_eq A b v0).symm
    constructor
    · rintro ⟨p, hpGood, hboth⟩
      simp only [goodPairs, List.mem_filter] at hpGood
      rw [Bool.and_eq_true, hdTarget_ev b p.1, evP b p.2, decide_eq_true_eq, decide_eq_true_eq] at hboth
      have hcd_eq : p.1 = cd0 := by
        apply Fin.ext; have := hboth.1; omega
      have hcp_eq : p.2 = cp0 := by
        apply Fin.ext; exact hboth.2
      rw [hcd_eq, hcp_eq, hf_match] at hpGood
      exact hpGood.2
    · intro hbit
      refine ⟨(cd0, cp0), ?_, ?_⟩
      · simp only [goodPairs, List.mem_filter, allPairs, List.mem_flatten, List.mem_map, List.mem_finRange]
        refine ⟨⟨(List.finRange (m + 1)).map (fun cp => (cd0, cp)), ⟨cd0, trivial, rfl⟩,
          List.mem_map.mpr ⟨cp0, List.mem_finRange cp0, rfl⟩⟩, ?_⟩
        rw [hf_match]; exact hbit
      · rw [Bool.and_eq_true, hdTarget_ev b cd0, evP b cp0, decide_eq_true_eq, decide_eq_true_eq]
        exact ⟨hcd0_val, rfl⟩

end

end PEqualNP.Outside.L_lib_1855_aux

theorem PEqualNP.Outside.L_lib_1855 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∃ D : Nat, ∀ (k m r : Nat) (A : Fin k → Fin m → Fin 3),
  let price := fun (b : Nat) =>
    if b = 0 then 1 else if b % 2 = 1 then 2^(b-1) else 3*2^(b-2)
  0 < r → r ≤ k+1 → price (r-1) ≤ m → (r = k+1 ∨ m < price r) →
  let Word := Fin k → Fin 3
  let Row := Fin m → Fin 3
  let Probe := Finset (Fin k) × Word × Fin 3
  let pin := fun (b : Row) (q : Probe) =>
    (Finset.univ.filter (fun s : Fin m → Bool =>
      (∑ j : Fin m, if s j then b j else -b j) = q.2.2 ∧
      ∀ i ∈ q.1, (∑ j : Fin m, if s j then A i j else -A i j) = q.2.1 i)).card
  let freq := fun (b : Row) (v : Word) (z : Fin 3) =>
    ∑ j : Fin m, ∑ sign : Bool, if (if sign then b j else -b j) = z ∧
      (∀ i, (if sign then A i j else -A i j) = v i) then (1 : Nat) else 0
  ∃ Q : List Probe, Q.length ≤ (3*m+1)*3^r ∧ (∀ q ∈ Q, q.1.card < r) ∧
    ∀ (v : Word) (z : Fin 3) (h : Nat), ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      let inputs := Q.length*(m+1)+2
      PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
      C.output < inputs+C.size ∧ C.size ≤ (m+2)^D ∧
      ∀ b : Row, C.eval ((Q.map (fun q => List.ofFn (fun i : Fin (m+1) =>
        (pin b q).testBit i.val))).flatten ++ [false,true]) = (freq b v z).testBit h := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  refine ⟨14, fun k m r A hr hrk hmlo hmhi => ?_⟩
  have hprice_eq : ∀ b : Nat,
      (if b = 0 then 1 else if b % 2 = 1 then 2 ^ (b - 1) else 3 * 2 ^ (b - 2)) =
        PEqualNP.Outside.L_lib_1855_aux.priceF b := by
    intro b
    unfold PEqualNP.Outside.L_lib_1855_aux.priceF
    split_ifs <;> rfl
  have hmlo' : PEqualNP.Outside.L_lib_1855_aux.priceF (r - 1) ≤ m := by
    simpa only [hprice_eq] using hmlo
  have hmhi' : r = k + 1 ∨ m < PEqualNP.Outside.L_lib_1855_aux.priceF r := by
    simpa only [hprice_eq] using hmhi
  rcases PEqualNP.Outside.L_lib_1855_aux.main_core k m r A hr hrk hmlo' hmhi' with
    ⟨Q, hQ_len, hQ_card, hQ_ev⟩
  refine ⟨Q, hQ_len, hQ_card, fun v z h => ?_⟩
  rcases hQ_ev v z h with ⟨C, hfit, hrb, hout, hsz, hev⟩
  refine ⟨C, hfit, hrb, hout, hsz, fun b => ?_⟩
  dsimp only
  have hpin_eq : ∀ q : Finset (Fin k) × (Fin k → Fin 3) × Fin 3,
      (Finset.univ.filter (fun s : Fin m → Bool =>
        (∑ j : Fin m, if s j then b j else -b j) = q.2.2 ∧
        ∀ i ∈ q.1, (∑ j : Fin m, if s j then A i j else -A i j) = q.2.1 i)).card =
      PEqualNP.Outside.L_lib_1855_aux.pinF A b q := by
    intro q
    unfold PEqualNP.Outside.L_lib_1855_aux.pinF
    apply congrArg Finset.card
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hb, hA⟩
      refine ⟨(Finset.sum_congr rfl (fun j _ => by split_ifs <;> rfl)).symm.trans hb,
        fun i hi => (Finset.sum_congr rfl (fun j _ => by split_ifs <;> rfl)).symm.trans (hA i hi)⟩
    · rintro ⟨hb, hA⟩
      refine ⟨(Finset.sum_congr rfl (fun j _ => by split_ifs <;> rfl)).trans hb,
        fun i hi => (Finset.sum_congr rfl (fun j _ => by split_ifs <;> rfl)).trans (hA i hi)⟩
  have hfreq_eq : (∑ j : Fin m, ∑ sign : Bool,
      if (if sign then b j else -b j) = z ∧ (∀ i, (if sign then A i j else -A i j) = v i)
      then (1 : Nat) else 0) = PEqualNP.Outside.L_lib_1855_aux.freqF A b v z := by
    unfold PEqualNP.Outside.L_lib_1855_aux.freqF
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro sign _
    split_ifs <;> rfl
  rw [hfreq_eq]
  simpa only [hpin_eq] using hev b
