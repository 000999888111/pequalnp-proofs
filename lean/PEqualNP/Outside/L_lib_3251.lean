import Mathlib

open scoped BigOperators

namespace PEqualNP.Outside.L_lib_3251

def normalize {d m : ℕ} (x : Bool × (Fin d → Fin m → Bool)) (i : Fin d) (j : Fin m) : Bool :=
  Bool.xor x.1 (x.2 i j)

lemma yes_iff {d m : ℕ} (x y : Bool × (Fin d → Fin m → Bool)) (i : Fin d) :
    (∃ f : Bool, x.1 ≠ Bool.xor y.1 f ∧ ∀ j, x.2 i j ≠ Bool.xor (y.2 i j) f) ↔
      normalize x i = normalize y i := by
  constructor
  · rintro ⟨f, hf, h⟩
    funext j
    have hj := h j
    unfold normalize
    generalize x.1 = a at *
    generalize y.1 = b at *
    generalize x.2 i j = c at *
    generalize y.2 i j = e at *
    cases a <;> cases b <;> cases c <;> cases e <;> cases f <;> simp_all
  · intro h
    refine ⟨!(Bool.xor x.1 y.1), ?_, ?_⟩
    · cases x.1 <;> cases y.1 <;> decide
    · intro j
      have hj := congrFun h j
      unfold normalize at hj
      generalize x.1 = a at *
      generalize y.1 = b at *
      generalize x.2 i j = c at *
      generalize y.2 i j = e at *
      cases a <;> cases b <;> cases c <;> cases e <;> simp_all

noncomputable def count {Z : Type*} [Fintype Z] (p : Z → Prop) : ℚ := by
  classical
  exact ∑ z, if p z then 1 else 0

lemma count_eq_card {Z : Type*} [Fintype Z] (p : Z → Prop) [DecidablePred p] :
    count p = ((Finset.univ.filter p).card : ℚ) := by
  classical
  unfold count
  rw [← Finset.sum_boole p Finset.univ]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : p z <;> simp [h]

lemma filter_classical {Z : Type*} (s : Finset Z) (p : Z → Prop)
    [inst : DecidablePred p] :
    @Finset.filter Z p inst s = @Finset.filter Z p (fun z => Classical.propDecidable (p z)) s := by
  ext z
  simp only [Finset.mem_filter]

lemma decide_classical (p : Prop) [inst : Decidable p] :
    @decide p inst = @decide p (Classical.propDecidable p) :=
  congrArg (@decide p) (Subsingleton.elim _ _)

lemma count_split {Z : Type*} [Fintype Z] (p r : Z → Prop) :
    count (fun z => p z ∧ r z) + count (fun z => p z ∧ ¬ r z) = count p := by
  classical
  rw [count, count, count, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hp : p z <;> by_cases hr : r z <;> simp [hp, hr]

noncomputable def avoid {Z D A : Type*} [Fintype Z] (a : Z → D → A)
    (S : Finset D) (p : Z → Prop) (v : D → A) : ℚ :=
  count (fun z => p z ∧ ∀ j ∈ S, a z j ≠ v j)

lemma sum_avoid_insert {Z D A : Type*} [Fintype Z] [Fintype A] [DecidableEq D]
    (a : Z → D → A) (S : Finset D) (i : D) (hi : i ∉ S)
    (p : Z → Prop) (v : D → A) :
    (∑ b : A, avoid a (insert i S) p (Function.update v i b)) =
      ((Fintype.card A : ℚ) - 1) * avoid a S p v := by
  classical
  unfold avoid count
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  have hpred (b : A) :
      (p z ∧ ∀ j ∈ insert i S, a z j ≠ Function.update v i b j) ↔
        (p z ∧ ∀ j ∈ S, a z j ≠ v j) ∧ a z i ≠ b := by
    simp only [Finset.forall_mem_insert, Function.update_self]
    have hupdate (j : D) (hj : j ∈ S) : Function.update v i b j = v j := by
      apply Function.update_of_ne
      intro e
      subst j
      exact hi hj
    simp +contextual only [hupdate]
    tauto
  simp only [hpred]
  by_cases h : p z ∧ ∀ j ∈ S, a z j ≠ v j
  · rw [ite_eq_left h, mul_one]
    have hb (b : A) : (if a z i ≠ b then (1 : ℚ) else 0) =
        1 - (if b = a z i then 1 else 0) := by
      by_cases e : b = a z i <;> simp [e, eq_comm]
    calc
      _ = ∑ b : A, (if a z i ≠ b then (1 : ℚ) else 0) := by
        apply Finset.sum_congr rfl
        intro b _
        by_cases he : a z i = b
        · simp [he]
        · exact (ite_eq_left ⟨h, he⟩).trans (ite_eq_left he).symm
      _ = _ := by simp [hb, Finset.sum_sub_distrib]
  · rw [ite_eq_right h, mul_zero]
    exact Finset.sum_eq_zero (fun b _ => ite_eq_right (fun he => h he.1))

lemma avoidance_inversion {Z D A : Type*} [Fintype Z] [Fintype A]
    (a : Z → D → A) (hq : 1 < Fintype.card A) (S : Finset D) (p : Z → Prop)
    (c : ℚ) (h : ∀ v, avoid a S p v = ((Fintype.card A : ℚ) - 1)^S.card * c) :
    ∀ v : D → A, count (fun z => p z ∧ ∀ j ∈ S, a z j = v j) = c := by
  classical
  induction S using Finset.induction_on generalizing p with
  | empty =>
    intro v
    simpa [avoid] using h v
  | @insert i S hi ih =>
    intro v
    let q : ℚ := Fintype.card A
    have hq' : 0 < q - 1 := by
      apply sub_pos.mpr
      dsimp [q]
      exact_mod_cast hq
    have hsum (w : D → A) : avoid a S p w = q * ((q - 1)^S.card * c) := by
      have hs := sum_avoid_insert a S i hi p w
      simp only [h, Finset.card_insert_of_notMem hi, pow_succ, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul] at hs
      change q * (((q - 1)^S.card * (q - 1)) * c) = (q - 1) * avoid a S p w at hs
      apply mul_left_cancel₀ hq'.ne'
      linear_combination -hs
    have hfixed (w : D → A) :
        avoid a S (fun z => p z ∧ a z i = v i) w = (q - 1)^S.card * c := by
      let w' := Function.update w i (v i)
      have h0 : avoid a S p w' = avoid a S p w := by
        unfold avoid
        congr 1
        funext z
        congr 1
        apply propext
        apply forall₂_congr
        intro j hj
        have hji : j ≠ i := by
          intro e
          subst j
          exact hi hj
        dsimp only [w']
        rw [Function.update_of_ne hji]
      have h1 : avoid a (insert i S) p w' =
          count (fun z => (p z ∧ ∀ j ∈ S, a z j ≠ w j) ∧ a z i ≠ v i) := by
        unfold avoid
        congr 1
        funext z
        apply propext
        simp only [Finset.forall_mem_insert, w', Function.update_self]
        have hupdate (j : D) (hj : j ∈ S) :
            Function.update w i (v i) j = w j := by
          apply Function.update_of_ne
          intro e
          subst j
          exact hi hj
        simp +contextual only [hupdate]
        tauto
      have hs := count_split (fun z => p z ∧ ∀ j ∈ S, a z j ≠ w j)
        (fun z => a z i = v i)
      have he : count (fun z => (p z ∧ ∀ j ∈ S, a z j ≠ w j) ∧ a z i = v i) =
          avoid a S (fun z => p z ∧ a z i = v i) w := by
        unfold avoid
        congr 1
        funext z
        apply propext
        tauto
      rw [he, ← h1, h w'] at hs
      change _ + ((q - 1)^(insert i S).card * c) = avoid a S p w at hs
      rw [Finset.card_insert_of_notMem hi, pow_succ, hsum] at hs
      linear_combination hs
    have hv := ih (fun z => p z ∧ a z i = v i) hfixed v
    rw [← hv]
    congr 1
    funext z
    apply propext
    simp only [Finset.forall_mem_insert]
    tauto

lemma scaled_cell_bound {c x b : ℝ} {d t : ℕ}
    (hd : 0 < d) (ht : 0 < t) (hc : 0 ≤ c) (hx : 0 ≤ x) (hb : 0 ≤ b)
    (hcx : c ≤ x^d) (w : ℝ) (hw : 0 < w) (hw' : w < 1)
    (hav : w * x + (1-w) * b = 1)
    (hr : (w / (1-w)) * (t : ℝ) < (d : ℝ)) :
    let p := (w / (1-w)) * (t : ℝ) / (d : ℝ)
    c * b^t ≤ (1-p)*c + p ∧
      (c * b^t = (1-p)*c + p → c = 1 ∧ x = 1 ∧ b = 1) := by
  dsimp only
  let r := (w / (1-w)) * (t : ℝ)
  let p := r / (d : ℝ)
  change c * b^t ≤ (1-p)*c + p ∧
    (c * b^t = (1-p)*c + p → c = 1 ∧ x = 1 ∧ b = 1)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hw₀ : 0 < 1-w := sub_pos.mpr hw'
  have hr₀ : 0 < r := mul_pos (div_pos hw hw₀) ht'
  have hp : 0 < p := div_pos hr₀ hd'
  have hp' : 0 < 1-p := sub_pos.mpr ((div_lt_one hd').mpr hr)
  have hill := Real.geom_mean_le_arith_mean2_weighted hw.le hw₀.le hx hb
    (show w + (1-w) = 1 by ring)
  rw [hav] at hill
  have hexp : (1-w) * ((t : ℝ) / (1-w)) = (t : ℝ) := by
    field_simp
  have hexp' : w * ((t : ℝ) / (1-w)) = r := by dsimp [r]; ring
  have hill' := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hb _))
    hill (div_nonneg ht'.le hw₀.le)
  rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg hx _) (Real.rpow_nonneg hb _),
    ← Real.rpow_mul hx, ← Real.rpow_mul hb, hexp, hexp', Real.rpow_natCast] at hill'
  have hcp := Real.rpow_le_rpow hc hcx hp.le
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, show (d : ℝ) * p = r by
    dsimp [p]; field_simp] at hcp
  have hmiddle : c ^ p * b ^ t ≤ 1 :=
    (mul_le_mul_of_nonneg_right hcp (pow_nonneg hb _)).trans hill'
  have hdecomp : c ^ (1-p) * c ^ p = c := by
    rw [← Real.rpow_add_of_nonneg hc hp'.le hp.le, sub_add_cancel, Real.rpow_one]
  have hfirst : c * b^t ≤ c ^ (1-p) := by
    calc
      c * b^t = c ^ (1-p) * (c ^ p * b^t) := by rw [← mul_assoc, hdecomp]
      _ ≤ _ := by simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left hmiddle (Real.rpow_nonneg hc (1-p)))
  have hsecond := Real.geom_mean_le_arith_mean2_weighted hp'.le hp.le hc zero_le_one
    (show (1-p)+p = 1 by ring)
  rw [Real.one_rpow, mul_one, mul_one] at hsecond
  refine ⟨hfirst.trans hsecond, fun heq => ?_⟩
  have heq' : c ^ (1-p) = (1-p)*c+p := le_antisymm hsecond (heq ▸ hfirst)
  have hc₁ : c = 1 := by
    apply (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hp' hp hc zero_le_one
      (show (1-p)+p = 1 by ring)).mp
    simpa only [Real.one_rpow, mul_one] using heq'
  have hb₁pow : b^t = 1 := by rw [hc₁] at heq; linarith
  have hb₁ : b = 1 := by
    apply (pow_left_inj₀ hb zero_le_one ht.ne').mp
    simpa only [one_pow] using hb₁pow
  exact ⟨hc₁, by rw [hb₁] at hav; nlinarith, hb₁⟩

lemma product_le_average_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    x^k * y ≤ (((k : ℝ) * x + y) / (k+1))^(k+1) := by
  let n : ℝ := (k : ℝ) + 1
  have hn : 0 < n := by positivity
  have h := Real.geom_mean_le_arith_mean2_weighted
    (show 0 ≤ (k : ℝ)/n by positivity) (show 0 ≤ 1/n by positivity) hx hy
    (show (k : ℝ)/n + 1/n = 1 by rw [← add_div]; exact div_self hn.ne')
  have h' := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _))
    h hn.le
  rw [Real.mul_rpow (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _),
    ← Real.rpow_mul hx, ← Real.rpow_mul hy,
    div_mul_cancel₀ _ hn.ne', div_mul_cancel₀ _ hn.ne',
    Real.rpow_natCast, Real.rpow_one] at h'
  have he : (k : ℝ)/n*x + 1/n*y = ((k : ℝ)*x+y)/n := by ring
  rw [he, show n = ((k+1 : ℕ) : ℝ) by simp [n], Real.rpow_natCast] at h'
  simpa only [Nat.cast_add, Nat.cast_one] using h'

noncomputable def mean {D : Type*} (s : Finset D) (f : D → ℝ) : ℝ :=
  (∑ i ∈ s, f i) / s.card

lemma sum_products_insert {D : Type*} [DecidableEq D]
    (s : Finset D) (f : D → ℝ) (i : D) (hi : i ∉ s) (k : ℕ) :
    (∑ T ∈ (insert i s).powersetCard (k+1), ∏ j ∈ T, f j) =
      (∑ T ∈ s.powersetCard (k+1), ∏ j ∈ T, f j) +
        f i * (∑ T ∈ s.powersetCard k, ∏ j ∈ T, f j) := by
  have hnot (T : Finset D) (hT : T ∈ s.powersetCard k) : i ∉ T :=
    fun h => hi ((Finset.mem_powersetCard.mp hT).1 h)
  have hd : Disjoint (s.powersetCard (k+1)) ((s.powersetCard k).image (insert i)) := by
    apply Finset.disjoint_left.mpr
    intro T hT him
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp him
    exact hi ((Finset.mem_powersetCard.mp hT).1 (Finset.mem_insert_self _ _))
  rw [Finset.powersetCard_succ_insert hi, Finset.sum_union hd, Finset.sum_image, Finset.mul_sum]
  · congr 1
    exact Finset.sum_congr rfl (fun T hT => Finset.prod_insert (hnot T hT))
  · intro T hT U hU he
    simpa [Finset.erase_insert (hnot T hT), Finset.erase_insert (hnot U hU)] using
      congrArg (fun V : Finset D => V.erase i) he

lemma sum_products_le_choose_mean {D : Type*} (s : Finset D) (f : D → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (k : ℕ) :
    (∑ T ∈ s.powersetCard k, ∏ i ∈ T, f i) ≤ (s.card.choose k : ℝ) * (mean s f)^k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k =>
      have h : (∅ : Finset D).powersetCard (k+1) = ∅ := by
        apply Finset.card_eq_zero.mp
        simp [Finset.card_powersetCard]
      simp [h]
  | @insert i s hi ih =>
    cases k with
    | zero => simp
    | succ k =>
      by_cases hk : k ≤ s.card
      · let n := s.card
        let x := mean s f
        let y := f i
        let C : ℝ := (n+1).choose (k+1)
        let A : ℝ := n.choose (k+1)
        let B : ℝ := n.choose k
        have hx : 0 ≤ x := div_nonneg (Finset.sum_nonneg fun j hj => hf j (Finset.mem_insert_of_mem hj))
          (by positivity)
        have hy : 0 ≤ y := hf i (Finset.mem_insert_self _ _)
        have hC : 0 ≤ C := by positivity
        have hA : A * ((n : ℝ)+1) = C * ((n : ℝ)-(k : ℝ)) := by
          have hn : n+1-(k+1) = n-k := by omega
          have h := Nat.choose_mul_succ_eq n (k+1)
          rw [hn] at h
          dsimp [A, C]
          exact_mod_cast h
        have hB : B * ((n : ℝ)+1) = C * ((k : ℝ)+1) := by
          have hpas : C = B + A := by
            dsimp [C, B, A]
            exact_mod_cast Nat.choose_succ_succ' n k
          nlinarith [mul_add C ((n : ℝ)-(k : ℝ)) ((k : ℝ)+1),
            mul_nonneg hC (show 0 ≤ (n : ℝ) by positivity)]
        let L := (((n : ℝ)-(k : ℝ))*x + ((k : ℝ)+1)*y)/((n : ℝ)+1)
        have hL : 0 ≤ L := by
          apply div_nonneg (add_nonneg
            (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hk)) hx)
            (mul_nonneg (by positivity) hy)) (by positivity)
        have hmean : (((k : ℝ)*x + L)/((k : ℝ)+1)) = mean (insert i s) f := by
          have hs : (n : ℝ)*x = ∑ j ∈ s, f j := by
            by_cases hn : n = 0
            · have he : s = ∅ := Finset.card_eq_zero.mp hn
              simp [n, he]
            · rw [mul_comm]
              exact div_mul_cancel₀ _ (by exact_mod_cast hn)
          simp only [mean, Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add,
            Nat.cast_one]
          change _ = (y + ∑ j ∈ s, f j)/((n : ℝ)+1)
          rw [← hs]
          dsimp only [L]
          field_simp
          ring
        have hcomb : (A*x+B*y) = C*L := by
          dsimp only [L]
          rw [← mul_div_assoc]
          have hn : 0 < (n : ℝ)+1 := by positivity
          apply (eq_div_iff hn.ne').mpr
          calc
            (A*x+B*y)*((n : ℝ)+1) =
                (A*((n : ℝ)+1))*x + (B*((n : ℝ)+1))*y := by ring
            _ = _ := by rw [hA, hB]; ring
        have hrec (l : ℕ) := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)) l
        rw [Finset.card_insert_of_notMem hi]
        rw [sum_products_insert s f i hi]
        change _ ≤ C * (mean (insert i s) f)^(k+1)
        calc
          _ ≤ A*x^(k+1) + y*(B*x^k) := by
            exact add_le_add (hrec (k+1)) (mul_le_mul_of_nonneg_left (hrec k) hy)
          _ = C * (x^k*L) := by
            calc
              _ = x^k * (A*x+B*y) := by rw [pow_succ]; ring
              _ = _ := by rw [hcomb]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hmean ▸ product_le_average_pow hx hL k) hC
      · have hlt : (insert i s).card < k+1 := by
          rw [Finset.card_insert_of_notMem hi]
          omega
        have he : (insert i s).powersetCard (k+1) = ∅ := by
          apply Finset.card_eq_zero.mp
          rw [Finset.card_powersetCard, Nat.choose_eq_zero_of_lt hlt]
        simp [he, Nat.choose_eq_zero_of_lt hlt]

lemma rpow_prod {D : Type*} (s : Finset D) (f : D → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i)^r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfs : ∀ j ∈ s, 0 ≤ f j := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Real.mul_rpow
      (hf i (Finset.mem_insert_self _ _)) (Finset.prod_nonneg hfs), ih hfs]

lemma product_le_mean {D : Type*} (s : Finset D) (hs : 0 < s.card)
    (f : D → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ≤ (mean s f)^s.card ∧
      ((∏ i ∈ s, f i) = (mean s f)^s.card → ∀ i ∈ s, f i = mean s f) := by
  have hs' : 0 < (s.card : ℝ) := by exact_mod_cast hs
  have hw : 0 < 1 / (s.card : ℝ) := one_div_pos.mpr hs'
  have hsum : (∑ _ ∈ s, 1 / (s.card : ℝ)) = 1 := by
    simp [nsmul_eq_mul, hs'.ne']
  have hm : (∑ i ∈ s, (1 / (s.card : ℝ)) * f i) = mean s f := by
    rw [← Finset.mul_sum, mean, one_div, div_eq_mul_inv, mul_comm]
  have hm₀ : 0 ≤ mean s f := div_nonneg (Finset.sum_nonneg hf) hs'.le
  have h := Real.geom_mean_le_arith_mean_weighted s (fun _ => 1 / (s.card : ℝ)) f
    (fun _ _ => hw.le) hsum hf
  change (∏ i ∈ s, f i ^ (1/(s.card : ℝ))) ≤ _ at h
  rw [hm, ← rpow_prod s f hf] at h
  have h' := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.prod_nonneg hf) _) h hs'.le
  rw [← Real.rpow_mul (Finset.prod_nonneg hf), div_mul_cancel₀ _ hs'.ne',
    Real.rpow_one, Real.rpow_natCast] at h'
  refine ⟨h', fun he => ?_⟩
  rw [← hm]
  apply (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' s
    (fun _ => 1 / (s.card : ℝ)) f (fun _ _ => hw) hsum hf).mp
  rw [hm, ← rpow_prod s f hf, he, ← Real.rpow_natCast, ← Real.rpow_mul hm₀,
    mul_div_cancel₀ _ hs'.ne', Real.rpow_one]

noncomputable def projection {D A : Type*} (S : Finset (D → A)) (i : D) : Finset A := by
  classical
  exact S.image (fun x => x i)

lemma mem_projection {D A : Type*} (S : Finset (D → A)) (i : D) (a : A) :
    a ∈ projection S i ↔ ∃ x ∈ S, x i = a := by
  classical
  exact Finset.mem_image

lemma cell_subset_box {D A : Type*} [Fintype D] [DecidableEq D] (S : Finset (D → A)) :
    S ⊆ Fintype.piFinset (projection S) := by
  intro x hx
  exact Fintype.mem_piFinset.mpr (fun i => (mem_projection S i (x i)).mpr ⟨x, hx, rfl⟩)

noncomputable def score {D A : Type*} [Fintype D] [Fintype A]
    (S : Finset (D → A)) (t : ℕ) : ℝ :=
  (S.card : ℝ) * ∑ T ∈ (Finset.univ : Finset D).powersetCard t,
    ∏ i ∈ T, ((Fintype.card A : ℝ) - (projection S i).card)

noncomputable def cellWeight (N d t : ℕ) : ℝ := 2 / ((N : ℝ)-2) * t / d

set_option maxHeartbeats 800000 in
lemma score_bound {D A : Type*} [Fintype D] [Fintype A] (S : Finset (D → A))
    (t : ℕ) (ht : 0 < t) (htd : t < Fintype.card D) (hA : 4 ≤ Fintype.card A) :
    let d := Fintype.card D
    let N := Fintype.card A
    let p := cellWeight N d t
    let bound := (d.choose t : ℝ) * ((N : ℝ)-2)^t * ((1-p)*S.card + p*2^d)
    score S t ≤ bound ∧ (score S t = bound →
      S.card = 2^d ∧ ∀ i, (projection S i).card = 2) := by
  classical
  dsimp only
  let d := Fintype.card D
  let N := Fintype.card A
  let p := cellWeight N d t
  let n : ℝ := N
  let U : Finset D := Finset.univ
  let g (i : D) := (projection S i).card / (2 : ℝ)
  let f (i : D) := (n-(projection S i).card)/(n-2)
  let c := (S.card : ℝ)/2^d
  let x := mean U g
  let b := mean U f
  let w := 2/n
  have hd : 0 < d := by omega
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hn : 4 ≤ n := by dsimp [n, N]; exact_mod_cast hA
  have hn₀ : 0 < n := by linarith
  have hn₂ : 0 < n-2 := by linarith
  have hp2 : 0 < (2 : ℝ)^d := by positivity
  have hdt : (t : ℝ) < (d : ℝ) := by exact_mod_cast htd
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hg (i : D) : 0 ≤ g i := by dsimp [g]; positivity
  have hf (i : D) : 0 ≤ f i := by
    apply div_nonneg (sub_nonneg.mpr ?_) hn₂.le
    dsimp [n, N]
    exact_mod_cast Finset.card_le_univ (projection S i)
  have hx : 0 ≤ x := div_nonneg (Finset.sum_nonneg (fun i _ => hg i)) (by positivity)
  have hb : 0 ≤ b := div_nonneg (Finset.sum_nonneg (fun i _ => hf i)) (by positivity)
  have hw : 0 < w := div_pos (by norm_num) hn₀
  have hw' : w < 1 := (div_lt_one hn₀).mpr (by linarith)
  have hwrat : w/(1-w) = 2/(n-2) := by
    have e : 1-w = (n-2)/n := by dsimp [w]; field_simp
    rw [e]
    dsimp [w]
    field_simp
  have hr : w/(1-w)*(t : ℝ) < (d : ℝ) := by
    rw [hwrat]
    exact (mul_le_of_le_one_left ht'.le ((div_le_one hn₂).mpr (by linarith))).trans_lt hdt
  have hav : w*x+(1-w)*b = 1 := by
    change w*((∑ i ∈ U, g i)/(U.card : ℝ))+(1-w)*((∑ i ∈ U, f i)/U.card)=1
    simp only [← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hi (i : D) : w*g i+(1-w)*f i = 1 := by
      dsimp [w, g, f]
      field_simp
      ring
    simp [hi, U, d, hd'.ne', nsmul_eq_mul]
  have hprod : c ≤ ∏ i ∈ U, g i := by
    have hcard := Finset.card_le_card (cell_subset_box S)
    rw [Fintype.card_piFinset] at hcard
    simp only [g, c, Finset.prod_div_distrib, Finset.prod_const, U, Finset.card_univ, d]
    gcongr
    exact_mod_cast hcard
  have hgeom := product_le_mean U (show 0 < U.card by simpa [U, d] using hd) g
    (fun i _ => hg i)
  have hgeom' : (∏ i ∈ U, g i) ≤ x^d ∧
      ((∏ i ∈ U, g i) = x^d → ∀ i, g i = x) := by
    simpa [U, x, d] using hgeom
  have hs := scaled_cell_bound hd ht (show 0 ≤ c by dsimp [c]; positivity) hx hb
    (hprod.trans hgeom'.1) w hw hw' hav hr
  rw [hwrat] at hs
  change c*b^t ≤ (1-p)*c+p ∧ (c*b^t = (1-p)*c+p → c=1 ∧ x=1 ∧ b=1) at hs
  have hM := sum_products_le_choose_mean U f (fun i _ => hf i) t
  have hM' : (∑ T ∈ U.powersetCard t, ∏ i ∈ T, f i) ≤ (d.choose t : ℝ)*b^t := by
    simpa [U, d, b] using hM
  have hscale : score S t =
      ((2 : ℝ)^d*(n-2)^t) * (c * ∑ T ∈ U.powersetCard t, ∏ i ∈ T, f i) := by
    have hsc : (2 : ℝ)^d*c = (S.card : ℝ) := by
      dsimp [c]
      rw [mul_comm, div_mul_cancel₀ _ hp2.ne']
    have he (T : Finset D) (hT : T ∈ U.powersetCard t) :
        (∏ i ∈ T, (n-(projection S i).card)) = (n-2)^t * ∏ i ∈ T, f i := by
      have hcard := (Finset.mem_powersetCard.mp hT).2
      rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      dsimp [f]
      field_simp
    unfold score
    change (S.card : ℝ) * (∑ T ∈ U.powersetCard t, ∏ i ∈ T, (n-(projection S i).card)) = _
    rw [Finset.sum_congr rfl he, ← Finset.mul_sum, ← hsc]
    ring
  let C : ℝ := d.choose t
  let P : ℝ := (2 : ℝ)^d*(n-2)^t
  have hP : 0 < P := mul_pos hp2 (pow_pos hn₂ _)
  have hC : 0 < C := by dsimp [C]; exact_mod_cast Nat.choose_pos htd.le
  have hbound : (d.choose t : ℝ)*(n-2)^t*((1-p)*S.card+p*2^d) =
      P*(C*((1-p)*c+p)) := by
    have hsc : (2 : ℝ)^d*c = (S.card : ℝ) := by
      dsimp [c]
      rw [mul_comm, div_mul_cancel₀ _ hp2.ne']
    rw [← hsc]
    dsimp [P, C]
    ring
  change score S t ≤ (d.choose t : ℝ)*(n-2)^t*((1-p)*S.card+p*2^d) ∧
    (score S t = (d.choose t : ℝ)*(n-2)^t*((1-p)*S.card+p*2^d) → _)
  rw [hscale, hbound]
  have hstep : c*(∑ T ∈ U.powersetCard t, ∏ i ∈ T, f i) ≤ C*(c*b^t) := by
    rw [← mul_left_comm]
    exact mul_le_mul_of_nonneg_left hM' (by dsimp [c]; positivity)
  have hlast := mul_le_mul_of_nonneg_left hs.1 hC.le
  refine ⟨mul_le_mul_of_nonneg_left (hstep.trans hlast) hP.le, fun he => ?_⟩
  have he' := mul_left_cancel₀ hP.ne' he
  have hcxb := hs.2 (mul_left_cancel₀ hC.ne' (le_antisymm hlast (he' ▸ hstep)))
  obtain ⟨hc, hx', _⟩ := hcxb
  have hcard : S.card = 2^d := by
    have hc' := (div_eq_iff hp2.ne').mp hc
    exact_mod_cast (show (S.card : ℝ) = 2^d by simpa using hc')
  have hprod' : (∏ i ∈ U, g i) = x^d := by
    apply le_antisymm hgeom'.1
    rw [hx', one_pow, ← hc]
    exact hprod
  refine ⟨hcard, fun i => ?_⟩
  have hg' := (div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)).mp
    (show ((projection S i).card : ℝ)/2 = 1 from (hgeom'.2 hprod' i).trans hx')
  exact_mod_cast (show ((projection S i).card : ℝ) = 2 by simpa using hg')

noncomputable def cell {D A M : Type*} [Fintype D] [DecidableEq D] [Fintype A]
    (send : (D → A) → M) (m : M) : Finset (D → A) := by
  classical
  exact Finset.univ.filter (fun x => send x = m)

lemma mem_cell {D A M : Type*} [Fintype D] [DecidableEq D] [Fintype A]
    (send : (D → A) → M) (m : M) (x : D → A) :
    x ∈ cell send m ↔ send x = m := by
  classical
  simp [cell]

noncomputable def tests {D A : Type*} [Fintype A] (x : D → A) (T : Finset D) :
    Finset (T → A) := by
  classical
  exact Fintype.piFinset (fun i : T => Finset.univ.erase (x i))

lemma mem_tests {D A : Type*} [Fintype A] (x : D → A) (T : Finset D) (y : T → A) :
    y ∈ tests x T ↔ ∀ i : T, y i ≠ x i := by
  classical
  simp [tests, Fintype.mem_piFinset]

lemma card_tests {D A : Type*} [Fintype A] (x : D → A) (T : Finset D) :
    (tests x T).card = (Fintype.card A-1)^T.card := by
  classical
  simp [tests, Fintype.card_piFinset, Finset.card_erase_of_mem]

noncomputable def rejects {D A : Type*} [Fintype A] (S : Finset (D → A)) (T : Finset D) :
    Finset (T → A) := by
  classical
  exact Fintype.piFinset (fun i : T => (projection S i)ᶜ)

lemma mem_rejects {D A : Type*} [Fintype A] (S : Finset (D → A)) (T : Finset D) (y : T → A) :
    y ∈ rejects S T ↔ ∀ i : T, y i ∉ projection S i := by
  classical
  simp [rejects, Fintype.mem_piFinset]

lemma card_rejects {D A : Type*} [Fintype A] (S : Finset (D → A)) (T : Finset D) :
    ((rejects S T).card : ℝ) = ∏ i ∈ T, ((Fintype.card A : ℝ)-(projection S i).card) := by
  classical
  rw [← Finset.prod_coe_sort T (fun i => (Fintype.card A : ℝ)-(projection S i).card),
    rejects, Fintype.card_piFinset, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _)]

lemma rejects_subset_tests {D A : Type*} [Fintype A] {S : Finset (D → A)}
    {x : D → A} (hx : x ∈ S) (T : Finset D) : rejects S T ⊆ tests x T := by
  intro y hy
  apply (mem_tests x T y).mpr
  intro i he
  exact (mem_rejects S T y).mp hy i ((mem_projection S i (y i)).mpr ⟨x, hx, he.symm⟩)

noncomputable def pointScore {Z D A M : Type*} [Fintype Z] [Fintype D] [DecidableEq D] [Fintype A]
    (send : Z → (D → A) → M) (x : D → A) (T : Finset D) (y : T → A) : ℝ := by
  classical
  exact ∑ z, if y ∈ rejects (cell (send z) (send z x)) T then 1 else 0

lemma sum_pointScore {Z D A M : Type*} [Fintype Z] [Fintype D] [DecidableEq D] [Fintype A]
    (send : Z → (D → A) → M) (x : D → A) (T : Finset D) :
    (∑ y ∈ tests x T, pointScore send x T y) =
      ∑ z, ∏ i ∈ T, ((Fintype.card A : ℝ)-(projection (cell (send z) (send z x)) i).card) := by
  classical
  simp only [pointScore]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [← card_rejects, Finset.sum_boole]
  have hsub := rejects_subset_tests
    ((mem_cell (send z) (send z x) x).mpr rfl) T
  have he : (tests x T).filter (fun y => y ∈ rejects (cell (send z) (send z x)) T) =
      rejects (cell (send z) (send z x)) T := by
    ext y
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨hsub h, h⟩⟩
  rw [he]

lemma eq_of_sum_eq_of_le {D : Type*} (s : Finset D) (f g : D → ℝ)
    (hle : ∀ i ∈ s, f i ≤ g i) (he : (∑ i ∈ s, f i) = ∑ i ∈ s, g i) :
    ∀ i ∈ s, f i = g i := by
  have hz : ∑ i ∈ s, (g i-f i) = 0 := by rw [Finset.sum_sub_distrib, he, sub_self]
  intro i hi
  exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j hj => sub_nonneg.mpr (hle j hj))).mp hz i hi)).symm

lemma sum_cell_card {D A M : Type*} [Fintype D] [DecidableEq D] [Fintype A] [Fintype M]
    (send : (D → A) → M) : (∑ m, ((cell send m).card : ℝ)) = Fintype.card (D → A) := by
  classical
  have h := Finset.sum_fiberwise (Finset.univ : Finset (D → A)) send (fun _ => (1 : ℝ))
  simpa [cell] using h

lemma sum_cell_score {D A M : Type*} [Fintype D] [DecidableEq D] [Fintype A] [Fintype M]
    (send : (D → A) → M) (t : ℕ) :
    (∑ x : D → A, ∑ T ∈ (Finset.univ : Finset D).powersetCard t,
      ∏ i ∈ T, ((Fintype.card A : ℝ)-(projection (cell send (send x)) i).card)) =
      ∑ m, score (cell send m) t := by
  classical
  let g (m : M) := ∑ T ∈ (Finset.univ : Finset D).powersetCard t,
    ∏ i ∈ T, ((Fintype.card A : ℝ)-(projection (cell send m) i).card)
  change (∑ x : D → A, g (send x)) = _
  rw [← Finset.sum_fiberwise Finset.univ send (fun x => g (send x))]
  apply Finset.sum_congr rfl
  intro m _
  change (∑ x ∈ cell send m, g (send x)) = ((cell send m).card : ℝ)*g m
  have h (x : D → A) (hx : x ∈ cell send m) : g (send x) = g m := by
    rw [(mem_cell send m x).mp hx]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]

noncomputable def target {Z A : Type*} [Fintype Z] [Fintype A] (t : ℕ) : ℝ :=
  (((Fintype.card A : ℝ)-2)/((Fintype.card A : ℝ)-1))^t*Fintype.card Z

lemma target_mul_card_tests {Z D A : Type*} [Fintype Z] [Fintype A] (x : D → A)
    (T : Finset D) (t : ℕ) (hT : T.card = t) (hA : 4 ≤ Fintype.card A) :
    ((tests x T).card : ℝ)*target (Z := Z) (A := A) t =
      ((Fintype.card A : ℝ)-2)^t*Fintype.card Z := by
  have h1 : 1 ≤ Fintype.card A := by omega
  have h1' : 1 < (Fintype.card A : ℝ) := by exact_mod_cast (show 1 < Fintype.card A by omega)
  rw [card_tests, hT, Nat.cast_pow, Nat.cast_sub h1, Nat.cast_one, target, div_pow]
  rw [← mul_assoc, mul_comm (((Fintype.card A : ℝ)-1)^t), div_mul_cancel₀ _ (by positivity)]

set_option maxHeartbeats 1600000 in
lemma partition_saturation {Z D A M : Type*}
    [Fintype Z] [Fintype D] [DecidableEq D] [Fintype A] [Fintype M]
    (send : Z → (D → A) → M) (t : ℕ)
    (ht : 0 < t) (htd : t < Fintype.card D) (hA : 4 ≤ Fintype.card A)
    (hM : Fintype.card M * 2^(Fintype.card D) = Fintype.card (D → A))
    (h : ∀ (x : D → A) (T : Finset D), T.card = t →
      ∀ y ∈ tests x T, target (Z := Z) (A := A) t ≤ pointScore send x T y) :
    (∀ z m, (cell (send z) m).card = 2^(Fintype.card D) ∧
      ∀ i, (projection (cell (send z) m) i).card = 2) ∧
    (∀ (x : D → A) (T : Finset D), T.card = t →
      ∀ y ∈ tests x T, pointScore send x T y = target (Z := Z) (A := A) t) := by
  classical
  let d := Fintype.card D
  let N := Fintype.card A
  let U : Finset (Finset D) := (Finset.univ : Finset D).powersetCard t
  let p := cellWeight N d t
  let B (z : Z) (m : M) : ℝ :=
    (d.choose t : ℝ) * ((N : ℝ)-2)^t * ((1-p)*(cell (send z) m).card+p*2^d)
  let F (z : Z) (m : M) := score (cell (send z) m) t
  let total : ℝ := (Fintype.card (D → A) : ℝ)*(d.choose t : ℝ)*((N : ℝ)-2)^t*Fintype.card Z
  have hcell (z : Z) (m : M) : F z m ≤ B z m ∧
      (F z m = B z m → (cell (send z) m).card = 2^d ∧
        ∀ i, (projection (cell (send z) m) i).card = 2) :=
    score_bound _ t ht htd hA
  have hlocal (x : D → A) (T : Finset D) (hT : T.card = t) :
      ((N : ℝ)-2)^t*Fintype.card Z ≤ ∑ y ∈ tests x T, pointScore send x T y := by
    rw [← target_mul_card_tests (Z := Z) x T t hT hA, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun y hy => h x T hT y hy)
  have hU : U.card = d.choose t := by simp [U, d, Finset.card_powersetCard]
  have hlower : total ≤ ∑ x : D → A, ∑ T ∈ U, ∑ y ∈ tests x T, pointScore send x T y := by
    calc
      total = ∑ _x : D → A, ∑ _T ∈ U, ((N : ℝ)-2)^t*Fintype.card Z := by
        simp only [Finset.sum_const, hU, nsmul_eq_mul, Finset.card_univ]
        dsimp [total]
        ring
      _ ≤ _ := Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun T hT =>
        hlocal x T (Finset.mem_powersetCard.mp hT).2))
  have hreorder : (∑ x : D → A, ∑ T ∈ U, ∑ y ∈ tests x T, pointScore send x T y) =
      ∑ z, ∑ m, F z m := by
    simp only [sum_pointScore]
    calc
      _ = ∑ x : D → A, ∑ z, ∑ T ∈ U,
          ∏ i ∈ T, ((N : ℝ)-(projection (cell (send z) (send z x)) i).card) := by
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun z _ => sum_cell_score (send z) t)
  have hbound (z : Z) : (∑ m, B z m) =
      (Fintype.card (D → A) : ℝ)*(d.choose t : ℝ)*((N : ℝ)-2)^t := by
    have hm : (Fintype.card M : ℝ)*2^d = (Fintype.card (D → A) : ℝ) := by exact_mod_cast hM
    dsimp only [B]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, sum_cell_card]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    rw [mul_left_comm (Fintype.card M : ℝ), hm]
    ring
  have htotal : (∑ z, ∑ m, B z m) = total := by
    simp only [hbound, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    dsimp [total]
    ring
  have hzle (z : Z) (_ : z ∈ Finset.univ) : (∑ m, F z m) ≤ ∑ m, B z m :=
    Finset.sum_le_sum (fun m _ => (hcell z m).1)
  have he : (∑ z, ∑ m, F z m) = ∑ z, ∑ m, B z m := by
    apply le_antisymm (Finset.sum_le_sum hzle)
    rw [htotal, ← hreorder]
    exact hlower
  have hz (z : Z) := eq_of_sum_eq_of_le Finset.univ (fun z => ∑ m, F z m)
    (fun z => ∑ m, B z m) hzle he z (Finset.mem_univ z)
  have hshapes (z : Z) (m : M) : (cell (send z) m).card = 2^d ∧
      ∀ i, (projection (cell (send z) m) i).card = 2 :=
    (hcell z m).2 (eq_of_sum_eq_of_le Finset.univ (F z) (B z)
      (fun m _ => (hcell z m).1) (hz z) m (Finset.mem_univ m))
  refine ⟨hshapes, fun x T hT y hy => ?_⟩
  have hpoints : (∑ _y ∈ tests x T, target (Z := Z) (A := A) t) =
      ∑ y ∈ tests x T, pointScore send x T y := by
    rw [Finset.sum_const, nsmul_eq_mul, target_mul_card_tests x T t hT hA, sum_pointScore]
    simp only [(hshapes _ _).2, Nat.cast_ofNat, Finset.prod_const, hT,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    exact mul_comm _ _
  exact (eq_of_sum_eq_of_le (tests x T) _ _ (h x T hT) hpoints y hy).symm

def Balanced {Z D A : Type*} [Fintype Z] [Fintype A] (a : Z → D → A) (t : ℕ) : Prop :=
  ∀ (T : Finset D), T.card = t → ∀ v : D → A,
    count (fun z => ∀ i ∈ T, a z i = v i) = (Fintype.card Z : ℚ)/(Fintype.card A : ℚ)^t

lemma exists_mate {A : Type*} (S : Finset A) (x : A) (hx : x ∈ S) (hS : S.card = 2) :
    ∃ y : A, y ≠ x ∧ ∀ a, a ∈ S ↔ a = x ∨ a = y := by
  classical
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp
    (show (S.erase x).card = 1 by rw [Finset.card_erase_of_mem hx, hS])
  have hmy : y ∈ S.erase x := by rw [hy]; exact Finset.mem_singleton_self _
  refine ⟨y, (Finset.mem_erase.mp hmy).1, fun a => ?_⟩
  have ha : a ∈ S.erase x ↔ a = y := by rw [hy, Finset.mem_singleton]
  rw [Finset.mem_erase] at ha
  constructor
  · intro h
    by_cases he : a = x
    · exact Or.inl he
    · exact Or.inr (ha.mp ⟨he,h⟩)
  · rintro (rfl | rfl)
    · exact hx
    · exact (Finset.mem_erase.mp hmy).2

lemma balance_from_saturation {Z D A M B : Type*}
    [Fintype Z] [Fintype D] [DecidableEq D] [Fintype A] [Fintype B]
    (send : Z → (D → A) → M) (base : A) (e : B ≃ {a : A // a ≠ base})
    (hB : Fintype.card B = Fintype.card A - 1) (hA : 4 ≤ Fintype.card A)
    (t : ℕ) (hshape : ∀ z m i, (projection (cell (send z) m) i).card = 2)
    (htight : ∀ (x : D → A) (T : Finset D), T.card = t →
      ∀ y ∈ tests x T, pointScore send x T y = target (Z := Z) (A := A) t) :
    ∃ a : Z → D → B, Balanced a t := by
  classical
  let x : D → A := fun _ => base
  let S (z : Z) := cell (send z) (send z x)
  have hx (z : Z) (i : D) : base ∈ projection (S z) i :=
    (mem_projection (S z) i base).mpr ⟨x, (mem_cell (send z) (send z x) x).mpr rfl, rfl⟩
  choose mate hm₁ hm₂ using fun (z : Z) (i : D) =>
    exists_mate (projection (S z) i) base (hx z i) (hshape z (send z x) i)
  let a (z : Z) (i : D) : B := e.symm ⟨mate z i, hm₁ z i⟩
  refine ⟨a, fun T hT v => ?_⟩
  have hq : 1 < Fintype.card B := by omega
  let c := (Fintype.card Z : ℚ)/(Fintype.card B : ℚ)^t
  have ha (w : D → B) :
      avoid a T (fun _ => True) w = ((Fintype.card B : ℚ)-1)^T.card*c := by
    let y (i : T) : A := e (w i)
    have hy : y ∈ tests x T := (mem_tests x T y).mpr (fun i => (e (w i)).property)
    have hz (z : Z) : y ∈ rejects (S z) T ↔ ∀ i ∈ T, a z i ≠ w i := by
      rw [mem_rejects]
      constructor
      · intro h i hi he
        apply h ⟨i,hi⟩
        apply (hm₂ z i _).mpr
        right
        change (e (w i) : A) = mate z i
        rw [← he]
        simp [a]
      · intro h i hi
        rcases (hm₂ z i _).mp hi with he | he
        · exact (e (w i)).property he
        · apply h i i.property
          apply e.injective
          simp only [a, Equiv.apply_symm_apply]
          exact Subtype.ext he.symm
    have hpoint : pointScore send x T y = (avoid a T (fun _ => True) w : ℝ) := by
      simp only [pointScore, avoid, count, true_and, Rat.cast_sum]
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : y ∈ rejects (S z) T
      · have hh := (hz z).mp h
        change (if y ∈ rejects (S z) T then (1:ℝ) else 0) = _
        rw [ite_eq_left h, ite_eq_left hh, Rat.cast_one]
      · have hh : ¬ ∀ i ∈ T, a z i ≠ w i := fun hh => h ((hz z).mpr hh)
        change (if y ∈ rejects (S z) T then (1:ℝ) else 0) = _
        rw [ite_eq_right h, ite_eq_right hh, Rat.cast_zero]
    have hcast : (Fintype.card B : ℝ) = (Fintype.card A : ℝ)-1 := by
      rw [hB, Nat.cast_sub (by omega), Nat.cast_one]
    have hc : ((avoid a T (fun _ => True) w : ℚ) : ℝ) =
        ((((Fintype.card B : ℚ)-1)^T.card*c : ℚ) : ℝ) := by
      rw [← hpoint, htight x T hT y hy, hT]
      push_cast [c]
      rw [hcast, target, div_pow]
      ring
    exact_mod_cast hc
  have hv := avoidance_inversion a hq T (fun _ => True) c ha v
  simpa [c] using hv

lemma sum_count_fibers {Z A : Type*} [Fintype Z] (f : Z → A) (V : Finset A) (p : Z → Prop) :
    (∑ b ∈ V, count (fun z => p z ∧ f z = b)) = count (fun z => p z ∧ f z ∈ V) := by
  classical
  simp only [count]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : p z
  · simp [h, eq_comm]
  · simp [h]

noncomputable def hits {Z D A : Type*} [Fintype Z] (a : Z → D → A)
    (S : Finset D) (p : Z → Prop) (v : D → A) : ℚ :=
  count (fun z => p z ∧ ∀ j ∈ S, a z j = v j)

lemma hits_insert {Z D A : Type*} [Fintype Z] [DecidableEq D] (a : Z → D → A)
    (S : Finset D) (i : D) (hi : i ∉ S) (p : Z → Prop) (v : D → A) (b : A) :
    hits a (insert i S) p (Function.update v i b) =
      hits a S (fun z => p z ∧ a z i = b) v := by
  unfold hits
  congr 1
  funext z
  apply propext
  have hu (j : D) (hj : j ∈ S) : Function.update v i b j = v j := by
    apply Function.update_of_ne
    rintro rfl
    exact hi hj
  simp +contextual only [Finset.forall_mem_insert, Function.update_self, hu]
  tauto

lemma hits_down {Z D A : Type*} [Fintype Z] [Fintype A] [DecidableEq D] (a : Z → D → A)
    (S T : Finset D) (hST : S ⊆ T) (c : ℚ)
    (h : ∀ v, hits a T (fun _ => True) v = c) (v : D → A) :
    hits a S (fun _ => True) v = (Fintype.card A : ℚ)^(T.card-S.card)*c := by
  classical
  by_cases he : S = T
  · subst T
    simp [h]
  have hns : ¬ T ⊆ S := fun hn => he (Finset.Subset.antisymm hST hn)
  obtain ⟨i,hiT,hiS⟩ := Finset.not_subset.mp hns
  have hST' : S ⊆ T.erase i := by
    intro j hj
    refine Finset.mem_erase.mpr ⟨?_, hST hj⟩
    rintro rfl
    exact hiS hj
  have hrec (w : D → A) : hits a (T.erase i) (fun _ => True) w = (Fintype.card A : ℚ)*c := by
    have hlocal (b : A) :
        count (fun z => (∀ j ∈ T.erase i, a z j = w j) ∧ a z i = b) = c := by
      have hh := h (Function.update w i b)
      rw [← Finset.insert_erase hiT, hits_insert a _ i (Finset.notMem_erase _ _)] at hh
      simpa [hits, and_comm] using hh
    have hs := sum_count_fibers (fun z => a z i) (Finset.univ : Finset A)
      (fun z => ∀ j ∈ T.erase i, a z j = w j)
    simp only [hlocal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.mem_univ, and_true] at hs
    simpa only [hits, true_and] using hs.symm
  have hcard : (T.erase i).card - S.card + 1 = T.card-S.card := by
    have hle := Finset.card_le_card hST'
    have hlt := Finset.card_pos.mpr ⟨i, hiT⟩
    rw [Finset.card_erase_of_mem hiT] at *
    omega
  rw [hits_down a S (T.erase i) hST' ((Fintype.card A : ℚ)*c) hrec v, ← hcard, pow_succ, mul_assoc]
termination_by T.card
decreasing_by exact Finset.card_erase_lt_of_mem hiT

lemma balance_marginal {Z D A : Type*} [Fintype Z] [Fintype D] [Fintype A]
    (a : Z → D → A) (t : ℕ) (ht : t ≤ Fintype.card D) (hA : 0 < Fintype.card A)
    (h : Balanced a t) (S : Finset D) (hS : S.card ≤ t) (v : D → A) :
    count (fun z => ∀ i ∈ S, a z i = v i) = (Fintype.card Z : ℚ)/(Fintype.card A : ℚ)^S.card := by
  classical
  obtain ⟨T,hST,_,hT⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ S) hS (by simpa using ht)
  have hu := hits_down a S T hST ((Fintype.card Z : ℚ)/(Fintype.card A : ℚ)^t)
    (fun w => by simpa [hits] using h T hT w) v
  simp only [hits, true_and, hT] at hu
  rw [hu]
  have hp : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast hA.ne'
  have he : (Fintype.card A : ℚ)^t =
      (Fintype.card A : ℚ)^(t-S.card)*(Fintype.card A : ℚ)^S.card := by
    rw [← pow_add, Nat.sub_add_cancel hS]
  rw [he, ← mul_div_assoc, mul_comm _ ((Fintype.card Z : ℚ)),
    mul_comm ((Fintype.card A : ℚ)^(t-S.card)), mul_div_mul_right _ _ (pow_ne_zero _ hp)]

lemma avoidance_from_hits {Z D A : Type*} [Fintype Z] [Fintype A]
    (a : Z → D → A) (S : Finset D) (p : Z → Prop) (c : ℚ)
    (h : ∀ v, hits a S p v = c) (v : D → A) :
    avoid a S p v = ((Fintype.card A : ℚ)-1)^S.card*c := by
  classical
  induction S using Finset.induction_on generalizing p with
  | empty => simpa [hits, avoid] using h v
  | @insert i S hi ih =>
    have hh (b : A) (w : D → A) : hits a S (fun z => p z ∧ a z i = b) w = c := by
      rw [← hits_insert a S i hi p w b]
      exact h _
    have hs := sum_count_fibers (fun z => a z i) (Finset.univ.erase (v i))
      (fun z => p z ∧ ∀ j ∈ S, a z j ≠ v j)
    have ha (b : A) :
        count (fun z => (p z ∧ ∀ j ∈ S, a z j ≠ v j) ∧ a z i = b) =
          avoid a S (fun z => p z ∧ a z i = b) v := by
      unfold avoid
      congr 1
      funext z
      apply propext
      tauto
    have he : count (fun z => (p z ∧ ∀ j ∈ S, a z j ≠ v j) ∧
        a z i ∈ Finset.univ.erase (v i)) = avoid a (insert i S) p v := by
      unfold avoid
      congr 1
      funext z
      apply propext
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.forall_mem_insert]
      tauto
    rw [he] at hs
    simp only [ha, ih _ (hh _), Finset.sum_const, nsmul_eq_mul,
      Finset.cast_card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hs
    rw [← hs, Finset.card_insert_of_notMem hi, pow_succ]
    ring

lemma count_mono {Z : Type*} [Fintype Z] {p r : Z → Prop}
    (h : ∀ z, p z → r z) : count p ≤ count r := by
  classical
  unfold count
  apply Finset.sum_le_sum
  intro z _
  by_cases hp : p z
  · simp [hp, h z hp]
  · by_cases hr : r z <;> simp [hp, hr]

lemma pointScore_eq_count {Z D A M : Type*} [Fintype Z] [Fintype D] [DecidableEq D] [Fintype A]
    (send : Z → (D → A) → M) (x : D → A) (T : Finset D) (y : T → A) :
    pointScore send x T y =
      (count (fun z => y ∈ rejects (cell (send z) (send z x)) T) : ℝ) := by
  classical
  unfold pointScore count
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : y ∈ rejects (cell (send z) (send z x)) T <;> simp [hz]

abbrev Bits (m : ℕ) := Fin m → Bool
abbrev Word (d m : ℕ) := Bool × (Fin d → Bits m)
abbrev qValue (m : ℕ) : ℕ := 2^m-1
abbrev budget (d m : ℕ) : ℕ := 2^(d*(m-1))

def zeroBits (m : ℕ) : Bits m := fun _ => false

lemma card_bits (m : ℕ) : Fintype.card (Bits m) = 2^m := by
  simp [Bits]

lemma card_bits_four {m : ℕ} (hm : 2 ≤ m) : 4 ≤ Fintype.card (Bits m) := by
  rw [card_bits]
  exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hm

noncomputable def alphabet (m : ℕ) : Fin (qValue m) ≃ {a : Bits m // a ≠ zeroBits m} := by
  classical
  apply Fintype.equivOfCardEq
  rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq, card_bits]

lemma card_alphabet (m : ℕ) :
    Fintype.card (Fin (qValue m)) = Fintype.card (Bits m)-1 := by
  simp

lemma normalize_false {d m : ℕ} (x : Fin d → Bits m) (i : Fin d) :
    normalize (false,x) i = x i := by
  funext j
  simp [normalize]

def guarantee (m t : ℕ) : ℚ := (((qValue m : ℚ)-1)/qValue m)^t

lemma cast_guarantee {m t K : ℕ} (hm : 2 ≤ m) :
    ((guarantee m t * K : ℚ) : ℝ) = target (Z := Fin K) (A := Bits m) t := by
  have hcard := card_bits_four hm
  have hq : (qValue m : ℝ) = (Fintype.card (Bits m) : ℝ)-1 := by
    change ((2^m-1 : ℕ) : ℝ) = _
    rw [← card_bits, Nat.cast_sub (by omega), Nat.cast_one]
  unfold guarantee target
  push_cast
  rw [hq, Fintype.card_fin]
  ring

def Protocol (d m t K : ℕ) : Prop :=
  ∃ (send : Fin K → Word d m → Fin (budget d m))
    (read : Fin K → Fin (budget d m) → Word d m → Fin d → Bool),
    (∀ z x y i, normalize x i = normalize y i → read z (send z x) y i = true) ∧
    ∀ x y (T : Finset (Fin d)), T.card = t → guarantee m t * K ≤
      count (fun z => ∀ i ∈ T,
        read z (send z x) y i = decide (normalize x i = normalize y i))

set_option maxHeartbeats 1600000 in
lemma protocol_to_balance {d m t K : ℕ} (hm : 2 ≤ m) (ht : 0 < t) (htd : t < d)
    (h : Protocol d m t K) : ∃ a : Fin K → Fin d → Fin (qValue m), Balanced a t := by
  classical
  obtain ⟨send, read, hyes, hgood⟩ := h
  let send' (z : Fin K) (x : Fin d → Bits m) := send z (false,x)
  have hlow (x : Fin d → Bits m) (T : Finset (Fin d)) (hT : T.card = t)
      (y : T → Bits m) (hy : y ∈ tests x T) :
      target (Z := Fin K) (A := Bits m) t ≤ pointScore send' x T y := by
    let yy (i : Fin d) : Bits m := if hi : i ∈ T then y ⟨i,hi⟩ else zeroBits m
    have hyy (i : T) : yy i = y i := by simp [yy, i.property]
    have hg := hgood (false,x) (false,yy) T hT
    have hle := count_mono (p := fun z => ∀ i ∈ T,
      read z (send z (false,x)) (false,yy) i =
        decide (normalize (false,x) i = normalize (false,yy) i))
      (r := fun z => y ∈ rejects (cell (send' z) (send' z x)) T) ?_
    · rw [← cast_guarantee (K := K) hm, pointScore_eq_count]
      exact_mod_cast hg.trans hle
    · intro z hz
      apply (mem_rejects _ _ _).mpr
      intro i hi
      obtain ⟨u,hu,he⟩ := (mem_projection _ _ _).mp hi
      have hsend : send z (false,u) = send z (false,x) := (mem_cell _ _ _).mp hu
      have htrue := hyes z (false,u) (false,yy) i (by
        rw [normalize_false, normalize_false, hyy i]
        exact he)
      have hne : normalize (false,x) i ≠ normalize (false,yy) i := by
        rw [normalize_false, normalize_false, hyy i]
        exact ((mem_tests _ _ _).mp hy i).symm
      have hi' := hz i i.property
      rw [hsend] at htrue
      exact hne (of_decide_eq_true (hi'.symm.trans htrue))
  have hcard : Fintype.card (Fin (budget d m))*2^(Fintype.card (Fin d)) =
      Fintype.card (Fin d → Bits m) := by
    simp only [Fintype.card_fin, Fintype.card_pi_const, budget]
    rw [← pow_add, ← pow_mul]
    congr 1
    calc
      d*(m-1)+d = d*((m-1)+1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = m*d := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.mul_comm]
  have hsat := partition_saturation send' t ht (by simpa using htd)
    (card_bits_four hm) hcard hlow
  exact balance_from_saturation send' (zeroBits m) (alphabet m) (card_alphabet m)
    (card_bits_four hm) t (fun z a i => (hsat.1 z a).2 i) hsat.2

def xorBits {m : ℕ} (x y : Bits m) : Bits m :=
  fun j => Bool.xor (x j) (y j)

lemma xor_cancel_right {m : ℕ} (x b : Bits m) : xorBits (xorBits x b) b = x := by
  funext j
  unfold xorBits
  cases x j <;> cases b j <;> rfl

lemma xor_eq_iff {m : ℕ} (x y b : Bits m) : xorBits x b = y ↔ b = xorBits x y := by
  constructor <;> intro h <;> funext j <;> have hj := congrFun h j <;>
    unfold xorBits at hj ⊢ <;>
    generalize x j = X at hj ⊢ <;> generalize y j = Y at hj ⊢ <;> generalize b j = B at hj ⊢ <;>
    cases X <;> cases Y <;> cases B <;> simp_all

lemma xor_ne_zero {m : ℕ} {x y : Bits m} (h : x ≠ y) : xorBits x y ≠ zeroBits m := by
  intro he
  apply h
  funext j
  have hj := congrFun he j
  unfold xorBits zeroBits at hj
  generalize x j = X at hj ⊢
  generalize y j = Y at hj ⊢
  cases X <;> cases Y <;> simp_all

lemma exists_pivot {m : ℕ} (b : {b : Bits m // b ≠ zeroBits m}) :
    ∃ j : Fin m, b.val j = true := by
  by_contra! h
  apply b.property
  funext j
  have hj := h j
  cases he : b.val j <;> simp_all [zeroBits]

noncomputable def pivot {m : ℕ} (b : {b : Bits m // b ≠ zeroBits m}) : Fin m :=
  Classical.choose (exists_pivot b)

lemma pivot_true {m : ℕ} (b : {b : Bits m // b ≠ zeroBits m}) : b.val (pivot b) = true :=
  Classical.choose_spec (exists_pivot b)

noncomputable def representative {m : ℕ} (b : {b : Bits m // b ≠ zeroBits m}) (x : Bits m) :
    {v : Bits m // v (pivot b) = false} :=
  ⟨if x (pivot b) then xorBits x b else x, by
    cases hx : x (pivot b) <;> simp [hx, xorBits, pivot_true]⟩

lemma representative_eq {m : ℕ} (b : {b : Bits m // b ≠ zeroBits m}) (x y : Bits m) :
    representative b x = representative b y ↔ x = y ∨ b.val = xorBits x y := by
  change Subtype.mk _ _ = Subtype.mk _ _ ↔ _
  rw [Subtype.mk.injEq, ← xor_eq_iff]
  have hinv : xorBits x b = xorBits y b ↔ x = y :=
    ⟨fun h => by simpa only [xor_cancel_right] using congrArg (fun v => xorBits v b) h,
      fun h => congrArg (fun v => xorBits v b) h⟩
  have hsym : x = xorBits y b ↔ xorBits x b = y := by
    constructor
    · intro h
      rw [h, xor_cancel_right]
    · intro h
      simpa only [xor_cancel_right] using congrArg (fun v => xorBits v b) h
  by_cases he : x = y
  · subst y
    simp
  have hp (v : Bits m) : xorBits v b (pivot b) = !(v (pivot b)) := by
    simp [xorBits, pivot_true]
  cases hx : x (pivot b) <;> cases hy : y (pivot b)
  · have hn : xorBits x b ≠ y := by
      intro h
      have h' := congrFun h (pivot b)
      rw [hp, hx, hy] at h'
      contradiction
    simp [he, hn]
  · simp [he, hsym]
  · simp [he]
  · have hn : xorBits x b ≠ y := by
      intro h
      have h' := congrFun h (pivot b)
      rw [hp, hx, hy] at h'
      contradiction
    simp [he, hn, hinv]

noncomputable def orbitCode {m : ℕ} (j : Fin m) :
    {v : Bits m // v j = false} ≃ Fin (2^(m-1)) := by
  classical
  apply Fintype.equivOfCardEq
  rw [Fintype.card_fin, Fintype.card_subtype]
  have hu : Fintype.piFinset (fun _ : Fin m => (Finset.univ : Finset Bool)) =
      (Finset.univ : Finset (Bits m)) := by
    ext v
    simp [Fintype.mem_piFinset]
  have h := Fintype.card_filter_piFinset_const_eq_of_mem (Finset.univ : Finset Bool) j
    (Finset.mem_univ false)
  simpa only [hu, Finset.card_univ, Fintype.card_bool, Fintype.card_fin] using h

noncomputable def pairLabel {m : ℕ} (b : {b : Bits m // b ≠ zeroBits m}) (x : Bits m) :
    Fin (2^(m-1)) :=
  orbitCode (pivot b) (representative b x)

lemma pairLabel_eq {m : ℕ} (b : {b : Bits m // b ≠ zeroBits m}) (x y : Bits m) :
    pairLabel b x = pairLabel b y ↔ x = y ∨ b.val = xorBits x y := by
  unfold pairLabel
  rw [Equiv.apply_eq_iff_eq, representative_eq]

noncomputable def jointCode (d m : ℕ) : (Fin d → Fin (2^(m-1))) ≃ Fin (budget d m) := by
  apply Fintype.equivOfCardEq
  simp only [Fintype.card_pi_const, Fintype.card_fin, budget]
  rw [← pow_mul, Nat.mul_comm]

set_option maxHeartbeats 1600000 in
lemma balance_to_protocol {d m t K : ℕ} (hm : 2 ≤ m) (ht : t ≤ d)
    (a : Fin K → Fin d → Fin (qValue m)) (ha : Balanced a t) : Protocol d m t K := by
  classical
  have hcard := card_bits_four hm
  have hq : 1 < qValue m := by
    rw [card_bits] at hcard
    change 1 < 2^m-1
    omega
  let label (z : Fin K) (i : Fin d) (x : Word d m) :=
    pairLabel (alphabet m (a z i)) (normalize x i)
  let send (z : Fin K) (x : Word d m) := jointCode d m (fun i => label z i x)
  let read (z : Fin K) (msg : Fin (budget d m)) (y : Word d m) (i : Fin d) :=
    @decide ((jointCode d m).symm msg i = label z i y) (Classical.propDecidable _)
  refine ⟨send, read, ?_, fun x y T hT => ?_⟩
  · intro z x y i h
    have he : label z i x = label z i y := (pairLabel_eq _ _ _).mpr (Or.inl h)
    simp [read, send, he]
  let S := T.filter (fun i => normalize x i ≠ normalize y i)
  let v (i : Fin d) : Fin (qValue m) :=
    if h : normalize x i ≠ normalize y i then
      (alphabet m).symm ⟨xorBits (normalize x i) (normalize y i), xor_ne_zero h⟩
    else ⟨0, by omega⟩
  have hpred (z : Fin K) :
      (∀ i ∈ T, read z (send z x) y i = decide (normalize x i = normalize y i)) ↔
        ∀ i ∈ S, a z i ≠ v i := by
    have hlocal (i : Fin d) (hne : normalize x i ≠ normalize y i) :
        label z i x = label z i y ↔ a z i = v i := by
      dsimp only [label]
      rw [pairLabel_eq, or_iff_right hne]
      dsimp [v]
      rw [dite_eq_left hne, ← Equiv.apply_eq_iff_eq (alphabet m), Equiv.apply_symm_apply]
      constructor
      · intro h
        apply Subtype.ext
        exact h
      · intro h
        exact congrArg Subtype.val h
    constructor
    · intro h i hi
      obtain ⟨hiT, hne⟩ := Finset.mem_filter.mp hi
      have he := h i hiT
      simpa [read, send, hne, hlocal i hne] using he
    · intro h i hi
      by_cases he : normalize x i = normalize y i
      · have hx : label z i x = label z i y := (pairLabel_eq _ _ _).mpr (Or.inl he)
        simp [read, send, he, hx]
      · have hn := h i (Finset.mem_filter.mpr ⟨hi,he⟩)
        simp [read, send, he, hlocal i he, hn]
  have hcount :
      count (fun z => ∀ i ∈ T, read z (send z x) y i = decide (normalize x i = normalize y i)) =
        avoid a S (fun _ => True) v := by
    unfold avoid
    congr 1
    funext z
    apply propext
    simpa only [true_and] using hpred z
  have hST : S.card ≤ t := (Finset.card_filter_le _ _).trans_eq hT
  have hA : 0 < Fintype.card (Fin (qValue m)) := by simpa using (show 0 < qValue m by omega)
  have he := avoidance_from_hits a S (fun _ => True)
    ((K : ℚ)/(qValue m : ℚ)^S.card) (fun w => by
      simpa [hits] using balance_marginal a t (by simpa using ht) hA ha S hST w) v
  rw [hcount, he, Fintype.card_fin, guarantee, div_pow]
  have hq' : (1:ℚ) < qValue m := by exact_mod_cast hq
  let r : ℚ := ((qValue m : ℚ)-1)/qValue m
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1 := by
    dsimp [r]
    apply (div_le_one (by linarith)).mpr
    linarith
  have hmono : r^t ≤ r^S.card := pow_le_pow_of_le_one hr₀ hr₁ hST
  have hk : 0 ≤ (K : ℚ) := by positivity
  rw [← div_pow]
  change r^t*(K : ℚ) ≤ ((qValue m : ℚ)-1)^S.card * ((K : ℚ)/(qValue m : ℚ)^S.card)
  rw [show ((qValue m : ℚ)-1)^S.card * ((K : ℚ)/(qValue m : ℚ)^S.card) = r^S.card*K by
    dsimp [r]
    rw [div_pow]
    ring]
  exact mul_le_mul_of_nonneg_right hmono hk

lemma singleton_count {Z D A : Type*} [Fintype Z] [Fintype D] [Fintype A]
    (a : Z → D → A) (t : ℕ) (ht : t ≤ Fintype.card D) (ht₁ : 1 ≤ t)
    (hA : 0 < Fintype.card A) (h : Balanced a t) (i : D) (b : A) :
    count (fun z => a z i = b) = (Fintype.card Z : ℚ)/Fintype.card A := by
  classical
  simpa using balance_marginal a t ht hA h {i} (by simpa using ht₁) (fun _ => b)

lemma pair_count {Z D A : Type*} [Fintype Z] [Fintype D] [Fintype A]
    (a : Z → D → A) (t : ℕ) (ht : t ≤ Fintype.card D) (ht₂ : 2 ≤ t)
    (hA : 0 < Fintype.card A) (h : Balanced a t)
    (i j : D) (hij : i ≠ j) (b c : A) :
    count (fun z => a z i = b ∧ a z j = c) =
      (Fintype.card Z : ℚ)/(Fintype.card A : ℚ)^2 := by
  classical
  have hc : ({i,j} : Finset D).card = 2 := by simp [hij]
  have hh := balance_marginal a t ht hA h {i,j} (by rw [hc]; exact ht₂)
    (Function.update (fun _ => c) i b)
  simpa [hc, Function.update_of_ne hij.symm] using hh

noncomputable def indicator (p : Prop) : ℚ := by
  classical
  exact if p then 1 else 0

lemma indicator_mul (p r : Prop) : indicator p * indicator r = indicator (p ∧ r) := by
  classical
  by_cases hp : p <;> by_cases hr : r <;> simp [indicator, hp, hr]

lemma sum_indicator {Z : Type*} [Fintype Z] (p : Z → Prop) :
    (∑ z, indicator (p z)) = count p := rfl

noncomputable def contrastFeature {Z D A : Type*} {base : A} (a : Z → D → A) :
    Option (D × {b : A // b ≠ base}) → Z → ℚ
  | none => fun _ => 1
  | some (i,b) => fun z => indicator (a z i = b.val)

set_option maxHeartbeats 1600000 in
lemma seed_dimension {Z D A : Type*} [Fintype Z] [Fintype D] [Fintype A]
    (a : Z → D → A) (t : ℕ) (ht : t ≤ Fintype.card D) (ht₂ : 2 ≤ t)
    (hZ : 0 < Fintype.card Z) (h : Balanced a t) (base : A) :
    1 + Fintype.card D*(Fintype.card A-1) ≤ Fintype.card Z := by
  classical
  let L := Option (D × {b : A // b ≠ base})
  let F : L → Z → ℚ := contrastFeature a
  have hA : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨base⟩
  let c : ℚ := (Fintype.card Z : ℚ)/Fintype.card A
  have hc : 0 < c := by have hZ' : 0 < (Fintype.card Z : ℚ) := by exact_mod_cast hZ
                        have hA' : 0 < (Fintype.card A : ℚ) := by exact_mod_cast hA
                        exact div_pos hZ' hA'
  have hOne (i : D) (b : A) : count (fun z => a z i = b) = c :=
    singleton_count a t ht (by omega) hA h i b
  have hLin : LinearIndependent ℚ F := by
    apply Fintype.linearIndependent_iff.mpr
    intro u hu
    have hzero (z : Z) : (∑ j, u j * F j z) = 0 := by
      have hz := congrFun hu z
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hz
    have hsome (i : D) (b : {b : A // b ≠ base}) : u (some (i,b)) = 0 := by
      let test (z : Z) := indicator (a z i = b.val) - indicator (a z i = base)
      have htest (j : L) : (∑ z, test z * F j z) = if j = some (i,b) then c else 0 := by
        cases j with
        | none =>
          simp only [test, F, contrastFeature, mul_one, Finset.sum_sub_distrib, sum_indicator, hOne]
          simp
        | some j =>
          obtain ⟨j,e⟩ := j
          simp only [test, F, contrastFeature, sub_mul, Finset.sum_sub_distrib, indicator_mul,
            sum_indicator]
          by_cases hij : i = j
          · subst j
            have hd : (count fun z => a z i = base ∧ a z i = e.val) = 0 := by
              unfold count
              apply Finset.sum_eq_zero
              intro z _
              exact ite_eq_right (fun p => e.property (p.2.symm.trans p.1))
            rw [hd, sub_zero]
            by_cases he : e = b
            · subst e
              simp only [and_self, hOne]
              rfl
            · have hne : e.val ≠ b.val := fun h => he (Subtype.ext h)
              have hn : (count fun z => a z i = b.val ∧ a z i = e.val) = 0 := by
                unfold count
                apply Finset.sum_eq_zero
                intro z _
                exact ite_eq_right (fun p => hne (p.2.symm.trans p.1))
              have hop : (some (i,e) : L) ≠ some (i,b) :=
                fun hp => he (congrArg Prod.snd (Option.some.inj hp))
              rw [hn, ite_eq_right hop]
          · rw [pair_count a t ht ht₂ hA h i j hij, pair_count a t ht ht₂ hA h i j hij, sub_self]
            have hop : (some (j,e) : L) ≠ some (i,b) :=
              fun hp => hij (congrArg Prod.fst (Option.some.inj hp)).symm
            rw [ite_eq_right hop]
      have hsum : (∑ j, u j * (∑ z, test z * F j z)) = 0 := by
        calc
          _ = ∑ z, test z * (∑ j, u j * F j z) := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro z _
            apply Finset.sum_congr rfl
            intro j _
            ring
          _ = 0 := by simp [hzero]
      have hc' : u (some (i,b)) * c = 0 := by
        simpa [htest, mul_ite] using hsum
      exact (mul_eq_zero.mp hc').resolve_right hc.ne'
    intro j
    cases j with
    | some j => exact hsome j.1 j.2
    | none =>
      obtain ⟨z⟩ := Fintype.card_pos_iff.mp hZ
      have hz := hzero z
      rw [Fintype.sum_option] at hz
      simpa [F, contrastFeature, hsome] using hz
  have hb := hLin.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at hb
  have hL : Fintype.card L = 1 + Fintype.card D*(Fintype.card A-1) := by
    simp [L, Fintype.card_subtype_compl, Nat.add_comm]
  rwa [hL] at hb

def ArraySpec (d m t K : ℕ) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∃ a : Fin K → Fin d → Fin (qValue m),
    ∀ (T : Finset (Fin d)), T.card = t → ∀ v : Fin d → Fin (qValue m),
      (qValue m)^t * (Finset.univ.filter (fun z => ∀ i ∈ T, a z i = v i)).card = K

lemma array_iff {d m t K : ℕ} (hm : 2 ≤ m) :
    ArraySpec d m t K ↔ ∃ a : Fin K → Fin d → Fin (qValue m), Balanced a t := by
  classical
  have hm' := card_bits_four hm
  rw [card_bits] at hm'
  have hq : 0 < qValue m := by
    change 0 < 2^m-1
    omega
  have hq' : (qValue m : ℚ)^t ≠ 0 := by
    apply pow_ne_zero
    exact_mod_cast hq.ne'
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, fun T hT v => ?_⟩
    rw [Fintype.card_fin, Fintype.card_fin]
    apply (eq_div_iff hq').mpr
    rw [count_eq_card, mul_comm]
    have hv := ha T hT v
    simp only [filter_classical] at hv ⊢
    exact_mod_cast hv
  · rintro ⟨a, ha⟩
    refine ⟨a, fun T hT v => ?_⟩
    have h := ha T hT v
    rw [Fintype.card_fin, Fintype.card_fin, count_eq_card] at h
    have h' := (eq_div_iff hq').mp h
    rw [mul_comm] at h'
    simp only [filter_classical] at h' ⊢
    exact_mod_cast h'

lemma exact_protocol {d m t K : ℕ} (ht : 2 ≤ t) (htd : t < d) (hm : 2 ≤ m) (hK : 0 < K) :
    (Protocol d m t K ↔ ArraySpec d m t K) ∧
      (Protocol d m t K → (qValue m)^t ∣ K ∧ 1+d*(qValue m-1) ≤ K) := by
  classical
  have hf (h : Protocol d m t K) := protocol_to_balance hm (by omega) htd h
  constructor
  · constructor
    · exact fun h => (array_iff hm).mpr (hf h)
    · intro h
      obtain ⟨a,ha⟩ := (array_iff hm).mp h
      exact balance_to_protocol hm htd.le a ha
  · intro h
    obtain ⟨a,ha⟩ := hf h
    obtain ⟨T,_,hT⟩ := Finset.exists_subset_card_eq
      (show t ≤ (Finset.univ : Finset (Fin d)).card by simpa using htd.le)
    have hq : 0 < qValue m := by
      have h := card_bits_four hm
      rw [card_bits] at h
      change 0 < 2^m-1
      omega
    let b : Fin (qValue m) := ⟨0,hq⟩
    constructor
    · obtain ⟨a',ha'⟩ := (array_iff hm).mpr (show ∃ a, Balanced a t from ⟨a,ha⟩)
      exact ⟨_, (ha' T hT (fun _ => b)).symm⟩
    · simpa only [Fintype.card_fin] using seed_dimension a t (by simpa using htd.le)
        ht (by simpa using hK) ha b

end PEqualNP.Outside.L_lib_3251

set_option maxHeartbeats 1600000 in
theorem PEqualNP.Outside.L_lib_3251 :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ d m t K : Nat, 2 ≤ t → t < d → 2 ≤ m → 0 < K →
    let Word := Bool × (Fin d → Fin m → Bool)
    let yes := fun (x y : Word) (i : Fin d) => ∃ f : Bool,
      x.1 ≠ Bool.xor y.1 f ∧ ∀ j, x.2 i j ≠ Bool.xor (y.2 i j) f
    let q := (2 : Nat)^m - 1
    let best := (((q : ℚ)-1)/q)^t
    let feasible := ∃ (send : Fin K → Word → Fin (2^(d*(m-1))))
        (read : Fin K → Fin (2^(d*(m-1))) → Word → Fin d → Bool),
      (∀ z x y i, yes x y i → read z (send z x) y i = true) ∧
      ∀ x y (T : Finset (Fin d)), T.card = t → best * K ≤
        ((Finset.univ.filter (fun z =>
          ∀ i ∈ T, read z (send z x) y i = decide (yes x y i))).card : ℚ)
    let array := ∃ a : Fin K → Fin d → Fin q,
      ∀ (I : Finset (Fin d)), I.card = t → ∀ v : Fin d → Fin q,
        q^t * (Finset.univ.filter (fun z => ∀ i ∈ I, a z i = v i)).card = K
    (feasible ↔ array) ∧ (feasible → q^t ∣ K ∧ 1 + d*(q-1) ≤ K) := by
  dsimp only
  intro d m t K ht htd hm hK
  simpa only [PEqualNP.Outside.L_lib_3251.Protocol, PEqualNP.Outside.L_lib_3251.ArraySpec,
    PEqualNP.Outside.L_lib_3251.guarantee, PEqualNP.Outside.L_lib_3251.count_eq_card,
    PEqualNP.Outside.L_lib_3251.yes_iff, PEqualNP.Outside.L_lib_3251.decide_classical,
    PEqualNP.Outside.L_lib_3251.filter_classical] using
      PEqualNP.Outside.L_lib_3251.exact_protocol ht htd hm hK
