import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3120_aux

namespace PathHotBounds

open scoped BigOperators

theorem sum_energy {ι : Type*} (I : Finset ι) (b c : ι → ℝ) {M H : ℝ}
    (hm : 0 ≤ M) (localBound : ∀ i ∈ I, (b i)^2 * M ≤ c i * H) :
    (∑ i ∈ I, b i)^2 * M ≤ I.card * ((∑ i ∈ I, c i) * H) := by
  calc
    _ ≤ ((I.card : ℝ) * ∑ i ∈ I, (b i)^2) * M :=
      mul_le_mul_of_nonneg_right sq_sum_le_card_mul_sum_sq hm
    _ = I.card * (∑ i ∈ I, (b i)^2 * M) := by rw [mul_assoc, Finset.sum_mul]
    _ ≤ I.card * (∑ i ∈ I, c i * H) := by
      apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum localBound)
      positivity
    _ = _ := by rw [Finset.sum_mul]

theorem energy_of_sqrt {b c H M : ℝ} (hh : 0 < H) (hm : 0 < M) (hc : 0 ≤ c)
    (bound : |b/H| ≤ Real.sqrt ((c/H)/M)) : b^2 * M ≤ c*H := by
  have q : (b/H)^2 ≤ (c/H)/M := by
    rw [← sq_abs (b/H)]
    exact (Real.le_sqrt (abs_nonneg _) (by positivity)).mp bound
  apply (div_le_div_iff_of_pos_right (by positivity : 0 < H^2)).mp
  calc
    b^2*M/H^2 = (b/H)^2*M := by ring
    _ ≤ c/H := (le_div_iff₀ hm).mp q
    _ = c*H/H^2 := by field_simp

theorem normalize_hot {B Z C N K M : ℝ} (hn : 0 < N) (hm : 0 < M)
    (hmiss : |B-Z| ≤ N-C) (he : Z^2*M ≤ N*K*C) :
    |B/N| ≤ 1-C/N+Real.sqrt (K*(C/N)/M) := by
  have hsq : (Z/N)^2 ≤ K*(C/N)/M := by
    apply (le_div_iff₀ hm).mpr
    calc
      _ = Z^2*M/N^2 := by ring
      _ ≤ N*K*C/N^2 := div_le_div_of_nonneg_right he (sq_nonneg _)
      _ = _ := by field_simp
  have hz : |Z / N| ≤ Real.sqrt (K*(C/N)/M) :=
    Real.le_sqrt_of_sq_le (by simpa only [sq_abs] using hsq)
  have hr : |(B-Z)/N| ≤ 1-C/N := by
    rw [abs_div, abs_of_pos hn]
    calc
      _ ≤ (N-C)/N := div_le_div_of_nonneg_right hmiss hn.le
      _ = _ := by field_simp
  calc
    _ = |(B-Z)/N+Z/N| := by congr 1; ring
    _ ≤ |(B-Z)/N|+|Z/N| := abs_add_le _ _
    _ ≤ _ := add_le_add hr hz

noncomputable def bias {δ : Type*} (H : Finset δ) (w : δ → Prop) : ℝ := by
  classical
  exact 2*((H.filter w).card : ℝ) - (H.card : ℝ)

theorem abs_bias_le {δ : Type*} (H : Finset δ) (w : δ → Prop) :
    |bias H w| ≤ H.card := by
  classical
  have h : ((H.filter w).card : ℝ) ≤ H.card := by exact_mod_cast Finset.card_filter_le H w
  have hpos : (0:ℝ) ≤ (H.filter w).card := by positivity
  unfold bias
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem bias_sign {δ : Type*} (H : Finset δ) (w : δ → Prop) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    bias H w = ∑ d ∈ H, if w d then (1:ℝ) else -1 := by
  classical
  have eqn (d : δ) : (if w d then (1:ℝ) else -1) = 2*(if w d then (1:ℝ) else 0)-1 := by
    by_cases h : w d <;> norm_num [h]
  simp_rw [eqn]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [bias]

noncomputable def cell {δ ε : Type*} (H : Finset δ) (tag : δ → ε) (e : ε) := by
  classical
  exact H.filter (fun d => tag d = e)

noncomputable def covered {δ ε : Type*} (H : Finset δ) (tag : δ → ε) (J : Finset ε) := by
  classical
  exact H.filter (fun d => tag d ∈ J)

theorem sum_cell_card {δ ε : Type*} (H : Finset δ) (tag : δ → ε) (J : Finset ε) :
    ∑ e ∈ J, (cell H tag e).card = (covered H tag J).card := by
  classical
  exact Finset.sum_card_fiberwise_eq_card_filter H J tag

theorem sum_cell_bias {δ ε : Type*} (H : Finset δ) (tag : δ → ε) (J : Finset ε) (w : δ → Prop) :
    ∑ e ∈ J, bias (cell H tag e) w = bias (covered H tag J) w := by
  classical
  simp_rw [bias_sign]
  exact Finset.sum_fiberwise_eq_sum_filter H J tag _

theorem missed_bias {δ ε : Type*} (H : Finset δ) (tag : δ → ε) (J : Finset ε) (w : δ → Prop) :
    |bias H w - bias (covered H tag J) w| ≤ (H.card : ℝ) - (covered H tag J).card := by
  classical
  let A := covered H tag J
  have ha : A ⊆ H := Finset.filter_subset _ _
  have eqn : bias (H \ A) w + bias A w = bias H w := by
    simp_rw [bias_sign]
    exact Finset.sum_sdiff ha
  have cnt : ((H \ A).card : ℝ) = (H.card : ℝ) - A.card := by
    rw [Finset.card_sdiff_of_subset ha, Nat.cast_sub (Finset.card_le_card ha)]
  change |bias H w - bias A w| ≤ (H.card : ℝ) - A.card
  rw [show bias H w - bias A w = bias (H \ A) w by linarith, ← cnt]
  exact abs_bias_le _ _

end PathHotBounds

namespace PathHotWalsh

open scoped BigOperators

abbrev Bits (r : ℕ) := Fin r → Bool

def bitSign (a b : Bool) : ℝ := if a && b then -1 else 1
def kernel {r : ℕ} (x y : Bits r) : ℝ := ∏ i, bitSign (x i) (y i)

theorem orthogonal {r : ℕ} (y z : Bits r) :
    ∑ x : Bits r, kernel x y * kernel x z = if y = z then (2:ℝ)^r else 0 := by
  classical
  unfold kernel
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => bitSign b (y i) * bitSign b (z i))]
  by_cases eq : y = z
  · subst z
    have pair (i : Fin r) : (∑ b : Bool, bitSign b (y i) * bitSign b (y i)) = 2 := by
      cases y i <;> norm_num [bitSign]
    simp only [pair, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ite_true]
  · obtain ⟨i, diff⟩ := Function.ne_iff.mp eq
    rw [ite_eq_right eq]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hy : y i <;> cases hz : z i <;> simp_all [bitSign]

theorem parseval {r : ℕ} (g : Bits r → ℝ) :
    (∑ x : Bits r, (∑ y : Bits r, kernel x y * g y)^2) =
      (2:ℝ)^r * ∑ y : Bits r, (g y)^2 := by
  classical
  have expand (x : Bits r) :
      (∑ y : Bits r, kernel x y * g y)^2 =
        ∑ y : Bits r, ∑ z : Bits r, (kernel x y * kernel x z) * (g y * g z) := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring
  simp_rw [expand]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, orthogonal]
  simp [ite_mul, pow_two]

theorem rectangle {r : ℕ} (A : Finset (Bits r)) (f g : Bits r → ℝ)
    (rs : ∀ x ∈ A, f x ^ 2 = 1) (cs : ∀ y, g y ^ 2 = 1) :
    (∑ x ∈ A, f x * (∑ y : Bits r, kernel x y * g y)) ^ 2 ≤
      (A.card : ℝ) * ((2:ℝ)^r)^2 := by
  classical
  let T := fun x : Bits r => ∑ y : Bits r, kernel x y * g y
  have row : (∑ x ∈ A, f x^2) = (A.card : ℝ) := by
    calc
      _ = ∑ _x ∈ A, (1:ℝ) := Finset.sum_congr rfl rs
      _ = _ := by simp
  have entire : (∑ x : Bits r, T x^2) = ((2:ℝ)^r)^2 := by
    change (∑ x : Bits r, (∑ y : Bits r, kernel x y * g y)^2) = _
    rw [parseval]
    simp [cs, Bits, pow_two]
  have part : (∑ x ∈ A, T x^2) ≤ ∑ x : Bits r, T x^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun i _ _ => sq_nonneg (T i))
  calc
    _ ≤ (∑ x ∈ A, f x^2) * ∑ x ∈ A, T x^2 := Finset.sum_mul_sq_le_sq_mul_sq A f T
    _ ≤ _ := by rw [row, ← entire]; exact mul_le_mul_of_nonneg_left part (by positivity)

theorem fibers {I : Type*} [Fintype I] (r : ℕ)
    (rows : I → Finset (Bits r)) (f g : I → Bits r → ℝ)
    (rs : ∀ i x, x ∈ rows i → f i x ^ 2 = 1) (cs : ∀ i y, g i y ^ 2 = 1) :
    let total := (Fintype.card I : ℝ) * ((2:ℝ)^r)^2
    let seen := (∑ i, ((rows i).card : ℝ)) * (2:ℝ)^r
    let bias := ∑ i, ∑ x ∈ rows i, f i x * (∑ y : Bits r, kernel x y * g i y)
    bias^2 * (2:ℝ)^r ≤ seen * total := by
  classical
  dsimp only
  let d (i : I) := ∑ x ∈ rows i, f i x * (∑ y : Bits r, kernel x y * g i y)
  have per (i : I) : d i ^ 2 ≤ (rows i).card * ((2:ℝ)^r)^2 :=
    rectangle (rows i) (f i) (g i) (rs i) (cs i)
  have all : (∑ i, d i)^2 ≤ (Fintype.card I : ℝ) *
      ((∑ i, ((rows i).card : ℝ)) * ((2:ℝ)^r)^2) := by
    calc
      _ ≤ (Fintype.card I : ℝ) * ∑ i : I, d i^2 := by
        simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := d))
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum (fun i _ => per i)
  calc
    _ ≤ ((Fintype.card I : ℝ) * ((∑ i, ((rows i).card : ℝ)) * ((2:ℝ)^r)^2)) * (2:ℝ)^r :=
      mul_le_mul_of_nonneg_right all (by positivity)
    _ = _ := by ring

end PathHotWalsh

namespace PathCutCounts

open Finset

def tail (q k : ℕ) := ∑ i ∈ range (k+1), q.choose i

theorem tail_weight (q k : ℕ) (hk : k ≤ q) :
    4^(q-k) * tail q k ≤ 5^q := by
  change _ ≤ (1+4)^q
  rw [add_pow, tail, Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ range (k+1), 1^i * 4^(q-i) * q.choose i := by
      apply Finset.sum_le_sum
      intro i hi
      have le : i ≤ k := by simpa using Finset.mem_range.mp hi
      simp only [one_pow, one_mul]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega)) (by intros; omega)

private theorem five (q : ℕ) : 5^q ≤ 4^q * 2^((q+2)/3) := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    rcases q with _ | q
    · decide
    rcases q with _ | q
    · decide
    rcases q with _ | q
    · decide
    have prev := ih q (by omega)
    have shift : (q+1+1+1+2)/3 = (q+2)/3+1 := by omega
    rw [shift, pow_succ (2:ℕ)]
    simp only [pow_succ] at ⊢
    calc
      _ = 125 * 5^q := by ring
      _ ≤ 128*(4^q * 2^((q+2)/3)) := Nat.mul_le_mul (by decide) prev
      _ = _ := by ring

theorem tail_pow (q k : ℕ) (hk : k ≤ q) : tail q k ≤ 2^((q+2)/3+2*k) := by
  have H := (tail_weight q k hk).trans (five q)
  have ex : 4^q = 4^(q-k)*4^k := by rw [← pow_add, Nat.sub_add_cancel hk]
  rw [ex, Nat.mul_assoc] at H
  have pos : 0 < (4:ℕ)^(q-k) := by positivity
  have h := Nat.le_of_mul_le_mul_left H pos
  calc
    _ ≤ _ := h
    _ = _ := by rw [pow_add, pow_mul]; norm_num; exact Nat.mul_comm _ _

private theorem log_margin (q : ℕ) (hq : 64 ≤ q) : q+1 ≤ 2^(q/8) := by
  have grow : ∀ u, 8 ≤ u → 8*(u+1) ≤ 2^u := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => decide
    | succ u hu ih => rw [pow_succ]; omega
  exact (show q+1 ≤ 8*(q/8+1) by omega).trans (grow _ (by omega))

private theorem middle (q : ℕ) : 2^q ≤ (q+1)*q.choose (q/2) := by
  rw [← Nat.sum_range_choose]
  calc
    _ ≤ ∑ _i ∈ range (q+1), q.choose (q/2) := Finset.sum_le_sum (fun i _ => Nat.choose_le_middle i q)
    _ = _ := by simp

theorem few_low_pairs (q : ℕ) (hq : 64 ≤ q) :
    (2 * tail q (q/32))^2 < q.choose (q/2) := by
  let e := (q+2)/3+2*(q/32)
  have h : tail q (q/32) ≤ 2^e := tail_pow q _ (by omega)
  have enough : q/8 + (e+1)*2 < q := by dsimp [e]; omega
  have bound : (q+1)*(2*tail q (q/32))^2 < 2^q := by
    calc
      _ ≤ (2^(q/8))*(2*2^e)^2 := Nat.mul_le_mul (log_margin q hq) (Nat.pow_le_pow_left (by omega) 2)
      _ = 2^(q/8 + (e+1)*2) := by
        rw [pow_add (2:ℕ) (q/8) ((e+1)*2), pow_mul (2:ℕ) (e+1) 2, pow_succ (2:ℕ) e, Nat.mul_comm 2 (2^e)]
      _ < 2^q := Nat.pow_lt_pow_right (by decide) enough
  have less := bound.trans_le (middle q)
  exact Nat.lt_of_mul_lt_mul_left less

end PathCutCounts

namespace PathCutCounts

open Finset

def changes {q : ℕ} (S : Finset (Fin q)) : Finset (Fin q) :=
  univ.filter fun i => (i ∈ S ∧ finRotate q i ∉ S) ∨ (i ∉ S ∧ finRotate q i ∈ S)

def low {q : ℕ} (s k : ℕ) : Finset (Finset (Fin q)) :=
  (univ.powersetCard s).filter fun S => (changes S).card ≤ k

private def encode {n : ℕ} (S : Finset (Fin (n+1))) : Bool × Finset (Fin (n+1)) :=
  (decide ((0 : Fin (n+1)) ∈ S), changes S)

private theorem encode_inj (n : ℕ) : Function.Injective (@encode n) := by
  intro S T eq
  have first : (0 : Fin (n+1)) ∈ S ↔ (0 : Fin (n+1)) ∈ T := by
    simpa [encode] using congrArg Prod.fst eq
  have same : changes S = changes T := congrArg Prod.snd eq
  ext i
  induction i using Fin.induction with
  | zero => exact first
  | succ i ih =>
    have h : i.castSucc ∈ changes S ↔ i.castSucc ∈ changes T := by rw [same]
    have rot : finRotate (n+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
    simp only [changes, Finset.mem_filter, Finset.mem_univ, true_and, rot] at h
    tauto

private def smallSets (q k : ℕ) : Finset (Finset (Fin q)) :=
  (range (k+1)).biUnion (fun j => (univ : Finset (Fin q)).powersetCard j)

private theorem small_bound (q k : ℕ) : (smallSets q k).card ≤ tail q k := by
  unfold smallSets tail
  apply Finset.card_biUnion_le.trans
  simp

theorem low_bound (q s k : ℕ) (hq : 0 < q) :
    (low (q := q) s k).card ≤ 2 * tail q k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  let allCodes := (univ : Finset Bool) ×ˢ smallSets (n+1) k
  have into : Set.MapsTo (@encode n) (↑(low (q := n+1) s k) : Set _) (↑allCodes : Set _) := by
    intro S h
    obtain ⟨_, small⟩ := Finset.mem_filter.mp h
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨(changes S).card, Finset.mem_range.mpr (by omega), ?_⟩⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩
  have le := Finset.card_le_card_of_injOn encode into (encode_inj n).injOn
  calc
    _ ≤ _ := le
    _ = 2 * (smallSets (n+1) k).card := by simp [allCodes]
    _ ≤ _ := Nat.mul_le_mul_left 2 (small_bound _ _)

end PathCutCounts

namespace PathCutPerm

open scoped BigOperators

variable {α : Type*}

def move (g : Equiv.Perm α) (A : Finset α) := A.map g.toEmbedding

@[simp] theorem move_trans (g k : Equiv.Perm α) (A : Finset α) :
    move (g.trans k) A = move k (move g A) := by simp [move, Finset.map_map]

@[simp] theorem move_symm (g : Equiv.Perm α) (A : Finset α) :
    move g.symm (move g A) = A := by simp [move, Finset.map_map]

variable [Fintype α]

noncomputable def perms (α : Type*) [Fintype α] : Finset (Equiv.Perm α) := by
  classical
  exact Finset.univ

noncomputable def landing (A : Finset α) (L : Finset (Finset α)) : Finset (Equiv.Perm α) := by
  classical
  exact (perms α).filter (fun g => move g A ∈ L)

noncomputable def fiber (A B : Finset α) : Finset (Equiv.Perm α) := by
  classical
  exact Finset.univ.filter (fun g => move g A = B)

theorem fiber_card (A B C : Finset α) (hc : B.card = C.card) :
    (fiber A B).card = (fiber A C).card := by
  classical
  obtain ⟨k,hk⟩ := Equiv.Perm.exists_map_finset_eq B C hc
  change move k B = C at hk
  subst C
  apply Finset.card_nbij' (fun g : Equiv.Perm α => g.trans k) (fun g => g.trans k.symm)
  · intro g hg
    have h := (Finset.mem_filter.mp hg).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp only [move_trans,h]⟩
  · intro g hg
    have h := (Finset.mem_filter.mp hg).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp only [move_trans,h,move_symm]⟩
  · intro _ _; ext x; simp
  · intro _ _; ext x; simp

theorem fiber_count (s : ℕ) (L : Finset (Finset α))
    (hL : L ⊆ (Finset.univ : Finset α).powersetCard s)
    {A : Finset α} (hA : A.card = s) :
    ((Finset.univ : Finset α).powersetCard s).card * (landing A L).card =
      L.card * (perms α).card := by
  classical
  let P := (Finset.univ : Finset α).powersetCard s
  let G := perms α
  let m := (fiber A A).card
  have count (J : Finset (Finset α)) (sub : J ⊆ P) :
      (G.filter (fun g => move g A ∈ J)).card = J.card*m := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter G J (fun g => move g A)]
    apply Finset.sum_const_nat
    intro B hB
    apply fiber_card
    exact (Finset.mem_powersetCard.mp (sub hB)).2.trans hA.symm
  have allEq : G.filter (fun g => move g A ∈ P) = G := by
    apply Finset.filter_true_of_mem
    intro g _
    simp [P,move,hA]
  have whole := count P (Finset.Subset.refl P)
  rw [allEq] at whole
  change P.card * (G.filter (fun g => move g A ∈ L)).card = L.card * G.card
  rw [count L hL, whole]
  ring

theorem exists_disjoint_permutation (s : ℕ) (L : Finset (Finset α))
    (hL : L ⊆ (Finset.univ : Finset α).powersetCard s)
    (small : L.card^2 < (Fintype.card α).choose s) :
    ∃ g : Equiv.Perm α, ∀ A ∈ L, A.map g.toEmbedding ∉ L := by
  classical
  let G := perms α
  let P := (Finset.univ : Finset α).powersetCard s
  let row (g : Equiv.Perm α) := (L.filter (fun A => move g A ∈ L)).card
  let col (A : Finset α) := (G.filter (fun g => move g A ∈ L)).card
  have swap : (∑ g ∈ G, row g) = ∑ A ∈ L, col A := by
    simp only [row,col,Finset.card_filter]
    exact Finset.sum_comm
  have tally : P.card * (∑ g ∈ G, row g) = L.card^2 * G.card := by
    rw [swap,Finset.mul_sum]
    calc
      _ = ∑ _A ∈ L, L.card*G.card := Finset.sum_congr rfl (fun A ha =>
        fiber_count s L hL (Finset.mem_powersetCard.mp (hL ha)).2)
      _ = _ := by simp [sq,Nat.mul_assoc]
  by_contra no
  push Not at no
  have atLeast : G.card ≤ ∑ g ∈ G, row g := by
    calc
      _ = ∑ _g ∈ G, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun g _ => by
        obtain ⟨A,ha,hga⟩ := no g
        exact Finset.card_pos.mpr ⟨A,Finset.mem_filter.mpr ⟨ha,hga⟩⟩)
  have pc : P.card = (Fintype.card α).choose s := by simp [P,Finset.card_powersetCard]
  have gp : 0 < G.card := Finset.card_pos.mpr ⟨Equiv.refl α,Finset.mem_univ _⟩
  have less := Nat.mul_lt_mul_of_pos_right (small.trans_eq pc.symm) gp
  exact (not_le_of_gt less) ((Nat.mul_le_mul_left P.card atLeast).trans_eq tally)

end PathCutPerm

namespace PathCutExpander

def cut {q : ℕ} (g : Equiv.Perm (Fin q)) (S : Finset (Fin q)) : ℕ :=
  (Finset.univ.filter (fun i : Fin q =>
    (g i ∈ S ∧ g (finRotate q i) ∉ S) ∨ (g i ∉ S ∧ g (finRotate q i) ∈ S))).card

theorem cut_one {q : ℕ} (S : Finset (Fin q)) :
    cut 1 S = (PathCutCounts.changes S).card := by rfl

theorem cut_symm {q : ℕ} (g : Equiv.Perm (Fin q)) (S : Finset (Fin q)) :
    cut g.symm S = (PathCutCounts.changes (S.map g.toEmbedding)).card := by
  simp only [cut,PathCutCounts.changes,Finset.mem_map_equiv]

theorem balanced_expander (q : ℕ) (hq : 64 ≤ q) :
    ∃ g : Equiv.Perm (Fin q), ∀ S : Finset (Fin q), S.card = q/2 →
      q/32 < cut 1 S + cut g S := by
  let L := PathCutCounts.low (q := q) (q/2) (q/32)
  have bound := PathCutCounts.low_bound q (q/2) (q/32) (by omega)
  have small : L.card^2 < (Fintype.card (Fin q)).choose (q/2) := by
    rw [Fintype.card_fin]
    exact (Nat.pow_le_pow_left bound 2).trans_lt (PathCutCounts.few_low_pairs q hq)
  obtain ⟨g, hg⟩ := PathCutPerm.exists_disjoint_permutation (q/2) L (Finset.filter_subset _ _) small
  refine ⟨g.symm,fun S hs => ?_⟩
  rw [cut_one,cut_symm]
  by_contra! h
  have one : S ∈ L := Finset.mem_filter.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hs⟩,by omega⟩
  apply hg S one
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by simpa using hs⟩,by omega⟩

end PathCutExpander

namespace PathFlagSplit

open scoped BigOperators
open PathHotWalsh

variable {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]

def crossings (own : A → Bool → B) (S : Finset B) : Finset A :=
  Finset.univ.filter (fun a =>
    (own a false ∈ S ∧ own a true ∉ S) ∨ (own a false ∉ S ∧ own a true ∈ S))

abbrev Cross (own : A → Bool → B) (S : Finset B) := ↥(crossings own S)
abbrev Internal (own : A → Bool → B) (S : Finset B) := {a : A // a ∉ crossings own S}
abbrev Frozen (own : A → Bool → B) (S : Finset B) := Internal own S → Bool → Bool

noncomputable def rank (own : A → Bool → B) (S : Finset B) :
    Cross own S ≃ Fin (crossings own S).card := Fintype.equivFinOfCardEq (Fintype.card_coe _)

def rowEnd (own : A → Bool → B) (S : Finset B) (a : A) : Bool := decide (own a false ∉ S)

omit [DecidableEq A] in
private theorem row_iff (own : A → Bool → B) (S : Finset B) {a : A}
    (h : a ∈ crossings own S) (b : Bool) : own a b ∈ S ↔ b = rowEnd own S a := by
  rcases (Finset.mem_filter.mp h).2 with ⟨hf,ht⟩ | ⟨hf,ht⟩ <;>
    cases b <;> simp [rowEnd,hf,ht]

noncomputable def pack (own : A → Bool → B) (S : Finset B) (f : Frozen own S)
    (x y : Bits (crossings own S).card) (a : A) (b : Bool) : Bool :=
  if ha : a ∈ crossings own S then
    if b = rowEnd own S a then x (rank own S ⟨a,ha⟩) else y (rank own S ⟨a,ha⟩)
  else f ⟨a,ha⟩ b

noncomputable def split (own : A → Bool → B) (S : Finset B) :
    (Frozen own S × (Bits (crossings own S).card × Bits (crossings own S).card)) ≃
      (A → Bool → Bool) where
  toFun d := pack own S d.1 d.2.1 d.2.2
  invFun z := (fun a b => z a b,
    (fun i => let a := (rank own S).symm i; z a (rowEnd own S a)),
    fun i => let a := (rank own S).symm i; z a (!(rowEnd own S a)))
  left_inv := by
    rintro ⟨f,x,y⟩
    apply Prod.ext
    · funext a b
      simp [pack,a.property]
    · apply Prod.ext
      · funext i
        simp [pack,((rank own S).symm i).property]
      · funext i
        simp [pack,((rank own S).symm i).property]
  right_inv := by
    intro z
    funext a b
    by_cases ha : a ∈ crossings own S
    · simp only [pack,dite_eq_left ha,Equiv.symm_apply_apply]
      cases b <;> cases rowEnd own S a <;> rfl
    · simp [pack,ha]

theorem row_fixed (own : A → Bool → B) (S : Finset B) (f : Frozen own S)
    (x y y' : Bits (crossings own S).card) (a : A) (b : Bool) (h : own a b ∈ S) :
    split own S (f,x,y) a b = split own S (f,x,y') a b := by
  change pack .. = pack ..
  by_cases ha : a ∈ crossings own S
  · simp [pack,ha,(row_iff own S ha b).mp h]
  · simp [pack,ha]

theorem col_fixed (own : A → Bool → B) (S : Finset B) (f : Frozen own S)
    (x x' y : Bits (crossings own S).card) (a : A) (b : Bool) (h : own a b ∉ S) :
    split own S (f,x,y) a b = split own S (f,x',y) a b := by
  change pack .. = pack ..
  by_cases ha : a ∈ crossings own S
  · have hn : b ≠ rowEnd own S a := fun eq => h ((row_iff own S ha b).mpr eq)
    simp [pack,ha,hn]
  · simp [pack,ha]

def globalSign (z : A → Bool → Bool) : ℝ := ∏ a, bitSign (z a false) (z a true)

noncomputable def frozenSign (own : A → Bool → B) (S : Finset B) (f : Frozen own S) : ℝ :=
  ∏ a : Internal own S, bitSign (f a false) (f a true)

theorem frozenSign_sq (own : A → Bool → B) (S : Finset B) (f : Frozen own S) :
    (frozenSign own S f)^2 = 1 := by
  unfold frozenSign
  rw [← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro a _
  cases f a false <;> cases f a true <;> norm_num [bitSign]

theorem factor (own : A → Bool → B) (S : Finset B) (f : Frozen own S)
    (x y : Bits (crossings own S).card) :
    globalSign (split own S (f,x,y)) = frozenSign own S f * kernel x y := by
  let z := pack own S f x y
  let term (a : A) := bitSign (z a false) (z a true)
  have left (a : Cross own S) :
      term a = bitSign (x (rank own S a)) (y (rank own S a)) := by
    cases h : rowEnd own S a <;> simp [term,z,pack,a.property,h,bitSign,and_comm]
  have right (a : Internal own S) : term a = bitSign (f a false) (f a true) := by
    simp [term,z,pack,a.property]
  have crossProd : (∏ a : Cross own S, term a) = kernel x y :=
    Fintype.prod_equiv (rank own S) _ _ left
  have intProd : (∏ a : Internal own S, term a) = frozenSign own S f :=
    Finset.prod_congr rfl (fun a _ => right a)
  change (∏ a : A, term a) = _
  calc
    _ = (∏ a : Cross own S, term a) * ∏ a : Internal own S, term a := by
      convert (Fintype.prod_subtype_mul_prod_subtype (fun a => a ∈ crossings own S) term).symm using 2
      congr
      exact Subsingleton.elim _ _
    _ = _ := by rw [crossProd,intProd,mul_comm]

end PathFlagSplit

namespace PathFlagCycles

open PathFlagSplit PathHotWalsh
open scoped BigOperators

abbrev Arc (q : ℕ) := Bool × Fin q
abbrev Flags (q : ℕ) := Fin q → Bool → Bool → Bool

def order {q : ℕ} (p : Equiv.Perm (Fin q)) (c : Bool) := if c then p else 1

def owner {q : ℕ} (p : Equiv.Perm (Fin q)) (a : Arc q) (b : Bool) : Fin q :=
  order p a.1 (if b then finRotate q a.2 else a.2)

def byOwner {q : ℕ} (p : Equiv.Perm (Fin q)) (i : Fin q) (c b : Bool) : Arc q :=
  (c, if b then (finRotate q).symm ((order p c).symm i) else (order p c).symm i)

@[simp] theorem owner_byOwner {q : ℕ} (p : Equiv.Perm (Fin q)) (i : Fin q) (c b : Bool) :
    owner p (byOwner p i c b) b = i := by
  cases b <;> simp only [owner,byOwner,Bool.false_eq_true,ite_false,ite_true,Equiv.apply_symm_apply]

@[simp] theorem byOwner_owner {q : ℕ} (p : Equiv.Perm (Fin q)) (a : Arc q) (b : Bool) :
    byOwner p (owner p a b) a.1 b = a := by
  cases a
  cases b <;> simp only [owner,byOwner,Bool.false_eq_true,ite_false,ite_true,Equiv.symm_apply_apply]

def bankFlags {q : ℕ} (p : Equiv.Perm (Fin q)) : (Arc q → Bool → Bool) ≃ Flags q where
  toFun z i c b := z (byOwner p i c b) b
  invFun z a b := z (owner p a b) a.1 b
  left_inv z := by funext a b; simp
  right_inv z := by
    funext i c b
    change z (owner p (byOwner p i c b) b) c b = _
    rw [owner_byOwner]

theorem count {q : ℕ} (p : Equiv.Perm (Fin q)) (S : Finset (Fin q)) :
    (crossings (owner p) S).card = PathCutExpander.cut 1 S + PathCutExpander.cut p S := by
  simp only [crossings,PathCutExpander.cut,Finset.card_filter,Fintype.sum_prod_type,
    Fintype.sum_bool,owner,order]
  simp [Nat.add_comm]

noncomputable def bankSplit {q : ℕ} (p : Equiv.Perm (Fin q)) (S : Finset (Fin q)) :=
  (split (owner p) S).trans (bankFlags p)

theorem row_fixed {q : ℕ} (p : Equiv.Perm (Fin q)) (S : Finset (Fin q))
    (f : Frozen (owner p) S) (x y y' : Bits (crossings (owner p) S).card)
    (i : Fin q) (hi : i ∈ S) :
    bankSplit p S (f,x,y) i = bankSplit p S (f,x,y') i := by
  funext c b
  apply PathFlagSplit.row_fixed
  simpa using hi

theorem col_fixed {q : ℕ} (p : Equiv.Perm (Fin q)) (S : Finset (Fin q))
    (f : Frozen (owner p) S) (x x' y : Bits (crossings (owner p) S).card)
    (i : Fin q) (hi : i ∉ S) :
    bankSplit p S (f,x,y) i = bankSplit p S (f,x',y) i := by
  funext c b
  apply PathFlagSplit.col_fixed
  simpa using hi

theorem factor {q : ℕ} (p : Equiv.Perm (Fin q)) (S : Finset (Fin q))
    (f : Frozen (owner p) S) (x y : Bits (crossings (owner p) S).card) :
    globalSign ((bankFlags p).symm (bankSplit p S (f,x,y))) =
      frozenSign (owner p) S f * kernel x y := by
  simp [bankSplit,PathFlagSplit.factor]

end PathFlagCycles

namespace PathHotEvent

open PathHotWalsh
open scoped BigOperators Classical
noncomputable section

def sign (b : Bool) : ℝ := if b then 1 else -1

theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]

private theorem sign_score (a b : Bool) :
    (if a = b then (1:ℝ) else -1) = sign a * sign b := by
  cases a <;> cases b <;> norm_num [sign]

abbrev Config (I : Type*) (r : ℕ) := I × (Bits r × Bits r)

theorem block_energy {G I : Type*} [Fintype I] {r : ℕ}
    (H : Finset G) (split : Config I r ≃ H)
    (event : G → Prop) (truth ans : G → Bool) (phase : I → ℝ)
    (unitPhase : ∀ i, phase i ^ 2 = 1)
    (walsh : ∀ i x y, sign (truth (split (i,x,y))) = phase i * kernel x y)
    (row : ∀ i x y z, event (split (i,x,y)) ↔ event (split (i,x,z)))
    (col : ∀ i x z y, event (split (i,x,y)) → event (split (i,z,y)) →
      ans (split (i,x,y)) = ans (split (i,z,y))) :
    (PathHotBounds.bias (H.filter event) (fun D => ans D = truth D))^2 * (2:ℝ)^r ≤
      ((H.filter event).card : ℝ) * (H.card : ℝ) := by
  classical
  let z0 : Bits r := fun _ => false
  let rows (i : I) := Finset.univ.filter (fun x : Bits r => event (split (i,x,z0)))
  let rep (i : I) := if h : (rows i).Nonempty then h.choose else z0
  let g (i : I) (y : Bits r) := sign (ans (split (i,rep i,y)))
  have mem (i : I) (x y : Bits r) : x ∈ rows i ↔ event (split (i,x,y)) := by
    simpa [rows] using row i x z0 y
  have answer (i : I) (x y : Bits r) (hx : x ∈ rows i) :
      sign (ans (split (i,x,y))) = g i y := by
    have ne : (rows i).Nonempty := ⟨x,hx⟩
    have hrep : rep i ∈ rows i := by simpa [rep, ne] using ne.choose_spec
    exact congrArg sign (col i x (rep i) y ((mem _ _ _).mp hx) ((mem _ _ _).mp hrep))
  have reindex (w : G → ℝ) :
      (∑ D ∈ H, w D) = ∑ i : I, ∑ x : Bits r, ∑ y : Bits r, w (split (i,x,y)) := by
    calc
      _ = ∑ D : H, w D := (Finset.sum_coe_sort H w).symm
      _ = ∑ a : Config I r, w (split a) := (Equiv.sum_comp split (fun D : H => w D)).symm
      _ = _ := by rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  have total : (H.card : ℝ) = (Fintype.card I : ℝ)*((2:ℝ)^r)^2 := by
    have ct := Fintype.card_congr split
    simp [Config, Bits, Fintype.card_prod] at ct
    exact_mod_cast (show H.card = Fintype.card I * (2^r)^2 by simpa [pow_two] using ct.symm)
  have size : ((H.filter event).card : ℝ) = (∑ i, ((rows i).card : ℝ)) * (2:ℝ)^r := by
    calc
      _ = ∑ D ∈ H, if event D then (1:ℝ) else 0 := by simp
      _ = _ := reindex _
      _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        simp_rw [← mem]
        calc
          _ = ∑ x : Bits r, if x ∈ rows i then (2:ℝ)^r else 0 := by
            apply Finset.sum_congr rfl
            intro x _
            by_cases h : x ∈ rows i <;> simp [h, Bits]
          _ = _ := by simp
  have score : PathHotBounds.bias (H.filter event) (fun D => ans D = truth D) =
      ∑ i : I, ∑ x ∈ rows i, phase i * (∑ y : Bits r, kernel x y * g i y) := by
    rw [PathHotBounds.bias_sign, Finset.sum_filter, reindex]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ rows i
    · simp only [← mem, hx, ite_true]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      have eqn := sign_score (ans (split (i,x,y))) (truth (split (i,x,y)))
      calc
        _ = sign (ans (split (i,x,y))) * sign (truth (split (i,x,y))) := by
          by_cases h : ans (split (i,x,y)) = truth (split (i,x,y)) <;> simpa [h] using eqn
        _ = _ := by rw [walsh, answer i x y hx]; ring
    · simp only [← mem, hx, ite_false, Finset.sum_const_zero]
  rw [size, total, score]
  exact fibers r rows (fun i _ => phase i) g (fun i _ _ => unitPhase i) (fun i y => sign_sq _)

end
end PathHotEvent

namespace PathBankDensity3131
open scoped Classical

variable {E : Type} [Fintype E] {q : ℕ}

theorem extend (fixed : Finset E) (owner : E → Fin q) (pos : 0 < q)
    (room : 2*fixed.card + 2*q ≤ Fintype.card E) :
    ∃ bank : E → Fin q, (∀ e ∈ fixed, bank e = owner e) ∧
      ∀ b, Fintype.card E ≤ 2*q*(Finset.univ.filter (fun e => bank e = b)).card := by
  classical
  let N := Fintype.card E
  let t := N/(2*q) + 1
  let fresh := Finset.univ \ fixed
  have split := Nat.div_add_mod N (2*q)
  have small := Nat.mod_lt N (show 0 < 2*q by omega)
  have reach : N ≤ 2*q*t := by dsimp [t]; rw [Nat.mul_add_one]; omega
  have fit : q*t + fixed.card ≤ N := by
    have twice : 2*(q*t + fixed.card) = (2*q)*(N/(2*q)) + (2*q + 2*fixed.card) := by
      dsimp [t]; ring
    change 2*fixed.card + 2*q ≤ N at room
    omega
  have slots : Fintype.card (Fin q × Fin t) ≤ Fintype.card fresh := by
    rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
      Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    change q*t ≤ N-fixed.card
    omega
  obtain ⟨embed⟩ := Function.Embedding.nonempty_of_card_le slots
  let picked (p : Fin q × Fin t) : E := (embed p).val
  have inj : Function.Injective picked := fun _ _ eq => embed.injective (Subtype.ext eq)
  let bank (e : E) := if h : ∃ p, picked p = e then h.choose.1 else owner e
  have assigned (p : Fin q × Fin t) : bank (picked p) = p.1 := by
    have hit : ∃ a, picked a = picked p := ⟨p,rfl⟩
    rw [show bank (picked p) = hit.choose.1 from dite_eq_left hit]
    exact congrArg Prod.fst (inj hit.choose_spec)
  refine ⟨bank, ?_, ?_⟩
  · intro e he
    have miss : ¬∃ p, picked p = e := by
      rintro ⟨p,rfl⟩
      exact (Finset.mem_sdiff.mp (embed p).property).2 he
    exact dite_eq_right miss
  · intro b
    let fiber := Finset.univ.filter (fun e => bank e = b)
    let map (j : Fin t) : fiber :=
      ⟨picked (b,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,assigned (b,j)⟩⟩
    have inject : Function.Injective map := by
      intro j k eq
      have same : picked (b,j) = picked (b,k) := congrArg (fun z : fiber => z.val) eq
      exact congrArg Prod.snd (inj same)
    have lower := Fintype.card_le_of_injective map inject
    rw [Fintype.card_coe,Fintype.card_fin] at lower
    exact reach.trans (Nat.mul_le_mul_left _ lower)

theorem path_family (n : ℕ) (fixed : Finset E) (owner : E → Fin q) (pos : 0 < q)
    (edges : Fintype.card E = n*n) (forced : fixed.card ≤ 128*q) (large : 48*q+8 ≤ n) :
    ∃ bank : E → Fin q, (∀ e ∈ fixed, bank e = owner e) ∧
      ∀ b, n*n ≤ 2*q*(Finset.univ.filter (fun e => bank e = b)).card := by
  rw [←edges]
  apply extend fixed owner pos
  rw [edges]
  have prod := Nat.mul_le_mul (show 48*q ≤ n by omega) (show 6 ≤ n by omega)
  omega

end PathBankDensity3131

namespace PathMaskFamily

open Finset
open scoped Classical
noncomputable section

variable {q : ℕ} {E : Type} [Fintype E] [DecidableEq E]

abbrev Key (q : ℕ) := Fin q × Fin 4
abbrev Input (q : ℕ) := Fin q → Fin 16
def bits : Fin 16 ≃ (Fin 4 → Bool) := Fintype.equivOfCardEq (by decide)
def scope (shape : Key q → Bool → Finset E) (i : Key q) := shape i false ∪ shape i true

def graph (C : Finset E) (shape : Key q → Bool → Finset E) (x : Input q) :=
  C ∪ univ.biUnion (fun i : Key q => shape i (bits (x i.1) i.2))

def mask (bank : E → Fin q) (b : Fin q) (D : Finset E) := D.filter fun e => bank e = b

omit [Fintype E] in
private theorem toScope (shape : Key q → Bool → Finset E) (i : Key q) (u : Bool) :
    shape i u ⊆ scope shape i := by
  cases u
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right

private theorem visible (C : Finset E) (shape : Key q → Bool → Finset E)
    (apart : ∀ i j, i ≠ j → Disjoint (scope shape i) (scope shape j))
    (base : ∀ i, Disjoint C (scope shape i)) (x : Input q) (i : Key q) (e : E)
    (he : e ∈ scope shape i) :
    e ∈ graph C shape x ↔ e ∈ shape i (bits (x i.1) i.2) := by
  simp only [graph, mem_union, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro (common | ⟨j,hj⟩)
    · exact False.elim (Finset.disjoint_left.mp (base i) common he)
    · by_cases hi : i = j
      · subst j; exact hj
      · exact False.elim (Finset.disjoint_left.mp (apart i j hi) he (toScope shape j _ hj))
  · intro h
    exact Or.inr ⟨i,h⟩

private theorem agree (C : Finset E) (shape : Key q → Bool → Finset E)
    (bank : E → Fin q) (owns : ∀ i e, e ∈ scope shape i → bank e = i.1)
    (b : Fin q) (x y : Input q) (h : x b = y b) :
    mask bank b (graph C shape x) = mask bank b (graph C shape y) := by
  ext e
  simp only [mask, mem_filter, graph, mem_union, mem_biUnion, mem_univ, true_and]
  have dir (u v : Input q) (he : bank e = b) (same : u b = v b) :
      (∃ i : Key q, e ∈ shape i (bits (u i.1) i.2)) →
      ∃ i : Key q, e ∈ shape i (bits (v i.1) i.2) := by
    rintro ⟨i,hi⟩
    have pos := (owns i e (toScope shape i _ hi)).symm.trans he
    exact ⟨i, by simpa [pos, same] using hi⟩
  constructor
  · rintro ⟨hc | hw,he⟩
    · exact ⟨Or.inl hc, he⟩
    · exact ⟨Or.inr (dir x y he h hw),he⟩
  · rintro ⟨hc | hw,he⟩
    · exact ⟨Or.inl hc, he⟩
    · exact ⟨Or.inr (dir y x he h.symm hw),he⟩

theorem same_symbol (C : Finset E) (shape : Key q → Bool → Finset E)
    (apart : ∀ i j, i ≠ j → Disjoint (scope shape i) (scope shape j))
    (base : ∀ i, Disjoint C (scope shape i))
    (different : ∀ i, shape i false ≠ shape i true)
    (bank : E → Fin q) (owns : ∀ i e, e ∈ scope shape i → bank e = i.1)
    (b : Fin q) (x y : Input q) :
    mask bank b (graph C shape x) = mask bank b (graph C shape y) ↔ x b = y b := by
  refine ⟨?_,agree C shape bank owns b x y⟩
  intro same
  apply bits.injective
  funext j
  let i : Key q := (b,j)
  have H : shape i (bits (x b) j) = shape i (bits (y b) j) := by
    ext e
    by_cases he : e ∈ scope shape i
    · have obs : e ∈ mask bank b (graph C shape x) ↔ e ∈ mask bank b (graph C shape y) := by rw [same]
      simp only [mask, mem_filter, owns i e he, i, and_true] at obs
      exact (visible C shape apart base x i e he).symm.trans (obs.trans (visible C shape apart base y i e he))
    · exact iff_of_false (fun h => he (toScope shape i _ h)) (fun h => he (toScope shape i _ h))
  cases v : bits (x b) j <;> cases u : bits (y b) j <;> rw [v,u] at H
  · exact False.elim (different i H)
  · exact False.elim (different i H.symm)

def forced (shape : Key q → Bool → Finset E) := univ.biUnion (scope shape)

theorem balanced_encoding (n : ℕ) (C : Finset E) (shape : Key q → Bool → Finset E)
    (apart : ∀ i j, i ≠ j → Disjoint (scope shape i) (scope shape j))
    (base : ∀ i, Disjoint C (scope shape i)) (different : ∀ i, shape i false ≠ shape i true)
    (pos : 0 < q) (size : Fintype.card E = n*n) (budget : (forced shape).card ≤ 128*q)
    (large : 48*q+8 ≤ n) :
    ∃ (bank : E → Fin q) (symbol : Fin q → Fin 16 → Finset E),
      (∀ b, n*n ≤ 2*q*(univ.filter (fun e => bank e = b)).card) ∧
      Function.Injective (graph C shape) ∧
      (∀ x b, mask bank b (graph C shape x) = symbol b (x b)) ∧
      (∀ b, Function.Injective (symbol b)) ∧
      (univ.image (graph C shape)).card = 16^q ∧
      ∀ b, ((univ.image (graph C shape)).image (mask bank b)).card = 16 := by
  classical
  let default : Fin q := ⟨0,pos⟩
  let owner (e : E) := if h : ∃ i, e ∈ scope shape i then h.choose.1 else default
  obtain ⟨bank, fixed, density⟩ := PathBankDensity3131.path_family n (forced shape) owner pos size budget large
  have owns (i : Key q) (e : E) (he : e ∈ scope shape i) : bank e = i.1 := by
    have hex : ∃ j, e ∈ scope shape j := ⟨i,he⟩
    have uni : hex.choose = i := by
      by_contra ne
      exact Finset.disjoint_left.mp (apart _ _ ne) hex.choose_spec he
    rw [fixed e (Finset.mem_biUnion.mpr ⟨i,mem_univ _,he⟩)]
    simp only [owner, dite_eq_left hex, uni]
  let symbol (b : Fin q) (u : Fin 16) := mask bank b (graph C shape (fun _ => u))
  have loc (x : Input q) (b : Fin q) : mask bank b (graph C shape x) = symbol b (x b) :=
    agree C shape bank owns b _ _ rfl
  have obs := same_symbol C shape apart base different bank owns
  have inj : Function.Injective (graph C shape) := by
    intro x y h
    funext b
    exact (obs b x y).mp (congrArg (mask bank b) h)
  refine ⟨bank,symbol,density,inj,loc,?_,?_,?_⟩
  · intro b u v h
    exact (obs b (fun _ => u) (fun _ => v)).mp h
  · simp [Finset.card_image_of_injective _ inj, Input]
  · intro b
    have im : (univ.image (graph C shape)).image (mask bank b) = univ.image (symbol b) := by
      ext E0
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨x,rfl⟩,rfl⟩
        exact ⟨x b,(loc x b).symm⟩
      · rintro ⟨u,rfl⟩
        exact ⟨_,⟨fun _ => u,rfl⟩,rfl⟩
    rw [im,Finset.card_image_of_injective]
    · simp
    · intro u v h
      exact (obs b (fun _ => u) (fun _ => v)).mp h

end
end PathMaskFamily

namespace PathProgramEnergy3131

open PathFlagCycles PathFlagSplit PathHotWalsh
open scoped Classical
noncomputable section

def slot : (Bool × Bool) ≃ Fin 4 := Fintype.equivOfCardEq (by decide)

def letter : Fin 16 ≃ (Bool → Bool → Bool) where
  toFun v c b := PathMaskFamily.bits v (slot (c,b))
  invFun z := PathMaskFamily.bits.symm (fun j => z (slot.symm j).1 (slot.symm j).2)
  left_inv v := by apply PathMaskFamily.bits.injective; funext j; simp
  right_inv z := by funext c b; simp

def unpack {q : ℕ} : (Fin q → Fin 16) ≃ Flags q where
  toFun x i := letter (x i)
  invFun z i := letter.symm (z i)
  left_inv _ := by funext; simp
  right_inv _ := by funext i; simp

theorem local_energy {G : Type} {q : ℕ} (p : Equiv.Perm (Fin q)) (H : Finset G)
    (enc : (Fin q → Fin 16) ≃ H) (event : G → Prop) (ans truth : G → Bool)
    (flip : ℝ) (flipSq : flip^2 = 1)
    (target : ∀ x, PathHotEvent.sign (truth (enc x)) =
      flip * globalSign ((bankFlags p).symm (unpack x)))
    (S : Finset (Fin q)) (expanded : q/32 < PathCutExpander.cut 1 S + PathCutExpander.cut p S)
    (row : ∀ x y : Fin q → Fin 16, (∀ i ∈ S, x i = y i) → (event (enc x) ↔ event (enc y)))
    (col : ∀ x y : Fin q → Fin 16, event (enc x) → event (enc y) →
      (∀ i ∉ S, x i = y i) → ans (enc x) = ans (enc y)) :
    (PathHotBounds.bias (H.filter event) (fun D => ans D = truth D))^2 * (2:ℝ)^(q/32+1) ≤
      ((H.filter event).card : ℝ) * H.card := by
  classical
  let own := owner p
  let r := (crossings own S).card
  let I := Frozen own S
  let decode := (bankSplit p S).trans (unpack.symm.trans enc)
  have row_eq (i : I) (x y z : Bits r) : event (decode (i,x,y)) ↔ event (decode (i,x,z)) := by
    apply row
    intro b hb
    exact congrArg letter.symm (PathFlagCycles.row_fixed p S i x y z b hb)
  have col_eq (i : I) (x z y : Bits r) (hx : event (decode (i,x,y))) (hz : event (decode (i,z,y))) :
      ans (decode (i,x,y)) = ans (decode (i,z,y)) := by
    apply col _ _ hx hz
    intro b hb
    exact congrArg letter.symm (PathFlagCycles.col_fixed p S i x z y b hb)
  have sign_eq (i : I) (x y : Bits r) :
      PathHotEvent.sign (truth (decode (i,x,y))) = (flip * frozenSign own S i) * kernel x y := by
    change PathHotEvent.sign (truth (enc (unpack.symm (bankSplit p S (i,x,y))))) = _
    rw [target, Equiv.apply_symm_apply, PathFlagCycles.factor, mul_assoc]
  have bound := PathHotEvent.block_energy H decode event truth ans (fun i => flip * frozenSign own S i)
    (fun i => by rw [mul_pow, flipSq, frozenSign_sq, one_mul]) sign_eq row_eq col_eq
  have hr : q/32+1 ≤ r := by change q/32+1 ≤ (crossings (owner p) S).card; rw [count]; omega
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hr)
    (sq_nonneg _)).trans bound

end
end PathProgramEnergy3131

namespace CycleScan3131

def pack (acc first prev : Bool) : Fin 8 :=
  Fin.ofNat 8 (4*acc.toNat + 2*first.toNat + prev.toNat)

def acc (s : Fin 8) := s.val.testBit 2
def first (s : Fin 8) := s.val.testBit 1
def prev (s : Fin 8) := s.val.testBit 0

theorem unpack : ∀ a b c : Bool,
    acc (pack a b c) = a ∧ first (pack a b c) = b ∧ prev (pack a b c) = c := by
  decide +kernel

def read (s : Fin 8) : Bool := xor (acc s) (prev s && first s)

def step (i : ℕ) (s : Fin 8) (incoming outgoing : Bool) : Fin 8 :=
  if i = 0 then pack (read s) incoming outgoing
  else pack (xor (acc s) (prev s && incoming)) (first s) outgoing

def oddBit (n : ℕ) : Bool := decide (n % 2 = 1)

theorem odd_add_bit (n : ℕ) (b : Bool) : oddBit (n+b.toNat) = xor (oddBit n) b := by
  cases b with
  | false => simp [oddBit]
  | true =>
    by_cases h : n % 2 = 1
    · have k : (n+1) % 2 ≠ 1 := by omega
      simp [oddBit, h, k]
    · have k : (n+1) % 2 = 1 := by omega
      simp [oddBit, h, k]

def openCount (a b : ℕ → Bool) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (b i && a (i+1)).toNat

def circleCount (a b : ℕ → Bool) (q : ℕ) : ℕ :=
  openCount a b (q-1) + (b (q-1) && a 0).toNat

def stateAt (u : Fin 8) (a b : ℕ → Bool) : ℕ → Fin 8
  | 0 => u
  | n+1 => pack (xor (read u) (oddBit (openCount a b n))) (a 0) (b n)

theorem stateAt_succ (u : Fin 8) (a b : ℕ → Bool) (i : ℕ) :
    stateAt u a b (i+1) = step i (stateAt u a b i) (a i) (b i) := by
  cases i with
  | zero => simp [stateAt, step, openCount, oddBit]
  | succ i =>
    simp only [stateAt, step, Nat.add_one_ne_zero, ↓reduceIte]
    rw [(unpack _ _ _).1, (unpack _ _ _).2.1, (unpack _ _ _).2.2]
    simp only [openCount, Finset.sum_range_succ, odd_add_bit, Bool.xor_assoc]

theorem read_stateAt (u : Fin 8) (a b : ℕ → Bool) (q : ℕ) (hq : 0 < q) :
    read (stateAt u a b q) = xor (read u) (oddBit (circleCount a b q)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  simp only [circleCount, Nat.succ_sub_one, stateAt, read, (unpack _ _ _).1,
    (unpack _ _ _).2.1, (unpack _ _ _).2.2, odd_add_bit, Bool.xor_assoc]

def twoState (q : ℕ) (a b c d : ℕ → Bool) (n : ℕ) : Fin 8 :=
  if n ≤ q then stateAt 0 a b n else stateAt (stateAt 0 a b q) c d (n-q)

theorem twoState_zero (q : ℕ) (a b c d : ℕ → Bool) : twoState q a b c d 0 = 0 := by
  simp [twoState,stateAt]

theorem twoState_first (q : ℕ) (a b c d : ℕ → Bool) (i : Fin q) :
    twoState q a b c d (i.val+1) = step i.val (twoState q a b c d i.val) (a i.val) (b i.val) := by
  simp [twoState, i.isLt.le, Nat.succ_le_of_lt i.isLt, stateAt_succ]

theorem twoState_second (q : ℕ) (a b c d : ℕ → Bool) (i : Fin q) :
    twoState q a b c d (q+i.val+1) = step i.val (twoState q a b c d (q+i.val)) (c i.val) (d i.val) := by
  rcases i with ⟨i,hi⟩
  cases i with
  | zero =>
    simpa [twoState, show q+1-q=1 by omega, stateAt] using
      stateAt_succ (stateAt 0 a b q) c d 0
  | succ i =>
    have h : ¬ q + (i+1) ≤ q := by omega
    have hh : ¬ q + (i+1) + 1 ≤ q := by omega
    simp only [twoState,h,hh,↓reduceIte]
    rw [show q+(i+1)+1-q = (i+1)+1 by omega, show q+(i+1)-q = i+1 by omega, stateAt_succ]

theorem read_twoState (q : ℕ) (hq : 0 < q) (a b c d : ℕ → Bool) :
    read (twoState q a b c d (2*q)) = xor (oddBit (circleCount a b q)) (oddBit (circleCount c d q)) := by
  have h : ¬ 2*q ≤ q := by omega
  simp only [twoState,h,↓reduceIte,show 2*q-q=q by omega,read_stateAt _ _ _ q hq]
  simp [show read 0 = false by decide +kernel]

end CycleScan3131

namespace PathSweep3131

open scoped BigOperators Classical
open CycleScan3131 PathFlagCycles PathFlagSplit PathHotWalsh
noncomputable section

def stream {q : ℕ} (a : Fin q → Bool) (i : ℕ) : Bool :=
  if h : i < q then a ⟨i,h⟩ else false

@[simp] theorem stream_get {q : ℕ} (a : Fin q → Bool) (i : Fin q) :
    stream a i.val = a i := by simp [stream,i.isLt]

theorem circle_sum {q : ℕ} (hq : 0 < q) (a b : Fin q → Bool) :
    circleCount (stream a) (stream b) q =
      ∑ i : Fin q, (b i && a (finRotate q i)).toNat := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  rw [Fin.sum_univ_castSucc]
  unfold circleCount openCount
  rw [Nat.succ_sub_one, ← Fin.sum_univ_eq_sum_range]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i _
    rw [show finRotate (k+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]
    exact congrArg₂ (fun x y => (x && y).toNat) (stream_get b i.castSucc) (stream_get a i.succ)
  · rw [finRotate_last]
    exact congrArg₂ (fun x y => (x && y).toNat) (stream_get b (Fin.last k)) (stream_get a 0)

def paritySign (b : Bool) : ℝ := if b then -1 else 1

theorem parity_xor (a b : Bool) : paritySign (xor a b) = paritySign a * paritySign b := by
  cases a <;> cases b <;> norm_num [paritySign]

theorem parity_odd (n : ℕ) : paritySign (oddBit n) = (-1:ℝ)^n := by
  induction n with
  | zero => norm_num [oddBit,paritySign]
  | succ n ih =>
    have a := odd_add_bit n true
    rw [Bool.toNat_true] at a
    rw [a,parity_xor,ih,pow_succ]
    rfl

private theorem arc_sign (a b : Bool) : ((-1:ℝ)^(a && b).toNat) = bitSign a b := by
  cases a <;> cases b <;> norm_num [bitSign]

def line {q : ℕ} (p : Equiv.Perm (Fin q)) (z : Flags q) (c b : Bool) : ℕ → Bool :=
  stream (fun i => z (order p c i) c b)

def scan {q : ℕ} (p : Equiv.Perm (Fin q)) (z : Flags q) (t : ℕ) : Fin 8 :=
  twoState q (line p z false true) (line p z false false)
    (line p z true true) (line p z true false) t

theorem scan_sign {q : ℕ} (hq : 0 < q) (p : Equiv.Perm (Fin q)) (z : Flags q) :
    PathHotEvent.sign (read (scan p z (2*q))) = -globalSign ((bankFlags p).symm z) := by
  have per (c : Bool) : paritySign (oddBit (circleCount (line p z c true) (line p z c false) q)) =
      ∏ i : Fin q, bitSign (z (order p c i) c false) (z (order p c (finRotate q i)) c true) := by
    unfold line
    rw [parity_odd,circle_sum hq,← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => arc_sign _ _
  have negSign (b : Bool) : PathHotEvent.sign b = -paritySign b := by
    cases b <;> norm_num [PathHotEvent.sign,paritySign]
  rw [negSign,scan,read_twoState q hq,parity_xor,per,per]
  unfold globalSign
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  simp [bankFlags,owner,mul_comm]

def StateGoal {G Z : Type*} {q : ℕ} (H : Finset G) (mask : Fin q → G → Z) (good : G → Prop) : Prop :=
  ∃ (orderA orderB : Equiv.Perm (Fin q)) (state : ℕ → G → Fin 8)
    (stepA stepB : Fin q → Fin 8 → Z → Fin 8) (rd : Fin 8 → Bool),
    (∀ D ∈ H, state 0 D = 0) ∧
      (∀ i : Fin q, ∀ D ∈ H,
        state (i.val+1) D = stepA i (state i.val D) (mask (orderA i) D) ∧
        state (q+i.val+1) D = stepB i (state (q+i.val) D) (mask (orderB i) D)) ∧
      ∀ D ∈ H, rd (state (2*q) D) = true ↔ good D

theorem two_sweeps {G Z : Type*} {q : ℕ} (hq : 0 < q) (p : Equiv.Perm (Fin q))
    (H : Finset G) (mask : Fin q → G → Z) (good : G → Prop)
    (enc : (Fin q → Fin 16) ≃ H) (symbols : Fin q → Fin 16 → Z)
    (injective : ∀ b, Function.Injective (symbols b))
    (realized : ∀ x b, mask b (enc x) = symbols b (x b))
    (sign_good : ∀ x, PathHotEvent.sign (decide (good (enc x))) =
      -globalSign ((bankFlags p).symm (PathProgramEnergy3131.unpack x))) :
    StateGoal H mask good := by
  classical
  let decode (b : Fin q) := Function.invFun (symbols b)
  let flags (D : G) : Flags q :=
    if h : D ∈ H then PathProgramEnergy3131.unpack (enc.symm ⟨D,h⟩) else fun _ _ _ => false
  let state (t : ℕ) (D : G) := scan p (flags D) t
  let run (c : Bool) (i : Fin q) (st : Fin 8) (z : Z) :=
    let vals := PathProgramEnergy3131.letter (decode (order p c i) z)
    step i.val st (vals c true) (vals c false)
  have atMask (x : Fin q → Fin 16) (b : Fin q) :
      decode b (mask b (enc x)) = x b := by
    rw [realized]
    exact Function.leftInverse_invFun (injective b) _
  have atGraph (x : Fin q → Fin 16) : flags (enc x) = PathProgramEnergy3131.unpack x := by
    simp [flags,(enc x).property]
  have indexed (x : Fin q → Fin 16) (c b : Bool) (i : Fin q) :
      line p (flags (enc x)) c b i.val =
        PathProgramEnergy3131.letter (decode (order p c i) (mask (order p c i) (enc x))) c b := by
    rw [atMask,atGraph]
    exact stream_get _ _
  refine ⟨order p false,order p true,state,run false,run true,read,?_,?_,?_⟩
  · intro D _
    exact twoState_zero _ _ _ _ _
  · intro i D hd
    obtain ⟨x,ex⟩ := enc.surjective ⟨D,hd⟩
    have hx : (enc x).val = D := congrArg Subtype.val ex
    subst D
    constructor
    · exact (twoState_first q _ _ _ _ i).trans (congrArg₂ (step i.val _) (indexed x false true i)
        (indexed x false false i))
    · exact (twoState_second q _ _ _ _ i).trans (congrArg₂ (step i.val _) (indexed x true true i)
        (indexed x true false i))
  · intro D hd
    obtain ⟨x,ex⟩ := enc.surjective ⟨D,hd⟩
    have hx : (enc x).val = D := congrArg Subtype.val ex
    subst D
    have eqs : PathHotEvent.sign (read (scan p (flags (enc x)) (2*q))) =
        PathHotEvent.sign (decide (good (enc x))) :=
      (scan_sign hq p (flags (enc x))).trans (by rw [atGraph,← sign_good x])
    have inj : Function.Injective PathHotEvent.sign := by
      intro a b
      cases a <;> cases b <;> norm_num [PathHotEvent.sign]
    change read (scan p (flags (enc x)) (2*q)) = true ↔ good (enc x)
    rw [inj eqs]
    exact decide_eq_true_iff

end
end PathSweep3131

namespace PathGadget3131

abbrev V := Fin 40
abbrev E := V × V

def exchange (on : Bool) (a b t : Nat) : Nat :=
  if on then (if t = a then b else if t = b then a else t) else t

def step (x y : Bool) (layer track : Nat) : Nat :=
  match layer with
  | 0 | 2 => exchange x 3 4 track
  | 1 | 3 => exchange y 4 5 track
  | _ => track

def forward (x y : Bool) (track : Nat) : Nat → Nat
  | 0 => track
  | n+1 => step x y n (forward x y track n)

def backward (x y : Bool) (track : Nat) : Nat → Nat
  | 0 => track
  | n+1 => step x y (4-n) (backward x y track n)

def vertex (layer track : Nat) : V := Fin.ofNat 40 (6*layer+track)

def leftTurn (track : Nat) : Nat :=
  if track = 2 then 4 else if track = 4 then 2 else if track = 3 then 5 else 3

def route (x y : Bool) (j : Fin 2) (i : Fin 20) : V :=
  let t := i.val
  let middle := backward x y (j.val+2) 5
  if t ≤ 5 then vertex t (forward x y j.val t)
  else if t = 6 then Fin.ofNat 40 (36+j.val)
  else if t ≤ 12 then vertex (12-t) (backward x y (j.val+2) (t-7))
  else if t = 13 then if middle = 2 ∨ middle = 4 then 38 else 39
  else vertex (t-14) (forward x y (leftTurn middle) (t-14))

def isLeft (v : V) : Bool :=
  if v.val < 36 then v.val / 6 % 2 == 0 else v.val < 38

def edge (a b : V) : E := if isLeft a then (a,b) else (b,a)

def band (layer : Nat) (x y : Bool) : Finset E :=
  (Finset.univ : Finset (Fin 6)).image fun a =>
    edge (vertex layer a.val) (vertex (layer+1) (step x y layer a.val))

def firstMask (x : Bool) := band 0 x false ∪ band 2 x false
def secondMask (y : Bool) := band 1 false y ∪ band 3 false y

def backbone : Finset E :=
  band 4 false false ∪
    {edge (vertex 5 0) 36, edge 36 (vertex 5 2),
     edge (vertex 5 1) 37, edge 37 (vertex 5 3),
     edge (vertex 0 2) 38, edge 38 (vertex 0 4),
     edge (vertex 0 3) 39, edge 39 (vertex 0 5)}

def edges (x y : Bool) := backbone ∪ firstMask x ∪ secondMask y

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem route_bijective : ∀ x y : Bool,
    Function.Bijective (fun z : Fin 2 × Fin 20 => route x y z.1 z.2) := by
  decide +kernel

theorem route_endpoints : ∀ (x y : Bool) (j : Fin 2),
    route x y j 0 = vertex 0 j.val ∧
      route x y j (Fin.last 19) =
        vertex 5 (4 + (if x && y then (1-j.val) else j.val)) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem route_edges : ∀ (x y : Bool) (j : Fin 2) (i : Fin 19),
    edge (route x y j i.castSucc) (route x y j i.succ) ∈ edges x y := by decide +kernel

set_option maxRecDepth 10000 in
theorem route_sides : ∀ (x y : Bool) (j : Fin 2) (i : Fin 20),
    isLeft (route x y j i) = decide (i.val % 2 = 0) := by decide +kernel

set_option maxRecDepth 10000 in
theorem edges_card : ∀ x y : Bool, (edges x y).card = 38 := by decide +kernel

set_option maxRecDepth 10000 in
theorem distinct_masks : firstMask false ≠ firstMask true ∧
    secondMask false ≠ secondMask true ∧
    Disjoint (firstMask false ∪ firstMask true) (secondMask false ∪ secondMask true) ∧
    Disjoint backbone ((firstMask false ∪ firstMask true) ∪ (secondMask false ∪ secondMask true)) := by
  decide +kernel

end PathGadget3131

namespace PathChain3131

abbrev N (g p : ℕ) := 20*g+2*p
abbrev Site (g p : ℕ) := Fin (N g p) ⊕ Fin (N g p)
abbrev Edge (g p : ℕ) := Fin (N g p) × Fin (N g p)

def shore (v : Site g p) : Bool := Sum.elim (fun _ => true) (fun _ => false) v
def addr (v : Site g p) : ℕ := Sum.elim Fin.val Fin.val v

theorem eq_of_view {v w : Site g p} (hs : shore v = shore w) (ha : addr v = addr w) :
    v = w := by
  cases v <;> cases w <;> simp_all [shore,addr,Fin.ext_iff]

def site (b : Bool) (i : Fin (N g p)) : Site g p := if b then .inl i else .inr i
theorem view_site (b : Bool) (i : Fin (N g p)) : shore (site b i) = b ∧ addr (site b i) = i.val := by
  cases b <;> exact ⟨rfl,rfl⟩

def rank (v : PathGadget3131.V) : Fin 20 :=
  Fin.ofNat 20 (if v.val < 36 then 6*(v.val/12)+v.val % 6 else 18+v.val % 2)

theorem rank_inj : ∀ v w : PathGadget3131.V,
    PathGadget3131.isLeft v = PathGadget3131.isLeft w → rank v = rank w → v = w := by decide +kernel

def place (p : ℕ) (i : Fin g) (v : PathGadget3131.V) : Site g p :=
  site (PathGadget3131.isLeft v) ⟨20*i.val + (rank v).val, by
    have hi := i.isLt; have hv := (rank v).isLt; dsimp [N]; omega⟩

theorem place_view (p : ℕ) (i : Fin g) (v : PathGadget3131.V) :
    shore (place p i v) = PathGadget3131.isLeft v ∧ addr (place p i v) = 20*i.val + (rank v).val :=
  view_site _ _

theorem place_inj {i j : Fin g} {v w : PathGadget3131.V}
    (h : place p i v = place p j w) : i = j ∧ v = w := by
  have hs := congrArg shore h
  have ha := congrArg addr h
  rw [(place_view ..).1, (place_view ..).1] at hs
  rw [(place_view ..).2, (place_view ..).2] at ha
  have hv := (rank v).isLt; have hw := (rank w).isLt
  have ij : i.val = j.val := by omega
  exact ⟨Fin.ext ij, rank_inj v w hs (Fin.ext (by omega))⟩

def tail (g : ℕ) (j : Fin 2) (u : Fin (2*p)) : Site g p :=
  site (decide (u.val % 2=0)) ⟨20*g+2*(u.val/2)+j.val, by
    have hu:=u.isLt; have hj:=j.isLt; dsimp [N]; omega⟩

theorem tail_view (g : ℕ) (j : Fin 2) (u : Fin (2*p)) :
    shore (tail g j u) = decide (u.val % 2=0) ∧ addr (tail g j u) = 20*g+2*(u.val/2)+j.val :=
  view_site _ _

theorem tail_inj {j k : Fin 2} {u v : Fin (2*p)}
    (h : tail g j u = tail g k v) : j = k ∧ u = v := by
  have hs := congrArg shore h; have ha := congrArg addr h
  rw [(tail_view ..).1,(tail_view ..).1] at hs
  rw [(tail_view ..).2,(tail_view ..).2] at ha
  have parity : (u.val % 2 = 0) ↔ (v.val % 2 = 0) := by simpa using hs
  have h₁:=j.isLt; have h₂:=k.isLt
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

theorem place_ne_tail (i : Fin g) (v : PathGadget3131.V) (j : Fin 2) (u : Fin (2*p)) :
    place p i v ≠ tail g j u := by
  intro eq
  have ha := congrArg addr eq
  rw [(place_view ..).2,(tail_view ..).2] at ha
  have hi:=i.isLt; have hv:=(rank v).isLt
  omega

def advance (x y : Bool) (j : Fin 2) : Fin 2 := if x && y then 1-j else j

theorem advance_val : ∀ (x y : Bool) (j : Fin 2), (advance x y j).val =
    (if x && y then 1-j.val else j.val) := by decide +kernel
theorem advance_inj : ∀ x y, Function.Injective (advance x y) := by decide +kernel

def lane (a b : ℕ → Bool) : ℕ → Fin 2 → Fin 2
  | 0,j => j
  | k+1,j => advance (a k) (b k) (lane a b k j)

theorem lane_inj (a b : ℕ → Bool) (k : ℕ) : Function.Injective (lane a b k) := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih => exact fun _ _ h => ih (advance_inj _ _ h)

def path (a b : ℕ → Bool) (j : Fin 2) (t : Fin (N g p)) : Site g p :=
  if h : t.val < 20*g then
    place p ⟨t.val/20,by omega⟩ (PathGadget3131.route (a (t.val/20)) (b (t.val/20))
      (lane a b (t.val/20) j) ⟨t.val % 20,Nat.mod_lt _ (by decide)⟩)
  else tail g (lane a b g j) ⟨t.val-20*g,by have hh:=t.isLt; dsimp [N] at hh; omega⟩

theorem path_inj (a b : ℕ → Bool) :
    Function.Injective (fun z : Fin 2 × Fin (N g p) => path a b z.1 z.2) := by
  rintro ⟨j,t⟩ ⟨k,u⟩ hh
  change path a b j t = path a b k u at hh
  unfold path at hh
  split at hh <;> split at hh
  · obtain ⟨blk,eq⟩ := place_inj hh
    have same : t.val/20=u.val/20 := congrArg Fin.val blk
    simp only [same] at eq
    have loc : ((lane a b (u.val/20) j, ⟨t.val % 20,Nat.mod_lt _ (by decide)⟩) : Fin 2 × Fin 20) =
        (lane a b (u.val/20) k, ⟨u.val % 20,Nat.mod_lt _ (by decide)⟩) :=
      (PathGadget3131.route_bijective (a (u.val/20)) (b (u.val/20))).1 eq
    have pos := congrArg (fun z : Fin 2 × Fin 20 => z.2.val) loc
    have jl := congrArg (fun z : Fin 2 × Fin 20 => z.1) loc
    exact Prod.ext (lane_inj a b _ jl) (Fin.ext (by change t.val = u.val; dsimp at pos; omega))
  · exact (place_ne_tail _ _ _ _ hh).elim
  · exact (place_ne_tail _ _ _ _ hh.symm).elim
  · obtain ⟨jk,tu⟩ := tail_inj hh
    have pos := congrArg Fin.val tu
    exact Prod.ext (lane_inj _ _ _ jk) (Fin.ext (by change t.val = u.val; dsimp at pos; omega))

noncomputable def pathEquiv (g p : ℕ) (a b : ℕ → Bool) :
    (Fin 2 × Fin (N g p)) ≃ Site g p :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨path_inj a b,by simp [Site,Fintype.card_sum,Fintype.card_prod]; omega⟩)

theorem path_shore (a b : ℕ → Bool) (j : Fin 2) (t : Fin (N g p)) :
    shore (path a b j t) = decide (t.val % 2 = 0) := by
  unfold path
  split
  · rw [(place_view ..).1, PathGadget3131.route_sides]
    rw [decide_eq_decide]
    change (t.val % 20) % 2=0 ↔ t.val % 2=0
    omega
  · rw [(tail_view ..).1]
    rw [decide_eq_decide]
    change (t.val-20*g) % 2=0 ↔ t.val % 2=0
    omega

def enter (j : Fin 2) : PathGadget3131.V := PathGadget3131.vertex 0 j.val
def leave (j : Fin 2) : PathGadget3131.V := PathGadget3131.vertex 5 (4+j.val)

theorem entrance_rank : ∀ j : Fin 2, (rank (enter j)).val = j.val ∧ PathGadget3131.isLeft (enter j) = true := by decide +kernel
theorem exit_rank : ∀ j : Fin 2, (rank (leave j)).val = 16+j.val ∧ PathGadget3131.isLeft (leave j) = false := by decide +kernel

theorem path_block (a b : ℕ → Bool) (j : Fin 2) (i : Fin g) (u : Fin 20) :
    path (p:=p) a b j ⟨20*i.val+u.val,by have hi:=i.isLt; have hu:=u.isLt; dsimp [N]; omega⟩ =
    place p i (PathGadget3131.route (a i.val) (b i.val) (lane a b i.val j) u) := by
  have hi:=i.isLt; have hu:=u.isLt
  have h : 20*i.val+u.val < 20*g := by omega
  unfold path
  simp only [h,↓reduceDIte]
  have d : (20*i.val+u.val)/20 = i.val := by omega
  have r : (20*i.val+u.val) % 20 = u.val := by omega
  congr 1
  · exact Fin.ext d
  · simp only [d]; congr 1; exact Fin.ext r

theorem path_tail (a b : ℕ → Bool) (j : Fin 2) (u : Fin (2*p)) :
    path a b j ⟨20*g+u.val,by have hu:=u.isLt; dsimp [N]; omega⟩ =
      tail g (lane a b g j) u := by
  have h : ¬20*g+u.val < 20*g := by omega
  unfold path
  simp only [h,↓reduceDIte]
  congr 1; apply Fin.ext; dsimp; omega

def input (p : ℕ) (hg : 0 < g) (j : Fin 2) : Fin (N g p) :=
  ⟨j.val,by have hj:=j.isLt; dsimp [N]; omega⟩
def output (g : ℕ) (hp : 0 < p) (j : Fin 2) : Fin (N g p) :=
  ⟨N g p-2+j.val,by have hj:=j.isLt; dsimp [N]; omega⟩

theorem path_start (a b : ℕ → Bool) (hg : 0<g) (j : Fin 2) :
    path a b j ⟨0,by dsimp [N]; omega⟩ = .inl (input p hg j) := by
  have h := path_block (p:=p) a b j (⟨0,hg⟩ : Fin g) (0 : Fin 20)
  apply h.trans
  change place p ⟨0,hg⟩ (PathGadget3131.route (a 0) (b 0) j 0) = _
  rw [(PathGadget3131.route_endpoints ..).1]
  apply eq_of_view
  · exact (place_view ..).1.trans (entrance_rank j).2
  · rw [(place_view ..).2]
    change 20*0+(rank (enter j)).val=j.val
    simpa using (entrance_rank j).1

theorem path_finish (a b : ℕ → Bool) (hp : 0<p) (j : Fin 2) :
    path a b j ⟨N g p-1,by dsimp [N]; omega⟩ = .inr (output g hp (lane a b g j)) := by
  let u : Fin (2*p) := ⟨2*p-1,by omega⟩
  have h := path_tail (g:=g) a b j u
  have eq : 20*g+u.val=N g p-1 := by dsimp [u,N]; omega
  have ht : (⟨N g p-1,by dsimp [N]; omega⟩ : Fin (N g p)) =
      ⟨20*g+u.val,by have hu:=u.isLt; dsimp [N]; omega⟩ := Fin.ext eq.symm
  rw [ht,h]
  apply eq_of_view
  · rw [(tail_view ..).1]
    change decide ((2*p-1) % 2=0)=false
    simp only [decide_eq_false_iff_not]; omega
  · rw [(tail_view ..).2]
    change 20*g+2*((2*p-1)/2)+(lane a b g j).val = N g p-2+(lane a b g j).val
    dsimp [N]; omega

end PathChain3131

namespace PathGadgetIndex3131

open PathFlagCycles PathFlagSplit PathHotWalsh PathChain3131
open scoped BigOperators
noncomputable section

def arc (q : ℕ) : Fin (2*q) ≃ Arc q where
  toFun i := if h : i.val < q then (false,⟨i.val,h⟩) else
    (true,⟨i.val-q,by have hi := i.isLt; omega⟩)
  invFun a := if a.1 then ⟨q+a.2.val,by have hi := a.2.isLt; omega⟩ else
    ⟨a.2.val,by have hi:=a.2.isLt; omega⟩
  left_inv i := by
    apply Fin.ext
    by_cases h : i.val < q <;> simp [h]
    omega
  right_inv := by
    rintro ⟨b,i⟩
    have hi := i.isLt
    cases b <;> simp [hi]

@[simp] theorem arc_first {q : ℕ} (i : Fin q) :
    arc q ⟨i.val,by have hi := i.isLt; omega⟩ = (false,i) := by simp [arc,i.isLt]

@[simp] theorem arc_second {q : ℕ} (i : Fin q) :
    arc q ⟨q+i.val,by have hi := i.isLt; omega⟩ = (true,i) := by simp [arc]

def key {q : ℕ} (p : Equiv.Perm (Fin q)) : (Fin (2*q) × Bool) ≃ (Fin q × Fin 4) where
  toFun z := (owner p (arc q z.1) z.2, PathProgramEnergy3131.slot ((arc q z.1).1,z.2))
  invFun z := let cb := PathProgramEnergy3131.slot.symm z.2
    ((arc q).symm (byOwner p z.1 cb.1 cb.2), cb.2)
  left_inv := by rintro ⟨i,b⟩; simp
  right_inv := by
    rintro ⟨i,k⟩
    simp only [Equiv.apply_symm_apply,owner_byOwner]
    change (i,PathProgramEnergy3131.slot
      ((PathProgramEnergy3131.slot.symm k).1,(PathProgramEnergy3131.slot.symm k).2)) = _
    simp

theorem key_apply {q : ℕ} (p : Equiv.Perm (Fin q)) (i : Fin (2*q)) (b : Bool) :
    key p (i,b) = (owner p (arc q i) b,PathProgramEnergy3131.slot ((arc q i).1,b)) := rfl

def digit {q : ℕ} (p : Equiv.Perm (Fin q)) (x : Fin q → Fin 16) (b : Bool) (i : ℕ) : Bool :=
  PathSweep3131.stream (fun j : Fin (2*q) =>
    PathMaskFamily.bits (x (key p (j,b)).1) (key p (j,b)).2) i

@[simp] theorem digit_at {q : ℕ} (p : Equiv.Perm (Fin q)) (x : Fin q → Fin 16)
    (b : Bool) (i : Fin (2*q)) :
    digit p x b i.val = PathMaskFamily.bits (x (key p (i,b)).1) (key p (i,b)).2 :=
  PathSweep3131.stream_get _ _

theorem digit_arc {q : ℕ} (p : Equiv.Perm (Fin q)) (x : Fin q → Fin 16)
    (b : Bool) (i : Fin (2*q)) :
    digit p x b i.val = (bankFlags p).symm (PathProgramEnergy3131.unpack x) (arc q i) b := by
  rw [digit_at]
  rfl

def laneSign (j : Fin 2) : ℝ := if j=1 then -1 else 1

private theorem advance_sign (a b : Bool) (j : Fin 2) :
    laneSign (advance a b j) = laneSign j * bitSign a b := by
  fin_cases j <;> cases a <;> cases b <;> norm_num [laneSign,advance,bitSign]

theorem lane_sign (a b : ℕ → Bool) (n : ℕ) :
    laneSign (lane a b n 0) = ∏ i ∈ Finset.range n, bitSign (a i) (b i) := by
  induction n with
  | zero => simp [laneSign,lane]
  | succ n ih => rw [lane,advance_sign,ih,Finset.prod_range_succ]

theorem target_sign {q : ℕ} (p : Equiv.Perm (Fin q)) (x : Fin q → Fin 16) :
    PathHotEvent.sign (decide (lane (digit p x false) (digit p x true) (2*q) 0 = 1)) =
      -globalSign ((bankFlags p).symm (PathProgramEnergy3131.unpack x)) := by
  have flip (j : Fin 2) : PathHotEvent.sign (decide (j=1)) = -laneSign j := by
    fin_cases j <;> norm_num [PathHotEvent.sign,laneSign]
  rw [flip,lane_sign,← Fin.prod_univ_eq_prod_range]
  apply congrArg Neg.neg
  apply Fintype.prod_equiv (arc q)
  intro i
  rw [digit_arc,digit_arc]

end
end PathGadgetIndex3131

namespace PathChain3131
open Finset

def label (v : Site g p) : Fin (N g p) := Sum.elim id id v
def link (v w : Site g p) : Edge g p :=
  if shore v then (label v,label w) else (label w,label v)

def putEdge (p : ℕ) (i : Fin g) (e : PathGadget3131.E) : Edge g p :=
  (label (place p i e.1), label (place p i e.2))

theorem link_place (p : ℕ) (i : Fin g) (v w : PathGadget3131.V) :
    link (place p i v) (place p i w) = putEdge p i (PathGadget3131.edge v w) := by
  unfold link PathGadget3131.edge
  rw [(place_view ..).1]
  split <;> rfl

def seamAt (hp : 0 < p) (c : Fin (g+2*p-1)) (j : Fin 2) : Edge g p :=
  if h : c.val+1 < g then
    link (place p ⟨c.val,by omega⟩ (leave j)) (place p ⟨c.val+1,h⟩ (enter j))
  else if hg : c.val < g then
    link (place p ⟨c.val,hg⟩ (leave j)) (tail g j ⟨0,by omega⟩)
  else
    link (tail g j ⟨c.val-g,by have h:=c.isLt; omega⟩)
      (tail g j ⟨c.val-g+1,by have h:=c.isLt; omega⟩)

def seams (g : ℕ) (hp : 0 < p) : Finset (Edge g p) :=
  (Finset.univ : Finset (Fin 2 × Fin (g+2*p-1))).image (fun z => seamAt hp z.2 z.1)

def placed (i : Fin g) (S : Finset PathGadget3131.E) : Finset (Edge g p) :=
  S.image (putEdge p i)

def common (g : ℕ) (hp : 0<p) : Finset (Edge g p) :=
  seams g hp ∪ Finset.univ.biUnion (fun i => placed i PathGadget3131.backbone)

def shape (p : ℕ) (i : Fin g) (side bit : Bool) : Finset (Edge g p) :=
  placed i (if side then PathGadget3131.secondMask bit else PathGadget3131.firstMask bit)

def graph (g : ℕ) (hp : 0<p) (a b : ℕ → Bool) : Finset (Edge g p) :=
  seams g hp ∪ Finset.univ.biUnion (fun i : Fin g => placed i (PathGadget3131.edges (a i.val) (b i.val)))

theorem graph_shape (g : ℕ) (hp : 0<p) (a b : ℕ → Bool) :
    graph g hp a b = common g hp ∪ Finset.univ.biUnion (fun i : Fin g =>
      shape p i false (a i.val) ∪ shape p i true (b i.val)) := by
  simp only [graph, common, placed, shape, Bool.false_eq_true, ↓reduceIte,
    PathGadget3131.edges, Finset.image_union, Finset.biUnion_union, Finset.union_assoc]

theorem graph_card_le (g : ℕ) (hp : 0<p) (a b : ℕ → Bool) :
    (graph g hp a b).card ≤ 2*(N g p-1) := by
  have hs : (seams g hp).card ≤ 2*(g+2*p-1) := by
    apply Finset.card_image_le.trans
    simp
  have localCard (i : Fin g) : (placed (p:=p) i (PathGadget3131.edges (a i.val) (b i.val))).card ≤ 38 :=
    Finset.card_image_le.trans (PathGadget3131.edges_card ..).le
  have hu : (Finset.univ.biUnion (fun i : Fin g =>
      placed (p:=p) i (PathGadget3131.edges (a i.val) (b i.val)))).card ≤ g*38 := by
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _i : Fin g, 38 := Finset.sum_le_sum (fun i _ => localCard i)
      _ = _ := by simp
  have h := Finset.card_union_le (seams g hp) (Finset.univ.biUnion (fun i : Fin g =>
      placed (p:=p) i (PathGadget3131.edges (a i.val) (b i.val))))
  unfold graph N; omega

theorem path_of_block (a b : ℕ → Bool) (j : Fin 2) (t : Fin (N g p))
    (i : Fin g) (u : Fin 20) (eq : t.val = 20*i.val+u.val) :
    path a b j t = place p i (PathGadget3131.route (a i.val) (b i.val) (lane a b i.val j) u) := by
  exact (congrArg (path a b j) (Fin.ext eq)).trans (path_block a b j i u)

theorem path_of_tail (a b : ℕ → Bool) (j : Fin 2) (t : Fin (N g p))
    (u : Fin (2*p)) (eq : t.val = 20*g+u.val) :
    path a b j t = tail g (lane a b g j) u := by
  exact (congrArg (path a b j) (Fin.ext eq)).trans (path_tail a b j u)

theorem path_entry_block (a b : ℕ → Bool) (j : Fin 2) (t : Fin (N g p))
    (i : Fin g) (eq : t.val = 20*i.val) :
    path a b j t = place p i (enter (lane a b i.val j)) := by
  rw [path_of_block a b j t i 0 (by simpa using eq),(PathGadget3131.route_endpoints ..).1]
  rfl

theorem path_exit_block (a b : ℕ → Bool) (j : Fin 2) (t : Fin (N g p))
    (i : Fin g) (eq : t.val = 20*i.val+19) :
    path a b j t = place p i (leave (lane a b (i.val+1) j)) := by
  rw [path_of_block a b j t i (Fin.last 19) eq,(PathGadget3131.route_endpoints ..).2]
  simp only [leave,lane,advance_val]

theorem route_mem (g : ℕ) (hp : 0<p) (a b : ℕ → Bool) (j : Fin 2)
    (t u : Fin (N g p)) (next : u.val = t.val+1) :
    link (path a b j t) (path a b j u) ∈ graph g hp a b := by
  have ht := t.isLt; have hu := u.isLt
  dsimp [N] at ht hu
  by_cases ins : t.val < 20*g
  · let i : Fin g := ⟨t.val/20,by omega⟩
    have decomp : t.val=20*i.val+t.val % 20 := by dsimp [i]; omega
    by_cases last : t.val % 20=19
    · have atExit := path_exit_block a b j t i (by omega)
      let c : Fin (g+2*p-1) := ⟨i.val,by have hi:=i.isLt; omega⟩
      have hm : seamAt hp c (lane a b (i.val+1) j) ∈ seams g hp :=
        Finset.mem_image.mpr ⟨(lane a b (i.val+1) j,c), Finset.mem_univ _, rfl⟩
      apply Finset.mem_union_left
      rw [atExit]
      by_cases mid : i.val+1<g
      · rw [path_entry_block a b j u ⟨i.val+1,mid⟩ (by dsimp; omega)]
        simpa [seamAt,c,mid] using hm
      · have eq : i.val+1=g := by have hi:=i.isLt; omega
        rw [path_of_tail a b j u ⟨0,by omega⟩ (by dsimp; omega)]
        simpa [seamAt,c,mid,i.isLt,eq] using hm
    · let v : Fin 19 := ⟨t.val % 20,by omega⟩
      rw [path_of_block a b j t i v.castSucc decomp,
        path_of_block a b j u i v.succ (by dsimp [v]; omega),link_place]
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      exact ⟨i,Finset.mem_univ _,Finset.mem_image.mpr
        ⟨_,PathGadget3131.route_edges (a i.val) (b i.val) (lane a b i.val j) v,rfl⟩⟩
  · let v := t.val-20*g
    have hv : v+1 < 2*p := by dsimp [v]; omega
    let c : Fin (g+2*p-1) := ⟨g+v,by omega⟩
    have hm : seamAt hp c (lane a b g j) ∈ seams g hp :=
      Finset.mem_image.mpr ⟨(lane a b g j,c),Finset.mem_univ _,rfl⟩
    apply Finset.mem_union_left
    rw [path_of_tail a b j t ⟨v,by omega⟩ (by dsimp [v];omega),
      path_of_tail a b j u ⟨v+1,hv⟩ (by dsimp [v];omega)]
    simpa [seamAt,c,show ¬ g+v+1<g by omega,show ¬ g+v<g by omega] using hm

end PathChain3131

namespace PathChain3131
open Finset

def localMask (side bit : Bool) : Finset PathGadget3131.E :=
  if side then PathGadget3131.secondMask bit else PathGadget3131.firstMask bit
def localRole (side : Bool) := localMask side false ∪ localMask side true
def validLocal (e : PathGadget3131.E) :=
  PathGadget3131.isLeft e.1 = true ∧ PathGadget3131.isLeft e.2 = false

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem valid_roles : ∀ (side : Bool) (e : PathGadget3131.E),
    e ∈ localRole side → validLocal e := by unfold validLocal; decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem valid_backbone : ∀ (e : PathGadget3131.E),
    e ∈ PathGadget3131.backbone → validLocal e := by unfold validLocal; decide +kernel

set_option maxRecDepth 10000 in
theorem localRole_card : ∀ side, (localRole side).card = 16 := by decide +kernel
set_option maxRecDepth 10000 in
theorem localRole_apart : ∀ d e, d ≠ e → Disjoint (localRole d) (localRole e) := by decide +kernel
set_option maxRecDepth 10000 in
theorem localCommon_apart : ∀ d, Disjoint PathGadget3131.backbone (localRole d) := by decide +kernel
set_option maxRecDepth 10000 in
theorem localMask_ne : ∀ d, localMask d false ≠ localMask d true := by decide +kernel

theorem localMask_sub (side bit : Bool) : localMask side bit ⊆ localRole side := by
  cases bit
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right

theorem addr_label (v : Site g p) : (label v).val = addr v := by cases v <;> rfl

theorem putEdge_inj {e f : PathGadget3131.E} (he : validLocal e) (hf : validLocal f)
    (i : Fin g) (eq : putEdge p i e = putEdge p i f) : e = f := by
  have ha := congrArg (fun z : Edge g p => z.1.val) eq
  have hb := congrArg (fun z : Edge g p => z.2.val) eq
  change (label (place p i e.1)).val=(label (place p i f.1)).val at ha
  change (label (place p i e.2)).val=(label (place p i f.2)).val at hb
  simp only [addr_label,(place_view ..).2,Nat.add_left_cancel_iff] at ha hb
  exact Prod.ext (rank_inj _ _ (he.1.trans hf.1.symm) (Fin.ext ha))
    (rank_inj _ _ (he.2.trans hf.2.symm) (Fin.ext hb))

def role (p : ℕ) (i : Fin g) (side : Bool) := shape p i side false ∪ shape p i side true

theorem role_eq (p : ℕ) (i : Fin g) (side : Bool) : role p i side = placed i (localRole side) := by
  simp only [role,shape,placed,localRole,localMask,Finset.image_union]

theorem shape_ne (p : ℕ) (i : Fin g) (side : Bool) :
    shape p i side false ≠ shape p i side true := by
  intro h
  apply localMask_ne side
  change (localMask side false).image (putEdge p i) = (localMask side true).image (putEdge p i) at h
  apply Finset.Subset.antisymm
  · intro e he
    have hp := Finset.mem_image_of_mem (putEdge p i) he
    rw [h] at hp
    obtain ⟨f,hf,eq⟩ := Finset.mem_image.mp hp
    have fe := putEdge_inj (valid_roles _ _ (localMask_sub _ _ hf))
      (valid_roles _ _ (localMask_sub _ _ he)) i eq
    simpa [← fe] using hf
  · intro e he
    have hp := Finset.mem_image_of_mem (putEdge p i) he
    rw [← h] at hp
    obtain ⟨f,hf,eq⟩ := Finset.mem_image.mp hp
    have fe := putEdge_inj (valid_roles _ _ (localMask_sub _ _ hf))
      (valid_roles _ _ (localMask_sub _ _ he)) i eq
    simpa [← fe] using hf

def inBlock (i : Fin g) (e : Edge g p) :=
  e.1.val/20=i.val ∧ e.2.val/20=i.val

theorem placed_inBlock {i : Fin g} {e : Edge g p} {S : Finset PathGadget3131.E}
    (h : e ∈ placed i S) : inBlock i e := by
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
  unfold putEdge inBlock
  simp only [addr_label,(place_view ..).2]
  have h₁ := (rank v.1).isLt; have h₂ := (rank v.2).isLt
  omega

theorem role_pair_disjoint (p : ℕ) {v w : Fin g × Bool} (ne : v ≠ w) :
    Disjoint (role p v.1 v.2) (role p w.1 w.2) := by
  rw [role_eq,role_eq,Finset.disjoint_left]
  intro e hv hw
  have h₁:=(placed_inBlock hv).1; have h₂:=(placed_inBlock hw).1
  have vi : v.1=w.1 := Fin.ext (h₁.symm.trans h₂)
  have vd : v.2≠w.2 := fun eq => ne (Prod.ext vi eq)
  obtain ⟨x,hx,hxe⟩ := Finset.mem_image.mp hv
  obtain ⟨y,hy,hye⟩ := Finset.mem_image.mp hw
  rw [vi] at hxe
  have xy := putEdge_inj (valid_roles _ _ hx) (valid_roles _ _ hy) w.1 (hxe.trans hye.symm)
  subst y
  exact Finset.disjoint_left.mp (localRole_apart _ _ vd) hx hy

theorem role_card_le (p : ℕ) (i : Fin g) (side : Bool) : (role p i side).card ≤ 16 := by
  rw [role_eq]
  exact Finset.card_image_le.trans (localRole_card _).le

theorem allRoles_card_le (g p : ℕ) :
    (Finset.univ.biUnion fun z : Fin g × Bool => role p z.1 z.2).card ≤ 32*g := by
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _z : Fin g × Bool, 16 := Finset.sum_le_sum (fun z _ => role_card_le p z.1 z.2)
    _ = _ := by simp [Fintype.card_prod]; omega

theorem inBlock_link {i : Fin g} {v w : Site g p} (h : inBlock i (link v w)) :
    addr v/20=i.val ∧ addr w/20=i.val := by
  unfold link at h
  split at h
  · simpa [inBlock,addr_label] using h
  · simpa [inBlock,addr_label, and_comm] using h

theorem seam_not_inBlock (hp : 0<p) (c : Fin (g+2*p-1)) (j : Fin 2) (i : Fin g) :
    ¬inBlock i (seamAt hp c j) := by
  intro h
  unfold seamAt at h
  split at h
  · obtain ⟨h₁,h₂⟩ := inBlock_link h
    rw [(place_view ..).2] at h₁ h₂
    have hv:=(rank (leave j)).isLt; have hw:=(rank (enter j)).isLt
    dsimp at h₁ h₂
    omega
  · split at h
    · have h₂ := (inBlock_link h).2
      rw [(tail_view ..).2] at h₂
      dsimp at h₂
      have hi := i.isLt; omega
    · have h₁ := (inBlock_link h).1
      rw [(tail_view ..).2] at h₁
      have hi:=i.isLt
      omega

theorem common_role_disjoint (hp : 0<p) (i : Fin g) (d : Bool) :
    Disjoint (common g hp) (role p i d) := by
  rw [role_eq,Finset.disjoint_left]
  intro e hc hr
  obtain hs|hb := Finset.mem_union.mp hc
  · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hs
    exact seam_not_inBlock hp z.2 z.1 i (placed_inBlock hr)
  · obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp hb
    have eq : k=i := Fin.ext ((placed_inBlock hk).1.symm.trans (placed_inBlock hr).1)
    subst k
    obtain ⟨x,hx,hxe⟩ := Finset.mem_image.mp hk
    obtain ⟨y,hy,hye⟩ := Finset.mem_image.mp hr
    have xy := putEdge_inj (valid_backbone _ hx) (valid_roles _ _ hy) i (hxe.trans hye.symm)
    subst y
    exact Finset.disjoint_left.mp (localCommon_apart d) hx hy

end PathChain3131

namespace PathNamedShapes3131

open PathGadgetIndex3131 PathChain3131
open scoped Classical
noncomputable section

variable {q pad : ℕ} {E : Type} [DecidableEq E]

def namedCommon (α : Edge (2*q) pad ≃ E) (hp : 0 < pad) : Finset E :=
  α.finsetCongr (common (2*q) hp)

def namedShape (α : Edge (2*q) pad ≃ E) (π : Equiv.Perm (Fin q)) (i : PathMaskFamily.Key q)
    (b : Bool) : Finset E :=
  let z := (key π).symm i
  α.finsetCongr (shape pad z.1 z.2 b)

theorem scope_named (α : Edge (2*q) pad ≃ E) (π : Equiv.Perm (Fin q)) (i : PathMaskFamily.Key q) :
    PathMaskFamily.scope (namedShape α π) i =
      α.finsetCongr (role pad ((key π).symm i).1 ((key π).symm i).2) := by
  simp [PathMaskFamily.scope,namedShape,role,Equiv.finsetCongr_apply,Finset.map_union]

private theorem reindex_union {I J X Y : Type*} [Fintype I] [Fintype J]
    [DecidableEq X] [DecidableEq Y] (α : X ≃ Y) (k : I ≃ J) (f : I → Finset X) :
    Finset.univ.biUnion (fun j : J => α.finsetCongr (f (k.symm j))) =
      α.finsetCongr (Finset.univ.biUnion f) := by
  ext y
  simp only [Equiv.finsetCongr_apply,Finset.mem_map_equiv,Finset.mem_biUnion,Finset.mem_univ,true_and]
  exact ⟨fun ⟨j,h⟩ => ⟨k.symm j,h⟩,fun ⟨i,h⟩ => ⟨k i,by simpa using h⟩⟩

private theorem disjoint_congr {X Y : Type*} (α : X ≃ Y) {a b : Finset X} (h : Disjoint a b) :
    Disjoint (α.finsetCongr a) (α.finsetCongr b) := by
  classical
  apply Finset.disjoint_left.mpr
  intro z h₁ h₂
  exact Finset.disjoint_left.mp h (Finset.mem_map_equiv.mp h₁) (Finset.mem_map_equiv.mp h₂)

theorem named_apart (α : Edge (2*q) pad ≃ E) (π : Equiv.Perm (Fin q)) (i j : PathMaskFamily.Key q)
    (ne : i ≠ j) :
    Disjoint (PathMaskFamily.scope (namedShape α π) i) (PathMaskFamily.scope (namedShape α π) j) := by
  rw [scope_named,scope_named]
  exact disjoint_congr α (role_pair_disjoint pad (fun h => ne ((key π).symm.injective h)))

theorem named_base (α : Edge (2*q) pad ≃ E) (π : Equiv.Perm (Fin q)) (hp : 0 < pad)
    (i : PathMaskFamily.Key q) : Disjoint (namedCommon α hp) (PathMaskFamily.scope (namedShape α π) i) := by
  rw [scope_named]
  exact disjoint_congr α (common_role_disjoint hp _ _)

omit [DecidableEq E] in
theorem named_ne (α : Edge (2*q) pad ≃ E) (π : Equiv.Perm (Fin q)) (i : PathMaskFamily.Key q) :
    namedShape α π i false ≠ namedShape α π i true :=
  fun e => shape_ne pad _ _ (α.finsetCongr.injective e)

theorem named_budget (α : Edge (2*q) pad ≃ E) (π : Equiv.Perm (Fin q)) :
    (PathMaskFamily.forced (namedShape α π)).card ≤ 128*q := by
  unfold PathMaskFamily.forced
  change (Finset.univ.biUnion (fun i => PathMaskFamily.scope (namedShape α π) i)).card ≤ _
  simp_rw [scope_named]
  rw [reindex_union α (key π) (fun z => role pad z.1 z.2),Equiv.finsetCongr_apply,Finset.card_map]
  have bound := allRoles_card_le (2*q) pad
  omega

theorem named_graph (α : Edge (2*q) pad ≃ E) (π : Equiv.Perm (Fin q)) (hp : 0 < pad)
    (x : PathMaskFamily.Input q) :
    PathMaskFamily.graph (namedCommon α hp) (namedShape α π) x =
      α.finsetCongr (PathChain3131.graph (2*q) hp (digit π x false) (digit π x true)) := by
  let f (z : Fin (2*q) × Bool) := shape pad z.1 z.2 (digit π x z.2 z.1.val)
  have individual (i : PathMaskFamily.Key q) :
      namedShape α π i (PathMaskFamily.bits (x i.1) i.2) = α.finsetCongr (f ((key π).symm i)) := by
    simp [namedShape,f]
  have merge : Finset.univ.biUnion f = Finset.univ.biUnion (fun i : Fin (2*q) =>
      shape pad i false (digit π x false i.val) ∪ shape pad i true (digit π x true i.val)) := by
    ext e
    simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_union]
    constructor
    · rintro ⟨⟨i,b⟩,h⟩
      cases b with
      | false => exact ⟨i,Or.inl h⟩
      | true => exact ⟨i,Or.inr h⟩
    · rintro ⟨i,h|h⟩
      · exact ⟨(i,false),h⟩
      · exact ⟨(i,true),h⟩
  unfold PathMaskFamily.graph
  simp_rw [individual]
  rw [reindex_union, merge, graph_shape]
  simp [namedCommon,Equiv.finsetCongr_apply,Finset.map_union]

end
end PathNamedShapes3131

namespace TerminalBase

open BigOperators

abbrev V (L : Nat) := Fin (L+1)
abbrev Pos (L : Nat) := Fin 2 × Fin (L+1)
abbrev Gap (L : Nat) := Fin 2 × Fin L
abbrev Site (L : Nat) := V L ⊕ V L
abbrev Edge (L : Nat) := V L × V L
abbrev C := Fin 3

def kind {L : Nat} : Site L → Nat := Sum.elim (fun _ => 0) (fun _ => 1)

def label {L : Nat} : Site L → V L := Sum.elim id id

def link {L : Nat} (a b : Site L) (e : Edge L) : Prop :=
  (a = .inl e.1 ∧ b = .inr e.2) ∨ (a = .inr e.2 ∧ b = .inl e.1)

theorem link_edges {L : Nat} {a b : Site L} {e d : Edge L}
    (h : link a b e) (j : link a b d) : e = d := by
  rcases e with ⟨u,v⟩
  rcases d with ⟨x,y⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simpa [link, Prod.mk.injEq, and_comm] using j

theorem link_ends {L : Nat} {a b p q : Site L} {e : Edge L}
    (h : link a b e) (j : link p q e) : (a = p ∧ b = q) ∨ (a = q ∧ b = p) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases j with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

def parity {L : Nat} (f : Pos L → Site L) : Prop :=
  ∀ j i, kind (f (j,i)) = i.val % 2

def eAt {L : Nat} (f : Pos L → Site L) (a : Gap L) : Edge L :=
  let x := label (f (a.1,a.2.castSucc))
  let y := label (f (a.1,a.2.succ))
  if a.2.val % 2 = 0 then (x,y) else (y,x)

def edges {L : Nat} (f : Pos L → Site L) : Finset (Edge L) :=
  Finset.univ.image (eAt f)

theorem own_link {L : Nat} {f : Pos L → Site L} (h : parity f) (j : Fin 2) (i : Fin L) :
    link (f (j,i.castSucc)) (f (j,i.succ)) (eAt f (j,i)) := by
  have hc := h j i.castSucc
  have hs := h j i.succ
  change kind (f (j,i.castSucc)) = i.val % 2 at hc
  change kind (f (j,i.succ)) = (i.val+1) % 2 at hs
  cases a : f (j,i.castSucc) <;> cases b : f (j,i.succ) <;>
    simp only [a, b, kind, Sum.elim_inl, Sum.elim_inr] at hc hs <;>
    simp [eAt, link, label, a, b, ← hc] <;> omega

theorem edge_inj {L : Nat} {f : Pos L → Site L} (hf : Function.Injective f) (hp : parity f) :
    Function.Injective (eAt f) := by
  rintro ⟨j,i⟩ ⟨k,a⟩ eq
  rcases link_ends (own_link hp j i) (eq ▸ own_link hp k a) with h | h
  · have one := Prod.mk.inj (hf h.1)
    have eq : i = a := Fin.ext (congrArg (fun z : Fin (L+1) => z.val) one.2)
    exact Prod.ext one.1 eq
  · have one := congrArg (fun z : Pos L => z.2.val) (hf h.1)
    have two := congrArg (fun z : Pos L => z.2.val) (hf h.2)
    change i.val = a.val+1 at one
    change i.val+1 = a.val at two
    omega

theorem path_card {L : Nat} {f : Pos L → Site L} (hf : Function.Injective f) (hp : parity f) :
    (edges f).card = 2*L := by
  simp [edges, Finset.card_image_of_injective _ (edge_inj hf hp), Fintype.card_prod]

def terminals {L : Nat} (s l t r : V L) (f : Pos L → Site L) : Prop :=
  f (0,0) = .inl s ∧ f (1,0) = .inl l ∧
    ((f (0,Fin.last L) = .inr t ∧ f (1,Fin.last L) = .inr r) ∨
      (f (0,Fin.last L) = .inr r ∧ f (1,Fin.last L) = .inr t))

noncomputable def family {L : Nat} (s l t r : V L) : Finset (Finset (Edge L)) := by
  classical
  exact Finset.univ.filter (fun D : Finset (Edge L) =>
    D.card = 2*L ∧ ∃ f : Pos L ≃ Site L, terminals s l t r f ∧
      ∀ (j : Fin 2) (i : Fin L), ∃ e ∈ D, link (f (j,i.castSucc)) (f (j,i.succ)) e)

theorem route_family {L : Nat} {s l t r : V L} {f : Pos L ≃ Site L}
    (h : terminals s l t r f) (p : parity f) : edges f ∈ family s l t r := by
  classical
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, path_card f.injective p, f, h, fun j i => ?_⟩
  exact ⟨eAt f (j,i), Finset.mem_image.mpr ⟨(j,i), Finset.mem_univ _, rfl⟩, own_link p j i⟩

def good {L : Nat} (s t : V L) (D : Finset (Edge L)) : Prop :=
  ∃ (c p : C) (left right : V L → C), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
    (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2

theorem pin_same : ∀ a b c p : C, c ≠ p →
    a ≠ c → b ≠ c → a ≠ p → b ≠ p → a = b := by decide +kernel

theorem alternate : ∀ a b c d : C,
    a ≠ c → b ≠ c → d ≠ c → a ≠ b → (b = d ↔ a ≠ d) := by decide +kernel

theorem reject_path {L : Nat} (odd : L % 2 = 1) {s t : V L} {D : Finset (Edge L)}
    {f : Pos L → Site L} (p : parity f)
    (a : f (0,0) = .inl s) (b : f (0,Fin.last L) = .inr t)
    (sub : ∀ i : Fin L, eAt f (0,i) ∈ D) : ¬ good s t D := by
  rintro ⟨c, pc, le, ri, ne, ls, rt, used, proper⟩
  let col : Site L → C := Sum.elim le ri
  have avoids (z : Site L) : col z ≠ c := by cases z with
    | inl v => exact (used v).1
    | inr v => exact (used v).2
  have d0 : col (f (0,0)) = le s := by rw [a]; rfl
  have dL : col (f (0,Fin.last L)) = ri t := by rw [b]; rfl
  have equal : col (f (0,Fin.last L)) = col (f (0,0)) := by
    rw [d0, dL]
    exact pin_same _ _ _ _ ne (used t).2 (used s).1 rt ls
  have ind (i : Fin (L+1)) : col (f (0,i)) = col (f (0,0)) ↔ i.val % 2 = 0 := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have h := proper _ (sub i)
      have step : col (f (0,i.castSucc)) ≠ col (f (0,i.succ)) := by
        rcases own_link p 0 i with ⟨ha,hb⟩ | ⟨ha,hb⟩
        · rw [ha,hb]; exact h
        · rw [ha,hb]; exact h.symm
      have obs := alternate _ _ _ _ (avoids _) (avoids _) (avoids (f (0,0))) step
      refine obs.trans ((not_congr ih).trans ?_)
      change (¬i.val % 2 = 0) ↔ (i.val+1) % 2 = 0
      omega
  have h := (ind (Fin.last L)).mp equal
  change L % 2 = 0 at h
  omega

def flip : Equiv.Perm (Fin 2) := Equiv.swap 0 1

theorem flip1 : flip 1 = 0 := by decide +kernel

def paint (j : Fin 2) : C := if j = 0 then 0 else 1

theorem paint_spec : ∀ j, paint j ≠ 2 ∧ paint j ≠ paint (flip j) := by decide +kernel

theorem accept_path {L : Nat} {s t : V L} {f : Pos L ≃ Site L} (p : parity f)
    (ls : f (0,0) = .inl s) (rt : f (1,Fin.last L) = .inr t) : good s t (edges f) := by
  let left (i : V L) := paint (f.symm (.inl i)).1
  let right (i : V L) := paint (flip (f.symm (.inr i)).1)
  refine ⟨2,1,left,right,by decide,?_,?_,fun i => ⟨(paint_spec _).1,(paint_spec _).1⟩,?_⟩
  · change paint (f.symm (.inl s)).1 ≠ 1
    rw [← ls]
    simp [paint]
  · change paint (flip (f.symm (.inr t)).1) ≠ 1
    rw [← rt]
    simp [paint, flip1]
  · intro e he
    obtain ⟨⟨j,i⟩, _, rfl⟩ := Finset.mem_image.mp he
    have h := paint_spec j
    rcases own_link p j i with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · dsimp [left,right]
      simpa only [← ha, ← hb, Equiv.symm_apply_apply] using h.2
    · dsimp [left,right]
      simpa only [← ha, ← hb, Equiv.symm_apply_apply] using h.2

end TerminalBase

namespace PathTerminal3131
open TerminalBase
open scoped Classical

variable {L : ℕ}

noncomputable def postedFamily (s l t r : V L) : Finset (Finset (Edge L)) :=
  Finset.univ.filter (fun D => D.card = 2*L ∧ ∃ f : Pos L ≃ Site L,
    f (0,0) = .inl s ∧ f (1,0) = .inl l ∧
    ((f (0,Fin.last L) = .inr t ∧ f (1,Fin.last L) = .inr r) ∨
      (f (0,Fin.last L) = .inr r ∧ f (1,Fin.last L) = .inr t)) ∧
    ∀ (j : Fin 2) (i : Fin L), ∃ e ∈ D,
      (f (j,i.castSucc) = .inl e.1 ∧ f (j,i.succ) = .inr e.2) ∨
      (f (j,i.castSucc) = .inr e.2 ∧ f (j,i.succ) = .inl e.1))

theorem family_eq (s l t r : V L) : postedFamily s l t r = family s l t r := by
  classical
  ext D
  simp [postedFamily,family,terminals,link,and_assoc]

theorem truth_iff {s l t r : V L} (odd : L % 2 = 1) (tr : t ≠ r)
    {f : Pos L ≃ Site L} (p : parity f) (ter : terminals s l t r f) :
    good s t (edges f) ↔ f (0,Fin.last L) = .inr r := by
  rcases ter with ⟨start,_,⟨straight,_⟩|⟨crossed,other⟩⟩
  · have no := reject_path odd p start straight (D := edges f) (fun i =>
      Finset.mem_image.mpr ⟨(0,i),Finset.mem_univ _,rfl⟩)
    rw [straight]
    simp [no,tr]
  · exact ⟨fun _ => crossed,fun _ => accept_path p start other⟩

theorem certify {s l t r : V L} (odd : L % 2 = 1) (tr : t ≠ r)
    {f : Pos L ≃ Site L} (p : parity f) (ter : terminals s l t r f)
    (D : Finset (Edge L)) (he : D = edges f) :
    D ∈ postedFamily s l t r ∧ (good s t D ↔ f (0,Fin.last L) = .inr r) := by
  rw [he,family_eq]
  exact ⟨route_family ter p,truth_iff odd tr p ter⟩

theorem perm_pair {A : Type*} [DecidableEq A] (s₀ l₀ s l : A)
    (old : s₀ ≠ l₀) (new : s ≠ l) : ∃ σ : Equiv.Perm A, σ s₀ = s ∧ σ l₀ = l := by
  let first := Equiv.swap s₀ s
  have one : first s₀ = s := Equiv.swap_apply_left _ _
  have sep : s ≠ first l₀ := one ▸ first.injective.ne old
  refine ⟨first.trans (Equiv.swap (first l₀) l), ?_,Equiv.swap_apply_left _ _⟩
  change Equiv.swap (first l₀) l (first s₀) = s
  rw [one,Equiv.swap_apply_of_ne_of_ne sep new]

def renameSite (a b : Equiv.Perm (V L)) : Equiv.Perm (Site L) := Equiv.sumCongr a b
def renameEdge (a b : Equiv.Perm (V L)) : Equiv.Perm (Edge L) := Equiv.prodCongr a b
def renameGraph (a b : Equiv.Perm (V L)) := (renameEdge a b).finsetCongr
def renameRoute (a b : Equiv.Perm (V L)) (f : Pos L ≃ Site L) := f.trans (renameSite a b)

theorem kind_rename (a b : Equiv.Perm (V L)) (z : Site L) :
    kind (renameSite a b z) = kind z := by cases z <;> rfl

theorem parity_rename (a b : Equiv.Perm (V L)) {f : Pos L ≃ Site L} (h : parity f) :
    parity (renameRoute a b f) := fun j i => (kind_rename a b _).trans (h j i)

theorem link_rename (a b : Equiv.Perm (V L)) {x y : Site L} {e : Edge L} (h : link x y e) :
    link (renameSite a b x) (renameSite a b y) (renameEdge a b e) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩

theorem eAt_rename (a b : Equiv.Perm (V L)) {f : Pos L ≃ Site L} (p : parity f)
    (z : Gap L) : eAt (renameRoute a b f) z = renameEdge a b (eAt f z) :=
  link_edges (own_link (parity_rename a b p) z.1 z.2) (link_rename a b (own_link p z.1 z.2))

theorem edges_rename (a b : Equiv.Perm (V L)) {f : Pos L ≃ Site L} (p : parity f) :
    edges (renameRoute a b f) = renameGraph a b (edges f) := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_map.mpr ⟨eAt f z,Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩,
      (eAt_rename a b p z).symm⟩
  · intro he
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_image.mpr ⟨z,Finset.mem_univ _,eAt_rename a b p z⟩

theorem terminals_rename (a b : Equiv.Perm (V L)) {s l t r : V L} {f : Pos L ≃ Site L}
    (ter : terminals s l t r f) : terminals (a s) (a l) (b t) (b r) (renameRoute a b f) := by
  rcases ter with ⟨hs,hl,h⟩
  refine ⟨congrArg (renameSite a b) hs,congrArg (renameSite a b) hl,?_⟩
  rcases h with ⟨ht,hr⟩|⟨hr,ht⟩
  · exact Or.inl ⟨congrArg (renameSite a b) ht,congrArg (renameSite a b) hr⟩
  · exact Or.inr ⟨congrArg (renameSite a b) hr,congrArg (renameSite a b) ht⟩

theorem certify_renamed {s₀ l₀ t₀ r₀ s l t r : V L} (a b : Equiv.Perm (V L))
    (hs : a s₀ = s) (hl : a l₀ = l) (ht : b t₀ = t) (hr : b r₀ = r)
    (odd : L % 2 = 1) (tr : t ≠ r) {f : Pos L ≃ Site L}
    (p : parity f) (ter : terminals s₀ l₀ t₀ r₀ f) (D : Finset (Edge L)) (he : D = edges f) :
    renameGraph a b D ∈ postedFamily s l t r ∧
      (good s t (renameGraph a b D) ↔ f (0,Fin.last L) = .inr r₀) := by
  subst s; subst l; subst t; subst r
  have h := certify odd tr (parity_rename a b p) (terminals_rename a b ter)
    (renameGraph a b D) (he ▸ (edges_rename a b p).symm)
  refine ⟨h.1,h.2.trans ?_⟩
  change renameSite a b (f (0,Fin.last L)) = renameSite a b (.inr r₀) ↔ _
  exact (renameSite a b).injective.eq_iff

theorem mask_rename {A B I : Type*} (α : A ≃ B) (bank : A → I) [DecidableEq I]
    (name : I) (D : Finset A) :
    (α.finsetCongr D).filter (fun e => bank (α.symm e) = name) =
      α.finsetCongr (D.filter (fun e => bank e = name)) := by
  classical
  simp [Equiv.finsetCongr_apply,Finset.filter_map]

theorem masks_family_rename {A B I : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq I]
    (α : A ≃ B) (bank : A → I) (name : I) (H : Finset (Finset A)) :
    (α.finsetCongr.finsetCongr H).image (fun D =>
      D.filter (fun e => bank (α.symm e) = name)) =
    α.finsetCongr.finsetCongr (H.image (fun D => D.filter (fun e => bank e = name))) := by
  classical
  ext D
  constructor
  · intro he
    obtain ⟨Z,hZ,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨Y,hY,rfl⟩ := Finset.mem_map.mp hZ
    exact Finset.mem_map.mpr ⟨_,Finset.mem_image.mpr ⟨Y,hY,rfl⟩,(mask_rename α bank name Y).symm⟩
  · intro he
    obtain ⟨Z,hZ,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨Y,hY,rfl⟩ := Finset.mem_image.mp hZ
    exact Finset.mem_image.mpr ⟨α.finsetCongr Y,Finset.mem_map.mpr ⟨Y,hY,rfl⟩,mask_rename α bank name Y⟩

theorem card_rename {A B : Type*} (α : A ≃ B) (H : Finset A) :
    (α.finsetCongr H).card = H.card := Finset.card_map ..

theorem union_rename {A B : Type*} [DecidableEq A] [DecidableEq B]
    (α : A ≃ B) (K P : Finset A) :
    α.finsetCongr (K ∪ P) = α.finsetCongr K ∪ α.finsetCongr P := Finset.map_union ..

theorem fiber_card_rename {A B I : Type*} [Fintype A] [Fintype B] [DecidableEq I]
    (α : A ≃ B) (bank : A → I) (name : I) :
    (Finset.univ.filter (fun e => bank (α.symm e) = name)).card =
      (Finset.univ.filter (fun e => bank e = name)).card := by
  have mapfull : α.finsetCongr Finset.univ = Finset.univ := Finset.map_univ_equiv _
  rw [←mapfull,mask_rename,Equiv.finsetCongr_apply,Finset.card_map]

end PathTerminal3131

namespace PathChainTerminal3131
open TerminalBase
open scoped Classical

variable {g p L : ℕ}
abbrev Old (g p : ℕ) := Fin (PathChain3131.N g p)

noncomputable def reindex (dim : PathChain3131.N g p = L+1) (a b : Old g p ≃ V L)
    (x y : ℕ → Bool) : Pos L ≃ Site L :=
  (Equiv.prodCongr (Equiv.refl (Fin 2)) (finCongr dim.symm)).trans
    ((PathChain3131.pathEquiv g p x y).trans (a.sumCongr b))

theorem reindex_app (dim : PathChain3131.N g p = L+1) (a b : Old g p ≃ V L)
    (x y : ℕ → Bool) (j : Fin 2) (i : V L) :
    reindex dim a b x y (j,i) = (a.sumCongr b) (PathChain3131.path x y j (i.cast dim.symm)) := rfl

private theorem kind_of_shore (a b : Old g p ≃ V L) (v : PathChain3131.Site g p)
    (k : ℕ) (h : PathChain3131.shore v = decide (k % 2 = 0)) :
    kind ((a.sumCongr b) v) = k % 2 := by
  cases v with
  | inl v =>
    change true = decide (k % 2=0) at h
    exact (of_decide_eq_true h.symm).symm
  | inr v =>
    change false = decide (k % 2=0) at h
    have off : k % 2 ≠ 0 := of_decide_eq_false h.symm
    change 1 = k % 2
    omega

theorem reindex_parity (dim : PathChain3131.N g p = L+1) (a b : Old g p ≃ V L)
    (x y : ℕ → Bool) : parity (reindex dim a b x y) :=
  fun j i => kind_of_shore a b _ _ (PathChain3131.path_shore x y j (i.cast dim.symm))

private theorem link_of_shores (a b : Old g p ≃ V L) (v w : PathChain3131.Site g p)
    (h : PathChain3131.shore v ≠ PathChain3131.shore w) :
    link ((a.sumCongr b) v) ((a.sumCongr b) w)
      ((a.prodCongr b) (PathChain3131.link v w)) := by
  cases v <;> cases w <;> simp_all [PathChain3131.shore,PathChain3131.link,
    PathChain3131.label,link]

theorem reindex_edges (dim : PathChain3131.N g p = L+1) (hp : 0<p)
    (a b : Old g p ≃ V L) (x y : ℕ → Bool) :
    (a.prodCongr b).finsetCongr (PathChain3131.graph g hp x y) = edges (reindex dim a b x y) := by
  classical
  let f := reindex dim a b x y
  have par := reindex_parity dim a b x y
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    obtain ⟨⟨j,i⟩,_,rfl⟩ := Finset.mem_image.mp he
    let v := PathChain3131.path x y j (i.castSucc.cast dim.symm)
    let w := PathChain3131.path x y j (i.succ.cast dim.symm)
    have sep : PathChain3131.shore v ≠ PathChain3131.shore w := by
      rw [PathChain3131.path_shore,PathChain3131.path_shore]
      change decide (i.val % 2=0) ≠ decide ((i.val+1) % 2=0)
      by_cases zero : i.val % 2=0
      · have ne : (i.val+1) % 2 ≠ 0 := by omega
        simp [zero,ne]
      · have z : (i.val+1) % 2=0 := by omega
        simp [zero,z]
    have eq := link_edges (own_link par j i) (link_of_shores a b v w sep)
    exact Finset.mem_map.mpr ⟨PathChain3131.link v w,PathChain3131.route_mem g hp x y j _ _ rfl,eq.symm⟩
  · rw [PathTerminal3131.card_rename,path_card (reindex dim a b x y).injective par]
    have upper := PathChain3131.graph_card_le g hp x y
    rw [dim] at upper
    simpa using upper

private theorem assign_two {A B : Type*} [DecidableEq B] (cast : A ≃ B)
    (u v : A) (s l : B) (uv : u ≠ v) (sl : s ≠ l) : ∃ a : A ≃ B, a u = s ∧ a v = l := by
  obtain ⟨b,h₀,h₁⟩ := PathTerminal3131.perm_pair (cast u) (cast v) s l (cast.injective.ne uv) sl
  exact ⟨cast.trans b,h₀,h₁⟩

theorem transport (g p L : ℕ) (dim : PathChain3131.N g p = L+1) (hg : 0<g) (hp : 0<p)
    (odd : L % 2=1) (s l t r : V L) (sl : s≠l) (tr : t≠r) :
    ∃ α : PathChain3131.Edge g p ≃ Edge L, ∀ x y : ℕ → Bool,
      α.finsetCongr (PathChain3131.graph g hp x y) ∈ PathTerminal3131.postedFamily s l t r ∧
      (good s t (α.finsetCongr (PathChain3131.graph g hp x y)) ↔ PathChain3131.lane x y g 0 = 1) := by
  let entry (j : Fin 2) := PathChain3131.input p hg j
  let finish (j : Fin 2) := PathChain3131.output g hp j
  have en : entry 0 ≠ entry 1 := by
    intro h
    have bad := congrArg Fin.val h
    change 0=1 at bad
    omega
  have fn : finish 0 ≠ finish 1 := by
    intro h
    have bad := congrArg Fin.val h
    change PathChain3131.N g p-2+0 = PathChain3131.N g p-2+1 at bad
    omega
  obtain ⟨a,hs,hl⟩ := assign_two (finCongr dim) (entry 0) (entry 1) s l en sl
  obtain ⟨b,ht,hr⟩ := assign_two (finCongr dim) (finish 0) (finish 1) t r fn tr
  refine ⟨a.prodCongr b,?_⟩
  intro x y
  let f := reindex dim a b x y
  have start (j : Fin 2) : f (j,0) = .inl (a (entry j)) :=
    congrArg (a.sumCongr b) (PathChain3131.path_start x y hg j)
  have last (j : Fin 2) : f (j,Fin.last L) = .inr (b (finish (PathChain3131.lane x y g j))) := by
    rw [reindex_app]
    have eq : (Fin.last L).cast dim.symm =
        (⟨PathChain3131.N g p-1,by unfold PathChain3131.N; omega⟩ : Old g p) := Fin.ext (by
      change L = PathChain3131.N g p-1; omega)
    rw [eq,PathChain3131.path_finish]
    rfl
  let lane := PathChain3131.lane x y g
  have sep : lane 0 ≠ lane 1 := (PathChain3131.lane_inj x y g).ne (by decide)
  have pair : (lane 0=0 ∧ lane 1=1) ∨ (lane 0=1 ∧ lane 1=0) := by
    have h₀ := (lane 0).isLt; have h₁ := (lane 1).isLt
    have diff : (lane 0).val ≠ (lane 1).val := fun h => sep (Fin.ext h)
    by_cases zero : (lane 0).val = 0
    · exact Or.inl ⟨Fin.ext zero,Fin.ext (by change (lane 1).val=1; omega)⟩
    · exact Or.inr ⟨Fin.ext (by change (lane 0).val=1; omega),Fin.ext (by change (lane 1).val=0; omega)⟩
  have x₀ := last 0
  have x₁ := last 1
  change f (0,Fin.last L) = .inr (b (finish (lane 0))) at x₀
  change f (1,Fin.last L) = .inr (b (finish (lane 1))) at x₁
  have ter : terminals s l t r f := by
    refine ⟨(start 0).trans (congrArg Sum.inl hs),(start 1).trans (congrArg Sum.inl hl),?_⟩
    rcases pair with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
    · exact Or.inl ⟨by simpa only [h₀,ht] using x₀,by simpa only [h₁,hr] using x₁⟩
    · exact Or.inr ⟨by simpa only [h₀,hr] using x₀,by simpa only [h₁,ht] using x₁⟩
  have cert := PathTerminal3131.certify odd tr (reindex_parity dim a b x y) ter _
    (reindex_edges dim hp a b x y)
  refine ⟨cert.1,cert.2.trans ?_⟩
  change f (0,Fin.last L) = .inr r ↔ lane 0=1
  rcases pair with ⟨h₀,_⟩|⟨h₀,_⟩
  · rw [x₀,h₀,ht]; simp [tr]
  · rw [x₀,h₀,hr]; simp

theorem dimensions (m q : ℕ) (qpos : 0 < q) (large : 48*q+8 ≤ (2*m+1)+1) :
    let n := (2*m+1)+1
    let g := 2*q
    let p := (n-40*q)/2
    PathChain3131.N g p = n ∧ 0 < g ∧ 0 < p := by
  dsimp [PathChain3131.N]
  omega

theorem transport_family {I : Type*} [Fintype I] (g p L : ℕ)
    (dim : PathChain3131.N g p = L+1) (hg : 0<g) (hp : 0<p) (odd : L % 2=1)
    (s l t r : V L) (sl : s≠l) (tr : t≠r) (x y : I → ℕ → Bool) :
    ∃ α : PathChain3131.Edge g p ≃ Edge L,
      let D := fun z => PathChain3131.graph g hp (x z) (y z)
      let E' := fun z => α.finsetCongr (D z)
      let H := Finset.univ.image E'
      H ⊆ PathTerminal3131.postedFamily s l t r ∧
      (∀ z, good s t (E' z) ↔ PathChain3131.lane (x z) (y z) g 0 = 1) ∧
      H = α.finsetCongr.finsetCongr (Finset.univ.image D) := by
  classical
  obtain ⟨α,h⟩ := transport g p L dim hg hp odd s l t r sl tr
  refine ⟨α, ?_, fun z => (h (x z) (y z)).2, ?_⟩
  · intro D hD
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hD
    exact (h (x z) (y z)).1
  · ext D
    constructor
    · intro hD
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hD
      exact Finset.mem_map.mpr ⟨_,Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩,rfl⟩
    · intro hD
      obtain ⟨Z,hZ,rfl⟩ := Finset.mem_map.mp hD
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hZ
      exact Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩

end PathChainTerminal3131

namespace PathCutExtra3120

open scoped BigOperators
open Finset PathHotWalsh PathCutCounts PathCutPerm PathCutExpander

theorem rectangle_sub {r : ℕ} (A B : Finset (Bits r)) (f g : Bits r → ℝ)
    (rs : ∀ x ∈ A, f x ^ 2 = 1) (cs : ∀ y ∈ B, g y ^ 2 = 1) :
    (∑ x ∈ A, f x * (∑ y ∈ B, kernel x y * g y)) ^ 2 ≤
      (A.card : ℝ) * ((B.card : ℝ) * (2:ℝ)^r) := by
  classical
  let g' : Bits r → ℝ := fun y => if y ∈ B then g y else 0
  let T := fun x : Bits r => ∑ y : Bits r, kernel x y * g' y
  have eqSum (x : Bits r) : (∑ y ∈ B, kernel x y * g y) = T x := by
    dsimp [T, g']
    have hite (y : Bits r) : kernel x y * (if y ∈ B then g y else 0) =
        if y ∈ B then kernel x y * g y else 0 := by
      split_ifs <;> ring
    simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
  have row : (∑ x ∈ A, f x^2) = (A.card : ℝ) := by
    calc
      _ = ∑ _x ∈ A, (1:ℝ) := Finset.sum_congr rfl rs
      _ = _ := by simp
  have colSq : (∑ y : Bits r, (g' y)^2) = (B.card : ℝ) := by
    calc
      _ = ∑ y : Bits r, (if y ∈ B then (1:ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : y ∈ B
        · simp [g', hy, cs y hy]
        · simp [g', hy]
      _ = (B.card : ℝ) := by simp
  have entire : (∑ x : Bits r, T x^2) = (B.card : ℝ) * (2:ℝ)^r := by
    change (∑ x : Bits r, (∑ y : Bits r, kernel x y * g' y)^2) = _
    rw [parseval, colSq, mul_comm]
  have part : (∑ x ∈ A, T x^2) ≤ ∑ x : Bits r, T x^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun i _ _ => sq_nonneg (T i))
  simp_rw [eqSum]
  calc
    _ ≤ (∑ x ∈ A, f x^2) * ∑ x ∈ A, T x^2 := Finset.sum_mul_sq_le_sq_mul_sq A f T
    _ ≤ _ := by rw [row, ← entire]; exact mul_le_mul_of_nonneg_left part (by positivity)

theorem fibers_sub {I : Type*} [Fintype I] (r : ℕ)
    (rows cols : I → Finset (Bits r)) (f g : I → Bits r → ℝ)
    (rs : ∀ i x, x ∈ rows i → f i x ^ 2 = 1) (cs : ∀ i y, y ∈ cols i → g i y ^ 2 = 1) :
    let total := (Fintype.card I : ℝ) * ((2:ℝ)^r)^2
    let seen := ∑ i, ((rows i).card : ℝ) * ((cols i).card : ℝ)
    let bias := ∑ i, ∑ x ∈ rows i, f i x * (∑ y ∈ cols i, kernel x y * g i y)
    bias^2 * (2:ℝ)^r ≤ seen * total := by
  classical
  dsimp only
  let d (i : I) := ∑ x ∈ rows i, f i x * (∑ y ∈ cols i, kernel x y * g i y)
  have per (i : I) : d i ^ 2 ≤ ((rows i).card : ℝ) * (((cols i).card : ℝ) * (2:ℝ)^r) :=
    rectangle_sub (rows i) (cols i) (f i) (g i) (rs i) (cs i)
  have all : (∑ i, d i)^2 ≤ (Fintype.card I : ℝ) *
      ∑ i : I, ((rows i).card : ℝ) * (((cols i).card : ℝ) * (2:ℝ)^r) := by
    calc
      _ ≤ (Fintype.card I : ℝ) * ∑ i : I, d i^2 := by
        simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := d))
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => per i)) (by positivity)
  have hs : (∑ i : I, ((rows i).card : ℝ) * (((cols i).card : ℝ) * (2:ℝ)^r)) =
      (∑ i : I, ((rows i).card : ℝ) * ((cols i).card : ℝ)) * (2:ℝ)^r := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  calc
    _ ≤ ((Fintype.card I : ℝ) * ∑ i : I, ((rows i).card : ℝ) * (((cols i).card : ℝ) * (2:ℝ)^r)) * (2:ℝ)^r :=
      mul_le_mul_of_nonneg_right all (by positivity)
    _ = _ := by rw [hs]; ring

theorem tail_weight16 (q k : ℕ) (hk : k ≤ q) :
    16^(q-k) * tail q k ≤ 17^q := by
  change _ ≤ (1+16)^q
  rw [add_pow, tail, Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ range (k+1), 1^i * 16^(q-i) * q.choose i := by
      apply Finset.sum_le_sum
      intro i hi
      have le : i ≤ k := by simpa using Finset.mem_range.mp hi
      simp only [one_pow, one_mul]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega)) (by intros; omega)

private theorem seventeen (q : ℕ) : 17^q ≤ 16^q * 2^((q+9)/10) := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    rcases Nat.lt_or_ge q 10 with h | h
    · interval_cases q <;> decide
    · have prev := ih (q - 10) (by omega)
      have shift : (q - 10 + 9) / 10 + 1 = (q + 9) / 10 := by omega
      calc
        17^q = 17^(q - 10) * 17^10 := by rw [← pow_add, Nat.sub_add_cancel h]
        _ ≤ (16^(q - 10) * 2^((q - 10 + 9) / 10)) * (16^10 * 2^1) := Nat.mul_le_mul prev (by decide)
        _ = (16^(q - 10) * 16^10) * (2^((q - 10 + 9) / 10) * 2^1) := by ring
        _ = 16^q * 2^((q + 9) / 10) := by
          rw [← pow_add, Nat.sub_add_cancel h, ← pow_add, shift]

theorem tail_pow16 (q k : ℕ) (hk : k ≤ q) : tail q k ≤ 2^((q+9)/10+4*k) := by
  have H := (tail_weight16 q k hk).trans (seventeen q)
  have ex : 16^q = 16^(q-k)*16^k := by rw [← pow_add, Nat.sub_add_cancel hk]
  rw [ex, Nat.mul_assoc] at H
  have pos : 0 < (16:ℕ)^(q-k) := by positivity
  have h := Nat.le_of_mul_le_mul_left H pos
  calc
    _ ≤ _ := h
    _ = _ := by
      rw [pow_add, pow_mul, show (16 : ℕ) = 2^4 by decide, ← pow_mul, Nat.mul_comm 4 k, Nat.mul_comm]

private theorem mul_choose_eq : ∀ n k, (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := by
  intro n
  induction n with
  | zero => intro k; simp
  | succ n ih =>
    intro k
    cases k with
    | zero => simp [Nat.choose_one_right]
    | succ k =>
      by_cases hkn : k + 1 ≤ n
      · have h1 := ih k
        have h2 := ih (k + 1)
        have hn : n + 1 - (k + 1) = n - k := by omega
        rw [Nat.choose_succ_succ, Nat.choose_succ_succ, mul_add, mul_add, hn]
        have hsub1 : n - k = (n - (k + 1)) + 1 := by omega
        nlinarith
      · have hk1 : n < k + 1 := by omega
        rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 < k + 2),
            show n + 1 - (k + 1) = 0 by omega]
        simp

private theorem choose_three_step (k : ℕ)
    (h3 : (3*(k+1)).choose (k+1) ≤ 3 * (3*(k+1)).choose k) :
    4 * (3*(k+1)).choose (k+1) ≤ (3*(k+2)).choose (k+2) := by
  have h3' : (3*k+3).choose (k+1) ≤ 3 * (3*k+3).choose k := by
    rw [show 3*(k+1) = 3*k+3 by omega] at h3
    exact h3
  have e1 : (3*k+6).choose (k+2) = (3*k+5).choose (k+1) + (3*k+5).choose (k+2) :=
    Nat.choose_succ_succ (3*k+5) (k+1)
  have e2 : (3*k+5).choose (k+1) = (3*k+4).choose k + (3*k+4).choose (k+1) :=
    Nat.choose_succ_succ (3*k+4) k
  have e3 : (3*k+5).choose (k+2) = (3*k+4).choose (k+1) + (3*k+4).choose (k+2) :=
    Nat.choose_succ_succ (3*k+4) (k+1)
  have e4 : (3*k+3).choose k ≤ (3*k+4).choose k := by
    cases k with
    | zero => simp
    | succ k' =>
      have hstep : (3*(k'+1)+4).choose (k'+1) =
          (3*(k'+1)+3).choose k' + (3*(k'+1)+3).choose (k'+1) :=
        Nat.choose_succ_succ (3*(k'+1)+3) k'
      change (3*(k'+1)+3).choose (k'+1) ≤ (3*(k'+1)+4).choose (k'+1)
      omega
  have e5 : (3*k+4).choose (k+1) = (3*k+3).choose k + (3*k+3).choose (k+1) :=
    Nat.choose_succ_succ (3*k+3) k
  have e6 : (3*k+4).choose (k+2) = (3*k+3).choose (k+1) + (3*k+3).choose (k+2) :=
    Nat.choose_succ_succ (3*k+3) (k+1)
  rw [show 3*(k+1) = 3*k+3 by omega, show 3*(k+2) = 3*k+6 by omega]
  omega

private theorem choose_three_mul (r : ℕ) (hr : 3 ≤ r) : 4^r ≤ (3*r).choose r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have hkeq : r = k + 1 := hk
    have hbal : (2*(k+1) + 1) * (3*(k+1)).choose k = (k + 1) * (3*(k+1)).choose (k + 1) := by
      have hm := mul_choose_eq (3*(k+1)) k
      have hr2 : 3*(k+1) - k = 2*(k+1) + 1 := by omega
      rw [hr2] at hm
      exact hm.symm
    have h3 : (3*(k+1)).choose (k+1) ≤ 3 * (3*(k+1)).choose k := by
      have : (k+1) * (3*(k+1)).choose (k+1) ≤ (k+1) * (3 * (3*(k+1)).choose k) := by
        rw [← hbal]
        nlinarith
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have hstep := choose_three_step k h3
    rw [← hkeq] at hstep
    calc
      4^(r + 1) = 4 * 4^r := by ring
      _ ≤ 4 * (3*r).choose r := Nat.mul_le_mul_left 4 ih
      _ ≤ (3*(r + 1)).choose (r + 1) := by simpa [hkeq] using hstep

private theorem choose_mono_left {n : ℕ} (k : ℕ) : ∀ m, n ≤ m → n.choose k ≤ m.choose k := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    cases k with
    | zero => simp
    | succ k => rw [Nat.choose_succ_succ]; exact ih.trans (Nat.le_add_left _ _)

private theorem choose_mono_mid (n : ℕ) : ∀ a b, a ≤ b → b ≤ n / 2 → n.choose a ≤ n.choose b := by
  intro a b hab hb
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    have hb2 : b ≤ n / 2 := by omega
    have hstep : n.choose b ≤ n.choose (b + 1) := by
      have hm := mul_choose_eq n b
      have hle : b + 1 ≤ n - b := by omega
      have : (b + 1) * n.choose b ≤ (b + 1) * n.choose (b + 1) := by
        rw [hm]
        exact Nat.mul_le_mul_right _ hle
      exact Nat.le_of_mul_le_mul_left this (by omega)
    exact (ih hb2).trans hstep

theorem choose_range_lower (q s : ℕ) (hq : 64 ≤ q) (hs1 : q / 3 ≤ s) (hs2 : s ≤ q - q / 3) :
    2^(2 * (q / 3)) ≤ q.choose s := by
  let r := q / 3
  have hr : 3 ≤ r := by dsimp [r]; omega
  have h4 : 2^(2 * r) = 4^r := by rw [pow_mul]; norm_num
  have h1 : 4^r ≤ (3 * r).choose r := choose_three_mul r hr
  have h2 : (3 * r).choose r ≤ q.choose r := choose_mono_left r q (by dsimp [r]; omega)
  have h3 : q.choose r ≤ q.choose s := by
    by_cases hs : s ≤ q / 2
    · exact choose_mono_mid q r s hs1 hs
    · rw [← Nat.choose_symm (by omega : s ≤ q)]
      exact choose_mono_mid q r (q - s) (by omega) (by omega)
  exact h4.symm ▸ (h1.trans (h2.trans h3))

private theorem log_margin' (q : ℕ) (hq : 64 ≤ q) : q + 1 ≤ 2^(q / 8) := by
  have grow : ∀ u, 8 ≤ u → 8*(u+1) ≤ 2^u := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => decide
    | succ u hu ih => rw [pow_succ]; omega
  exact (show q+1 ≤ 8*(q/8+1) by omega).trans (grow _ (by omega))

theorem few_low_pairs_range (q : ℕ) (hq : 64 ≤ q) :
    (q + 1) * (2 * tail q (q / 32))^2 < 2^(2 * (q / 3)) := by
  let e := (q + 9) / 10 + 4 * (q / 32)
  have h : tail q (q / 32) ≤ 2^e := tail_pow16 q _ (by omega)
  have enough : q / 8 + (e + 1) * 2 < 2 * (q / 3) := by dsimp [e]; omega
  calc
    (q + 1) * (2 * tail q (q / 32))^2
        ≤ (2^(q / 8)) * (2 * 2^e)^2 :=
      Nat.mul_le_mul (log_margin' q hq) (Nat.pow_le_pow_left (by omega) 2)
    _ = 2^(q / 8 + (e + 1) * 2) := by
      rw [pow_add (2:ℕ) (q/8) ((e+1)*2), pow_mul (2:ℕ) (e+1) 2, pow_succ (2:ℕ) e, Nat.mul_comm 2 (2^e)]
    _ < 2^(2 * (q / 3)) := Nat.pow_lt_pow_right (by decide) enough

theorem exists_disjoint_permutation_range {α : Type*} [Fintype α]
    (a b cap : ℕ) (L : ℕ → Finset (Finset α))
    (hL : ∀ s ∈ Finset.Icc a b, L s ⊆ (Finset.univ : Finset α).powersetCard s)
    (hcap : ∀ s ∈ Finset.Icc a b, cap ≤ (Fintype.card α).choose s)
    (_hpos : 0 < cap)
    (small : ∑ s ∈ Finset.Icc a b, (L s).card^2 < cap) :
    ∃ g : Equiv.Perm α, ∀ s ∈ Finset.Icc a b, ∀ A ∈ L s, move g A ∉ L s := by
  classical
  let G := perms α
  let bad (s : ℕ) : Finset (Equiv.Perm α) := (L s).biUnion (fun A => landing A (L s))
  have per (s : ℕ) (hs : s ∈ Finset.Icc a b) : cap * (bad s).card ≤ (L s).card^2 * G.card := by
    let P := (Finset.univ : Finset α).powersetCard s
    have pc : P.card = (Fintype.card α).choose s := by simp [P, Finset.card_powersetCard]
    have ub : (bad s).card ≤ ∑ A ∈ L s, (landing A (L s)).card := Finset.card_biUnion_le
    have mul1 : P.card * (bad s).card ≤ ∑ A ∈ L s, P.card * (landing A (L s)).card := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ ub
    have sumEq : (∑ A ∈ L s, P.card * (landing A (L s)).card) = (L s).card^2 * G.card := by
      calc
        _ = ∑ _A ∈ L s, (L s).card * G.card := Finset.sum_congr rfl fun A hA =>
          fiber_count s (L s) (hL s hs) (Finset.mem_powersetCard.mp (hL s hs hA)).2
        _ = _ := by simp [sq, Nat.mul_assoc]
    have leP : cap * (bad s).card ≤ P.card * (bad s).card :=
      Nat.mul_le_mul_right _ ((hcap s hs).trans_eq pc.symm)
    exact leP.trans (mul1.trans_eq sumEq)
  let allBad := (Finset.Icc a b).biUnion bad
  have allBound : cap * allBad.card < cap * G.card := by
    calc
      cap * allBad.card ≤ cap * ∑ s ∈ Finset.Icc a b, (bad s).card :=
        Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ s ∈ Finset.Icc a b, cap * (bad s).card := by rw [Finset.mul_sum]
      _ ≤ ∑ s ∈ Finset.Icc a b, (L s).card^2 * G.card := Finset.sum_le_sum per
      _ = (∑ s ∈ Finset.Icc a b, (L s).card^2) * G.card := by rw [← Finset.sum_mul]
      _ < cap * G.card :=
        Nat.mul_lt_mul_of_pos_right small (Finset.card_pos.mpr ⟨Equiv.refl α, Finset.mem_univ _⟩)
  have ltG : allBad.card < G.card := Nat.lt_of_mul_lt_mul_left allBound
  have hasGood : ∃ g ∈ G, g ∉ allBad := by
    by_contra hnone
    push Not at hnone
    exact absurd (Finset.card_le_card hnone) (not_le_of_gt ltG)
  obtain ⟨g, _, hg⟩ := hasGood
  refine ⟨g, fun s hs A hA hmove => hg ?_⟩
  exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmove⟩⟩⟩

theorem balanced_expander_range (q : ℕ) (hq : 64 ≤ q) :
    ∃ g : Equiv.Perm (Fin q), ∀ S : Finset (Fin q), q/3 ≤ S.card → S.card ≤ q - q/3 →
      q/32 < cut 1 S + cut g S := by
  let L (s : ℕ) := low (q := q) s (q/32)
  have hL (s : ℕ) (_ : s ∈ Finset.Icc (q/3) (q - q/3)) :
      L s ⊆ (Finset.univ : Finset (Fin q)).powersetCard s := Finset.filter_subset _ _
  have hcap (s : ℕ) (hs : s ∈ Finset.Icc (q/3) (q - q/3)) :
      2^(2*(q/3)) ≤ (Fintype.card (Fin q)).choose s := by
    rw [Fintype.card_fin]
    have hmem := Finset.mem_Icc.mp hs
    exact choose_range_lower q s hq hmem.1 hmem.2
  have hsmall : ∑ s ∈ Finset.Icc (q/3) (q - q/3), (L s).card^2 < 2^(2*(q/3)) := by
    calc
      ∑ s ∈ Finset.Icc (q/3) (q - q/3), (L s).card^2
          ≤ ∑ _s ∈ Finset.Icc (q/3) (q - q/3), (2 * tail q (q/32))^2 := by
        apply Finset.sum_le_sum
        intro s _
        exact Nat.pow_le_pow_left (low_bound q s (q/32) (by omega)) 2
      _ = (Finset.Icc (q/3) (q - q/3)).card * (2 * tail q (q/32))^2 := by simp
      _ ≤ (q + 1) * (2 * tail q (q/32))^2 := by
        apply Nat.mul_le_mul_right
        rw [Nat.card_Icc]
        omega
      _ < 2^(2*(q/3)) := few_low_pairs_range q hq
  obtain ⟨g, hg⟩ := exists_disjoint_permutation_range (q/3) (q - q/3)
    (2^(2*(q/3))) L hL hcap (by positivity) hsmall
  refine ⟨g.symm, fun S hs1 hs2 => ?_⟩
  rw [cut_one, cut_symm]
  by_contra! h
  have hsIcc : S.card ∈ Finset.Icc (q/3) (q - q/3) := Finset.mem_Icc.mpr ⟨hs1, hs2⟩
  have one : S ∈ L S.card := Finset.mem_filter.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, by omega⟩
  apply hg S.card hsIcc S one
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [move]⟩, ?_⟩
  change (changes (S.map g.toEmbedding)).card ≤ q / 32
  omega

end PathCutExtra3120

namespace PathRectEnergy3120

open PathHotWalsh PathHotEvent PathFlagSplit PathFlagCycles PathProgramEnergy3131 PathCutExtra3120
open scoped BigOperators Classical
noncomputable section

private theorem sign_score' (a b : Bool) :
    (if a = b then (1:ℝ) else -1) = sign a * sign b := by
  cases a <;> cases b <;> norm_num [sign]

theorem block_energy_rect_col {G I : Type*} [Fintype I] {r : ℕ}
    (H : Finset G) (split : Config I r ≃ H)
    (A B : G → Prop) (truth ans : G → Bool) (phase : I → ℝ)
    (unitPhase : ∀ i, phase i ^ 2 = 1)
    (walsh : ∀ i x y, sign (truth (split (i,x,y))) = phase i * kernel x y)
    (hA : ∀ i x y z, A (split (i,x,y)) ↔ A (split (i,x,z)))
    (hB : ∀ i x y z, B (split (i,x,y)) ↔ B (split (i,z,y)))
    (col : ∀ i x z y, A (split (i,x,y)) → B (split (i,x,y)) →
      A (split (i,z,y)) → B (split (i,z,y)) →
      ans (split (i,x,y)) = ans (split (i,z,y))) :
    (PathHotBounds.bias (H.filter (fun D => A D ∧ B D)) (fun D => ans D = truth D))^2 * (2:ℝ)^r ≤
      ((H.filter (fun D => A D ∧ B D)).card : ℝ) * (H.card : ℝ) := by
  classical
  let z0 : Bits r := fun _ => false
  let rows (i : I) := Finset.univ.filter (fun x : Bits r => A (split (i,x,z0)))
  let cols (i : I) := Finset.univ.filter (fun y : Bits r => B (split (i,z0,y)))
  let rep (i : I) := if h : (rows i).Nonempty then h.choose else z0
  let g (i : I) (y : Bits r) := sign (ans (split (i,rep i,y)))
  have memA (i : I) (x y : Bits r) : x ∈ rows i ↔ A (split (i,x,y)) := by
    simpa [rows] using hA i x z0 y
  have memB (i : I) (x y : Bits r) : y ∈ cols i ↔ B (split (i,x,y)) := by
    simpa [cols] using hB i z0 y x
  have answer (i : I) (x y : Bits r) (hx : x ∈ rows i) (hy : y ∈ cols i) :
      sign (ans (split (i,x,y))) = g i y := by
    have ne : (rows i).Nonempty := ⟨x, hx⟩
    have hrep : rep i ∈ rows i := by simpa [rep, ne] using ne.choose_spec
    exact congrArg sign (col i x (rep i) y ((memA _ _ _).mp hx) ((memB _ _ _).mp hy)
      ((memA _ _ _).mp hrep) ((memB _ _ _).mp hy))
  have reindex (w : G → ℝ) :
      (∑ D ∈ H, w D) = ∑ i : I, ∑ x : Bits r, ∑ y : Bits r, w (split (i,x,y)) := by
    calc
      _ = ∑ D : H, w D := (Finset.sum_coe_sort H w).symm
      _ = ∑ a : Config I r, w (split a) := (Equiv.sum_comp split (fun D : H => w D)).symm
      _ = _ := by rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  have total : (H.card : ℝ) = (Fintype.card I : ℝ)*((2:ℝ)^r)^2 := by
    have ct := Fintype.card_congr split
    simp [Config, Bits, Fintype.card_prod] at ct
    exact_mod_cast (show H.card = Fintype.card I * (2^r)^2 by simpa [pow_two] using ct.symm)
  have size : ((H.filter (fun D => A D ∧ B D)).card : ℝ) =
      ∑ i, ((rows i).card : ℝ) * ((cols i).card : ℝ) := by
    calc
      _ = ∑ D ∈ H, if (A D ∧ B D) then (1:ℝ) else 0 := by simp
      _ = _ := reindex _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        calc
          _ = ∑ x : Bits r, if x ∈ rows i then ((cols i).card : ℝ) else 0 := by
            apply Finset.sum_congr rfl
            intro x _
            by_cases hx : x ∈ rows i
            · have : (∑ y : Bits r, if A (split (i,x,y)) ∧ B (split (i,x,y)) then (1:ℝ) else 0) =
                  ∑ y : Bits r, if y ∈ cols i then (1:ℝ) else 0 := by
                apply Finset.sum_congr rfl
                intro y _
                simp [(memA i x y).mp hx, memB i x y]
              rw [this]
              simp [hx]
            · have : (∑ y : Bits r, if A (split (i,x,y)) ∧ B (split (i,x,y)) then (1:ℝ) else 0) = 0 := by
                apply Finset.sum_eq_zero
                intro y _
                have hna : ¬ A (split (i,x,y)) := fun ha => hx ((memA i x y).mpr ha)
                simp [hna]
              rw [this, ite_eq_right (fun h => absurd h hx)]
          _ = ((rows i).card : ℝ) * ((cols i).card : ℝ) := by simp
  have score : PathHotBounds.bias (H.filter (fun D => A D ∧ B D)) (fun D => ans D = truth D) =
      ∑ i : I, ∑ x ∈ rows i, phase i * (∑ y ∈ cols i, kernel x y * g i y) := by
    rw [PathHotBounds.bias_sign, Finset.sum_filter, reindex]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ rows i
    · simp only [← memA, hx, ite_true]
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hfilt : (Finset.univ : Finset (Bits r)).filter (fun y => True ∧ B (split (i,x,y))) = cols i := by
        ext y
        simp [memB i x y]
      rw [hfilt]
      apply Finset.sum_congr rfl
      intro y hy
      have eqn := sign_score' (ans (split (i,x,y))) (truth (split (i,x,y)))
      calc
        _ = sign (ans (split (i,x,y))) * sign (truth (split (i,x,y))) := by
          by_cases h : ans (split (i,x,y)) = truth (split (i,x,y)) <;> simpa [h] using eqn
        _ = _ := by rw [walsh, answer i x y hx hy]; ring
    · simp only [← memA, hx, ite_false]
      apply Finset.sum_eq_zero
      intro y _
      simp
  rw [size, total, score]
  exact fibers_sub r rows cols (fun i _ => phase i) g (fun i _ _ => unitPhase i) (fun i y _ => sign_sq _)

theorem block_energy_rect_row {G I : Type*} [Fintype I] {r : ℕ}
    (H : Finset G) (split : Config I r ≃ H)
    (A B : G → Prop) (truth ans : G → Bool) (phase : I → ℝ)
    (unitPhase : ∀ i, phase i ^ 2 = 1)
    (walsh : ∀ i x y, sign (truth (split (i,x,y))) = phase i * kernel x y)
    (hA : ∀ i x y z, A (split (i,x,y)) ↔ A (split (i,x,z)))
    (hB : ∀ i x y z, B (split (i,x,y)) ↔ B (split (i,z,y)))
    (row : ∀ i x z y, A (split (i,x,y)) → B (split (i,x,y)) →
      A (split (i,x,z)) → B (split (i,x,z)) →
      ans (split (i,x,y)) = ans (split (i,x,z))) :
    (PathHotBounds.bias (H.filter (fun D => A D ∧ B D)) (fun D => ans D = truth D))^2 * (2:ℝ)^r ≤
      ((H.filter (fun D => A D ∧ B D)).card : ℝ) * (H.card : ℝ) := by
  let swapEquiv : Config I r ≃ Config I r :=
    { toFun := fun (i, x, y) => (i, y, x)
      invFun := fun (i, x, y) => (i, y, x)
      left_inv := fun (_, _, _) => rfl
      right_inv := fun (_, _, _) => rfl }
  have hkern (x y : Bits r) : kernel y x = kernel x y := by
    unfold kernel
    exact Finset.prod_congr rfl fun j _ => by simp [bitSign, Bool.and_comm]
  have res := block_energy_rect_col H (swapEquiv.trans split) B A truth ans phase unitPhase
    (fun i x y => by change sign (truth (split (i, y, x))) = _; rw [walsh, hkern])
    (fun i x y z => hB i y x z)
    (fun i x y z => hA i y x z)
    (fun i x z y h1 h2 h3 h4 => row i y z x h2 h1 h4 h3)
  have hcomm : (H.filter (fun D => B D ∧ A D)) = H.filter (fun D => A D ∧ B D) := by
    ext D; simp [and_comm]
  simpa only [hcomm] using res

theorem rect_energy_col {G : Type} {q : ℕ} (p : Equiv.Perm (Fin q)) (H : Finset G)
    (enc : (Fin q → Fin 16) ≃ H) (A B : G → Prop) (ans truth : G → Bool)
    (flip : ℝ) (flipSq : flip^2 = 1)
    (target : ∀ x, sign (truth (enc x)) =
      flip * globalSign ((bankFlags p).symm (unpack x)))
    (S : Finset (Fin q))
    (rowA : ∀ x y : Fin q → Fin 16, (∀ i ∈ S, x i = y i) → (A (enc x) ↔ A (enc y)))
    (colB : ∀ x y : Fin q → Fin 16, (∀ i ∉ S, x i = y i) → (B (enc x) ↔ B (enc y)))
    (col : ∀ x y : Fin q → Fin 16, A (enc x) → B (enc x) → A (enc y) → B (enc y) →
      (∀ i ∉ S, x i = y i) → ans (enc x) = ans (enc y)) :
    (PathHotBounds.bias (H.filter (fun D => A D ∧ B D)) (fun D => ans D = truth D))^2 *
        (2:ℝ)^(PathCutExpander.cut 1 S + PathCutExpander.cut p S) ≤
      ((H.filter (fun D => A D ∧ B D)).card : ℝ) * H.card := by
  classical
  let own := owner p
  let r := (crossings own S).card
  let I := Frozen own S
  let decode := (bankSplit p S).trans (unpack.symm.trans enc)
  have hA (i : I) (x y z : Bits r) : A (decode (i,x,y)) ↔ A (decode (i,x,z)) := by
    apply rowA
    intro b hb
    exact congrArg letter.symm (PathFlagCycles.row_fixed p S i x y z b hb)
  have hB (i : I) (x y z : Bits r) : B (decode (i,x,y)) ↔ B (decode (i,z,y)) := by
    apply colB
    intro b hb
    exact congrArg letter.symm (PathFlagCycles.col_fixed p S i x z y b hb)
  have col_eq (i : I) (x z y : Bits r)
      (h1 : A (decode (i,x,y))) (h2 : B (decode (i,x,y)))
      (h3 : A (decode (i,z,y))) (h4 : B (decode (i,z,y))) :
      ans (decode (i,x,y)) = ans (decode (i,z,y)) := by
    apply col _ _ h1 h2 h3 h4
    intro b hb
    exact congrArg letter.symm (PathFlagCycles.col_fixed p S i x z y b hb)
  have sign_eq (i : I) (x y : Bits r) :
      sign (truth (decode (i,x,y))) = (flip * frozenSign own S i) * kernel x y := by
    change sign (truth (enc (unpack.symm (bankSplit p S (i,x,y))))) = _
    rw [target, Equiv.apply_symm_apply, PathFlagCycles.factor, mul_assoc]
  have bound := block_energy_rect_col H decode A B truth ans (fun i => flip * frozenSign own S i)
    (fun i => by rw [mul_pow, flipSq, frozenSign_sq, one_mul]) sign_eq hA hB col_eq
  have hr : (crossings (owner p) S).card = PathCutExpander.cut 1 S + PathCutExpander.cut p S := count p S
  rw [← hr]
  exact bound

theorem rect_energy_row {G : Type} {q : ℕ} (p : Equiv.Perm (Fin q)) (H : Finset G)
    (enc : (Fin q → Fin 16) ≃ H) (A B : G → Prop) (ans truth : G → Bool)
    (flip : ℝ) (flipSq : flip^2 = 1)
    (target : ∀ x, sign (truth (enc x)) =
      flip * globalSign ((bankFlags p).symm (unpack x)))
    (S : Finset (Fin q))
    (rowA : ∀ x y : Fin q → Fin 16, (∀ i ∈ S, x i = y i) → (A (enc x) ↔ A (enc y)))
    (colB : ∀ x y : Fin q → Fin 16, (∀ i ∉ S, x i = y i) → (B (enc x) ↔ B (enc y)))
    (row : ∀ x y : Fin q → Fin 16, A (enc x) → B (enc x) → A (enc y) → B (enc y) →
      (∀ i ∈ S, x i = y i) → ans (enc x) = ans (enc y)) :
    (PathHotBounds.bias (H.filter (fun D => A D ∧ B D)) (fun D => ans D = truth D))^2 *
        (2:ℝ)^(PathCutExpander.cut 1 S + PathCutExpander.cut p S) ≤
      ((H.filter (fun D => A D ∧ B D)).card : ℝ) * H.card := by
  classical
  let own := owner p
  let r := (crossings own S).card
  let I := Frozen own S
  let decode := (bankSplit p S).trans (unpack.symm.trans enc)
  have hA (i : I) (x y z : Bits r) : A (decode (i,x,y)) ↔ A (decode (i,x,z)) := by
    apply rowA
    intro b hb
    exact congrArg letter.symm (PathFlagCycles.row_fixed p S i x y z b hb)
  have hB (i : I) (x y z : Bits r) : B (decode (i,x,y)) ↔ B (decode (i,z,y)) := by
    apply colB
    intro b hb
    exact congrArg letter.symm (PathFlagCycles.col_fixed p S i x z y b hb)
  have row_eq (i : I) (x z y : Bits r)
      (h1 : A (decode (i,x,y))) (h2 : B (decode (i,x,y)))
      (h3 : A (decode (i,x,z))) (h4 : B (decode (i,x,z))) :
      ans (decode (i,x,y)) = ans (decode (i,x,z)) := by
    apply row _ _ h1 h2 h3 h4
    intro b hb
    exact congrArg letter.symm (PathFlagCycles.row_fixed p S i x y z b hb)
  have sign_eq (i : I) (x y : Bits r) :
      sign (truth (decode (i,x,y))) = (flip * frozenSign own S i) * kernel x y := by
    change sign (truth (enc (unpack.symm (bankSplit p S (i,x,y))))) = _
    rw [target, Equiv.apply_symm_apply, PathFlagCycles.factor, mul_assoc]
  have bound := block_energy_rect_row H decode A B truth ans (fun i => flip * frozenSign own S i)
    (fun i => by rw [mul_pow, flipSq, frozenSign_sq, one_mul]) sign_eq hA hB row_eq
  have hr : (crossings (owner p) S).card = PathCutExpander.cut 1 S + PathCutExpander.cut p S := count p S
  rw [← hr]
  exact bound

end
end PathRectEnergy3120

namespace PathWidthUpper3120

open PathHotWalsh PathFlagCycles PathFlagSplit PathProgramEnergy3131 PathCutExpander
open scoped BigOperators Classical
noncomputable section

theorem foldl_finRange {α : Type*} (q : ℕ) (f : α → Fin q → α) (z0 : α)
    (st : ℕ → α) (h0 : st 0 = z0) (hs : ∀ i : Fin q, st (i.val + 1) = f (st i.val) i) :
    (List.finRange q).foldl f z0 = st q := by
  have take_eq : ∀ m ≤ q, ((List.finRange q).take m).foldl f z0 = st m := by
    intro m hm
    induction m with
    | zero => simpa using h0.symm
    | succ m ih =>
      have hm' : m < q := hm
      have htake : (List.finRange q).take (m + 1) =
          (List.finRange q).take m ++ [⟨m, hm'⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hm')]
        simp
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      exact (hs ⟨m, hm'⟩).symm
  have htake : (List.finRange q).take q = List.finRange q := by simp
  simpa [htake] using take_eq q le_rfl

theorem finRotate_ne {q : ℕ} (hq : 2 ≤ q) (i : Fin q) : finRotate q i ≠ i := by
  rcases q with _ | _ | n
  · omega
  · omega
  · intro h
    by_cases hi : i.val < n + 1
    · have hval := congrArg Fin.val ((finRotate_of_lt hi).symm.trans h)
      dsimp at hval
      omega
    · have ilast : i = Fin.last (n + 1) := Fin.ext (by
        have hlt := i.isLt
        rw [Fin.val_last]
        omega)
      subst ilast
      rw [finRotate_last] at h
      have hval := congrArg Fin.val h
      simp at hval

private theorem interval_coloring {α : Type*} [Fintype α] [DecidableEq α]
    (lo hi : α → ℕ) (K : ℕ) (hK : 0 < K)
    (hlh : ∀ a, lo a < hi a)
    (hcov : ∀ j, (Finset.univ.filter (fun a : α => lo a < j ∧ j ≤ hi a)).card ≤ K)
    (L : List α) (hnod : L.Nodup) (hpw : L.Pairwise (fun a b => lo b ≤ lo a)) :
    ∃ tr : α → Fin K, ∀ a ∈ L, ∀ b ∈ L, a ≠ b → max (lo a) (lo b) < min (hi a) (hi b) →
      tr a ≠ tr b := by
  induction L with
  | nil => exact ⟨fun _ => ⟨0, hK⟩, fun _ ha => by cases ha⟩
  | cons a rest ih =>
    rw [List.nodup_cons] at hnod
    rw [List.pairwise_cons] at hpw
    obtain ⟨tr, htr⟩ := ih hnod.2 hpw.2
    let conf := rest.toFinset.filter (fun b => lo a < hi b)
    have hsub : insert a conf ⊆ Finset.univ.filter (fun x => lo x < lo a + 1 ∧ lo a + 1 ≤ hi x) := by
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hxb
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := hlh x; omega⟩
      · have hx' := Finset.mem_filter.mp hxb
        have hxmem : x ∈ rest := List.mem_toFinset.mp hx'.1
        have hle := hpw.1 x hxmem
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have ha_not : a ∉ conf := fun hc => hnod.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hc).1)
    have hcard : (conf.image tr).card < K := by
      have h1 : (insert a conf).card ≤ K := (Finset.card_le_card hsub).trans (hcov (lo a + 1))
      rw [Finset.card_insert_of_notMem ha_not] at h1
      exact (Finset.card_image_le).trans_lt (by omega)
    have hne : (Finset.univ \ conf.image tr).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsubU : (Finset.univ : Finset (Fin K)) ⊆ conf.image tr := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle := Finset.card_le_card hsubU
      rw [Finset.card_univ, Fintype.card_fin] at hle
      omega
    obtain ⟨c, hc⟩ := hne
    have hc_not : c ∉ conf.image tr := (Finset.mem_sdiff.mp hc).2
    refine ⟨fun x => if x = a then c else tr x, ?_⟩
    intro x hx y hy hxy hov
    rw [List.mem_cons] at hx hy
    rcases hx with hxa | hx <;> rcases hy with hyb | hy
    · exact absurd (hxa.trans hyb.symm) hxy
    · subst x
      have hy' : y ∈ conf := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hy, by omega⟩
      have hne_c : tr y ≠ c := fun eq => hc_not (Finset.mem_image.mpr ⟨y, hy', eq⟩)
      simp [hxy.symm, hne_c.symm]
    · subst y
      have hx' : x ∈ conf := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx, by omega⟩
      have hne_c : tr x ≠ c := fun eq => hc_not (Finset.mem_image.mpr ⟨x, hx', eq⟩)
      simp [hxy, hne_c]
    · have hx_na : x ≠ a := fun eq => hnod.1 (eq ▸ hx)
      have hy_na : y ≠ a := fun eq => hnod.1 (eq ▸ hy)
      simp only [hx_na, hy_na, ↓reduceIte]
      exact htr x hx y hy hxy hov

def xorAcc {q : ℕ} (acc : Bool) (S : Finset (Arc q)) (f : Arc q → Bool) : Bool :=
  Bool.xor acc (decide ((S.filter (fun a => f a = true)).card % 2 = 1))

private theorem mod2_xor (n m : ℕ) :
    ((n + m) % 2 = 1) ↔ ((n % 2 = 1) ≠ (m % 2 = 1)) := by
  by_cases hn : n % 2 = 1 <;> by_cases hm : m % 2 = 1 <;> simp [hn, hm] <;> omega

private theorem xorAcc_empty {q : ℕ} (acc : Bool) (f : Arc q → Bool) : xorAcc acc ∅ f = acc := by
  simp [xorAcc]

private theorem xorAcc_union {q : ℕ} (acc : Bool) (A B : Finset (Arc q)) (f : Arc q → Bool)
    (hd : Disjoint A B) : xorAcc (xorAcc acc A f) B f = xorAcc acc (A ∪ B) f := by
  unfold xorAcc
  have hf : (A ∪ B).filter (fun a => f a = true) =
      A.filter (fun a => f a = true) ∪ B.filter (fun a => f a = true) :=
    Finset.filter_union _ _ _
  have hdf : Disjoint (A.filter (fun a => f a = true)) (B.filter (fun a => f a = true)) :=
    hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [hf, Finset.card_union_of_disjoint hdf]
  set n := (A.filter (fun a => f a = true)).card
  set m := (B.filter (fun a => f a = true)).card
  have hdec : decide ((n + m) % 2 = 1) = Bool.xor (decide (n % 2 = 1)) (decide (m % 2 = 1)) := by
    apply Bool.eq_iff_iff.mpr
    by_cases hn : n % 2 = 1 <;> by_cases hm : m % 2 = 1 <;> simp [hn, hm] <;> omega
  rw [hdec]
  cases acc <;> cases decide (n % 2 = 1) <;> cases decide (m % 2 = 1) <;> rfl

private theorem sign_xorAcc_univ {q : ℕ} (z : Arc q → Bool → Bool) :
    PathHotEvent.sign (xorAcc false Finset.univ (fun a => z a false && z a true)) =
      -globalSign z := by
  let f := fun a : Arc q => z a false && z a true
  have hg : globalSign z = (-1 : ℝ) ^ (Finset.univ.filter (fun a : Arc q => f a = true)).card := by
    unfold globalSign
    have hpair : ∀ u v : Bool,
        bitSign u v = (-1 : ℝ) ^ (if (u && v) = true then 1 else 0) := by
      intro u v
      cases u <;> cases v <;> norm_num [bitSign]
    have hterm (a : Arc q) : bitSign (z a false) (z a true) = (-1 : ℝ) ^ (if f a = true then 1 else 0) :=
      hpair (z a false) (z a true)
    calc
      (∏ a : Arc q, bitSign (z a false) (z a true))
          = ∏ a : Arc q, (-1 : ℝ) ^ (if f a = true then 1 else 0) :=
        Finset.prod_congr rfl (fun a _ => hterm a)
      _ = (-1 : ℝ) ^ (∑ a : Arc q, if f a = true then 1 else 0) := by
        rw [← Finset.prod_pow_eq_pow_sum]
      _ = (-1 : ℝ) ^ (Finset.univ.filter (fun a : Arc q => f a = true)).card := by
        rw [Finset.card_filter]
  rw [hg]
  unfold xorAcc
  simp only [Bool.false_xor]
  set k := (Finset.univ.filter (fun a : Arc q => f a = true)).card
  by_cases hk : k % 2 = 1
  · simp only [hk, decide_true, PathHotEvent.sign]
    have hpow : (-1 : ℝ) ^ k = -1 := by
      have : k = 2 * (k / 2) + 1 := by omega
      rw [this, pow_add, pow_mul]
      norm_num
    rw [hpow]; norm_num
  · simp only [hk, decide_false, PathHotEvent.sign]
    have hpow : (-1 : ℝ) ^ k = 1 := by
      have : k = 2 * (k / 2) := by omega
      rw [this, pow_mul]
      norm_num
    rw [hpow]; norm_num

set_option maxHeartbeats 800000 in
theorem upper_bound {G Mask : Type} {q : ℕ} (hq : 2 ≤ q)
    (π σ : Equiv.Perm (Fin q))
    (H : Finset G) (enc : (Fin q → Fin 16) ≃ H)
    (mask : Fin q → G → Mask) (symbols : Fin q → Fin 16 → Mask)
    (injective : ∀ b, Function.Injective (symbols b))
    (realized : ∀ x b, mask b (enc x) = symbols b (x b))
    (good : G → Prop)
    (target : ∀ x, PathHotEvent.sign (decide (good (enc x))) =
      -globalSign ((bankFlags π).symm (unpack x)))
    (T w : ℕ) (hT : 0 < T) (hw : 0 < w)
    (width : ℕ) (hwidth_pos : 0 < width)
    (hwidth_eq : ∀ j ≤ q,
      let S := Finset.univ.filter (fun b : Fin q => (σ.symm b).val < j)
      cut 1 S + cut π S ≤ width)
    (hle : width ≤ T * w)
    (truth : Fin 1 → G → Bool) (htruth : ∀ u D, truth u D = true ↔ good D) :
    ∃ (init : Fin 1 → Fin (2^(w+1)))
      (step : Fin 1 → ℕ → Fin q → Fin (2^(w+1)) → Mask → Fin (2^(w+1)))
      (read : Fin 1 → Fin (2^(w+1)) → Bool),
      ∀ u, ∀ D ∈ H, truth u D = read u
        ((List.range T).foldl (fun z k => (List.finRange q).foldl
          (fun y i => step u k i y (mask (σ i) D)) z) (init u)) := by
  classical
  let rank0 (a : Arc q) : ℕ := (σ.symm (owner π a false)).val
  let rank1 (a : Arc q) : ℕ := (σ.symm (owner π a true)).val
  have hne_owner (a : Arc q) : owner π a false ≠ owner π a true := by
    intro h
    have h1 : (order π a.1) a.2 = (order π a.1) (finRotate q a.2) := h
    exact (finRotate_ne hq a.2) ((order π a.1).injective h1).symm
  have hne_rank (a : Arc q) : rank0 a ≠ rank1 a := by
    intro h
    exact hne_owner a (σ.symm.injective (Fin.ext h))
  let lo (a : Arc q) : ℕ := min (rank0 a) (rank1 a)
  let hi (a : Arc q) : ℕ := max (rank0 a) (rank1 a)
  have hlh (a : Arc q) : lo a < hi a := by
    have := hne_rank a
    dsimp [lo, hi]
    omega
  have hhi_lt (a : Arc q) : hi a < q := by
    dsimp [hi, rank0, rank1]
    exact max_lt (σ.symm _).isLt (σ.symm _).isLt
  have hcov (j : ℕ) : (Finset.univ.filter (fun a : Arc q => lo a < j ∧ j ≤ hi a)).card ≤ width := by
    by_cases hj : j ≤ q
    · let S := Finset.univ.filter (fun b : Fin q => (σ.symm b).val < j)
      have hsub : Finset.univ.filter (fun a : Arc q => lo a < j ∧ j ≤ hi a) = crossings (owner π) S := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, crossings, S, lo, hi, rank0, rank1]
        omega
      rw [hsub, count]
      exact hwidth_eq j hj
    · have hemp : Finset.univ.filter (fun a : Arc q => lo a < j ∧ j ≤ hi a) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        have hmem := (Finset.mem_filter.mp ha).2.2
        have := hhi_lt a
        omega
      rw [hemp, Finset.card_empty]
      omega
  let ordered : List (Arc q) :=
    ((List.range q).reverse).flatMap (fun t => (Finset.univ.filter (fun a : Arc q => lo a = t)).toList)
  have hmem_ord (a : Arc q) : a ∈ ordered := by
    rw [List.mem_flatMap]
    refine ⟨lo a, List.mem_reverse.mpr (List.mem_range.mpr ((hlh a).trans (hhi_lt a))), ?_⟩
    exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  have hnod_ord : ordered.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun t _ => Finset.nodup_toList _, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi_len hj_len hij a ha hb
    have h1 := Finset.mem_filter.mp (Finset.mem_toList.mp ha)
    have h2 := Finset.mem_filter.mp (Finset.mem_toList.mp hb)
    have hnodR : ((List.range q).reverse).Nodup := List.nodup_reverse.mpr List.nodup_range
    have hne : ((List.range q).reverse)[i] ≠ ((List.range q).reverse)[j] :=
      hnodR.getElem_inj_iff.ne.mpr (by omega)
    exact hne (h1.2.symm.trans h2.2)
  have hpw_ord : ordered.Pairwise (fun a b => lo b ≤ lo a) := by
    rw [List.pairwise_flatMap]
    refine ⟨fun t _ => ?_, ?_⟩
    · rw [List.pairwise_iff_getElem]
      intro i j hi_len hj_len _
      have h1 := (Finset.mem_filter.mp (Finset.mem_toList.mp (List.getElem_mem hi_len))).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_toList.mp (List.getElem_mem hj_len))).2
      omega
    · have hpwR : ((List.range q).reverse).Pairwise (fun t1 t2 => t2 ≤ t1) := by
        rw [List.pairwise_reverse]
        exact List.pairwise_lt_range.imp (fun h => h.le)
      refine hpwR.imp ?_
      intro t1 t2 hle a ha b hb
      have h1 := (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_toList.mp hb)).2
      omega
  obtain ⟨tr, htr⟩ := interval_coloring lo hi width hwidth_pos hlh hcov ordered hnod_ord hpw_ord
  have htr_disj : ∀ a b : Arc q, a ≠ b → tr a = tr b → hi a ≤ lo b ∨ hi b ≤ lo a := by
    intro a b hab heq
    by_contra hnot
    have h1 : lo a < hi b := by omega
    have h2 : lo b < hi a := by omega
    have hov : max (lo a) (lo b) < min (hi a) (hi b) := lt_min (max_lt (hlh a) h2) (max_lt h1 (hlh b))
    exact htr a (hmem_ord a) b (hmem_ord b) hab hov heq
  let passOf (a : Arc q) : ℕ := (tr a).val / w
  let slotOf (a : Arc q) : Fin w := ⟨(tr a).val % w, Nat.mod_lt _ hw⟩
  have passOf_lt (a : Arc q) : passOf a < T := by
    have h1 : (tr a).val < width := (tr a).isLt
    have h2 : (tr a).val < T * w := lt_of_lt_of_le h1 hle
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h2)
  have same_slot_disj (a b : Arc q) (hab : a ≠ b) (hp : passOf a = passOf b)
      (hs : slotOf a = slotOf b) : hi a ≤ lo b ∨ hi b ≤ lo a := by
    apply htr_disj a b hab
    apply Fin.ext
    have hsval : (tr a).val % w = (tr b).val % w := congrArg Fin.val hs
    have hq_eq : w * ((tr a).val / w) = w * ((tr b).val / w) := congrArg (w * ·) hp
    have ha := Nat.div_add_mod (tr a).val w
    have hb := Nat.div_add_mod (tr b).val w
    omega
  let hiSide (a : Arc q) : Bool := decide (rank1 a = hi a)
  let loSide (a : Arc q) : Bool := !(hiSide a)
  have owner_hi (a : Arc q) : owner π a (hiSide a) = σ ⟨hi a, hhi_lt a⟩ := by
    apply σ.symm.injective
    rw [Equiv.symm_apply_apply]
    apply Fin.ext
    by_cases h : rank1 a = hi a
    · have hside : hiSide a = true := by simp [hiSide, h]
      rw [hside]
      exact h
    · have hside : hiSide a = false := by simp [hiSide, h]
      rw [hside]
      change rank0 a = hi a
      dsimp [hi] at *
      omega
  have owner_lo (a : Arc q) : owner π a (loSide a) = σ ⟨lo a, (hlh a).trans (hhi_lt a)⟩ := by
    apply σ.symm.injective
    rw [Equiv.symm_apply_apply]
    apply Fin.ext
    have hne := hne_rank a
    by_cases h : rank1 a = hi a
    · have hside : loSide a = false := by simp [loSide, hiSide, h]
      rw [hside]
      change rank0 a = lo a
      dsimp [lo, hi] at *
      omega
    · have hside : loSide a = true := by simp [loSide, hiSide, h]
      rw [hside]
      change rank1 a = lo a
      dsimp [lo, hi] at *
      omega
  have prod_sides (z : Arc q → Bool → Bool) (a : Arc q) :
      (z a (loSide a) && z a (hiSide a)) = (z a false && z a true) := by
    dsimp [loSide]
    cases hiSide a <;> simp [Bool.and_comm]
  let stEquiv : (Bool × (Fin w → Bool)) ≃ Fin (2^(w+1)) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_prod, pow_succ, Nat.mul_comm])
  let decode (b : Fin q) := Function.invFun (symbols b)
  let readFlag (b : Fin q) (M : Mask) (a : Arc q) (side : Bool) : Bool :=
    letter (decode b M) a.1 side
  let stepState (k : ℕ) (i : Fin q) (st : Bool × (Fin w → Bool)) (M : Mask) : Bool × (Fin w → Bool) :=
    let ending := Finset.univ.filter (fun a : Arc q => passOf a = k ∧ hi a = i.val)
    let acc' := xorAcc st.1 ending (fun a => st.2 (slotOf a) && readFlag (σ i) M a (hiSide a))
    let buf' (s : Fin w) : Bool :=
      if h : ∃ a : Arc q, passOf a = k ∧ slotOf a = s ∧ lo a = i.val then
        readFlag (σ i) M h.choose (loSide h.choose)
      else st.2 s
    (acc', buf')
  refine ⟨fun _ => stEquiv (false, fun _ => false),
    fun _ k i y M => stEquiv (stepState k i (stEquiv.symm y) M),
    fun _ y => (stEquiv.symm y).1, ?_⟩
  intro u D hD
  obtain ⟨x, hx⟩ := enc.surjective ⟨D, hD⟩
  have hxD : (enc x).val = D := congrArg Subtype.val hx
  subst D
  let z : Arc q → Bool → Bool := (bankFlags π).symm (unpack x)
  have atMask (b : Fin q) : decode b (mask b (enc x)) = x b := by
    rw [realized]
    exact Function.leftInverse_invFun (injective b) _
  have atFlag (a : Arc q) (side : Bool) :
      readFlag (owner π a side) (mask (owner π a side) (enc x)) a side = z a side := by
    dsimp [readFlag]
    rw [atMask]
    rfl
  let f (a : Arc q) : Bool := z a false && z a true
  have outerInv (k : ℕ) (hk : k ≤ T) :
      ∃ buf : Fin w → Bool,
        ((List.range k).foldl (fun z' k' => (List.finRange q).foldl
          (fun y i => stEquiv (stepState k' i (stEquiv.symm y) (mask (σ i) (enc x)))) z')
          (stEquiv (false, fun _ => false))) =
        stEquiv (xorAcc false (Finset.univ.filter (fun a : Arc q => passOf a < k)) f, buf) := by
    induction k with
    | zero =>
      refine ⟨fun _ => false, ?_⟩
      simp [xorAcc]
    | succ k ih =>
      obtain ⟨buf0, hbuf0⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hbuf0]
      let acc0 := xorAcc false (Finset.univ.filter (fun a : Arc q => passOf a < k)) f
      have innerInv (m : ℕ) (hm : m ≤ q) :
          ∃ buf : Fin w → Bool,
            (∀ a : Arc q, passOf a = k → lo a < m → m ≤ hi a → buf (slotOf a) = z a (loSide a)) ∧
            ((List.finRange q).take m).foldl
              (fun y i => stEquiv (stepState k i (stEquiv.symm y) (mask (σ i) (enc x))))
              (stEquiv (acc0, buf0)) =
            stEquiv (xorAcc acc0 (Finset.univ.filter (fun a : Arc q => passOf a = k ∧ hi a < m)) f, buf) := by
        induction m with
        | zero =>
          refine ⟨buf0, fun a _ h1 _ => by omega, ?_⟩
          simp [xorAcc]
        | succ m ihm =>
          obtain ⟨bufm, hbufm, hfoldm⟩ := ihm (by omega)
          have hm_lt : m < q := hm
          have htake : (List.finRange q).take (m + 1) =
              (List.finRange q).take m ++ [⟨m, hm_lt⟩] := by
            rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hm_lt)]
            simp
          rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, hfoldm, Equiv.symm_apply_apply]
          let i : Fin q := ⟨m, hm_lt⟩
          let ending := Finset.univ.filter (fun a : Arc q => passOf a = k ∧ hi a = m)
          let prev := Finset.univ.filter (fun a : Arc q => passOf a = k ∧ hi a < m)
          have hacc_step :
              (stepState k i (xorAcc acc0 prev f, bufm) (mask (σ i) (enc x))).1 =
                xorAcc acc0 (Finset.univ.filter (fun a : Arc q => passOf a = k ∧ hi a < m + 1)) f := by
            dsimp [stepState]
            have hdisj : Disjoint prev ending := by
              rw [Finset.disjoint_left]
              intro a ha hb
              have h1 := (Finset.mem_filter.mp ha).2.2
              have h2 := (Finset.mem_filter.mp hb).2.2
              omega
            have hun : prev ∪ ending = Finset.univ.filter (fun a : Arc q => passOf a = k ∧ hi a < m + 1) := by
              ext a
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, prev, ending]
              omega
            have heq_f : xorAcc (xorAcc acc0 prev f) ending
                  (fun a => bufm (slotOf a) && readFlag (σ i) (mask (σ i) (enc x)) a (hiSide a)) =
                xorAcc (xorAcc acc0 prev f) ending f := by
              unfold xorAcc
              have hfilt_eq :
                  ending.filter (fun a => (bufm (slotOf a) && readFlag (σ i) (mask (σ i) (enc x)) a (hiSide a)) = true) =
                  ending.filter (fun a => f a = true) := by
                apply Finset.filter_congr
                intro a ha
                have ha' := (Finset.mem_filter.mp ha).2
                have hlo_lt : lo a < m := by have := hlh a; omega
                have hbuf_eq : bufm (slotOf a) = z a (loSide a) := hbufm a ha'.1 hlo_lt (by omega)
                have hi_eq : (⟨hi a, hhi_lt a⟩ : Fin q) = i := Fin.ext ha'.2
                have hrf : readFlag (σ i) (mask (σ i) (enc x)) a (hiSide a) = z a (hiSide a) := by
                  rw [← hi_eq, ← owner_hi a]
                  exact atFlag a (hiSide a)
                rw [hbuf_eq, hrf, prod_sides]
              rw [hfilt_eq]
            rw [heq_f, xorAcc_union _ _ _ _ hdisj, hun]
          let buf' := (stepState k i (xorAcc acc0 prev f, bufm) (mask (σ i) (enc x))).2
          refine ⟨buf', ?_, ?_⟩
          · intro a hpk hlo hhi
            dsimp [buf', stepState]
            by_cases hloa : lo a = m
            · have hex : ∃ a' : Arc q, passOf a' = k ∧ slotOf a' = slotOf a ∧ lo a' = i.val :=
                ⟨a, hpk, rfl, hloa⟩
              rw [dite_eq_left hex]
              have hspec := hex.choose_spec
              have hch_lo : lo hex.choose = m := hspec.2.2
              have huniq : hex.choose = a := by
                by_contra hne
                rcases same_slot_disj hex.choose a hne (hspec.1.trans hpk.symm) hspec.2.1 with h1 | h2
                · have := hlh hex.choose; omega
                · have := hlh a; omega
              rw [huniq]
              have hlo_eq : (⟨lo a, (hlh a).trans (hhi_lt a)⟩ : Fin q) = i := Fin.ext hloa
              rw [← hlo_eq, ← owner_lo a]
              exact atFlag a (loSide a)
            · have hnex : ¬ ∃ a' : Arc q, passOf a' = k ∧ slotOf a' = slotOf a ∧ lo a' = i.val := by
                rintro ⟨a', hpk', hsl', hlo'⟩
                have hch_lo : lo a' = m := hlo'
                have hne : a' ≠ a := fun eq => hloa (eq ▸ hch_lo)
                rcases same_slot_disj a' a hne (hpk'.trans hpk.symm) hsl' with h1 | h2
                · have := hlh a'; omega
                · omega
              rw [dite_eq_right hnex]
              exact hbufm a hpk (by omega) (by omega)
          · change stEquiv (stepState k i (xorAcc acc0 prev f, bufm) (mask (σ i) (enc x))) =
              stEquiv (xorAcc acc0 (Finset.univ.filter (fun a : Arc q => passOf a = k ∧ hi a < m + 1)) f, buf')
            exact congrArg stEquiv (Prod.ext hacc_step rfl)
      obtain ⟨buf1, _, hfoldq⟩ := innerInv q le_rfl
      have htakeq : (List.finRange q).take q = List.finRange q := by simp
      rw [htakeq] at hfoldq
      rw [hfoldq]
      have hdisj : Disjoint (Finset.univ.filter (fun a : Arc q => passOf a < k))
          (Finset.univ.filter (fun a : Arc q => passOf a = k ∧ hi a < q)) := by
        rw [Finset.disjoint_left]
        intro a ha hb
        have h1 := (Finset.mem_filter.mp ha).2
        have h2 := (Finset.mem_filter.mp hb).2.1
        omega
      have hun : Finset.univ.filter (fun a : Arc q => passOf a < k) ∪
          Finset.univ.filter (fun a : Arc q => passOf a = k ∧ hi a < q) =
          Finset.univ.filter (fun a : Arc q => passOf a < k + 1) := by
        ext a
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        have := hhi_lt a
        omega
      refine ⟨buf1, ?_⟩
      congr 1
      ext
      · change xorAcc acc0 (Finset.univ.filter (fun a : Arc q => passOf a = k ∧ hi a < q)) f = _
        dsimp [acc0]
        rw [xorAcc_union _ _ _ _ hdisj, hun]
      · rfl
  obtain ⟨bufF, hfoldF⟩ := outerInv T le_rfl
  rw [hfoldF]
  dsimp only
  rw [Equiv.symm_apply_apply]
  have hall : Finset.univ.filter (fun a : Arc q => passOf a < T) = Finset.univ := by
    ext a
    simp [passOf_lt a]
  rw [hall]
  have hsign : PathHotEvent.sign (truth u (enc x)) = PathHotEvent.sign (xorAcc false Finset.univ f) := by
    have h1 : truth u (enc x) = decide (good (enc x)) := by
      apply Bool.eq_iff_iff.mpr
      exact (htruth u (enc x)).trans decide_eq_true_iff.symm
    rw [h1, target x, sign_xorAcc_univ]
  have hinj : Function.Injective PathHotEvent.sign := by
    intro a b
    cases a <;> cases b <;> norm_num [PathHotEvent.sign]
  exact hinj hsign

end
end PathWidthUpper3120

namespace PathTranscriptLower3120

open PathHotWalsh PathFlagCycles PathFlagSplit PathProgramEnergy3131 PathRectEnergy3120 PathCutExpander
open scoped BigOperators Classical
noncomputable section

def execOps {G Mask : Type} {q h : ℕ} (mask : Fin q → G → Mask)
    (ops : List (Fin q × (Fin h → Mask → Fin h))) (z : Fin h) (D : G) : Fin h :=
  ops.foldl (fun y op => op.2 y (mask op.1 D)) z

def switches {α : Type*} {q : ℕ} (S : Finset (Fin q)) : List (Fin q × α) → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => (if decide (x.1 ∈ S) = decide (y.1 ∈ S) then 0 else 1) + switches S (y :: rest)

def groupBySide {α : Type*} {q : ℕ} (S : Finset (Fin q)) :
    List (Fin q × α) → List (Bool × List (Fin q × α))
  | [] => []
  | x :: rest =>
    let b := decide (x.1 ∈ S)
    match groupBySide S rest with
    | [] => [(b, [x])]
    | (b', seg) :: tail =>
      if b = b' then (b, x :: seg) :: tail
      else (b, [x]) :: (b', seg) :: tail

private theorem groupBySide_head {α : Type*} {q : ℕ} (S : Finset (Fin q))
    (x : Fin q × α) (rest : List (Fin q × α)) :
    ∃ seg tail, groupBySide S (x :: rest) = (decide (x.1 ∈ S), seg) :: tail := by
  cases rest with
  | nil => exact ⟨[x], [], rfl⟩
  | cons y ys =>
    unfold groupBySide
    rcases groupBySide S (y :: ys) with _ | ⟨⟨b', seg⟩, tail⟩
    · exact ⟨[x], [], rfl⟩
    · by_cases h : decide (x.1 ∈ S) = b' <;> simp [h]

theorem groupBySide_length {α : Type*} {q : ℕ} (S : Finset (Fin q))
    (x : Fin q × α) (rest : List (Fin q × α)) :
    (groupBySide S (x :: rest)).length = switches S (x :: rest) + 1 := by
  induction rest generalizing x with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨seg, tail, hhead⟩ := groupBySide_head S y ys
    have hlen := ih y
    rw [hhead] at hlen
    change (match groupBySide S (y :: ys) with
      | [] => [(decide (x.1 ∈ S), [x])]
      | (b', seg) :: tail => if decide (x.1 ∈ S) = b' then (decide (x.1 ∈ S), x :: seg) :: tail
        else (decide (x.1 ∈ S), [x]) :: (b', seg) :: tail).length = _
    rw [hhead]
    by_cases h : decide (x.1 ∈ S) = decide (y.1 ∈ S)
    · simp [switches, h] at hlen ⊢; omega
    · simp [switches, h] at hlen ⊢; omega

theorem groupBySide_pure {α : Type*} {q : ℕ} (S : Finset (Fin q))
    (L : List (Fin q × α)) :
    ∀ p ∈ groupBySide S L, ∀ op ∈ p.2, decide (op.1 ∈ S) = p.1 := by
  induction L with
  | nil => intro p hp; cases hp
  | cons x rest ih =>
    unfold groupBySide
    rcases hgr : groupBySide S rest with _ | ⟨⟨b', seg⟩, tail⟩
    · intro p hp op hop
      simp only [List.mem_singleton] at hp
      subst p
      simp only [List.mem_singleton] at hop
      subst op
      rfl
    · have ih_head := ih (b', seg) (by rw [hgr]; simp)
      have ih_tail : ∀ p ∈ tail, ∀ op ∈ p.2, decide (op.1 ∈ S) = p.1 := fun p hp =>
        ih p (by rw [hgr]; exact List.mem_cons_of_mem _ hp)
      by_cases h : decide (x.1 ∈ S) = b'
      · simp only [h, ↓reduceIte]
        intro p hp op hop
        rcases List.mem_cons.mp hp with rfl | hpt
        · rcases List.mem_cons.mp hop with rfl | hops
          · exact h
          · exact ih_head op hops
        · exact ih_tail p hpt op hop
      · simp only [h, ↓reduceIte]
        intro p hp op hop
        rcases List.mem_cons.mp hp with rfl | hpt
        · simp only [List.mem_singleton] at hop
          subst op
          rfl
        · rcases List.mem_cons.mp hpt with rfl | hpt2
          · exact ih_head op hop
          · exact ih_tail p hpt2 op hop

theorem groupBySide_exec {G Mask : Type} {q h : ℕ} (mask : Fin q → G → Mask)
    (S : Finset (Fin q)) (L : List (Fin q × (Fin h → Mask → Fin h))) (z : Fin h) (D : G) :
    (groupBySide S L).foldl (fun y p => execOps mask p.2 y D) z = execOps mask L z D := by
  induction L generalizing z with
  | nil => rfl
  | cons x rest ih =>
    unfold groupBySide
    rcases hgr : groupBySide S rest with _ | ⟨⟨b', seg⟩, tail⟩
    · have hih := ih (x.2 z (mask x.1 D))
      rw [hgr] at hih
      simpa [execOps] using hih
    · have hih := ih (x.2 z (mask x.1 D))
      rw [hgr] at hih
      by_cases h : decide (x.1 ∈ S) = b'
      · simp only [h, ↓reduceIte, List.foldl_cons]
        change List.foldl (fun y p => execOps mask p.2 y D)
          (execOps mask (x :: seg) z D) tail = _
        have hstep : execOps mask (x :: seg) z D = execOps mask seg (x.2 z (mask x.1 D)) D := rfl
        rw [hstep]
        simpa [execOps] using hih
      · simp only [h, ↓reduceIte, List.foldl_cons]
        change List.foldl (fun y p => execOps mask p.2 y D)
          (execOps mask seg (x.2 z (mask x.1 D)) D) tail = _
        simpa [execOps] using hih

private theorem execOps_agree {G H' Mask : Type} {q h : ℕ} (mask : Fin q → G → Mask)
    (enc : (Fin q → Fin 16) ≃ H') (coeH : H' → G) (symbols : Fin q → Fin 16 → Mask)
    (realized : ∀ x b, mask b (coeH (enc x)) = symbols b (x b))
    (S : Finset (Fin q)) (b : Bool)
    (seg : List (Fin q × (Fin h → Mask → Fin h)))
    (hpure : ∀ op ∈ seg, decide (op.1 ∈ S) = b)
    (x y : Fin q → Fin 16) (hxy : ∀ i : Fin q, decide (i ∈ S) = b → x i = y i) (z : Fin h) :
    execOps mask seg z (coeH (enc x)) = execOps mask seg z (coeH (enc y)) := by
  induction seg generalizing z with
  | nil => rfl
  | cons op rest ih =>
    have hop : decide (op.1 ∈ S) = b := hpure op (List.mem_cons_self)
    have hmask : mask op.1 (coeH (enc x)) = mask op.1 (coeH (enc y)) := by
      rw [realized, realized, hxy op.1 hop]
    change execOps mask rest (op.2 z (mask op.1 (coeH (enc x)))) (coeH (enc x)) =
      execOps mask rest (op.2 z (mask op.1 (coeH (enc y)))) (coeH (enc y))
    rw [hmask]
    exact ih (fun o ho => hpure o (List.mem_cons_of_mem _ ho)) (op.2 z (mask op.1 (coeH (enc y))))

theorem foldl_flatMap {α β γ : Type*} (f : γ → α → γ) (g : β → List α) (L : List β) (z : γ) :
    L.foldl (fun y b => (g b).foldl f y) z = (L.flatMap g).foldl f z := by
  induction L generalizing z with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons, List.flatMap_cons, List.foldl_append]
    exact ih _

theorem switches_map_eq {α β : Type*} {q : ℕ} (S : Finset (Fin q)) (f : α → β)
    (L : List (Fin q × α)) :
    switches S (L.map (fun p => (p.1, f p.2))) = switches S L := by
  induction L with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons y ys =>
      simp only [List.map_cons, switches] at ih ⊢
      rw [ih]

theorem switches_append_le {α : Type*} {q : ℕ} (S : Finset (Fin q)) (A B : List (Fin q × α)) :
    switches S (A ++ B) ≤ switches S A + 1 + switches S B := by
  induction A with
  | nil => simp [switches]
  | cons x rest ih =>
    cases rest with
    | nil =>
      cases B with
      | nil => simp [switches]
      | cons y ys =>
        have hsub : switches S ([x] ++ y :: ys) =
            (if decide (x.1 ∈ S) = decide (y.1 ∈ S) then 0 else 1) + switches S (y :: ys) := rfl
        have h1 : switches S [x] = 0 := rfl
        rw [hsub, h1]
        split_ifs <;> omega
    | cons y ys =>
      simp only [List.cons_append, switches] at ih ⊢
      omega

theorem switches_range_const {α : Type*} {q : ℕ} (S : Finset (Fin q)) (T : ℕ) (hT : 0 < T)
    (xs : List (Fin q × α)) :
    switches S ((List.range T).flatMap (fun _ => xs)) ≤ T * switches S xs + (T - 1) := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ T hT ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have h1 := switches_append_le S ((List.range T).flatMap (fun _ => xs)) xs
    calc
      switches S ((List.range T).flatMap (fun _ => xs) ++ xs)
          ≤ switches S ((List.range T).flatMap (fun _ => xs)) + 1 + switches S xs := h1
      _ ≤ (T * switches S xs + (T - 1)) + 1 + switches S xs := by omega
      _ = (T + 1) * switches S xs + ((T + 1) - 1) := by
        rw [Nat.add_mul, Nat.one_mul]; omega

private theorem switches_none {q : ℕ} (S : Finset (Fin q)) :
    ∀ L : List (Fin q × Unit), (∀ z ∈ L, z.1 ∉ S) → switches S L = 0 := by
  intro L hL
  induction L with
  | nil => rfl
  | cons a as iha =>
    cases as with
    | nil => rfl
    | cons b bs =>
      have ha : a.1 ∉ S := hL a (by simp)
      have hb : b.1 ∉ S := hL b (by simp)
      have htail : switches S (b :: bs) = 0 := iha (fun z hz => hL z (by simp [hz]))
      simp [switches, ha, hb, htail]

theorem switches_antitone {q : ℕ} (S : Finset (Fin q)) (L : List (Fin q × Unit))
    (hpw : L.Pairwise (fun a b => b.1 ∈ S → a.1 ∈ S)) :
    switches S L ≤ 1 := by
  induction L with
  | nil => simp [switches]
  | cons x rest ih =>
    cases rest with
    | nil => simp [switches]
    | cons y ys =>
      rw [List.pairwise_cons] at hpw
      have hx_or : x.1 ∈ S ∨ x.1 ∉ S := em _
      rcases hx_or with hx | hx
      · have hy_or : y.1 ∈ S ∨ y.1 ∉ S := em _
        rcases hy_or with hy | hy
        · have hsub : switches S (y :: ys) ≤ 1 := ih hpw.2
          simp [switches, hx, hy, hsub]
        · have hall : ∀ z ∈ (y :: ys), z.1 ∉ S := by
            intro z hz hzS
            rcases List.mem_cons.mp hz with rfl | hzs
            · exact hy hzS
            · exact hy ((List.pairwise_cons.mp hpw.2).1 z hzs hzS)
          have hz0 : switches S (y :: ys) = 0 := switches_none S (y :: ys) hall
          simp [switches, hx, hy, hz0]
      · have hall : ∀ z ∈ (y :: ys), z.1 ∉ S := fun z hz hzS => hx (hpw.1 z hz hzS)
        have hy : y.1 ∉ S := hall y (by simp)
        have hz0 : switches S (y :: ys) = 0 := switches_none S (y :: ys) hall
        simp [switches, hx, hy, hz0]

theorem switches_perm_sum {q : ℕ} (hq : 0 < q) (S : Finset (Fin q)) (τ : Equiv.Perm (Fin q)) :
    switches S ((List.finRange q).map (fun i => (τ i, ()))) ≤
      ∑ i : Fin q, if i.val + 1 < q then
        (if ¬ (τ i ∈ S ↔ τ (finRotate q i) ∈ S) then 1 else 0) else 0 := by
  have step_aux : ∀ (m : ℕ) (hm : m ≤ q) (hm0 : 0 < m),
      switches S (((List.finRange q).take m).map (fun i => (τ i, ()))) ≤
        ∑ i : Fin q, if i.val + 1 < m then
          (if ¬ (τ i ∈ S ↔ τ (finRotate q i) ∈ S) then 1 else 0) else 0 := by
    intro m hm hm0
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        have hlen : (((List.finRange q).take 1).map (fun i => (τ i, ()))).length ≤ 1 := by
          simp
        rcases hL : ((List.finRange q).take 1).map (fun i => (τ i, ())) with _ | ⟨a, as⟩
        · simp [switches]
        · have has : as = [] := by
            rw [hL] at hlen
            simp at hlen
            exact hlen
          subst as
          simp [switches]
      | succ m =>
        have ih' := ih (by omega) (by omega)
        have htake1 : (List.finRange q).take (m + 1) =
            (List.finRange q).take m ++ [⟨m, by omega⟩] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using (by omega : m < q))]
          simp
        have htake2 : (List.finRange q).take (m + 2) =
            (List.finRange q).take m ++ [⟨m, by omega⟩, ⟨m + 1, hm⟩] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using (by omega : m + 1 < q))]
          simp [htake1]
        have hsw_step : ∀ (L : List (Fin q × Unit)) (a b : Fin q × Unit),
            switches S (L ++ [a, b]) = switches S (L ++ [a]) +
              (if decide (a.1 ∈ S) = decide (b.1 ∈ S) then 0 else 1) := by
          intro L a b
          induction L with
          | nil => simp [switches]
          | cons z zs ihz =>
            cases zs with
            | nil => simp [switches]
            | cons w ws =>
              simp only [List.cons_append, switches] at ihz ⊢
              rw [ihz]; omega
        rw [htake2, List.map_append, List.map_cons, List.map_cons, List.map_nil, hsw_step]
        have hmap1 : (((List.finRange q).take m).map (fun i => (τ i, ()))) ++ [(τ ⟨m, by omega⟩, ())] =
            ((List.finRange q).take (m + 1)).map (fun i => (τ i, ())) := by
          rw [htake1, List.map_append]
          rfl
        rw [hmap1]
        have hrot : finRotate q ⟨m, by omega⟩ = ⟨m + 1, hm⟩ := by
          obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
          exact finRotate_of_lt (by omega : m < n)
        have hterm : (if decide (τ ⟨m, by omega⟩ ∈ S) = decide (τ ⟨m + 1, hm⟩ ∈ S) then 0 else 1) =
            (if ¬ (τ ⟨m, by omega⟩ ∈ S ↔ τ (finRotate q ⟨m, by omega⟩) ∈ S) then 1 else 0) := by
          rw [hrot]
          by_cases h1 : τ ⟨m, by omega⟩ ∈ S <;> by_cases h2 : τ ⟨m + 1, hm⟩ ∈ S <;> simp [h1, h2]
        let g : Fin q → ℕ := fun i => if ¬ (τ i ∈ S ↔ τ (finRotate q i) ∈ S) then 1 else 0
        have hsum_diff :
            (∑ i : Fin q, if i.val + 1 < m + 1 then g i else 0) + g ⟨m, by omega⟩ =
            ∑ i : Fin q, if i.val + 1 < m + 2 then g i else 0 := by
          have hpt (i : Fin q) :
              (if i.val + 1 < m + 2 then g i else 0) =
              (if i.val + 1 < m + 1 then g i else 0) + (if i = ⟨m, by omega⟩ then g ⟨m, by omega⟩ else 0) := by
            by_cases h1 : i.val + 1 < m + 1
            · have hne : i ≠ ⟨m, by omega⟩ := fun eq => by have := congrArg Fin.val eq; dsimp at this; omega
              have h2 : i.val + 1 < m + 2 := by omega
              simp [h1, h2, hne]
            · by_cases h2 : i.val = m
              · have heq : i = ⟨m, by omega⟩ := Fin.ext h2
                rw [heq]
                simp
              · have h3 : ¬ (i.val + 1 < m + 2) := by omega
                have hne : i ≠ ⟨m, by omega⟩ := fun eq => h2 (congrArg Fin.val eq)
                simp [h1, h3, hne]
          simp_rw [hpt, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        change switches S (((List.finRange q).take (m + 1)).map (fun i => (τ i, ()))) +
          (if decide (τ ⟨m, by omega⟩ ∈ S) = decide (τ ⟨m + 1, hm⟩ ∈ S) then 0 else 1) ≤
          ∑ i : Fin q, if i.val + 1 < m + 2 then g i else 0
        rw [hterm]
        calc
          switches S (((List.finRange q).take (m + 1)).map (fun i => (τ i, ()))) + g ⟨m, by omega⟩
              ≤ (∑ i : Fin q, if i.val + 1 < m + 1 then g i else 0) + g ⟨m, by omega⟩ :=
            Nat.add_le_add_right ih' _
          _ = ∑ i : Fin q, if i.val + 1 < m + 2 then g i else 0 := hsum_diff
  have ht : (List.finRange q).take q = List.finRange q := by simp
  have res := step_aux q le_rfl hq
  rwa [ht] at res

private def prevStateOf {h : ℕ} (z0 : Fin h) (len : ℕ) (tr : Fin len → Fin h) (k : Fin len) : Fin h :=
  if hk : k.val = 0 then z0 else tr ⟨k.val - 1, by omega⟩

private def endStateOf {h : ℕ} (z0 : Fin h) (len : ℕ) (tr : Fin len → Fin h) : Fin h :=
  if h0 : len = 0 then z0 else tr ⟨len - 1, by omega⟩

private def trOfSegs {G Mask : Type} {q h : ℕ} (mask : Fin q → G → Mask)
    (prefixSegs : List (Bool × List (Fin q × (Fin h → Mask → Fin h))))
    (z0 : Fin h) (D : G) : Fin prefixSegs.length → Fin h := fun k =>
  (prefixSegs.take (k.val + 1)).foldl (fun y p => execOps mask p.2 y D) z0

private def sidePred {G Mask : Type} {q h : ℕ} (mask : Fin q → G → Mask)
    (prefixSegs : List (Bool × List (Fin q × (Fin h → Mask → Fin h))))
    (z0 : Fin h) (side : Bool) (tr : Fin prefixSegs.length → Fin h) (D : G) : Prop :=
  ∀ k : Fin prefixSegs.length, prefixSegs[k].1 = side →
    execOps mask prefixSegs[k].2 (prevStateOf z0 prefixSegs.length tr k) D = tr k

private theorem trOfSegs_prev {G Mask : Type} {q h : ℕ} (mask : Fin q → G → Mask)
    (prefixSegs : List (Bool × List (Fin q × (Fin h → Mask → Fin h))))
    (z0 : Fin h) (D : G) (k : Fin prefixSegs.length) :
    prevStateOf z0 prefixSegs.length (trOfSegs mask prefixSegs z0 D) k =
      (prefixSegs.take k.val).foldl (fun y p => execOps mask p.2 y D) z0 := by
  dsimp [prevStateOf, trOfSegs]
  split_ifs with hk
  · simp [hk]
  · have hk1 : k.val - 1 + 1 = k.val := by omega
    simp [hk1]

private theorem trOfSegs_step {G Mask : Type} {q h : ℕ} (mask : Fin q → G → Mask)
    (prefixSegs : List (Bool × List (Fin q × (Fin h → Mask → Fin h))))
    (z0 : Fin h) (D : G) (k : Fin prefixSegs.length) :
    trOfSegs mask prefixSegs z0 D k =
      execOps mask prefixSegs[k].2 (prevStateOf z0 prefixSegs.length (trOfSegs mask prefixSegs z0 D) k) D := by
  rw [trOfSegs_prev]
  dsimp [trOfSegs]
  have htk : prefixSegs.take (k.val + 1) = prefixSegs.take k.val ++ [prefixSegs[k]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem k.isLt]
    simp
  rw [htk, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

private theorem sidePred_iff {G Mask : Type} {q h : ℕ} (mask : Fin q → G → Mask)
    (prefixSegs : List (Bool × List (Fin q × (Fin h → Mask → Fin h))))
    (z0 : Fin h) (tr : Fin prefixSegs.length → Fin h) (D : G) :
    (sidePred mask prefixSegs z0 true tr D ∧ sidePred mask prefixSegs z0 false tr D) ↔
      trOfSegs mask prefixSegs z0 D = tr := by
  constructor
  · rintro ⟨hA, hB⟩
    funext k
    obtain ⟨j, hj⟩ := k
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      have hstep := trOfSegs_step mask prefixSegs z0 D ⟨j, hj⟩
      have heq_prev : prevStateOf z0 prefixSegs.length (trOfSegs mask prefixSegs z0 D) ⟨j, hj⟩ =
          prevStateOf z0 prefixSegs.length tr ⟨j, hj⟩ := by
        dsimp [prevStateOf]
        split_ifs with hj0
        · rfl
        · exact ih (j - 1) (by omega) (by omega)
      rw [hstep, heq_prev]
      cases hb : prefixSegs[j].1
      · exact hB ⟨j, hj⟩ hb
      · exact hA ⟨j, hj⟩ hb
  · intro heq
    subst tr
    exact ⟨fun k _ => (trOfSegs_step mask prefixSegs z0 D k).symm,
      fun k _ => (trOfSegs_step mask prefixSegs z0 D k).symm⟩

private theorem endStateOf_eq {G Mask : Type} {q h : ℕ} (mask : Fin q → G → Mask)
    (prefixSegs : List (Bool × List (Fin q × (Fin h → Mask → Fin h))))
    (z0 : Fin h) (tr : Fin prefixSegs.length → Fin h) (D : G)
    (hAB : sidePred mask prefixSegs z0 true tr D ∧ sidePred mask prefixSegs z0 false tr D) :
    prefixSegs.foldl (fun y p => execOps mask p.2 y D) z0 =
      endStateOf z0 prefixSegs.length tr := by
  have htr : trOfSegs mask prefixSegs z0 D = tr := (sidePred_iff mask prefixSegs z0 tr D).mp hAB
  rw [← htr]
  dsimp [endStateOf, trOfSegs]
  split_ifs with h0
  · have hnil : prefixSegs = [] := List.eq_nil_of_length_eq_zero h0
    simp [hnil]
  · have htk : prefixSegs.take ((prefixSegs.length - 1) + 1) = prefixSegs := by
      have : prefixSegs.length - 1 + 1 = prefixSegs.length := by omega
      rw [this, List.take_length]
    rw [htk]

set_option maxHeartbeats 800000 in
private theorem single_seed_cut_bound {G : Type} [DecidableEq G] {q T h : ℕ}
    (π : Equiv.Perm (Fin q))
    (H : Finset G) (enc : (Fin q → Fin 16) ≃ H)
    (mask : Fin q → G → G)
    (symbols : Fin q → Fin 16 → G)
    (realized : ∀ x b, mask b (enc x) = symbols b (x b))
    (good : G → Prop)
    (target : ∀ x, PathHotEvent.sign (decide (good (enc x))) =
      -globalSign ((bankFlags π).symm (unpack x)))
    (hh : 0 < h)
    (orders : ℕ → Equiv.Perm (Fin q)) (hT : 0 < T) (hq : 0 < q)
    (ansU : G → Bool)
    (initU : Fin h) (stepU : ℕ → Fin q → Fin h → G → Fin h) (readU : Fin h → Bool)
    (hrunU : ∀ D ∈ H, ansU D = readU
      ((List.range T).foldl (fun z k => (List.finRange q).foldl
        (fun y i => stepU k i y (mask (orders k i) D)) z) initU))
    (S : Finset (Fin q)) (c : ℕ)
    (hc : switches S ((List.range T).flatMap (fun k => (List.finRange q).map (fun i => (orders k i, ())))) ≤ c) :
    (PathHotBounds.bias H (fun D => ansU D = decide (good D)))^2 *
        (2:ℝ)^(cut 1 S + cut π S) ≤
      ((h^c : ℕ) : ℝ) * ((H.card : ℝ) * (H.card : ℝ)) := by
  classical
  let banks : List (Fin q × Unit) :=
    (List.range T).flatMap (fun k => (List.finRange q).map (fun i => (orders k i, ())))
  let ops : List (Fin q × (Fin h → G → Fin h)) :=
    (List.range T).flatMap (fun k => (List.finRange q).map (fun i => (orders k i, stepU k i)))
  have hops_ne : ops ≠ [] := by
    intro hemp
    have hT1 : 0 < (List.range T).length := by simp [hT]
    have hpos : 0 < ops.length := by
      dsimp [ops]
      rw [List.length_flatMap]
      obtain ⟨k0, hk0⟩ := List.exists_mem_of_length_pos hT1
      calc
        0 < ((List.finRange q).map (fun i => (orders k0 i, stepU k0 i))).length := by simp [hq]
        _ ≤ ((List.range T).map (fun k => ((List.finRange q).map (fun i => (orders k i, stepU k i))).length)).sum :=
          List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨k0, hk0, rfl⟩)
    rw [hemp] at hpos
    simp at hpos
  have hops_eq : ∀ D ∈ H, ansU D = readU (execOps mask ops initU D) := by
    intro D hD
    rw [hrunU D hD]
    congr 1
    dsimp [ops, execOps]
    rw [← foldl_flatMap]
    apply congrArg (fun fn => (List.range T).foldl fn initU)
    funext z k
    rw [List.foldl_map]
  have hsw : switches S ops ≤ c := by
    have hmap : ops.map (fun p => (p.1, ())) = banks := by
      dsimp [ops, banks]
      rw [List.map_flatMap]
      congr 1
      funext k
      rw [List.map_map]
      rfl
    have := switches_map_eq S (fun _ => ()) ops
    rw [hmap] at this
    exact this.symm ▸ hc
  rcases hops_cons : ops with _ | ⟨op0, opRest⟩
  · exact absurd hops_cons hops_ne
  have hg_ne : groupBySide S (op0 :: opRest) ≠ [] := by
    obtain ⟨seg, tail, hhead⟩ := groupBySide_head S op0 opRest
    rw [hhead]
    simp
  let segs := groupBySide S ops
  have hG_ne : segs ≠ [] := by dsimp [segs]; rw [hops_cons]; exact hg_ne
  let prefixSegs := segs.dropLast
  let lastSeg := segs.getLast hG_ne
  have hG_split : segs = prefixSegs ++ [lastSeg] := (List.dropLast_append_getLast hG_ne).symm
  have hpref_len : prefixSegs.length ≤ c := by
    have hglen : segs.length = switches S (op0 :: opRest) + 1 := by
      dsimp [segs]
      rw [hops_cons]
      exact groupBySide_length S op0 opRest
    have hdrop : prefixSegs.length = segs.length - 1 := List.length_dropLast
    rw [hops_cons] at hsw
    omega
  have hpure_all : ∀ p ∈ segs, ∀ op ∈ p.2, decide (op.1 ∈ S) = p.1 := groupBySide_pure S ops
  have hpure_pref : ∀ k : Fin prefixSegs.length, ∀ op ∈ prefixSegs[k].2,
      decide (op.1 ∈ S) = prefixSegs[k].1 := by
    intro k op hop
    apply hpure_all prefixSegs[k] _ op hop
    rw [hG_split]
    exact List.mem_append_left _ (List.getElem_mem k.isLt)
  have hpure_last : ∀ op ∈ lastSeg.2, decide (op.1 ∈ S) = lastSeg.1 :=
    hpure_all lastSeg (by rw [hG_split]; simp)
  let Tr := Fin prefixSegs.length → Fin h
  have hans_on (tr : Tr) (D : G) (hD : D ∈ H)
      (hAB : sidePred mask prefixSegs initU true tr D ∧ sidePred mask prefixSegs initU false tr D) :
      ansU D = readU (execOps mask lastSeg.2 (endStateOf initU prefixSegs.length tr) D) := by
    rw [hops_eq D hD, ← groupBySide_exec mask S ops initU D]
    change readU (segs.foldl (fun y p => execOps mask p.2 y D) initU) = _
    rw [hG_split, List.foldl_append, List.foldl_cons, List.foldl_nil,
      endStateOf_eq mask prefixSegs initU tr D hAB]
  have hlocal (tr : Tr) :
      (PathHotBounds.bias (H.filter (fun D => sidePred mask prefixSegs initU true tr D ∧
          sidePred mask prefixSegs initU false tr D))
        (fun D => ansU D = decide (good D)))^2 * (2:ℝ)^(cut 1 S + cut π S) ≤
      ((H.filter (fun D => sidePred mask prefixSegs initU true tr D ∧
          sidePred mask prefixSegs initU false tr D)).card : ℝ) * H.card := by
    have rowA : ∀ x y : Fin q → Fin 16, (∀ i ∈ S, x i = y i) →
        (sidePred mask prefixSegs initU true tr (enc x) ↔
          sidePred mask prefixSegs initU true tr (enc y)) := by
      intro x y hxy
      have hstep (k : Fin prefixSegs.length) (hk : prefixSegs[k].1 = true) :
          execOps mask prefixSegs[k].2 (prevStateOf initU prefixSegs.length tr k) (enc x) =
          execOps mask prefixSegs[k].2 (prevStateOf initU prefixSegs.length tr k) (enc y) :=
        execOps_agree mask enc Subtype.val symbols realized S true prefixSegs[k].2
          (fun op hop => (hpure_pref k op hop).trans hk) x y
          (fun i hi => hxy i (of_decide_eq_true hi)) (prevStateOf initU prefixSegs.length tr k)
      constructor
      · intro hA k hk; rw [← hstep k hk]; exact hA k hk
      · intro hA k hk; rw [hstep k hk]; exact hA k hk
    have colB : ∀ x y : Fin q → Fin 16, (∀ i ∉ S, x i = y i) →
        (sidePred mask prefixSegs initU false tr (enc x) ↔
          sidePred mask prefixSegs initU false tr (enc y)) := by
      intro x y hxy
      have hstep (k : Fin prefixSegs.length) (hk : prefixSegs[k].1 = false) :
          execOps mask prefixSegs[k].2 (prevStateOf initU prefixSegs.length tr k) (enc x) =
          execOps mask prefixSegs[k].2 (prevStateOf initU prefixSegs.length tr k) (enc y) :=
        execOps_agree mask enc Subtype.val symbols realized S false prefixSegs[k].2
          (fun op hop => (hpure_pref k op hop).trans hk) x y
          (fun i hi => hxy i (of_decide_eq_false hi)) (prevStateOf initU prefixSegs.length tr k)
      constructor
      · intro hB k hk; rw [← hstep k hk]; exact hB k hk
      · intro hB k hk; rw [hstep k hk]; exact hB k hk
    cases hlast : lastSeg.1
    · apply rect_energy_col π H enc (sidePred mask prefixSegs initU true tr)
        (sidePred mask prefixSegs initU false tr) ansU (fun D => decide (good D))
        (-1) (by norm_num) (fun x => by simpa using target x) S rowA colB
      intro x y hAx hBx hAy hBy hxy
      rw [hans_on tr (enc x) (enc x).property ⟨hAx, hBx⟩,
        hans_on tr (enc y) (enc y).property ⟨hAy, hBy⟩]
      congr 1
      exact execOps_agree mask enc Subtype.val symbols realized S false lastSeg.2
        (fun op hop => (hpure_last op hop).trans hlast) x y
        (fun i hi => hxy i (of_decide_eq_false hi)) (endStateOf initU prefixSegs.length tr)
    · apply rect_energy_row π H enc (sidePred mask prefixSegs initU true tr)
        (sidePred mask prefixSegs initU false tr) ansU (fun D => decide (good D))
        (-1) (by norm_num) (fun x => by simpa using target x) S rowA colB
      intro x y hAx hBx hAy hBy hxy
      rw [hans_on tr (enc x) (enc x).property ⟨hAx, hBx⟩,
        hans_on tr (enc y) (enc y).property ⟨hAy, hBy⟩]
      congr 1
      exact execOps_agree mask enc Subtype.val symbols realized S true lastSeg.2
        (fun op hop => (hpure_last op hop).trans hlast) x y
        (fun i hi => hxy i (of_decide_eq_true hi)) (endStateOf initU prefixSegs.length tr)
  have hcell_eq (tr : Tr) :
      PathHotBounds.cell H (trOfSegs mask prefixSegs initU) tr =
        H.filter (fun D => sidePred mask prefixSegs initU true tr D ∧
          sidePred mask prefixSegs initU false tr D) := by
    ext D
    simp only [PathHotBounds.cell, Finset.mem_filter]
    exact and_congr_right (fun _ => (sidePred_iff mask prefixSegs initU tr D).symm)
  have hsumE := PathHotBounds.sum_energy (Finset.univ : Finset Tr)
    (fun tr => PathHotBounds.bias (PathHotBounds.cell H (trOfSegs mask prefixSegs initU) tr)
      (fun D => ansU D = decide (good D)))
    (fun tr => ((PathHotBounds.cell H (trOfSegs mask prefixSegs initU) tr).card : ℝ))
    (M := (2:ℝ)^(cut 1 S + cut π S)) (H := (H.card : ℝ))
    (pow_nonneg (by norm_num) _)
    (fun tr _ => by rw [hcell_eq tr]; exact hlocal tr)
  rw [PathHotBounds.sum_cell_bias, ← Nat.cast_sum, PathHotBounds.sum_cell_card] at hsumE
  have hcov_eq : PathHotBounds.covered H (trOfSegs mask prefixSegs initU) (Finset.univ : Finset Tr) = H := by
    ext D; simp [PathHotBounds.covered]
  rw [hcov_eq] at hsumE
  have hcardTr : ((Finset.univ : Finset Tr).card : ℝ) ≤ ((h^c : ℕ) : ℝ) := by
    have hc1 : (Finset.univ : Finset Tr).card = h ^ prefixSegs.length := by
      simp [Tr, Fintype.card_fin]
    rw [hc1]
    exact_mod_cast Nat.pow_le_pow_right hh hpref_len
  calc
    (PathHotBounds.bias H (fun D => ansU D = decide (good D)))^2 * (2:ℝ)^(cut 1 S + cut π S)
        ≤ ((Finset.univ : Finset Tr).card : ℝ) * ((H.card : ℝ) * H.card) := hsumE
    _ ≤ ((h^c : ℕ) : ℝ) * ((H.card : ℝ) * H.card) :=
      mul_le_mul_of_nonneg_right hcardTr (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

set_option maxHeartbeats 800000 in
theorem accuracy_cut_bound {G : Type} [DecidableEq G] {q T h seeds : ℕ}
    (π : Equiv.Perm (Fin q))
    (H : Finset G) (enc : (Fin q → Fin 16) ≃ H)
    (mask : Fin q → G → G)
    (symbols : Fin q → Fin 16 → G)
    (realized : ∀ x b, mask b (enc x) = symbols b (x b))
    (good : G → Prop)
    (target : ∀ x, PathHotEvent.sign (decide (good (enc x))) =
      -globalSign ((bankFlags π).symm (unpack x)))
    (hseeds : 0 < seeds) (hh : 0 < h)
    (orders : ℕ → Equiv.Perm (Fin q)) (hT : 0 < T) (hq : 0 < q)
    (ans : Fin seeds → G → Bool)
    (hrun : ∃ (init : Fin seeds → Fin h)
        (step : Fin seeds → ℕ → Fin q → Fin h → G → Fin h)
        (read : Fin seeds → Fin h → Bool),
      ∀ u, ∀ D ∈ H, ans u D = read u
        ((List.range T).foldl (fun z k => (List.finRange q).foldl
          (fun y i => step u k i y (mask (orders k i) D)) z) (init u)))
    (hacc : 3 * (seeds * H.card) ≤
      4 * (∑ u : Fin seeds, (H.filter (fun D => ans u D = true ↔ good D)).card))
    (S : Finset (Fin q)) (c : ℕ)
    (hc : switches S ((List.range T).flatMap (fun k => (List.finRange q).map (fun i => (orders k i, ())))) ≤ c) :
    2^(cut 1 S + cut π S) ≤ 4 * h^c := by
  classical
  obtain ⟨init, step, read, hrun_eq⟩ := hrun
  have hsingle (u : Fin seeds) :
      (PathHotBounds.bias H (fun D => ans u D = decide (good D)))^2 *
          (2:ℝ)^(cut 1 S + cut π S) ≤
        ((h^c : ℕ) : ℝ) * ((H.card : ℝ) * (H.card : ℝ)) :=
    single_seed_cut_bound π H enc mask symbols realized good target hh orders hT hq
      (ans u) (init u) (step u) (read u) (hrun_eq u) S c hc
  have hsumU := PathHotBounds.sum_energy (Finset.univ : Finset (Fin seeds))
    (fun u => PathHotBounds.bias H (fun D => ans u D = decide (good D)))
    (fun _ => ((h^c : ℕ) : ℝ) * (H.card : ℝ))
    (M := (2:ℝ)^(cut 1 S + cut π S)) (H := (H.card : ℝ))
    (pow_nonneg (by norm_num) _)
    (fun u _ => by rw [mul_assoc]; exact hsingle u)
  have hbias_lower : ((seeds * H.card : ℕ) : ℝ) ≤
      2 * (∑ u : Fin seeds, PathHotBounds.bias H (fun D => ans u D = decide (good D))) := by
    have hacc' : (3 : ℝ) * ((seeds * H.card : ℕ) : ℝ) ≤
        4 * ((∑ u : Fin seeds, (H.filter (fun D => ans u D = true ↔ good D)).card : ℕ) : ℝ) := by
      exact_mod_cast hacc
    have hsum_bias : (∑ u : Fin seeds, PathHotBounds.bias H (fun D => ans u D = decide (good D))) =
        2 * ((∑ u : Fin seeds, (H.filter (fun D => ans u D = true ↔ good D)).card : ℕ) : ℝ) -
        ((seeds * H.card : ℕ) : ℝ) := by
      have hterm (u : Fin seeds) :
          PathHotBounds.bias H (fun D => ans u D = decide (good D)) =
            2 * (((H.filter (fun D => ans u D = true ↔ good D)).card : ℕ) : ℝ) - (H.card : ℝ) := by
        unfold PathHotBounds.bias
        have heq : ∀ (dp : DecidablePred (fun D => ans u D = decide (good D))),
            (@Finset.filter G (fun D => ans u D = decide (good D)) dp H).card =
              (H.filter (fun D => ans u D = true ↔ good D)).card := by
          intro dp
          apply congrArg Finset.card
          ext D
          simp only [Finset.mem_filter]
          constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩
          · by_cases hg : good D <;> cases h_ans : ans u D <;> simp [hg, h_ans] at h2 ⊢
          · by_cases hg : good D <;> cases h_ans : ans u D <;> simp [hg, h_ans] at h2 ⊢
        rw [heq _]
      rw [Finset.sum_congr rfl (fun u _ => hterm u), Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      push_cast
      ring
    linarith
  have hsq_bias : ((seeds * H.card : ℕ) : ℝ)^2 ≤
      4 * (∑ u : Fin seeds, PathHotBounds.bias H (fun D => ans u D = decide (good D)))^2 := by
    have h1 : (0 : ℝ) ≤ ((seeds * H.card : ℕ) : ℝ) := by positivity
    nlinarith
  have hHpos : 0 < H.card := by
    have hct := Fintype.card_congr enc
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hct
    rw [← hct]
    positivity
  have hpos_den : (0 : ℝ) < ((seeds * H.card : ℕ) : ℝ)^2 := by
    have : 0 < seeds * H.card := Nat.mul_pos hseeds hHpos
    positivity
  have hreal_bound : ((seeds * H.card : ℕ) : ℝ)^2 * (2:ℝ)^(cut 1 S + cut π S) ≤
      ((seeds * H.card : ℕ) : ℝ)^2 * (4 * ((h^c : ℕ) : ℝ)) := by
    calc
      ((seeds * H.card : ℕ) : ℝ)^2 * (2:ℝ)^(cut 1 S + cut π S)
          ≤ (4 * (∑ u : Fin seeds, PathHotBounds.bias H (fun D => ans u D = decide (good D)))^2) *
            (2:ℝ)^(cut 1 S + cut π S) :=
        mul_le_mul_of_nonneg_right hsq_bias (by positivity)
      _ = 4 * ((∑ u : Fin seeds, PathHotBounds.bias H (fun D => ans u D = decide (good D)))^2 *
            (2:ℝ)^(cut 1 S + cut π S)) := by ring
      _ ≤ 4 * ((Finset.univ : Finset (Fin seeds)).card *
            ((∑ _u : Fin seeds, ((h^c : ℕ) : ℝ) * (H.card : ℝ)) * (H.card : ℝ))) :=
        mul_le_mul_of_nonneg_left hsumU (by positivity)
      _ = ((seeds * H.card : ℕ) : ℝ)^2 * (4 * ((h^c : ℕ) : ℝ)) := by
        simp [Finset.card_univ, Fintype.card_fin]
        push_cast
        ring
  have hreal_final : (2:ℝ)^(cut 1 S + cut π S) ≤ (4 : ℝ) * ((h^c : ℕ) : ℝ) :=
    le_of_mul_le_mul_left hreal_bound hpos_den
  exact_mod_cast hreal_final

end
end PathTranscriptLower3120

namespace PathWitness3120

open PathFlagCycles PathFlagSplit PathProgramEnergy3131 PathMaskFamily PathCutExpander PathCutExtra3120
open PathWidthUpper3120 PathTranscriptLower3120
open scoped Classical BigOperators
noncomputable section

def Goal {E : Type} [Fintype E] [DecidableEq E] (F : Finset (Finset E)) (good : Finset E → Prop)
    (q n : ℕ) : Prop :=
  let B := Fin q
  let cut' := fun (π : Equiv.Perm B) (S : Finset B) => (Finset.univ.filter
    (fun i : B => ¬ (π i ∈ S ↔ π (finRotate q i) ∈ S))).card
  ∃ (π : Equiv.Perm B) (bank : E → B) (H : Finset (Finset E)),
    (∀ name, n*n ≤ 2*q*(Finset.univ.filter (fun z : E => bank z = name)).card) ∧
    H ⊆ F ∧ H.card = 16^q ∧
    let localMask := fun (name : B) (D : Finset E) => D.filter (fun z => bank z = name)
    (∀ name, (H.image (localMask name)).card = 16) ∧
    let runs := fun (orders : ℕ → Equiv.Perm B) (T h seeds : ℕ)
      (ans : Fin seeds → Finset E → Bool) =>
      ∃ (init : Fin seeds → Fin h) (step : Fin seeds → ℕ → B → Fin h → Finset E → Fin h)
        (read : Fin seeds → Fin h → Bool), ∀ u, ∀ D ∈ H, ans u D = read u
          ((List.range T).foldl (fun z k => (List.finRange q).foldl
            (fun y i => step u k i y (localMask (orders k i) D)) z) (init u))
    let truth := fun (_ : Fin 1) (D : Finset E) => decide (good D)
    let accurate := fun (seeds : ℕ) (ans : Fin seeds → Finset E → Bool) =>
      3*(seeds*H.card) ≤ 4*(∑ u : Fin seeds, (H.filter
        (fun D => ans u D = true ↔ good D)).card)
    runs (fun k => if k=0 then 1 else π) 2 8 1 truth ∧
    ∀ σ : Equiv.Perm B,
      let width := (Finset.range (q+1)).sup (fun j =>
        let S := Finset.univ.filter (fun b : B => (σ.symm b).val < j)
        cut' 1 S + cut' π S)
      q/32 < width ∧
      (∀ T w : ℕ, 0 < T → 0 < w → width ≤ T*w →
        runs (fun _ => σ) T (2^(w+1)) 1 truth) ∧
      (∀ T w seeds : ℕ, 0 < T → 0 < seeds → ∀ ans,
        runs (fun _ => σ) T (2^w) seeds ans → accurate seeds ans →
        width ≤ (2*T-1)*w+2) ∧
      (∀ (τ : Equiv.Perm B) (w seeds : ℕ), 0 < seeds → ∀ ans,
        runs (fun k => if k=0 then σ else τ) 2 (2^w) seeds ans → accurate seeds ans →
        let pos := fun i : B => (σ.symm (τ i)).val
        let travel := ∑ i : B, if i.val+1 < q then
          max (pos i) (pos (finRotate q i)) - min (pos i) (pos (finRotate q i)) else 0
        (q/3)*(q/32+1-2) ≤ w*(2*(q-1)+travel))

private theorem cut_eq {q : ℕ} (π : Equiv.Perm (Fin q)) (S : Finset (Fin q)) :
    (Finset.univ.filter (fun i : Fin q => ¬ (π i ∈ S ↔ π (finRotate q i) ∈ S))).card =
      PathCutExpander.cut π S := by
  unfold PathCutExpander.cut
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

private theorem prefix_card {q : ℕ} (σ : Equiv.Perm (Fin q)) (j : ℕ) (hj : j ≤ q) :
    (Finset.univ.filter (fun b : Fin q => (σ.symm b).val < j)).card = j := by
  have h1 : Finset.univ.filter (fun b : Fin q => (σ.symm b).val < j) =
      (Finset.univ.filter (fun x : Fin q => x.val < j)).map σ.toEmbedding := by
    ext b
    simp
  have h2 : (Finset.univ.filter (fun x : Fin q => x.val < j)).card = (Finset.range j).card := by
    apply Finset.card_bij (fun x _ => x.val)
    · intro x hx
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    · intro x _ y _ hxy
      exact Fin.ext hxy
    · intro t ht
      have ht' := Finset.mem_range.mp ht
      exact ⟨⟨t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'⟩, rfl⟩
  rw [h1, Finset.card_map, h2, Finset.card_range]

theorem two_sweeps_exact {G Z : Type*} {q : ℕ} (hq : 0 < q) (p : Equiv.Perm (Fin q))
    (H : Finset G) (mask : Fin q → G → Z) (good : G → Prop)
    (enc : (Fin q → Fin 16) ≃ H) (symbols : Fin q → Fin 16 → Z)
    (injective : ∀ b, Function.Injective (symbols b))
    (realized : ∀ x b, mask b (enc x) = symbols b (x b))
    (sign_good : ∀ x, PathHotEvent.sign (decide (good (enc x))) =
      -globalSign ((bankFlags p).symm (unpack x))) :
    ∃ (state : ℕ → G → Fin 8)
      (stepA stepB : Fin q → Fin 8 → Z → Fin 8) (rd : Fin 8 → Bool),
      (∀ D ∈ H, state 0 D = 0) ∧
      (∀ i : Fin q, ∀ D ∈ H,
        state (i.val+1) D = stepA i (state i.val D) (mask ((1 : Equiv.Perm (Fin q)) i) D) ∧
        state (q+i.val+1) D = stepB i (state (q+i.val) D) (mask (p i) D)) ∧
      ∀ D ∈ H, rd (state (2*q) D) = true ↔ good D := by
  classical
  let decode (b : Fin q) := Function.invFun (symbols b)
  let flags (D : G) : Flags q :=
    if h : D ∈ H then unpack (enc.symm ⟨D, h⟩) else fun _ _ _ => false
  let state (t : ℕ) (D : G) := PathSweep3131.scan p (flags D) t
  let run (c : Bool) (i : Fin q) (st : Fin 8) (z : Z) :=
    let vals := letter (decode (order p c i) z)
    CycleScan3131.step i.val st (vals c true) (vals c false)
  have atMask (x : Fin q → Fin 16) (b : Fin q) :
      decode b (mask b (enc x)) = x b := by
    rw [realized]
    exact Function.leftInverse_invFun (injective b) _
  have atGraph (x : Fin q → Fin 16) : flags (enc x) = unpack x := by
    simp [flags, (enc x).property]
  have indexed (x : Fin q → Fin 16) (c b : Bool) (i : Fin q) :
      PathSweep3131.line p (flags (enc x)) c b i.val =
        letter (decode (order p c i) (mask (order p c i) (enc x))) c b := by
    rw [atMask, atGraph]
    exact PathSweep3131.stream_get _ _
  refine ⟨state, run false, run true, CycleScan3131.read, ?_, ?_, ?_⟩
  · intro D _
    exact CycleScan3131.twoState_zero _ _ _ _ _
  · intro i D hd
    obtain ⟨x, ex⟩ := enc.surjective ⟨D, hd⟩
    have hx : (enc x).val = D := congrArg Subtype.val ex
    subst D
    constructor
    · exact (CycleScan3131.twoState_first q _ _ _ _ i).trans
        (congrArg₂ (CycleScan3131.step i.val _) (indexed x false true i) (indexed x false false i))
    · exact (CycleScan3131.twoState_second q _ _ _ _ i).trans
        (congrArg₂ (CycleScan3131.step i.val _) (indexed x true true i) (indexed x true false i))
  · intro D hd
    obtain ⟨x, ex⟩ := enc.surjective ⟨D, hd⟩
    have hx : (enc x).val = D := congrArg Subtype.val ex
    subst D
    have eqs : PathHotEvent.sign (CycleScan3131.read (PathSweep3131.scan p (flags (enc x)) (2*q))) =
        PathHotEvent.sign (decide (good (enc x))) :=
      (PathSweep3131.scan_sign hq p (flags (enc x))).trans (by rw [atGraph, ← sign_good x])
    have inj : Function.Injective PathHotEvent.sign := by
      intro a b
      cases a <;> cases b <;> norm_num [PathHotEvent.sign]
    change CycleScan3131.read (PathSweep3131.scan p (flags (enc x)) (2*q)) = true ↔ good (enc x)
    rw [inj eqs]
    exact decide_eq_true_iff

set_option maxHeartbeats 3200000 in
theorem from_shapes {E : Type} [Fintype E] [DecidableEq E] {q n : ℕ}
    (F : Finset (Finset E)) (good : Finset E → Prop) (π : Equiv.Perm (Fin q))
    (expands : ∀ S : Finset (Fin q), q/3 ≤ S.card → S.card ≤ q - q/3 →
      q/32 < PathCutExpander.cut 1 S + PathCutExpander.cut π S)
    (C : Finset E) (s : Key q → Bool → Finset E)
    (apart : ∀ i j, i ≠ j → Disjoint (scope s i) (scope s j))
    (base : ∀ i, Disjoint C (scope s i)) (different : ∀ i, s i false ≠ s i true)
    (qs : 64 ≤ q) (size : Fintype.card E = n*n) (budget : (forced s).card ≤ 128*q)
    (large : 48*q+8 ≤ n)
    (inside : ∀ x, graph C s x ∈ F)
    (target : ∀ x, PathHotEvent.sign (decide (good (graph C s x))) =
      -globalSign ((bankFlags π).symm (unpack x))) :
    Goal F good q n := by
  classical
  obtain ⟨bank, symbol, density, inj, loc, sin, card, localCard⟩ :=
    balanced_encoding n C s apart base different (by omega) size budget large
  let H := Finset.univ.image (graph C s)
  have mem (x : Input q) : graph C s x ∈ H := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let toH (x : Input q) : H := ⟨graph C s x, mem x⟩
  have bij : Function.Bijective toH := by
    constructor
    · intro x y eq
      exact inj (congrArg Subtype.val eq)
    · intro y
      obtain ⟨x, _, eq⟩ := Finset.mem_image.mp y.property
      exact ⟨x, Subtype.ext eq⟩
  let enc := Equiv.ofBijective toH bij
  have sub : H ⊆ F := by
    intro D h
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h
    exact inside x
  have loc' : ∀ x b, mask bank b (enc x) = symbol b (x b) := loc
  have target' : ∀ x, PathHotEvent.sign (decide (good (enc x))) =
      -globalSign ((bankFlags π).symm (unpack x)) := target
  refine ⟨π, bank, H, density, sub, card, localCard, ?_, ?_⟩
  · obtain ⟨state, stepA, stepB, rd, h0, hstep, hfin⟩ :=
      two_sweeps_exact (by omega : 0 < q) π H (mask bank) good enc symbol sin loc target
    refine ⟨fun _ => 0, fun _ k i y M => if k = 0 then stepA i y M else stepB i y M, fun _ => rd, ?_⟩
    intro u D hD
    have hpass0 : (List.finRange q).foldl
        (fun y i => (if (0 : ℕ) = 0 then stepA i y (mask bank ((if (0 : ℕ) = 0 then 1 else π) i) D)
          else stepB i y (mask bank ((if (0 : ℕ) = 0 then 1 else π) i) D))) 0 = state q D := by
      apply foldl_finRange q _ 0 (fun m => state m D) (h0 D hD)
      intro i
      simpa using (hstep i D hD).1
    have hpass1 : (List.finRange q).foldl
        (fun y i => (if (1 : ℕ) = 0 then stepA i y (mask bank ((if (1 : ℕ) = 0 then 1 else π) i) D)
          else stepB i y (mask bank ((if (1 : ℕ) = 0 then 1 else π) i) D))) (state q D) = state (2 * q) D := by
      have h2q : q + q = 2 * q := by omega
      rw [← h2q]
      apply foldl_finRange q _ (state q D) (fun m => state (q + m) D) (by simp)
      intro i
      simpa [Nat.add_assoc] using (hstep i D hD).2
    have hrange2 : (List.range 2).foldl (fun z k => (List.finRange q).foldl
        (fun y i => if k = 0 then stepA i y (mask bank ((if k = 0 then 1 else π) i) D)
          else stepB i y (mask bank ((if k = 0 then 1 else π) i) D)) z) 0 = state (2 * q) D := by
      change (List.finRange q).foldl _ ((List.finRange q).foldl _ 0) = state (2 * q) D
      rw [hpass0, hpass1]
    dsimp only
    change decide (good D) = rd ((List.range 2).foldl (fun z k => (List.finRange q).foldl
      (fun y i => if k = 0 then stepA i y (mask bank ((if k = 0 then 1 else π) i) D)
        else stepB i y (mask bank ((if k = 0 then 1 else π) i) D)) z) 0)
    rw [hrange2]
    apply Bool.eq_iff_iff.mpr
    exact decide_eq_true_iff.trans (hfin D hD).symm
  · intro σ
    let S_of (j : ℕ) := Finset.univ.filter (fun b : Fin q => (σ.symm b).val < j)
    let width := (Finset.range (q + 1)).sup (fun j =>
      PathCutExpander.cut 1 (S_of j) + PathCutExpander.cut π (S_of j))
    have hwidth_def : (Finset.range (q + 1)).sup (fun j =>
        (Finset.univ.filter (fun i : Fin q => ¬ ((1 : Equiv.Perm (Fin q)) i ∈ S_of j ↔
          (1 : Equiv.Perm (Fin q)) (finRotate q i) ∈ S_of j))).card +
        (Finset.univ.filter (fun i : Fin q => ¬ (π i ∈ S_of j ↔ π (finRotate q i) ∈ S_of j))).card) = width := by
      congr 1
      funext j
      rw [cut_eq 1 (S_of j), cut_eq π (S_of j)]
    rw [hwidth_def]
    have hq_lb : q / 32 < width := by
      have hmem : q / 2 ∈ Finset.range (q + 1) := Finset.mem_range.mpr (by omega)
      have hcard : (S_of (q / 2)).card = q / 2 := prefix_card σ (q / 2) (by omega)
      have hexp := expands (S_of (q / 2)) (by rw [hcard]; omega) (by rw [hcard]; omega)
      exact lt_of_lt_of_le hexp
        (Finset.le_sup (f := fun j => PathCutExpander.cut 1 (S_of j) + PathCutExpander.cut π (S_of j)) hmem)
    refine ⟨hq_lb, ?_, ?_, ?_⟩
    · intro T w hT hw hle
      exact upper_bound (by omega) π σ H enc (mask bank) symbol sin loc' good target'
        T w hT hw width (by omega)
        (fun j hj => Finset.le_sup (f := fun j => PathCutExpander.cut 1 (S_of j) + PathCutExpander.cut π (S_of j))
          (Finset.mem_range.mpr (by omega)))
        hle (fun _ D => decide (good D)) (fun _ _ => decide_eq_true_iff)
    · intro T w seeds hT hseeds ans hrun hacc
      apply Finset.sup_le
      intro j hj
      have hj' : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases htriv : j = 0 ∨ j = q
      · have hzero : PathCutExpander.cut 1 (S_of j) + PathCutExpander.cut π (S_of j) = 0 := by
          rcases htriv with hj0 | hjq
          · have hempty : S_of j = ∅ := by
              ext b; simp [S_of, hj0]
            simp [hempty, PathCutExpander.cut]
          · have huniv : S_of j = Finset.univ := by
              ext b; simp [S_of, hjq]
            simp [huniv, PathCutExpander.cut]
        omega
      · have hj1 : 0 < j ∧ j < q := by omega
        let P : List (Fin q × Unit) := (List.finRange q).map (fun i => (σ i, ()))
        have hpwP : P.Pairwise (fun a b => b.1 ∈ S_of j → a.1 ∈ S_of j) := by
          rw [List.pairwise_map]
          have hpwR : (List.finRange q).Pairwise (fun a b => a.val < b.val) := by
            rw [List.pairwise_iff_getElem]
            intro a b ha hb hab
            simpa using hab
          refine hpwR.imp ?_
          intro a b hab hbS
          simp only [S_of, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at hbS ⊢
          omega
        have hswP : switches (S_of j) P ≤ 1 := switches_antitone (S_of j) P hpwP
        have hsw : switches (S_of j) ((List.range T).flatMap (fun _ => P)) ≤ 2 * T - 1 := by
          have h1 := switches_range_const (S_of j) T hT P
          have h2 : T * switches (S_of j) P ≤ T * 1 := Nat.mul_le_mul_left T hswP
          omega
        have hpow := accuracy_cut_bound π H enc (mask bank) symbol loc' good target'
          hseeds (by positivity) (fun _ => σ) hT (by omega) ans hrun hacc (S_of j) (2 * T - 1) hsw
        have hpow2 : 2 ^ (PathCutExpander.cut 1 (S_of j) + PathCutExpander.cut π (S_of j)) ≤
            2 ^ ((2 * T - 1) * w + 2) := by
          calc
            _ ≤ 4 * (2 ^ w) ^ (2 * T - 1) := hpow
            _ = 2 ^ ((2 * T - 1) * w + 2) := by
              rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]
              congr 1; ring
        exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow2
    · intro τ w seeds hseeds ans hrun hacc
      let J := Finset.Ico (q / 3) (q / 3 + q / 3)
      have hJ_card : J.card = q / 3 := by dsimp [J]; rw [Nat.card_Ico]; omega
      let pos := fun i : Fin q => (σ.symm (τ i)).val
      let c1 (j : ℕ) := ∑ i : Fin q, if i.val + 1 < q then
        (if ¬ (τ i ∈ S_of j ↔ τ (finRotate q i) ∈ S_of j) then 1 else 0) else 0
      have hper_j (j : ℕ) (hj : j ∈ J) : q / 32 + 1 - 2 ≤ (2 + c1 j) * w := by
        have hj' := Finset.mem_Ico.mp hj
        have hcard : (S_of j).card = j := prefix_card σ j (by omega)
        have hexp := expands (S_of j) (by rw [hcard]; omega) (by rw [hcard]; omega)
        let P0 : List (Fin q × Unit) := (List.finRange q).map (fun i => (σ i, ()))
        let P1 : List (Fin q × Unit) := (List.finRange q).map (fun i => (τ i, ()))
        have hpwP0 : P0.Pairwise (fun a b => b.1 ∈ S_of j → a.1 ∈ S_of j) := by
          rw [List.pairwise_map]
          have hpwR : (List.finRange q).Pairwise (fun a b => a.val < b.val) := by
            rw [List.pairwise_iff_getElem]
            intro a b ha hb hab
            simpa using hab
          refine hpwR.imp ?_
          intro a b hab hbS
          simp only [S_of, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at hbS ⊢
          omega
        have hsw0 : switches (S_of j) P0 ≤ 1 := switches_antitone (S_of j) P0 hpwP0
        have hsw1 : switches (S_of j) P1 ≤ c1 j := switches_perm_sum (by omega) (S_of j) τ
        have hbanks : (List.range 2).flatMap (fun k => (List.finRange q).map
            (fun i => ((if k = 0 then σ else τ) i, ()))) = P0 ++ P1 := by
          simp [List.range_succ, P0, P1]
        have hsw : switches (S_of j) ((List.range 2).flatMap (fun k => (List.finRange q).map
            (fun i => ((if k = 0 then σ else τ) i, ())))) ≤ 2 + c1 j := by
          rw [hbanks]
          have hadd := switches_append_le (S_of j) P0 P1
          omega
        have hpow := accuracy_cut_bound π H enc (mask bank) symbol loc' good target'
          hseeds (by positivity) (fun k => if k = 0 then σ else τ) (by decide) (by omega)
          ans hrun hacc (S_of j) (2 + c1 j) hsw
        have hpow2 : 2 ^ (PathCutExpander.cut 1 (S_of j) + PathCutExpander.cut π (S_of j)) ≤
            2 ^ ((2 + c1 j) * w + 2) := by
          calc
            _ ≤ 4 * (2 ^ w) ^ (2 + c1 j) := hpow
            _ = 2 ^ ((2 + c1 j) * w + 2) := by
              rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]
              congr 1; ring
        have hcut_le : PathCutExpander.cut 1 (S_of j) + PathCutExpander.cut π (S_of j) ≤
            (2 + c1 j) * w + 2 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow2
        omega
      have hsum_j : (q / 3) * (q / 32 + 1 - 2) ≤ ∑ j ∈ J, (2 + c1 j) * w := by
        calc
          (q / 3) * (q / 32 + 1 - 2) = ∑ _j ∈ J, (q / 32 + 1 - 2) := by simp [hJ_card]
          _ ≤ ∑ j ∈ J, (2 + c1 j) * w := Finset.sum_le_sum (fun j hj => hper_j j hj)
      have htravel_swap : ∑ j ∈ J, c1 j ≤
          ∑ i : Fin q, if i.val + 1 < q then
            max (pos i) (pos (finRotate q i)) - min (pos i) (pos (finRotate q i)) else 0 := by
        dsimp [c1]
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i.val + 1 < q
        · simp only [hi, ↓reduceIte]
          let a := pos i
          let b := pos (finRotate q i)
          have hsub : J.filter (fun j => ¬ (τ i ∈ S_of j ↔ τ (finRotate q i) ∈ S_of j)) ⊆
              Finset.Ioc (min a b) (max a b) := by
            intro j hj
            have hj' := (Finset.mem_filter.mp hj).2
            simp only [S_of, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
            change ¬ (a < j ↔ b < j) at hj'
            rw [Finset.mem_Ioc]
            omega
          calc
            (∑ j ∈ J, if ¬ (τ i ∈ S_of j ↔ τ (finRotate q i) ∈ S_of j) then 1 else 0)
                = (J.filter (fun j => ¬ (τ i ∈ S_of j ↔ τ (finRotate q i) ∈ S_of j))).card := by
              simp [Finset.card_filter]
            _ ≤ (Finset.Ioc (min a b) (max a b)).card := Finset.card_le_card hsub
            _ = max a b - min a b := Nat.card_Ioc _ _
        · simp [hi]
      have hrhs : ∑ j ∈ J, (2 + c1 j) * w ≤
          w * (2 * (q - 1) + ∑ i : Fin q, if i.val + 1 < q then
            max (pos i) (pos (finRotate q i)) - min (pos i) (pos (finRotate q i)) else 0) := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib]
        simp only [Finset.sum_const, hJ_card, smul_eq_mul]
        have hq3 : q / 3 ≤ q - 1 := by omega
        calc
          (q / 3 * 2 + ∑ j ∈ J, c1 j) * w
              = w * (2 * (q / 3) + ∑ j ∈ J, c1 j) := by ring
          _ ≤ w * (2 * (q - 1) + ∑ i : Fin q, if i.val + 1 < q then
              max (pos i) (pos (finRotate q i)) - min (pos i) (pos (finRotate q i)) else 0) := by
            apply Nat.mul_le_mul_left
            omega
      exact hsum_j.trans hrhs

end
end PathWitness3120

namespace PathFinal3120

open TerminalBase PathNamedShapes3131 PathGadgetIndex3131 PathCutExtra3120 PathWitness3120
open scoped Classical
noncomputable section

set_option maxHeartbeats 2000000 in
theorem prove {L : ℕ} (odd : L % 2 = 1) (s l t r : V L) (sl : s ≠ l) (tr : t ≠ r)
    (q : ℕ) (qs : 64 ≤ q) (large : 48*q+8 ≤ L+1) :
    PathWitness3120.Goal (PathTerminal3131.postedFamily s l t r) (good s t) q (L+1) := by
  classical
  let pad := (L+1-40*q)/2
  have hp : 0 < pad := by dsimp [pad]; omega
  have dim : PathChain3131.N (2*q) pad = L+1 := by dsimp [PathChain3131.N,pad]; omega
  obtain ⟨π, expands⟩ := balanced_expander_range q qs
  obtain ⟨α, route⟩ := PathChainTerminal3131.transport (2*q) pad L dim (by omega) hp odd s l t r sl tr
  have size : Fintype.card (Edge L) = (L+1)*(L+1) := by simp [Edge,V,Fintype.card_prod]
  refine PathWitness3120.from_shapes _ _ π expands (namedCommon α hp) (namedShape α π)
    (named_apart α π) (named_base α π hp) (named_ne α π) qs size (named_budget α π) large ?_ ?_
  · intro x
    rw [named_graph]
    exact (route (digit π x false) (digit π x true)).1
  · intro x
    rw [named_graph, propext (route (digit π x false) (digit π x true)).2]
    have h := target_sign π x
    by_cases hbit : PathChain3131.lane (digit π x false) (digit π x true) (2*q) 0 = 1 <;>
      simpa only [hbit, decide_true, decide_false] using h

end
end PathFinal3120

end PEqualNP.Outside.L_lib_3120_aux

open PEqualNP.Outside.L_lib_3120_aux in
set_option maxHeartbeats 4500000 in
theorem PEqualNP.Outside.L_lib_3120 : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
∀ m : ℕ,
  let len := 2*m+1
  let n := len+1
  let V := Fin n
  let E := V × V
  ∀ s l t r : V, s ≠ l → t ≠ r →
  let F := Finset.univ.filter (fun D : Finset E =>
    D.card = 2*len ∧ ∃ f : (Fin 2 × Fin (len+1)) ≃ (V ⊕ V),
      f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
      ((f (0,Fin.last len) = Sum.inr t ∧ f (1,Fin.last len) = Sum.inr r) ∨
       (f (0,Fin.last len) = Sum.inr r ∧ f (1,Fin.last len) = Sum.inr t)) ∧
      ∀ (j : Fin 2) (i : Fin len), ∃ e ∈ D,
        (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
        (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1))
  let good := fun D : Finset E =>
    ∃ (c p : Fin 3) (left right : V → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
      (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2
  ∀ q : ℕ, 64 ≤ q → 48*q+8 ≤ n →
    let B := Fin q
    let cut := fun (π : Equiv.Perm B) (S : Finset B) => (Finset.univ.filter
      (fun i : B => ¬ (π i ∈ S ↔ π (finRotate q i) ∈ S))).card
    ∃ (π : Equiv.Perm B) (bank : E → B) (H : Finset (Finset E)),
      (∀ name, n*n ≤ 2*q*(Finset.univ.filter (fun z : E => bank z = name)).card) ∧
      H ⊆ F ∧ H.card = 16^q ∧
      let mask := fun (name : B) (D : Finset E) => D.filter (fun z => bank z = name)
      (∀ name, (H.image (mask name)).card = 16) ∧
      let runs := fun (orders : ℕ → Equiv.Perm B) (T h seeds : ℕ)
        (ans : Fin seeds → Finset E → Bool) =>
        ∃ (init : Fin seeds → Fin h) (step : Fin seeds → ℕ → B → Fin h → Finset E → Fin h)
          (read : Fin seeds → Fin h → Bool), ∀ u, ∀ D ∈ H, ans u D = read u
            ((List.range T).foldl (fun z k => (List.finRange q).foldl
              (fun y i => step u k i y (mask (orders k i) D)) z) (init u))
      let truth := fun (_ : Fin 1) (D : Finset E) => decide (good D)
      let accurate := fun (seeds : ℕ) (ans : Fin seeds → Finset E → Bool) =>
        3*(seeds*H.card) ≤ 4*(∑ u : Fin seeds, (H.filter
          (fun D => ans u D = true ↔ good D)).card)
      runs (fun k => if k=0 then 1 else π) 2 8 1 truth ∧
      ∀ σ : Equiv.Perm B,
        let width := (Finset.range (q+1)).sup (fun j =>
          let S := Finset.univ.filter (fun b : B => (σ.symm b).val < j)
          cut 1 S + cut π S)
        q/32 < width ∧
        (∀ T w : ℕ, 0 < T → 0 < w → width ≤ T*w →
          runs (fun _ => σ) T (2^(w+1)) 1 truth) ∧
        (∀ T w seeds : ℕ, 0 < T → 0 < seeds → ∀ ans,
          runs (fun _ => σ) T (2^w) seeds ans → accurate seeds ans →
          width ≤ (2*T-1)*w+2) ∧
        (∀ (τ : Equiv.Perm B) (w seeds : ℕ), 0 < seeds → ∀ ans,
          runs (fun k => if k=0 then σ else τ) 2 (2^w) seeds ans → accurate seeds ans →
          let pos := fun i : B => (σ.symm (τ i)).val
          let travel := ∑ i : B, if i.val+1 < q then
            max (pos i) (pos (finRotate q i)) - min (pos i) (pos (finRotate q i)) else 0
          (q/3)*(q/32+1-2) ≤ w*(2*(q-1)+travel))) := by
  intro m len n VV E s l t r sl tr F good q hq hn
  have odd : len % 2 = 1 := by dsimp [len]; omega
  classical
  have family_eq : F = PathTerminal3131.postedFamily s l t r := by
    ext D
    simp only [F, PathTerminal3131.postedFamily, Finset.mem_filter, Finset.mem_univ, true_and]
    apply Iff.of_eq
    congr! (config := .unfoldSameFun)
  rw [family_eq]
  have result := PathFinal3120.prove odd s l t r sl tr q hq hn
  dsimp only [PathWitness3120.Goal] at result
  dsimp only [good]
  convert! result using 1
  congr! (config := .unfoldSameFun)
