import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_560

open Finset

lemma sum_powerset_insert' {α : Type*} [DecidableEq α] (a : α) (s : Finset α) (ha : a ∉ s)
    (F : Finset α → ℝ) :
    ∑ P ∈ (insert a s).powerset, F P = ∑ P ∈ s.powerset, (F P + F (insert a P)) := by
  rw [sum_powerset_insert ha, sum_add_distrib]

lemma mgf {α : Type*} [DecidableEq α] (t : ℝ) (c : α → ℝ) (s : Finset α) :
    ∀ f : Finset α → ℝ,
      (∀ a ∈ s, ∀ P, P ⊆ s → |f (insert a P) - f P| ≤ c a) →
      ∑ P ∈ s.powerset, Real.exp (t * f P) ≤
        2 ^ s.card * Real.exp (t * ((∑ P ∈ s.powerset, f P) / 2 ^ s.card)
          + t ^ 2 / 8 * ∑ a ∈ s, c a ^ 2) := by
  induction s using Finset.induction_on with
  | empty => intro f _; simp
  | insert a s ha ih =>
    intro f hf
    set g : Finset α → ℝ := fun P => (f P + f (insert a P)) / 2 with hg
    have hgb : ∀ b ∈ s, ∀ P, P ⊆ s → |g (insert b P) - g P| ≤ c b := by
      intro b hb P hP
      have h1 := hf b (mem_insert_of_mem hb) P (hP.trans (subset_insert _ _))
      have h2 := hf b (mem_insert_of_mem hb) (insert a P) (insert_subset_insert _ hP)
      rw [Finset.insert_comm] at h2
      rw [abs_le] at h1 h2 ⊢
      simp only [hg]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have step : ∀ P ∈ s.powerset,
        Real.exp (t * f P) + Real.exp (t * f (insert a P)) ≤
          Real.exp (t * g P) * (2 * Real.exp (t ^ 2 / 8 * c a ^ 2)) := by
      intro P hP
      rw [mem_powerset] at hP
      have h1 := hf a (mem_insert_self _ _) P (hP.trans (subset_insert _ _))
      set d := (f (insert a P) - f P) / 2 with hd
      have e1 : t * f P = t * g P + -(t * d) := by simp only [hg, hd]; ring
      have e2 : t * f (insert a P) = t * g P + t * d := by simp only [hg, hd]; ring
      have hc : Real.exp (t * d) + Real.exp (-(t * d)) = 2 * Real.cosh (t * d) := by
        rw [Real.cosh_eq]; ring
      rw [e1, e2, Real.exp_add, Real.exp_add, ← mul_add, add_comm (Real.exp (-(t * d))), hc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.2 ?_)
      have h3 : d ^ 2 ≤ (c a / 2) ^ 2 := by
        apply sq_le_sq'
        · rw [abs_le] at h1; rw [hd]; linarith [h1.1]
        · rw [abs_le] at h1; rw [hd]; linarith [h1.2]
      have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg t)
      nlinarith [h4]
    have hmean : (∑ P ∈ (insert a s).powerset, f P) / 2 ^ (insert a s).card
        = (∑ P ∈ s.powerset, g P) / 2 ^ s.card := by
      rw [sum_powerset_insert' a s ha, card_insert_of_notMem ha]
      simp only [hg]
      rw [← sum_div, pow_succ]
      ring
    rw [sum_powerset_insert' a s ha]
    refine (sum_le_sum step).trans ?_
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right (ih g hgb) (by positivity)).trans (le_of_eq ?_)
    rw [hmean, card_insert_of_notMem ha, sum_insert ha, pow_succ (2:ℝ), mul_add (t ^ 2 / 8),
      Real.exp_add, Real.exp_add, Real.exp_add]
    ring

lemma tail {α : Type*} [DecidableEq α] [Fintype α] (c : α → ℝ) (f : Finset α → ℝ)
    (hf : ∀ a P, |f (insert a P) - f P| ≤ c a) (μ lam V : ℝ)
    (hμ : ∑ P : Finset α, f P = μ * 2 ^ Fintype.card α)
    (hV : ∑ a, c a ^ 2 ≤ V) (hV0 : 0 < V) (hlam : 0 ≤ lam) :
    ((univ.filter (fun P : Finset α => lam ≤ f P - μ)).card : ℝ) ≤
      2 ^ Fintype.card α * Real.exp (-(2 * lam ^ 2 / V)) := by
  set t := 4 * lam / V with ht
  have ht0 : 0 ≤ t := by positivity
  have h := mgf t c (univ : Finset α) f (fun a _ P _ => hf a P)
  rw [powerset_univ, card_univ, hμ, mul_div_cancel_right₀ _ (by positivity)] at h
  have h1 : ((univ.filter (fun P : Finset α => lam ≤ f P - μ)).card : ℝ)
      * Real.exp (t * (μ + lam)) ≤ ∑ P : Finset α, Real.exp (t * f P) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun P hP => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (Real.exp_pos _).le))
    have := (mem_filter.1 hP).2
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) ht0)
  have h2 : t * μ + t ^ 2 / 8 * ∑ a, c a ^ 2 ≤ -(2 * lam ^ 2 / V) + t * (μ + lam) := by
    have h3 := mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ t ^ 2 / 8)
    have h4 : t ^ 2 / 8 * V = -(2 * lam ^ 2 / V) + t * lam := by
      rw [ht]; field_simp; ring
    rw [mul_add t]
    linarith
  have h5 := h1.trans (h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) (by positivity)))
  rw [Real.exp_add, ← mul_assoc] at h5
  exact le_of_mul_le_mul_right h5 (Real.exp_pos _)

abbrev Tr (m : ℕ) := Fin m × Fin m × Fin m

def D (m : ℕ) : Finset (Tr m) :=
  univ.filter (fun z => z.1 ≠ z.2.1 ∧ z.2.1 ≠ z.2.2 ∧ z.2.2 ≠ z.1)

lemma card_D (m : ℕ) : (D m).card = m * (m-1) * (m-2) := by
  have h : (D m).card = ((univ : Finset (Fin m)).offDiag.sigma
      (fun p => univ \ {p.1, p.2})).card := by
    refine card_bij' (fun z _ => ⟨(z.1, z.2.1), z.2.2⟩) (fun w _ => (w.1.1, w.1.2, w.2))
      ?_ ?_ ?_ ?_
    · intro z hz
      simp only [D, mem_filter, mem_univ, true_and] at hz
      simp only [mem_sigma, mem_offDiag, mem_univ, true_and, mem_sdiff, mem_insert,
        mem_singleton, not_or]
      exact ⟨hz.1, hz.2.2, Ne.symm hz.2.1⟩
    · intro w hw
      simp only [mem_sigma, mem_offDiag, mem_univ, true_and, mem_sdiff, mem_insert,
        mem_singleton, not_or] at hw
      simp only [D, mem_filter, mem_univ, true_and]
      exact ⟨hw.1, Ne.symm hw.2.2, hw.2.1⟩
    · intro z _; rfl
    · intro w _; rfl
  have h2 : ∀ p ∈ (univ : Finset (Fin m)).offDiag, (univ \ {p.1, p.2}).card = m - 2 := by
    intro p hp
    rw [card_sdiff_of_subset (subset_univ _), card_pair (mem_offDiag.1 hp).2.2, card_univ,
      Fintype.card_fin]
  rw [h, card_sigma, sum_congr rfl h2, sum_const, offDiag_card, card_univ, Fintype.card_fin,
    smul_eq_mul, Nat.mul_sub_one]

variable {n m : ℕ}

def c1 (u v : Fin m → Fin n) (z : Tr m) : Fin n × Fin n := (u z.1, v z.2.1)
def c2 (u v : Fin m → Fin n) (z : Tr m) : Fin n × Fin n := (u z.2.1, v z.2.2)
def c3 (u v : Fin m → Fin n) (z : Tr m) : Fin n × Fin n := (u z.2.2, v z.1)

def cells (u v : Fin m → Fin n) (z : Tr m) : Finset (Fin n × Fin n) :=
  {c1 u v z, c2 u v z, c3 u v z}

abbrev hit (u v : Fin m → Fin n) (b : Bool) (P : Finset (Fin n × Fin n)) (z : Tr m) : Prop :=
  (c1 u v z ∈ P ↔ b = true) ∧ (c2 u v z ∈ P ↔ b = true) ∧ (c3 u v z ∈ P ↔ b = true)

def cnt (u v : Fin m → Fin n) (b : Bool) (P : Finset (Fin n × Fin n)) : ℕ :=
  ((D m).filter (hit u v b P)).card

lemma card_cells (u v : Fin m → Fin n) (hu : Function.Injective u) (z : Tr m) (hz : z ∈ D m) :
    (cells u v z).card = 3 := by
  simp only [D, mem_filter, mem_univ, true_and] at hz
  rw [card_eq_three]
  refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
  · exact fun h => hz.1 (hu (congrArg Prod.fst h))
  · exact fun h => hz.2.2 (hu (congrArg Prod.fst h)).symm
  · exact fun h => hz.2.1 (hu (congrArg Prod.fst h))

lemma count_hit (u v : Fin m → Fin n) (hu : Function.Injective u) (b : Bool) (z : Tr m)
    (hz : z ∈ D m) :
    (univ.filter (fun P => hit u v b P z)).card * 8 = 2 ^ Fintype.card (Fin n × Fin n) := by
  set S := cells u v z with hS
  have hS3 : S.card = 3 := card_cells u v hu z hz
  have hle : 3 ≤ Fintype.card (Fin n × Fin n) := hS3 ▸ card_le_univ S
  have hrest : (univ \ S).powerset.card = 2 ^ (Fintype.card (Fin n × Fin n) - 3) := by
    rw [card_powerset, card_sdiff_of_subset (subset_univ _), card_univ, hS3]
  have key : (univ.filter (fun P => hit u v b P z)).card = (univ \ S).powerset.card := by
    cases b with
    | false =>
      congr 1
      ext P
      have : P ⊆ univ \ S ↔ Disjoint S P := by
        rw [subset_sdiff, disjoint_comm]; simp
      rw [mem_filter, mem_powerset, this]
      simp [hit, hS, cells]
    | true =>
      have e : univ.filter (fun P => hit u v true P z) =
          univ.filter (fun P => S ⊆ P) := by
        ext P
        simp [hit, hS, cells, insert_subset_iff]
      rw [e]
      refine card_bij' (fun P _ => P \ S) (fun Q _ => Q ∪ S) ?_ ?_ ?_ ?_
      · intro P _
        exact mem_powerset.2 (sdiff_subset_sdiff (subset_univ _) (Subset.refl _))
      · intro Q _
        exact mem_filter.2 ⟨mem_univ _, subset_union_right⟩
      · intro P hP
        exact sdiff_union_of_subset (mem_filter.1 hP).2
      · intro Q hQ
        rw [mem_powerset, subset_sdiff] at hQ
        exact union_sdiff_cancel_right hQ.2
  rw [key, hrest, show (8:ℕ) = 2 ^ 3 by norm_num, ← pow_add, Nat.sub_add_cancel hle]

lemma sum_cnt (u v : Fin m → Fin n) (hu : Function.Injective u) (b : Bool) :
    ∑ P : Finset (Fin n × Fin n), (cnt u v b P : ℝ) =
      ((D m).card : ℝ) / 8 * 2 ^ Fintype.card (Fin n × Fin n) := by
  have h : (∑ P : Finset (Fin n × Fin n), cnt u v b P) * 8 =
      (D m).card * 2 ^ Fintype.card (Fin n × Fin n) := by
    have e : ∑ P : Finset (Fin n × Fin n), cnt u v b P =
        ∑ z ∈ D m, (univ.filter (fun P => hit u v b P z)).card := by
      simp only [cnt, card_filter]
      rw [sum_comm]
    rw [e, sum_mul, sum_congr rfl (fun z hz => count_hit u v hu b z hz), sum_const, smul_eq_mul]
  have h' := congrArg (fun k : ℕ => (k : ℝ)) h
  push_cast at h'
  linarith

def wt (u v : Fin m → Fin n) (a : Fin n × Fin n) : ℕ :=
  ((D m).filter (fun z => a ∈ cells u v z)).card

lemma cnt_diff (u v : Fin m → Fin n) (b : Bool) (a : Fin n × Fin n)
    (P : Finset (Fin n × Fin n)) :
    |(cnt u v b (insert a P) : ℝ) - cnt u v b P| ≤ wt u v a := by
  have key : ∀ Q R : Finset (Fin n × Fin n), (∀ x, x ≠ a → (x ∈ Q ↔ x ∈ R)) →
      cnt u v b Q ≤ cnt u v b R + wt u v a := by
    intro Q R h
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro z hz
    rw [mem_filter] at hz
    rw [mem_union, mem_filter, mem_filter]
    by_cases ha : a ∈ cells u v z
    · exact Or.inr ⟨hz.1, ha⟩
    · refine Or.inl ⟨hz.1, ?_⟩
      simp only [cells, mem_insert, mem_singleton, not_or] at ha
      have h1 := h _ (Ne.symm ha.1)
      have h2 := h _ (Ne.symm ha.2.1)
      have h3 := h _ (Ne.symm ha.2.2)
      have := hz.2
      unfold hit at this ⊢
      rwa [h1, h2, h3] at this
  have hx : ∀ x, x ≠ a → (x ∈ insert a P ↔ x ∈ P) := fun x hx => by
    rw [mem_insert]; exact or_iff_right hx
  have h1 := key _ _ hx
  have h2 := key _ _ (fun x h => (hx x h).symm)
  have h1' : (cnt u v b (insert a P) : ℝ) ≤ cnt u v b P + wt u v a := by exact_mod_cast h1
  have h2' : (cnt u v b P : ℝ) ≤ cnt u v b (insert a P) + wt u v a := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

lemma card_le_m (s : Finset (Tr m)) (g : Tr m → Fin m)
    (h : ∀ x ∈ s, ∀ y ∈ s, g x = g y → x = y) : s.card ≤ m := by
  have := card_le_card_of_injOn g (t := univ) (fun _ _ => mem_univ _)
    (fun x hx y hy e => h x hx y hy e)
  simpa using this

lemma wt_le (u v : Fin m → Fin n) (hu : Function.Injective u) (hv : Function.Injective v)
    (a : Fin n × Fin n) : wt u v a ≤ 3 * m := by
  have h1 : ((D m).filter (fun z => c1 u v z = a)).card ≤ m := by
    refine card_le_m _ (fun z => z.2.2) ?_
    intro x hx y hy e
    have h := (mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm
    simp only [c1, Prod.mk.injEq] at h
    exact Prod.ext (hu h.1) (Prod.ext (hv h.2) e)
  have h2 : ((D m).filter (fun z => c2 u v z = a)).card ≤ m := by
    refine card_le_m _ (fun z => z.1) ?_
    intro x hx y hy e
    have h := (mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm
    simp only [c2, Prod.mk.injEq] at h
    exact Prod.ext e (Prod.ext (hu h.1) (hv h.2))
  have h3 : ((D m).filter (fun z => c3 u v z = a)).card ≤ m := by
    refine card_le_m _ (fun z => z.2.1) ?_
    intro x hx y hy e
    have h := (mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm
    simp only [c3, Prod.mk.injEq] at h
    exact Prod.ext (hv h.2) (Prod.ext e (hu h.1))
  have hsub : (D m).filter (fun z => a ∈ cells u v z) ⊆
      (D m).filter (fun z => c1 u v z = a) ∪ (D m).filter (fun z => c2 u v z = a)
        ∪ (D m).filter (fun z => c3 u v z = a) := by
    intro z hz
    simp only [cells, mem_filter, mem_insert, mem_singleton] at hz
    simp only [mem_union, mem_filter]
    rcases hz with ⟨hz, h | h | h⟩
    · exact Or.inl (Or.inl ⟨hz, h.symm⟩)
    · exact Or.inl (Or.inr ⟨hz, h.symm⟩)
    · exact Or.inr ⟨hz, h.symm⟩
  have := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  unfold wt
  omega

lemma sum_wt (u v : Fin m → Fin n) : ∑ a, wt u v a ≤ 3 * m ^ 3 := by
  have e : ∑ a, wt u v a = ∑ z ∈ D m, (cells u v z).card := by
    simp only [wt, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [← card_filter, filter_univ_mem]
  have hD : (D m).card ≤ m ^ 3 := by
    refine (card_le_univ _).trans (le_of_eq ?_)
    simp [Fintype.card_prod]; ring
  rw [e]
  refine (sum_le_card_nsmul _ _ 3 (fun z _ => card_le_three)).trans ?_
  rw [smul_eq_mul]
  omega

lemma sum_wt_sq (u v : Fin m → Fin n) (hu : Function.Injective u) (hv : Function.Injective v) :
    ∑ a, (wt u v a : ℝ) ^ 2 ≤ 9 * (m:ℝ) ^ 4 := by
  have h : ∑ a, wt u v a ^ 2 ≤ 9 * m ^ 4 := by
    have h1 : ∑ a, wt u v a ^ 2 ≤ ∑ a, 3 * m * wt u v a := by
      refine sum_le_sum fun a _ => ?_
      rw [sq]
      exact Nat.mul_le_mul_right _ (wt_le u v hu hv a)
    rw [← mul_sum] at h1
    refine h1.trans ((Nat.mul_le_mul_left _ (sum_wt u v)).trans (le_of_eq (by ring)))
  exact_mod_cast h

noncomputable def bad (u v : Fin m → Fin n) (b : Bool) : Finset (Finset (Fin n × Fin n)) :=
  univ.filter (fun P => ¬ |8 * (cnt u v b P : ℝ) - ((D m).card : ℝ)| ≤
    48 * (m : ℝ)^2 * Real.sqrt ((m : ℝ) * Real.log (n + 2 : ℝ)))

lemma card_bad (u v : Fin m → Fin n) (hu : Function.Injective u) (hv : Function.Injective v)
    (hm : 0 < m) (b : Bool) :
    ((bad u v b).card : ℝ) ≤
      2 * (2 ^ Fintype.card (Fin n × Fin n) * (((n:ℝ) + 2) ^ (8 * m))⁻¹) := by
  set L := Real.log (n + 2 : ℝ) with hL
  have hn2 : (0:ℝ) < n + 2 := by positivity
  have hL0 : 0 ≤ L := Real.log_nonneg (by
    have : (0:ℝ) ≤ n := Nat.cast_nonneg _
    linarith)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  set lam := 6 * (m : ℝ)^2 * Real.sqrt ((m : ℝ) * L) with hlam
  have hlam0 : 0 ≤ lam := by positivity
  set V := 9 * (m:ℝ) ^ 4 with hV
  have hV0 : 0 < V := by positivity
  have hexp : Real.exp (-(2 * lam ^ 2 / V)) = (((n:ℝ) + 2) ^ (8 * m))⁻¹ := by
    have : 2 * lam ^ 2 / V = ((8 * m : ℕ) : ℝ) * L := by
      rw [hlam, hV, mul_pow, Real.sq_sqrt (mul_nonneg hm'.le hL0)]
      push_cast
      field_simp
      ring
    rw [this, Real.exp_neg, Real.exp_nat_mul, hL, Real.exp_log hn2]
  set μ := ((D m).card : ℝ) / 8 with hμ
  have up := tail (fun a => (wt u v a : ℝ)) (fun P => (cnt u v b P : ℝ))
    (fun a P => cnt_diff u v b a P) μ lam V (sum_cnt u v hu b) (sum_wt_sq u v hu hv) hV0 hlam0
  have dn := tail (fun a => (wt u v a : ℝ)) (fun P => -(cnt u v b P : ℝ))
    (fun a P => by
      have := cnt_diff u v b a P
      rw [abs_sub_comm] at this
      rwa [neg_sub_neg]) (-μ) lam V
    (by rw [sum_neg_distrib, sum_cnt u v hu b, neg_mul]) (sum_wt_sq u v hu hv) hV0 hlam0
  rw [hexp] at up dn
  have hsub : bad u v b ⊆ univ.filter (fun P => lam ≤ (cnt u v b P : ℝ) - μ) ∪
      univ.filter (fun P => lam ≤ -(cnt u v b P : ℝ) - -μ) := by
    intro P hP
    have h := (mem_filter.1 hP).2
    rw [mem_union, mem_filter, mem_filter]
    simp only [mem_univ, true_and]
    by_contra hc
    rw [not_or, not_le, not_le] at hc
    apply h
    have e : 48 * (m : ℝ)^2 * Real.sqrt ((m : ℝ) * L) = 8 * lam := by rw [hlam]; ring
    rw [e, abs_le]
    have e2 : ((D m).card : ℝ) = 8 * μ := by rw [hμ]; ring
    rw [e2]
    constructor <;> linarith [hc.1, hc.2]
  have := (card_le_card hsub).trans (card_union_le _ _)
  have this' : ((bad u v b).card : ℝ) ≤
      ((univ.filter (fun P => lam ≤ (cnt u v b P : ℝ) - μ)).card : ℝ) +
      ((univ.filter (fun P => lam ≤ -(cnt u v b P : ℝ) - -μ)).card : ℝ) := by
    exact_mod_cast this
  linarith

def inj (n m : ℕ) : Finset (Fin m → Fin n) := univ.filter (fun u => Function.Injective u)

noncomputable def allBad (n : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  (Icc 3 n).biUnion (fun m => (inj n m ×ˢ (inj n m ×ˢ (univ : Finset Bool))).biUnion
    (fun w => bad w.1 w.2.1 w.2.2))

lemma card_allBad (n : ℕ) :
    4 * (allBad n).card ≤ 2 ^ Fintype.card (Fin n × Fin n) := by
  set N := Fintype.card (Fin n × Fin n) with hN
  set x : ℝ := (n:ℝ) + 2 with hx
  have hx2 : 2 ≤ x := by
    have : (0:ℝ) ≤ n := Nat.cast_nonneg _
    rw [hx]; linarith
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlevel : ∀ m ∈ Icc 3 n,
      (((inj n m ×ˢ (inj n m ×ˢ (univ : Finset Bool))).biUnion
        (fun w => bad w.1 w.2.1 w.2.2)).card : ℝ) ≤ 4 * 2 ^ N * (x ^ 17)⁻¹ := by
    intro m hm
    rw [mem_Icc] at hm
    have h1 : (((inj n m ×ˢ (inj n m ×ˢ (univ : Finset Bool))).biUnion
        (fun w => bad w.1 w.2.1 w.2.2)).card : ℝ) ≤
        ∑ w ∈ inj n m ×ˢ (inj n m ×ˢ (univ : Finset Bool)),
          ((bad w.1 w.2.1 w.2.2).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    have h2 : ∀ w ∈ inj n m ×ˢ (inj n m ×ˢ (univ : Finset Bool)),
        ((bad w.1 w.2.1 w.2.2).card : ℝ) ≤ 2 * (2 ^ N * (x ^ (8 * m))⁻¹) := by
      intro w hw
      rw [mem_product, mem_product] at hw
      exact card_bad _ _ (mem_filter.1 hw.1).2 (mem_filter.1 hw.2.1).2 (by omega) _
    have h3 : ((inj n m ×ˢ (inj n m ×ˢ (univ : Finset Bool))).card : ℝ) ≤ 2 * x ^ (2 * m) := by
      have hi : (inj n m).card ≤ n ^ m := by
        refine (card_le_univ _).trans (le_of_eq ?_)
        simp
      have : (inj n m ×ˢ (inj n m ×ˢ (univ : Finset Bool))).card ≤ 2 * n ^ (2 * m) := by
        rw [card_product, card_product, card_univ, Fintype.card_bool]
        refine (Nat.mul_le_mul hi (Nat.mul_le_mul_right 2 hi)).trans (le_of_eq ?_)
        rw [two_mul m, pow_add]; ring
      have h' : ((inj n m ×ˢ (inj n m ×ˢ (univ : Finset Bool))).card : ℝ) ≤
          2 * (n:ℝ) ^ (2 * m) := by exact_mod_cast this
      refine h'.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by rw [hx]; linarith) _
    have h4 := sum_le_card_nsmul _ _ _ h2
    rw [nsmul_eq_mul] at h4
    refine h1.trans (h4.trans ((mul_le_mul_of_nonneg_right h3 (by positivity)).trans ?_))
    have e : x ^ (8 * m) = x ^ (2 * m) * x ^ (6 * m) := by rw [← pow_add]; congr 1; omega
    have e2 : 2 * x ^ (2 * m) * (2 * (2 ^ N * (x ^ (8 * m))⁻¹))
        = 4 * 2 ^ N * (x ^ (6 * m))⁻¹ := by
      rw [e, mul_inv]
      have : x ^ (2 * m) ≠ 0 := (pow_pos hx0 _).ne'
      field_simp
      ring
    rw [e2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact inv_anti₀ (pow_pos hx0 _) (pow_le_pow_right₀ hx1 (by omega))
  have htot : ((allBad n).card : ℝ) ≤ n * (4 * 2 ^ N * (x ^ 17)⁻¹) := by
    have h1 : ((allBad n).card : ℝ) ≤ ∑ m ∈ Icc 3 n,
        (((inj n m ×ˢ (inj n m ×ˢ (univ : Finset Bool))).biUnion
          (fun w => bad w.1 w.2.1 w.2.2)).card : ℝ) := by
      unfold allBad
      exact_mod_cast card_biUnion_le
    have h2 := sum_le_card_nsmul _ _ _ hlevel
    rw [nsmul_eq_mul] at h2
    refine h1.trans (h2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
    have : (Icc 3 n).card ≤ n := by rw [Nat.card_Icc]; omega
    exact_mod_cast this
  have hfin : 4 * ((allBad n).card : ℝ) ≤ 2 ^ N := by
    have h16 : 16 * (n:ℝ) ≤ x ^ 17 := by
      have h : (16:ℝ) ≤ x ^ 16 := by
        have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hx2 16
        refine le_trans (by norm_num) this
      rw [pow_succ]
      exact mul_le_mul h (by rw [hx]; linarith) (Nat.cast_nonneg _) (by positivity)
    have h : 16 * (n:ℝ) * (x ^ 17)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (pow_pos hx0 _)]
      exact h16
    have h' := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2 ^ N)
    nlinarith [htot, h']
  exact_mod_cast hfin

lemma arith (a b e d : ℕ) (h1 : 4 * d ≤ a) (h2 : a - d ≤ e) (h3 : e ≤ b) :
    3 * a ≤ 4 * b := by
  omega

lemma good_of {n : ℕ} (P : Finset (Fin n × Fin n)) (hP : P ∉ allBad n)
    (σ : Equiv.Perm (Fin n)) (U : Finset (Fin n)) (c : Bool)
    (p : Fin n × Fin n × Fin n → Prop) [DecidablePred p]
    (hp : ∀ i j k, p (i, j, k) ↔ i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
        ((i, σ j) ∈ P ↔ c = true) ∧ ((j, σ k) ∈ P ↔ c = true) ∧ ((k, σ i) ∈ P ↔ c = true)) :
    |8 * (((U ×ˢ (U ×ˢ U)).filter p).card : ℝ)
        - ((U.card * (U.card - 1) * (U.card - 2) : ℕ) : ℝ)| ≤
      ((48 : ℕ) : ℝ) * (U.card : ℝ)^2 *
        Real.sqrt ((U.card : ℝ) * Real.log (n + 2 : ℝ)) := by
  set m := U.card with hmU
  let u : Fin m → Fin n := fun i => (U.equivFin.symm i).1
  let v : Fin m → Fin n := fun i => σ (u i)
  have hu : Function.Injective u := fun a b h => U.equivFin.symm.injective (Subtype.ext h)
  have hv : Function.Injective v := fun a b h => hu (σ.injective h)
  have humem : ∀ i, u i ∈ U := fun i => (U.equivFin.symm i).2
  have husurj : ∀ x ∈ U, ∃ i, u i = x := fun x hx =>
    ⟨U.equivFin ⟨x, hx⟩, by simp [u]⟩
  have hT : cnt u v c P = ((U ×ˢ (U ×ˢ U)).filter p).card := by
    refine card_bij (fun z _ => (u z.1, u z.2.1, u z.2.2)) ?_ ?_ ?_
    · intro z hz
      rw [mem_filter] at hz
      have hd := (mem_filter.1 hz.1).2
      refine mem_filter.2 ⟨?_, ?_⟩
      · exact mem_product.2 ⟨humem _, mem_product.2 ⟨humem _, humem _⟩⟩
      · exact (hp _ _ _).2 ⟨hu.ne hd.1, hu.ne hd.2.1, hu.ne hd.2.2, hz.2⟩
    · intro a _ b _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (hu h.1) (Prod.ext (hu h.2.1) (hu h.2.2))
    · rintro ⟨x, y, z⟩ hw
      rw [mem_filter, mem_product, mem_product, hp] at hw
      obtain ⟨⟨h1, h2, h3⟩, d1, d2, d3, hh⟩ := hw
      obtain ⟨i, rfl⟩ := husurj _ h1
      obtain ⟨j, rfl⟩ := husurj _ h2
      obtain ⟨k, rfl⟩ := husurj _ h3
      refine ⟨(i, j, k), ?_, rfl⟩
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_, ?_, ?_⟩, hh⟩
      · exact fun e => d1 (congrArg u e)
      · exact fun e => d2 (congrArg u e)
      · exact fun e => d3 (congrArg u e)
  rw [← hT, ← card_D m, Nat.cast_ofNat]
  by_cases hm : 3 ≤ m
  · by_contra hc
    apply hP
    have hmn : m ≤ n := by
      have := card_le_univ U
      rwa [Fintype.card_fin] at this
    refine mem_biUnion.2 ⟨m, mem_Icc.2 ⟨hm, hmn⟩, ?_⟩
    refine mem_biUnion.2 ⟨(u, v, c), ?_, ?_⟩
    · exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, hu⟩,
        mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, hv⟩, mem_univ _⟩⟩
    · exact mem_filter.2 ⟨mem_univ _, hc⟩
  · have h0 : (D m).card = 0 := by
      rw [card_D]
      have : m - 2 = 0 := by omega
      rw [this, Nat.mul_zero]
    have h1 : cnt u v c P = 0 := by
      have : cnt u v c P ≤ (D m).card := card_filter_le _ _
      omega
    rw [h0, h1]
    simp only [Nat.cast_zero, mul_zero, sub_zero, abs_zero]
    positivity

end PEqualNP.Outside.L_pcx_560

theorem PEqualNP.Outside.L_pcx_560 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∃ K : Nat, ∀ n : Nat,
  let V := Fin n
  let masks := (Finset.univ : Finset (Finset (V × V)))
  let good := fun (P : Finset (V × V)) =>
    ∀ (σ : Equiv.Perm V) (U : Finset V) (c : Bool),
      let m := U.card
      let T := ((U ×ˢ (U ×ˢ U)).filter (fun z =>
        let i := z.1
        let j := z.2.1
        let k := z.2.2
        i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
        ((i, σ j) ∈ P ↔ c = true) ∧ ((j, σ k) ∈ P ↔ c = true) ∧
        ((k, σ i) ∈ P ↔ c = true))).card
      |8 * (T : ℝ) - ((m * (m-1) * (m-2) : Nat) : ℝ)| ≤
        (K : ℝ) * (m : ℝ)^2 * Real.sqrt ((m : ℝ) * Real.log (n + 2 : ℝ))
  3 * masks.card ≤ 4 * (masks.filter good).card := by
  refine ⟨48, fun n => ?_⟩
  intro V masks good
  let _inst : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  have hsub : masks \ PEqualNP.Outside.L_pcx_560.allBad n ⊆ masks.filter good := by
    intro P hP
    rw [Finset.mem_sdiff] at hP
    refine Finset.mem_filter.2 ⟨hP.1, ?_⟩
    intro σ U c m T
    exact PEqualNP.Outside.L_pcx_560.good_of P hP.2 σ U c _ (fun _ _ _ => Iff.rfl)
  have h1 := PEqualNP.Outside.L_pcx_560.card_allBad n
  have h2 : masks.card = 2 ^ Fintype.card (Fin n × Fin n) := Fintype.card_finset
  have h3 := Finset.card_le_card hsub
  have h4 := Finset.le_card_sdiff (PEqualNP.Outside.L_pcx_560.allBad n) masks
  exact PEqualNP.Outside.L_pcx_560.arith _ _ _ _ (h2 ▸ h1) h4 h3
