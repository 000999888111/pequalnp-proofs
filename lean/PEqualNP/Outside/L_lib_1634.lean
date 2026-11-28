import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1634_aux

def pop : ℕ → ℕ
  | 0 => 0
  | n + 1 => ((n + 1) % 2) + pop ((n + 1) / 2)

lemma pop_zero : pop 0 = 0 := by simp [pop]

lemma pop_eq (n : ℕ) : pop n = n % 2 + pop (n / 2) := by
  cases n with
  | zero => simp [pop]
  | succ m => rw [pop]

lemma pop_two_mul (k : ℕ) : pop (2 * k) = pop k := by
  rw [pop_eq]; simp

lemma pop_two_mul_add_one (k : ℕ) : pop (2 * k + 1) = pop k + 1 := by
  rw [pop_eq]
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  rw [h1, h2]; omega

def F (m : ℕ) : ℕ := ∑ j ∈ Finset.range m, pop j

lemma F_zero : F 0 = 0 := rfl
lemma F_one : F 1 = 0 := by simp [F, pop]

lemma F_succ (m : ℕ) : F (m + 1) = F m + pop m := by
  simp [F, Finset.sum_range_succ]

lemma F_two_mul (k : ℕ) : F (2 * k) = 2 * F k + k := by
  induction k with
  | zero => simp [F]
  | succ m ih =>
    have h1 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h1, F_succ, F_succ, ih, pop_two_mul, pop_two_mul_add_one, F_succ]
    omega

lemma F_two_mul_add_one (k : ℕ) : F (2 * k + 1) = F k + F (k + 1) + k := by
  rw [F_succ, F_two_mul, pop_two_mul, F_succ]
  omega

lemma F_pow_two (t : ℕ) : 2 * F (2 ^ t) = t * 2 ^ t := by
  induction t with
  | zero => simp [F_one]
  | succ m ih =>
    rw [pow_succ', F_two_mul]
    have : 2 * (2 * F (2 ^ m) + 2 ^ m) = 2 * (2 * F (2 ^ m)) + 2 * 2 ^ m := by ring
    rw [this, ih]
    ring

lemma F_pow_two_succ (s : ℕ) : F (2 ^ (s + 1)) = (s + 1) * 2 ^ s := by
  have h := F_pow_two (s + 1)
  have hp : 2 ^ (s + 1) = 2 * 2 ^ s := pow_succ' 2 s
  rw [hp] at h
  have : 2 * F (2 * 2 ^ s) = 2 * ((s + 1) * 2 ^ s) := by linarith
  have h2 := Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) this
  rwa [hp]

lemma pop_complement (t j : ℕ) (hj : j < 2 ^ t) : pop (2 ^ t - 1 - j) + pop j = t := by
  induction t generalizing j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0; simp [pop]
  | succ m ih =>
    have hp : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
    have h1 : 2 ^ (m + 1) - 1 - j = 2 * (2 ^ m - 1 - j / 2) + (1 - j % 2) := by omega
    rw [h1]
    by_cases hmod : j % 2 = 0
    · have hj2 : j = 2 * (j / 2) := by omega
      have hdiv : j / 2 < 2 ^ m := by omega
      rw [hmod]
      have h1' : 2 * (2 ^ m - 1 - j / 2) + (1 - 0) = 2 * (2 ^ m - 1 - j / 2) + 1 := by omega
      rw [h1', pop_two_mul_add_one]
      have hpj : pop j = pop (j / 2) := by conv_lhs => rw [hj2]; rw [pop_two_mul]
      rw [hpj]
      have := ih (j / 2) hdiv
      omega
    · have hmod1 : j % 2 = 1 := by omega
      have hj2 : j = 2 * (j / 2) + 1 := by omega
      have hdiv : j / 2 < 2 ^ m := by omega
      rw [hmod1]
      have h1' : 2 * (2 ^ m - 1 - j / 2) + (1 - 1) = 2 * (2 ^ m - 1 - j / 2) := by omega
      rw [h1', pop_two_mul]
      have hpj : pop j = pop (j / 2) + 1 := by conv_lhs => rw [hj2]; rw [pop_two_mul_add_one]
      rw [hpj]
      have := ih (j / 2) hdiv
      omega

lemma F_complement (t b : ℕ) (hb : b ≤ 2 ^ t) : F (2 ^ t) - F (2 ^ t - b) = b * t - F b := by
  have hsum : F (2 ^ t) - F (2 ^ t - b) = ∑ k ∈ Finset.range b, pop (2 ^ t - 1 - k) := by
    induction b with
    | zero => simp [F]
    | succ m ih =>
      have hm : m ≤ 2 ^ t := by omega
      have h1 : 2 ^ t - m = (2 ^ t - (m + 1)) + 1 := by omega
      have h2 : F (2 ^ t - m) = F (2 ^ t - (m + 1)) + pop (2 ^ t - 1 - m) := by
        rw [h1, F_succ]
        congr 2; omega
      have hle : F (2 ^ t - m) ≤ F (2 ^ t) := by
        dsimp [F]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      rw [Finset.sum_range_succ, ← ih hm]
      omega
  have hpair : ∑ k ∈ Finset.range b, pop (2 ^ t - 1 - k) + F b = b * t := by
    dsimp [F]
    rw [← Finset.sum_add_distrib]
    have hcongr : ∀ k ∈ Finset.range b, pop (2 ^ t - 1 - k) + pop k = t := fun k hk =>
      pop_complement t k (lt_of_lt_of_le (Finset.mem_range.mp hk) hb)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
  omega

lemma F_add_le (a b : ℕ) (hba : b ≤ a) : F a + F b + b ≤ F (a + b) := by
  induction hn : a + b using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    rw [← hn]
    by_cases hb0 : b = 0
    · subst hb0; simp [F]
    · set p := a / 2
      set q := b / 2
      have ha_mod : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb_mod : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha_mod with ha0 | ha1 <;> rcases hb_mod with hb0' | hb1
      · have ha : a = 2 * p := by omega
        have hb : b = 2 * q := by omega
        have h1 := ih (p + q) (by omega) p q (by omega) rfl
        rw [ha, hb, show 2 * p + 2 * q = 2 * (p + q) by omega, F_two_mul, F_two_mul, F_two_mul]
        omega
      · have ha : a = 2 * p := by omega
        have hb : b = 2 * q + 1 := by omega
        have hqp : q + 1 ≤ p := by omega
        have h1 := ih (p + q) (by omega) p q (by omega) rfl
        have h2 := ih (p + (q + 1)) (by omega) p (q + 1) hqp rfl
        rw [show p + (q + 1) = p + q + 1 by omega] at h2
        rw [ha, hb, show 2 * p + (2 * q + 1) = 2 * (p + q) + 1 by omega,
            F_two_mul, F_two_mul_add_one, F_two_mul_add_one]
        omega
      · have ha : a = 2 * p + 1 := by omega
        have hb : b = 2 * q := by omega
        have h1 := ih (p + q) (by omega) p q (by omega) rfl
        have h2 := ih ((p + 1) + q) (by omega) (p + 1) q (by omega) rfl
        rw [show p + 1 + q = p + q + 1 by omega] at h2
        rw [ha, hb, show 2 * p + 1 + 2 * q = 2 * (p + q) + 1 by omega,
            F_two_mul_add_one, F_two_mul, F_two_mul_add_one]
        omega
      · have ha : a = 2 * p + 1 := by omega
        have hb : b = 2 * q + 1 := by omega
        have h1 := ih ((p + 1) + q) (by omega) (p + 1) q (by omega) rfl
        rw [show p + 1 + q = p + q + 1 by omega] at h1
        rw [ha, hb, show 2 * p + 1 + (2 * q + 1) = 2 * (p + q + 1) by omega,
            F_two_mul_add_one, F_two_mul_add_one, F_two_mul]
        by_cases hpq : p = q
        · have h2 : F q + F (q + 1) + q = F (q + q + 1) := by
            have := (F_two_mul_add_one q).symm
            rwa [show 2 * q + 1 = q + q + 1 by omega] at this
          rw [hpq] at h1 ⊢
          omega
        · have h2 := ih (p + (q + 1)) (by omega) p (q + 1) (by omega) rfl
          rw [show p + (q + 1) = p + q + 1 by omega] at h2
          omega

lemma pop_two_pow_add (m j : ℕ) (hj : j < 2 ^ m) : pop (2 ^ m + j) = pop j + 1 := by
  induction m generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst this; rw [pow_zero, add_zero, pop_eq]; simp [pop_zero]
  | succ r ihr =>
    have hp : 2 ^ (r + 1) = 2 * 2 ^ r := pow_succ' 2 r
    by_cases hmod : j % 2 = 0
    · have hj2 : j = 2 * (j / 2) := by omega
      have h2 : 2 ^ (r + 1) + j = 2 * (2 ^ r + j / 2) := by omega
      rw [h2, pop_two_mul]
      conv_rhs => rw [hj2]
      rw [pop_two_mul]
      exact ihr (j / 2) (by omega)
    · have hj2 : j = 2 * (j / 2) + 1 := by omega
      have h2 : 2 ^ (r + 1) + j = 2 * (2 ^ r + j / 2) + 1 := by omega
      rw [h2, pop_two_mul_add_one]
      conv_rhs => rw [hj2]
      rw [pop_two_mul_add_one]
      have := ihr (j / 2) (by omega)
      omega

lemma F_strict_lt_half (t b : ℕ) (hb0 : 0 < b) (hbt : b < 2 ^ t) : 2 * F b < b * t := by
  induction t generalizing b with
  | zero => omega
  | succ m ih =>
    by_cases hle : b ≤ 2 ^ m
    · by_cases heq : b = 2 ^ m
      · subst heq
        rw [F_pow_two m]
        have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
        have : 2 ^ m * m < 2 ^ m * (m + 1) := by nlinarith
        linarith
      · have h1 := ih b hb0 (by omega)
        nlinarith
    · set c := b - 2 ^ m
      have hc0 : 0 < c := by omega
      have hp : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
      have hcm : c < 2 ^ m := by omega
      have hb_eq : b = 2 ^ m + c := by omega
      have hF : F (2 ^ m + c) = F (2 ^ m) + F c + c := by
        have hsplit : F (2 ^ m + c) = F (2 ^ m) + ∑ j ∈ Finset.range c, pop (2 ^ m + j) := by
          dsimp [F]
          rw [Finset.sum_range_add]
        rw [hsplit]
        have hpop : ∀ j ∈ Finset.range c, pop (2 ^ m + j) = pop j + 1 := fun j hj =>
          pop_two_pow_add m j (lt_trans (Finset.mem_range.mp hj) hcm)
        rw [Finset.sum_congr rfl hpop, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        dsimp [F]; ring
      have h1 := ih c hc0 hcm
      have h2 := F_pow_two m
      rw [hb_eq, hF]
      nlinarith

lemma F_le_mul (t b : ℕ) (hb : b ≤ 2 ^ t) : F b ≤ b * t := by
  dsimp [F]
  calc ∑ j ∈ Finset.range b, pop j
      ≤ ∑ _j ∈ Finset.range b, t := Finset.sum_le_sum fun j hj => by
        have h := pop_complement t j (lt_of_lt_of_le (Finset.mem_range.mp hj) hb); omega
    _ = b * t := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

lemma F_pow_two_eq_split (t a b : ℕ) (hab : a + b = 2 ^ (t + 1)) (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a)
    (heq : F a + F b + b = F (2 ^ (t + 1))) : a = 2 ^ t ∧ b = 2 ^ t := by
  have hp : 2 ^ (t + 1) = 2 * 2 ^ t := pow_succ' 2 t
  have hble : b ≤ 2 ^ t := by omega
  by_cases hlt : b < 2 ^ t
  · have hcomp := F_complement (t + 1) b (by omega)
    have ha_eq : a = 2 ^ (t + 1) - b := by omega
    rw [← ha_eq] at hcomp
    have hFle : F a ≤ F (2 ^ (t + 1)) := by
      dsimp [F]; exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    have hFble : F b ≤ b * (t + 1) := F_le_mul (t + 1) b (by omega)
    have hFb : 2 * F b = b * t := by
      have : b * (t + 1) = b * t + b := by ring
      omega
    have hst := F_strict_lt_half t b hb hlt
    omega
  · have hb_eq : b = 2 ^ t := by omega
    have ha_eq : a = 2 ^ t := by omega
    exact ⟨ha_eq, hb_eq⟩

def axisEdges (N : ℕ) (S : Finset (Fin N → Bool)) (i : Fin N) : ℕ :=
  (S.filter (fun x => x i = false ∧ Function.update x i true ∈ S)).card

def cubeEdges (N : ℕ) (S : Finset (Fin N → Bool)) : ℕ :=
  ∑ i : Fin N, axisEdges N S i

def consB {N : ℕ} (b : Bool) (y : Fin N → Bool) : Fin (N + 1) → Bool := Fin.cons b y

lemma consB_inj {N : ℕ} (b : Bool) : Function.Injective (@consB N b) := fun _ _ h => by
  funext i; exact congrFun h i.succ

lemma consB_update_zero {N : ℕ} (x : Fin (N + 1) → Bool) (b : Bool) :
    consB b (Fin.tail x) = Function.update x 0 b := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [consB]
  · simp only [consB, Fin.cons_succ, Fin.tail]
    exact (Function.update_of_ne (Fin.succ_ne_zero j) b x).symm

lemma consB_update_succ {N : ℕ} (b : Bool) (y : Fin N → Bool) (j : Fin N) (v : Bool) :
    Function.update (consB b y) j.succ v = consB b (Function.update y j v) := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp only [consB, Fin.cons_zero]
    exact Function.update_of_ne (Fin.succ_ne_zero j).symm v (consB b y)
  · simp only [consB, Fin.cons_succ]
    by_cases hk : k = j
    · subst hk; simp
    · rw [Function.update_of_ne (fun h => hk (Fin.succ_injective _ h)), Function.update_of_ne hk]
      rfl

lemma consB_tail_update_succ {N : ℕ} (x : Fin (N + 1) → Bool) (b : Bool) (h0 : x 0 = b) (j : Fin N) (v : Bool) :
    consB b (Function.update (Fin.tail x) j v) = Function.update x j.succ v := by
  have hx : consB b (Fin.tail x) = x := by
    funext i; refine Fin.cases ?_ (fun k => rfl) i; simpa [consB] using h0.symm
  rw [← consB_update_succ, hx]

lemma cube_isop_bound : ∀ (N : ℕ) (S : Finset (Fin N → Bool)), cubeEdges N S ≤ F S.card := by
  intro N
  induction N with
  | zero =>
    intro S; simp [cubeEdges, F]
  | succ N ih =>
    intro S
    let S0 : Finset (Fin N → Bool) := Finset.univ.filter (fun y => consB false y ∈ S)
    let S1 : Finset (Fin N → Bool) := Finset.univ.filter (fun y => consB true y ∈ S)
    have hcard : S.card = S0.card + S1.card := by
      have hpart : S = S0.image (consB false) ∪ S1.image (consB true) := by
        ext x
        simp only [S0, S1, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hx
          cases h0 : x 0 with
          | false =>
            left; refine ⟨Fin.tail x, ?_, ?_⟩
            · have : consB false (Fin.tail x) = x := by
                funext i; refine Fin.cases ?_ (fun j => rfl) i; simpa [consB] using h0.symm
              rwa [this]
            · funext i; refine Fin.cases ?_ (fun j => rfl) i; simpa [consB] using h0.symm
          | true =>
            right; refine ⟨Fin.tail x, ?_, ?_⟩
            · have : consB true (Fin.tail x) = x := by
                funext i; refine Fin.cases ?_ (fun j => rfl) i; simpa [consB] using h0.symm
              rwa [this]
            · funext i; refine Fin.cases ?_ (fun j => rfl) i; simpa [consB] using h0.symm
        · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) <;> exact hy
      have hdisj : Disjoint (S0.image (consB false)) (S1.image (consB true)) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        rcases Finset.mem_image.mp h1 with ⟨y1, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨y2, _, heq⟩
        have := congrFun heq 0
        simp [consB] at this
      rw [hpart, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (consB_inj false), Finset.card_image_of_injective _ (consB_inj true)]
    have hedge0 : axisEdges (N + 1) S 0 = (S0 ∩ S1).card := by
      dsimp [axisEdges]
      refine Finset.card_bij (fun x _ => Fin.tail x) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_inter]
        have hx0 : consB false (Fin.tail x) = x := by
          funext i; refine Fin.cases ?_ (fun j => rfl) i; simpa [consB] using hx.2.1.symm
        have hx1 : consB true (Fin.tail x) = Function.update x 0 true := consB_update_zero x true
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0.symm ▸ hx.1⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1.symm ▸ hx.2.2⟩⟩
      · intro x1 hx1 x2 hx2 heq
        rw [Finset.mem_filter] at hx1 hx2
        funext i
        refine Fin.cases ?_ (fun j => congrFun heq j) i
        rw [hx1.2.1, hx2.2.1]
      · intro y hy
        rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hy
        refine ⟨consB false y, ?_, rfl⟩
        rw [Finset.mem_filter]
        have hupd : Function.update (consB false y) 0 true = consB true y := by
          funext i; refine Fin.cases (by simp [consB]) (fun j => by simp [consB, Fin.succ_ne_zero]) i
        exact ⟨hy.1.2, rfl, hupd.symm ▸ hy.2.2⟩
    have hedges_succ : ∀ j : Fin N, axisEdges (N + 1) S j.succ = axisEdges N S0 j + axisEdges N S1 j := by
      intro j
      dsimp [axisEdges]
      let E0 := S0.filter (fun y => y j = false ∧ Function.update y j true ∈ S0)
      let E1 := S1.filter (fun y => y j = false ∧ Function.update y j true ∈ S1)
      have hpart : S.filter (fun x => x j.succ = false ∧ Function.update x j.succ true ∈ S) =
          E0.image (consB false) ∪ E1.image (consB true) := by
        ext x
        simp only [E0, E1, S0, S1, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ⟨hxS, hxj, hxupd⟩
          cases h0 : x 0 with
          | false =>
            have hx_eq : consB false (Fin.tail x) = x := by
              funext i; refine Fin.cases ?_ (fun k => rfl) i; simpa [consB] using h0.symm
            have hupd_eq : consB false (Function.update (Fin.tail x) j true) = Function.update x j.succ true :=
              consB_tail_update_succ x false h0 j true
            left; exact ⟨Fin.tail x, ⟨hx_eq.symm ▸ hxS, hxj, hupd_eq.symm ▸ hxupd⟩, hx_eq⟩
          | true =>
            have hx_eq : consB true (Fin.tail x) = x := by
              funext i; refine Fin.cases ?_ (fun k => rfl) i; simpa [consB] using h0.symm
            have hupd_eq : consB true (Function.update (Fin.tail x) j true) = Function.update x j.succ true :=
              consB_tail_update_succ x true h0 j true
            right; exact ⟨Fin.tail x, ⟨hx_eq.symm ▸ hxS, hxj, hupd_eq.symm ▸ hxupd⟩, hx_eq⟩
        · rintro (⟨y, ⟨hyS, hyj, hyupd⟩, rfl⟩ | ⟨y, ⟨hyS, hyj, hyupd⟩, rfl⟩)
          · have hupd_eq : Function.update (consB false y) j.succ true = consB false (Function.update y j true) :=
              consB_update_succ false y j true
            exact ⟨hyS, hyj, hupd_eq.symm ▸ hyupd⟩
          · have hupd_eq : Function.update (consB true y) j.succ true = consB true (Function.update y j true) :=
              consB_update_succ true y j true
            exact ⟨hyS, hyj, hupd_eq.symm ▸ hyupd⟩
      have hdisj : Disjoint (E0.image (consB false)) (E1.image (consB true)) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        rcases Finset.mem_image.mp h1 with ⟨y1, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨y2, _, heq⟩
        have := congrFun heq 0; simp [consB] at this
      rw [hpart, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (consB_inj false), Finset.card_image_of_injective _ (consB_inj true)]
    have hedges : cubeEdges (N + 1) S = cubeEdges N S0 + cubeEdges N S1 + (S0 ∩ S1).card := by
      dsimp [cubeEdges]
      rw [Fin.sum_univ_succ, hedge0]
      rw [Finset.sum_congr rfl fun j _ => hedges_succ j, Finset.sum_add_distrib]
      omega
    have h0 := ih S0
    have h1 := ih S1
    have hinter0 : (S0 ∩ S1).card ≤ S0.card := Finset.card_le_card Finset.inter_subset_left
    have hinter1 : (S0 ∩ S1).card ≤ S1.card := Finset.card_le_card Finset.inter_subset_right
    rw [hedges, hcard]
    by_cases hle : S1.card ≤ S0.card
    · have hF := F_add_le S0.card S1.card hle
      omega
    · have hF := F_add_le S1.card S0.card (by omega)
      rw [add_comm S0.card S1.card]
      omega

lemma cube_isop_eq : ∀ (N t : ℕ) (S : Finset (Fin N → Bool)),
    S.card = 2 ^ t → cubeEdges N S = F (2 ^ t) →
    ∃ (J : Finset (Fin N)) (c : Fin N → Bool),
      J.card = t ∧ S = Finset.univ.filter (fun x => ∀ i, i ∉ J → x i = c i) := by
  intro N
  induction N with
  | zero =>
    intro t S hcard _
    have hle : S.card ≤ 1 := by
      calc S.card ≤ (Finset.univ : Finset (Fin 0 → Bool)).card := Finset.card_le_univ S
        _ = 1 := by simp
    have ht0 : t = 0 := by
      by_contra hne
      have : 2 ≤ 2 ^ t := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    subst ht0
    refine ⟨∅, Fin.elim0, rfl, ?_⟩
    have h1 : S.card = (Finset.univ : Finset (Fin 0 → Bool)).card := by simp [hcard]
    have hS : S = Finset.univ := Finset.eq_univ_of_card S h1
    rw [hS]
    ext x; simp
  | succ N ih =>
    intro t S hcard hedge
    let S0 : Finset (Fin N → Bool) := Finset.univ.filter (fun y => consB false y ∈ S)
    let S1 : Finset (Fin N → Bool) := Finset.univ.filter (fun y => consB true y ∈ S)
    have hpart : S = S0.image (consB false) ∪ S1.image (consB true) := by
      ext x
      simp only [S0, S1, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        cases h0 : x 0 with
        | false =>
          left; refine ⟨Fin.tail x, ?_, ?_⟩
          · have : consB false (Fin.tail x) = x := by
              funext i; refine Fin.cases ?_ (fun j => rfl) i; simpa [consB] using h0.symm
            rwa [this]
          · funext i; refine Fin.cases ?_ (fun j => rfl) i; simpa [consB] using h0.symm
        | true =>
          right; refine ⟨Fin.tail x, ?_, ?_⟩
          · have : consB true (Fin.tail x) = x := by
              funext i; refine Fin.cases ?_ (fun j => rfl) i; simpa [consB] using h0.symm
            rwa [this]
          · funext i; refine Fin.cases ?_ (fun j => rfl) i; simpa [consB] using h0.symm
      · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) <;> exact hy
    have hdisj : Disjoint (S0.image (consB false)) (S1.image (consB true)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_image.mp h1 with ⟨y1, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨y2, _, heq⟩
      have := congrFun heq 0; simp [consB] at this
    have hcard_split : S0.card + S1.card = 2 ^ t := by
      rw [← hcard, hpart, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (consB_inj false), Finset.card_image_of_injective _ (consB_inj true)]
    have hedge0 : axisEdges (N + 1) S 0 = (S0 ∩ S1).card := by
      dsimp [axisEdges]
      refine Finset.card_bij (fun x _ => Fin.tail x) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_inter]
        have hx0 : consB false (Fin.tail x) = x := by
          funext i; refine Fin.cases ?_ (fun j => rfl) i; simpa [consB] using hx.2.1.symm
        have hx1 : consB true (Fin.tail x) = Function.update x 0 true := consB_update_zero x true
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0.symm ▸ hx.1⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1.symm ▸ hx.2.2⟩⟩
      · intro x1 hx1 x2 hx2 heq
        rw [Finset.mem_filter] at hx1 hx2
        funext i
        refine Fin.cases ?_ (fun j => congrFun heq j) i
        rw [hx1.2.1, hx2.2.1]
      · intro y hy
        rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hy
        refine ⟨consB false y, ?_, rfl⟩
        rw [Finset.mem_filter]
        have hupd : Function.update (consB false y) 0 true = consB true y := by
          funext i; refine Fin.cases (by simp [consB]) (fun j => by simp [consB, Fin.succ_ne_zero]) i
        exact ⟨hy.1.2, rfl, hupd.symm ▸ hy.2.2⟩
    have hedges_succ : ∀ j : Fin N, axisEdges (N + 1) S j.succ = axisEdges N S0 j + axisEdges N S1 j := by
      intro j
      dsimp [axisEdges]
      let E0 := S0.filter (fun y => y j = false ∧ Function.update y j true ∈ S0)
      let E1 := S1.filter (fun y => y j = false ∧ Function.update y j true ∈ S1)
      have hpartE : S.filter (fun x => x j.succ = false ∧ Function.update x j.succ true ∈ S) =
          E0.image (consB false) ∪ E1.image (consB true) := by
        ext x
        simp only [E0, E1, S0, S1, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ⟨hxS, hxj, hxupd⟩
          cases h0 : x 0 with
          | false =>
            have hx_eq : consB false (Fin.tail x) = x := by
              funext i; refine Fin.cases ?_ (fun k => rfl) i; simpa [consB] using h0.symm
            have hupd_eq : consB false (Function.update (Fin.tail x) j true) = Function.update x j.succ true :=
              consB_tail_update_succ x false h0 j true
            left; exact ⟨Fin.tail x, ⟨hx_eq.symm ▸ hxS, hxj, hupd_eq.symm ▸ hxupd⟩, hx_eq⟩
          | true =>
            have hx_eq : consB true (Fin.tail x) = x := by
              funext i; refine Fin.cases ?_ (fun k => rfl) i; simpa [consB] using h0.symm
            have hupd_eq : consB true (Function.update (Fin.tail x) j true) = Function.update x j.succ true :=
              consB_tail_update_succ x true h0 j true
            right; exact ⟨Fin.tail x, ⟨hx_eq.symm ▸ hxS, hxj, hupd_eq.symm ▸ hxupd⟩, hx_eq⟩
        · rintro (⟨y, ⟨hyS, hyj, hyupd⟩, rfl⟩ | ⟨y, ⟨hyS, hyj, hyupd⟩, rfl⟩)
          · have hupd_eq : Function.update (consB false y) j.succ true = consB false (Function.update y j true) :=
              consB_update_succ false y j true
            exact ⟨hyS, hyj, hupd_eq.symm ▸ hyupd⟩
          · have hupd_eq : Function.update (consB true y) j.succ true = consB true (Function.update y j true) :=
              consB_update_succ true y j true
            exact ⟨hyS, hyj, hupd_eq.symm ▸ hyupd⟩
      have hdisjE : Disjoint (E0.image (consB false)) (E1.image (consB true)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        rcases Finset.mem_image.mp h1 with ⟨y1, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨y2, _, heq⟩
        have := congrFun heq 0; simp [consB] at this
      rw [hpartE, Finset.card_union_of_disjoint hdisjE,
          Finset.card_image_of_injective _ (consB_inj false), Finset.card_image_of_injective _ (consB_inj true)]
    have hedges : cubeEdges N S0 + cubeEdges N S1 + (S0 ∩ S1).card = F (2 ^ t) := by
      rw [← hedge]
      dsimp [cubeEdges]
      rw [Fin.sum_univ_succ, hedge0, Finset.sum_congr rfl fun j _ => hedges_succ j, Finset.sum_add_distrib]
      omega
    have h0 := cube_isop_bound N S0
    have h1 := cube_isop_bound N S1
    have hinter0 : (S0 ∩ S1).card ≤ S0.card := Finset.card_le_card Finset.inter_subset_left
    have hinter1 : (S0 ∩ S1).card ≤ S1.card := Finset.card_le_card Finset.inter_subset_right
    by_cases hS1e : S1.card = 0
    · have hS1 : S1 = ∅ := Finset.card_eq_zero.mp hS1e
      have hS0c : S0.card = 2 ^ t := by omega
      have hS0e : cubeEdges N S0 = F (2 ^ t) := by
        have : cubeEdges N S1 = 0 := by simp [cubeEdges, axisEdges, hS1]
        have : (S0 ∩ S1).card = 0 := by simp [hS1]
        omega
      obtain ⟨J0, c0, hJ0, hS0eq⟩ := ih t S0 hS0c hS0e
      refine ⟨J0.image Fin.succ, consB false c0, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ (Fin.succ_injective N), hJ0]
      · rw [hpart, hS1, Finset.image_empty, Finset.union_empty, hS0eq]
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨y, hy, rfl⟩ i hi
          revert hi
          refine Fin.cases (fun _ => rfl) (fun j hi => ?_) i
          exact hy j (fun hj => hi ⟨j, hj, rfl⟩)
        · intro hx
          have hx0 : x 0 = false := hx 0 (by simp)
          refine ⟨Fin.tail x, ?_, ?_⟩
          · intro j hj
            exact hx j.succ (fun h => hj (by rcases h with ⟨k, hk, hkj⟩; exact (Fin.succ_injective N hkj) ▸ hk))
          · funext i; refine Fin.cases ?_ (fun j => rfl) i; simpa [consB] using hx0.symm
    · by_cases hS0e : S0.card = 0
      · have hS0 : S0 = ∅ := Finset.card_eq_zero.mp hS0e
        have hS1c : S1.card = 2 ^ t := by omega
        have hS1e' : cubeEdges N S1 = F (2 ^ t) := by
          have : cubeEdges N S0 = 0 := by simp [cubeEdges, axisEdges, hS0]
          have : (S0 ∩ S1).card = 0 := by simp [hS0]
          omega
        obtain ⟨J1, c1, hJ1, hS1eq⟩ := ih t S1 hS1c hS1e'
        refine ⟨J1.image Fin.succ, consB true c1, ?_, ?_⟩
        · rw [Finset.card_image_of_injective _ (Fin.succ_injective N), hJ1]
        · rw [hpart, hS0, Finset.image_empty, Finset.empty_union, hS1eq]
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨y, hy, rfl⟩ i hi
            revert hi
            refine Fin.cases (fun _ => rfl) (fun j hi => ?_) i
            exact hy j (fun hj => hi ⟨j, hj, rfl⟩)
          · intro hx
            have hx0 : x 0 = true := hx 0 (by simp)
            refine ⟨Fin.tail x, ?_, ?_⟩
            · intro j hj
              exact hx j.succ (fun h => hj (by rcases h with ⟨k, hk, hkj⟩; exact (Fin.succ_injective N hkj) ▸ hk))
            · funext i; refine Fin.cases ?_ (fun j => rfl) i; simpa [consB] using hx0.symm
      · have hpos0 : 0 < S0.card := by omega
        have hpos1 : 0 < S1.card := by omega
        cases t with
        | zero => omega
        | succ m =>
          have heq_ab : S0.card = 2 ^ m ∧ S1.card = 2 ^ m := by
            by_cases hle : S1.card ≤ S0.card
            · have hF := F_add_le S0.card S1.card hle
              rw [hcard_split] at hF
              exact F_pow_two_eq_split m S0.card S1.card hcard_split hpos0 hpos1 hle (by omega)
            · have hF := F_add_le S1.card S0.card (by omega)
              rw [add_comm S1.card S0.card, hcard_split] at hF
              have hres := F_pow_two_eq_split m S1.card S0.card (by omega) hpos1 hpos0 (by omega) (by omega)
              exact ⟨hres.2, hres.1⟩
          have hFsum : F (2 ^ m) + F (2 ^ m) + 2 ^ m = F (2 ^ (m + 1)) := by
            rw [pow_succ', F_two_mul]; omega
          have hS0e' : cubeEdges N S0 = F (2 ^ m) := by rw [heq_ab.1] at h0; rw [heq_ab.2] at h1 hinter1; omega
          have hInter : (S0 ∩ S1).card = 2 ^ m := by rw [heq_ab.1] at h0; rw [heq_ab.2] at h1 hinter1; omega
          have hS0eqS1 : S0 = S1 := by
            have h1' : S0 ∩ S1 = S0 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
            have h2' : S0 ∩ S1 = S1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
            exact h1'.symm.trans h2'
          obtain ⟨J0, c0, hJ0, hS0eq⟩ := ih m S0 heq_ab.1 hS0e'
          refine ⟨insert 0 (J0.image Fin.succ), consB false c0, ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ (Fin.succ_injective N), hJ0]
          · rw [hpart, ← hS0eqS1, hS0eq]
            ext x
            simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) i hi
              · revert hi
                refine Fin.cases (fun hi => absurd (Or.inl rfl) hi) (fun j hi => ?_) i
                exact hy j (fun hj => hi (Or.inr ⟨j, hj, rfl⟩))
              · revert hi
                refine Fin.cases (fun hi => absurd (Or.inl rfl) hi) (fun j hi => ?_) i
                exact hy j (fun hj => hi (Or.inr ⟨j, hj, rfl⟩))
            · intro hx
              cases h0x : x 0 with
              | false =>
                left; refine ⟨Fin.tail x, ?_, ?_⟩
                · intro j hj
                  exact hx j.succ (by
                    rintro (h | h)
                    · exact Fin.succ_ne_zero j h
                    · rcases h with ⟨k, hk, hkj⟩
                      exact hj ((Fin.succ_injective N hkj) ▸ hk))
                · funext i; refine Fin.cases ?_ (fun j => rfl) i; simpa [consB] using h0x.symm
              | true =>
                right; refine ⟨Fin.tail x, ?_, ?_⟩
                · intro j hj
                  exact hx j.succ (by
                    rintro (h | h)
                    · exact Fin.succ_ne_zero j h
                    · rcases h with ⟨k, hk, hkj⟩
                      exact hj ((Fin.succ_injective N hkj) ▸ hk))
                · funext i; refine Fin.cases ?_ (fun j => rfl) i; simpa [consB] using h0x.symm

def flipN {n : ℕ} (bh : Finset (Fin n) → ℕ) (i : Fin n) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n))).filter (fun x => i ∉ x)).sum
    (fun x => min (bh x) (bh (insert i x)))

lemma flipN_le_half {n : ℕ} (bh : Finset (Fin n) → ℕ) (M : ℕ)
    (hsum : ∑ x : Finset (Fin n), bh x = 2 * M) (i : Fin n) :
    flipN bh i ≤ M := by
  have h2 : 2 * flipN bh i ≤ ∑ x : Finset (Fin n), bh x := by
    have hsplit : ∑ x : Finset (Fin n), bh x =
        ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin n) => i ∉ x), (bh x + bh (insert i x)) := by
      have hunion : (Finset.univ : Finset (Finset (Fin n))) =
          Finset.univ.filter (fun x => i ∉ x) ∪ Finset.univ.filter (fun x => i ∈ x) := by
        ext x; simp; tauto
      have hdisj : Disjoint (Finset.univ.filter (fun x : Finset (Fin n) => i ∉ x))
          (Finset.univ.filter (fun x : Finset (Fin n) => i ∈ x)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hbij : ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin n) => i ∈ x), bh x =
          ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin n) => i ∉ x), bh (insert i x) := by
        symm
        refine Finset.sum_bij (fun x _ => insert i x) ?_ ?_ ?_ ?_
        · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
        · intro x1 hx1 x2 hx2 heq
          have h1 := (Finset.mem_filter.mp hx1).2
          have h2 := (Finset.mem_filter.mp hx2).2
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (Finset.erase · i) heq
        · intro y hy
          have hi := (Finset.mem_filter.mp hy).2
          exact ⟨y.erase i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i y⟩, Finset.insert_erase hi⟩
        · intro _ _; rfl
      conv_lhs => rw [hunion, Finset.sum_union hdisj, hbij, ← Finset.sum_add_distrib]
    rw [hsplit, flipN, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => by omega
  omega

lemma flipN_eq_half_iff {n : ℕ} (bh : Finset (Fin n) → ℕ) (M : ℕ)
    (hsum : ∑ x : Finset (Fin n), bh x = 2 * M) (i : Fin n) :
    flipN bh i = M ↔ ∀ x : Finset (Fin n), i ∉ x → bh x = bh (insert i x) := by
  have hsplit : ∑ x : Finset (Fin n), bh x =
      ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin n) => i ∉ x), (bh x + bh (insert i x)) := by
    have hunion : (Finset.univ : Finset (Finset (Fin n))) =
        Finset.univ.filter (fun x => i ∉ x) ∪ Finset.univ.filter (fun x => i ∈ x) := by
      ext x; simp; tauto
    have hdisj : Disjoint (Finset.univ.filter (fun x : Finset (Fin n) => i ∉ x))
        (Finset.univ.filter (fun x : Finset (Fin n) => i ∈ x)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hbij : ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin n) => i ∈ x), bh x =
        ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin n) => i ∉ x), bh (insert i x) := by
      symm
      refine Finset.sum_bij (fun x _ => insert i x) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
      · intro x1 hx1 x2 hx2 heq
        have h1 := (Finset.mem_filter.mp hx1).2
        have h2 := (Finset.mem_filter.mp hx2).2
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (Finset.erase · i) heq
      · intro y hy
        have hi := (Finset.mem_filter.mp hy).2
        exact ⟨y.erase i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i y⟩, Finset.insert_erase hi⟩
      · intro _ _; rfl
    conv_lhs => rw [hunion, Finset.sum_union hdisj, hbij, ← Finset.sum_add_distrib]
  constructor
  · intro heq x hix
    have hsum_eq : ∑ y ∈ Finset.univ.filter (fun y : Finset (Fin n) => i ∉ y), 2 * min (bh y) (bh (insert i y)) =
        ∑ y ∈ Finset.univ.filter (fun y : Finset (Fin n) => i ∉ y), (bh y + bh (insert i y)) := by
      rw [← Finset.mul_sum, ← hsplit, hsum]; dsimp [flipN] at heq; omega
    have hle : ∀ y ∈ Finset.univ.filter (fun y : Finset (Fin n) => i ∉ y),
        2 * min (bh y) (bh (insert i y)) ≤ bh y + bh (insert i y) := fun y _ => by omega
    have hall := (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hix⟩)
    omega
  · intro hall
    have h2 : 2 * flipN bh i = 2 * M := by
      rw [← hsum, hsplit, flipN, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have := hall x (Finset.mem_filter.mp hx).2
      omega
    omega

lemma flipN_eq_zero_of_not_mem {n : ℕ} (bh : Finset (Fin n) → ℕ) (scope : Finset (Fin n))
    (hsupp : ∀ x, ¬ x ⊆ scope → bh x = 0) (i : Fin n) (hi : i ∉ scope) :
    flipN bh i = 0 := by
  dsimp [flipN]
  refine Finset.sum_eq_zero fun x _ => ?_
  have hnot : ¬ insert i x ⊆ scope := fun h => hi (h (Finset.mem_insert_self i x))
  rw [hsupp (insert i x) hnot, Nat.min_zero]

def natToBits (t : ℕ) (l : ℕ) : Fin t → Bool := fun j => l.testBit j.val

def bitsToNat (t : ℕ) (b : Fin t → Bool) : ℕ :=
  ∑ j : Fin t, if b j then 2 ^ j.val else 0

lemma bitsToNat_lt (t : ℕ) (b : Fin t → Bool) : bitsToNat t b < 2 ^ t := by
  induction t with
  | zero => simp [bitsToNat]
  | succ m ih =>
    dsimp [bitsToNat]
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun j : Fin m => b j.castSucc)
    dsimp [bitsToNat] at h1
    rw [pow_succ']
    split_ifs <;> simp <;> omega

lemma bitsToNat_natToBits (t l : ℕ) (hl : l < 2 ^ t) : bitsToNat t (natToBits t l) = l := by
  induction t generalizing l with
  | zero => simp [bitsToNat]; omega
  | succ m ih =>
    dsimp [bitsToNat, natToBits]
    rw [Fin.sum_univ_succ]
    have hdiv : l / 2 < 2 ^ m := by rw [pow_succ'] at hl; omega
    have h1 := ih (l / 2) hdiv
    dsimp [bitsToNat, natToBits] at h1
    have hsum : ∑ i : Fin m, (if l.testBit (i.val + 1) = true then 2 ^ (i.val + 1) else 0) =
        2 * ∑ i : Fin m, (if (l / 2).testBit i.val = true then 2 ^ i.val else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.testBit_succ, pow_succ']
      split_ifs <;> ring
    have hsum' : (if l.testBit 0 = true then 1 else 0) +
        (∑ i : Fin m, if l.testBit (i.val + 1) = true then 2 ^ (i.val + 1) else 0) = l := by
      rw [hsum]
      have h1' : (∑ i : Fin m, if (l / 2).testBit i.val = true then 2 ^ i.val else 0) = l / 2 := h1
      rw [h1', Nat.testBit_zero]
      by_cases hmod : l % 2 = 1
      · simp [hmod]; omega
      · have h0 : l % 2 = 0 := by omega
        simp [h0]; omega
    convert hsum' using 2
    · dsimp [natToBits]; simp
    · refine Finset.sum_congr rfl fun i _ => rfl

lemma natToBits_bitsToNat (t : ℕ) (b : Fin t → Bool) : natToBits t (bitsToNat t b) = b := by
  funext j
  induction t with
  | zero => exact j.elim0
  | succ m ih =>
    dsimp [natToBits, bitsToNat]
    rw [Fin.sum_univ_succ]
    have hsum : ∑ i : Fin m, (if b i.succ = true then 2 ^ (i.val + 1) else 0) =
        2 * bitsToNat m (fun i => b i.succ) := by
      dsimp [bitsToNat]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ']; split_ifs <;> ring
    simp only [Fin.val_zero, Fin.val_succ, pow_zero]
    rw [hsum]
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [Fin.val_zero, Nat.testBit_zero]
      cases hb : b 0 <;> simp
    · simp only [Fin.val_succ, Nat.testBit_succ]
      have hdiv : ((if b 0 = true then 1 else 0) + 2 * bitsToNat m (fun i => b i.succ)) / 2 =
          bitsToNat m (fun i => b i.succ) := by
        cases b 0 <;> simp <;> omega
      rw [hdiv]
      exact ih (fun i => b i.succ) k

def liftSet {n : ℕ} (t : ℕ) (bh : Finset (Fin n) → ℕ) : Finset (Fin (n + t) → Bool) :=
  Finset.univ.filter (fun x =>
    bitsToNat t (fun j => x (Fin.natAdd n j)) <
      bh (Finset.univ.filter (fun i : Fin n => x (Fin.castAdd t i) = true)))

lemma liftSet_card {n t : ℕ} (bh : Finset (Fin n) → ℕ) (hsum : ∑ x : Finset (Fin n), bh x = 2 ^ t) :
    (liftSet t bh).card = 2 ^ t := by
  have hle : ∀ u : Finset (Fin n), bh u ≤ 2 ^ t := fun u => by
    rw [← hsum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  rw [← hsum]
  have hpart : liftSet t bh = (Finset.univ : Finset (Finset (Fin n))).biUnion (fun u =>
      (Finset.range (bh u)).image (fun l =>
        Fin.append (fun i : Fin n => decide (i ∈ u)) (natToBits t l))) := by
    ext x
    simp only [liftSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hlt
      let u : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => x (Fin.castAdd t i) = true)
      let l : ℕ := bitsToNat t (fun j => x (Fin.natAdd n j))
      refine ⟨u, l, hlt, ?_⟩
      funext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simp [Fin.append_left, u]
      · simp only [Fin.append_right]
        have := congrFun (natToBits_bitsToNat t (fun j => x (Fin.natAdd n j))) j
        exact this
    · rintro ⟨u, l, hl, rfl⟩
      have hu : Finset.univ.filter (fun i : Fin n => Fin.append (fun i : Fin n => decide (i ∈ u)) (natToBits t l) (Fin.castAdd t i) = true) = u := by
        ext i; simp [Fin.append_left]
      have hl' : bitsToNat t (fun j => Fin.append (fun i : Fin n => decide (i ∈ u)) (natToBits t l) (Fin.natAdd n j)) = l := by
        have hfun : (fun j : Fin t => Fin.append (fun i : Fin n => decide (i ∈ u)) (natToBits t l) (Fin.natAdd n j)) = natToBits t l := by
          funext j; simp [Fin.append_right]
        rw [hfun, bitsToNat_natToBits t l (lt_of_lt_of_le hl (hle u))]
      rw [hu, hl']; exact hl
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro l1 hl1 l2 hl2 heq
    have h1 := bitsToNat_natToBits t l1 (lt_of_lt_of_le (Finset.mem_range.mp hl1) (hle u))
    have h2 := bitsToNat_natToBits t l2 (lt_of_lt_of_le (Finset.mem_range.mp hl2) (hle u))
    rw [← h1, ← h2]
    congr 1; funext j
    have := congrFun heq (Fin.natAdd n j)
    simpa [Fin.append_right] using this
  · intro u1 _ u2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨l1, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨l2, _, heq⟩
    apply hne; ext i
    have := congrFun heq (Fin.castAdd t i)
    simpa [Fin.append_left] using this.symm

lemma liftSet_axisEdges {n t : ℕ} (bh : Finset (Fin n) → ℕ) (hsum : ∑ x : Finset (Fin n), bh x = 2 ^ t)
    (i : Fin n) : axisEdges (n + t) (liftSet t bh) (Fin.castAdd t i) = flipN bh i := by
  have hle : ∀ u : Finset (Fin n), bh u ≤ 2 ^ t := fun u => by
    rw [← hsum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  dsimp [axisEdges, flipN]
  have hpart : (liftSet t bh).filter (fun x => x (Fin.castAdd t i) = false ∧ Function.update x (Fin.castAdd t i) true ∈ liftSet t bh) =
      (Finset.univ.filter (fun u : Finset (Fin n) => i ∉ u)).biUnion (fun u =>
        (Finset.range (min (bh u) (bh (insert i u)))).image (fun l =>
          Fin.append (fun a : Fin n => decide (a ∈ u)) (natToBits t l))) := by
    ext x
    simp only [liftSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨h1, hxi, h2⟩
      let u : Finset (Fin n) := Finset.univ.filter (fun a : Fin n => x (Fin.castAdd t a) = true)
      let l : ℕ := bitsToNat t (fun j => x (Fin.natAdd n j))
      have hiu : i ∉ u := by simp [u, hxi]
      have hupd_u : Finset.univ.filter (fun a : Fin n => Function.update x (Fin.castAdd t i) true (Fin.castAdd t a) = true) = insert i u := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, u]
        by_cases ha : a = i
        · subst ha; simp
        · have hne : Fin.castAdd t a ≠ Fin.castAdd t i := fun h => ha (Fin.castAdd_injective n t h)
          simp [hne, ha]
      have hupd_l : bitsToNat t (fun j => Function.update x (Fin.castAdd t i) true (Fin.natAdd n j)) = l := by
        dsimp [l]; congr 1; funext j
        have hne : Fin.natAdd n j ≠ Fin.castAdd t i := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [hne]
      rw [hupd_u, hupd_l] at h2
      refine ⟨u, hiu, l, lt_min h1 h2, ?_⟩
      funext k
      refine Fin.addCases (fun a => by simp [Fin.append_left, u]) (fun j => ?_) k
      simp only [Fin.append_right]
      exact congrFun (natToBits_bitsToNat t (fun j => x (Fin.natAdd n j))) j
    · rintro ⟨u, hiu, l, hl, rfl⟩
      have hl_lt : l < 2 ^ t := lt_of_lt_of_le (lt_of_lt_of_le hl (Nat.min_le_left _ _)) (hle u)
      have hu : Finset.univ.filter (fun a : Fin n => Fin.append (fun a : Fin n => decide (a ∈ u)) (natToBits t l) (Fin.castAdd t a) = true) = u := by
        ext a; simp [Fin.append_left]
      have hl' : bitsToNat t (fun j => Fin.append (fun a : Fin n => decide (a ∈ u)) (natToBits t l) (Fin.natAdd n j)) = l := by
        have hfun : (fun j : Fin t => Fin.append (fun a : Fin n => decide (a ∈ u)) (natToBits t l) (Fin.natAdd n j)) = natToBits t l := by
          funext j; simp [Fin.append_right]
        rw [hfun, bitsToNat_natToBits t l hl_lt]
      have hupd_u : Finset.univ.filter (fun a : Fin n =>
          Function.update (Fin.append (fun a : Fin n => decide (a ∈ u)) (natToBits t l)) (Fin.castAdd t i) true (Fin.castAdd t a) = true) = insert i u := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases ha : a = i
        · subst ha; simp
        · have hne : Fin.castAdd t a ≠ Fin.castAdd t i := fun h => ha (Fin.castAdd_injective n t h)
          simp [hne, ha, Fin.append_left]
      have hupd_l : bitsToNat t (fun j =>
          Function.update (Fin.append (fun a : Fin n => decide (a ∈ u)) (natToBits t l)) (Fin.castAdd t i) true (Fin.natAdd n j)) = l := by
        have hfun : (fun j : Fin t =>
            Function.update (Fin.append (fun a : Fin n => decide (a ∈ u)) (natToBits t l)) (Fin.castAdd t i) true (Fin.natAdd n j)) = natToBits t l := by
          funext j
          have hne : Fin.natAdd n j ≠ Fin.castAdd t i := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [hne, Fin.append_right]
        rw [hfun, bitsToNat_natToBits t l hl_lt]
      refine ⟨?_, ?_, ?_⟩
      · rw [hu, hl']; exact lt_of_lt_of_le hl (Nat.min_le_left _ _)
      · simp [Fin.append_left, hiu]
      · rw [hupd_u, hupd_l]; exact lt_of_lt_of_le hl (Nat.min_le_right _ _)
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro l1 hl1 l2 hl2 heq
    have h1 := bitsToNat_natToBits t l1 (lt_of_lt_of_le (lt_of_lt_of_le (Finset.mem_range.mp hl1) (Nat.min_le_left _ _)) (hle u))
    have h2 := bitsToNat_natToBits t l2 (lt_of_lt_of_le (lt_of_lt_of_le (Finset.mem_range.mp hl2) (Nat.min_le_left _ _)) (hle u))
    rw [← h1, ← h2]
    congr 1; funext j
    have := congrFun heq (Fin.natAdd n j)
    simpa [Fin.append_right] using this
  · intro u1 _ u2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨l1, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨l2, _, heq⟩
    apply hne; ext a
    have := congrFun heq (Fin.castAdd t a)
    simpa [Fin.append_left] using this.symm

lemma row_bound {n : ℕ} (scope T : Finset (Fin n)) (s : ℕ) (bh : Finset (Fin n) → ℕ)
    (hsum : ∑ x : Finset (Fin n), bh x = 2 * 2 ^ s)
    (hsupp : ∀ x, ¬ x ⊆ scope → bh x = 0) :
    ∑ i ∈ T, flipN bh i ≤ 2 ^ s * min (s + 1) (scope ∩ T).card := by
  have hsumA : ∑ i ∈ T, flipN bh i = ∑ i ∈ scope ∩ T, flipN bh i := by
    symm
    refine Finset.sum_subset Finset.inter_subset_right fun i hiT hiNot => ?_
    have hiSc : i ∉ scope := fun h => hiNot (Finset.mem_inter.mpr ⟨h, hiT⟩)
    exact flipN_eq_zero_of_not_mem bh scope hsupp i hiSc
  rw [hsumA]
  by_cases hle : (scope ∩ T).card ≤ s + 1
  · rw [Nat.min_eq_right hle]
    calc ∑ i ∈ scope ∩ T, flipN bh i
        ≤ ∑ _i ∈ scope ∩ T, 2 ^ s := Finset.sum_le_sum fun i _ => flipN_le_half bh (2 ^ s) hsum i
      _ = 2 ^ s * (scope ∩ T).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · rw [Nat.min_eq_left (by omega)]
    have hsum' : ∑ x : Finset (Fin n), bh x = 2 ^ (s + 1) := by rw [hsum, pow_succ']
    have h1 : ∑ i ∈ scope ∩ T, flipN bh i ≤ cubeEdges (n + (s + 1)) (liftSet (s + 1) bh) := by
      have hrew : ∑ i ∈ scope ∩ T, flipN bh i =
          ∑ k ∈ (scope ∩ T).image (Fin.castAdd (s + 1)), axisEdges (n + (s + 1)) (liftSet (s + 1) bh) k := by
        rw [Finset.sum_image (fun a _ b _ h => Fin.castAdd_injective n (s + 1) h)]
        exact Finset.sum_congr rfl fun i _ => (liftSet_axisEdges bh hsum' i).symm
      rw [hrew]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have h2 := cube_isop_bound (n + (s + 1)) (liftSet (s + 1) bh)
    rw [liftSet_card bh hsum', F_pow_two_succ] at h2
    calc ∑ i ∈ scope ∩ T, flipN bh i
        ≤ (s + 1) * 2 ^ s := le_trans h1 h2
      _ = 2 ^ s * (s + 1) := mul_comm _ _

lemma row_tight_structure {n : ℕ} (scope T : Finset (Fin n)) (s : ℕ) (bh : Finset (Fin n) → ℕ)
    (hsum : ∑ x : Finset (Fin n), bh x = 2 * 2 ^ s)
    (hsupp : ∀ x, ¬ x ⊆ scope → bh x = 0)
    (htight : ∑ i ∈ T, flipN bh i = 2 ^ s * min (s + 1) (scope ∩ T).card) :
    ∃ (J : Finset (Fin n)) (v : Finset (Fin n)) (ch : Finset (Fin n) → ℕ),
      J ⊆ scope ∩ T ∧ J.card = min (s + 1) (scope ∩ T).card ∧
      v ⊆ (scope ∩ T) \ J ∧
      (∑ y : Finset (Fin n), ch y = 2 ^ (s + 1 - min (s + 1) (scope ∩ T).card)) ∧
      (∀ y, ¬ y ⊆ scope \ T → ch y = 0) ∧
      (∀ x, bh x = if x ⊆ scope ∧ x ∩ ((scope ∩ T) \ J) = v then ch (x \ T) else 0) ∧
      (∀ i ∈ T, flipN bh i = if i ∈ J then 2 ^ s else 0) ∧
      (∀ i, i ∉ T → flipN bh i = 2 ^ (min (s + 1) (scope ∩ T).card) * flipN ch i) := by
  have hsumA : ∑ i ∈ T, flipN bh i = ∑ i ∈ scope ∩ T, flipN bh i := by
    symm
    refine Finset.sum_subset Finset.inter_subset_right fun i hiT hiNot => ?_
    have hiSc : i ∉ scope := fun h => hiNot (Finset.mem_inter.mpr ⟨h, hiT⟩)
    exact flipN_eq_zero_of_not_mem bh scope hsupp i hiSc
  by_cases hle : (scope ∩ T).card ≤ s + 1
  ·
    have hrank : min (s + 1) (scope ∩ T).card = (scope ∩ T).card := Nat.min_eq_right hle
    have hall : ∀ i ∈ scope ∩ T, flipN bh i = 2 ^ s := by
      have h1 : ∑ i ∈ scope ∩ T, flipN bh i = ∑ _i ∈ scope ∩ T, 2 ^ s := by
        rw [← hsumA, htight, hrank, Finset.sum_const, smul_eq_mul, mul_comm]
      exact (Finset.sum_eq_sum_iff_of_le fun i _ => flipN_le_half bh (2 ^ s) hsum i).mp h1
    have hinv : ∀ i ∈ scope ∩ T, ∀ x : Finset (Fin n), bh (insert i x) = bh x := by
      intro i hi x
      have hiff := (flipN_eq_half_iff bh (2 ^ s) hsum i).mp (hall i hi)
      by_cases hix : i ∈ x
      · rw [Finset.insert_eq_of_mem hix]
      · exact (hiff x hix).symm
    have hinv_union : ∀ (u : Finset (Fin n)), u ⊆ scope ∩ T → ∀ x, bh (x ∪ u) = bh x := by
      intro u hu
      induction u using Finset.induction_on with
      | empty => intro x; simp
      | @insert a u' ha ih =>
        intro x
        rw [Finset.union_insert, hinv a (hu (Finset.mem_insert_self a u'))]
        exact ih (fun b hb => hu (Finset.mem_insert_of_mem hb)) x
    let ch : Finset (Fin n) → ℕ := fun y => if y ⊆ scope \ T then bh y else 0
    have hbh_eq : ∀ x, bh x = if x ⊆ scope ∧ x ∩ ((scope ∩ T) \ (scope ∩ T)) = ∅ then ch (x \ T) else 0 := by
      intro x
      simp only [Finset.sdiff_self, Finset.inter_empty, and_true]
      by_cases hx : x ⊆ scope
      · rw [if_pos hx]
        have hxT : x \ T ⊆ scope \ T := Finset.sdiff_subset_sdiff hx subset_rfl
        have hch : ch (x \ T) = bh (x \ T) := if_pos hxT
        rw [hch]
        have hx_split : x = (x \ T) ∪ (x ∩ T) := by
          ext a; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
        have hxIT : x ∩ T ⊆ scope ∩ T := Finset.inter_subset_inter_right hx
        conv_lhs => rw [hx_split]
        exact hinv_union (x ∩ T) hxIT (x \ T)
      · rw [if_neg hx]; exact hsupp x hx
    have hsum_ch : ∑ y : Finset (Fin n), ch y = 2 ^ (s + 1 - (scope ∩ T).card) := by
      have h1 : 2 ^ (scope ∩ T).card * ∑ y : Finset (Fin n), ch y = ∑ x : Finset (Fin n), bh x := by
        have hpart : ∑ x : Finset (Fin n), bh x =
            ∑ y ∈ (scope \ T).powerset, ∑ u ∈ (scope ∩ T).powerset, bh (y ∪ u) := by
          have hsupp_sum : ∑ x : Finset (Fin n), bh x = ∑ x ∈ scope.powerset, bh x := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hsupp x (by simpa using hx)
          rw [hsupp_sum, ← Finset.sum_product']
          symm
          refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
          · intro p hp
            rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
            rw [Finset.mem_powerset]
            exact Finset.union_subset (hp.1.trans Finset.sdiff_subset) (hp.2.trans Finset.inter_subset_left)
          · intro p1 hp1 p2 hp2 heq
            rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp1 hp2
            have hd1 : Disjoint p1.1 T := Disjoint.mono_left hp1.1 Finset.sdiff_disjoint
            have hd2 : Disjoint p2.1 T := Disjoint.mono_left hp2.1 Finset.sdiff_disjoint
            have h1' : (p1.1 ∪ p1.2) \ T = p1.1 := by
              ext a; simp only [Finset.mem_sdiff, Finset.mem_union]
              constructor
              · rintro ⟨h | h, hnt⟩
                · exact h
                · exact absurd (hp1.2 h |> Finset.mem_inter.mp |>.2) hnt
              · intro h; exact ⟨Or.inl h, Finset.disjoint_left.mp hd1 h⟩
            have h2' : (p2.1 ∪ p2.2) \ T = p2.1 := by
              ext a; simp only [Finset.mem_sdiff, Finset.mem_union]
              constructor
              · rintro ⟨h | h, hnt⟩
                · exact h
                · exact absurd (hp2.2 h |> Finset.mem_inter.mp |>.2) hnt
              · intro h; exact ⟨Or.inl h, Finset.disjoint_left.mp hd2 h⟩
            have h3' : (p1.1 ∪ p1.2) ∩ T = p1.2 := by
              ext a; simp only [Finset.mem_inter, Finset.mem_union]
              constructor
              · rintro ⟨h | h, ht⟩
                · exact absurd ht (Finset.disjoint_left.mp hd1 h)
                · exact h
              · intro h; exact ⟨Or.inr h, (Finset.mem_inter.mp (hp1.2 h)).2⟩
            have h4' : (p2.1 ∪ p2.2) ∩ T = p2.2 := by
              ext a; simp only [Finset.mem_inter, Finset.mem_union]
              constructor
              · rintro ⟨h | h, ht⟩
                · exact absurd ht (Finset.disjoint_left.mp hd2 h)
                · exact h
              · intro h; exact ⟨Or.inr h, (Finset.mem_inter.mp (hp2.2 h)).2⟩
            exact Prod.ext (by rw [← h1', ← h2', heq]) (by rw [← h3', ← h4', heq])
          · intro x hx
            rw [Finset.mem_powerset] at hx
            refine ⟨(x \ T, x ∩ T), ?_, ?_⟩
            · rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
              exact ⟨Finset.sdiff_subset_sdiff hx subset_rfl, Finset.inter_subset_inter_right hx⟩
            · ext a; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
          · intro _ _; rfl
        rw [hpart]
        have hch_sum : ∑ y : Finset (Fin n), ch y = ∑ y ∈ (scope \ T).powerset, bh y := by
          have h1' : ∑ y : Finset (Fin n), ch y = ∑ y ∈ (scope \ T).powerset, ch y := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => by
              dsimp [ch]; rw [if_neg (by simpa using hy)]
          rw [h1']
          exact Finset.sum_congr rfl fun y hy => if_pos (Finset.mem_powerset.mp hy)
        rw [hch_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hinner : ∑ u ∈ (scope ∩ T).powerset, bh (y ∪ u) = ∑ _u ∈ (scope ∩ T).powerset, bh y :=
          Finset.sum_congr rfl fun u hu => hinv_union u (Finset.mem_powerset.mp hu) y
        rw [hinner, Finset.sum_const, Finset.card_powerset, smul_eq_mul]
      rw [hsum] at h1
      have hpow : 2 * 2 ^ s = 2 ^ (scope ∩ T).card * 2 ^ (s + 1 - (scope ∩ T).card) := by
        rw [← pow_add, Nat.add_sub_of_le hle, pow_succ']
      rw [hpow] at h1
      exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) h1
    refine ⟨scope ∩ T, ∅, ch, subset_rfl, hrank.symm, Finset.empty_subset _, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrank]; exact hsum_ch
    · intro y hy; exact if_neg hy
    · exact hbh_eq
    · intro i hiT
      by_cases hi : i ∈ scope ∩ T
      · rw [if_pos hi]; exact hall i hi
      · rw [if_neg hi]
        have hiSc : i ∉ scope := fun h => hi (Finset.mem_inter.mpr ⟨h, hiT⟩)
        exact flipN_eq_zero_of_not_mem bh scope hsupp i hiSc
    · intro i hiNotT
      rw [hrank]
      by_cases hiSc : i ∉ scope
      · rw [flipN_eq_zero_of_not_mem bh scope hsupp i hiSc,
            flipN_eq_zero_of_not_mem ch (scope \ T) (fun y hy => if_neg hy) i (fun h => hiSc (Finset.mem_sdiff.mp h).1),
            mul_zero]
      · push Not at hiSc
        dsimp [flipN]
        have hleft : ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin n) => i ∉ x), min (bh x) (bh (insert i x)) =
            ∑ x ∈ (scope.powerset).filter (fun x => i ∉ x), min (bh x) (bh (insert i x)) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ _)) fun x hx hnot => ?_
          have hxSc : ¬ x ⊆ scope := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h, (Finset.mem_filter.mp hx).2⟩)
          rw [hsupp x hxSc, Nat.zero_min]
        have hright : ∑ y ∈ Finset.univ.filter (fun y : Finset (Fin n) => i ∉ y), min (ch y) (ch (insert i y)) =
            ∑ y ∈ ((scope \ T).powerset).filter (fun y => i ∉ y), min (bh y) (bh (insert i y)) := by
          symm
          have h1' : ∑ y ∈ Finset.univ.filter (fun y : Finset (Fin n) => i ∉ y), min (ch y) (ch (insert i y)) =
              ∑ y ∈ ((scope \ T).powerset).filter (fun y => i ∉ y), min (ch y) (ch (insert i y)) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ _)) fun y hy hnot => ?_
            have hySc : ¬ y ⊆ scope \ T := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h, (Finset.mem_filter.mp hy).2⟩)
            dsimp [ch]; rw [if_neg hySc, Nat.zero_min]
          rw [h1']
          refine Finset.sum_congr rfl fun y hy => ?_
          have hySub : y ⊆ scope \ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hy).1
          have hySub2 : insert i y ⊆ scope \ T := Finset.insert_subset (Finset.mem_sdiff.mpr ⟨hiSc, hiNotT⟩) hySub
          dsimp [ch]; rw [if_pos hySub, if_pos hySub2]
        rw [hleft, hright, Finset.mul_sum]
        have hbij : ∑ x ∈ (scope.powerset).filter (fun x => i ∉ x), min (bh x) (bh (insert i x)) =
            ∑ y ∈ ((scope \ T).powerset).filter (fun y => i ∉ y),
              ∑ u ∈ (scope ∩ T).powerset, min (bh (y ∪ u)) (bh (insert i (y ∪ u))) := by
          rw [← Finset.sum_product']
          symm
          refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
          · intro p hp
            rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset] at hp
            rw [Finset.mem_filter, Finset.mem_powerset]
            refine ⟨Finset.union_subset (hp.1.1.trans Finset.sdiff_subset) (hp.2.trans Finset.inter_subset_left), ?_⟩
            intro hiU
            rcases Finset.mem_union.mp hiU with h1 | h2
            · exact hp.1.2 h1
            · exact hiNotT (Finset.mem_inter.mp (hp.2 h2)).2
          · intro p1 hp1 p2 hp2 heq
            rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset] at hp1 hp2
            have hd1 : Disjoint p1.1 T := Disjoint.mono_left hp1.1.1 Finset.sdiff_disjoint
            have hd2 : Disjoint p2.1 T := Disjoint.mono_left hp2.1.1 Finset.sdiff_disjoint
            have h1' : (p1.1 ∪ p1.2) \ T = p1.1 := by
              ext a; simp only [Finset.mem_sdiff, Finset.mem_union]
              constructor
              · rintro ⟨h | h, hnt⟩
                · exact h
                · exact absurd (Finset.mem_inter.mp (hp1.2 h)).2 hnt
              · intro h; exact ⟨Or.inl h, Finset.disjoint_left.mp hd1 h⟩
            have h2' : (p2.1 ∪ p2.2) \ T = p2.1 := by
              ext a; simp only [Finset.mem_sdiff, Finset.mem_union]
              constructor
              · rintro ⟨h | h, hnt⟩
                · exact h
                · exact absurd (Finset.mem_inter.mp (hp2.2 h)).2 hnt
              · intro h; exact ⟨Or.inl h, Finset.disjoint_left.mp hd2 h⟩
            have h3' : (p1.1 ∪ p1.2) ∩ T = p1.2 := by
              ext a; simp only [Finset.mem_inter, Finset.mem_union]
              constructor
              · rintro ⟨h | h, ht⟩
                · exact absurd ht (Finset.disjoint_left.mp hd1 h)
                · exact h
              · intro h; exact ⟨Or.inr h, (Finset.mem_inter.mp (hp1.2 h)).2⟩
            have h4' : (p2.1 ∪ p2.2) ∩ T = p2.2 := by
              ext a; simp only [Finset.mem_inter, Finset.mem_union]
              constructor
              · rintro ⟨h | h, ht⟩
                · exact absurd ht (Finset.disjoint_left.mp hd2 h)
                · exact h
              · intro h; exact ⟨Or.inr h, (Finset.mem_inter.mp (hp2.2 h)).2⟩
            exact Prod.ext (by rw [← h1', ← h2', heq]) (by rw [← h3', ← h4', heq])
          · intro x hx
            rw [Finset.mem_filter, Finset.mem_powerset] at hx
            refine ⟨(x \ T, x ∩ T), ?_, ?_⟩
            · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset]
              exact ⟨⟨Finset.sdiff_subset_sdiff hx.1 subset_rfl, fun h => hx.2 (Finset.mem_sdiff.mp h).1⟩,
                     Finset.inter_subset_inter_right hx.1⟩
            · ext a; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
          · intro _ _; rfl
        rw [hbij]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hinner : ∑ u ∈ (scope ∩ T).powerset, min (bh (y ∪ u)) (bh (insert i (y ∪ u))) =
            ∑ _u ∈ (scope ∩ T).powerset, min (bh y) (bh (insert i y)) := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have huSub := Finset.mem_powerset.mp hu
          rw [hinv_union u huSub y, ← Finset.insert_union, hinv_union u huSub (insert i y)]
        rw [hinner, Finset.sum_const, Finset.card_powerset, smul_eq_mul]
  ·
    have hlt : s + 1 < (scope ∩ T).card := by omega
    have hrank : min (s + 1) (scope ∩ T).card = s + 1 := Nat.min_eq_left (by omega)
    have hsum' : ∑ x : Finset (Fin n), bh x = 2 ^ (s + 1) := by rw [hsum, pow_succ']
    let S := liftSet (s + 1) bh
    have hScard : S.card = 2 ^ (s + 1) := liftSet_card bh hsum'
    have hSbound : cubeEdges (n + (s + 1)) S ≤ F (2 ^ (s + 1)) := by
      simpa [hScard] using cube_isop_bound (n + (s + 1)) S
    have hA_edges : ∑ k ∈ (scope ∩ T).image (Fin.castAdd (s + 1)), axisEdges (n + (s + 1)) S k = F (2 ^ (s + 1)) := by
      rw [Finset.sum_image (fun a _ b _ h => Fin.castAdd_injective n (s + 1) h)]
      rw [Finset.sum_congr rfl fun i _ => liftSet_axisEdges bh hsum' i, ← hsumA, htight, hrank, F_pow_two_succ, mul_comm]
    have hSedges : cubeEdges (n + (s + 1)) S = F (2 ^ (s + 1)) := by
      have hge : F (2 ^ (s + 1)) ≤ cubeEdges (n + (s + 1)) S := by
        rw [← hA_edges]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      omega
    have hZeroOut : ∀ k : Fin (n + (s + 1)), k ∉ (scope ∩ T).image (Fin.castAdd (s + 1)) → axisEdges (n + (s + 1)) S k = 0 := by
      intro k hk
      have hsplit : cubeEdges (n + (s + 1)) S =
          ∑ m ∈ (scope ∩ T).image (Fin.castAdd (s + 1)), axisEdges (n + (s + 1)) S m +
          ∑ m ∈ Finset.univ \ (scope ∩ T).image (Fin.castAdd (s + 1)), axisEdges (n + (s + 1)) S m := by
        dsimp [cubeEdges]
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      rw [hSedges, hA_edges] at hsplit
      have hrem0 : ∑ m ∈ Finset.univ \ (scope ∩ T).image (Fin.castAdd (s + 1)), axisEdges (n + (s + 1)) S m = 0 := by omega
      exact (Finset.sum_eq_zero_iff.mp hrem0) k (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩)
    obtain ⟨Jall, call, hJall_card, hSeq⟩ := cube_isop_eq (n + (s + 1)) (s + 1) S hScard hSedges

    have hAxis_Jall : ∀ k : Fin (n + (s + 1)), axisEdges (n + (s + 1)) S k = if k ∈ Jall then 2 ^ s else 0 := by
      intro k
      by_cases hk : k ∈ Jall
      · rw [if_pos hk]

        have hmem_upd : ∀ x ∈ S, Function.update x k true ∈ S := by
          intro x hx
          rw [hSeq, Finset.mem_filter] at hx ⊢
          refine ⟨Finset.mem_univ _, fun m hm => ?_⟩
          have hne : m ≠ k := fun h => hm (h ▸ hk)
          simp [hne, hx.2 m hm]
        have hmem_updF : ∀ x ∈ S, Function.update x k false ∈ S := by
          intro x hx
          rw [hSeq, Finset.mem_filter] at hx ⊢
          refine ⟨Finset.mem_univ _, fun m hm => ?_⟩
          have hne : m ≠ k := fun h => hm (h ▸ hk)
          simp [hne, hx.2 m hm]
        have hfilt_eq : S.filter (fun x => x k = false ∧ Function.update x k true ∈ S) = S.filter (fun x => x k = false) := by
          ext x; simp only [Finset.mem_filter]
          exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hmem_upd x h1⟩⟩
        have hcard_eq : (S.filter (fun x => x k = false)).card = (S.filter (fun x => x k = true)).card := by
          refine Finset.card_bij (fun x _ => Function.update x k true) ?_ ?_ ?_
          · intro x hx
            rw [Finset.mem_filter] at hx ⊢
            exact ⟨hmem_upd x hx.1, by simp⟩
          · intro x1 hx1 x2 hx2 heq
            rw [Finset.mem_filter] at hx1 hx2
            funext m
            by_cases hm : m = k
            · subst hm; rw [hx1.2, hx2.2]
            · have := congrFun heq m; simpa [hm] using this
          · intro y hy
            rw [Finset.mem_filter] at hy
            refine ⟨Function.update y k false, Finset.mem_filter.mpr ⟨hmem_updF y hy.1, by simp⟩, ?_⟩
            funext m
            by_cases hm : m = k
            · subst hm; simp [hy.2]
            · simp [hm]
        have hsum_card : (S.filter (fun x => x k = false)).card + (S.filter (fun x => x k = true)).card = S.card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; cases x k <;> simp
          · rw [Finset.disjoint_left]; intro x h1 h2
            rw [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
        dsimp [axisEdges]
        rw [hfilt_eq]
        rw [hScard, pow_succ'] at hsum_card
        omega
      · rw [if_neg hk]
        dsimp [axisEdges]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx ⟨hxf, hxt⟩
        rw [hSeq, Finset.mem_filter] at hx hxt
        have h1 := hx.2 k hk
        have h2 := hxt.2 k hk
        simp at h2
        rw [hxf] at h1; rw [← h1] at h2; cases h2
    have hJall_sub : Jall ⊆ (scope ∩ T).image (Fin.castAdd (s + 1)) := by
      intro k hk
      by_contra hnot
      have h1 := hZeroOut k hnot
      have h2 := hAxis_Jall k
      rw [if_pos hk] at h2
      have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
      omega
    let J : Finset (Fin n) := (scope ∩ T).filter (fun i => Fin.castAdd (s + 1) i ∈ Jall)
    have hJ_sub : J ⊆ scope ∩ T := Finset.filter_subset _ _
    have hJ_img : J.image (Fin.castAdd (s + 1)) = Jall := by
      ext k
      simp only [J, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨i, ⟨_, hi⟩, rfl⟩; exact hi
      · intro hk
        rcases Finset.mem_image.mp (hJall_sub hk) with ⟨i, hi, rfl⟩
        exact ⟨i, ⟨hi, hk⟩, rfl⟩
    have hJ_card : J.card = s + 1 := by
      rw [← hJall_card, ← hJ_img, Finset.card_image_of_injective _ (Fin.castAdd_injective n (s + 1))]

    have hLabel_false : ∀ j : Fin (s + 1), call (Fin.natAdd n j) = false := by
      have hSne : S.Nonempty := Finset.card_pos.mp (by rw [hScard]; exact Nat.two_pow_pos _)
      obtain ⟨x0, hx0⟩ := hSne
      have hx0_lift : bitsToNat (s + 1) (fun j => x0 (Fin.natAdd n j)) <
          bh (Finset.univ.filter (fun i : Fin n => x0 (Fin.castAdd (s + 1) i) = true)) :=
        (Finset.mem_filter.mp hx0).2

      let x0' : Fin (n + (s + 1)) → Bool :=
        Fin.append (fun i : Fin n => x0 (Fin.castAdd (s + 1) i)) (fun _ => false)
      have hx0'_in : x0' ∈ S := by
        dsimp [S, liftSet]
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 : Finset.univ.filter (fun i : Fin n => x0' (Fin.castAdd (s + 1) i) = true) =
            Finset.univ.filter (fun i : Fin n => x0 (Fin.castAdd (s + 1) i) = true) := by
          ext i; simp [x0', Fin.append_left]
        have h2 : bitsToNat (s + 1) (fun j => x0' (Fin.natAdd n j)) = 0 := by
          simp [x0', Fin.append_right, bitsToNat]
        rw [h1, h2]
        omega
      intro j
      have hnotJ : Fin.natAdd n j ∉ Jall := by
        intro hmem
        rcases Finset.mem_image.mp (hJall_sub hmem) with ⟨i, _, heq⟩
        have := congrArg Fin.val heq; simp at this; omega
      rw [hSeq, Finset.mem_filter] at hx0'_in
      have := hx0'_in.2 (Fin.natAdd n j) hnotJ
      simpa [x0', Fin.append_right] using this.symm

    let cN : Fin n → Bool := fun i => call (Fin.castAdd (s + 1) i)
    let y0 : Finset (Fin n) := (scope \ T).filter (fun i => cN i = true)
    let v : Finset (Fin n) := ((scope ∩ T) \ J).filter (fun i => cN i = true)
    have hcN_out : ∀ i : Fin n, i ∉ scope → cN i = false := by
      intro i hiSc
      by_contra hne
      have htrue : cN i = true := by cases h : cN i <;> simp_all

      obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by rw [hScard]; exact Nat.two_pow_pos _)
      have hnotJ : Fin.castAdd (s + 1) i ∉ Jall := by
        intro hm; rcases Finset.mem_image.mp (hJall_sub hm) with ⟨a, ha, heq⟩
        exact hiSc ((Fin.castAdd_injective n (s + 1) heq ▸ Finset.mem_inter.mp ha).1)
      have hx0_i : x0 (Fin.castAdd (s + 1) i) = true := by
        rw [hSeq, Finset.mem_filter] at hx0
        rw [hx0.2 _ hnotJ]; exact htrue
      have hlt0 := (Finset.mem_filter.mp hx0).2
      have hnotSub : ¬ Finset.univ.filter (fun a : Fin n => x0 (Fin.castAdd (s + 1) a) = true) ⊆ scope := by
        intro hsub
        exact hiSc (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx0_i⟩))
      rw [hsupp _ hnotSub] at hlt0
      omega
    have hbh_val : ∀ u : Finset (Fin n),
        bh u = if u ⊆ scope ∧ u ∩ ((scope ∩ T) \ J) = v ∧ u \ T = y0 then 1 else 0 := by
      intro u
      have hiff : 0 < bh u ↔ u ⊆ scope ∧ u ∩ ((scope ∩ T) \ J) = v ∧ u \ T = y0 := by
        let x0 : Fin (n + (s + 1)) → Bool := Fin.append (fun i : Fin n => decide (i ∈ u)) (fun _ => false)
        have hmemS : 0 < bh u ↔ x0 ∈ S := by
          simp only [S, liftSet, Finset.mem_filter, Finset.mem_univ, true_and]
          have h1 : Finset.univ.filter (fun i : Fin n => x0 (Fin.castAdd (s + 1) i) = true) = u := by
            ext i; simp [x0, Fin.append_left]
          have h2 : bitsToNat (s + 1) (fun j => x0 (Fin.natAdd n j)) = 0 := by
            simp [x0, Fin.append_right, bitsToNat]
          rw [h1, h2]
        rw [hmemS, hSeq, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
        constructor
        · intro hx
          have hall_n : ∀ i : Fin n, i ∉ J → decide (i ∈ u) = cN i := by
            intro i hiJ
            have hnotJ : Fin.castAdd (s + 1) i ∉ Jall := by
              rw [← hJ_img]; intro hm
              rcases Finset.mem_image.mp hm with ⟨a, ha, heq⟩
              exact hiJ (Fin.castAdd_injective n (s + 1) heq ▸ ha)
            simpa [x0, Fin.append_left, cN] using hx (Fin.castAdd (s + 1) i) hnotJ
          refine ⟨?_, ?_, ?_⟩
          · intro i hiu
            by_contra hiSc
            have hiJ : i ∉ J := fun h => hiSc (Finset.mem_inter.mp (hJ_sub h)).1
            have h1 := hall_n i hiJ
            rw [hcN_out i hiSc] at h1
            simp [hiu] at h1
          · ext i
            simp only [Finset.mem_inter, Finset.mem_sdiff, v, Finset.mem_filter]
            constructor
            · rintro ⟨hiu, hiScT, hiJ⟩
              refine ⟨⟨hiScT, hiJ⟩, ?_⟩
              have := hall_n i hiJ; simpa [hiu] using this.symm
            · rintro ⟨⟨hiScT, hiJ⟩, hc⟩
              refine ⟨?_, hiScT, hiJ⟩
              have := hall_n i hiJ; rw [hc] at this; simpa using this
          · ext i
            simp only [Finset.mem_sdiff, y0, Finset.mem_filter]
            constructor
            · rintro ⟨hiu, hiT⟩
              have hiJ : i ∉ J := fun h => hiT (Finset.mem_inter.mp (hJ_sub h)).2
              have hiSc : i ∈ scope := by
                by_contra hns
                have h1 := hall_n i hiJ; rw [hcN_out i hns] at h1; simp [hiu] at h1
              have h1 := hall_n i hiJ
              exact ⟨⟨hiSc, hiT⟩, by simpa [hiu] using h1.symm⟩
            · rintro ⟨⟨hiSc, hiT⟩, hc⟩
              have hiJ : i ∉ J := fun h => hiT (Finset.mem_inter.mp (hJ_sub h)).2
              have h1 := hall_n i hiJ; rw [hc] at h1
              exact ⟨by simpa using h1, hiT⟩
        · rintro ⟨huSc, huv, huy⟩ k hk
          revert hk
          refine Fin.addCases (fun i hk => ?_) (fun j hk => ?_) k
          · simp only [x0, Fin.append_left]
            have hiJ : i ∉ J := fun h => by
              have hm : Fin.castAdd (s + 1) i ∈ Jall := hJ_img ▸ Finset.mem_image_of_mem (Fin.castAdd (s + 1)) h
              exact hk hm
            by_cases hiSc : i ∈ scope
            · by_cases hiT : i ∈ T
              · have hiM : i ∈ (scope ∩ T) \ J := Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hiSc, hiT⟩, hiJ⟩
                have hiff_v : i ∈ u ↔ i ∈ v := by
                  rw [← huv]; simp [hiM]
                simp only [v, Finset.mem_filter, hiM, true_and] at hiff_v
                cases hc : cN i with
                | false =>
                  have hnu : i ∉ u := fun h => by have := hiff_v.mp h; rw [hc] at this; cases this
                  simpa [cN, hnu] using hc.symm
                | true =>
                  have hu : i ∈ u := hiff_v.mpr hc
                  simpa [cN, hu] using hc.symm
              · have hiM : i ∈ scope \ T := Finset.mem_sdiff.mpr ⟨hiSc, hiT⟩
                have hiff_y : i ∈ u ↔ i ∈ y0 := by
                  rw [← huy]; simp [hiT]
                simp only [y0, Finset.mem_filter, hiM, true_and] at hiff_y
                cases hc : cN i with
                | false =>
                  have hnu : i ∉ u := fun h => by have := hiff_y.mp h; rw [hc] at this; cases this
                  simpa [cN, hnu] using hc.symm
                | true =>
                  have hu : i ∈ u := hiff_y.mpr hc
                  simpa [cN, hu] using hc.symm
            · have hnotu : i ∉ u := fun h => hiSc (huSc h)
              have hc : cN i = false := hcN_out i hiSc
              simpa [cN, hnotu] using hc.symm
          · simp only [x0, Fin.append_right]
            exact (hLabel_false j).symm
      have hle1 : bh u ≤ 1 := by
        by_contra hgt
        have hge2 : 2 ≤ bh u := by omega
        let x1 : Fin (n + (s + 1)) → Bool := Fin.append (fun i : Fin n => decide (i ∈ u)) (natToBits (s + 1) 1)
        have hx1_in : x1 ∈ S := by
          dsimp [S, liftSet]
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have h1 : Finset.univ.filter (fun i : Fin n => x1 (Fin.castAdd (s + 1) i) = true) = u := by
            ext i; simp [x1, Fin.append_left]
          have h2 : bitsToNat (s + 1) (fun j => x1 (Fin.natAdd n j)) = 1 := by
            have hfun : (fun j : Fin (s + 1) => x1 (Fin.natAdd n j)) = natToBits (s + 1) 1 := by
              funext j; simp [x1, Fin.append_right]
            rw [hfun, bitsToNat_natToBits (s + 1) 1 (by
              have : 2 ≤ 2 ^ (s + 1) := by rw [pow_succ']; have := Nat.two_pow_pos s; omega
              omega)]
          rw [h1, h2]; omega
        rw [hSeq, Finset.mem_filter] at hx1_in
        have hnotJ0 : Fin.natAdd n (0 : Fin (s + 1)) ∉ Jall := by
          intro hm; rcases Finset.mem_image.mp (hJall_sub hm) with ⟨i, _, heq⟩
          have := congrArg Fin.val heq; simp at this; omega
        have h1 := hx1_in.2 (Fin.natAdd n 0) hnotJ0
        have h2 := hLabel_false 0
        rw [h2] at h1
        simp [x1, Fin.append_right, natToBits] at h1
      by_cases hc : u ⊆ scope ∧ u ∩ ((scope ∩ T) \ J) = v ∧ u \ T = y0
      · rw [if_pos hc]; have := hiff.mpr hc; omega
      · rw [if_neg hc]; have : ¬ 0 < bh u := fun h => hc (hiff.mp h); omega
    let ch : Finset (Fin n) → ℕ := fun y => if y = y0 then 1 else 0
    refine ⟨J, v, ch, hJ_sub, by rw [hrank, hJ_card], Finset.filter_subset _ _, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrank, Nat.sub_self, pow_zero]
      simp [ch]
    · intro y hy
      dsimp [ch]
      rw [if_neg]
      intro heq; subst heq
      exact hy (Finset.filter_subset _ _)
    · intro x
      rw [hbh_val x]
      dsimp [ch]
      by_cases h1 : x ⊆ scope ∧ x ∩ ((scope ∩ T) \ J) = v
      · rw [if_pos h1]
        by_cases h2 : x \ T = y0
        · rw [if_pos h2, if_pos ⟨h1.1, h1.2, h2⟩]
        · rw [if_neg h2, if_neg (fun h => h2 h.2.2)]
      · rw [if_neg h1, if_neg (fun h => h1 ⟨h.1, h.2.1⟩)]
    · intro i hiT
      rw [← liftSet_axisEdges bh hsum' i, hAxis_Jall (Fin.castAdd (s + 1) i)]
      by_cases hiJ : i ∈ J
      · rw [if_pos hiJ, if_pos (hJ_img ▸ Finset.mem_image_of_mem (Fin.castAdd (s + 1)) hiJ)]
      · rw [if_neg hiJ, if_neg]
        intro hm; rw [← hJ_img] at hm
        rcases Finset.mem_image.mp hm with ⟨a, ha, heq⟩
        exact hiJ (Fin.castAdd_injective n (s + 1) heq ▸ ha)
    · intro i hiNotT
      have hnotImg : Fin.castAdd (s + 1) i ∉ (scope ∩ T).image (Fin.castAdd (s + 1)) := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨a, ha, heq⟩
        exact hiNotT ((Fin.castAdd_injective n (s + 1) heq ▸ Finset.mem_inter.mp ha).2)
      have h0 : flipN bh i = 0 := by
        rw [← liftSet_axisEdges bh hsum' i]
        exact hZeroOut _ hnotImg
      have hch0 : flipN ch i = 0 := by
        dsimp [flipN, ch]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hne : x ≠ insert i x := fun h => (Finset.mem_filter.mp hx).2 (h ▸ Finset.mem_insert_self i x)
        by_cases hx0 : x = y0
        · rw [if_pos hx0, if_neg (fun h => hne (hx0.trans h.symm))]; simp
        · rw [if_neg hx0]; simp
      rw [h0, hch0, mul_zero]

lemma row_lift_properties {n : ℕ} (scope T J v : Finset (Fin n)) (s : ℕ)
    (ch : Finset (Fin n) → ℕ)
    (hJ_sub : J ⊆ scope ∩ T) (hJ_card : J.card = min (s + 1) (scope ∩ T).card)
    (hv_sub : v ⊆ (scope ∩ T) \ J)
    (hch_sum : ∑ y : Finset (Fin n), ch y = 2 ^ (s + 1 - min (s + 1) (scope ∩ T).card))
    (hch_supp : ∀ y, ¬ y ⊆ scope \ T → ch y = 0) :
    let bh : Finset (Fin n) → ℕ := fun x =>
      if x ⊆ scope ∧ x ∩ ((scope ∩ T) \ J) = v then ch (x \ T) else 0
    (∑ x : Finset (Fin n), bh x = 2 * 2 ^ s) ∧
    (∀ x, ¬ x ⊆ scope → bh x = 0) ∧
    (∀ i ∈ T, flipN bh i = if i ∈ J then 2 ^ s else 0) ∧
    (∀ i, i ∉ T → flipN bh i = 2 ^ (min (s + 1) (scope ∩ T).card) * flipN ch i) := by
  intro bh
  have hbh_supp : ∀ x, ¬ x ⊆ scope → bh x = 0 := fun x hx => if_neg (fun h => hx h.1)
  have hdisj_yJ : ∀ y u : Finset (Fin n), y ⊆ scope \ T → u ⊆ J →
      (y ∪ v ∪ u) \ T = y ∧ (y ∪ v ∪ u) ∩ ((scope ∩ T) \ J) = v ∧ (y ∪ v ∪ u) ∩ J = u := by
    intro y u hy hu
    have hvT : v ⊆ T := hv_sub.trans (Finset.sdiff_subset.trans Finset.inter_subset_right)
    have huT : u ⊆ T := hu.trans (hJ_sub.trans Finset.inter_subset_right)
    refine ⟨?_, ?_, ?_⟩
    · ext a; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨(ha | ha) | ha, hnt⟩
        · exact ha
        · exact absurd (hvT ha) hnt
        · exact absurd (huT ha) hnt
      · intro ha; exact ⟨Or.inl (Or.inl ha), (Finset.mem_sdiff.mp (hy ha)).2⟩
    · ext a; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨(ha | ha) | ha, ⟨haSc, haT⟩, haJ⟩
        · exact absurd haT (Finset.mem_sdiff.mp (hy ha)).2
        · exact ha
        · exact absurd (hu ha) haJ
      · intro ha
        have h := Finset.mem_sdiff.mp (hv_sub ha)
        exact ⟨Or.inl (Or.inr ha), Finset.mem_inter.mp h.1, h.2⟩
    · ext a; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨(ha | ha) | ha, haJ⟩
        · exact absurd (Finset.mem_inter.mp (hJ_sub haJ)).2 (Finset.mem_sdiff.mp (hy ha)).2
        · exact absurd haJ (Finset.mem_sdiff.mp (hv_sub ha)).2
        · exact ha
      · intro ha; exact ⟨Or.inr ha, hu ha⟩
  have hbh_sum : ∑ x : Finset (Fin n), bh x = 2 * 2 ^ s := by
    have h1 : ∑ x : Finset (Fin n), bh x =
        ∑ y ∈ (scope \ T).powerset, ∑ u ∈ J.powerset, ch y := by
      have hfilt : ∑ x : Finset (Fin n), bh x =
          ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin n) => x ⊆ scope ∧ x ∩ ((scope ∩ T) \ J) = v), ch (x \ T) := by
        dsimp [bh]; rw [← Finset.sum_filter]
      rw [hfilt, ← Finset.sum_product']
      symm
      refine Finset.sum_bij (fun p _ => p.1 ∪ v ∪ p.2) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
        have hd := hdisj_yJ p.1 p.2 hp.1 hp.2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, hd.2.1⟩
        exact Finset.union_subset (Finset.union_subset (hp.1.trans Finset.sdiff_subset)
          (hv_sub.trans (Finset.sdiff_subset.trans Finset.inter_subset_left)))
          (hp.2.trans (hJ_sub.trans Finset.inter_subset_left))
      · intro p1 hp1 p2 hp2 heq
        rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp1 hp2
        have hd1 := hdisj_yJ p1.1 p1.2 hp1.1 hp1.2
        have hd2 := hdisj_yJ p2.1 p2.2 hp2.1 hp2.2
        exact Prod.ext (by rw [← hd1.1, ← hd2.1, heq]) (by rw [← hd1.2.2, ← hd2.2.2, heq])
      · intro x hx
        rw [Finset.mem_filter] at hx
        refine ⟨(x \ T, x ∩ J), ?_, ?_⟩
        · rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
          exact ⟨Finset.sdiff_subset_sdiff hx.2.1 subset_rfl, Finset.inter_subset_right⟩
        · ext a
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
          constructor
          · rintro ((⟨h1, _⟩ | h2) | ⟨h1, _⟩)
            · exact h1
            · rw [← hx.2.2] at h2; exact (Finset.mem_inter.mp h2).1
            · exact h1
          · intro ha
            by_cases haT : a ∈ T
            · by_cases haJ : a ∈ J
              · exact Or.inr ⟨ha, haJ⟩
              · left; right
                rw [← hx.2.2]
                exact Finset.mem_inter.mpr ⟨ha, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hx.2.1 ha, haT⟩, haJ⟩⟩
            · exact Or.inl (Or.inl ⟨ha, haT⟩)
      · intro p hp
        rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
        rw [(hdisj_yJ p.1 p.2 hp.1 hp.2).1]
    rw [h1]
    have hch_pow : ∑ y ∈ (scope \ T).powerset, ch y = ∑ y : Finset (Fin n), ch y := by
      refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => hch_supp y (by simpa using hy)
    have h2 : ∑ y ∈ (scope \ T).powerset, ∑ _u ∈ J.powerset, ch y = 2 ^ J.card * ∑ y : Finset (Fin n), ch y := by
      rw [← hch_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by rw [Finset.sum_const, Finset.card_powerset, smul_eq_mul]
    rw [h2, hch_sum, hJ_card, ← pow_add, Nat.add_sub_of_le (Nat.min_le_left _ _), pow_succ']
  refine ⟨hbh_sum, hbh_supp, ?_, ?_⟩
  · intro i hiT
    by_cases hiJ : i ∈ J
    · rw [if_pos hiJ]
      rw [flipN_eq_half_iff bh (2 ^ s) hbh_sum i]
      intro x hix
      have hiSc : i ∈ scope := (Finset.mem_inter.mp (hJ_sub hiJ)).1
      have hsub_iff : insert i x ⊆ scope ↔ x ⊆ scope := by
        constructor
        · exact fun h => (Finset.subset_insert i x).trans h
        · exact fun h => Finset.insert_subset hiSc h
      have hinter_eq : insert i x ∩ ((scope ∩ T) \ J) = x ∩ ((scope ∩ T) \ J) := by
        ext a; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff]
        constructor
        · rintro ⟨rfl | hax, h1, h2⟩
          · exact absurd hiJ h2
          · exact ⟨hax, h1, h2⟩
        · rintro ⟨hax, h1, h2⟩; exact ⟨Or.inr hax, h1, h2⟩
      have hsdiff_eq : insert i x \ T = x \ T := by
        ext a; simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hax, hnt⟩
          · exact absurd hiT hnt
          · exact ⟨hax, hnt⟩
        · rintro ⟨hax, hnt⟩; exact ⟨Or.inr hax, hnt⟩
      dsimp [bh]
      simp only [hsub_iff, hinter_eq, hsdiff_eq]
    · rw [if_neg hiJ]
      by_cases hiSc : i ∈ scope
      · dsimp [flipN]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hix : i ∉ x := (Finset.mem_filter.mp hx).2
        have hiM : i ∈ (scope ∩ T) \ J := Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hiSc, hiT⟩, hiJ⟩
        by_cases hiv : i ∈ v
        · have hne : x ∩ ((scope ∩ T) \ J) ≠ v := fun h => hix (Finset.mem_inter.mp (h.symm ▸ hiv)).1
          dsimp [bh]; rw [if_neg (fun h => hne h.2), Nat.zero_min]
        · have hne : insert i x ∩ ((scope ∩ T) \ J) ≠ v := fun h =>
            hiv (h ▸ Finset.mem_inter.mpr ⟨Finset.mem_insert_self i x, hiM⟩)
          have h0 : bh (insert i x) = 0 := if_neg (fun h => hne h.2)
          rw [h0, Nat.min_zero]
      · exact flipN_eq_zero_of_not_mem bh scope hbh_supp i hiSc
  · intro i hiNotT
    by_cases hiSc : i ∉ scope
    · rw [flipN_eq_zero_of_not_mem bh scope hbh_supp i hiSc,
          flipN_eq_zero_of_not_mem ch (scope \ T) hch_supp i (fun h => hiSc (Finset.mem_sdiff.mp h).1),
          mul_zero]
    · push Not at hiSc
      dsimp [flipN]
      have hleft : ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin n) => i ∉ x), min (bh x) (bh (insert i x)) =
          ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin n) => i ∉ x ∧ x ⊆ scope ∧ x ∩ ((scope ∩ T) \ J) = v),
            min (ch (x \ T)) (ch (insert i (x \ T))) := by
        have h1 : ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin n) => i ∉ x), min (bh x) (bh (insert i x)) =
            ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin n) => i ∉ x ∧ x ⊆ scope ∧ x ∩ ((scope ∩ T) \ J) = v),
              min (bh x) (bh (insert i x)) := by
          symm
          refine Finset.sum_subset (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩)
            fun x hx hnot => ?_
          have hix := (Finset.mem_filter.mp hx).2
          have hfail : ¬ (x ⊆ scope ∧ x ∩ ((scope ∩ T) \ J) = v) := fun h =>
            hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hix, h⟩)
          dsimp [bh]; rw [if_neg hfail, Nat.zero_min]
        rw [h1]
        refine Finset.sum_congr rfl fun x hx => ?_
        rcases (Finset.mem_filter.mp hx).2 with ⟨_, hxSc, hxV⟩
        have hxSc' : insert i x ⊆ scope := Finset.insert_subset hiSc hxSc
        have hxV' : insert i x ∩ ((scope ∩ T) \ J) = v := by
          rw [← hxV]
          ext a; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff]
          constructor
          · rintro ⟨rfl | hax, h1, _⟩
            · exact absurd h1.2 hiNotT
            · exact ⟨hax, h1, by assumption⟩
          · rintro ⟨hax, h1, h2⟩; exact ⟨Or.inr hax, h1, h2⟩
        have hsdiff : insert i x \ T = insert i (x \ T) := by
          ext a; simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hax, hnt⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hax, hnt⟩
          · rintro (rfl | ⟨hax, hnt⟩)
            · exact ⟨Or.inl rfl, hiNotT⟩
            · exact ⟨Or.inr hax, hnt⟩
        dsimp [bh]
        rw [if_pos ⟨hxSc, hxV⟩, if_pos ⟨hxSc', hxV'⟩, hsdiff]
      have hright : ∑ y ∈ Finset.univ.filter (fun y : Finset (Fin n) => i ∉ y), min (ch y) (ch (insert i y)) =
          ∑ y ∈ ((scope \ T).powerset).filter (fun y => i ∉ y), min (ch y) (ch (insert i y)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ _)) fun y hy hnot => ?_
        have hySc : ¬ y ⊆ scope \ T := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h, (Finset.mem_filter.mp hy).2⟩)
        rw [hch_supp y hySc, Nat.zero_min]
      rw [hleft, hright, ← hJ_card]
      have hbij : ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin n) => i ∉ x ∧ x ⊆ scope ∧ x ∩ ((scope ∩ T) \ J) = v),
            min (ch (x \ T)) (ch (insert i (x \ T))) =
          ∑ y ∈ ((scope \ T).powerset).filter (fun y => i ∉ y),
            ∑ _u ∈ J.powerset, min (ch y) (ch (insert i y)) := by
        rw [← Finset.sum_product']
        symm
        refine Finset.sum_bij (fun p _ => p.1 ∪ v ∪ p.2) ?_ ?_ ?_ ?_
        · intro p hp
          rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset] at hp
          have hd := hdisj_yJ p.1 p.2 hp.1.1 hp.2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, ?_, hd.2.1⟩
          · intro hiU
            rcases Finset.mem_union.mp hiU with h12 | h3
            · rcases Finset.mem_union.mp h12 with h1 | h2
              · exact hp.1.2 h1
              · exact hiNotT (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hv_sub h2)).1).2
            · exact hiNotT (Finset.mem_inter.mp (hJ_sub (hp.2 h3))).2
          · exact Finset.union_subset (Finset.union_subset (hp.1.1.trans Finset.sdiff_subset)
              (hv_sub.trans (Finset.sdiff_subset.trans Finset.inter_subset_left)))
              (hp.2.trans (hJ_sub.trans Finset.inter_subset_left))
        · intro p1 hp1 p2 hp2 heq
          rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset] at hp1 hp2
          have hd1 := hdisj_yJ p1.1 p1.2 hp1.1.1 hp1.2
          have hd2 := hdisj_yJ p2.1 p2.2 hp2.1.1 hp2.2
          exact Prod.ext (by rw [← hd1.1, ← hd2.1, heq]) (by rw [← hd1.2.2, ← hd2.2.2, heq])
        · intro x hx
          rw [Finset.mem_filter] at hx
          rcases hx.2 with ⟨hix, hxSc, hxV⟩
          refine ⟨(x \ T, x ∩ J), ?_, ?_⟩
          · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset]
            exact ⟨⟨Finset.sdiff_subset_sdiff hxSc subset_rfl, fun h => hix (Finset.mem_sdiff.mp h).1⟩,
                   Finset.inter_subset_right⟩
          · ext a
            simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
            constructor
            · rintro ((⟨h1, _⟩ | h2) | ⟨h1, _⟩)
              · exact h1
              · rw [← hxV] at h2; exact (Finset.mem_inter.mp h2).1
              · exact h1
            · intro ha
              by_cases haT : a ∈ T
              · by_cases haJ : a ∈ J
                · exact Or.inr ⟨ha, haJ⟩
                · left; right; rw [← hxV]
                  exact Finset.mem_inter.mpr ⟨ha, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hxSc ha, haT⟩, haJ⟩⟩
              · exact Or.inl (Or.inl ⟨ha, haT⟩)
        · intro p hp
          rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset] at hp
          rw [(hdisj_yJ p.1 p.2 hp.1.1 hp.2).1]
      rw [hbij, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by rw [Finset.sum_const, Finset.card_powerset, smul_eq_mul]

lemma main_proof (n f : Nat) (axes : Fin f → Finset (Fin n)) (s : Fin f → Nat)
    (q : Fin n → Nat) (T : Finset (Fin n)) :
  let W := Finset (Fin n)
  let H := fun h => 2 ^ s h
  let rank := fun h => min (s h + 1) ((axes h ∩ T).card)
  let K := 1 + ∑ h : Fin f, 2 * H h
  let B := Fin f → W → Fin K
  let shape := fun (scope : Fin f → W) (mass : Fin f → Nat) (b : B) =>
    ∀ h, (∑ x : W, (b h x).val) = mass h ∧ ∀ x : W, ¬ x ⊆ scope h → (b h x).val = 0
  let flip := fun (b : W → Fin K) (i : Fin n) =>
    ((Finset.univ : Finset W).filter (fun x => i ∉ x)).sum
      (fun x => min (b x).val (b (insert i x)).val)
  let banks := (Finset.univ : Finset B).filter (fun b =>
    shape axes (fun h => 2 * H h) b ∧ ∀ i, q i ≤ ∑ h, flip (b h) i)
  let routes := (Finset.univ : Finset (Fin f → W)).filter (fun J =>
    (∀ h, J h ⊆ axes h ∩ T ∧ (J h).card = rank h) ∧
    ∀ i ∈ T, q i = ∑ h, if i ∈ J h then H h else 0)
  let residual := (Finset.univ : Finset B).filter (fun b =>
    shape (fun h => axes h \ T) (fun h => 2 ^ (s h + 1 - rank h)) b ∧
    ∀ i, i ∉ T → q i ≤ ∑ h, 2 ^ rank h * flip (b h) i)
  T.sum q = ∑ h, H h * rank h →
    banks.card = (∏ h, 2 ^ ((axes h ∩ T).card - rank h)) * routes.card * residual.card := by
  intro W H rank K B shape flip banks routes residual hTight

  let triples : Finset ((Fin f → W) × (Fin f → W) × B) :=
    Finset.univ.filter (fun p =>
      p.1 ∈ routes ∧ (∀ h, p.2.1 h ⊆ (axes h ∩ T) \ p.1 h) ∧ p.2.2 ∈ residual)
  have hcard_triples : triples.card = (∏ h, 2 ^ ((axes h ∩ T).card - rank h)) * routes.card * residual.card := by
    let fiber : (Fin f → W) → Finset (Fin f → W) := fun J =>
      Finset.univ.filter (fun v => ∀ h, v h ⊆ (axes h ∩ T) \ J h)
    have hfiber_card : ∀ J ∈ routes, (fiber J).card = ∏ h, 2 ^ ((axes h ∩ T).card - rank h) := by
      intro J hJ
      have hJprop : ∀ h, J h ⊆ axes h ∩ T ∧ (J h).card = rank h := (Finset.mem_filter.mp hJ).2.1
      have hpi : fiber J = Fintype.piFinset (fun h => ((axes h ∩ T) \ J h).powerset) := by
        ext v; simp [fiber, Fintype.mem_piFinset, Finset.mem_powerset]
      rw [hpi, Fintype.card_piFinset]
      refine Finset.prod_congr rfl fun h _ => ?_
      rw [Finset.card_powerset]
      congr 1
      have hc : ((axes h ∩ T) \ J h).card = (axes h ∩ T).card - (J h).card :=
        Finset.card_sdiff_of_subset (hJprop h).1
      rw [hc, (hJprop h).2]
    have hpart : triples = routes.biUnion (fun J =>
        (fiber J ×ˢ residual).image (fun p => (J, p.1, p.2))) := by
      ext ⟨J, v, c⟩
      simp only [triples, fiber, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_image, Finset.mem_product]
      constructor
      · rintro ⟨hJ, hv, hc⟩; exact ⟨J, hJ, (v, c), ⟨hv, hc⟩, rfl⟩
      · rintro ⟨J', hJ', ⟨v', c'⟩, ⟨hv', hc'⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
        rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
        exact ⟨hJ', hv', hc'⟩
    rw [hpart, Finset.card_biUnion]
    · have hsum : ∑ J ∈ routes, ((fiber J ×ˢ residual).image (fun p => (J, p.1, p.2))).card =
          ∑ _J ∈ routes, (∏ h, 2 ^ ((axes h ∩ T).card - rank h)) * residual.card := by
        refine Finset.sum_congr rfl fun J hJ => ?_
        rw [Finset.card_image_of_injective _ (fun a b h => by
          rcases Prod.mk.inj h with ⟨_, h2⟩; exact h2)]
        rw [Finset.card_product, hfiber_card J hJ]
      rw [hsum, Finset.sum_const, smul_eq_mul]
      ring
    · intro J1 _ J2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨p1, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨p2, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  trans triples.card
  swap
  · exact hcard_triples

  have hltK : ∀ (h : Fin f) (m : ℕ), m ≤ 2 * H h → m < K := fun h m hm => by
    have hle : 2 * H h ≤ ∑ h' : Fin f, 2 * H h' :=
      Finset.single_le_sum (f := fun h' => 2 * H h') (fun _ _ => Nat.zero_le _) (Finset.mem_univ h)
    dsimp [K]; omega
  let liftB : ((Fin f → W) × (Fin f → W) × B) → B := fun p h x =>
    if x ⊆ axes h ∧ x ∩ ((axes h ∩ T) \ p.1 h) = p.2.1 h then p.2.2 h (x \ T) else ⟨0, by dsimp [K]; omega⟩
  symm
  refine Finset.card_bij (fun p _ => liftB p) ?_ ?_ ?_
  ·
    intro ⟨J, v, c⟩ hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hJ, hv, hc⟩
    rcases (Finset.mem_filter.mp hJ).2 with ⟨hJprop, hJq⟩
    rcases (Finset.mem_filter.mp hc).2 with ⟨hcShape, hcq⟩
    have hrow : ∀ h : Fin f,
        (∑ x : W, (liftB (J, v, c) h x).val = 2 * H h) ∧
        (∀ x : W, ¬ x ⊆ axes h → (liftB (J, v, c) h x).val = 0) ∧
        (∀ i ∈ T, flip (liftB (J, v, c) h) i = if i ∈ J h then H h else 0) ∧
        (∀ i, i ∉ T → flip (liftB (J, v, c) h) i = 2 ^ rank h * flip (c h) i) := by
      intro h
      have hval : ∀ x : W, (liftB (J, v, c) h x).val =
          if x ⊆ axes h ∧ x ∩ ((axes h ∩ T) \ J h) = v h then (c h (x \ T)).val else 0 := fun x => by
        dsimp [liftB]; split_ifs <;> rfl
      have hflip : ∀ i, flip (liftB (J, v, c) h) i =
          flipN (fun x => if x ⊆ axes h ∧ x ∩ ((axes h ∩ T) \ J h) = v h then (c h (x \ T)).val else 0) i := fun i => by
        dsimp [flip, flipN]
        exact Finset.sum_congr rfl fun x _ => by rw [hval x, hval (insert i x)]
      have hlp := row_lift_properties (axes h) T (J h) (v h) (s h) (fun y => (c h y).val)
        (hJprop h).1 (hJprop h).2 (hv h) (hcShape h).1 (hcShape h).2
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [hval] using hlp.1
      · intro x hx; rw [hval x]; exact hlp.2.1 x hx
      · intro i hiT; rw [hflip i]; exact hlp.2.2.1 i hiT
      · intro i hiNotT; rw [hflip i]; exact hlp.2.2.2 i hiNotT
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ⟨fun h => ⟨(hrow h).1, (hrow h).2.1⟩, fun i => ?_⟩⟩
    by_cases hiT : i ∈ T
    · rw [hJq i hiT]
      have hsum_eq : ∑ h : Fin f, flip (liftB (J, v, c) h) i = ∑ h : Fin f, if i ∈ J h then H h else 0 :=
        Finset.sum_congr rfl fun h _ => (hrow h).2.2.1 i hiT
      rw [hsum_eq]
    · have hsum_eq : ∑ h : Fin f, flip (liftB (J, v, c) h) i = ∑ h : Fin f, 2 ^ rank h * flip (c h) i :=
        Finset.sum_congr rfl fun h _ => (hrow h).2.2.2 i hiT
      rw [hsum_eq]
      exact hcq i hiT
  ·
    intro ⟨J1, v1, c1⟩ hp1 ⟨J2, v2, c2⟩ hp2 heq
    rcases (Finset.mem_filter.mp hp1).2 with ⟨hJ1, hv1, hc1⟩
    rcases (Finset.mem_filter.mp hp2).2 with ⟨hJ2, hv2, hc2⟩
    rcases (Finset.mem_filter.mp hJ1).2 with ⟨hJ1p, _⟩
    rcases (Finset.mem_filter.mp hJ2).2 with ⟨hJ2p, _⟩
    rcases (Finset.mem_filter.mp hc1).2 with ⟨hc1S, _⟩
    rcases (Finset.mem_filter.mp hc2).2 with ⟨hc2S, _⟩
    have hlp1 : ∀ h,
        (∀ i ∈ T, flip (liftB (J1, v1, c1) h) i = if i ∈ J1 h then H h else 0) := by
      intro h i hiT
      have hval : ∀ x : W, (liftB (J1, v1, c1) h x).val =
          if x ⊆ axes h ∧ x ∩ ((axes h ∩ T) \ J1 h) = v1 h then (c1 h (x \ T)).val else 0 := fun x => by
        dsimp [liftB]; split_ifs <;> rfl
      have hflip : flip (liftB (J1, v1, c1) h) i =
          flipN (fun x => if x ⊆ axes h ∧ x ∩ ((axes h ∩ T) \ J1 h) = v1 h then (c1 h (x \ T)).val else 0) i := by
        dsimp [flip, flipN]
        exact Finset.sum_congr rfl fun x _ => by rw [hval x, hval (insert i x)]
      rw [hflip]
      exact (row_lift_properties (axes h) T (J1 h) (v1 h) (s h) (fun y => (c1 h y).val)
        (hJ1p h).1 (hJ1p h).2 (hv1 h) (hc1S h).1 (hc1S h).2).2.2.1 i hiT
    have hlp2 : ∀ h,
        (∀ i ∈ T, flip (liftB (J2, v2, c2) h) i = if i ∈ J2 h then H h else 0) := by
      intro h i hiT
      have hval : ∀ x : W, (liftB (J2, v2, c2) h x).val =
          if x ⊆ axes h ∧ x ∩ ((axes h ∩ T) \ J2 h) = v2 h then (c2 h (x \ T)).val else 0 := fun x => by
        dsimp [liftB]; split_ifs <;> rfl
      have hflip : flip (liftB (J2, v2, c2) h) i =
          flipN (fun x => if x ⊆ axes h ∧ x ∩ ((axes h ∩ T) \ J2 h) = v2 h then (c2 h (x \ T)).val else 0) i := by
        dsimp [flip, flipN]
        exact Finset.sum_congr rfl fun x _ => by rw [hval x, hval (insert i x)]
      rw [hflip]
      exact (row_lift_properties (axes h) T (J2 h) (v2 h) (s h) (fun y => (c2 h y).val)
        (hJ2p h).1 (hJ2p h).2 (hv2 h) (hc2S h).1 (hc2S h).2).2.2.1 i hiT
    have hJeq : J1 = J2 := by
      funext h; ext i
      by_cases hiT : i ∈ T
      · have h1 := hlp1 h i hiT
        have h2 := hlp2 h i hiT
        rw [heq] at h1
        have hpos : 0 < H h := Nat.two_pow_pos (s h)
        by_cases h1m : i ∈ J1 h <;> by_cases h2m : i ∈ J2 h <;> simp_all
      · exact ⟨fun hm => absurd (Finset.mem_inter.mp ((hJ1p h).1 hm)).2 hiT,
               fun hm => absurd (Finset.mem_inter.mp ((hJ2p h).1 hm)).2 hiT⟩
    subst hJeq
    have hveq : v1 = v2 := by
      funext h

      have hne : ∃ y : W, 0 < (c1 h y).val := by
        by_contra hall
        push Not at hall
        have h0 : ∑ y : W, (c1 h y).val = 0 := Finset.sum_eq_zero fun y _ => Nat.eq_zero_of_le_zero (hall y)
        rw [(hc1S h).1] at h0
        exact absurd h0 (Nat.ne_of_gt (Nat.two_pow_pos (s h + 1 - rank h)))
      obtain ⟨y, hy⟩ := hne
      have hySub : y ⊆ axes h \ T := by
        by_contra hns
        have h0 := (hc1S h).2 y hns
        rw [h0] at hy
        exact lt_irrefl 0 hy
      let x := y ∪ v1 h
      have hxSub : x ⊆ axes h := Finset.union_subset (hySub.trans Finset.sdiff_subset)
        ((hv1 h).trans (Finset.sdiff_subset.trans Finset.inter_subset_left))
      have hxV1 : x ∩ ((axes h ∩ T) \ J1 h) = v1 h := by
        apply Finset.ext; intro a; dsimp only [x]
        rw [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        constructor
        · rintro ⟨ha | ha, ⟨_, haT⟩, _⟩
          · exact absurd haT (Finset.mem_sdiff.mp (hySub ha)).2
          · exact ha
        · intro ha
          have hm := Finset.mem_sdiff.mp (hv1 h ha)
          exact ⟨Or.inr ha, Finset.mem_inter.mp hm.1, hm.2⟩
      have hxT : x \ T = y := by
        apply Finset.ext; intro a; dsimp only [x]
        rw [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨ha | ha, hnt⟩
          · exact ha
          · exact absurd (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hv1 h ha)).1).2 hnt
        · intro ha; exact ⟨Or.inl ha, (Finset.mem_sdiff.mp (hySub ha)).2⟩
      have hpos : 0 < (liftB (J1, v1, c1) h x).val := by
        dsimp [liftB]; rw [if_pos ⟨hxSub, hxV1⟩, hxT]; exact hy
      rw [heq] at hpos
      dsimp [liftB] at hpos
      by_cases hxV2 : x ⊆ axes h ∧ x ∩ ((axes h ∩ T) \ J1 h) = v2 h
      · exact hxV1.symm.trans hxV2.2
      · rw [if_neg hxV2] at hpos; simp at hpos
    subst hveq
    have hceq : c1 = c2 := by
      funext h y
      by_cases hy : y ⊆ axes h \ T
      · let x := y ∪ v1 h
        have hxSub : x ⊆ axes h := Finset.union_subset (hy.trans Finset.sdiff_subset)
          ((hv1 h).trans (Finset.sdiff_subset.trans Finset.inter_subset_left))
        have hxV : x ∩ ((axes h ∩ T) \ J1 h) = v1 h := by
          apply Finset.ext; intro a; dsimp only [x]
          rw [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
          constructor
          · rintro ⟨ha | ha, ⟨_, haT⟩, _⟩
            · exact absurd haT (Finset.mem_sdiff.mp (hy ha)).2
            · exact ha
          · intro ha
            have hm := Finset.mem_sdiff.mp (hv1 h ha)
            exact ⟨Or.inr ha, Finset.mem_inter.mp hm.1, hm.2⟩
        have hxT : x \ T = y := by
          apply Finset.ext; intro a; dsimp only [x]
          rw [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨ha | ha, hnt⟩
            · exact ha
            · exact absurd (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hv1 h ha)).1).2 hnt
          · intro ha; exact ⟨Or.inl ha, (Finset.mem_sdiff.mp (hy ha)).2⟩
        have h1 := congrFun (congrFun heq h) x
        dsimp [liftB] at h1
        rw [if_pos ⟨hxSub, hxV⟩, if_pos ⟨hxSub, hxV⟩, hxT] at h1
        exact h1
      · exact Fin.ext (by rw [(hc1S h).2 y hy, (hc2S h).2 y hy])
    subst hceq; rfl
  ·
    intro b hb
    rcases (Finset.mem_filter.mp hb).2 with ⟨hbShape, hbq⟩

    have hrow_le : ∀ h : Fin f, ∑ i ∈ T, flip (b h) i ≤ H h * rank h := fun h =>
      row_bound (axes h) T (s h) (fun x => (b h x).val) (hbShape h).1 (hbShape h).2
    have hsum_chain : T.sum q ≤ ∑ i ∈ T, ∑ h : Fin f, flip (b h) i :=
      Finset.sum_le_sum fun i _ => hbq i
    have hsum_comm : ∑ i ∈ T, ∑ h : Fin f, flip (b h) i = ∑ h : Fin f, ∑ i ∈ T, flip (b h) i :=
      Finset.sum_comm
    have hsum_ub : ∑ h : Fin f, ∑ i ∈ T, flip (b h) i ≤ ∑ h : Fin f, H h * rank h :=
      Finset.sum_le_sum fun h _ => hrow_le h
    have hrow_eq : ∀ h : Fin f, ∑ i ∈ T, flip (b h) i = H h * rank h := by
      have heq_tot : ∑ h : Fin f, ∑ i ∈ T, flip (b h) i = ∑ h : Fin f, H h * rank h := by
        rw [← hTight] at hsum_ub; omega
      exact fun h => (Finset.sum_eq_sum_iff_of_le fun h' _ => hrow_le h').mp heq_tot h (Finset.mem_univ h)
    have hq_eq : ∀ i ∈ T, q i = ∑ h : Fin f, flip (b h) i := by
      have heq_tot : ∑ i ∈ T, q i = ∑ i ∈ T, ∑ h : Fin f, flip (b h) i := by
        rw [hsum_comm]; rw [hTight]; omega
      exact (Finset.sum_eq_sum_iff_of_le fun i _ => hbq i).mp heq_tot
    have hstruct : ∀ h : Fin f,
        ∃ (Jh vh : W) (ch : W → ℕ),
          Jh ⊆ axes h ∩ T ∧ Jh.card = rank h ∧
          vh ⊆ (axes h ∩ T) \ Jh ∧
          (∑ y : W, ch y = 2 ^ (s h + 1 - rank h)) ∧
          (∀ y, ¬ y ⊆ axes h \ T → ch y = 0) ∧
          (∀ x, (b h x).val = if x ⊆ axes h ∧ x ∩ ((axes h ∩ T) \ Jh) = vh then ch (x \ T) else 0) ∧
          (∀ i ∈ T, flip (b h) i = if i ∈ Jh then H h else 0) ∧
          (∀ i, i ∉ T → flip (b h) i = 2 ^ rank h * flipN ch i) := fun h =>
      row_tight_structure (axes h) T (s h) (fun x => (b h x).val) (hbShape h).1 (hbShape h).2 (hrow_eq h)
    choose J v ch hspec using hstruct
    have hch_ltK : ∀ h y, ch h y < K := fun h y => by
      have h1 : ch h y ≤ ∑ y' : W, ch h y' :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
      rw [(hspec h).2.2.2.1] at h1
      have h2 : 2 ^ (s h + 1 - rank h) ≤ 2 * H h := by
        have hpow : 2 ^ (s h + 1 - rank h) ≤ 2 ^ (s h + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ'] at hpow; exact hpow
      exact hltK h (ch h y) (le_trans h1 h2)
    let c : B := fun h y => ⟨ch h y, hch_ltK h y⟩
    refine ⟨(J, v, c), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, fun h => (hspec h).2.2.1, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun h => ⟨(hspec h).1, (hspec h).2.1⟩, fun i hiT => ?_⟩
        rw [hq_eq i hiT]
        exact Finset.sum_congr rfl fun h _ => (hspec h).2.2.2.2.2.2.1 i hiT
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun h => ⟨(hspec h).2.2.2.1, (hspec h).2.2.2.2.1⟩, fun i hiNotT => ?_⟩
        have hsum_eq : ∑ h : Fin f, flip (b h) i = ∑ h : Fin f, 2 ^ rank h * flip (c h) i :=
          Finset.sum_congr rfl fun h _ => (hspec h).2.2.2.2.2.2.2 i hiNotT
        rw [← hsum_eq]
        exact hbq i
    · funext h x
      apply Fin.ext
      have h1 := (hspec h).2.2.2.2.2.1 x
      dsimp [liftB, c]
      split_ifs with hc
      · rw [if_pos hc] at h1; exact h1.symm
      · rw [if_neg hc] at h1; exact h1.symm

end PEqualNP.Outside.L_lib_1634_aux

theorem PEqualNP.Outside.L_lib_1634 : (∀ (n f : Nat) (axes : Fin f → Finset (Fin n)) (s : Fin f → Nat)
    (q : Fin n → Nat) (T : Finset (Fin n)),
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let H := fun h => 2 ^ s h
  let rank := fun h => min (s h + 1) ((axes h ∩ T).card)
  let K := 1 + ∑ h : Fin f, 2 * H h
  let B := Fin f → W → Fin K
  let shape := fun (scope : Fin f → W) (mass : Fin f → Nat) (b : B) =>
    ∀ h, (∑ x : W, (b h x).val) = mass h ∧ ∀ x : W, ¬ x ⊆ scope h → (b h x).val = 0
  let flip := fun (b : W → Fin K) (i : Fin n) =>
    ((Finset.univ : Finset W).filter (fun x => i ∉ x)).sum
      (fun x => min (b x).val (b (insert i x)).val)
  let banks := (Finset.univ : Finset B).filter (fun b =>
    shape axes (fun h => 2 * H h) b ∧ ∀ i, q i ≤ ∑ h, flip (b h) i)
  let routes := (Finset.univ : Finset (Fin f → W)).filter (fun J =>
    (∀ h, J h ⊆ axes h ∩ T ∧ (J h).card = rank h) ∧
    ∀ i ∈ T, q i = ∑ h, if i ∈ J h then H h else 0)
  let residual := (Finset.univ : Finset B).filter (fun b =>
    shape (fun h => axes h \ T) (fun h => 2 ^ (s h + 1 - rank h)) b ∧
    ∀ i, i ∉ T → q i ≤ ∑ h, 2 ^ rank h * flip (b h) i)
  T.sum q = ∑ h, H h * rank h →
    banks.card = (∏ h, 2 ^ ((axes h ∩ T).card - rank h)) * routes.card * residual.card) := by
  intro n f axes s q T W H rank K B shape flip banks routes residual hTight
  have h := PEqualNP.Outside.L_lib_1634_aux.main_proof n f axes s q T (by convert hTight using 1; refine Finset.sum_congr rfl fun h _ => by dsimp [H, rank]; congr!)
  convert h using 1
  · congr 1; ext b; simp only [banks, shape, flip, H]; congr!
  · congr 1
    · congr 1
      · refine Finset.prod_congr rfl fun i _ => by congr!
      · congr 1; ext J; simp only [routes, H, rank]; congr!
    · congr 1; ext b; simp only [residual, shape, flip, rank]; congr!
