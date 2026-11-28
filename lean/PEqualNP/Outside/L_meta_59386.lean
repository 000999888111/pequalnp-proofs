import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_59386_aux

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

section L59386

open Classical

abbrev V (k : ℕ) := Fin (k + 1) × Bool
abbrev W (k : ℕ) := Finset (V k)

def eV (k : ℕ) : V k ≃ Fin (2 * (k + 1)) where
  toFun p := ⟨2 * p.1.val + if p.2 then 1 else 0, by cases p.2 <;> simp <;> omega⟩
  invFun i := (⟨i.val / 2, by omega⟩, decide (i.val % 2 = 1))
  left_inv := by
    rintro ⟨⟨j, hj⟩, b⟩
    cases b <;> ext <;> simp <;> omega
  right_inv := by
    rintro ⟨i, hi⟩
    ext
    by_cases h : i % 2 = 1 <;> simp [h] <;> omega

def mapW (k : ℕ) : W k ≃ Finset (Fin (2 * (k + 1))) where
  toFun x := x.map (eV k).toEmbedding
  invFun u := u.map (eV k).symm.toEmbedding
  left_inv x := by
    ext p; simp
  right_inv u := by
    ext i; simp

lemma mem_mapW {k : ℕ} (x : W k) (i : Fin (2 * (k + 1))) :
    i ∈ mapW k x ↔ (eV k).symm i ∈ x := by
  simp [mapW]

lemma mem_mapW_eV {k : ℕ} (x : W k) (p : V k) :
    eV k p ∈ mapW k x ↔ p ∈ x := by
  simp [mapW]

lemma mapW_card {k : ℕ} (x : W k) : (mapW k x).card = x.card := by
  simp [mapW]

private lemma wires_length_eq (C : PEqualNP.CircuitLowerBounds.Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.gates.length := by
  unfold PEqualNP.CircuitLowerBounds.Circuit.wires
  have h : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (acc : List Bool),
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) acc).length =
      acc.length + gs.length := by
    intro gs
    induction gs with
    | nil => intro acc; simp
    | cons g gs ih =>
      intro acc
      rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]
      omega
  exact h C.gates x

private def remapIdx (n : ℕ) (σ : Fin n ≃ Fin n) (w : ℕ) : ℕ :=
  if h : w < n then (σ ⟨w, h⟩).val else w

private lemma remapIdx_lt {n m : ℕ} (σ : Fin n ≃ Fin n) {w : ℕ} (hw : w < n + m) :
    remapIdx n σ w < n + m := by
  unfold remapIdx
  split_ifs with h
  · have := (σ ⟨w, h⟩).isLt; omega
  · exact hw

private lemma wires_remap {n : ℕ} (σ : Fin n ≃ Fin n) (x y : List Bool)
    (hx : x.length = n) (hy : y.length = n)
    (hxy : ∀ i : Fin n, y.getD (σ i).val false = x.getD i.val false)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hrb : ∀ (j : ℕ) (hj : j < gs.length), ∀ i ∈ gs[j].inputs, i < n + j) :
    ∀ w < n + gs.length,
      (PEqualNP.CircuitLowerBounds.Circuit.wires
        ⟨gs.map (fun g => PEqualNP.CircuitLowerBounds.Gate.mk g.op (g.inputs.map (remapIdx n σ))), 0⟩ y).getD
        (remapIdx n σ w) false =
      (PEqualNP.CircuitLowerBounds.Circuit.wires ⟨gs, 0⟩ x).getD w false := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro w hw
    have hw' : w < n := by simp only [List.length_nil, Nat.add_zero] at hw; exact hw
    simp only [PEqualNP.CircuitLowerBounds.Circuit.wires, List.map_nil, List.foldl_nil]
    unfold remapIdx
    rw [dif_pos hw']
    exact hxy ⟨w, hw'⟩
  | append_singleton gs g ih =>
    have hrb_pre : ∀ (j : ℕ) (hj : j < gs.length), ∀ i ∈ gs[j].inputs, i < n + j := by
      intro j hj i hi
      have h1 := hrb j (by simp; omega) i (by rw [List.getElem_append_left hj]; exact hi)
      exact h1
    have hrb_g : ∀ i ∈ g.inputs, i < n + gs.length := by
      intro i hi
      have h1 := hrb gs.length (by simp) i (by simp [hi])
      exact h1
    have ih' := ih hrb_pre
    intro w hw
    have hw' : w < n + gs.length + 1 := by
      rw [List.length_append, List.length_singleton] at hw; omega
    set gs' := gs.map (fun g => PEqualNP.CircuitLowerBounds.Gate.mk g.op (g.inputs.map (remapIdx n σ)))
    set g' := PEqualNP.CircuitLowerBounds.Gate.mk g.op (g.inputs.map (remapIdx n σ))
    have hmap : (gs ++ [g]).map (fun g => PEqualNP.CircuitLowerBounds.Gate.mk g.op (g.inputs.map (remapIdx n σ))) = gs' ++ [g'] := by
      simp [gs', g']
    set wx := PEqualNP.CircuitLowerBounds.Circuit.wires ⟨gs, 0⟩ x
    set wy := PEqualNP.CircuitLowerBounds.Circuit.wires ⟨gs', 0⟩ y
    have hwx_len : wx.length = n + gs.length := by
      have := wires_length_eq ⟨gs, 0⟩ x; simpa [wx, hx] using this
    have hwy_len : wy.length = n + gs.length := by
      have := wires_length_eq ⟨gs', 0⟩ y; simpa [wy, hy, gs'] using this
    have hstep_x : PEqualNP.CircuitLowerBounds.Circuit.wires ⟨gs ++ [g], 0⟩ x =
        wx ++ [g.op.eval (g.inputs.map fun i => wx.getD i false)] := by
      simp [wx, PEqualNP.CircuitLowerBounds.Circuit.wires, List.foldl_append]
    have hstep_y : PEqualNP.CircuitLowerBounds.Circuit.wires ⟨gs' ++ [g'], 0⟩ y =
        wy ++ [g'.op.eval (g'.inputs.map fun i => wy.getD i false)] := by
      simp [wy, PEqualNP.CircuitLowerBounds.Circuit.wires, List.foldl_append]
    rw [hmap, hstep_y, hstep_x]
    have hval_eq : g'.op.eval (g'.inputs.map fun i => wy.getD i false) =
        g.op.eval (g.inputs.map fun i => wx.getD i false) := by
      dsimp [g']
      congr 1
      rw [List.map_map]
      refine List.map_congr_left fun i hi => ?_
      exact ih' i (hrb_g i hi)
    rw [hval_eq]
    by_cases hlt : w < n + gs.length
    · have hlt' : remapIdx n σ w < wy.length := by rw [hwy_len]; exact remapIdx_lt σ hlt
      have hlt'' : w < wx.length := by rw [hwx_len]; exact hlt
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt',
          List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt'']
      have h1 := ih' w hlt
      rw [List.getD_eq_getElem _ _ hlt', List.getD_eq_getElem _ _ hlt''] at h1
      exact h1
    · have hweq : w = n + gs.length := by omega
      subst hweq
      have hrem : remapIdx n σ (n + gs.length) = n + gs.length := by
        unfold remapIdx; rw [dif_neg (by omega)]
      rw [hrem]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_singleton, hwy_len]; omega),
          List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_singleton, hwx_len]; omega)]
      rw [List.getElem_append_right (by rw [hwy_len]), List.getElem_append_right (by rw [hwx_len])]
      simp [hwy_len, hwx_len]

private lemma readsBack_iff_getElem (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) :
    PEqualNP.MetaComplexity.NestedCover.ReadsBack n C ↔
    ∀ (j : ℕ) (hj : j < C.gates.length), ∀ i ∈ C.gates[j].inputs, i < n + j := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
  constructor
  · intro h j hj i hi
    exact h j hj i (by rw [List.getD_eq_getElem _ _ hj]; exact hi)
  · intro h j hj i hi
    rw [List.getD_eq_getElem _ _ hj] at hi
    exact h j hj i hi

private lemma fits_transport {X Y : Type} (e : X ≃ Y) (A : Finset X)
    (L₁ : List (X → Bool)) (L₂ : List (Y → Bool))
    (hnd1 : L₁.Nodup) (hnd2 : L₂.Nodup)
    (hmem : ∀ f : X → Bool, f ∈ L₁ ↔ (fun y => f (e.symm y)) ∈ L₂)
    (T₁ : Finset (X → Bool)) (T₂ : Finset (Y → Bool))
    (hT : ∀ f : X → Bool, f ∈ T₁ ↔ (fun y => f (e.symm y)) ∈ T₂)
    (p : ℕ) :
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack L₁.length C ∧
      C.output < L₁.length + C.size ∧ C.size ≤ p ∧
      ∀ f ∈ T₁, ∃ j < L₁.length + C.size,
        ∀ x ∈ A, (C.wires (L₁.map (fun g => g x))).getD j false = f x) ↔
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack L₂.length C ∧
      C.output < L₂.length + C.size ∧ C.size ≤ p ∧
      ∀ f ∈ T₂, ∃ j < L₂.length + C.size,
        ∀ y ∈ A.map e.toEmbedding, (C.wires (L₂.map (fun g => g y))).getD j false = f y) := by

  let toY : (X → Bool) → (Y → Bool) := fun f y => f (e.symm y)
  let toX : (Y → Bool) → (X → Bool) := fun g x => g (e x)
  have htoXY : ∀ f, toX (toY f) = f := fun f => by funext x; simp [toX, toY]
  have htoYX : ∀ g, toY (toX g) = g := fun g => by funext y; simp [toX, toY]
  have hmem2 : ∀ g : Y → Bool, g ∈ L₂ ↔ toX g ∈ L₁ := fun g => by
    have := hmem (toX g)
    change toX g ∈ L₁ ↔ toY (toX g) ∈ L₂ at this
    rw [htoYX] at this; exact this.symm
  have hlen : L₁.length = L₂.length := by
    have h1 : (L₁.map toY).toFinset = L₂.toFinset := by
      ext g; simp only [List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨f, hf, rfl⟩; exact (hmem f).mp hf
      · intro hg; exact ⟨toX g, (hmem2 g).mp hg, htoYX g⟩
    have hnd_map : (L₁.map toY).Nodup := hnd1.map fun f₁ f₂ h => by
      have := congrArg toX h; simpa [htoXY] using this
    have hc1 := List.toFinset_card_of_nodup hnd_map
    have hc2 := List.toFinset_card_of_nodup hnd2
    rw [h1] at hc1
    rw [List.length_map] at hc1
    omega

  have hfind : ∀ i : Fin L₁.length, ∃ j : Fin L₂.length, L₂[j.val] = toY L₁[i.val] := by
    intro i
    have hm : toY L₁[i.val] ∈ L₂ := (hmem L₁[i.val]).mp (List.getElem_mem i.isLt)
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hm
    exact ⟨⟨j, hj⟩, hjeq⟩
  choose σf hσf using hfind
  have hσ_inj : Function.Injective σf := by
    intro i₁ i₂ heq
    have h1 : toY L₁[i₁.val] = toY L₁[i₂.val] := by
      rw [← hσf i₁, ← hσf i₂, heq]
    have h2 : L₁[i₁.val] = L₁[i₂.val] := by
      have := congrArg toX h1; simpa [htoXY] using this
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd1).mp h2)
  let σ0 : Fin L₁.length ≃ Fin L₁.length :=
    Equiv.ofBijective (fun i => ⟨(σf i).val, by omega⟩)
      (Finite.injective_iff_bijective.mp fun i₁ i₂ h => hσ_inj (Fin.ext (by simpa using congrArg Fin.val h)))
  have hσ0 : ∀ i : Fin L₁.length, L₂[(σ0 i).val]'(by omega) = toY L₁[i.val] := fun i => hσf i

  have hdir : ∀ (X' Y' : Type) (e' : X' ≃ Y') (A' : Finset X')
      (L1 : List (X' → Bool)) (L2 : List (Y' → Bool))
      (hlen' : L1.length = L2.length)
      (σ' : Fin L1.length ≃ Fin L1.length)
      (hσ' : ∀ i : Fin L1.length, L2[(σ' i).val]'(by omega) = fun y => L1[i.val] (e'.symm y))
      (T1 : Finset (X' → Bool)) (T2 : Finset (Y' → Bool))
      (hT' : ∀ g ∈ T2, (fun x => g (e' x)) ∈ T1),
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack L1.length C ∧
        C.output < L1.length + C.size ∧ C.size ≤ p ∧
        ∀ f ∈ T1, ∃ j < L1.length + C.size,
          ∀ x ∈ A', (C.wires (L1.map (fun g => g x))).getD j false = f x) →
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack L2.length C ∧
        C.output < L2.length + C.size ∧ C.size ≤ p ∧
        ∀ g ∈ T2, ∃ j < L2.length + C.size,
          ∀ y ∈ A'.map e'.toEmbedding, (C.wires (L2.map (fun h => h y))).getD j false = g y) := by
    rintro X' Y' e' A' L1 L2 hlen' σ' hσ' T1 T2 hT' ⟨C, hmono, hrb, hout, hsize, hcov⟩
    let C' : PEqualNP.CircuitLowerBounds.Circuit :=
      ⟨C.gates.map (fun g => PEqualNP.CircuitLowerBounds.Gate.mk g.op (g.inputs.map (remapIdx L1.length σ'))),
       remapIdx L1.length σ' C.output⟩
    have hsz : C'.size = C.size := by simp [C', PEqualNP.CircuitLowerBounds.Circuit.size]
    refine ⟨C', ?_, ?_, ?_, by omega, ?_⟩
    · intro g hg
      rcases List.mem_map.mp hg with ⟨g0, hg0, rfl⟩
      have hm := hmono g0 hg0
      exact ⟨hm.1, by simp [hm.2]⟩
    · rw [readsBack_iff_getElem]
      intro j hj i hi
      simp only [C', List.length_map] at hj
      simp only [C', List.getElem_map] at hi
      rcases List.mem_map.mp hi with ⟨i0, hi0, rfl⟩
      have hrb' := (readsBack_iff_getElem L1.length C).mp hrb j hj i0 hi0
      rw [← hlen']
      exact remapIdx_lt σ' hrb'
    · rw [hsz, ← hlen']; exact remapIdx_lt σ' hout
    · intro g hg
      obtain ⟨j, hj, hjval⟩ := hcov (fun x => g (e' x)) (hT' g hg)
      refine ⟨remapIdx L1.length σ' j, by rw [hsz, ← hlen']; exact remapIdx_lt σ' hj, ?_⟩
      intro y hy
      rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
      have hw := wires_remap σ' (L1.map (fun h => h x)) (L2.map (fun h => h (e' x)))
        (by simp) (by simp [hlen'])
        (fun i => by
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp)]
          simp only [List.getElem_map]
          have h1 := congrFun (hσ' i) (e' x)
          simpa using h1)
        C.gates ((readsBack_iff_getElem L1.length C).mp hrb) j hj
      have h1 : (C'.wires (L2.map (fun h => h (e' x)))).getD (remapIdx L1.length σ' j) false =
          (C.wires (L1.map (fun h => h x))).getD j false := hw
      change (C'.wires (L2.map (fun h => h (e' x)))).getD (remapIdx L1.length σ' j) false = g (e' x)
      rw [h1, hjval x hx]
  constructor
  · exact hdir X Y e A L₁ L₂ hlen σ0 hσ0 T₁ T₂ (fun g hg => (hT (toX g)).mpr (by
      change toY (toX g) ∈ T₂; rwa [htoYX]))
  · intro h
    have hA : (A.map e.toEmbedding).map e.symm.toEmbedding = A := by ext x; simp
    let σ1 : Fin L₂.length ≃ Fin L₂.length :=
      { toFun := fun i => ⟨(σ0.symm ⟨i.val, by omega⟩).val, by omega⟩
        invFun := fun j => ⟨(σ0 ⟨j.val, by omega⟩).val, by omega⟩
        left_inv := fun i => Fin.ext (by simp)
        right_inv := fun j => Fin.ext (by simp) }
    have hσ1 : ∀ i : Fin L₂.length, L₁[(σ1 i).val]'(by omega) = fun x => L₂[i.val] (e x) := by
      intro i
      let j : Fin L₁.length := σ0.symm ⟨i.val, by omega⟩
      have hj2 : (σ0 j).val = i.val := by simp [j]
      have h2 : L₂[i.val] = toY L₁[j.val] := by
        have h1 := hσ0 j
        simpa [hj2] using h1
      change L₁[j.val] = fun x => L₂[i.val] (e x)
      funext x
      have h3 := congrFun h2 (e x)
      simp only [toY, Equiv.symm_apply_apply] at h3
      exact h3.symm
    have hres := hdir Y X e.symm (A.map e.toEmbedding) L₂ L₁ hlen.symm σ1 hσ1 T₂ T₁
      (fun f hf => (hT f).mp hf) h
    simpa [hA] using hres

end L59386

section L59386_main

open Classical

def bitV {k : ℕ} (v : V k) (x : W k) : Bool := decide (v ∈ x)
def negV {k : ℕ} (v : V k) (x : W k) : Bool := !(bitV v x)
def sameV {k : ℕ} (j : Fin (k + 1)) (x : W k) : Bool := bitV (j, false) x == bitV (j, true) x

noncomputable def rawV (k : ℕ) : Finset (W k → Bool) :=
  {fun _ => false, fun _ => true} ∪ Finset.univ.image (bitV (k := k)) ∪
    Finset.univ.image (sameV (k := k)) ∪ Finset.univ.image (fun j x => !(sameV (k := k) j x))

noncomputable def needV (k : ℕ) : Finset (W k → Bool) :=
  Finset.univ.image (negV (k := k)) ∪
    Finset.univ.image (fun j x => negV (k := k) (j, false) x && negV (k := k) (j, true) x) ∪
    Finset.univ.image (fun j x => bitV (k := k) (j, false) x && negV (k := k) (j, true) x) ∪
    Finset.univ.image (fun j x => negV (k := k) (j, false) x && bitV (k := k) (j, true) x)

noncomputable def keepsV (k : ℕ) (A : Finset (W k)) : Prop :=
  ∀ (S : W k) (p : ℕ),
    let L := (rawV k ∪ S.image (negV (k := k))).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ needV k, ∃ j < L.length + C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ j : Fin (k + 1), (j, false) ∈ S ∨ (j, true) ∈ S) ∧ 5 * (k + 1) - S.card ≤ p

def pairFlip {k : ℕ} (w : W k → ℕ) (j : Fin (k + 1)) : ℕ :=
  ((Finset.univ : Finset (W k)).filter (fun x => (j, false) ∉ x ∧ (j, true) ∉ x)).sum
    (fun x => min (w x) (w (insert (j, false) (insert (j, true) x))))

lemma keeps_criterion (k : ℕ) (w : W k → ℕ) (D : ℕ) (hD : 0 < D) :
    (∀ lost : W k → ℕ, (∑ x : W k, lost x) < D →
      keepsV k (Finset.univ.filter (fun x => lost x < w x))) ↔
    (∀ j : Fin (k + 1), D ≤ pairFlip w j) ∧
    (∀ f ∈ needV k, ∀ g ∈ needV k, f ≠ g → D ≤ (Finset.univ.filter (fun x => f x ≠ g x)).sum w) ∧
    (∀ f ∈ needV k, ∀ g ∈ rawV k, D ≤ (Finset.univ.filter (fun x => f x ≠ g x)).sum w) := by
  let n := 2 * (k + 1)
  let c := k + 1
  let E : Finset (Fin n × Fin n) := Finset.univ.image (fun j : Fin (k + 1) => (eV k (j, false), eV k (j, true)))
  let color : Fin n → Fin c := fun i => ((eV k).symm i).1
  have honto : Function.Surjective color := fun j => ⟨eV k (j, false), by simp [color]⟩
  have hsorted : ∀ e ∈ E, e.1 < e.2 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
    show (eV k (j, false)).val < (eV k (j, true)).val
    simp [eV]
  have hpart : ∀ U : Finset (Fin n),
      (∀ e ∈ E, e.1 ∈ U ↔ e.2 ∈ U) ↔ ∀ i₁ i₂, color i₁ = color i₂ → (i₁ ∈ U ↔ i₂ ∈ U) := by
    intro U
    constructor
    · intro h i₁ i₂ heq
      have h1 : i₁ = eV k ((eV k).symm i₁) := ((eV k).apply_symm_apply i₁).symm
      have h2 : i₂ = eV k ((eV k).symm i₂) := ((eV k).apply_symm_apply i₂).symm
      have hpair := h (eV k (color i₁, false), eV k (color i₁, true))
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      dsimp at hpair
      rcases h1p : (eV k).symm i₁ with ⟨j₁, b₁⟩
      rcases h2p : (eV k).symm i₂ with ⟨j₂, b₂⟩
      dsimp [color] at heq hpair
      rw [h1p, h2p] at heq; dsimp at heq
      subst heq
      rw [h1p] at hpair; dsimp at hpair
      rw [h1, h2, h1p, h2p]
      cases b₁ <;> cases b₂ <;> simp [hpair]
    · intro h e he
      rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
      exact h _ _ (by simp [color])
  have hEcard : E.card = k + 1 := by
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => by
      have h1 := (Prod.mk.inj h).1
      have h2 := (eV k).injective h1
      exact (Prod.mk.inj h2).1)]
    simp
  let A0 : Finset (W k) := Finset.univ.filter (fun x => 0 < w x)
  let A : Finset (Finset (Fin n)) := A0.map (mapW k).toEmbedding
  let w' : Finset (Fin n) → ℕ := fun u => w ((mapW k).symm u)
  have hpos : ∀ u ∈ A, 0 < w' u := by
    intro u hu
    rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩
    simpa [w', A0] using (Finset.mem_filter.mp hx).2
  have hcrit := PEqualNP.GraphSampleDistance.criterion n c E color honto hsorted hpart A w' (D - 1) hpos

  let val := fun (f : (Fin n → Bool) → Bool) (u : Finset (Fin n)) => f (fun i => decide (i ∈ u))
  let rawG : Finset ((Fin n → Bool) → Bool) := {fun _ => false, fun _ => true} ∪
    Finset.univ.image (fun i x => x i) ∪
    E.image (fun e x => x e.1 == x e.2) ∪
    E.image (fun e x => xor (x e.1) (x e.2))
  let targetG : Finset ((Fin n → Bool) → Bool) :=
    Finset.univ.image (fun i x => !(x i)) ∪
    E.image (fun e x => !(x e.1) && !(x e.2)) ∪
    E.image (fun e x => x e.1 && !(x e.2)) ∪
    E.image (fun e x => !(x e.1) && x e.2)
  have hneed_eq : ∀ f : W k → Bool,
      f ∈ needV k ↔ (fun u => f ((mapW k).symm u)) ∈ targetG.image val := by
    intro f
    simp only [needV, targetG, Finset.mem_image, Finset.mem_union, Finset.mem_univ, true_and, E]
    constructor
    · rintro (((⟨v, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
      · refine ⟨fun x => !(x (eV k v)), Or.inl (Or.inl (Or.inl ⟨eV k v, rfl⟩)), ?_⟩
        funext u; simp [val, negV, bitV, mem_mapW, mapW]
      · refine ⟨fun x => !(x (eV k (j, false))) && !(x (eV k (j, true))),
          Or.inl (Or.inl (Or.inr ⟨(eV k (j, false), eV k (j, true)), ⟨j, rfl⟩, rfl⟩)), ?_⟩
        funext u; simp [val, negV, bitV, mem_mapW, mapW]
      · refine ⟨fun x => x (eV k (j, false)) && !(x (eV k (j, true))),
          Or.inl (Or.inr ⟨(eV k (j, false), eV k (j, true)), ⟨j, rfl⟩, rfl⟩), ?_⟩
        funext u; simp [val, negV, bitV, mem_mapW, mapW]
      · refine ⟨fun x => !(x (eV k (j, false))) && x (eV k (j, true)),
          Or.inr ⟨(eV k (j, false), eV k (j, true)), ⟨j, rfl⟩, rfl⟩, ?_⟩
        funext u; simp [val, negV, bitV, mem_mapW, mapW]
    · rintro ⟨g, (((⟨i, rfl⟩ | ⟨e, ⟨j, rfl⟩, rfl⟩) | ⟨e, ⟨j, rfl⟩, rfl⟩) | ⟨e, ⟨j, rfl⟩, rfl⟩), hfg⟩
      · left; left; left; refine ⟨(eV k).symm i, ?_⟩
        funext x
        have h1 := congrFun hfg (mapW k x)
        simp only [Equiv.symm_apply_apply, val] at h1
        rw [decide_eq_decide.mpr (mem_mapW x i)] at h1
        dsimp [negV, bitV]; exact h1
      · left; left; right; refine ⟨j, ?_⟩
        funext x
        have h1 := congrFun hfg (mapW k x)
        simp only [Equiv.symm_apply_apply, val] at h1
        rw [decide_eq_decide.mpr (mem_mapW_eV x (j, false)), decide_eq_decide.mpr (mem_mapW_eV x (j, true))] at h1
        dsimp [negV, bitV]; exact h1
      · left; right; refine ⟨j, ?_⟩
        funext x
        have h1 := congrFun hfg (mapW k x)
        simp only [Equiv.symm_apply_apply, val] at h1
        rw [decide_eq_decide.mpr (mem_mapW_eV x (j, false)), decide_eq_decide.mpr (mem_mapW_eV x (j, true))] at h1
        dsimp [negV, bitV]; exact h1
      · right; refine ⟨j, ?_⟩
        funext x
        have h1 := congrFun hfg (mapW k x)
        simp only [Equiv.symm_apply_apply, val] at h1
        rw [decide_eq_decide.mpr (mem_mapW_eV x (j, false)), decide_eq_decide.mpr (mem_mapW_eV x (j, true))] at h1
        dsimp [negV, bitV]; exact h1
  have hraw_eq : ∀ f : W k → Bool,
      f ∈ rawV k ↔ (fun u => f ((mapW k).symm u)) ∈ rawG.image val := by
    intro f
    simp only [rawV, rawG, Finset.mem_image, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_univ, true_and, E]
    constructor
    · rintro ((((rfl | rfl) | ⟨v, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
      · exact ⟨fun _ => false, Or.inl (Or.inl (Or.inl (Or.inl rfl))), rfl⟩
      · exact ⟨fun _ => true, Or.inl (Or.inl (Or.inl (Or.inr rfl))), rfl⟩
      · refine ⟨fun x => x (eV k v), Or.inl (Or.inl (Or.inr ⟨eV k v, rfl⟩)), ?_⟩
        funext u; simp [val, bitV, mapW]
      · refine ⟨fun x => x (eV k (j, false)) == x (eV k (j, true)),
          Or.inl (Or.inr ⟨(eV k (j, false), eV k (j, true)), ⟨j, rfl⟩, rfl⟩), ?_⟩
        funext u; simp [val, sameV, bitV, mapW]
      · refine ⟨fun x => xor (x (eV k (j, false))) (x (eV k (j, true))),
          Or.inr ⟨(eV k (j, false), eV k (j, true)), ⟨j, rfl⟩, rfl⟩, ?_⟩
        funext u; simp only [val, sameV, bitV, mapW, Finset.mem_map_equiv]
        by_cases h1 : eV k (j, false) ∈ u <;> by_cases h2 : eV k (j, true) ∈ u <;> simp [h1, h2]
    · rintro ⟨g, ((((rfl | rfl) | ⟨i, rfl⟩) | ⟨e, ⟨j, rfl⟩, rfl⟩) | ⟨e, ⟨j, rfl⟩, rfl⟩), hfg⟩
      · left; left; left; left; funext x; have h1 := congrFun hfg (mapW k x); simpa [val] using h1.symm
      · left; left; left; right; funext x; have h1 := congrFun hfg (mapW k x); simpa [val] using h1.symm
      · left; left; right; refine ⟨(eV k).symm i, ?_⟩
        funext x; have h1 := congrFun hfg (mapW k x)
        simp only [Equiv.symm_apply_apply, val] at h1
        rw [decide_eq_decide.mpr (mem_mapW x i)] at h1
        dsimp [bitV]; exact h1
      · left; right; refine ⟨j, ?_⟩
        funext x; have h1 := congrFun hfg (mapW k x)
        simp only [Equiv.symm_apply_apply, val] at h1
        rw [decide_eq_decide.mpr (mem_mapW_eV x (j, false)), decide_eq_decide.mpr (mem_mapW_eV x (j, true))] at h1
        dsimp [sameV, bitV]; exact h1
      · right; refine ⟨j, ?_⟩
        funext x; have h1 := congrFun hfg (mapW k x)
        simp only [Equiv.symm_apply_apply, val] at h1
        have hf1 : eV k (j, false) ∈ mapW k x ↔ (j, false) ∈ x := mem_mapW_eV x (j, false)
        have hf2 : eV k (j, true) ∈ mapW k x ↔ (j, true) ∈ x := mem_mapW_eV x (j, true)
        by_cases h2 : (j, false) ∈ x <;> by_cases h3 : (j, true) ∈ x <;>
          simp [hf1, hf2, h2, h3, xor] at h1 <;> simp [sameV, bitV, h2, h3, h1]
  have hval_inj : ∀ f₁ f₂ : (Fin n → Bool) → Bool, val f₁ = val f₂ → f₁ = f₂ := by
    intro f₁ f₂ h
    funext x
    have h1 := congrFun h (Finset.univ.filter (fun i => x i = true))
    simp only [val] at h1
    have hx : (fun i : Fin n => decide (i ∈ Finset.univ.filter (fun i => x i = true))) = x := by
      funext i; cases hxi : x i <;> simp [hxi]
    rwa [hx] at h1

  have hlhs : (∀ lost : W k → ℕ, (∑ x : W k, lost x) < D →
      keepsV k (Finset.univ.filter (fun x => lost x < w x))) ↔
      (∀ lost : Finset (Fin n) → ℕ, A.sum lost ≤ D - 1 → ∀ (S : Finset (Fin n)) (p : ℕ),
        let bank := fun S : Finset (Fin n) => (({fun _ : Finset (Fin n) => false, fun _ : Finset (Fin n) => true} : Finset (Finset (Fin n) → Bool)) ∪
          Finset.univ.image (fun i u => decide (i ∈ u)) ∪ E.image (fun e u => decide (e.1 ∈ u ↔ e.2 ∈ u)) ∪
          E.image (fun e u => !(decide (e.1 ∈ u ↔ e.2 ∈ u))) ∪ S.image (fun i u => decide (i ∉ u))).toList
        (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
          PEqualNP.MetaComplexity.NestedCover.ReadsBack (bank S).length C ∧
          C.output < (bank S).length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ targetG.image val,
            ∃ j < (bank S).length + C.size, ∀ u ∈ A.filter (fun u => lost u < w' u),
              (C.wires ((bank S).map (fun g => g u))).getD j false = f u) ↔
        (∀ j, ∃ i ∈ S, color i = j) ∧ n + 3 * E.card - S.card ≤ p) := by
    have hbank_mem : ∀ (S : W k) (f : W k → Bool),
        f ∈ (rawV k ∪ S.image (negV (k := k))).toList ↔
        (fun u => f ((mapW k).symm u)) ∈
          (({fun _ : Finset (Fin n) => false, fun _ : Finset (Fin n) => true} : Finset (Finset (Fin n) → Bool)) ∪
            Finset.univ.image (fun i u => decide (i ∈ u)) ∪ E.image (fun e u => decide (e.1 ∈ u ↔ e.2 ∈ u)) ∪
            E.image (fun e u => !(decide (e.1 ∈ u ↔ e.2 ∈ u))) ∪ (mapW k S).image (fun i u => decide (i ∉ u))).toList := by
      intro S f
      rw [Finset.mem_toList, Finset.mem_toList]
      have hraw_bank : (({fun _ : Finset (Fin n) => false, fun _ : Finset (Fin n) => true} : Finset (Finset (Fin n) → Bool)) ∪
          Finset.univ.image (fun i u => decide (i ∈ u)) ∪ E.image (fun e u => decide (e.1 ∈ u ↔ e.2 ∈ u)) ∪
          E.image (fun e u => !(decide (e.1 ∈ u ↔ e.2 ∈ u)))) = rawG.image val := by
        ext g
        simp only [rawG, Finset.mem_image, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_univ, true_and]
        constructor
        · rintro ((((rfl | rfl) | ⟨i, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩)
          · exact ⟨fun _ => false, Or.inl (Or.inl (Or.inl (Or.inl rfl))), rfl⟩
          · exact ⟨fun _ => true, Or.inl (Or.inl (Or.inl (Or.inr rfl))), rfl⟩
          · exact ⟨fun x => x i, Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)), rfl⟩
          · refine ⟨fun x => x e.1 == x e.2, Or.inl (Or.inr ⟨e, he, rfl⟩), ?_⟩
            funext u; by_cases h1 : e.1 ∈ u <;> by_cases h2 : e.2 ∈ u <;> simp [val, h1, h2]
          · refine ⟨fun x => xor (x e.1) (x e.2), Or.inr ⟨e, he, rfl⟩, ?_⟩
            funext u; by_cases h1 : e.1 ∈ u <;> by_cases h2 : e.2 ∈ u <;> simp [val, h1, h2]
        · rintro ⟨h, ((((rfl | rfl) | ⟨i, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩), rfl⟩
          · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
          · exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
          · exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
          · left; right; refine ⟨e, he, ?_⟩
            funext u; by_cases h1 : e.1 ∈ u <;> by_cases h2 : e.2 ∈ u <;> simp [val, h1, h2]
          · right; refine ⟨e, he, ?_⟩
            funext u; by_cases h1 : e.1 ∈ u <;> by_cases h2 : e.2 ∈ u <;> simp [val, h1, h2]
      rw [Finset.mem_union, Finset.mem_union, hraw_bank, hraw_eq]
      apply or_congr Iff.rfl
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩
        refine ⟨eV k v, (mem_mapW_eV S v).mpr hv, ?_⟩
        funext u; simp [negV, bitV, mapW]
      · rintro ⟨i, hi, hfeq⟩
        refine ⟨(eV k).symm i, (mem_mapW S i).mp hi, ?_⟩
        funext x
        have h1 := congrFun hfeq (mapW k x)
        simp only [Equiv.symm_apply_apply] at h1
        have hf1 : i ∈ mapW k x ↔ (eV k).symm i ∈ x := mem_mapW x i
        by_cases h2 : (eV k).symm i ∈ x <;> simp [hf1, h2] at h1 <;> simp [negV, bitV, h2, ← h1]
    have hcov_eq : ∀ S : W k,
        (∀ j : Fin (k + 1), (j, false) ∈ S ∨ (j, true) ∈ S) ↔
        (∀ j : Fin c, ∃ i ∈ mapW k S, color i = j) := by
      intro S
      constructor
      · intro h j
        rcases h j with hf | ht
        · exact ⟨eV k (j, false), (mem_mapW_eV S _).mpr hf, by simp [color]⟩
        · exact ⟨eV k (j, true), (mem_mapW_eV S _).mpr ht, by simp [color]⟩
      · intro h j
        obtain ⟨i, hi, hci⟩ := h j
        have hi' : (eV k).symm i ∈ S := (mem_mapW S i).mp hi
        rcases hpair : (eV k).symm i with ⟨j', b⟩
        dsimp [color] at hci; rw [hpair] at hci; dsimp at hci; subst hci
        rw [hpair] at hi'
        cases b
        · exact Or.inl hi'
        · exact Or.inr hi'
    have h5eq : ∀ S : W k, 5 * (k + 1) - S.card = n + 3 * E.card - (mapW k S).card := by
      intro S; rw [hEcard, mapW_card]; dsimp [n]; omega
    constructor
    · intro h lost hbudget S' p
      let S : W k := (mapW k).symm S'
      have hS' : mapW k S = S' := (mapW k).apply_symm_apply S'
      let lost0 : W k → ℕ := fun x => if x ∈ A0 then lost (mapW k x) else 0
      have hsum_lost0 : (∑ x : W k, lost0 x) < D := by
        have h1 : (∑ x : W k, lost0 x) = A.sum lost := by
          dsimp [lost0, A]
          rw [Finset.sum_map]
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (by ext x; simp) fun x _ => rfl
        rw [h1]; omega
      have hk := h lost0 hsum_lost0 S p
      have hA_eq : (Finset.univ.filter (fun x => lost0 x < w x)).map (mapW k).toEmbedding =
          A.filter (fun u => lost u < w' u) := by
        ext u
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, A, A0, w', lost0]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hwpos : 0 < w x := by
            by_contra h0; push Not at h0
            have hx0 : w x = 0 := Nat.eq_zero_of_le_zero h0
            rw [hx0] at hx; exact Nat.not_lt_zero _ hx
          rw [if_pos hwpos] at hx
          exact ⟨⟨x, hwpos, rfl⟩, by simpa using hx⟩
        · rintro ⟨⟨x, hwpos, rfl⟩, hlt⟩
          exact ⟨x, by rw [if_pos hwpos]; simpa using hlt, rfl⟩
      have htr := fits_transport (mapW k) (Finset.univ.filter (fun x => lost0 x < w x))
        (rawV k ∪ S.image (negV (k := k))).toList
        ((({fun _ : Finset (Fin n) => false, fun _ : Finset (Fin n) => true} : Finset (Finset (Fin n) → Bool)) ∪
          Finset.univ.image (fun i u => decide (i ∈ u)) ∪ E.image (fun e u => decide (e.1 ∈ u ↔ e.2 ∈ u)) ∪
          E.image (fun e u => !(decide (e.1 ∈ u ↔ e.2 ∈ u))) ∪ S'.image (fun i u => decide (i ∉ u))).toList)
        (Finset.nodup_toList _) (Finset.nodup_toList _)
        (fun f => by simpa [hS'] using hbank_mem S f)
        (needV k) (targetG.image val) hneed_eq p
      rw [hA_eq] at htr
      dsimp only
      dsimp only [keepsV] at hk
      rw [← htr, hk, hcov_eq S, h5eq S, hS']
    · intro h lost hbudget S p
      let lost' : Finset (Fin n) → ℕ := fun u => lost ((mapW k).symm u)
      have hsum_lost' : A.sum lost' ≤ D - 1 := by
        have h1 : A.sum lost' = A0.sum lost := by
          dsimp [A, lost']; rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun x _ => by simp
        have h2 : A0.sum lost ≤ ∑ x : W k, lost x :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        omega
      have hk := h lost' hsum_lost' (mapW k S) p
      have hA_eq : (Finset.univ.filter (fun x => lost x < w x)).map (mapW k).toEmbedding =
          A.filter (fun u => lost' u < w' u) := by
        ext u
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, A, A0, w', lost']
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨⟨x, by omega, rfl⟩, by simpa using hx⟩
        · rintro ⟨⟨x, _, rfl⟩, hlt⟩
          exact ⟨x, by simpa using hlt, rfl⟩
      have htr := fits_transport (mapW k) (Finset.univ.filter (fun x => lost x < w x))
        (rawV k ∪ S.image (negV (k := k))).toList
        ((({fun _ : Finset (Fin n) => false, fun _ : Finset (Fin n) => true} : Finset (Finset (Fin n) → Bool)) ∪
          Finset.univ.image (fun i u => decide (i ∈ u)) ∪ E.image (fun e u => decide (e.1 ∈ u ↔ e.2 ∈ u)) ∪
          E.image (fun e u => !(decide (e.1 ∈ u ↔ e.2 ∈ u))) ∪ (mapW k S).image (fun i u => decide (i ∉ u))).toList)
        (Finset.nodup_toList _) (Finset.nodup_toList _)
        (hbank_mem S) (needV k) (targetG.image val) hneed_eq p
      rw [hA_eq] at htr
      dsimp only [keepsV]
      dsimp only at hk
      rw [htr, hk, ← hcov_eq S, ← h5eq S]
  dsimp only at hcrit
  rw [hlhs, hcrit]

  have hrhs1 : (∀ j : Fin c,
      D - 1 < (A.filter (fun u => Disjoint u (Finset.univ.filter (fun i => color i = j)) ∧
        u ∪ Finset.univ.filter (fun i => color i = j) ∈ A)).sum
        (fun u => min (w' u) (w' (u ∪ Finset.univ.filter (fun i => color i = j))))) ↔
      (∀ j : Fin (k + 1), D ≤ pairFlip w j) := by
    refine forall_congr' fun j => ?_
    have hblk : Finset.univ.filter (fun i : Fin n => color i = j) =
        mapW k {(j, false), (j, true)} := by
      ext i
      rw [Finset.mem_filter, mem_mapW, Finset.mem_insert, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, color]
      rcases hpair : (eV k).symm i with ⟨j', b⟩
      dsimp
      cases b <;> simp
    have hsum_eq : (A.filter (fun u => Disjoint u (Finset.univ.filter (fun i => color i = j)) ∧
        u ∪ Finset.univ.filter (fun i => color i = j) ∈ A)).sum
        (fun u => min (w' u) (w' (u ∪ Finset.univ.filter (fun i => color i = j)))) =
        pairFlip w j := by
      rw [hblk]
      have hunion : ∀ x : W k, mapW k x ∪ mapW k {(j, false), (j, true)} =
          mapW k (insert (j, false) (insert (j, true) x)) := fun x => by
        ext i; simp [mem_mapW]; tauto
      have hdisj : ∀ x : W k, Disjoint (mapW k x) (mapW k {(j, false), (j, true)}) ↔
          (j, false) ∉ x ∧ (j, true) ∉ x := fun x => by
        rw [Finset.disjoint_left]
        constructor
        · intro h
          exact ⟨fun h1 => h ((mem_mapW_eV x _).mpr h1) ((mem_mapW_eV _ _).mpr (by simp)),
                 fun h2 => h ((mem_mapW_eV x _).mpr h2) ((mem_mapW_eV _ _).mpr (by simp))⟩
        · rintro ⟨h1, h2⟩ i hi1 hi2
          have hi1' := (mem_mapW x i).mp hi1
          have hi2' := (mem_mapW _ i).mp hi2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi2'
          rcases hi2' with heq | heq
          · rw [heq] at hi1'; exact h1 hi1'
          · rw [heq] at hi1'; exact h2 hi1'
      have hsub : A.filter (fun u => Disjoint u (mapW k {(j, false), (j, true)}) ∧
            u ∪ mapW k {(j, false), (j, true)} ∈ A) =
          (Finset.univ.filter (fun x : W k => (j, false) ∉ x ∧ (j, true) ∉ x ∧
            0 < w x ∧ 0 < w (insert (j, false) (insert (j, true) x)))).map (mapW k).toEmbedding := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and, A, A0]
        constructor
        · rintro ⟨⟨x, hwx, rfl⟩, hdis, ⟨y, hwy, hy⟩⟩
          simp only [Equiv.coe_toEmbedding] at hy ⊢
          rw [hunion] at hy
          have hyeq : y = insert (j, false) (insert (j, true) x) := (mapW k).injective hy
          subst hyeq
          exact ⟨x, ⟨((hdisj x).mp hdis).1, ((hdisj x).mp hdis).2, hwx, hwy⟩, rfl⟩
        · rintro ⟨x, ⟨h1, h2, hwx, hwy⟩, rfl⟩
          simp only [Equiv.coe_toEmbedding]
          refine ⟨⟨x, hwx, rfl⟩, (hdisj x).mpr ⟨h1, h2⟩, ?_⟩
          rw [hunion]
          exact ⟨insert (j, false) (insert (j, true) x), hwy, rfl⟩
      rw [hsub, Finset.sum_map]
      dsimp [pairFlip]
      have hterm : ∀ x : W k,
          min (w' (mapW k x)) (w' (mapW k x ∪ mapW k {(j, false), (j, true)})) =
          min (w x) (w (insert (j, false) (insert (j, true) x))) := fun x => by
        rw [hunion]; simp [w']
      trans ((Finset.univ.filter (fun x : W k => (j, false) ∉ x ∧ (j, true) ∉ x ∧
          0 < w x ∧ 0 < w (insert (j, false) (insert (j, true) x)))).sum
          (fun x => min (w x) (w (insert (j, false) (insert (j, true) x)))))
      · refine Finset.sum_congr rfl fun x _ => hterm x
      · refine Finset.sum_subset ?_ fun x hx hnot => ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact ⟨hx.1, hx.2.1⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hnot
          by_cases h1 : 0 < w x
          · have h2 : w (insert (j, false) (insert (j, true) x)) = 0 := by
              by_contra hne; exact hnot ⟨hx.1, hx.2, h1, Nat.pos_of_ne_zero hne⟩
            rw [h2]; simp
          · have h1' : w x = 0 := by omega
            rw [h1']; simp
    rw [hsum_eq]; omega
  have hgap_eq : ∀ f g : (Fin n → Bool) → Bool,
      (A.filter (fun u => val f u ≠ val g u)).sum w' =
      (Finset.univ.filter (fun x : W k => val f (mapW k x) ≠ val g (mapW k x))).sum w := by
    intro f g
    have h1 : A.filter (fun u => val f u ≠ val g u) =
        (Finset.univ.filter (fun x : W k => 0 < w x ∧ val f (mapW k x) ≠ val g (mapW k x))).map (mapW k).toEmbedding := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and, A, A0]
      constructor
      · rintro ⟨⟨x, hwx, rfl⟩, hne⟩; exact ⟨x, ⟨hwx, hne⟩, rfl⟩
      · rintro ⟨x, ⟨hwx, hne⟩, rfl⟩; exact ⟨⟨x, hwx, rfl⟩, hne⟩
    rw [h1, Finset.sum_map]
    trans (Finset.univ.filter (fun x : W k => 0 < w x ∧ val f (mapW k x) ≠ val g (mapW k x))).sum w
    · refine Finset.sum_congr rfl fun x _ => by simp [w']
    · refine Finset.sum_subset ?_ fun x hx hnot => ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx.2
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hnot
        by_contra hne; exact hnot ⟨Nat.pos_of_ne_zero hne, hx⟩
  have hrhs2 : (∀ f ∈ targetG, ∀ g ∈ targetG, f ≠ g →
      D - 1 < (A.filter (fun u => val f u ≠ val g u)).sum w') ↔
      (∀ f ∈ needV k, ∀ g ∈ needV k, f ≠ g → D ≤ (Finset.univ.filter (fun x => f x ≠ g x)).sum w) := by
    constructor
    · intro h f hf g hg hne
      obtain ⟨f', hf', hfeq⟩ := Finset.mem_image.mp ((hneed_eq f).mp hf)
      obtain ⟨g', hg', hgeq⟩ := Finset.mem_image.mp ((hneed_eq g).mp hg)
      have hne' : f' ≠ g' := by
        intro heq; subst heq
        apply hne; funext x
        have h1 := congrFun hfeq (mapW k x)
        have h2 := congrFun hgeq (mapW k x)
        simp only [Equiv.symm_apply_apply] at h1 h2
        rw [← h1, h2]
      have hlt := h f' hf' g' hg' hne'
      rw [hgap_eq] at hlt
      have hfeq' : ∀ x, val f' (mapW k x) = f x := fun x => by
        simpa using congrFun hfeq (mapW k x)
      have hgeq' : ∀ x, val g' (mapW k x) = g x := fun x => by
        simpa using congrFun hgeq (mapW k x)
      have hsc : (Finset.univ.filter (fun x : W k => val f' (mapW k x) ≠ val g' (mapW k x))).sum w =
          (Finset.univ.filter (fun x : W k => f x ≠ g x)).sum w :=
        Finset.sum_congr (by ext x; simp [hfeq', hgeq']) fun _ _ => rfl
      rw [hsc] at hlt
      omega
    · intro h f' hf' g' hg' hne'
      let f : W k → Bool := fun x => val f' (mapW k x)
      let g : W k → Bool := fun x => val g' (mapW k x)
      have hf : f ∈ needV k := (hneed_eq f).mpr (by
        have heq : (fun u => f ((mapW k).symm u)) = val f' := by funext u; simp [f]
        rw [heq]; exact Finset.mem_image_of_mem val hf')
      have hg : g ∈ needV k := (hneed_eq g).mpr (by
        have heq : (fun u => g ((mapW k).symm u)) = val g' := by funext u; simp [g]
        rw [heq]; exact Finset.mem_image_of_mem val hg')
      have hne : f ≠ g := by
        intro heq; apply hne'; apply hval_inj; funext u
        have h1 := congrFun heq ((mapW k).symm u)
        simpa [f, g] using h1
      have hle := h f hf g hg hne
      rw [hgap_eq]
      have hsc : (Finset.univ.filter (fun x : W k => f x ≠ g x)).sum w =
          (Finset.univ.filter (fun x : W k => val f' (mapW k x) ≠ val g' (mapW k x))).sum w :=
        Finset.sum_congr (by ext x; simp [f, g]) fun _ _ => rfl
      rw [hsc] at hle
      omega
  have hrhs3 : (∀ f ∈ targetG, ∀ g ∈ rawG,
      D - 1 < (A.filter (fun u => val f u ≠ val g u)).sum w') ↔
      (∀ f ∈ needV k, ∀ g ∈ rawV k, D ≤ (Finset.univ.filter (fun x => f x ≠ g x)).sum w) := by
    constructor
    · intro h f hf g hg
      obtain ⟨f', hf', hfeq⟩ := Finset.mem_image.mp ((hneed_eq f).mp hf)
      obtain ⟨g', hg', hgeq⟩ := Finset.mem_image.mp ((hraw_eq g).mp hg)
      have hlt := h f' hf' g' hg'
      rw [hgap_eq] at hlt
      have hfeq' : ∀ x, val f' (mapW k x) = f x := fun x => by
        simpa using congrFun hfeq (mapW k x)
      have hgeq' : ∀ x, val g' (mapW k x) = g x := fun x => by
        simpa using congrFun hgeq (mapW k x)
      have hsc : (Finset.univ.filter (fun x : W k => val f' (mapW k x) ≠ val g' (mapW k x))).sum w =
          (Finset.univ.filter (fun x : W k => f x ≠ g x)).sum w :=
        Finset.sum_congr (by ext x; simp [hfeq', hgeq']) fun _ _ => rfl
      rw [hsc] at hlt
      omega
    · intro h f' hf' g' hg'
      let f : W k → Bool := fun x => val f' (mapW k x)
      let g : W k → Bool := fun x => val g' (mapW k x)
      have hf : f ∈ needV k := (hneed_eq f).mpr (by
        have heq : (fun u => f ((mapW k).symm u)) = val f' := by funext u; simp [f]
        rw [heq]; exact Finset.mem_image_of_mem val hf')
      have hg : g ∈ rawV k := (hraw_eq g).mpr (by
        have heq : (fun u => g ((mapW k).symm u)) = val g' := by funext u; simp [g]
        rw [heq]; exact Finset.mem_image_of_mem val hg')
      have hle := h f hf g hg
      rw [hgap_eq]
      have hsc : (Finset.univ.filter (fun x : W k => f x ≠ g x)).sum w =
          (Finset.univ.filter (fun x : W k => val f' (mapW k x) ≠ val g' (mapW k x))).sum w :=
        Finset.sum_congr (by ext x; simp [f, g]) fun _ _ => rfl
      rw [hsc] at hle
      omega
  exact and_congr hrhs1 (and_congr hrhs2 hrhs3)

end L59386_main

section L59386_proof

noncomputable section
open Classical

def normV {k : ℕ} (x : W k) : W k :=
  x.filter (fun v => ¬ ((v.1, false) ∈ x ∧ (v.1, true) ∈ x))

def tagV {k : ℕ} (T : Finset (Fin (k + 1))) : W k :=
  Finset.univ.filter (fun v : V k => v.1 ∉ T ∧ v.2 = false)

def isMixed {k : ℕ} (z : W k) : Prop :=
  ∀ j : Fin (k + 1), (j, false) ∈ z ↔ (j, true) ∉ z

def isRed {k : ℕ} (z : W k) : Prop :=
  ∀ j : Fin (k + 1), ¬ ((j, false) ∈ z ∧ (j, true) ∈ z)

def freeV {k : ℕ} (z : W k) : Finset (Fin (k + 1)) :=
  Finset.univ.filter (fun j => (j, false) ∉ z ∧ (j, true) ∉ z)

def bothV {k : ℕ} (x : W k) : Finset (Fin (k + 1)) :=
  Finset.univ.filter (fun j => (j, false) ∈ x ∧ (j, true) ∈ x)

def mkW {k : ℕ} (z : W k) (U : Finset (Fin (k + 1))) : W k :=
  z ∪ Finset.univ.filter (fun v : V k => v.1 ∈ U)

def Mfun {k : ℕ} (a b : Fin (k + 1)) (z : W k) : ℕ :=
  let H := 2 ^ (k - 1)
  (if z = ∅ then 2 ^ k else 0) +
  (if z = tagV {a, b} then 2 else 0) +
  (if z = tagV {a} then 2 * (H - 2) else 0) +
  (if z = tagV {b} then 2 else 0) +
  (if isMixed z then H else 0)

def profileV {k : ℕ} (w : W k → ℕ) (z : W k) : ℕ :=
  (Finset.univ.filter (fun x => normV x = z)).sum w

lemma normV_isRed {k : ℕ} (x : W k) : isRed (normV x) := by
  intro j ⟨h1, h2⟩
  simp only [normV, Finset.mem_filter] at h1 h2
  exact h1.2 ⟨h1.1, h2.1⟩

lemma bothV_sub_freeV {k : ℕ} (x : W k) : bothV x ⊆ freeV (normV x) := by
  intro j hj
  simp only [bothV, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  simp only [freeV, normV, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.2 hj, fun h => h.2 hj⟩

lemma mkW_normV_bothV {k : ℕ} (x : W k) : mkW (normV x) (bothV x) = x := by
  ext ⟨j, b⟩
  simp only [mkW, normV, bothV, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : (j, false) ∈ x ∧ (j, true) ∈ x
  · cases b <;> simp [h]
  · simp [h]

lemma normV_mkW {k : ℕ} (z : W k) (U : Finset (Fin (k + 1))) (hz : isRed z) (hU : U ⊆ freeV z) :
    normV (mkW z U) = z := by
  ext ⟨j, b⟩
  simp only [normV, mkW, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
  by_cases hj : j ∈ U
  · have hfree := (Finset.mem_filter.mp (hU hj)).2
    cases b <;> simp [hj, hfree.1, hfree.2]
  · have hnr := hz j
    simp [hj, hnr]

lemma bothV_mkW {k : ℕ} (z : W k) (U : Finset (Fin (k + 1))) (hz : isRed z) (hU : U ⊆ freeV z) :
    bothV (mkW z U) = U := by
  ext j
  simp only [bothV, mkW, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
  have hnr := hz j
  by_cases hj : j ∈ U
  · simp [hj]
  · simp [hj, hnr]

lemma mkW_insert {k : ℕ} (z : W k) (U : Finset (Fin (k + 1))) (j : Fin (k + 1)) :
    mkW z (insert j U) = insert (j, false) (insert (j, true) (mkW z U)) := by
  ext ⟨j', b⟩
  simp only [mkW, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Prod.mk.injEq]
  cases b <;> tauto

lemma normV_insert_pair {k : ℕ} (x : W k) (j : Fin (k + 1))
    (hf : (j, false) ∉ x) (ht : (j, true) ∉ x) :
    normV (insert (j, false) (insert (j, true) x)) = normV x := by
  ext ⟨j', b⟩
  simp only [normV, Finset.mem_filter, Finset.mem_insert, Prod.mk.injEq]
  by_cases hjj : j' = j
  · subst hjj; cases b <;> simp [hf, ht]
  · simp [hjj]

def fiberFn {k : ℕ} (w : W k → ℕ) (z : W k) (U : Finset (Fin (k + 1))) : ℕ :=
  if U ⊆ freeV z then w (mkW z U) else 0

lemma fiberFn_sum {k : ℕ} (w : W k → ℕ) (z : W k) (hz : isRed z) :
    ∑ U : Finset (Fin (k + 1)), fiberFn w z U = profileV w z := by
  dsimp [fiberFn, profileV]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun U => mkW z U) (fun x => bothV x) ?_ ?_ ?_ ?_ ?_
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
    exact normV_mkW z U hz hU
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [← hx]; exact bothV_sub_freeV x
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
    exact bothV_mkW z U hz hU
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [← hx]; exact mkW_normV_bothV x
  · intro U _; rfl

lemma fiberFn_supp {k : ℕ} (w : W k → ℕ) (z : W k) (U : Finset (Fin (k + 1))) (hU : ¬ U ⊆ freeV z) :
    fiberFn w z U = 0 := by
  simp [fiberFn, hU]

lemma pairFlip_eq_sum_fibers {k : ℕ} (w : W k → ℕ) (j : Fin (k + 1)) :
    pairFlip w j = ∑ z ∈ Finset.univ.filter (fun z : W k => isRed z), flipN (fiberFn w z) j := by
  dsimp [pairFlip, flipN]
  have hpart : (Finset.univ.filter (fun x : W k => (j, false) ∉ x ∧ (j, true) ∉ x)).sum
      (fun x => min (w x) (w (insert (j, false) (insert (j, true) x)))) =
      ∑ z ∈ Finset.univ.filter (fun z : W k => isRed z),
        ((Finset.univ.filter (fun x : W k => (j, false) ∉ x ∧ (j, true) ∉ x ∧ normV x = z)).sum
          (fun x => min (w x) (w (insert (j, false) (insert (j, true) x))))) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨normV x, normV_isRed x, h1, h2, rfl⟩
      · rintro ⟨z, _, h1, h2, _⟩; exact ⟨h1, h2⟩
    · intro z1 _ z2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      exact hne (hx1.2.2.symm.trans hx2.2.2)
  rw [hpart]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hzRed : isRed z := (Finset.mem_filter.mp hz).2
  by_cases hjfree : j ∈ freeV z
  · symm

    have hdrop : (Finset.univ.filter (fun U : Finset (Fin (k + 1)) => j ∉ U)).sum
        (fun U => min (fiberFn w z U) (fiberFn w z (insert j U))) =
        (Finset.univ.filter (fun U : Finset (Fin (k + 1)) => j ∉ U ∧ U ⊆ freeV z)).sum
        (fun U => min (w (mkW z U)) (w (mkW z (insert j U)))) := by
      symm
      trans ((Finset.univ.filter (fun U : Finset (Fin (k + 1)) => j ∉ U ∧ U ⊆ freeV z)).sum
          (fun U => min (fiberFn w z U) (fiberFn w z (insert j U))))
      · refine Finset.sum_congr rfl fun U hU => ?_
        have hUsub : U ⊆ freeV z := (Finset.mem_filter.mp hU).2.2
        have hUins : insert j U ⊆ freeV z := Finset.insert_subset hjfree hUsub
        simp [fiberFn, hUsub, hUins]
      · refine Finset.sum_subset (fun U hU => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢; exact hU.1) fun U hU hnot => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU hnot
        have hns : ¬ U ⊆ freeV z := fun hs => hnot ⟨hU, hs⟩
        simp [fiberFn, hns]
    rw [hdrop]
    refine Finset.sum_nbij' (fun U => mkW z U) (fun x => bothV x) ?_ ?_ ?_ ?_ ?_
    · intro U hU
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
      have hfree := (Finset.mem_filter.mp hjfree).2
      refine ⟨?_, ?_, normV_mkW z U hzRed hU.2⟩
      · simp [mkW, hfree.1, hU.1]
      · simp [mkW, hfree.2, hU.1]
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨?_, ?_⟩
      · simp [bothV, hx.1]
      · rw [← hx.2.2]; exact bothV_sub_freeV x
    · intro U hU
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
      exact bothV_mkW z U hzRed hU.2
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [← hx.2.2]; exact mkW_normV_bothV x
    · intro U _
      rw [mkW_insert]
  ·
    have hL : (Finset.univ.filter (fun x : W k => (j, false) ∉ x ∧ (j, true) ∉ x ∧ normV x = z)).sum
        (fun x => min (w x) (w (insert (j, false) (insert (j, true) x)))) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exfalso; apply hjfree
      rw [← hx.2.2]
      simp [freeV, normV, hx.1, hx.2.1]
    have hR : flipN (fiberFn w z) j = 0 :=
      flipN_eq_zero_of_not_mem (fiberFn w z) (freeV z) (fiberFn_supp w z) j hjfree
    dsimp [flipN] at hR
    rw [hL, hR]

lemma freeV_empty {k : ℕ} : freeV (∅ : W k) = Finset.univ := by
  ext j; simp [freeV]

lemma freeV_tagV {k : ℕ} (T : Finset (Fin (k + 1))) : freeV (tagV T) = T := by
  ext j; simp [freeV, tagV]

lemma isRed_empty {k : ℕ} : isRed (∅ : W k) := by
  intro j; simp

lemma isRed_tagV {k : ℕ} (T : Finset (Fin (k + 1))) : isRed (tagV T) := by
  intro j; simp [tagV]

lemma isRed_of_isMixed {k : ℕ} {z : W k} (hm : isMixed z) : isRed z := by
  intro j ⟨h1, h2⟩; exact (hm j).mp h1 h2

lemma freeV_of_isMixed {k : ℕ} {z : W k} (hm : isMixed z) : freeV z = ∅ := by
  ext j; simp only [freeV, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  rintro ⟨h1, h2⟩; exact h1 ((hm j).mpr h2)

lemma special_distinct {k : ℕ} (hk : 2 ≤ k) {a b : Fin (k + 1)} (hab : a ≠ b) :
    (∅ : W k) ≠ tagV {a, b} ∧ (∅ : W k) ≠ tagV {a} ∧ (∅ : W k) ≠ tagV {b} ∧
    tagV {a, b} ≠ tagV {a} ∧ tagV {a, b} ≠ tagV {b} ∧ tagV {a} ≠ tagV {b} ∧
    ¬ isMixed (∅ : W k) ∧ ¬ isMixed (tagV {a, b}) ∧ ¬ isMixed (tagV {a}) ∧ ¬ isMixed (tagV {b}) := by
  have hex : ∃ c : Fin (k + 1), c ≠ a ∧ c ≠ b := by
    have hcard : ({a, b} : Finset (Fin (k + 1))).card ≤ 2 := Finset.card_le_two
    have huniv : (Finset.univ : Finset (Fin (k + 1))).card = k + 1 := by simp
    have hne : (Finset.univ \ ({a, b} : Finset (Fin (k + 1)))).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hem
      have hsub : Finset.univ ⊆ ({a, b} : Finset (Fin (k + 1))) := Finset.sdiff_eq_empty_iff_subset.mp hem
      have := Finset.card_le_card hsub
      omega
    obtain ⟨c, hc⟩ := hne
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or] at hc
    exact ⟨c, hc.1, hc.2⟩
  obtain ⟨c, hca, hcb⟩ := hex
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have : (c, false) ∈ tagV ({a, b} : Finset (Fin (k + 1))) := by simp [tagV, hca, hcb]
    rw [← h] at this; simp at this
  · intro h; have : (c, false) ∈ tagV ({a} : Finset (Fin (k + 1))) := by simp [tagV, hca]
    rw [← h] at this; simp at this
  · intro h; have : (c, false) ∈ tagV ({b} : Finset (Fin (k + 1))) := by simp [tagV, hcb]
    rw [← h] at this; simp at this
  · intro h; have : (b, false) ∈ tagV ({a} : Finset (Fin (k + 1))) := by simp [tagV, hab.symm]
    rw [← h] at this; simp [tagV] at this
  · intro h; have : (a, false) ∈ tagV ({b} : Finset (Fin (k + 1))) := by simp [tagV, hab]
    rw [← h] at this; simp [tagV] at this
  · intro h; have : (b, false) ∈ tagV ({a} : Finset (Fin (k + 1))) := by simp [tagV, hab.symm]
    rw [h] at this; simp [tagV] at this
  · intro hm; have := (hm a).mpr (by simp); simp at this
  · intro hm; have := (hm a).mpr (by simp [tagV]); simp [tagV] at this
  · intro hm; have := (hm a).mpr (by simp [tagV]); simp [tagV] at this
  · intro hm; have := (hm b).mpr (by simp [tagV]); simp [tagV] at this

lemma min_sum_eq_sum_min {ι : Type} [Fintype ι] (f g : ι → ℕ)
    (h : (∀ i, f i ≤ g i) ∨ (∀ i, g i ≤ f i)) :
    min (∑ i, f i) (∑ i, g i) = ∑ i, min (f i) (g i) := by
  rcases h with hle | hge
  · rw [min_eq_left (Finset.sum_le_sum fun i _ => hle i)]
    exact Finset.sum_congr rfl fun i _ => (min_eq_left (hle i)).symm
  · rw [min_eq_right (Finset.sum_le_sum fun i _ => hge i)]
    exact Finset.sum_congr rfl fun i _ => (min_eq_right (hge i)).symm

lemma forward_dir (k : ℕ) (hk : 2 ≤ k) (a b : Fin (k + 1)) (hab : a ≠ b)
    (K : ℕ) (hK : 0 < K)
    (B : Fin K → W k → ℕ)
    (hprof : ∀ i, profileV (B i) = Mfun a b)
    (hmono : ∀ (j : Fin (k + 1)) (x : W k), (j, false) ∉ x → (j, true) ∉ x →
      let y := insert (j, false) (insert (j, true) x)
      (∀ i, B i x ≤ B i y) ∨ (∀ i, B i y ≤ B i x))
    (hpairs : ∀ j : Fin (k + 1), K * 2 ^ (k - 1) ≤ pairFlip (fun x => ∑ i : Fin K, B i x) j) :
    2 ^ (k - 2) ≤ K := by
  let H := 2 ^ (k - 1)
  have hH2 : 2 ≤ H := by
    have : 2 ^ 1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa [H] using this
  have h2H : 2 ^ k = 2 * H := by
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this]
    rw [pow_succ']
  have hH_half : H = 2 * 2 ^ (k - 2) := by
    have : k - 1 = (k - 2) + 1 := by omega
    dsimp [H]; conv_lhs => rw [this]; rw [pow_succ']
  have hdist := special_distinct hk hab

  have hpf_sum : ∀ j : Fin (k + 1),
      pairFlip (fun x => ∑ i : Fin K, B i x) j = ∑ i : Fin K, pairFlip (B i) j := by
    intro j
    dsimp [pairFlip]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact min_sum_eq_sum_min (fun i => B i x) (fun i => B i (insert (j, false) (insert (j, true) x)))
      (hmono j x hx.1 hx.2)

  let S4 : Finset (W k) := {∅, tagV {a, b}, tagV {a}, tagV {b}}
  have hpf_i : ∀ (i : Fin K) (j : Fin (k + 1)),
      pairFlip (B i) j =
      flipN (fiberFn (B i) ∅) j +
      flipN (fiberFn (B i) (tagV {a, b})) j +
      flipN (fiberFn (B i) (tagV {a})) j +
      flipN (fiberFn (B i) (tagV {b})) j := by
    intro i j
    rw [pairFlip_eq_sum_fibers]
    have hsub : S4 ⊆ Finset.univ.filter (fun z : W k => isRed z) := by
      intro z hz
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hz with rfl | rfl | rfl | rfl
      · exact isRed_empty
      · exact isRed_tagV _
      · exact isRed_tagV _
      · exact isRed_tagV _
    have hsum_eq : ∑ z ∈ Finset.univ.filter (fun z : W k => isRed z), flipN (fiberFn (B i) z) j =
        ∑ z ∈ S4, flipN (fiberFn (B i) z) j := by
      symm
      refine Finset.sum_subset hsub fun z hz hnot => ?_
      have hzRed : isRed z := (Finset.mem_filter.mp hz).2
      simp only [S4, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      by_cases hm : isMixed z
      · exact flipN_eq_zero_of_not_mem _ (freeV z) (fiberFn_supp _ _) j (by rw [freeV_of_isMixed hm]; simp)
      · have h0 : profileV (B i) z = 0 := by
          rw [hprof i]; simp [Mfun, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2, hm]
        have hf0 : ∀ U, fiberFn (B i) z U = 0 := by
          have hsum0 : ∑ U, fiberFn (B i) z U = 0 := by rw [fiberFn_sum _ z hzRed, h0]
          intro U
          exact Finset.sum_eq_zero_iff.mp hsum0 U (Finset.mem_univ U)
        simp [flipN, hf0]
    rw [hsum_eq]
    simp only [S4]
    rw [Finset.sum_insert (by simp [hdist.1, hdist.2.1, hdist.2.2.1])]
    rw [Finset.sum_insert (by simp [hdist.2.2.2.1, hdist.2.2.2.2.1])]
    rw [Finset.sum_insert (by simp [hdist.2.2.2.2.2.1])]
    rw [Finset.sum_singleton]
    omega

  have hsum_empty : ∀ i : Fin K, ∑ U : Finset (Fin (k + 1)), fiberFn (B i) ∅ U = 2 * 2 ^ (k - 1) := by
    intro i; rw [fiberFn_sum _ _ isRed_empty, hprof i]
    simp [Mfun, hdist.1, hdist.2.1, hdist.2.2.1, hdist.2.2.2.2.2.2.1, h2H, H]
  have hsum_ab : ∀ i : Fin K, ∑ U : Finset (Fin (k + 1)), fiberFn (B i) (tagV {a, b}) U = 2 * 2 ^ 0 := by
    intro i; rw [fiberFn_sum _ _ (isRed_tagV _), hprof i]
    simp [Mfun, hdist.1.symm, hdist.2.2.2.1, hdist.2.2.2.2.1, hdist.2.2.2.2.2.2.2.1]
  have hsum_a : ∀ i : Fin K, ∑ U : Finset (Fin (k + 1)), fiberFn (B i) (tagV {a}) U = 2 * (H - 2) := by
    intro i; rw [fiberFn_sum _ _ (isRed_tagV _), hprof i]
    simp [Mfun, hdist.2.1.symm, hdist.2.2.2.1.symm, hdist.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.2.1, H]
  have hsum_b : ∀ i : Fin K, ∑ U : Finset (Fin (k + 1)), fiberFn (B i) (tagV {b}) U = 2 * 1 := by
    intro i; rw [fiberFn_sum _ _ (isRed_tagV _), hprof i]
    simp [Mfun, hdist.2.2.1.symm, hdist.2.2.2.2.1.symm, hdist.2.2.2.2.2.1.symm, hdist.2.2.2.2.2.2.2.2.2]
  have hub_empty : ∀ i : Fin K, ∑ j : Fin (k + 1), flipN (fiberFn (B i) ∅) j ≤ H * k := by
    intro i
    have h1 := row_bound (freeV (∅ : W k)) Finset.univ (k - 1) (fiberFn (B i) ∅)
      (hsum_empty i) (fiberFn_supp _ _)
    rw [freeV_empty, Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at h1
    have hmin : min (k - 1 + 1) (k + 1) = k := by omega
    rwa [hmin] at h1
  have hub_ab : ∀ i : Fin K, ∑ j : Fin (k + 1), flipN (fiberFn (B i) (tagV {a, b})) j ≤ 1 := by
    intro i
    have h1 := row_bound (freeV (tagV ({a, b} : Finset (Fin (k + 1))))) Finset.univ 0
      (fiberFn (B i) (tagV {a, b})) (hsum_ab i) (fiberFn_supp _ _)
    rw [freeV_tagV, Finset.inter_univ, Finset.card_pair hab] at h1
    simpa using h1
  have hub_a : ∀ i : Fin K, ∑ j : Fin (k + 1), flipN (fiberFn (B i) (tagV {a})) j ≤ H - 2 := by
    intro i
    have h1 : ∑ j : Fin (k + 1), flipN (fiberFn (B i) (tagV {a})) j = flipN (fiberFn (B i) (tagV {a})) a := by
      rw [Finset.sum_eq_single a]
      · intro j _ hne
        exact flipN_eq_zero_of_not_mem _ (freeV (tagV {a})) (fiberFn_supp _ _) j (by rw [freeV_tagV]; simp [hne])
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [h1]
    exact flipN_le_half _ (H - 2) (hsum_a i) a
  have hub_b : ∀ i : Fin K, ∑ j : Fin (k + 1), flipN (fiberFn (B i) (tagV {b})) j ≤ 1 := by
    intro i
    have h1 : ∑ j : Fin (k + 1), flipN (fiberFn (B i) (tagV {b})) j = flipN (fiberFn (B i) (tagV {b})) b := by
      rw [Finset.sum_eq_single b]
      · intro j _ hne
        exact flipN_eq_zero_of_not_mem _ (freeV (tagV {b})) (fiberFn_supp _ _) j (by rw [freeV_tagV]; simp [hne])
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [h1]
    exact flipN_le_half _ 1 (hsum_b i) b

  have hub_i : ∀ i : Fin K, ∑ j : Fin (k + 1), pairFlip (B i) j ≤ (k + 1) * H := by
    intro i
    have hrew : ∑ j : Fin (k + 1), pairFlip (B i) j =
        (∑ j, flipN (fiberFn (B i) ∅) j) +
        (∑ j, flipN (fiberFn (B i) (tagV {a, b})) j) +
        (∑ j, flipN (fiberFn (B i) (tagV {a})) j) +
        (∑ j, flipN (fiberFn (B i) (tagV {b})) j) := by
      simp only [hpf_i, Finset.sum_add_distrib]
    rw [hrew]
    have h1 := hub_empty i
    have h2 := hub_ab i
    have h3 := hub_a i
    have h4 := hub_b i
    have hmul : (k + 1) * H = H * k + H := by ring
    omega

  have htot_lb : (k + 1) * (K * H) ≤ ∑ j : Fin (k + 1), pairFlip (fun x => ∑ i : Fin K, B i x) j := by
    calc (k + 1) * (K * H) = ∑ _j : Fin (k + 1), K * H := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ j : Fin (k + 1), pairFlip (fun x => ∑ i : Fin K, B i x) j := Finset.sum_le_sum fun j _ => hpairs j
  have htot_comm : ∑ j : Fin (k + 1), pairFlip (fun x => ∑ i : Fin K, B i x) j =
      ∑ i : Fin K, ∑ j : Fin (k + 1), pairFlip (B i) j := by
    simp only [hpf_sum]; exact Finset.sum_comm
  have htot_ub : ∑ i : Fin K, ∑ j : Fin (k + 1), pairFlip (B i) j ≤ K * ((k + 1) * H) := by
    calc ∑ i : Fin K, ∑ j : Fin (k + 1), pairFlip (B i) j
        ≤ ∑ _i : Fin K, (k + 1) * H := Finset.sum_le_sum fun i _ => hub_i i
      _ = K * ((k + 1) * H) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have htot_eq_j : ∑ j : Fin (k + 1), pairFlip (fun x => ∑ i : Fin K, B i x) j =
      ∑ _j : Fin (k + 1), K * H := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have : (k + 1) * (K * H) = K * ((k + 1) * H) := by ring
    omega
  have htot_eq_i : ∑ i : Fin K, ∑ j : Fin (k + 1), pairFlip (B i) j =
      ∑ _i : Fin K, (k + 1) * H := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have : (k + 1) * (K * H) = K * ((k + 1) * H) := by ring
    omega

  have hpa_eq : pairFlip (fun x => ∑ i : Fin K, B i x) a = K * H :=
    ((Finset.sum_eq_sum_iff_of_le fun j _ => hpairs j).mp htot_eq_j.symm a (Finset.mem_univ a)).symm
  have hbi_eq : ∀ i : Fin K, ∑ j : Fin (k + 1), pairFlip (B i) j = (k + 1) * H :=
    fun i => (Finset.sum_eq_sum_iff_of_le fun i' _ => hub_i i').mp htot_eq_i i (Finset.mem_univ i)

  have hempty_a : ∀ i : Fin K, ∃ ti : ℕ, ti ≤ 1 ∧ flipN (fiberFn (B i) ∅) a = H * ti := by
    intro i
    have hrew : ∑ j : Fin (k + 1), pairFlip (B i) j =
        (∑ j, flipN (fiberFn (B i) ∅) j) +
        (∑ j, flipN (fiberFn (B i) (tagV {a, b})) j) +
        (∑ j, flipN (fiberFn (B i) (tagV {a})) j) +
        (∑ j, flipN (fiberFn (B i) (tagV {b})) j) := by
      simp only [hpf_i, Finset.sum_add_distrib]
    have h1 := hub_empty i
    have h2 := hub_ab i
    have h3 := hub_a i
    have h4 := hub_b i
    have hbi := hbi_eq i
    have hmul : (k + 1) * H = H * k + H := by ring
    have htight : ∑ j ∈ (Finset.univ : Finset (Fin (k + 1))), flipN (fiberFn (B i) ∅) j =
        2 ^ (k - 1) * min (k - 1 + 1) (freeV (∅ : W k) ∩ Finset.univ).card := by
      rw [freeV_empty, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      have hmin : min (k - 1 + 1) (k + 1) = k := by omega
      rw [hmin]; change _ = H * k; omega
    obtain ⟨J, _, _, _, _, _, _, _, _, hJflip, _⟩ :=
      row_tight_structure (freeV (∅ : W k)) Finset.univ (k - 1) (fiberFn (B i) ∅)
        (hsum_empty i) (fiberFn_supp _ _) htight
    have hfa := hJflip a (Finset.mem_univ a)
    by_cases haJ : a ∈ J
    · exact ⟨1, le_rfl, by rw [hfa, if_pos haJ]; ring⟩
    · exact ⟨0, Nat.zero_le 1, by rw [hfa, if_neg haJ]; ring⟩
  choose t_fn ht_le ht_eq using hempty_a

  have hab_a_le : ∀ i : Fin K, flipN (fiberFn (B i) (tagV {a, b})) a ≤ 1 := by
    intro i
    have hle : flipN (fiberFn (B i) (tagV {a, b})) a ≤ ∑ j, flipN (fiberFn (B i) (tagV {a, b})) j :=
      Finset.single_le_sum (f := fun j => flipN (fiberFn (B i) (tagV {a, b})) j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    exact le_trans hle (hub_ab i)
  have ha_a_eq : ∀ i : Fin K, flipN (fiberFn (B i) (tagV {a})) a = H - 2 := by
    intro i
    have hrew : ∑ j : Fin (k + 1), pairFlip (B i) j =
        (∑ j, flipN (fiberFn (B i) ∅) j) +
        (∑ j, flipN (fiberFn (B i) (tagV {a, b})) j) +
        (∑ j, flipN (fiberFn (B i) (tagV {a})) j) +
        (∑ j, flipN (fiberFn (B i) (tagV {b})) j) := by
      simp only [hpf_i, Finset.sum_add_distrib]
    have h1 := hub_empty i; have h2 := hub_ab i; have h3 := hub_a i; have h4 := hub_b i
    have hbi := hbi_eq i; have hmul : (k + 1) * H = H * k + H := by ring
    have hsum_a_eq : ∑ j : Fin (k + 1), flipN (fiberFn (B i) (tagV {a})) j = flipN (fiberFn (B i) (tagV {a})) a := by
      rw [Finset.sum_eq_single a]
      · intro j _ hne
        exact flipN_eq_zero_of_not_mem _ (freeV (tagV {a})) (fiberFn_supp _ _) j (by rw [freeV_tagV]; simp [hne])
      · intro h; exact absurd (Finset.mem_univ a) h
    omega
  have hb_a_eq : ∀ i : Fin K, flipN (fiberFn (B i) (tagV {b})) a = 0 := fun i =>
    flipN_eq_zero_of_not_mem _ (freeV (tagV {b})) (fiberFn_supp _ _) a (by rw [freeV_tagV]; simp [hab])

  let t : ℕ := ∑ i : Fin K, t_fn i
  let s : ℕ := ∑ i : Fin K, flipN (fiberFn (B i) (tagV {a, b})) a
  have htK : t ≤ K := by
    calc t ≤ ∑ _i : Fin K, 1 := Finset.sum_le_sum fun i _ => ht_le i
      _ = K := by simp
  have hsK : s ≤ K := by
    calc s ≤ ∑ _i : Fin K, 1 := Finset.sum_le_sum fun i _ => hab_a_le i
      _ = K := by simp
  have hEq : H * t + s = 2 * K := by
    have h1 : K * H = ∑ i : Fin K, (H * t_fn i + flipN (fiberFn (B i) (tagV {a, b})) a + (H - 2) + 0) := by
      rw [← hpa_eq, hpf_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hpf_i, ht_eq i, ha_a_eq i, hb_a_eq i]
    simp only [Nat.add_zero, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have hconst : ∑ _i : Fin K, (H - 2) = K * (H - 2) := by simp
    rw [hconst] at h1
    change K * H = H * t + s + K * (H - 2) at h1
    have hKH : K * (H - 2) + 2 * K = K * H := by
      have : K * (H - 2) + K * 2 = K * (H - 2 + 2) := (Nat.mul_add K (H - 2) 2).symm
      rw [Nat.sub_add_cancel hH2] at this
      linarith
    omega

  by_contra hlt
  push Not at hlt
  have h2K_lt_H : 2 * K < H := by omega
  have ht0 : t = 0 := by
    by_contra hne
    have h1 : 1 ≤ t := Nat.pos_of_ne_zero hne
    have h2 : H ≤ H * t := Nat.le_mul_of_pos_right H h1
    omega
  rw [ht0, Nat.mul_zero, Nat.zero_add] at hEq
  omega

end
end L59386_proof

section L59386_backward

open Classical

private lemma flip_involution_card {k : ℕ} (c j j' : Fin (k + 1)) (hjj : j ≠ j') :
    ((Finset.univ : Finset (Finset (Fin (k + 1)))).filter
      (fun U => c ∉ U ∧ (decide (j ∈ U) ≠ decide (j' ∈ U)))).card = 2 ^ (k - 1) := by

  suffices h : ∀ (u v : Fin (k + 1)), u ≠ v → u ≠ c →
      ((Finset.univ : Finset (Finset (Fin (k + 1)))).filter
        (fun U => c ∉ U ∧ (decide (u ∈ U) ≠ decide (v ∈ U)))).card = 2 ^ (k - 1) by
    by_cases hjc : j = c
    · have hj'c : j' ≠ c := fun h1 => hjj (hjc.trans h1.symm)
      have h1 := h j' j hjj.symm hj'c
      rw [← h1]
      exact congrArg Finset.card (by ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [ne_comm])
    · exact h j j' hjj hjc
  intro u v huv huc
  let S := (Finset.univ : Finset (Finset (Fin (k + 1)))).filter (fun U => c ∉ U)
  let S1 := S.filter (fun U => decide (u ∈ U) ≠ decide (v ∈ U))
  let S2 := S.filter (fun U => decide (u ∈ U) = decide (v ∈ U))
  have hScard : S.card = 2 ^ k := by
    have heq : S = ((Finset.univ : Finset (Fin (k + 1))).erase c).powerset := by
      ext U; simp [S, Finset.subset_iff]
    rw [heq, Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ c),
      Finset.card_univ, Fintype.card_fin]
    simp
  have hS_split : S1.card + S2.card = S.card := by
    have hdis : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro U h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hun : S1 ∪ S2 = S := by
      ext U; simp only [Finset.mem_union, S1, S2, Finset.mem_filter]
      by_cases h1 : decide (u ∈ U) = decide (v ∈ U) <;> tauto
    rw [← Finset.card_union_of_disjoint hdis, hun]
  let tog : Finset (Fin (k + 1)) → Finset (Fin (k + 1)) :=
    fun U => if u ∈ U then U.erase u else insert u U
  have htog_inv : ∀ U, tog (tog U) = U := fun U => by
    dsimp [tog]
    by_cases hu : u ∈ U
    · rw [if_pos hu, if_neg (Finset.notMem_erase u U), Finset.insert_erase hu]
    · rw [if_neg hu, if_pos (Finset.mem_insert_self u U), Finset.erase_insert hu]
  have htog_c : ∀ U, c ∈ tog U ↔ c ∈ U := fun U => by
    dsimp [tog]; split_ifs <;> simp [huc.symm]
  have htog_v : ∀ U, v ∈ tog U ↔ v ∈ U := fun U => by
    dsimp [tog]; split_ifs <;> simp [huv.symm]
  have htog_u : ∀ U, u ∈ tog U ↔ u ∉ U := fun U => by
    dsimp [tog]
    by_cases hu : u ∈ U
    · rw [if_pos hu]; simp [hu]
    · rw [if_neg hu]; simp [hu]
  have hbij : S1.card = S2.card := by
    refine Finset.card_bij (fun U _ => tog U) ?_ ?_ ?_
    · intro U hU
      rcases Finset.mem_filter.mp hU with ⟨hUS, hne⟩
      have hc : c ∉ U := (Finset.mem_filter.mp hUS).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [htog_c]⟩, ?_⟩
      by_cases hu : u ∈ U <;> by_cases hv : v ∈ U
      · simp [hu, hv] at hne
      · have hu' : u ∉ tog U := by rwa [htog_u, not_not]
        have hv' : v ∉ tog U := by rwa [htog_v]
        simp [hu', hv']
      · have hu' : u ∈ tog U := (htog_u U).mpr hu
        have hv' : v ∈ tog U := (htog_v U).mpr hv
        simp [hu', hv']
      · simp [hu, hv] at hne
    · intro U1 _ U2 _ heq
      have := congrArg tog heq
      rwa [htog_inv, htog_inv] at this
    · intro U hU
      rcases Finset.mem_filter.mp hU with ⟨hUS, heq⟩
      have hc : c ∉ U := (Finset.mem_filter.mp hUS).2
      refine ⟨tog U, ?_, htog_inv U⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [htog_c]⟩, ?_⟩
      by_cases hu : u ∈ U <;> by_cases hv : v ∈ U
      · have hu' : u ∉ tog U := by rwa [htog_u, not_not]
        have hv' : v ∈ tog U := (htog_v U).mpr hv
        simp [hu', hv']
      · simp [hu, hv] at heq
      · simp [hu, hv] at heq
      · have hu' : u ∈ tog U := (htog_u U).mpr hu
        have hv' : v ∉ tog U := by rwa [htog_v]
        simp [hu', hv']
  have hS1_eq : S1 = (Finset.univ : Finset (Finset (Fin (k + 1)))).filter
      (fun U => c ∉ U ∧ (decide (u ∈ U) ≠ decide (v ∈ U))) := by
    ext U; simp [S1, S]
  rw [← hS1_eq]
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have hk1 : 1 ≤ k := by
      have hcard := Fintype.card_fin (k + 1)
      by_contra h0; push Not at h0
      have hk0 : k = 0 := by omega
      subst hk0
      exact huv (Fin.ext (by omega))
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this]
    rw [pow_succ']
  omega

private lemma mkMixed_isMixed {k : ℕ} (φ : Fin (k + 1) → Bool) :
    isMixed (Finset.univ.filter (fun v : V k => v.2 = φ v.1)) := by
  intro j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases φ j <;> simp

private lemma pairFlip_le_zero_zero {k : ℕ} (w : W k → ℕ) (j : Fin (k + 1)) :
    pairFlip w j ≤ (Finset.univ.filter (fun x : W k => (j, false) ∉ x ∧ (j, true) ∉ x)).sum w := by
  dsimp [pairFlip]
  exact Finset.sum_le_sum fun x _ => min_le_left _ _

private lemma pairFlip_le_one_one {k : ℕ} (w : W k → ℕ) (j : Fin (k + 1)) :
    pairFlip w j ≤ (Finset.univ.filter (fun x : W k => (j, false) ∈ x ∧ (j, true) ∈ x)).sum w := by
  dsimp [pairFlip]
  calc ((Finset.univ.filter (fun x : W k => (j, false) ∉ x ∧ (j, true) ∉ x)).sum
          (fun x => min (w x) (w (insert (j, false) (insert (j, true) x)))))
      ≤ ((Finset.univ.filter (fun x : W k => (j, false) ∉ x ∧ (j, true) ∉ x)).sum
          (fun x => w (insert (j, false) (insert (j, true) x)))) :=
        Finset.sum_le_sum fun x _ => min_le_right _ _
    _ = (Finset.univ.filter (fun x : W k => (j, false) ∈ x ∧ (j, true) ∈ x)).sum w := by
        refine Finset.sum_nbij'
          (fun x => insert (j, false) (insert (j, true) x))
          (fun y => (y.erase (j, false)).erase (j, true)) ?_ ?_ ?_ ?_ ?_
        · intro x hx; simp
        · intro y hy; simp
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          ext ⟨j', b⟩
          simp only [Finset.mem_erase, Finset.mem_insert, Prod.mk.injEq]
          by_cases h1 : j' = j
          · subst h1; cases b <;> simp [hx.1, hx.2]
          · simp [h1]
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          ext ⟨j', b⟩
          simp only [Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq]
          by_cases h1 : j' = j
          · subst h1; cases b <;> simp [hy.1, hy.2]
          · simp [h1]
        · intro x _; rfl

private lemma hmk_eval {k : ℕ} (φ : Fin (k + 1) → Bool) (j : Fin (k + 1)) :
    let z := Finset.univ.filter (fun v : V k => v.2 = φ v.1)
    bitV (j, false) z = !(φ j) ∧ bitV (j, true) z = φ j ∧
    negV (j, false) z = φ j ∧ negV (j, true) z = !(φ j) ∧
    sameV j z = false ∧
    (negV (j, false) z && negV (j, true) z) = false ∧
    (bitV (j, false) z && negV (j, true) z) = !(φ j) ∧
    (negV (j, false) z && bitV (j, true) z) = φ j := by
  cases hφ : φ j <;> simp [bitV, negV, sameV, hφ]

private lemma hphi_ne {k : ℕ} (j1 j2 : Fin (k + 1)) (b1 b2 : Bool)
    (h : j1 ≠ j2 ∨ b1 ≠ b2) :
    ∃ φ : Fin (k + 1) → Bool, (if b1 then φ j1 else !(φ j1)) ≠ (if b2 then φ j2 else !(φ j2)) := by
  by_cases hjj : j1 = j2
  · subst hjj
    have hb : b1 ≠ b2 := h.resolve_left (not_not.mpr rfl)
    refine ⟨fun _ => false, ?_⟩
    cases b1 <;> cases b2 <;> simp at hb ⊢
  · refine ⟨fun j => if j = j1 then b1 else !b2, ?_⟩
    cases b1 <;> cases b2 <;> simp [hjj, Ne.symm hjj]

private lemma needV_disjoint_rawV {k : ℕ} {f g : W k → Bool}
    (hf : f ∈ needV k) (hg : g ∈ rawV k) : f ≠ g := by
  intro heq
  simp only [needV, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
  simp only [rawV, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_univ, true_and] at hg
  rcases hf with (((⟨⟨j1, b1⟩, rfl⟩ | ⟨j1, rfl⟩) | ⟨j1, rfl⟩) | ⟨j1, rfl⟩) <;>
  rcases hg with ((((rfl | rfl) | ⟨⟨j2, b2⟩, rfl⟩) | ⟨j2, rfl⟩) | ⟨j2, rfl⟩)
  · have := congrFun heq ∅; simp [negV, bitV] at this
  · have := congrFun heq Finset.univ; simp [negV, bitV] at this
  · have := congrFun heq ∅; simp [negV, bitV] at this
  · have := congrFun heq Finset.univ; simp [negV, sameV, bitV] at this
  · have := congrFun heq ∅; simp [negV, sameV, bitV] at this
  · have := congrFun heq ∅; simp [negV, bitV] at this
  · have := congrFun heq Finset.univ; simp [negV, bitV] at this
  · have := congrFun heq ∅; simp [negV, bitV] at this
  · have := congrFun heq Finset.univ; simp [negV, sameV, bitV] at this
  · have := congrFun heq ∅; simp [negV, sameV, bitV] at this
  · have := congrFun heq {(j1, false)}; simp [negV, bitV] at this
  · have := congrFun heq ∅; simp [negV, bitV] at this
  · have := congrFun heq Finset.univ; simp [negV, bitV] at this
  · have := congrFun heq ∅; simp [negV, sameV, bitV] at this
  · by_cases hjj : j2 = j1
    · subst hjj; have := congrFun heq {(j2, true)}; simp [negV, sameV, bitV] at this
    · have := congrFun heq {(j1, false)}; simp [negV, sameV, bitV, hjj] at this
  · have := congrFun heq {(j1, true)}; simp [negV, bitV] at this
  · have := congrFun heq ∅; simp [negV, bitV] at this
  · have := congrFun heq Finset.univ; simp [negV, bitV] at this
  · have := congrFun heq ∅; simp [negV, sameV, bitV] at this
  · by_cases hjj : j2 = j1
    · subst hjj; have := congrFun heq {(j2, false)}; simp [negV, sameV, bitV] at this
    · have := congrFun heq {(j1, true)}; simp [negV, sameV, bitV, hjj] at this

private lemma backward_col_all {k D : ℕ} (w : W k → ℕ)
    (hpairs : ∀ j : Fin (k + 1), D ≤ pairFlip w j)
    (hw_mixed : ∀ z : W k, isMixed z → w z = D)
    (hcol_zz : ∀ j j' : Fin (k + 1), j ≠ j' →
      D ≤ (Finset.univ.filter (fun x : W k =>
        (negV (j, false) x && negV (j, true) x) ≠ (negV (j', false) x && negV (j', true) x))).sum w) :
    ∀ f ∈ needV k, ∀ g ∈ needV k ∪ rawV k, f ≠ g →
      D ≤ (Finset.univ.filter (fun x => f x ≠ g x)).sum w := by
  have hcol_of_mixed : ∀ (f g : W k → Bool),
      (∃ φ : Fin (k + 1) → Bool, f (Finset.univ.filter (fun v : V k => v.2 = φ v.1)) ≠
        g (Finset.univ.filter (fun v : V k => v.2 = φ v.1))) →
      D ≤ (Finset.univ.filter (fun x => f x ≠ g x)).sum w := by
    rintro f g ⟨φ, hne⟩
    let z := Finset.univ.filter (fun v : V k => v.2 = φ v.1)
    have hmemz : z ∈ Finset.univ.filter (fun x => f x ≠ g x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ z, hne⟩
    have hle := Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hmemz
    rw [hw_mixed z (mkMixed_isMixed φ)] at hle
    exact hle
  have hcol_of_00 : ∀ (f g : W k → Bool) (j : Fin (k + 1)),
      (∀ x : W k, (j, false) ∉ x → (j, true) ∉ x → f x ≠ g x) →
      D ≤ (Finset.univ.filter (fun x => f x ≠ g x)).sum w := by
    intro f g j h
    refine le_trans (hpairs j) (le_trans (pairFlip_le_zero_zero w j) ?_)
    refine Finset.sum_le_sum_of_subset fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact h x hx.1 hx.2
  have hcol_of_11 : ∀ (f g : W k → Bool) (j : Fin (k + 1)),
      (∀ x : W k, (j, false) ∈ x → (j, true) ∈ x → f x ≠ g x) →
      D ≤ (Finset.univ.filter (fun x => f x ≠ g x)).sum w := by
    intro f g j h
    refine le_trans (hpairs j) (le_trans (pairFlip_le_one_one w j) ?_)
    refine Finset.sum_le_sum_of_subset fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact h x hx.1 hx.2
  intro f hf g hg hne
  simp only [needV, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
  simp only [Finset.mem_union, needV, rawV, Finset.mem_image, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_univ, true_and] at hg
  rcases hf with (((⟨⟨j1, b1⟩, rfl⟩ | ⟨j1, rfl⟩) | ⟨j1, rfl⟩) | ⟨j1, rfl⟩)
  · rcases hg with ((((⟨⟨j2, b2⟩, rfl⟩ | ⟨j2, rfl⟩) | ⟨j2, rfl⟩) | ⟨j2, rfl⟩) |
        ((((rfl | rfl) | ⟨⟨j2, b2⟩, rfl⟩) | ⟨j2, rfl⟩) | ⟨j2, rfl⟩))
    · have hne' : j1 ≠ j2 ∨ (!b1) ≠ (!b2) := by
        by_contra h1; push Not at h1
        have hb : b1 = b2 := by cases b1 <;> cases b2 <;> simp at h1 ⊢
        exact hne (by rw [h1.1, hb])
      obtain ⟨φ, hφ⟩ := hphi_ne j1 j2 (!b1) (!b2) hne'
      refine hcol_of_mixed _ _ ⟨φ, ?_⟩
      cases b1 <;> cases b2 <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
        (hmk_eval φ j1).2.2.1, (hmk_eval φ j1).2.2.2.1,
        (hmk_eval φ j2).2.2.1, (hmk_eval φ j2).2.2.2.1] at hφ ⊢ <;> exact hφ
    · cases b1
      · refine hcol_of_mixed _ _ ⟨fun _ => true, ?_⟩
        simp [(hmk_eval (fun _ => true) j1).2.2.1, (hmk_eval (fun _ => true) j2).2.2.2.2.2.1]
      · refine hcol_of_mixed _ _ ⟨fun _ => false, ?_⟩
        simp [(hmk_eval (fun _ => false) j1).2.2.2.1, (hmk_eval (fun _ => false) j2).2.2.2.2.2.1]
    · by_cases hsame : j1 = j2 ∧ b1 = true
      · rcases hsame with ⟨rfl, rfl⟩
        exact hcol_of_00 _ _ j1 fun x h1 h2 => by simp [negV, bitV, h1, h2]
      · have hne' : j1 ≠ j2 ∨ (!b1) ≠ false := by
          by_contra h1; push Not at h1; exact hsame ⟨h1.1, by cases b1 <;> simp at h1 ⊢⟩
        obtain ⟨φ, hφ⟩ := hphi_ne j1 j2 (!b1) false hne'
        refine hcol_of_mixed _ _ ⟨φ, ?_⟩
        cases b1 <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
          (hmk_eval φ j1).2.2.1, (hmk_eval φ j1).2.2.2.1, (hmk_eval φ j2).2.2.2.2.2.2.1] at hφ ⊢ <;> exact hφ
    · by_cases hsame : j1 = j2 ∧ b1 = false
      · rcases hsame with ⟨rfl, rfl⟩
        exact hcol_of_00 _ _ j1 fun x h1 h2 => by simp [negV, bitV, h1, h2]
      · have hne' : j1 ≠ j2 ∨ (!b1) ≠ true := by
          by_contra h1; push Not at h1; exact hsame ⟨h1.1, by cases b1 <;> simp at h1 ⊢⟩
        obtain ⟨φ, hφ⟩ := hphi_ne j1 j2 (!b1) true hne'
        refine hcol_of_mixed _ _ ⟨φ, ?_⟩
        cases b1 <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
          (hmk_eval φ j1).2.2.1, (hmk_eval φ j1).2.2.2.1, (hmk_eval φ j2).2.2.2.2.2.2.2] at hφ ⊢ <;> exact hφ
    · cases b1
      · refine hcol_of_mixed _ _ ⟨fun _ => true, ?_⟩; simp [(hmk_eval (fun _ => true) j1).2.2.1]
      · refine hcol_of_mixed _ _ ⟨fun _ => false, ?_⟩; simp [(hmk_eval (fun _ => false) j1).2.2.2.1]
    · cases b1
      · refine hcol_of_mixed _ _ ⟨fun _ => false, ?_⟩; simp [(hmk_eval (fun _ => false) j1).2.2.1]
      · refine hcol_of_mixed _ _ ⟨fun _ => true, ?_⟩; simp [(hmk_eval (fun _ => true) j1).2.2.2.1]
    · by_cases hsame : j1 = j2 ∧ (!b1) = b2
      · rcases hsame with ⟨rfl, hb⟩
        exact hcol_of_00 _ _ j1 fun x h1 h2 => by cases b1 <;> cases b2 <;> simp [negV, bitV, h1, h2] at hb ⊢
      · have hne' : j1 ≠ j2 ∨ (!b1) ≠ b2 := by
          by_contra h1; push Not at h1; exact hsame h1
        obtain ⟨φ, hφ⟩ := hphi_ne j1 j2 (!b1) b2 hne'
        refine hcol_of_mixed _ _ ⟨φ, ?_⟩
        cases b1 <;> cases b2 <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
          (hmk_eval φ j1).2.2.1, (hmk_eval φ j1).2.2.2.1,
          (hmk_eval φ j2).1, (hmk_eval φ j2).2.1] at hφ ⊢ <;> exact hφ
    · cases b1
      · refine hcol_of_mixed _ _ ⟨fun _ => true, ?_⟩
        simp [(hmk_eval (fun _ => true) j1).2.2.1, (hmk_eval (fun _ => true) j2).2.2.2.2.1]
      · refine hcol_of_mixed _ _ ⟨fun _ => false, ?_⟩
        simp [(hmk_eval (fun _ => false) j1).2.2.2.1, (hmk_eval (fun _ => false) j2).2.2.2.2.1]
    · cases b1
      · refine hcol_of_mixed _ _ ⟨fun _ => false, ?_⟩
        simp [(hmk_eval (fun _ => false) j1).2.2.1, (hmk_eval (fun _ => false) j2).2.2.2.2.1]
      · refine hcol_of_mixed _ _ ⟨fun _ => true, ?_⟩
        simp [(hmk_eval (fun _ => true) j1).2.2.2.1, (hmk_eval (fun _ => true) j2).2.2.2.2.1]
  · rcases hg with ((((⟨⟨j2, b2⟩, rfl⟩ | ⟨j2, rfl⟩) | ⟨j2, rfl⟩) | ⟨j2, rfl⟩) |
        ((((rfl | rfl) | ⟨⟨j2, b2⟩, rfl⟩) | ⟨j2, rfl⟩) | ⟨j2, rfl⟩))
    · cases b2
      · refine hcol_of_mixed _ _ ⟨fun _ => true, ?_⟩
        simp [(hmk_eval (fun _ => true) j1).2.2.2.2.2.1, (hmk_eval (fun _ => true) j2).2.2.1]
      · refine hcol_of_mixed _ _ ⟨fun _ => false, ?_⟩
        simp [(hmk_eval (fun _ => false) j1).2.2.2.2.2.1, (hmk_eval (fun _ => false) j2).2.2.2.1]
    · exact hcol_zz j1 j2 (fun h => hne (by rw [h]))
    · refine hcol_of_mixed _ _ ⟨fun _ => false, ?_⟩
      simp [(hmk_eval (fun _ => false) j1).2.2.2.2.2.1, (hmk_eval (fun _ => false) j2).2.2.2.2.2.2.1]
    · refine hcol_of_mixed _ _ ⟨fun _ => true, ?_⟩
      simp [(hmk_eval (fun _ => true) j1).2.2.2.2.2.1, (hmk_eval (fun _ => true) j2).2.2.2.2.2.2.2]
    · exact hcol_of_00 _ _ j1 fun x h1 h2 => by simp [negV, bitV, h1, h2]
    · refine hcol_of_mixed _ _ ⟨fun _ => false, ?_⟩
      simp [(hmk_eval (fun _ => false) j1).2.2.2.2.2.1]
    · refine hcol_of_mixed _ _ ⟨fun _ => b2, ?_⟩
      cases b2 <;> simp [(hmk_eval (fun _ => false) j1).2.2.2.2.2.1, (hmk_eval (fun _ => true) j1).2.2.2.2.2.1,
        (hmk_eval (fun _ => false) j2).1, (hmk_eval (fun _ => true) j2).2.1]
    · by_cases hjj : j1 = j2
      · subst hjj; exact hcol_of_11 _ _ j1 fun x h1 h2 => by simp [negV, sameV, bitV, h1, h2]
      · refine le_trans (hpairs j1) ?_
        dsimp [pairFlip]
        let L := (Finset.univ : Finset (W k)).filter (fun x => (j1, false) ∉ x ∧ (j1, true) ∉ x)
        let pick : W k → W k := fun x => if sameV j2 x then insert (j1, false) (insert (j1, true) x) else x
        have hpick_inj : Set.InjOn pick L := by
          intro x1 hx1 x2 hx2 heq
          have h1 := (Finset.mem_filter.mp hx1).2
          have h2 := (Finset.mem_filter.mp hx2).2
          have hmem : ∀ x, (j1, false) ∉ x → ((j1, false) ∈ pick x ↔ sameV j2 x = true) := by
            intro x hxf; dsimp [pick]; split_ifs with hs <;> simp [hs, hxf]
          have hs_eq : sameV j2 x1 = sameV j2 x2 := by
            apply Bool.eq_iff_iff.mpr
            rw [← hmem x1 h1.1, ← hmem x2 h2.1, heq]
          dsimp [pick] at heq; rw [hs_eq] at heq
          split_ifs at heq with hs
          · ext ⟨j, b⟩
            have hmem2 := Finset.ext_iff.mp heq (j, b)
            simp only [Finset.mem_insert, Prod.mk.injEq] at hmem2
            by_cases hj : j = j1
            · subst hj; cases b <;> simp [h1.1, h1.2, h2.1, h2.2]
            · simpa [hj] using hmem2
          · exact heq
        have hpick_sub : L.image pick ⊆ Finset.univ.filter (fun x =>
            (negV (j1, false) x && negV (j1, true) x) ≠ sameV j2 x) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          have h1 := (Finset.mem_filter.mp hx).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp [pick]
          by_cases hs : sameV j2 x = true
          · rw [if_pos hs]
            have hs' : sameV j2 (insert (j1, false) (insert (j1, true) x)) = true := by
              have : bitV (j2, false) (insert (j1, false) (insert (j1, true) x)) = bitV (j2, false) x ∧
                     bitV (j2, true) (insert (j1, false) (insert (j1, true) x)) = bitV (j2, true) x := by
                simp [bitV, Ne.symm hjj]
              dsimp [sameV]; rw [this.1, this.2]; exact hs
            rw [hs']; simp [negV, bitV]
          · rw [if_neg hs]
            have hsf : sameV j2 x = false := Bool.eq_false_iff.mpr hs
            rw [hsf]; simp [negV, bitV, h1.1, h1.2]
        calc L.sum (fun x => min (w x) (w (insert (j1, false) (insert (j1, true) x))))
            ≤ L.sum (fun x => w (pick x)) := by
              refine Finset.sum_le_sum fun x _ => ?_
              dsimp [pick]; split_ifs
              · exact min_le_right _ _
              · exact min_le_left _ _
          _ = (L.image pick).sum w := (Finset.sum_image hpick_inj).symm
          _ ≤ (Finset.univ.filter (fun x => (negV (j1, false) x && negV (j1, true) x) ≠ sameV j2 x)).sum w :=
              Finset.sum_le_sum_of_subset hpick_sub
    · refine hcol_of_mixed _ _ ⟨fun _ => false, ?_⟩
      simp [(hmk_eval (fun _ => false) j1).2.2.2.2.2.1, (hmk_eval (fun _ => false) j2).2.2.2.2.1]
  · rcases hg with ((((⟨⟨j2, b2⟩, rfl⟩ | ⟨j2, rfl⟩) | ⟨j2, rfl⟩) | ⟨j2, rfl⟩) |
        ((((rfl | rfl) | ⟨⟨j2, b2⟩, rfl⟩) | ⟨j2, rfl⟩) | ⟨j2, rfl⟩))
    · by_cases hsame : j1 = j2 ∧ b2 = true
      · rcases hsame with ⟨rfl, rfl⟩
        exact hcol_of_00 _ _ j1 fun x h1 h2 => by simp [negV, bitV, h1, h2]
      · have hne' : j1 ≠ j2 ∨ false ≠ (!b2) := by
          by_contra h1; push Not at h1; exact hsame ⟨h1.1, by cases b2 <;> simp at h1 ⊢⟩
        obtain ⟨φ, hφ⟩ := hphi_ne j1 j2 false (!b2) hne'
        refine hcol_of_mixed _ _ ⟨φ, ?_⟩
        cases b2 <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
          (hmk_eval φ j1).2.2.2.2.2.2.1, (hmk_eval φ j2).2.2.1, (hmk_eval φ j2).2.2.2.1] at hφ ⊢ <;> exact hφ
    · refine hcol_of_mixed _ _ ⟨fun _ => false, ?_⟩
      simp [(hmk_eval (fun _ => false) j1).2.2.2.2.2.2.1, (hmk_eval (fun _ => false) j2).2.2.2.2.2.1]
    · have hjj : j1 ≠ j2 := fun h => hne (by rw [h])
      obtain ⟨φ, hφ⟩ := hphi_ne j1 j2 false false (Or.inl hjj)
      refine hcol_of_mixed _ _ ⟨φ, ?_⟩
      simp only [↓reduceIte, (hmk_eval φ j1).2.2.2.2.2.2.1, (hmk_eval φ j2).2.2.2.2.2.2.1] at hφ ⊢; exact hφ
    · obtain ⟨φ, hφ⟩ := hphi_ne j1 j2 false true (Or.inr (by decide))
      refine hcol_of_mixed _ _ ⟨φ, ?_⟩
      simp only [↓reduceIte, (hmk_eval φ j1).2.2.2.2.2.2.1, (hmk_eval φ j2).2.2.2.2.2.2.2] at hφ ⊢; exact hφ
    · refine hcol_of_mixed _ _ ⟨fun _ => false, ?_⟩; simp [(hmk_eval (fun _ => false) j1).2.2.2.2.2.2.1]
    · refine hcol_of_mixed _ _ ⟨fun _ => true, ?_⟩; simp [(hmk_eval (fun _ => true) j1).2.2.2.2.2.2.1]
    · by_cases hsame : j1 = j2 ∧ b2 = false
      · rcases hsame with ⟨rfl, rfl⟩
        exact hcol_of_11 _ _ j1 fun x h1 h2 => by simp [negV, bitV, h1, h2]
      · have hne' : j1 ≠ j2 ∨ false ≠ b2 := by
          by_contra h1; push Not at h1; exact hsame ⟨h1.1, h1.2.symm⟩
        obtain ⟨φ, hφ⟩ := hphi_ne j1 j2 false b2 hne'
        refine hcol_of_mixed _ _ ⟨φ, ?_⟩
        cases b2 <;> simp only [↓reduceIte, (hmk_eval φ j1).2.2.2.2.2.2.1,
          (hmk_eval φ j2).1, (hmk_eval φ j2).2.1] at hφ ⊢ <;> exact hφ
    · refine hcol_of_mixed _ _ ⟨fun _ => false, ?_⟩
      simp [(hmk_eval (fun _ => false) j1).2.2.2.2.2.2.1, (hmk_eval (fun _ => false) j2).2.2.2.2.1]
    · refine hcol_of_mixed _ _ ⟨fun _ => true, ?_⟩
      simp [(hmk_eval (fun _ => true) j1).2.2.2.2.2.2.1, (hmk_eval (fun _ => true) j2).2.2.2.2.1]
  · rcases hg with ((((⟨⟨j2, b2⟩, rfl⟩ | ⟨j2, rfl⟩) | ⟨j2, rfl⟩) | ⟨j2, rfl⟩) |
        ((((rfl | rfl) | ⟨⟨j2, b2⟩, rfl⟩) | ⟨j2, rfl⟩) | ⟨j2, rfl⟩))
    · by_cases hsame : j1 = j2 ∧ b2 = false
      · rcases hsame with ⟨rfl, rfl⟩
        exact hcol_of_00 _ _ j1 fun x h1 h2 => by simp [negV, bitV, h1, h2]
      · have hne' : j1 ≠ j2 ∨ true ≠ (!b2) := by
          by_contra h1; push Not at h1; exact hsame ⟨h1.1, by cases b2 <;> simp at h1 ⊢⟩
        obtain ⟨φ, hφ⟩ := hphi_ne j1 j2 true (!b2) hne'
        refine hcol_of_mixed _ _ ⟨φ, ?_⟩
        cases b2 <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
          (hmk_eval φ j1).2.2.2.2.2.2.2, (hmk_eval φ j2).2.2.1, (hmk_eval φ j2).2.2.2.1] at hφ ⊢ <;> exact hφ
    · refine hcol_of_mixed _ _ ⟨fun _ => true, ?_⟩
      simp [(hmk_eval (fun _ => true) j1).2.2.2.2.2.2.2, (hmk_eval (fun _ => true) j2).2.2.2.2.2.1]
    · obtain ⟨φ, hφ⟩ := hphi_ne j1 j2 true false (Or.inr (by decide))
      refine hcol_of_mixed _ _ ⟨φ, ?_⟩
      simp only [↓reduceIte, (hmk_eval φ j1).2.2.2.2.2.2.2, (hmk_eval φ j2).2.2.2.2.2.2.1] at hφ ⊢; exact hφ
    · have hjj : j1 ≠ j2 := fun h => hne (by rw [h])
      obtain ⟨φ, hφ⟩ := hphi_ne j1 j2 true true (Or.inl hjj)
      refine hcol_of_mixed _ _ ⟨φ, ?_⟩
      simp only [↓reduceIte, (hmk_eval φ j1).2.2.2.2.2.2.2, (hmk_eval φ j2).2.2.2.2.2.2.2] at hφ ⊢; exact hφ
    · refine hcol_of_mixed _ _ ⟨fun _ => true, ?_⟩; simp [(hmk_eval (fun _ => true) j1).2.2.2.2.2.2.2]
    · refine hcol_of_mixed _ _ ⟨fun _ => false, ?_⟩; simp [(hmk_eval (fun _ => false) j1).2.2.2.2.2.2.2]
    · by_cases hsame : j1 = j2 ∧ b2 = true
      · rcases hsame with ⟨rfl, rfl⟩
        exact hcol_of_11 _ _ j1 fun x h1 h2 => by simp [negV, bitV, h1, h2]
      · have hne' : j1 ≠ j2 ∨ true ≠ b2 := by
          by_contra h1; push Not at h1; exact hsame ⟨h1.1, h1.2.symm⟩
        obtain ⟨φ, hφ⟩ := hphi_ne j1 j2 true b2 hne'
        refine hcol_of_mixed _ _ ⟨φ, ?_⟩
        cases b2 <;> simp only [↓reduceIte, (hmk_eval φ j1).2.2.2.2.2.2.2,
          (hmk_eval φ j2).1, (hmk_eval φ j2).2.1] at hφ ⊢ <;> exact hφ
    · refine hcol_of_mixed _ _ ⟨fun _ => true, ?_⟩
      simp [(hmk_eval (fun _ => true) j1).2.2.2.2.2.2.2, (hmk_eval (fun _ => true) j2).2.2.2.2.1]
    · refine hcol_of_mixed _ _ ⟨fun _ => false, ?_⟩
      simp [(hmk_eval (fun _ => false) j1).2.2.2.2.2.2.2, (hmk_eval (fun _ => false) j2).2.2.2.2.1]

lemma backward_dir (k : ℕ) (hk : 2 ≤ k) (a b : Fin (k + 1)) (hab : a ≠ b)
    (K : ℕ) (hK : 0 < K) (hKlb : 2 ^ (k - 2) ≤ K) :
    ∃ B : Fin K → W k → ℕ,
      (∀ i, profileV (B i) = Mfun a b) ∧
      (∀ (j : Fin (k + 1)) (x : W k), (j, false) ∉ x → (j, true) ∉ x →
        let y := insert (j, false) (insert (j, true) x)
        (∀ i, B i x ≤ B i y) ∨ (∀ i, B i y ≤ B i x)) ∧
      (∀ lost : W k → ℕ, (∑ x : W k, lost x) < K * 2 ^ (k - 1) →
        keepsV k (Finset.univ.filter (fun x => lost x < ∑ i : Fin K, B i x))) := by
  let H := 2 ^ (k - 1)
  have hHpos : 0 < H := Nat.two_pow_pos (k - 1)
  have hH2 : 2 ≤ H := by
    have : 2 ^ 1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa [H] using this
  have h2H : 2 ^ k = 2 * H := by
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this]; rw [pow_succ']
  have hH_half : H = 2 * 2 ^ (k - 2) := by
    have : k - 1 = (k - 2) + 1 := by omega
    dsimp [H]; conv_lhs => rw [this]; rw [pow_succ']
  let t : ℕ := (2 * K) / H
  let s : ℕ := (2 * K) % H
  have hts_eq : H * t + s = 2 * K := Nat.div_add_mod (2 * K) H
  have htK : t ≤ K := by
    have h1 : 2 * t ≤ H * t := Nat.mul_le_mul_right t hH2
    omega
  have hsK : s ≤ K := by
    by_cases hKH : H ≤ K
    · have h1 : s < H := Nat.mod_lt (2 * K) hHpos
      omega
    · have h2KH : H ≤ 2 * K := by omega
      have ht1 : 1 ≤ t := by
        dsimp [t]; exact Nat.div_pos h2KH hHpos
      have hHt : H ≤ H * t := Nat.le_mul_of_pos_right H ht1
      omega
  have hdist := special_distinct hk hab

  let B : Fin K → W k → ℕ := fun i x =>
    let z := normV x
    let U := bothV x
    if z = ∅ then
      if i.val < t then (if b ∉ U then 1 else 0) else (if a ∉ U then 1 else 0)
    else if z = tagV {a, b} then
      if i.val < s then (if U = ∅ ∨ U = {a} then 1 else 0)
      else (if U = ∅ ∨ U = {b} then 1 else 0)
    else if z = tagV {a} then H - 2
    else if z = tagV {b} then 1
    else if isMixed z then H
    else 0
  have hB_fiber : ∀ (i : Fin K) (z : W k) (U : Finset (Fin (k + 1))), isRed z → U ⊆ freeV z →
      fiberFn (B i) z U =
        if z = ∅ then
          if i.val < t then (if b ∉ U then 1 else 0) else (if a ∉ U then 1 else 0)
        else if z = tagV {a, b} then
          if i.val < s then (if U = ∅ ∨ U = {a} then 1 else 0)
          else (if U = ∅ ∨ U = {b} then 1 else 0)
        else if z = tagV {a} then H - 2
        else if z = tagV {b} then 1
        else if isMixed z then H
        else 0 := by
    intro i z U hz hU
    simp only [fiberFn, if_pos hU, B, normV_mkW z U hz hU, bothV_mkW z U hz hU]

  have hprof : ∀ i : Fin K, profileV (B i) = Mfun a b := by
    intro i; funext z
    by_cases hzRed : isRed z
    · rw [← fiberFn_sum (B i) z hzRed]
      by_cases h0 : z = ∅
      · subst h0
        simp only [Mfun, if_pos rfl, hdist.1, hdist.2.1, hdist.2.2.1, hdist.2.2.2.2.2.2.1,
          if_false, Nat.add_zero]
        have hsum_c : ∀ c : Fin (k + 1),
            ∑ U : Finset (Fin (k + 1)), (if c ∉ U then (1 : ℕ) else 0) = 2 ^ k := by
          intro c
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          have heq : (Finset.univ.filter (fun U : Finset (Fin (k + 1)) => c ∉ U)) =
              ((Finset.univ : Finset (Fin (k + 1))).erase c).powerset := by
            ext U; simp [Finset.subset_iff]
          rw [heq, Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ c),
            Finset.card_univ, Fintype.card_fin]
          simp
        by_cases hit : i.val < t
        · trans (∑ U : Finset (Fin (k + 1)), if b ∉ U then (1 : ℕ) else 0)
          · refine Finset.sum_congr rfl fun U _ => ?_
            rw [hB_fiber i ∅ U isRed_empty (by rw [freeV_empty]; exact Finset.subset_univ U)]
            simp [hit]
          · exact hsum_c b
        · trans (∑ U : Finset (Fin (k + 1)), if a ∉ U then (1 : ℕ) else 0)
          · refine Finset.sum_congr rfl fun U _ => ?_
            rw [hB_fiber i ∅ U isRed_empty (by rw [freeV_empty]; exact Finset.subset_univ U)]
            simp [hit]
          · exact hsum_c a
      · by_cases hab' : z = tagV {a, b}
        · subst hab'
          simp only [Mfun, hdist.1.symm, if_pos rfl, hdist.2.2.2.1, hdist.2.2.2.2.1,
            hdist.2.2.2.2.2.2.2.1, if_false, Nat.zero_add, Nat.add_zero]
          have hpair_sum : ∀ c : Fin (k + 1), c ∈ ({a, b} : Finset (Fin (k + 1))) →
              ∑ U : Finset (Fin (k + 1)),
                (if U ⊆ ({a, b} : Finset (Fin (k + 1))) then (if U = ∅ ∨ U = {c} then (1 : ℕ) else 0) else 0) = 2 := by
            intro c hc
            have h1 : ∀ U : Finset (Fin (k + 1)),
                (if U ⊆ ({a, b} : Finset (Fin (k + 1))) then (if U = ∅ ∨ U = {c} then (1 : ℕ) else 0) else 0) =
                (if U ∈ ({∅, {c}} : Finset (Finset (Fin (k + 1)))) then 1 else 0) := by
              intro U
              simp only [Finset.mem_insert, Finset.mem_singleton]
              by_cases hU : U = ∅ ∨ U = {c}
              · rcases hU with rfl | rfl
                · simp
                · simp [Finset.singleton_subset_iff.mpr hc]
              · simp [hU]
            simp only [h1, ← Finset.sum_filter]
            have hfilt : (Finset.univ.filter (fun U => U ∈ ({∅, {c}} : Finset (Finset (Fin (k + 1)))))) = {∅, {c}} := by
              ext U; simp
            rw [hfilt, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_pair]
            exact (Finset.singleton_ne_empty c).symm
          by_cases his : i.val < s
          · trans (∑ U : Finset (Fin (k + 1)),
              if U ⊆ ({a, b} : Finset (Fin (k + 1))) then (if U = ∅ ∨ U = {a} then 1 else 0) else 0)
            · refine Finset.sum_congr rfl fun U _ => ?_
              by_cases hU : U ⊆ freeV (tagV ({a, b} : Finset (Fin (k + 1))))
              · rw [hB_fiber i _ U (isRed_tagV _) hU]
                rw [freeV_tagV] at hU
                simp [h0, his, hU]
              · rw [fiberFn_supp _ _ U hU]
                rw [freeV_tagV] at hU
                simp [hU]
            · exact hpair_sum a (by simp)
          · trans (∑ U : Finset (Fin (k + 1)),
              if U ⊆ ({a, b} : Finset (Fin (k + 1))) then (if U = ∅ ∨ U = {b} then 1 else 0) else 0)
            · refine Finset.sum_congr rfl fun U _ => ?_
              by_cases hU : U ⊆ freeV (tagV ({a, b} : Finset (Fin (k + 1))))
              · rw [hB_fiber i _ U (isRed_tagV _) hU]
                rw [freeV_tagV] at hU
                simp [h0, his, hU]
              · rw [fiberFn_supp _ _ U hU]
                rw [freeV_tagV] at hU
                simp [hU]
            · exact hpair_sum b (by simp)
        · by_cases ha' : z = tagV {a}
          · subst ha'
            simp only [Mfun, hdist.2.1.symm, hdist.2.2.2.1.symm, if_pos rfl, hdist.2.2.2.2.2.1,
              hdist.2.2.2.2.2.2.2.2.1, if_false, Nat.zero_add, Nat.add_zero]
            have h1 : ∀ U : Finset (Fin (k + 1)),
                fiberFn (B i) (tagV {a}) U = if U ∈ ({∅, {a}} : Finset (Finset (Fin (k + 1)))) then H - 2 else 0 := by
              intro U
              by_cases hU : U ⊆ freeV (tagV ({a} : Finset (Fin (k + 1))))
              · rw [hB_fiber i _ U (isRed_tagV _) hU]
                rw [freeV_tagV, Finset.subset_singleton_iff] at hU
                rcases hU with rfl | rfl <;> simp [h0, hab']
              · rw [fiberFn_supp _ _ U hU]
                rw [freeV_tagV, Finset.subset_singleton_iff] at hU
                simp only [Finset.mem_insert, Finset.mem_singleton, if_neg hU]
            simp only [h1, ← Finset.sum_filter]
            have hfilt : (Finset.univ.filter (fun U => U ∈ ({∅, {a}} : Finset (Finset (Fin (k + 1)))))) = {∅, {a}} := by
              ext U; simp
            rw [hfilt, Finset.sum_const, smul_eq_mul, Finset.card_pair (Finset.singleton_ne_empty a).symm]
            simp [H]
          · by_cases hb' : z = tagV {b}
            · subst hb'
              simp only [Mfun, hdist.2.2.1.symm, hdist.2.2.2.2.1.symm, hdist.2.2.2.2.2.1.symm,
                if_pos rfl, hdist.2.2.2.2.2.2.2.2.2, if_false, Nat.zero_add, Nat.add_zero]
              have h1 : ∀ U : Finset (Fin (k + 1)),
                  fiberFn (B i) (tagV {b}) U = if U ∈ ({∅, {b}} : Finset (Finset (Fin (k + 1)))) then 1 else 0 := by
                intro U
                by_cases hU : U ⊆ freeV (tagV ({b} : Finset (Fin (k + 1))))
                · rw [hB_fiber i _ U (isRed_tagV _) hU]
                  rw [freeV_tagV, Finset.subset_singleton_iff] at hU
                  rcases hU with rfl | rfl <;> simp [h0, hab', ha']
                · rw [fiberFn_supp _ _ U hU]
                  rw [freeV_tagV, Finset.subset_singleton_iff] at hU
                  simp only [Finset.mem_insert, Finset.mem_singleton, if_neg hU]
              simp only [h1, ← Finset.sum_filter]
              have hfilt : (Finset.univ.filter (fun U => U ∈ ({∅, {b}} : Finset (Finset (Fin (k + 1)))))) = {∅, {b}} := by
                ext U; simp
              rw [hfilt, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_pair (Finset.singleton_ne_empty b).symm]
              simp
            · by_cases hm : isMixed z
              · simp only [Mfun, h0, hab', ha', hb', hm, if_true, if_false, Nat.zero_add]
                have h1 : ∀ U : Finset (Fin (k + 1)), fiberFn (B i) z U = if U = ∅ then H else 0 := by
                  intro U
                  by_cases hU : U ⊆ freeV z
                  · rw [hB_fiber i z U hzRed hU]
                    rw [freeV_of_isMixed hm, Finset.subset_empty] at hU
                    subst hU; simp [h0, hab', ha', hb', hm]
                  · rw [fiberFn_supp _ _ U hU]
                    rw [freeV_of_isMixed hm, Finset.subset_empty] at hU
                    simp only [if_neg hU]
                simp [h1, H]
              · simp only [Mfun, h0, hab', ha', hb', hm, if_false, Nat.add_zero]
                refine Finset.sum_eq_zero fun U _ => ?_
                by_cases hU : U ⊆ freeV z
                · rw [hB_fiber i z U hzRed hU]; simp [h0, hab', ha', hb', hm]
                · exact fiberFn_supp _ _ U hU
    ·
      have h0 : z ≠ ∅ := fun h => hzRed (h ▸ isRed_empty)
      have hab' : z ≠ tagV {a, b} := fun h => hzRed (h ▸ isRed_tagV _)
      have ha' : z ≠ tagV {a} := fun h => hzRed (h ▸ isRed_tagV _)
      have hb' : z ≠ tagV {b} := fun h => hzRed (h ▸ isRed_tagV _)
      have hm : ¬ isMixed z := fun h => hzRed (isRed_of_isMixed h)
      simp only [Mfun, h0, hab', ha', hb', hm, if_false, Nat.add_zero]
      dsimp [profileV]
      refine Finset.sum_eq_zero fun x hx => ?_
      exfalso; apply hzRed
      rw [← (Finset.mem_filter.mp hx).2]
      exact normV_isRed x

  have hmono : ∀ (j : Fin (k + 1)) (x : W k), (j, false) ∉ x → (j, true) ∉ x →
      let y := insert (j, false) (insert (j, true) x)
      (∀ i, B i x ≤ B i y) ∨ (∀ i, B i y ≤ B i x) := by
    intro j x hxf hxt
    right
    intro i
    let y := insert (j, false) (insert (j, true) x)
    have hnorm : normV y = normV x := normV_insert_pair x j hxf hxt
    have hboth : bothV y = insert j (bothV x) := by
      ext j'
      simp only [bothV, y, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Prod.mk.injEq]
      by_cases h1 : j' = j
      · subst h1; simp
      · simp [h1]
    have hjnot : j ∉ bothV x := by simp [bothV, hxf]
    dsimp only [B]
    rw [hnorm, hboth]
    by_cases h0 : normV x = ∅
    · simp only [if_pos h0]
      by_cases hit : i.val < t
      · simp only [if_pos hit]
        by_cases hbi1 : b ∉ insert j (bothV x)
        · have hbi2 : b ∉ bothV x := fun hm => hbi1 (Finset.mem_insert_of_mem hm)
          simp [hbi1, hbi2]
        · rw [if_neg hbi1]; exact Nat.zero_le _
      · simp only [if_neg hit]
        by_cases hai1 : a ∉ insert j (bothV x)
        · have hai2 : a ∉ bothV x := fun hm => hai1 (Finset.mem_insert_of_mem hm)
          simp [hai1, hai2]
        · rw [if_neg hai1]; exact Nat.zero_le _
    · simp only [if_neg h0]
      by_cases h1 : normV x = tagV {a, b}
      · simp only [if_pos h1]
        by_cases his : i.val < s
        · simp only [if_pos his]
          by_cases hu1 : insert j (bothV x) = ∅ ∨ insert j (bothV x) = {a}
          · rcases hu1 with hem | hsing
            · exact absurd hem (Finset.insert_ne_empty j _)
            · have hsub : bothV x ⊆ {a} := fun u hu => by rw [← hsing]; exact Finset.mem_insert_of_mem hu
              have hj_eq : j = a := Finset.mem_singleton.mp (hsing ▸ Finset.mem_insert_self j _)
              subst hj_eq
              have hb0 : bothV x = ∅ := by
                ext u; simp only [Finset.notMem_empty, iff_false]
                intro hu; have : u = j := Finset.mem_singleton.mp (hsub hu); subst this; exact hjnot hu
              simp [hsing, hb0]
          · rw [if_neg hu1]; exact Nat.zero_le _
        · simp only [if_neg his]
          by_cases hu1 : insert j (bothV x) = ∅ ∨ insert j (bothV x) = {b}
          · rcases hu1 with hem | hsing
            · exact absurd hem (Finset.insert_ne_empty j _)
            · have hsub : bothV x ⊆ {b} := fun u hu => by rw [← hsing]; exact Finset.mem_insert_of_mem hu
              have hj_eq : j = b := Finset.mem_singleton.mp (hsing ▸ Finset.mem_insert_self j _)
              subst hj_eq
              have hb0 : bothV x = ∅ := by
                ext u; simp only [Finset.notMem_empty, iff_false]
                intro hu; have : u = j := Finset.mem_singleton.mp (hsub hu); subst this; exact hjnot hu
              simp [hsing, hb0]
          · rw [if_neg hu1]; exact Nat.zero_le _
      · simp only [if_neg h1]
        exact le_rfl

  refine ⟨B, hprof, hmono, ?_⟩
  let w : W k → ℕ := fun x => ∑ i : Fin K, B i x
  rw [keeps_criterion k w (K * H) (Nat.mul_pos hK hHpos)]

  have hpf_sum : ∀ j : Fin (k + 1), pairFlip w j = ∑ i : Fin K, pairFlip (B i) j := by
    intro j; dsimp [pairFlip, w]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact min_sum_eq_sum_min (fun i => B i x) (fun i => B i (insert (j, false) (insert (j, true) x)))
      (hmono j x hx.1 hx.2)
  have hflip_empty : ∀ (i : Fin K) (j : Fin (k + 1)),
      flipN (fiberFn (B i) ∅) j =
        if i.val < t then (if j = b then 0 else H) else (if j = a then 0 else H) := by
    intro i j
    have hcube : ∀ c : Fin (k + 1),
        flipN (fun U : Finset (Fin (k + 1)) => if c ∉ U then (1 : ℕ) else 0) j =
          if j = c then 0 else H := by
      intro c
      dsimp [flipN]
      by_cases hjc : j = c
      · subst hjc
        rw [if_pos rfl]
        refine Finset.sum_eq_zero fun U _ => ?_
        simp
      · rw [if_neg hjc]
        have hterm : ∀ U : Finset (Fin (k + 1)),
            min (if c ∉ U then (1 : ℕ) else 0) (if c ∉ insert j U then 1 else 0) =
            if c ∉ U then 1 else 0 := fun U => by
          by_cases hc : c ∈ U <;> simp [hc, Ne.symm hjc]
        trans ((Finset.univ.filter (fun U : Finset (Fin (k + 1)) => j ∉ U)).sum (fun U => if c ∉ U then (1 : ℕ) else 0))
        · refine Finset.sum_congr rfl fun U _ => hterm U
        · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          have heq : ((Finset.univ.filter (fun U : Finset (Fin (k + 1)) => j ∉ U)).filter (fun U => c ∉ U)) =
              (((Finset.univ : Finset (Fin (k + 1))).erase j).erase c).powerset := by
            ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
              Finset.subset_iff, Finset.mem_erase]
            constructor
            · rintro ⟨hj, hc⟩ u hu
              exact ⟨fun h1 => hc (h1 ▸ hu), fun h2 => hj (h2 ▸ hu), trivial⟩
            · intro h; exact ⟨fun hj => (h hj).2.1 rfl, fun hc => (h hc).1 rfl⟩
          rw [heq, Finset.card_powerset,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hjc, Finset.mem_univ c⟩),
            Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
          have hsub : k + 1 - 1 - 1 = k - 1 := by omega
          simp [H, hsub]
    have hfn : fiberFn (B i) ∅ =
        fun U => if i.val < t then (if b ∉ U then 1 else 0) else (if a ∉ U then 1 else 0) := by
      funext U; rw [hB_fiber i ∅ U isRed_empty (by rw [freeV_empty]; exact Finset.subset_univ U)]; simp
    rw [hfn]
    by_cases hit : i.val < t
    · simp only [if_pos hit]; exact hcube b
    · simp only [if_neg hit]; exact hcube a
  have hflip_ab : ∀ (i : Fin K) (j : Fin (k + 1)),
      flipN (fiberFn (B i) (tagV {a, b})) j =
        if i.val < s then (if j = a then 1 else 0) else (if j = b then 1 else 0) := by
    intro i j
    have hedge : ∀ c : Fin (k + 1), c ∈ ({a, b} : Finset (Fin (k + 1))) →
        flipN (fun U : Finset (Fin (k + 1)) =>
          if U ⊆ ({a, b} : Finset (Fin (k + 1))) then (if U = ∅ ∨ U = {c} then 1 else 0) else 0) j =
        if j = c then 1 else 0 := by
      intro c hc
      dsimp [flipN]
      by_cases hjc : j = c
      · subst hjc
        rw [if_pos rfl, Finset.sum_eq_single (∅ : Finset (Fin (k + 1)))]
        · simp [Finset.singleton_subset_iff.mpr hc]
        · intro U hU hne
          have hjnot : j ∉ U := (Finset.mem_filter.mp hU).2
          have hne2 : U ≠ {j} := fun h => hjnot (h ▸ Finset.mem_singleton_self j)
          simp [hne, hne2]
        · intro h; exfalso; exact h (by simp)
      · rw [if_neg hjc]
        refine Finset.sum_eq_zero fun U hU => ?_
        have hjnot : j ∉ U := (Finset.mem_filter.mp hU).2
        have hins1 : insert j U ≠ ∅ := Finset.insert_ne_empty j U
        have hins2 : insert j U ≠ {c} := fun h => hjc (Finset.mem_singleton.mp (h ▸ Finset.mem_insert_self j U))
        simp [hins1, hins2]
    have hfn : fiberFn (B i) (tagV {a, b}) =
        fun U => if U ⊆ ({a, b} : Finset (Fin (k + 1))) then
          (if i.val < s then (if U = ∅ ∨ U = {a} then 1 else 0) else (if U = ∅ ∨ U = {b} then 1 else 0)) else 0 := by
      funext U
      by_cases hU : U ⊆ freeV (tagV ({a, b} : Finset (Fin (k + 1))))
      · rw [hB_fiber i _ U (isRed_tagV _) hU]; rw [freeV_tagV] at hU; simp [hdist.1.symm, hU]
      · rw [fiberFn_supp _ _ U hU]; rw [freeV_tagV] at hU; simp [hU]
    rw [hfn]
    by_cases his : i.val < s
    · simp only [if_pos his]; exact hedge a (by simp)
    · simp only [if_neg his]; exact hedge b (by simp)
  have hflip_a : ∀ (i : Fin K) (j : Fin (k + 1)),
      flipN (fiberFn (B i) (tagV {a})) j = if j = a then H - 2 else 0 := by
    intro i j
    by_cases hja : j = a
    · subst hja; rw [if_pos rfl]; dsimp [flipN]
      rw [Finset.sum_eq_single (∅ : Finset (Fin (k + 1)))]
      · change min (fiberFn (B i) (tagV {j}) ∅) (fiberFn (B i) (tagV {j}) {j}) = H - 2
        rw [hB_fiber i _ ∅ (isRed_tagV _) (Finset.empty_subset _),
            hB_fiber i _ {j} (isRed_tagV _) (by rw [freeV_tagV])]
        simp [hdist.2.1.symm, hdist.2.2.2.1.symm]
      · intro U hU hne
        have hns : ¬ U ⊆ freeV (tagV ({j} : Finset (Fin (k + 1)))) := by
          rw [freeV_tagV, Finset.subset_singleton_iff]
          rintro (rfl | rfl)
          · exact hne rfl
          · exact (Finset.mem_filter.mp hU).2 (Finset.mem_singleton_self j)
        rw [fiberFn_supp _ _ U hns]; simp
      · intro h; exfalso; exact h (by simp)
    · rw [if_neg hja]
      exact flipN_eq_zero_of_not_mem _ (freeV (tagV {a})) (fiberFn_supp _ _) j (by rw [freeV_tagV]; simp [hja])
  have hflip_b : ∀ (i : Fin K) (j : Fin (k + 1)),
      flipN (fiberFn (B i) (tagV {b})) j = if j = b then 1 else 0 := by
    intro i j
    by_cases hjb : j = b
    · subst hjb; rw [if_pos rfl]; dsimp [flipN]
      rw [Finset.sum_eq_single (∅ : Finset (Fin (k + 1)))]
      · change min (fiberFn (B i) (tagV {j}) ∅) (fiberFn (B i) (tagV {j}) {j}) = 1
        rw [hB_fiber i _ ∅ (isRed_tagV _) (Finset.empty_subset _),
            hB_fiber i _ {j} (isRed_tagV _) (by rw [freeV_tagV])]
        simp [hdist.2.2.1.symm, hdist.2.2.2.2.1.symm, hdist.2.2.2.2.2.1.symm]
      · intro U hU hne
        have hns : ¬ U ⊆ freeV (tagV ({j} : Finset (Fin (k + 1)))) := by
          rw [freeV_tagV, Finset.subset_singleton_iff]
          rintro (rfl | rfl)
          · exact hne rfl
          · exact (Finset.mem_filter.mp hU).2 (Finset.mem_singleton_self j)
        rw [fiberFn_supp _ _ U hns]; simp
      · intro h; exfalso; exact h (by simp)
    · rw [if_neg hjb]
      exact flipN_eq_zero_of_not_mem _ (freeV (tagV {b})) (fiberFn_supp _ _) j (by rw [freeV_tagV]; simp [hjb])
  have hpf_i : ∀ (i : Fin K) (j : Fin (k + 1)),
      pairFlip (B i) j =
        flipN (fiberFn (B i) ∅) j +
        flipN (fiberFn (B i) (tagV {a, b})) j +
        flipN (fiberFn (B i) (tagV {a})) j +
        flipN (fiberFn (B i) (tagV {b})) j := by
    intro i j
    rw [pairFlip_eq_sum_fibers]
    let S4 : Finset (W k) := {∅, tagV {a, b}, tagV {a}, tagV {b}}
    have hsub : S4 ⊆ Finset.univ.filter (fun z : W k => isRed z) := by
      intro z hz; simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hz with rfl | rfl | rfl | rfl
      · exact isRed_empty
      · exact isRed_tagV _
      · exact isRed_tagV _
      · exact isRed_tagV _
    have hsum_eq : ∑ z ∈ Finset.univ.filter (fun z : W k => isRed z), flipN (fiberFn (B i) z) j =
        ∑ z ∈ S4, flipN (fiberFn (B i) z) j := by
      symm
      refine Finset.sum_subset hsub fun z hz hnot => ?_
      have hzRed : isRed z := (Finset.mem_filter.mp hz).2
      simp only [S4, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      by_cases hm : isMixed z
      · exact flipN_eq_zero_of_not_mem _ (freeV z) (fiberFn_supp _ _) j (by rw [freeV_of_isMixed hm]; simp)
      · have h0 : profileV (B i) z = 0 := by
          rw [hprof i]; simp [Mfun, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2, hm]
        have hf0 : ∀ U, fiberFn (B i) z U = 0 := fun U =>
          Finset.sum_eq_zero_iff.mp (by rw [fiberFn_sum _ z hzRed, h0]) U (Finset.mem_univ U)
        simp [flipN, hf0]
    rw [hsum_eq]; simp only [S4]
    rw [Finset.sum_insert (by simp [hdist.1, hdist.2.1, hdist.2.2.1])]
    rw [Finset.sum_insert (by simp [hdist.2.2.2.1, hdist.2.2.2.2.1])]
    rw [Finset.sum_insert (by simp [hdist.2.2.2.2.2.1])]
    rw [Finset.sum_singleton]; omega
  have hcnt_lt : ∀ m ≤ K, ((Finset.univ : Finset (Fin K)).filter (fun i => i.val < m)).card = m := by
    intro m hm
    have hbij : ((Finset.univ : Finset (Fin K)).filter (fun i => i.val < m)).card = (Finset.range m).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i1 _ i2 _ h; exact Fin.ext h
      · intro n hn
        have hnm := Finset.mem_range.mp hn
        exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnm⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hpairs : ∀ j : Fin (k + 1), K * H ≤ pairFlip w j := by
    intro j
    rw [hpf_sum]
    simp only [hpf_i, hflip_empty, hflip_ab, hflip_a, hflip_b]
    by_cases hja : j = a
    · subst hja
      simp only [↓reduceIte, hab, Nat.add_zero]
      have h1 : ∑ i : Fin K, ((if i.val < t then H else 0) + (if i.val < s then 1 else 0) + (H - 2)) =
          t * H + s + K * (H - 2) := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
          Finset.card_univ, Fintype.card_fin, hcnt_lt t htK, hcnt_lt s hsK, mul_one]
      rw [h1]
      have hKH : K * (H - 2) + 2 * K = K * H := by
        have := (Nat.mul_add K (H - 2) 2).symm
        rw [Nat.sub_add_cancel hH2] at this; linarith
      have : t * H = H * t := mul_comm t H
      omega
    · by_cases hjb : j = b
      · subst hjb
        simp only [↓reduceIte, hab.symm, Nat.add_zero]
        have h1 : ∑ i : Fin K, ((if i.val < t then 0 else H) + (if i.val < s then 0 else 1) + 1) =
            (K - t) * H + (K - s) + K := by
          have hnot_lt : ∀ m ≤ K, ((Finset.univ : Finset (Fin K)).filter (fun i => ¬ i.val < m)).card = K - m := by
            intro m hm
            have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K))) (p := fun i => i.val < m)
            rw [Finset.card_univ, Fintype.card_fin, hcnt_lt m hm] at htot
            omega
          simp only [Finset.sum_add_distrib]
          have hs1 : ∑ i : Fin K, (if i.val < t then 0 else H) = (K - t) * H := by
            trans (∑ i : Fin K, if ¬ i.val < t then H else 0)
            · refine Finset.sum_congr rfl fun i _ => by by_cases h : i.val < t <;> simp [h]
            · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hnot_lt t htK]
          have hs2 : ∑ i : Fin K, (if i.val < s then 0 else 1) = K - s := by
            trans (∑ i : Fin K, if ¬ i.val < s then 1 else 0)
            · refine Finset.sum_congr rfl fun i _ => by by_cases h : i.val < s <;> simp [h]
            · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, hnot_lt s hsK]
          have hs3 : ∑ _i : Fin K, (1 : ℕ) = K := by simp
          rw [hs1, hs2, hs3]
        rw [h1]
        have hKH1 : (K - t) * H + t * H = K * H := by
          rw [← Nat.add_mul, Nat.sub_add_cancel htK]
        have : t * H = H * t := mul_comm t H
        omega
      · simp only [if_neg hja, if_neg hjb, ite_self, Nat.add_zero]
        have : ∑ _i : Fin K, H = K * H := by simp
        rw [this]

  have hw_mixed : ∀ z : W k, isMixed z → w z = K * H := by
    intro z hm
    have hzRed := isRed_of_isMixed hm
    have hnorm : normV z = z := by
      ext ⟨j, b'⟩
      simp only [normV, Finset.mem_filter]
      exact ⟨And.left, fun h => ⟨h, hzRed j⟩⟩
    have h0 : z ≠ ∅ := fun h => hdist.2.2.2.2.2.2.1 (h ▸ hm)
    have hab' : z ≠ tagV {a, b} := fun h => hdist.2.2.2.2.2.2.2.1 (h ▸ hm)
    have ha' : z ≠ tagV {a} := fun h => hdist.2.2.2.2.2.2.2.2.1 (h ▸ hm)
    have hb' : z ≠ tagV {b} := fun h => hdist.2.2.2.2.2.2.2.2.2 (h ▸ hm)
    dsimp [w]
    trans (∑ _i : Fin K, H)
    · refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [B]; rw [hnorm]; simp [h0, hab', ha', hb', hm]
    · simp
  have hcol_of_mixed : ∀ (f g : W k → Bool),
      (∃ φ : Fin (k + 1) → Bool, f (Finset.univ.filter (fun v : V k => v.2 = φ v.1)) ≠
        g (Finset.univ.filter (fun v : V k => v.2 = φ v.1))) →
      K * H ≤ (Finset.univ.filter (fun x => f x ≠ g x)).sum w := by
    rintro f g ⟨φ, hne⟩
    let z := Finset.univ.filter (fun v : V k => v.2 = φ v.1)
    have hmemz : z ∈ Finset.univ.filter (fun x => f x ≠ g x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ z, hne⟩
    have hle := Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hmemz
    rw [hw_mixed z (mkMixed_isMixed φ)] at hle
    exact hle
  have hcol_of_00 : ∀ (f g : W k → Bool) (j : Fin (k + 1)),
      (∀ x : W k, (j, false) ∉ x → (j, true) ∉ x → f x ≠ g x) →
      K * H ≤ (Finset.univ.filter (fun x => f x ≠ g x)).sum w := by
    intro f g j h
    refine le_trans (hpairs j) (le_trans (pairFlip_le_zero_zero w j) ?_)
    refine Finset.sum_le_sum_of_subset fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact h x hx.1 hx.2
  have hcol_of_11 : ∀ (f g : W k → Bool) (j : Fin (k + 1)),
      (∀ x : W k, (j, false) ∈ x → (j, true) ∈ x → f x ≠ g x) →
      K * H ≤ (Finset.univ.filter (fun x => f x ≠ g x)).sum w := by
    intro f g j h
    refine le_trans (hpairs j) (le_trans (pairFlip_le_one_one w j) ?_)
    refine Finset.sum_le_sum_of_subset fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact h x hx.1 hx.2
  have hcol_zz : ∀ j j' : Fin (k + 1), j ≠ j' →
      K * H ≤ (Finset.univ.filter (fun x : W k =>
        (negV (j, false) x && negV (j, true) x) ≠ (negV (j', false) x && negV (j', true) x))).sum w := by
    intro j j' hjj
    let S := (Finset.univ : Finset (Finset (Fin (k + 1)))).filter
      (fun U => decide (j ∈ U) ≠ decide (j' ∈ U))
    have hsub : S.image (mkW ∅) ⊆ Finset.univ.filter (fun x : W k =>
        (negV (j, false) x && negV (j, true) x) ≠ (negV (j', false) x && negV (j', true) x)) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨U, hU, rfl⟩
      have hne := (Finset.mem_filter.mp hU).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hm1 : ∀ u : Fin (k + 1), (negV (u, false) (mkW ∅ U) && negV (u, true) (mkW ∅ U)) = decide (u ∉ U) := by
        intro u; by_cases hu : u ∈ U <;> simp [negV, bitV, mkW, hu]
      rw [hm1 j, hm1 j']
      by_cases h1 : j ∈ U <;> by_cases h2 : j' ∈ U <;> simp [h1, h2] at hne ⊢
    have hinj : Set.InjOn (mkW (k := k) ∅) S := by
      intro U1 _ U2 _ heq
      have h1 := congrArg bothV heq
      rw [bothV_mkW ∅ U1 isRed_empty (by rw [freeV_empty]; exact Finset.subset_univ _),
          bothV_mkW ∅ U2 isRed_empty (by rw [freeV_empty]; exact Finset.subset_univ _)] at h1
      exact h1
    refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
    rw [Finset.sum_image hinj]
    change K * H ≤ ∑ U ∈ S, ∑ i : Fin K, B i (mkW ∅ U)
    rw [Finset.sum_comm]
    calc K * H = ∑ _i : Fin K, H := by simp
      _ ≤ ∑ i : Fin K, ∑ U ∈ S, B i (mkW ∅ U) := by
          refine Finset.sum_le_sum fun i _ => ?_
          let ci : Fin (k + 1) := if i.val < t then b else a
          have hBi : ∀ U : Finset (Fin (k + 1)), B i (mkW ∅ U) = if ci ∉ U then 1 else 0 := by
            intro U
            have h1 := hB_fiber i ∅ U isRed_empty (by rw [freeV_empty]; exact Finset.subset_univ _)
            simp only [fiberFn, freeV_empty, Finset.subset_univ, if_pos, if_true] at h1
            by_cases hit : i.val < t
            · simp only [ci, if_pos hit] at h1 ⊢; exact h1
            · simp only [ci, if_neg hit] at h1 ⊢; exact h1
          simp only [hBi, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          have hfilt : S.filter (fun U => ci ∉ U) =
              Finset.univ.filter (fun U => ci ∉ U ∧ decide (j ∈ U) ≠ decide (j' ∈ U)) := by
            ext U; simp [S]; tauto
          rw [hfilt, flip_involution_card ci j j' hjj]
  have hcol_all := backward_col_all w hpairs hw_mixed hcol_zz
  exact ⟨hpairs, fun f hf g hg hne => hcol_all f hf g (Finset.mem_union_left _ hg) hne,
    fun f hf g hg => hcol_all f hf g (Finset.mem_union_right _ hg) (needV_disjoint_rawV hf hg)⟩

lemma main_proof (k : ℕ) (hk : 2 ≤ k) (a b : Fin (k + 1)) (hab : a ≠ b) (K : ℕ) (hK : 0 < K) :
    (∃ B : Fin K → W k → ℕ, (∀ i, profileV (B i) = Mfun a b) ∧
      (∀ (j : Fin (k + 1)) (x : W k), (j, false) ∉ x → (j, true) ∉ x →
        let y := insert (j, false) (insert (j, true) x)
        (∀ i, B i x ≤ B i y) ∨ (∀ i, B i y ≤ B i x)) ∧
      ∀ lost : W k → ℕ, (∑ x : W k, lost x) < K * 2 ^ (k - 1) →
        keepsV k (Finset.univ.filter (fun x => lost x < ∑ i : Fin K, B i x))) ↔
    2 ^ (k - 2) ≤ K := by
  constructor
  · rintro ⟨B, hprof, hmono, hkeeps⟩
    have hHpos : 0 < 2 ^ (k - 1) := Nat.two_pow_pos (k - 1)
    have hcrit := (keeps_criterion k (fun x => ∑ i : Fin K, B i x) (K * 2 ^ (k - 1))
      (Nat.mul_pos hK hHpos)).mp hkeeps
    exact forward_dir k hk a b hab K hK B hprof hmono hcrit.1
  · exact backward_dir k hk a b hab K hK

end L59386_backward

end PEqualNP.Outside.L_meta_59386_aux

theorem PEqualNP.Outside.L_meta_59386 : (∀ k : Nat, 2 ≤ k → ∀ a b : Fin (k+1), a ≠ b →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let V := Fin (k+1) × Bool
  let W := Finset V
  let H := 2^(k-1)
  let bit := fun (v : V) (x : W) => decide (v ∈ x)
  let neg := fun (v : V) (x : W) => !(bit v x)
  let same := fun (j : Fin (k+1)) (x : W) => bit (j,false) x == bit (j,true) x
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪
    Finset.univ.image same ∪ Finset.univ.image (fun j x => !(same j x))
  let need := Finset.univ.image neg ∪
    Finset.univ.image (fun j x => neg (j,false) x && neg (j,true) x) ∪
    Finset.univ.image (fun j x => bit (j,false) x && neg (j,true) x) ∪
    Finset.univ.image (fun j x => neg (j,false) x && bit (j,true) x)
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ j, (j,false) ∈ S ∨ (j,true) ∈ S) ∧ 5*(k+1)-S.card ≤ p
  let norm := fun x : W => x.filter (fun v => ¬ ((v.1,false) ∈ x ∧ (v.1,true) ∈ x))
  let tag := fun T : Finset (Fin (k+1)) => Finset.univ.filter (fun v : V => v.1 ∉ T ∧ v.2 = false)
  let M := fun z : W =>
    (if z = ∅ then 2^k else 0) +
    (if z = tag {a,b} then 2 else 0) +
    (if z = tag {a} then 2*(H-2) else 0) +
    (if z = tag {b} then 2 else 0) +
    (if ∀ j : Fin (k+1), (j,false) ∈ z ↔ (j,true) ∉ z then H else 0)
  let profile := fun (w : W → Nat) (z : W) => (Finset.univ.filter (fun x => norm x = z)).sum w
  ∀ K : Nat, 0 < K →
    ((∃ B : Fin K → W → Nat, (∀ i, profile (B i) = M) ∧
      (∀ (j : Fin (k+1)) (x : W), (j,false) ∉ x → (j,true) ∉ x →
        let y := insert (j,false) (insert (j,true) x)
        (∀ i, B i x ≤ B i y) ∨ (∀ i, B i y ≤ B i x)) ∧
      ∀ lost : W → Nat, (∑ x, lost x) < K*H →
        keeps (Finset.univ.filter (fun x => lost x < ∑ i, B i x))) ↔ 2^(k-2) ≤ K)) := by
  intro k hk a b hab V W H bit neg same raw need keeps norm tag M profile K hK
  have h := PEqualNP.Outside.L_meta_59386_aux.main_proof k hk a b hab K hK
  have hnorm_eq : ∀ x : W, norm x = PEqualNP.Outside.L_meta_59386_aux.normV x := fun x => by
    ext v; simp [norm, PEqualNP.Outside.L_meta_59386_aux.normV]
  have htag_eq : ∀ T : Finset (Fin (k + 1)), tag T = PEqualNP.Outside.L_meta_59386_aux.tagV T := fun T => by
    ext v; simp [tag, PEqualNP.Outside.L_meta_59386_aux.tagV]
  have hprof_eq : ∀ (B : Fin K → W → ℕ) (i : Fin K),
      (profile (B i) = M) ↔ (PEqualNP.Outside.L_meta_59386_aux.profileV (B i) = PEqualNP.Outside.L_meta_59386_aux.Mfun a b) := by
    intro B i
    refine iff_of_eq (congrArg₂ Eq ?_ ?_)
    · funext z; dsimp [profile, PEqualNP.Outside.L_meta_59386_aux.profileV]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x; simp [hnorm_eq]
    · funext z; dsimp only [M, PEqualNP.Outside.L_meta_59386_aux.Mfun, PEqualNP.Outside.L_meta_59386_aux.isMixed, H]
      have hite : ∀ {p q : Prop} {dp : Decidable p} {dq : Decidable q} {x : ℕ},
          (p ↔ q) → @ite ℕ p dp x 0 = @ite ℕ q dq x 0 := by
        intro p q dp dq x hpq
        by_cases hp : p
        · have hq : q := hpq.mp hp; simp [hp, hq]
        · have hq : ¬ q := fun h => hp (hpq.mpr h); simp [hp, hq]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (hite Iff.rfl)
        (hite (iff_of_eq (congrArg (z = ·) (by ext v; simp [tag, PEqualNP.Outside.L_meta_59386_aux.tagV])))))
        (hite (iff_of_eq (congrArg (z = ·) (by ext v; simp [tag, PEqualNP.Outside.L_meta_59386_aux.tagV])))))
        (hite (iff_of_eq (congrArg (z = ·) (by ext v; simp [tag, PEqualNP.Outside.L_meta_59386_aux.tagV])))))
        (hite Iff.rfl)
  have hbit_eq : bit = PEqualNP.Outside.L_meta_59386_aux.bitV := by
    funext v x; by_cases hm : v ∈ x <;> simp [bit, PEqualNP.Outside.L_meta_59386_aux.bitV, hm]
  have hneg_eq : neg = PEqualNP.Outside.L_meta_59386_aux.negV := by
    funext v x; dsimp [neg, PEqualNP.Outside.L_meta_59386_aux.negV]; rw [hbit_eq]
  have hsame_eq : same = PEqualNP.Outside.L_meta_59386_aux.sameV := by
    funext j x; dsimp [same, PEqualNP.Outside.L_meta_59386_aux.sameV]; rw [hbit_eq]; cases PEqualNP.Outside.L_meta_59386_aux.bitV (j, false) x <;> cases PEqualNP.Outside.L_meta_59386_aux.bitV (j, true) x <;> simp
  have hraw_eq : raw = PEqualNP.Outside.L_meta_59386_aux.rawV k := by
    ext f; simp only [raw, PEqualNP.Outside.L_meta_59386_aux.rawV, Finset.mem_union, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, true_and, hbit_eq, hsame_eq]; exact Iff.rfl
  have hneed_eq : need = PEqualNP.Outside.L_meta_59386_aux.needV k := by
    ext f; simp only [need, PEqualNP.Outside.L_meta_59386_aux.needV, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, hbit_eq, hneg_eq]; exact Iff.rfl
  have hkeeps_eq : ∀ A : Finset W, keeps A ↔ PEqualNP.Outside.L_meta_59386_aux.keepsV k A := by
    intro A
    dsimp only [keeps, PEqualNP.Outside.L_meta_59386_aux.keepsV]
    refine forall_congr' fun S => forall_congr' fun p => ?_
    have hL : ∀ {U₁ U₂ : Finset (W → Bool)} {T₁ T₂ : Finset (W → Bool)}, U₁ = U₂ → T₁ = T₂ →
        ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
            PEqualNP.MetaComplexity.Monotone2 C ∧
            PEqualNP.MetaComplexity.NestedCover.ReadsBack U₁.toList.length C ∧
            C.output < U₁.toList.length + C.size ∧ C.size ≤ p ∧
            ∀ f ∈ T₁, ∃ j < U₁.toList.length + C.size,
              ∀ x ∈ A, (C.wires (U₁.toList.map (fun g => g x))).getD j false = f x) ↔
          (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
            PEqualNP.MetaComplexity.Monotone2 C ∧
            PEqualNP.MetaComplexity.NestedCover.ReadsBack U₂.toList.length C ∧
            C.output < U₂.toList.length + C.size ∧ C.size ≤ p ∧
            ∀ f ∈ T₂, ∃ j < U₂.toList.length + C.size,
              ∀ x ∈ A, (C.wires (U₂.toList.map (fun g => g x))).getD j false = f x)) := by
      rintro U₁ _ T₁ _ rfl rfl; exact Iff.rfl
    exact iff_congr (hL (by ext f; simp only [Finset.mem_union, Finset.mem_image, hraw_eq, hneg_eq]; exact Iff.rfl) hneed_eq) Iff.rfl
  refine Iff.trans ?_ h
  refine exists_congr fun B => and_congr (forall_congr' fun i => hprof_eq B i)
    (and_congr (forall_congr' fun j => forall_congr' fun x => imp_congr_right fun _ => imp_congr_right fun _ => ?_)
      (forall_congr' fun lost => imp_congr_right fun _ => ?_))
  · have hy : ∀ {y₁ y₂ : W}, y₁ = y₂ →
        (((∀ i, B i x ≤ B i y₁) ∨ (∀ i, B i y₁ ≤ B i x)) ↔
         ((∀ i, B i x ≤ B i y₂) ∨ (∀ i, B i y₂ ≤ B i x))) := by
      rintro y₁ _ rfl; exact Iff.rfl
    have hmem_ins : ∀ {dp : DecidableEq V} (a : V) (s : Finset V) (v : V),
        v ∈ @insert V (Finset V) (@Finset.instInsert V dp) a s ↔ v = a ∨ v ∈ s :=
      fun {dp} a s v => @Finset.mem_insert V dp s v a
    exact hy (by ext v; rw [hmem_ins, hmem_ins, hmem_ins, hmem_ins])
  · have hfilt : (Finset.univ.filter (fun x : W => lost x < ∑ i : Fin K, B i x)) =
        @Finset.filter (PEqualNP.Outside.L_meta_59386_aux.W k) (fun x => lost x < ∑ i : Fin K, B i x)
          (Classical.decPred _) Finset.univ := by
      ext x; simp
    rw [hkeeps_eq, hfilt]
