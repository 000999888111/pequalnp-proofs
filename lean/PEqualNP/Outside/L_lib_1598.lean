import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1598

open Classical

noncomputable section

variable {n t : ℕ}

def Sub (par : Fin (t+1) → Fin (t+1)) (i k : Fin (t+1)) : Prop := ∃ m : ℕ, (par^[m]) k = i

def pmsum (entry : Fin n → Fin n → ℕ) (X : Finset (Fin n × Fin n)) : ℕ :=
  ∑ π : Equiv.Perm (Fin n), if (∀ j c, (j,c) ∈ X ↔ π j = c) then ∏ j, entry j (π j) else 0

lemma sub_step (par : Fin (t+1) → Fin (t+1)) {i k : Fin (t+1)} (h : k ≠ i) :
    Sub par i k ↔ Sub par i (par k) := by
  constructor
  · rintro ⟨m, hm⟩
    cases m with
    | zero => exact absurd hm h
    | succ m => exact ⟨m, by rwa [Function.iterate_succ_apply] at hm⟩
  · rintro ⟨m, hm⟩
    exact ⟨m+1, by rwa [Function.iterate_succ_apply]⟩

lemma sub_decomp (par : Fin (t+1) → Fin (t+1)) (h0 : par 0 = 0) (k m : Fin (t+1)) :
    Sub par k m ↔ m = k ∨ ∃ c, (c ≠ 0 ∧ par c = k) ∧ Sub par c m := by
  constructor
  · intro hs
    by_cases hmk : m = k
    · exact Or.inl hmk
    right
    have hspec := Nat.find_spec hs
    cases hf : Nat.find hs with
    | zero =>
      rw [hf] at hspec
      exact absurd hspec hmk
    | succ r =>
      rw [hf, Function.iterate_succ_apply'] at hspec
      have hmin : (par^[r]) m ≠ k := Nat.find_min hs (by omega)
      refine ⟨(par^[r]) m, ⟨?_, hspec⟩, r, rfl⟩
      intro hc
      rw [hc, h0] at hspec
      exact hmin (hc.trans hspec)
  · rintro (rfl | ⟨c, ⟨_, hc⟩, r, hr⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨r+1, by rw [Function.iterate_succ_apply', hr, hc]⟩

lemma sub_root (par : Fin (t+1) → Fin (t+1)) (hpar : ∀ i, i ≠ 0 → par i < i)
    (k : Fin (t+1)) : Sub par 0 k := by
  induction hk : k.val using Nat.strong_induction_on generalizing k with
  | _ v ih =>
    by_cases h : k = 0
    · exact ⟨0, h⟩
    have hlt : (par k).val < v := hk ▸ hpar k h
    exact (sub_step par h).2 (ih _ hlt (par k) rfl)

section Build

variable (par : Fin (t+1) → Fin (t+1)) (home : Fin n → Fin (t+1)) (h : Fin (t+1) → ℕ)
  (entry : Fin n → Fin n → ℕ) (live : Fin (t+1) → Finset (Finset (Fin n)))
  (code : (c : Fin (t+1)) → Finset (Fin n) → Fin (h c) → Bool)

abbrev Dom (k : Fin (t+1)) := {c : Fin (t+1) // c = k ∨ (c ≠ 0 ∧ par c = k)}

abbrev Rw (k : Fin (t+1)) := {j : Fin n // home j = k}

abbrev St (k : Fin (t+1)) := (Rw home k → Fin n) × (Dom par k → Finset (Fin n))

def self (k : Fin (t+1)) : Dom par k := ⟨k, Or.inl rfl⟩

def Valid (k : Fin (t+1)) (s : St par home k) : Prop :=
  (∀ x, x ∈ s.2 (self par k) ↔ (∃ j, s.1 j = x) ∨ ∃ d : Dom par k, d.1 ≠ k ∧ x ∈ s.2 d) ∧
  (∀ d : Dom par k, d.1 ≠ 0 → s.2 d ∈ live d.1) ∧
  (k = 0 → ∀ x, x ∈ s.2 (self par k))

def wt (k : Fin (t+1)) (s : St par home k) : ℕ := ∏ j : Rw home k, entry j.1 (s.1 j)

abbrev Node (k : Fin (t+1)) :=
  Σ s : {s : St par home k // Valid par home live k s}, Fin (wt par home entry k s.1)

abbrev Vert := (Σ k, Node par home entry live k) ⊕ (Fin n × Fin n) ⊕
  (Σ c : Fin (t+1), Fin (h c) × Fin 3)

def nd (k : Fin (t+1)) (v : Node par home entry live k) : Vert par home h entry live :=
  Sum.inl ⟨k, v⟩

def pn (z : Fin n × Fin n) : Vert par home h entry live := Sum.inr (Sum.inl z)

def bt (c : Fin (t+1)) (b : Fin (h c)) (r : Fin 3) : Vert par home h entry live :=
  Sum.inr (Sum.inr ⟨c, (b, r)⟩)

def Rel : Vert par home h entry live → Vert par home h entry live → Prop
  | Sum.inl a, Sum.inl a' => a.1 = a'.1
  | Sum.inl a, Sum.inr (Sum.inl z) => ∃ hj : home z.1 = a.1, a.2.1.1.1 ⟨z.1, hj⟩ = z.2
  | Sum.inl a, Sum.inr (Sum.inr y) => ∃ d : Dom par a.1, d.1 = y.1 ∧
      ((y.2.2 = 1 ∧ code y.1 (a.2.1.1.2 d) y.2.1 = false) ∨
        (code y.1 (a.2.1.1.2 d) y.2.1 = true ∧
          ((y.2.2 = 0 ∧ y.1 = a.1) ∨ (y.2.2 = 2 ∧ par y.1 = a.1))))
  | Sum.inr (Sum.inr y), Sum.inr (Sum.inr y') => y.1 = y'.1 ∧ y.2.1.val = y'.2.1.val ∧
      ((y.2.2 = 0 ∧ y'.2.2 = 1) ∨ (y.2.2 = 1 ∧ y'.2.2 = 2))
  | _, _ => False

def Gr : SimpleGraph (Vert par home h entry live) :=
  SimpleGraph.fromRel (Rel par home h entry live code)

def Indep (S : Finset (Vert par home h entry live)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ (Gr par home h entry live code).Adj x y

lemma indep_rel {S : Finset (Vert par home h entry live)}
    (hS : Indep par home h entry live code S) {x y : Vert par home h entry live}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) (hr : Rel par home h entry live code x y) : False :=
  hS x hx y hy ⟨hne, Or.inl hr⟩

def Wg (n : ℕ) : ℕ := n * n + 1

def wv : Vert par home h entry live → ℕ
  | Sum.inl _ => Wg n
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr y) => if y.2.2 = 1 then 2 * Wg n else Wg n

abbrev Bt := Σ c : Fin (t+1), Fin (h c)

def Ac (S : Finset (Vert par home h entry live)) (k : Fin (t+1)) : ℕ :=
  (Finset.univ.filter (fun v => nd par home h entry live k v ∈ S)).card

def Bc (S : Finset (Vert par home h entry live)) (y : Bt h) : ℕ :=
  (if bt par home h entry live y.1 y.2 0 ∈ S then 1 else 0) +
  (if bt par home h entry live y.1 y.2 1 ∈ S then 2 else 0) +
  (if bt par home h entry live y.1 y.2 2 ∈ S then 1 else 0)

def Qs (S : Finset (Vert par home h entry live)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun z => pn par home h entry live z ∈ S)

def Tg (n : ℕ) (h : Fin (t+1) → ℕ) : ℕ :=
  (t + 1 + 2 * Fintype.card (Bt h)) * Wg n + (n * n - n)

lemma weight_eq (S : Finset (Vert par home h entry live)) :
    ∑ x ∈ S, wv par home h entry live x =
      (∑ k, Ac par home h entry live S k + ∑ y, Bc par home h entry live S y) * Wg n +
        (Qs par home h entry live S).card := by
  have h1 : ∑ x ∈ S, wv par home h entry live x =
      ∑ x, if x ∈ S then wv par home h entry live x else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hn : ∑ a : Σ k, Node par home entry live k,
      (if (Sum.inl a : Vert par home h entry live) ∈ S then
        wv par home h entry live (Sum.inl a) else 0) =
      (∑ k, Ac par home h entry live S k) * Wg n := by
    rw [Fintype.sum_sigma, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    unfold Ac
    rw [Finset.card_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases hv : (Sum.inl ⟨k, v⟩ : Vert par home h entry live) ∈ S <;> simp [nd, wv, hv]
  have hp : ∑ z : Fin n × Fin n,
      (if (Sum.inr (Sum.inl z) : Vert par home h entry live) ∈ S then
        wv par home h entry live (Sum.inr (Sum.inl z)) else 0) =
      (Qs par home h entry live S).card := by
    unfold Qs
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    by_cases hz : (Sum.inr (Sum.inl z) : Vert par home h entry live) ∈ S <;> simp [pn, wv, hz]
  have hb : ∑ y : Σ c : Fin (t+1), Fin (h c) × Fin 3,
      (if (Sum.inr (Sum.inr y) : Vert par home h entry live) ∈ S then
        wv par home h entry live (Sum.inr (Sum.inr y)) else 0) =
      (∑ y, Bc par home h entry live S y) * Wg n := by
    rw [Fintype.sum_sigma, Fintype.sum_sigma, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Fin.sum_univ_three]
    have e10 : ¬ (0 : Fin 3) = 1 := by decide
    have e21 : ¬ (2 : Fin 3) = 1 := by decide
    unfold Bc bt
    by_cases x0 : (Sum.inr (Sum.inr ⟨c, (b, 0)⟩) : Vert par home h entry live) ∈ S <;>
    by_cases x1 : (Sum.inr (Sum.inr ⟨c, (b, 1)⟩) : Vert par home h entry live) ∈ S <;>
    by_cases x2 : (Sum.inr (Sum.inr ⟨c, (b, 2)⟩) : Vert par home h entry live) ∈ S <;>
    simp [wv, x0, x1, x2, e10, e21] <;> ring
  rw [h1, Fintype.sum_sum_type, Fintype.sum_sum_type, hn, hp, hb]
  ring

lemma Ac_le (S : Finset (Vert par home h entry live))
    (hS : Indep par home h entry live code S) (k : Fin (t+1)) :
    Ac par home h entry live S k ≤ 1 := by
  refine Finset.card_le_one.2 (fun a ha b hb => ?_)
  rw [Finset.mem_filter] at ha hb
  by_contra hne
  refine indep_rel par home h entry live code hS ha.2 hb.2 ?_ rfl
  intro he
  exact hne (eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl_injective he)).2)

lemma bit_excl (S : Finset (Vert par home h entry live))
    (hS : Indep par home h entry live code S) (c : Fin (t+1)) (b : Fin (h c))
    (h1 : bt par home h entry live c b 1 ∈ S) :
    bt par home h entry live c b 0 ∉ S ∧ bt par home h entry live c b 2 ∉ S := by
  constructor
  · intro h0
    refine indep_rel par home h entry live code hS h0 h1 ?_ ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
    simp [bt]
  · intro h2
    refine indep_rel par home h entry live code hS h1 h2 ?_ ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩
    simp [bt]

lemma Bc_le (S : Finset (Vert par home h entry live))
    (hS : Indep par home h entry live code S) (y : Bt h) :
    Bc par home h entry live S y ≤ 2 := by
  unfold Bc
  by_cases h1 : bt par home h entry live y.1 y.2 1 ∈ S
  · obtain ⟨a, b⟩ := bit_excl par home h entry live code S hS y.1 y.2 h1
    simp [h1, a, b]
  · rw [if_neg h1]
    split_ifs <;> omega

def perm (σ : ∀ k, Node par home entry live k) (j : Fin n) : Fin n :=
  (σ (home j)).1.1.1 ⟨j, rfl⟩

lemma perm_eq (σ : ∀ k, Node par home entry live k) {k : Fin (t+1)} (j : Rw home k) :
    (σ k).1.1.1 j = perm par home entry live σ j.1 := by
  obtain ⟨j, rfl⟩ := j
  rfl

lemma Exc_card (f : Fin n → Fin n) :
    (Finset.univ.image (fun j => (j, f j))).card = n := by
  rw [Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).1), Finset.card_fin]

lemma Qs_sub (S : Finset (Vert par home h entry live))
    (hS : Indep par home h entry live code S) (σ : ∀ k, Node par home entry live k)
    (hσ : ∀ k, nd par home h entry live k (σ k) ∈ S) :
    Qs par home h entry live S ⊆
      Finset.univ \ Finset.univ.image (fun j => (j, perm par home entry live σ j)) := by
  intro z hz
  rw [Qs, Finset.mem_filter] at hz
  rw [Finset.mem_sdiff]
  refine ⟨Finset.mem_univ _, fun hm => ?_⟩
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hm
  refine indep_rel par home h entry live code hS (hσ (home j)) hz.2 ?_ ⟨rfl, rfl⟩
  simp [nd, pn]

lemma compl_exc_card (f : Fin n → Fin n) :
    (Finset.univ \ Finset.univ.image (fun j => (j, f j))).card = n * n - n := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Exc_card, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin]

lemma upper (S : Finset (Vert par home h entry live))
    (hS : Indep par home h entry live code S) :
    ∑ x ∈ S, wv par home h entry live x ≤ Tg n h ∧
    (∑ x ∈ S, wv par home h entry live x = Tg n h →
      (∀ k, Ac par home h entry live S k = 1) ∧ (∀ y, Bc par home h entry live S y = 2) ∧
      (Qs par home h entry live S).card = n * n - n) := by
  rw [weight_eq]
  have hA : ∑ k, Ac par home h entry live S k ≤ ∑ _k : Fin (t+1), 1 :=
    Finset.sum_le_sum (fun k _ => Ac_le par home h entry live code S hS k)
  have hB : ∑ y, Bc par home h entry live S y ≤ ∑ _y : Bt h, 2 :=
    Finset.sum_le_sum (fun y _ => Bc_le par home h entry live code S hS y)
  have hA' : ∑ _k : Fin (t+1), 1 = t + 1 := by simp
  have hB' : ∑ _y : Bt h, 2 = 2 * Fintype.card (Bt h) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hq : (Qs par home h entry live S).card ≤ n * n := by
    refine le_trans (Finset.card_le_univ _) ?_
    simp
  unfold Tg
  by_cases hfull : ∑ k, Ac par home h entry live S k + ∑ y, Bc par home h entry live S y
      < t + 1 + 2 * Fintype.card (Bt h)
  · have key : (∑ k, Ac par home h entry live S k + ∑ y, Bc par home h entry live S y) * Wg n
        + (Qs par home h entry live S).card
        < (t + 1 + 2 * Fintype.card (Bt h)) * Wg n := by
      have := Nat.mul_le_mul_right (Wg n) (Nat.succ_le_of_lt hfull)
      rw [Nat.succ_mul] at this
      unfold Wg at this ⊢
      omega
    constructor
    · omega
    · intro he
      omega
  · have e1 : ∑ k, Ac par home h entry live S k = ∑ _k : Fin (t+1), 1 := by omega
    have e2 : ∑ y, Bc par home h entry live S y = ∑ _y : Bt h, 2 := by omega
    have a1 : ∀ k, Ac par home h entry live S k = 1 := fun k =>
      (Finset.sum_eq_sum_iff_of_le
        (fun k _ => Ac_le par home h entry live code S hS k)).1 e1 k (Finset.mem_univ _)
    have b2 : ∀ y, Bc par home h entry live S y = 2 := fun y =>
      (Finset.sum_eq_sum_iff_of_le
        (fun y _ => Bc_le par home h entry live code S hS y)).1 e2 y (Finset.mem_univ _)
    have hex : ∀ k, ∃ v, nd par home h entry live k v ∈ S := by
      intro k
      have : 0 < Ac par home h entry live S k := by rw [a1 k]; omega
      obtain ⟨v, hv⟩ := Finset.card_pos.1 this
      exact ⟨v, (Finset.mem_filter.1 hv).2⟩
    choose σ hσ using hex
    have hq' := Finset.card_le_card (Qs_sub par home h entry live code S hS σ hσ)
    rw [compl_exc_card] at hq'
    have e : ∑ k, Ac par home h entry live S k + ∑ y, Bc par home h entry live S y
        = t + 1 + 2 * Fintype.card (Bt h) := by omega
    rw [e]
    exact ⟨by omega, fun he => ⟨a1, b2, by omega⟩⟩

def U (σ : ∀ k, Node par home entry live k) (k : Fin (t+1)) : Finset (Fin n) :=
  (σ k).1.1.2 (self par k)

def Cons (σ : ∀ k, Node par home entry live k) : Prop :=
  ∀ k (d : Dom par k), (σ k).1.1.2 d = U par home entry live σ d.1

def InS (σ : ∀ k, Node par home entry live k) : Vert par home h entry live → Prop
  | Sum.inl a => a.2 = σ a.1
  | Sum.inr (Sum.inl z) => ¬ perm par home entry live σ z.1 = z.2
  | Sum.inr (Sum.inr y) => (y.2.2 = 1 ↔ code y.1 (U par home entry live σ y.1) y.2.1 = true)

def Sset (σ : ∀ k, Node par home entry live k) : Finset (Vert par home h entry live) :=
  Finset.univ.filter (InS par home h entry live code σ)

lemma mem_Sset (σ : ∀ k, Node par home entry live k) (x : Vert par home h entry live) :
    x ∈ Sset par home h entry live code σ ↔ InS par home h entry live code σ x := by
  simp [Sset]

lemma indep_Sset (σ : ∀ k, Node par home entry live k) (hc : Cons par home entry live σ) :
    Indep par home h entry live code (Sset par home h entry live code σ) := by
  have key : ∀ x y, InS par home h entry live code σ x → InS par home h entry live code σ y →
      x ≠ y → ¬ Rel par home h entry live code x y := by
    intro x y hx hy hne hr
    rcases x with ⟨k, v⟩ | z | ⟨c, b, r⟩
    · rcases y with ⟨k', v'⟩ | z' | ⟨c', b', r'⟩
      · simp only [Rel] at hr
        subst hr
        simp only [InS] at hx hy
        exact hne (by rw [hx, hy])
      · simp only [Rel] at hr
        obtain ⟨hj, hf⟩ := hr
        simp only [InS] at hx hy
        subst hj
        subst hx
        exact hy hf
      · simp only [Rel] at hr
        obtain ⟨d, hd, hr⟩ := hr
        simp only [InS] at hx hy
        subst hx
        subst hd
        rw [hc k d] at hr
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hy.1 h1] at h2
          exact Bool.noConfusion h2
        · have := hy.2 h1
          rcases h2 with ⟨h3, _⟩ | ⟨h3, _⟩
          · rw [h3] at this
            exact absurd this (by decide)
          · rw [h3] at this
            exact absurd this (by decide)
    · rcases y with ⟨k', v'⟩ | z' | ⟨c', b', r'⟩ <;> simp only [Rel] at hr
    · rcases y with ⟨k', v'⟩ | z' | ⟨c', b', r'⟩
      · simp only [Rel] at hr
      · simp only [Rel] at hr
      · simp only [Rel] at hr
        obtain ⟨h1, h2, h3⟩ := hr
        subst h1
        have h2' : b = b' := Fin.ext h2
        subst h2'
        simp only [InS] at hx hy
        rcases h3 with ⟨a, a'⟩ | ⟨a, a'⟩
        · subst a
          subst a'
          have := hx.2 (hy.1 rfl)
          exact absurd this (by decide)
        · subst a
          subst a'
          have := hy.2 (hx.1 rfl)
          exact absurd this (by decide)
  intro x hx y hy hadj
  rw [mem_Sset] at hx hy
  obtain ⟨hne, hr | hr⟩ := hadj
  · exact key x y hx hy hne hr
  · exact key y x hy hx hne.symm hr

lemma weight_Sset (σ : ∀ k, Node par home entry live k) :
    ∑ x ∈ Sset par home h entry live code σ, wv par home h entry live x = Tg n h := by
  have hA : ∀ k, Ac par home h entry live (Sset par home h entry live code σ) k = 1 := by
    intro k
    unfold Ac
    rw [Finset.card_eq_one]
    refine ⟨σ k, ?_⟩
    ext v
    rw [Finset.mem_filter, Finset.mem_singleton, mem_Sset]
    simp [InS, nd]
  have hB : ∀ y, Bc par home h entry live (Sset par home h entry live code σ) y = 2 := by
    intro y
    unfold Bc
    simp only [mem_Sset, bt, InS]
    have e10 : ¬ (0 : Fin 3) = 1 := by decide
    have e21 : ¬ (2 : Fin 3) = 1 := by decide
    cases code y.1 (U par home entry live σ y.1) y.2 <;> simp [e10, e21]
  have hQ : Qs par home h entry live (Sset par home h entry live code σ) =
      Finset.univ \ Finset.univ.image (fun j => (j, perm par home entry live σ j)) := by
    ext z
    unfold Qs
    rw [Finset.mem_filter, Finset.mem_sdiff, mem_Sset]
    simp only [Finset.mem_univ, true_and, pn, InS, Finset.mem_image]
    constructor
    · rintro hz ⟨j, rfl⟩
      exact hz rfl
    · intro hz he
      exact hz ⟨z.1, Prod.ext rfl he⟩
  rw [weight_eq, hQ, compl_exc_card]
  simp only [hA, hB]
  unfold Tg
  simp [mul_comm]

lemma extract
    (hcode : ∀ c, c ≠ 0 → ∀ A ∈ live c, ∀ B ∈ live c, code c A = code c B → A = B)
    (S : Finset (Vert par home h entry live))
    (hS : Indep par home h entry live code S)
    (hw : ∑ x ∈ S, wv par home h entry live x = Tg n h) :
    ∃ σ, Cons par home entry live σ ∧ S = Sset par home h entry live code σ := by
  obtain ⟨a1, b2, q⟩ := (upper par home h entry live code S hS).2 hw
  have hex : ∀ k, ∃ v, nd par home h entry live k v ∈ S := by
    intro k
    have : 0 < Ac par home h entry live S k := by rw [a1 k]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.1 this
    exact ⟨v, (Finset.mem_filter.1 hv).2⟩
  choose σ hσ using hex
  have huniq : ∀ k v, nd par home h entry live k v ∈ S ↔ v = σ k := by
    intro k v
    constructor
    · intro hv
      have hle : (Finset.univ.filter (fun v => nd par home h entry live k v ∈ S)).card ≤ 1 :=
        Ac_le par home h entry live code S hS k
      exact Finset.card_le_one.1 hle v (by simpa using hv) (σ k) (by simpa using hσ k)
    · rintro rfl
      exact hσ k
  have hQ : Qs par home h entry live S =
      Finset.univ \ Finset.univ.image (fun j => (j, perm par home entry live σ j)) := by
    refine Finset.eq_of_subset_of_card_le (Qs_sub par home h entry live code S hS σ hσ) ?_
    rw [compl_exc_card, q]
  have hbit : ∀ (c : Fin (t+1)) (b : Fin (h c)),
      (code c (U par home entry live σ c) b = true →
        bt par home h entry live c b 1 ∈ S ∧ bt par home h entry live c b 0 ∉ S ∧
          bt par home h entry live c b 2 ∉ S) ∧
      (code c (U par home entry live σ c) b = false →
        bt par home h entry live c b 1 ∉ S ∧ bt par home h entry live c b 0 ∈ S ∧
          bt par home h entry live c b 2 ∈ S) := by
    intro c b
    have hb := b2 ⟨c, b⟩
    unfold Bc at hb
    simp only at hb
    have opt : bt par home h entry live c b 1 ∉ S →
        bt par home h entry live c b 0 ∈ S ∧ bt par home h entry live c b 2 ∈ S := by
      intro h1
      rw [if_neg h1] at hb
      by_cases x : bt par home h entry live c b 0 ∈ S
      · by_cases y : bt par home h entry live c b 2 ∈ S
        · exact ⟨x, y⟩
        · rw [if_pos x, if_neg y] at hb
          omega
      · rw [if_neg x] at hb
        split_ifs at hb <;> omega
    constructor
    · intro hx
      have h0 : bt par home h entry live c b 0 ∉ S := by
        intro h0
        refine indep_rel par home h entry live code hS (hσ c) h0 (by simp [nd, bt]) ?_
        exact ⟨self par c, rfl, Or.inr ⟨hx, Or.inl ⟨rfl, rfl⟩⟩⟩
      have h1 : bt par home h entry live c b 1 ∈ S := by
        by_contra h1
        exact h0 (opt h1).1
      exact ⟨h1, bit_excl par home h entry live code S hS c b h1⟩
    · intro hx
      have h1 : bt par home h entry live c b 1 ∉ S := by
        intro h1
        refine indep_rel par home h entry live code hS (hσ c) h1 (by simp [nd, bt]) ?_
        exact ⟨self par c, rfl, Or.inl ⟨rfl, hx⟩⟩
      exact ⟨h1, opt h1⟩
  have hc : Cons par home entry live σ := by
    intro k d
    rcases d with ⟨c, hd⟩
    rcases hd with rfl | ⟨hc0, hpc⟩
    · rfl
    have m1 : (σ k).1.1.2 ⟨c, Or.inr ⟨hc0, hpc⟩⟩ ∈ live c :=
      (σ k).1.2.2.1 ⟨c, Or.inr ⟨hc0, hpc⟩⟩ hc0
    have m2 : U par home entry live σ c ∈ live c := (σ c).1.2.2.1 (self par c) hc0
    refine hcode c hc0 _ m1 _ m2 (funext fun b => ?_)
    cases hy : code c ((σ k).1.1.2 ⟨c, Or.inr ⟨hc0, hpc⟩⟩) b
    · have h1 : bt par home h entry live c b 1 ∉ S := by
        intro h1
        refine indep_rel par home h entry live code hS (hσ k) h1 (by simp [nd, bt]) ?_
        exact ⟨⟨c, Or.inr ⟨hc0, hpc⟩⟩, rfl, Or.inl ⟨rfl, hy⟩⟩
      cases hx : code c (U par home entry live σ c) b
      · rfl
      · exact absurd ((hbit c b).1 hx).1 h1
    · have h2 : bt par home h entry live c b 2 ∉ S := by
        intro h2
        refine indep_rel par home h entry live code hS (hσ k) h2 (by simp [nd, bt]) ?_
        exact ⟨⟨c, Or.inr ⟨hc0, hpc⟩⟩, rfl, Or.inr ⟨hy, Or.inr ⟨rfl, hpc⟩⟩⟩
      cases hx : code c (U par home entry live σ c) b
      · exact absurd ((hbit c b).2 hx).2.2 h2
      · rfl
  refine ⟨σ, hc, ?_⟩
  ext x
  rw [mem_Sset]
  rcases x with ⟨k, v⟩ | z | ⟨c, b, r⟩
  · exact huniq k v
  · have : z ∈ Qs par home h entry live S ↔ pn par home h entry live z ∈ S := by simp [Qs]
    change pn par home h entry live z ∈ S ↔ ¬ perm par home entry live σ z.1 = z.2
    rw [← this, hQ, Finset.mem_sdiff]
    simp only [Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hz he
      exact hz ⟨z.1, Prod.ext rfl he⟩
    · rintro hz ⟨j, rfl⟩
      exact hz rfl
  · change bt par home h entry live c b r ∈ S ↔
      (r = 1 ↔ code c (U par home entry live σ c) b = true)
    have e10 : ¬ (0 : Fin 3) = 1 := by decide
    have e21 : ¬ (2 : Fin 3) = 1 := by decide
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    cases hx : code c (U par home entry live σ c) b
    · obtain ⟨x1, x0, x2⟩ := (hbit c b).2 hx
      rcases hr with rfl | rfl | rfl <;> simp [x0, x1, x2, e10, e21]
    · obtain ⟨x1, x0, x2⟩ := (hbit c b).1 hx
      rcases hr with rfl | rfl | rfl <;> simp [x0, x1, x2, e10, e21]

def img (π : Equiv.Perm (Fin n)) (c : Fin (t+1)) : Finset (Fin n) :=
  Finset.univ.filter (fun x => ∃ j, Sub par c (home j) ∧ π j = x)

lemma mem_img (π : Equiv.Perm (Fin n)) (c : Fin (t+1)) (x : Fin n) :
    x ∈ img par home π c ↔ ∃ j, Sub par c (home j) ∧ π j = x := by
  simp [img]

lemma img_rec (h0 : par 0 = 0) (hpar : ∀ i, i ≠ 0 → par i < i)
    (π : Equiv.Perm (Fin n)) (k : Fin (t+1)) (x : Fin n) :
    x ∈ img par home π k ↔ (∃ j : Rw home k, π j.1 = x) ∨
      ∃ d : Dom par k, d.1 ≠ k ∧ x ∈ img par home π d.1 := by
  simp only [mem_img]
  constructor
  · rintro ⟨j, hj, hx⟩
    rcases (sub_decomp par h0 k (home j)).1 hj with e | ⟨c, hc, hs⟩
    · exact Or.inl ⟨⟨j, e⟩, hx⟩
    · have hck : c ≠ k := by
        intro e
        have := hpar c hc.1
        rw [hc.2, e] at this
        exact lt_irrefl _ this
      exact Or.inr ⟨⟨c, Or.inr hc⟩, hck, j, hs, hx⟩
  · rintro (⟨⟨j, hj⟩, hx⟩ | ⟨⟨c, hd⟩, hck, j, hs, hx⟩)
    · exact ⟨j, (sub_decomp par h0 k (home j)).2 (Or.inl hj), hx⟩
    · rcases hd with e | hc
      · exact absurd e hck
      · exact ⟨j, (sub_decomp par h0 k (home j)).2 (Or.inr ⟨c, hc, hs⟩), hx⟩

lemma U_eq (h0 : par 0 = 0) (hpar : ∀ i, i ≠ 0 → par i < i)
    (σ : ∀ k, Node par home entry live k) (hc : Cons par home entry live σ)
    (k : Fin (t+1)) (x : Fin n) :
    x ∈ U par home entry live σ k ↔
      ∃ j, Sub par k (home j) ∧ perm par home entry live σ j = x := by
  induction hk : t + 1 - k.val using Nat.strong_induction_on generalizing k x with
  | _ m ih =>
    have child : ∀ d : Dom par k, d.1 ≠ k →
        (x ∈ U par home entry live σ d.1 ↔
          ∃ j, Sub par d.1 (home j) ∧ perm par home entry live σ j = x) := by
      rintro ⟨c, hd⟩ hck
      rcases hd with e | ⟨hc0, hpc⟩
      · exact absurd e hck
      have hlt := hpar c hc0
      rw [hpc] at hlt
      have hlt' : k.val < c.val := hlt
      have := c.isLt
      exact ih (t + 1 - c.val) (by omega) c x rfl
    have hv := (σ k).1.2.1 x
    change x ∈ U par home entry live σ k ↔ _ at hv
    rw [hv]
    constructor
    · rintro (⟨j, hj⟩ | ⟨d, hdk, hx⟩)
      · rw [perm_eq] at hj
        exact ⟨j.1, (sub_decomp par h0 k _).2 (Or.inl j.2), hj⟩
      · rw [hc k d, child d hdk] at hx
        obtain ⟨j, hs, hj⟩ := hx
        rcases d with ⟨c, e | hcc⟩
        · exact absurd e hdk
        · exact ⟨j, (sub_decomp par h0 k _).2 (Or.inr ⟨c, hcc, hs⟩), hj⟩
    · rintro ⟨j, hs, hj⟩
      rcases (sub_decomp par h0 k _).1 hs with e | ⟨c, hcc, hs'⟩
      · exact Or.inl ⟨⟨j, e⟩, by rw [perm_eq]; exact hj⟩
      · have hck : c ≠ k := by
          intro e
          have := hpar c hcc.1
          rw [hcc.2, e] at this
          exact lt_irrefl _ this
        refine Or.inr ⟨⟨c, Or.inr hcc⟩, hck, ?_⟩
        rw [hc k ⟨c, Or.inr hcc⟩, child ⟨c, Or.inr hcc⟩ hck]
        exact ⟨j, hs', hj⟩

lemma perm_bij (h0 : par 0 = 0) (hpar : ∀ i, i ≠ 0 → par i < i)
    (σ : ∀ k, Node par home entry live k) (hc : Cons par home entry live σ) :
    Function.Bijective (perm par home entry live σ) := by
  refine Finite.surjective_iff_bijective.1 (fun x => ?_)
  have hx : x ∈ U par home entry live σ 0 := (σ 0).1.2.2.2 rfl x
  obtain ⟨j, _, hj⟩ := (U_eq par home entry live h0 hpar σ hc 0 x).1 hx
  exact ⟨j, hj⟩

lemma mk_valid (h0 : par 0 = 0) (hpar : ∀ i, i ≠ 0 → par i < i)
    (π : Equiv.Perm (Fin n)) (hlive : ∀ i, img par home π i ∈ live i) (k : Fin (t+1)) :
    Valid par home live k (fun j => π j.1, fun d => img par home π d.1) := by
  refine ⟨fun x => ?_, fun d _ => hlive _, fun hk x => ?_⟩
  · exact img_rec (par := par) (home := home) h0 hpar π k x
  · change x ∈ img par home π k
    rw [mem_img, hk]
    exact ⟨π.symm x, sub_root par hpar _, π.apply_symm_apply x⟩

section Count

variable (h0 : par 0 = 0) (hpar : ∀ i, i ≠ 0 → par i < i)
  (hlive : ∀ i (π : Equiv.Perm (Fin n)), (∀ j, 0 < entry j (π j)) → img par home π i ∈ live i)

lemma good_of_idx (π : Equiv.Perm (Fin n))
    (idx : ∀ k : Fin (t+1), Fin (∏ j : Rw home k, entry j.1 (π j.1))) :
    ∀ j, 0 < entry j (π j) := by
  intro j
  have hp := (idx (home j)).pos
  have := Finset.prod_ne_zero_iff.1 (Nat.pos_iff_ne_zero.1 hp)
    (⟨j, rfl⟩ : Rw home (home j)) (Finset.mem_univ _)
  exact Nat.pos_iff_ne_zero.2 this

def mk (π : Equiv.Perm (Fin n))
    (idx : ∀ k : Fin (t+1), Fin (∏ j : Rw home k, entry j.1 (π j.1))) :
    ∀ k, Node par home entry live k := fun k =>
  ⟨⟨(fun j => π j.1, fun d => img par home π d.1),
    mk_valid par home live h0 hpar π
      (fun i => hlive i π (good_of_idx home entry π idx)) k⟩, idx k⟩

lemma mk_cons (π : Equiv.Perm (Fin n))
    (idx : ∀ k : Fin (t+1), Fin (∏ j : Rw home k, entry j.1 (π j.1))) :
    Cons par home entry live (mk par home entry live h0 hpar hlive π idx) :=
  fun _ _ => rfl

lemma mk_inj (π π' : Equiv.Perm (Fin n))
    (idx : ∀ k : Fin (t+1), Fin (∏ j : Rw home k, entry j.1 (π j.1)))
    (idx' : ∀ k : Fin (t+1), Fin (∏ j : Rw home k, entry j.1 (π' j.1)))
    (he : mk par home entry live h0 hpar hlive π idx =
      mk par home entry live h0 hpar hlive π' idx') :
    (⟨π, idx⟩ : Σ π : Equiv.Perm (Fin n), ∀ k : Fin (t+1),
      Fin (∏ j : Rw home k, entry j.1 (π j.1))) = ⟨π', idx'⟩ := by
  have hπ : π = π' := by
    refine Equiv.ext (fun j => ?_)
    exact congrArg (fun σ => perm par home entry live σ j) he
  subst hπ
  have : idx = idx' := by
    funext k
    have := congrFun he k
    exact eq_of_heq (Sigma.mk.inj_iff.1 this).2
  rw [this]

lemma mk_surj (σ : ∀ k, Node par home entry live k) (hc : Cons par home entry live σ) :
    ∃ (π : Equiv.Perm (Fin n))
      (idx : ∀ k : Fin (t+1), Fin (∏ j : Rw home k, entry j.1 (π j.1))),
      mk par home entry live h0 hpar hlive π idx = σ := by
  let π : Equiv.Perm (Fin n) :=
    Equiv.ofBijective _ (perm_bij par home entry live h0 hpar σ hc)
  have hf : ∀ k, (σ k).1.1.1 = fun j => π j.1 := by
    intro k
    funext j
    exact perm_eq par home entry live σ j
  have hw : ∀ k, wt par home entry k (σ k).1.1 =∏ j : Rw home k, entry j.1 (π j.1) := by
    intro k
    unfold wt
    rw [hf]
  refine ⟨π, fun k => Fin.cast (hw k) (σ k).2, ?_⟩
  funext k
  refine Sigma.ext ?_ ?_
  · apply Subtype.ext
    refine Prod.ext (hf k).symm (funext fun d => ?_)
    change img par home π d.1 = (σ k).1.1.2 d
    rw [hc k d]
    ext x
    rw [mem_img, U_eq par home entry live h0 hpar σ hc]
    rfl
  · exact (Fin.heq_ext_iff (hw k).symm).2 rfl

def Sols (X : Finset (Fin n × Fin n)) : Finset (∀ k, Node par home entry live k) :=
  Finset.univ.filter (fun σ => Cons par home entry live σ ∧
    ∀ j c, (j,c) ∈ X ↔ perm par home entry live σ j = c)

include h0 hpar hlive in
lemma count (X : Finset (Fin n × Fin n)) :
    (Sols par home entry live X).card =
      ∑ π : Equiv.Perm (Fin n),
        if (∀ j c, (j,c) ∈ X ↔ π j = c) then ∏ j, entry j (π j) else 0 := by
  let P : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun π => ∀ j c, (j,c) ∈ X ↔ π j = c)
  let Dm : Finset (Σ π : Equiv.Perm (Fin n), ∀ k : Fin (t+1),
      Fin (∏ j : Rw home k, entry j.1 (π j.1))) := P.sigma (fun _ => Finset.univ)
  have hcard : Dm.card = (Sols par home entry live X).card := by
    refine Finset.card_bij
      (fun a _ => mk par home entry live h0 hpar hlive a.1 a.2) ?_ ?_ ?_
    · intro a ha
      have hP := (Finset.mem_sigma.1 ha).1
      rw [Sols, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, mk_cons par home entry live h0 hpar hlive _ _,
        (Finset.mem_filter.1 hP).2⟩
    · intro a _ b _ he
      exact mk_inj par home entry live h0 hpar hlive _ _ _ _ he
    · intro σ hσ
      rw [Sols, Finset.mem_filter] at hσ
      obtain ⟨_, hc, hX⟩ := hσ
      obtain ⟨π, idx, he⟩ := mk_surj par home entry live h0 hpar hlive σ hc
      refine ⟨⟨π, idx⟩, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_univ _⟩, he⟩
      intro j c
      rw [hX, ← he]
      rfl
  rw [← hcard, Finset.card_sigma, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun π _ => ?_)
  refine if_congr Iff.rfl ?_ rfl
  rw [Finset.card_univ, Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact Fintype.prod_fiberwise home (fun j => entry j (π j))

end Count

def Cover (C : Finset (Vert par home h entry live)) : Prop :=
  ∀ x y, (Gr par home h entry live code).Adj x y → x ∈ C ∨ y ∈ C

lemma cover_iff (C : Finset (Vert par home h entry live)) :
    Cover par home h entry live code C ↔ Indep par home h entry live code Cᶜ := by
  constructor
  · intro hC x hx y hy ha
    rcases hC x y ha with a | a
    · exact Finset.mem_compl.1 hx a
    · exact Finset.mem_compl.1 hy a
  · intro hI x y ha
    by_contra hn
    rw [not_or] at hn
    exact hI x (Finset.mem_compl.2 hn.1) y (Finset.mem_compl.2 hn.2) ha

def side : Vert par home h entry live → Fin (t+1)
  | Sum.inl a => a.1
  | Sum.inr (Sum.inl z) => home z.1
  | Sum.inr (Sum.inr y) => if y.2.2 = 2 then par y.1 else y.1

def Dset (i : Fin (t+1)) : Finset (Vert par home h entry live) :=
  Finset.univ.image (fun b : Fin (h i) => bt par home h entry live i b 1)

def Aset (i : Fin (t+1)) : Finset (Vert par home h entry live) :=
  Finset.univ.filter (fun x => Sub par i (side par home h entry live x))

lemma rel_side (x y : Vert par home h entry live)
    (hr : Rel par home h entry live code x y) (i : Fin (t+1))
    (hx : x ∉ Dset par home h entry live i) (hy : y ∉ Dset par home h entry live i) :
    Sub par i (side par home h entry live x) ↔ Sub par i (side par home h entry live y) := by
  have mid : ∀ (c : Fin (t+1)) (b : Fin (h c)),
      bt par home h entry live c b 1 ∉ Dset par home h entry live i →
      (Sub par i c ↔ Sub par i (par c)) := by
    intro c b hn
    refine sub_step par (fun e => hn ?_)
    subst e
    exact Finset.mem_image.2 ⟨b, Finset.mem_univ _, rfl⟩
  have e12 : ¬ (1 : Fin 3) = 2 := by decide
  have e02 : ¬ (0 : Fin 3) = 2 := by decide
  rcases x with ⟨k, v⟩ | z | ⟨c, b, r⟩
  · rcases y with ⟨k', v'⟩ | z' | ⟨c', b', r'⟩
    · simp only [Rel] at hr
      simp only [side, hr]
    · simp only [Rel] at hr
      obtain ⟨hj, _⟩ := hr
      simp only [side, hj]
    · simp only [Rel] at hr
      obtain ⟨d, hd, hr⟩ := hr
      rcases hr with ⟨h1, _⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · subst h1
        simp only [side, if_neg e12]
        rcases d with ⟨dv, e | e⟩
        · have : c' = k := hd.symm.trans e
          rw [this]
        · have : par c' = k := by
            have hdv : dv = c' := hd
            rw [← hdv]
            exact e.2
          rw [← this]
          exact (mid c' b' hy).symm
      · subst h1
        simp only [side, if_neg e02, h2]
      · subst h1
        simp only [side, if_true, h2]
  · rcases y with ⟨k', v'⟩ | z' | ⟨c', b', r'⟩ <;> simp only [Rel] at hr
  · rcases y with ⟨k', v'⟩ | z' | ⟨c', b', r'⟩
    · simp only [Rel] at hr
    · simp only [Rel] at hr
    · simp only [Rel] at hr
      obtain ⟨h1, h2, h3⟩ := hr
      subst h1
      have h2' : b = b' := Fin.ext h2
      subst h2'
      rcases h3 with ⟨a, a'⟩ | ⟨a, a'⟩
      · subst a
        subst a'
        simp only [side, if_neg e12, if_neg e02]
      · subst a
        subst a'
        simp only [side, if_neg e12, if_true]
        exact mid c b hx

end Build

lemma transport {V : Type} [Fintype V] (home : Fin n → Fin (t+1)) (h : Fin (t+1) → ℕ)
    (rows : Fin (t+1) → Finset (Fin n)) (value : Finset (Fin n × Fin n) → ℕ)
    (K : ℕ) (G : SimpleGraph V) (w : V → ℕ) (p : Fin n × Fin n → V)
    (D A : Fin (t+1) → Finset V)
    (hp : Function.Injective p) (hpD : ∀ i j c, p (j,c) ∉ D i)
    (hD : ∀ i, (D i).card ≤ h i)
    (hA : ∀ i, i ≠ 0 → (∀ j c, p (j,c) ∈ A i ↔ j ∈ rows i) ∧
      ∀ x y, G.Adj x y → x ∉ D i → y ∉ D i → (x ∈ A i ↔ y ∈ A i))
    (hw : ∀ x, 0 < w x) (hwp : ∀ z, w (p z) = 1)
    (hdis : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (hex : ∃ C : Finset V, (∀ x y, G.Adj x y → x ∈ C ∨ y ∈ C) ∧ C.sum w = K)
    (hmin : ∀ C : Finset V, (∀ x y, G.Adj x y → x ∈ C ∨ y ∈ C) → K ≤ C.sum w)
    (hval : ∀ X, value X = (Finset.univ.filter (fun C : Finset V =>
      (∀ x y, G.Adj x y → x ∈ C ∨ y ∈ C) ∧ C.sum w = K ∧
        ∀ z, z ∈ X ↔ p z ∈ C)).card) :
    ∀ (clean : Bool),
    ∃ (v K : ℕ) (G : SimpleGraph (Fin v)) (w : Fin v → ℕ)
      (p : Fin n × Fin n → Fin v) (I O : Finset (Fin v))
      (D A : Fin (t+1) → Finset (Fin v)),
      Function.Injective p ∧ (∀ i j c, p (j,c) ∉ D i) ∧
      (∀ i, (D i).card ≤ h i) ∧
      (∀ i, i ≠ 0 →
        (∀ j c, p (j,c) ∈ A i ↔ j ∈ rows i) ∧
        ∀ x y, G.Adj x y → x ∉ D i → y ∉ D i → (x ∈ A i ↔ y ∈ A i)) ∧
      (clean = true → I = ∅ ∧ O = ∅ ∧ (∀ x, 0 < w x) ∧ (∀ z, w (p z) = 1) ∧
        ∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧
      let cover := fun C : Finset (Fin v) => ∀ x y, G.Adj x y → x ∈ C ∨ y ∈ C
      (∃ C, cover C ∧ C.sum w = K) ∧ (∀ C, cover C → K ≤ C.sum w) ∧
      ∀ X, value X = (Finset.univ.filter (fun C : Finset (Fin v) =>
        cover C ∧ C.sum w = K ∧ I ⊆ C ∧ Disjoint C O ∧
        ∀ z, z ∈ X ↔ p z ∈ C)).card := by
  intro clean
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let E : Finset V ≃ Finset (Fin (Fintype.card V)) := e.finsetCongr
  have hmem : ∀ (S : Finset V) (x : Fin (Fintype.card V)), x ∈ E S ↔ e.symm x ∈ S := by
    intro S x
    simp [E, Finset.mem_map_equiv]
  have hmem' : ∀ (S : Finset V) (a : V), e a ∈ E S ↔ a ∈ S := by
    intro S a
    rw [hmem, e.symm_apply_apply]
  have hsum : ∀ S : Finset V, (E S).sum (fun x => w (e.symm x)) = S.sum w := by
    intro S
    simp [E, Finset.sum_map]
  have hcov : ∀ S : Finset V,
      (∀ x y, (G.comap e.symm).Adj x y → x ∈ E S ∨ y ∈ E S) ↔
        (∀ x y, G.Adj x y → x ∈ S ∨ y ∈ S) := by
    intro S
    constructor
    · intro hc x y ha
      have := hc (e x) (e y) (by simpa using ha)
      rwa [hmem', hmem'] at this
    · intro hc x y ha
      rw [hmem, hmem]
      exact hc _ _ ha
  refine ⟨Fintype.card V, K, G.comap e.symm, fun x => w (e.symm x), fun z => e (p z), ∅, ∅,
    fun i => E (D i), fun i => E (A i), e.injective.comp hp, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j c
    rw [hmem']
    exact hpD i j c
  · intro i
    simpa [E] using hD i
  · intro i hi
    refine ⟨fun j c => ?_, fun x y ha hx hy => ?_⟩
    · rw [hmem']
      exact (hA i hi).1 j c
    · rw [hmem] at hx hy ⊢
      rw [hmem]
      exact (hA i hi).2 _ _ ha hx hy
  · intro _
    refine ⟨rfl, rfl, fun x => hw _, fun z => by simpa using hwp z, fun i j hij => ?_⟩
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [hmem] at hx hx'
    exact Finset.disjoint_left.1 (hdis i j hij) hx hx'
  · intro cover
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨C, hc, hs⟩ := hex
      exact ⟨E C, (hcov C).2 hc, (hsum C).trans hs⟩
    · intro C hc
      obtain ⟨S, rfl⟩ := E.surjective C
      rw [hsum]
      exact hmin S ((hcov S).1 hc)
    · intro X
      rw [hval]
      refine Finset.card_equiv E (fun C => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, cover, hcov, hsum, hmem',
        Finset.empty_subset, Finset.disjoint_empty_right]

lemma build (par : Fin (t+1) → Fin (t+1)) (home : Fin n → Fin (t+1)) (h : Fin (t+1) → ℕ)
    (entry : Fin n → Fin n → ℕ) (h0 : par 0 = 0) (hpar : ∀ i, i ≠ 0 → par i < i)
    (hh0 : h 0 = 0) (hgood : ∃ π : Equiv.Perm (Fin n), ∀ j, 0 < entry j (π j))
    (rows : Fin (t+1) → Finset (Fin n)) (hrows : ∀ i j, j ∈ rows i ↔ Sub par i (home j))
    (live : Fin (t+1) → Finset (Finset (Fin n)))
    (hlive : ∀ i (π : Equiv.Perm (Fin n)), (∀ j, 0 < entry j (π j)) → img par home π i ∈ live i)
    (hbound : ∀ i, i ≠ 0 → (live i).card ≤ 2 ^ h i)
    (value : Finset (Fin n × Fin n) → ℕ)
    (hvalue : ∀ X, value X = pmsum entry X) :
    ∀ (clean : Bool),
    ∃ (v K : ℕ) (G : SimpleGraph (Fin v)) (w : Fin v → ℕ)
      (p : Fin n × Fin n → Fin v) (I O : Finset (Fin v))
      (D A : Fin (t+1) → Finset (Fin v)),
      Function.Injective p ∧ (∀ i j c, p (j,c) ∉ D i) ∧
      (∀ i, (D i).card ≤ h i) ∧
      (∀ i, i ≠ 0 →
        (∀ j c, p (j,c) ∈ A i ↔ j ∈ rows i) ∧
        ∀ x y, G.Adj x y → x ∉ D i → y ∉ D i → (x ∈ A i ↔ y ∈ A i)) ∧
      (clean = true → I = ∅ ∧ O = ∅ ∧ (∀ x, 0 < w x) ∧ (∀ z, w (p z) = 1) ∧
        ∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧
      let cover := fun C : Finset (Fin v) => ∀ x y, G.Adj x y → x ∈ C ∨ y ∈ C
      (∃ C, cover C ∧ C.sum w = K) ∧ (∀ C, cover C → K ≤ C.sum w) ∧
      ∀ X, value X = (Finset.univ.filter (fun C : Finset (Fin v) =>
        cover C ∧ C.sum w = K ∧ I ⊆ C ∧ Disjoint C O ∧
        ∀ z, z ∈ X ↔ p z ∈ C)).card := by
  have hcodes : ∀ c : Fin (t+1), ∃ code : Finset (Fin n) → Fin (h c) → Bool,
      c ≠ 0 → ∀ A ∈ live c, ∀ B ∈ live c, code A = code B → A = B := by
    intro c
    by_cases hc : c = 0
    · exact ⟨fun _ _ => false, fun h => absurd hc h⟩
    have hle : Fintype.card (live c) ≤ Fintype.card (Fin (h c) → Bool) := by
      rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact hbound c hc
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hle
    refine ⟨fun A => if hA : A ∈ live c then emb ⟨A, hA⟩ else fun _ => false,
      fun _ A hA B hB he => ?_⟩
    simp only [dif_pos hA, dif_pos hB] at he
    exact congrArg Subtype.val (emb.injective he)
  choose code hcode' using hcodes
  let T := Tg n h
  let total := ∑ x : Vert par home h entry live, wv par home h entry live x
  have hsplit : ∀ C : Finset (Vert par home h entry live),
      ∑ x ∈ C, wv par home h entry live x + ∑ x ∈ Cᶜ, wv par home h entry live x = total :=
    fun C => Finset.sum_add_sum_compl C _
  obtain ⟨π0, hπ0⟩ := hgood
  have hpos : ∀ k : Fin (t+1), 0 < ∏ j : Rw home k, entry j.1 (π0 j.1) :=
    fun k => Finset.prod_pos (fun j _ => hπ0 j.1)
  let σ0 := mk par home entry live h0 hpar hlive π0 (fun k => ⟨0, hpos k⟩)
  have hσ0 : Cons par home entry live σ0 := mk_cons par home entry live h0 hpar hlive _ _
  have hex : ∀ σ, Cons par home entry live σ →
      Cover par home h entry live code (Sset par home h entry live code σ)ᶜ ∧
      ∑ x ∈ (Sset par home h entry live code σ)ᶜ, wv par home h entry live x = total - T := by
    intro σ hc
    constructor
    · rw [cover_iff, compl_compl]
      exact indep_Sset par home h entry live code σ hc
    · have h1 := hsplit (Sset par home h entry live code σ)
      rw [weight_Sset] at h1
      change T + _ = total at h1
      omega
  have hTle : T ≤ total := by
    have h1 := hsplit (Sset par home h entry live code σ0)
    rw [weight_Sset] at h1
    change T + _ = total at h1
    omega
  refine transport (V := Vert par home h entry live) home h rows value (total - T)
    (Gr par home h entry live code) (fun x => wv par home h entry live x)
    (pn par home h entry live)
    (Dset par home h entry live) (Aset par home h entry live)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a b hab
    exact Sum.inl_injective (Sum.inr_injective hab)
  · intro i j c hm
    obtain ⟨b, _, hb⟩ := Finset.mem_image.1 hm
    simp [bt, pn] at hb
  · intro i
    refine le_trans Finset.card_image_le ?_
    simp
  · intro i _
    constructor
    · intro j c
      rw [hrows, Aset, Finset.mem_filter]
      exact and_iff_right (Finset.mem_univ _)
    · intro x y ha hx hy
      simp only [Aset, Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨_, hr | hr⟩ := ha
      · exact rel_side par home h entry live code x y hr i hx hy
      · exact (rel_side par home h entry live code y x hr i hy hx).symm
  · rintro (a | z | y)
    · simp [wv, Wg]
    · simp [wv]
    · simp only [wv, Wg]
      split_ifs <;> omega
  · intro z
    rfl
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b', _, hb⟩ := Finset.mem_image.1 hx'
    simp only [bt, Sum.inr.injEq, Sigma.mk.inj_iff] at hb
    exact hij hb.1.symm
  · exact ⟨_, hex σ0 hσ0⟩
  · intro C hC
    have hI := (cover_iff par home h entry live code C).1 hC
    have h1 := (upper par home h entry live code Cᶜ hI).1
    have h2 := hsplit C
    change ∑ x ∈ Cᶜ, wv par home h entry live x ≤ T at h1
    change total - T ≤ ∑ x ∈ C, wv par home h entry live x
    omega
  · intro X
    have hcnt : value X = (Sols par home entry live X).card := by
      rw [hvalue, count par home entry live h0 hpar hlive X]
      unfold pmsum
      congr!
    rw [hcnt]
    have hcode : ∀ c, c ≠ 0 → ∀ A ∈ live c, ∀ B ∈ live c, code c A = code c B → A = B := hcode'
    refine Finset.card_bij (fun σ _ => (Sset par home h entry live code σ)ᶜ) ?_ ?_ ?_
    · intro σ hσ
      rw [Sols, Finset.mem_filter] at hσ
      obtain ⟨_, hc, hX⟩ := hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(hex σ hc).1, (hex σ hc).2, fun z => ?_⟩
      rw [Finset.mem_compl, mem_Sset]
      simp only [pn, InS, not_not]
      exact hX z.1 z.2
    · intro σ _ σ' _ he
      have he' := compl_injective he
      funext k
      have hm : nd par home h entry live k (σ k) ∈ Sset par home h entry live code σ' := by
        rw [← he', mem_Sset]
        exact rfl
      rw [mem_Sset] at hm
      exact hm
    · intro C hC
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
      obtain ⟨hc, hw, hX⟩ := hC
      have hI := (cover_iff par home h entry live code C).1 hc
      have hW : ∑ x ∈ Cᶜ, wv par home h entry live x = T := by
        have h2 := hsplit C
        omega
      obtain ⟨σ, hσ, hS⟩ := extract par home h entry live code hcode Cᶜ hI hW
      have hCS : (Sset par home h entry live code σ)ᶜ = C := by rw [← hS, compl_compl]
      refine ⟨σ, ?_, hCS⟩
      rw [Sols, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hσ, fun j c => ?_⟩
      rw [hX, ← hCS, Finset.mem_compl, mem_Sset]
      simp only [pn, InS, not_not]

lemma exists_perm (R W : Finset (Fin n)) (hc : R.card = W.card) :
    ∃ π : Equiv.Perm (Fin n), R.image π = W := by
  let e : {x // x ∈ R} ≃ {x // x ∈ W} := Finset.equivOfCardEq hc
  refine ⟨e.extendSubtype, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact e.extendSubtype_mem x hx
  · rw [Finset.card_image_of_injective _ e.extendSubtype.injective, hc]

lemma lower {V : Type} [Fintype V] (entry : Fin n → Fin n → ℕ) (rows : Finset (Fin n))
    (live : Finset (Finset (Fin n))) (m : ℕ) (value : Finset (Fin n × Fin n) → ℕ)
    (hlive : ∀ W ∈ live, ∃ π : Equiv.Perm (Fin n), (∀ j, 0 < entry j (π j)) ∧
      ∀ x, x ∈ W ↔ ∃ j ∈ rows, π j = x)
    (hvalue : ∀ X, value X = pmsum entry X)
    (G : SimpleGraph V) (w : V → ℕ) (p : Fin n × Fin n → V) (I O D A : Finset V) (K : ℕ)
    (hD : D.card ≤ m) (hA : ∀ j c, p (j,c) ∈ A ↔ j ∈ rows)
    (hsep : ∀ x y, G.Adj x y → x ∉ D → y ∉ D → (x ∈ A ↔ y ∈ A))
    (hmin : ∀ C : Finset V, (∀ x y, G.Adj x y → x ∈ C ∨ y ∈ C) → K ≤ C.sum w)
    (hval : ∀ X, value X = (Finset.univ.filter (fun C : Finset V =>
      (∀ x y, G.Adj x y → x ∈ C ∨ y ∈ C) ∧ C.sum w = K ∧ I ⊆ C ∧ Disjoint C O ∧
        ∀ z, z ∈ X ↔ p z ∈ C)).card) :
    live.card ≤ 2 ^ m := by
  let graph : Equiv.Perm (Fin n) → Finset (Fin n × Fin n) :=
    fun π => Finset.univ.image (fun j => (j, π j))
  have mem_graph : ∀ π j c, (j, c) ∈ graph π ↔ π j = c := by
    intro π j c
    simp [graph]
  have hcov : ∀ W ∈ live, ∃ π : Equiv.Perm (Fin n), (∀ x, x ∈ W ↔ ∃ j ∈ rows, π j = x) ∧
      ∃ C : Finset V, (∀ x y, G.Adj x y → x ∈ C ∨ y ∈ C) ∧ C.sum w = K ∧ I ⊆ C ∧
        Disjoint C O ∧ ∀ z, z ∈ graph π ↔ p z ∈ C := by
    intro W hW
    obtain ⟨π, hg, he⟩ := hlive W hW
    refine ⟨π, he, ?_⟩
    have hpos : 0 < value (graph π) := by
      rw [hvalue]
      unfold pmsum
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ π))
      rw [if_pos (mem_graph π)]
      exact Finset.prod_pos (fun j _ => hg j)
    rw [hval] at hpos
    obtain ⟨C, hC⟩ := Finset.card_pos.1 hpos
    exact ⟨C, (Finset.mem_filter.1 hC).2⟩
  choose! π hπ C hC using hcov
  have key : Set.InjOn (fun W => C W ∩ D) live := by
    intro a ha b hb he
    have ha' : a ∈ live := ha
    have hb' : b ∈ live := hb
    obtain ⟨c1, s1, i1, o1, z1⟩ := hC a ha'
    obtain ⟨c2, s2, i2, o2, z2⟩ := hC b hb'
    have agree : ∀ x ∈ D, (x ∈ C a ↔ x ∈ C b) := by
      intro x hx
      have := Finset.ext_iff.1 he x
      simpa [hx] using this
    let X1 := (C a ∩ A) ∪ (C b \ A)
    let X2 := (C b ∩ A) ∪ (C a \ A)
    have m1 : ∀ x, x ∈ X1 ↔ (x ∈ C a ∧ x ∈ A) ∨ (x ∈ C b ∧ x ∉ A) := by
      intro x
      simp [X1]
    have m2 : ∀ x, x ∈ X2 ↔ (x ∈ C b ∧ x ∈ A) ∨ (x ∈ C a ∧ x ∉ A) := by
      intro x
      simp [X2]
    have both : ∀ x, x ∈ C a → x ∈ C b → x ∈ X1 ∧ x ∈ X2 := by
      intro x x1 x2
      rw [m1, m2]
      by_cases hx : x ∈ A
      · exact ⟨Or.inl ⟨x1, hx⟩, Or.inl ⟨x2, hx⟩⟩
      · exact ⟨Or.inr ⟨x2, hx⟩, Or.inr ⟨x1, hx⟩⟩
    have cross : ∀ x y, G.Adj x y → (x ∈ X1 ∨ y ∈ X1) ∧ (x ∈ X2 ∨ y ∈ X2) := by
      intro x y hxy
      have inD : ∀ x y, G.Adj x y → x ∈ D → (x ∈ X1 ∨ y ∈ X1) ∧ (x ∈ X2 ∨ y ∈ X2) := by
        intro x y hxy hx
        by_cases hxa : x ∈ C a
        · have := both x hxa ((agree x hx).1 hxa)
          exact ⟨Or.inl this.1, Or.inl this.2⟩
        · have hxb : x ∉ C b := fun h => hxa ((agree x hx).2 h)
          have ya := (c1 x y hxy).resolve_left hxa
          have yb := (c2 x y hxy).resolve_left hxb
          have := both y ya yb
          exact ⟨Or.inr this.1, Or.inr this.2⟩
      by_cases hx : x ∈ D
      · exact inD x y hxy hx
      by_cases hy : y ∈ D
      · have := inD y x hxy.symm hy
        exact ⟨this.1.symm, this.2.symm⟩
      have hs := hsep x y hxy hx hy
      simp only [m1, m2]
      by_cases hxA : x ∈ A
      · have hyA := hs.1 hxA
        constructor
        · rcases c1 x y hxy with h | h
          · exact Or.inl (Or.inl ⟨h, hxA⟩)
          · exact Or.inr (Or.inl ⟨h, hyA⟩)
        · rcases c2 x y hxy with h | h
          · exact Or.inl (Or.inl ⟨h, hxA⟩)
          · exact Or.inr (Or.inl ⟨h, hyA⟩)
      · have hyA : y ∉ A := fun h => hxA (hs.2 h)
        constructor
        · rcases c2 x y hxy with h | h
          · exact Or.inl (Or.inr ⟨h, hxA⟩)
          · exact Or.inr (Or.inr ⟨h, hyA⟩)
        · rcases c1 x y hxy with h | h
          · exact Or.inl (Or.inr ⟨h, hxA⟩)
          · exact Or.inr (Or.inr ⟨h, hyA⟩)
    have hsum : X1.sum w + X2.sum w = (C a).sum w + (C b).sum w := by
      have d1 : Disjoint (C a ∩ A) (C b \ A) :=
        Finset.disjoint_left.2 (fun x h h' => (Finset.mem_sdiff.1 h').2 (Finset.mem_inter.1 h).2)
      have d2 : Disjoint (C b ∩ A) (C a \ A) :=
        Finset.disjoint_left.2 (fun x h h' => (Finset.mem_sdiff.1 h').2 (Finset.mem_inter.1 h).2)
      rw [Finset.sum_union d1, Finset.sum_union d2]
      have e1 : (C a ∩ A).sum w + (C a \ A).sum w = (C a).sum w :=
        Finset.sum_inter_add_sum_sdiff (C a) A w
      have e2 : (C b ∩ A).sum w + (C b \ A).sum w = (C b).sum w :=
        Finset.sum_inter_add_sum_sdiff (C b) A w
      change (C a ∩ A).sum w + (C b \ A).sum w + ((C b ∩ A).sum w + (C a \ A).sum w) =
        (C a).sum w + (C b).sum w
      omega
    have k1 := hmin X1 (fun x y h => (cross x y h).1)
    have k2 := hmin X2 (fun x y h => (cross x y h).2)
    have w1 : X1.sum w = K := by omega
    let Z := (graph (π a)).filter (fun z => z.1 ∈ rows) ∪
      (graph (π b)).filter (fun z => z.1 ∉ rows)
    have hpos : 0 < value Z := by
      rw [hval]
      refine Finset.card_pos.2 ⟨X1, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        fun x y h => (cross x y h).1, w1, ?_, ?_, ?_⟩⟩
      · intro x hx
        exact (both x (i1 hx) (i2 hx)).1
      · rw [Finset.disjoint_left]
        intro x hx hxO
        rcases (m1 x).1 hx with h | h
        · exact Finset.disjoint_left.1 o1 h.1 hxO
        · exact Finset.disjoint_left.1 o2 h.1 hxO
      · rintro ⟨j, c⟩
        rw [m1, ← z1, ← z2, hA]
        simp [Z]
    rw [hvalue] at hpos
    unfold pmsum at hpos
    obtain ⟨σ, _, hσ⟩ := Finset.sum_pos_iff.1 hpos
    have hσZ : ∀ j c, (j, c) ∈ Z ↔ σ j = c := by
      by_contra hn
      rw [if_neg hn] at hσ
      exact lt_irrefl _ hσ
    have sa : ∀ j ∈ rows, σ j = π a j := by
      intro j hj
      refine (hσZ j (π a j)).1 (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨?_, hj⟩))
      rw [mem_graph]
    have sb : ∀ j, j ∉ rows → σ j = π b j := by
      intro j hj
      refine (hσZ j (π b j)).1 (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨?_, hj⟩))
      rw [mem_graph]
    have char : ∀ (W : Finset (Fin n)) (τ : Equiv.Perm (Fin n)),
        (∀ x, x ∈ W ↔ ∃ j ∈ rows, τ j = x) → ∀ x, x ∈ W ↔ τ.symm x ∈ rows := by
      intro W τ h x
      rw [h]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rwa [Equiv.symm_apply_apply]
      · intro hx
        exact ⟨_, hx, τ.apply_symm_apply x⟩
    ext x
    have ea := char a (π a) (hπ a ha')
    have eb := char b (π b) (hπ b hb')
    constructor
    · intro hx
      have r := (ea x).1 hx
      by_contra hxb
      have r' : (π b).symm x ∉ rows := fun h => hxb ((eb x).2 h)
      have h1 : σ ((π a).symm x) = x := by rw [sa _ r, Equiv.apply_symm_apply]
      have h2 : σ ((π b).symm x) = x := by rw [sb _ r', Equiv.apply_symm_apply]
      exact r' (σ.injective (h1.trans h2.symm) ▸ r)
    · intro hx
      have r := (eb x).1 hx
      by_contra hxa
      have r' : (π a).symm x ∉ rows := fun h => hxa ((ea x).2 h)
      -- the rows outside carry the same column set
      have himg : rows.image σ = rows.image (π a) :=
        Finset.image_congr (fun j hj => sa j hj)
      have hxs : σ.symm x ∉ rows := by
        intro h
        have : x ∈ rows.image σ := Finset.mem_image.2 ⟨_, h, σ.apply_symm_apply x⟩
        rw [himg] at this
        obtain ⟨j, hj, e⟩ := Finset.mem_image.1 this
        exact hxa ((hπ a ha' x).2 ⟨j, hj, e⟩)
      have h1 : π b (σ.symm x) = x := by rw [← sb _ hxs, Equiv.apply_symm_apply]
      have h2 : σ.symm x = (π b).symm x := by
        rw [Equiv.eq_symm_apply]
        exact h1
      exact hxs (h2 ▸ r)
  calc live.card ≤ D.powerset.card :=
        Finset.card_le_card_of_injOn (fun W => C W ∩ D)
          (fun W _ => Finset.mem_powerset.2 Finset.inter_subset_right) key
    _ = 2 ^ D.card := Finset.card_powerset D
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hD

end

end PEqualNP.Outside.L_lib_1598

theorem PEqualNP.Outside.L_lib_1598 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n t : Nat),
  let J := Fin (t+1)
  ∀ (par : J → J) (home : Fin n → J) (h : J → Nat) (entry : Fin n → Fin n → Nat),
  par 0 = 0 → (∀ i, i ≠ 0 → par i < i) → h 0 = 0 →
  let good := fun π : Equiv.Perm (Fin n) => ∀ j, 0 < entry j (π j)
  (∃ π, good π) →
  let rows := fun i : J => Finset.univ.filter (fun j : Fin n => ∃ m : Nat, (par^[m]) (home j) = i)
  let live := fun i : J => Finset.univ.filter (fun U : Finset (Fin n) =>
    ∃ π : Equiv.Perm (Fin n), good π ∧ (rows i).image (fun j => π j) = U)
  let value := fun X : Finset (Fin n × Fin n) => ∑ π : Equiv.Perm (Fin n),
    if (∀ j c, (j,c) ∈ X ↔ π j = c) then ∏ j, entry j (π j) else 0
  let bound := ∀ i : J, i ≠ 0 → (live i).card ≤ 2 ^ h i
  let host := fun (clean : Bool) =>
    ∃ (v K : Nat) (G : SimpleGraph (Fin v)) (w : Fin v → Nat)
      (p : Fin n × Fin n → Fin v) (I O : Finset (Fin v))
      (D A : J → Finset (Fin v)),
      Function.Injective p ∧ (∀ i j c, p (j,c) ∉ D i) ∧
      (∀ i, (D i).card ≤ h i) ∧
      (∀ i, i ≠ 0 →
        (∀ j c, p (j,c) ∈ A i ↔ j ∈ rows i) ∧
        ∀ x y, G.Adj x y → x ∉ D i → y ∉ D i → (x ∈ A i ↔ y ∈ A i)) ∧
      (clean = true → I = ∅ ∧ O = ∅ ∧ (∀ x, 0 < w x) ∧ (∀ z, w (p z) = 1) ∧
        ∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧
      let cover := fun C : Finset (Fin v) => ∀ x y, G.Adj x y → x ∈ C ∨ y ∈ C
      (∃ C, cover C ∧ C.sum w = K) ∧ (∀ C, cover C → K ≤ C.sum w) ∧
      ∀ X, value X = (Finset.univ.filter (fun C : Finset (Fin v) =>
        cover C ∧ C.sum w = K ∧ I ⊆ C ∧ Disjoint C O ∧
        ∀ z, z ∈ X ↔ p z ∈ C)).card
  (host false ↔ bound) ∧ (bound → host true) ∧
    ((∀ j c, 0 < entry j c) → ∀ i, (live i).card = Nat.choose n (rows i).card)) := by
  intro n t J par home h entry h0 hpar hh0 good hgood rows live value bound host
  have hrows : ∀ i j, j ∈ rows i ↔ PEqualNP.Outside.L_lib_1598.Sub par i (home j) := by
    intro i j
    simp [rows, PEqualNP.Outside.L_lib_1598.Sub]
  have hlive : ∀ i U, U ∈ live i ↔
      ∃ π : Equiv.Perm (Fin n), good π ∧ ∀ x, x ∈ U ↔ ∃ j ∈ rows i, π j = x := by
    intro i U
    simp only [live, Finset.mem_filter, Finset.mem_univ, true_and]
    refine exists_congr (fun π => and_congr_right (fun _ => ?_))
    constructor
    · intro he x
      simp [← he]
    · intro he
      ext x
      simp [he]
  have hbuild : bound → ∀ clean, host clean := by
    intro hb clean
    have himg : ∀ i (π : Equiv.Perm (Fin n)), (∀ j, 0 < entry j (π j)) →
        PEqualNP.Outside.L_lib_1598.img par home π i ∈ live i := by
      intro i π hg
      rw [hlive]
      refine ⟨π, hg, fun x => ?_⟩
      rw [PEqualNP.Outside.L_lib_1598.mem_img]
      simp only [hrows]
    have hv : ∀ X, value X = PEqualNP.Outside.L_lib_1598.pmsum entry X := by
      intro X
      unfold PEqualNP.Outside.L_lib_1598.pmsum
      simp only [value]
      congr!
    obtain ⟨v, K, G, w, p, I, O, D, A, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      PEqualNP.Outside.L_lib_1598.build par home h entry h0 hpar hh0 hgood rows hrows
        live himg hb value hv clean
    refine ⟨v, K, G, w, p, I, O, D, A, h1, h2, h3, h4, h5, h6, h7, fun X => ?_⟩
    rw [h8 X]
    congr!
  have hlow : host false → bound := by
    intro hh i hi
    obtain ⟨v, K, G, w, p, I, O, D, A, _, _, hD, hA, _, hrest⟩ := hh
    obtain ⟨_, hmin, hval⟩ := hrest
    refine PEqualNP.Outside.L_lib_1598.lower entry (rows i) (live i) (h i) value ?_ ?_
      G w p I O (D i) (A i) K (hD i) (hA i hi).1 (hA i hi).2 hmin ?_
    · intro U hU
      obtain ⟨π, hg, he⟩ := (hlive i U).1 hU
      exact ⟨π, hg, he⟩
    · intro X
      unfold PEqualNP.Outside.L_lib_1598.pmsum
      simp only [value]
      congr!
    · intro X
      rw [hval X]
      congr!
  refine ⟨⟨hlow, fun hb => hbuild hb false⟩, fun hb => hbuild hb true, ?_⟩
  intro hall i
  have : live i = Finset.univ.powersetCard (rows i).card := by
    ext U
    rw [hlive, Finset.mem_powersetCard]
    constructor
    · rintro ⟨π, _, he⟩
      have : U = (rows i).image π := by
        ext x
        rw [he, Finset.mem_image]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [this, Finset.card_image_of_injective _ π.injective]
    · rintro ⟨_, hc⟩
      obtain ⟨π, hπ⟩ := PEqualNP.Outside.L_lib_1598.exists_perm (rows i) U hc.symm
      refine ⟨π, fun j => hall _ _, fun x => ?_⟩
      rw [← hπ, Finset.mem_image]
  rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
