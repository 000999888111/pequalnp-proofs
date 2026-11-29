import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1815

open Finset

theorem tt (x : ZMod 2) : x + x = 0 := by revert x; decide

theorem z2 (a b : ZMod 2) : a = b ↔ a + b = 0 := by revert a b; decide

theorem z1 (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by revert x; decide

theorem zc (k : ℕ) : (if k % 2 = 1 then (1 : ZMod 2) else 0) = (k : ZMod 2) := by
  rw [← ZMod.natCast_mod k 2]
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> rw [h] <;> rfl

theorem ssum {α : Type*} [Fintype α] [DecidableEq α] (A B : Finset α) (f : α → ZMod 2) :
    ∑ z ∈ symmDiff A B, f z = ∑ z ∈ A, f z + ∑ z ∈ B, f z := by
  rw [← sum_filter_add_sum_filter_not A (· ∈ B), ← sum_filter_add_sum_filter_not B (· ∈ A)]
  have e : symmDiff A B = A.filter (· ∉ B) ∪ B.filter (· ∉ A) := by
    ext z; simp [mem_symmDiff]
  rw [e, sum_union]
  · have : A.filter (· ∈ B) = B.filter (· ∈ A) := by ext z; simp [and_comm]
    rw [this]
    generalize ∑ z ∈ A.filter (· ∉ B), f z = p
    generalize ∑ z ∈ B.filter (· ∉ A), f z = q
    generalize ∑ z ∈ B.filter (· ∈ A), f z = r
    have := tt r
    linear_combination -this
  · rw [disjoint_left]; intro z h1 h2; simp at h1 h2; exact h1.2 h2.1

theorem cs {α : Type*} [Fintype α] [DecidableEq α] (X Y : Finset α) :
    ((symmDiff X Y).card : ZMod 2) = X.card + Y.card := by
  have h := ssum X Y (fun _ => 1)
  simpa using h

def uu {n : ℕ} (U : Finset (Fin n)) (z : Fin n) : ZMod 2 := if z ∈ U then 1 else 0

def bb {n : ℕ} (σ : Equiv.Perm (Fin n)) (U : Finset (Fin n)) (z : Fin n) : ZMod 2 :=
  uu U z + uu U (σ.symm z)

theorem uu_sd {n : ℕ} (U V : Finset (Fin n)) (z : Fin n) :
    uu (symmDiff U V) z = uu U z + uu V z := by
  unfold uu
  by_cases h1 : z ∈ U <;> by_cases h2 : z ∈ V <;> simp [mem_symmDiff, h1, h2] <;> decide

theorem bb_sd {n : ℕ} (σ : Equiv.Perm (Fin n)) (U V : Finset (Fin n)) (z : Fin n) :
    bb σ (symmDiff U V) z = bb σ U z + bb σ V z := by
  unfold bb; rw [uu_sd, uu_sd]; ring

theorem pl {n : ℕ} {inst : DecidableEq (Fin n)} (σ : Equiv.Perm (Fin n)) (U C : Finset (Fin n)) :
    (U ∩ C).card % 2 = ((U.image (fun i => σ i)) ∩ C).card % 2 ↔ ∑ z ∈ C, bb σ U z = 0 := by
  rw [← ZMod.natCast_eq_natCast_iff', z2]
  have h1 : ((U ∩ C).card : ZMod 2) = ∑ z ∈ C, uu U z := by
    simp only [uu]
    simp
    congr 2; ext; simp [and_comm]
  have h2 : ((U.image (fun i => σ i) ∩ C).card : ZMod 2) = ∑ z ∈ C, uu U (σ.symm z) := by
    have : U.image (fun i => σ i) ∩ C = C.filter (fun z => σ.symm z ∈ U) := by
      ext z; simp only [mem_inter, mem_image, mem_filter]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hc⟩; exact ⟨hc, by simpa using ha⟩
      · rintro ⟨hc, ha⟩; exact ⟨⟨_, ha, by simp⟩, hc⟩
    rw [this, Finset.natCast_card_filter]
    refine Finset.sum_congr rfl (fun z _ => ?_); unfold uu; congr
  rw [h1, h2, ← Finset.sum_add_distrib]
  rfl

section gen

variable {β κ : Type*} [Fintype β] [DecidableEq β] [DecidableEq κ]

def sol (Φ : κ → Finset β → ZMod 2) (K : Finset κ) : Finset (Finset β) :=
  univ.filter (fun A => ∀ k ∈ K, Φ k A = 0)

def ind (Φ : κ → Finset β → ZMod 2) (K : Finset κ) : Prop :=
  ∀ k ∈ K, ∃ A, (∀ k' ∈ K, k' ≠ k → Φ k' A = 0) ∧ Φ k A ≠ 0

theorem g3 (Φ : κ → Finset β → ZMod 2)
    (hΦ : ∀ k A B, Φ k (symmDiff A B) = Φ k A + Φ k B) (K : Finset κ) (hK : ind Φ K) :
    (sol Φ K).card * 2 ^ K.card = 2 ^ Fintype.card β := by
  induction K using Finset.induction_on with
  | empty =>
    have : sol Φ ∅ = univ := by ext A; simp [sol]
    rw [this, card_univ, Fintype.card_finset]; simp
  | insert k K0 hk ih =>
    have hK0 : ind Φ K0 := by
      intro k' hk'
      obtain ⟨A, h1, h2⟩ := hK k' (mem_insert_of_mem hk')
      exact ⟨A, fun k'' hk'' hne => h1 k'' (mem_insert_of_mem hk'') hne, h2⟩
    obtain ⟨A1, hA1, hA1k⟩ := hK k (mem_insert_self k K0)
    have e1 : (sol Φ K0).filter (fun A => Φ k A = 0) = sol Φ (insert k K0) := by
      ext A; simp only [sol, mem_filter, mem_univ, true_and, mem_insert, forall_eq_or_imp]
      tauto
    have e2 : ((sol Φ K0).filter (fun A => ¬ Φ k A = 0)).card = (sol Φ (insert k K0)).card := by
      rw [← e1]
      apply card_bij' (fun A _ => symmDiff A A1) (fun A _ => symmDiff A A1)
      · intro A hA
        simp only [sol, mem_filter, mem_univ, true_and] at hA ⊢
        refine ⟨fun k' hk' => ?_, ?_⟩
        · rw [hΦ, hA.1 k' hk', hA1 k' (mem_insert_of_mem hk') (by rintro rfl; exact hk hk')]; rfl
        · rw [hΦ, (z1 _).1 hA.2, (z1 _).1 hA1k]; rfl
      · intro A hA
        simp only [sol, mem_filter, mem_univ, true_and] at hA ⊢
        refine ⟨fun k' hk' => ?_, ?_⟩
        · rw [hΦ, hA.1 k' hk', hA1 k' (mem_insert_of_mem hk') (by rintro rfl; exact hk hk')]; rfl
        · rw [hΦ, hA.2, zero_add]; exact hA1k
      · intro A _; exact symmDiff_symmDiff_cancel_right _ _
      · intro A _; exact symmDiff_symmDiff_cancel_right _ _
    have e3 := card_filter_add_card_filter_not (s := sol Φ K0) (fun A => Φ k A = 0)
    rw [e1, e2] at e3
    rw [card_insert_of_notMem hk, pow_succ, ← ih hK0, ← e3]
    ring

theorem g4 (Φ : κ → Finset β → ZMod 2) (K : Finset κ) :
    ∃ K' ⊆ K, sol Φ K' = sol Φ K ∧ ind Φ K' := by
  have hne : (K.powerset.filter (fun K' => sol Φ K' = sol Φ K)).Nonempty :=
    ⟨K, by simp⟩
  obtain ⟨K', hK', hmin⟩ := exists_min_image _ card hne
  simp only [mem_filter, mem_powerset] at hK'
  refine ⟨K', hK'.1, hK'.2, ?_⟩
  intro k hk
  by_contra hno
  push_neg at hno
  have : sol Φ (K'.erase k) = sol Φ K := by
    rw [← hK'.2]
    ext A; simp only [sol, mem_filter, mem_univ, true_and, mem_erase]
    constructor
    · intro h k' hk'
      by_cases e : k' = k
      · subst e; exact hno A (fun k'' hk'' hne => h k'' ⟨hne, hk''⟩)
      · exact h k' ⟨e, hk'⟩
    · intro h k' hk'; exact h k' hk'.2
  have := hmin (K'.erase k) (by
    simp only [mem_filter, mem_powerset]
    exact ⟨(erase_subset _ _).trans hK'.1, this⟩)
  rw [card_erase_of_mem hk] at this
  have : 0 < K'.card := card_pos.2 ⟨k, hk⟩
  omega

theorem g5 (Φ : κ → Finset β → ZMod 2)
    (hΦ : ∀ k A B, Φ k (symmDiff A B) = Φ k A + Φ k B) (K : Finset κ) :
    2 ^ Fintype.card β ≤ (sol Φ K).card * 2 ^ K.card := by
  obtain ⟨K', h1, h2, h3⟩ := g4 Φ K
  rw [← g3 Φ hΦ K' h3, h2]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (card_le_card h1))

end gen

theorem mp {n : ℕ} {σ : Equiv.Perm (Fin n)} (hT : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y)
    (x : Fin n) : Function.minimalPeriod σ x = n := by
  have hpos : 0 < Function.minimalPeriod σ x := by
    apply Function.IsPeriodicPt.minimalPeriod_pos (orderOf_pos σ)
    show (σ^[orderOf σ]) x = x
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl
  apply le_antisymm
  · have := Finset.card_le_card_of_injOn (fun k => (σ^[k]) x)
      (s := range (Function.minimalPeriod σ x)) (t := univ) (by simp) (by
        intro a ha b hb h
        exact Function.iterate_injOn_Iio_minimalPeriod (by simpa using ha) (by simpa using hb) h)
    simpa using this
  · have : (univ : Finset (Fin n)) ⊆
        (range (Function.minimalPeriod σ x)).image (fun k => (σ^[k]) x) := by
      intro y _
      obtain ⟨j, rfl⟩ := hT x y
      simp only [mem_image, mem_range]
      exact ⟨j % _, Nat.mod_lt _ hpos, Function.iterate_mod_minimalPeriod_eq⟩
    have := (card_le_card this).trans card_image_le
    simpa using this

theorem ite' {n : ℕ} {σ : Equiv.Perm (Fin n)} (hT : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y)
    (x : Fin n) (a b : ℕ) : (σ^[a]) x = (σ^[b]) x ↔ a % n = b % n := by
  have h := mp hT x
  constructor
  · intro e
    have npos : 0 < n := Fin.pos x
    rw [← Function.iterate_mod_minimalPeriod_eq (n := a),
      ← Function.iterate_mod_minimalPeriod_eq (n := b), h] at e
    exact Function.iterate_injOn_Iio_minimalPeriod (by rw [h]; exact Nat.mod_lt _ npos)
      (by rw [h]; exact Nat.mod_lt _ npos) e
  · intro e
    rw [← Function.iterate_mod_minimalPeriod_eq (n := a),
      ← Function.iterate_mod_minimalPeriod_eq (n := b), h, e]

theorem per {n : ℕ} {σ : Equiv.Perm (Fin n)} (hT : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y)
    (x : Fin n) : (σ^[n]) x = x := by
  have := (ite' hT x n 0).2 (by simp)
  simpa using this

theorem red {n : ℕ} {σ : Equiv.Perm (Fin n)} (hT : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y)
    (x : Fin n) (a c m : ℕ) (h : a = c + m * n) : (σ^[a]) x = (σ^[c]) x := by
  subst h
  induction m with
  | zero => simp
  | succ m ih => rw [show c + (m+1) * n = n + (c + m * n) by ring, Function.iterate_add_apply,
      per hT, ih]

theorem rep {n : ℕ} {σ : Equiv.Perm (Fin n)} (hT : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y)
    (x y : Fin n) : ∃ k < n, (σ^[k]) x = y := by
  obtain ⟨j, rfl⟩ := hT x y
  exact ⟨j % n, Nat.mod_lt _ (Fin.pos x), (ite' hT x _ _).2 (Nat.mod_mod _ _)⟩

theorem sy {n : ℕ} {σ : Equiv.Perm (Fin n)} (hT : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y)
    (z : Fin n) : σ.symm z = (σ^[n-1]) z := by
  apply σ.injective
  have npos : 0 < n := Fin.pos z
  rw [Equiv.apply_symm_apply, ← Function.iterate_succ_apply' (f := σ),
    Nat.succ_eq_add_one, Nat.sub_add_cancel npos, per hT]

def dd {n s : ℕ} (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) (x : Fin n) : Finset (Fin s) :=
  symmDiff (F x) (F (σ.symm x))

structure Good (n s m : ℕ) (σ : Equiv.Perm (Fin n)) (w : Fin m → ℕ)
    (F : Fin n → Finset (Fin s)) (B : Fin m → Finset (Fin s)) : Prop where
  cyc : ∀ x y : Fin n, ∃ k, (σ^[k]) x = y
  two : ∀ v, (univ.filter (fun x => F x = v)).card = 2
  dD : ∀ x, (∃ c, dd σ F x = {c}) ∨ ∃ i, dd σ F x = B i
  hU : ∀ c, ∃ x, dd σ F x = {c}
  hB : ∀ i, ∃ x, dd σ F x = B i
  hL : ∀ x i, dd σ F x = B i → (dd σ F (σ x) = B i ↔ dd σ F (σ.symm x) ≠ B i)
  disj : ∀ i j c, c ∈ B i → c ∈ B j → i = j
  card : ∀ i, (B i).card + 1 = w i
  wge : ∀ i, 3 ≤ w i

def Aff {n s : ℕ} (F : Fin n → Finset (Fin s)) : Finset (Finset (Fin n)) :=
  (univ : Finset (Finset (Fin s) × Fin 2)).image
    (fun p => univ.filter (fun x => ((F x ∩ p.1).card + p.2.val) % 2 = 1))

theorem mem_aff {n s : ℕ} (F : Fin n → Finset (Fin s)) (U : Finset (Fin n)) :
    U ∈ Aff F ↔ ∃ (a : Finset (Fin s)) (b : Fin 2), ∀ x, x ∈ U ↔ ((F x ∩ a).card + b.val) % 2 = 1 := by
  simp only [Aff, mem_image, mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨a, b, rfl⟩; exact ⟨a, b, fun x => by simp⟩
  · rintro ⟨a, b, h⟩; exact ⟨a, b, by ext x; simp [h]⟩

theorem affbb {n s : ℕ} (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) (U : Finset (Fin n))
    (a : Finset (Fin s)) (b : Fin 2) (h : ∀ x, x ∈ U ↔ ((F x ∩ a).card + b.val) % 2 = 1) (z : Fin n) :
    bb σ U z = ((dd σ F z ∩ a).card : ZMod 2) := by
  have hu : ∀ x, uu U x = ((F x ∩ a).card : ZMod 2) + (b.val : ZMod 2) := by
    intro x
    unfold uu
    have e := zc ((F x ∩ a).card + b.val)
    push_cast at e
    rw [← e]
    by_cases hx : x ∈ U
    · rw [if_pos hx, if_pos ((h x).1 hx)]
    · rw [if_neg hx, if_neg (fun e => hx ((h x).2 e))]
  unfold bb dd
  rw [hu, hu, inf_symmDiff_distrib_right, cs]
  have := tt (b.val : ZMod 2)
  linear_combination this

theorem aff_card {n s : ℕ} (F : Fin n → Finset (Fin s)) (hs : ∀ v, ∃ x, F x = v) :
    (Aff F).card = 2 ^ (s + 1) := by
  unfold Aff
  rw [card_image_of_injective, card_univ, Fintype.card_prod, Fintype.card_finset,
    Fintype.card_fin, Fintype.card_fin, pow_succ]
  rintro ⟨a, b⟩ ⟨a', b'⟩ e
  simp only at e
  have key : ∀ v, ((v ∩ a).card + b.val) % 2 = 1 ↔ ((v ∩ a').card + b'.val) % 2 = 1 := by
    intro v
    obtain ⟨x, rfl⟩ := hs v
    have := congrArg (fun S => x ∈ S) e
    simpa using this
  have hb : b = b' := by
    have := key ∅
    simp only [empty_inter, card_empty, zero_add] at this
    have := b.isLt; have := b'.isLt
    ext; omega
  subst hb
  have ha : a = a' := by
    ext c
    have := key {c}
    by_cases h1 : c ∈ a <;> by_cases h2 : c ∈ a' <;>
      simp [singleton_inter_of_mem, singleton_inter_of_notMem, h1, h2] at this ⊢ <;> omega
  rw [ha]

theorem cyc_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (hT : ∀ x y : Fin n, ∃ k, (σ^[k]) x = y)
    (U V : Finset (Fin n)) (h : ∀ z, bb σ U z = bb σ V z) :
    U = V ∨ ∀ x, x ∈ U ↔ x ∉ V := by
  have h1 : ∀ y, uu U (σ y) + uu V (σ y) = uu U y + uu V y := by
    intro y
    have := h (σ y)
    unfold bb at this
    rw [Equiv.symm_apply_apply] at this
    have h2 : (2 : ZMod 2) = 0 := rfl
    linear_combination this + (uu V (σ y) - uu U y) * h2
  have h2 : ∀ k y, uu U ((σ^[k]) y) + uu V ((σ^[k]) y) = uu U y + uu V y := by
    intro k y
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', h1, ih]
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨x0⟩⟩
  · left; ext x; exact (IsEmpty.false x).elim
  have h3 : ∀ x, uu U x + uu V x = uu U x0 + uu V x0 := by
    intro x
    obtain ⟨k, rfl⟩ := hT x0 x
    exact h2 k x0
  by_cases e : uu U x0 + uu V x0 = 0
  · left
    ext x
    have := h3 x
    rw [e] at this
    unfold uu at this
    by_cases a1 : x ∈ U <;> by_cases a2 : x ∈ V <;> simp [a1, a2] at this ⊢
  · right
    intro x
    have := h3 x
    rw [(z1 _).1 e] at this
    unfold uu at this
    by_cases a1 : x ∈ U <;> by_cases a2 : x ∈ V <;> simp [a1, a2] at this ⊢

section abs

variable {n s m : ℕ} {σ : Equiv.Perm (Fin n)} {w : Fin m → ℕ}
  {F : Fin n → Finset (Fin s)} {B : Fin m → Finset (Fin s)}

def Ex (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) {ι : Type*} (Q : ι → Finset (Fin n)) : Prop :=
  ∀ U, (∀ j, ∑ z ∈ Q j, bb σ U z = 0) ↔ U ∈ Aff F

theorem Good.bne (G : Good n s m σ w F B) (i : Fin m) : (B i).card ≠ 1 := by
  have := G.card i; have := G.wge i; omega

theorem Good.ne_single (G : Good n s m σ w F B) (i : Fin m) (c : Fin s) : B i ≠ {c} := by
  intro e; have := G.bne i; rw [e, card_singleton] at this; exact this rfl

theorem Good.binj (G : Good n s m σ w F B) (i j : Fin m) (e : B i = B j) : i = j := by
  have : (B i).Nonempty := by
    rw [← card_pos]; have := G.card i; have := G.wge i; omega
  obtain ⟨c, hc⟩ := this
  exact G.disj i j c hc (e ▸ hc)

theorem Good.ddne (G : Good n s m σ w F B) (x : Fin n) : (dd σ F x).Nonempty := by
  rcases G.dD x with ⟨c, h⟩ | ⟨i, h⟩
  · rw [h]; exact singleton_nonempty c
  · rw [h, ← card_pos]; have := G.card i; have := G.wge i; omega

theorem inK (G : Good n s m σ w F B) {ι : Type*} (Q : ι → Finset (Fin n)) (hQ : Ex σ F Q) (j : ι)
    (c : Fin s) : ∑ z ∈ Q j, (if c ∈ dd σ F z then (1 : ZMod 2) else 0) = 0 := by
  have hU : univ.filter (fun x => ((F x ∩ {c}).card + (0 : Fin 2).val) % 2 = 1) ∈ Aff F :=
    (mem_aff _ _).2 ⟨{c}, 0, fun x => by simp⟩
  have := (hQ _).2 hU j
  refine Eq.trans ?_ this
  refine sum_congr rfl (fun z _ => ?_)
  rw [affbb σ F _ {c} 0 (fun x => by simp) z]
  by_cases h : c ∈ dd σ F z
  · simp [h, inter_singleton_of_mem]
  · simp [h, inter_singleton_of_notMem]

theorem memdd (G : Good n s m σ w F B) (i : Fin m) (c : Fin s) (hc : c ∈ B i) (z : Fin n) :
    (if c ∈ dd σ F z then (1 : ZMod 2) else 0) =
      (if dd σ F z = {c} then 1 else 0) + (if dd σ F z = B i then 1 else 0) := by
  rcases G.dD z with ⟨c', h⟩ | ⟨i', h⟩
  · rw [h]
    have h0 : ({c'} : Finset (Fin s)) ≠ B i := fun e => G.ne_single i c' e.symm
    by_cases e : c = c'
    · subst e; simp [h0]
    · have : ({c'} : Finset (Fin s)) ≠ {c} := by simpa [eq_comm] using e
      simp [e, this, h0]
  · rw [h]
    have : B i' ≠ {c} := G.ne_single i' c
    by_cases e : i' = i
    · subst e; simp [hc, this]
    · have h2 : c ∉ B i' := fun h' => e (G.disj i' i c h' hc)
      have h3 : B i' ≠ B i := fun e' => e (G.binj _ _ e')
      simp [h2, this, h3]

theorem blk (G : Good n s m σ w F B) {ι : Type*} (Q : ι → Finset (Fin n)) (hQ : Ex σ F Q) (j : ι)
    (i : Fin m) (h : (Q j).card < w i) :
    ∑ z ∈ Q j, (if dd σ F z = B i then (1 : ZMod 2) else 0) = 0 := by
  by_contra hne
  have hone := (z1 _).1 hne
  have h1 : ∀ c ∈ B i, ∃ z ∈ Q j, dd σ F z = {c} := by
    intro c hc
    have e := inK G Q hQ j c
    simp only [memdd G i c hc, sum_add_distrib, hone] at e
    by_contra hno
    push Not at hno
    rw [sum_eq_zero (fun z hz => by simp [hno z hz])] at e
    exact absurd e (by decide)
  have h2 : ∃ z ∈ Q j, dd σ F z = B i := by
    by_contra hno
    push Not at hno
    exact hne (sum_eq_zero (fun z hz => by simp [hno z hz]))
  have sub : insert (B i) ((B i).image (fun c => ({c} : Finset (Fin s)))) ⊆ (Q j).image (dd σ F) := by
    intro v hv
    rw [mem_insert, mem_image] at hv
    rw [mem_image]
    rcases hv with rfl | ⟨c, hc, rfl⟩
    · exact h2
    · exact h1 c hc
  have c1 := card_le_card sub
  rw [card_insert_of_notMem, card_image_of_injective _ singleton_injective, G.card] at c1
  · have := card_image_le (s := Q j) (f := dd σ F)
    omega
  · rw [mem_image]; rintro ⟨c, _, e⟩; exact G.ne_single i c e.symm

theorem tailb (G : Good n s m σ w F B) {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : ι → Finset (Fin n))
    (hQ : Ex σ F Q) (t : ℕ) :
    (univ.filter (fun i => t < w i)).card ≤ (univ.filter (fun j => t < (Q j).card)).card := by
  let β := {i : Fin m // t < w i}
  let κ := {j : ι // t < (Q j).card}
  let Φ : κ → Finset β → ZMod 2 := fun j L =>
    ∑ i ∈ L, ∑ z ∈ Q j.1, (if dd σ F z = B i.1 then (1 : ZMod 2) else 0)
  have hΦ : ∀ k A B, Φ k (symmDiff A B) = Φ k A + Φ k B := fun k A B => ssum A B _
  have g := g5 Φ hΦ univ
  have cb : Fintype.card β = (univ.filter (fun i => t < w i)).card := Fintype.card_subtype _
  have ck : (univ : Finset κ).card = (univ.filter (fun j => t < (Q j).card)).card := by
    rw [card_univ]; exact Fintype.card_subtype _
  rw [cb, ck] at g
  by_contra hlt
  push Not at hlt
  have h2 : 1 < (sol Φ univ).card := by
    by_contra h
    push Not at h
    have := Nat.mul_le_mul_right (2 ^ (univ.filter (fun j => t < (Q j).card)).card) h
    have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) hlt
    omega
  obtain ⟨L, hL, L', hL', hne⟩ := one_lt_card.1 h2
  obtain ⟨Λ, hΛ, hΛne⟩ : ∃ Λ ∈ sol Φ univ, Λ.Nonempty := by
    by_cases e : L.Nonempty
    · exact ⟨L, hL, e⟩
    · refine ⟨L', hL', ?_⟩
      rw [not_nonempty_iff_eq_empty] at e
      subst e
      exact nonempty_iff_ne_empty.2 (Ne.symm hne)
  simp only [sol, mem_filter, mem_univ, true_and] at hΛ
  let U := univ.filter (fun x => dd σ F x = dd σ F (σ x) ∧ ∃ i ∈ Λ, dd σ F x = B i.1)
  have hsum : ∀ z, ∑ i ∈ Λ, (if dd σ F z = B i.1 then (1 : ZMod 2) else 0) =
      if ∃ i ∈ Λ, dd σ F z = B i.1 then 1 else 0 := by
    intro z
    split_ifs with hz
    · obtain ⟨i0, hi0, e0⟩ := hz
      rw [sum_eq_single i0]
      · simp [e0]
      · intro i _ hi
        have : dd σ F z ≠ B i.1 := by
          rw [e0]; intro e; exact hi (Subtype.ext (G.binj _ _ e).symm)
        simp [this]
      · intro h; exact absurd hi0 h
    · push Not at hz
      exact sum_eq_zero (fun i hi => by simp [hz i hi])
  have hbU : ∀ z, bb σ U z = if ∃ i ∈ Λ, dd σ F z = B i.1 then 1 else 0 := by
    intro z
    unfold bb uu
    have m1 : z ∈ U ↔ dd σ F z = dd σ F (σ z) ∧ ∃ i ∈ Λ, dd σ F z = B i.1 := by simp [U]
    have m2 : σ.symm z ∈ U ↔ dd σ F (σ.symm z) = dd σ F z ∧ ∃ i ∈ Λ, dd σ F (σ.symm z) = B i.1 := by
      simp [U]
    by_cases hz : ∃ i ∈ Λ, dd σ F z = B i.1
    · rw [if_pos hz]
      obtain ⟨i0, hi0, e0⟩ := hz
      have hl := G.hL z i0.1 e0
      by_cases c1 : dd σ F (σ z) = B i0.1
      · have c2 : dd σ F (σ.symm z) ≠ B i0.1 := hl.1 c1
        have a1 : z ∈ U := m1.2 ⟨by rw [e0, c1], i0, hi0, e0⟩
        have a2 : σ.symm z ∉ U := by
          rw [m2]; rintro ⟨e, _⟩; exact c2 (e.trans e0)
        simp [a1, a2]
      · have c2 : dd σ F (σ.symm z) = B i0.1 := by
          by_contra hh; exact c1 (hl.2 hh)
        have a1 : z ∉ U := by
          rw [m1]; rintro ⟨e, _⟩; exact c1 (e.symm.trans e0)
        have a2 : σ.symm z ∈ U := m2.2 ⟨by rw [e0, c2], i0, hi0, c2⟩
        simp [a1, a2]
    · rw [if_neg hz]
      have a1 : z ∉ U := by rw [m1]; rintro ⟨_, h⟩; exact hz h
      have a2 : σ.symm z ∉ U := by
        rw [m2]; rintro ⟨e, i, hi, h⟩; exact hz ⟨i, hi, e ▸ h⟩
      simp [a1, a2]
  have hUa : U ∈ Aff F := by
    apply (hQ U).1
    intro j
    simp only [hbU, ← hsum]
    rw [sum_comm]
    by_cases hj : t < (Q j).card
    · exact hΛ ⟨j, hj⟩ trivial
    · push Not at hj
      exact sum_eq_zero (fun i _ => blk G Q hQ j i.1 (lt_of_le_of_lt hj i.2))
  obtain ⟨a, b, hab⟩ := (mem_aff F U).1 hUa
  have ha : a = ∅ := by
    ext c
    simp only [notMem_empty, iff_false]
    intro hc
    obtain ⟨x, hx⟩ := G.hU c
    have e := affbb σ F U a b hab x
    rw [hbU, hx, singleton_inter_of_mem hc] at e
    have : ¬ ∃ i ∈ Λ, ({c} : Finset (Fin s)) = B i.1 :=
      fun ⟨i, _, e⟩ => G.ne_single i.1 c e.symm
    simp [this] at e
  obtain ⟨i0, hi0⟩ := hΛne
  obtain ⟨x, hx⟩ := G.hB i0.1
  have e := affbb σ F U a b hab x
  rw [hbU, ha, inter_empty, card_empty] at e
  have : ∃ i ∈ Λ, dd σ F x = B i.1 := ⟨i0, hi0, hx⟩
  simp [this] at e

theorem rb (G : Good n s m σ w F B) {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : ι → Finset (Fin n))
    (hQ : Ex σ F Q) : n ≤ s + 1 + (univ.filter (fun j => 2 ≤ (Q j).card)).card := by
  let κ := {j : ι // 2 ≤ (Q j).card}
  let Φ : κ → Finset (Fin n) → ZMod 2 := fun j U => ∑ z ∈ Q j.1, bb σ U z
  have hΦ : ∀ k A B, Φ k (symmDiff A B) = Φ k A + Φ k B := by
    intro k A B; simp only [Φ, bb_sd, sum_add_distrib]
  have g := g5 Φ hΦ univ
  have ck : (univ : Finset κ).card = (univ.filter (fun j => 2 ≤ (Q j).card)).card := by
    rw [card_univ]; exact Fintype.card_subtype _
  rw [ck, Fintype.card_fin] at g
  have sub : sol Φ univ ⊆ Aff F := by
    intro U hU
    simp only [sol, mem_filter, mem_univ, true_and] at hU
    apply (hQ U).1
    intro j
    by_cases hj : 2 ≤ (Q j).card
    · exact hU ⟨j, hj⟩ trivial
    · have : Q j = ∅ := by
        by_contra hne
        obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
        have h1 : Q j = {x} := by
          rw [eq_singleton_iff_unique_mem]
          refine ⟨hx, fun y hy => ?_⟩
          by_contra hxy
          have : ({x, y} : Finset (Fin n)) ⊆ Q j := by
            intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
          have := card_le_card this
          rw [card_pair (Ne.symm hxy)] at this
          omega
        obtain ⟨c, hc⟩ := G.ddne x
        have := inK G Q hQ j c
        rw [h1, sum_singleton, if_pos hc] at this
        exact absurd this (by decide)
      rw [this, sum_empty]
  have c1 := card_le_card sub
  rw [aff_card F (fun v => by
    have := G.two v
    obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < (univ.filter (fun x => F x = v)).card)
    exact ⟨x, (mem_filter.1 hx).2⟩)] at c1
  have := le_trans g (Nat.mul_le_mul_right _ c1)
  rw [← pow_add] at this
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this

end abs

section up

variable {n s m : ℕ} {σ : Equiv.Perm (Fin n)} {w : Fin m → ℕ}
  {F : Fin n → Finset (Fin s)} {B : Fin m → Finset (Fin s)}

theorem zb (x : ZMod 2) : (if x = 1 then (1 : ZMod 2) else 0) = x := by revert x; decide

theorem upper (G : Good n s m σ w F B) : ∃ S : Finset (Finset (Fin n)),
    (∀ U, (∀ Q ∈ S, ∑ z ∈ Q, bb σ U z = 0) ↔ U ∈ Aff F) ∧ (∀ Q ∈ S, 2 ≤ Q.card) ∧
    (∀ t, 2 ≤ t → (S.filter (fun Q => t < Q.card)).card ≤ (univ.filter (fun i => t < w i)).card) := by
  choose pu hpu using G.hU
  choose pb hpb using G.hB
  have puinj : Function.Injective pu := by
    intro c c' e
    have := hpu c; rw [e, hpu c'] at this
    exact (singleton_injective this).symm
  have pbn : ∀ i, pb i ∉ (B i).image pu := by
    intro i h
    rw [mem_image] at h
    obtain ⟨c, _, e⟩ := h
    have := hpu c; rw [e, hpb i] at this
    exact G.ne_single i c this
  let lift : Fin m → Finset (Fin n) := fun i => insert (pb i) ((B i).image pu)
  have lcard : ∀ i, (lift i).card = w i := by
    intro i
    simp only [lift]
    rw [card_insert_of_notMem (pbn i), card_image_of_injective _ puinj, G.card]
  let pairs := univ.filter (fun Q : Finset (Fin n) => ∃ x y, x ≠ y ∧ dd σ F x = dd σ F y ∧ Q = {x, y})
  refine ⟨pairs ∪ univ.image lift, ?_, ?_, ?_⟩
  · intro U
    constructor
    · intro hS
      have hp : ∀ x y, dd σ F x = dd σ F y → bb σ U x = bb σ U y := by
        intro x y e
        by_cases hxy : x = y
        · rw [hxy]
        · have := hS {x, y} (mem_union_left _ (by simp only [pairs, mem_filter, mem_univ, true_and]; exact ⟨x, y, hxy, e, rfl⟩))
          rw [sum_pair hxy] at this
          exact (z2 _ _).2 this
      have hl : ∀ i, bb σ U (pb i) = ∑ c ∈ B i, bb σ U (pu c) := by
        intro i
        have := hS (lift i) (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
        simp only [lift] at this
        rw [sum_insert (pbn i), sum_image (fun c _ c' _ e => puinj e)] at this
        exact (z2 _ _).2 this
      let a := univ.filter (fun c => bb σ U (pu c) = 1)
      have key : ∀ z, bb σ U z = ((dd σ F z ∩ a).card : ZMod 2) := by
        intro z
        have hc1 : ∀ c, ((({c} : Finset (Fin s)) ∩ a).card : ZMod 2) = bb σ U (pu c) := by
          intro c
          by_cases h : c ∈ a
          · rw [singleton_inter_of_mem h, card_singleton]
            simp only [a, mem_filter, mem_univ, true_and] at h; rw [h]; rfl
          · rw [singleton_inter_of_notMem h, card_empty]
            simp only [a, mem_filter, mem_univ, true_and] at h
            rw [← zb (bb σ U (pu c)), if_neg h]; rfl
        rcases G.dD z with ⟨c, h⟩ | ⟨i, h⟩
        · rw [h, hc1]; exact hp _ _ (h.trans (hpu c).symm)
        · rw [h, hp z (pb i) (h.trans (hpb i).symm), hl i]
          have : ((B i ∩ a).card : ZMod 2) = ∑ c ∈ B i, ((({c} : Finset (Fin s)) ∩ a).card : ZMod 2) := by
            rw [← filter_mem_eq_inter, natCast_card_filter]
            refine sum_congr rfl (fun c _ => ?_)
            by_cases hc : c ∈ a
            · rw [singleton_inter_of_mem hc, if_pos hc]; simp
            · rw [singleton_inter_of_notMem hc, if_neg hc]; simp
          rw [this]
          exact sum_congr rfl (fun c _ => (hc1 c).symm)
      let V := univ.filter (fun x => ((F x ∩ a).card + (0 : Fin 2).val) % 2 = 1)
      have hV : ∀ x, x ∈ V ↔ ((F x ∩ a).card + (0 : Fin 2).val) % 2 = 1 := fun x => by simp [V]
      have e := cyc_eq σ G.cyc U V (fun z => by rw [key, affbb σ F V a 0 hV])
      rw [mem_aff]
      rcases e with e | e
      · exact ⟨a, 0, by rw [e]; exact hV⟩
      · refine ⟨a, 1, fun x => ?_⟩
        rw [e, hV]
        simp only [Fin.val_zero, Fin.val_one, add_zero]
        omega
    · intro hU Q hQ
      obtain ⟨a, b, hab⟩ := (mem_aff F U).1 hU
      simp only [affbb σ F U a b hab]
      rcases mem_union.1 hQ with hQ | hQ
      · simp only [pairs, mem_filter, mem_univ, true_and] at hQ
        obtain ⟨x, y, hxy, e, rfl⟩ := hQ
        rw [sum_pair hxy, e]; exact tt _
      · rw [mem_image] at hQ
        obtain ⟨i, _, rfl⟩ := hQ
        simp only [lift]
        rw [sum_insert (pbn i), sum_image (fun c _ c' _ e => puinj e), hpb i]
        simp only [hpu]
        have : ((B i ∩ a).card : ZMod 2) = ∑ c ∈ B i, ((({c} : Finset (Fin s)) ∩ a).card : ZMod 2) := by
          rw [← filter_mem_eq_inter, natCast_card_filter]
          refine sum_congr rfl (fun c _ => ?_)
          by_cases hc : c ∈ a
          · rw [singleton_inter_of_mem hc, if_pos hc]; simp
          · rw [singleton_inter_of_notMem hc, if_neg hc]; simp
        rw [← this]; exact tt _
  · intro Q hQ
    rcases mem_union.1 hQ with hQ | hQ
    · simp only [pairs, mem_filter, mem_univ, true_and] at hQ
      obtain ⟨x, y, hxy, _, rfl⟩ := hQ
      rw [card_pair hxy]
    · rw [mem_image] at hQ
      obtain ⟨i, _, rfl⟩ := hQ
      rw [lcard]; have := G.wge i; omega
  · intro t ht
    calc ((pairs ∪ univ.image lift).filter (fun Q => t < Q.card)).card
        ≤ ((univ.filter (fun i => t < w i)).image lift).card := by
          apply card_le_card
          intro Q hQ
          rw [mem_filter] at hQ
          rcases mem_union.1 hQ.1 with h | h
          · simp only [pairs, mem_filter, mem_univ, true_and] at h
            obtain ⟨x, y, hxy, _, rfl⟩ := h
            have := hQ.2; rw [card_pair hxy] at this; omega
          · rw [mem_image] at h
            obtain ⟨i, _, rfl⟩ := h
            rw [mem_image]
            refine ⟨i, ?_, rfl⟩
            have := hQ.2; rw [lcard] at this
            simpa using this
      _ ≤ _ := card_image_le

theorem lay {ι : Type*} [Fintype ι] (f : ι → ℕ) (M : ℕ) (hf : ∀ j, f j ≤ M) :
    ∑ j, (f j - 2) = ∑ t ∈ Ico 2 M, (univ.filter (fun j => t < f j)).card := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun j _ => ?_)
  rw [← card_filter]
  have : (Ico 2 M).filter (fun t => t < f j) = Ico 2 (f j) := by
    ext t; simp only [mem_filter, mem_Ico]; have := hf j; omega
  rw [this, Nat.card_Ico]

theorem minsum {ι : Type*} [Fintype ι] (f : ι → ℕ) :
    ∑ j, f j = ∑ j, min (f j) 2 + ∑ j, (f j - 2) := by
  rw [← sum_add_distrib]; refine sum_congr rfl (fun j _ => ?_); omega

theorem minlb {ι : Type*} [Fintype ι] (f : ι → ℕ) :
    2 * (univ.filter (fun j => 2 ≤ f j)).card ≤ ∑ j, min (f j) 2 := by
  rw [card_filter, mul_sum]
  exact sum_le_sum (fun j _ => by split_ifs <;> omega)

theorem lower (G : Good n s m σ w F B) (hn : s + 1 ≤ n) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : ι → Finset (Fin n)) (hQ : Ex σ F Q) :
    n - s - 1 ≤ (univ.filter (fun j => 2 ≤ (Q j).card)).card ∧
    2 * (n - s - 1) + ∑ i, (w i - 2) ≤ ∑ j, (Q j).card ∧
    ∀ t, (univ.filter (fun i => t < w i)).card ≤ (univ.filter (fun j => t < (Q j).card)).card := by
  have r := rb G Q hQ
  refine ⟨by omega, ?_, tailb G Q hQ⟩
  have e1 := minsum (fun j => (Q j).card)
  have e2 := lay (fun j => (Q j).card) (n + 1) (fun j => by have := card_finset_fin_le (Q j); omega)
  have e3 := lay w (n + 1) (fun i => by have := G.card i; have := card_finset_fin_le (B i); omega)
  try simp only at e1 e2
  rw [e1, e2, e3]
  have := minlb (fun j => (Q j).card)
  have := sum_le_sum (s := Ico 2 (n + 1)) (fun t _ => tailb G Q hQ t)
  omega

theorem main_abs (G : Good n s m σ w F B) (hn : n = 2 ^ (s + 1)) :
    (∀ h (P : Fin h → Finset (Fin n)), Ex σ F P →
      n - s - 1 ≤ h ∧ 2 * (n - s - 1) + ∑ i, (w i - 2) ≤ ∑ j, (P j).card ∧
      ∀ t, (univ.filter (fun i => t < w i)).card ≤ (univ.filter (fun j => t < (P j).card)).card) ∧
    ∃ P : Fin (n - s - 1) → Finset (Fin n), Ex σ F P ∧ (∀ j, 2 ≤ (P j).card) ∧
      ∑ j, (P j).card = 2 * (n - s - 1) + ∑ i, (w i - 2) ∧
      ∀ t, 2 ≤ t → (univ.filter (fun j => t < (P j).card)).card = (univ.filter (fun i => t < w i)).card := by
  have hsn : s + 1 ≤ n := by rw [hn]; exact (Nat.lt_two_pow_self).le
  refine ⟨fun h P hP => ?_, ?_⟩
  · obtain ⟨a1, a2, a3⟩ := lower G hsn P hP
    exact ⟨a1.trans ((card_le_univ _).trans (by simp)), a2, a3⟩
  obtain ⟨S, hS1, hS2, hS3⟩ := upper G
  let Φ : Finset (Fin n) → Finset (Fin n) → ZMod 2 := fun Q U => ∑ z ∈ Q, bb σ U z
  have hΦ : ∀ k A B, Φ k (symmDiff A B) = Φ k A + Φ k B := by
    intro k A B; simp only [Φ, bb_sd, sum_add_distrib]
  obtain ⟨S', hsub, hsol, hind⟩ := g4 Φ S
  have g := g3 Φ hΦ S' hind
  have hsA : sol Φ S = Aff F := by
    ext U; simp only [sol, mem_filter, mem_univ, true_and]; exact hS1 U
  have hsurj : ∀ v, ∃ x, F x = v := fun v => by
    have := G.two v
    obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < (univ.filter (fun x => F x = v)).card)
    exact ⟨x, (mem_filter.1 hx).2⟩
  rw [hsol, hsA, aff_card F hsurj, Fintype.card_fin, ← pow_add] at g
  have hc : n - s - 1 = S'.card := by
    have := Nat.pow_right_injective (le_refl 2) g
    omega
  let e : Fin (n - s - 1) ≃ S' := (S'.equivFin.trans (finCongr hc.symm)).symm
  let P : Fin (n - s - 1) → Finset (Fin n) := fun j => (e j).1
  have hsumP : ∀ f : Finset (Fin n) → ℕ, ∑ j, f (P j) = ∑ Q ∈ S', f Q := by
    intro f
    rw [← sum_coe_sort S' f]
    exact Equiv.sum_comp e (fun Q => f Q.1)
  have hP : Ex σ F P := by
    intro U
    rw [← hS1 U]
    constructor
    · intro h Q hQ
      have hS' : ∀ Q ∈ S', ∑ z ∈ Q, bb σ U z = 0 := by
        intro Q' hQ'
        have := h (e.symm ⟨Q', hQ'⟩)
        simpa [P] using this
      have : U ∈ sol Φ S' := by simp only [sol, mem_filter, mem_univ, true_and]; exact hS'
      rw [hsol] at this
      simp only [sol, mem_filter, mem_univ, true_and] at this
      exact this Q hQ
    · intro h j
      exact h _ (hsub (e j).2)
  have hP2 : ∀ j, 2 ≤ (P j).card := fun j => hS2 _ (hsub (e j).2)
  obtain ⟨a1, a2, a3⟩ := lower G hsn P hP
  have hwide : ∀ t, 2 ≤ t → (univ.filter (fun j => t < (P j).card)).card = (univ.filter (fun i => t < w i)).card := by
    intro t ht
    refine le_antisymm ?_ (a3 t)
    have : (univ.filter (fun j => t < (P j).card)).card = (S'.filter (fun Q => t < Q.card)).card := by
      rw [card_filter, card_filter]; exact hsumP (fun Q => if t < Q.card then 1 else 0)
    rw [this]
    exact le_trans (card_le_card (filter_subset_filter _ hsub)) (hS3 t ht)
  refine ⟨P, hP, hP2, le_antisymm ?_ a2, hwide⟩
  have e1 := minsum (fun j => (P j).card)
  have e2 := lay (fun j => (P j).card) (n + 1) (fun j => by have := card_finset_fin_le (P j); omega)
  have e3 := lay w (n + 1) (fun i => by have := G.card i; have := card_finset_fin_le (B i); omega)
  try simp only at e1 e2
  rw [e1, e2, e3]
  have h1 : ∑ j, min (P j).card 2 = 2 * (n - s - 1) := by
    rw [sum_congr rfl (fun j _ => (by have := hP2 j; omega : min (P j).card 2 = 2)), sum_const,
      card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  rw [h1, sum_congr rfl (fun t ht => hwide t (mem_Ico.1 ht).1)]

end up

def gr (s k : ℕ) : Finset (Fin s) := univ.filter (fun c : Fin s => k / 2 ^ c.val % 2 ≠ k / 2 ^ (c.val + 1) % 2)

theorem fl (k c : ℕ) : (k + 1) / 2 ^ c % 2 ≠ k / 2 ^ c % 2 ↔ 2 ^ c ∣ k + 1 := by
  rw [Nat.succ_div]; split_ifs with h <;> simp [h] <;> omega

theorem dvd_up (K c : ℕ) (h : 2 ^ (c + 1) ∣ K) : 2 ^ c ∣ K :=
  (Nat.pow_dvd_pow 2 (Nat.le_succ c)).trans h

theorem gstep {s : ℕ} (k : ℕ) (c : Fin s) (h1 : 2 ^ c.val ∣ k + 1) (h2 : ¬ 2 ^ (c.val + 1) ∣ k + 1) :
    symmDiff (gr s (k + 1)) (gr s k) = {c} := by
  ext c'
  have key : (2 ^ c'.val ∣ k + 1 ∧ ¬ 2 ^ (c'.val + 1) ∣ k + 1) ↔ c' = c := by
    constructor
    · rintro ⟨a1, a2⟩
      apply Fin.ext
      rcases lt_trichotomy c'.val c.val with h | h | h
      · exact absurd ((Nat.pow_dvd_pow 2 (by omega : c'.val + 1 ≤ c.val)).trans h1) a2
      · exact h
      · exact absurd ((Nat.pow_dvd_pow 2 (by omega : c.val + 1 ≤ c'.val)).trans a1) h2
    · rintro rfl; exact ⟨h1, h2⟩
  rw [mem_singleton, ← key]
  have f1 := fl k c'.val
  have f2 := fl k (c'.val + 1)
  have d := dvd_up (k + 1) c'.val
  simp only [mem_symmDiff, gr, mem_filter, mem_univ, true_and, mem_singleton]
  have : (k + 1) / 2 ^ c'.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have : (k + 1) / 2 ^ (c'.val + 1) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have : k / 2 ^ c'.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have : k / 2 ^ (c'.val + 1) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  revert f1 f2 d
  generalize hP : (2 ^ c'.val ∣ k + 1) = P
  generalize hQ : (2 ^ (c'.val + 1) ∣ k + 1) = Q
  intro f1 f2 d
  by_cases p1 : P <;> by_cases p2 : Q <;>
    simp only [p1, p2, iff_true, iff_false, not_true, not_false_eq_true, and_true, and_false,
      true_and, false_and, forall_const, true_imp_iff] at f1 f2 d ⊢ <;>
    omega

theorem gex {s : ℕ} (K : ℕ) (h0 : 0 < K) (h : K < 2 ^ s) :
    ∃ c : Fin s, 2 ^ c.val ∣ K ∧ ¬ 2 ^ (c.val + 1) ∣ K := by
  have ex : ∃ c, ¬ 2 ^ (c + 1) ∣ K := ⟨s, fun hd => by
    have := Nat.le_of_dvd h0 hd
    have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) (Nat.lt_succ_self s)
    omega⟩
  classical
  let c0 := Nat.find ex
  have hc0 : ¬ 2 ^ (c0 + 1) ∣ K := Nat.find_spec ex
  have hd : 2 ^ c0 ∣ K := by
    rcases Nat.eq_zero_or_eq_succ_pred c0 with e | e
    · rw [e]; simp
    · have := Nat.find_min ex (show c0 - 1 < c0 by omega)
      push Not at this
      rw [e]; exact this
  have hlt : c0 < s := by
    have := Nat.le_of_dvd h0 hd
    by_contra hh
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.1 hh)
    omega
  exact ⟨⟨c0, hlt⟩, hd, hc0⟩

theorem bit1 (s c : ℕ) : (2 ^ s - 1) / 2 ^ c % 2 = if c < s then 1 else 0 := by
  have := @Nat.testBit_eq_decide_div_mod_eq c (2 ^ s - 1)
  rw [Nat.testBit_two_pow_sub_one] at this
  have h2 : (2 ^ s - 1) / 2 ^ c % 2 < 2 := Nat.mod_lt _ (by norm_num)
  split_ifs with h
  · have := congrArg (fun b : Bool => b = true) this
    simp [h] at this; omega
  · have := congrArg (fun b : Bool => b = true) this
    simp [h] at this; omega

theorem gwrap {s : ℕ} (hs : 0 < s) :
    symmDiff (gr s 0) (gr s (2 ^ s - 1)) = {⟨s - 1, by omega⟩} := by
  have h0 : gr s 0 = ∅ := by ext c; simp [gr]
  rw [h0]
  show symmDiff ⊥ _ = _
  rw [bot_symmDiff]
  ext c
  simp only [gr, mem_filter, mem_univ, true_and, mem_singleton, bit1, Fin.ext_iff]
  have := c.isLt
  split_ifs <;> omega

theorem ginj {s : ℕ} (k k' : ℕ) (hk : k < 2 ^ s) (hk' : k' < 2 ^ s) (h : gr s k = gr s k') : k = k' := by
  have base : ∀ c, s ≤ c → k / 2 ^ c % 2 = k' / 2 ^ c % 2 := by
    intro c hc
    have p := Nat.pow_le_pow_right (by norm_num : 0 < 2) hc
    rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
  have hb : ∀ t c, s ≤ c + t → k / 2 ^ c % 2 = k' / 2 ^ c % 2 := by
    intro t
    induction t with
    | zero => intro c hc; exact base c (by omega)
    | succ t ih =>
      intro c hc
      by_cases hcs : s ≤ c
      · exact base c hcs
      · have e1 := ih (c + 1) (by omega)
        have e2 := congrArg (fun S => (⟨c, by omega⟩ : Fin s) ∈ S) h
        simp only [gr, mem_filter, mem_univ, true_and] at e2
        have : k / 2 ^ c % 2 < 2 := Nat.mod_lt _ (by norm_num)
        have : k' / 2 ^ c % 2 < 2 := Nat.mod_lt _ (by norm_num)
        have : k / 2 ^ (c + 1) % 2 < 2 := Nat.mod_lt _ (by norm_num)
        rw [e1] at e2
        by_cases q : k / 2 ^ c % 2 = k' / 2 ^ (c + 1) % 2 <;> simp [q] at e2 <;> omega
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hb s i (by omega)]

theorem gsurj {s : ℕ} (v : Finset (Fin s)) : ∃ k < 2 ^ s, gr s k = v := by
  have hinj : Set.InjOn (gr s) (range (2 ^ s) : Set ℕ) := by
    intro a ha b hb e; exact ginj a b (by simpa using ha) (by simpa using hb) e
  have hc : ((range (2 ^ s)).image (gr s)).card = (univ : Finset (Finset (Fin s))).card := by
    rw [card_image_of_injOn hinj, card_range, card_univ, Fintype.card_finset, Fintype.card_fin]
  have := eq_univ_of_card _ hc
  have hv : v ∈ (range (2 ^ s)).image (gr s) := by rw [this]; exact mem_univ v
  rw [mem_image] at hv
  obtain ⟨k, hk, e⟩ := hv
  exact ⟨k, by simpa using hk, e⟩

theorem par {s : ℕ} (r : ℕ) (k : ℕ) (hk : k < 2 ^ s) :
    ((gr s k ∩ univ.filter (fun c : Fin s => r ≤ c.val)).card : ZMod 2) = ((k / 2 ^ r : ℕ) : ZMod 2) := by
  induction k with
  | zero =>
    have h0 : gr s 0 = ∅ := by ext c; simp [gr]
    simp [h0]
  | succ k ih =>
    obtain ⟨c, h1, h2⟩ := gex (s := s) (k + 1) (by omega) hk
    have st := gstep k c h1 h2
    have e : gr s (k + 1) = symmDiff {c} (gr s k) := by
      rw [← st, symmDiff_symmDiff_cancel_right]
    rw [e, inf_symmDiff_distrib_right, cs, ih (by omega), Nat.succ_div]
    have : 2 ^ r ∣ k + 1 ↔ r ≤ c.val := by
      constructor
      · intro hd
        by_contra hh
        exact h2 ((Nat.pow_dvd_pow 2 (by omega : c.val + 1 ≤ r)).trans hd)
      · intro hr; exact (Nat.pow_dvd_pow 2 hr).trans h1
    by_cases hr : r ≤ c.val
    · rw [if_pos (this.2 hr), singleton_inter_of_mem (by simp [hr]), card_singleton]; push_cast; ring
    · rw [if_neg (fun h => hr (this.1 h)), singleton_inter_of_notMem (by simp [hr]), card_empty]; push_cast; ring

def Wq (s L : ℕ) (β : Finset (Fin s) → Finset (Fin s)) (q w : ℕ) : Finset (Fin s) :=
  if w < 3 * L then
    (if w % 3 = 1 then symmDiff (gr s (2 * (L * q) + w / 3)) (β (gr s (2 * (L * q) + w / 3)))
      else gr s (2 * (L * q) + w / 3))
  else gr s (2 * (L * q) + L + (w - 3 * L))

def dq (L n j : ℕ) : ℕ := j % n / (4 * L)

def dw (L n j : ℕ) : ℕ := j % n % (4 * L)

def Wn (s L n : ℕ) (β : Finset (Fin s) → Finset (Fin s)) (j : ℕ) : Finset (Fin s) :=
  Wq s L β (dq L n j) (dw L n j)

def dN (s L n : ℕ) (β : Finset (Fin s) → Finset (Fin s)) (j : ℕ) : Finset (Fin s) :=
  symmDiff (Wn s L n β (j + 1)) (Wn s L n β j)

section walk

variable {s L H n : ℕ} (β : Finset (Fin s) → Finset (Fin s))
  (hL : 1 ≤ L) (hH : 1 ≤ H) (hn : n = 4 * (L * H)) (hN : 2 ^ s = 2 * (L * H))

include hL hH hn in
theorem dec (j : ℕ) : dq L n j < H ∧ dw L n j < 4 * L ∧ j % n = 4 * (L * dq L n j) + dw L n j := by
  have npos : 0 < n := by rw [hn]; positivity
  have h1 := Nat.div_add_mod (j % n) (4 * L)
  have h2 : j % n < n := Nat.mod_lt _ npos
  have h3 : dw L n j < 4 * L := Nat.mod_lt _ (by omega)
  refine ⟨?_, h3, ?_⟩
  · by_contra hc
    push Not at hc
    have := Nat.mul_le_mul_left L hc
    unfold dq at this h1
    rw [show 4 * L * (j % n / (4 * L)) = 4 * (L * (j % n / (4 * L))) by ring] at h1
    omega
  · unfold dq dw
    rw [show 4 * (L * (j % n / (4 * L))) = 4 * L * (j % n / (4 * L)) by ring]
    exact h1.symm

include hL hH hn in
theorem enc (q w : ℕ) (hq : q < H) (hw : w < 4 * L) :
    dq L n (4 * (L * q) + w) = q ∧ dw L n (4 * (L * q) + w) = w := by
  have : L * (q + 1) ≤ L * H := Nat.mul_le_mul_left L hq
  rw [mul_add, mul_one] at this
  have hlt : 4 * (L * q) + w < n := by omega
  unfold dq dw
  rw [Nat.mod_eq_of_lt hlt]
  exact (Nat.div_mod_unique (by omega)).2 ⟨by ring, hw⟩

theorem dq_mod (j : ℕ) : dq L n (j % n) = dq L n j := by unfold dq; rw [Nat.mod_mod]

theorem dw_mod (j : ℕ) : dw L n (j % n) = dw L n j := by unfold dw; rw [Nat.mod_mod]

include hL hH hn in
theorem succ1 (j : ℕ) (h : dw L n j + 1 < 4 * L) :
    dq L n (j + 1) = dq L n j ∧ dw L n (j + 1) = dw L n j + 1 := by
  obtain ⟨a1, a2, a3⟩ := dec hL hH hn j
  have npos : 0 < n := by rw [hn]; positivity
  have : L * (dq L n j + 1) ≤ L * H := Nat.mul_le_mul_left L a1
  rw [mul_add, mul_one] at this
  have e : (j + 1) % n = 4 * (L * dq L n j) + (dw L n j + 1) := by
    rw [Nat.add_mod, a3, Nat.mod_eq_of_lt (show 1 < n by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]; ring
  rw [← dq_mod, ← dw_mod, e]
  exact enc hL hH hn _ _ a1 h

include hL hH hn in
theorem succ2 (j : ℕ) (h : dw L n j + 1 = 4 * L) :
    dw L n (j + 1) = 0 ∧ (dq L n j + 1 < H → dq L n (j + 1) = dq L n j + 1) ∧
      (dq L n j + 1 = H → dq L n (j + 1) = 0) := by
  obtain ⟨a1, a2, a3⟩ := dec hL hH hn j
  have npos : 0 < n := by rw [hn]; positivity
  have e : (j + 1) % n = (4 * (L * (dq L n j + 1)) + 0) % n := by
    rw [Nat.add_mod, a3, Nat.mod_eq_of_lt (show 1 < n by omega)]
    congr 1; rw [mul_add]; omega
  by_cases hq : dq L n j + 1 < H
  · have := enc hL hH hn (dq L n j + 1) 0 hq (by omega)
    have hlt : L * (dq L n j + 1) < L * H := Nat.mul_lt_mul_of_pos_left hq (by omega)
    rw [Nat.mod_eq_of_lt (show 4 * (L * (dq L n j + 1)) + 0 < n by omega)] at e
    have E := enc hL hH hn (dq L n j + 1) 0 hq (by omega)
    have E1 : dq L n (j + 1) = dq L n j + 1 := by rw [← dq_mod, e]; exact E.1
    have E2 : dw L n (j + 1) = 0 := by rw [← dw_mod, e]; exact E.2
    exact ⟨E2, fun _ => E1, fun h' => by omega⟩
  · have hq' : dq L n j + 1 = H := by omega
    rw [hq', ← hn, add_zero, Nat.mod_self] at e
    have E1 : dq L n (j + 1) = 0 := by rw [← dq_mod, e]; simp [dq]
    have E2 : dw L n (j + 1) = 0 := by rw [← dw_mod, e]; simp [dw]
    exact ⟨E2, fun h' => by omega, fun _ => E1⟩

theorem symA (a b : Finset (Fin s)) : symmDiff (symmDiff a b) a = b := by
  rw [symmDiff_comm, symmDiff_symmDiff_cancel_left]

include hL hH hn in
theorem stepB (j : ℕ) (h1 : dw L n j < 3 * L) (h2 : dw L n j % 3 = 1) :
    dN s L n β j = β (gr s (2 * (L * dq L n j) + dw L n j / 3)) ∧
      ¬ (dw L n (j + 1) < 3 * L ∧ (dw L n (j + 1) % 3 = 0 ∨ dw L n (j + 1) % 3 = 1)) := by
  obtain ⟨e1, e2⟩ := succ1 hL hH hn j (by omega)
  refine ⟨?_, by omega⟩
  unfold dN Wn Wq
  rw [e1, e2, if_pos (show dw L n j + 1 < 3 * L by omega),
    if_neg (show ¬ ((dw L n j + 1) % 3 = 1) by omega), if_pos h1, if_pos h2,
    show (dw L n j + 1) / 3 = dw L n j / 3 by omega, symmDiff_symmDiff_cancel_left]

include hL hH hn in
theorem stepA (j : ℕ) (h1 : dw L n j < 3 * L) (h2 : dw L n j % 3 = 0) :
    dN s L n β j = β (gr s (2 * (L * dq L n j) + dw L n j / 3)) ∧
      (dw L n (j + 1) < 3 * L ∧ dw L n (j + 1) % 3 = 1) ∧ dN s L n β (j + 1) = dN s L n β j := by
  obtain ⟨e1, e2⟩ := succ1 hL hH hn j (by omega)
  have hA : dN s L n β j = β (gr s (2 * (L * dq L n j) + dw L n j / 3)) := by
    unfold dN Wn Wq
    rw [e1, e2, if_pos (show dw L n j + 1 < 3 * L by omega),
      if_pos (show (dw L n j + 1) % 3 = 1 by omega), if_pos h1, if_neg (show ¬ (dw L n j % 3 = 1) by omega),
      show (dw L n j + 1) / 3 = dw L n j / 3 by omega, symA]
  refine ⟨hA, ⟨by omega, by omega⟩, ?_⟩
  rw [hA, (stepB β hL hH hn (j + 1) (by omega) (by omega)).1, e1, e2,
    show (dw L n j + 1) / 3 = dw L n j / 3 by omega]

include hL hH hn in
theorem predB (j : ℕ) (h1 : dw L n (j + 1) < 3 * L) (h2 : dw L n (j + 1) % 3 = 1) :
    dw L n j < 3 * L ∧ dw L n j % 3 = 0 := by
  obtain ⟨_, a2, _⟩ := dec hL hH hn j
  by_cases h : dw L n j + 1 < 4 * L
  · have := (succ1 hL hH hn j h).2; omega
  · have := (succ2 hL hH hn j (by omega)).1; omega

theorem unit1 (k : ℕ) (hk : k + 1 < 2 ^ s) : ∃ c, symmDiff (gr s (k + 1)) (gr s k) = {c} := by
  obtain ⟨c, h1, h2⟩ := gex (s := s) (k + 1) (by omega) hk
  exact ⟨c, gstep k c h1 h2⟩

include hL hH hn hN in
theorem stepU (j : ℕ) (h : ¬ (dw L n j < 3 * L ∧ (dw L n j % 3 = 0 ∨ dw L n j % 3 = 1))) :
    ∃ c, dN s L n β j = {c} := by
  obtain ⟨a1, a2, _⟩ := dec hL hH hn j
  have hq : L * (dq L n j + 1) ≤ L * H := Nat.mul_le_mul_left L a1
  rw [mul_add, mul_one] at hq
  unfold dN Wn Wq
  by_cases hw : dw L n j < 3 * L
  · have h3 : dw L n j % 3 = 2 := by omega
    obtain ⟨e1, e2⟩ := succ1 hL hH hn j (by omega)
    rw [e1, e2, if_pos hw, if_neg (show ¬ (dw L n j % 3 = 1) by omega)]
    by_cases hw' : dw L n j + 1 < 3 * L
    · rw [if_pos hw', if_neg (show ¬ ((dw L n j + 1) % 3 = 1) by omega), show (dw L n j + 1) / 3 = dw L n j / 3 + 1 by omega]
      exact unit1 (2 * (L * dq L n j) + dw L n j / 3) (by rw [hN]; omega)
    · rw [if_neg hw', show 2 * (L * dq L n j) + L + (dw L n j + 1 - 3 * L) =
        2 * (L * dq L n j) + dw L n j / 3 + 1 by omega]
      exact unit1 (2 * (L * dq L n j) + dw L n j / 3) (by rw [hN]; omega)
  · rw [if_neg hw]
    by_cases hw' : dw L n j + 1 < 4 * L
    · obtain ⟨e1, e2⟩ := succ1 hL hH hn j hw'
      rw [e1, e2, if_neg (by omega), show 2 * (L * dq L n j) + L + (dw L n j + 1 - 3 * L) =
        2 * (L * dq L n j) + L + (dw L n j - 3 * L) + 1 by omega]
      exact unit1 _ (by rw [hN]; omega)
    · obtain ⟨e1, e2, e3⟩ := succ2 hL hH hn j (by omega)
      rw [e1]
      by_cases hq' : dq L n j + 1 < H
      · rw [e2 hq', if_pos (by omega), if_neg (by omega), mul_add, mul_one,
          show 2 * (L * dq L n j + L) + 0 / 3 = 2 * (L * dq L n j) + L + (dw L n j - 3 * L) + 1 by omega]
        have : L * (dq L n j + 1 + 1) ≤ L * H := Nat.mul_le_mul_left L hq'
        rw [mul_add, mul_add, mul_one] at this
        exact unit1 _ (by rw [hN]; omega)
      · have hq'' : dq L n j + 1 = H := by omega
        rw [e3 hq'', if_pos (by omega), if_neg (by omega), mul_zero, mul_zero, Nat.zero_div, add_zero]
        have hs : 0 < s := by
          rcases Nat.eq_zero_or_pos s with h0 | h0
          · rw [h0] at hN; have : 1 ≤ L * H := Nat.one_le_iff_ne_zero.2 (by positivity); omega
          · exact h0
        rw [show 2 * (L * dq L n j) + L + (dw L n j - 3 * L) = 2 ^ s - 1 by
          have : L * H = L * dq L n j + L := by rw [← hq'', mul_add, mul_one]
          rw [hN]; omega]
        exact ⟨_, gwrap hs⟩

include hL hH hn hN in
theorem lastslot (k : ℕ) (hk : k + 1 < 2 ^ s) :
    ∃ j, Wn s L n β j = gr s k ∧ Wn s L n β (j + 1) = gr s (k + 1) := by
  have h2L : 0 < 2 * L := by omega
  have hk1 := Nat.div_add_mod k (2 * L)
  have hk2 := Nat.mod_lt k h2L
  set q := k / (2 * L)
  set ρ := k % (2 * L)
  rw [show 2 * L * q = 2 * (L * q) by ring] at hk1
  have hqH : q < H := by
    by_contra hc; push Not at hc
    have := Nat.mul_le_mul_left L hc
    rw [hN] at hk; omega
  have hq : L * (q + 1) ≤ L * H := Nat.mul_le_mul_left L hqH
  rw [mul_add, mul_one] at hq
  by_cases hρ : ρ < L
  · refine ⟨4 * (L * q) + (3 * ρ + 2), ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := enc hL hH hn q (3 * ρ + 2) hqH (by omega)
      unfold Wn Wq; rw [e1, e2, if_pos (by omega), if_neg (by omega)]
      congr 1; omega
    · obtain ⟨e1, e2⟩ := enc hL hH hn q (3 * ρ + 2) hqH (by omega)
      obtain ⟨f1, f2⟩ := succ1 hL hH hn _ (by rw [e2]; omega)
      unfold Wn Wq; rw [f1, f2, e1, e2]
      by_cases hh : 3 * ρ + 2 + 1 < 3 * L
      · rw [if_pos hh, if_neg (by omega)]; congr 1; omega
      · rw [if_neg hh]; congr 1; omega
  · refine ⟨4 * (L * q) + (3 * L + (ρ - L)), ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := enc hL hH hn q (3 * L + (ρ - L)) hqH (by omega)
      unfold Wn Wq; rw [e1, e2, if_neg (by omega)]
      congr 1; omega
    · obtain ⟨e1, e2⟩ := enc hL hH hn q (3 * L + (ρ - L)) hqH (by omega)
      by_cases hh : 3 * L + (ρ - L) + 1 < 4 * L
      · obtain ⟨f1, f2⟩ := succ1 hL hH hn _ (by rw [e2]; exact hh)
        unfold Wn Wq; rw [f1, f2, e1, e2, if_neg (by omega)]; congr 1; omega
      · obtain ⟨f1, f2, _⟩ := succ2 hL hH hn _ (by rw [e2]; omega)
        have hq1 : q + 1 < H := by
          by_contra hc; push Not at hc
          have := Nat.mul_le_mul_left L hc
          rw [mul_add, mul_one] at this
          rw [hN] at hk; omega
        unfold Wn Wq; rw [f1, f2 (by rw [e1]; exact hq1), e1, if_pos (by omega), if_neg (by omega)]
        congr 1; rw [mul_add, mul_one]; omega

theorem flagged (k L : ℕ) (hL : 1 ≤ L) : ((k / L : ℕ) : ZMod 2) = 0 ↔ k % (2 * L) < L := by
  rw [← ZMod.natCast_mod, show 2 * L = L * 2 by ring, ← Nat.mod_mul_right_div_self]
  have h0 : k % (L * 2) / L = 0 ↔ k % (L * 2) < L := by rw [Nat.div_eq_zero_iff]; omega
  have h2 : k % (L * 2) / L < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; have := Nat.mod_lt k (show 0 < L * 2 by omega); omega
  rw [← h0]
  generalize k % (L * 2) / L = y at h2 ⊢
  interval_cases y <;> decide

end walk

theorem mkGood {n s m : ℕ} (σ : Equiv.Perm (Fin n)) (w : Fin m → ℕ) (B : Fin m → Finset (Fin s))
    (hT : ∀ x y : Fin n, ∃ k, (σ^[k]) x = y) (hn : 2 ≤ n) (W : ℕ → Finset (Fin s))
    (hper : ∀ a b, a % n = b % n → W a = W b)
    (hcnt : ∀ v, ((range n).filter (fun j => W j = v)).card = 2)
    (hcls : ∀ j, (∃ c, symmDiff (W (j + 1)) (W j) = {c}) ∨ ∃ i, symmDiff (W (j + 1)) (W j) = B i)
    (hU : ∀ c, ∃ j, symmDiff (W (j + 1)) (W j) = {c})
    (hB : ∀ i, ∃ j, symmDiff (W (j + 1)) (W j) = B i)
    (hLL : ∀ j i, symmDiff (W (j + 2)) (W (j + 1)) = B i →
      (symmDiff (W (j + 3)) (W (j + 2)) = B i ↔ symmDiff (W (j + 1)) (W j) ≠ B i))
    (disj : ∀ i j c, c ∈ B i → c ∈ B j → i = j) (card : ∀ i, (B i).card + 1 = w i)
    (wge : ∀ i, 3 ≤ w i) : ∃ F, Good n s m σ w F B := by
  let D : ℕ → Finset (Fin s) := fun j => symmDiff (W (j + 1)) (W j)
  have md : ∀ a b c, a % n = b % n → (a + c) % n = (b + c) % n := fun a b c h => Nat.ModEq.add_right c h
  have hD : ∀ a b, a % n = b % n → D a = D b := by
    intro a b h; simp only [D]; rw [hper _ _ (md a b 1 h), hper _ _ h]
  let x0 : Fin n := ⟨0, by omega⟩
  have ex := fun x => rep hT x0 x
  choose pos hpos1 hpos2 using ex
  let F : Fin n → Finset (Fin s) := fun x => W (pos x)
  have hite : ∀ x a, (σ^[a]) x0 = x → pos x % n = a % n := by
    intro x a h
    exact (ite' hT x0 _ _).1 ((hpos2 x).trans h.symm)
  have pσ : ∀ x, pos (σ x) % n = (pos x + 1) % n := by
    intro x; apply hite; rw [Function.iterate_succ_apply', hpos2]
  have pσ' : ∀ x, pos (σ.symm x) % n = (pos x + (n - 1)) % n := by
    intro x; apply hite; rw [sy hT, add_comm, Function.iterate_add_apply, hpos2]
  have hdd : ∀ x, dd σ F x = D (pos x + (n - 1)) := by
    intro x
    simp only [dd, F, D]
    rw [hper (pos (σ.symm x)) _ (pσ' x), hper (pos x) (pos x + (n - 1) + 1)]
    rw [show pos x + (n - 1) + 1 = pos x + n by omega, Nat.add_mod_right]
  have hσd : ∀ x, dd σ F (σ x) = D (pos x + (n - 1) + 1) := by
    intro x; rw [hdd]; apply hD
    rw [show pos x + (n - 1) + 1 = pos x + 1 + (n - 1) by omega]
    exact md _ _ _ (pσ x)
  have hσd' : ∀ x, dd σ F (σ.symm x) = D (pos x + (n - 2)) := by
    intro x; rw [hdd]; apply hD
    rw [md _ _ (n - 1) (pσ' x), show pos x + (n - 1) + (n - 1) = pos x + (n - 2) + n by omega,
      Nat.add_mod_right]
  have hfind : ∀ j, ∃ x, dd σ F x = D j := by
    intro j
    refine ⟨(σ^[j + 1]) x0, ?_⟩
    rw [hdd]; apply hD
    rw [md _ _ (n - 1) (hite _ (j + 1) rfl), show j + 1 + (n - 1) = j + n by omega, Nat.add_mod_right]
  refine ⟨F, ⟨hT, ?_, ?_, ?_, ?_, ?_, disj, card, wge⟩⟩
  · intro v
    rw [← hcnt v]
    apply card_bij (fun x _ => pos x)
    · intro x hx
      simp only [mem_filter, mem_univ, true_and, F] at hx
      simp only [mem_filter, mem_range]; exact ⟨hpos1 x, hx⟩
    · intro x _ y _ e
      rw [← hpos2 x, ← hpos2 y, e]
    · intro j hj
      simp only [mem_filter, mem_range] at hj
      refine ⟨(σ^[j]) x0, ?_, ?_⟩
      · have := hite _ j rfl
        rw [Nat.mod_eq_of_lt (hpos1 _), Nat.mod_eq_of_lt hj.1] at this
        simp only [mem_filter, mem_univ, true_and, F]; rw [this]; exact hj.2
      · have := hite _ j rfl
        rw [Nat.mod_eq_of_lt (hpos1 _), Nat.mod_eq_of_lt hj.1] at this
        exact this
  · intro x; rw [hdd]; exact hcls _
  · intro c; obtain ⟨j, hj⟩ := hU c; obtain ⟨x, hx⟩ := hfind j; exact ⟨x, hx.trans hj⟩
  · intro i; obtain ⟨j, hj⟩ := hB i; obtain ⟨x, hx⟩ := hfind j; exact ⟨x, hx.trans hj⟩
  · intro x i h
    rw [hσd, hσd']
    rw [hdd, show pos x + (n - 1) = pos x + (n - 2) + 1 by omega] at h
    rw [show pos x + (n - 1) + 1 = pos x + (n - 2) + 2 by omega]
    exact hLL _ i h

section coords

variable {m : ℕ} (w : Fin m → ℕ) (hw : ∀ i, 3 ≤ w i) {s : ℕ} (hs : (∑ i, (w i - 2)) + m = s)

def low (p : (i : Fin m) × Fin (w i - 2)) : Fin s :=
  ⟨(finSigmaFinEquiv p).val, by have := (finSigmaFinEquiv p).isLt; omega⟩

def top (i : Fin m) : Fin s := ⟨(∑ i, (w i - 2)) + i.val, by have := i.isLt; omega⟩

def BB (i : Fin m) : Finset (Fin s) :=
  insert (top w hs i) (univ.image (fun t : Fin (w i - 2) => low w hs ⟨i, t⟩))

def cp (i : Fin m) : Fin s := low w hs ⟨i, ⟨0, by have := hw i; omega⟩⟩

def io (hm : 0 < m) (x : Finset (Fin s)) : Fin m :=
  ⟨min (univ.filter (fun i => ¬ (cp w hw hs i ∈ x ↔ top w hs i ∈ x))).card (m - 1), by omega⟩

theorem low_lt (p : (i : Fin m) × Fin (w i - 2)) : (low w hs p).val < ∑ i, (w i - 2) :=
  (finSigmaFinEquiv p).isLt

theorem low_inj (p p' : (i : Fin m) × Fin (w i - 2)) (h : low w hs p = low w hs p') : p = p' := by
  apply finSigmaFinEquiv.injective
  apply Fin.ext
  have := congrArg Fin.val h
  simpa [low] using this

theorem top_ne (i : Fin m) (p : (i : Fin m) × Fin (w i - 2)) : top w hs i ≠ low w hs p := by
  intro h
  have := congrArg Fin.val h
  have := low_lt w hs p
  simp only [top] at *
  omega

theorem top_mem (i j : Fin m) : top w hs i ∈ BB w hs j ↔ i = j := by
  simp only [BB, mem_insert, mem_image, mem_univ, true_and]
  constructor
  · rintro (h | ⟨t, h⟩)
    · apply Fin.ext; have := congrArg Fin.val h; simp only [top] at this; omega
    · exact absurd h.symm (top_ne w hs i _)
  · rintro rfl; left; rfl

theorem cp_mem (i j : Fin m) : cp w hw hs i ∈ BB w hs j ↔ i = j := by
  simp only [BB, cp, mem_insert, mem_image, mem_univ, true_and]
  constructor
  · rintro (h | ⟨t, h⟩)
    · exact absurd h.symm (top_ne w hs j _)
    · have := low_inj w hs _ _ h
      exact (congrArg Sigma.fst this).symm
  · rintro rfl; right; exact ⟨⟨0, by have := hw i; omega⟩, rfl⟩

theorem bdisj (i j : Fin m) (c : Fin s) (hi : c ∈ BB w hs i) (hj : c ∈ BB w hs j) : i = j := by
  simp only [BB, mem_insert, mem_image, mem_univ, true_and] at hi
  rcases hi with rfl | ⟨t, rfl⟩
  · exact (top_mem w hs i j).1 hj
  · simp only [BB, mem_insert, mem_image, mem_univ, true_and] at hj
    rcases hj with h | ⟨t', h⟩
    · exact absurd h.symm (top_ne w hs j _)
    · exact (congrArg Sigma.fst (low_inj w hs _ _ h)).symm

include hw in
theorem bcard (i : Fin m) : (BB w hs i).card + 1 = w i := by
  rw [BB, card_insert_of_notMem, card_image_of_injective, card_univ, Fintype.card_fin]
  · have := hw i; omega
  · intro t t' h
    have := low_inj w hs _ _ h
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at this
    exact this
  · simp only [mem_image, mem_univ, true_and]
    rintro ⟨t, h⟩; exact top_ne w hs i _ h.symm

theorem bT (i : Fin m) : BB w hs i ∩ univ.filter (fun c : Fin s => (∑ i, (w i - 2)) ≤ c.val) = {top w hs i} := by
  ext c
  simp only [BB, mem_inter, mem_insert, mem_image, mem_univ, true_and, mem_filter, mem_singleton]
  constructor
  · rintro ⟨h | ⟨t, rfl⟩, h2⟩
    · exact h
    · have := low_lt w hs ⟨i, t⟩; omega
  · rintro rfl; refine ⟨Or.inl rfl, ?_⟩; simp [top]

theorem io_inv (hm : 0 < m) (x : Finset (Fin s)) (j : Fin m) :
    io w hw hs hm (symmDiff x (BB w hs j)) = io w hw hs hm x := by
  unfold io
  congr 3
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_symmDiff, cp_mem, top_mem]
  by_cases h : i = j <;> simp [h] <;> tauto

theorem flipT (hm : 0 < m) (x : Finset (Fin s)) :
    ((symmDiff x (BB w hs (io w hw hs hm x)) ∩ univ.filter (fun c : Fin s => (∑ i, (w i - 2)) ≤ c.val)).card : ZMod 2) =
      (x ∩ univ.filter (fun c : Fin s => (∑ i, (w i - 2)) ≤ c.val)).card + 1 := by
  rw [inf_symmDiff_distrib_right, cs]
  erw [bT w hs]
  rw [card_singleton]; push_cast; ring

theorem xi (hm : 0 < m) (i : Fin m) : ∃ x : Finset (Fin s),
    x ∩ univ.filter (fun c : Fin s => (∑ i, (w i - 2)) ≤ c.val) = ∅ ∧ io w hw hs hm x = i := by
  refine ⟨(univ.filter (fun i' : Fin m => i'.val < i.val)).image (cp w hw hs), ?_, ?_⟩
  · ext c
    simp only [mem_inter, mem_image, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    rintro ⟨⟨i', _, rfl⟩, h⟩
    have := low_lt w hs ⟨i', ⟨0, by have := hw i'; omega⟩⟩
    simp only [cp] at h; omega
  · unfold io
    apply Fin.ext
    simp only
    have e : univ.filter (fun i' => ¬ (cp w hw hs i' ∈ (univ.filter (fun i' : Fin m => i'.val < i.val)).image (cp w hw hs) ↔
        top w hs i' ∈ (univ.filter (fun i' : Fin m => i'.val < i.val)).image (cp w hw hs))) = Iio i := by
      ext i'
      simp only [mem_filter, mem_univ, true_and, mem_image, mem_Iio]
      have t1 : ¬ ∃ a, a.val < i.val ∧ cp w hw hs a = top w hs i' := by
        rintro ⟨a, _, h⟩; exact top_ne w hs i' _ h.symm
      have t2 : (∃ a, a.val < i.val ∧ cp w hw hs a = cp w hw hs i') ↔ i' < i := by
        constructor
        · rintro ⟨a, ha, h⟩
          have := (cp_mem w hw hs a i').1 (h ▸ (cp_mem w hw hs i' i').2 rfl)
          subst this; exact ha
        · intro h; exact ⟨i', h, rfl⟩
      simp only [t1, t2, iff_false, not_not]
    rw [e, Fin.card_Iio]
    have := i.isLt; omega

end coords

section inst

variable {m : ℕ} (w : Fin m → ℕ) (hw : ∀ i, 3 ≤ w i) (hm : 0 < m) {s : ℕ}
  (hs : (∑ i, (w i - 2)) + m = s)

include hw hm hs in
theorem walkW : ∃ W : ℕ → Finset (Fin s),
    (∀ a b, a % 2 ^ (s + 1) = b % 2 ^ (s + 1) → W a = W b) ∧
    (∀ v, ((range (2 ^ (s + 1))).filter (fun j => W j = v)).card = 2) ∧
    (∀ j, (∃ c, symmDiff (W (j + 1)) (W j) = {c}) ∨ ∃ i, symmDiff (W (j + 1)) (W j) = BB w hs i) ∧
    (∀ c, ∃ j, symmDiff (W (j + 1)) (W j) = {c}) ∧
    (∀ i, ∃ j, symmDiff (W (j + 1)) (W j) = BB w hs i) ∧
    (∀ j i, symmDiff (W (j + 2)) (W (j + 1)) = BB w hs i →
      (symmDiff (W (j + 3)) (W (j + 2)) = BB w hs i ↔ symmDiff (W (j + 1)) (W j) ≠ BB w hs i)) := by
  set r := ∑ i, (w i - 2) with hr
  set L := 2 ^ r with hLdef
  set H := 2 ^ (m - 1) with hHdef
  set n := 2 ^ (s + 1) with hndef
  have hL : 1 ≤ L := Nat.one_le_two_pow
  have hH : 1 ≤ H := Nat.one_le_two_pow
  have hN : 2 ^ s = 2 * (L * H) := by
    rw [← hs, pow_add, show m = (m - 1) + 1 by omega, pow_succ]
    simp only [L, H, show m - 1 + 1 - 1 = m - 1 by omega]; ring
  have hn : n = 4 * (L * H) := by rw [hndef, pow_succ, hN]; ring
  let β : Finset (Fin s) → Finset (Fin s) := fun x => BB w hs (io w hw hs hm x)
  let T := univ.filter (fun c : Fin s => r ≤ c.val)
  have bne : ∀ i c, BB w hs i ≠ {c} := by
    intro i c e
    have := bcard w hw hs i; rw [e, card_singleton] at this; have := hw i; omega
  have dec2 : ∀ k, k < 2 ^ s → k = 2 * (L * (k / (2 * L))) + k % (2 * L) ∧ k / (2 * L) < H := by
    intro k hk
    have h1 := Nat.div_add_mod k (2 * L)
    refine ⟨by rw [← mul_assoc]; omega, ?_⟩
    by_contra hc; push Not at hc
    have := Nat.mul_le_mul_left L hc
    have : 2 * L * (k / (2 * L)) = 2 * (L * (k / (2 * L))) := by ring
    omega
  have slotF : ∀ k, k < 2 ^ s → k % (2 * L) < L →
      let j := 4 * (L * (k / (2 * L))) + 3 * (k % (2 * L))
      Wn s L n β j = gr s k ∧ Wn s L n β (j + 2) = gr s k ∧
      Wn s L n β (j + 1) = symmDiff (gr s k) (β (gr s k)) ∧ dw L n j = 3 * (k % (2 * L)) ∧
      dq L n j = k / (2 * L) ∧ dw L n (j + 1) = 3 * (k % (2 * L)) + 1 := by
    intro k hk hρ
    obtain ⟨e0, hq⟩ := dec2 k hk
    have E0 := enc hL hH hn (k / (2 * L)) (3 * (k % (2 * L))) hq (by omega)
    have E1 := enc hL hH hn (k / (2 * L)) (3 * (k % (2 * L)) + 1) hq (by omega)
    have E2 := enc hL hH hn (k / (2 * L)) (3 * (k % (2 * L)) + 2) hq (by omega)
    simp only [Wn, Wq]
    rw [← add_assoc] at E1 E2
    rw [E0.1, E0.2, E1.1, E1.2, E2.1, E2.2]
    rw [if_pos (show 3 * (k % (2 * L)) < 3 * L by omega), if_neg (show ¬ (3 * (k % (2 * L)) % 3 = 1) by omega),
      if_pos (show 3 * (k % (2 * L)) + 2 < 3 * L by omega),
      if_neg (show ¬ ((3 * (k % (2 * L)) + 2) % 3 = 1) by omega),
      if_pos (show 3 * (k % (2 * L)) + 1 < 3 * L by omega),
      if_pos (show (3 * (k % (2 * L)) + 1) % 3 = 1 by omega),
      show 3 * (k % (2 * L)) / 3 = k % (2 * L) by omega,
      show (3 * (k % (2 * L)) + 2) / 3 = k % (2 * L) by omega,
      show (3 * (k % (2 * L)) + 1) / 3 = k % (2 * L) by omega, ← e0]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have slotU : ∀ k, k < 2 ^ s → ¬ k % (2 * L) < L →
      let j := 4 * (L * (k / (2 * L))) + (3 * L + (k % (2 * L) - L))
      Wn s L n β j = gr s k ∧ dw L n j = 3 * L + (k % (2 * L) - L) := by
    intro k hk hρ
    obtain ⟨e0, hq⟩ := dec2 k hk
    have hk2 := Nat.mod_lt k (show 0 < 2 * L by omega)
    have E0 := enc hL hH hn (k / (2 * L)) (3 * L + (k % (2 * L) - L)) hq (by omega)
    simp only [Wn, Wq]
    rw [E0.1, E0.2, if_neg (by omega)]
    refine ⟨?_, rfl⟩
    congr 1; omega
  have hpar : ∀ k, k < 2 ^ s → (((gr s k ∩ T).card : ZMod 2) = 0 ↔ k % (2 * L) < L) := by
    intro k hk
    rw [par r k hk]; exact flagged k L hL
  refine ⟨Wn s L n β, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h; simp only [Wn, dq, dw]; rw [h]
  · have ge2 : ∀ v, 2 ≤ ((range n).filter (fun j => Wn s L n β j = v)).card := by
      intro v
      obtain ⟨k, hk, rfl⟩ := gsurj v
      by_cases hρ : k % (2 * L) < L
      · obtain ⟨a1, a2, -, a4, -, -⟩ := slotF k hk hρ
        obtain ⟨_, hq⟩ := dec2 k hk
        have : L * (k / (2 * L) + 1) ≤ L * H := Nat.mul_le_mul_left L hq
        rw [mul_add, mul_one] at this
        have sub : ({4 * (L * (k / (2 * L))) + 3 * (k % (2 * L)),
            4 * (L * (k / (2 * L))) + 3 * (k % (2 * L)) + 2} : Finset ℕ) ⊆
            (range n).filter (fun j => Wn s L n β j = gr s k) := by
          intro j hj
          simp only [mem_insert, mem_singleton] at hj
          simp only [mem_filter, mem_range]
          rcases hj with rfl | rfl
          · exact ⟨by omega, a1⟩
          · exact ⟨by omega, a2⟩
        have := card_le_card sub
        rwa [card_pair (by omega)] at this
      · obtain ⟨a1, a4⟩ := slotU k hk hρ
        obtain ⟨_, hq⟩ := dec2 k hk
        have hq2 : L * (k / (2 * L) + 1) ≤ L * H := Nat.mul_le_mul_left L hq
        rw [mul_add, mul_one] at hq2
        have hk2 := Nat.mod_lt k (show 0 < 2 * L by omega)
        set u := symmDiff (gr s k) (β (gr s k))
        obtain ⟨k', hk', hu⟩ := gsurj u
        have hl : ((gr s k' ∩ T).card : ZMod 2) = 0 := by
          rw [hu]
          have f := flipT w hw hs hm (gr s k)
          have g1 : ((gr s k ∩ T).card : ZMod 2) = 1 := (z1 _).1 ((hpar k hk).not.2 hρ)
          simp only [u, β]
          erw [f, g1]; rfl
        have hρ' := (hpar k' hk').1 hl
        obtain ⟨b1, -, b3, -, -, b6⟩ := slotF k' hk' hρ'
        obtain ⟨_, hq'⟩ := dec2 k' hk'
        have hq3 : L * (k' / (2 * L) + 1) ≤ L * H := Nat.mul_le_mul_left L hq'
        rw [mul_add, mul_one] at hq3
        have hb : β u = β (gr s k) := by
          simp only [β, u]; rw [io_inv]
        have sub : ({4 * (L * (k / (2 * L))) + (3 * L + (k % (2 * L) - L)),
            4 * (L * (k' / (2 * L))) + 3 * (k' % (2 * L)) + 1} : Finset ℕ) ⊆
            (range n).filter (fun j => Wn s L n β j = gr s k) := by
          intro j hj
          simp only [mem_insert, mem_singleton] at hj
          simp only [mem_filter, mem_range]
          rcases hj with rfl | rfl
          · exact ⟨by omega, a1⟩
          · refine ⟨by omega, ?_⟩
            rw [b3, hu, hb]; simp only [u]; exact symmDiff_symmDiff_cancel_right _ _
        have := card_le_card sub
        rwa [card_pair (by
          intro e
          have := congrArg (dw L n) e
          rw [a4, b6] at this; omega)] at this
    intro v
    have tot := card_eq_sum_card_fiberwise (f := Wn s L n β) (s := range n) (t := univ)
      (fun _ _ => mem_univ _)
    rw [card_range] at tot
    by_contra hne
    have lt : ∑ _v : Finset (Fin s), 2 < ∑ v, ((range n).filter (fun j => Wn s L n β j = v)).card :=
      sum_lt_sum (fun v _ => ge2 v) ⟨v, mem_univ _, by have := ge2 v; omega⟩
    rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, smul_eq_mul, ← tot] at lt
    rw [hndef, pow_succ] at lt; omega
  · intro j
    by_cases h1 : dw L n j < 3 * L ∧ dw L n j % 3 = 0
    · right; exact ⟨_, (stepA β hL hH hn j h1.1 h1.2).1⟩
    · by_cases h2 : dw L n j < 3 * L ∧ dw L n j % 3 = 1
      · right; exact ⟨_, (stepB β hL hH hn j h2.1 h2.2).1⟩
      · left; exact stepU β hL hH hn hN j (by tauto)
  · intro c
    have hc : 2 ^ c.val < 2 ^ s := Nat.pow_lt_pow_right (by norm_num) c.isLt
    have hc1 : 1 ≤ 2 ^ c.val := Nat.one_le_two_pow
    obtain ⟨j, e1, e2⟩ := lastslot β hL hH hn hN (2 ^ c.val - 1) (by omega)
    refine ⟨j, ?_⟩
    rw [e1, e2]
    have := gstep (2 ^ c.val - 1) c (by rw [Nat.sub_add_cancel hc1])
      (by rw [Nat.sub_add_cancel hc1]; intro h
          have := Nat.le_of_dvd (by positivity) h
          rw [pow_succ] at this; omega)
    exact this
  · intro i
    obtain ⟨x, hx, hix⟩ := xi w hw hs hm i
    obtain ⟨k, hk, rfl⟩ := gsurj x
    have hρ := (hpar k hk).1 (by erw [hx]; simp)
    obtain ⟨-, -, -, a4, a5, -⟩ := slotF k hk hρ
    refine ⟨4 * (L * (k / (2 * L))) + 3 * (k % (2 * L)), ?_⟩
    have := (stepA β hL hH hn _ (by rw [a4]; omega) (by rw [a4]; omega)).1
    unfold dN at this
    rw [this, a4, a5, show 3 * (k % (2 * L)) / 3 = k % (2 * L) by omega, ← (dec2 k hk).1]
    simp only [β]; rw [hix]
  · intro j i h
    have hS : ∀ j', ¬ (dw L n j' < 3 * L ∧ (dw L n j' % 3 = 0 ∨ dw L n j' % 3 = 1)) →
        symmDiff (Wn s L n β (j' + 1)) (Wn s L n β j') ≠ BB w hs i := by
      intro j' hj' e
      obtain ⟨c, hc⟩ := stepU β hL hH hn hN j' hj'
      unfold dN at hc; rw [hc] at e; exact bne i c e.symm
    by_cases hA : dw L n (j + 1) < 3 * L ∧ dw L n (j + 1) % 3 = 0
    · obtain ⟨a1, a2, a3⟩ := stepA β hL hH hn (j + 1) hA.1 hA.2
      unfold dN at a3
      constructor
      · intro _
        apply hS j
        rintro ⟨b1, b2 | b2⟩
        · have := (stepA β hL hH hn j b1 b2).2.1; omega
        · have := (stepB β hL hH hn j b1 b2).2; exact this ⟨hA.1, Or.inl hA.2⟩
      · intro _; rw [← h]; exact a3
    · by_cases hB : dw L n (j + 1) < 3 * L ∧ dw L n (j + 1) % 3 = 1
      · obtain ⟨p1, p2⟩ := predB hL hH hn j hB.1 hB.2
        have a3 := (stepA β hL hH hn j p1 p2).2.2
        unfold dN at a3
        have b2 := (stepB β hL hH hn (j + 1) hB.1 hB.2).2
        constructor
        · intro e; exact absurd e (hS (j + 2) b2)
        · intro e; exact absurd (a3.symm.trans h) e
      · exact absurd h (hS (j + 1) (by tauto))

end inst

theorem bridge {n s : ℕ} {i1 : DecidableEq (Fin n)} {i2 : DecidableEq (Fin s)} (σ : Equiv.Perm (Fin n))
    (F : Fin n → Finset (Fin s)) {ι : Type*} (P : ι → Finset (Fin n)) :
    (∀ U : Finset (Fin n), (∀ j, (U ∩ P j).card % 2 = ((U.image (fun x => σ x)) ∩ P j).card % 2) ↔
      ∃ (a : Finset (Fin s)) (b : Fin 2), ∀ x, x ∈ U ↔ ((F x ∩ a).card + b.val) % 2 = 1) ↔ Ex σ F P := by
  obtain rfl : i2 = (fun a b => instDecidableEqFin s a b) := Subsingleton.elim _ _
  simp only [pl σ, Ex, mem_aff]

theorem fc {α : Type*} [Fintype α] (p : α → Prop) {i1 i2 : DecidablePred p} :
    (@filter α p i1 univ).card = (@filter α p i2 univ).card := by
  congr

end PEqualNP.Outside.L_lib_1815

theorem PEqualNP.Outside.L_lib_1815 :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (m : Nat) (width : Fin m → Nat), 0 < m → (∀ i, 3 ≤ width i) →
  let s := ∑ i, (width i - 1)
  let n := 2 ^ (s + 1)
  let R := n - s - 1
  let Col := Finset (Fin n)
  let Word := Finset (Fin s)
  ∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, ∃ k : Nat, (σ^[k]) x = y) →
    ∃ F : Fin n → Word, (∀ v, (Finset.univ.filter (fun x => F x = v)).card = 2) ∧
      let exactOn := fun (h : Nat) (P : Fin h → Col) => ∀ U : Col,
        (∀ j, (U ∩ P j).card % 2 = ((U.image (fun x => σ x)) ∩ P j).card % 2) ↔
        ∃ (a : Word) (b : Fin 2), ∀ x : Fin n, x ∈ U ↔ ((F x ∩ a).card + b.val) % 2 = 1
      let tail := fun t : Nat => (Finset.univ.filter (fun i => t < width i)).card
      let wide := fun (h : Nat) (P : Fin h → Col) (t : Nat) =>
        (Finset.univ.filter (fun j => t < (P j).card)).card
      let cost := 2 * R + ∑ i, (width i - 2)
      (∀ (h : Nat) (P : Fin h → Col), exactOn h P →
        R ≤ h ∧ cost ≤ ∑ j, (P j).card ∧ ∀ t, 2 ≤ t → tail t ≤ wide h P t) ∧
      (∃ P : Fin R → Col, exactOn R P ∧ (∀ j, 2 ≤ (P j).card) ∧
        (∑ j, (P j).card) = cost ∧ ∀ t, 2 ≤ t → wide R P t = tail t) := by
  intro m width hm hw s n R Col Word σ hσ
  have hs : (∑ i, (width i - 2)) + m = s := by
    simp only [s]
    rw [Finset.sum_congr rfl (fun i _ => (by have := hw i; omega : width i - 1 = (width i - 2) + 1)),
      Finset.sum_add_distrib]
    simp
  obtain ⟨W, h1, h2, h3, h4, h5, h6⟩ := PEqualNP.Outside.L_lib_1815.walkW width hw hm hs
  have hn2 : 2 ≤ n := by
    simp only [n]; rw [pow_succ]; have : 1 ≤ 2 ^ s := Nat.one_le_two_pow; omega
  obtain ⟨F, G⟩ := PEqualNP.Outside.L_lib_1815.mkGood σ width _ hσ hn2 W h1 h2 h3 h4 h5 h6
    (PEqualNP.Outside.L_lib_1815.bdisj width hs) (PEqualNP.Outside.L_lib_1815.bcard width hw hs) hw
  obtain ⟨M1, P, M2, M3, M4, M5⟩ := PEqualNP.Outside.L_lib_1815.main_abs G rfl
  refine ⟨F, fun v => (PEqualNP.Outside.L_lib_1815.fc _).trans (G.two v), ?_⟩
  intro exactOn tail wide cost
  refine ⟨fun h Q hQ => ?_, P, (PEqualNP.Outside.L_lib_1815.bridge σ F P).2 M2, M3, M4, fun t ht => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := M1 h Q ((PEqualNP.Outside.L_lib_1815.bridge σ F Q).1 hQ)
    refine ⟨a1, a2, fun t _ => ?_⟩
    exact ((PEqualNP.Outside.L_lib_1815.fc _).trans_le (a3 t)).trans (PEqualNP.Outside.L_lib_1815.fc _).le
  · exact ((PEqualNP.Outside.L_lib_1815.fc _).trans (M5 t ht)).trans (PEqualNP.Outside.L_lib_1815.fc _)
