import Mathlib
import PEqualNP.Defs

open Finset
open scoped BigOperators Classical

namespace PEqualNP.Outside.L_lib_3029

abbrev Bits := Bool × Bool

def sign (b : Bool) : ℝ := if b then -1 else 1

def edge (p q : Bits) : ℝ :=
  sign (p.1 && q.1) * sign (p.2 && q.2)

def rev (p : Bits) : Bits := (p.2, p.1)

def split (p : Bits) : Prop := p.1 ≠ p.2

lemma edge_rev (p q : Bits) : edge (rev p) (rev q) = edge p q := by
  simp [edge, rev, mul_comm]

lemma edge_rev_right (p q : Bits) (hp : ¬ split p) :
    edge p (rev q) = edge p q := by
  obtain ⟨a,b⟩ := p
  simp [split] at hp
  subst b
  simp [edge, rev, mul_comm]

lemma edge_of_split (p q : Bits) (hp : split p) (hq : split q) :
    edge p q = -(sign p.1 * sign q.1) := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [edge, split, sign] at *

lemma sign_sq (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign]

lemma sign_flip (p : Bits) (hp : split p) : sign (rev p).1 = -sign p.1 := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> norm_num [split, sign, rev] at *

def tail (a : ℕ → Bits) (j i : ℕ) : Bits :=
  if j < i then rev (a i) else a i

lemma edge_tail (a : ℕ → Bits) (j i : ℕ) (hj : ¬ split (a j)) :
    edge (tail a j i) (tail a j (i+1)) = edge (a i) (a (i+1)) := by
  by_cases h₁ : j < i
  · have h₂ : j < i+1 := by omega
    simp [tail, h₁, h₂, edge_rev]
  · by_cases h₂ : j < i+1
    · have he : i = j := by omega
      subst i
      simp [tail, edge_rev_right _ _ hj]
    · simp [tail, h₁, h₂]

def score (k : ℕ) (a : ℕ → Bits) : ℝ :=
  sign (a 0).1 * sign (a k).1 * ∏ i ∈ range k, edge (a i) (a (i+1))

lemma score_tail (a : ℕ → Bits) {j k : ℕ} (hk : j < k)
    (hj : ¬ split (a j)) (hs : split (a k)) :
    score k (tail a j) = -score k a := by
  have he : (∏ i ∈ range k, edge (tail a j i) (tail a j (i+1))) =
      ∏ i ∈ range k, edge (a i) (a (i+1)) :=
    Finset.prod_congr rfl fun i _ => edge_tail a j i hj
  unfold score
  rw [he]
  change sign (tail a j 0).1 * sign (tail a j k).1 * _ = _
  rw [show tail a j 0 = a 0 by simp [tail], show tail a j k = rev (a k) by simp [tail, hk],
    sign_flip _ hs]
  ring

lemma score_of_split (a : ℕ → Bits) (k : ℕ) (ha : ∀ i ≤ k, split (a i)) :
    score k a = (-1) ^ k := by
  have hp (i : ℕ) (hi : i ≤ k) :
      (∏ j ∈ range i, edge (a j) (a (j+1))) =
        (-1) ^ i * sign (a 0).1 * sign (a i).1 := by
    induction i with
    | zero => simp [pow_zero, sign_sq]
    | succ i ih =>
      rw [Finset.prod_range_succ, ih (by omega), edge_of_split _ _ (ha _ (by omega)) (ha _ hi),
        pow_succ]
      calc
        _ = (-1) ^ i * -1 * sign (a 0).1 * sign (a (i+1)).1 *
            (sign (a i).1 * sign (a i).1) := by ring
        _ = _ := by rw [sign_sq, mul_one]
  unfold score
  rw [hp k le_rfl]
  calc
    _ = (-1) ^ k * (sign (a 0).1 * sign (a 0).1) *
          (sign (a k).1 * sign (a k).1) := by ring
    _ = _ := by simp only [sign_sq, mul_one]

abbrev Profile (k : ℕ) := Fin (k+1) → Bits

def extend {k : ℕ} (a : Profile k) (i : ℕ) : Bits :=
  if hi : i < k+1 then a ⟨i, hi⟩ else (false, false)

def tailFin {k : ℕ} (a : Profile k) (j : ℕ) : Profile k :=
  fun i => if j < i.val then rev (a i) else a i

lemma extend_tailFin {k : ℕ} (a : Profile k) (j : ℕ) :
    extend (tailFin a j) = tail (extend a) j := by
  funext i
  by_cases hi : i < k+1
  · simp [extend, hi, tailFin, tail]
  · simp [extend, hi, tail, rev]

lemma tailFin_twice {k : ℕ} (a : Profile k) (j : ℕ) :
    tailFin (tailFin a j) j = a := by
  funext i
  by_cases hi : j < i.val <;> simp [tailFin, hi, rev]

lemma split_tail {k : ℕ} (a : Profile k) (j i : ℕ) :
    split (extend (tailFin a j) i) ↔ split (extend a i) := by
  rw [extend_tailFin]
  by_cases hi : j < i <;> simp [tail, hi, split, rev, ne_comm]

-- Swapping the tails after the first equal column cancels each nonsplit profile.
lemma weighted_score {k : ℕ} (S : Finset (Profile k)) (w : Profile k → ℝ)
    (hEnd : ∀ a ∈ S, split (extend a k))
    (hStable : ∀ a ∈ S, ∀ j < k, ¬ split (extend a j) → tailFin a j ∈ S)
    (hWeight : ∀ a ∈ S, ∀ j < k, ¬ split (extend a j) → w (tailFin a j) = w a) :
    (∑ a ∈ S, w a * score k (extend a)) =
      (∑ a ∈ S.filter (fun a => ∀ i ≤ k, split (extend a i)), w a) * (-1)^k := by
  classical
  let bad (a : Profile k) := ∃ j, j < k ∧ ¬ split (extend a j)
  have opposite (a : Profile k) (ha : a ∈ S) :
      ¬ bad a ↔ ∀ i ≤ k, split (extend a i) := by
    constructor
    · intro hn i hi
      by_cases he : i = k
      · subst i
        exact hEnd a ha
      · by_contra hs
        exact hn ⟨i, by omega, hs⟩
    · intro hs ⟨i, hi, hh⟩
      exact hh (hs i hi.le)
  have hz : (∑ a ∈ S.filter bad, w a * score k (extend a)) = 0 := by
    have findBad (a : Profile k) (ha : a ∈ S.filter bad) : bad a :=
      (mem_filter.mp ha).2
    let changeTail (a : Profile k) (ha : a ∈ S.filter bad) :=
      tailFin a (Nat.find (findBad a ha))
    have hsame (a : Profile k) (ha : a ∈ S.filter bad) (i : ℕ) :
        (i < k ∧ ¬ split (extend (changeTail a ha) i)) ↔
          (i < k ∧ ¬ split (extend a i)) := by
      simp only [changeTail, split_tail]
    have hmem (a : Profile k) (ha : a ∈ S.filter bad) :
        changeTail a ha ∈ S.filter bad := by
      obtain ⟨hj, he⟩ := Nat.find_spec (findBad a ha)
      exact mem_filter.mpr ⟨hStable a (mem_filter.mp ha).1 _ hj he,
        ⟨_, (hsame a ha _).2 ⟨hj, he⟩⟩⟩
    have hneg (a : Profile k) (ha : a ∈ S.filter bad) :
        score k (extend (changeTail a ha)) = -score k (extend a) := by
      obtain ⟨hj, he⟩ := Nat.find_spec (findBad a ha)
      simpa only [changeTail, extend_tailFin] using score_tail (extend a) hj he
        (hEnd a (mem_filter.mp ha).1)
    have hw (a : Profile k) (ha : a ∈ S.filter bad) : w (changeTail a ha) = w a := by
      obtain ⟨hj, he⟩ := Nat.find_spec (findBad a ha)
      exact hWeight a (mem_filter.mp ha).1 _ hj he
    refine Finset.sum_involution changeTail (fun a ha => by rw [hneg a ha, hw a ha]; ring)
      (fun a ha hn he => ?_) hmem (fun a ha => ?_)
    · have hh := hneg a ha
      rw [he] at hh
      apply hn
      have hs : score k (extend a) = 0 := by linarith
      simp [hs]
    · have hj : Nat.find (findBad (changeTail a ha) (hmem a ha)) =
          Nat.find (findBad a ha) := by
        apply le_antisymm
        · exact Nat.find_min' _ ((hsame a ha _).2 (Nat.find_spec (findBad a ha)))
        · exact Nat.find_min' _ ((hsame a ha _).1
            (Nat.find_spec (findBad (changeTail a ha) (hmem a ha))))
      dsimp only [changeTail] at hj ⊢
      rw [hj, tailFin_twice]
  rw [← Finset.sum_filter_add_sum_filter_not S bad, hz, zero_add]
  have he : S.filter (fun a => ¬ bad a) = S.filter (fun a => ∀ i ≤ k, split (extend a i)) := by
    ext a
    simp only [mem_filter]
    exact and_congr_right (opposite a)
  rw [he]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [score_of_split _ _ (mem_filter.mp ha).2]
def pinned {V : Type*} [Fintype V] [DecidableEq V] (a b : V) (m : ℕ) :
    Finset (Finset V) :=
  univ.filter fun U => a ∈ U ∧ b ∉ U ∧ U.card = m+1

lemma pinned_card {V : Type*} [Fintype V] [DecidableEq V]
    (a b : V) (hab : a ≠ b) (m : ℕ) (hV : Fintype.card V = 2*m+2) :
    (pinned a b m).card = (2*m).choose m := by
  let pool := ((univ : Finset V).erase a).erase b
  have hpool : pool.card = 2*m := by
    have ha : a ∈ (univ : Finset V) := mem_univ _
    have hb : b ∈ (univ : Finset V).erase a :=
      mem_erase.mpr ⟨Ne.symm hab, mem_univ _⟩
    dsimp only [pool]
    rw [card_erase_of_mem hb, card_erase_of_mem ha, card_univ, hV]
    omega
  rw [← hpool, ← card_powersetCard]
  symm
  refine Finset.card_bij (fun U _ => insert a U) ?_ ?_ ?_
  · intro U hU
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hU
    have hna : a ∉ U := fun ha => notMem_erase a univ (mem_of_mem_erase (hsub ha))
    have hnb : b ∉ U := fun hb => notMem_erase b _ (hsub hb)
    exact mem_filter.mpr ⟨mem_univ _, mem_insert_self _ _,
      fun h => (mem_insert.mp h).elim (Ne.symm hab) hnb, by rw [card_insert_of_notMem hna, hcard]⟩
  · intro U hU W hW he
    have remove (T : Finset V) (hT : T ∈ pool.powersetCard m) : (insert a T).erase a = T := by
      have hn : a ∉ T := fun ha =>
        notMem_erase a univ (mem_of_mem_erase ((mem_powersetCard.mp hT).1 ha))
      exact erase_insert hn
    rw [← remove U hU, ← remove W hW, he]
  · intro U hU
    obtain ⟨_, ha, hb, hc⟩ := mem_filter.mp hU
    refine ⟨U.erase a, mem_powersetCard.mpr ⟨?_, ?_⟩, insert_erase ha⟩
    · intro x hx
      refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ _⟩⟩
      intro hx'
      subst x
      exact hb (mem_of_mem_erase hx)
    · rw [card_erase_of_mem ha, hc, Nat.add_sub_cancel]

def terminalSplit {V : Type*} [DecidableEq V] (a b : V) (U : Finset V) : Prop :=
  a ∈ U ↔ b ∉ U

lemma terminalSplit_iff {V : Type*} [DecidableEq V] (a b : V) (U : Finset V) :
    terminalSplit a b U ↔ (a ∈ U ∧ b ∉ U) ∨ (b ∈ U ∧ a ∉ U) := by
  unfold terminalSplit
  tauto

noncomputable def half {V : Type*} [Fintype V] [DecidableEq V] (a b : V) (m : ℕ) :
    Finset (Finset V) :=
  univ.filter fun U => U.card = m+1 ∧ terminalSplit a b U

lemma half_card {V : Type*} [Fintype V] [DecidableEq V]
    (a b : V) (hab : a ≠ b) (m : ℕ) (hV : Fintype.card V = 2*m+2) :
    (half a b m).card = 2 * (2*m).choose m := by
  have he : half a b m = pinned a b m ∪ pinned b a m := by
    ext U
    simp only [half, pinned, mem_filter, mem_univ, true_and, mem_union, terminalSplit_iff]
    tauto
  have hd : Disjoint (pinned a b m) (pinned b a m) := by
    refine Finset.disjoint_left.mpr ?_
    intro U h₁ h₂
    exact (mem_filter.mp h₁).2.2.1 (mem_filter.mp h₂).2.1
  rw [he, card_union_of_disjoint hd, pinned_card _ _ hab _ hV, pinned_card _ _ hab.symm _ hV]
  exact (two_mul _).symm

abbrev WalkMap (k : ℕ) (V : Type*) := (Fin 2 × Fin (k+1)) ≃ (V ⊕ V)

def joins {V : Type*} (e : V × V) (x y : V ⊕ V) : Prop :=
  (x = Sum.inl e.1 ∧ y = Sum.inr e.2) ∨
  (x = Sum.inr e.2 ∧ y = Sum.inl e.1)

def follows {k : ℕ} {V : Type*} (f : WalkMap k V) (D : Finset (V × V)) : Prop :=
  ∀ (j : Fin 2) (i : Fin k), ∃ e ∈ D, joins e (f (j, i.castSucc)) (f (j, i.succ))

lemma joins_sides {V : Type*} {e : V × V} {x y : V ⊕ V} (h : joins e x y) :
    y.isLeft = !x.isLeft := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

lemma even_side {k : ℕ} {V : Type*} {f : WalkMap k V} {D : Finset (V × V)}
    (hf : follows f D) (j : Fin 2) (h0 : (f (j,0)).isLeft = true)
    (i : Fin (k+1)) : (f (j,i)).isLeft = decide (i.val % 2 = 0) := by
  obtain ⟨u, hu⟩ := i
  induction u with
  | zero => simpa using h0
  | succ u ih =>
    let v : Fin k := ⟨u, by omega⟩
    obtain ⟨e, _, he⟩ := hf j v
    have hh := joins_sides he
    change (f (j, ⟨u+1,hu⟩)).isLeft = !(f (j, ⟨u,by omega⟩)).isLeft at hh
    rw [hh, ih (by omega)]
    change (!decide (u % 2 = 0)) = decide ((u+1) % 2 = 0)
    by_cases h : u % 2 = 0
    · have h' : (u+1) % 2 ≠ 0 := by omega
      simp [h, h']
    · have h' : (u+1) % 2 = 0 := by omega
      simp [h, h']

noncomputable def stepEdge {k : ℕ} {V : Type*} {f : WalkMap k V} {D : Finset (V × V)}
    (hf : follows f D) (j : Fin 2) (i : Fin k) : V × V :=
  (hf j i).choose

lemma stepEdge_spec {k : ℕ} {V : Type*} {f : WalkMap k V} {D : Finset (V × V)}
    (hf : follows f D) (j : Fin 2) (i : Fin k) :
    stepEdge hf j i ∈ D ∧ joins (stepEdge hf j i) (f (j,i.castSucc)) (f (j,i.succ)) :=
  (hf j i).choose_spec

lemma stepEdge_injective {k : ℕ} {V : Type*} {f : WalkMap k V} {D : Finset (V × V)}
    (hf : follows f D) : Function.Injective (fun x : Fin 2 × Fin k => stepEdge hf x.1 x.2) := by
  rintro ⟨j,i⟩ ⟨j',i'⟩ he
  have h := (stepEdge_spec hf j i).2
  have h' := (stepEdge_spec hf j' i').2
  change stepEdge hf j i = stepEdge hf j' i' at he
  rw [← he] at h'
  rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
    rcases h' with ⟨ha',hb'⟩ | ⟨ha',hb'⟩
  · have h := f.injective (ha.trans ha'.symm)
    exact Prod.ext (congrArg (fun x : Fin 2 × Fin (k+1) => x.1) h) (Fin.ext (congrArg (fun x => x.2.val) h))
  · have h₁ := congrArg (fun x => x.2.val) (f.injective (ha.trans hb'.symm))
    have h₂ := congrArg (fun x => x.2.val) (f.injective (hb.trans ha'.symm))
    change i.val = i'.val+1 at h₁
    change i.val+1 = i'.val at h₂
    omega
  · have h₁ := congrArg (fun x => x.2.val) (f.injective (ha.trans hb'.symm))
    have h₂ := congrArg (fun x => x.2.val) (f.injective (hb.trans ha'.symm))
    change i.val = i'.val+1 at h₁
    change i.val+1 = i'.val at h₂
    omega
  · have h := f.injective (ha.trans ha'.symm)
    exact Prod.ext (congrArg (fun x : Fin 2 × Fin (k+1) => x.1) h) (Fin.ext (congrArg (fun x => x.2.val) h))

lemma edges_eq_map {k : ℕ} {V : Type*} {f : WalkMap k V} {D : Finset (V × V)}
    (hf : follows f D) (hcard : D.card = 2*k) :
    (univ : Finset (Fin 2 × Fin k)).map
      ⟨fun x => stepEdge hf x.1 x.2, stepEdge_injective hf⟩ = D := by
  apply eq_of_subset_of_card_le
  · intro e he
    obtain ⟨⟨j,i⟩, _, rfl⟩ := mem_map.mp he
    exact (stepEdge_spec hf j i).1
  · simp [hcard]

abbrev Rect (V : Type*) := Finset V × Finset V

def flag {V : Type*} [DecidableEq V] (z : Rect V) : V ⊕ V → Bool
  | .inl v => decide (v ∈ z.1)
  | .inr v => decide (v ∈ z.2)

def pullProfile {k : ℕ} {V : Type*} [DecidableEq V] (f : WalkMap k V) (z : Rect V) :
    Profile k :=
  fun i => (flag z (f (0,i)), flag z (f (1,i)))

def profileFlag {k : ℕ} (a : Profile k) (j : Fin 2) (i : Fin (k+1)) : Bool :=
  if j = 0 then (a i).1 else (a i).2

lemma profileFlag_pull {k : ℕ} {V : Type*} [DecidableEq V]
    (f : WalkMap k V) (z : Rect V) (j : Fin 2) (i : Fin (k+1)) :
    profileFlag (pullProfile f z) j i = flag z (f (j,i)) := by
  fin_cases j <;> simp [profileFlag, pullProfile]

noncomputable def pushProfile {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (f : WalkMap k V) (a : Profile k) : Rect V :=
  (univ.filter fun v => profileFlag a (f.symm (.inl v)).1 (f.symm (.inl v)).2 = true,
   univ.filter fun v => profileFlag a (f.symm (.inr v)).1 (f.symm (.inr v)).2 = true)

lemma flag_push {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (f : WalkMap k V) (a : Profile k) (x : V ⊕ V) :
    flag (pushProfile f a) x = profileFlag a (f.symm x).1 (f.symm x).2 := by
  cases x <;> simp [flag, pushProfile]

noncomputable def profileEquiv {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (f : WalkMap k V) : Rect V ≃ Profile k where
  toFun := pullProfile f
  invFun := pushProfile f
  left_inv z := by
    have h (x : V ⊕ V) : flag (pushProfile f (pullProfile f z)) x = flag z x := by
      rw [flag_push, profileFlag_pull, Prod.mk.eta, Equiv.apply_symm_apply]
    apply Prod.ext <;> ext v
    · simpa [flag] using h (.inl v)
    · simpa [flag] using h (.inr v)
  right_inv a := by
    funext i
    apply Prod.ext <;> simp [pullProfile, flag_push, profileFlag]

noncomputable def rectParity {V : Type*} [DecidableEq V] (D : Finset (V × V)) (z : Rect V) : ℝ :=
  if (D ∩ (z.1 ×ˢ z.2)).card % 2 = 0 then 1 else -1

lemma rectParity_prod {V : Type*} [DecidableEq V] (D : Finset (V × V)) (z : Rect V) :
    rectParity D z = ∏ e ∈ D, sign (flag z (.inl e.1) && flag z (.inr e.2)) := by
  have hh : D ∩ (z.1 ×ˢ z.2) = D.filter (fun e => e ∈ z.1 ×ˢ z.2) := by
    ext e
    simp
  unfold rectParity
  rw [hh]
  have hp (n : ℕ) : (if n % 2 = 0 then (1 : ℝ) else -1) = (-1)^n := by
    rw [neg_one_pow_eq_pow_mod_two]
    have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hn with hn | hn <;> simp [hn]
  rw [hp, ← Finset.prod_const, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro e he
  by_cases h₁ : e.1 ∈ z.1 <;> by_cases h₂ : e.2 ∈ z.2 <;> simp [flag, sign, h₁, h₂]

lemma path_edge_product {k : ℕ} {V : Type*} [DecidableEq V] {D : Finset (V × V)}
    {f : WalkMap k V} (hf : follows f D) (hcard : D.card = 2*k) (z : Rect V) :
    rectParity D z = ∏ i ∈ range k, edge (extend (pullProfile f z) i)
      (extend (pullProfile f z) (i+1)) := by
  rw [rectParity_prod, ← edges_eq_map hf hcard, Finset.prod_map]
  rw [Fintype.prod_prod_type_right]
  rw [← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Fin.prod_univ_two]
  have hi₁ : i.val < k+1 := by omega
  have hi₂ : i.val+1 < k+1 := by omega
  simp only [extend, dite_eq_left hi₁, dite_eq_left hi₂, pullProfile, edge]
  change _ = sign (flag z (f (0,i.castSucc)) && flag z (f (0,i.succ))) *
    sign (flag z (f (1,i.castSucc)) && flag z (f (1,i.succ)))
  congr 1 <;> dsimp only [Function.Embedding.coeFn_mk] <;> first
    | rcases (stepEdge_spec hf 0 i).2 with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      all_goals simp only [h₁,h₂, Bool.and_comm]
    | rcases (stepEdge_spec hf 1 i).2 with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      all_goals simp only [h₁,h₂, Bool.and_comm]

def good {V : Type*} (s t : V) (D : Finset (V × V)) : Prop :=
  ∃ (c p : Fin 3) (left right : V → Fin 3),
    c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
      (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2

noncomputable def label {V : Type*} (s t : V) (D : Finset (V × V)) : ℝ :=
  if good s t D then 1 else -1

lemma color_switch : ∀ c p x y : Fin 3, c ≠ p → x ≠ c → y ≠ c → x ≠ y →
    (y = p ↔ x ≠ p) := by decide

lemma path_color {k : ℕ} {V : Type*} {f : WalkMap k V} {D : Finset (V × V)}
    (hf : follows f D) (color : V ⊕ V → Fin 3) (c p : Fin 3) (hcp : c ≠ p)
    (havoid : ∀ x, color x ≠ c)
    (hedge : ∀ e ∈ D, color (.inl e.1) ≠ color (.inr e.2))
    (j : Fin 2) (hstart : color (f (j, 0)) ≠ p) (i : Fin (k+1)) :
    color (f (j,i)) = p ↔ i.val % 2 = 1 := by
  obtain ⟨u, hu⟩ := i
  induction u with
  | zero =>
    have hz : (⟨0,hu⟩ : Fin (k+1)) = 0 := Fin.ext rfl
    simp [hz, hstart]
  | succ u ih =>
    let v : Fin k := ⟨u, by omega⟩
    obtain ⟨e, he, hj⟩ := hf j v
    have heq : color (f (j,v.castSucc)) ≠ color (f (j,v.succ)) := by
      rcases hj with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · simpa only [h₁,h₂] using hedge e he
      · simpa only [h₁,h₂] using (hedge e he).symm
    rw [show (⟨u+1,hu⟩ : Fin (k+1)) = v.succ from rfl,
      color_switch c p _ _ hcp (havoid _) (havoid _) heq]
    change (¬color (f (j,⟨u,by omega⟩)) = p) ↔ (u+1) % 2 = 1
    rw [ih (by omega)]
    change (¬u % 2 = 1) ↔ (u+1) % 2 = 1
    omega

lemma label_straight {k : ℕ} {V : Type*} {f : WalkMap k V} {D : Finset (V × V)}
    (hf : follows f D) (hk : k % 2 = 1) (s t : V)
    (hs : f (0,0) = .inl s) (ht : f (0,Fin.last k) = .inr t) :
    label s t D = -1 := by
  unfold label
  rw [ite_eq_right]
  rintro ⟨c,p,L,R,hcp,hs',ht',havoid,he⟩
  let color : V ⊕ V → Fin 3 := Sum.elim L R
  have h (x : V ⊕ V) : color x ≠ c := by
    cases x with
    | inl x => exact (havoid x).1
    | inr x => exact (havoid x).2
  have hstart : color (f (0,0)) ≠ p := hs ▸ hs'
  have heq := (path_color hf color c p hcp h he 0 hstart (Fin.last k)).2 hk
  rw [ht] at heq
  exact ht' heq

def laneColor {k : ℕ} {V : Type*} (f : WalkMap k V) (x : V ⊕ V) : Fin 3 :=
  if ((f.symm x).1 = 0 ↔ x.isLeft = true) then 1 else 0

lemma laneColor_avoid {k : ℕ} {V : Type*} (f : WalkMap k V) (x : V ⊕ V) :
    laneColor f x ≠ 2 := by
  unfold laneColor
  split <;> decide

lemma laneColor_edges {k : ℕ} {V : Type*} {f : WalkMap k V} {D : Finset (V × V)}
    (hf : follows f D) (hc : D.card = 2*k) :
    ∀ e ∈ D, laneColor f (.inl e.1) ≠ laneColor f (.inr e.2) := by
  intro e he
  rw [← edges_eq_map hf hc] at he
  obtain ⟨⟨j,i⟩, _, rfl⟩ := mem_map.mp he
  change laneColor f (.inl (stepEdge hf j i).1) ≠ laneColor f (.inr (stepEdge hf j i).2)
  rcases (stepEdge_spec hf j i).2 with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · unfold laneColor
    rw [← h₁, ← h₂, f.symm_apply_apply, f.symm_apply_apply, h₁, h₂]
    by_cases hj : j = 0 <;> simp [hj]
  · unfold laneColor
    rw [← h₂, ← h₁, f.symm_apply_apply, f.symm_apply_apply, h₂, h₁]
    by_cases hj : j = 0 <;> simp [hj]

lemma label_crossed {k : ℕ} {V : Type*} {f : WalkMap k V} {D : Finset (V × V)}
    (hf : follows f D) (hc : D.card = 2*k) (s t : V)
    (hs : f (0,0) = .inl s) (ht : f (1,Fin.last k) = .inr t) :
    label s t D = 1 := by
  unfold label
  rw [ite_eq_left]
  refine ⟨2, 0, (fun v => laneColor f (.inl v)), (fun v => laneColor f (.inr v)),
    by decide, ?_, ?_, fun v => ⟨laneColor_avoid _ _, laneColor_avoid _ _⟩, laneColor_edges hf hc⟩
  · change laneColor f (.inl s) ≠ 0
    unfold laneColor
    rw [← hs, f.symm_apply_apply, hs]
    norm_num
  · change laneColor f (.inr t) ≠ 0
    unfold laneColor
    rw [← ht, f.symm_apply_apply, ht]
    norm_num

abbrev ShorePerm (V : Type*) := Equiv.Perm V × Equiv.Perm V

def rectMap {V : Type*} (p : ShorePerm V) (z : Rect V) : Rect V :=
  (z.1.map p.1.toEmbedding, z.2.map p.2.toEmbedding)

lemma flag_rectMap {V : Type*} [DecidableEq V] (p : ShorePerm V) (z : Rect V) (x : V ⊕ V) :
    flag (rectMap p z) (Equiv.sumCongr p.1 p.2 x) = flag z x := by
  cases x <;> simp [rectMap, flag]

def swapLane : Equiv.Perm (Fin 2) := Equiv.swap 0 1

lemma swapLane_zero : swapLane 0 = 1 := by decide

lemma swapLane_one : swapLane 1 = 0 := by decide

def slotSwitch {k : ℕ} (b : Fin (k+1) → Bool) : Equiv.Perm (Fin 2 × Fin (k+1)) where
  toFun x := (if b x.2 then swapLane x.1 else x.1, x.2)
  invFun x := (if b x.2 then swapLane x.1 else x.1, x.2)
  left_inv := by
    rintro ⟨j,i⟩
    cases hj : b i <;> fin_cases j <;> simp [hj, swapLane_zero, swapLane_one]
  right_inv := by
    rintro ⟨j,i⟩
    cases hj : b i <;> fin_cases j <;> simp [hj, swapLane_zero, swapLane_one]

def shoreRestrict {V : Type*} (p : Equiv.Perm (V ⊕ V))
    (hp : ∀ x, (p x).isLeft = x.isLeft) : ShorePerm V :=
  (((Equiv.sumIsLeft : {x : V ⊕ V // x.isLeft} ≃ V)).symm.trans
     ((p.subtypeEquiv (fun x => by simp [hp])).trans ((Equiv.sumIsLeft : {x : V ⊕ V // x.isLeft} ≃ V))),
   ((Equiv.sumIsRight : {x : V ⊕ V // x.isRight} ≃ V)).symm.trans
     ((p.subtypeEquiv (fun x => by
       have hh (y : V ⊕ V) : y.isRight = !y.isLeft := by cases y <;> rfl
       rw [hh x, hh (p x), hp x])).trans ((Equiv.sumIsRight : {x : V ⊕ V // x.isRight} ≃ V))))

lemma shoreRestrict_apply {V : Type*} (p : Equiv.Perm (V ⊕ V))
    (hp : ∀ x, (p x).isLeft = x.isLeft) (x : V ⊕ V) :
    Equiv.sumCongr (shoreRestrict p hp).1 (shoreRestrict p hp).2 x = p x := by
  cases x with
  | inl x =>
    obtain ⟨y, hy⟩ : ∃ y, p (.inl x) = .inl y := by
      specialize hp (.inl x)
      cases hh : p (.inl x) <;> simp_all
    change Sum.inl _ = _
    simp [shoreRestrict, Equiv.sumIsLeft, hy]
  | inr x =>
    obtain ⟨y, hy⟩ : ∃ y, p (.inr x) = .inr y := by
      specialize hp (.inr x)
      cases hh : p (.inr x) <;> simp_all
    change Sum.inr _ = _
    simp [shoreRestrict, Equiv.sumIsRight, hy]

def spin {k : ℕ} {V : Type*} (f : WalkMap k V) (b : Fin (k+1) → Bool) :
    Equiv.Perm (V ⊕ V) :=
  f.symm.trans ((slotSwitch b).trans f)

lemma spin_apply {k : ℕ} {V : Type*} (f : WalkMap k V) (b : Fin (k+1) → Bool)
    (j : Fin 2) (i : Fin (k+1)) :
    spin f b (f (j,i)) = f (if b i then swapLane j else j, i) := by
  simp [spin, slotSwitch]

def spinShore {k : ℕ} {V : Type*} (f : WalkMap k V)
    (hside : ∀ j i, (f (j,i)).isLeft = decide (i.val % 2 = 0))
    (b : Fin (k+1) → Bool) : ShorePerm V :=
  shoreRestrict (spin f b) (fun x => by
    obtain ⟨⟨j,i⟩,rfl⟩ := f.surjective x
    rw [spin_apply, hside, hside])

lemma spinShore_apply {k : ℕ} {V : Type*} (f : WalkMap k V)
    (hside : ∀ j i, (f (j,i)).isLeft = decide (i.val % 2 = 0))
    (b : Fin (k+1) → Bool) (x : V ⊕ V) :
    Equiv.sumCongr (spinShore f hside b).1 (spinShore f hside b).2 x = spin f b x :=
  shoreRestrict_apply .. 

lemma pull_spin {k : ℕ} {V : Type*} [DecidableEq V] (f : WalkMap k V)
    (hside : ∀ j i, (f (j,i)).isLeft = decide (i.val % 2 = 0))
    (b : Fin (k+1) → Bool) (z : Rect V) (i : Fin (k+1)) :
    pullProfile f (rectMap (spinShore f hside b) z) i =
      if b i then rev (pullProfile f z i) else pullProfile f z i := by
  have h (j : Fin 2) := flag_rectMap (spinShore f hside b) z (f (j,i))
  simp only [spinShore_apply, spin_apply] at h
  cases hb : b i
  · simp only [hb, Bool.false_eq_true, ite_false] at h
    exact Prod.ext (h 0) (h 1)
  · have h₀ := h 0
    have h₁ := h 1
    simp only [hb, ite_true, swapLane_zero] at h₀
    simp only [hb, ite_true, swapLane_one] at h₁
    exact Prod.ext h₁ h₀

lemma terminalSplit_decide {V : Type*} [DecidableEq V] (s l : V) (U : Finset V) :
    terminalSplit s l U ↔ (decide (s ∈ U) : Bool) ≠ decide (l ∈ U) := by
  by_cases hs : s ∈ U <;> by_cases hl : l ∈ U <;> simp [terminalSplit, hs, hl]

noncomputable def orientation {V : Type*} [DecidableEq V] (s t : V) (z : Rect V) : ℝ :=
  sign (flag z (.inl s)) * sign (flag z (.inr t))

lemma orientation_eq {V : Type*} [DecidableEq V] (s t : V) (z : Rect V) :
    orientation s t z = if (s ∈ z.1 ↔ t ∈ z.2) then 1 else -1 := by
  by_cases hs : s ∈ z.1 <;> by_cases ht : t ∈ z.2 <;>
    norm_num [orientation, flag, sign, hs, ht]

lemma balanced_ends {k : ℕ} {V : Type*} [DecidableEq V] (f : WalkMap k V)
    (s l t r : V) (hs : f (0,0) = .inl s) (hl : f (1,0) = .inl l)
    (ht : (f (0,Fin.last k) = .inr t ∧ f (1,Fin.last k) = .inr r) ∨
      (f (0,Fin.last k) = .inr r ∧ f (1,Fin.last k) = .inr t)) (z : Rect V) :
    (split (pullProfile f z 0) ↔ terminalSplit s l z.1) ∧
    (split (pullProfile f z (Fin.last k)) ↔ terminalSplit t r z.2) := by
  constructor
  · rw [terminalSplit_decide]
    simp [split, pullProfile, hs, hl, flag]
  · rw [terminalSplit_decide]
    rcases ht with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · simp [split, pullProfile, h₁, h₂, flag]
    · simp [split, pullProfile, h₁, h₂, flag, iff_comm]

abbrev allSplit {k : ℕ} (a : Profile k) : Prop := ∀ i ≤ k, split (extend a i)

lemma allSplit_iff {k : ℕ} (a : Profile k) : allSplit a ↔ ∀ i, split (a i) := by
  constructor
  · intro h i
    simpa [extend, i.isLt] using h i.val (by omega)
  · intro h i hi
    have hlt : i < k+1 := by omega
    simpa [extend, hlt] using h ⟨i,hlt⟩

lemma rev_compl (p : Bits) (h : split p) : rev p = (!p.1, !p.2) := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> simp [rev,split] at *

lemma spin_compl {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (f : WalkMap k V) (hside : ∀ j i, (f (j,i)).isLeft = decide (i.val % 2 = 0))
    (z : Rect V) (hz : allSplit (pullProfile f z)) :
    rectMap (spinShore f hside fun _ => true) z = (z.1ᶜ,z.2ᶜ) := by
  have hf (x : V ⊕ V) :
      flag (rectMap (spinShore f hside fun _ => true) z) x = !flag z x := by
    obtain ⟨⟨j,i⟩,rfl⟩ := f.surjective x
    have hh := pull_spin f hside (fun _ => true) z i
    rw [ite_eq_left rfl, rev_compl _ ((allSplit_iff _).1 hz i)] at hh
    fin_cases j
    · exact congrArg Prod.fst hh
    · exact congrArg Prod.snd hh
  apply Prod.ext <;> ext v
  · have hh := hf (.inl v)
    by_cases h : v ∈ z.1 <;> simp [flag, h] at hh ⊢ <;> exact hh
  · have hh := hf (.inr v)
    by_cases h : v ∈ z.2 <;> simp [flag, h] at hh ⊢ <;> exact hh

lemma split_size {k m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (f : WalkMap k V) (hside : ∀ j i, (f (j,i)).isLeft = decide (i.val % 2 = 0))
    (hV : Fintype.card V = 2*m+2) (z : Rect V) (hz : allSplit (pullProfile f z)) :
    z.1.card = m+1 ∧ z.2.card = m+1 := by
  have hh := spin_compl f hside z hz
  have h₁ := congrArg (fun z : Rect V => z.1.card) hh
  have h₂ := congrArg (fun z : Rect V => z.2.card) hh
  change (z.1.map _).card = z.1ᶜ.card at h₁
  change (z.2.map _).card = z.2ᶜ.card at h₂
  rw [card_map, Finset.card_compl, hV] at h₁ h₂
  omega

lemma allSplit_card (k : ℕ) :
    ((univ : Finset (Profile k)).filter allSplit).card = 2^(k+1) := by
  let e : (Fin (k+1) → Bool) ↪ Profile k :=
    ⟨fun a i => (a i, !a i), by
       intro a b h
       funext i
       exact congrArg (fun c : Profile k => (c i).1) h⟩
  have he : univ.map e = (univ : Finset (Profile k)).filter allSplit := by
    ext a
    constructor
    · rintro ha
      obtain ⟨b, _, rfl⟩ := mem_map.mp ha
      refine mem_filter.mpr ⟨mem_univ _, (allSplit_iff _).2 fun i => ?_⟩
      change b i ≠ !b i
      cases b i <;> decide
    · intro ha
      have hh := (allSplit_iff _).1 (mem_filter.mp ha).2
      refine mem_map.mpr ⟨fun i => (a i).1, mem_univ _, ?_⟩
      funext i
      exact Prod.ext rfl (congrArg Prod.fst (rev_compl _ (hh i))).symm
  rw [← he, card_map, card_univ]
  simp

noncomputable def balancedRect {V : Type*} [Fintype V] [DecidableEq V]
    (m : ℕ) (s l t r : V) : Finset (Rect V) := half s l m ×ˢ half t r m

lemma mem_balancedRect {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ) (s l t r : V) (z : Rect V) :
    z ∈ balancedRect m s l t r ↔ z.1.card = m+1 ∧ z.2.card = m+1 ∧
      terminalSplit s l z.1 ∧ terminalSplit t r z.2 := by
  unfold balancedRect
  rw [mem_product]
  unfold half
  simp only [mem_filter, mem_univ, true_and]
  tauto

lemma balancedRect_card {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ) (s l t r : V)
    (hl : s ≠ l) (hr : t ≠ r) (hV : Fintype.card V = 2*m+2) :
    ((balancedRect m s l t r).card : ℝ) = 4*((2*m).choose m : ℝ)^2 := by
  rw [balancedRect, card_product, half_card _ _ hl _ hV, half_card _ _ hr _ hV]
  push_cast
  ring

lemma allSplit_balanced {k m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (f : WalkMap k V) (hside : ∀ j i, (f (j,i)).isLeft = decide (i.val % 2 = 0))
    (hV : Fintype.card V = 2*m+2) (s l t r : V)
    (hs : f (0,0) = .inl s) (hl : f (1,0) = .inl l)
    (ht : (f (0,Fin.last k) = .inr t ∧ f (1,Fin.last k) = .inr r) ∨
      (f (0,Fin.last k) = .inr r ∧ f (1,Fin.last k) = .inr t)) (z : Rect V)
    (hz : allSplit (pullProfile f z)) : z ∈ balancedRect m s l t r := by
  have hends := balanced_ends f s l t r hs hl ht z
  have hsplit := (allSplit_iff _).1 hz
  obtain ⟨h₁,h₂⟩ := split_size f hside hV z hz
  exact (mem_balancedRect ..).2 ⟨h₁,h₂,hends.1.1 (hsplit _),hends.2.1 (hsplit _)⟩

lemma tail_spin {k : ℕ} {V : Type*} [DecidableEq V] (f : WalkMap k V)
    (hside : ∀ j i, (f (j,i)).isLeft = decide (i.val % 2 = 0)) (j : ℕ) (z : Rect V) :
    pullProfile f (rectMap (spinShore f hside fun i => decide (j < i.val)) z) =
      tailFin (pullProfile f z) j := by
  funext i
  by_cases h : j < i.val <;> simp [pull_spin, tailFin, h]

lemma tail_balanced {k m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (f : WalkMap k V)
    (hside : ∀ j i, (f (j,i)).isLeft = decide (i.val % 2 = 0))
    (s l t r : V) (hs : f (0,0) = .inl s) (hl : f (1,0) = .inl l)
    (ht : (f (0,Fin.last k) = .inr t ∧ f (1,Fin.last k) = .inr r) ∨
      (f (0,Fin.last k) = .inr r ∧ f (1,Fin.last k) = .inr t))
    (j : ℕ) (z : Rect V) (hz : z ∈ balancedRect m s l t r) :
    rectMap (spinShore f hside fun i => decide (j < i.val)) z ∈ balancedRect m s l t r := by
  let z' := rectMap (spinShore f hside fun i => decide (j < i.val)) z
  have hspin : pullProfile f z' = tailFin (pullProfile f z) j := tail_spin f hside j z
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (mem_balancedRect ..).1 hz
  have hterm := balanced_ends f s l t r hs hl ht z
  have hterm' := balanced_ends f s l t r hs hl ht z'
  have hsplit (i : Fin (k+1)) :
      split (pullProfile f z' i) ↔ split (pullProfile f z i) := by
    have hh := split_tail (pullProfile f z) j i.val
    simpa [← hspin, extend, i.isLt] using hh
  exact (mem_balancedRect ..).2 ⟨by simpa [z', rectMap] using h₁,
    by simpa [z', rectMap] using h₂, hterm'.1.1 ((hsplit _).2 (hterm.1.2 h₃)),
    hterm'.2.1 ((hsplit _).2 (hterm.2.2 h₄))⟩

lemma orientation_other {V : Type*} [DecidableEq V] (s t r : V) (z : Rect V)
    (hz : terminalSplit t r z.2) : orientation s r z = -orientation s t z := by
  rcases (terminalSplit_iff ..).1 hz with ⟨ht,hr⟩ | ⟨hr,ht⟩ <;>
    simp [orientation, flag, ht, hr, sign]

lemma score_rect {k : ℕ} {V : Type*} [DecidableEq V] {f : WalkMap k V}
    {D : Finset (V × V)} (hf : follows f D) (hc : D.card = 2*k) (s u : V)
    (hs : f (0,0) = .inl s) (hu : f (0,Fin.last k) = .inr u) (z : Rect V) :
    score k (extend (pullProfile f z)) = orientation s u z * rectParity D z := by
  rw [path_edge_product hf hc]
  simp [score, orientation, pullProfile, extend, hs, hu, show k < k+1 by omega,
    show (⟨k, by omega⟩ : Fin (k+1)) = Fin.last k from rfl]

lemma path_vote {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {f : WalkMap (2*m+1) V} {D : Finset (V × V)} (hf : follows f D)
    (hc : D.card = 2*(2*m+1)) (s l t r : V)
    (hs : f (0,0) = .inl s) (hl : f (1,0) = .inl l)
    (ht : (f (0,Fin.last (2*m+1)) = .inr t ∧ f (1,Fin.last (2*m+1)) = .inr r) ∨
      (f (0,Fin.last (2*m+1)) = .inr r ∧ f (1,Fin.last (2*m+1)) = .inr t))
    (side : ∀ j i, (f (j,i)).isLeft = decide (i.val % 2 = 0))
    (S : Finset (Rect V)) (w : Rect V → ℝ)
    (hRight : ∀ z ∈ S, terminalSplit t r z.2)
    (hStable : ∀ z ∈ S, ∀ j < 2*m+1, ¬ split (extend (pullProfile f z) j) →
      let z' := rectMap (spinShore f side fun i => decide (j < i.val)) z
      z' ∈ S ∧ w z' = w z) :
    (∑ z ∈ S, w z * (orientation s t z * rectParity D z)) =
      label s t D * ∑ z ∈ S.filter (fun z => allSplit (pullProfile f z)), w z := by
  let k := 2*m+1
  let e := profileEquiv f
  let A := S.map e.toEmbedding
  let w' (a : Profile k) := w (e.symm a)
  have hp (z : Rect V) (hz : z ∈ S) :
      orientation s t z * rectParity D z = -label s t D * score k (extend (pullProfile f z)) := by
    rcases ht with ⟨ht₀,ht₁⟩ | ⟨ht₀,ht₁⟩
    · rw [score_rect hf hc s t hs ht₀, label_straight hf (by omega) s t hs ht₀]
      ring
    · rw [score_rect hf hc s r hs ht₀, label_crossed hf hc s t hs ht₁,
        orientation_other s t r z (hRight z hz)]
      ring
  have hEnd (a : Profile k) (ha : a ∈ A) : split (extend a k) := by
    obtain ⟨z,hz,rfl⟩ := mem_map.mp ha
    have h := (balanced_ends f s l t r hs hl ht z).2.2 (hRight z hz)
    simpa [e, profileEquiv, extend, show k < k+1 by omega,
      show (⟨k, by omega⟩ : Fin (k+1)) = Fin.last k from rfl] using h
  have hswap (a : Profile k) (ha : a ∈ A) (j : ℕ) (hj : j < k)
      (hbad : ¬ split (extend a j)) : tailFin a j ∈ A ∧ w' (tailFin a j) = w' a := by
    obtain ⟨z,hz,rfl⟩ := mem_map.mp ha
    let z' := rectMap (spinShore f side fun i => decide (j < i.val)) z
    obtain ⟨hz',hw⟩ := hStable z hz j hj hbad
    have he : e z' = tailFin (e z) j := tail_spin f side j z
    change tailFin (e z) j ∈ A ∧ w' (tailFin (e z) j) = w' (e z)
    rw [← he]
    exact ⟨mem_map.mpr ⟨z',hz',rfl⟩, by simpa [w'] using hw⟩
  have hsum := weighted_score A w' hEnd (fun a ha j hj hb => (hswap a ha j hj hb).1)
    (fun a ha j hj hb => (hswap a ha j hj hb).2)
  have hpow : (-1 : ℝ)^k = -1 := by
    rw [neg_one_pow_eq_pow_mod_two]
    have hk : k % 2 = 1 := by dsimp [k]; omega
    simp [hk]
  rw [hpow] at hsum
  have hreindex : (∑ a ∈ A, w' a * score k (extend a)) =
      ∑ z ∈ S, w z * score k (extend (pullProfile f z)) := by
    simp only [A, w', Finset.sum_map, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
    rfl
  have hfilter : (∑ a ∈ A.filter allSplit, w' a) =
      ∑ z ∈ S.filter (fun z => allSplit (pullProfile f z)), w z := by
    simp only [A, w', Finset.filter_map, Finset.sum_map, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
    rfl
  change (∑ a ∈ A, w' a * score k (extend a)) =
    (∑ a ∈ A.filter allSplit, w' a) * -1 at hsum
  rw [hreindex, hfilter] at hsum
  calc
    _ = ∑ z ∈ S, (-label s t D) * (w z * score k (extend (pullProfile f z))) := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [hp z hz]
      ring
    _ = _ := by rw [← Finset.mul_sum, hsum]; ring

lemma pointwise {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {f : WalkMap (2*m+1) V} {D : Finset (V × V)} (hf : follows f D)
    (hc : D.card = 2*(2*m+1)) (hV : Fintype.card V = 2*m+2) (s l t r : V)
    (hs : f (0,0) = .inl s) (hl : f (1,0) = .inl l)
    (ht : (f (0,Fin.last (2*m+1)) = .inr t ∧ f (1,Fin.last (2*m+1)) = .inr r) ∨
      (f (0,Fin.last (2*m+1)) = .inr r ∧ f (1,Fin.last (2*m+1)) = .inr t)) :
    (∑ z ∈ balancedRect m s l t r, orientation s t z * rectParity D z) =
      4 * 4^m * label s t D := by
  let side (j : Fin 2) (i : Fin (2*m+1+1)) : (f (j,i)).isLeft = decide (i.val % 2 = 0) :=
    even_side hf j (by fin_cases j <;> simp [hs,hl]) i
  let B := balancedRect m s l t r
  have h := path_vote hf hc s l t r hs hl ht side B (fun _ => 1)
    (fun z hz => ((mem_balancedRect ..).1 hz).2.2.2)
    (fun z hz j _ _ => ⟨tail_balanced f side s l t r hs hl ht j z hz, rfl⟩)
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have hcards : (B.filter fun z => allSplit (pullProfile f z)).card = 2^(2*m+1+1) := by
    rw [← allSplit_card]
    let e := profileEquiv f
    apply Finset.card_bij (fun z _ => e z)
    · intro z hz
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩
    · intro z _ z' _ he
      exact e.injective he
    · intro a ha
      let z := e.symm a
      have hh : pullProfile f z = a := e.apply_symm_apply a
      have hsp : allSplit (pullProfile f z) := by rw [hh]; exact (mem_filter.mp ha).2
      exact ⟨z, mem_filter.mpr ⟨allSplit_balanced f side hV s l t r hs hl ht z hsp, hsp⟩, hh⟩
  rw [h, hcards]
  push_cast
  rw [show 2*m+1+1 = 2*m+2 by omega, pow_add, pow_mul]
  ring

def promise {V : Type*} (m : ℕ) (s l t r : V) (D : Finset (V × V)) : Prop :=
  D.card = 2*(2*m+1) ∧ ∃ f : WalkMap (2*m+1) V,
    f (0,0) = .inl s ∧ f (1,0) = .inl l ∧
    ((f (0,Fin.last (2*m+1)) = .inr t ∧ f (1,Fin.last (2*m+1)) = .inr r) ∨
      (f (0,Fin.last (2*m+1)) = .inr r ∧ f (1,Fin.last (2*m+1)) = .inr t)) ∧ follows f D

def respects {V : Type*} (a b : V) (p : Equiv.Perm V) : Prop :=
  (p a = a ∧ p b = b) ∨ (p a = b ∧ p b = a)

def shoreChar {V : Type*} [DecidableEq V] (a : V) (p : Equiv.Perm V) : ℝ :=
  if p a = a then 1 else -1

def character {V : Type*} [DecidableEq V] (s t : V) (p : ShorePerm V) : ℝ :=
  shoreChar s p.1 * shoreChar t p.2

def pairComp {V : Type*} (p q : ShorePerm V) : ShorePerm V :=
  (p.1.trans q.1, p.2.trans q.2)

def pairInv {V : Type*} (p : ShorePerm V) : ShorePerm V :=
  (p.1.symm, p.2.symm)

def pairId {V : Type*} : ShorePerm V := (Equiv.refl V, Equiv.refl V)

lemma respects_trans {V : Type*} {a b : V} {p q : Equiv.Perm V}
    (hp : respects a b p) (hq : respects a b q) : respects a b (p.trans q) := by
  rcases hp with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rcases hq with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
    simp [respects, ha,hb,h₁,h₂]

lemma respects_symm {V : Type*} {a b : V} {p : Equiv.Perm V}
    (hp : respects a b p) : respects a b p.symm := by
  rcases hp with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact Or.inl ⟨(Equiv.symm_apply_eq p).2 ha.symm, (Equiv.symm_apply_eq p).2 hb.symm⟩
  · exact Or.inr ⟨(Equiv.symm_apply_eq p).2 hb.symm, (Equiv.symm_apply_eq p).2 ha.symm⟩

lemma shoreChar_trans {V : Type*} [DecidableEq V] {a b : V} {p q : Equiv.Perm V}
    (hab : a ≠ b) (hp : respects a b p) (hq : respects a b q) :
    shoreChar a (p.trans q) = shoreChar a p * shoreChar a q := by
  rcases hp with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rcases hq with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
    norm_num [shoreChar, ha,hb,h₁,h₂,hab.symm]

lemma character_sq {V : Type*} [DecidableEq V] (s t : V) (p : ShorePerm V) :
    character s t p * character s t p = 1 := by
  unfold character shoreChar
  split <;> split <;> norm_num

lemma character_trans {V : Type*} [DecidableEq V] {s l t r : V}
    (hl : s ≠ l) (hr : t ≠ r) {p q : ShorePerm V}
    (hp : respects s l p.1 ∧ respects t r p.2)
    (hq : respects s l q.1 ∧ respects t r q.2) :
    character s t (pairComp p q) = character s t p * character s t q := by
  simp only [character, pairComp, shoreChar_trans hl hp.1 hq.1, shoreChar_trans hr hp.2 hq.2]
  ring

noncomputable def permSet {V : Type*} [Fintype V] [DecidableEq V] (s l t r : V) :
    Finset (ShorePerm V) :=
  univ.filter fun p => respects s l p.1 ∧ respects t r p.2

lemma mem_permSet {V : Type*} [Fintype V] [DecidableEq V] (s l t r : V) (p : ShorePerm V) :
    p ∈ permSet s l t r ↔ respects s l p.1 ∧ respects t r p.2 := by
  simp [permSet]

lemma pairId_mem {V : Type*} [Fintype V] [DecidableEq V] (s l t r : V) :
    pairId ∈ permSet s l t r :=
  (mem_permSet ..).2 ⟨Or.inl ⟨rfl,rfl⟩, Or.inl ⟨rfl,rfl⟩⟩

lemma pairComp_mem {V : Type*} [Fintype V] [DecidableEq V] {s l t r : V} {p q : ShorePerm V}
    (hp : p ∈ permSet s l t r) (hq : q ∈ permSet s l t r) :
    pairComp p q ∈ permSet s l t r := by
  rw [mem_permSet] at hp hq ⊢
  exact ⟨respects_trans hp.1 hq.1, respects_trans hp.2 hq.2⟩

lemma pairInv_mem {V : Type*} [Fintype V] [DecidableEq V] {s l t r : V} {p : ShorePerm V}
    (hp : p ∈ permSet s l t r) : pairInv p ∈ permSet s l t r := by
  rw [mem_permSet] at hp ⊢
  exact ⟨respects_symm hp.1, respects_symm hp.2⟩

lemma pairComp_inv {V : Type*} (p q : ShorePerm V) :
    pairComp p (pairComp (pairInv p) q) = q := by
  apply Prod.ext <;> apply Equiv.ext <;> intro v <;> simp [pairComp, pairInv]

lemma pairComp_left_inj {V : Type*} (p : ShorePerm V) :
    Function.Injective (pairComp p) := by
  intro q q' h
  have he : pairComp (pairInv p) (pairComp p q) = pairComp (pairInv p) (pairComp p q') :=
    congrArg (pairComp (pairInv p)) h
  have aux (r : ShorePerm V) : pairComp (pairInv p) (pairComp p r) = r := by
    apply Prod.ext <;> apply Equiv.ext <;> intro v <;> simp [pairComp, pairInv]
  simpa only [aux] using he

lemma rectMap_comp {V : Type*} (p q : ShorePerm V) (z : Rect V) :
    rectMap q (rectMap p z) = rectMap (pairComp p q) z := by
  apply Prod.ext <;> simp [rectMap, pairComp, Finset.map_map]

def rectEquiv {V : Type*} (p : ShorePerm V) : Equiv.Perm (Rect V) :=
  Equiv.prodCongr (Equiv.finsetCongr p.1) (Equiv.finsetCongr p.2)

def edgeMap {V : Type*} (p : ShorePerm V) (D : Finset (V × V)) : Finset (V × V) :=
  D.map (Equiv.prodCongr p.1 p.2).toEmbedding

lemma parity_map {V : Type*} [DecidableEq V] (p : ShorePerm V)
    (D : Finset (V × V)) (z : Rect V) :
    rectParity (edgeMap p D) (rectMap p z) = rectParity D z := by
  simp only [rectParity_prod, edgeMap, Finset.prod_map, Equiv.toEmbedding_apply]
  apply Finset.prod_congr rfl
  intro e _
  congr 2
  · exact flag_rectMap p z (.inl e.1)
  · exact flag_rectMap p z (.inr e.2)

lemma follows_map {V : Type*} {k : ℕ} {f : WalkMap k V} {D : Finset (V × V)}
    (hf : follows f D) (p : ShorePerm V) :
    follows (f.trans (Equiv.sumCongr p.1 p.2)) (edgeMap p D) := by
  intro j i
  obtain ⟨e,he,hj⟩ := hf j i
  refine ⟨(p.1 e.1,p.2 e.2), mem_map.mpr ⟨e,he,rfl⟩, ?_⟩
  rcases hj with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inl ⟨by simp [h₁], by simp [h₂]⟩
  · exact Or.inr ⟨by simp [h₁], by simp [h₂]⟩

lemma follows_other_lane {V : Type*} {k : ℕ} {f : WalkMap k V} {D : Finset (V × V)}
    (hf : follows f D) : follows ((slotSwitch fun _ => true).trans f) D := by
  intro j i
  simpa [slotSwitch] using hf (swapLane j) i

lemma promise_map_straight {V : Type*} [DecidableEq V] {m : ℕ}
    {s l t r : V} (hsl : s ≠ l) (htr : t ≠ r)
    {f : WalkMap (2*m+1) V} {D : Finset (V × V)}
    (hf : follows f D) (hc : D.card = 2*(2*m+1))
    (hs : f (0,0) = .inl s) (hl : f (1,0) = .inl l)
    (ht : f (0,Fin.last (2*m+1)) = .inr t) (hr : f (1,Fin.last (2*m+1)) = .inr r)
    (p : ShorePerm V) (hp : respects s l p.1 ∧ respects t r p.2) :
    promise m s l t r (edgeMap p D) ∧
      label s t (edgeMap p D) = character s t p * label s t D := by
  let g := f.trans (Equiv.sumCongr p.1 p.2)
  let g' := (slotSwitch fun _ => true).trans g
  have hg : follows g (edgeMap p D) := follows_map hf p
  have hg' : follows g' (edgeMap p D) := follows_other_lane hg
  have hcard : (edgeMap p D).card = 2*(2*m+1) := by simp [edgeMap, hc]
  have a₀ : g (0,0) = .inl (p.1 s) := by simp [g, hs]
  have a₁ : g (1,0) = .inl (p.1 l) := by simp [g, hl]
  have b₀ : g (0,Fin.last (2*m+1)) = .inr (p.2 t) := by simp [g, ht]
  have b₁ : g (1,Fin.last (2*m+1)) = .inr (p.2 r) := by simp [g, hr]
  have a₀' : g' (0,0) = .inl (p.1 l) := by simpa [g', slotSwitch, swapLane_zero] using a₁
  have a₁' : g' (1,0) = .inl (p.1 s) := by simpa [g', slotSwitch, swapLane_one] using a₀
  have b₀' : g' (0,Fin.last (2*m+1)) = .inr (p.2 r) := by
    simpa [g', slotSwitch, swapLane_zero] using b₁
  have b₁' : g' (1,Fin.last (2*m+1)) = .inr (p.2 t) := by
    simpa [g', slotSwitch, swapLane_one] using b₀
  have hY := label_straight hf (by omega) s t hs ht
  have straight (u : WalkMap (2*m+1) V) (hu : follows u (edgeMap p D))
      (as₀ : u (0,0) = .inl s) (as₁ : u (1,0) = .inl l)
      (bs₀ : u (0,Fin.last (2*m+1)) = .inr t) (bs₁ : u (1,Fin.last (2*m+1)) = .inr r) :
      promise m s l t r (edgeMap p D) ∧ label s t (edgeMap p D) = -1 :=
    ⟨⟨hcard,u,as₀,as₁,Or.inl ⟨bs₀,bs₁⟩,hu⟩,
      label_straight hu (by omega) s t as₀ bs₀⟩
  have crossed (u : WalkMap (2*m+1) V) (hu : follows u (edgeMap p D))
      (as₀ : u (0,0) = .inl s) (as₁ : u (1,0) = .inl l)
      (bs₀ : u (0,Fin.last (2*m+1)) = .inr r) (bs₁ : u (1,Fin.last (2*m+1)) = .inr t) :
      promise m s l t r (edgeMap p D) ∧ label s t (edgeMap p D) = 1 :=
    ⟨⟨hcard,u,as₀,as₁,Or.inr ⟨bs₀,bs₁⟩,hu⟩,
      label_crossed hu hcard s t as₀ bs₁⟩
  rcases hp.1 with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rcases hp.2 with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩ <;>
    simp only [h₁,h₂,h₃,h₄] at a₀ a₁ a₀' a₁' b₀ b₁ b₀' b₁' <;>
    norm_num [character, shoreChar, h₁,h₃,hsl.symm,htr.symm,hY]
  · exact straight g hg a₀ a₁ b₀ b₁
  · exact crossed g hg a₀ a₁ b₀ b₁
  · exact crossed g' hg' a₀' a₁' b₀' b₁'
  · exact straight g' hg' a₀' a₁' b₀' b₁'

lemma map_with_terminals {V : Type*} [Fintype V] [DecidableEq V]
    {U W : Finset V} (he : U.card = W.card) {a b a' b' : V}
    (ha : a ∈ U) (hb : b ∉ U) (ha' : a' ∈ W) (hb' : b' ∉ W) :
    ∃ p : Equiv.Perm V, U.map p.toEmbedding = W ∧ p a = a' ∧ p b = b' := by
  let e : U ≃ W := U.equivOfCardEq he
  let ep := e.trans (Equiv.swap (e ⟨a,ha⟩) ⟨a',ha'⟩)
  have hU : Fintype.card {x : V // x ∈ U} = U.card := Fintype.card_coe _
  have hW : Fintype.card {x : V // x ∈ W} = W.card := Fintype.card_coe _
  have hcard : Fintype.card {x : V // x ∉ U} = Fintype.card {x : V // x ∉ W} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hU, hW, he]
  let d : {x : V // x ∉ U} ≃ {x : V // x ∉ W} := Fintype.equivOfCardEq hcard
  let dp := d.trans (Equiv.swap (d ⟨b,hb⟩) ⟨b',hb'⟩)
  let p : Equiv.Perm V :=
    (Equiv.sumCompl (· ∈ U)).symm.trans ((Equiv.sumCongr ep dp).trans (Equiv.sumCompl (· ∈ W)))
  have hp (x : V) (hx : x ∈ U) : p x = ep ⟨x,hx⟩ := by
    simp [p, Equiv.sumCompl_symm_apply_of_pos hx]
  have hn (x : V) (hx : x ∉ U) : p x = dp ⟨x,hx⟩ := by
    simp [p, Equiv.sumCompl_symm_apply_of_neg hx]
  refine ⟨p, ?_, ?_, ?_⟩
  · apply Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by simp [he])
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    change p x ∈ W
    rw [hp x hx]
    exact (ep ⟨x,hx⟩).2
  · rw [hp a ha]
    simp [ep]
  · rw [hn b hb]
    simp [dp]

lemma map_split {V : Type*} [Fintype V] [DecidableEq V] {U W : Finset V}
    (he : U.card = W.card) (a b : V)
    (hu : terminalSplit a b U) (hw : terminalSplit a b W) :
    ∃ p : Equiv.Perm V, respects a b p ∧ U.map p.toEmbedding = W := by
  rcases (terminalSplit_iff ..).1 hu with ⟨ha,hb⟩ | ⟨hb,ha⟩ <;>
    rcases (terminalSplit_iff ..).1 hw with ⟨ha',hb'⟩ | ⟨hb',ha'⟩
  · obtain ⟨p,hp,h₁,h₂⟩ := map_with_terminals he ha hb ha' hb'
    exact ⟨p,Or.inl ⟨h₁,h₂⟩,hp⟩
  · obtain ⟨p,hp,h₁,h₂⟩ := map_with_terminals he ha hb hb' ha'
    exact ⟨p,Or.inr ⟨h₁,h₂⟩,hp⟩
  · obtain ⟨p,hp,h₂,h₁⟩ := map_with_terminals he hb ha ha' hb'
    exact ⟨p,Or.inr ⟨h₁,h₂⟩,hp⟩
  · obtain ⟨p,hp,h₂,h₁⟩ := map_with_terminals he hb ha hb' ha'
    exact ⟨p,Or.inl ⟨h₁,h₂⟩,hp⟩

lemma balanced_transitive {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    {s l t r : V} {z z' : Rect V}
    (hz : z ∈ balancedRect m s l t r) (hz' : z' ∈ balancedRect m s l t r) :
    ∃ p ∈ permSet s l t r, rectMap p z = z' := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (mem_balancedRect ..).1 hz
  obtain ⟨h₁',h₂',h₃',h₄'⟩ := (mem_balancedRect ..).1 hz'
  obtain ⟨p,hp,hmap⟩ := map_split (h₁.trans h₁'.symm) s l h₃ h₃'
  obtain ⟨q,hq,hmap'⟩ := map_split (h₂.trans h₂'.symm) t r h₄ h₄'
  exact ⟨(p,q),(mem_permSet ..).2 ⟨hp,hq⟩, Prod.ext hmap hmap'⟩

-- Sum the relabeled votes with the sign of the terminal swaps.
noncomputable def symmWeight {V : Type*} [Fintype V] [DecidableEq V]
    (s l t r : V) (w : Rect V → ℝ) (z : Rect V) : ℝ :=
  ∑ p ∈ permSet s l t r, character s t p * w (rectMap p z)

lemma symmWeight_map {V : Type*} [Fintype V] [DecidableEq V] {s l t r : V}
    (hl : s ≠ l) (hr : t ≠ r) (w : Rect V → ℝ) (p : ShorePerm V)
    (hp : p ∈ permSet s l t r) (z : Rect V) :
    symmWeight s l t r w (rectMap p z) = character s t p * symmWeight s l t r w z := by
  let G := permSet s l t r
  have hsum : (∑ q ∈ G, character s t (pairComp p q) * w (rectMap (pairComp p q) z)) =
      symmWeight s l t r w z := by
    unfold symmWeight
    refine Finset.sum_bij (fun q _ => pairComp p q) (fun q hq => pairComp_mem hp hq)
      (fun _ _ _ _ h => pairComp_left_inj _ h) ?_ (fun _ _ => rfl)
    intro q hq
    exact ⟨pairComp (pairInv p) q, pairComp_mem (pairInv_mem hp) hq, pairComp_inv p q⟩
  have hprod : character s t p * symmWeight s l t r w (rectMap p z) =
      symmWeight s l t r w z := by
    rw [← hsum, symmWeight, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    rw [rectMap_comp, character_trans hl hr ((mem_permSet ..).1 hp) ((mem_permSet ..).1 hq)]
    ring
  rw [← hprod, ← mul_assoc, character_sq, one_mul]

lemma abs_character {V : Type*} [DecidableEq V] (s t : V) (p : ShorePerm V) :
    |character s t p| = 1 := by
  unfold character shoreChar
  split <;> split <;> norm_num

lemma symmWeight_norm {V : Type*} [Fintype V] [DecidableEq V] (s l t r : V) (w : Rect V → ℝ) :
    (∑ z : Rect V, |symmWeight s l t r w z|) ≤
      ((permSet s l t r).card : ℝ) * ∑ z : Rect V, |w z| := by
  calc
    _ ≤ ∑ z : Rect V, ∑ p ∈ permSet s l t r, |character s t p * w (rectMap p z)| :=
      Finset.sum_le_sum fun z _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ p ∈ permSet s l t r, ∑ z : Rect V, |w (rectMap p z)| := by
      simp only [abs_mul, abs_character, one_mul, Finset.sum_comm (s := (univ : Finset (Rect V)))]
    _ = _ := by
      have he (p : ShorePerm V) :
          (∑ z : Rect V, |w (rectMap p z)|) = ∑ z : Rect V, |w z| :=
        Equiv.sum_comp (rectEquiv p) (fun z => |w z|)
      simp only [he, Finset.sum_const, nsmul_eq_mul]

lemma mem_shore_map {V : Type*} {U : Finset V} (p : Equiv.Perm V) (x : V) :
    p x ∈ U.map p.toEmbedding ↔ x ∈ U := by simp

lemma terminalSplit_map {V : Type*} [DecidableEq V] {a b : V} {p : Equiv.Perm V}
    (hp : respects a b p) (U : Finset V) :
    terminalSplit a b (U.map p.toEmbedding) ↔ terminalSplit a b U := by
  have hm (x : V) := mem_shore_map (U := U) p x
  rcases hp with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · have ha' := hm a
    have hb' := hm b
    rw [ha] at ha'
    rw [hb] at hb'
    simp only [terminalSplit, ha', hb']
  · unfold terminalSplit
    have ha' := hm a
    have hb' := hm b
    rw [ha] at ha'
    rw [hb] at hb'
    rw [ha',hb']
    tauto

lemma sign_of_ne (x y : Bool) (h : x ≠ y) : sign y = -sign x := by
  cases x <;> cases y <;> norm_num [sign] at *

lemma shoreSign_map {V : Type*} [DecidableEq V] {a b : V} {p : Equiv.Perm V}
    (hab : a ≠ b) (hp : respects a b p) {U : Finset V} (hU : terminalSplit a b U) :
    sign (decide (a ∈ U.map p.toEmbedding)) = shoreChar a p * sign (decide (a ∈ U)) := by
  rcases hp with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · have hh := mem_shore_map (U := U) p a
    rw [ha] at hh
    simp only [shoreChar, ha, ite_true, one_mul, hh]
  · have hh := mem_shore_map (U := U) p b
    rw [hb] at hh
    have hne := (terminalSplit_decide a b U).1 hU
    simp only [shoreChar, ha, hab.symm, ite_false, neg_one_mul, hh]
    exact sign_of_ne _ _ hne

lemma orientation_map {V : Type*} [DecidableEq V] {s l t r : V}
    (hl : s ≠ l) (hr : t ≠ r) {p : ShorePerm V}
    (hp : respects s l p.1 ∧ respects t r p.2) {z : Rect V}
    (hz₁ : terminalSplit s l z.1) (hz₂ : terminalSplit t r z.2) :
    orientation s t (rectMap p z) = character s t p * orientation s t z := by
  unfold orientation character
  change sign (decide (s ∈ z.1.map p.1.toEmbedding)) *
    sign (decide (t ∈ z.2.map p.2.toEmbedding)) = _
  rw [shoreSign_map hl hp.1 hz₁, shoreSign_map hr hp.2 hz₂]
  simp only [flag]
  ring

lemma orientation_sq {V : Type*} [DecidableEq V] (s t : V) (z : Rect V) :
    orientation s t z * orientation s t z = 1 := by
  unfold orientation
  calc
    _ = (sign (flag z (.inl s)) * sign (flag z (.inl s))) *
        (sign (flag z (.inr t)) * sign (flag z (.inr t))) := by ring
    _ = _ := by rw [sign_sq, sign_sq, one_mul]

lemma orientation_abs {V : Type*} [DecidableEq V] (s t : V) (z : Rect V) :
    |orientation s t z| = 1 := by
  rw [orientation_eq]
  split <;> norm_num

lemma map_swap_eq {V : Type*} [DecidableEq V] {a b : V} {U : Finset V}
    (h : a ∈ U ↔ b ∈ U) : U.map (Equiv.swap a b).toEmbedding = U := by
  apply eq_of_subset_of_card_le (fun x hx => ?_) (by simp)
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  change Equiv.swap a b y ∈ U
  by_cases ha : y = a
  · simpa [ha] using h.mp (ha ▸ hy)
  by_cases hb : y = b
  · simpa [hb] using h.mpr (hb ▸ hy)
  simpa [Equiv.swap_apply_of_ne_of_ne ha hb] using hy

lemma symmWeight_support {V : Type*} [Fintype V] [DecidableEq V] {s l t r : V}
    (hl : s ≠ l) (hr : t ≠ r) (w : Rect V → ℝ) (z : Rect V)
    (hz : ¬ (terminalSplit s l z.1 ∧ terminalSplit t r z.2)) :
    symmWeight s l t r w z = 0 := by
  by_cases hs : terminalSplit s l z.1
  · have ht : t ∈ z.2 ↔ r ∈ z.2 := by
      unfold terminalSplit at hz hs
      tauto
    let p : ShorePerm V := (Equiv.refl V, Equiv.swap t r)
    have hp : p ∈ permSet s l t r :=
      (mem_permSet ..).2 ⟨Or.inl ⟨rfl,rfl⟩, Or.inr ⟨Equiv.swap_apply_left ..,Equiv.swap_apply_right ..⟩⟩
    have hm : rectMap p z = z := by
      apply Prod.ext
      · simp [rectMap,p]
      · exact map_swap_eq ht
    have hc : character s t p = -1 := by norm_num [p,character,shoreChar,hr.symm]
    have he := symmWeight_map hl hr w p hp z
    rw [hm,hc] at he
    linarith
  · have hsl : s ∈ z.1 ↔ l ∈ z.1 := by
      unfold terminalSplit at hs
      tauto
    let p : ShorePerm V := (Equiv.swap s l, Equiv.refl V)
    have hp : p ∈ permSet s l t r :=
      (mem_permSet ..).2 ⟨Or.inr ⟨Equiv.swap_apply_left ..,Equiv.swap_apply_right ..⟩, Or.inl ⟨rfl,rfl⟩⟩
    have hm : rectMap p z = z := by
      apply Prod.ext
      · exact map_swap_eq hsl
      · simp [rectMap,p]
    have hc : character s t p = -1 := by norm_num [p,character,shoreChar,hl.symm]
    have he := symmWeight_map hl hr w p hp z
    rw [hm,hc] at he
    linarith

abbrev Slots (m : ℕ) := Fin 2 × Fin (m+1)

def stages (m : ℕ) : WalkMap (2*m+1) (Slots m) where
  toFun x :=
    let i : Fin (m+1) := ⟨x.2.val / 2, by have := x.2.isLt; omega⟩
    if x.2.val % 2 = 0 then .inl (x.1,i) else .inr (x.1,i)
  invFun
    | .inl (j,i) => (j,⟨2*i.val, by have := i.isLt; omega⟩)
    | .inr (j,i) => (j,⟨2*i.val+1, by have := i.isLt; omega⟩)
  left_inv := by
    rintro ⟨j,i⟩
    by_cases hi : i.val % 2 = 0 <;>
      simp only [hi, ite_true, ite_false] <;>
        apply Prod.ext <;> first | rfl | exact Fin.ext (by dsimp; omega)
  right_inv := by
    rintro (⟨j,i⟩ | ⟨j,i⟩)
    · have hh : 2*i.val % 2 = 0 := by omega
      simp only [hh, ite_true, Sum.inl.injEq, Prod.mk.injEq, true_and]
      apply Fin.ext
      dsimp
      omega
    · have hh : (2*i.val+1) % 2 ≠ 0 := by omega
      simp only [hh, ite_false, Sum.inr.injEq, Prod.mk.injEq, true_and]
      apply Fin.ext
      dsimp
      omega

lemma stages_first (m : ℕ) (j : Fin 2) : stages m (j,0) = .inl (j,0) := by
  simp [stages]

lemma stages_last (m : ℕ) (j : Fin 2) :
    stages m (j,Fin.last (2*m+1)) = .inr (j,Fin.last m) := by
  simp [stages, Fin.val_last]
  apply Fin.ext
  simp
  omega

def lanePair {α : Type*} (a b : α) (j : Fin 2) : α := if j = 0 then a else b

lemma lanePair_inj {α : Type*} {a b : α} (h : a ≠ b) :
    Function.Injective (lanePair a b) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [lanePair]

lemma equiv_with_pins {α β : Type*} [Fintype α] [Fintype β]
    (hcard : Fintype.card α = Fintype.card β) {a b : α} {c d : β} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ e : α ≃ β, e a = c ∧ e b = d := by
  let e := Fintype.equivOfCardEq hcard
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair
    (e ∘ lanePair a b) (lanePair c d) (e.injective.comp (lanePair_inj hab)) (lanePair_inj hcd)
  exact ⟨e.trans p, by simpa [lanePair] using hp 0, by simpa [lanePair] using hp 1⟩

def chooseEdge {V : Type*} (d : V × V) : (V ⊕ V) → (V ⊕ V) → (V × V)
  | .inl a, .inr b => (a,b)
  | .inr b, .inl a => (a,b)
  | _,_ => d

lemma chooseEdge_joins {V : Type*} (d : V × V) (x y : V ⊕ V)
    (h : y.isLeft = !x.isLeft) : joins (chooseEdge d x y) x y := by
  cases x <;> cases y <;> simp_all [chooseEdge, joins]

lemma joins_unique {V : Type*} {e e' : V × V} {x y : V ⊕ V}
    (h : joins e x y) (h' : joins e' x y) : e = e' := by
  obtain ⟨a,b⟩ := e
  obtain ⟨a',b'⟩ := e'
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [joins] at h' ⊢ <;> tauto

lemma straight_exists {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ)
    (hV : Fintype.card V = 2*m+2) (s l t r : V) (hsl : s ≠ l) (htr : t ≠ r) :
    ∃ (D : Finset (V × V)) (f : WalkMap (2*m+1) V),
      D.card = 2*(2*m+1) ∧ follows f D ∧
      f (0,0) = .inl s ∧ f (1,0) = .inl l ∧
      f (0,Fin.last (2*m+1)) = .inr t ∧ f (1,Fin.last (2*m+1)) = .inr r := by
  have hcard : Fintype.card (Slots m) = Fintype.card V := by
    simp [hV, Slots, Fintype.card_prod]
    omega
  have hne (i : Fin (m+1)) : ((0 : Fin 2),i) ≠ (1,i) := by
    intro h
    have hh : (0 : Fin 2) ≠ 1 := by decide
    exact hh (congrArg Prod.fst h)
  obtain ⟨L,hLs,hLl⟩ := equiv_with_pins hcard (hne 0) hsl
  obtain ⟨R,hRt,hRr⟩ := equiv_with_pins hcard (hne (Fin.last m)) htr
  let f := (stages m).trans (Equiv.sumCongr L R)
  have hside (j : Fin 2) (i : Fin (2*m+1+1)) :
      (f (j,i)).isLeft = decide (i.val % 2 = 0) := by
    by_cases h : i.val % 2 = 0 <;> simp [f,stages,h]
  let ed (x : Fin 2 × Fin (2*m+1)) :=
    chooseEdge (s,t) (f (x.1,x.2.castSucc)) (f (x.1,x.2.succ))
  let D := univ.image ed
  have hstep (j : Fin 2) (i : Fin (2*m+1)) :
      joins (ed (j,i)) (f (j,i.castSucc)) (f (j,i.succ)) := by
    apply chooseEdge_joins
    rw [hside,hside]
    change decide ((i.val+1) % 2 = 0) = !decide (i.val % 2 = 0)
    by_cases hh : i.val % 2 = 0
    · have h' : (i.val+1) % 2 ≠ 0 := by omega
      simp [hh,h']
    · have h' : (i.val+1) % 2 = 0 := by omega
      simp [hh,h']
  have hf : follows f D := fun j i =>
    ⟨ed (j,i), mem_image.mpr ⟨(j,i),mem_univ _,rfl⟩, hstep j i⟩
  have he (x : Fin 2 × Fin (2*m+1)) : ed x = stepEdge hf x.1 x.2 :=
    joins_unique (hstep x.1 x.2) (stepEdge_spec hf x.1 x.2).2
  have hi : Function.Injective ed := by
    intro x y h
    exact stepEdge_injective hf ((he x).symm.trans (h.trans (he y)))
  refine ⟨D,f,?_,hf,?_,?_,?_,?_⟩
  · dsimp only [D]
    rw [card_image_of_injective _ hi]
    simp
  · simp [f, stages_first, hLs]
  · simp [f, stages_first, hLl]
  · simp [f, stages_last, hRt]
  · simp [f, stages_last, hRr]

noncomputable def splitRects {V : Type*} [Fintype V] [DecidableEq V]
    (s l t r : V) : Finset (Rect V) :=
  univ.filter fun z => terminalSplit s l z.1 ∧ terminalSplit t r z.2

lemma mem_splitRects {V : Type*} [Fintype V] [DecidableEq V]
    (s l t r : V) (z : Rect V) :
    z ∈ splitRects s l t r ↔ terminalSplit s l z.1 ∧ terminalSplit t r z.2 := by
  simp [splitRects]

lemma tail_perm_mem {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (f : WalkMap k V) (side : ∀ j i, (f (j,i)).isLeft = decide (i.val % 2 = 0))
    (s l t r : V) (hs : f (0,0) = .inl s) (hl : f (1,0) = .inl l)
    (ht : f (0,Fin.last k) = .inr t) (hr : f (1,Fin.last k) = .inr r)
    {j : ℕ} (hj : j < k) :
    spinShore f side (fun i => decide (j < i.val)) ∈ permSet s l t r := by
  let b (i : Fin (k+1)) := decide (j < i.val)
  let p := spinShore f side b
  have h0 : b 0 = false := by simp [b]
  have hk : b (Fin.last k) = true := by simp [b, hj]
  have h (a : Fin 2) (i : Fin (k+1)) :
      Equiv.sumCongr p.1 p.2 (f (a,i)) = f (if b i then swapLane a else a,i) :=
    (spinShore_apply f side b _).trans (spin_apply f b a i)
  refine (mem_permSet ..).2 ⟨Or.inl ⟨?_,?_⟩,Or.inr ⟨?_,?_⟩⟩
  · simpa [h0, hs] using h 0 0
  · simpa [h0, hl] using h 1 0
  · simpa [hk, ht, hr, swapLane_zero] using h 0 (Fin.last k)
  · simpa [hk, ht, hr, swapLane_one] using h 1 (Fin.last k)

lemma symmWeight_margin {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    {s l t r : V} (hsl : s ≠ l) (htr : t ≠ r)
    {f : WalkMap (2*m+1) V} {D : Finset (V × V)}
    (hf : follows f D) (hc : D.card = 2*(2*m+1))
    (hs : f (0,0) = .inl s) (hl : f (1,0) = .inl l)
    (ht : f (0,Fin.last (2*m+1)) = .inr t) (hr : f (1,Fin.last (2*m+1)) = .inr r)
    (w : Rect V → ℝ) (margin : ℝ)
    (hm : ∀ D, promise m s l t r D →
      margin ≤ label s t D * ∑ z : Rect V, w z * rectParity D z) :
    ((permSet s l t r).card : ℝ) * margin ≤
      label s t D * ∑ z : Rect V, symmWeight s l t r w z * rectParity D z := by
  let G := permSet s l t r
  have hEach (p : ShorePerm V) (hp : p ∈ G) :
      margin ≤ label s t D *
        ∑ z : Rect V, (character s t p * w (rectMap p z)) * rectParity D z := by
    obtain ⟨hprom, hy⟩ :=
      promise_map_straight hsl htr hf hc hs hl ht hr p ((mem_permSet ..).1 hp)
    have he := hm (edgeMap p D) hprom
    have hsum : (∑ z : Rect V, w z * rectParity (edgeMap p D) z) =
        ∑ z : Rect V, w (rectMap p z) * rectParity D z := by
      calc
        _ = ∑ z : Rect V, w (rectMap p z) * rectParity (edgeMap p D) (rectMap p z) :=
          (Equiv.sum_comp (rectEquiv p) (fun z => w z * rectParity (edgeMap p D) z)).symm
        _ = _ := by simp only [parity_map]
    rw [hy, hsum] at he
    refine he.trans_eq ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    ring
  have hh := Finset.sum_le_sum (fun p hp => hEach p hp)
  rw [Finset.sum_const, nsmul_eq_mul] at hh
  refine hh.trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  simp only [symmWeight, Finset.sum_mul, G]

lemma count_split {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (f : WalkMap k V) (S : Finset (Rect V))
    (hS : ∀ z, allSplit (pullProfile f z) → z ∈ S) :
    (S.filter fun z => allSplit (pullProfile f z)).card = 2^(k+1) := by
  rw [← allSplit_card]
  let e := profileEquiv f
  apply Finset.card_bij (fun z _ => e z)
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩
  · intro z _ z' _ he
    exact e.injective he
  · intro a ha
    let z := e.symm a
    have hh : pullProfile f z = a := e.apply_symm_apply a
    have hsp : allSplit (pullProfile f z) := by rw [hh]; exact (mem_filter.mp ha).2
    exact ⟨z, mem_filter.mpr ⟨hS z hsp, hsp⟩, hh⟩

lemma upper_bound {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ)
    (hV : Fintype.card V = 2*m+2) (s l t r : V) (hsl : s ≠ l) (htr : t ≠ r)
    (w : Rect V → ℝ) (margin : ℝ)
    (hm : ∀ D, promise m s l t r D →
      margin ≤ label s t D * ∑ z : Rect V, w z * rectParity D z) :
    ((2*m).choose m : ℝ)^2 * margin ≤ 4^m * ∑ z : Rect V, |w z| := by
  obtain ⟨D,f,hcard,hf,hs,hl,ht,hr⟩ := straight_exists m hV s l t r hsl htr
  let k := 2*m+1
  let side (j : Fin 2) (i : Fin (k+1)) : (f (j,i)).isLeft = decide (i.val % 2 = 0) :=
    even_side hf j (by fin_cases j <;> simp [hs,hl]) i
  let N : ℝ := (permSet s l t r).card
  let c : ℝ := (2*m).choose m
  let W := symmWeight s l t r w
  let Q (z : Rect V) := orientation s t z * W z
  let B := balancedRect m s l t r
  let S := splitRects s l t r
  let e := profileEquiv f
  let z₀ := e.symm (fun _ => (false,true))
  have hsplit₀ : allSplit (pullProfile f z₀) := by
    change allSplit (e (e.symm (fun _ => (false,true))))
    rw [Equiv.apply_symm_apply, allSplit_iff]
    intro i
    simp [split]
  have hinB (z : Rect V) (hz : allSplit (pullProfile f z)) : z ∈ B :=
    allSplit_balanced f side hV s l t r hs hl (Or.inl ⟨ht,hr⟩) z hz
  have hz₀ := hinB z₀ hsplit₀
  let K := Q z₀
  have hQ (p : ShorePerm V) (hp : p ∈ permSet s l t r) (z : Rect V) (hz : z ∈ S) :
      Q (rectMap p z) = Q z := by
    obtain ⟨hL,hR⟩ := (mem_splitRects ..).1 hz
    dsimp only [Q, W]
    rw [orientation_map hsl htr ((mem_permSet ..).1 hp) hL hR, symmWeight_map hsl htr w p hp z]
    calc
      _ = (character s t p * character s t p) *
          (orientation s t z * symmWeight s l t r w z) := by ring
      _ = _ := by rw [character_sq, one_mul]
  have BsubS : B ⊆ S := by
    intro z hz
    exact (mem_splitRects ..).2 ((mem_balancedRect ..).1 hz).2.2
  have hconst (z : Rect V) (hz : z ∈ B) : Q z = K := by
    obtain ⟨p,hp,hmap⟩ := balanced_transitive hz₀ hz
    rw [← hmap]
    exact hQ p hp z₀ (BsubS hz₀)
  have hVote := path_vote hf hcard s l t r hs hl (Or.inl ⟨ht,hr⟩) side S Q
    (fun z hz => ((mem_splitRects ..).1 hz).2) (by
      intro z hz j hj _
      let p := spinShore f side (fun i => decide (j < i.val))
      have hp := tail_perm_mem f side s l t r hs hl ht hr hj
      obtain ⟨hL,hR⟩ := (mem_splitRects ..).1 hz
      obtain ⟨hpL,hpR⟩ := (mem_permSet ..).1 hp
      exact ⟨(mem_splitRects ..).2 ⟨(terminalSplit_map hpL _).2 hL,
        (terminalSplit_map hpR _).2 hR⟩, hQ p hp z hz⟩)
  have hprod : (∑ z : Rect V, W z * rectParity D z) =
      ∑ z ∈ S, Q z * (orientation s t z * rectParity D z) := by
    unfold S splitRects
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : terminalSplit s l z.1 ∧ terminalSplit t r z.2
    · rw [ite_eq_left hz]
      calc
        _ = W z * (1 * rectParity D z) := by ring
        _ = _ := by rw [← orientation_sq s t z]; unfold Q; ring
    · rw [ite_eq_right hz]
      dsimp only [W]
      rw [symmWeight_support hsl htr w z hz, zero_mul]
  have hfull : (∑ z ∈ S.filter (fun z => allSplit (pullProfile f z)), Q z) =
      4 * 4^m * K := by
    have hcount := count_split f S (fun z hz => BsubS (hinB z hz))
    calc
      _ = ∑ _z ∈ S.filter (fun z => allSplit (pullProfile f z)), K := by
        apply Finset.sum_congr rfl
        intro z hz
        exact hconst z (hinB z (mem_filter.mp hz).2)
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, hcount]
        push_cast
        rw [show 2*m+1+1 = 2*m+2 by omega, pow_add, pow_mul]
        ring
  have hY := label_straight hf (by omega) s t hs ht
  have hscore : label s t D * (∑ z : Rect V, W z * rectParity D z) = 4 * 4^m * K := by
    rw [hprod, hVote, hfull, hY]
    ring
  have hm' : N * margin ≤ 4 * 4^m * K := by
    rw [← hscore]
    exact symmWeight_margin hsl htr hf hcard hs hl ht hr w margin hm
  have hNorm : 4*c^2*|K| ≤ N * (∑ z : Rect V, |w z|) := by
    calc
      _ = ∑ z ∈ B, |W z| := by
        rw [← balancedRect_card m s l t r hsl htr hV]
        change (B.card : ℝ) * |K| = _
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_congr rfl
        intro z hz
        rw [← hconst z hz]
        simp only [Q, abs_mul, orientation_abs, one_mul]
      _ ≤ ∑ z : Rect V, |W z| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)
      _ ≤ _ := symmWeight_norm s l t r w
  have hn : 0 < N := by
    change (0 : ℝ) < ((permSet s l t r).card : ℝ)
    exact_mod_cast Finset.card_pos.mpr ⟨pairId, pairId_mem s l t r⟩
  change c^2 * margin ≤ 4^m * ∑ z : Rect V, |w z|
  refine le_of_mul_le_mul_left ?_ hn
  calc
    N * (c^2 * margin) = c^2 * (N * margin) := by ring
    _ ≤ c^2 * (4 * 4^m * K) := mul_le_mul_of_nonneg_left hm' (sq_nonneg _)
    _ = (4 : ℝ)^m * (4*c^2*K) := by ring
    _ ≤ (4 : ℝ)^m * (4*c^2*|K|) := by
      gcongr
      exact le_abs_self K
    _ ≤ (4 : ℝ)^m * (N * ∑ z : Rect V, |w z|) := by gcongr
    _ = _ := by ring

end PEqualNP.Outside.L_lib_3029

open PEqualNP.Outside.L_lib_3029

theorem PEqualNP.Outside.L_lib_3029 : letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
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
  let Y := fun D : Finset E => if good D then (1 : ℝ) else -1
  let X := fun (D M : Finset E) => if (D ∩ M).card % 2 = 0 then (1 : ℝ) else -1
  let Rct := Finset V × Finset V
  let bal := fun (z : Rct) => z.1.card = m+1 ∧ z.2.card = m+1 ∧
    (s ∈ z.1 ↔ l ∉ z.1) ∧ (t ∈ z.2 ↔ r ∉ z.2)
  let orient := fun (z : Rct) => if (s ∈ z.1 ↔ t ∈ z.2) then (1 : ℝ) else -1
  let c : ℝ := ((2*m).choose m : ℕ)
  let B := Finset.univ.filter bal
  let val := fun (D : Finset E) (z : Rct) => X D (z.1 ×ˢ z.2)
  (B.card : ℝ) = 4*c^2 ∧
  (∀ D ∈ F, (∑ z ∈ B, orient z * val D z) = 4*4^m*Y D) ∧
  ∀ (w : Rct → ℝ) (margin : ℝ),
    (∀ D ∈ F, margin ≤ Y D * ∑ z : Rct, w z * val D z) →
    c^2*margin ≤ 4^m*∑ z : Rct, |w z| := by
  classical
  dsimp only
  intro m s l t r hsl htr
  letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
  let V := Fin (2*m+1+1)
  have hV : Fintype.card V = 2*m+2 := by simp [V]
  have hB : (univ.filter fun z : Rect V =>
      z.1.card = m+1 ∧ z.2.card = m+1 ∧
      (s ∈ z.1 ↔ l ∉ z.1) ∧ (t ∈ z.2 ↔ r ∉ z.2)) = balancedRect m s l t r := by
    ext z
    exact ⟨fun hz => (mem_balancedRect ..).2 (mem_filter.mp hz).2,
      fun hz => mem_filter.mpr ⟨mem_univ _, (mem_balancedRect ..).1 hz⟩⟩
  rw [hB]
  have hO (z : Rect V) :
      (if (s ∈ z.1 ↔ t ∈ z.2) then (1 : ℝ) else -1) = orientation s t z := by
    by_cases hs : s ∈ z.1 <;> by_cases ht : t ∈ z.2 <;>
      norm_num [orientation, flag, sign, hs, ht]
  have hX (D : Finset (V × V)) (z : Rect V) :
      (if (D ∩ (z.1 ×ˢ z.2)).card % 2 = 0 then (1 : ℝ) else -1) = rectParity D z := by
    unfold rectParity
    congr <;> exact Subsingleton.elim _ _
  simp only [hO, hX]
  refine ⟨balancedRect_card m s l t r hsl htr hV, ?_, ?_⟩
  · intro D hD
    have hp : promise m s l t r D := (mem_filter.mp hD).2
    obtain ⟨hcard,f,hs,hl,ht,hf⟩ := hp
    exact pointwise hf hcard hV s l t r hs hl ht
  · intro w margin hm
    apply upper_bound m hV s l t r hsl htr w margin
    intro D hD
    exact hm D (mem_filter.mpr ⟨mem_univ _, hD⟩)
