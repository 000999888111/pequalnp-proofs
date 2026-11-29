import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2114

private abbrev EType (n : ℕ) := Sum (Fin n × Fin n) (Bool × Fin n × Fin (2 * (n - 1)))

private def usedFn (n : ℕ) (p : Equiv.Perm (Fin n)) : EType n → Bool :=
  Sum.elim
    (fun c : Fin n × Fin n => decide (p c.1 = c.2))
    (fun u : Bool × Fin n × Fin (2 * (n - 1)) =>
      let j := if u.1 then p.symm u.2.1 else p u.2.1
      decide (u.2.2.val % 2 = (if u.2.2.val < 2 * j.val then 0 else 1)))

private abbrev ChainKey (n : ℕ) := { p : Finset (Fin n) × Fin n // p.2 ∉ p.1 }

private abbrev St (n : ℕ) := Sum (Finset (Fin n)) (ChainKey n × Fin (5 * n - 5))

private lemma card_chainKey (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (ChainKey n) = n * 2 ^ (n - 1) := by
  classical
  rw [Fintype.card_subtype]
  have hpart : (Finset.univ.filter (fun p : Finset (Fin n) × Fin n => p.2 ∉ p.1)).card =
      ∑ j : Fin n, (Finset.univ.filter (fun S : Finset (Fin n) => j ∉ S)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [hp]
    · rintro ⟨S1, j1⟩ _ ⟨S2, j2⟩ _ h
      have hj : j1 = j2 := congrArg Sigma.fst h
      subst hj
      have hS : S1 = S2 := eq_of_heq (Sigma.mk.inj h).2
      subst hS
      rfl
    · rintro ⟨j, S⟩ h
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at h
      exact ⟨(S, j), by simp [h], rfl⟩
  rw [hpart]
  have hfiber : ∀ j : Fin n, (Finset.univ.filter (fun S : Finset (Fin n) => j ∉ S)).card = 2 ^ (n - 1) := by
    intro j
    have heq : (Finset.univ.filter (fun S : Finset (Fin n) => j ∉ S)) =
        (Finset.univ.erase j).powerset := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
        Finset.subset_iff, Finset.mem_erase, and_true]
      constructor
      · intro hjS x hx hxj
        exact hjS (hxj ▸ hx)
      · intro h hjS
        exact h hjS rfl
    rw [heq, Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin]
  simp [hfiber]

private lemma card_St (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (St n) = 2 ^ n + (5 * n - 5) * n * 2 ^ (n - 1) := by
  simp only [St, Fintype.card_sum, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin,
    card_chainKey n hn]
  ring

private lemma card_EType (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (EType n) = n * (5 * n - 4) := by
  simp only [EType, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  cases n with
  | zero => omega
  | succ k =>
    have h1 : 5 * (k + 1) - 4 = 5 * k + 1 := by omega
    rw [h1]
    simp only [Nat.add_sub_cancel]
    ring

private lemma card_lt_of_notMem {n : ℕ} {S : Finset (Fin n)} {j : Fin n} (hj : j ∉ S) :
    S.card < n := by
  have h1 : (insert j S).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (insert j S)
  rw [Finset.card_insert_of_notMem hj] at h1
  omega

private def chainEdge (n : ℕ) (hn : 1 ≤ n) (S : Finset (Fin n)) (j : Fin n) (hj : j ∉ S)
    (r : Fin (5 * n - 4)) : EType n :=
  let i : Fin n := ⟨S.card, card_lt_of_notMem hj⟩
  if h1 : r.1 < n then
    Sum.inl (i, ⟨r.1, h1⟩)
  else if h2 : r.1 < n + 2 * (n - 1) then
    Sum.inr (false, i, ⟨r.1 - n, by omega⟩)
  else
    Sum.inr (true, j, ⟨r.1 - n - 2 * (n - 1), by omega⟩)

private def chainBit (n : ℕ) (hn : 1 ≤ n) (S : Finset (Fin n)) (j : Fin n) (hj : j ∉ S)
    (r : Fin (5 * n - 4)) : Bool :=
  let i : Fin n := ⟨S.card, card_lt_of_notMem hj⟩
  if h1 : r.1 < n then
    decide (⟨r.1, h1⟩ = j)
  else if h2 : r.1 < n + 2 * (n - 1) then
    let t := r.1 - n
    decide (t % 2 = (if t < 2 * j.1 then 0 else 1))
  else
    let t := r.1 - n - 2 * (n - 1)
    decide (t % 2 = (if t < 2 * i.1 then 0 else 1))

private def chainVert (n : ℕ) (hn : 1 ≤ n) (S : Finset (Fin n)) (j : Fin n) (hj : j ∉ S)
    (q : Fin (5 * n - 4 + 1)) : St n :=
  if h0 : q.1 = 0 then
    Sum.inl S
  else if hL : q.1 = 5 * n - 4 then
    Sum.inl (insert j S)
  else
    Sum.inr (⟨(S, j), hj⟩, ⟨q.1 - 1, by omega⟩)

private def levelSt (n : ℕ) : St n → ℕ
  | Sum.inl S => S.card * (5 * n - 4)
  | Sum.inr (k, t) => k.1.1.card * (5 * n - 4) + (t.1 + 1)

private def hubSet {n : ℕ} : St n → Finset (Fin n)
  | Sum.inl S => S
  | Sum.inr (k, _) => insert k.1.2 k.1.1

private def labSt (n : ℕ) (hn : 1 ≤ n) : St n → St n → Option (EType n × Bool)
  | Sum.inl S, Sum.inl S' =>
    if h1 : 5 * n - 5 = 0 then
      let j0 : Fin n := ⟨0, hn⟩
      if hj : j0 ∉ S ∧ S' = insert j0 S then
        some (chainEdge n hn S j0 hj.1 ⟨0, by omega⟩, chainBit n hn S j0 hj.1 ⟨0, by omega⟩)
      else none
    else none
  | Sum.inl S, Sum.inr (k, t) =>
    if h : k.1.1 = S ∧ t.1 = 0 then
      some (chainEdge n hn k.1.1 k.1.2 k.2 ⟨0, by omega⟩, chainBit n hn k.1.1 k.1.2 k.2 ⟨0, by omega⟩)
    else none
  | Sum.inr (k, t), Sum.inr (k', t') =>
    if h : k' = k ∧ t'.1 = t.1 + 1 then
      some (chainEdge n hn k.1.1 k.1.2 k.2 ⟨t.1 + 1, by omega⟩,
        chainBit n hn k.1.1 k.1.2 k.2 ⟨t.1 + 1, by omega⟩)
    else none
  | Sum.inr (k, t), Sum.inl S' =>
    if h : S' = insert k.1.2 k.1.1 ∧ t.1 + 1 = 5 * n - 5 then
      some (chainEdge n hn k.1.1 k.1.2 k.2 ⟨5 * n - 5, by omega⟩,
        chainBit n hn k.1.1 k.1.2 k.2 ⟨5 * n - 5, by omega⟩)
    else none

private lemma levelSt_chainVert (n : ℕ) (hn : 1 ≤ n) (S : Finset (Fin n)) (j : Fin n) (hj : j ∉ S)
    (q : Fin (5 * n - 4 + 1)) :
    levelSt n (chainVert n hn S j hj q) = S.card * (5 * n - 4) + q.1 := by
  unfold chainVert
  split_ifs with h0 hL
  · simp [levelSt, h0]
  · simp only [levelSt, Finset.card_insert_of_notMem hj, hL]
    ring
  · simp only [levelSt]
    omega

private lemma chainVert_congr (n : ℕ) (hn : 1 ≤ n)
    {S1 S2 : Finset (Fin n)} {j1 j2 : Fin n} {hj1 : j1 ∉ S1} {hj2 : j2 ∉ S2}
    {q1 q2 : Fin (5 * n - 4 + 1)} (hS : S1 = S2) (hj : j1 = j2) (hq : q1.1 = q2.1) :
    chainVert n hn S1 j1 hj1 q1 = chainVert n hn S2 j2 hj2 q2 := by
  subst hS; subst hj
  have : q1 = q2 := Fin.ext hq
  subst this
  rfl

private lemma labSt_chainVert (n : ℕ) (hn : 1 ≤ n) (S : Finset (Fin n)) (j : Fin n) (hj : j ∉ S)
    (r : Fin (5 * n - 4)) :
    labSt n hn (chainVert n hn S j hj r.castSucc) (chainVert n hn S j hj r.succ) =
      some (chainEdge n hn S j hj r, chainBit n hn S j hj r) := by
  rcases r with ⟨r, hr⟩
  by_cases hn1 : n = 1
  · subst hn1
    have hr0 : r = 0 := by omega
    have hj0 : j = ⟨0, hn⟩ := by ext; omega
    subst hr0; subst hj0
    simp [chainVert, labSt]
    exact hj
  · by_cases hr0 : r = 0
    · subst hr0
      have hne : (1 : ℕ) ≠ 5 * n - 4 := by omega
      simp [chainVert, labSt, hne]
    · by_cases hrL : r + 1 = 5 * n - 4
      · have hreq : r = 5 * n - 5 := by omega
        subst hreq
        have hrm1 : 5 * n - 5 - 1 + 1 = 5 * n - 5 := by omega
        have hneL : 5 * n - 5 ≠ 5 * n - 4 := by omega
        have hne0L : 5 * n - 4 ≠ 0 := by omega
        simp [chainVert, labSt, hr0, hrL, hneL, hne0L, hrm1]
      · have hne0 : r + 1 ≠ 0 := by omega
        have hneq : r ≠ 5 * n - 4 := by omega
        have hstep : r - 1 + 1 = r := by omega
        simp only [chainVert, hr0, hneq, hne0, hrL, ↓reduceDIte, labSt, true_and, Fin.val_succ,
          Fin.val_castSucc, Nat.add_sub_cancel, hstep]

private lemma labSt_eq_some_iff (n : ℕ) (hn : 1 ≤ n) (u v : St n) (e : EType n) (b : Bool) :
    labSt n hn u v = some (e, b) ↔
      ∃ (S : Finset (Fin n)) (j : Fin n) (hj : j ∉ S) (r : Fin (5 * n - 4)),
        u = chainVert n hn S j hj r.castSucc ∧
        v = chainVert n hn S j hj r.succ ∧
        e = chainEdge n hn S j hj r ∧
        b = chainBit n hn S j hj r := by
  constructor
  · intro h
    cases u with
    | inl S =>
      cases v with
      | inl S' =>
        simp only [labSt] at h
        split_ifs at h with h1 hj
        · cases h
          have hr : 0 < 5 * n - 4 := by omega
          have h1eq : (1 : ℕ) = 5 * n - 4 := by omega
          refine ⟨S, ⟨0, hn⟩, hj.1, ⟨0, hr⟩, ?_, ?_, rfl, rfl⟩
          · simp [chainVert]
          · simp [chainVert, hj.2, ← h1eq]
      | inr p =>
        rcases p with ⟨⟨⟨S', j⟩, hj⟩, ⟨t, ht⟩⟩
        simp only [labSt] at h
        split_ifs at h with hcond
        · rcases hcond with ⟨rfl, ht0⟩
          subst ht0
          cases h
          have h5 : (1 : ℕ) ≠ 5 * n - 4 := by omega
          refine ⟨S', j, hj, ⟨0, by omega⟩, ?_, ?_, rfl, rfl⟩
          · simp [chainVert]
          · simp [chainVert, h5]
    | inr p =>
      rcases p with ⟨⟨⟨S, j⟩, hj⟩, ⟨t, ht⟩⟩
      cases v with
      | inl S' =>
        simp only [labSt] at h
        split_ifs at h with hcond
        · rcases hcond with ⟨rfl, htlast⟩
          cases h
          have hteq : t = 5 * n - 5 - 1 := by omega
          subst hteq
          have hpos : 5 * n - 5 ≠ 0 := by omega
          have hlt : 5 * n - 5 ≠ 5 * n - 4 := by omega
          have hsucc : 5 * n - 5 + 1 = 5 * n - 4 := by omega
          have hne0L : 5 * n - 4 ≠ 0 := by omega
          refine ⟨S, j, hj, ⟨5 * n - 5, by omega⟩, ?_, ?_, rfl, rfl⟩
          · simp [chainVert, hpos, hlt]
          · simp [chainVert, hsucc, hne0L]
      | inr p' =>
        rcases p' with ⟨k', ⟨t', ht'⟩⟩
        simp only [labSt] at h
        split_ifs at h with hcond
        · rcases hcond with ⟨rfl, htsucc⟩
          subst htsucc
          cases h
          have hne0 : t + 1 ≠ 0 := by omega
          have hneL : t + 1 ≠ 5 * n - 4 := by omega
          have hne0' : t + 2 ≠ 0 := by omega
          have hneL' : t + 2 ≠ 5 * n - 4 := by omega
          refine ⟨S, j, hj, ⟨t + 1, by omega⟩, ?_, ?_, rfl, rfl⟩
          · simp [chainVert, hne0, hneL]
          · simp [chainVert, hne0', hneL']
  · rintro ⟨S, j, hj, r, rfl, rfl, rfl, rfl⟩
    exact labSt_chainVert n hn S j hj r

private lemma levelSt_step (n : ℕ) (hn : 1 ≤ n) (u v : St n)
    (h : (labSt n hn u v).isSome = true) :
    levelSt n v = levelSt n u + 1 := by
  obtain ⟨⟨e, b⟩, hlab⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨S, j, hj, r, rfl, rfl, _, _⟩ := (labSt_eq_some_iff n hn u v e b).mp hlab
  rw [levelSt_chainVert, levelSt_chainVert]
  simp only [Fin.val_succ, Fin.val_castSucc]
  omega

private lemma hubSet_step (n : ℕ) (hn : 1 ≤ n) (u v : St n)
    (h : (labSt n hn u v).isSome = true) :
    hubSet u ⊆ hubSet v := by
  obtain ⟨⟨e, b⟩, hlab⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨S, j, hj, r, rfl, rfl, _, _⟩ := (labSt_eq_some_iff n hn u v e b).mp hlab
  have hr1 : r.succ.1 ≠ 0 := by simp
  have hv : hubSet (chainVert n hn S j hj r.succ) = insert j S := by
    unfold chainVert
    simp only [hr1, ↓reduceDIte]
    split_ifs <;> rfl
  rw [hv]
  unfold chainVert
  split_ifs <;> simp [hubSet, Finset.subset_insert]

private lemma hubSet_reach (n : ℕ) (hn : 1 ≤ n) (u v : St n)
    (h : Relation.ReflTransGen (fun a b => (labSt n hn a b).isSome = true) u v) :
    hubSet u ⊆ hubSet v := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | tail _ hstep ih => exact Finset.Subset.trans ih (hubSet_step n hn _ _ hstep)

private lemma levelSt_reach (n : ℕ) (hn : 1 ≤ n) (u v : St n)
    (h : Relation.ReflTransGen (fun a b => (labSt n hn a b).isSome = true) u v) :
    levelSt n u ≤ levelSt n v := by
  induction h with
  | refl => exact le_refl _
  | tail _ hstep ih =>
    have := levelSt_step n hn _ _ hstep
    omega

private lemma reach_chain_entry (n : ℕ) (hn : 1 ≤ n) (v : St n) (k : ChainKey n) (t : Fin (5 * n - 5))
    (h : Relation.ReflTransGen (fun a b => (labSt n hn a b).isSome = true) v (Sum.inr (k, t))) :
    (∃ t0 : Fin (5 * n - 5), t0.1 ≤ t.1 ∧ v = Sum.inr (k, t0)) ∨
    Relation.ReflTransGen (fun a b => (labSt n hn a b).isSome = true) v (Sum.inl k.1.1) := by
  generalize hw : (Sum.inr (k, t) : St n) = w at h
  induction h generalizing k t with
  | refl =>
    left
    exact ⟨t, le_refl _, hw.symm⟩
  | @tail b c hab hbc ih =>
    subst hw
    obtain ⟨⟨e, bv⟩, hlab⟩ := Option.isSome_iff_exists.mp hbc
    cases b with
    | inl S =>
      simp only [labSt] at hlab
      split_ifs at hlab with hcond
      · rcases hcond with ⟨hS, _⟩
        right
        rw [hS]
        exact hab
    | inr p =>
      rcases p with ⟨k', t'⟩
      simp only [labSt] at hlab
      split_ifs at hlab with hcond
      · rcases hcond with ⟨rfl, htsucc⟩
        rcases ih k t' rfl with ⟨t0, ht0, rfl⟩ | hhub
        · left
          exact ⟨t0, by omega, rfl⟩
        · right
          exact hhub

private lemma chainEdge_inj (n : ℕ) (hn : 1 ≤ n) (S : Finset (Fin n)) (j : Fin n) (hj : j ∉ S)
    {r1 r2 : Fin (5 * n - 4)} (h : chainEdge n hn S j hj r1 = chainEdge n hn S j hj r2) :
    r1 = r2 := by
  unfold chainEdge at h
  by_cases h1 : r1.1 < n <;> by_cases h2 : r2.1 < n
  · simp only [h1, h2, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Fin.ext h.2
  · simp only [h1, h2, ↓reduceDIte] at h
    split_ifs at h <;> simp at h
  · simp only [h1, h2, ↓reduceDIte] at h
    split_ifs at h <;> simp at h
  · simp only [h1, h2, ↓reduceDIte] at h
    by_cases h3 : r1.1 < n + 2 * (n - 1) <;> by_cases h4 : r2.1 < n + 2 * (n - 1)
    · simp only [h3, h4, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
      ext; omega
    · simp only [h3, h4, ↓reduceDIte] at h; simp at h
    · simp only [h3, h4, ↓reduceDIte] at h; simp at h
    · simp only [h3, h4, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
      ext; omega

private lemma read_once_St (n : ℕ) (hn : 1 ≤ n) (u v w y : St n) (e : EType n) (a b : Bool)
    (h1 : labSt n hn u v = some (e, a))
    (hreach : Relation.ReflTransGen (fun x z => (labSt n hn x z).isSome = true) v w)
    (h2 : labSt n hn w y = some (e, b)) : False := by
  obtain ⟨S1, j1, hj1, r1, rfl, rfl, he1, _⟩ := (labSt_eq_some_iff n hn u v e a).mp h1
  obtain ⟨S2, j2, hj2, r2, hw, rfl, he2, _⟩ := (labSt_eq_some_iff n hn w y e b).mp h2
  have hhub_v : hubSet (chainVert n hn S1 j1 hj1 r1.succ) = insert j1 S1 := by
    have hr1 : r1.succ.1 ≠ 0 := by simp
    unfold chainVert
    simp only [hr1, ↓reduceDIte]
    split_ifs <;> rfl
  have hsame_or_sub :
      (S1 = S2 ∧ j1 = j2 ∧ r1.1 < r2.1) ∨ (insert j1 S1 ⊆ S2) := by
    by_cases hr20 : r2.1 = 0
    · have hw_inl : w = Sum.inl S2 := by
        rw [hw]; simp [chainVert, hr20]
      rw [hw_inl] at hreach
      right
      have hsub := hubSet_reach n hn _ _ hreach
      rw [hhub_v] at hsub
      exact hsub
    · have hr2_lt : r2.1 ≠ 5 * n - 4 := by omega
      have hw_inr : w = Sum.inr (⟨(S2, j2), hj2⟩, ⟨r2.1 - 1, by omega⟩) := by
        rw [hw]; simp [chainVert, hr20, hr2_lt]
      rw [hw_inr] at hreach
      rcases reach_chain_entry n hn _ ⟨(S2, j2), hj2⟩ ⟨r2.1 - 1, by omega⟩ hreach with
        ⟨t0, ht0, hv_eq⟩ | hhub_reach
      · have hr1ne0 : r1.1 + 1 ≠ 0 := by omega
        unfold chainVert at hv_eq
        simp only [Fin.val_succ, hr1ne0, ↓reduceDIte] at hv_eq
        by_cases hr1L : r1.1 + 1 = 5 * n - 4
        · simp [hr1L] at hv_eq
        · simp only [hr1L, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Subtype.mk.injEq] at hv_eq
          rcases hv_eq with ⟨⟨rfl, rfl⟩, ht0eq⟩
          left
          refine ⟨rfl, rfl, ?_⟩
          have ht0v : r1.1 = t0.1 := by
            have := congrArg Fin.val ht0eq
            simpa using this
          dsimp only at ht0
          omega
      · right
        have hsub := hubSet_reach n hn _ _ hhub_reach
        rw [hhub_v] at hsub
        exact hsub
  rcases hsame_or_sub with ⟨rfl, rfl, hlt⟩ | hsub
  · have hEq := chainEdge_inj n hn S1 j1 hj1 (he1.symm.trans he2)
    omega
  · have hcard_lt : S1.card < S2.card := by
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hj1] at hle
      omega
    have hj_ne : j1 ≠ j2 := by
      intro hEq
      subst hEq
      exact hj2 (hsub (Finset.mem_insert_self j1 S1))
    have hEq := he1.symm.trans he2
    unfold chainEdge at hEq
    by_cases h1 : r1.1 < n <;> by_cases h2 : r2.1 < n
    · simp only [h1, h2, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at hEq
      omega
    · simp only [h1, h2, ↓reduceDIte] at hEq
      split_ifs at hEq <;> simp at hEq
    · simp only [h1, h2, ↓reduceDIte] at hEq
      split_ifs at hEq <;> simp at hEq
    · simp only [h1, h2, ↓reduceDIte] at hEq
      by_cases h3 : r1.1 < n + 2 * (n - 1) <;> by_cases h4 : r2.1 < n + 2 * (n - 1)
      · simp only [h3, h4, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at hEq
        omega
      · simp only [h3, h4, ↓reduceDIte] at hEq; simp at hEq
      · simp only [h3, h4, ↓reduceDIte] at hEq; simp at hEq
      · simp only [h3, h4, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at hEq
        exact hj_ne hEq.2.1

private def prefPerm {n : ℕ} (p : Equiv.Perm (Fin n)) (i : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter (fun a : Fin n => a.1 < i)).image p

private lemma prefPerm_zero {n : ℕ} (p : Equiv.Perm (Fin n)) : prefPerm p 0 = ∅ := by
  ext x; simp [prefPerm]

private lemma prefPerm_top {n : ℕ} (p : Equiv.Perm (Fin n)) : prefPerm p n = Finset.univ := by
  ext x
  simp only [prefPerm, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact ⟨p.symm x, (p.symm x).2, p.apply_symm_apply x⟩

private lemma prefPerm_card {n : ℕ} (p : Equiv.Perm (Fin n)) (i : ℕ) (hi : i ≤ n) :
    (prefPerm p i).card = i := by
  rw [prefPerm, Finset.card_image_of_injective _ p.injective]
  have heq : (Finset.univ.filter (fun a : Fin n => a.1 < i)).card =
      (Finset.univ : Finset (Fin i)).card := by
    refine Finset.card_bij (fun a ha => ⟨a.1, (Finset.mem_filter.mp ha).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a1 _ a2 _ h; ext; exact congrArg (fun x : Fin i => x.1) h
    · intro b _
      refine ⟨⟨b.1, lt_of_lt_of_le b.2 hi⟩, ?_, by ext; rfl⟩
      simp [b.2]
  rw [heq, Finset.card_univ, Fintype.card_fin]

private lemma notMem_prefPerm {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    p i ∉ prefPerm p i.1 := by
  simp only [prefPerm, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
    not_and]
  intro a ha hpa
  have := p.injective hpa
  subst this
  omega

private lemma prefPerm_succ {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    insert (p i) (prefPerm p i.1) = prefPerm p (i.1 + 1) := by
  ext x
  simp only [prefPerm, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro (rfl | ⟨a, ha, rfl⟩)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨a, by omega, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    by_cases hai : a.1 = i.1
    · left; congr 1; exact Fin.ext hai
    · right; exact ⟨a, by omega, rfl⟩

private lemma chainBit_eq_used (n : ℕ) (hn : 1 ≤ n) (p : Equiv.Perm (Fin n)) (i : Fin n)
    (r : Fin (5 * n - 4)) :
    chainBit n hn (prefPerm p i.1) (p i) (notMem_prefPerm p i) r =
      usedFn n p (chainEdge n hn (prefPerm p i.1) (p i) (notMem_prefPerm p i) r) := by
  have hcard : (prefPerm p i.1).card = i.1 := prefPerm_card p i.1 (le_of_lt i.2)
  have hi_eq : (⟨(prefPerm p i.1).card, card_lt_of_notMem (notMem_prefPerm p i)⟩ : Fin n) = i := by
    ext; exact hcard
  unfold chainBit chainEdge
  split_ifs with h1 h2
  · simp only [usedFn, Sum.elim_inl, hi_eq, eq_comm]
  · simp only [usedFn, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte, hi_eq]
  · simp only [usedFn, Sum.elim_inr, ↓reduceIte, Equiv.symm_apply_apply, hcard]

private lemma chainEdge_surj (n : ℕ) (hn : 1 ≤ n) (p : Equiv.Perm (Fin n)) (e : EType n) :
    ∃ (i : Fin n) (r : Fin (5 * n - 4)),
      chainEdge n hn (prefPerm p i.1) (p i) (notMem_prefPerm p i) r = e := by
  cases e with
  | inl c =>
    rcases c with ⟨i, c⟩
    have hcard : (prefPerm p i.1).card = i.1 := prefPerm_card p i.1 (le_of_lt i.2)
    refine ⟨i, ⟨c.1, by omega⟩, ?_⟩
    unfold chainEdge
    simp only [c.2, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq, and_true]
    ext; exact hcard
  | inr u =>
    rcases u with ⟨dir, idx, t⟩
    cases dir
    · have hcard : (prefPerm p idx.1).card = idx.1 := prefPerm_card p idx.1 (le_of_lt idx.2)
      refine ⟨idx, ⟨n + t.1, by have := t.2; omega⟩, ?_⟩
      unfold chainEdge
      have h1 : ¬ (n + t.1 < n) := by omega
      have h2 : n + t.1 < n + 2 * (n - 1) := by have := t.2; omega
      simp only [h1, h2, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, true_and]
      exact ⟨by ext; exact hcard, by ext; simp⟩
    · let i := p.symm idx
      have hcard : (prefPerm p i.1).card = i.1 := prefPerm_card p i.1 (le_of_lt i.2)
      refine ⟨i, ⟨n + 2 * (n - 1) + t.1, by have := t.2; omega⟩, ?_⟩
      unfold chainEdge
      have h1 : ¬ (n + 2 * (n - 1) + t.1 < n) := by omega
      have h2 : ¬ (n + 2 * (n - 1) + t.1 < n + 2 * (n - 1)) := by omega
      simp only [h1, h2, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, true_and]
      exact ⟨p.apply_symm_apply idx, by ext; dsimp only; omega⟩

private def pathOfPerm (n : ℕ) (hn : 1 ≤ n) (p : Equiv.Perm (Fin n)) :
    Fin (n * (5 * n - 4) + 1) → St n := fun q =>
  if hq : q.1 < n * (5 * n - 4) then
    have hLpos : 0 < 5 * n - 4 := by omega
    have hi : q.1 / (5 * n - 4) < n := (Nat.div_lt_iff_lt_mul hLpos).mpr hq
    have hr : q.1 % (5 * n - 4) < 5 * n - 4 := Nat.mod_lt _ hLpos
    let i : Fin n := ⟨q.1 / (5 * n - 4), hi⟩
    chainVert n hn (prefPerm p i.1) (p i) (notMem_prefPerm p i) ⟨q.1 % (5 * n - 4), by omega⟩
  else
    Sum.inl Finset.univ

private lemma pathOfPerm_zero (n : ℕ) (hn : 1 ≤ n) (p : Equiv.Perm (Fin n)) :
    pathOfPerm n hn p 0 = Sum.inl ∅ := by
  have hmpos : 0 < n * (5 * n - 4) := Nat.mul_pos (by omega) (by omega)
  simp [pathOfPerm, hmpos, chainVert, prefPerm_zero]

private lemma pathOfPerm_last (n : ℕ) (hn : 1 ≤ n) (p : Equiv.Perm (Fin n)) :
    pathOfPerm n hn p (Fin.last (n * (5 * n - 4))) = Sum.inl Finset.univ := by
  simp [pathOfPerm]

private lemma pathOfPerm_hub (n : ℕ) (hn : 1 ≤ n) (p : Equiv.Perm (Fin n))
    (i : ℕ) (hi : i ≤ n) :
    pathOfPerm n hn p ⟨i * (5 * n - 4), Nat.lt_succ_of_le (Nat.mul_le_mul_right _ hi)⟩ =
      Sum.inl (prefPerm p i) := by
  have hLpos : 0 < 5 * n - 4 := by omega
  by_cases hlt : i < n
  · have hq : i * (5 * n - 4) < n * (5 * n - 4) := Nat.mul_lt_mul_of_pos_right hlt hLpos
    simp only [pathOfPerm, hq, ↓reduceDIte, Nat.mul_mod_left, Nat.mul_div_cancel _ hLpos,
      chainVert, ↓reduceDIte]
  · have heq : i = n := by omega
    subst heq
    simp [pathOfPerm, prefPerm_top]

private lemma pathOfPerm_step (n : ℕ) (hn : 1 ≤ n) (p : Equiv.Perm (Fin n))
    (k : Fin (n * (5 * n - 4))) :
    let L := 5 * n - 4
    have hLpos : 0 < L := by omega
    let i : Fin n := ⟨k.1 / L, (Nat.div_lt_iff_lt_mul hLpos).mpr k.2⟩
    let r : Fin L := ⟨k.1 % L, Nat.mod_lt _ hLpos⟩
    labSt n hn (pathOfPerm n hn p k.castSucc) (pathOfPerm n hn p k.succ) =
      some (chainEdge n hn (prefPerm p i.1) (p i) (notMem_prefPerm p i) r,
        usedFn n p (chainEdge n hn (prefPerm p i.1) (p i) (notMem_prefPerm p i) r)) := by
  intro L hLpos i r
  have h1 : pathOfPerm n hn p k.castSucc =
      chainVert n hn (prefPerm p i.1) (p i) (notMem_prefPerm p i) r.castSucc := by
    simp only [pathOfPerm, Fin.val_castSucc, k.2, ↓reduceDIte]
    rfl
  have h2 : pathOfPerm n hn p k.succ =
      chainVert n hn (prefPerm p i.1) (p i) (notMem_prefPerm p i) r.succ := by
    have hk_div : k.1 = i.1 * L + r.1 := by
      have := Nat.div_add_mod k.1 L
      dsimp only [i, r]
      linarith
    by_cases hlast : r.1 + 1 = L
    · have hk1 : k.1 + 1 = (i.1 + 1) * L := by
        rw [hk_div]; nlinarith [hlast]
      have hcv : chainVert n hn (prefPerm p i.1) (p i) (notMem_prefPerm p i) r.succ =
          Sum.inl (prefPerm p (i.1 + 1)) := by
        have hlast' : r.1 + 1 = 5 * n - 4 := hlast
        have hne0 : 5 * n - 4 ≠ 0 := by omega
        simp only [chainVert, Fin.val_succ, hlast', hne0, ↓reduceDIte, prefPerm_succ]
      rw [hcv]
      have hidx : k.succ = ⟨(i.1 + 1) * L, Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (by omega))⟩ := by
        ext; exact hk1
      rw [hidx]
      exact pathOfPerm_hub n hn p (i.1 + 1) (by omega)
    · have hrlt : r.1 + 1 < L := by omega
      have hk1_lt : k.1 + 1 < n * (5 * n - 4) := by
        change k.1 + 1 < n * L
        have : i.1 * L + (r.1 + 1) < (i.1 + 1) * L := by nlinarith
        have : (i.1 + 1) * L ≤ n * L := Nat.mul_le_mul_right L i.2
        omega
      have hdiv1 : (k.1 + 1) / (5 * n - 4) = i.1 := by
        change (k.1 + 1) / L = i.1
        rw [show k.1 + 1 = (r.1 + 1) + L * i.1 by rw [hk_div]; ring]
        rw [Nat.add_mul_div_left _ _ hLpos, Nat.div_eq_of_lt hrlt, zero_add]
      have hmod1 : (k.1 + 1) % (5 * n - 4) = r.1 + 1 := by
        change (k.1 + 1) % L = r.1 + 1
        rw [show k.1 + 1 = (r.1 + 1) + L * i.1 by rw [hk_div]; ring]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrlt]
      simp only [pathOfPerm, Fin.val_succ, hk1_lt, ↓reduceDIte]
      have hi_eq : (⟨(k.1 + 1) / (5 * n - 4), (Nat.div_lt_iff_lt_mul hLpos).mpr hk1_lt⟩ : Fin n) = i := by
        ext; exact hdiv1
      exact chainVert_congr n hn (by rw [hdiv1]) (by rw [hi_eq]) hmod1
  rw [h1, h2, labSt_chainVert, chainBit_eq_used]

private lemma pathOfPerm_inj (n : ℕ) (hn : 1 ≤ n) :
    Function.Injective (pathOfPerm n hn) := by
  intro p1 p2 hEq
  have hpref : ∀ i ≤ n, prefPerm p1 i = prefPerm p2 i := by
    intro i hi
    have h1 := pathOfPerm_hub n hn p1 i hi
    have h2 := pathOfPerm_hub n hn p2 i hi
    have hq := congrFun hEq ⟨i * (5 * n - 4), Nat.lt_succ_of_le (Nat.mul_le_mul_right _ hi)⟩
    rw [h1, h2] at hq
    exact Sum.inl.inj hq
  ext i
  have h1 := prefPerm_succ p1 i
  have h2 := prefPerm_succ p2 i
  rw [hpref i.1 (le_of_lt i.2), hpref (i.1 + 1) i.2, ← h2] at h1
  have hmem : p1 i ∈ insert (p2 i) (prefPerm p2 i.1) := by
    rw [← h1]; exact Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp hmem with h | h
  · exact congrArg Fin.val h
  · exfalso
    rw [← hpref i.1 (le_of_lt i.2)] at h
    exact notMem_prefPerm p1 i h

private lemma path_is_pathOfPerm (n : ℕ) (hn : 1 ≤ n)
    (f : Fin (n * (5 * n - 4) + 1) → St n)
    (h0 : f 0 = Sum.inl ∅)
    (hsteps : ∀ k : Fin (n * (5 * n - 4)), (labSt n hn (f k.castSucc) (f k.succ)).isSome = true) :
    ∃ p : Equiv.Perm (Fin n), pathOfPerm n hn p = f := by
  let L := 5 * n - 4
  have hLpos : 0 < L := by omega
  have hlev : ∀ q : Fin (n * L + 1), levelSt n (f q) = q.1 := by
    intro q
    rcases q with ⟨q, hq⟩
    induction q with
    | zero =>
      change levelSt n (f 0) = 0
      rw [h0]; simp [levelSt]
    | succ q ih =>
      have hqlt : q < n * (5 * n - 4) := by change q < n * L; omega
      have hs := levelSt_step n hn _ _ (hsteps ⟨q, hqlt⟩)
      have hprev : levelSt n (f ⟨q, by omega⟩) = q := ih (by omega)
      change levelSt n (f ⟨q + 1, hq⟩) = levelSt n (f ⟨q, by omega⟩) + 1 at hs
      change levelSt n (f ⟨q + 1, hq⟩) = q + 1
      omega
  have hhub_ex : ∀ i : ℕ, (hi : i ≤ n) → ∃ S : Finset (Fin n),
      S.card = i ∧ f ⟨i * L, Nat.lt_succ_of_le (Nat.mul_le_mul_right _ hi)⟩ = Sum.inl S := by
    intro i hi
    have hli := hlev ⟨i * L, Nat.lt_succ_of_le (Nat.mul_le_mul_right _ hi)⟩
    cases hfi : f ⟨i * L, Nat.lt_succ_of_le (Nat.mul_le_mul_right _ hi)⟩ with
    | inl S =>
      rw [hfi] at hli
      simp only [levelSt] at hli
      exact ⟨S, Nat.eq_of_mul_eq_mul_right hLpos hli, rfl⟩
    | inr p =>
      exfalso
      rcases p with ⟨k, t⟩
      rw [hfi] at hli
      simp only [levelSt] at hli
      have ht : t.1 + 1 < L := by have := t.2; omega
      have hmod := congrArg (fun x => x % L) hli
      simp only [Nat.mul_mod_left] at hmod
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht] at hmod
      omega
  have hblock : ∀ (i : Fin n) (S : Finset (Fin n)),
      f ⟨i.1 * L, Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (le_of_lt i.2))⟩ = Sum.inl S →
      ∃ (j : Fin n) (hj : j ∉ S),
        ∀ q : Fin (L + 1),
          f ⟨i.1 * L + q.1, by have := q.2; nlinarith [i.2]⟩ = chainVert n hn S j hj q := by
    intro i S hS
    have hk0 : i.1 * L < n * L := Nat.mul_lt_mul_of_pos_right i.2 hLpos
    obtain ⟨⟨e0, b0⟩, hlab0⟩ := Option.isSome_iff_exists.mp (hsteps ⟨i.1 * L, hk0⟩)
    obtain ⟨S0, j, hj, r0, hu0, hv0, _, _⟩ := (labSt_eq_some_iff n hn _ _ e0 b0).mp hlab0
    have hS0_eq : f ⟨i.1 * L, Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (le_of_lt i.2))⟩ =
        chainVert n hn S0 j hj r0.castSucc := hu0
    rw [hS] at hS0_eq
    have hr0_zero : r0.1 = 0 := by
      have hlr := congrArg (levelSt n) hS0_eq
      rw [levelSt_chainVert] at hlr
      simp only [levelSt, Fin.val_castSucc] at hlr
      have hmod := congrArg (fun x => x % (5 * n - 4)) hlr
      simp only [Nat.mul_mod_left] at hmod
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r0.2] at hmod
      exact hmod.symm
    have hS0S : S0 = S := by
      simp only [chainVert, Fin.val_castSucc, hr0_zero, ↓reduceDIte, Sum.inl.injEq] at hS0_eq
      exact hS0_eq.symm
    subst S0
    refine ⟨j, hj, fun q => ?_⟩
    rcases q with ⟨q, hq⟩
    induction q with
    | zero =>
      have hidx : (⟨i.1 * L + 0, by nlinarith [i.2]⟩ : Fin (n * L + 1)) =
          ⟨i.1 * L, Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (le_of_lt i.2))⟩ := by ext; simp
      rw [hidx, hS]
      rfl
    | succ q ih =>
      by_cases hq0 : q = 0
      · subst hq0
        have hr0eq : r0 = ⟨0, hLpos⟩ := by ext; exact hr0_zero
        subst hr0eq
        simpa using hv0
      · have hprev := ih (by omega)
        have hqlt : q < L := by omega
        have hklt : i.1 * L + q < n * L := by nlinarith [i.2]
        obtain ⟨⟨ek, bk⟩, hlabk⟩ := Option.isSome_iff_exists.mp (hsteps ⟨i.1 * L + q, hklt⟩)
        obtain ⟨Sk, jk, hjk, rk, huk, hvk, _, _⟩ := (labSt_eq_some_iff n hn _ _ ek bk).mp hlabk
        have hEq_prev : chainVert n hn S j hj ⟨q, by omega⟩ =
            chainVert n hn Sk jk hjk rk.castSucc := hprev.symm.trans huk
        have hqneL : q ≠ 5 * n - 4 := by omega
        have hrk_ne0 : rk.1 ≠ 0 := by
          intro hz
          simp only [chainVert, hq0, hqneL, ↓reduceDIte, Fin.val_castSucc, hz] at hEq_prev
          simp at hEq_prev
        have hrk_neL : rk.1 ≠ 5 * n - 4 := by omega
        simp only [chainVert, hq0, hqneL, ↓reduceDIte, Fin.val_castSucc, hrk_ne0, hrk_neL,
          Sum.inr.injEq, Prod.mk.injEq, Subtype.mk.injEq, Fin.mk.injEq] at hEq_prev
        rcases hEq_prev with ⟨⟨hSSk, hjjk⟩, hqrk⟩
        subst Sk; subst jk
        have hrk_eq : rk = ⟨q, hqlt⟩ := by
          apply Fin.ext
          dsimp only
          omega
        subst hrk_eq
        exact hvk
  choose Sfun hScard hSval using hhub_ex
  have hS0 : Sfun 0 (Nat.zero_le n) = ∅ := by
    have h1 := hSval 0 (Nat.zero_le n)
    have h2 : f ⟨0 * L, Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (Nat.zero_le n))⟩ = f 0 := by
      congr 1; ext; simp
    rw [h2, h0] at h1
    exact (Sum.inl.inj h1).symm
  have hblock' : ∀ i : Fin n, ∃ (j : Fin n) (hj : j ∉ Sfun i.1 (le_of_lt i.2)),
      ∀ q : Fin (L + 1),
        f ⟨i.1 * L + q.1, by have := q.2; nlinarith [i.2]⟩ =
          chainVert n hn (Sfun i.1 (le_of_lt i.2)) j hj q :=
    fun i => hblock i (Sfun i.1 (le_of_lt i.2)) (hSval i.1 (le_of_lt i.2))
  choose pfun hpnot hpf using hblock'
  have hSstep : ∀ i : Fin n, Sfun (i.1 + 1) i.2 = insert (pfun i) (Sfun i.1 (le_of_lt i.2)) := by
    intro i
    have h1 := hpf i (Fin.last L)
    have h2 := hSval (i.1 + 1) i.2
    have hidx : (⟨i.1 * L + (Fin.last L).1, by have := (Fin.last L).2; nlinarith [i.2]⟩ : Fin (n * L + 1)) =
        ⟨(i.1 + 1) * L, Nat.lt_succ_of_le (Nat.mul_le_mul_right _ i.2)⟩ := by
      ext; simp [Fin.val_last]; ring
    rw [hidx, h2] at h1
    have hne0 : 5 * n - 4 ≠ 0 := by omega
    have hLeq : L = 5 * n - 4 := rfl
    simp only [chainVert, Fin.val_last, hLeq, hne0, ↓reduceDIte, Sum.inl.injEq] at h1
    exact h1
  have hSmono : ∀ a b : ℕ, (ha : a ≤ n) → (hb : b ≤ n) → a ≤ b → Sfun a ha ⊆ Sfun b hb := by
    intro a b ha hb hab
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact Finset.Subset.refl _
    | succ b ih =>
      by_cases hab' : a ≤ b
      · refine Finset.Subset.trans (ih (by omega) hab') ?_
        rw [hSstep ⟨b, hb⟩]
        exact Finset.subset_insert _ _
      · have : a = b + 1 := by omega
        subst this; exact Finset.Subset.refl _
  have hpinj : Function.Injective pfun := by
    intro i1 i2 hEq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hmem : pfun i1 ∈ Sfun i2.1 (le_of_lt i2.2) := by
        have hsub := hSmono (i1.1 + 1) i2.1 i1.2 (le_of_lt i2.2) hlt
        apply hsub
        rw [hSstep i1]
        exact Finset.mem_insert_self _ _
      rw [hEq] at hmem
      exact hpnot i2 hmem
    · have hmem : pfun i2 ∈ Sfun i1.1 (le_of_lt i1.2) := by
        have hsub := hSmono (i2.1 + 1) i1.1 i2.2 (le_of_lt i1.2) hgt
        apply hsub
        rw [hSstep i2]
        exact Finset.mem_insert_self _ _
      rw [← hEq] at hmem
      exact hpnot i1 hmem
  let p : Equiv.Perm (Fin n) := Equiv.ofBijective pfun (Finite.injective_iff_bijective.mp hpinj)
  have hp_apply : ∀ i : Fin n, p i = pfun i := fun _ => rfl
  have hSpref : ∀ i : ℕ, (hi : i ≤ n) → Sfun i hi = prefPerm p i := by
    intro i hi
    induction i with
    | zero => rw [hS0, prefPerm_zero]
    | succ i ih =>
      rw [hSstep ⟨i, hi⟩, ih (by omega), ← hp_apply ⟨i, hi⟩, prefPerm_succ]
  refine ⟨p, ?_⟩
  ext q
  by_cases hq : q.1 < n * (5 * n - 4)
  · let i : Fin n := ⟨q.1 / L, (Nat.div_lt_iff_lt_mul hLpos).mpr hq⟩
    let r : Fin L := ⟨q.1 % L, Nat.mod_lt _ hLpos⟩
    have hq_eq : q = ⟨i.1 * L + r.1, by have := r.2; nlinarith [i.2]⟩ := by
      ext
      dsimp only [i, r]
      have := Nat.div_add_mod q.1 L
      linarith
    have hfq := hpf i ⟨r.1, by omega⟩
    rw [← hq_eq] at hfq
    rw [hfq]
    simp only [pathOfPerm, hq, ↓reduceDIte]
    exact chainVert_congr n hn (hSpref i.1 (le_of_lt i.2)).symm rfl rfl
  · have hq_last : q = Fin.last (n * (5 * n - 4)) := by
      ext; simp; have := q.2; omega
    subst hq_last
    rw [pathOfPerm_last]
    have hfn := hSval n (le_refl n)
    have hSn : Sfun n (le_refl n) = Finset.univ := by rw [hSpref n (le_refl n), prefPerm_top]
    rw [hSn] at hfn
    exact hfn.symm

private lemma main_aux (n : ℕ) (hn : 1 ≤ n) :
    let E := EType n
    let m := Fintype.card E
    ∃ (s : ℕ) (start stop : Fin s) (level : Fin s → ℕ)
      (lab : Fin s → Fin s → Option (E × Bool)),
      let step := fun u v => (lab u v).isSome = true
      let reach := Relation.ReflTransGen step
      s ≤ 2 ^ n + (5 * n - 5) * n * 2 ^ (n - 1) ∧ level start = 0 ∧ level stop = m ∧
      (∀ u v, step u v → level v = level u + 1) ∧
      (∀ u v w y e a b, lab u v = some (e, a) → reach v w → lab w y ≠ some (e, b)) ∧
      ∀ A : E → Bool → Bool,
        Nat.card { f : Fin (m + 1) → Fin s //
          f 0 = start ∧ f (Fin.last m) = stop ∧
          ∀ j : Fin m, ∃ e b, lab (f j.castSucc) (f j.succ) = some (e, b) ∧ A e b = true } =
        Nat.card { p : Equiv.Perm (Fin n) // ∀ e : E, A e (usedFn n p e) = true } := by
  classical
  let E := EType n
  let m := Fintype.card E
  have hm_eq : m = n * (5 * n - 4) := card_EType n hn
  let s := Fintype.card (St n)
  let eSt : St n ≃ Fin s := Fintype.equivFin (St n)
  let start : Fin s := eSt (Sum.inl ∅)
  let stop : Fin s := eSt (Sum.inl Finset.univ)
  let level : Fin s → ℕ := fun u => levelSt n (eSt.symm u)
  let lab : Fin s → Fin s → Option (E × Bool) := fun u v => labSt n hn (eSt.symm u) (eSt.symm v)
  refine ⟨s, start, stop, level, lab, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_of_eq (card_St n hn)
  · simp [level, start, levelSt]
  · simp only [level, stop, Equiv.symm_apply_apply, levelSt, Finset.card_univ, Fintype.card_fin]
    exact hm_eq.symm
  · intro u v huv
    exact levelSt_step n hn (eSt.symm u) (eSt.symm v) huv
  · intro u v w y e a b h1 hreach h2
    have hreach' : Relation.ReflTransGen (fun x z => (labSt n hn x z).isSome = true)
        (eSt.symm v) (eSt.symm w) := by
      clear h2
      induction hreach with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact Relation.ReflTransGen.tail ih hstep
    exact read_once_St n hn (eSt.symm u) (eSt.symm v) (eSt.symm w) (eSt.symm y) e a b h1 hreach' h2
  · intro A
    let eIdx : Fin (m + 1) ≃ Fin (n * (5 * n - 4) + 1) := finCongr (by omega)
    let eIdxM : Fin m ≃ Fin (n * (5 * n - 4)) := finCongr hm_eq
    have hbij : Nonempty
        ({ p : Equiv.Perm (Fin n) // ∀ e : E, A e (usedFn n p e) = true } ≃
         { f : Fin (m + 1) → Fin s //
           f 0 = start ∧ f (Fin.last m) = stop ∧
           ∀ j : Fin m, ∃ e b, lab (f j.castSucc) (f j.succ) = some (e, b) ∧ A e b = true }) := by
      let toF : Equiv.Perm (Fin n) → (Fin (m + 1) → Fin s) :=
        fun p q => eSt (pathOfPerm n hn p (eIdx q))
      have htoF_mem : ∀ p : Equiv.Perm (Fin n),
          (∀ e : E, A e (usedFn n p e) = true) →
          toF p 0 = start ∧ toF p (Fin.last m) = stop ∧
          ∀ j : Fin m, ∃ e b, lab (toF p j.castSucc) (toF p j.succ) = some (e, b) ∧ A e b = true := by
        intro p hp
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [toF, start]
          have h0 : eIdx 0 = 0 := by ext; simp [eIdx]
          rw [h0, pathOfPerm_zero]
        · dsimp only [toF, stop]
          have hlast : eIdx (Fin.last m) = Fin.last (n * (5 * n - 4)) := by ext; simp [eIdx, hm_eq]
          rw [hlast, pathOfPerm_last]
        · intro j
          let k : Fin (n * (5 * n - 4)) := eIdxM j
          have hcs : eIdx j.castSucc = k.castSucc := by ext; simp [eIdx, eIdxM, k]
          have hsc : eIdx j.succ = k.succ := by ext; simp [eIdx, eIdxM, k]
          dsimp only [lab, toF]
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hcs, hsc]
          have hstep := pathOfPerm_step n hn p k
          exact ⟨_, _, hstep, hp _⟩
      refine ⟨Equiv.ofBijective (fun p => ⟨toF p.1, htoF_mem p.1 p.2⟩) ⟨?_, ?_⟩⟩
      · intro p1 p2 hEq
        have hf : toF p1.1 = toF p2.1 := congrArg Subtype.val hEq
        apply Subtype.ext
        apply pathOfPerm_inj n hn
        ext q
        have hq := congrFun hf (eIdx.symm q)
        dsimp only [toF] at hq
        rw [Equiv.apply_symm_apply] at hq
        exact eSt.injective hq
      · rintro ⟨f, hf0, hflast, hfsteps⟩
        let g : Fin (n * (5 * n - 4) + 1) → St n := fun q => eSt.symm (f (eIdx.symm q))
        have hg0 : g 0 = Sum.inl ∅ := by
          dsimp only [g]
          have h0 : eIdx.symm 0 = 0 := by ext; simp [eIdx]
          rw [h0, hf0]
          exact Equiv.symm_apply_apply eSt _
        have hgsteps : ∀ k : Fin (n * (5 * n - 4)),
            (labSt n hn (g k.castSucc) (g k.succ)).isSome = true := by
          intro k
          let j : Fin m := eIdxM.symm k
          have hcs : eIdx.symm k.castSucc = j.castSucc := by ext; simp [eIdx, eIdxM, j]
          have hsc : eIdx.symm k.succ = j.succ := by ext; simp [eIdx, eIdxM, j]
          obtain ⟨e, b, hlab, _⟩ := hfsteps j
          dsimp only [g]
          rw [hcs, hsc]
          change (lab (f j.castSucc) (f j.succ)).isSome = true
          rw [hlab]
          rfl
        obtain ⟨p, hp_path⟩ := path_is_pathOfPerm n hn g hg0 hgsteps
        have hf_eq : toF p = f := by
          ext q
          dsimp only [toF]
          have hq := congrFun hp_path (eIdx q)
          dsimp only [g] at hq
          rw [Equiv.symm_apply_apply] at hq
          rw [hq, Equiv.apply_symm_apply]
        have hp_ok : ∀ e : E, A e (usedFn n p e) = true := by
          intro e
          obtain ⟨i, r, he⟩ := chainEdge_surj n hn p e
          let L := 5 * n - 4
          have hLpos : 0 < L := by omega
          have hklt : i.1 * L + r.1 < n * L := by
            have : i.1 * L + r.1 < (i.1 + 1) * L := by have := r.2; nlinarith
            have : (i.1 + 1) * L ≤ n * L := Nat.mul_le_mul_right L i.2
            omega
          let k : Fin (n * L) := ⟨i.1 * L + r.1, hklt⟩
          let j : Fin m := eIdxM.symm k
          obtain ⟨e', b', hlab, hA⟩ := hfsteps j
          rw [← hf_eq] at hlab
          have hcs : eIdx j.castSucc = k.castSucc := by ext; simp [eIdx, eIdxM, j]
          have hsc : eIdx j.succ = k.succ := by ext; simp [eIdx, eIdxM, j]
          dsimp only [lab, toF] at hlab
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hcs, hsc] at hlab
          have hstep := pathOfPerm_step n hn p k
          have hdiv : k.1 / L = i.1 := by
            dsimp only [k]
            rw [show i.1 * L + r.1 = r.1 + L * i.1 by ring]
            rw [Nat.add_mul_div_left _ _ hLpos, Nat.div_eq_of_lt r.2, zero_add]
          have hmod : k.1 % L = r.1 := by
            dsimp only [k]
            rw [show i.1 * L + r.1 = r.1 + L * i.1 by ring]
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
          have hi_eq : (⟨k.1 / L, (Nat.div_lt_iff_lt_mul hLpos).mpr k.2⟩ : Fin n) = i := by
            ext; exact hdiv
          have hr_eq : (⟨k.1 % L, Nat.mod_lt _ hLpos⟩ : Fin L) = r := by
            ext; exact hmod
          rw [hstep] at hlab
          simp only [Option.some.injEq, Prod.mk.injEq] at hlab
          rcases hlab with ⟨he', hb'⟩
          have he_match : chainEdge n hn (prefPerm p (⟨k.1 / L, (Nat.div_lt_iff_lt_mul hLpos).mpr k.2⟩ : Fin n).1)
              (p ⟨k.1 / L, (Nat.div_lt_iff_lt_mul hLpos).mpr k.2⟩)
              (notMem_prefPerm p ⟨k.1 / L, (Nat.div_lt_iff_lt_mul hLpos).mpr k.2⟩)
              ⟨k.1 % L, Nat.mod_lt _ hLpos⟩ = e := by
            rw [hi_eq, hr_eq, he]
          rw [he_match] at he' hb'
          rw [← he', ← hb'] at hA
          exact hA
        exact ⟨⟨p, hp_ok⟩, Subtype.ext hf_eq⟩
    exact (Nat.card_congr hbij.some).symm

private lemma filter_card_eq_nat_card {α : Type*} {instF : Fintype α}
    {P : α → Prop} {instD : DecidablePred P} :
    (@Finset.filter α P instD (@Finset.univ α instF)).card = Nat.card { x : α // P x } := by
  letI : Fintype α := instF
  letI : DecidablePred P := instD
  rw [← Fintype.card_subtype, Nat.card_eq_fintype_card]

end PEqualNP.Outside.L_lib_2114

theorem PEqualNP.Outside.L_lib_2114 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 1 ≤ n →
  let B := Fin n × Fin n
  let E := Sum B (Bool × Fin n × Fin (2*(n-1)))
  let used := fun (p : Equiv.Perm (Fin n)) => Sum.elim
    (fun c : B => decide (p c.1 = c.2))
    (fun u : Bool × Fin n × Fin (2*(n-1)) =>
      let j := if u.1 then p.symm u.2.1 else p u.2.1
      decide (u.2.2.val % 2 = (if u.2.2.val < 2*j.val then 0 else 1)))
  let m := Fintype.card E
  ∃ (s : Nat) (start stop : Fin s) (level : Fin s → Nat)
    (lab : Fin s → Fin s → Option (E × Bool)),
    let step := fun u v => (lab u v).isSome = true
    let reach := Relation.ReflTransGen step
    s ≤ 2^n + (5*n-5)*n*2^(n-1) ∧ level start = 0 ∧ level stop = m ∧
    (∀ u v, step u v → level v = level u + 1) ∧
    (∀ u v w y e a b, lab u v = some (e,a) → reach v w → lab w y ≠ some (e,b)) ∧
    ∀ A : E → Bool → Bool,
      ((Finset.univ : Finset (Fin (m+1) → Fin s)).filter (fun f =>
        f 0 = start ∧ f (Fin.last m) = stop ∧
        ∀ j : Fin m, ∃ e b, lab (f j.castSucc) (f j.succ) = some (e,b) ∧ A e b = true)).card =
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun p => ∀ e : E, A e (used p e) = true)).card) := by
  intro n hn
  obtain ⟨s, start, stop, level, lab, hs, hstart, hstop, hstep, hro, hcount⟩ :=
    PEqualNP.Outside.L_lib_2114.main_aux n hn
  refine ⟨s, start, stop, level, lab, hs, hstart, hstop, hstep, hro, fun A => ?_⟩
  rw [PEqualNP.Outside.L_lib_2114.filter_card_eq_nat_card,
      PEqualNP.Outside.L_lib_2114.filter_card_eq_nat_card]
  refine (hcount A).trans (Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_))
  constructor
  · intro h e
    have he := h e
    rcases e with c | ⟨dir, idx, t⟩
    · convert he using 2
      simp only [Sum.elim_inl, PEqualNP.Outside.L_lib_2114.usedFn, decide_eq_decide]
    · cases dir
      · convert he using 2
        by_cases hlt : t.1 < 2 * (p idx).1 <;>
          simp [PEqualNP.Outside.L_lib_2114.usedFn, hlt, decide_eq_decide]
      · convert he using 2
        by_cases hlt : t.1 < 2 * (p.symm idx).1 <;>
          simp [PEqualNP.Outside.L_lib_2114.usedFn, hlt, decide_eq_decide]
  · intro h e
    have he := h e
    rcases e with c | ⟨dir, idx, t⟩
    · convert he using 2
      simp only [Sum.elim_inl, PEqualNP.Outside.L_lib_2114.usedFn, decide_eq_decide]
    · cases dir
      · convert he using 2
        by_cases hlt : t.1 < 2 * (p idx).1 <;>
          simp [PEqualNP.Outside.L_lib_2114.usedFn, hlt, decide_eq_decide]
      · convert he using 2
        by_cases hlt : t.1 < 2 * (p.symm idx).1 <;>
          simp [PEqualNP.Outside.L_lib_2114.usedFn, hlt, decide_eq_decide]
