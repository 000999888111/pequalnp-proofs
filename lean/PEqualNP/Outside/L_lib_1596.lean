import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1596_aux

open Classical

private lemma sum_testBit_two_pow :
    ∀ (digits m : Nat), m < 2 ^ digits →
      (∑ r : Fin digits, if m.testBit r.1 then 2 ^ r.1 else 0) = m
  | 0, m, hm => by
    have hm0 : m = 0 := by simpa using hm
    subst hm0
    simp
  | d + 1, m, hm => by
    have hm2 : m / 2 < 2 ^ d := by
      rw [Nat.pow_succ'] at hm
      omega
    have ih := sum_testBit_two_pow d (m / 2) hm2
    rw [Fin.sum_univ_succ]
    have h0 : (if m.testBit (0 : Fin (d + 1)).1 = true then 2 ^ (0 : Fin (d + 1)).1 else 0) =
        m % 2 := by
      simp only [Fin.val_zero, pow_zero, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod <;> simp [hmod]
    have htail :
        (∑ r : Fin d, if m.testBit (Fin.succ r).1 = true then 2 ^ (Fin.succ r).1 else 0) =
          2 * (m / 2) := by
      have hterm :
          ∀ r : Fin d,
            (if m.testBit (Fin.succ r).1 = true then 2 ^ (Fin.succ r).1 else 0) =
              2 * (if (m / 2).testBit r.1 = true then 2 ^ r.1 else 0) := by
        intro r
        simp only [Fin.val_succ, Nat.testBit_succ]
        by_cases hb : (m / 2).testBit r.1 = true
        · simp [hb, Nat.pow_succ']
        · simp [hb]
      calc
        (∑ r : Fin d, if m.testBit (Fin.succ r).1 = true then 2 ^ (Fin.succ r).1 else 0)
            = ∑ r : Fin d, 2 * (if (m / 2).testBit r.1 = true then 2 ^ r.1 else 0) := by
              refine Finset.sum_congr rfl ?_
              intro r _
              exact hterm r
        _ = 2 * ∑ r : Fin d, (if (m / 2).testBit r.1 = true then 2 ^ r.1 else 0) := by
              rw [← Finset.mul_sum]
        _ = 2 * (m / 2) := by rw [ih]
    rw [h0, htail]
    omega

private abbrev EdgeBit (t : Nat) (h : Fin (t + 1) → Nat) := (e : Fin (t + 1)) × Fin (h e)
private abbrev PrivV (t digits : Nat) := Fin (t + 1) × Fin digits × Bool
private abbrev SelRaw (t : Nat) (d : Fin (t + 1) → Nat) (digits : Nat) :=
  (i : Fin (t + 1)) × Fin (d i) × Fin digits
private abbrev SelV (t : Nat) (d : Fin (t + 1) → Nat) (digits : Nat)
    (mass : (i : Fin (t + 1)) → Fin (d i) → Nat) :=
  { x : SelRaw t d digits // (mass x.1 x.2.1).testBit x.2.2.1 = true }
private abbrev V (t k digits : Nat) (h d : Fin (t + 1) → Nat)
    (mass : (i : Fin (t + 1)) → Fin (d i) → Nat) :=
  Fin k ⊕ EdgeBit t h ⊕ PrivV t digits ⊕ SelV t d digits mass

private abbrev pV {t k digits : Nat} {h d : Fin (t + 1) → Nat}
    {mass : (i : Fin (t + 1)) → Fin (d i) → Nat} (a : Fin k) : V t k digits h d mass :=
  Sum.inl a

private abbrev bitV {t k digits : Nat} {h d : Fin (t + 1) → Nat}
    {mass : (i : Fin (t + 1)) → Fin (d i) → Nat} (x : EdgeBit t h) : V t k digits h d mass :=
  Sum.inr (Sum.inl x)

private abbrev privV {t k digits : Nat} {h d : Fin (t + 1) → Nat}
    {mass : (i : Fin (t + 1)) → Fin (d i) → Nat} (x : PrivV t digits) : V t k digits h d mass :=
  Sum.inr (Sum.inr (Sum.inl x))

private abbrev selV {t k digits : Nat} {h d : Fin (t + 1) → Nat}
    {mass : (i : Fin (t + 1)) → Fin (d i) → Nat} (s : SelV t d digits mass) :
    V t k digits h d mass :=
  Sum.inr (Sum.inr (Sum.inr s))

private lemma pV_inj {t k digits : Nat} {h d : Fin (t + 1) → Nat}
    {mass : (i : Fin (t + 1)) → Fin (d i) → Nat} :
    Function.Injective (@pV t k digits h d mass) := by
  intro a b hab
  cases hab
  rfl

private lemma bitV_inj {t k digits : Nat} {h d : Fin (t + 1) → Nat}
    {mass : (i : Fin (t + 1)) → Fin (d i) → Nat} :
    Function.Injective (@bitV t k digits h d mass) := by
  intro a b hab
  cases hab
  rfl

private lemma privV_inj {t k digits : Nat} {h d : Fin (t + 1) → Nat}
    {mass : (i : Fin (t + 1)) → Fin (d i) → Nat} :
    Function.Injective (@privV t k digits h d mass) := by
  intro a b hab
  cases hab
  rfl

private lemma selV_inj {t k digits : Nat} {h d : Fin (t + 1) → Nat}
    {mass : (i : Fin (t + 1)) → Fin (d i) → Nat} :
    Function.Injective (@selV t k digits h d mass) := by
  intro a b hab
  cases hab
  rfl

private noncomputable def locP {t k : Nat} (home : Fin k → Fin (t + 1)) {d : Fin (t + 1) → Nat}
    (word : (i : Fin (t + 1)) → Fin (d i) → Finset (Fin k))
    (i : Fin (t + 1)) (j : Fin (d i)) : Finset (Fin k) :=
  Finset.univ.filter (fun a => home a = i ∧ a ∈ word i j)

private noncomputable def locBit {t : Nat} (par : Fin (t + 1) → Fin (t + 1))
    {h d : Fin (t + 1) → Nat}
    (code : (i : Fin (t + 1)) → Fin (d i) → (e : Fin (t + 1)) → Finset (Fin (h e)))
    (i : Fin (t + 1)) (j : Fin (d i)) : Finset (EdgeBit t h) :=
  Finset.univ.filter (fun x => (x.1 = i ∨ par x.1 = i) ∧ x.2 ∈ code i j x.1)

private noncomputable def locWeight {t k : Nat} (par : Fin (t + 1) → Fin (t + 1))
    (home : Fin k → Fin (t + 1)) {h d : Fin (t + 1) → Nat}
    (word : (i : Fin (t + 1)) → Fin (d i) → Finset (Fin k))
    (code : (i : Fin (t + 1)) → Fin (d i) → (e : Fin (t + 1)) → Finset (Fin (h e)))
    (i : Fin (t + 1)) (j : Fin (d i)) : Nat :=
  (locP home word i j).card + (locBit par code i j).card

private noncomputable def wV {t k : Nat} (digits : Nat) (par : Fin (t + 1) → Fin (t + 1))
    (home : Fin k → Fin (t + 1)) {h d : Fin (t + 1) → Nat}
    (word : (i : Fin (t + 1)) → Fin (d i) → Finset (Fin k))
    (code : (i : Fin (t + 1)) → Fin (d i) → (e : Fin (t + 1)) → Finset (Fin (h e)))
    (mass : (i : Fin (t + 1)) → Fin (d i) → Nat) :
    V t k digits h d mass → Nat
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => 2
  | Sum.inr (Sum.inr (Sum.inl _)) => 1
  | Sum.inr (Sum.inr (Sum.inr s)) => 1 + locWeight par home word code s.1.1 s.1.2.1

private lemma wV_pos {t k : Nat} (digits : Nat) (par : Fin (t + 1) → Fin (t + 1))
    (home : Fin k → Fin (t + 1)) {h d : Fin (t + 1) → Nat}
    (word : (i : Fin (t + 1)) → Fin (d i) → Finset (Fin k))
    (code : (i : Fin (t + 1)) → Fin (d i) → (e : Fin (t + 1)) → Finset (Fin (h e)))
    (mass : (i : Fin (t + 1)) → Fin (d i) → Nat)
    (v : V t k digits h d mass) : 0 < wV digits par home word code mass v := by
  rcases v with _ | _ | _ | s <;> simp [wV]

private def dirAdj {t k : Nat} (digits : Nat) (par : Fin (t + 1) → Fin (t + 1))
    (home : Fin k → Fin (t + 1)) {h d : Fin (t + 1) → Nat}
    (word : (i : Fin (t + 1)) → Fin (d i) → Finset (Fin k))
    (code : (i : Fin (t + 1)) → Fin (d i) → (e : Fin (t + 1)) → Finset (Fin (h e)))
    (mass : (i : Fin (t + 1)) → Fin (d i) → Nat)
    (u v : V t k digits h d mass) : Prop :=
  (∃ i q, u = privV (i, q, false) ∧ v = privV (i, q, true)) ∨
  (∃ s₁ s₂, s₁.1.1 = s₂.1.1 ∧ s₁ ≠ s₂ ∧ u = selV s₁ ∧ v = selV s₂) ∨
  (∃ s a, home a = s.1.1 ∧ a ∈ word s.1.1 s.1.2.1 ∧ u = selV s ∧ v = pV a) ∨
  (∃ s x, (x.1 = s.1.1 ∨ par x.1 = s.1.1) ∧ x.2 ∈ code s.1.1 s.1.2.1 x.1 ∧
    u = selV s ∧ v = bitV x) ∨
  (∃ s q, u = selV s ∧ v = privV (s.1.1, q, true) ∧ s.1.2.2 ≤ q)

private lemma dirAdj_ne {t k digits : Nat} (par : Fin (t + 1) → Fin (t + 1))
    (home : Fin k → Fin (t + 1)) {h d : Fin (t + 1) → Nat}
    (word : (i : Fin (t + 1)) → Fin (d i) → Finset (Fin k))
    (code : (i : Fin (t + 1)) → Fin (d i) → (e : Fin (t + 1)) → Finset (Fin (h e)))
    (mass : (i : Fin (t + 1)) → Fin (d i) → Nat)
    {u v : V t k digits h d mass} (huv : dirAdj digits par home word code mass u v) : u ≠ v := by
  rcases huv with ⟨i, q, rfl, rfl⟩ | ⟨s₁, s₂, _, hne, rfl, rfl⟩ |
    ⟨s, a, _, _, rfl, rfl⟩ | ⟨s, x, _, _, rfl, rfl⟩ | ⟨s, q, rfl, rfl, _⟩
  · intro heq
    have := privV_inj heq
    simp at this
  · intro heq
    exact hne (selV_inj heq)
  · intro heq
    cases heq
  · intro heq
    cases heq
  · intro heq
    cases heq

private def GV {t k : Nat} (digits : Nat) (par : Fin (t + 1) → Fin (t + 1))
    (home : Fin k → Fin (t + 1)) {h d : Fin (t + 1) → Nat}
    (word : (i : Fin (t + 1)) → Fin (d i) → Finset (Fin k))
    (code : (i : Fin (t + 1)) → Fin (d i) → (e : Fin (t + 1)) → Finset (Fin (h e)))
    (mass : (i : Fin (t + 1)) → Fin (d i) → Nat) :
    SimpleGraph (V t k digits h d mass) where
  Adj u v := dirAdj digits par home word code mass u v ∨ dirAdj digits par home word code mass v u
  symm := ⟨fun _ _ huv => by
    rcases huv with h1 | h1
    · exact Or.inr h1
    · exact Or.inl h1⟩
  loopless := ⟨fun u hu => by
    rcases hu with h1 | h1
    · exact dirAdj_ne par home word code mass h1 rfl
    · exact dirAdj_ne par home word code mass h1 rfl⟩

private def inSubtree {t : Nat} (par : Fin (t + 1) → Fin (t + 1))
    (i e : Fin (t + 1)) : Prop :=
  ∃ m : Nat, (par^[m]) i = e

private lemma inSubtree_par_iff {t : Nat} (par : Fin (t + 1) → Fin (t + 1))
    (f e : Fin (t + 1)) (hfe : f ≠ e) :
    inSubtree par f e ↔ inSubtree par (par f) e := by
  constructor
  · rintro ⟨m, hm⟩
    cases m with
    | zero => exact False.elim (hfe hm)
    | succ m' =>
      refine ⟨m', ?_⟩
      simpa [Function.iterate_succ_apply] using hm
  · rintro ⟨m, hm⟩
    refine ⟨m + 1, ?_⟩
    simpa [Function.iterate_succ_apply] using hm

private noncomputable def shoreV {t k : Nat} (digits : Nat) (par : Fin (t + 1) → Fin (t + 1))
    (home : Fin k → Fin (t + 1)) (h d : Fin (t + 1) → Nat)
    (mass : (i : Fin (t + 1)) → Fin (d i) → Nat) (e : Fin (t + 1)) :
    Finset (V t k digits h d mass) :=
  Finset.univ.filter (fun v =>
    match v with
    | Sum.inl a => inSubtree par (home a) e
    | Sum.inr (Sum.inl x) => x.1 ≠ e ∧ inSubtree par x.1 e
    | Sum.inr (Sum.inr (Sum.inl x)) => inSubtree par x.1 e
    | Sum.inr (Sum.inr (Sum.inr s)) => inSubtree par s.1.1 e)

private lemma mem_shoreV_pV {t k digits : Nat} (par : Fin (t + 1) → Fin (t + 1))
    (home : Fin k → Fin (t + 1)) (h d : Fin (t + 1) → Nat)
    (mass : (i : Fin (t + 1)) → Fin (d i) → Nat) (e : Fin (t + 1)) (a : Fin k) :
    pV a ∈ shoreV digits par home h d mass e ↔ inSubtree par (home a) e := by
  simp [shoreV, pV]

private lemma shoreV_adj {t k digits : Nat} (par : Fin (t + 1) → Fin (t + 1))
    (home : Fin k → Fin (t + 1)) {h d : Fin (t + 1) → Nat}
    (word : (i : Fin (t + 1)) → Fin (d i) → Finset (Fin k))
    (code : (i : Fin (t + 1)) → Fin (d i) → (e : Fin (t + 1)) → Finset (Fin (h e)))
    (mass : (i : Fin (t + 1)) → Fin (d i) → Nat) (e : Fin (t + 1)) :
    ∀ u v : V t k digits h d mass,
      (GV digits par home word code mass).Adj u v →
      (∀ z : Fin (h e), u ≠ bitV ⟨e, z⟩) →
      (∀ z : Fin (h e), v ≠ bitV ⟨e, z⟩) →
      (u ∈ shoreV digits par home h d mass e ↔ v ∈ shoreV digits par home h d mass e) := by
  have hdir : ∀ u v : V t k digits h d mass,
      dirAdj digits par home word code mass u v →
      (∀ z : Fin (h e), u ≠ bitV ⟨e, z⟩) →
      (∀ z : Fin (h e), v ≠ bitV ⟨e, z⟩) →
      (u ∈ shoreV digits par home h d mass e ↔ v ∈ shoreV digits par home h d mass e) := by
    intro u v huv hu hv
    rcases huv with ⟨i, q, rfl, rfl⟩ | ⟨s₁, s₂, heq, _, rfl, rfl⟩ |
      ⟨s, a, ha, _, rfl, rfl⟩ | ⟨s, x, hx, _, rfl, rfl⟩ | ⟨s, q, rfl, rfl, _⟩
    · simp [shoreV, privV]
    · simp [shoreV, selV, heq]
    · simp [shoreV, selV, pV, ha]
    · have hne : x.1 ≠ e := by
        intro hxe
        apply hv (cast (congrArg Fin (congrArg h hxe)) x.2)
        cases x with
        | mk xf xz =>
          dsimp at hxe
          subst hxe
          rfl
      simp only [shoreV, Finset.mem_filter, Finset.mem_univ, true_and, selV, bitV, hne,
        ne_eq, not_false_eq_true]
      rcases hx with hxf | hxf
      · rw [hxf]
      · rw [← hxf]
        exact (inSubtree_par_iff par x.1 e hne).symm
    · simp [shoreV, selV, privV]
  intro u v huv hu hv
  rcases huv with h1 | h1
  · exact hdir u v h1 hu hv
  · exact (hdir v u h1 hv hu).symm

private noncomputable def Cp {t k digits : Nat} (home : Fin k → Fin (t + 1))
    {h d : Fin (t + 1) → Nat} {mass : (i : Fin (t + 1)) → Fin (d i) → Nat}
    (C : Finset (V t k digits h d mass)) (i : Fin (t + 1)) : Finset (Fin k) :=
  Finset.univ.filter (fun a => home a = i ∧ pV a ∈ C)

private noncomputable def Cbit {t k digits : Nat} (par : Fin (t + 1) → Fin (t + 1))
    {h d : Fin (t + 1) → Nat} {mass : (i : Fin (t + 1)) → Fin (d i) → Nat}
    (C : Finset (V t k digits h d mass)) (i : Fin (t + 1)) : Finset (EdgeBit t h) :=
  Finset.univ.filter (fun x => (x.1 = i ∨ par x.1 = i) ∧ bitV x ∈ C)

private noncomputable def Cpriv {t k digits : Nat}
    {h d : Fin (t + 1) → Nat} {mass : (i : Fin (t + 1)) → Fin (d i) → Nat}
    (C : Finset (V t k digits h d mass)) (i : Fin (t + 1)) : Nat :=
  ∑ q : Fin digits,
    ((if privV (i, q, false) ∈ C then 1 else 0) + (if privV (i, q, true) ∈ C then 1 else 0))

private noncomputable def Csel {t k digits : Nat} (par : Fin (t + 1) → Fin (t + 1))
    (home : Fin k → Fin (t + 1)) {h d : Fin (t + 1) → Nat}
    (word : (i : Fin (t + 1)) → Fin (d i) → Finset (Fin k))
    (code : (i : Fin (t + 1)) → Fin (d i) → (e : Fin (t + 1)) → Finset (Fin (h e)))
    (mass : (i : Fin (t + 1)) → Fin (d i) → Nat)
    (C : Finset (V t k digits h d mass)) (i : Fin (t + 1)) : Nat :=
  ∑ s : SelV t d digits mass,
    if s.1.1 = i ∧ selV s ∈ C then wV digits par home word code mass (selV s) else 0

private noncomputable def Wsel {t k : Nat} (digits : Nat) (par : Fin (t + 1) → Fin (t + 1))
    (home : Fin k → Fin (t + 1)) {h d : Fin (t + 1) → Nat}
    (word : (i : Fin (t + 1)) → Fin (d i) → Finset (Fin k))
    (code : (i : Fin (t + 1)) → Fin (d i) → (e : Fin (t + 1)) → Finset (Fin (h e)))
    (mass : (i : Fin (t + 1)) → Fin (d i) → Nat)
    (i : Fin (t + 1)) : Nat :=
  ∑ s : SelV t d digits mass, if s.1.1 = i then wV digits par home word code mass (selV s) else 0

private noncomputable def nodeCost {t k digits : Nat} (par : Fin (t + 1) → Fin (t + 1))
    (home : Fin k → Fin (t + 1)) {h d : Fin (t + 1) → Nat}
    (word : (i : Fin (t + 1)) → Fin (d i) → Finset (Fin k))
    (code : (i : Fin (t + 1)) → Fin (d i) → (e : Fin (t + 1)) → Finset (Fin (h e)))
    (mass : (i : Fin (t + 1)) → Fin (d i) → Nat)
    (C : Finset (V t k digits h d mass)) (i : Fin (t + 1)) : Nat :=
  (Cp home C i).card + (Cbit par C i).card + Cpriv C i + Csel par home word code mass C i

private lemma sum_wV_eq_sum_nodeCost {t k digits : Nat}
    (par : Fin (t + 1) → Fin (t + 1)) (hpar_lt : ∀ i, i ≠ 0 → par i < i)
    (home : Fin k → Fin (t + 1)) {h d : Fin (t + 1) → Nat} (hh0 : h 0 = 0)
    (word : (i : Fin (t + 1)) → Fin (d i) → Finset (Fin k))
    (code : (i : Fin (t + 1)) → Fin (d i) → (e : Fin (t + 1)) → Finset (Fin (h e)))
    (mass : (i : Fin (t + 1)) → Fin (d i) → Nat)
    (C : Finset (V t k digits h d mass)) :
    C.sum (wV digits par home word code mass) =
      ∑ i : Fin (t + 1), nodeCost par home word code mass C i := by
  have hsumC :
      C.sum (wV digits par home word code mass) =
        ∑ v : V t k digits h d mass, if v ∈ C then wV digits par home word code mass v else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext v
    simp
  rw [hsumC]
  simp only [Fintype.sum_sum_type]
  have h1 :
      (∑ a : Fin k, if (Sum.inl a : V t k digits h d mass) ∈ C then
        wV digits par home word code mass (Sum.inl a) else 0) =
        ∑ i : Fin (t + 1), (Cp home C i).card := by
    have ha : ∀ a : Fin k,
        (if (Sum.inl a : V t k digits h d mass) ∈ C then 1 else 0) =
          ∑ i : Fin (t + 1), if home a = i ∧ pV a ∈ C then 1 else 0 := by
      intro a
      by_cases hmem : pV a ∈ C
      · have hp : (Sum.inl a : V t k digits h d mass) ∈ C := hmem
        have h1 : (if (Sum.inl a : V t k digits h d mass) ∈ C then 1 else 0) = 1 := by simp [hp]
        have hs : (∑ i : Fin (t + 1), if home a = i ∧ pV a ∈ C then 1 else 0) =
            ∑ i : Fin (t + 1), if home a = i then 1 else 0 := by
          refine Finset.sum_congr rfl ?_
          intro i _
          simp [hp]
        rw [h1, hs, Finset.sum_ite_eq]
        simp
      · have hp : (Sum.inl a : V t k digits h d mass) ∉ C := hmem
        simp [hp]
    calc
      (∑ a : Fin k, if (Sum.inl a : V t k digits h d mass) ∈ C then
        wV digits par home word code mass (Sum.inl a) else 0)
          = ∑ a : Fin k, ∑ i : Fin (t + 1), if home a = i ∧ pV a ∈ C then 1 else 0 := by
            refine Finset.sum_congr rfl ?_
            intro a _
            simpa [wV] using ha a
      _ = ∑ i : Fin (t + 1), ∑ a : Fin k, if home a = i ∧ pV a ∈ C then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ i : Fin (t + 1), (Cp home C i).card := by
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [Cp, Finset.card_filter]
  have h2 :
      (∑ x : EdgeBit t h, if (Sum.inr (Sum.inl x) : V t k digits h d mass) ∈ C then
        wV digits par home word code mass (Sum.inr (Sum.inl x)) else 0) =
        ∑ i : Fin (t + 1), (Cbit par C i).card := by
    have hx : ∀ x : EdgeBit t h,
        (if (Sum.inr (Sum.inl x) : V t k digits h d mass) ∈ C then 2 else 0) =
          ∑ i : Fin (t + 1), if (x.1 = i ∨ par x.1 = i) ∧ bitV x ∈ C then 1 else 0 := by
      intro x
      have hx0 : x.1 ≠ 0 := by
        intro hz
        have hlt := x.2.isLt
        have hhz : h x.1 = 0 := by rw [hz, hh0]
        omega
      have hne : par x.1 ≠ x.1 := ne_of_lt (hpar_lt x.1 hx0)
      by_cases hmem : bitV x ∈ C
      · have hs :
            (∑ i : Fin (t + 1), if (x.1 = i ∨ par x.1 = i) ∧ bitV x ∈ C then 1 else 0) =
              ∑ i : Fin (t + 1), ((if i = x.1 then 1 else 0) + (if i = par x.1 then 1 else 0)) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          by_cases hxi : i = x.1
          · subst hxi
            simp [hmem, hne.symm]
          · by_cases hpi : i = par x.1
            · subst hpi
              simp [hmem, hxi]
            · simp [hmem, hxi, hpi, Ne.symm hxi, Ne.symm hpi]
        have hbit : (Sum.inr (Sum.inl x) : V t k digits h d mass) ∈ C := hmem
        have h2b : (if (Sum.inr (Sum.inl x) : V t k digits h d mass) ∈ C then 2 else 0) = 2 := by
          simp [hbit]
        rw [h2b, hs, Finset.sum_add_distrib]
        simp
      · have hbit : (Sum.inr (Sum.inl x) : V t k digits h d mass) ∉ C := hmem
        simp [hbit]
    calc
      (∑ x : EdgeBit t h, if (Sum.inr (Sum.inl x) : V t k digits h d mass) ∈ C then
        wV digits par home word code mass (Sum.inr (Sum.inl x)) else 0)
          = ∑ x : EdgeBit t h, ∑ i : Fin (t + 1),
              if (x.1 = i ∨ par x.1 = i) ∧ bitV x ∈ C then 1 else 0 := by
            refine Finset.sum_congr rfl ?_
            intro x _
            simpa [wV] using hx x
      _ = ∑ i : Fin (t + 1), ∑ x : EdgeBit t h,
            if (x.1 = i ∨ par x.1 = i) ∧ bitV x ∈ C then 1 else 0 := Finset.sum_comm
      _ = ∑ i : Fin (t + 1), (Cbit par C i).card := by
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [Cbit, Finset.card_filter]
  have h3 :
      (∑ x : PrivV t digits, if (Sum.inr (Sum.inr (Sum.inl x)) : V t k digits h d mass) ∈ C then
        wV digits par home word code mass (Sum.inr (Sum.inr (Sum.inl x))) else 0) =
        ∑ i : Fin (t + 1), Cpriv C i := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Fintype.sum_prod_type, Cpriv]
    refine Finset.sum_congr rfl ?_
    intro q _
    rw [Fintype.sum_bool, add_comm]
    rfl
  have h4 :
      (∑ s : SelV t d digits mass,
        if (Sum.inr (Sum.inr (Sum.inr s)) : V t k digits h d mass) ∈ C then
          wV digits par home word code mass (Sum.inr (Sum.inr (Sum.inr s))) else 0) =
        ∑ i : Fin (t + 1), Csel par home word code mass C i := by
    calc
      (∑ s : SelV t d digits mass,
        if (Sum.inr (Sum.inr (Sum.inr s)) : V t k digits h d mass) ∈ C then
          wV digits par home word code mass (Sum.inr (Sum.inr (Sum.inr s))) else 0)
          = ∑ s : SelV t d digits mass, ∑ i : Fin (t + 1),
              if s.1.1 = i ∧ selV s ∈ C then wV digits par home word code mass (selV s) else 0 := by
            refine Finset.sum_congr rfl ?_
            intro s _
            by_cases hmem : selV s ∈ C
            · have hs : (Sum.inr (Sum.inr (Sum.inr s)) : V t k digits h d mass) ∈ C := hmem
              simp [hs]
            · have hs : (Sum.inr (Sum.inr (Sum.inr s)) : V t k digits h d mass) ∉ C := hmem
              simp [hs]
      _ = ∑ i : Fin (t + 1), Csel par home word code mass C i := by
            rw [Finset.sum_comm]
            rfl
  rw [h1, h2, h3, h4]
  simp only [nodeCost, Finset.sum_add_distrib]
  ac_rfl

private def coverV {t k digits : Nat} (par : Fin (t + 1) → Fin (t + 1))
    (home : Fin k → Fin (t + 1)) {h d : Fin (t + 1) → Nat}
    (word : (i : Fin (t + 1)) → Fin (d i) → Finset (Fin k))
    (code : (i : Fin (t + 1)) → Fin (d i) → (e : Fin (t + 1)) → Finset (Fin (h e)))
    (mass : (i : Fin (t + 1)) → Fin (d i) → Nat)
    (C : Finset (V t k digits h d mass)) : Prop :=
  ∀ u v, (GV digits par home word code mass).Adj u v → u ∈ C ∨ v ∈ C

private lemma Cpriv_ge {t k digits : Nat} (par : Fin (t + 1) → Fin (t + 1))
    (home : Fin k → Fin (t + 1)) {h d : Fin (t + 1) → Nat}
    (word : (i : Fin (t + 1)) → Fin (d i) → Finset (Fin k))
    (code : (i : Fin (t + 1)) → Fin (d i) → (e : Fin (t + 1)) → Finset (Fin (h e)))
    (mass : (i : Fin (t + 1)) → Fin (d i) → Nat)
    (C : Finset (V t k digits h d mass)) (hC : coverV par home word code mass C)
    (i : Fin (t + 1)) :
    digits ≤ Cpriv C i ∧
    (Cpriv C i = digits ↔ ∀ q : Fin digits, privV (i, q, false) ∈ C ↔ privV (i, q, true) ∉ C) := by
  have hq : ∀ q : Fin digits,
      1 ≤ (if privV (i, q, false) ∈ C then 1 else 0) +
        (if privV (i, q, true) ∈ C then 1 else 0) := by
    intro q
    have hadj : (GV digits par home word code mass).Adj (privV (i, q, false)) (privV (i, q, true)) :=
      Or.inl (Or.inl ⟨i, q, rfl, rfl⟩)
    rcases hC _ _ hadj with h0 | h1
    · simp [h0]
    · simp [h1]
  have hsum : digits ≤ Cpriv C i := by
    calc
      digits = ∑ _q : Fin digits, 1 := by simp
      _ ≤ Cpriv C i := Finset.sum_le_sum (fun q _ => hq q)
  refine ⟨hsum, ?_⟩
  constructor
  · intro heq q
    have h1 :
        (if privV (i, q, false) ∈ C then 1 else 0) +
          (if privV (i, q, true) ∈ C then 1 else 0) ≤ 1 := by
      have hge := hq q
      have hle :
          (if privV (i, q, false) ∈ C then 1 else 0) +
            (if privV (i, q, true) ∈ C then 1 else 0) ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤
            (if privV (i, q, false) ∈ C then 1 else 0) +
              (if privV (i, q, true) ∈ C then 1 else 0) := by omega
        have hs : digits + 1 ≤ Cpriv C i := by
          calc
            digits + 1 = (∑ _r ∈ Finset.univ.erase q, 1) + 2 := by
              have hmem : q ∈ (Finset.univ : Finset (Fin digits)) := Finset.mem_univ q
              have hc := Finset.card_erase_add_one hmem
              simp only [Finset.card_univ, Fintype.card_fin] at hc
              simp only [Finset.sum_const, smul_eq_mul, mul_one]
              omega
            _ ≤ (∑ r ∈ Finset.univ.erase q,
                  ((if privV (i, r, false) ∈ C then 1 else 0) +
                   (if privV (i, r, true) ∈ C then 1 else 0))) +
                ((if privV (i, q, false) ∈ C then 1 else 0) +
                 (if privV (i, q, true) ∈ C then 1 else 0)) := by
              exact Nat.add_le_add (Finset.sum_le_sum (fun r _ => hq r)) h2
            _ = Cpriv C i := by
              rw [add_comm]
              exact Finset.add_sum_erase Finset.univ
                (fun r => (if privV (i, r, false) ∈ C then 1 else 0) +
                  (if privV (i, r, true) ∈ C then 1 else 0))
                (Finset.mem_univ q)
        omega
      exact hle
    have hge := hq q
    by_cases hf : privV (i, q, false) ∈ C <;> by_cases ht : privV (i, q, true) ∈ C <;>
      simp [hf, ht] at hge h1 ⊢
  · intro hiff
    have hs : Cpriv C i = ∑ _q : Fin digits, 1 := by
      refine Finset.sum_congr rfl ?_
      intro q _
      by_cases ht : privV (i, q, true) ∈ C
      · have hf : privV (i, q, false) ∉ C := by
          intro hfm
          exact (hiff q).mp hfm ht
        simp [hf, ht]
      · have hf : privV (i, q, false) ∈ C := (hiff q).mpr ht
        simp [hf, ht]
    rw [hs]
    simp

private noncomputable def Omit {t k digits : Nat}
    {h d : Fin (t + 1) → Nat} {mass : (i : Fin (t + 1)) → Fin (d i) → Nat}
    (C : Finset (V t k digits h d mass)) (i : Fin (t + 1)) :
    Finset (SelV t d digits mass) :=
  Finset.univ.filter (fun s => s.1.1 = i ∧ selV s ∉ C)

private lemma Omit_card_le_one {t k digits : Nat} (par : Fin (t + 1) → Fin (t + 1))
    (home : Fin k → Fin (t + 1)) {h d : Fin (t + 1) → Nat}
    (word : (i : Fin (t + 1)) → Fin (d i) → Finset (Fin k))
    (code : (i : Fin (t + 1)) → Fin (d i) → (e : Fin (t + 1)) → Finset (Fin (h e)))
    (mass : (i : Fin (t + 1)) → Fin (d i) → Nat)
    (C : Finset (V t k digits h d mass)) (hC : coverV par home word code mass C)
    (i : Fin (t + 1)) : (Omit C i).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro s₁ hs₁ s₂ hs₂
  rw [Omit, Finset.mem_filter] at hs₁ hs₂
  by_contra hne
  have hadj : (GV digits par home word code mass).Adj (selV s₁) (selV s₂) :=
    Or.inl (Or.inr (Or.inl ⟨s₁, s₂, hs₁.2.1.trans hs₂.2.1.symm, hne, rfl, rfl⟩))
  rcases hC _ _ hadj with h1 | h2
  · exact hs₁.2.2 h1
  · exact hs₂.2.2 h2

private lemma Csel_eq_Wsel_of_empty {t k digits : Nat} (par : Fin (t + 1) → Fin (t + 1))
    (home : Fin k → Fin (t + 1)) {h d : Fin (t + 1) → Nat}
    (word : (i : Fin (t + 1)) → Fin (d i) → Finset (Fin k))
    (code : (i : Fin (t + 1)) → Fin (d i) → (e : Fin (t + 1)) → Finset (Fin (h e)))
    (mass : (i : Fin (t + 1)) → Fin (d i) → Nat)
    (C : Finset (V t k digits h d mass)) (i : Fin (t + 1))
    (hO : Omit C i = ∅) :
    Csel par home word code mass C i = Wsel digits par home word code mass i := by
  refine Finset.sum_congr rfl ?_
  intro s _
  by_cases hi : s.1.1 = i
  · have hmem : selV s ∈ C := by
      by_contra hnm
      have hs : s ∈ Omit C i := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hi, hnm⟩
      rw [hO] at hs
      exact Finset.notMem_empty s hs
    simp [hi, hmem]
  · simp [hi]

private lemma Csel_add_eq_Wsel {t k digits : Nat} (par : Fin (t + 1) → Fin (t + 1))
    (home : Fin k → Fin (t + 1)) {h d : Fin (t + 1) → Nat}
    (word : (i : Fin (t + 1)) → Fin (d i) → Finset (Fin k))
    (code : (i : Fin (t + 1)) → Fin (d i) → (e : Fin (t + 1)) → Finset (Fin (h e)))
    (mass : (i : Fin (t + 1)) → Fin (d i) → Nat)
    (C : Finset (V t k digits h d mass)) (hC : coverV par home word code mass C)
    (i : Fin (t + 1)) (s : SelV t d digits mass) (hs : s ∈ Omit C i) :
    Omit C i = {s} ∧
    Csel par home word code mass C i + wV digits par home word code mass (selV s) =
      Wsel digits par home word code mass i := by
  have hle := Omit_card_le_one par home word code mass C hC i
  have heq : Omit C i = {s} := by
    ext s'
    simp only [Finset.mem_singleton]
    constructor
    · intro hs'
      exact Finset.card_le_one.mp hle s' hs' s hs
    · intro hss
      subst hss
      exact hs
  refine ⟨heq, ?_⟩
  have hsi : s.1.1 = i := (Finset.mem_filter.mp hs).2.1
  have hsC : selV s ∉ C := (Finset.mem_filter.mp hs).2.2
  have h1 :
      Csel par home word code mass C i +
        (∑ s' : SelV t d digits mass,
          if s' = s then wV digits par home word code mass (selV s') else 0) =
        Wsel digits par home word code mass i := by
    rw [Csel, Wsel, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro s' _
    by_cases hss : s' = s
    · subst hss
      simp [hsi, hsC]
    · by_cases hi : s'.1.1 = i
      · have hmem : selV s' ∈ C := by
          by_contra hnm
          have hs' : s' ∈ Omit C i := Finset.mem_filter.mpr ⟨Finset.mem_univ s', hi, hnm⟩
          rw [heq, Finset.mem_singleton] at hs'
          exact hss hs'
        simp [hss, hi, hmem]
      · simp [hss, hi]
  simpa using h1

private lemma nodeCost_ge {t k digits : Nat} (par : Fin (t + 1) → Fin (t + 1))
    (home : Fin k → Fin (t + 1)) {h d : Fin (t + 1) → Nat}
    (word : (i : Fin (t + 1)) → Fin (d i) → Finset (Fin k))
    (code : (i : Fin (t + 1)) → Fin (d i) → (e : Fin (t + 1)) → Finset (Fin (h e)))
    (mass : (i : Fin (t + 1)) → Fin (d i) → Nat)
    (C : Finset (V t k digits h d mass)) (hC : coverV par home word code mass C)
    (hdig : 0 < digits) (i : Fin (t + 1)) :
    Wsel digits par home word code mass i + digits - 1 ≤ nodeCost par home word code mass C i ∧
    (nodeCost par home word code mass C i = Wsel digits par home word code mass i + digits - 1 ↔
      ∃ s : SelV t d digits mass, s.1.1 = i ∧ Omit C i = {s} ∧
        Cp home C i = locP home word s.1.1 s.1.2.1 ∧
        Cbit par C i = locBit par code s.1.1 s.1.2.1 ∧
        (∀ q : Fin digits, privV (i, q, false) ∈ C ↔ privV (i, q, true) ∉ C) ∧
        (∀ q : Fin digits, s.1.2.2 ≤ q → privV (i, q, true) ∈ C)) := by
  have hpriv := Cpriv_ge par home word code mass C hC i
  by_cases hne : (Omit C i).Nonempty
  · obtain ⟨s, hs⟩ := hne
    have hsi : s.1.1 = i := (Finset.mem_filter.mp hs).2.1
    have hsC : selV s ∉ C := (Finset.mem_filter.mp hs).2.2
    obtain ⟨hOmit, hsel⟩ := Csel_add_eq_Wsel par home word code mass C hC i s hs
    have hsubP : locP home word s.1.1 s.1.2.1 ⊆ Cp home C i := by
      intro a ha
      rw [locP, Finset.mem_filter] at ha
      rw [Cp, Finset.mem_filter]
      refine ⟨Finset.mem_univ a, ha.2.1.trans hsi, ?_⟩
      have hadj : (GV digits par home word code mass).Adj (selV s) (pV a) :=
        Or.inl (Or.inr (Or.inr (Or.inl ⟨s, a, ha.2.1, ha.2.2, rfl, rfl⟩)))
      rcases hC _ _ hadj with h1 | h2
      · exact False.elim (hsC h1)
      · exact h2
    have hsubB : locBit par code s.1.1 s.1.2.1 ⊆ Cbit par C i := by
      intro x hx
      rw [locBit, Finset.mem_filter] at hx
      rw [Cbit, Finset.mem_filter]
      refine ⟨Finset.mem_univ x, by rw [← hsi]; exact hx.2.1, ?_⟩
      have hadj : (GV digits par home word code mass).Adj (selV s) (bitV x) :=
        Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, x, hx.2.1, hx.2.2, rfl, rfl⟩))))
      rcases hC _ _ hadj with h1 | h2
      · exact False.elim (hsC h1)
      · exact h2
    have hcardP : (locP home word s.1.1 s.1.2.1).card ≤ (Cp home C i).card :=
      Finset.card_le_card hsubP
    have hcardB : (locBit par code s.1.1 s.1.2.1).card ≤ (Cbit par C i).card :=
      Finset.card_le_card hsubB
    have hprivS : ∀ q : Fin digits, s.1.2.2 ≤ q → privV (i, q, true) ∈ C := by
      intro q hq
      have hadj : (GV digits par home word code mass).Adj (selV s) (privV (i, q, true)) :=
        Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨s, q, rfl, by rw [hsi], hq⟩))))
      rcases hC _ _ hadj with h1 | h2
      · exact False.elim (hsC h1)
      · exact h2
    have hwS :
        wV digits par home word code mass (selV s) =
          1 + ((locP home word s.1.1 s.1.2.1).card + (locBit par code s.1.1 s.1.2.1).card) := by
      dsimp [wV, selV, locWeight]
    have hge :
        Wsel digits par home word code mass i + digits - 1 ≤ nodeCost par home word code mass C i := by
      rw [nodeCost]
      have hpriv1 := hpriv.1
      omega
    refine ⟨hge, ?_⟩
    constructor
    · intro heq
      have hpriv1 := hpriv.1
      have hcP : (Cp home C i).card = (locP home word s.1.1 s.1.2.1).card := by
        rw [nodeCost] at heq
        omega
      have hcB : (Cbit par C i).card = (locBit par code s.1.1 s.1.2.1).card := by
        rw [nodeCost] at heq
        omega
      have hcPriv : Cpriv C i = digits := by
        rw [nodeCost] at heq
        omega
      refine ⟨s, hsi, hOmit, ?_, ?_, hpriv.2.mp hcPriv, hprivS⟩
      · exact (Finset.eq_of_subset_of_card_le hsubP (le_of_eq hcP)).symm
      · exact (Finset.eq_of_subset_of_card_le hsubB (le_of_eq hcB)).symm
    · rintro ⟨s', hs'i, hOmit', hP', hB', hpriv', _⟩
      have hs_eq : s' = s := by
        have hmem : s ∈ ({s'} : Finset (SelV t d digits mass)) := by
          rw [← hOmit', hOmit]
          exact Finset.mem_singleton_self s
        exact (Finset.mem_singleton.mp hmem).symm
      subst hs_eq
      have hcPriv : Cpriv C i = digits := hpriv.2.mpr hpriv'
      rw [nodeCost, hP', hB', hcPriv]
      omega
  · have hOmit : Omit C i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hsel := Csel_eq_Wsel_of_empty par home word code mass C i hOmit
    have hge :
        Wsel digits par home word code mass i + digits ≤ nodeCost par home word code mass C i := by
      rw [nodeCost, hsel]
      have hpriv1 := hpriv.1
      omega
    refine ⟨by omega, ?_⟩
    constructor
    · intro heq
      omega
    · rintro ⟨s, hsi, hOmit', _⟩
      exfalso
      rw [hOmit] at hOmit'
      exact Finset.singleton_ne_empty s hOmit'.symm

private abbrev LocalChoice {t k : Nat} (digits : Nat) (par : Fin (t + 1) → Fin (t + 1))
    (home : Fin k → Fin (t + 1)) {h d : Fin (t + 1) → Nat}
    (word : (i : Fin (t + 1)) → Fin (d i) → Finset (Fin k))
    (code : (i : Fin (t + 1)) → Fin (d i) → (e : Fin (t + 1)) → Finset (Fin (h e)))
    (mass : (i : Fin (t + 1)) → Fin (d i) → Nat)
    (X : Finset (Fin k)) (st : (e : Fin (t + 1)) → Finset (Fin (h e)))
    (i : Fin (t + 1)) :=
  { pair : SelV t d digits mass × (Fin digits → Bool) //
    pair.1.1.1 = i ∧
    (∀ a, home a = i → (a ∈ X ↔ a ∈ word pair.1.1.1 pair.1.1.2.1)) ∧
    (∀ e, e = i ∨ par e = i → st e = code pair.1.1.1 pair.1.1.2.1 e) ∧
    (∀ q : Fin digits, pair.1.1.2.2 ≤ q → pair.2 q = true) }

private lemma card_tail_true_bool (digits : Nat) (r : Fin digits) :
    Fintype.card { f : Fin digits → Bool // ∀ q : Fin digits, r ≤ q → f q = true } = 2 ^ r.1 := by
  let e : { f : Fin digits → Bool // ∀ q : Fin digits, r ≤ q → f q = true } ≃
      (Fin r.1 → Bool) :=
    { toFun := fun f q => f.1 ⟨q.1, lt_trans q.2 r.2⟩
      invFun := fun g =>
        ⟨fun q => if hq : q.1 < r.1 then g ⟨q.1, hq⟩ else true, by
          intro q hq
          have hnot : ¬ q.1 < r.1 := not_lt_of_ge hq
          simp [hnot]⟩
      left_inv := by
        intro f
        ext q
        by_cases hq : q.1 < r.1
        · simp [hq]
        · have hge : r ≤ q := not_lt.mp hq
          simp [hq, f.2 q hge]
      right_inv := by
        intro g
        ext q
        simp [q.2] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private lemma card_LocalChoice {t k digits : Nat} (par : Fin (t + 1) → Fin (t + 1))
    (home : Fin k → Fin (t + 1)) {h d : Fin (t + 1) → Nat}
    (word : (i : Fin (t + 1)) → Fin (d i) → Finset (Fin k))
    (code : (i : Fin (t + 1)) → Fin (d i) → (e : Fin (t + 1)) → Finset (Fin (h e)))
    (mass : (i : Fin (t + 1)) → Fin (d i) → Nat)
    (hmass : ∀ i j, mass i j < 2 ^ digits)
    (X : Finset (Fin k)) (st : (e : Fin (t + 1)) → Finset (Fin (h e)))
    (i : Fin (t + 1)) :
    Fintype.card (LocalChoice digits par home word code mass X st i) =
      ∑ j : Fin (d i),
        if (∀ a, home a = i → (a ∈ X ↔ a ∈ word i j)) ∧
           (∀ e, e = i ∨ par e = i → st e = code i j e)
        then mass i j else 0 := by
  let matchPred (j : Fin (d i)) : Prop :=
    (∀ a, home a = i → (a ∈ X ↔ a ∈ word i j)) ∧
    (∀ e, e = i ∨ par e = i → st e = code i j e)
  let matchSel (s : SelV t d digits mass) : Prop :=
    s.1.1 = i ∧
    (∀ a, home a = i → (a ∈ X ↔ a ∈ word s.1.1 s.1.2.1)) ∧
    (∀ e, e = i ∨ par e = i → st e = code s.1.1 s.1.2.1 e)
  let e1 : LocalChoice digits par home word code mass X st i ≃
      (s : { s : SelV t d digits mass // matchSel s }) ×
        { f : Fin digits → Bool // ∀ q : Fin digits, s.1.1.2.2 ≤ q → f q = true } :=
    { toFun := fun x =>
        ⟨⟨x.1.1, x.2.1, x.2.2.1, x.2.2.2.1⟩, ⟨x.1.2, x.2.2.2.2⟩⟩
      invFun := fun y =>
        ⟨⟨y.1.1, y.2.1⟩, y.1.2.1, y.1.2.2.1, y.1.2.2.2, y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e2 : { s : SelV t d digits mass // matchSel s } ≃
      { p : Fin (d i) × Fin digits // matchPred p.1 ∧ (mass i p.1).testBit p.2.1 = true } :=
    { toFun := fun s =>
        ⟨⟨cast (congrArg Fin (congrArg d s.2.1)) s.1.1.2.1, s.1.1.2.2⟩, by
          rcases s with ⟨⟨⟨ii, j, r⟩, hbit⟩, hii, hm1, hm2⟩
          dsimp at hii
          subst hii
          exact ⟨⟨hm1, hm2⟩, hbit⟩⟩
      invFun := fun p =>
        ⟨⟨⟨i, p.1.1, p.1.2⟩, p.2.2⟩, rfl, p.2.1.1, p.2.1.2⟩
      left_inv := by
        rintro ⟨⟨⟨ii, j, r⟩, hbit⟩, hii, hm1, hm2⟩
        dsimp at hii
        subst hii
        rfl
      right_inv := fun _ => rfl }
  have hc1 := Fintype.card_congr e1
  rw [Fintype.card_sigma] at hc1
  have hinner :
      (∑ s : { s : SelV t d digits mass // matchSel s },
        Fintype.card { f : Fin digits → Bool // ∀ q : Fin digits, s.1.1.2.2 ≤ q → f q = true }) =
        ∑ s : { s : SelV t d digits mass // matchSel s }, 2 ^ s.1.1.2.2.1 := by
    refine Finset.sum_congr rfl ?_
    intro s _
    exact card_tail_true_bool digits s.1.1.2.2
  rw [hinner] at hc1
  have hc2 :
      (∑ s : { s : SelV t d digits mass // matchSel s }, 2 ^ s.1.1.2.2.1) =
        ∑ p : { p : Fin (d i) × Fin digits //
          matchPred p.1 ∧ (mass i p.1).testBit p.2.1 = true }, 2 ^ p.1.2.1 := by
    refine Fintype.sum_equiv e2 _ _ ?_
    rintro ⟨⟨⟨ii, j, r⟩, hbit⟩, hii, hm1, hm2⟩
    dsimp at hii
    subst hii
    rfl
  rw [hc2] at hc1
  rw [hc1]
  have hcomp :
      (∑ p : Fin (d i) × Fin digits,
        if matchPred p.1 ∧ (mass i p.1).testBit p.2.1 = true then 2 ^ p.2.1 else 0) =
        ∑ j : Fin (d i), if matchPred j then mass i j else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl ?_
    intro j _
    by_cases hm : matchPred j
    · simp only [hm, true_and, ite_true]
      exact sum_testBit_two_pow digits (mass i j) (hmass i j)
    · simp [hm]
  rw [← hcomp]
  have hsub1 :
      (∑ p : { p : Fin (d i) × Fin digits //
          matchPred p.1 ∧ (mass i p.1).testBit p.2.1 = true },
        if matchPred p.1.1 ∧ (mass i p.1.1).testBit p.1.2.1 = true then 2 ^ p.1.2.1 else 0) =
        ∑ p : { p : Fin (d i) × Fin digits //
          matchPred p.1 ∧ (mass i p.1).testBit p.2.1 = true }, 2 ^ p.1.2.1 := by
    refine Finset.sum_congr rfl ?_
    intro p _
    simp [p.2]
  have hsub2 :
      (∑ p : { p : Fin (d i) × Fin digits //
          ¬ (matchPred p.1 ∧ (mass i p.1).testBit p.2.1 = true) },
        if matchPred p.1.1 ∧ (mass i p.1.1).testBit p.1.2.1 = true then 2 ^ p.1.2.1 else 0) = 0 := by
    have h0 : ∀ p : { p : Fin (d i) × Fin digits //
        ¬ (matchPred p.1 ∧ (mass i p.1).testBit p.2.1 = true) },
        (if matchPred p.1.1 ∧ (mass i p.1.1).testBit p.1.2.1 = true then 2 ^ p.1.2.1 else 0) = 0 := by
      intro p
      simp [p.2]
    simp [h0]
  have hsplit :=
    Fintype.sum_subtype_add_sum_subtype
      (fun p : Fin (d i) × Fin digits =>
        matchPred p.1 ∧ (mass i p.1).testBit p.2.1 = true)
      (fun p => if matchPred p.1 ∧ (mass i p.1).testBit p.2.1 = true then 2 ^ p.2.1 else 0)
  rw [hsub1, hsub2, add_zero] at hsplit
  exact hsplit

private noncomputable def buildCover {t k : Nat} (digits : Nat) (par : Fin (t + 1) → Fin (t + 1))
    (home : Fin k → Fin (t + 1)) {h d : Fin (t + 1) → Nat}
    (word : (i : Fin (t + 1)) → Fin (d i) → Finset (Fin k))
    (code : (i : Fin (t + 1)) → Fin (d i) → (e : Fin (t + 1)) → Finset (Fin (h e)))
    (mass : (i : Fin (t + 1)) → Fin (d i) → Nat)
    (X : Finset (Fin k)) (st : (e : Fin (t + 1)) → Finset (Fin (h e)))
    (choices : (i : Fin (t + 1)) → LocalChoice digits par home word code mass X st i) :
    Finset (V t k digits h d mass) :=
  Finset.univ.filter (fun v =>
    match v with
    | Sum.inl a => a ∈ X
    | Sum.inr (Sum.inl x) => x.2 ∈ st x.1
    | Sum.inr (Sum.inr (Sum.inl x)) =>
        if x.2.2 then (choices x.1).1.2 x.2.1 = true
        else (choices x.1).1.2 x.2.1 = false
    | Sum.inr (Sum.inr (Sum.inr s)) => s ≠ (choices s.1.1).1.1)

private lemma buildCover_cover {t k digits : Nat} (par : Fin (t + 1) → Fin (t + 1))
    (home : Fin k → Fin (t + 1)) {h d : Fin (t + 1) → Nat}
    (word : (i : Fin (t + 1)) → Fin (d i) → Finset (Fin k))
    (code : (i : Fin (t + 1)) → Fin (d i) → (e : Fin (t + 1)) → Finset (Fin (h e)))
    (mass : (i : Fin (t + 1)) → Fin (d i) → Nat)
    (X : Finset (Fin k)) (st : (e : Fin (t + 1)) → Finset (Fin (h e)))
    (choices : (i : Fin (t + 1)) → LocalChoice digits par home word code mass X st i) :
    coverV par home word code mass (buildCover digits par home word code mass X st choices) := by
  have hdir : ∀ u v, dirAdj digits par home word code mass u v →
      u ∈ buildCover digits par home word code mass X st choices ∨
      v ∈ buildCover digits par home word code mass X st choices := by
    intro u v huv
    rcases huv with ⟨i, q, rfl, rfl⟩ | ⟨s₁, s₂, heq, hne, rfl, rfl⟩ |
      ⟨s, a, ha, haw, rfl, rfl⟩ | ⟨s, x, hx, hxc, rfl, rfl⟩ | ⟨s, q, rfl, rfl, hq⟩
    · cases hbool : (choices i).1.2 q
      · left
        simp [buildCover, privV, hbool]
      · right
        simp [buildCover, privV, hbool]
    · by_cases hs1 : s₁ = (choices s₁.1.1).1.1
      · right
        simp only [buildCover, selV, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← heq, ← hs1]
        exact hne.symm
      · left
        simp only [buildCover, selV, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hs1
    · by_cases hs : s = (choices s.1.1).1.1
      · right
        have hm := (choices s.1.1).2.2.1 a ha
        have haw' : (fun u : SelV t d digits mass => a ∈ word u.1.1 u.1.2.1) s := haw
        rw [hs] at haw'
        simp only [buildCover, pV, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hm.mpr haw'
      · left
        simp [buildCover, selV, hs]
    · by_cases hs : s = (choices s.1.1).1.1
      · right
        have hst := (choices s.1.1).2.2.2.1 x.1 hx
        have hxc' : (fun u : SelV t d digits mass => x.2 ∈ code u.1.1 u.1.2.1 x.1) s := hxc
        rw [hs] at hxc'
        simp only [buildCover, bitV, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hst]
        exact hxc'
      · left
        simp [buildCover, selV, hs]
    · by_cases hs : s = (choices s.1.1).1.1
      · right
        have htr := (choices s.1.1).2.2.2.2 q (by
          rw [← hs]
          exact hq)
        simp [buildCover, privV, htr]
      · left
        simp [buildCover, selV, hs]
  intro u v huv
  rcases huv with h1 | h1
  · exact hdir u v h1
  · exact (hdir v u h1).symm

private lemma buildCover_nodeCost {t k digits : Nat} (par : Fin (t + 1) → Fin (t + 1))
    (home : Fin k → Fin (t + 1)) {h d : Fin (t + 1) → Nat}
    (word : (i : Fin (t + 1)) → Fin (d i) → Finset (Fin k))
    (code : (i : Fin (t + 1)) → Fin (d i) → (e : Fin (t + 1)) → Finset (Fin (h e)))
    (mass : (i : Fin (t + 1)) → Fin (d i) → Nat)
    (hdig : 0 < digits)
    (X : Finset (Fin k)) (st : (e : Fin (t + 1)) → Finset (Fin (h e)))
    (choices : (i : Fin (t + 1)) → LocalChoice digits par home word code mass X st i)
    (i : Fin (t + 1)) :
    nodeCost par home word code mass (buildCover digits par home word code mass X st choices) i =
      Wsel digits par home word code mass i + digits - 1 := by
  let C := buildCover digits par home word code mass X st choices
  have hC := buildCover_cover par home word code mass X st choices
  rw [(nodeCost_ge par home word code mass C hC hdig i).2]
  refine ⟨(choices i).1.1, (choices i).2.1, ?_, ?_, ?_, ?_, ?_⟩
  · ext s
    simp only [Omit, C, buildCover, selV, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, not_not]
    constructor
    · rintro ⟨hsi, hss⟩
      rw [hsi] at hss
      exact hss
    · intro hss
      subst hss
      have hci := (choices i).2.1
      exact ⟨hci, by rw [hci]⟩
  · ext a
    simp only [Cp, locP, C, buildCover, pV, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ha, hax⟩
      exact ⟨ha.trans (choices i).2.1.symm, ((choices i).2.2.1 a ha).mp hax⟩
    · rintro ⟨ha, haw⟩
      have hai : home a = i := ha.trans (choices i).2.1
      exact ⟨hai, ((choices i).2.2.1 a hai).mpr haw⟩
  · ext x
    simp only [Cbit, locBit, C, buildCover, bitV, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, hxs⟩
      refine ⟨by rw [(choices i).2.1]; exact hx, ?_⟩
      rw [← (choices i).2.2.2.1 x.1 hx]
      exact hxs
    · rintro ⟨hx, hxc⟩
      have hxi : x.1 = i ∨ par x.1 = i := by
        rw [← (choices i).2.1]
        exact hx
      refine ⟨hxi, ?_⟩
      rw [(choices i).2.2.2.1 x.1 hxi]
      exact hxc
  · intro q
    simp only [C, buildCover, privV, Finset.mem_filter, Finset.mem_univ, true_and]
    cases (choices i).1.2 q <;> simp
  · intro q hq
    simp only [C, buildCover, privV, Finset.mem_filter, Finset.mem_univ, true_and, ite_true]
    exact (choices i).2.2.2.2 q hq

private lemma goodCovers_card {t k digits : Nat}
    (par : Fin (t + 1) → Fin (t + 1)) (hpar_lt : ∀ i, i ≠ 0 → par i < i)
    (home : Fin k → Fin (t + 1)) {h d : Fin (t + 1) → Nat} (hh0 : h 0 = 0)
    (word : (i : Fin (t + 1)) → Fin (d i) → Finset (Fin k))
    (code : (i : Fin (t + 1)) → Fin (d i) → (e : Fin (t + 1)) → Finset (Fin (h e)))
    (mass : (i : Fin (t + 1)) → Fin (d i) → Nat)
    (hmass : ∀ i j, mass i j < 2 ^ digits)
    (hdig : 0 < digits)
    (X : Finset (Fin k)) (st : (e : Fin (t + 1)) → Finset (Fin (h e))) :
    (Finset.univ.filter (fun C : Finset (V t k digits h d mass) =>
      coverV par home word code mass C ∧
      C.sum (wV digits par home word code mass) =
        ∑ i : Fin (t + 1), (Wsel digits par home word code mass i + digits - 1) ∧
      (∀ a, a ∈ X ↔ pV a ∈ C) ∧
      ∀ e z, z ∈ st e ↔ bitV ⟨e, z⟩ ∈ C)).card =
      ∏ i : Fin (t + 1), ∑ j : Fin (d i),
        if (∀ a, home a = i → (a ∈ X ↔ a ∈ word i j)) ∧
           (∀ e, e = i ∨ par e = i → st e = code i j e)
        then mass i j else 0 := by
  let K := ∑ i : Fin (t + 1), (Wsel digits par home word code mass i + digits - 1)
  let Good := Finset.univ.filter (fun C : Finset (V t k digits h d mass) =>
    coverV par home word code mass C ∧ C.sum (wV digits par home word code mass) = K ∧
    (∀ a, a ∈ X ↔ pV a ∈ C) ∧ ∀ e z, z ∈ st e ↔ bitV ⟨e, z⟩ ∈ C)
  have e : Good ≃ ((i : Fin (t + 1)) → LocalChoice digits par home word code mass X st i) :=
    { toFun := fun C => fun i => by
        have hC := Finset.mem_filter.mp C.2
        have hcov := hC.2.1
        have hsum := hC.2.2.1
        have hX := hC.2.2.2.1
        have hst := hC.2.2.2.2
        rw [sum_wV_eq_sum_nodeCost par hpar_lt home hh0 word code mass C.1] at hsum
        have hle : ∀ i ∈ Finset.univ,
            Wsel digits par home word code mass i + digits - 1 ≤
              nodeCost par home word code mass C.1 i :=
          fun i _ => (nodeCost_ge par home word code mass C.1 hcov hdig i).1
        have hnode : nodeCost par home word code mass C.1 i =
            Wsel digits par home word code mass i + digits - 1 := by
          have hall := (Finset.sum_eq_sum_iff_of_le hle).mp hsum.symm
          exact (hall i (Finset.mem_univ i)).symm
        have hex := (nodeCost_ge par home word code mass C.1 hcov hdig i).2.mp hnode
        let s := Classical.choose hex
        have hs := Classical.choose_spec hex
        refine ⟨⟨s, fun q => if privV (i, q, true) ∈ C.1 then true else false⟩, hs.1, ?_, ?_, ?_⟩
        · intro a ha
          have haP : a ∈ Cp home C.1 i ↔ a ∈ locP home word s.1.1 s.1.2.1 := by
            rw [hs.2.2.1]
          have ha' : i = s.1.1 := hs.1.symm
          simp only [Cp, locP, Finset.mem_filter, Finset.mem_univ, true_and, ha, ha'] at haP
          exact (hX a).trans haP
        · intro e he
          ext z
          have hzB : (⟨e, z⟩ : EdgeBit t h) ∈ Cbit par C.1 i ↔
              (⟨e, z⟩ : EdgeBit t h) ∈ locBit par code s.1.1 s.1.2.1 := by
            rw [hs.2.2.2.1]
          have he' : e = s.1.1 ∨ par e = s.1.1 := by
            rw [hs.1]
            exact he
          simp only [Cbit, locBit, Finset.mem_filter, Finset.mem_univ, true_and, he, he'] at hzB
          exact (hst e z).trans hzB
        · intro q hq
          simp [hs.2.2.2.2.2 q hq]
      invFun := fun choices =>
        ⟨buildCover digits par home word code mass X st choices, by
          simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨buildCover_cover par home word code mass X st choices, ?_, ?_, ?_⟩
          · rw [sum_wV_eq_sum_nodeCost par hpar_lt home hh0 word code mass]
            refine Finset.sum_congr rfl ?_
            intro i _
            exact buildCover_nodeCost par home word code mass hdig X st choices i
          · intro a
            simp [buildCover, pV]
          · intro e z
            simp [buildCover, bitV]⟩
      left_inv := by
        intro C
        have hC := Finset.mem_filter.mp C.2
        have hcov := hC.2.1
        have hsum := hC.2.2.1
        have hX := hC.2.2.2.1
        have hst := hC.2.2.2.2
        rw [sum_wV_eq_sum_nodeCost par hpar_lt home hh0 word code mass C.1] at hsum
        have hle : ∀ i ∈ Finset.univ,
            Wsel digits par home word code mass i + digits - 1 ≤
              nodeCost par home word code mass C.1 i :=
          fun i _ => (nodeCost_ge par home word code mass C.1 hcov hdig i).1
        have hnode : ∀ i, nodeCost par home word code mass C.1 i =
            Wsel digits par home word code mass i + digits - 1 := by
          have hall := (Finset.sum_eq_sum_iff_of_le hle).mp hsum.symm
          intro i
          exact (hall i (Finset.mem_univ i)).symm
        ext v
        rcases v with a | x | x | s
        · simp [buildCover, pV, hX a]
        · rcases x with ⟨e, z⟩
          simp [buildCover, bitV, hst e z]
        · rcases x with ⟨i, q, b⟩
          have hex := (nodeCost_ge par home word code mass C.1 hcov hdig i).2.mp (hnode i)
          have hs := Classical.choose_spec hex
          cases b
          · simp only [buildCover, Finset.mem_filter, Finset.mem_univ, true_and,
              Bool.false_eq_true, ↓reduceIte]
            by_cases hmem : (Sum.inr (Sum.inr (Sum.inl (i, q, true))) : V t k digits h d mass) ∈ C.1
            · simp only [hmem, ↓reduceIte, Bool.true_eq_false, false_iff]
              intro hfm
              exact (hs.2.2.2.2.1 q).mp hfm hmem
            · simp only [hmem, ↓reduceIte, true_iff]
              exact (hs.2.2.2.2.1 q).mpr hmem
          · simp only [buildCover, Finset.mem_filter, Finset.mem_univ, true_and, ite_true]
            by_cases hmem : (Sum.inr (Sum.inr (Sum.inl (i, q, true))) : V t k digits h d mass) ∈ C.1 <;>
              simp [hmem]
        · have hex := (nodeCost_ge par home word code mass C.1 hcov hdig s.1.1).2.mp (hnode s.1.1)
          have hs := Classical.choose_spec hex
          simp only [buildCover, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
          constructor
          · intro hne
            by_contra hnm
            have hmem : s ∈ Omit C.1 s.1.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ s, rfl, hnm⟩
            have hsO : Omit C.1 s.1.1 = {Classical.choose hex} := hs.2.1
            rw [hsO, Finset.mem_singleton] at hmem
            exact hne hmem
          · intro hmem heq
            have hs_mem : Classical.choose hex ∈ Omit C.1 s.1.1 :=
              Eq.mpr (congrArg (fun S => Classical.choose hex ∈ S) hs.2.1)
                (Finset.mem_singleton_self _)
            have hnm := (Finset.mem_filter.mp hs_mem).2.2
            rw [← heq] at hnm
            exact hnm hmem
      right_inv := by
        intro choices
        funext i
        apply Subtype.ext
        have hnode := buildCover_nodeCost par home word code mass hdig X st choices i
        have hcov := buildCover_cover par home word code mass X st choices
        have hex := (nodeCost_ge par home word code mass
          (buildCover digits par home word code mass X st choices) hcov hdig i).2.mp hnode
        have hs := Classical.choose_spec hex
        have hs_eq : Classical.choose hex = (choices i).1.1 := by
          have hmem_ci : (choices i).1.1 ∈
              Omit (buildCover digits par home word code mass X st choices) i := by
            have hci := (choices i).2.1
            simp only [Omit, buildCover, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not]
            exact ⟨hci, by rw [hci]⟩
          have hmem_sing : (choices i).1.1 ∈ ({Classical.choose hex} : Finset _) :=
            Eq.mp (congrArg (fun S => (choices i).1.1 ∈ S) hs.2.1) hmem_ci
          exact (Finset.mem_singleton.mp hmem_sing).symm
        ext : 1
        · exact hs_eq
        · funext q
          simp [buildCover, privV] }
  rw [← Fintype.card_coe Good, Fintype.card_congr e, Fintype.card_pi]
  refine Finset.prod_congr rfl ?_
  intro i _
  exact card_LocalChoice par home word code mass hmass X st i

end PEqualNP.Outside.L_lib_1596_aux

theorem PEqualNP.Outside.L_lib_1596 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (t k digits : Nat),
  let J := Fin (t+1)
  ∀ (par : J → J) (home : Fin k → J) (h d : J → Nat),
  par 0 = 0 → (∀ i, i ≠ 0 → par i < i) → h 0 = 0 →
  let State := (e : J) → Finset (Fin (h e))
  ∀ (word : (i : J) → Fin (d i) → Finset (Fin k))
    (code : (i : J) → Fin (d i) → State)
    (mass : (i : J) → Fin (d i) → Nat),
    (∀ i j, mass i j < 2^digits) →
    let value := fun (X : Finset (Fin k)) (s : State) =>
      ∏ i : J, ∑ j : Fin (d i),
        if (∀ a, home a = i → (a ∈ X ↔ a ∈ word i j)) ∧
           (∀ e, e = i ∨ par e = i → s e = code i j e)
        then mass i j else 0
    (∃ X s, 0 < value X s) →
    ∃ (n K : Nat) (G : SimpleGraph (Fin n)) (w : Fin n → Nat)
      (p : Fin k → Fin n) (bit : (e : J) → Fin (h e) → Fin n)
      (shore : J → Finset (Fin n)),
      let D := fun e => Finset.univ.image (bit e)
      n ≤ k + (∑ e, h e) + 2*digits*(t+1) + digits*(∑ i, d i) ∧
      Function.Injective p ∧ (∀ a, w (p a) = 1) ∧ (∀ v, 0 < w v) ∧
      (∀ e, Function.Injective (bit e) ∧ ∀ z, w (bit e z) = 2) ∧
      (∀ e f, e ≠ f → Disjoint (D e) (D f)) ∧ (∀ a e, p a ∉ D e) ∧
      (∀ e, e ≠ 0 →
        (∀ a, p a ∈ shore e ↔ ∃ m : Nat, (par^[m]) (home a) = e) ∧
        ∀ v z, G.Adj v z → v ∉ D e → z ∉ D e → (v ∈ shore e ↔ z ∈ shore e)) ∧
      let cover := fun C : Finset (Fin n) => ∀ v z, G.Adj v z → v ∈ C ∨ z ∈ C
      (∃ C, cover C ∧ C.sum w = K) ∧ (∀ C, cover C → K ≤ C.sum w) ∧
      ∀ X s, value X s = (Finset.univ.filter (fun C : Finset (Fin n) =>
        cover C ∧ C.sum w = K ∧ (∀ a, a ∈ X ↔ p a ∈ C) ∧
        ∀ e z, z ∈ s e ↔ bit e z ∈ C)).card) := by
  intro t k digits J par home h d hpar0 hpar_lt hh0 State word code mass hmass value hpos
  have hdig : 0 < digits := by
    by_contra h0
    have hzd : digits = 0 := by omega
    rcases hpos with ⟨X, s, hval⟩
    have hm0 : ∀ i j, mass i j = 0 := by
      intro i j
      have hm := hmass i j
      rw [hzd, pow_zero] at hm
      omega
    have hv0 : value X s = 0 := by
      dsimp only [value]
      refine Finset.prod_eq_zero (Finset.mem_univ (0 : J)) ?_
      simp [hm0]
    omega
  let V := PEqualNP.Outside.L_lib_1596_aux.V t k digits h d mass
  let n := Fintype.card V
  let eV : V ≃ Fin n := Fintype.equivFin V
  let GV := PEqualNP.Outside.L_lib_1596_aux.GV digits par home word code mass
  let wV := PEqualNP.Outside.L_lib_1596_aux.wV digits par home word code mass
  let pV := @PEqualNP.Outside.L_lib_1596_aux.pV t k digits h d mass
  let bitV := @PEqualNP.Outside.L_lib_1596_aux.bitV t k digits h d mass
  let shoreV := PEqualNP.Outside.L_lib_1596_aux.shoreV digits par home h d mass
  let K := ∑ i : J, (PEqualNP.Outside.L_lib_1596_aux.Wsel digits par home word code mass i + digits - 1)
  let G : SimpleGraph (Fin n) :=
    { Adj := fun u v => GV.Adj (eV.symm u) (eV.symm v)
      symm := ⟨fun _ _ huv => GV.symm.symm _ _ huv⟩
      loopless := ⟨fun u hu => GV.loopless.irrefl (eV.symm u) hu⟩ }
  let w : Fin n → Nat := fun v => wV (eV.symm v)
  let p : Fin k → Fin n := fun a => eV (pV a)
  let bit : (e : J) → Fin (h e) → Fin n := fun e z => eV (bitV ⟨e, z⟩)
  let shore : J → Finset (Fin n) := fun e => (shoreV e).map eV.toEmbedding
  refine ⟨n, K, G, w, p, bit, shore, ?_⟩
  have hn : n ≤ k + (∑ e, h e) + 2 * digits * (t + 1) + digits * (∑ i, d i) := by
    dsimp only [n, V]
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, Fintype.card_prod,
      Fintype.card_bool]
    have hsel : Fintype.card (PEqualNP.Outside.L_lib_1596_aux.SelV t d digits mass) ≤
        digits * ∑ i : J, d i := by
      calc
        Fintype.card (PEqualNP.Outside.L_lib_1596_aux.SelV t d digits mass)
            ≤ Fintype.card (PEqualNP.Outside.L_lib_1596_aux.SelRaw t d digits) :=
              Fintype.card_subtype_le _
        _ = ∑ i : J, d i * digits := by
              simp [PEqualNP.Outside.L_lib_1596_aux.SelRaw, Fintype.card_sigma, Fintype.card_prod]
              rfl
        _ = digits * ∑ i : J, d i := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro i _
              ring
    have hpriv : (t + 1) * (digits * 2) = 2 * digits * (t + 1) := by ring
    have hh_eq : (∑ x : Fin (t + 1), h x) = ∑ e : J, h e := rfl
    rw [hpriv, hh_eq]
    omega
  have mem_D_iff : ∀ e v,
      v ∈ @Finset.image (Fin (h e)) (Fin n) (fun a b => Classical.propDecidable (a = b))
        (bit e) Finset.univ ↔ ∃ z : Fin (h e), bit e z = v := by
    intro e v
    rw [@Finset.mem_image _ _ (fun a b => Classical.propDecidable (a = b))]
    simp
  refine ⟨hn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact PEqualNP.Outside.L_lib_1596_aux.pV_inj (eV.injective hab)
  · intro a
    simp [w, p, wV, pV, PEqualNP.Outside.L_lib_1596_aux.pV, PEqualNP.Outside.L_lib_1596_aux.wV]
  · intro v
    exact PEqualNP.Outside.L_lib_1596_aux.wV_pos digits par home word code mass (eV.symm v)
  · intro e
    refine ⟨?_, ?_⟩
    · intro z₁ z₂ hz
      have := PEqualNP.Outside.L_lib_1596_aux.bitV_inj (eV.injective hz)
      cases this
      rfl
    · intro z
      simp [w, bit, wV, bitV, PEqualNP.Outside.L_lib_1596_aux.bitV,
        PEqualNP.Outside.L_lib_1596_aux.wV]
  · intro e f hef
    rw [Finset.disjoint_left]
    intro v hve hvf
    rcases (mem_D_iff e v).mp hve with ⟨z₁, rfl⟩
    rcases (mem_D_iff f (bit e z₁)).mp hvf with ⟨z₂, hfeq⟩
    have := PEqualNP.Outside.L_lib_1596_aux.bitV_inj (eV.injective hfeq)
    exact hef (congrArg Sigma.fst this).symm
  · intro a e ha
    rcases (mem_D_iff e (p a)).mp ha with ⟨z, hfeq⟩
    have hveq := eV.injective hfeq
    cases hveq
  · intro e _
    refine ⟨?_, ?_⟩
    · intro a
      simp only [shore, p, Finset.mem_map, Equiv.coe_toEmbedding, eV.injective.eq_iff,
        exists_eq_right]
      dsimp only [shoreV, pV]
      rw [PEqualNP.Outside.L_lib_1596_aux.mem_shoreV_pV]
      rfl
    · intro u v huv hu hv
      have hu' : ∀ z : Fin (h e), eV.symm u ≠ bitV ⟨e, z⟩ := by
        intro z hz
        apply hu
        exact (mem_D_iff e u).mpr ⟨z, (eV.symm_apply_eq.mp hz).symm⟩
      have hv' : ∀ z : Fin (h e), eV.symm v ≠ bitV ⟨e, z⟩ := by
        intro z hz
        apply hv
        exact (mem_D_iff e v).mpr ⟨z, (eV.symm_apply_eq.mp hz).symm⟩
      have hadj := PEqualNP.Outside.L_lib_1596_aux.shoreV_adj
        par home word code mass e (eV.symm u) (eV.symm v) huv hu' hv'
      simp only [shore, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨w', hw', rfl⟩
        exact ⟨eV.symm v, hadj.mp (by simpa using hw'), by simp⟩
      · rintro ⟨w', hw', rfl⟩
        exact ⟨eV.symm u, hadj.mpr (by simpa using hw'), by simp⟩
  · rcases hpos with ⟨X₀, s₀, hval₀⟩
    have hcard := PEqualNP.Outside.L_lib_1596_aux.goodCovers_card
      par hpar_lt home hh0 word code mass hmass hdig X₀ s₀
    have hval₀' : 0 < ∏ i : Fin (t + 1), ∑ j : Fin (d i),
        if (∀ a, home a = i → (a ∈ X₀ ↔ a ∈ word i j)) ∧
           (∀ e, e = i ∨ par e = i → s₀ e = code i j e)
        then mass i j else 0 := by
      have heq : value X₀ s₀ = ∏ i : Fin (t + 1), ∑ j : Fin (d i),
          if (∀ a, home a = i → (a ∈ X₀ ↔ a ∈ word i j)) ∧
             (∀ e, e = i ∨ par e = i → s₀ e = code i j e)
          then mass i j else 0 := by
        dsimp only [value]
        refine Finset.prod_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hc : (∀ a, home a = i → (a ∈ X₀ ↔ a ∈ word i j)) ∧
            (∀ e : Fin (t + 1), e = i ∨ par e = i → s₀ e = code i j e)
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc)]
      rw [← heq]
      exact hval₀
    rw [← hcard] at hval₀'
    obtain ⟨CV, hCV⟩ := Finset.card_pos.mp hval₀'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hCV
    refine ⟨CV.map eV.toEmbedding, ?_, ?_⟩
    · intro u v huv
      rcases hCV.1 (eV.symm u) (eV.symm v) huv with h1 | h2
      · left
        exact Finset.mem_map.mpr ⟨eV.symm u, h1, by simp⟩
      · right
        exact Finset.mem_map.mpr ⟨eV.symm v, h2, by simp⟩
    · rw [Finset.sum_map]
      simpa [w] using hCV.2.1
  · intro C hC
    let CV : Finset V := C.map eV.symm.toEmbedding
    have hCV : PEqualNP.Outside.L_lib_1596_aux.coverV par home word code mass CV := by
      intro u v huv
      rcases hC (eV u) (eV v) (by simpa [G] using huv) with h1 | h2
      · left
        exact Finset.mem_map.mpr ⟨eV u, h1, by simp⟩
      · right
        exact Finset.mem_map.mpr ⟨eV v, h2, by simp⟩
    have hsum : C.sum w = CV.sum wV := by
      dsimp only [CV, w]
      rw [Finset.sum_map]
      rfl
    rw [hsum, PEqualNP.Outside.L_lib_1596_aux.sum_wV_eq_sum_nodeCost par hpar_lt home hh0 word code mass CV]
    exact Finset.sum_le_sum (fun i _ =>
      (PEqualNP.Outside.L_lib_1596_aux.nodeCost_ge par home word code mass CV hCV hdig i).1)
  · intro X s
    have hcard := PEqualNP.Outside.L_lib_1596_aux.goodCovers_card
      par hpar_lt home hh0 word code mass hmass hdig X s
    have hval_eq : value X s =
        ∏ i : Fin (t + 1), ∑ j : Fin (d i),
          if (∀ a, home a = i → (a ∈ X ↔ a ∈ word i j)) ∧
             (∀ e, e = i ∨ par e = i → s e = code i j e)
          then mass i j else 0 := by
      dsimp only [value]
      refine Finset.prod_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hc : (∀ a, home a = i → (a ∈ X ↔ a ∈ word i j)) ∧
          (∀ e : Fin (t + 1), e = i ∨ par e = i → s e = code i j e)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc)]
    rw [hval_eq, ← hcard]
    symm
    refine Finset.card_bij (fun C _ => C.map eV.symm.toEmbedding) ?_ ?_ ?_
    · intro C hC
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro u v huv
        rcases hC.1 (eV u) (eV v) (by simpa [G] using huv) with h1 | h2
        · left
          exact Finset.mem_map.mpr ⟨eV u, h1, by simp⟩
        · right
          exact Finset.mem_map.mpr ⟨eV v, h2, by simp⟩
      · simpa [Finset.sum_map, w] using hC.2.1
      · intro a
        have ha := hC.2.2.1 a
        dsimp only [p, pV] at ha ⊢
        simpa using ha
      · intro e z
        have hz := hC.2.2.2 e z
        dsimp only [bit, bitV] at hz ⊢
        simpa using hz
    · intro C₁ _ C₂ _ h12
      ext x
      have hx : eV.symm x ∈ C₁.map eV.symm.toEmbedding ↔
          eV.symm x ∈ C₂.map eV.symm.toEmbedding := by
        rw [h12]
      simpa using hx
    · intro CV hCV
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hCV
      refine ⟨CV.map eV.toEmbedding, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro u v huv
          rcases hCV.1 (eV.symm u) (eV.symm v) huv with h1 | h2
          · left
            exact Finset.mem_map.mpr ⟨eV.symm u, h1, by simp⟩
          · right
            exact Finset.mem_map.mpr ⟨eV.symm v, h2, by simp⟩
        · simpa [Finset.sum_map, w] using hCV.2.1
        · intro a
          simpa [p, pV] using hCV.2.2.1 a
        · intro e z
          simpa [bit, bitV] using hCV.2.2.2 e z
      · ext v
        simp
