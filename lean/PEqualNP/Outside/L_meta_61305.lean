import Mathlib

namespace PEqualNP.Outside.L_meta_61305

private abbrev Point := Fin 5 × Fin 5
private abbrev Table := Set Point
private abbrev Gate := Table × Table × Bool

private def value (p : Point) : Bool := Nat.testBit 28979297 (5 * p.1.val + p.2.val)
private def target : Table := {p | value p = true}

private def initial : Set Table :=
  {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}

private def result (g : Gate) : Table := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1

private def step (A : Set Table) (g : Gate) : Set Table :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = result g}

private def respects (S : Finset Table) (p q : Point) : Prop :=
  ∀ t ∈ S, p ∈ t → q ∈ t

private theorem result_imp (g : Gate) (p q : Point)
    (ha : p ∈ g.1 → q ∈ g.1) (hb : p ∈ g.2.1 → q ∈ g.2.1) :
    p ∈ result g → q ∈ result g := by
  by_cases h : g.2.2 = true
  · simp only [result, ite_eq_left h, Set.mem_inter_iff]
    exact fun hp => ⟨ha hp.1, hb hp.2⟩
  · simp only [result, ite_eq_right h, Set.mem_union]
    exact Or.imp ha hb

-- Trace only the tables needed for the current demand. A gate can increase
-- this demand by one, since two operands replace one output.
private theorem frontier (gs : List Gate) (A : Set Table) (wanted : Finset Table)
    (hw : ∀ t ∈ wanted, t ∈ gs.foldl step A) :
    ∃ src : Finset Table, (∀ t ∈ src, t ∈ A) ∧ src.card ≤ wanted.card + gs.length ∧
      ∀ p q, respects src p q → respects wanted p q := by
  classical
  induction gs generalizing A with
  | nil => exact ⟨wanted, hw, by simp, fun _ _ h => h⟩
  | cons g gs ih =>
    obtain ⟨mid, hm, hcard, himp⟩ := ih (step A g) hw
    by_cases hall : ∀ t ∈ mid, t ∈ A
    · exact ⟨mid, hall, by simp only [List.length_cons]; omega, himp⟩
    have hsome : ∃ z ∈ mid, z ∉ A := by
      by_contra! hn
      exact hall hn
    obtain ⟨z, hz, hza⟩ := hsome
    have hgate : g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = result g := (hm z hz).resolve_left hza
    obtain ⟨ha, hb, he⟩ := hgate
    let rest := mid.erase z
    have hrest : ∀ t ∈ rest, t ∈ A := by
      intro t ht
      obtain ⟨hne, htm⟩ := Finset.mem_erase.mp ht
      rcases hm t htm with htA | htG
      · exact htA
      · exact (hne (htG.2.2.trans he.symm)).elim
    let src := insert g.1 (insert g.2.1 rest)
    refine ⟨src, ?_, ?_, ?_⟩
    · intro t ht
      have h' : t = g.1 ∨ t = g.2.1 ∨ t ∈ rest := by
        simpa only [src, Finset.mem_insert] using ht
      rcases h' with rfl | rfl | ht
      · exact ha
      · exact hb
      · exact hrest t ht
    · have h₁ := Finset.card_insert_le g.1 (insert g.2.1 rest)
      have h₂ := Finset.card_insert_le g.2.1 rest
      have h₃ : rest.card = mid.card - 1 := Finset.card_erase_of_mem hz
      have h₄ : 0 < mid.card := Finset.card_pos.mpr ⟨z, hz⟩
      simp only [src, List.length_cons]
      omega
    · intro p q hpq
      apply himp p q
      intro t ht
      by_cases e : t = z
      · subst t
        rw [he]
        exact result_imp g p q (hpq g.1 (by simp [src])) (hpq g.2.1 (by simp [src]))
      · exact hpq t (by simp [src, rest, e, ht])

private theorem split_axes (S : Finset Table) (hs : ∀ t ∈ S, t ∈ initial) :
    ∃ rows cols : List (Set (Fin 5)), rows.length + cols.length = S.card ∧
      ∀ p q : Point, (∀ r ∈ rows, p.1 ∈ r → q.1 ∈ r) →
        (∀ c ∈ cols, p.2 ∈ c → q.2 ∈ c) → respects S p q := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[], [], by simp, by simp [respects]⟩
  | @insert t S ht ih =>
    obtain ⟨rows, cols, hcard, himp⟩ := ih fun u hu => hs u (Finset.mem_insert_of_mem hu)
    rcases hs t (Finset.mem_insert_self t S) with ⟨r, hr⟩ | ⟨c, hc⟩
    · refine ⟨r :: rows, cols, ?_, ?_⟩
      · simp only [Finset.card_insert_of_notMem ht, List.length_cons]; omega
      · intro p q hrows hcols u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · rw [hr]; exact hrows r List.mem_cons_self
        · exact himp p q (fun a ha => hrows a (List.mem_cons_of_mem r ha)) hcols u hu
    · refine ⟨rows, c :: cols, ?_, ?_⟩
      · simp only [Finset.card_insert_of_notMem ht, List.length_cons]; omega
      · intro p q hrows hcols u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · rw [hc]; exact hcols c List.mem_cons_self
        · exact himp p q hrows (fun a ha => hcols a (List.mem_cons_of_mem c ha)) u hu

private def point (tr : Bool) (i k : Fin 5) : Point := if tr then (k, i) else (i, k)

private abbrev order (tr : Bool) (i j : Fin 5) : Prop :=
  ∀ k : Fin 5, value (point tr i k) = true → value (point tr j k) = true

private abbrev Sig := Bool × Bool × Bool

private abbrev incl (a b : Sig) : Prop :=
  (a.1 = true → b.1 = true) ∧ (a.2.1 = true → b.2.1 = true) ∧ (a.2.2 = true → b.2.2 = true)

private abbrev valid (a : Sig) : Prop := a ≠ (false, false, false) ∧ a ≠ (true, true, true)

private abbrev compatible (tr : Bool) (i j : Fin 5) (a b : Sig) : Prop :=
  (incl a b → order tr i j) ∧ (incl b a → order tr j i)

private theorem no_bottom (tr : Bool) : ∀ i : Fin 5, ∃ j : Fin 5, ¬ order tr i j := by
  cases tr <;> decide +kernel

private theorem no_top (tr : Bool) : ∀ i : Fin 5, ∃ j : Fin 5, ¬ order tr j i := by
  cases tr <;> decide +kernel

private def sigs : List Sig :=
  [(false, false, true), (false, true, false), (false, true, true),
   (true, false, false), (true, false, true), (true, true, false)]

private theorem sig_mem : ∀ a : Sig, valid a → a ∈ sigs := by decide +kernel

-- Try only the six non-extremal signatures, rejecting an incomplete
-- assignment as soon as it implies an invalid neighborhood comparison.
private def search (tr : Bool) : List (Fin 5) → List (Fin 5 × Sig) → Bool
  | [], _ => true
  | i :: is, prior => sigs.any fun s =>
      prior.all (fun x => decide (compatible tr x.1 i x.2 s)) &&
        search tr is ((i, s) :: prior)

private theorem search_true (tr : Bool) (w : Fin 5 → Sig)
    (hv : ∀ i, valid (w i)) (hc : ∀ i j, compatible tr i j (w i) (w j))
    (todo : List (Fin 5)) (prior : List (Fin 5 × Sig))
    (hp : ∀ x ∈ prior, x.2 = w x.1) : search tr todo prior = true := by
  induction todo generalizing prior with
  | nil => rfl
  | cons i is ih =>
    simp only [search, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨w i, sig_mem _ (hv i), ?_, ?_⟩
    · intro x hx
      rw [hp x hx]
      exact hc x.1 i
    · apply ih
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact hp x hx

private theorem no_five (tr : Bool) : search tr [0, 1, 2, 3, 4] [] = false := by
  cases tr <;> decide +kernel

private noncomputable def code (xs : List (Set (Fin 5))) (i : Fin 5) : Sig := by
  classical
  exact (decide (i ∈ xs.getD 0 ∅), decide (i ∈ xs.getD 1 ∅), decide (i ∈ xs.getD 2 ∅))

private theorem code_reflect {xs : List (Set (Fin 5))} (hxs : xs.length ≤ 3) {i j : Fin 5}
    (h : incl (code xs i) (code xs j)) : ∀ t ∈ xs, i ∈ t → j ∈ t := by
  intro t ht
  obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp ht
  have hd : xs.getD k ∅ = t := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    exact he
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl | rfl
  · simpa only [code, decide_eq_true_eq, hd] using h.1
  · simpa only [code, decide_eq_true_eq, hd] using h.2.1
  · simpa only [code, decide_eq_true_eq, hd] using h.2.2

private theorem four (tr : Bool) (xs : List (Set (Fin 5)))
    (h : ∀ i j : Fin 5, (∀ t ∈ xs, i ∈ t → j ∈ t) → order tr i j) :
    4 ≤ xs.length := by
  by_contra! hl
  let s := code xs
  have href (i j : Fin 5) (hh : incl (s i) (s j)) : order tr i j :=
    h i j (code_reflect (by omega) hh)
  have hv (i : Fin 5) : valid (s i) := by
    obtain ⟨j, hj⟩ := no_bottom tr i
    obtain ⟨k, hk⟩ := no_top tr i
    constructor
    · intro he
      apply hj (href i j ?_)
      simp [incl, he]
    · intro he
      apply hk (href k i ?_)
      simp [incl, he]
  have hc (i j : Fin 5) : compatible tr i j (s i) (s j) := ⟨href i j, href j i⟩
  exact Bool.false_ne_true ((no_five tr).symm.trans
    (search_true tr s hv hc [0, 1, 2, 3, 4] [] (by simp)))

private theorem lower (gs : List Gate) (hlen : gs.length ≤ 6)
    (h : target ∈ gs.foldl step initial) : False := by
  classical
  obtain ⟨src, hs, hcard, himp⟩ := frontier gs initial {target} (by simpa using h)
  obtain ⟨rows, cols, hcount, hsplit⟩ := split_axes src hs
  have hr : 4 ≤ rows.length := four false rows (by
    intro i j hi k hk
    exact himp (i, k) (j, k) (hsplit _ _ hi (fun _ _ h' => h')) target (by simp) hk)
  have hc : 4 ≤ cols.length := four true cols (by
    intro i j hi k hk
    exact himp (k, i) (k, j) (hsplit _ _ (fun _ _ h' => h') hi) target (by simp) hk)
  simp only [Finset.card_singleton] at hcard
  omega

end PEqualNP.Outside.L_meta_61305

theorem PEqualNP.Outside.L_meta_61305 :
    ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
      gs.length ≤ 6 ∧
      {p : Fin 5 × Fin 5 | Nat.testBit 28979297 (5 * p.1.val + p.2.val) = true} ∈
        gs.foldl
          (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
            A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
          {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  rintro ⟨gs, hlen, h⟩
  exact PEqualNP.Outside.L_meta_61305.lower gs hlen h
