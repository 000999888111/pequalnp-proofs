import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_17964

open PEqualNP.CircuitLowerBounds PEqualNP.SyntacticFold PEqualNP.FoldExtra



theorem ifPos {c : Prop} [Decidable c] {α : Type} (h : c) (a b : α) : (if c then a else b) = a := by
  simp [h]

theorem ifNeg {c : Prop} [Decidable c] {α : Type} (h : ¬ c) (a b : α) : (if c then a else b) = b := by
  simp [h]

theorem wiresTwo (p q : ℕ) (h : p ≠ q) : wiresOf [Val.wire p, Val.wire q] = [p, q] := by
  simp [wiresOf, Val.wireOf, h]

theorem wiresSame (p : ℕ) : wiresOf [Val.wire p, Val.wire p] = [p] := by
  simp [wiresOf, Val.wireOf]

theorem classify (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (x y : Val) :
    (∃ c, simpGate op [x, y] = Step.val (Val.const c)) ∨
    (∃ p, simpGate op [x, y] = Step.val (Val.wire p) ∧ (x = Val.wire p ∨ y = Val.wire p)) ∨
    (∃ p q, simpGate op [x, y] = Step.keep op [p, q] ∧ x = Val.wire p ∧ y = Val.wire q ∧ p ≠ q) := by
  rcases hop with h | h
  · subst h
    cases x with
    | const c =>
      cases y with
      | const e => cases c <;> cases e <;> exact Or.inl ⟨_, rfl⟩
      | wire q =>
        cases c
        · exact Or.inl ⟨_, rfl⟩
        · exact Or.inr (Or.inl ⟨q, rfl, Or.inr rfl⟩)
    | wire p =>
      cases y with
      | const e =>
        cases e
        · exact Or.inl ⟨_, rfl⟩
        · exact Or.inr (Or.inl ⟨p, rfl, Or.inl rfl⟩)
      | wire q =>
        by_cases hpq : p = q
        · subst hpq
          refine Or.inr (Or.inl ⟨p, ?_, Or.inl rfl⟩)
          simp [simpGate, wiresSame]
        · refine Or.inr (Or.inr ⟨p, q, ?_, rfl, rfl, hpq⟩)
          simp [simpGate, wiresTwo p q hpq]
  · subst h
    cases x with
    | const c =>
      cases y with
      | const e => cases c <;> cases e <;> exact Or.inl ⟨_, rfl⟩
      | wire q =>
        cases c
        · exact Or.inr (Or.inl ⟨q, rfl, Or.inr rfl⟩)
        · exact Or.inl ⟨_, rfl⟩
    | wire p =>
      cases y with
      | const e =>
        cases e
        · exact Or.inr (Or.inl ⟨p, rfl, Or.inl rfl⟩)
        · exact Or.inl ⟨_, rfl⟩
      | wire q =>
        by_cases hpq : p = q
        · subst hpq
          refine Or.inr (Or.inl ⟨p, ?_, Or.inl rfl⟩)
          simp [simpGate, wiresSame]
        · refine Or.inr (Or.inr ⟨p, q, ?_, rfl, rfl, hpq⟩)
          simp [simpGate, wiresTwo p q hpq]

def cls (V : List Val) (n u : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun w => V.getD w (Val.const false) = Val.wire u)

def rd (V : List Val) (n u : ℕ) (g : Gate) : Bool :=
  g.inputs.any (fun w => decide (w < n ∧ V.getD w (Val.const false) = Val.wire u))

def rk (K : List Gate) (u : ℕ) : ℕ := K.countP (fun g => decide (u ∈ g.inputs))

def ot (V : List Val) (n out u : ℕ) : ℕ :=
  if out < n ∧ V.getD out (Val.const false) = Val.wire u then 1 else 0

theorem getOld (V : List Val) (v : Val) (w : ℕ) (h : w < V.length) :
    (V ++ [v]).getD w (Val.const false) = V.getD w (Val.const false) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getNew (V : List Val) (v : Val) :
    (V ++ [v]).getD V.length (Val.const false) = v := by
  simp [List.getD_eq_getElem?_getD]

theorem clsSucc (V : List Val) (v : Val) (u : ℕ) (ρ : ℕ → ℕ) :
    ∑ w ∈ cls (V ++ [v]) (V.length + 1) u, (ρ w - 1) =
      ∑ w ∈ cls V V.length u, (ρ w - 1) + (if v = Val.wire u then ρ V.length - 1 else 0) := by
  have h1 : cls (V ++ [v]) (V.length + 1) u =
      if v = Val.wire u then insert V.length (cls V V.length u) else cls V V.length u := by
    ext w
    by_cases hv : v = Val.wire u
    · rw [ifPos hv]
      simp only [cls, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      constructor
      · rintro ⟨hw, hval⟩
        by_cases hwl : w = V.length
        · exact Or.inl hwl
        · have hlt : w < V.length := by omega
          rw [getOld V v w hlt] at hval
          exact Or.inr ⟨hlt, hval⟩
      · rintro (hw | ⟨hw, hval⟩)
        · subst hw
          exact ⟨Nat.lt_succ_self _, by rw [getNew]; exact hv⟩
        · exact ⟨Nat.lt_succ_of_lt hw, by rw [getOld V v w hw]; exact hval⟩
    · rw [ifNeg hv]
      simp only [cls, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hw, hval⟩
        by_cases hwl : w = V.length
        · subst hwl
          rw [getNew] at hval
          exact absurd hval hv
        · have hlt : w < V.length := by omega
          rw [getOld V v w hlt] at hval
          exact ⟨hlt, hval⟩
      · rintro ⟨hw, hval⟩
        exact ⟨Nat.lt_succ_of_lt hw, by rw [getOld V v w hw]; exact hval⟩
  rw [h1]
  by_cases hv : v = Val.wire u
  · rw [ifPos hv, ifPos hv, Finset.sum_insert, Nat.add_comm]
    simp [cls]
  · rw [ifNeg hv, ifNeg hv, Nat.add_zero]

theorem countOr {α : Type} (p q r : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = true → q x = true ∨ r x = true) :
    l.countP p ≤ l.countP q + l.countP r := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    have ha := h a (List.mem_cons_self)
    cases hpa : p a <;> cases hqa : q a <;> cases hra : r a
    all_goals first
      | (exfalso; have hh := ha hpa; rw [hqa, hra] at hh; simp at hh; done)
      | (simp [hpa, hqa, hra]; omega)

theorem otOld (V : List Val) (v : Val) (out u : ℕ) (h : out < V.length) :
    ot (V ++ [v]) (V.length + 1) out u = ot V V.length out u := by
  simp [ot, h, Nat.lt_succ_of_lt h]

theorem otNew (V : List Val) (v : Val) (u : ℕ) :
    ot (V ++ [v]) (V.length + 1) V.length u = if v = Val.wire u then 1 else 0 := by
  simp [ot]

theorem otBig (V : List Val) (n out u : ℕ) (h : ¬ out < n) : ot V n out u = 0 := by
  unfold ot
  exact ifNeg (fun hh => h hh.1) _ _

theorem otLe (V : List Val) (n out u : ℕ) : ot V n out u ≤ 1 := by
  unfold ot
  split <;> omega

theorem tailBound (V : List Val) (v : Val) (u out : ℕ) (ρ : ℕ → ℕ) (suf : List Gate)
    (hρ : suf.countP (fun g => decide (V.length ∈ g.inputs)) + (if out = V.length then 1 else 0) ≤
      ρ V.length) :
    suf.countP (rd (V ++ [v]) (V.length + 1) u) + ot (V ++ [v]) (V.length + 1) out u ≤
      suf.countP (rd V V.length u) + ot V V.length out u +
        (if v = Val.wire u then ρ V.length else 0) := by
  by_cases hv : v = Val.wire u
  · rw [ifPos hv]
    have h1 : suf.countP (rd (V ++ [v]) (V.length + 1) u) ≤
        suf.countP (rd V V.length u) + suf.countP (fun g => decide (V.length ∈ g.inputs)) := by
      apply countOr
      intro g _ hg
      simp only [rd, List.any_eq_true, decide_eq_true_eq] at hg ⊢
      obtain ⟨w, hw, hlt, hval⟩ := hg
      by_cases hwl : w = V.length
      · subst hwl
        exact Or.inr hw
      · have hlt' : w < V.length := by omega
        rw [getOld V v w hlt'] at hval
        exact Or.inl ⟨w, hw, hlt', hval⟩
    have h2 : ot (V ++ [v]) (V.length + 1) out u ≤
        ot V V.length out u + (if out = V.length then 1 else 0) := by
      by_cases ho : out = V.length
      · rw [ifPos ho]
        have := otLe (V ++ [v]) (V.length + 1) out u
        omega
      · rw [ifNeg ho]
        by_cases hlt : out < V.length
        · have := otOld V v out u hlt
          omega
        · have := otBig (V ++ [v]) (V.length + 1) out u (by omega)
          omega
    omega
  · rw [ifNeg hv, Nat.add_zero]
    have h1 : suf.countP (rd (V ++ [v]) (V.length + 1) u) ≤ suf.countP (rd V V.length u) := by
      apply List.countP_mono_left
      intro g _ hg
      simp only [rd, List.any_eq_true, decide_eq_true_eq] at hg ⊢
      obtain ⟨w, hw, hlt, hval⟩ := hg
      by_cases hwl : w = V.length
      · subst hwl
        rw [getNew] at hval
        exact absurd hval hv
      · have hlt' : w < V.length := by omega
        rw [getOld V v w hlt'] at hval
        exact ⟨w, hw, hlt', hval⟩
    have h2 : ot (V ++ [v]) (V.length + 1) out u ≤ ot V V.length out u := by
      by_cases hlt : out < V.length
      · rw [otOld V v out u hlt]
      · by_cases ho : out = V.length
        · subst ho
          rw [otNew, ifNeg hv]
          exact Nat.zero_le _
        · rw [otBig (V ++ [v]) (V.length + 1) out u (by omega)]
          exact Nat.zero_le _
    omega

theorem stepValEq (N : ℕ) (st : List Gate × List Val) (g : Gate) (v : Val)
    (h : simpGate g.op (g.inputs.map fun i => st.2.getD i (Val.const false)) = Step.val v) :
    passStep N st g = (st.1, st.2 ++ [v]) := by
  unfold passStep
  rw [h]

theorem stepKeepEq (N : ℕ) (st : List Gate × List Val) (g : Gate) (op : GateOp) (ws : List ℕ)
    (h : simpGate g.op (g.inputs.map fun i => st.2.getD i (Val.const false)) = Step.keep op ws) :
    passStep N st g = (st.1 ++ [⟨op, ws⟩], st.2 ++ [Val.wire (N + st.1.length)]) := by
  unfold passStep
  rw [h]

def Inv (ρ : ℕ → ℕ) (out : ℕ) (K : List Gate) (V : List Val) (suf : List Gate) : Prop :=
  ∀ u, rk K u + suf.countP (rd V V.length u) + ot V V.length out u ≤
    1 + ∑ w ∈ cls V V.length u, (ρ w - 1)

def Good (N : ℕ) (K : List Gate) (V : List Val) : Prop :=
  (∀ w u, V.getD w (Val.const false) = Val.wire u → u < N + K.length) ∧
  (∀ i, ∀ x ∈ (K.getD i ⟨GateOp.or, []⟩).inputs, x < N + i)

theorem stepU (ρ : ℕ → ℕ) (out : ℕ) (V : List Val) (v : Val) (u : ℕ) (suf : List Gate)
    (hρ : suf.countP (fun g => decide (V.length ∈ g.inputs)) + (if out = V.length then 1 else 0) ≤
      ρ V.length) :
    suf.countP (rd (V ++ [v]) (V ++ [v]).length u) + ot (V ++ [v]) (V ++ [v]).length out u ≤
        suf.countP (rd V V.length u) + ot V V.length out u +
          (if v = Val.wire u then ρ V.length else 0) ∧
      ∑ w ∈ cls (V ++ [v]) (V ++ [v]).length u, (ρ w - 1) =
        ∑ w ∈ cls V V.length u, (ρ w - 1) + (if v = Val.wire u then ρ V.length - 1 else 0) := by
  have e : (V ++ [v]).length = V.length + 1 := by simp
  rw [e]
  exact ⟨tailBound V v u out ρ suf hρ, clsSucc V v u ρ⟩

theorem valsAppend (V : List Val) (v : Val) (w u : ℕ)
    (h : (V ++ [v]).getD w (Val.const false) = Val.wire u) :
    (w < V.length ∧ V.getD w (Val.const false) = Val.wire u) ∨ v = Val.wire u := by
  by_cases hlt : w < V.length
  · rw [getOld V v w hlt] at h
    exact Or.inl ⟨hlt, h⟩
  · by_cases he : w = V.length
    · subst he
      rw [getNew] at h
      exact Or.inr h
    · have hbig : (V ++ [v]).length ≤ w := by
        simp
        omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hbig] at h
      exact absurd h (by simp)

theorem rdHead (V : List Val) (g : Gate) (a b u : ℕ) (hi : g.inputs = [a, b])
    (ha : a < V.length) (hb : b < V.length)
    (h : V.getD a (Val.const false) = Val.wire u ∨ V.getD b (Val.const false) = Val.wire u) :
    rd V V.length u g = true := by
  simp only [rd, hi, List.any_eq_true, decide_eq_true_eq]
  rcases h with h | h
  · exact ⟨a, by simp, ha, h⟩
  · exact ⟨b, by simp, hb, h⟩

theorem rkZero (N : ℕ) (K : List Gate) (V : List Val) (hG : Good N K V) : rk K (N + K.length) = 0 := by
  unfold rk
  rw [List.countP_eq_zero]
  intro g hg hu
  obtain ⟨i, hi, hgi⟩ := List.mem_iff_getElem.mp hg
  have h1 := hG.2 i (N + K.length)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hgi] at h1
  have h2 := h1 (by simpa using hu)
  omega

theorem rkSnoc (K : List Gate) (g : Gate) (u : ℕ) :
    rk (K ++ [g]) u = rk K u + (if u ∈ g.inputs then 1 else 0) := by
  simp [rk, List.countP_append]

theorem step (N out : ℕ) (ρ : ℕ → ℕ) (K : List Gate) (V : List Val) (g : Gate) (suf : List Gate)
    (a b : ℕ) (hop : g.op = GateOp.and ∨ g.op = GateOp.or) (hi : g.inputs = [a, b])
    (ha : a < V.length) (hb : b < V.length)
    (hρ : suf.countP (fun g' => decide (V.length ∈ g'.inputs)) + (if out = V.length then 1 else 0) ≤
      ρ V.length)
    (hG : Good N K V) (h : Inv ρ out K V (g :: suf)) :
    Inv ρ out (passStep N (K, V) g).1 (passStep N (K, V) g).2 suf ∧
      Good N (passStep N (K, V) g).1 (passStep N (K, V) g).2 := by
  have hs : (g.inputs.map fun i => V.getD i (Val.const false)) =
      [V.getD a (Val.const false), V.getD b (Val.const false)] := by
    rw [hi]
    rfl
  rcases classify g.op hop (V.getD a (Val.const false)) (V.getD b (Val.const false)) with
    ⟨c, hc⟩ | ⟨p, hp, hxy⟩ | ⟨p, q, hk, hx, hy, hpq⟩
  · have e := stepValEq N (K, V) g (Val.const c)
      (show simpGate g.op (g.inputs.map fun i => V.getD i (Val.const false)) = _ from by rw [hs]; exact hc)
    rw [e]
    constructor
    · intro u
      have hu := h u
      rw [List.countP_cons] at hu
      obtain ⟨t1, t2⟩ := stepU ρ out V (Val.const c) u suf hρ
      have hne : ¬ (Val.const c = Val.wire u) := by simp
      rw [ifNeg hne] at t1 t2
      show rk K u + suf.countP (rd (V ++ [Val.const c]) (V ++ [Val.const c]).length u) +
        ot (V ++ [Val.const c]) (V ++ [Val.const c]).length out u ≤
          1 + ∑ w ∈ cls (V ++ [Val.const c]) (V ++ [Val.const c]).length u, (ρ w - 1)
      omega
    · refine ⟨?_, hG.2⟩
      intro w u hw
      rcases valsAppend V (Val.const c) w u hw with ⟨_, h1⟩ | h1
      · exact hG.1 w u h1
      · exact absurd h1 (by simp)
  · have e := stepValEq N (K, V) g (Val.wire p)
      (show simpGate g.op (g.inputs.map fun i => V.getD i (Val.const false)) = _ from by rw [hs]; exact hp)
    rw [e]
    constructor
    · intro u
      have hu := h u
      rw [List.countP_cons] at hu
      obtain ⟨t1, t2⟩ := stepU ρ out V (Val.wire p) u suf hρ
      show rk K u + suf.countP (rd (V ++ [Val.wire p]) (V ++ [Val.wire p]).length u) +
        ot (V ++ [Val.wire p]) (V ++ [Val.wire p]).length out u ≤
          1 + ∑ w ∈ cls (V ++ [Val.wire p]) (V ++ [Val.wire p]).length u, (ρ w - 1)
      by_cases hpu : p = u
      · subst hpu
        rw [ifPos rfl] at t1 t2
        rw [rdHead V g a b p hi ha hb hxy, ifPos rfl] at hu
        omega
      · have hne : ¬ (Val.wire p = Val.wire u) := by simpa using hpu
        rw [ifNeg hne] at t1 t2
        omega
    · refine ⟨?_, hG.2⟩
      intro w u hw
      rcases valsAppend V (Val.wire p) w u hw with ⟨_, h1⟩ | h1
      · exact hG.1 w u h1
      · have hpu : p = u := by simpa using h1
        subst hpu
        rcases hxy with h2 | h2
        · exact hG.1 a p h2
        · exact hG.1 b p h2
  · have e := stepKeepEq N (K, V) g g.op [p, q]
      (show simpGate g.op (g.inputs.map fun i => V.getD i (Val.const false)) = _ from by rw [hs]; exact hk)
    rw [e]
    have hpl : p < N + K.length := hG.1 a p hx
    have hql : q < N + K.length := hG.1 b q hy
    constructor
    · intro u
      have hu := h u
      rw [List.countP_cons] at hu
      obtain ⟨t1, t2⟩ := stepU ρ out V (Val.wire (N + K.length)) u suf hρ
      show rk (K ++ [⟨g.op, [p, q]⟩]) u +
        suf.countP (rd (V ++ [Val.wire (N + K.length)]) (V ++ [Val.wire (N + K.length)]).length u) +
        ot (V ++ [Val.wire (N + K.length)]) (V ++ [Val.wire (N + K.length)]).length out u ≤
          1 + ∑ w ∈ cls (V ++ [Val.wire (N + K.length)]) (V ++ [Val.wire (N + K.length)]).length u, (ρ w - 1)
      rw [rkSnoc]
      by_cases hus : N + K.length = u
      · subst hus
        rw [ifPos rfl] at t1 t2
        have z1 : rk K (N + K.length) = 0 := rkZero N K V hG
        have z2 : suf.countP (rd V V.length (N + K.length)) = 0 := by
          rw [List.countP_eq_zero]
          intro g' _ hg'
          simp only [rd, List.any_eq_true, decide_eq_true_eq] at hg'
          obtain ⟨w, _, _, hval⟩ := hg'
          have := hG.1 w _ hval
          omega
        have z3 : ot V V.length out (N + K.length) = 0 := by
          unfold ot
          apply ifNeg
          intro hh
          have := hG.1 out _ hh.2
          omega
        have z4 : (if N + K.length ∈ ({ op := g.op, inputs := [p, q] } : Gate).inputs then 1 else 0) = 0 := by
          apply ifNeg
          intro hh
          simp at hh
          omega
        rw [z4]
        omega
      · have hne : ¬ (Val.wire (N + K.length) = Val.wire u) := by simpa using hus
        rw [ifNeg hne] at t1 t2
        by_cases hm : u ∈ ({ op := g.op, inputs := [p, q] } : Gate).inputs
        · rw [ifPos hm]
          have hr : rd V V.length u g = true := by
            apply rdHead V g a b u hi ha hb
            simp at hm
            rcases hm with hm | hm
            · subst hm
              exact Or.inl hx
            · subst hm
              exact Or.inr hy
          rw [hr, ifPos rfl] at hu
          omega
        · rw [ifNeg hm]
          omega
    · show Good N (K ++ [⟨g.op, [p, q]⟩]) (V ++ [Val.wire (N + K.length)])
      constructor
      · intro w u hw
        rw [List.length_append, List.length_singleton]
        rcases valsAppend V (Val.wire (N + K.length)) w u hw with ⟨_, h1⟩ | h1
        · have := hG.1 w u h1
          omega
        · have hpu : N + K.length = u := by simpa using h1
          omega
      · intro i x hx'
        by_cases hlt : i < K.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD] at hx'
          exact hG.2 i x hx'
        · by_cases he : i = K.length
          · subst he
            simp [List.getD_eq_getElem?_getD] at hx'
            omega
          · have hbig : (K ++ [({ op := g.op, inputs := [p, q] } : Gate)]).length ≤ i := by
              simp
              omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hbig] at hx'
            simp at hx'

theorem stepLen2 (N : ℕ) (st : List Gate × List Val) (g : Gate) :
    (passStep N st g).2.length = st.2.length + 1 := by
  unfold passStep
  split <;> simp

theorem passInv (N out : ℕ) (ρ : ℕ → ℕ) : ∀ (suf : List Gate) (K : List Gate) (V : List Val),
    (∀ k < suf.length,
      ((suf.getD k ⟨GateOp.or, []⟩).op = GateOp.and ∨ (suf.getD k ⟨GateOp.or, []⟩).op = GateOp.or) ∧
      ∃ a b, (suf.getD k ⟨GateOp.or, []⟩).inputs = [a, b] ∧ a < V.length + k ∧ b < V.length + k) →
    (∀ k < suf.length,
      (suf.drop (k + 1)).countP (fun g' => decide (V.length + k ∈ g'.inputs)) +
        (if out = V.length + k then 1 else 0) ≤ ρ (V.length + k)) →
    Good N K V → Inv ρ out K V suf →
    Inv ρ out (suf.foldl (passStep N) (K, V)).1 (suf.foldl (passStep N) (K, V)).2 [] ∧
      Good N (suf.foldl (passStep N) (K, V)).1 (suf.foldl (passStep N) (K, V)).2 ∧
      (suf.foldl (passStep N) (K, V)).2.length = V.length + suf.length := by
  intro suf
  induction suf with
  | nil =>
    intro K V _ _ hG hI
    exact ⟨hI, hG, rfl⟩
  | cons g suf ih =>
    intro K V h1 h2 hG hI
    have h10 := h1 0 (Nat.succ_pos _)
    simp only [List.getD_cons_zero, Nat.add_zero] at h10
    obtain ⟨hop, a, b, hi, ha, hb⟩ := h10
    have h20 := h2 0 (Nat.succ_pos _)
    simp only [Nat.add_zero, Nat.zero_add, List.drop_succ_cons, List.drop_zero] at h20
    obtain ⟨hI', hG'⟩ := step N out ρ K V g suf a b hop hi ha hb h20 hG hI
    have hl : (passStep N (K, V) g).2.length = V.length + 1 := stepLen2 N (K, V) g
    have r := ih (passStep N (K, V) g).1 (passStep N (K, V) g).2
      (by
        intro k hk
        have h := h1 (k + 1) (Nat.succ_lt_succ hk)
        simp only [List.getD_cons_succ] at h
        have e : V.length + (k + 1) = V.length + 1 + k := by omega
        rw [e] at h
        rw [hl]
        exact h)
      (by
        intro k hk
        have h := h2 (k + 1) (Nat.succ_lt_succ hk)
        simp only [List.drop_succ_cons] at h
        have e : V.length + (k + 1) = V.length + 1 + k := by omega
        rw [e] at h
        rw [hl]
        exact h)
      hG' hI'
    rw [hl] at r
    refine ⟨r.1, r.2.1, ?_⟩
    have r3 : (suf.foldl (passStep N) (passStep N (K, V) g)).2.length = V.length + 1 + suf.length := r.2.2
    rw [List.length_cons]
    show (suf.foldl (passStep N) (passStep N (K, V) g)).2.length = V.length + (suf.length + 1)
    omega

theorem initLen (N : ℕ) (rho : ℕ → Option Bool) : (initVals N rho).length = N := by
  simp [initVals]

theorem initWire (N : ℕ) (rho : ℕ → Option Bool) (w u : ℕ)
    (h : (initVals N rho).getD w (Val.const false) = Val.wire u) : w = u ∧ u < N := by
  unfold initVals at h
  rw [List.getD_eq_getElem?_getD] at h
  by_cases hw : w < N
  · rw [List.getElem?_map, List.getElem?_range hw] at h
    simp only [Option.map_some, Option.getD_some] at h
    split at h
    · exact absurd h (by simp)
    · have e : w = u := by simpa using h
      exact ⟨e, by omega⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at h
    exact absurd h (by simp)

theorem initInv (N out : ℕ) (rho : ℕ → Option Bool) (gs : List Gate) :
    Inv (readers gs (some out)) out [] (initVals N rho) gs := by
  intro u
  have hr : readers gs (some out) u =
      (gs.filter fun g => decide (u ∈ g.inputs)).length + if some out = some u then 1 else 0 := rfl
  have hk : rk [] u = 0 := rfl
  have hc : gs.countP (rd (initVals N rho) (initVals N rho).length u) ≤
      (gs.filter fun g => decide (u ∈ g.inputs)).length := by
    rw [← List.countP_eq_length_filter]
    apply List.countP_mono_left
    intro g _ hg
    simp only [rd, List.any_eq_true, decide_eq_true_eq] at hg ⊢
    obtain ⟨w, hw, _, hval⟩ := hg
    have e := (initWire N rho w u hval).1
    subst e
    exact hw
  have ho : ot (initVals N rho) (initVals N rho).length out u ≤ if some out = some u then 1 else 0 := by
    unfold ot
    split
    · next hh =>
      have e := (initWire N rho out u hh.2).1
      subst e
      simp
    · exact Nat.zero_le _
  by_cases hu : (initVals N rho).getD u (Val.const false) = Val.wire u
  · have hmem : u ∈ cls (initVals N rho) (initVals N rho).length u := by
      have hlt := (initWire N rho u u hu).2
      unfold cls
      rw [Finset.mem_filter, Finset.mem_range, initLen]
      exact ⟨hlt, hu⟩
    have hsum : readers gs (some out) u - 1 ≤
        ∑ w ∈ cls (initVals N rho) (initVals N rho).length u, (readers gs (some out) w - 1) :=
      Finset.single_le_sum (f := fun w => readers gs (some out) w - 1) (fun _ _ => Nat.zero_le _) hmem
    omega
  · have z1 : gs.countP (rd (initVals N rho) (initVals N rho).length u) = 0 := by
      rw [List.countP_eq_zero]
      intro g _ hg
      simp only [rd, List.any_eq_true, decide_eq_true_eq] at hg
      obtain ⟨w, _, _, hval⟩ := hg
      have e := (initWire N rho w u hval).1
      subst e
      exact hu hval
    have z2 : ot (initVals N rho) (initVals N rho).length out u = 0 := by
      unfold ot
      apply ifNeg
      intro hh
      have e := (initWire N rho out u hh.2).1
      subst e
      exact hu hh.2
    omega

theorem classBound (N : ℕ) (C : Circuit) (rho : ℕ → Option Bool) (hF : IsFolded N C) :
    Inv (readers C.gates (some C.output)) C.output (pass N rho C).1 (pass N rho C).2 [] ∧
      Good N (pass N rho C).1 (pass N rho C).2 ∧
      (pass N rho C).2.length = N + C.gates.length := by
  have r := passInv N C.output (readers C.gates (some C.output)) C.gates [] (initVals N rho)
    (by
      intro k hk
      obtain ⟨hop, hlen, _, hin, _⟩ := hF.2 k hk
      refine ⟨hop, ?_⟩
      obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
      rw [initLen]
      exact ⟨a, b, hab, hin a (by rw [hab]; simp), hin b (by rw [hab]; simp)⟩)
    (by
      intro k _
      rw [initLen]
      have h1 : (C.gates.drop (k + 1)).countP (fun g' => decide (N + k ∈ g'.inputs)) ≤
          (C.gates.filter fun g => decide (N + k ∈ g.inputs)).length := by
        rw [← List.countP_eq_length_filter]
        exact List.Sublist.countP_le (List.drop_sublist _ _)
      have h2 : (if C.output = N + k then 1 else 0) = (if some C.output = some (N + k) then 1 else 0) := by
        simp
      have hr : readers C.gates (some C.output) (N + k) =
          (C.gates.filter fun g => decide (N + k ∈ g.inputs)).length +
            if some C.output = some (N + k) then 1 else 0 := rfl
      omega)
    (by
      constructor
      · intro w u hw
        have := (initWire N rho w u hw).2
        omega
      · intro i x hx
        simp at hx)
    (initInv N C.output rho C.gates)
  rw [initLen] at r
  exact r

theorem extraSum (V : List Val) (n M : ℕ) (ρ R : ℕ → ℕ)
    (hI : ∀ u, R u - 1 ≤ ∑ w ∈ cls V n u, (ρ w - 1)) :
    ∑ u ∈ Finset.range M, (R u - 1) ≤
      ∑ w ∈ Finset.range n,
        (if (∃ c, V.getD w (Val.const false) = Val.const c) then 0 else ρ w - 1) := by
  have inner : ∀ w, ∑ u ∈ Finset.range M,
      (if V.getD w (Val.const false) = Val.wire u then ρ w - 1 else 0) ≤
        (if (∃ c, V.getD w (Val.const false) = Val.const c) then 0 else ρ w - 1) := by
    intro w
    cases hv : V.getD w (Val.const false) with
    | const c =>
      rw [ifPos ⟨c, rfl⟩]
      apply Nat.le_of_eq
      apply Finset.sum_eq_zero
      intro u _
      exact ifNeg (by simp) _ _
    | wire u' =>
      have hne : ¬ (∃ c, Val.wire u' = Val.const c) := by
        rintro ⟨c, hc⟩
        cases hc
      rw [ifNeg hne]
      simp only [Val.wire.injEq]
      rw [Finset.sum_ite_eq (Finset.range M) u' (fun _ => ρ w - 1)]
      split
      · exact Nat.le_refl _
      · exact Nat.zero_le _
  calc ∑ u ∈ Finset.range M, (R u - 1)
      ≤ ∑ u ∈ Finset.range M, ∑ w ∈ cls V n u, (ρ w - 1) := Finset.sum_le_sum (fun u _ => hI u)
    _ = ∑ u ∈ Finset.range M, ∑ w ∈ Finset.range n,
          (if V.getD w (Val.const false) = Val.wire u then ρ w - 1 else 0) := by
        unfold cls
        simp only [Finset.sum_filter]
    _ = ∑ w ∈ Finset.range n, ∑ u ∈ Finset.range M,
          (if V.getD w (Val.const false) = Val.wire u then ρ w - 1 else 0) := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum (fun w _ => inner w)

theorem extraPass (N : ℕ) (C : Circuit) (rho : ℕ → Option Bool) (hF : IsFolded N C) (u0 : ℕ)
    (h0 : (pass N rho C).2.getD C.output (Val.const false) = Val.wire u0) :
    extra N (pass N rho C).1 (some u0) ≤
      ∑ w ∈ Finset.range (N + C.gates.length),
        (if (∃ c, (pass N rho C).2.getD w (Val.const false) = Val.const c) then 0
          else readers C.gates (some C.output) w - 1) := by
  obtain ⟨hI, _, hl⟩ := classBound N C rho hF
  unfold extra
  apply extraSum
  intro u
  have h := hI u
  rw [hl] at h
  have hr : readers (pass N rho C).1 (some u0) u =
      ((pass N rho C).1.filter fun g => decide (u ∈ g.inputs)).length +
        if some u0 = some u then 1 else 0 := rfl
  have hk : rk (pass N rho C).1 u = ((pass N rho C).1.filter fun g => decide (u ∈ g.inputs)).length := by
    unfold rk
    rw [List.countP_eq_length_filter]
  have ho : (if some u0 = some u then 1 else 0) ≤
      ot (pass N rho C).2 (N + C.gates.length) C.output u := by
    by_cases hu : u0 = u
    · subst hu
      have hcnd : C.output < N + C.gates.length ∧
          (pass N rho C).2.getD C.output (Val.const false) = Val.wire u0 := ⟨hF.1, h0⟩
      unfold ot
      rw [ifPos hcnd]
      split <;> omega
    · rw [ifNeg (by simpa using hu)]
      exact Nat.zero_le _
  have hz : ([] : List Gate).countP (rd (pass N rho C).2 (N + C.gates.length) u) = 0 := rfl
  omega

theorem extraWeak (N : ℕ) (C : Circuit) (rho : ℕ → Option Bool) (hF : IsFolded N C) (u0 : ℕ)
    (h0 : (pass N rho C).2.getD C.output (Val.const false) = Val.wire u0) :
    extra N (pass N rho C).1 (some u0) ≤ circuitExtra N C := by
  refine Nat.le_trans (extraPass N C rho hF u0 h0) ?_
  unfold circuitExtra extra
  apply Finset.sum_le_sum
  intro w _
  split
  · exact Nat.zero_le _
  · exact Nat.le_refl _

theorem extraStrict (N : ℕ) (C : Circuit) (rho : ℕ → Option Bool) (hF : IsFolded N C) (u0 : ℕ)
    (h0 : (pass N rho C).2.getD C.output (Val.const false) = Val.wire u0)
    (w0 : ℕ) (hw : w0 < N + C.gates.length) (h2 : 2 ≤ readers C.gates (some C.output) w0)
    (hc : ∃ c, (pass N rho C).2.getD w0 (Val.const false) = Val.const c) :
    extra N (pass N rho C).1 (some u0) + 1 ≤ circuitExtra N C := by
  refine Nat.lt_of_le_of_lt (extraPass N C rho hF u0 h0) ?_
  unfold circuitExtra extra
  apply Finset.sum_lt_sum
  · intro w _
    split
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  · refine ⟨w0, Finset.mem_range.mpr hw, ?_⟩
    rw [ifPos hc]
    omega

def cnt (keep : ℕ → Bool) (j : ℕ) : ℕ := ((List.range j).filter keep).length

theorem cntSucc (keep : ℕ → Bool) (j : ℕ) :
    cnt keep (j + 1) = cnt keep j + (if keep j = true then 1 else 0) := by
  unfold cnt
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : keep j <;> simp [h]

theorem cntMono (keep : ℕ → Bool) (a b : ℕ) (h : a ≤ b) : cnt keep a ≤ cnt keep b := by
  induction b with
  | zero =>
    have e : a = 0 := by omega
    rw [e]
  | succ b ih =>
    by_cases hab : a ≤ b
    · have := ih hab
      have := cntSucc keep b
      omega
    · have e : a = b + 1 := by omega
      rw [e]

theorem cntLt (keep : ℕ → Bool) (a b : ℕ) (hk : keep a = true) (h : a < b) : cnt keep a < cnt keep b := by
  have h1 := cntSucc keep a
  rw [ifPos hk] at h1
  have h2 := cntMono keep (a + 1) b h
  omega

theorem cntSurj (keep : ℕ → Bool) : ∀ (L k : ℕ), k < cnt keep L →
    ∃ j, j < L ∧ keep j = true ∧ cnt keep j = k := by
  intro L
  induction L with
  | zero =>
    intro k hk
    exact absurd hk (by simp [cnt])
  | succ L ih =>
    intro k hk
    have h1 := cntSucc keep L
    by_cases hlt : k < cnt keep L
    · obtain ⟨j, hj, hkj, hc⟩ := ih k hlt
      exact ⟨j, Nat.lt_succ_of_lt hj, hkj, hc⟩
    · by_cases hkl : keep L = true
      · rw [ifPos hkl] at h1
        exact ⟨L, Nat.lt_succ_self _, hkl, by omega⟩
      · rw [ifNeg hkl] at h1
        omega

theorem renumEq (N : ℕ) (keep : ℕ → Bool) (w : ℕ) :
    renum N keep w = if w < N then w else N + cnt keep (w - N) := rfl

def cstep (N : ℕ) (gs : List Gate) (need : Finset ℕ) (j : ℕ) : Finset ℕ :=
  if N + j ∈ need then need ∪ (gs.getD j ⟨GateOp.or, []⟩).inputs.toFinset else need

def cP (N : ℕ) (gs : List Gate) (t : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (List.range t).reverse.foldl (cstep N gs) S

theorem coneEq (N : ℕ) (gs : List Gate) (outs : List Val) :
    coneWires N gs outs = cP N gs gs.length (outWires outs) := rfl

theorem cPsucc (N : ℕ) (gs : List Gate) (t : ℕ) (S : Finset ℕ) :
    cP N gs (t + 1) S = cP N gs t (cstep N gs S t) := by
  simp [cP, List.range_succ]

theorem cstepSub (N : ℕ) (gs : List Gate) (S : Finset ℕ) (j : ℕ) : S ⊆ cstep N gs S j := by
  unfold cstep
  split
  · exact Finset.subset_union_left
  · exact Finset.Subset.refl _

theorem cPsub (N : ℕ) (gs : List Gate) : ∀ (t : ℕ) (S : Finset ℕ), S ⊆ cP N gs t S := by
  intro t
  induction t with
  | zero =>
    intro S
    exact Finset.Subset.refl _
  | succ t ih =>
    intro S
    rw [cPsucc]
    exact Finset.Subset.trans (cstepSub N gs S t) (ih _)

theorem cPhigh (N : ℕ) (gs : List Gate)
    (hE : ∀ i, ∀ x ∈ (gs.getD i ⟨GateOp.or, []⟩).inputs, x < N + i) :
    ∀ (t : ℕ) (S : Finset ℕ) (w : ℕ), w ∈ cP N gs t S → N + t ≤ w → w ∈ S := by
  intro t
  induction t with
  | zero =>
    intro S w hw _
    exact hw
  | succ t ih =>
    intro S w hw hle
    rw [cPsucc] at hw
    have h1 := ih _ w hw (by omega)
    unfold cstep at h1
    split at h1
    · rcases Finset.mem_union.mp h1 with h2 | h2
      · exact h2
      · have := hE t w (List.mem_toFinset.mp h2)
        omega
    · exact h1

theorem cPclosed (N : ℕ) (gs : List Gate)
    (hE : ∀ i, ∀ x ∈ (gs.getD i ⟨GateOp.or, []⟩).inputs, x < N + i) :
    ∀ (t : ℕ) (S : Finset ℕ) (j : ℕ), j < t → N + j ∈ cP N gs t S →
      ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i ∈ cP N gs t S := by
  intro t
  induction t with
  | zero =>
    intro S j hj
    exact absurd hj (Nat.not_lt_zero _)
  | succ t ih =>
    intro S j hj hmem i hi
    rw [cPsucc] at hmem ⊢
    by_cases hjt : j < t
    · exact ih _ j hjt hmem i hi
    · have e : j = t := by omega
      subst e
      have h1 := cPhigh N gs hE j _ (N + j) hmem (Nat.le_refl _)
      have h2 : N + j ∈ S := by
        unfold cstep at h1
        split at h1
        · next hh => exact hh
        · exact h1
      have h3 : i ∈ cstep N gs S j := by
        unfold cstep
        rw [ifPos h2]
        exact Finset.mem_union_right _ (List.mem_toFinset.mpr hi)
      exact cPsub N gs j _ h3

theorem mapGetD (K : List Gate) :
    (List.range K.length).map (fun j => K.getD j ⟨GateOp.or, []⟩) = K := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem pruneExtra (N : ℕ) (K : List Gate) (u0 : ℕ)
    (hE : ∀ i, ∀ x ∈ (K.getD i ⟨GateOp.or, []⟩).inputs, x < N + i) :
    extra N (prune N ⟨K, [Val.wire u0]⟩).gates (foldedOut (prune N ⟨K, [Val.wire u0]⟩)) ≤
      extra N K (some u0) := by
  have hneed : ∀ x, x ∈ coneWires N K [Val.wire u0] ↔ x ∈ cP N K K.length (outWires [Val.wire u0]) := by
    intro x
    rw [coneEq]
  generalize hkeep : (fun j : ℕ => decide (N + j ∈ coneWires N K [Val.wire u0])) = keep
  have hkp : ∀ j, keep j = true ↔ N + j ∈ cP N K K.length (outWires [Val.wire u0]) := by
    intro j
    rw [← hkeep]
    simp only [decide_eq_true_eq]
    exact hneed _
  have hg : (prune N ⟨K, [Val.wire u0]⟩).gates =
      ((List.range K.length).filter keep).map (fun j =>
        (⟨(K.getD j ⟨GateOp.or, []⟩).op, (K.getD j ⟨GateOp.or, []⟩).inputs.map (renum N keep)⟩ : Gate)) := by
    rw [← hkeep]
    rfl
  have ho : foldedOut (prune N ⟨K, [Val.wire u0]⟩) = some (renum N keep u0) := by
    rw [← hkeep]
    rfl
  rw [hg, ho]
  have hu0n : u0 ∈ cP N K K.length (outWires [Val.wire u0]) := by
    apply cPsub
    simp [outWires, Val.wireOf]
  have inS : ∀ x, x ∈ cP N K K.length (outWires [Val.wire u0]) → x < N ∨ keep (x - N) = true := by
    intro x hx
    by_cases hxn : x < N
    · exact Or.inl hxn
    · right
      rw [hkp]
      have e : N + (x - N) = x := by omega
      rw [e]
      exact hx
  have rinj : ∀ x y, (x < N ∨ keep (x - N) = true) → (y < N ∨ keep (y - N) = true) →
      renum N keep x = renum N keep y → x = y := by
    intro x y hx hy hxy
    rw [renumEq, renumEq] at hxy
    by_cases hxn : x < N
    · rw [ifPos hxn] at hxy
      by_cases hyn : y < N
      · rw [ifPos hyn] at hxy
        exact hxy
      · rw [ifNeg hyn] at hxy
        omega
    · rw [ifNeg hxn] at hxy
      by_cases hyn : y < N
      · rw [ifPos hyn] at hxy
        omega
      · rw [ifNeg hyn] at hxy
        have kx : keep (x - N) = true := by
          rcases hx with h | h
          · exact absurd h hxn
          · exact h
        have ky : keep (y - N) = true := by
          rcases hy with h | h
          · exact absurd h hyn
          · exact h
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · have := cntLt keep (x - N) (y - N) kx (by omega)
          omega
        · have := cntLt keep (y - N) (x - N) ky (by omega)
          omega
  have hd : ∀ w, w < N + K.length → (w < N ∨ keep (w - N) = true) →
      readers (((List.range K.length).filter keep).map (fun j =>
        (⟨(K.getD j ⟨GateOp.or, []⟩).op, (K.getD j ⟨GateOp.or, []⟩).inputs.map (renum N keep)⟩ : Gate)))
        (some (renum N keep u0)) (renum N keep w) ≤ readers K (some u0) w := by
    intro w _ hwS
    unfold readers
    have h1 : ((((List.range K.length).filter keep).map (fun j =>
        (⟨(K.getD j ⟨GateOp.or, []⟩).op, (K.getD j ⟨GateOp.or, []⟩).inputs.map (renum N keep)⟩ : Gate))).filter
          fun g => decide (renum N keep w ∈ g.inputs)).length ≤
        (K.filter fun g => decide (w ∈ g.inputs)).length := by
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, List.countP_map]
      have e2 : K.countP (fun g => decide (w ∈ g.inputs)) =
          (List.range K.length).countP ((fun g : Gate => decide (w ∈ g.inputs)) ∘
            (fun j => K.getD j ⟨GateOp.or, []⟩)) := by
        rw [← List.countP_map, mapGetD]
      rw [e2]
      refine Nat.le_trans ?_ (List.Sublist.countP_le
        (List.filter_sublist : ((List.range K.length).filter keep).Sublist (List.range K.length)))
      apply List.countP_mono_left
      intro j hj hp
      rw [List.mem_filter, List.mem_range] at hj
      simp only [Function.comp, decide_eq_true_eq, List.mem_map] at hp ⊢
      obtain ⟨i, hi, hri⟩ := hp
      have hjn : N + j ∈ cP N K K.length (outWires [Val.wire u0]) := (hkp j).mp hj.2
      have hin := cPclosed N K hE K.length _ j hj.1 hjn i hi
      have e := rinj i w (inS i hin) hwS hri
      rw [← e]
      exact hi
    have h2 : (if some (renum N keep u0) = some (renum N keep w) then 1 else 0) ≤
        (if some u0 = some w then 1 else 0) := by
      by_cases hr : renum N keep u0 = renum N keep w
      · have e := rinj u0 w (inS u0 hu0n) hwS hr
        rw [e]
        simp
      · rw [ifNeg (by simpa using hr)]
        exact Nat.zero_le _
    omega
  unfold extra
  rw [List.length_map]
  have hsurj : Finset.range (N + ((List.range K.length).filter keep).length) ⊆
      ((Finset.range (N + K.length)).filter (fun w => w < N ∨ keep (w - N) = true)).image (renum N keep) := by
    intro w' hw'
    rw [Finset.mem_range] at hw'
    rw [Finset.mem_image]
    by_cases hwn : w' < N
    · refine ⟨w', ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, Or.inl hwn⟩
      · rw [renumEq, ifPos hwn]
    · obtain ⟨j, hj, hkj, hc⟩ := cntSurj keep K.length (w' - N) (by
        show w' - N < ((List.range K.length).filter keep).length
        omega)
      refine ⟨N + j, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, Or.inr ?_⟩
        have e : N + j - N = j := by omega
        rw [e]
        exact hkj
      · rw [renumEq, ifNeg (by omega)]
        have e : N + j - N = j := by omega
        rw [e, hc]
        omega
  calc ∑ w ∈ Finset.range (N + ((List.range K.length).filter keep).length),
        (readers (((List.range K.length).filter keep).map (fun j =>
          (⟨(K.getD j ⟨GateOp.or, []⟩).op, (K.getD j ⟨GateOp.or, []⟩).inputs.map (renum N keep)⟩ : Gate)))
          (some (renum N keep u0)) w - 1)
      ≤ ∑ w ∈ ((Finset.range (N + K.length)).filter (fun w => w < N ∨ keep (w - N) = true)).image (renum N keep),
        (readers (((List.range K.length).filter keep).map (fun j =>
          (⟨(K.getD j ⟨GateOp.or, []⟩).op, (K.getD j ⟨GateOp.or, []⟩).inputs.map (renum N keep)⟩ : Gate)))
          (some (renum N keep u0)) w - 1) := Finset.sum_le_sum_of_subset hsurj
    _ = ∑ w ∈ (Finset.range (N + K.length)).filter (fun w => w < N ∨ keep (w - N) = true),
        (readers (((List.range K.length).filter keep).map (fun j =>
          (⟨(K.getD j ⟨GateOp.or, []⟩).op, (K.getD j ⟨GateOp.or, []⟩).inputs.map (renum N keep)⟩ : Gate)))
          (some (renum N keep u0)) (renum N keep w) - 1) := by
        apply Finset.sum_image
        intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_filter] at hx hy
        exact rinj x y hx.2 hy.2 hxy
    _ ≤ ∑ w ∈ (Finset.range (N + K.length)).filter (fun w => w < N ∨ keep (w - N) = true),
        (readers K (some u0) w - 1) := by
        apply Finset.sum_le_sum
        intro w hw
        rw [Finset.mem_filter, Finset.mem_range] at hw
        exact Nat.sub_le_sub_right (hd w hw.1 hw.2) 1
    _ ≤ ∑ w ∈ Finset.range (N + K.length), (readers K (some u0) w - 1) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem foldlKeep (N : ℕ) : ∀ (suf : List Gate) (st : List Gate × List Val) (w : ℕ),
    w < st.2.length →
      (suf.foldl (passStep N) st).2.getD w (Val.const false) = st.2.getD w (Val.const false) := by
  intro suf
  induction suf with
  | nil =>
    intro st w _
    rfl
  | cons g suf ih =>
    intro st w hw
    obtain ⟨v, hv⟩ : ∃ v, (passStep N st g).2 = st.2 ++ [v] := by
      unfold passStep
      split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    rw [List.foldl_cons, ih (passStep N st g) w (by rw [hv]; simp; omega), hv]
    exact getOld st.2 v w hw

theorem zeroConst (N : ℕ) (Z : Finset ℕ) (C : Circuit) (hF : IsFolded N C) (w : ℕ)
    (hw : w < N + C.gates.length) (hz : BecomesZero N Z C w) :
    ∃ c, (pass N (zeroing Z) C).2.getD w (Val.const false) = Val.const c := by
  rcases hz with ⟨hwn, hwz⟩ | ⟨_, hval⟩
  · refine ⟨false, ?_⟩
    have h1 := foldlKeep N C.gates ([], initVals N (zeroing Z)) w (by rw [initLen]; exact hwn)
    have h2 : (initVals N (zeroing Z)).getD w (Val.const false) = Val.const false := by
      simp [initVals, zeroing, List.getD_eq_getElem?_getD, hwn, hwz]
    exact h1.trans h2
  · refine ⟨false, ?_⟩
    have hl := (classBound N C (zeroing Z) hF).2.2
    have hlt : w < (pass N (zeroing Z) C).2.length := by
      rw [hl]
      exact hw
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hval ⊢
    exact hval



def run (N : ℕ) (init : List Val) (gs : List Gate) : List Gate × List Val :=
  gs.foldl (passStep N) ([], init)

theorem passRun (N : ℕ) (rho : ℕ → Option Bool) (C : Circuit) :
    pass N rho C = run N (initVals N rho) C.gates := rfl

theorem runSnoc (N : ℕ) (init : List Val) (gs : List Gate) (g : Gate) :
    run N init (gs ++ [g]) = passStep N (run N init gs) g := by
  simp [run, List.foldl_append]

theorem stepVals (N : ℕ) (st : List Gate × List Val) (g : Gate) :
    ∃ v, (passStep N st g).2 = st.2 ++ [v] := by
  unfold passStep
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem stepLen (N : ℕ) (st : List Gate × List Val) (g : Gate) :
    (passStep N st g).1.length ≤ st.1.length + 1 := by
  unfold passStep
  split
  · exact Nat.le_succ _
  · simp

theorem stepFold (N : ℕ) (st : List Gate × List Val) (g : Gate) (v : Val)
    (h : simpGate g.op (g.inputs.map fun i => st.2.getD i (Val.const false)) = Step.val v) :
    (passStep N st g).1 = st.1 := by
  unfold passStep
  rw [h]

theorem stepKeep (N : ℕ) (st : List Gate × List Val) (g : Gate) (op : GateOp) (ws : List ℕ)
    (h : simpGate g.op (g.inputs.map fun i => st.2.getD i (Val.const false)) = Step.keep op ws) :
    (passStep N st g).1 = st.1 ++ [⟨op, ws⟩] := by
  unfold passStep
  rw [h]


theorem runLen (N : ℕ) (init : List Val) (gs : List Gate) :
    (run N init gs).2.length = init.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    obtain ⟨v, hv⟩ := stepVals N (run N init gs) g
    rw [runSnoc, hv, List.length_append, ih, List.length_append]
    rfl

theorem runKeep (N : ℕ) (init : List Val) (gs : List Gate) (g : Gate) (a : ℕ) (d : Val)
    (ha : a < init.length + gs.length) :
    (run N init (gs ++ [g])).2.getD a d = (run N init gs).2.getD a d := by
  obtain ⟨v, hv⟩ := stepVals N (run N init gs) g
  have hl : a < (run N init gs).2.length := by
    rw [runLen]
    exact ha
  rw [runSnoc, hv, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left hl]

theorem foldAnd (x y : Val) (bit : Bool) (h : x = Val.const bit ∨ y = Val.const bit) :
    ∃ v, simpGate GateOp.and [x, y] = Step.val v := by
  rcases h with h | h
  · subst h
    cases bit
    · cases y with
      | const c => cases c <;> exact ⟨_, rfl⟩
      | wire u => exact ⟨_, rfl⟩
    · cases y with
      | const c => cases c <;> exact ⟨_, rfl⟩
      | wire u => exact ⟨_, rfl⟩
  · subst h
    cases bit
    · cases x with
      | const c => cases c <;> exact ⟨_, rfl⟩
      | wire u => exact ⟨_, rfl⟩
    · cases x with
      | const c => cases c <;> exact ⟨_, rfl⟩
      | wire u => exact ⟨_, rfl⟩

theorem foldOr (x y : Val) (bit : Bool) (h : x = Val.const bit ∨ y = Val.const bit) :
    ∃ v, simpGate GateOp.or [x, y] = Step.val v := by
  rcases h with h | h
  · subst h
    cases bit
    · cases y with
      | const c => cases c <;> exact ⟨_, rfl⟩
      | wire u => exact ⟨_, rfl⟩
    · cases y with
      | const c => cases c <;> exact ⟨_, rfl⟩
      | wire u => exact ⟨_, rfl⟩
  · subst h
    cases bit
    · cases x with
      | const c => cases c <;> exact ⟨_, rfl⟩
      | wire u => exact ⟨_, rfl⟩
    · cases x with
      | const c => cases c <;> exact ⟨_, rfl⟩
      | wire u => exact ⟨_, rfl⟩

def Reader (N : ℕ) (init : List Val) (gs : List Gate) (j : ℕ) : Prop :=
  ∃ g : Gate, gs[j]? = some g ∧ (g.op = GateOp.and ∨ g.op = GateOp.or) ∧
    ∃ a b : ℕ, g.inputs = [a, b] ∧ a < init.length + j ∧ b < init.length + j ∧
      ∃ bit : Bool,
        (run N init gs).2.getD a (Val.const false) = Val.const bit ∨
        (run N init gs).2.getD b (Val.const false) = Val.const bit

theorem readerFolds (N : ℕ) (init : List Val) (gs : List Gate) (g : Gate)
    (h : Reader N init (gs ++ [g]) gs.length) :
    (run N init (gs ++ [g])).1 = (run N init gs).1 := by
  obtain ⟨g', hg', hop, a, b, hi, ha, hb, bit, hbit⟩ := h
  have hgg : g' = g := by
    rw [List.getElem?_concat_length] at hg'
    exact (Option.some.inj hg').symm
  subst hgg
  rw [runKeep N init gs g' a _ ha, runKeep N init gs g' b _ hb] at hbit
  have hstep : ∃ v, simpGate g'.op
      (g'.inputs.map fun i => (run N init gs).2.getD i (Val.const false)) = Step.val v := by
    rw [hi]
    rcases hop with h | h
    · rw [h]
      exact foldAnd _ _ bit hbit
    · rw [h]
      exact foldOr _ _ bit hbit
  obtain ⟨v, hv⟩ := hstep
  rw [runSnoc]
  exact stepFold N _ g' v hv

theorem readerBack (N : ℕ) (init : List Val) (gs : List Gate) (g : Gate) (j : ℕ)
    (hj : j ≠ gs.length) (h : Reader N init (gs ++ [g]) j) : Reader N init gs j := by
  obtain ⟨g', hg', hop, a, b, hi, ha, hb, bit, hbit⟩ := h
  have hjl : j < gs.length := by
    have h1 : j < (gs ++ [g]).length := by
      by_contra hc
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hc)] at hg'
      exact absurd hg' (by simp)
    rw [List.length_append, List.length_singleton] at h1
    omega
  rw [List.getElem?_append_left hjl] at hg'
  have ha' : a < init.length + gs.length := by omega
  have hb' : b < init.length + gs.length := by omega
  rw [runKeep N init gs g a _ ha', runKeep N init gs g b _ hb'] at hbit
  exact ⟨g', hg', hop, a, b, hi, ha, hb, bit, hbit⟩

theorem foldCount (N : ℕ) (init : List Val) : ∀ (gs : List Gate) (marked : Finset ℕ),
    (∀ j ∈ marked, Reader N init gs j) → (run N init gs).1.length + marked.card ≤ gs.length := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro marked hm
    have he : marked = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨g, hg, _⟩ := hm j hj
      rw [List.getElem?_nil] at hg
      exact absurd hg (by simp)
    subst he
    exact Nat.le_refl _
  | append_singleton gs g ih =>
    intro marked hm
    have h0 : ∀ j ∈ marked.erase gs.length, Reader N init gs j := by
      intro j hj
      rw [Finset.mem_erase] at hj
      exact readerBack N init gs g j hj.1 (hm j hj.2)
    have ih0 := ih (marked.erase gs.length) h0
    rw [List.length_append, List.length_singleton]
    by_cases hin : gs.length ∈ marked
    · have h1 := readerFolds N init gs g (hm _ hin)
      have hc := Finset.card_erase_add_one hin
      rw [h1]
      omega
    · have he : marked.erase gs.length = marked := Finset.erase_eq_of_notMem hin
      rw [he] at ih0
      have hs := stepLen N (run N init gs) g
      rw [runSnoc]
      omega

theorem keptCount (N : ℕ) (init : List Val) (gs : List Gate) : (run N init gs).1.length ≤ gs.length := by
  have h := foldCount N init gs ∅ (fun j hj => absurd hj (Finset.notMem_empty j))
  simpa using h





def W (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem evalW (C : Circuit) (x : List Bool) : C.eval x = (W C.gates x).getD C.output false := rfl

theorem wApp (gs gs' : List Gate) (x : List Bool) : W (gs ++ gs') x = W gs' (W gs x) := by
  simp [W, List.foldl_append]

theorem wLen (gs : List Gate) : ∀ x : List Bool, (W gs x).length = x.length + gs.length := by
  induction gs with
  | nil => intro x; simp [W]
  | cons g gs ih =>
    intro x
    have h := ih (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)])
    simp only [W, List.foldl_cons, List.length_cons] at h ⊢
    rw [h, List.length_append, List.length_singleton]
    omega

theorem wKeep (gs : List Gate) : ∀ (x : List Bool) (i : ℕ), i < x.length →
    (W gs x).getD i false = x.getD i false := by
  induction gs with
  | nil => intro x i _; simp [W]
  | cons g gs ih =>
    intro x i hi
    have h := ih (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)]) i
      (by rw [List.length_append]; omega)
    simp only [W, List.foldl_cons] at h ⊢
    rw [h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem wSnoc (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op.eval (g.inputs.map fun i => (W gs x).getD i false)] := by
  rw [wApp]
  simp [W]

def BLe (a b : List Bool) : Prop :=
  a.length = b.length ∧ ∀ i, a.getD i false = true → b.getD i false = true

theorem bleSnoc {a b : List Bool} {p q : Bool} (h : BLe a b) (hpq : p = true → q = true) :
    BLe (a ++ [p]) (b ++ [q]) := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  simp only [List.getD_eq_getElem?_getD] at hi ⊢
  have h2 := h.2 i
  simp only [List.getD_eq_getElem?_getD] at h2
  rcases lt_trichotomy i a.length with hlt | rfl | hgt
  · have hb : i < b.length := h.1 ▸ hlt
    rw [List.getElem?_append_left hlt] at hi
    rw [List.getElem?_append_left hb]
    exact h2 hi
  · rw [List.getElem?_append_right (le_refl _)] at hi
    rw [h.1, List.getElem?_append_right (le_refl _)]
    simp at hi ⊢
    exact hpq hi
  · rw [List.getElem?_eq_none (by simp; omega)] at hi
    simp at hi

theorem gateMono {w w' : List Bool} (h : BLe w w') (g : Gate)
    (hg : g.op = GateOp.and ∨ g.op = GateOp.or) :
    g.op.eval (g.inputs.map fun i => w.getD i false) = true →
      g.op.eval (g.inputs.map fun i => w'.getD i false) = true := by
  rcases hg with hg | hg <;> rw [hg] <;> simp only [GateOp.eval, List.all_eq_true,
    List.any_eq_true, List.mem_map, id]
  · intro H b hb
    obtain ⟨i, hi, rfl⟩ := hb
    exact h.2 i (H _ ⟨i, hi, rfl⟩)
  · rintro ⟨b, ⟨i, hi, rfl⟩, hb⟩
    exact ⟨_, ⟨i, hi, rfl⟩, h.2 i hb⟩

theorem wMono : ∀ (gs : List Gate), (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) →
    ∀ w w' : List Bool, BLe w w' → BLe (W gs w) (W gs w')
  | [], _, _, _, h => h
  | g :: gs, hg, w, w', h => by
      simp only [W, List.foldl_cons]
      exact wMono gs (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')) _ _
        (bleSnoc h (gateMono h g (hg g List.mem_cons_self)))

def val (C : Circuit) (x : List Bool) (w : ℕ) : Bool := (W C.gates x).getD w false

theorem valIn (C : Circuit) (x : List Bool) (k : ℕ) (hk : k < x.length) :
    val C x k = x.getD k false := wKeep C.gates x k hk

theorem evalVal (C : Circuit) (x : List Bool) : C.eval x = val C x C.output := rfl

theorem getDmem (gs : List Gate) (j : ℕ) (hj : j < gs.length) :
    gs.getD j ⟨GateOp.or, []⟩ = gs[j] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

theorem gateForm (N : ℕ) (C : Circuit) (hF : IsFolded N C) (j : ℕ) (hj : j < C.gates.length) :
    ∃ a b, (C.gates.getD j ⟨GateOp.or, []⟩).inputs = [a, b] ∧ a ≠ b ∧ a < N + j ∧ b < N + j ∧
      ((C.gates.getD j ⟨GateOp.or, []⟩).op = GateOp.and ∨
        (C.gates.getD j ⟨GateOp.or, []⟩).op = GateOp.or) := by
  obtain ⟨hop, hlen, hnd, hin, _⟩ := hF.2 j hj
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
  rw [hab] at hnd hin
  refine ⟨a, b, hab, ?_, hin a (by simp), hin b (by simp), hop⟩
  intro h
  rw [h] at hnd
  simp at hnd

theorem gateEq (N : ℕ) (C : Circuit) (x : List Bool) (hx : x.length = N) (j : ℕ)
    (hj : j < C.gates.length) (a b : ℕ)
    (hi : (C.gates.getD j ⟨GateOp.or, []⟩).inputs = [a, b]) (ha : a < N + j) (hb : b < N + j) :
    val C x (N + j) = (C.gates.getD j ⟨GateOp.or, []⟩).op.eval [val C x a, val C x b] := by
  have hsplit : C.gates = (C.gates.take j ++ [C.gates[j]]) ++ C.gates.drop (j + 1) := by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hj,
      List.take_append_drop]
  have hlt : (W (C.gates.take j) x).length = N + j := by
    rw [wLen, hx, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
  have hpre : ∀ i, i < N + j → val C x i = (W (C.gates.take j) x).getD i false := by
    intro i hi'
    unfold val
    have e : C.gates = C.gates.take j ++ C.gates.drop j := (List.take_append_drop j C.gates).symm
    rw [e, wApp, List.take_append_drop]
    exact wKeep _ _ i (by rw [hlt]; exact hi')
  have h1 : val C x (N + j) = (W (C.gates.take j ++ [C.gates[j]]) x).getD (N + j) false := by
    unfold val
    conv_lhs => rw [hsplit, wApp]
    exact wKeep _ _ (N + j) (by rw [wLen, hx, List.length_append, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hj), List.length_singleton]; omega)
  rw [h1, wSnoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlt]), hlt,
    Nat.sub_self]
  rw [getDmem C.gates j hj] at hi ⊢
  rw [hi]
  simp only [List.getElem?_cons_zero, Option.getD_some, List.map_cons, List.map_nil]
  rw [hpre a ha, hpre b hb]

theorem andEval (p q : Bool) : GateOp.and.eval [p, q] = (p && q) := by
  simp [GateOp.eval]

theorem orEval (p q : Bool) : GateOp.or.eval [p, q] = (p || q) := by
  simp [GateOp.eval]

def pin (N : ℕ) (s : ℕ → Bool) : List Bool := (List.range N).map s

theorem pinLen (N : ℕ) (s : ℕ → Bool) : (pin N s).length = N := by
  simp [pin]

theorem pinGet (N : ℕ) (s : ℕ → Bool) (k : ℕ) (hk : k < N) : (pin N s).getD k false = s k := by
  simp [pin, List.getD_eq_getElem?_getD, hk]

theorem valPin (N : ℕ) (C : Circuit) (s : ℕ → Bool) (k : ℕ) (hk : k < N) :
    val C (pin N s) k = s k := by
  rw [valIn C _ k (by rw [pinLen]; exact hk), pinGet N s k hk]

theorem pinMono (N : ℕ) (C : Circuit) (hF : IsFolded N C) (s t : ℕ → Bool)
    (hst : ∀ k, s k = true → t k = true) :
    C.eval (pin N s) = true → C.eval (pin N t) = true := by
  have hops : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
    intro g hg
    obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.mp hg
    have h := (hF.2 j hj).1
    rw [getDmem C.gates j hj, hgj] at h
    exact h
  have hw := wMono C.gates hops (pin N s) (pin N t) ⟨by rw [pinLen, pinLen], fun i hi => by
    by_cases hiN : i < N
    · rw [pinGet N s i hiN] at hi
      rw [pinGet N t i hiN]
      exact hst i hi
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [pinLen]; omega)] at hi
      exact absurd hi (by simp)⟩
  exact hw.2 C.output

theorem diff (N : ℕ) (C : Circuit) (hF : IsFolded N C) (x y : List Bool) (hx : x.length = N)
    (hy : y.length = N) (D : Finset ℕ)
    (hin : ∀ k < N, k ∉ D → x.getD k false = y.getD k false)
    (hg : ∀ j < C.gates.length, N + j ∉ D →
      (∀ i ∈ (C.gates.getD j ⟨GateOp.or, []⟩).inputs, i ∉ D) ∨ val C x (N + j) = val C y (N + j)) :
    ∀ w, w < N + C.gates.length → w ∉ D → val C x w = val C y w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw hD
    by_cases hwN : w < N
    · rw [valIn C x w (by rw [hx]; exact hwN), valIn C y w (by rw [hy]; exact hwN)]
      exact hin w hwN hD
    · have e : w = N + (w - N) := by omega
      have hj : w - N < C.gates.length := by omega
      rw [e] at hD ⊢
      rcases hg (w - N) hj hD with h1 | h1
      · obtain ⟨a, b, hi, _, ha, hb, _⟩ := gateForm N C hF (w - N) hj
        rw [gateEq N C x hx (w - N) hj a b hi ha hb, gateEq N C y hy (w - N) hj a b hi ha hb,
          ih a (by omega) (by omega) (h1 a (by rw [hi]; simp)),
          ih b (by omega) (by omega) (h1 b (by rw [hi]; simp))]
      · exact h1

theorem countTwo (p : Gate → Bool) : ∀ (l : List Gate) (i j : ℕ), i < j → j < l.length →
    p (l.getD i ⟨GateOp.or, []⟩) = true → p (l.getD j ⟨GateOp.or, []⟩) = true → 2 ≤ l.countP p := by
  intro l
  induction l with
  | nil =>
    intro i j _ hj
    exact absurd hj (Nat.not_lt_zero _)
  | cons a l ih =>
    intro i j hij hj hi hpj
    cases j with
    | zero => exact absurd hij (Nat.not_lt_zero _)
    | succ j =>
      rw [List.getD_cons_succ] at hpj
      have hjl : j < l.length := by simpa using hj
      cases i with
      | zero =>
        rw [List.getD_cons_zero] at hi
        have h1 : 1 ≤ l.countP p := by
          rw [Nat.succ_le_iff, List.countP_pos_iff]
          refine ⟨l[j], List.getElem_mem hjl, ?_⟩
          rw [getDmem l j hjl] at hpj
          exact hpj
        rw [List.countP_cons, hi, ifPos rfl]
        omega
      | succ i =>
        rw [List.getD_cons_succ] at hi
        have := ih i j (by omega) hjl hi hpj
        rw [List.countP_cons]
        omega

theorem once (gs : List Gate) (out : Option ℕ) (w : ℕ) (h1 : readers gs out w ≤ 1) (j : ℕ)
    (hj : j < gs.length) (hr : w ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs) :
    (∀ j', j' < gs.length → w ∈ (gs.getD j' ⟨GateOp.or, []⟩).inputs → j' = j) ∧ out ≠ some w := by
  have hr1 : readers gs out w =
      gs.countP (fun g => decide (w ∈ g.inputs)) + if out = some w then 1 else 0 := by
    unfold readers
    rw [List.countP_eq_length_filter]
  have hpos : 1 ≤ gs.countP (fun g => decide (w ∈ g.inputs)) := by
    rw [Nat.succ_le_iff, List.countP_pos_iff]
    refine ⟨gs[j], List.getElem_mem hj, ?_⟩
    rw [getDmem gs j hj] at hr
    simpa using hr
  constructor
  · intro j' hj' hr'
    by_contra hne
    have h2 : 2 ≤ gs.countP (fun g => decide (w ∈ g.inputs)) := by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact countTwo _ gs j' j hlt hj (by simpa using hr') (by simpa using hr)
      · exact countTwo _ gs j j' hlt hj' (by simpa using hr) (by simpa using hr')
    omega
  · intro ho
    rw [ifPos ho] at hr1
    omega

def Opp (n N x y : ℕ) : Prop := x < N ∧ y < N ∧ (x < n ↔ ¬ y < n)

theorem oppSymm {n N x y : ℕ} (h : Opp n N x y) : Opp n N y x := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h2, h1, ?_⟩
  constructor
  · intro hy hx
    exact (h3.mp hx) hy
  · intro hx
    by_contra hy
    exact hx (h3.mpr hy)

theorem oppSame {n N x y z : ℕ} (h1 : Opp n N x y) (h2 : Opp n N x z) : (y < n ↔ z < n) := by
  obtain ⟨_, _, a⟩ := h1
  obtain ⟨_, _, b⟩ := h2
  by_cases hx : x < n
  · exact ⟨fun hy => absurd hy (a.mp hx), fun hz => absurd hz (b.mp hx)⟩
  · constructor
    · intro _
      by_contra hz
      exact hx (b.mpr hz)
    · intro _
      by_contra hy
      exact hx (a.mpr hy)

theorem oppTrans {n N x y z : ℕ} (h1 : Opp n N x y) (hz : z < N) (hs : z < n ↔ x < n) : Opp n N z y := by
  obtain ⟨_, h2, h3⟩ := h1
  exact ⟨hz, h2, hs.trans h3⟩

def duo (x y : ℕ) : ℕ → Bool := fun k => decide (k = x ∨ k = y)

def solo (y : ℕ) : ℕ → Bool := fun k => decide (k = y)

def rdr (C : Circuit) (w : ℕ) : ℕ := readers C.gates (some C.output) w

theorem rdrPos (C : Circuit) (j w : ℕ) (hj : j < C.gates.length)
    (hw : w ∈ (C.gates.getD j ⟨GateOp.or, []⟩).inputs) : 1 ≤ rdr C w := by
  unfold rdr readers
  have : 1 ≤ (C.gates.filter fun g => decide (w ∈ g.inputs)).length := by
    rw [← List.countP_eq_length_filter, Nat.succ_le_iff, List.countP_pos_iff]
    refine ⟨C.gates[j], List.getElem_mem hj, ?_⟩
    rw [getDmem C.gates j hj] at hw
    simpa using hw
  omega

def Hyp (n N : ℕ) (C : Circuit) (R : ℕ → ℕ → Bool) : Prop :=
  IsFolded N C ∧
  (∀ x y, Opp n N x y → C.eval (pin N (duo x y)) = R x y) ∧
  (∀ x, x < N → rdr C x ≤ 1) ∧
  (∀ x, x < N → ∃ y, Opp n N x y ∧ R x y = false) ∧
  (∀ x, x < N → 1 ≤ rdr C x → ∃ y, Opp n N x y ∧ R x y = true) ∧
  (∀ x, x < N → 1 ≤ rdr C x → ∀ y, Opp n N x y →
    (∀ y', Opp n N x y' → R x y' = true → y' = y) →
    (∀ x', Opp n N y x' → R y x' = true → x' = x) → False) ∧
  (∀ x x', x < N → 1 ≤ rdr C x → x' < N → x' ≠ x → (x' < n ↔ x < n) →
    (∀ o, Opp n N x o → R x o = R x' o) → False)

theorem blocked (N : ℕ) (C : Circuit) (hF : IsFolded N C) (D : Finset ℕ) (j : ℕ)
    (hread : ∀ i, i < C.gates.length → N + i ∉ D →
      (∃ w ∈ (C.gates.getD i ⟨GateOp.or, []⟩).inputs, w ∈ D) → i = j)
    (hout : C.output ∉ D) (s s' : ℕ → Bool) (hs : ∀ k, k < N → k ∉ D → s k = s' k)
    (hv : val C (pin N s) (N + j) = val C (pin N s') (N + j)) :
    C.eval (pin N s) = C.eval (pin N s') := by
  rw [evalVal, evalVal]
  apply diff N C hF (pin N s) (pin N s') (pinLen N s) (pinLen N s') D
  · intro k hk hkD
    rw [pinGet N s k hk, pinGet N s' k hk]
    exact hs k hk hkD
  · intro i hi hiD
    by_cases hex : ∃ w ∈ (C.gates.getD i ⟨GateOp.or, []⟩).inputs, w ∈ D
    · have e := hread i hi hiD hex
      rw [e]
      exact Or.inr hv
    · left
      intro w hw hwD
      exact hex ⟨w, hw, hwD⟩
  · exact hF.1
  · exact hout

def Pair (n N : ℕ) (C : Circuit) (i : ℕ) : Prop :=
  ∃ r c, (C.gates.getD i ⟨GateOp.or, []⟩).inputs = [r, c] ∧ Opp n N r c ∧
    (C.gates.getD i ⟨GateOp.or, []⟩).op = GateOp.or

theorem pairVal (n N : ℕ) (C : Circuit) (i r c : ℕ) (hi : i < C.gates.length)
    (hin : (C.gates.getD i ⟨GateOp.or, []⟩).inputs = [r, c]) (ho : Opp n N r c)
    (hop : (C.gates.getD i ⟨GateOp.or, []⟩).op = GateOp.or) (s : ℕ → Bool) :
    val C (pin N s) (N + i) = (s r || s c) := by
  rw [gateEq N C (pin N s) (pinLen N s) i hi r c hin (by have := ho.1; omega) (by have := ho.2.1; omega),
    hop, orEval, valPin N C s r ho.1, valPin N C s c ho.2.1]

def Low (n N : ℕ) (C : Circuit) (j t r c ρ : ℕ) : Prop :=
  r < N ∧ c < N ∧
  ((ρ = j ∧ r = t ∧ c = t) ∨ (t = N + ρ ∧ ρ < j ∧ Opp n N r c)) ∧
  ρ < C.gates.length ∧
  r ∈ (C.gates.getD ρ ⟨GateOp.or, []⟩).inputs ∧ c ∈ (C.gates.getD ρ ⟨GateOp.or, []⟩).inputs ∧
  (∀ s : ℕ → Bool, val C (pin N s) t = (s r || s c))

theorem lowOf (n N : ℕ) (C : Circuit) (j t : ℕ) (hj : j < C.gates.length)
    (ht : t ∈ (C.gates.getD j ⟨GateOp.or, []⟩).inputs) (htj : t < N + j)
    (hP : ∀ i, i < j → Pair n N C i) : ∃ r c ρ, Low n N C j t r c ρ := by
  by_cases htN : t < N
  · refine ⟨t, t, j, htN, htN, Or.inl ⟨rfl, rfl, rfl⟩, hj, ht, ht, ?_⟩
    intro s
    rw [valPin N C s t htN, Bool.or_self]
  · have hi : t - N < j := by omega
    obtain ⟨r, c, hin, ho, hop⟩ := hP (t - N) hi
    have e : t = N + (t - N) := by omega
    refine ⟨r, c, t - N, ho.1, ho.2.1, Or.inr ⟨e, hi, ho⟩, by omega, by rw [hin]; simp,
      by rw [hin]; simp, ?_⟩
    intro s
    rw [e]
    exact pairVal n N C (t - N) r c (by omega) hin ho hop s

theorem lowSide (n N : ℕ) (C : Circuit) (j t r c ρ : ℕ) (h : Low n N C j t r c ρ) :
    r = c ∨ Opp n N r c := by
  rcases h.2.2.1 with ⟨_, h1, h2⟩ | ⟨_, _, h3⟩
  · exact Or.inl (h1.trans h2.symm)
  · exact Or.inr h3

theorem lowBlocked (n N : ℕ) (C : Circuit) (R : ℕ → ℕ → Bool) (hH : Hyp n N C R) (j t r c ρ : ℕ)
    (hj : j < C.gates.length) (ht : t ∈ (C.gates.getD j ⟨GateOp.or, []⟩).inputs)
    (ht1 : rdr C t ≤ 1) (hL : Low n N C j t r c ρ) :
    (∀ i, i < C.gates.length → N + i ∉ ({t, r, c} : Finset ℕ) →
      (∃ w ∈ (C.gates.getD i ⟨GateOp.or, []⟩).inputs, w ∈ ({t, r, c} : Finset ℕ)) → i = j) ∧
    C.output ∉ ({t, r, c} : Finset ℕ) := by
  obtain ⟨hr, hc, halt, hρ, hrρ, hcρ, _⟩ := hL
  have ot := once C.gates (some C.output) t ht1 j hj ht
  have or' := once C.gates (some C.output) r (hH.2.2.1 r hr) ρ hρ hrρ
  have oc := once C.gates (some C.output) c (hH.2.2.1 c hc) ρ hρ hcρ
  constructor
  · intro i hi hiD hex
    obtain ⟨w, hw, hwD⟩ := hex
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwD hiD
    rcases hwD with h | h | h
    · rw [h] at hw
      exact ot.1 i hi hw
    · rw [h] at hw
      have e := or'.1 i hi hw
      rcases halt with ⟨h1, _, _⟩ | ⟨h1, _, _⟩
      · exact e.trans h1
      · exfalso
        apply hiD
        left
        rw [e, h1]
    · rw [h] at hw
      have e := oc.1 i hi hw
      rcases halt with ⟨h1, _, _⟩ | ⟨h1, _, _⟩
      · exact e.trans h1
      · exfalso
        apply hiD
        left
        rw [e, h1]
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h)
    · exact ot.2 (by rw [h])
    · exact or'.2 (by rw [h])
    · exact oc.2 (by rw [h])

theorem pq1 (A B : Prop) (h : ¬ (B ↔ A)) : (A ↔ ¬ B) := by
  tauto

theorem pq2 (A B D : Prop) (h1 : B ↔ ¬ D) (h : ¬ (B ↔ A)) : (D ↔ A) := by
  tauto

theorem pq3 (A B D : Prop) (h1 : A ↔ ¬ D) (h : ¬ (B ↔ A)) : (B ↔ D) := by
  tauto

theorem pq4 (A B : Prop) (h1 : A ↔ ¬ B) (h2 : A ↔ B) : False := by
  tauto

theorem pairStep (n N : ℕ) (C : Circuit) (R : ℕ → ℕ → Bool) (hH : Hyp n N C R) (j : ℕ)
    (hj : j < C.gates.length) (hpre : ∀ i, i < j → rdr C (N + i) ≤ 1)
    (hP : ∀ i, i < j → Pair n N C i) : Pair n N C j := by
  obtain ⟨hF, hRep, hOnce, hNF, hA1, hA2, hA3⟩ := hH
  have hH' : Hyp n N C R := ⟨hF, hRep, hOnce, hNF, hA1, hA2, hA3⟩
  obtain ⟨a, b, hin, hab, ha, hb, hop⟩ := gateForm N C hF j hj
  have hta : a ∈ (C.gates.getD j ⟨GateOp.or, []⟩).inputs := by rw [hin]; simp
  have htb : b ∈ (C.gates.getD j ⟨GateOp.or, []⟩).inputs := by rw [hin]; simp
  obtain ⟨ra, ca, ρa, La⟩ := lowOf n N C j a hj hta ha hP
  obtain ⟨rb, cb, ρb, Lb⟩ := lowOf n N C j b hj htb hb hP
  have h1a : rdr C a ≤ 1 := by
    by_cases haN : a < N
    · exact hOnce a haN
    · have h := hpre (a - N) (by omega)
      have e : N + (a - N) = a := by omega
      rw [e] at h
      exact h
  have h1b : rdr C b ≤ 1 := by
    by_cases hbN : b < N
    · exact hOnce b hbN
    · have h := hpre (b - N) (by omega)
      have e : N + (b - N) = b := by omega
      rw [e] at h
      exact h
  obtain ⟨bla, oa⟩ := lowBlocked n N C R hH' j a ra ca ρa hj hta h1a La
  obtain ⟨blb, ob⟩ := lowBlocked n N C R hH' j b rb cb ρb hj htb h1b Lb
  have sa := lowSide n N C j a ra ca ρa La
  have sb := lowSide n N C j b rb cb ρb Lb
  obtain ⟨hraN, hcaN, alta, hρa, hraρ, hcaρ, hva⟩ := La
  obtain ⟨hrbN, hcbN, altb, hρb, hrbρ, hcbρ, hvb⟩ := Lb
  have hvj : ∀ s : ℕ → Bool, val C (pin N s) (N + j) =
      (C.gates.getD j ⟨GateOp.or, []⟩).op.eval [(s ra || s ca), (s rb || s cb)] := by
    intro s
    rw [gateEq N C (pin N s) (pinLen N s) j hj a b hin ha hb, hva s, hvb s]
  have hxa : ∀ x, (x = ra ∨ x = ca) → x < N ∧ x ∈ (C.gates.getD ρa ⟨GateOp.or, []⟩).inputs := by
    rintro x (h | h)
    · rw [h]; exact ⟨hraN, hraρ⟩
    · rw [h]; exact ⟨hcaN, hcaρ⟩
  have hxb : ∀ x, (x = rb ∨ x = cb) → x < N ∧ x ∈ (C.gates.getD ρb ⟨GateOp.or, []⟩).inputs := by
    rintro x (h | h)
    · rw [h]; exact ⟨hrbN, hrbρ⟩
    · rw [h]; exact ⟨hcbN, hcbρ⟩
  have hdis : ∀ x y, (x = ra ∨ x = ca) → (y = rb ∨ y = cb) → x ≠ y := by
    intro x y hx hy hxy
    obtain ⟨hxN, hxin⟩ := hxa x hx
    obtain ⟨_, hyin⟩ := hxb y hy
    rw [← hxy] at hyin
    have e := (once C.gates (some C.output) x (hOnce x hxN) ρa hρa hxin).1 ρb hρb hyin
    rcases alta with ⟨e1, e2, e3⟩ | ⟨e1, e2, _⟩
    · rcases altb with ⟨f1, f2, f3⟩ | ⟨f1, f2, _⟩
      · have hxa' : x = a := by
          rcases hx with h | h
          · exact h.trans e2
          · exact h.trans e3
        have hyb : y = b := by
          rcases hy with h | h
          · exact h.trans f2
          · exact h.trans f3
        exact hab (hxa'.symm.trans (hxy.trans hyb))
      · omega
    · rcases altb with ⟨f1, f2, f3⟩ | ⟨f1, f2, _⟩
      · omega
      · apply hab
        rw [e1, f1, e]
  have hrda : ∀ x, (x = ra ∨ x = ca) → 1 ≤ rdr C x := fun x hx => rdrPos C ρa x hρa (hxa x hx).2
  have hDa : ∀ x, (x = ra ∨ x = ca) → x ∈ ({a, ra, ca} : Finset ℕ) := by
    rintro x (h | h) <;> simp [h]
  have hDb : ∀ x, (x = rb ∨ x = cb) → x ∈ ({b, rb, cb} : Finset ℕ) := by
    rintro x (h | h) <;> simp [h]
  have hblk : ∀ i, i < C.gates.length → N + i ∉ ({a, ra, ca} ∪ {b, rb, cb} : Finset ℕ) →
      (∃ w ∈ (C.gates.getD i ⟨GateOp.or, []⟩).inputs, w ∈ ({a, ra, ca} ∪ {b, rb, cb} : Finset ℕ)) →
        i = j := by
    intro i hi hiD hex
    rw [Finset.mem_union, not_or] at hiD
    obtain ⟨w, hw, hwD⟩ := hex
    rcases Finset.mem_union.mp hwD with h | h
    · exact bla i hi hiD.1 ⟨w, hw, h⟩
    · exact blb i hi hiD.2 ⟨w, hw, h⟩
  have hoD : C.output ∉ ({a, ra, ca} ∪ {b, rb, cb} : Finset ℕ) := by
    rw [Finset.mem_union, not_or]
    exact ⟨oa, ob⟩
  have twin : ∀ x x', (x = ra ∨ x = ca) → (x' = rb ∨ x' = cb) → (x' < n ↔ x < n) →
      (C.gates.getD j ⟨GateOp.or, []⟩).op = GateOp.or → False := by
    intro x x' hx hx' hside hor
    have hxN := (hxa x hx).1
    have hx'N := (hxb x' hx').1
    apply hA3 x x' hxN (hrda x hx) hx'N (Ne.symm (hdis x x' hx hx')) hside
    intro o ho
    have ho' : Opp n N x' o := oppTrans ho hx'N hside
    rw [← hRep x o ho, ← hRep x' o ho']
    apply blocked N C hF _ j hblk hoD
    · intro k _ hkD
      have k1 : k ≠ x := fun h => hkD (Finset.mem_union_left _ (h ▸ hDa x hx))
      have k2 : k ≠ x' := fun h => hkD (Finset.mem_union_right _ (h ▸ hDb x' hx'))
      simp [duo, k1, k2]
    · rw [hvj, hvj, hor, orEval, orEval]
      have t1 : (duo x o ra || duo x o ca) = true := by
        rcases hx with h | h <;> simp [duo, h]
      have t2 : (duo x' o rb || duo x' o cb) = true := by
        rcases hx' with h | h <;> simp [duo, h]
      rw [t1, t2]
      simp
  rcases hop with hand | hor
  · exfalso
    have step1 : ∀ x, (x = ra ∨ x = ca) → ∀ o, Opp n N x o → o ≠ rb → o ≠ cb → R x o = false := by
      intro x hx o ho h1 h2
      by_contra hne
      have ht : R x o = true := by
        cases h : R x o
        · exact absurd h hne
        · rfl
      have e : C.eval (pin N (duo x o)) = C.eval (pin N (solo o)) := by
        apply blocked N C hF _ j bla oa
        · intro k _ hkD
          have k1 : k ≠ x := fun h => hkD (h ▸ hDa x hx)
          simp [duo, solo, k1]
        · rw [hvj, hvj, hand, andEval, andEval]
          have d1 := hdis x rb hx (Or.inl rfl)
          have d2 := hdis x cb hx (Or.inr rfl)
          have z1 : (duo x o rb || duo x o cb) = false := by
            simp [duo, Ne.symm d1, Ne.symm d2, Ne.symm h1, Ne.symm h2]
          have z2 : (solo o rb || solo o cb) = false := by
            simp [solo, Ne.symm h1, Ne.symm h2]
          rw [z1, z2]
          simp
      obtain ⟨y, hoy, hf⟩ := hNF o ho.2.1
      have hso : C.eval (pin N (solo o)) = true := by
        rw [← e, hRep x o ho]
        exact ht
      have hm := pinMono N C hF (solo o) (duo o y) (by
        intro k hk
        simp only [solo, duo, decide_eq_true_eq] at hk ⊢
        exact Or.inl hk) hso
      rw [hRep o y hoy, hf] at hm
      exact absurd hm (by simp)
    have step2 : ∀ y, (y = rb ∨ y = cb) → ∀ o, Opp n N y o → o ≠ ra → o ≠ ca → R y o = false := by
      intro x hx o ho h1 h2
      by_contra hne
      have ht : R x o = true := by
        cases h : R x o
        · exact absurd h hne
        · rfl
      have e : C.eval (pin N (duo x o)) = C.eval (pin N (solo o)) := by
        apply blocked N C hF _ j blb ob
        · intro k _ hkD
          have k1 : k ≠ x := fun h => hkD (h ▸ hDb x hx)
          simp [duo, solo, k1]
        · rw [hvj, hvj, hand, andEval, andEval]
          have d1 := hdis ra x (Or.inl rfl) hx
          have d2 := hdis ca x (Or.inr rfl) hx
          have z1 : (duo x o ra || duo x o ca) = false := by
            simp [duo, d1, d2, Ne.symm h1, Ne.symm h2]
          have z2 : (solo o ra || solo o ca) = false := by
            simp [solo, Ne.symm h1, Ne.symm h2]
          rw [z1, z2]
          simp
      obtain ⟨y, hoy, hf⟩ := hNF o ho.2.1
      have hso : C.eval (pin N (solo o)) = true := by
        rw [← e, hRep x o ho]
        exact ht
      have hm := pinMono N C hF (solo o) (duo o y) (by
        intro k hk
        simp only [solo, duo, decide_eq_true_eq] at hk ⊢
        exact Or.inl hk) hso
      rw [hRep o y hoy, hf] at hm
      exact absurd hm (by simp)
    obtain ⟨y, hy, hRy⟩ := hA1 ra hraN (hrda ra (Or.inl rfl))
    have inB : ∀ y', Opp n N ra y' → R ra y' = true → (y' = rb ∨ y' = cb) := by
      intro y' hy' hR'
      by_contra h
      rw [not_or] at h
      have := step1 ra (Or.inl rfl) y' hy' h.1 h.2
      rw [this] at hR'
      exact absurd hR' (by simp)
    have hyL := inB y hy hRy
    apply hA2 ra hraN (hrda ra (Or.inl rfl)) y hy
    · intro y' hy' hR'
      have hy'L := inB y' hy' hR'
      have hsame := oppSame hy hy'
      rcases sb with hsb | hsb
      · rcases hyL with h1 | h1 <;> rcases hy'L with h2 | h2 <;> rw [h1, h2] <;> simp [hsb]
      · have hs3 := hsb.2.2
        rcases hyL with h1 | h1 <;> rcases hy'L with h2 | h2
        · rw [h1, h2]
        · rw [h1, h2] at hsame
          exact absurd hsame (fun hh => pq4 _ _ hs3 hh)
        · rw [h1, h2] at hsame
          exact absurd hsame.symm (fun hh => pq4 _ _ hs3 hh)
        · rw [h1, h2]
    · intro x' hx' hR'
      have hx'L : x' = ra ∨ x' = ca := by
        by_contra h
        rw [not_or] at h
        have := step2 y hyL x' hx' h.1 h.2
        rw [this] at hR'
        exact absurd hR' (by simp)
      rcases hx'L with h | h
      · exact h
      · rcases sa with hsa | hsa
        · rw [h, hsa]
        · have hsame := oppSame (oppSymm hy) hx'
          rw [h] at hsame
          exact absurd hsame (fun hh => pq4 _ _ hsa.2.2 hh)
  · rcases alta with ⟨_, e2, e3⟩ | ⟨_, _, hoa⟩
    · rcases altb with ⟨_, f2, f3⟩ | ⟨_, _, hob⟩
      · by_cases hs : (b < n ↔ a < n)
        · exfalso
          refine twin ra rb (Or.inl rfl) (Or.inl rfl) ?_ hor
          rw [e2, f2]
          exact hs
        · exact ⟨a, b, hin, ⟨e2 ▸ hraN, f2 ▸ hrbN, pq1 _ _ hs⟩, hor⟩
      · exfalso
        have hs3 := hob.2.2
        by_cases hs : (rb < n ↔ ra < n)
        · exact twin ra rb (Or.inl rfl) (Or.inl rfl) hs hor
        · exact twin ra cb (Or.inl rfl) (Or.inr rfl) (pq2 _ _ _ hs3 hs) hor
    · exfalso
      have hs3 := hoa.2.2
      by_cases hs : (rb < n ↔ ra < n)
      · exact twin ra rb (Or.inl rfl) (Or.inl rfl) hs hor
      · exact twin ca rb (Or.inr rfl) (Or.inl rfl) (pq3 _ _ _ hs3 hs) hor

theorem structLemma (n N : ℕ) (C : Circuit) (R : ℕ → ℕ → Bool) (hH : Hyp n N C R) :
    ∃ j, j < C.gates.length ∧ 2 ≤ rdr C (N + j) ∧ Pair n N C j := by
  have key : ∀ j, j < C.gates.length → (∀ i, i < j → rdr C (N + i) ≤ 1) → Pair n N C j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj hpre
      exact pairStep n N C R hH j hj hpre
        (fun i hi => ih i hi (by omega) (fun i' hi' => hpre i' (by omega)))
  by_cases hex : ∃ j, j < C.gates.length ∧ 2 ≤ rdr C (N + j)
  · classical
    have hmin : ∀ i, i < Nat.find hex → ¬ (i < C.gates.length ∧ 2 ≤ rdr C (N + i)) :=
      fun i hi => Nat.find_min hex hi
    obtain ⟨hj, h2⟩ := Nat.find_spec hex
    refine ⟨Nat.find hex, hj, h2, key _ hj ?_⟩
    intro i hi
    have := hmin i hi
    by_contra hc
    exact this ⟨by omega, by omega⟩
  · exfalso
    obtain ⟨hF, hRep, hOnce, hNF, _, _, _⟩ := hH
    have hall : ∀ j, j < C.gates.length → Pair n N C j := by
      intro j hj
      apply key j hj
      intro i hi
      by_contra hc
      exact hex ⟨i, by omega, by omega⟩
    by_cases hoN : C.output < N
    · obtain ⟨y, hy, hf⟩ := hNF C.output hoN
      have h := hRep C.output y hy
      rw [evalVal, valPin N C _ C.output hoN, hf] at h
      simp [duo] at h
    · have hj : C.output - N < C.gates.length := by
        have := hF.1
        omega
      obtain ⟨r, c, hin, ho, hop⟩ := hall (C.output - N) hj
      obtain ⟨y, hy, hf⟩ := hNF r ho.1
      have h := hRep r y hy
      have e : C.output = N + (C.output - N) := by omega
      rw [evalVal, e, pairVal n N C (C.output - N) r c hj hin ho hop, hf] at h
      simp [duo] at h

def itpI (I : ℕ → Bool) (v : Val) : Bool :=
  match v with
  | Val.const b => b
  | Val.wire u => I u



theorem simpSem (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (x y : Val) (I : ℕ → Bool) :
    (∃ v, simpGate op [x, y] = Step.val v ∧ itpI I v = op.eval [itpI I x, itpI I y] ∧
      ∀ u, v = Val.wire u → (x = Val.wire u ∨ y = Val.wire u)) ∨
    (∃ p q, simpGate op [x, y] = Step.keep op [p, q] ∧ x = Val.wire p ∧ y = Val.wire q ∧ p ≠ q) := by
  rcases hop with h | h
  · subst h
    cases x with
    | const c =>
      cases y with
      | const e =>
        cases c <;> cases e <;>
          exact Or.inl ⟨_, rfl, by simp [itpI, GateOp.eval], by intro u hu; cases hu⟩
      | wire q =>
        cases c
        · exact Or.inl ⟨_, rfl, by simp [itpI, GateOp.eval], by intro u hu; cases hu⟩
        · exact Or.inl ⟨Val.wire q, rfl, by simp [itpI, GateOp.eval], fun u hu => Or.inr hu⟩
    | wire p =>
      cases y with
      | const e =>
        cases e
        · exact Or.inl ⟨_, rfl, by simp [itpI, GateOp.eval], by intro u hu; cases hu⟩
        · exact Or.inl ⟨Val.wire p, rfl, by simp [itpI, GateOp.eval], fun u hu => Or.inl hu⟩
      | wire q =>
        by_cases hpq : p = q
        · subst hpq
          refine Or.inl ⟨Val.wire p, ?_, by simp [itpI, GateOp.eval], fun u hu => Or.inl hu⟩
          simp [simpGate, wiresSame]
        · refine Or.inr ⟨p, q, ?_, rfl, rfl, hpq⟩
          simp [simpGate, wiresTwo p q hpq]
  · subst h
    cases x with
    | const c =>
      cases y with
      | const e =>
        cases c <;> cases e <;>
          exact Or.inl ⟨_, rfl, by simp [itpI, GateOp.eval], by intro u hu; cases hu⟩
      | wire q =>
        cases c
        · exact Or.inl ⟨Val.wire q, rfl, by simp [itpI, GateOp.eval], fun u hu => Or.inr hu⟩
        · exact Or.inl ⟨_, rfl, by simp [itpI, GateOp.eval], by intro u hu; cases hu⟩
    | wire p =>
      cases y with
      | const e =>
        cases e
        · exact Or.inl ⟨Val.wire p, rfl, by simp [itpI, GateOp.eval], fun u hu => Or.inl hu⟩
        · exact Or.inl ⟨_, rfl, by simp [itpI, GateOp.eval], by intro u hu; cases hu⟩
      | wire q =>
        by_cases hpq : p = q
        · subst hpq
          refine Or.inl ⟨Val.wire p, ?_, by simp [itpI, GateOp.eval], fun u hu => Or.inl hu⟩
          simp [simpGate, wiresSame]
        · refine Or.inr ⟨p, q, ?_, rfl, rfl, hpq⟩
          simp [simpGate, wiresTwo p q hpq]

theorem getOldG {α : Type} (V : List α) (v d : α) (w : ℕ) (h : w < V.length) :
    (V ++ [v]).getD w d = V.getD w d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getNewG {α : Type} (V : List α) (v d : α) : (V ++ [v]).getD V.length d = v := by
  simp [List.getD_eq_getElem?_getD]

theorem getBigG {α : Type} (V : List α) (d : α) (w : ℕ) (h : V.length ≤ w) : V.getD w d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

def KForm (N : ℕ) (K : List Gate) : Prop :=
  ∀ i, i < K.length → ∃ p q, (K.getD i ⟨GateOp.or, []⟩).inputs = [p, q] ∧ p ≠ q ∧
    p < N + i ∧ q < N + i ∧
    ((K.getD i ⟨GateOp.or, []⟩).op = GateOp.and ∨ (K.getD i ⟨GateOp.or, []⟩).op = GateOp.or)

def Sem (N : ℕ) (x : List Bool) (K : List Gate) (V : List Val) (wz : List Bool) : Prop :=
  wz.length = V.length ∧
  (∀ w u, V.getD w (Val.const false) = Val.wire u → u < N + K.length) ∧
  (∀ w, w < V.length →
    wz.getD w false = itpI (fun u => (W K x).getD u false) (V.getD w (Val.const false))) ∧
  KForm N K



theorem semStep (N : ℕ) (x : List Bool) (hN : x.length = N) (K : List Gate) (V : List Val)
    (wz : List Bool) (g : Gate) (a b : ℕ) (hop : g.op = GateOp.and ∨ g.op = GateOp.or)
    (hi : g.inputs = [a, b]) (ha : a < V.length) (hb : b < V.length) (hS : Sem N x K V wz) :
    Sem N x (passStep N (K, V) g).1 (passStep N (K, V) g).2
      (wz ++ [g.op.eval (g.inputs.map fun i => wz.getD i false)]) := by
  obtain ⟨h1, h2, h3, h4⟩ := hS
  have hs : (g.inputs.map fun i => V.getD i (Val.const false)) =
      [V.getD a (Val.const false), V.getD b (Val.const false)] := by
    rw [hi]
    rfl
  have hvo : g.op.eval (g.inputs.map fun i => wz.getD i false) =
      g.op.eval [itpI (fun u => (W K x).getD u false) (V.getD a (Val.const false)),
        itpI (fun u => (W K x).getD u false) (V.getD b (Val.const false))] := by
    rw [hi]
    simp only [List.map_cons, List.map_nil]
    rw [h3 a ha, h3 b hb]
  rcases simpSem g.op hop (V.getD a (Val.const false)) (V.getD b (Val.const false))
      (fun u => (W K x).getD u false) with ⟨v, hv, hsem, hwire⟩ | ⟨p, q, hk, hx, hy, hpq⟩
  · have e := stepValEq N (K, V) g v
      (show simpGate g.op (g.inputs.map fun i => V.getD i (Val.const false)) = _ from by rw [hs]; exact hv)
    rw [e]
    show Sem N x K (V ++ [v]) (wz ++ [g.op.eval (g.inputs.map fun i => wz.getD i false)])
    refine ⟨by simp [h1], ?_, ?_, h4⟩
    · intro w u hw
      by_cases hlt : w < V.length
      · rw [getOldG V v _ w hlt] at hw
        exact h2 w u hw
      · by_cases he : w = V.length
        · rw [he, getNewG] at hw
          rcases hwire u hw with h | h
          · exact h2 a u h
          · exact h2 b u h
        · rw [getBigG (V ++ [v]) _ w (by simp; omega)] at hw
          cases hw
    · intro w hw
      rw [List.length_append, List.length_singleton] at hw
      by_cases hlt : w < V.length
      · rw [getOldG V v _ w hlt, getOldG wz _ _ w (by rw [h1]; exact hlt)]
        exact h3 w hlt
      · have he : w = V.length := by omega
        rw [he, getNewG]
        rw [← h1, getNewG, hvo]
        exact hsem.symm
  · have e := stepKeepEq N (K, V) g g.op [p, q]
      (show simpGate g.op (g.inputs.map fun i => V.getD i (Val.const false)) = _ from by rw [hs]; exact hk)
    rw [e]
    show Sem N x (K ++ [⟨g.op, [p, q]⟩]) (V ++ [Val.wire (N + K.length)])
      (wz ++ [g.op.eval (g.inputs.map fun i => wz.getD i false)])
    have hWl : (W K x).length = N + K.length := by rw [wLen, hN]
    have ext : ∀ u, u < N + K.length →
        (W (K ++ [⟨g.op, [p, q]⟩]) x).getD u false = (W K x).getD u false := by
      intro u hu
      rw [wSnoc]
      exact getOldG _ _ _ u (by rw [hWl]; exact hu)
    refine ⟨by simp [h1], ?_, ?_, ?_⟩
    · intro w u hw
      rw [List.length_append, List.length_singleton]
      by_cases hlt : w < V.length
      · rw [getOldG V _ _ w hlt] at hw
        have := h2 w u hw
        omega
      · by_cases he : w = V.length
        · rw [he, getNewG] at hw
          have hu : N + K.length = u := by simpa using hw
          omega
        · rw [getBigG (V ++ [Val.wire (N + K.length)]) _ w (by simp; omega)] at hw
          cases hw
    · intro w hw
      rw [List.length_append, List.length_singleton] at hw
      by_cases hlt : w < V.length
      · rw [getOldG V _ _ w hlt, getOldG wz _ _ w (by rw [h1]; exact hlt), h3 w hlt]
        cases hval : V.getD w (Val.const false) with
        | const c => rfl
        | wire u =>
          show (W K x).getD u false = (W (K ++ [⟨g.op, [p, q]⟩]) x).getD u false
          exact (ext u (h2 w u hval)).symm
      · have he : w = V.length := by omega
        rw [he, getNewG]
        rw [← h1, getNewG, hvo, hx, hy]
        show g.op.eval [(W K x).getD p false, (W K x).getD q false] =
          (W (K ++ [⟨g.op, [p, q]⟩]) x).getD (N + K.length) false
        rw [wSnoc, ← hWl, getNewG]
        rfl
    · intro i hi'
      rw [List.length_append, List.length_singleton] at hi'
      by_cases hlt : i < K.length
      · rw [getOldG K _ _ i hlt]
        exact h4 i hlt
      · have he : i = K.length := by omega
        rw [he, getNewG]
        exact ⟨p, q, rfl, hpq, h2 a p hx, h2 b q hy, hop⟩

theorem passSem (N : ℕ) (x : List Bool) (hN : x.length = N) :
    ∀ (suf : List Gate) (K : List Gate) (V : List Val) (wz : List Bool),
    (∀ k < suf.length,
      ((suf.getD k ⟨GateOp.or, []⟩).op = GateOp.and ∨ (suf.getD k ⟨GateOp.or, []⟩).op = GateOp.or) ∧
      ∃ a b, (suf.getD k ⟨GateOp.or, []⟩).inputs = [a, b] ∧ a < V.length + k ∧ b < V.length + k) →
    Sem N x K V wz →
    Sem N x (suf.foldl (passStep N) (K, V)).1 (suf.foldl (passStep N) (K, V)).2 (W suf wz) := by
  intro suf
  induction suf with
  | nil =>
    intro K V wz _ hS
    exact hS
  | cons g suf ih =>
    intro K V wz h1 hS
    have h10 := h1 0 (Nat.succ_pos _)
    simp only [List.getD_cons_zero, Nat.add_zero] at h10
    obtain ⟨hop, a, b, hi, ha, hb⟩ := h10
    have hS' := semStep N x hN K V wz g a b hop hi ha hb hS
    have hl : (passStep N (K, V) g).2.length = V.length + 1 := stepLen2 N (K, V) g
    exact ih (passStep N (K, V) g).1 (passStep N (K, V) g).2 _
      (by
        intro k hk
        have h := h1 (k + 1) (Nat.succ_lt_succ hk)
        simp only [List.getD_cons_succ] at h
        have e : V.length + (k + 1) = V.length + 1 + k := by omega
        rw [e] at h
        rw [hl]
        exact h)
      hS'

def mask (N : ℕ) (Z : Finset ℕ) (x : List Bool) : List Bool :=
  pin N (fun k => if k ∈ Z then false else x.getD k false)

theorem initGetZ (N : ℕ) (Z : Finset ℕ) (w : ℕ) (hw : w < N) :
    (initVals N (zeroing Z)).getD w (Val.const false) =
      if w ∈ Z then Val.const false else Val.wire w := by
  by_cases h : w ∈ Z <;> simp [initVals, zeroing, List.getD_eq_getElem?_getD, hw, h]

theorem foldSem (N : ℕ) (C : Circuit) (Z : Finset ℕ) (hF : IsFolded N C) (x : List Bool)
    (hN : x.length = N) :
    Sem N x (pass N (zeroing Z) C).1 (pass N (zeroing Z) C).2 (W C.gates (mask N Z x)) := by
  apply passSem N x hN C.gates [] (initVals N (zeroing Z)) (mask N Z x)
  · intro k hk
    obtain ⟨a, b, hi, _, ha, hb, hop⟩ := gateForm N C hF k hk
    rw [initLen]
    exact ⟨hop, a, b, hi, ha, hb⟩
  · refine ⟨by rw [mask, pinLen, initLen], ?_, ?_, ?_⟩
    · intro w u hw
      have := (initWire N (zeroing Z) w u hw).2
      omega
    · intro w hw
      rw [initLen] at hw
      rw [mask, pinGet N _ w hw, initGetZ N Z w hw]
      by_cases h : w ∈ Z
      · rw [ifPos h, ifPos h]
        rfl
      · rw [ifNeg h, ifNeg h]
        rfl
    · intro i hi
      exact absurd hi (Nat.not_lt_zero _)

theorem filterIdx (keep : ℕ → Bool) : ∀ (L j : ℕ), j < L → keep j = true →
    ((List.range L).filter keep)[cnt keep j]? = some j := by
  intro L
  induction L with
  | zero =>
    intro j hj
    exact absurd hj (Nat.not_lt_zero _)
  | succ L ih =>
    intro j hj hk
    rw [List.range_succ, List.filter_append]
    by_cases hjl : j < L
    · rw [List.getElem?_append_left (show cnt keep j < ((List.range L).filter keep).length from
        cntLt keep j L hk hjl)]
      exact ih j hjl hk
    · have e : j = L := by omega
      subst e
      have e1 : List.filter keep [j] = [j] := by simp [hk]
      rw [e1, List.getElem?_append_right (show ((List.range j).filter keep).length ≤ cnt keep j from
        Nat.le_refl _)]
      simp [cnt]

def pgates (N : ℕ) (K : List Gate) (keep : ℕ → Bool) : List Gate :=
  ((List.range K.length).filter keep).map (fun j =>
    (⟨(K.getD j ⟨GateOp.or, []⟩).op, (K.getD j ⟨GateOp.or, []⟩).inputs.map (renum N keep)⟩ : Gate))

theorem pgLen (N : ℕ) (K : List Gate) (keep : ℕ → Bool) :
    (pgates N K keep).length = cnt keep K.length := by
  simp [pgates, cnt]

theorem pgGet (N : ℕ) (K : List Gate) (keep : ℕ → Bool) (j : ℕ) (hj : j < K.length)
    (hk : keep j = true) :
    (pgates N K keep).getD (cnt keep j) ⟨GateOp.or, []⟩ =
      ⟨(K.getD j ⟨GateOp.or, []⟩).op, (K.getD j ⟨GateOp.or, []⟩).inputs.map (renum N keep)⟩ := by
  unfold pgates
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, filterIdx keep K.length j hj hk]
  rfl

def Live (N : ℕ) (keep : ℕ → Bool) (w : ℕ) : Prop := w < N ∨ (N ≤ w ∧ keep (w - N) = true)

theorem renumInj (N : ℕ) (keep : ℕ → Bool) (x y : ℕ) (hx : Live N keep x) (hy : Live N keep y)
    (hxy : renum N keep x = renum N keep y) : x = y := by
  rw [renumEq, renumEq] at hxy
  rcases hx with hx | ⟨hx, kx⟩
  · rw [ifPos hx] at hxy
    rcases hy with hy | ⟨hy, ky⟩
    · rw [ifPos hy] at hxy
      exact hxy
    · rw [ifNeg (by omega)] at hxy
      omega
  · rw [ifNeg (by omega)] at hxy
    rcases hy with hy | ⟨hy, ky⟩
    · rw [ifPos hy] at hxy
      omega
    · rw [ifNeg (by omega)] at hxy
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have := cntLt keep (x - N) (y - N) kx (by omega)
        omega
      · have := cntLt keep (y - N) (x - N) ky (by omega)
        omega

theorem renumLt (N : ℕ) (keep : ℕ → Bool) (p j : ℕ) (hp : Live N keep p) (hpj : p < N + j) :
    renum N keep p < N + cnt keep j := by
  rw [renumEq]
  rcases hp with hp | ⟨hp, kp⟩
  · rw [ifPos hp]
    omega
  · rw [ifNeg (by omega)]
    have := cntLt keep (p - N) j kp (by omega)
    omega

theorem renumGate (N : ℕ) (keep : ℕ → Bool) (j : ℕ) : renum N keep (N + j) = N + cnt keep j := by
  rw [renumEq, ifNeg (by omega), Nat.add_sub_cancel_left]

theorem pruneVal (N : ℕ) (K : List Gate) (keep : ℕ → Bool) (hK : KForm N K)
    (hcl : ∀ j, j < K.length → keep j = true →
      ∀ i ∈ (K.getD j ⟨GateOp.or, []⟩).inputs, Live N keep i)
    (x : List Bool) (hN : x.length = N) :
    ∀ w, w < N + K.length → Live N keep w →
      (W (pgates N K keep) x).getD (renum N keep w) false = (W K x).getD w false := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw hl
    by_cases hwN : w < N
    · rw [renumEq, ifPos hwN, wKeep _ x w (by rw [hN]; exact hwN), wKeep _ x w (by rw [hN]; exact hwN)]
    · have hk : keep (w - N) = true := by
        rcases hl with h | h
        · exact absurd h hwN
        · exact h.2
      have hj : w - N < K.length := by omega
      obtain ⟨p, q, hin, _, hp, hq, _⟩ := hK (w - N) hj
      have e : w = N + (w - N) := by omega
      have lp := hcl (w - N) hj hk p (by rw [hin]; simp)
      have lq := hcl (w - N) hj hk q (by rw [hin]; simp)
      have hlt : cnt keep (w - N) < (pgates N K keep).length := by
        rw [pgLen]
        exact cntLt keep (w - N) K.length hk hj
      have g1 := gateEq N ⟨pgates N K keep, 0⟩ x hN (cnt keep (w - N)) hlt
        (renum N keep p) (renum N keep q)
        (by
          show ((pgates N K keep).getD (cnt keep (w - N)) ⟨GateOp.or, []⟩).inputs = _
          rw [pgGet N K keep (w - N) hj hk, hin]
          rfl)
        (renumLt N keep p (w - N) lp hp) (renumLt N keep q (w - N) lq hq)
      have g2 := gateEq N ⟨K, 0⟩ x hN (w - N) hj p q hin hp hq
      have i1 := ih p (by omega) (by omega) lp
      have i2 := ih q (by omega) (by omega) lq
      rw [e, renumGate]
      show val ⟨pgates N K keep, 0⟩ x (N + cnt keep (w - N)) = val ⟨K, 0⟩ x (N + (w - N))
      rw [g1, g2]
      show ((pgates N K keep).getD (cnt keep (w - N)) ⟨GateOp.or, []⟩).op.eval
          [(W (pgates N K keep) x).getD (renum N keep p) false,
            (W (pgates N K keep) x).getD (renum N keep q) false] =
        (K.getD (w - N) ⟨GateOp.or, []⟩).op.eval [(W K x).getD p false, (W K x).getD q false]
      rw [pgGet N K keep (w - N) hj hk, i1, i2]

theorem pruneFolded (N : ℕ) (K : List Gate) (keep : ℕ → Bool) (u0 : ℕ) (hK : KForm N K)
    (hu0 : u0 < N + K.length) (hlu : Live N keep u0)
    (hcl : ∀ j, j < K.length → keep j = true →
      ∀ i ∈ (K.getD j ⟨GateOp.or, []⟩).inputs, Live N keep i)
    (horig : ∀ j, j < K.length → keep j = true →
      u0 = N + j ∨ ∃ j2, j2 < K.length ∧ keep j2 = true ∧ N + j ∈ (K.getD j2 ⟨GateOp.or, []⟩).inputs) :
    IsFolded N ⟨pgates N K keep, renum N keep u0⟩ := by
  constructor
  · show renum N keep u0 < N + (pgates N K keep).length
    rw [pgLen]
    exact renumLt N keep u0 K.length hlu hu0
  · intro j' hj'
    have hj'' : j' < cnt keep K.length := by
      rw [← pgLen N K keep]
      exact hj'
    obtain ⟨j, hj, hk, hc⟩ := cntSurj keep K.length j' hj''
    subst hc
    obtain ⟨p, q, hin, hpq, hp, hq, hop⟩ := hK j hj
    have lp := hcl j hj hk p (by rw [hin]; simp)
    have lq := hcl j hj hk q (by rw [hin]; simp)
    show (((pgates N K keep).getD (cnt keep j) ⟨GateOp.or, []⟩).op = GateOp.and ∨
        ((pgates N K keep).getD (cnt keep j) ⟨GateOp.or, []⟩).op = GateOp.or) ∧
      ((pgates N K keep).getD (cnt keep j) ⟨GateOp.or, []⟩).inputs.length = 2 ∧
      ((pgates N K keep).getD (cnt keep j) ⟨GateOp.or, []⟩).inputs.Nodup ∧
      (∀ i ∈ ((pgates N K keep).getD (cnt keep j) ⟨GateOp.or, []⟩).inputs, i < N + cnt keep j) ∧
      1 ≤ readers (pgates N K keep) (some (renum N keep u0)) (N + cnt keep j)
    rw [pgGet N K keep j hj hk, hin]
    refine ⟨hop, rfl, ?_, ?_, ?_⟩
    · show [renum N keep p, renum N keep q].Nodup
      simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      intro h
      exact hpq (renumInj N keep p q lp lq h)
    · intro i hi
      have hi' : i = renum N keep p ∨ i = renum N keep q := by simpa using hi
      rcases hi' with h | h
      · rw [h]
        exact renumLt N keep p j lp hp
      · rw [h]
        exact renumLt N keep q j lq hq
    · rcases horig j hj hk with h | ⟨j2, hj2, hk2, hmem⟩
      · unfold readers
        have e : some (renum N keep u0) = some (N + cnt keep j) := by rw [h, renumGate]
        rw [ifPos e]
        omega
      · exact rdrPos ⟨pgates N K keep, renum N keep u0⟩ (cnt keep j2) (N + cnt keep j)
          (by
            show cnt keep j2 < (pgates N K keep).length
            rw [pgLen]
            exact cntLt keep j2 K.length hk2 hj2)
          (by
            show N + cnt keep j ∈ ((pgates N K keep).getD (cnt keep j2) ⟨GateOp.or, []⟩).inputs
            rw [pgGet N K keep j2 hj2 hk2, ← renumGate]
            exact List.mem_map_of_mem hmem)

theorem cPorigin (N : ℕ) (gs : List Gate) : ∀ (t : ℕ) (S : Finset ℕ) (w : ℕ), w ∈ cP N gs t S →
    w ∈ S ∨ ∃ j, j < t ∧ N + j ∈ cP N gs t S ∧ w ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs := by
  intro t
  induction t with
  | zero =>
    intro S w hw
    exact Or.inl hw
  | succ t ih =>
    intro S w hw
    rw [cPsucc] at hw ⊢
    rcases ih _ w hw with h1 | ⟨j, hj, hjm, hwj⟩
    · unfold cstep at h1
      split at h1
      · next hh =>
        rcases Finset.mem_union.mp h1 with h2 | h2
        · exact Or.inl h2
        · right
          refine ⟨t, Nat.lt_succ_self _, ?_, List.mem_toFinset.mp h2⟩
          exact cPsub N gs t _ (cstepSub N gs S t hh)
      · exact Or.inl h1
    · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hjm, hwj⟩

def kp (N : ℕ) (K : List Gate) (u0 : ℕ) : ℕ → Bool :=
  fun j => decide (N + j ∈ coneWires N K [Val.wire u0])

theorem zeroVal (N : ℕ) (C : Circuit) (Z : Finset ℕ) (x0 : ℕ) (hx : x0 < N) (hz : x0 ∈ Z) :
    (pass N (zeroing Z) C).2.getD x0 (Val.const false) = Val.const false := by
  have h1 := foldlKeep N C.gates ([], initVals N (zeroing Z)) x0 (by rw [initLen]; exact hx)
  have h2 := initGetZ N Z x0 hx
  rw [ifPos hz] at h2
  exact h1.trans h2

theorem foldCircuit (N : ℕ) (C : Circuit) (Z : Finset ℕ) (hF : IsFolded N C) (u0 : ℕ)
    (hv : (pass N (zeroing Z) C).2.getD C.output (Val.const false) = Val.wire u0) :
    ∃ C' : Circuit, IsFolded N C' ∧ circuitExtra N C' ≤ circuitExtra N C ∧
      ((∃ w, w < N + C.gates.length ∧ 2 ≤ readers C.gates (some C.output) w ∧
          ∃ c, (pass N (zeroing Z) C).2.getD w (Val.const false) = Val.const c) →
        circuitExtra N C' + 1 ≤ circuitExtra N C) ∧
      C'.gates.length ≤ (pass N (zeroing Z) C).1.length ∧
      ∀ x : List Bool, x.length = N → C'.eval x = C.eval (mask N Z x) := by
  obtain ⟨_, h2, _, hK⟩ := foldSem N C Z hF (List.replicate N false) (by simp)
  have hu0 : u0 < N + (pass N (zeroing Z) C).1.length := h2 _ u0 hv
  have hE : ∀ i, ∀ w ∈ ((pass N (zeroing Z) C).1.getD i ⟨GateOp.or, []⟩).inputs, w < N + i := by
    intro i w hw
    by_cases hi : i < (pass N (zeroing Z) C).1.length
    · obtain ⟨p, q, hin, _, hp, hq, _⟩ := hK i hi
      rw [hin] at hw
      have hw' : w = p ∨ w = q := by simpa using hw
      rcases hw' with h | h
      · rw [h]; exact hp
      · rw [h]; exact hq
    · rw [getBigG _ _ i (by omega)] at hw
      simp at hw
  have hkp : ∀ j, kp N (pass N (zeroing Z) C).1 u0 j = true ↔
      N + j ∈ cP N (pass N (zeroing Z) C).1 (pass N (zeroing Z) C).1.length
        (outWires [Val.wire u0]) := by
    intro j
    unfold kp
    rw [decide_eq_true_eq, coneEq]
  have hu0n : u0 ∈ cP N (pass N (zeroing Z) C).1 (pass N (zeroing Z) C).1.length
      (outWires [Val.wire u0]) := by
    apply cPsub
    simp [outWires, Val.wireOf]
  have liveOf : ∀ w, w ∈ cP N (pass N (zeroing Z) C).1 (pass N (zeroing Z) C).1.length
      (outWires [Val.wire u0]) → Live N (kp N (pass N (zeroing Z) C).1 u0) w := by
    intro w hw
    by_cases hwN : w < N
    · exact Or.inl hwN
    · refine Or.inr ⟨by omega, ?_⟩
      rw [hkp]
      have e : N + (w - N) = w := by omega
      rw [e]
      exact hw
  have hcl : ∀ j, j < (pass N (zeroing Z) C).1.length → kp N (pass N (zeroing Z) C).1 u0 j = true →
      ∀ i ∈ ((pass N (zeroing Z) C).1.getD j ⟨GateOp.or, []⟩).inputs,
        Live N (kp N (pass N (zeroing Z) C).1 u0) i := by
    intro j hj hk i hi
    exact liveOf i (cPclosed N _ hE _ _ j hj ((hkp j).mp hk) i hi)
  have horig : ∀ j, j < (pass N (zeroing Z) C).1.length → kp N (pass N (zeroing Z) C).1 u0 j = true →
      u0 = N + j ∨ ∃ j2, j2 < (pass N (zeroing Z) C).1.length ∧
        kp N (pass N (zeroing Z) C).1 u0 j2 = true ∧
        N + j ∈ ((pass N (zeroing Z) C).1.getD j2 ⟨GateOp.or, []⟩).inputs := by
    intro j _ hk
    rcases cPorigin N _ _ _ (N + j) ((hkp j).mp hk) with h | ⟨j2, hj2, hm, hw⟩
    · left
      have : N + j = u0 := by simpa [outWires, Val.wireOf] using h
      exact this.symm
    · exact Or.inr ⟨j2, hj2, (hkp j2).mpr hm, hw⟩
  have hpe := pruneExtra N (pass N (zeroing Z) C).1 u0 hE
  have hce : circuitExtra N ⟨pgates N (pass N (zeroing Z) C).1 (kp N (pass N (zeroing Z) C).1 u0),
      renum N (kp N (pass N (zeroing Z) C).1 u0) u0⟩ =
      extra N (prune N ⟨(pass N (zeroing Z) C).1, [Val.wire u0]⟩).gates
        (foldedOut (prune N ⟨(pass N (zeroing Z) C).1, [Val.wire u0]⟩)) := rfl
  refine ⟨⟨pgates N (pass N (zeroing Z) C).1 (kp N (pass N (zeroing Z) C).1 u0),
      renum N (kp N (pass N (zeroing Z) C).1 u0) u0⟩,
    pruneFolded N _ _ u0 hK hu0 (liveOf u0 hu0n) hcl horig, ?_, ?_, ?_, ?_⟩
  · rw [hce]
    exact Nat.le_trans hpe (extraWeak N C (zeroing Z) hF u0 hv)
  · rintro ⟨w, hw, hw2, hc⟩
    rw [hce]
    have hs := extraStrict N C (zeroing Z) hF u0 hv w hw hw2 hc
    omega
  · show (pgates N (pass N (zeroing Z) C).1 (kp N (pass N (zeroing Z) C).1 u0)).length ≤ _
    rw [pgLen]
    unfold cnt
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  · intro x hN
    obtain ⟨s1, _, s3, _⟩ := foldSem N C Z hF x hN
    have hol : C.output < (pass N (zeroing Z) C).2.length := by
      rw [← s1, wLen, mask, pinLen]
      exact hF.1
    have r := s3 C.output hol
    rw [hv] at r
    have l := pruneVal N _ _ hK hcl x hN u0 hu0 (liveOf u0 hu0n)
    show (W (pgates N (pass N (zeroing Z) C).1 (kp N (pass N (zeroing Z) C).1 u0)) x).getD
        (renum N (kp N (pass N (zeroing Z) C).1 u0) u0) false =
      (W C.gates (mask N Z x)).getD C.output false
    rw [l, r]
    rfl

theorem foldConst (N : ℕ) (C : Circuit) (Z : Finset ℕ) (hF : IsFolded N C) (c : Bool)
    (hv : (pass N (zeroing Z) C).2.getD C.output (Val.const false) = Val.const c) :
    ∀ x : List Bool, x.length = N → C.eval (mask N Z x) = c := by
  intro x hN
  obtain ⟨s1, _, s3, _⟩ := foldSem N C Z hF x hN
  have hol : C.output < (pass N (zeroing Z) C).2.length := by
    rw [← s1, wLen, mask, pinLen]
    exact hF.1
  have r := s3 C.output hol
  rw [hv] at r
  exact r

theorem foldFewer (N : ℕ) (C : Circuit) (Z : Finset ℕ) (hF : IsFolded N C) (x0 j : ℕ)
    (hx : x0 < N) (hz : x0 ∈ Z) (hj : j < C.gates.length)
    (hr : x0 ∈ (C.gates.getD j ⟨GateOp.or, []⟩).inputs) :
    (pass N (zeroing Z) C).1.length + 1 ≤ C.gates.length := by
  obtain ⟨a, b, hin, _, ha, hb, hop⟩ := gateForm N C hF j hj
  have hzv := zeroVal N C Z x0 hx hz
  have h := foldCount N (initVals N (zeroing Z)) C.gates {j} (by
    intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    rw [getDmem C.gates i hj] at hin hop
    refine ⟨C.gates[i], List.getElem?_eq_getElem hj, hop, a, b, hin, ?_, ?_, false, ?_⟩
    · rw [initLen]; exact ha
    · rw [initLen]; exact hb
    · rw [getDmem C.gates i hj, hin] at hr
      have hr' : x0 = a ∨ x0 = b := by simpa using hr
      rcases hr' with e | e
      · left
        rw [← e]
        exact hzv
      · right
        rw [← e]
        exact hzv)
  rw [Finset.card_singleton] at h
  exact h

def gr (E : ℕ → ℕ → Bool) (Zd : Finset ℕ) : ℕ → ℕ → Bool :=
  fun x y => E x y && decide (x ∉ Zd) && decide (y ∉ Zd)

def Wn {ι : Type} (Ws : Finset ι) (vt : ι → Finset ℕ) (Zd : Finset ℕ) : ℕ :=
  (Ws.filter (fun ω => Disjoint (vt ω) Zd)).card

def Rp (n N : ℕ) (C : Circuit) (R : ℕ → ℕ → Bool) : Prop :=
  ∀ x y, Opp n N x y → C.eval (pin N (duo x y)) = R x y

def GH {ι : Type} (n N : ℕ) (E : ℕ → ℕ → Bool) (Ws : Finset ι) (vt : ι → Finset ℕ) : Prop :=
  (∀ x, (Ws.filter (fun ω => x ∈ vt ω)).card ≤ 4) ∧
  (∀ Zd ω, ω ∈ Ws → Disjoint (vt ω) Zd →
    (∃ x y, Opp n N x y ∧ gr E Zd x y = true) ∧ (∃ x y, Opp n N x y ∧ gr E Zd x y = false)) ∧
  (3 ≤ Ws.card → ∀ x, x < N → ∃ y, Opp n N x y ∧ E x y = false) ∧
  (∀ Zd ω x, ω ∈ Ws → Disjoint (vt ω) Zd → x ∈ vt ω →
    x < N ∧ (∃ y, Opp n N x y ∧ gr E Zd x y = true) ∧
    (∀ y, Opp n N x y → (∀ y', Opp n N x y' → gr E Zd x y' = true → y' = y) →
      (∀ x', Opp n N y x' → gr E Zd y x' = true → x' = x) → False) ∧
    (∀ x', x' < N → x' ≠ x → (x' < n ↔ x < n) →
      (∀ o, Opp n N x o → gr E Zd x o = gr E Zd x' o) → False))

theorem pinCongr (N : ℕ) (s t : ℕ → Bool) (h : ∀ k, k < N → s k = t k) : pin N s = pin N t := by
  unfold pin
  apply List.map_congr_left
  intro k hk
  exact h k (List.mem_range.mp hk)

theorem maskPin (N : ℕ) (Z : Finset ℕ) (s : ℕ → Bool) :
    mask N Z (pin N s) = pin N (fun k => if k ∈ Z then false else s k) := by
  unfold mask
  apply pinCongr
  intro k hk
  rw [pinGet N s k hk]

theorem soloFalse (n N : ℕ) (C : Circuit) (R : ℕ → ℕ → Bool) (hF : IsFolded N C)
    (hR : Rp n N C R) (b : ℕ) (hNF : ∃ y, Opp n N b y ∧ R b y = false) :
    C.eval (pin N (solo b)) = false := by
  obtain ⟨y, hy, hf⟩ := hNF
  cases h : C.eval (pin N (solo b))
  · rfl
  · have hm := pinMono N C hF (solo b) (duo b y) (by
      intro k hk
      simp only [solo, duo, decide_eq_true_eq] at hk ⊢
      exact Or.inl hk) h
    rw [hR b y hy, hf] at hm
    exact absurd hm (by simp)

theorem maskRep (n N : ℕ) (C : Circuit) (E : ℕ → ℕ → Bool) (Zd Z : Finset ℕ) (hF : IsFolded N C)
    (hR : Rp n N C (gr E Zd)) (hNF : ∀ x, x < N → ∃ y, Opp n N x y ∧ gr E Zd x y = false)
    (a b : ℕ) (hab : Opp n N a b) :
    C.eval (mask N Z (pin N (duo a b))) = gr E (Zd ∪ Z) a b := by
  rw [maskPin]
  by_cases ha : a ∈ Z
  · have hg : gr E (Zd ∪ Z) a b = false := by
      simp [gr, ha]
    rw [hg]
    by_cases hb : b ∈ Z
    · cases h : C.eval (pin N fun k => if k ∈ Z then false else duo a b k)
      · rfl
      · have hm := pinMono N C hF _ (solo b) (by
          intro k hk
          by_cases hkZ : k ∈ Z
          · rw [ifPos hkZ] at hk
            exact absurd hk (by simp)
          · rw [ifNeg hkZ] at hk
            simp only [duo, solo, decide_eq_true_eq] at hk ⊢
            rcases hk with e | e
            · exact absurd (e ▸ ha) hkZ
            · exact e) h
        rw [soloFalse n N C _ hF hR b (hNF b hab.2.1)] at hm
        exact absurd hm (by simp)
    · have e : pin N (fun k => if k ∈ Z then false else duo a b k) = pin N (solo b) := by
        apply pinCongr
        intro k _
        by_cases hkZ : k ∈ Z
        · rw [ifPos hkZ]
          have : k ≠ b := fun e => hb (e ▸ hkZ)
          simp [solo, this]
        · rw [ifNeg hkZ]
          have : k ≠ a := fun e => hkZ (e ▸ ha)
          simp [duo, solo, this]
      rw [e]
      exact soloFalse n N C _ hF hR b (hNF b hab.2.1)
  · by_cases hb : b ∈ Z
    · have hg : gr E (Zd ∪ Z) a b = false := by
        simp [gr, hb]
      rw [hg]
      have e : pin N (fun k => if k ∈ Z then false else duo a b k) = pin N (solo a) := by
        apply pinCongr
        intro k _
        by_cases hkZ : k ∈ Z
        · rw [ifPos hkZ]
          have : k ≠ a := fun e => ha (e ▸ hkZ)
          simp [solo, this]
        · rw [ifNeg hkZ]
          have : k ≠ b := fun e => hkZ (e ▸ hb)
          simp [duo, solo, this]
      rw [e]
      exact soloFalse n N C _ hF hR a (hNF a hab.1)
    · have e : pin N (fun k => if k ∈ Z then false else duo a b k) = pin N (duo a b) := by
        apply pinCongr
        intro k _
        by_cases hkZ : k ∈ Z
        · rw [ifPos hkZ]
          have k1 : k ≠ a := fun e => ha (e ▸ hkZ)
          have k2 : k ≠ b := fun e => hb (e ▸ hkZ)
          simp [duo, k1, k2]
        · rw [ifNeg hkZ]
      rw [e, hR a b hab]
      simp [gr, ha, hb]

theorem extraPos (N : ℕ) (C : Circuit) (w : ℕ) (hw : w < N + C.gates.length)
    (h2 : 2 ≤ readers C.gates (some C.output) w) : 1 ≤ circuitExtra N C := by
  unfold circuitExtra extra
  have h := Finset.single_le_sum (f := fun w => readers C.gates (some C.output) w - 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hw)
  have h' : readers C.gates (some C.output) w - 1 ≤
      ∑ w ∈ Finset.range (N + C.gates.length), (readers C.gates (some C.output) w - 1) := h
  omega

theorem wnMono {ι : Type} (Ws : Finset ι) (vt : ι → Finset ℕ) (Zd Z : Finset ℕ) :
    Wn Ws vt (Zd ∪ Z) ≤ Wn Ws vt Zd := by
  unfold Wn
  apply Finset.card_le_card
  intro ω hω
  rw [Finset.mem_filter] at hω ⊢
  exact ⟨hω.1, (Finset.disjoint_union_right.mp hω.2).1⟩

theorem wnDrop {ι : Type} [DecidableEq ι] (Ws : Finset ι) (vt : ι → Finset ℕ) (Zd : Finset ℕ) (x : ℕ)
    (h4 : (Ws.filter (fun ω => x ∈ vt ω)).card ≤ 4) :
    Wn Ws vt Zd ≤ Wn Ws vt (Zd ∪ {x}) + 4 := by
  unfold Wn
  have hsub : Ws.filter (fun ω => Disjoint (vt ω) Zd) ⊆
      Ws.filter (fun ω => Disjoint (vt ω) (Zd ∪ {x})) ∪ Ws.filter (fun ω => x ∈ vt ω) := by
    intro ω hω
    rw [Finset.mem_filter] at hω
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hx : x ∈ vt ω
    · exact Or.inr ⟨hω.1, hx⟩
    · left
      refine ⟨hω.1, ?_⟩
      rw [Finset.disjoint_union_right, Finset.disjoint_singleton_right]
      exact ⟨hω.2, hx⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (Ws.filter (fun ω => Disjoint (vt ω) (Zd ∪ {x})))
    (Ws.filter (fun ω => x ∈ vt ω))
  omega

theorem wnZero {ι : Type} (n N : ℕ) (E : ℕ → ℕ → Bool) (Ws : Finset ι) (vt : ι → Finset ℕ)
    (hG : GH n N E Ws vt) (Zd : Finset ℕ) (c : Bool)
    (hc : ∀ a b, Opp n N a b → gr E Zd a b = c) : Wn Ws vt Zd = 0 := by
  unfold Wn
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ω hω hd
  obtain ⟨⟨x, y, hxy, ht⟩, ⟨x', y', hxy', hf⟩⟩ := hG.2.1 Zd ω hω hd
  rw [hc x y hxy] at ht
  rw [hc x' y' hxy'] at hf
  rw [ht] at hf
  exact absurd hf (by simp)

theorem zeroMove {ι : Type} (n N : ℕ) (E : ℕ → ℕ → Bool) (Ws : Finset ι) (vt : ι → Finset ℕ)
    (hG : GH n N E Ws vt) (C : Circuit) (Zd Z : Finset ℕ) (hF : IsFolded N C)
    (hR : Rp n N C (gr E Zd)) (hNF : ∀ x, x < N → ∃ y, Opp n N x y ∧ gr E Zd x y = false)
    (ih : ∀ (C' : Circuit) (Zd' : Finset ℕ), C'.gates.length < C.gates.length → IsFolded N C' →
      Rp n N C' (gr E Zd') → Wn Ws vt Zd' ≤ 8 * circuitExtra N C' + 2)
    (x0 j : ℕ) (hx0 : x0 < N) (hx0Z : x0 ∈ Z) (hj : j < C.gates.length)
    (hrj : x0 ∈ (C.gates.getD j ⟨GateOp.or, []⟩).inputs)
    (k d : ℕ) (hk : Wn Ws vt Zd ≤ Wn Ws vt (Zd ∪ Z) + k) (hkd : k ≤ 8 * d) (hd : d ≤ 1)
    (hs : d = 1 → ∃ w, w < N + C.gates.length ∧ 2 ≤ readers C.gates (some C.output) w ∧
      ∃ c, (pass N (zeroing Z) C).2.getD w (Val.const false) = Val.const c) :
    Wn Ws vt Zd ≤ 8 * circuitExtra N C + 2 := by
  cases hv : (pass N (zeroing Z) C).2.getD C.output (Val.const false) with
  | const c =>
    have hconst := foldConst N C Z hF c hv
    have hz : Wn Ws vt (Zd ∪ Z) = 0 := by
      apply wnZero n N E Ws vt hG (Zd ∪ Z) c
      intro a b hab
      rw [← maskRep n N C E Zd Z hF hR hNF a b hab]
      exact hconst _ (pinLen N _)
    by_cases hd1 : d = 1
    · obtain ⟨w, hw, hw2, _⟩ := hs hd1
      have := extraPos N C w hw hw2
      omega
    · have : d = 0 := by omega
      omega
  | wire u0 =>
    obtain ⟨C', hF', hweak, hstrict, hlen, heval⟩ := foldCircuit N C Z hF u0 hv
    have hfew := foldFewer N C Z hF x0 j hx0 hx0Z hj hrj
    have hR' : Rp n N C' (gr E (Zd ∪ Z)) := by
      intro a b hab
      rw [heval _ (pinLen N _)]
      exact maskRep n N C E Zd Z hF hR hNF a b hab
    have hih := ih C' (Zd ∪ Z) (by omega) hF' hR'
    by_cases hd1 : d = 1
    · have := hstrict (hs hd1)
      omega
    · have : d = 0 := by omega
      omega

theorem pairZero (N : ℕ) (C : Circuit) (Z : Finset ℕ) (j r c : ℕ) (hj : j < C.gates.length)
    (hin : (C.gates.getD j ⟨GateOp.or, []⟩).inputs = [r, c])
    (hop : (C.gates.getD j ⟨GateOp.or, []⟩).op = GateOp.or) (hr : r < N) (hc : c < N)
    (hrZ : r ∈ Z) (hcZ : c ∈ Z) :
    (pass N (zeroing Z) C).2.getD (N + j) (Val.const false) = Val.const false := by
  obtain ⟨pre, g, suf, hs, hlen, hg⟩ : ∃ pre g suf, C.gates = pre ++ g :: suf ∧ pre.length = j ∧
      g = C.gates.getD j ⟨GateOp.or, []⟩ := by
    refine ⟨C.gates.take j, C.gates[j], C.gates.drop (j + 1), ?_, ?_, ?_⟩
    · rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
    · rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
    · exact (getDmem C.gates j hj).symm
  rw [← hg] at hin hop
  have hp : pass N (zeroing Z) C = suf.foldl (passStep N)
      (passStep N (pre.foldl (passStep N) ([], initVals N (zeroing Z))) g) := by
    unfold pass
    rw [hs, List.foldl_append, List.foldl_cons]
  have hl : (pre.foldl (passStep N) ([], initVals N (zeroing Z))).2.length = N + j := by
    have := runLen N (initVals N (zeroing Z)) pre
    rw [initLen, hlen] at this
    exact this
  have hr' : (pre.foldl (passStep N) ([], initVals N (zeroing Z))).2.getD r (Val.const false) =
      Val.const false := by
    rw [foldlKeep N pre ([], initVals N (zeroing Z)) r (by rw [initLen]; exact hr),
      initGetZ N Z r hr, ifPos hrZ]
  have hc' : (pre.foldl (passStep N) ([], initVals N (zeroing Z))).2.getD c (Val.const false) =
      Val.const false := by
    rw [foldlKeep N pre ([], initVals N (zeroing Z)) c (by rw [initLen]; exact hc),
      initGetZ N Z c hc, ifPos hcZ]
  have hstep := stepValEq N (pre.foldl (passStep N) ([], initVals N (zeroing Z))) g (Val.const false)
    (by
      rw [hop, hin]
      show simpGate GateOp.or
        [(pre.foldl (passStep N) ([], initVals N (zeroing Z))).2.getD r (Val.const false),
          (pre.foldl (passStep N) ([], initVals N (zeroing Z))).2.getD c (Val.const false)] = _
      rw [hr', hc']
      rfl)
  rw [hp, hstep, foldlKeep N suf _ (N + j) (by
    show N + j < ((pre.foldl (passStep N) ([], initVals N (zeroing Z))).2 ++ [Val.const false]).length
    rw [List.length_append, hl, List.length_singleton]
    omega)]
  show ((pre.foldl (passStep N) ([], initVals N (zeroing Z))).2 ++ [Val.const false]).getD (N + j)
    (Val.const false) = Val.const false
  rw [← hl, getNewG]

theorem rdrGate (C : Circuit) (x : ℕ) (h : 1 ≤ rdr C x) :
    (∃ j, j < C.gates.length ∧ x ∈ (C.gates.getD j ⟨GateOp.or, []⟩).inputs) ∨ C.output = x := by
  by_cases ho : C.output = x
  · exact Or.inr ho
  · left
    have hr : rdr C x = C.gates.countP (fun g => decide (x ∈ g.inputs)) +
        if some C.output = some x then 1 else 0 := by
      unfold rdr readers
      rw [List.countP_eq_length_filter]
    rw [ifNeg (by simpa using ho)] at hr
    have hpos : 0 < C.gates.countP (fun g => decide (x ∈ g.inputs)) := by omega
    obtain ⟨g, hg, hx⟩ := List.countP_pos_iff.mp hpos
    obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.mp hg
    refine ⟨j, hj, ?_⟩
    rw [getDmem C.gates j hj, hgj]
    simpa using hx

theorem rdrGate2 (C : Circuit) (x : ℕ) (h : 2 ≤ rdr C x) :
    ∃ j, j < C.gates.length ∧ x ∈ (C.gates.getD j ⟨GateOp.or, []⟩).inputs := by
  have hr : rdr C x = C.gates.countP (fun g => decide (x ∈ g.inputs)) +
      if some C.output = some x then 1 else 0 := by
    unfold rdr readers
    rw [List.countP_eq_length_filter]
  have hpos : 0 < C.gates.countP (fun g => decide (x ∈ g.inputs)) := by
    split at hr <;> omega
  obtain ⟨g, hg, hx⟩ := List.countP_pos_iff.mp hpos
  obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.mp hg
  refine ⟨j, hj, ?_⟩
  rw [getDmem C.gates j hj, hgj]
  simpa using hx

theorem absStep {ι : Type} [DecidableEq ι] (n N : ℕ) (E : ℕ → ℕ → Bool) (Ws : Finset ι)
    (vt : ι → Finset ℕ) (hG : GH n N E Ws vt) (C : Circuit) (Zd : Finset ℕ) (hF : IsFolded N C)
    (hR : Rp n N C (gr E Zd))
    (ih : ∀ (C' : Circuit) (Zd' : Finset ℕ), C'.gates.length < C.gates.length → IsFolded N C' →
      Rp n N C' (gr E Zd') → Wn Ws vt Zd' ≤ 8 * circuitExtra N C' + 2) :
    Wn Ws vt Zd ≤ 8 * circuitExtra N C + 2 := by
  by_cases hW : Wn Ws vt Zd ≤ 2
  · omega
  have h3 : 3 ≤ Ws.card := by
    have : Wn Ws vt Zd ≤ Ws.card := Finset.card_filter_le _ _
    omega
  have hNF : ∀ x, x < N → ∃ y, Opp n N x y ∧ gr E Zd x y = false := by
    intro x hx
    obtain ⟨y, hy, hE⟩ := hG.2.2.1 h3 x hx
    exact ⟨y, hy, by simp [gr, hE]⟩
  by_cases h1 : ∃ x, x < N ∧ 1 ≤ rdr C x ∧ ¬ ∃ ω, ω ∈ Ws ∧ Disjoint (vt ω) Zd ∧ x ∈ vt ω
  · obtain ⟨x, hx, hr, hin⟩ := h1
    rcases rdrGate C x hr with ⟨j, hj, hrj⟩ | ho
    · apply zeroMove n N E Ws vt hG C Zd {x} hF hR hNF ih x j hx (Finset.mem_singleton_self x) hj hrj
        0 0 ?_ (Nat.le_refl _) (Nat.zero_le _) (by intro h; omega)
      rw [Nat.add_zero]
      unfold Wn
      apply Finset.card_le_card
      intro ω hω
      rw [Finset.mem_filter] at hω ⊢
      refine ⟨hω.1, ?_⟩
      rw [Finset.disjoint_union_right, Finset.disjoint_singleton_right]
      exact ⟨hω.2, fun hxω => hin ⟨ω, hω.1, hω.2, hxω⟩⟩
    · exfalso
      obtain ⟨y, hy, hf⟩ := hNF x hx
      have h := hR x y hy
      rw [evalVal, ho, valPin N C _ x hx, hf] at h
      simp [duo] at h
  · by_cases h2 : ∃ x, x < N ∧ 2 ≤ rdr C x
    · obtain ⟨x, hx, hr2⟩ := h2
      obtain ⟨j, hj, hrj⟩ := rdrGate2 C x hr2
      exact zeroMove n N E Ws vt hG C Zd {x} hF hR hNF ih x j hx (Finset.mem_singleton_self x) hj hrj
        4 1 (wnDrop Ws vt Zd x (hG.1 x)) (by omega) (Nat.le_refl _)
        (fun _ => ⟨x, by omega, hr2, false, zeroVal N C {x} x hx (Finset.mem_singleton_self x)⟩)
    · have hact : ∀ x, x < N → 1 ≤ rdr C x → ∃ ω, ω ∈ Ws ∧ Disjoint (vt ω) Zd ∧ x ∈ vt ω := by
        intro x hx hr
        by_contra hc
        exact h1 ⟨x, hx, hr, hc⟩
      have hH : Hyp n N C (gr E Zd) := by
        refine ⟨hF, hR, ?_, hNF, ?_, ?_, ?_⟩
        · intro x hx
          by_contra hc
          exact h2 ⟨x, hx, by omega⟩
        · intro x hx hr
          obtain ⟨ω, hω, hd, hxω⟩ := hact x hx hr
          exact (hG.2.2.2 Zd ω x hω hd hxω).2.1
        · intro x hx hr
          obtain ⟨ω, hω, hd, hxω⟩ := hact x hx hr
          exact (hG.2.2.2 Zd ω x hω hd hxω).2.2.1
        · intro x x' hx hr hx' hne hs
          obtain ⟨ω, hω, hd, hxω⟩ := hact x hx hr
          exact (hG.2.2.2 Zd ω x hω hd hxω).2.2.2 x' hx' hne hs
      obtain ⟨j, hj, hj2, r, c, hin, ho, hop⟩ := structLemma n N C _ hH
      have hk1 := wnDrop Ws vt Zd r (hG.1 r)
      have hk2 := wnDrop Ws vt (Zd ∪ {r}) c (hG.1 c)
      have hun : Zd ∪ {r} ∪ {c} = Zd ∪ {r, c} := by
        rw [Finset.union_assoc, ← Finset.insert_eq]
      rw [hun] at hk2
      exact zeroMove n N E Ws vt hG C Zd {r, c} hF hR hNF ih r j ho.1 (by simp) hj
        (by rw [hin]; simp) 8 1 (by omega) (by omega) (Nat.le_refl _)
        (fun _ => ⟨N + j, by omega, hj2, false,
          pairZero N C {r, c} j r c hj hin hop ho.1 ho.2.1 (by simp) (by simp)⟩)

theorem absMain {ι : Type} [DecidableEq ι] (n N : ℕ) (E : ℕ → ℕ → Bool) (Ws : Finset ι)
    (vt : ι → Finset ℕ) (hG : GH n N E Ws vt) :
    ∀ (g : ℕ) (C : Circuit) (Zd : Finset ℕ), C.gates.length = g → IsFolded N C →
      Rp n N C (gr E Zd) → Wn Ws vt Zd ≤ 8 * circuitExtra N C + 2 := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro C Zd hg hF hR
    exact absStep n N E Ws vt hG C Zd hF hR
      (fun C' Zd' hlt hF' hR' => ih C'.gates.length (by omega) C' Zd' rfl hF' hR')

def Pk (ps : List (List ℕ)) (k : ℕ) : List ℕ := ps.getD k []

def vx (ps : List (List ℕ)) (k i : ℕ) : ℕ := (Pk ps k).getD i 0

def PH (n N : ℕ) (ps : List (List ℕ)) : Prop :=
  (∀ k, k < ps.length → 4 ≤ (Pk ps k).length ∧
    (∀ i, i < (Pk ps k).length → vx ps k i < N) ∧
    ∀ i, i + 1 < (Pk ps k).length → (vx ps k i < n ↔ n ≤ vx ps k (i + 1))) ∧
  (∀ k k' i i', k < ps.length → k' < ps.length → i < (Pk ps k).length → i' < (Pk ps k').length →
    vx ps k i = vx ps k' i' → k = k' ∧ i = i')

def Adj (ps : List (List ℕ)) (x y : ℕ) : Prop :=
  ∃ k, k < ps.length ∧ ∃ i, i + 1 < (Pk ps k).length ∧
    ((vx ps k i = x ∧ vx ps k (i + 1) = y) ∨ (vx ps k i = y ∧ vx ps k (i + 1) = x))

theorem adjSymm {ps : List (List ℕ)} {x y : ℕ} (h : Adj ps x y) : Adj ps y x := by
  obtain ⟨k, hk, i, hi, h1 | h1⟩ := h
  · exact ⟨k, hk, i, hi, Or.inr h1⟩
  · exact ⟨k, hk, i, hi, Or.inl h1⟩

theorem opp1 (n N : ℕ) (ps : List (List ℕ)) (hP : PH n N ps) (k i : ℕ) (hk : k < ps.length)
    (hi : i + 1 < (Pk ps k).length) : Opp n N (vx ps k i) (vx ps k (i + 1)) := by
  obtain ⟨_, hlt, halt⟩ := hP.1 k hk
  have h1 := halt i hi
  exact ⟨hlt i (by omega), hlt (i + 1) hi, by omega⟩

theorem opp3 (n N : ℕ) (ps : List (List ℕ)) (hP : PH n N ps) (k i : ℕ) (hk : k < ps.length)
    (hi : i + 3 < (Pk ps k).length) : Opp n N (vx ps k i) (vx ps k (i + 3)) := by
  obtain ⟨_, hlt, halt⟩ := hP.1 k hk
  have h1 := halt i (by omega)
  have h2 : (vx ps k (i + 1) < n ↔ n ≤ vx ps k (i + 2)) := halt (i + 1) (by omega)
  have h3 : (vx ps k (i + 2) < n ↔ n ≤ vx ps k (i + 3)) := halt (i + 2) (by omega)
  exact ⟨hlt i (by omega), hlt (i + 3) hi, by omega⟩

theorem adjI (ps : List (List ℕ)) (k i : ℕ) (hk : k < ps.length) (hi : i + 1 < (Pk ps k).length) :
    Adj ps (vx ps k i) (vx ps k (i + 1)) :=
  ⟨k, hk, i, hi, Or.inl ⟨rfl, rfl⟩⟩

theorem adjPos (n N : ℕ) (ps : List (List ℕ)) (hP : PH n N ps) (x y k j : ℕ) (h : Adj ps x y)
    (hk : k < ps.length) (hj : j < (Pk ps k).length) (hy : vx ps k j = y) :
    (j + 1 < (Pk ps k).length ∧ x = vx ps k (j + 1)) ∨ (1 ≤ j ∧ x = vx ps k (j - 1)) := by
  obtain ⟨k', hk', i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · obtain ⟨e1, e2⟩ := hP.2 k' k (i + 1) j hk' hk hi hj (h2.trans hy.symm)
    subst e1
    right
    refine ⟨by omega, ?_⟩
    rw [← h1]
    congr 1
    omega
  · obtain ⟨e1, e2⟩ := hP.2 k' k i j hk' hk (by omega) hj (h1.trans hy.symm)
    subst e1
    subst e2
    exact Or.inl ⟨hi, h2.symm⟩

theorem nonAdj (n N : ℕ) (ps : List (List ℕ)) (hP : PH n N ps) (k j j' : ℕ) (hk : k < ps.length)
    (hj : j < (Pk ps k).length) (hj' : j' < (Pk ps k).length) (h1 : j' ≠ j + 1) (h2 : j ≠ j' + 1) :
    ¬ Adj ps (vx ps k j) (vx ps k j') := by
  intro h
  rcases adjPos n N ps hP _ _ k j' h hk hj' rfl with ⟨hlt, e⟩ | ⟨hge, e⟩
  · have := (hP.2 k k j (j' + 1) hk hk hj hlt e).2
    omega
  · have := (hP.2 k k j (j' - 1) hk hk hj (by omega) e).2
    omega

theorem grT (E : ℕ → ℕ → Bool) (ps : List (List ℕ)) (hE : ∀ x y, E x y = true ↔ Adj ps x y)
    (Zd : Finset ℕ) (x y : ℕ) (h : Adj ps x y) (hx : x ∉ Zd) (hy : y ∉ Zd) : gr E Zd x y = true := by
  simp [gr, (hE x y).mpr h, hx, hy]

theorem grAdj (E : ℕ → ℕ → Bool) (ps : List (List ℕ)) (hE : ∀ x y, E x y = true ↔ Adj ps x y)
    (Zd : Finset ℕ) (x y : ℕ) (h : gr E Zd x y = true) : Adj ps x y := by
  simp only [gr, Bool.and_eq_true] at h
  exact (hE x y).mp h.1.1

theorem grF (E : ℕ → ℕ → Bool) (ps : List (List ℕ)) (hE : ∀ x y, E x y = true ↔ Adj ps x y)
    (Zd : Finset ℕ) (x y : ℕ) (h : ¬ Adj ps x y) : gr E Zd x y = false := by
  cases hg : gr E Zd x y
  · rfl
  · exact absurd (grAdj E ps hE Zd x y hg) h

def WsOf (ps : List (List ℕ)) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range ps.length).sigma (fun k => Finset.range ((Pk ps k).length - 3))

def vtOf (ps : List (List ℕ)) (ω : Σ _ : ℕ, ℕ) : Finset ℕ :=
  {vx ps ω.1 ω.2, vx ps ω.1 (ω.2 + 1), vx ps ω.1 (ω.2 + 2), vx ps ω.1 (ω.2 + 3)}

theorem wsMem (ps : List (List ℕ)) (ω : Σ _ : ℕ, ℕ) :
    ω ∈ WsOf ps ↔ ω.1 < ps.length ∧ ω.2 + 3 < (Pk ps ω.1).length := by
  unfold WsOf
  rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by omega⟩

theorem vtMem (ps : List (List ℕ)) (ω : Σ _ : ℕ, ℕ) (x : ℕ) :
    x ∈ vtOf ps ω ↔ ∃ t, t ≤ 3 ∧ x = vx ps ω.1 (ω.2 + t) := by
  unfold vtOf
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h | h | h)
    · exact ⟨0, by omega, h⟩
    · exact ⟨1, by omega, h⟩
    · exact ⟨2, by omega, h⟩
    · exact ⟨3, by omega, h⟩
  · rintro ⟨t, ht, h⟩
    have ht' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases ht' with e | e | e | e <;> subst e
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

theorem aliveOf (ps : List (List ℕ)) (ω : Σ _ : ℕ, ℕ) (Zd : Finset ℕ) (hd : Disjoint (vtOf ps ω) Zd)
    (t : ℕ) (ht : t ≤ 3) : vx ps ω.1 (ω.2 + t) ∉ Zd :=
  Finset.disjoint_left.mp hd ((vtMem ps ω _).mpr ⟨t, ht, rfl⟩)

theorem adjOf (n N : ℕ) (ps : List (List ℕ)) (hP : PH n N ps) (k j j1 : ℕ) (hk : k < ps.length)
    (hj : j < (Pk ps k).length) (hj1 : j1 < (Pk ps k).length) (h : j1 = j + 1 ∨ j = j1 + 1) :
    Adj ps (vx ps k j) (vx ps k j1) ∧ Opp n N (vx ps k j) (vx ps k j1) := by
  rcases h with h | h
  · subst h
    exact ⟨adjI ps k j hk hj1, opp1 n N ps hP k j hk hj1⟩
  · subst h
    exact ⟨adjSymm (adjI ps k j1 hk hj), oppSymm (opp1 n N ps hP k j1 hk hj)⟩

theorem nbrChain (n N : ℕ) (ps : List (List ℕ)) (hP : PH n N ps) (E : ℕ → ℕ → Bool)
    (hE : ∀ x y, E x y = true ↔ Adj ps x y) (Zd : Finset ℕ) (k j j1 j2 : ℕ) (hk : k < ps.length)
    (hj : j < (Pk ps k).length) (hj1 : j1 < (Pk ps k).length) (hj2 : j2 < (Pk ps k).length)
    (aj : vx ps k j ∉ Zd) (aj1 : vx ps k j1 ∉ Zd) (aj2 : vx ps k j2 ∉ Zd)
    (h1 : j1 = j + 1 ∨ j = j1 + 1) (h2 : j2 = j1 + 1 ∨ j1 = j2 + 1) (hne : j2 ≠ j) :
    (∃ y, Opp n N (vx ps k j) y ∧ gr E Zd (vx ps k j) y = true) ∧
    (∀ y, Opp n N (vx ps k j) y →
      (∀ y', Opp n N (vx ps k j) y' → gr E Zd (vx ps k j) y' = true → y' = y) →
      (∀ x', Opp n N y x' → gr E Zd y x' = true → x' = vx ps k j) → False) := by
  obtain ⟨ad1, op1⟩ := adjOf n N ps hP k j j1 hk hj hj1 h1
  obtain ⟨ad2, op2⟩ := adjOf n N ps hP k j1 j2 hk hj1 hj2 h2
  have g1 := grT E ps hE Zd _ _ ad1 aj aj1
  have g2 := grT E ps hE Zd _ _ ad2 aj1 aj2
  refine ⟨⟨_, op1, g1⟩, ?_⟩
  intro y _ H1 H2
  have ey := H1 _ op1 g1
  rw [← ey] at H2
  have e := H2 _ op2 g2
  have := (hP.2 k k j2 j hk hk hj2 hj e).2
  exact hne this

theorem twinA (n N : ℕ) (ps : List (List ℕ)) (hP : PH n N ps) (E : ℕ → ℕ → Bool)
    (hE : ∀ x y, E x y = true ↔ Adj ps x y) (Zd : Finset ℕ) (k j j1 j2 : ℕ) (hk : k < ps.length)
    (hj : j < (Pk ps k).length) (hj1 : j1 < (Pk ps k).length) (hj2 : j2 < (Pk ps k).length)
    (aj : vx ps k j ∉ Zd) (aj1 : vx ps k j1 ∉ Zd) (aj2 : vx ps k j2 ∉ Zd)
    (h1 : j1 = j + 1 ∨ j = j1 + 1) (h2 : j2 = j + 1 ∨ j = j2 + 1)
    (far : ∀ j', j' < (Pk ps k).length → (j' = j1 + 1 ∨ j1 = j' + 1) → j' ≠ j →
      (j2 ≠ j' + 1 ∧ j' ≠ j2 + 1))
    (x' : ℕ) (hne : x' ≠ vx ps k j)
    (heq : ∀ o, Opp n N (vx ps k j) o → gr E Zd (vx ps k j) o = gr E Zd x' o) : False := by
  obtain ⟨ad1, op1⟩ := adjOf n N ps hP k j j1 hk hj hj1 h1
  obtain ⟨ad2, op2⟩ := adjOf n N ps hP k j j2 hk hj hj2 h2
  have g1 := grT E ps hE Zd _ _ ad1 aj aj1
  have g2 := grT E ps hE Zd _ _ ad2 aj aj2
  rw [heq _ op1] at g1
  rw [heq _ op2] at g2
  have a1 := grAdj E ps hE Zd _ _ g1
  have a2 := grAdj E ps hE Zd _ _ g2
  rcases adjPos n N ps hP x' _ k j1 a1 hk hj1 rfl with ⟨hlt, e⟩ | ⟨hge, e⟩
  · by_cases hjj : j1 + 1 = j
    · exact hne (by rw [e, hjj])
    · obtain ⟨f1, f2⟩ := far (j1 + 1) hlt (Or.inl rfl) hjj
      rw [e] at a2
      exact nonAdj n N ps hP k (j1 + 1) j2 hk hlt hj2 f1 f2 a2
  · by_cases hjj : j1 - 1 = j
    · exact hne (by rw [e, hjj])
    · obtain ⟨f1, f2⟩ := far (j1 - 1) (by omega) (Or.inr (by omega)) hjj
      rw [e] at a2
      exact nonAdj n N ps hP k (j1 - 1) j2 hk (by omega) hj2 f1 f2 a2

theorem twinB (n N : ℕ) (ps : List (List ℕ)) (hP : PH n N ps) (E : ℕ → ℕ → Bool)
    (hE : ∀ x y, E x y = true ↔ Adj ps x y) (Zd : Finset ℕ) (k j j1 j2 : ℕ) (hk : k < ps.length)
    (hj : j < (Pk ps k).length) (hj1 : j1 < (Pk ps k).length) (hj2 : j2 < (Pk ps k).length)
    (aj : vx ps k j ∉ Zd) (aj1 : vx ps k j1 ∉ Zd) (aj2 : vx ps k j2 ∉ Zd)
    (h1 : j1 = j + 1 ∨ j = j1 + 1) (h2 : j2 ≠ j + 1 ∧ j ≠ j2 + 1)
    (hop : Opp n N (vx ps k j) (vx ps k j2))
    (near : ∀ j', j' < (Pk ps k).length → (j' = j1 + 1 ∨ j1 = j' + 1) → j' ≠ j →
      (vx ps k j' ∉ Zd ∧ (j2 = j' + 1 ∨ j' = j2 + 1)))
    (x' : ℕ) (hne : x' ≠ vx ps k j)
    (heq : ∀ o, Opp n N (vx ps k j) o → gr E Zd (vx ps k j) o = gr E Zd x' o) : False := by
  obtain ⟨ad1, op1⟩ := adjOf n N ps hP k j j1 hk hj hj1 h1
  have g1 := grT E ps hE Zd _ _ ad1 aj aj1
  rw [heq _ op1] at g1
  have a1 := grAdj E ps hE Zd _ _ g1
  have fin : ∀ j', j' < (Pk ps k).length → (j' = j1 + 1 ∨ j1 = j' + 1) → j' ≠ j →
      x' = vx ps k j' → False := by
    intro j' hj' hadj hjj e
    obtain ⟨al, ad⟩ := near j' hj' hadj hjj
    obtain ⟨ad2, _⟩ := adjOf n N ps hP k j' j2 hk hj' hj2 ad
    have g2 := grT E ps hE Zd _ _ ad2 al aj2
    rw [← e, ← heq _ hop] at g2
    exact nonAdj n N ps hP k j j2 hk hj hj2 h2.1 h2.2 (grAdj E ps hE Zd _ _ g2)
  rcases adjPos n N ps hP x' _ k j1 a1 hk hj1 rfl with ⟨hlt, e⟩ | ⟨hge, e⟩
  · by_cases hjj : j1 + 1 = j
    · exact hne (by rw [e, hjj])
    · exact fin (j1 + 1) hlt (Or.inl rfl) hjj e
  · by_cases hjj : j1 - 1 = j
    · exact hne (by rw [e, hjj])
    · exact fin (j1 - 1) (by omega) (Or.inr (by omega)) hjj e

theorem eFalse (E : ℕ → ℕ → Bool) (ps : List (List ℕ)) (hE : ∀ x y, E x y = true ↔ Adj ps x y)
    (x y : ℕ) (h : ¬ Adj ps x y) : E x y = false := by
  cases hg : E x y
  · rfl
  · exact absurd ((hE x y).mp hg) h

theorem ghOf (n N : ℕ) (ps : List (List ℕ)) (hP : PH n N ps) (E : ℕ → ℕ → Bool)
    (hE : ∀ x y, E x y = true ↔ Adj ps x y) : GH n N E (WsOf ps) (vtOf ps) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hne : (Finset.filter (fun ω => x ∈ vtOf ps ω) (WsOf ps)).Nonempty
    · obtain ⟨ω0, h0⟩ := hne
      rw [Finset.mem_filter] at h0
      obtain ⟨t0, ht0, e0⟩ := (vtMem ps ω0 x).mp h0.2
      have hw0 := (wsMem ps ω0).mp h0.1
      refine Nat.le_trans (Finset.card_le_card (t := ({⟨ω0.1, ω0.2 + t0⟩, ⟨ω0.1, ω0.2 + t0 - 1⟩,
        ⟨ω0.1, ω0.2 + t0 - 2⟩, ⟨ω0.1, ω0.2 + t0 - 3⟩} : Finset (Σ _ : ℕ, ℕ))) ?_) Finset.card_le_four
      intro ω hω
      rw [Finset.mem_filter] at hω
      obtain ⟨t, ht, e⟩ := (vtMem ps ω x).mp hω.2
      have hw := (wsMem ps ω).mp hω.1
      obtain ⟨e1, e2⟩ := hP.2 ω.1 ω0.1 (ω.2 + t) (ω0.2 + t0) hw.1 hw0.1 (by omega) (by omega)
        (e.symm.trans e0)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have ht' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
      rcases ht' with h | h | h | h
      · exact Or.inl (Sigma.ext e1 (heq_of_eq (by show ω.2 = ω0.2 + t0; omega)))
      · exact Or.inr (Or.inl (Sigma.ext e1 (heq_of_eq (by show ω.2 = ω0.2 + t0 - 1; omega))))
      · exact Or.inr (Or.inr (Or.inl (Sigma.ext e1 (heq_of_eq (by show ω.2 = ω0.2 + t0 - 2; omega)))))
      · exact Or.inr (Or.inr (Or.inr (Sigma.ext e1 (heq_of_eq (by show ω.2 = ω0.2 + t0 - 3; omega)))))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  · intro Zd ω hω hd
    have hw := (wsMem ps ω).mp hω
    have a0 : vx ps ω.1 ω.2 ∉ Zd := aliveOf ps ω Zd hd 0 (by omega)
    have a1 := aliveOf ps ω Zd hd 1 (by omega)
    exact ⟨⟨vx ps ω.1 ω.2, vx ps ω.1 (ω.2 + 1), opp1 n N ps hP ω.1 ω.2 hw.1 (by omega),
        grT E ps hE Zd _ _ (adjI ps ω.1 ω.2 hw.1 (by omega)) a0 a1⟩,
      ⟨vx ps ω.1 ω.2, vx ps ω.1 (ω.2 + 3), opp3 n N ps hP ω.1 ω.2 hw.1 hw.2,
        grF E ps hE Zd _ _ (nonAdj n N ps hP ω.1 ω.2 (ω.2 + 3) hw.1 (by omega) hw.2 (by omega)
          (by omega))⟩⟩
  · intro h3 x hx
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h3
    have hgood : ∃ ω, ω ∈ WsOf ps ∧ x ≠ vx ps ω.1 (ω.2 + 1) ∧ x ≠ vx ps ω.1 (ω.2 + 2) := by
      by_contra hno
      have bad : ∀ ω, ω ∈ WsOf ps → ∃ t, (t = 1 ∨ t = 2) ∧ x = vx ps ω.1 (ω.2 + t) := by
        intro ω hω
        by_contra hc'
        apply hno
        refine ⟨ω, hω, ?_, ?_⟩
        · intro e
          exact hc' ⟨1, Or.inl rfl, e⟩
        · intro e
          exact hc' ⟨2, Or.inr rfl, e⟩
      obtain ⟨ta, hta, ea⟩ := bad a ha
      obtain ⟨tb, htb, eb⟩ := bad b hb
      obtain ⟨tc, htc, ec⟩ := bad c hc
      have wa := (wsMem ps a).mp ha
      have wb := (wsMem ps b).mp hb
      have wc := (wsMem ps c).mp hc
      obtain ⟨k1, i1⟩ := hP.2 a.1 b.1 (a.2 + ta) (b.2 + tb) wa.1 wb.1 (by omega) (by omega)
        (ea.symm.trans eb)
      obtain ⟨k2, i2⟩ := hP.2 a.1 c.1 (a.2 + ta) (c.2 + tc) wa.1 wc.1 (by omega) (by omega)
        (ea.symm.trans ec)
      have hcase : a.2 = b.2 ∨ a.2 = c.2 ∨ b.2 = c.2 := by omega
      rcases hcase with h | h | h
      · exact hab (Sigma.ext k1 (heq_of_eq h))
      · exact hac (Sigma.ext k2 (heq_of_eq h))
      · exact hbc (Sigma.ext (k1.symm.trans k2) (heq_of_eq h))
    obtain ⟨ω, hω, hb1, hb2⟩ := hgood
    have hw := (wsMem ps ω).mp hω
    obtain ⟨_, hlt, halt⟩ := hP.1 ω.1 hw.1
    have h01 : (vx ps ω.1 ω.2 < n ↔ n ≤ vx ps ω.1 (ω.2 + 1)) := halt ω.2 (by omega)
    have h12 : (vx ps ω.1 (ω.2 + 1) < n ↔ n ≤ vx ps ω.1 (ω.2 + 2)) := halt (ω.2 + 1) (by omega)
    have h23 : (vx ps ω.1 (ω.2 + 2) < n ↔ n ≤ vx ps ω.1 (ω.2 + 3)) := halt (ω.2 + 2) (by omega)
    have l0 := hlt ω.2 (by omega)
    have l1 := hlt (ω.2 + 1) (by omega)
    have l2 := hlt (ω.2 + 2) (by omega)
    have l3 := hlt (ω.2 + 3) (by omega)
    by_cases hs : (x < n ↔ vx ps ω.1 ω.2 < n)
    · by_cases had1 : Adj ps x (vx ps ω.1 (ω.2 + 1))
      · refine ⟨vx ps ω.1 (ω.2 + 3), ⟨hx, l3, by omega⟩, eFalse E ps hE _ _ ?_⟩
        intro had2
        rcases adjPos n N ps hP x _ ω.1 (ω.2 + 1) had1 hw.1 (by omega) rfl with ⟨_, e1⟩ | ⟨_, e1⟩
        · exact hb2 e1
        · rcases adjPos n N ps hP x _ ω.1 (ω.2 + 3) had2 hw.1 hw.2 rfl with ⟨hlt4, e2⟩ | ⟨_, e2⟩
          · have := (hP.2 ω.1 ω.1 (ω.2 + 1 - 1) (ω.2 + 3 + 1) hw.1 hw.1 (by omega) hlt4
              (e1.symm.trans e2)).2
            omega
          · exact hb2 e2
      · exact ⟨vx ps ω.1 (ω.2 + 1), ⟨hx, l1, by omega⟩, eFalse E ps hE _ _ had1⟩
    · by_cases had1 : Adj ps x (vx ps ω.1 ω.2)
      · refine ⟨vx ps ω.1 (ω.2 + 2), ⟨hx, l2, by omega⟩, eFalse E ps hE _ _ ?_⟩
        intro had2
        rcases adjPos n N ps hP x _ ω.1 ω.2 had1 hw.1 (by omega) rfl with ⟨_, e1⟩ | ⟨hge, e1⟩
        · exact hb1 e1
        · rcases adjPos n N ps hP x _ ω.1 (ω.2 + 2) had2 hw.1 (by omega) rfl with ⟨hlt3, e2⟩ | ⟨_, e2⟩
          · have := (hP.2 ω.1 ω.1 (ω.2 - 1) (ω.2 + 2 + 1) hw.1 hw.1 (by omega) hlt3
              (e1.symm.trans e2)).2
            omega
          · exact hb1 e2
      · exact ⟨vx ps ω.1 ω.2, ⟨hx, l0, by omega⟩, eFalse E ps hE _ _ had1⟩
  · intro Zd ω x hω hd hxω
    have hw := (wsMem ps ω).mp hω
    obtain ⟨t, ht, e⟩ := (vtMem ps ω x).mp hxω
    obtain ⟨_, hlt, _⟩ := hP.1 ω.1 hw.1
    have a0 : vx ps ω.1 ω.2 ∉ Zd := aliveOf ps ω Zd hd 0 (by omega)
    have a1 := aliveOf ps ω Zd hd 1 (by omega)
    have a2 := aliveOf ps ω Zd hd 2 (by omega)
    have a3 := aliveOf ps ω Zd hd 3 (by omega)
    have ht' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases ht' with h | h | h | h
    · subst h
      have ex : x = vx ps ω.1 ω.2 := e
      subst ex
      have nc := nbrChain n N ps hP E hE Zd ω.1 ω.2 (ω.2 + 1) (ω.2 + 2) hw.1 (by omega) (by omega)
        (by omega) a0 a1 a2 (Or.inl rfl) (Or.inl rfl) (by omega)
      refine ⟨hlt ω.2 (by omega), nc.1, nc.2, ?_⟩
      intro x' _ hne _ heq
      exact twinB n N ps hP E hE Zd ω.1 ω.2 (ω.2 + 1) (ω.2 + 3) hw.1 (by omega) (by omega) hw.2
        a0 a1 a3 (Or.inl rfl) ⟨by omega, by omega⟩ (opp3 n N ps hP ω.1 ω.2 hw.1 hw.2)
        (by
          intro j' _ hadj hjj
          have ej : j' = ω.2 + 2 := by omega
          subst ej
          exact ⟨a2, Or.inl rfl⟩) x' hne heq
    · subst h
      subst e
      have nc := nbrChain n N ps hP E hE Zd ω.1 (ω.2 + 1) (ω.2 + 2) (ω.2 + 3) hw.1 (by omega)
        (by omega) hw.2 a1 a2 a3 (Or.inl rfl) (Or.inl rfl) (by omega)
      refine ⟨hlt (ω.2 + 1) (by omega), nc.1, nc.2, ?_⟩
      intro x' _ hne _ heq
      exact twinA n N ps hP E hE Zd ω.1 (ω.2 + 1) ω.2 (ω.2 + 2) hw.1 (by omega) (by omega) (by omega)
        a1 a0 a2 (Or.inr rfl) (Or.inl rfl)
        (by
          intro j' _ hadj hjj
          omega) x' hne heq
    · subst h
      subst e
      have nc := nbrChain n N ps hP E hE Zd ω.1 (ω.2 + 2) (ω.2 + 1) ω.2 hw.1 (by omega)
        (by omega) (by omega) a2 a1 a0 (Or.inr rfl) (Or.inr rfl) (by omega)
      refine ⟨hlt (ω.2 + 2) (by omega), nc.1, nc.2, ?_⟩
      intro x' _ hne _ heq
      exact twinA n N ps hP E hE Zd ω.1 (ω.2 + 2) (ω.2 + 3) (ω.2 + 1) hw.1 (by omega) hw.2 (by omega)
        a2 a3 a1 (Or.inl rfl) (Or.inr rfl)
        (by
          intro j' _ hadj hjj
          omega) x' hne heq
    · subst h
      subst e
      have nc := nbrChain n N ps hP E hE Zd ω.1 (ω.2 + 3) (ω.2 + 2) (ω.2 + 1) hw.1 hw.2
        (by omega) (by omega) a3 a2 a1 (Or.inr rfl) (Or.inr rfl) (by omega)
      refine ⟨hlt (ω.2 + 3) hw.2, nc.1, nc.2, ?_⟩
      intro x' _ hne _ heq
      exact twinB n N ps hP E hE Zd ω.1 (ω.2 + 3) (ω.2 + 2) ω.2 hw.1 hw.2 (by omega) (by omega)
        a3 a2 a0 (Or.inr rfl) ⟨by omega, by omega⟩ (oppSymm (opp3 n N ps hP ω.1 ω.2 hw.1 hw.2))
        (by
          intro j' _ hadj hjj
          have ej : j' = ω.2 + 1 := by omega
          subst ej
          exact ⟨a1, Or.inr rfl⟩) x' hne heq

theorem pkGet (ps : List (List ℕ)) (k : ℕ) (hk : k < ps.length) : Pk ps k = ps[k] := by
  unfold Pk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

theorem vxGet (ps : List (List ℕ)) (k i : ℕ) (hi : i < (Pk ps k).length) :
    vx ps k i = (Pk ps k)[i] := by
  unfold vx
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem phOf (n m : ℕ) (ps : List (List ℕ))
    (hps : ∀ p ∈ ps, 4 ≤ p.length ∧ p.Nodup ∧ (∀ w ∈ p, w < n + m) ∧
      ∀ i, i + 1 < p.length → (p.getD i 0 < n ↔ n ≤ p.getD (i + 1) 0))
    (hnd : ps.flatten.Nodup) : PH n (n + m) ps := by
  have hmem : ∀ k, k < ps.length → Pk ps k ∈ ps := by
    intro k hk
    rw [pkGet ps k hk]
    exact List.getElem_mem hk
  constructor
  · intro k hk
    obtain ⟨h4, _, hlt, halt⟩ := hps (Pk ps k) (hmem k hk)
    refine ⟨h4, ?_, halt⟩
    intro i hi
    rw [vxGet ps k i hi]
    exact hlt _ (List.getElem_mem hi)
  · intro k k' i i' hk hk' hi hi' he
    rw [vxGet ps k i hi, vxGet ps k' i' hi'] at he
    by_cases hkk : k = k'
    · subst hkk
      obtain ⟨_, hnod, _, _⟩ := hps (Pk ps k) (hmem k hk)
      exact ⟨rfl, (List.Nodup.getElem_inj_iff hnod).mp he⟩
    · exfalso
      have hpw := (List.nodup_flatten.mp hnd).2
      have hd : ∀ a b, a < b → (ha : a < ps.length) → (hb : b < ps.length) →
          ∀ z, z ∈ ps[a] → z ∈ ps[b] → False := by
        intro a b hab ha hb z hz1 hz2
        exact (List.pairwise_iff_getElem.mp hpw a b ha hb hab) hz1 hz2
      have mm : ∀ (l t : List ℕ) (j : ℕ) (h : j < l.length), l = t → l[j] ∈ t := by
        intro l t j h hl
        subst hl
        exact List.getElem_mem h
      have m1 : (Pk ps k)[i] ∈ ps[k] := mm _ _ i hi (pkGet ps k hk)
      have m2 : (Pk ps k')[i'] ∈ ps[k'] := mm _ _ i' hi' (pkGet ps k' hk')
      rcases Nat.lt_or_gt_of_ne hkk with hlt | hlt
      · exact hd k k' hlt hk hk' _ m1 (he ▸ m2)
      · exact hd k' k hlt hk' hk _ m2 (he ▸ m1)

theorem adjIff (ps : List (List ℕ)) (x y : ℕ) :
    (∃ p ∈ ps, ∃ i < p.length, i + 1 < p.length ∧
      ((p.getD i 0 = x ∧ p.getD (i + 1) 0 = y) ∨ (p.getD i 0 = y ∧ p.getD (i + 1) 0 = x))) ↔
      Adj ps x y := by
  constructor
  · rintro ⟨p, hp, i, _, hi, h⟩
    obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
    have e : Pk ps k = p := by rw [pkGet ps k hk, hpk]
    refine ⟨k, hk, i, by rw [e]; exact hi, ?_⟩
    unfold vx
    rw [e]
    exact h
  · rintro ⟨k, hk, i, hi, h⟩
    refine ⟨Pk ps k, ?_, i, by omega, hi, h⟩
    rw [pkGet ps k hk]
    exact List.getElem_mem hk

theorem oneEachPin (n m : ℕ) (u : Fin n) (v : Fin m) :
    PEqualNP.Represents.oneEach u v = pin (n + m) (duo u.val (n + v.val)) := by
  unfold PEqualNP.Represents.oneEach pin
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < n + m := by simpa using h2
    by_cases hin : i < n
    · rw [List.getElem_append_left (by simpa using hin)]
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, duo]
      have hne : i ≠ n + v.val := by omega
      simp [Fin.ext_iff, hne]
    · rw [List.getElem_append_right (by simpa using hin)]
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, duo, List.length_ofFn]
      have hne : i ≠ u.val := by
        have := u.isLt
        omega
      simp only [Fin.ext_iff, hne, false_or]
      congr 1
      apply propext
      constructor <;> intro h <;> omega

theorem rpOf (n m : ℕ) (ps : List (List ℕ)) (C : Circuit) (E : ℕ → ℕ → Bool)
    (hE : ∀ x y, E x y = true ↔ Adj ps x y)
    (hRep : PEqualNP.Represents.Represents (fun (u : Fin n) (v : Fin m) => decide (∃ p ∈ ps,
      ∃ i < p.length, i + 1 < p.length ∧ ((p.getD i 0 = u.val ∧ p.getD (i + 1) 0 = n + v.val) ∨
        (p.getD i 0 = n + v.val ∧ p.getD (i + 1) 0 = u.val)))) C) :
    Rp n (n + m) C (gr E ∅) := by
  have row : ∀ x y, x < n → n ≤ y → y < n + m → C.eval (pin (n + m) (duo x y)) = gr E ∅ x y := by
    intro x y hx hy hym
    have h := hRep ⟨x, hx⟩ ⟨y - n, by omega⟩
    rw [oneEachPin] at h
    have e : n + (y - n) = y := by omega
    simp only [e] at h
    rw [h, Bool.eq_iff_iff, decide_eq_true_eq, adjIff]
    simp [gr, hE]
  intro x y hxy
  obtain ⟨hx, hy, hs⟩ := hxy
  by_cases hxn : x < n
  · have hyn := hs.mp hxn
    exact row x y hxn (by omega) hy
  · have hyn : y < n := by
      by_contra hc
      exact hxn (hs.mpr hc)
    have e1 : pin (n + m) (duo x y) = pin (n + m) (duo y x) := by
      apply pinCongr
      intro k _
      simp only [duo]
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      exact Or.comm
    have e2 : gr E ∅ x y = gr E ∅ y x := by
      rw [Bool.eq_iff_iff]
      simp only [gr, Finset.notMem_empty, not_false_eq_true, decide_true, Bool.and_true, hE]
      exact ⟨adjSymm, adjSymm⟩
    rw [e1, e2]
    exact row y x hyn (by omega) hx

theorem sumGetD (f : List ℕ → ℕ) : ∀ ps : List (List ℕ),
    ∑ k ∈ Finset.range ps.length, f (ps.getD k []) = (ps.map f).sum := by
  intro ps
  induction ps with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih]
    exact Nat.add_comm _ _

theorem wnAll (ps : List (List ℕ)) :
    Wn (WsOf ps) (vtOf ps) ∅ = (ps.map fun p => p.length - 3).sum := by
  unfold Wn
  rw [Finset.filter_true_of_mem (fun _ _ => Finset.disjoint_empty_right _)]
  unfold WsOf
  rw [Finset.card_sigma]
  simp only [Finset.card_range]
  exact sumGetD (fun p => p.length - 3) ps

theorem pathsMain (n m : ℕ) (ps : List (List ℕ))
    (hps : ∀ p ∈ ps, 4 ≤ p.length ∧ p.Nodup ∧ (∀ w ∈ p, w < n + m) ∧
      ∀ i, i + 1 < p.length → (p.getD i 0 < n ↔ n ≤ p.getD (i + 1) 0))
    (hnd : ps.flatten.Nodup) (C : Circuit) (hF : IsFolded (n + m) C)
    (hRep : PEqualNP.Represents.Represents (fun (u : Fin n) (v : Fin m) => decide (∃ p ∈ ps,
      ∃ i < p.length, i + 1 < p.length ∧ ((p.getD i 0 = u.val ∧ p.getD (i + 1) 0 = n + v.val) ∨
        (p.getD i 0 = n + v.val ∧ p.getD (i + 1) 0 = u.val)))) C) :
    (ps.map fun p => p.length - 3).sum ≤ 8 * circuitExtra (n + m) C + 2 := by
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℕ → Bool, ∀ x y, E x y = true ↔ Adj ps x y :=
    ⟨fun x y => @decide (Adj ps x y) (Classical.propDecidable _), fun x y => by simp⟩
  have hP := phOf n m ps hps hnd
  have hG := ghOf n (n + m) ps hP E hE
  have h := absMain n (n + m) E (WsOf ps) (vtOf ps) hG C.gates.length C ∅ rfl hF
    (rpOf n m ps C E hE hRep)
  rw [wnAll] at h
  exact h

end PEqualNP.Outside.L_meta_17964

open PEqualNP.Outside.L_meta_17964 in
theorem PEqualNP.Outside.L_meta_17964 :
∀ (n m : ℕ) (ps : List (List ℕ)), (∀ p ∈ ps, 4 ≤ p.length ∧ p.Nodup ∧ (∀ w ∈ p, w < n + m) ∧ ∀ i, i + 1 < p.length → (p.getD i 0 < n ↔ n ≤ p.getD (i + 1) 0)) → ps.flatten.Nodup → ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.FoldExtra.IsFolded (n + m) C → PEqualNP.Represents.Represents (fun (u : Fin n) (v : Fin m) => decide (∃ p ∈ ps, ∃ i < p.length, i + 1 < p.length ∧ ((p.getD i 0 = u.val ∧ p.getD (i + 1) 0 = n + v.val) ∨ (p.getD i 0 = n + v.val ∧ p.getD (i + 1) 0 = u.val)))) C → (ps.map fun p => p.length - 3).sum ≤ 8 * PEqualNP.FoldExtra.circuitExtra (n + m) C + 2 := by
  intro n m ps hps hnd C hF hRep
  exact pathsMain n m ps hps hnd C hF hRep
