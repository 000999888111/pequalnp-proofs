import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_17746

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

end PEqualNP.Outside.L_meta_17746

open PEqualNP.Outside.L_meta_17746 in
theorem PEqualNP.Outside.L_meta_17746 :
∀ (N : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (Z : Finset ℕ), PEqualNP.FoldExtra.IsFolded N C → PEqualNP.FoldExtra.foldedOut (PEqualNP.SyntacticFold.fold N (PEqualNP.FoldExtra.zeroing Z) C [C.output]) ≠ none → PEqualNP.FoldExtra.foldedExtra N (PEqualNP.SyntacticFold.fold N (PEqualNP.FoldExtra.zeroing Z) C [C.output]) ≤ PEqualNP.FoldExtra.circuitExtra N C ∧ ((∃ w < N + C.gates.length, 2 ≤ PEqualNP.FoldExtra.readers C.gates (some C.output) w ∧ PEqualNP.FoldExtra.BecomesZero N Z C w) → PEqualNP.FoldExtra.foldedExtra N (PEqualNP.SyntacticFold.fold N (PEqualNP.FoldExtra.zeroing Z) C [C.output]) + 1 ≤ PEqualNP.FoldExtra.circuitExtra N C) := by
  intro N C Z hF hout
  cases hv : (PEqualNP.SyntacticFold.pass N (PEqualNP.FoldExtra.zeroing Z) C).2.getD C.output
      (PEqualNP.SyntacticFold.Val.const false) with
  | const c =>
    exfalso
    apply hout
    show PEqualNP.FoldExtra.foldedOut (PEqualNP.SyntacticFold.prune N
      ⟨(PEqualNP.SyntacticFold.pass N (PEqualNP.FoldExtra.zeroing Z) C).1,
        [(PEqualNP.SyntacticFold.pass N (PEqualNP.FoldExtra.zeroing Z) C).2.getD C.output
          (PEqualNP.SyntacticFold.Val.const false)]⟩) = none
    rw [hv]
    rfl
  | wire u0 =>
    have e : PEqualNP.SyntacticFold.fold N (PEqualNP.FoldExtra.zeroing Z) C [C.output] =
        PEqualNP.SyntacticFold.prune N
          ⟨(PEqualNP.SyntacticFold.pass N (PEqualNP.FoldExtra.zeroing Z) C).1,
            [PEqualNP.SyntacticFold.Val.wire u0]⟩ := by
      show PEqualNP.SyntacticFold.prune N
        ⟨(PEqualNP.SyntacticFold.pass N (PEqualNP.FoldExtra.zeroing Z) C).1,
          [(PEqualNP.SyntacticFold.pass N (PEqualNP.FoldExtra.zeroing Z) C).2.getD C.output
            (PEqualNP.SyntacticFold.Val.const false)]⟩ = _
      rw [hv]
    rw [e]
    obtain ⟨_, hG, _⟩ := classBound N C (PEqualNP.FoldExtra.zeroing Z) hF
    have hp := pruneExtra N (PEqualNP.SyntacticFold.pass N (PEqualNP.FoldExtra.zeroing Z) C).1 u0 hG.2
    constructor
    · exact Nat.le_trans hp (extraWeak N C (PEqualNP.FoldExtra.zeroing Z) hF u0 hv)
    · rintro ⟨w, hw, h2, hz⟩
      have hs := extraStrict N C (PEqualNP.FoldExtra.zeroing Z) hF u0 hv w hw h2
        (zeroConst N Z C hF w hw hz)
      exact Nat.le_trans (Nat.add_le_add_right hp 1) hs
