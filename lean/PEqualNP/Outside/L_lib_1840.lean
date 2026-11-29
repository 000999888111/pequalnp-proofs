import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1840

open PEqualNP.CircuitLowerBounds

/-! Circuit builder -/

def val (x : List Bool) (gs : List Gate) (w : ℕ) : Bool :=
  (Circuit.wires ⟨gs, 0⟩ x).getD w false

theorem fold_prefix (F : List Bool → Gate → Bool) (gs : List Gate) (acc : List Bool) :
    ∃ t, gs.foldl (fun w g => w ++ [F w g]) acc = acc ++ t ∧ t.length = gs.length := by
  induction gs generalizing acc with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons g gs ih =>
    obtain ⟨t, ht, hl⟩ := ih (acc ++ [F acc g])
    refine ⟨[F acc g] ++ t, ?_, ?_⟩
    · simp [List.foldl_cons, ht]
    · simp [hl]

theorem wires_len (x : List Bool) (gs : List Gate) :
    (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := fold_prefix
    (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false)) gs x
  unfold Circuit.wires
  simp only at ht ⊢
  rw [ht]; simp [hl]

theorem val_prefix (x : List Bool) (gs t : List Gate) (w : ℕ) (hw : w < x.length + gs.length) :
    val x (gs ++ t) w = val x gs w := by
  have e : Circuit.wires ⟨gs ++ t, 0⟩ x =
      t.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (Circuit.wires ⟨gs, 0⟩ x) := by
    simp [Circuit.wires, List.foldl_append]
  obtain ⟨u, hu, -⟩ := fold_prefix
    (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false)) t (Circuit.wires ⟨gs, 0⟩ x)
  unfold val
  rw [e, hu]
  have hl : w < (Circuit.wires ⟨gs, 0⟩ x).length := by rw [wires_len]; exact hw
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hl]

theorem val_snoc (x : List Bool) (gs : List Gate) (g : Gate) :
    val x (gs ++ [g]) (x.length + gs.length) =
      g.op.eval (g.inputs.map fun i => val x gs i) := by
  have e : Circuit.wires ⟨gs ++ [g], 0⟩ x =
      Circuit.wires ⟨gs, 0⟩ x ++
        [g.op.eval (g.inputs.map fun i => (Circuit.wires ⟨gs, 0⟩ x).getD i false)] := by
    simp [Circuit.wires, List.foldl_append]
  unfold val
  rw [e, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [wires_len]),
    wires_len]
  simp

def St (n : ℕ) (gs : List Gate) : Prop :=
  PEqualNP.MetaComplexity.Monotone2 ⟨gs, 0⟩ ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack n ⟨gs, 0⟩

theorem St_snoc (n : ℕ) (gs : List Gate) (op : GateOp) (a b : ℕ) (h : St n gs)
    (hop : op = GateOp.and ∨ op = GateOp.or) (ha : a < n + gs.length) (hb : b < n + gs.length) :
    St n (gs ++ [⟨op, [a, b]⟩]) := by
  constructor
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact h.1 g hg
    · simp at hg; subst hg
      refine ⟨?_, by simp⟩
      rcases hop with rfl | rfl <;> simp
  · intro j hj i hi
    simp only [List.length_append, List.length_cons, List.length_nil] at hj
    by_cases hjl : j < gs.length
    · have e : PEqualNP.MetaComplexity.NestedCover.gateAt ⟨gs ++ [⟨op, [a, b]⟩], 0⟩ j =
          PEqualNP.MetaComplexity.NestedCover.gateAt ⟨gs, 0⟩ j := by
        simp [PEqualNP.MetaComplexity.NestedCover.gateAt, List.getD_eq_getElem?_getD,
          List.getElem?_append_left hjl]
      rw [e] at hi
      exact h.2 j hjl i hi
    · have : j = gs.length := by omega
      subst this
      have e : PEqualNP.MetaComplexity.NestedCover.gateAt ⟨gs ++ [⟨op, [a, b]⟩], 0⟩ gs.length =
          ⟨op, [a, b]⟩ := by
        simp [PEqualNP.MetaComplexity.NestedCover.gateAt, List.getD_eq_getElem?_getD]
      rw [e] at hi
      simp at hi
      rcases hi with rfl | rfl <;> assumption

section Builder

variable {ι : Type} (N : ℕ) (x : ι → List Bool) (hx : ∀ s, (x s).length = N)

def H (gs : List Gate) (w : ℕ) (P : ι → Prop) : Prop :=
  w < N + gs.length ∧ ∀ s, val (x s) gs w = true ↔ P s

def Ext (gs : List Gate) (c : ℕ) (R : List Gate → Prop) : Prop :=
  ∃ gs', St N gs' ∧ gs <+: gs' ∧ gs'.length ≤ gs.length + c ∧ R gs'

include hx

theorem H_mono {gs gs' : List Gate} {w : ℕ} {P : ι → Prop}
    (h : H N x gs w P) (hp : gs <+: gs') : H N x gs' w P := by
  obtain ⟨t, rfl⟩ := hp
  refine ⟨?_, fun s => ?_⟩
  · have := h.1; simp only [List.length_append]; omega
  · rw [val_prefix (x s) gs t w (by rw [hx s]; exact h.1)]; exact h.2 s

omit hx in
theorem H_iff {gs : List Gate} {w : ℕ} {P Q : ι → Prop}
    (h : H N x gs w P) (e : ∀ s, P s ↔ Q s) : H N x gs w Q :=
  ⟨h.1, fun s => (h.2 s).trans (e s)⟩

theorem and2 (gs : List Gate) (hs : St N gs) (a b : ℕ) (P Q : ι → Prop)
    (ha : H N x gs a P) (hb : H N x gs b Q) :
    Ext N gs 1 (fun gs' => ∃ w, H N x gs' w (fun s => P s ∧ Q s)) := by
  refine ⟨gs ++ [⟨GateOp.and, [a, b]⟩], St_snoc _ _ _ _ _ hs (Or.inl rfl) ha.1 hb.1,
    List.prefix_append _ _, by simp, N + gs.length, by simp, fun s => ?_⟩
  have e := val_snoc (x s) gs ⟨GateOp.and, [a, b]⟩
  rw [hx s] at e
  rw [e]
  simp [GateOp.eval, ha.2 s, hb.2 s]

theorem or2 (gs : List Gate) (hs : St N gs) (a b : ℕ) (P Q : ι → Prop)
    (ha : H N x gs a P) (hb : H N x gs b Q) :
    Ext N gs 1 (fun gs' => ∃ w, H N x gs' w (fun s => P s ∨ Q s)) := by
  refine ⟨gs ++ [⟨GateOp.or, [a, b]⟩], St_snoc _ _ _ _ _ hs (Or.inr rfl) ha.1 hb.1,
    List.prefix_append _ _, by simp, N + gs.length, by simp, fun s => ?_⟩
  have e := val_snoc (x s) gs ⟨GateOp.or, [a, b]⟩
  rw [hx s] at e
  rw [e]
  simp [GateOp.eval, ha.2 s, hb.2 s]

theorem allG (tw : ℕ) (htw : ∀ gs, H N x gs tw (fun _ => True)) :
    ∀ (k : ℕ) (gs : List Gate), St N gs → ∀ (a : Fin k → ℕ) (P : Fin k → ι → Prop),
      (∀ i, H N x gs (a i) (P i)) → Ext N gs k (fun gs' => ∃ w, H N x gs' w (fun s => ∀ i, P i s)) := by
  intro k
  induction k with
  | zero =>
    intro gs hs a P _
    exact ⟨gs, hs, List.prefix_refl _, by omega, tw,
      H_iff N x (htw gs) (fun _ => ⟨fun _ i => i.elim0, fun _ => trivial⟩)⟩
  | succ k ih =>
    intro gs hs a P h
    obtain ⟨g1, s1, p1, l1, w, hw⟩ := ih gs hs (fun i => a i.succ) (fun i => P i.succ)
      (fun i => h i.succ)
    obtain ⟨g2, s2, p2, l2, w2, hw2⟩ := and2 N x hx g1 s1 (a 0) w _ _ (H_mono N x hx (h 0) p1) hw
    exact ⟨g2, s2, p1.trans p2, by omega, w2,
      H_iff N x hw2 (fun s => (Fin.forall_fin_succ (P := fun i => P i s)).symm)⟩

theorem anyG (fw : ℕ) (hfw : ∀ gs, H N x gs fw (fun _ => False)) :
    ∀ (k : ℕ) (gs : List Gate), St N gs → ∀ (a : Fin k → ℕ) (P : Fin k → ι → Prop),
      (∀ i, H N x gs (a i) (P i)) → Ext N gs k (fun gs' => ∃ w, H N x gs' w (fun s => ∃ i, P i s)) := by
  intro k
  induction k with
  | zero =>
    intro gs hs a P _
    exact ⟨gs, hs, List.prefix_refl _, by omega, fw,
      H_iff N x (hfw gs) (fun _ => ⟨fun h => h.elim, fun ⟨i, _⟩ => i.elim0⟩)⟩
  | succ k ih =>
    intro gs hs a P h
    obtain ⟨g1, s1, p1, l1, w, hw⟩ := ih gs hs (fun i => a i.succ) (fun i => P i.succ)
      (fun i => h i.succ)
    obtain ⟨g2, s2, p2, l2, w2, hw2⟩ := or2 N x hx g1 s1 (a 0) w _ _ (H_mono N x hx (h 0) p1) hw
    exact ⟨g2, s2, p1.trans p2, by omega, w2,
      H_iff N x hw2 (fun s => (Fin.exists_fin_succ (P := fun i => P i s)).symm)⟩

theorem chain (tw : ℕ) (htw : ∀ gs, H N x gs tw (fun _ => True)) :
    ∀ (k : ℕ) (gs : List Gate), St N gs → ∀ (a : Fin k → ℕ) (P : Fin k → ι → Prop),
      (∀ i, H N x gs (a i) (P i)) → Ext N gs k (fun gs' => ∃ W : ℕ → ℕ,
        ∀ m ≤ k, H N x gs' (W m) (fun s => ∀ j : Fin k, j.val < m → P j s)) := by
  intro k
  induction k with
  | zero =>
    intro gs hs a P _
    exact ⟨gs, hs, List.prefix_refl _, by omega, fun _ => tw,
      fun m _ => H_iff N x (htw gs) (fun _ => ⟨fun _ j => j.elim0, fun _ => trivial⟩)⟩
  | succ k ih =>
    intro gs hs a P h
    obtain ⟨g1, s1, p1, l1, W, hW⟩ := ih gs hs (fun i => a i.castSucc) (fun i => P i.castSucc)
      (fun i => h i.castSucc)
    obtain ⟨g2, s2, p2, l2, w2, hw2⟩ := and2 N x hx g1 s1 (W k) (a (Fin.last k)) _ _
      (hW k le_rfl) (H_mono N x hx (h (Fin.last k)) p1)
    refine ⟨g2, s2, p1.trans p2, by omega, fun m => if m ≤ k then W m else w2, ?_⟩
    intro m hm
    dsimp only
    split
    · rename_i hmk
      refine H_iff N x (H_mono N x hx (hW m hmk) p2)
        (fun s => ⟨fun hh j hj => ?_, fun hh j hj => hh j.castSucc hj⟩)
      have hjk : j.val < k := by omega
      exact hh ⟨j.val, hjk⟩ hj
    · refine H_iff N x hw2 (fun s => ⟨fun hh j _ => ?_, fun hh => ⟨fun j _ => hh j.castSucc ?_,
        hh (Fin.last k) ?_⟩⟩)
      · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
        · exact hh.1 j' j'.isLt
        · exact hh.2
      · have := j.isLt; simp only [Fin.val_castSucc]; omega
      · simp only [Fin.val_last]; omega

omit hx in
theorem fam {β : Type} [Inhabited β] (gs0 : List Gate) (c : ℕ) :
    ∀ (k : ℕ) (R : Fin k → β → List Gate → Prop),
      (∀ i b gs gs', R i b gs → gs <+: gs' → R i b gs') →
      (∀ i gs, St N gs → gs0 <+: gs → Ext N gs c (fun gs' => ∃ b, R i b gs')) →
      ∀ gs, St N gs → gs0 <+: gs →
        Ext N gs (k * c) (fun gs' => ∃ B : Fin k → β, ∀ i, R i (B i) gs') := by
  intro k
  induction k with
  | zero =>
    intro R _ _ gs hs _
    exact ⟨gs, hs, List.prefix_refl _, by omega, fun i => default, fun i => i.elim0⟩
  | succ k ih =>
    intro R mono prod gs hs h0
    obtain ⟨g1, s1, p1, l1, B, hB⟩ := ih (fun i => R i.succ) (fun i => mono i.succ)
      (fun i => prod i.succ) gs hs h0
    obtain ⟨g2, s2, p2, l2, b, hb⟩ := prod 0 g1 s1 (h0.trans p1)
    refine ⟨g2, s2, p1.trans p2, by rw [Nat.succ_mul]; omega, Fin.cases b B, ?_⟩
    intro i
    refine Fin.cases ?_ ?_ i
    · simpa using hb
    · intro j
      simpa using mono _ _ _ _ (hB j) p2

theorem block (tw fw : ℕ) (htw : ∀ gs, H N x gs tw (fun _ => True))
    (hfw : ∀ gs, H N x gs fw (fun _ => False)) (q : ℕ) (z o : Fin q → Fin q → ℕ)
    (Z O : Fin q → Fin q → ι → Prop) (gs : List Gate) (hs : St N gs)
    (hz : ∀ i j, H N x gs (z i j) (Z i j)) (ho : ∀ i j, H N x gs (o i j) (O i j)) :
    Ext N gs (6 * q * q + 3 * q) (fun gs' => ∃ w, H N x gs' w (fun s =>
      ∃ a : Fin q, (∀ i j, i ≠ a → j ≠ a → Z i j s) ∧ (∀ j, O a j s) ∧ (∀ i, O i a s))) := by
  have rows := fam (β := Fin q → ℕ) N gs (3 * q) q
    (fun i b g => ∀ a : Fin q, H N x g (b a) (fun s => ∀ j, j ≠ a → Z i j s))
    (fun i b g g' h p a => H_mono N x hx (h a) p) (by
      intro i g sg pg
      obtain ⟨g1, s1, p1, l1, P, hP⟩ := chain N x hx tw htw q g sg (z i) (Z i)
        (fun j => H_mono N x hx (hz i j) pg)
      obtain ⟨g2, s2, p2, l2, S, hS⟩ := chain N x hx tw htw q g1 s1 (fun j => z i j.rev)
        (fun j => Z i j.rev) (fun j => H_mono N x hx (hz i j.rev) (pg.trans p1))
      obtain ⟨g3, s3, p3, l3, E, hE⟩ := fam (β := ℕ) N g2 1 q
        (fun a w g => H N x g w (fun s => ∀ j, j ≠ a → Z i j s))
        (fun a w g g' h p => H_mono N x hx h p) (by
          intro a g' sg' pg'
          have ha := a.isLt
          obtain ⟨g4, s4, p4, l4, w, hw⟩ := and2 N x hx g' sg' (P a.val) (S (q - 1 - a.val)) _ _
            (H_mono N x hx (hP a.val (by omega)) (p2.trans pg'))
            (H_mono N x hx (hS (q - 1 - a.val) (by omega)) pg')
          refine ⟨g4, s4, p4, l4, w, H_iff N x hw (fun s => ⟨fun h j hj => ?_,
            fun h => ⟨fun j hj => ?_, fun j hj => ?_⟩⟩)⟩
          · have hj' : j.val ≠ a.val := fun e => hj (Fin.ext e)
            have := j.isLt
            rcases Nat.lt_or_ge j.val a.val with c | c
            · exact h.1 j c
            · have := h.2 j.rev (by simp only [Fin.val_rev]; omega)
              simpa using this
          · exact h j (fun e => by subst e; omega)
          · refine h j.rev (fun e => ?_)
            have e' := congrArg Fin.val e
            have := j.isLt
            simp only [Fin.val_rev] at e'
            omega) g2 s2 (List.prefix_refl _)
      refine ⟨g3, s3, (p1.trans p2).trans p3, ?_, E, hE⟩
      have : q * 1 = q := Nat.mul_one q
      omega) gs hs (List.prefix_refl _)
  obtain ⟨g1, s1, p1, l1, E, hE⟩ := rows
  obtain ⟨g2, s2, p2, l2, C, hC⟩ := fam (β := ℕ) N g1 (3 * q + 2) q
    (fun a w g => H N x g w (fun s =>
      (∀ i j, i ≠ a → j ≠ a → Z i j s) ∧ (∀ j, O a j s) ∧ (∀ i, O i a s)))
    (fun a w g g' h p => H_mono N x hx h p) (by
      intro a g sg pg
      obtain ⟨h1, t1, q1, m1, w1, hw1⟩ := allG N x hx tw htw q g sg
        (fun i => if i = a then tw else E i a) (fun i s => i ≠ a → ∀ j, j ≠ a → Z i j s) (by
          intro i
          by_cases hia : i = a
          · simp only [if_pos hia]
            exact H_iff N x (htw g) (fun s => ⟨fun _ h => absurd hia h, fun _ => trivial⟩)
          · simp only [if_neg hia]
            exact H_iff N x (H_mono N x hx (hE i a) pg) (fun s => ⟨fun h _ => h, fun h => h hia⟩))
      have po : gs <+: h1 := p1.trans (pg.trans q1)
      obtain ⟨h2, t2, q2, m2, w2, hw2⟩ := allG N x hx tw htw q h1 t1 (fun j => o a j)
        (fun j => O a j) (fun j => H_mono N x hx (ho a j) po)
      obtain ⟨h3, t3, q3, m3, w3, hw3⟩ := allG N x hx tw htw q h2 t2 (fun i => o i a)
        (fun i => O i a) (fun i => H_mono N x hx (ho i a) (po.trans q2))
      obtain ⟨h4, t4, q4, m4, w4, hw4⟩ := and2 N x hx h3 t3 w2 w3 _ _ (H_mono N x hx hw2 q3) hw3
      obtain ⟨h5, t5, q5, m5, w5, hw5⟩ := and2 N x hx h4 t4 w1 w4 _ _
        (H_mono N x hx hw1 (q2.trans (q3.trans q4))) hw4
      refine ⟨h5, t5, q1.trans (q2.trans (q3.trans (q4.trans q5))), by omega, w5,
        H_iff N x hw5 (fun s => ?_)⟩
      exact and_congr ⟨fun h i j hi hj => h i hi j hj, fun h i hi j hj => h i j hi hj⟩ Iff.rfl)
    g1 s1 (List.prefix_refl _)
  obtain ⟨g3, s3, p3, l3, w, hw⟩ := anyG N x hx fw hfw q g2 s2 C _ hC
  refine ⟨g3, s3, p1.trans (p2.trans p3), ?_, w, hw⟩
  have e1 : q * (3 * q) = 3 * (q * q) := by ring
  have e2 : q * (3 * q + 2) = 3 * (q * q) + 2 * q := by ring
  have e3 : 6 * q * q = 6 * (q * q) := by ring
  omega

theorem whole (tw fw : ℕ) (htw : ∀ gs, H N x gs tw (fun _ => True))
    (hfw : ∀ gs, H N x gs fw (fun _ => False)) (d q : ℕ)
    (z o : Fin d → Fin q → Fin q → ℕ) (Z O : Fin d → Fin q → Fin q → ι → Prop)
    (hz : ∀ t i j, H N x [] (z t i j) (Z t i j)) (ho : ∀ t i j, H N x [] (o t i j) (O t i j)) :
    ∃ gs w, St N gs ∧ gs.length ≤ d * (6 * q * q + 3 * q) + d ∧ H N x gs w (fun s =>
      ∀ t : Fin d, ∃ a : Fin q, (∀ i j, i ≠ a → j ≠ a → Z t i j s) ∧ (∀ j, O t a j s) ∧
        (∀ i, O t i a s)) := by
  have s0 : St N [] := by
    constructor
    · intro g hg; simp at hg
    · intro j hj; simp at hj
  obtain ⟨g1, s1, p1, l1, W, hW⟩ := fam (β := ℕ) N [] (6 * q * q + 3 * q) d
    (fun t w g => H N x g w (fun s => ∃ a : Fin q,
      (∀ i j, i ≠ a → j ≠ a → Z t i j s) ∧ (∀ j, O t a j s) ∧ (∀ i, O t i a s)))
    (fun t w g g' h p => H_mono N x hx h p)
    (fun t g sg pg => block N x hx tw fw htw hfw q (z t) (o t) (Z t) (O t) g sg
      (fun i j => H_mono N x hx (hz t i j) pg) (fun i j => H_mono N x hx (ho t i j) pg))
    [] s0 (List.prefix_refl _)
  obtain ⟨g2, s2, p2, l2, w, hw⟩ := allG N x hx tw htw d g1 s1 W _ hW
  refine ⟨g2, w, s2, ?_, hw⟩
  simp only [List.length_nil] at l1
  omega

end Builder

theorem flat_len {α : Type} (n L : ℕ) (f : Fin n → List α) (h : ∀ t, (f t).length = L) :
    ((List.finRange n).flatMap f).length = n * L := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.length_append, h,
      ih (fun t => f t.succ) (fun t => h t.succ)]
    ring

theorem flat_get {α : Type} (n L : ℕ) (f : Fin n → List α) (h : ∀ t, (f t).length = L)
    (t : Fin n) (r : ℕ) (hr : r < L) :
    ((List.finRange n).flatMap f)[t.val * L + r]? = (f t)[r]? := by
  induction n with
  | zero => exact t.elim0
  | succ n ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    refine Fin.cases ?_ ?_ t
    · rw [List.getElem?_append_left (by simp [h, hr])]
      simp
    · intro s
      have e : (s.succ).val * L + r = L + (s.val * L + r) := by
        simp only [Fin.val_succ]; ring
      rw [e, List.getElem?_append_right (by rw [h]; omega), h, Nat.add_sub_cancel_left]
      exact ih (fun t => f t.succ) (fun t => h t.succ) s

theorem idx_lt (a b i r : ℕ) (hi : i < a) (hr : r < b) : i * b + r < a * b := by
  have : (i + 1) * b ≤ a * b := Nat.mul_le_mul_right b hi
  rw [Nat.add_mul] at this
  omega

theorem circuit (d q : ℕ) :
    let bit := fun a i j : Fin q => if a = i ∨ a = j then (1 : Fin 2) else 0
    let inputs := 2*d*q*q+2
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
    C.size ≤ 12*d*(q+1)^2 ∧ C.output < inputs+C.size ∧
    ∀ Q : Fin d → Fin q → Fin q → Fin 2 → Bool,
      let ws := C.wires (((List.finRange d).flatMap (fun t => (List.finRange q).flatMap
        (fun i => (List.finRange q).flatMap (fun j => List.ofFn (Q t i j))))) ++ [false,true])
      ws.getD C.output false = true ↔ ∃ w : Fin d → Fin q, ∀ t i j, Q t i j (bit (w t) i j) = true := by
  intro bit inputs
  let X : (Fin d → Fin q → Fin q → Fin 2 → Bool) → List Bool := fun Q =>
    (((List.finRange d).flatMap (fun t => (List.finRange q).flatMap
        (fun i => (List.finRange q).flatMap (fun j => List.ofFn (Q t i j))))) ++ [false,true])
  have l2 : ∀ Q : Fin d → Fin q → Fin q → Fin 2 → Bool, ∀ t i,
      ((List.finRange q).flatMap (fun j => List.ofFn (Q t i j))).length = q * 2 :=
    fun Q t i => flat_len q 2 _ (fun j => by simp)
  have l1 : ∀ Q : Fin d → Fin q → Fin q → Fin 2 → Bool, ∀ t,
      ((List.finRange q).flatMap (fun i => (List.finRange q).flatMap
        (fun j => List.ofFn (Q t i j)))).length = q * (q * 2) :=
    fun Q t => flat_len q (q * 2) _ (l2 Q t)
  have l0 : ∀ Q : Fin d → Fin q → Fin q → Fin 2 → Bool,
      ((List.finRange d).flatMap (fun t => (List.finRange q).flatMap
        (fun i => (List.finRange q).flatMap (fun j => List.ofFn (Q t i j))))).length
        = d * (q * (q * 2)) :=
    fun Q => flat_len d (q * (q * 2)) _ (l1 Q)
  let N := d * (q * (q * 2)) + 2
  have hN : inputs = N := by simp only [inputs, N]; ring
  have xl : ∀ Q, (X Q).length = N := by
    intro Q; simp only [X, N, List.length_append, l0]; rfl
  let ix : Fin d → Fin q → Fin q → Fin 2 → ℕ := fun t i j b =>
    t.val * (q * (q * 2)) + (i.val * (q * 2) + (j.val * 2 + b.val))
  have ixlt : ∀ t i j b, ix t i j b < d * (q * (q * 2)) := by
    intro t i j b
    exact idx_lt _ _ _ _ t.isLt (idx_lt _ _ _ _ i.isLt (idx_lt _ _ _ _ j.isLt b.isLt))
  have get : ∀ Q t i j b, (X Q)[ix t i j b]? = some (Q t i j b) := by
    intro Q t i j b
    simp only [X]
    rw [List.getElem?_append_left (by rw [l0]; exact ixlt t i j b)]
    simp only [ix]
    rw [flat_get d (q * (q * 2)) _ (l1 Q) t _
      (idx_lt _ _ _ _ i.isLt (idx_lt _ _ _ _ j.isLt b.isLt))]
    rw [flat_get q (q * 2) _ (l2 Q t) i _ (idx_lt _ _ _ _ j.isLt b.isLt)]
    rw [flat_get q 2 _ (fun j => by simp) j _ b.isLt]
    fin_cases b <;> rfl
  have inp : ∀ (y : List Bool) (w : ℕ), val y [] w = y.getD w false := by
    intro y w
    simp [val, Circuit.wires]
  have cf : ∀ gs, H N X gs (d * (q * (q * 2))) (fun _ => False) := by
    intro gs
    have h0 : H N X [] (d * (q * (q * 2))) (fun _ => False) := by
      refine ⟨by simp only [N, List.length_nil]; omega, fun Q => ?_⟩
      rw [inp]
      simp only [X, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [l0]), l0]
      simp
    exact H_mono N X xl h0 List.nil_prefix
  have ct : ∀ gs, H N X gs (d * (q * (q * 2)) + 1) (fun _ => True) := by
    intro gs
    have h0 : H N X [] (d * (q * (q * 2)) + 1) (fun _ => True) := by
      refine ⟨by simp only [N, List.length_nil]; omega, fun Q => ?_⟩
      rw [inp]
      simp only [X, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [l0]; omega), l0]
      simp
    exact H_mono N X xl h0 List.nil_prefix
  have ci : ∀ t i j b, H N X [] (ix t i j b) (fun Q => Q t i j b = true) := by
    intro t i j b
    have := ixlt t i j b
    refine ⟨by simp only [N, List.length_nil]; omega, fun Q => ?_⟩
    rw [inp, List.getD_eq_getElem?_getD, get]
    rfl
  obtain ⟨gs, w, hs, hl, hw⟩ := whole N X xl _ _ ct cf d q (fun t i j => ix t i j 0)
    (fun t i j => ix t i j 1) _ _ (fun t i j => ci t i j 0) (fun t i j => ci t i j 1)
  refine ⟨⟨gs, w⟩, hs.1, ?_, ?_, ?_, ?_⟩
  · rw [hN]; exact hs.2
  · show gs.length ≤ _
    have : d * (6 * q * q + 3 * q) + d ≤ 12 * d * (q + 1) ^ 2 := by
      have h1 : 6 * q * q + 3 * q + 1 ≤ 12 * (q + 1) ^ 2 := by nlinarith
      have h2 := Nat.mul_le_mul_left d h1
      nlinarith
    omega
  · show w < inputs + gs.length
    rw [hN]; exact hw.1
  · intro Q ws
    show val (X Q) gs w = true ↔ _
    rw [hw.2 Q]
    have key : ∀ t (a : Fin q), ((∀ i j, i ≠ a → j ≠ a → Q t i j 0 = true) ∧
        (∀ j, Q t a j 1 = true) ∧ (∀ i, Q t i a 1 = true)) ↔
        ∀ i j, Q t i j (bit a i j) = true := by
      intro t a
      constructor
      · rintro ⟨h0, h1, h2⟩ i j
        simp only [bit]
        split
        · rename_i h
          rcases h with rfl | rfl
          · exact h1 j
          · exact h2 i
        · rename_i h
          rw [not_or] at h
          exact h0 i j (Ne.symm h.1) (Ne.symm h.2)
      · intro h
        refine ⟨fun i j hi hj => ?_, fun j => ?_, fun i => ?_⟩
        · have := h i j
          simpa [bit, Ne.symm hi, Ne.symm hj] using this
        · have := h a j
          simpa [bit] using this
        · have := h i a
          simpa [bit] using this
    simp only [key]
    exact Classical.skolem (p := fun t a => ∀ i j, Q t i j (bit a i j) = true)

/-! Host graph -/

def gam (a k : Fin 3) : Fin 3 :=
  if k = 2 then (if a = 0 then 1 else 0) else (if k = 0 then 1 else 0)

/-- Allowed colors of the vertex at depth `l` of the arm forbidding value `a` against color `k`. -/
def arm (a k l c : Fin 3) : Bool :=
  if l = 0 then decide (c = a ∨ c = 2)
  else if l = 1 then decide (c = 2 ∨ c = gam a k)
  else decide (c = gam a k ∨ c = k)

theorem arm_fwd : ∀ a : Fin 2, ∀ k x z0 z1 z2 c : Fin 3,
    arm a.castSucc k 0 z0 = true → arm a.castSucc k 1 z1 = true →
    arm a.castSucc k 2 z2 = true → x ≠ z0 → z0 ≠ z1 → z1 ≠ z2 → z2 ≠ c →
    x = a.castSucc → c ≠ k := by
  decide +kernel

theorem arm_bwd : ∀ a x : Fin 2, ∀ k c : Fin 3, (x ≠ a ∨ c ≠ k) →
    ∃ z0 z1 z2 : Fin 3, arm a.castSucc k 0 z0 = true ∧ arm a.castSucc k 1 z1 = true ∧
      arm a.castSucc k 2 z2 = true ∧ x.castSucc ≠ z0 ∧ z0 ≠ z1 ∧ z1 ≠ z2 ∧ z2 ≠ c := by
  decide +kernel

section Host

variable (d q : ℕ)

abbrev Vr := (Fin q × Fin q) ⊕ Fin (q+1)

abbrev Cl := (Fin q × Fin q) ⊕ (Fin q ⊕ (Fin 2 ⊕ (Fin q × Fin q × Fin 3)))

abbrev Vx := Unit ⊕ ((Fin d × Vr q) ⊕ (Fin d × Cl q × (Unit ⊕ (Fin 3 × Fin 3))))

abbrev Ed := (Fin d × Vr q) ⊕ (Fin d × Cl q × Fin 3 × Fin 4)

/-- The three variables of a clause and the forbidden values. -/
def lits : Cl q → Fin 3 → Vr q × Fin 2
  | .inl (i, j) => if i = j then ![(.inl (i,i), 1), (.inl (i,i), 0), (.inl (i,i), 0)]
      else ![(.inl (i,i), 1), (.inl (j,j), 1), (.inl (j,j), 1)]
  | .inr (.inl k) => ![(.inr k.succ, 1), (.inr k.castSucc, 0), (.inl (k,k), 0)]
  | .inr (.inr (.inl e)) => if e = 0 then ![(.inr 0, 1), (.inr 0, 1), (.inr 0, 1)]
      else ![(.inr (Fin.last q), 0), (.inr (Fin.last q), 0), (.inr (Fin.last q), 0)]
  | .inr (.inr (.inr (i, j, m))) =>
      if m = 0 then ![(.inl (i,i), 1), (.inl (i,j), 0), (.inl (i,j), 0)]
      else if m = 1 then ![(.inl (j,j), 1), (.inl (i,j), 0), (.inl (i,j), 0)]
      else ![(.inl (i,j), 1), (.inl (i,i), 0), (.inl (j,j), 0)]

def vv (t : Fin d) (v : Vr q) : Vx d q := .inr (.inl (t, v))

def ctr (t : Fin d) (c : Cl q) : Vx d q := .inr (.inr (t, c, .inl ()))

def av (t : Fin d) (c : Cl q) (k l : Fin 3) : Vx d q := .inr (.inr (t, c, .inr (k, l)))

def eS : Ed d q → Vx d q
  | .inl _ => .inl ()
  | .inr (t, c, k, s) => ![vv d q t (lits q c k).1, av d q t c k 0, av d q t c k 1, av d q t c k 2] s

def eD : Ed d q → Vx d q
  | .inl (t, v) => vv d q t v
  | .inr (t, c, k, s) => ![av d q t c k 0, av d q t c k 1, av d q t c k 2, ctr d q t c] s

def Al : Vx d q → Fin 3 → Bool
  | .inl _, c => decide (c = 2)
  | .inr (.inl _), c => decide (c = 0 ∨ c = 1)
  | .inr (.inr (_, _, .inl _)), _ => true
  | .inr (.inr (_, cl, .inr (k, l))), c => arm (lits q cl k).2.castSucc k l c

def Val (F : Vx d q → Fin 3) : Prop :=
  (∀ e, F (eS d q e) ≠ F (eD d q e)) ∧ ∀ v, Al d q v (F v) = true

def Rd (F : Vx d q → Fin 3) (w : Fin d → Fin q) : Prop :=
  ∀ t i j, (F (vv d q t (.inl (i,j)))).val = if w t = i ∨ w t = j then 1 else 0

theorem clause_sound (F : Vx d q → Fin 3) (h : Val d q F) (t : Fin d) (c : Cl q) :
    ¬ ∀ k, F (vv d q t (lits q c k).1) = (lits q c k).2.castSucc := by
  intro hall
  have key : ∀ k : Fin 3, F (ctr d q t c) ≠ k := by
    intro k
    exact arm_fwd (lits q c k).2 k (F (vv d q t (lits q c k).1)) (F (av d q t c k 0))
      (F (av d q t c k 1)) (F (av d q t c k 2)) (F (ctr d q t c))
      (h.2 (av d q t c k 0)) (h.2 (av d q t c k 1)) (h.2 (av d q t c k 2))
      (h.1 (.inr (t, c, k, 0))) (h.1 (.inr (t, c, k, 1))) (h.1 (.inr (t, c, k, 2)))
      (h.1 (.inr (t, c, k, 3))) (hall k)
  exact key _ rfl

theorem two_of (F : Vx d q → Fin 3) (h : Val d q F) (t : Fin d) (v : Vr q) :
    F (vv d q t v) = 0 ∨ F (vv d q t v) = 1 := by
  have := h.2 (vv d q t v)
  simpa [Al, vv] using this

theorem host_sound (F : Vx d q → Fin 3) (h : Val d q F) : ∃ w, Rd d q F w := by
  have ex : ∀ t, ∃ a : Fin q, F (vv d q t (.inl (a,a))) = 1 := by
    intro t
    by_contra hc
    have z : ∀ a, F (vv d q t (.inl (a,a))) = 0 := fun a =>
      (two_of d q F h t _).resolve_right (fun e => hc ⟨a, e⟩)
    have chainR : ∀ k (hk : k < q+1), F (vv d q t (.inr ⟨k, hk⟩)) = 0 := by
      intro k
      induction k with
      | zero =>
        intro hk
        refine (two_of d q F h t _).resolve_right (fun e => ?_)
        apply clause_sound d q F h t (.inr (.inr (.inl 0)))
        intro m
        fin_cases m <;> exact e
      | succ k ih =>
        intro hk
        refine (two_of d q F h t _).resolve_right (fun e => ?_)
        apply clause_sound d q F h t (.inr (.inl ⟨k, by omega⟩))
        intro m
        fin_cases m
        · exact e
        · exact ih (by omega)
        · exact z _
    apply clause_sound d q F h t (.inr (.inr (.inl 1)))
    intro m
    have := chainR q (by omega)
    fin_cases m <;> exact this
  choose w hw using ex
  refine ⟨w, fun t i j => ?_⟩
  have uniq : ∀ a, F (vv d q t (.inl (a,a))) = 1 → a = w t := by
    intro a ha
    by_contra hne
    apply clause_sound d q F h t (.inl (a, w t))
    intro m
    simp only [lits, if_neg hne]
    fin_cases m
    · exact ha
    · exact hw t
    · exact hw t
  have zz : ∀ a, w t ≠ a → F (vv d q t (.inl (a,a))) = 0 := fun a ha =>
    (two_of d q F h t _).resolve_right (fun e => ha (uniq a e).symm)
  by_cases hij : w t = i ∨ w t = j
  · rw [if_pos hij]
    have : F (vv d q t (.inl (i,j))) = 1 := by
      refine (two_of d q F h t _).resolve_left (fun e => ?_)
      rcases hij with rfl | rfl
      · apply clause_sound d q F h t (.inr (.inr (.inr (w t, j, 0))))
        intro m
        fin_cases m
        · exact hw t
        · exact e
        · exact e
      · apply clause_sound d q F h t (.inr (.inr (.inr (i, w t, 1))))
        intro m
        fin_cases m
        · exact hw t
        · exact e
        · exact e
    rw [this]; rfl
  · rw [if_neg hij]
    rw [not_or] at hij
    have : F (vv d q t (.inl (i,j))) = 0 := by
      refine (two_of d q F h t _).resolve_right (fun e => ?_)
      apply clause_sound d q F h t (.inr (.inr (.inr (i, j, 2))))
      intro m
      fin_cases m
      · exact e
      · exact zz i hij.1
      · exact zz j hij.2
    rw [this]; rfl

def asg (w : Fin d → Fin q) (t : Fin d) : Vr q → Fin 2
  | .inl (i, j) => if w t = i ∨ w t = j then 1 else 0
  | .inr k => if (w t).val < k.val then 1 else 0

theorem asg_ok (w : Fin d → Fin q) (t : Fin d) (c : Cl q) :
    ∃ k, asg d q w t (lits q c k).1 ≠ (lits q c k).2 := by
  by_contra hc
  have h : ∀ k, asg d q w t (lits q c k).1 = (lits q c k).2 := fun k => by
    by_contra e; exact hc ⟨k, e⟩
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have e10 : (1 : Fin 2) ≠ 0 := by decide
  have e01 : (0 : Fin 2) ≠ 1 := by decide
  rcases c with ⟨i, j⟩ | k | e | ⟨i, j, m⟩
  · simp only [lits] at h0 h1 h2
    by_cases hij : i = j
    · simp [hij, asg] at h0 h1
      exact h1 h0
    · simp [hij, asg, e10, e01] at h0 h1
      exact hij (h0.symm.trans h1)
  · simp [lits, asg, e10, e01] at h0 h1 h2
    have hk : (w t).val ≠ k.val := fun e => h2 (Fin.ext e)
    omega
  · simp only [lits] at h0
    by_cases he : e = 0
    · simp [he, asg, e10, e01] at h0
    · simp [he, asg, e10, e01] at h0
  · simp only [lits] at h0 h1 h2
    by_cases hm : m = 0
    · simp [hm, asg, e10, e01] at h0 h1
      exact h1.1 h0
    · by_cases hm1 : m = 1
      · simp [hm1, asg, e10, e01] at h0 h1
        exact h1.2 h0
      · simp [hm, hm1, asg, e10, e01] at h0 h1 h2
        exact h2 (h0 h1)

theorem host_complete (w : Fin d → Fin q) : ∃ F, Val d q F ∧ Rd d q F w := by
  have cen : ∀ t c, ∃ k : Fin 3, asg d q w t (lits q c k).1 ≠ (lits q c k).2 := asg_ok d q w
  choose κ hκ using cen
  have arms : ∀ t c (k : Fin 3), ∃ z : Fin 3 → Fin 3,
      arm (lits q c k).2.castSucc k 0 (z 0) = true ∧
      arm (lits q c k).2.castSucc k 1 (z 1) = true ∧
      arm (lits q c k).2.castSucc k 2 (z 2) = true ∧
      (asg d q w t (lits q c k).1).castSucc ≠ z 0 ∧ z 0 ≠ z 1 ∧ z 1 ≠ z 2 ∧ z 2 ≠ κ t c := by
    intro t c k
    have : asg d q w t (lits q c k).1 ≠ (lits q c k).2 ∨ κ t c ≠ k := by
      by_cases e : κ t c = k
      · left; rw [← e]; exact hκ t c
      · exact Or.inr e
    obtain ⟨z0, z1, z2, h⟩ := arm_bwd _ _ k (κ t c) this
    exact ⟨![z0, z1, z2], h⟩
  choose z hz using arms
  let F : Vx d q → Fin 3 := fun v => match v with
    | .inl _ => 2
    | .inr (.inl (t, v)) => (asg d q w t v).castSucc
    | .inr (.inr (t, c, .inl _)) => κ t c
    | .inr (.inr (t, c, .inr (k, l))) => z t c k l
  have two : ∀ y : Fin 2, (2 : Fin 3) ≠ y.castSucc ∧ (y.castSucc = (0 : Fin 3) ∨ y.castSucc = 1) := by
    decide
  refine ⟨F, ⟨?_, ?_⟩, ?_⟩
  · rintro (⟨t, v⟩ | ⟨t, c, k, s⟩)
    · exact (two _).1
    · have := hz t c k
      fin_cases s
      · exact this.2.2.2.1
      · exact this.2.2.2.2.1
      · exact this.2.2.2.2.2.1
      · exact this.2.2.2.2.2.2
  · rintro (u | ⟨t, v⟩ | ⟨t, c, u | ⟨k, l⟩⟩)
    · rfl
    · simpa [Al, F] using (two (asg d q w t v)).2
    · rfl
    · have := hz t c k
      fin_cases l
      · exact this.1
      · exact this.2.1
      · exact this.2.2.1
  · intro t i j
    show ((asg d q w t (.inl (i,j))).castSucc).val = _
    simp only [asg, Fin.val_castSucc]
    split <;> rfl

theorem card_bound : Fintype.card (Vx d q) ≤ 100*(d+1)*(q+1)^2 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have h1 : 1 + (d * (q * q + (q + 1)) +
      d * ((q * q + (q + (2 + q * (q * 3)))) * (1 + 3 * 3)))
      = 1 + d * (41 * q * q + 11 * q + 21) := by ring
  rw [h1]
  have h2 : 41 * q * q + 11 * q + 21 ≤ 100 * (q+1)^2 := by nlinarith
  have h3 := Nat.mul_le_mul_left d h2
  have h4 : 1 ≤ 100 * (q+1)^2 := by nlinarith
  nlinarith

theorem host (h m : ℕ) (hm : m = Fintype.card (Ed d q)) (hh : h + 1 = Fintype.card (Vx d q)) :
    ∃ (src dst : Fin m → Fin (h+1)) (p : Fin d → Fin q → Fin q → Fin (h+1))
      (A : Fin (h+1) → Fin 3 → Bool),
      (∀ v : Fin (h+1), Relation.ReflTransGen
        (fun u v => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)) 0 v) ∧
      (∀ f : Fin (h+1) → Fin 3, ((∀ e, f (src e) ≠ f (dst e)) ∧ ∀ v, A v (f v) = true) →
        ∃ w : Fin d → Fin q, ∀ t i j, (f (p t i j)).val =
          (if w t = i ∨ w t = j then (1 : Fin 2) else 0).val) ∧
      (∀ w : Fin d → Fin q, ∃ f : Fin (h+1) → Fin 3,
        ((∀ e, f (src e) ≠ f (dst e)) ∧ ∀ v, A v (f v) = true) ∧
        ∀ t i j, (f (p t i j)).val = (if w t = i ∨ w t = j then (1 : Fin 2) else 0).val) := by
  let eq0 : Vx d q ≃ Fin (h+1) := (Fintype.equivFin (Vx d q)).trans (finCongr hh.symm)
  let ev : Vx d q ≃ Fin (h+1) := eq0.trans (Equiv.swap (eq0 (.inl ())) 0)
  have ev0 : ev (.inl ()) = 0 := by simp [ev]
  let ee : Fin m ≃ Ed d q := (finCongr hm).trans (Fintype.equivFin (Ed d q)).symm
  have bitv : ∀ (w : Fin d → Fin q) (t : Fin d) (i j : Fin q),
      (if w t = i ∨ w t = j then (1 : Fin 2) else 0).val = if w t = i ∨ w t = j then 1 else 0 := by
    intro w t i j; split <;> rfl
  refine ⟨fun e => ev (eS d q (ee e)), fun e => ev (eD d q (ee e)),
    fun t i j => ev (vv d q t (.inl (i,j))), fun v c => Al d q (ev.symm v) c, ?_, ?_, ?_⟩
  · set R := Relation.ReflTransGen (fun u v : Fin (h+1) => ∃ e : Fin m,
      (ev (eS d q (ee e)) = u ∧ ev (eD d q (ee e)) = v) ∨
      (ev (eS d q (ee e)) = v ∧ ev (eD d q (ee e)) = u)) 0 with hR
    have step : ∀ e : Ed d q, R (ev (eS d q e)) → R (ev (eD d q e)) := by
      intro e he
      refine Relation.ReflTransGen.tail he ⟨ee.symm e, Or.inl ?_⟩
      simp
    have back : ∀ e : Ed d q, R (ev (eD d q e)) → R (ev (eS d q e)) := by
      intro e he
      refine Relation.ReflTransGen.tail he ⟨ee.symm e, Or.inr ?_⟩
      simp
    have root : R (ev (.inl ())) := by rw [ev0]
    have var : ∀ t v, R (ev (vv d q t v)) := fun t v => step (.inl (t, v)) root
    have a0 : ∀ t c k, R (ev (av d q t c k 0)) := fun t c k =>
      step (.inr (t, c, k, 0)) (var t _)
    have a1 : ∀ t c k, R (ev (av d q t c k 1)) := fun t c k =>
      step (.inr (t, c, k, 1)) (a0 t c k)
    have a2 : ∀ t c k, R (ev (av d q t c k 2)) := fun t c k =>
      step (.inr (t, c, k, 2)) (a1 t c k)
    have ce : ∀ t c, R (ev (ctr d q t c)) := fun t c =>
      step (.inr (t, c, 0, 3)) (a2 t c 0)
    intro v
    obtain ⟨u, rfl⟩ := ev.surjective v
    rcases u with u | ⟨t, v⟩ | ⟨t, c, u | ⟨k, l⟩⟩
    · exact root
    · exact var t v
    · exact ce t c
    · fin_cases l
      · exact a0 t c k
      · exact a1 t c k
      · exact a2 t c k
  · intro f hf
    have hv : Val d q (fun v => f (ev v)) := by
      refine ⟨fun e => ?_, fun v => ?_⟩
      · have := hf.1 (ee.symm e)
        simpa using this
      · have := hf.2 (ev v)
        simpa using this
    obtain ⟨w, hw⟩ := host_sound d q _ hv
    exact ⟨w, fun t i j => by rw [bitv]; exact hw t i j⟩
  · intro w
    obtain ⟨F, hF, hr⟩ := host_complete d q w
    refine ⟨fun v => F (ev.symm v), ⟨fun e => ?_, fun v => ?_⟩, fun t i j => ?_⟩
    · simpa using hF.1 (ee e)
    · exact hF.2 (ev.symm v)
    · rw [bitv]; simpa using hr t i j

end Host

/-! Lower bound -/

section Lower

variable {h m : ℕ} (src dst : Fin m → Fin (h+1)) (A : Fin (h+1) → Fin 3 → Bool)

def OK (f : Fin (h+1) → Fin 3) : Prop :=
  (∀ e, f (src e) ≠ f (dst e)) ∧ ∀ v, A v (f v) = true

def stp (f : Fin (h+1) → Fin 3) (e : Fin m) : ℤ :=
  if ((f (src e)).val+1) % 3 = (f (dst e)).val then 1 else -1

def col (g : Fin (h+1) → Fin 3) (ψ : Fin (h+1) → ℤ) (v : Fin (h+1)) : Fin 3 :=
  ⟨(((g v).val + ψ v) % 3).toNat, by omega⟩

def Good (g : Fin (h+1) → Fin 3) (ψ : Fin (h+1) → ℤ) : Prop :=
  (∀ v, ψ v % 2 = 0) ∧
  (∀ e, stp src dst g e + ψ (dst e) - ψ (src e) = 1 ∨
    stp src dst g e + ψ (dst e) - ψ (src e) = -1) ∧
  ∀ v, A v (col g ψ v) = true

theorem stp_cong (f : Fin (h+1) → Fin 3) (e : Fin m) (hp : f (src e) ≠ f (dst e)) :
    (stp src dst f e = 1 ∨ stp src dst f e = -1) ∧
    (((f (dst e)).val : ℤ) - (f (src e)).val - stp src dst f e) % 3 = 0 := by
  have h1 := (f (src e)).isLt
  have h2 := (f (dst e)).isLt
  have h3 : (f (src e)).val ≠ (f (dst e)).val := fun c => hp (Fin.ext c)
  unfold stp
  split <;> omega

theorem good_ok (g ψ : Fin (h+1) → _) (hg : OK src dst A g) (hψ : Good src dst A g ψ) :
    OK src dst A (col g ψ) := by
  refine ⟨fun e c => ?_, hψ.2.2⟩
  have c' := congrArg Fin.val c
  simp only [col] at c'
  have h1 := stp_cong src dst g e (hg.1 e)
  have h2 := hψ.2.1 e
  omega

theorem good_min (g ψ χ : Fin (h+1) → _) (a : Good src dst A g ψ) (b : Good src dst A g χ) :
    Good src dst A g (fun v => min (ψ v) (χ v)) := by
  refine ⟨fun v => ?_, fun e => ?_, fun v => ?_⟩
  · have := a.1 v; have := b.1 v; dsimp only; omega
  · have := a.2.1 e; have := b.2.1 e
    have := a.1 (src e); have := a.1 (dst e); have := b.1 (src e); have := b.1 (dst e)
    dsimp only; omega
  · rcases le_total (ψ v) (χ v) with c | c
    · have : col g (fun v => min (ψ v) (χ v)) v = col g ψ v := by simp [col, min_eq_left c]
      rw [this]; exact a.2.2 v
    · have : col g (fun v => min (ψ v) (χ v)) v = col g χ v := by simp [col, min_eq_right c]
      rw [this]; exact b.2.2 v

theorem good_max (g ψ χ : Fin (h+1) → _) (a : Good src dst A g ψ) (b : Good src dst A g χ) :
    Good src dst A g (fun v => max (ψ v) (χ v)) := by
  refine ⟨fun v => ?_, fun e => ?_, fun v => ?_⟩
  · have := a.1 v; have := b.1 v; dsimp only; omega
  · have := a.2.1 e; have := b.2.1 e
    have := a.1 (src e); have := a.1 (dst e); have := b.1 (src e); have := b.1 (dst e)
    dsimp only; omega
  · rcases le_total (ψ v) (χ v) with c | c
    · have : col g (fun v => max (ψ v) (χ v)) v = col g χ v := by simp [col, max_eq_right c]
      rw [this]; exact b.2.2 v
    · have : col g (fun v => max (ψ v) (χ v)) v = col g ψ v := by simp [col, max_eq_left c]
      rw [this]; exact a.2.2 v

theorem good_shift (g ψ : Fin (h+1) → _) (a : Good src dst A g ψ) (c : ℤ) (hc : c % 6 = 0) :
    Good src dst A g (fun v => ψ v + c) := by
  refine ⟨fun v => ?_, fun e => ?_, fun v => ?_⟩
  · have := a.1 v; dsimp only; omega
  · have := a.2.1 e; dsimp only; omega
  · have : col g (fun v => ψ v + c) v = col g ψ v := by
      apply Fin.ext; simp only [col]; omega
    rw [this]; exact a.2.2 v

theorem lift (hconn : ∀ v : Fin (h+1), Relation.ReflTransGen
      (fun u v => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)) 0 v)
    (f g : Fin (h+1) → Fin 3) (hf : OK src dst A f) (hg : OK src dst A g)
    (hw : ∀ z : Fin m → ℤ, (∀ v : Fin (h+1),
        (∑ e : Fin m, if src e = v then z e else 0) = ∑ e : Fin m, if dst e = v then z e else 0) →
      (∑ e : Fin m, z e * stp src dst f e) = ∑ e : Fin m, z e * stp src dst g e) :
    ∃ ψ, Good src dst A g ψ ∧ col g ψ = f := by
  let bd : (Fin m → ℤ) → Fin (h+1) → ℤ := fun z u =>
    (∑ e : Fin m, if src e = u then z e else 0) - ∑ e : Fin m, if dst e = u then z e else 0
  have bd_add : ∀ z z' u, bd (z + z') u = bd z u + bd z' u := by
    intro z z' u
    simp only [bd, Pi.add_apply]
    have : ∀ s : Fin m → Fin (h+1), (∑ e, if s e = u then z e + z' e else 0) =
        (∑ e, if s e = u then z e else 0) + ∑ e, if s e = u then z' e else 0 := by
      intro s
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun e _ => by split <;> simp)
    rw [this, this]; ring
  have bd_neg : ∀ z u, bd (-z) u = - bd z u := by
    intro z u
    simp only [bd, Pi.neg_apply]
    have : ∀ s : Fin m → Fin (h+1), (∑ e, if s e = u then -z e else 0) =
        -(∑ e, if s e = u then z e else 0) := by
      intro s
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun e _ => by split <;> simp)
    rw [this, this]; ring
  have bd_single : ∀ (e0 : Fin m) u, bd (Pi.single e0 1) u =
      (if src e0 = u then 1 else 0) - (if dst e0 = u then 1 else 0) := by
    intro e0 u
    simp only [bd]
    have : ∀ s : Fin m → Fin (h+1), (∑ e, if s e = u then (Pi.single e0 1 : Fin m → ℤ) e else 0) =
        if s e0 = u then 1 else 0 := by
      intro s
      rw [Finset.sum_eq_single e0]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    rw [this, this]
  have walk : ∀ v : Fin (h+1), ∃ z : Fin m → ℤ, ∀ u,
      bd z u = (if u = 0 then 1 else 0) - (if u = v then 1 else 0) := by
    intro v
    induction hconn v with
    | refl => exact ⟨0, fun u => by simp [bd]⟩
    | @tail b c _ hbc ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hbc
      · refine ⟨z + Pi.single e 1, fun u => ?_⟩
        rw [bd_add, hz, bd_single, h1, h2]
        simp only [eq_comm (a := u)]
        ring
      · refine ⟨z + -(Pi.single e 1), fun u => ?_⟩
        rw [bd_add, hz, bd_neg, bd_single, h1, h2]
        simp only [eq_comm (a := u)]
        ring
  choose Z hZ using walk
  let δ : Fin m → ℤ := fun e => stp src dst f e - stp src dst g e
  let φ : Fin (h+1) → ℤ := fun v => ∑ e, Z v e * δ e
  have grad : ∀ e0, φ (dst e0) - φ (src e0) = δ e0 := by
    intro e0
    let c : Fin m → ℤ := Z (src e0) + Pi.single e0 1 + -(Z (dst e0))
    have hc : ∀ u, bd c u = 0 := by
      intro u
      simp only [c, bd_add, bd_neg, hZ, bd_single]
      simp only [eq_comm (a := u)]
      ring
    have := hw c (fun v => sub_eq_zero.mp (hc v))
    have z : ∑ e, c e * δ e = 0 := by
      simp only [δ, mul_sub, Finset.sum_sub_distrib]
      rw [this]; ring
    have e1 : ∑ e, c e * δ e = φ (src e0) + δ e0 - φ (dst e0) := by
      simp only [c, φ, Pi.add_apply, Pi.neg_apply, add_mul, neg_mul, Finset.sum_add_distrib,
        Finset.sum_neg_distrib]
      have : ∑ e, (Pi.single e0 1 : Fin m → ℤ) e * δ e = δ e0 := by
        rw [Finset.sum_eq_single e0]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      rw [this]; ring
    omega
  have inv : ∀ v, φ v % 2 = φ 0 % 2 ∧
      (((f v).val : ℤ) - (g v).val - φ v) % 3 = (((f 0).val : ℤ) - (g 0).val - φ 0) % 3 := by
    intro v
    induction hconn v with
    | refl => exact ⟨rfl, rfl⟩
    | @tail b c _ hbc ih =>
      have edge : ∀ e, φ (dst e) % 2 = φ (src e) % 2 ∧
          (((f (dst e)).val : ℤ) - (g (dst e)).val - φ (dst e)) % 3 =
            (((f (src e)).val : ℤ) - (g (src e)).val - φ (src e)) % 3 := by
        intro e
        have a := stp_cong src dst f e (hf.1 e)
        have b := stp_cong src dst g e (hg.1 e)
        have c := grad e
        simp only [δ] at c
        omega
      obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hbc
      · have := edge e
        rw [h1, h2] at this
        exact ⟨this.1.trans ih.1, this.2.trans ih.2⟩
      · have := edge e
        rw [h1, h2] at this
        exact ⟨this.1.symm.trans ih.1, this.2.symm.trans ih.2⟩
  obtain ⟨c, c2, c3⟩ : ∃ c : ℤ, (c + φ 0) % 2 = 0 ∧
      (c + φ 0 - (((f 0).val : ℤ) - (g 0).val)) % 3 = 0 := by
    refine ⟨3 * (φ 0 % 2) + 4 * ((((f 0).val : ℤ) - (g 0).val - φ 0) % 3), ?_, ?_⟩ <;> omega
  have colf : col g (fun v => φ v + c) = f := by
    funext v
    apply Fin.ext
    simp only [col]
    have := (inv v).2
    have := (f v).isLt
    omega
  refine ⟨fun v => φ v + c, ⟨fun v => ?_, fun e => ?_, fun v => ?_⟩, colf⟩
  · have := (inv v).1; dsimp only; omega
  · have a := stp_cong src dst f e (hf.1 e)
    have b := grad e
    simp only [δ] at b
    dsimp only
    omega
  · rw [colf]; exact hf.2 v

theorem sorted (g : Fin (h+1) → Fin 3) (φ : Fin 4 → Fin (h+1) → ℤ)
    (hφ : ∀ i, Good src dst A g (φ i)) :
    ∃ a b c e : Fin (h+1) → ℤ, Good src dst A g a ∧ Good src dst A g b ∧ Good src dst A g c ∧
      Good src dst A g e ∧ (∀ v, a v ≤ b v ∧ b v ≤ c v ∧ c v ≤ e v ∧ e v ≤ a v + 6) ∧
      ∀ v (F : ℤ → ℕ), (∀ z, F (z + 6) = F z) →
        F (a v) + F (b v) + F (c v) + F (e v) = ∑ i, F (φ i v) := by
  let P : (Fin 4 → Fin (h+1) → ℤ) → Prop := fun ψ => (∀ i, Good src dst A g (ψ i)) ∧
    ∀ v (F : ℤ → ℕ), (∀ z, F (z + 6) = F z) → ∑ i, F (ψ i v) = ∑ i, F (φ i v)
  let Φ : (Fin 4 → Fin (h+1) → ℤ) → ℕ := fun ψ => ∑ v, ∑ i, (ψ i v).natAbs ^ 2
  have ex : ∃ n, ∃ ψ, P ψ ∧ Φ ψ = n := ⟨_, φ, ⟨hφ, fun _ _ _ => rfl⟩, rfl⟩
  classical
  obtain ⟨ψ, hP, hn⟩ := Nat.find_spec ex
  have close : ∀ i j v, ψ i v ≤ ψ j v + 6 := by
    intro i j v0
    by_contra hc
    have hij : i ≠ j := fun e => by subst e; omega
    let a' : Fin (h+1) → ℤ := fun v => min (ψ i v) (ψ j v + 6)
    let b' : Fin (h+1) → ℤ := fun v => max (ψ j v) (ψ i v + -6)
    let ψ' := Function.update (Function.update ψ i a') j b'
    have ei : ψ' i = a' := by
      simp only [ψ', Function.update_of_ne hij, Function.update_self]
    have ej : ψ' j = b' := by simp only [ψ', Function.update_self]
    have eo : ∀ k, k ≠ i → k ≠ j → ψ' k = ψ k := fun k h1 h2 => by
      simp only [ψ', Function.update_of_ne h2, Function.update_of_ne h1]
    have two : ∀ (G : ℤ → ℕ) v, (∑ k, G (ψ' k v)) + (G (ψ i v) + G (ψ j v)) =
        (∑ k, G (ψ k v)) + (G (a' v) + G (b' v)) := by
      intro G v
      have s1 := Finset.sum_sdiff (f := fun k => G (ψ' k v)) (Finset.subset_univ {i, j})
      have s2 := Finset.sum_sdiff (f := fun k => G (ψ k v)) (Finset.subset_univ {i, j})
      have s3 : ∑ k ∈ Finset.univ \ {i, j}, G (ψ' k v) =
          ∑ k ∈ Finset.univ \ {i, j}, G (ψ k v) := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and, not_or] at hk
        rw [eo k hk.1 hk.2]
      rw [Finset.sum_pair hij] at s1 s2
      rw [ei, ej] at s1
      omega
    have hP' : P ψ' := by
      refine ⟨fun k => ?_, fun v F hF => ?_⟩
      · by_cases h1 : k = j
        · rw [h1, ej]
          exact good_max src dst A g _ _ (hP.1 j) (good_shift src dst A g _ (hP.1 i) (-6) (by omega))
        · by_cases h2 : k = i
          · rw [h2, ei]
            exact good_min src dst A g _ _ (hP.1 i) (good_shift src dst A g _ (hP.1 j) 6 (by omega))
          · rw [eo k h2 h1]; exact hP.1 k
      · have e : F (a' v) + F (b' v) = F (ψ i v) + F (ψ j v) := by
          rcases le_or_gt (ψ i v) (ψ j v + 6) with c | c
          · have x1 : a' v = ψ i v := min_eq_left c
            have x2 : b' v = ψ j v := max_eq_left (by omega)
            rw [x1, x2]
          · have x1 : a' v = ψ j v + 6 := min_eq_right (by omega)
            have x2 : b' v = ψ i v + -6 := max_eq_right (by omega)
            have x3 : F (ψ i v + -6) = F (ψ i v) := by
              have := hF (ψ i v + -6)
              rw [show ψ i v + -6 + 6 = ψ i v by ring] at this
              exact this.symm
            rw [x1, x2, hF, x3, add_comm]
        have := two F v
        rw [← hP.2 v F hF]
        omega
    have sq : ∀ v, (a' v).natAbs ^ 2 + (b' v).natAbs ^ 2 ≤
          (ψ i v).natAbs ^ 2 + (ψ j v).natAbs ^ 2 ∧
        (ψ j v + 6 < ψ i v → (a' v).natAbs ^ 2 + (b' v).natAbs ^ 2 <
          (ψ i v).natAbs ^ 2 + (ψ j v).natAbs ^ 2) := by
      intro v
      rcases le_or_gt (ψ i v) (ψ j v + 6) with c | c
      · have x1 : a' v = ψ i v := min_eq_left c
        have x2 : b' v = ψ j v := max_eq_left (by omega)
        rw [x1, x2]
        exact ⟨le_rfl, fun hh => by omega⟩
      · have x1 : a' v = ψ j v + 6 := min_eq_right (by omega)
        have x2 : b' v = ψ i v + -6 := max_eq_right (by omega)
        rw [x1, x2]
        have key : (ψ j v + 6).natAbs ^ 2 + (ψ i v + -6).natAbs ^ 2 <
            (ψ i v).natAbs ^ 2 + (ψ j v).natAbs ^ 2 := by
          zify
          simp only [sq_abs]
          nlinarith
        exact ⟨key.le, fun _ => key⟩
    have lt : Φ ψ' < Φ ψ := by
      refine Finset.sum_lt_sum (fun v _ => ?_) ⟨v0, Finset.mem_univ _, ?_⟩
      · have := two (fun z => z.natAbs ^ 2) v
        have := (sq v).1
        omega
      · have := two (fun z => z.natAbs ^ 2) v0
        have := (sq v0).2 (by omega)
        omega
    exact Nat.find_min ex (hn ▸ lt) ⟨ψ', hP', rfl⟩
  have mm : ∀ (F : ℤ → ℕ) (x y : ℤ), F (min x y) + F (max x y) = F x + F y := by
    intro F x y
    rcases le_total x y with c | c
    · rw [min_eq_left c, max_eq_right c]
    · rw [min_eq_right c, max_eq_left c, add_comm]
  let a1 := fun v => min (ψ 0 v) (ψ 1 v)
  let b1 := fun v => max (ψ 0 v) (ψ 1 v)
  let c1 := fun v => min (ψ 2 v) (ψ 3 v)
  let d1 := fun v => max (ψ 2 v) (ψ 3 v)
  let lo := fun v => min (a1 v) (c1 v)
  let m1 := fun v => max (a1 v) (c1 v)
  let m2 := fun v => min (b1 v) (d1 v)
  let hi := fun v => max (b1 v) (d1 v)
  have ga1 : Good src dst A g a1 := good_min src dst A g _ _ (hP.1 0) (hP.1 1)
  have gb1 : Good src dst A g b1 := good_max src dst A g _ _ (hP.1 0) (hP.1 1)
  have gc1 : Good src dst A g c1 := good_min src dst A g _ _ (hP.1 2) (hP.1 3)
  have gd1 : Good src dst A g d1 := good_max src dst A g _ _ (hP.1 2) (hP.1 3)
  have gm1 : Good src dst A g m1 := good_max src dst A g _ _ ga1 gc1
  have gm2 : Good src dst A g m2 := good_min src dst A g _ _ gb1 gd1
  refine ⟨lo, fun v => min (m1 v) (m2 v), fun v => max (m1 v) (m2 v), hi,
    good_min src dst A g _ _ ga1 gc1, good_min src dst A g _ _ gm1 gm2,
    good_max src dst A g _ _ gm1 gm2, good_max src dst A g _ _ gb1 gd1, fun v => ?_,
    fun v F hF => ?_⟩
  · have := close 0 1 v; have := close 0 2 v; have := close 0 3 v
    have := close 1 0 v; have := close 1 2 v; have := close 1 3 v
    have := close 2 0 v; have := close 2 1 v; have := close 2 3 v
    have := close 3 0 v; have := close 3 1 v; have := close 3 2 v
    simp only [lo, hi, m1, m2, a1, b1, c1, d1]
    omega
  · rw [← hP.2 v F hF, Fin.sum_univ_four]
    have e1 := mm F (ψ 0 v) (ψ 1 v)
    have e2 := mm F (ψ 2 v) (ψ 3 v)
    have e3 := mm F (a1 v) (c1 v)
    have e4 := mm F (b1 v) (d1 v)
    have e5 := mm F (m1 v) (m2 v)
    change F (a1 v) + F (b1 v) = _ at e1
    change F (c1 v) + F (d1 v) = _ at e2
    change F (lo v) + F (m1 v) = _ at e3
    change F (m2 v) + F (hi v) = _ at e4
    show F (lo v) + F (min (m1 v) (m2 v)) + F (max (m1 v) (m2 v)) + F (hi v) =
      F (ψ 0 v) + F (ψ 1 v) + F (ψ 2 v) + F (ψ 3 v)
    omega

end Lower

def dist (a b : ℕ) : ℕ := (a - b) + (b - a)

def cyc (u : Fin 4 → ℕ) : ℕ :=
  dist (u 0) (u 1) + dist (u 1) (u 2) + dist (u 2) (u 3) + dist (u 3) (u 0)

theorem few (g : Fin 3) (z1 z2 z3 z4 : ℤ) (e1 : z1 % 2 = 0) (e2 : z2 % 2 = 0) (e3 : z3 % 2 = 0)
    (e4 : z4 % 2 = 0) (o1 : z1 ≤ z2) (o2 : z2 ≤ z3) (o3 : z3 ≤ z4) (o4 : z4 ≤ z1 + 6)
    (u1 : ((g.val + z1) % 3).toNat ≤ 1) (u2 : ((g.val + z2) % 3).toNat ≤ 1)
    (u3 : ((g.val + z3) % 3).toNat ≤ 1) (u4 : ((g.val + z4) % 3).toNat ≤ 1) :
    dist ((g.val + z1) % 3).toNat ((g.val + z2) % 3).toNat +
    dist ((g.val + z2) % 3).toNat ((g.val + z3) % 3).toNat +
    dist ((g.val + z3) % 3).toNat ((g.val + z4) % 3).toNat +
    dist ((g.val + z4) % 3).toNat ((g.val + z1) % 3).toNat ≤ 2 := by
  have h2 : z2 = z1 ∨ z2 = z1 + 2 ∨ z2 = z1 + 4 ∨ z2 = z1 + 6 := by omega
  have h3 : z3 = z1 ∨ z3 = z1 + 2 ∨ z3 = z1 + 4 ∨ z3 = z1 + 6 := by omega
  have h4 : z4 = z1 ∨ z4 = z1 + 2 ∨ z4 = z1 + 4 ∨ z4 = z1 + 6 := by omega
  have hk : (g.val + z1) % 3 = 0 ∨ (g.val + z1) % 3 = 1 := by omega
  have s : ∀ c : ℤ, (g.val + (z1 + c)) % 3 = ((g.val + z1) % 3 + c) % 3 := by
    intro c; omega
  rcases h2 with rfl | rfl | rfl | rfl <;> rcases h3 with rfl | rfl | rfl | rfl <;>
    rcases h4 with rfl | rfl | rfl | rfl <;> first
    | omega
    | (rcases hk with hk | hk <;> simp only [s, hk] at u1 u2 u3 u4 ⊢ <;>
        revert u1 u2 u3 u4 <;> decide)

theorem eight : ∀ a b c e : Fin 4, a ≠ b → a ≠ c → a ≠ e → b ≠ c → b ≠ e → c ≠ e →
    cyc (fun r => if ![a, b, c, e] r = 0 ∨ ![a, b, c, e] r = 1 then 1 else 0) +
    cyc (fun r => if ![a, b, c, e] r = 0 ∨ ![a, b, c, e] r = 2 then 1 else 0) +
    cyc (fun r => if ![a, b, c, e] r = 0 ∨ ![a, b, c, e] r = 3 then 1 else 0) = 8 := by
  intro a b c e h1 h2 h3 h4 h5 h6
  fin_cases a <;> fin_cases b <;> first
    | exact absurd rfl h1
    | (fin_cases c <;> first
        | exact absurd rfl h2
        | exact absurd rfl h4
        | (fin_cases e <;> first
            | exact absurd rfl h3
            | exact absurd rfl h5
            | exact absurd rfl h6
            | rfl))

theorem key {h m d q : ℕ} (src dst : Fin m → Fin (h+1)) (A : Fin (h+1) → Fin 3 → Bool)
    (p : Fin d → Fin q → Fin q → Fin (h+1))
    (hconn : ∀ v : Fin (h+1), Relation.ReflTransGen
      (fun u v => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)) 0 v)
    (hread : ∀ f, OK src dst A f → ∃ w : Fin d → Fin q, ∀ t i j,
      (f (p t i j)).val = (if w t = i ∨ w t = j then (1 : Fin 2) else 0).val)
    (g : Fin (h+1) → Fin 3) (hg : OK src dst A g)
    (f : Fin 4 → Fin (h+1) → Fin 3) (hf : ∀ k, OK src dst A (f k))
    (hw : ∀ k, ∀ z : Fin m → ℤ, (∀ v : Fin (h+1),
        (∑ e : Fin m, if src e = v then z e else 0) = ∑ e : Fin m, if dst e = v then z e else 0) →
      (∑ e : Fin m, z e * stp src dst (f k) e) = ∑ e : Fin m, z e * stp src dst g e)
    (t : Fin d) (y : Fin 4 → Fin q) (hy : Function.Injective y)
    (hfy : ∀ k i j, (f k (p t i j)).val = if y k = i ∨ y k = j then 1 else 0) : False := by
  have lf : ∀ k, ∃ ψ, Good src dst A g ψ ∧ col g ψ = f k := fun k =>
    lift src dst A hconn (f k) g (hf k) hg (hw k)
  choose φ hφ hcol using lf
  obtain ⟨a, b, c, e, ga, gb, gc, ge, ord, cnt⟩ := sorted src dst A g φ hφ
  let s : Fin 4 → Fin (h+1) → ℤ := ![a, b, c, e]
  have gs : ∀ r, Good src dst A g (s r) := by
    intro r; fin_cases r
    · exact ga
    · exact gb
    · exact gc
    · exact ge
  have rd : ∀ r, ∃ x : Fin q, ∀ i j, (col g (s r) (p t i j)).val =
      if x = i ∨ x = j then 1 else 0 := by
    intro r
    obtain ⟨w, hw'⟩ := hread _ (good_ok src dst A g _ hg (gs r))
    refine ⟨w t, fun i j => ?_⟩
    rw [hw' t i j]; split <;> rfl
  choose x hx using rd
  have count : ∀ i j : Fin q, (∑ r, if x r = i ∨ x r = j then 1 else 0) =
      ∑ k, if y k = i ∨ y k = j then (1:ℕ) else 0 := by
    intro i j
    let v := p t i j
    have := cnt v (fun z => (((g v).val + z) % 3).toNat) (fun z => by omega)
    have l : (∑ r, if x r = i ∨ x r = j then 1 else 0) = ∑ r, (col g (s r) v).val :=
      Finset.sum_congr rfl (fun r _ => (hx r i j).symm)
    have rr : (∑ k, if y k = i ∨ y k = j then (1:ℕ) else 0) = ∑ k, (col g (φ k) v).val :=
      Finset.sum_congr rfl (fun k _ => by rw [hcol k]; exact (hfy k i j).symm)
    rw [l, rr, Fin.sum_univ_four (fun r => (col g (s r) v).val)]
    exact this
  have surj : ∀ k, ∃ r, x r = y k := by
    intro k
    by_contra hc
    have h0 : (∑ r, if x r = y k ∨ x r = y k then 1 else 0) = 0 :=
      Finset.sum_eq_zero (fun r _ => if_neg (fun hh => hc ⟨r, hh.elim id id⟩))
    rw [count] at h0
    have := Finset.sum_eq_zero_iff.mp h0 k (Finset.mem_univ _)
    simp at this
  choose σ hσ using surj
  have σinj : Function.Injective σ := fun k l hkl => hy (by rw [← hσ k, ← hσ l, hkl])
  have σsurj := Finite.surjective_of_injective σinj
  have inv : ∀ r, ∃ k, σ k = r := σsurj
  choose τ hτ using inv
  have xτ : ∀ r, x r = y (τ r) := fun r => by rw [← hσ (τ r), hτ]
  have τinj : Function.Injective τ := fun r r' hh => by rw [← hτ r, ← hτ r', hh]
  have ne : ∀ r r' : Fin 4, r ≠ r' → τ r ≠ τ r' := fun r r' hh c => hh (τinj c)
  have ev := eight (τ 0) (τ 1) (τ 2) (τ 3) (ne _ _ (by decide)) (ne _ _ (by decide))
    (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide))
  have et : (![τ 0, τ 1, τ 2, τ 3] : Fin 4 → Fin 4) = τ := by
    funext r; fin_cases r <;> rfl
  simp only [et] at ev
  have le2 : ∀ k : Fin 4, cyc (fun r => if τ r = 0 ∨ τ r = k then 1 else 0) ≤ 2 := by
    intro k
    let v := p t (y 0) (y k)
    have u : ∀ r, (col g (s r) v).val = if τ r = 0 ∨ τ r = k then 1 else 0 := by
      intro r
      rw [hx r (y 0) (y k), xτ r]
      simp only [hy.eq_iff]
    have ub : ∀ r, (col g (s r) v).val ≤ 1 := fun r => by rw [u r]; split <;> omega
    have := few (g v) (a v) (b v) (c v) (e v) (ga.1 v) (gb.1 v) (gc.1 v) (ge.1 v)
      (ord v).1 (ord v).2.1 (ord v).2.2.1 (ord v).2.2.2 (ub 0) (ub 1) (ub 2) (ub 3)
    unfold cyc
    simp only [← u]
    exact this
  have := le2 1
  have := le2 2
  have := le2 3
  omega

theorem count_classes {α : Type} {d q : ℕ} (I : Finset (Finset (Fin d → Fin q))) (V : Finset α)
    (prof : α → Finset (Fin d → Fin q)) (hI : ∀ P ∈ I, ∃ g ∈ V, prof g = P)
    (hI2 : ∀ g ∈ V, prof g ∈ I) (cover : ∀ w, ∃ f ∈ V, w ∈ prof f)
    (small : ∀ g ∈ V, ∀ t : Fin d, ¬ ∃ y : Fin 4 → Fin q, Function.Injective y ∧
      ∀ k, ∃ w ∈ prof g, w t = y k) :
    q^d ≤ 3^d * I.card := by
  classical
  have one : ∀ P ∈ I, P.card ≤ 3^d := by
    intro P hP
    obtain ⟨g, hg, rfl⟩ := hI P hP
    let T : Fin d → Finset (Fin q) := fun t => (prof g).image (fun w => w t)
    have sub : prof g ⊆ Fintype.piFinset T := fun w hw =>
      Fintype.mem_piFinset.mpr (fun t => Finset.mem_image_of_mem (fun w => w t) hw)
    have c3 : ∀ t, (T t).card ≤ 3 := by
      intro t
      by_contra hc
      obtain ⟨U, hU, hUc⟩ := Finset.exists_subset_card_eq (show 4 ≤ (T t).card by omega)
      let y : Fin 4 → Fin q := fun k => ((U.equivFinOfCardEq hUc).symm k).1
      refine small g hg t ⟨y, fun k l hkl => ?_, fun k => ?_⟩
      · exact (U.equivFinOfCardEq hUc).symm.injective (Subtype.ext hkl)
      · have : y k ∈ T t := hU ((U.equivFinOfCardEq hUc).symm k).2
        exact Finset.mem_image.mp this
    calc (prof g).card ≤ (Fintype.piFinset T).card := Finset.card_le_card sub
      _ = ∏ t, (T t).card := Fintype.card_piFinset T
      _ ≤ ∏ _t : Fin d, 3 := Finset.prod_le_prod' (fun t _ => c3 t)
      _ = 3^d := by simp
  have all : (Finset.univ : Finset (Fin d → Fin q)) ⊆ I.biUnion id := by
    intro w _
    obtain ⟨f, hf, hw⟩ := cover w
    exact Finset.mem_biUnion.mpr ⟨prof f, hI2 f hf, hw⟩
  have := (Finset.card_le_card all).trans (Finset.card_biUnion_le_card_mul _ id (3^d) one)
  simpa [Nat.mul_comm] using this

end PEqualNP.Outside.L_lib_1840

theorem PEqualNP.Outside.L_lib_1840 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ d q : Nat, 0 < q →
  let W := Fin d → Fin q
  let bit := fun a i j : Fin q => if a = i ∨ a = j then (1 : Fin 2) else 0
  let inputs := 2*d*q*q+2
  let stats := fun (h m : Nat) (src dst : Fin m → Fin (h+1))
      (p : Fin d → Fin q → Fin q → Fin (h+1)) (A : Fin (h+1) → Fin 3 → Bool) =>
    let V := Fin (h+1)
    let adj := fun u v : V => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)
    let circ := fun (z : Fin m → Int) => ∀ v : V,
      (∑ e : Fin m, if src e = v then z e else 0) = ∑ e : Fin m, if dst e = v then z e else 0
    let step := fun (f : V → Fin 3) (e : Fin m) =>
      if ((f (src e)).val+1) % 3 = (f (dst e)).val then (1 : Int) else -1
    let valid := fun f : V → Fin 3 => (∀ e, f (src e) ≠ f (dst e)) ∧ ∀ v, A v (f v) = true
    let reads := fun (f : V → Fin 3) (w : W) =>
      ∀ t i j, (f (p t i j)).val = (bit (w t) i j).val
    let profile := fun g : V → Fin 3 => Finset.univ.filter (fun w : W =>
      ∃ f, valid f ∧ reads f w ∧ ∀ z, circ z →
        (∑ e : Fin m, z e * step f e) = ∑ e : Fin m, z e * step g e)
    let realizes := (∀ v : V, Relation.ReflTransGen adj 0 v) ∧
      (∀ f, valid f → ∃ w, reads f w) ∧ ∀ w, ∃ f, valid f ∧ reads f w
    (realizes, ((Finset.univ.filter valid).image profile).card)
  (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
    C.size ≤ 12*d*(q+1)^2 ∧ C.output < inputs+C.size ∧
    ∀ Q : Fin d → Fin q → Fin q → Fin 2 → Bool,
      let ws := C.wires (((List.finRange d).flatMap (fun t => (List.finRange q).flatMap
        (fun i => (List.finRange q).flatMap (fun j => List.ofFn (Q t i j))))) ++ [false,true])
      ws.getD C.output false = true ↔ ∃ w : W, ∀ t i j, Q t i j (bit (w t) i j) = true) ∧
  (∃ h m src dst p A, h+1 ≤ 100*(d+1)*(q+1)^2 ∧ (stats h m src dst p A).1) ∧
  ∀ h m src dst p A, (stats h m src dst p A).1 →
    q^d ≤ 3^d*(stats h m src dst p A).2 := by
  intro d q _ W bit inputs stats
  have eb : ∀ a i j : Fin q, bit a i j = @ite (Fin 2) (a = i ∨ a = j) instDecidableOr 1 0 := by
    intro a i j
    simp only [bit]
    split <;> first | rfl | (split <;> first | rfl | contradiction)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨C, h1, h2, h3, h4, h5⟩ := PEqualNP.Outside.L_lib_1840.circuit d q
    refine ⟨C, h1, h2, h3, h4, ?_⟩
    intro Q ws
    refine (h5 Q).trans (exists_congr fun w => forall_congr' fun t => forall_congr' fun i =>
      forall_congr' fun j => ?_)
    rw [eb]
  · have pos : 0 < Fintype.card (PEqualNP.Outside.L_lib_1840.Vx d q) :=
      Fintype.card_pos_iff.mpr ⟨.inl ()⟩
    have hh : Fintype.card (PEqualNP.Outside.L_lib_1840.Vx d q) - 1 + 1 =
        Fintype.card (PEqualNP.Outside.L_lib_1840.Vx d q) := by omega
    obtain ⟨src, dst, p, A, hr⟩ := PEqualNP.Outside.L_lib_1840.host d q _ _ rfl hh
    refine ⟨_, _, src, dst, p, A, ?_, hr.1, fun f hf => ?_, fun w => ?_⟩
    · rw [hh]
      exact PEqualNP.Outside.L_lib_1840.card_bound d q
    · obtain ⟨w, hw⟩ := hr.2.1 f hf
      exact ⟨w, fun t i j => by rw [eb]; exact hw t i j⟩
    · obtain ⟨f, hf, hw⟩ := hr.2.2 w
      exact ⟨f, hf, fun t i j => by rw [eb]; exact hw t i j⟩
  · intro h m src dst p A hr
    obtain ⟨hconn, hread, hall⟩ := hr
    dsimp only [stats]
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    refine PEqualNP.Outside.L_lib_1840.count_classes _ _ _ (fun P hP => Finset.mem_image.mp hP)
      (fun g hg => Finset.mem_image_of_mem _ hg) ?_ ?_
    · intro w
      obtain ⟨f, hv, hrd⟩ := hall w
      refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hv, hrd, fun _ _ => rfl⟩⟩
    · intro g hg t ⟨y, hy, hk⟩
      have hgv := (Finset.mem_filter.mp hg).2
      have four : ∀ k, ∃ f : Fin (h+1) → Fin 3, PEqualNP.Outside.L_lib_1840.OK src dst A f ∧
          (∀ z : Fin m → ℤ, (∀ v : Fin (h+1),
              (∑ e : Fin m, if src e = v then z e else 0) =
                ∑ e : Fin m, if dst e = v then z e else 0) →
            (∑ e : Fin m, z e * PEqualNP.Outside.L_lib_1840.stp src dst f e) =
              ∑ e : Fin m, z e * PEqualNP.Outside.L_lib_1840.stp src dst g e) ∧
          ∀ i j, (f (p t i j)).val = if y k = i ∨ y k = j then 1 else 0 := by
        intro k
        obtain ⟨w, hw, hwt⟩ := hk k
        obtain ⟨f, hv, hrd, hz⟩ := (Finset.mem_filter.mp hw).2
        refine ⟨f, hv, ?_, fun i j => ?_⟩
        · intro z hc
          unfold PEqualNP.Outside.L_lib_1840.stp
          convert hz z (by intro v; convert hc v)
        · rw [← hwt, hrd t i j, eb]
          split <;> rfl
      choose f hf hz hfy using four
      exact PEqualNP.Outside.L_lib_1840.key src dst A p hconn
        (fun f hf => by
          obtain ⟨w, hw⟩ := hread f hf
          exact ⟨w, fun t i j => by rw [← eb]; exact hw t i j⟩)
        g hgv f hf (fun k z hc => hz k z (fun v => by convert hc v)) t y hy
        (fun k i j => by rw [hfy k i j]; split <;> first | rfl | (split <;> first | rfl | contradiction))
