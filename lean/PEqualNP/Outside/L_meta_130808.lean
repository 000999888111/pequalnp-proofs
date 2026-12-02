import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_130808

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def evalOpN (m : ℕ) : GateOp → List ℕ → ℕ
  | GateOp.and, l => l.foldr (· &&& ·) m
  | GateOp.or, l => l.foldr (· ||| ·) 0
  | GateOp.not, l => m ^^^ l.headD 0
  | _, _ => 0

def evW (m : ℕ) (gs : List Gate) (w : List ℕ) : List ℕ :=
  gs.foldl (fun ws g => ws ++ [evalOpN m g.op (g.inputs.map fun i => ws.getD i 0)]) w

theorem testBit_evalOpN {m p : ℕ} (hm : m.testBit p = true) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (l : List ℕ) :
    (evalOpN m op l).testBit p = op.eval (l.map fun x => x.testBit p) := by
  rcases hop with rfl | rfl | rfl
  · induction l with
    | nil => simpa [evalOpN, GateOp.eval] using hm
    | cons x xs ih =>
      simp only [evalOpN, List.foldr_cons, Nat.testBit_and, GateOp.eval, List.map_cons,
        List.all_cons, id_eq] at ih ⊢
      rw [ih]
  · induction l with
    | nil => simp [evalOpN, GateOp.eval]
    | cons x xs ih =>
      simp only [evalOpN, List.foldr_cons, Nat.testBit_or, GateOp.eval, List.map_cons,
        List.any_cons, id_eq] at ih ⊢
      rw [ih]
  · cases l with
    | nil => simpa [evalOpN, GateOp.eval] using hm
    | cons x xs => simp [evalOpN, GateOp.eval, Nat.testBit_xor, hm]

theorem getD_map_tb (p : ℕ) (w : List ℕ) (i : ℕ) :
    (w.map fun x => x.testBit p).getD i false = (w.getD i 0).testBit p := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp

theorem evW_map {m p : ℕ} (hm : m.testBit p = true) (gs : List Gate) (w : List ℕ)
    (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) :
    (evW m gs w).map (fun x => x.testBit p) =
      gs.foldl (fun bs g => bs ++ [g.op.eval (g.inputs.map fun i => bs.getD i false)]) (w.map fun x => x.testBit p) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [evW, List.foldl_cons] at ih ⊢
    have h1 := ih (w ++ [evalOpN m g.op (g.inputs.map fun i => w.getD i 0)]) (fun g' hg' => hgs g' (List.mem_cons.2 (Or.inr hg')))
    have hg0 := hgs g (List.mem_cons.2 (Or.inl rfl))
    have hstep : (w ++ [evalOpN m g.op (g.inputs.map fun i => w.getD i 0)]).map (fun x => x.testBit p) =
        w.map (fun x => x.testBit p) ++ [g.op.eval (g.inputs.map fun i => (w.map fun x => x.testBit p).getD i false)] := by
      rw [List.map_append, List.map_cons, List.map_nil, testBit_evalOpN hm g.op hg0]
      congr 3; rw [List.map_map]; apply List.map_congr_left; intro i _; exact (getD_map_tb p w i).symm
    rw [← hstep]
    exact h1

def bop (d : Bool) (a b : ℕ) : ℕ := if d then a ||| b else a &&& b

theorem bop_comm (d : Bool) (a b : ℕ) : bop d a b = bop d b a := by
  cases d <;> simp [bop, Nat.lor_comm, Nat.land_comm]

theorem bop_self (d : Bool) (a : ℕ) : bop d a a = a := by
  cases d <;> simp [bop]

theorem bop_bit (d : Bool) (a b i : ℕ) :
    (bop d a b).testBit i = if d then (a.testBit i || b.testBit i) else (a.testBit i && b.testBit i) := by
  cases d <;> simp [bop]

theorem disjoint_add_eq_xor (x y : ℕ) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          simp only [Nat.testBit_xor, Nat.testBit_zero]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;>
            simp [h1, h2, Nat.add_mod] at h0 ⊢
        simpa [Nat.testBit_zero] using hb
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;>
          simp [Nat.testBit_zero, h1, h2] at h0 <;> omega
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega

theorem and_sub_eq_xor (a b : ℕ) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega

theorem ex_testBit_ne_zero {n : ℕ} (hn : n ≠ 0) : ∃ i, n.testBit i = true := by
  by_contra h
  apply hn
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.zero_testBit]
  cases hbi : n.testBit i
  · rfl
  · exact absurd ⟨i, hbi⟩ h

theorem nat_beq_false {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, Nat.beq_eq]

theorem nat_blt_false {a b : ℕ} : Nat.blt a b = false ↔ ¬ (a < b) := by
  rw [← Bool.not_eq_true, Nat.blt_eq]

theorem nat_ble_false {a b : ℕ} : Nat.ble a b = false ↔ ¬ (a ≤ b) := by
  rw [← Bool.not_eq_true, Nat.ble_eq]

def Rch (m T : ℕ) : ℕ → ℕ → Set ℕ → Prop
  | 0, _, S => T ∈ S
  | q + 1, b, S => T ∈ S ∨ (0 < b ∧ ∃ a ∈ S, Rch m T q (b - 1) (insert (a ^^^ m) S)) ∨
      (∃ d a b1, a ∈ S ∧ b1 ∈ S ∧ Rch m T q b (insert (bop d a b1) S))

theorem Rch.fin {m T q b : ℕ} {S : Set ℕ} (h : T ∈ S) : Rch m T q b S := by
  cases q with
  | zero => unfold Rch; exact h
  | succ q => unfold Rch; exact Or.inl h

theorem Rch.neg {m T q b : ℕ} {S : Set ℕ} (a : ℕ) (ha : a ∈ S)
    (h : Rch m T q b (insert (a ^^^ m) S)) : Rch m T (q + 1) (b + 1) S := by
  unfold Rch; exact Or.inr (Or.inl ⟨Nat.succ_pos b, a, ha, by simpa using h⟩)

theorem Rch.two {m T q b : ℕ} {S : Set ℕ} (d : Bool) (a b1 : ℕ) (ha : a ∈ S) (hb : b1 ∈ S)
    (h : Rch m T q b (insert (bop d a b1) S)) : Rch m T (q + 1) b S := by
  unfold Rch; exact Or.inr (Or.inr ⟨d, a, b1, ha, hb, h⟩)

theorem Rch.rec' {m T : ℕ} {M : ℕ → ℕ → Set ℕ → Prop}
    (h0 : ∀ q b S, T ∈ S → M q b S)
    (h1 : ∀ q b S a, a ∈ S → Rch m T q b (insert (a ^^^ m) S) → M q b (insert (a ^^^ m) S) →
      M (q + 1) (b + 1) S)
    (h2 : ∀ q b S d a b1, a ∈ S → b1 ∈ S → Rch m T q b (insert (bop d a b1) S) →
      M q b (insert (bop d a b1) S) → M (q + 1) b S) :
    ∀ q b S, Rch m T q b S → M q b S := by
  intro q
  induction q with
  | zero => intro b S h; unfold Rch at h; exact h0 0 b S h
  | succ q ih =>
    intro b S h
    unfold Rch at h
    rcases h with h | ⟨hb, a, ha, h⟩ | ⟨d, a, b1, ha, hb1, h⟩
    · exact h0 _ b S h
    · obtain ⟨b0, rfl⟩ : ∃ b0, b = b0 + 1 := ⟨b - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at h
      exact h1 q b0 S a ha h (ih _ _ h)
    · exact h2 q b S d a b1 ha hb1 h (ih _ _ h)

theorem Rch.mono {m T q b : ℕ} {S : Set ℕ} (h : Rch m T q b S) :
    ∀ {q' b' : ℕ} {S' : Set ℕ}, q ≤ q' → b ≤ b' → S ⊆ S' → Rch m T q' b' S' := by
  refine Rch.rec' (M := fun q b S => ∀ {q' b' : ℕ} {S' : Set ℕ}, q ≤ q' → b ≤ b' → S ⊆ S' → Rch m T q' b' S')
    ?_ ?_ ?_ q b S h
  · intro q b S hT q' b' S' _ _ hS; exact .fin (hS hT)
  · intro q b S a ha _ ih q' b' S' hq hb hS
    cases q' with
    | zero => omega
    | succ rq =>
      cases b' with
      | zero => omega
      | succ rb => exact .neg a (hS ha) (ih (by omega) (by omega) (Set.insert_subset_insert hS))
  · intro q b S d a b1 ha hb1 _ ih q' b' S' hq hb hS
    cases q' with
    | zero => omega
    | succ rq => exact .two d a b1 (hS ha) (hS hb1) (ih (by omega) hb (Set.insert_subset_insert hS))

def Fr (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | 0, t, S => t = 0 ∧ S = {T}
  | k + 1, t, S => (∃ s a U, t = s + 1 ∧ S = insert a U ∧ Fr m T k s (insert (a ^^^ m) U)) ∨
      (∃ d a b U, a ≠ b ∧ S = insert a (insert b U) ∧ Fr m T k t (insert (bop d a b) U))

theorem Fr.last {m T : ℕ} : Fr m T 0 0 {T} := by
  unfold Fr; exact ⟨rfl, rfl⟩

theorem Fr.neg {m T k t : ℕ} {U : Finset ℕ} (a : ℕ) (h : Fr m T k t (insert (a ^^^ m) U)) :
    Fr m T (k + 1) (t + 1) (insert a U) := by
  unfold Fr; exact Or.inl ⟨t, a, U, rfl, rfl, h⟩

theorem Fr.two {m T k t : ℕ} {U : Finset ℕ} (d : Bool) (a b : ℕ) (hab : a ≠ b)
    (h : Fr m T k t (insert (bop d a b) U)) : Fr m T (k + 1) t (insert a (insert b U)) := by
  unfold Fr; exact Or.inr ⟨d, a, b, U, hab, rfl, h⟩

theorem Fr.rec' {m T : ℕ} {M : ℕ → ℕ → Finset ℕ → Prop}
    (h0 : M 0 0 {T})
    (h1 : ∀ k t U a, Fr m T k t (insert (a ^^^ m) U) → M k t (insert (a ^^^ m) U) →
      M (k + 1) (t + 1) (insert a U))
    (h2 : ∀ k t U d a b, a ≠ b → Fr m T k t (insert (bop d a b) U) → M k t (insert (bop d a b) U) →
      M (k + 1) t (insert a (insert b U))) :
    ∀ k t S, Fr m T k t S → M k t S := by
  intro k
  induction k with
  | zero => intro t S h; unfold Fr at h; obtain ⟨rfl, rfl⟩ := h; exact h0
  | succ k ih =>
    intro t S h
    unfold Fr at h
    rcases h with ⟨s, a, U, rfl, rfl, h⟩ | ⟨d, a, b, U, hab, rfl, h⟩
    · exact h1 k s U a h (ih _ _ h)
    · exact h2 k t U d a b hab h (ih _ _ h)

theorem Fr.rch {m T k t : ℕ} {S : Finset ℕ} (h : Fr m T k t S) : Rch m T k t (S : Set ℕ) := by
  refine Fr.rec' (M := fun k t S => Rch m T k t (S : Set ℕ)) ?_ ?_ ?_ k t S h
  · exact .fin (by simp)
  · intro k t U a _ ih
    refine .neg a (by simp) (ih.mono le_rfl le_rfl ?_)
    intro x hx
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx ⊢
    tauto
  · intro k t U d a b _ _ ih
    refine .two d a b (by simp) (by simp) (ih.mono le_rfl le_rfl ?_)
    intro x hx
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx ⊢
    tauto

theorem Rch.fr {m T q b : ℕ} {S : Set ℕ} (h : Rch m T q b S) :
    ∃ k ≤ q, ∃ t ≤ b, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Fr m T k t S0 := by
  refine Rch.rec' (M := fun q b S => ∃ k ≤ q, ∃ t ≤ b, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Fr m T k t S0)
    ?_ ?_ ?_ q b S h
  · intro q b S h
    exact ⟨0, Nat.zero_le _, 0, Nat.zero_le _, {T}, by simpa using h, .last⟩
  · intro q b S a ha _ ih
    obtain ⟨k, hk, t, ht, S1, hS1, hF⟩ := ih
    by_cases hv : a ^^^ m ∈ S1
    · refine ⟨k + 1, by omega, t + 1, by omega, insert a (S1.erase (a ^^^ m)), ?_,
        .neg a (by rwa [Finset.insert_erase hv])⟩
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff,
        Finset.mem_coe, Set.mem_singleton_iff] at hx
      rcases hx with rfl | ⟨h1, _⟩
      · exact ha
      · have h3 := hS1 h1
        simp only [Set.mem_insert_iff] at h3
        tauto
    · refine ⟨k, by omega, t, by omega, S1, ?_, hF⟩
      intro x hx
      have h3 := hS1 hx
      simp only [Set.mem_insert_iff] at h3
      rcases h3 with rfl | h3
      · exact absurd hx hv
      · exact h3
  · intro q b S d a b1 ha hb1 _ ih
    obtain ⟨k, hk, t, ht, S1, hS1, hF⟩ := ih
    by_cases hv : bop d a b1 ∈ S1
    · by_cases hab : a = b1
      · subst hab
        refine ⟨k, by omega, t, ht, S1, ?_, hF⟩
        intro x hx
        have h3 := hS1 hx
        rw [bop_self] at h3
        simp only [Set.mem_insert_iff] at h3
        rcases h3 with rfl | h3
        · exact ha
        · exact h3
      · refine ⟨k + 1, by omega, t, ht, insert a (insert b1 (S1.erase (bop d a b1))), ?_,
          .two d a b1 hab (by rwa [Finset.insert_erase hv])⟩
        intro x hx
        simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff,
          Finset.mem_coe, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | ⟨h1, _⟩
        · exact ha
        · exact hb1
        · have h3 := hS1 h1
          simp only [Set.mem_insert_iff] at h3
          tauto
    · refine ⟨k, by omega, t, ht, S1, ?_, hF⟩
      intro x hx
      have h3 := hS1 hx
      simp only [Set.mem_insert_iff] at h3
      rcases h3 with rfl | h3
      · exact absurd hx hv
      · exact h3

def Cl (m : ℕ) (S : Finset ℕ) : Set ℕ := {x | x ∈ S ∨ x = 0 ∨ x = m}

theorem mem_Cl {m x : ℕ} {S : Finset ℕ} : x ∈ Cl m S ↔ x ∈ S ∨ x = 0 ∨ x = m := Iff.rfl

theorem fresh_neg {m T k t a : ℕ} {U : Finset ℕ}
    (hm : ∀ q < k + 1, ¬ Rch m T q (t + 1) (Cl m (insert a U))) (hF : Fr m T k t (insert (a ^^^ m) U)) :
    a ^^^ m ∉ Cl m (insert a U) ∧ ∀ q < k, ¬ Rch m T q t (Cl m (insert (a ^^^ m) U)) := by
  constructor
  · intro hv
    refine hm k (by omega) ((hF.rch).mono le_rfl (by omega) ?_)
    intro x hx
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
    rcases hx with rfl | hx
    · exact hv
    · exact Or.inl (Finset.mem_insert_of_mem hx)
  · intro q hq hr
    refine hm (q + 1) (by omega) (.neg a (Or.inl (Finset.mem_insert_self a U)) (hr.mono le_rfl le_rfl ?_))
    intro x hx
    simp only [mem_Cl, Finset.mem_insert] at hx
    simp only [Set.mem_insert_iff, mem_Cl, Finset.mem_insert]
    tauto

theorem fresh_two {m T k t a b : ℕ} {d : Bool} {U : Finset ℕ}
    (hm : ∀ q < k + 1, ¬ Rch m T q t (Cl m (insert a (insert b U))))
    (hF : Fr m T k t (insert (bop d a b) U)) :
    bop d a b ∉ Cl m (insert a (insert b U)) ∧ ∀ q < k, ¬ Rch m T q t (Cl m (insert (bop d a b) U)) := by
  constructor
  · intro hv
    refine hm k (by omega) ((hF.rch).mono le_rfl le_rfl ?_)
    intro x hx
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
    rcases hx with rfl | hx
    · exact hv
    · exact Or.inl (by simp [hx])
  · intro q hq hr
    refine hm (q + 1) (by omega) (.two d a b (Or.inl (by simp)) (Or.inl (by simp)) (hr.mono le_rfl le_rfl ?_))
    intro x hx
    simp only [mem_Cl, Finset.mem_insert] at hx
    simp only [Set.mem_insert_iff, mem_Cl, Finset.mem_insert]
    tauto

theorem fr_size {m T : ℕ} : ∀ {k t : ℕ} {S : Finset ℕ}, Fr m T k t S →
    (∀ q < k, ¬ Rch m T q t (Cl m S)) → S.card + t ≤ k + 1 := by
  intro k t S h
  refine Fr.rec' (M := fun k t S => (∀ q < k, ¬ Rch m T q t (Cl m S)) →
    S.card + t ≤ k + 1) ?_ ?_ ?_ k t S h
  · intro _; simp
  · intro k t U a hF ih hm
    obtain ⟨hv, hm'⟩ := fresh_neg hm hF
    have h1 := ih hm'
    have hvU : a ^^^ m ∉ U := fun h => hv (Or.inl (Finset.mem_insert_of_mem h))
    rw [Finset.card_insert_of_notMem hvU] at h1
    have h2 := Finset.card_insert_le a U
    omega
  · intro k t U d a b _ hF ih hm
    obtain ⟨hv, hm'⟩ := fresh_two hm hF
    have h1 := ih hm'
    have hvU : bop d a b ∉ U := fun h => hv (Or.inl (by simp [h]))
    rw [Finset.card_insert_of_notMem hvU] at h1
    have h2 := Finset.card_insert_le a (insert b U)
    have h3 := Finset.card_insert_le b U
    omega

theorem fr_t {m T k t : ℕ} {S : Finset ℕ} (h : Fr m T k t S) : t ≤ k := by
  refine Fr.rec' (M := fun k t _ => t ≤ k) (le_refl 0) ?_ ?_ k t S h
  · intro k t U a _ ih; omega
  · intro k t U d a b _ _ ih; omega

def accZ (p : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | w :: l, acc => if Nat.beq acc 0 then 0 else accZ p l (if w.testBit p then acc &&& w else acc)

def covS (ones : List ℕ) (zers _m : ℕ) (l : List ℕ) : Bool :=
  ones.all fun p => Nat.beq (accZ p l zers) 0

theorem accZ_zero {p q : ℕ} : ∀ (l : List ℕ) (acc : ℕ), acc.testBit q = false →
    (accZ p l acc).testBit q = false
  | [], acc, h => h
  | w :: l, acc, h => by
    simp only [accZ, Nat.beq_eq]
    split_ifs with h0 hp
    · simp
    · exact accZ_zero l _ (by simp [Nat.testBit_and, h])
    · exact accZ_zero l _ h

theorem accZ_false {p q : ℕ} : ∀ (l : List ℕ) (acc : ℕ),
    (∃ w ∈ l, w.testBit p = true ∧ w.testBit q = false) → (accZ p l acc).testBit q = false
  | [], _, ⟨_, h, _⟩ => by simp at h
  | w :: l, acc, ⟨u, hu, hp, hq⟩ => by
    by_cases h0 : acc = 0
    · simp [accZ, h0]
    · simp only [accZ, Nat.beq_eq, h0, ite_false]
      rcases List.mem_cons.1 hu with rfl | hu
      · simp only [hp, ite_true]
        exact accZ_zero l _ (by simp [Nat.testBit_and, hq])
      · exact accZ_false l _ ⟨u, hu, hp, hq⟩

theorem accZ_bit {p q : ℕ} : ∀ (l : List ℕ) (acc : ℕ),
    (accZ p l acc).testBit q = true ↔ acc.testBit q = true ∧ ∀ w ∈ l, w.testBit p = true → w.testBit q = true
  | [], acc => by simp [accZ]
  | w :: l, acc => by
    by_cases h0 : acc = 0
    · subst h0; simp [accZ]
    · have h0b : Nat.beq acc 0 = false := nat_beq_false.2 h0
      simp only [accZ, h0b, Bool.false_eq_true, ite_false]
      rw [accZ_bit l]
      by_cases hwp : w.testBit p = true
      · simp only [hwp, ite_true, Nat.testBit_and, Bool.and_eq_true]
        constructor
        · rintro ⟨⟨ha, hw⟩, hrest⟩
          refine ⟨ha, ?_⟩
          intro u hu hup
          rcases List.mem_cons.1 hu with rfl | hu'
          · exact hw
          · exact hrest u hu' hup
        · rintro ⟨ha, hall⟩
          exact ⟨⟨ha, hall w List.mem_cons_self hwp⟩, fun u hu => hall u (List.mem_cons_of_mem w hu)⟩
      · have hwpf : w.testBit p = false := Bool.eq_false_iff.2 hwp
        simp only [hwpf, Bool.false_eq_true, ite_false]
        constructor
        · rintro ⟨ha, hrest⟩
          refine ⟨ha, ?_⟩
          intro u hu hup
          rcases List.mem_cons.1 hu with rfl | hu'
          · exact absurd hup (by simp [hwpf])
          · exact hrest u hu' hup
        · rintro ⟨ha, hall⟩
          exact ⟨ha, fun u hu => hall u (List.mem_cons_of_mem w hu)⟩

theorem covS_ok {ones : List ℕ} {zers m : ℕ} {l : List ℕ}
    (h : ∀ p ∈ ones, ∀ q, zers.testBit q = true → ∃ w ∈ l, w.testBit p = true ∧ w.testBit q = false) :
    covS ones zers m l = true := by
  rw [covS, List.all_eq_true]
  intro p hp
  rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq
  intro q
  simp only [Nat.zero_testBit]
  by_cases hq : zers.testBit q = true
  · exact accZ_false l zers (h p hp q hq)
  · simp only [Bool.not_eq_true] at hq
    exact accZ_zero l zers hq

def covM : List ℕ → ℕ → ℕ → Bool
  | [], o, t0 => Nat.beq o 0 || Nat.beq t0 0
  | w :: l, o, t0 =>
    if Nat.beq o 0 || Nat.beq t0 0 then true
    else
      let ow := o &&& w
      covM l ow (t0 &&& w) && covM l (o - ow) t0

theorem covM_ok : ∀ (l : List ℕ) (o t0 : ℕ),
    (∀ p q, o.testBit p = true → t0.testBit q = true →
      ∃ w ∈ l, w.testBit p = true ∧ w.testBit q = false) →
    covM l o t0 = true
  | [], o, t0, h => by
    unfold covM
    by_cases ho : o = 0
    · simp [Nat.beq_eq, ho]
    · by_cases ht : t0 = 0
      · simp [Nat.beq_eq, ht]
      · obtain ⟨p, hp⟩ := ex_testBit_ne_zero ho
        obtain ⟨q, hq⟩ := ex_testBit_ne_zero ht
        obtain ⟨w, hw, _⟩ := h p q hp hq
        simp at hw
  | w :: l, o, t0, h => by
    unfold covM
    by_cases h0 : (Nat.beq o 0 || Nat.beq t0 0) = true
    · simp [h0]
    · have h0f : (Nat.beq o 0 || Nat.beq t0 0) = false := Bool.eq_false_iff.2 h0
      simp only [h0f, Bool.false_eq_true, ite_false, Bool.and_eq_true]
      constructor
      · refine covM_ok l (o &&& w) (t0 &&& w) ?_
        intro p q hp hq
        simp only [Nat.testBit_and, Bool.and_eq_true] at hp hq
        obtain ⟨w', hw', hwp, hwq⟩ := h p q hp.1 hq.1
        rcases List.mem_cons.1 hw' with rfl | hw'
        · rw [hq.2] at hwq; exact Bool.noConfusion hwq
        · exact ⟨w', hw', hwp, hwq⟩
      · rw [Nat.and_comm o w, and_sub_eq_xor w o]
        refine covM_ok l ((w &&& o) ^^^ o) t0 ?_
        intro p q hp hq
        simp only [Nat.testBit_xor, Nat.testBit_and] at hp
        have hop : o.testBit p = true := by revert hp; cases w.testBit p <;> cases o.testBit p <;> decide
        have hwp : w.testBit p = false := by revert hp; cases w.testBit p <;> cases o.testBit p <;> decide
        obtain ⟨w', hw', hwp', hwq⟩ := h p q hop hq
        rcases List.mem_cons.1 hw' with rfl | hw'
        · rw [hwp] at hwp'; exact Bool.noConfusion hwp'
        · exact ⟨w', hw', hwp', hwq⟩

theorem fr_covM {m T zers : ℕ}
    (hT0 : ∀ q, zers.testBit q = true → T.testBit q = false) :
    ∀ {k : ℕ} {S : Finset ℕ}, Fr m T k 0 S → ∀ p q, T.testBit p = true → zers.testBit q = true →
      ∃ w ∈ S, w.testBit p = true ∧ w.testBit q = false := by
  intro k S h
  refine Fr.rec' (M := fun k t S => t = 0 → ∀ p q, T.testBit p = true → zers.testBit q = true →
      ∃ w ∈ S, w.testBit p = true ∧ w.testBit q = false) ?_ ?_ ?_ k 0 S h rfl
  · intro _ p q hp hq
    exact ⟨T, Finset.mem_singleton_self T, hp, hT0 q hq⟩
  · intro _ t _ _ _ _ ht
    exact absurd ht (Nat.succ_ne_zero t)
  · intro k t U d a b _ _ ih ht p q hp hq
    obtain ⟨w, hw, hwp, hwq⟩ := ih ht p q hp hq
    rcases Finset.mem_insert.1 hw with rfl | hw
    · by_cases hap : a.testBit p = true
      · by_cases haq : a.testBit q = false
        · exact ⟨a, by simp, hap, haq⟩
        · refine ⟨b, by simp, ?_, ?_⟩
          · cases d <;> simp only [bop_bit, Bool.false_eq_true, ite_false, ite_true] at hwp hwq <;>
              cases ha : a.testBit p <;> cases hq1 : a.testBit q <;> cases hb : b.testBit p <;>
              cases hq2 : b.testBit q <;> simp_all
          · cases d <;> simp only [bop_bit, Bool.false_eq_true, ite_false, ite_true] at hwp hwq <;>
              cases ha : a.testBit p <;> cases hq1 : a.testBit q <;> cases hb : b.testBit p <;>
              cases hq2 : b.testBit q <;> simp_all
      · refine ⟨b, by simp, ?_, ?_⟩
        · cases d <;> simp only [bop_bit, Bool.false_eq_true, ite_false, ite_true] at hwp hwq <;>
            cases ha : a.testBit p <;> cases hq1 : a.testBit q <;> cases hb : b.testBit p <;>
            cases hq2 : b.testBit q <;> simp_all
        · cases d <;> simp only [bop_bit, Bool.false_eq_true, ite_false, ite_true] at hwp hwq <;>
            cases ha : a.testBit p <;> cases hq1 : a.testBit q <;> cases hb : b.testBit p <;>
            cases hq2 : b.testBit q <;> simp_all
    · exact ⟨w, by simp [hw], hwp, hwq⟩

theorem fr_covS {m T zers : ℕ} {ones : List ℕ}
    (hT1 : ∀ p ∈ ones, T.testBit p = true)
    (hT0 : ∀ q, zers.testBit q = true → T.testBit q = false) :
    ∀ {k : ℕ} {S : Finset ℕ}, Fr m T k 0 S → ∀ p ∈ ones, ∀ q, zers.testBit q = true →
      ∃ w ∈ S, w.testBit p = true ∧ w.testBit q = false :=
  fun hF p hp q hq => fr_covM hT0 hF p q (hT1 p hp) hq

def badQ (zers : ℕ) (l : List ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => accZ p l zers ||| badQ zers l ps

def badP (zers : ℕ) (l : List ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => (if Nat.beq (accZ p l zers) 0 then 0 else 2 ^ p) ||| badP zers l ps

def cov1S (ones : List ℕ) (zers : ℕ) (l : List ℕ) : Bool :=
  covM l (badQ zers l ones) (badP zers l ones)

theorem badQ_bit {zers q : ℕ} {l : List ℕ} : ∀ ps : List ℕ,
    (badQ zers l ps).testBit q = true → zers.testBit q = true ∧ ∃ p ∈ ps, ∀ w ∈ l, w.testBit p = true → w.testBit q = true
  | [], h => by simp [badQ] at h
  | p :: ps, h => by
    simp only [badQ, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · rw [accZ_bit] at h1
      exact ⟨h1.1, p, List.mem_cons_self, h1.2⟩
    · obtain ⟨hz, p0, hp0, hhall⟩ := badQ_bit ps h2
      exact ⟨hz, p0, List.mem_cons_of_mem _ hp0, hhall⟩

theorem badP_bit {zers p : ℕ} {l : List ℕ} : ∀ ps : List ℕ,
    (badP zers l ps).testBit p = true → p ∈ ps ∧ ∃ q, zers.testBit q = true ∧ ∀ w ∈ l, w.testBit p = true → w.testBit q = true
  | [], h => by simp [badP] at h
  | p0 :: ps, h => by
    simp only [badP, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · split_ifs at h1 with hz
      · simp at h1
      · simp only [Nat.testBit_two_pow, decide_eq_true_eq] at h1
        have hne : accZ p l zers ≠ 0 := nat_beq_false.1 (Bool.eq_false_iff.2 (h1 ▸ hz))
        obtain ⟨q, hq⟩ := ex_testBit_ne_zero hne
        rw [accZ_bit] at hq
        exact ⟨h1 ▸ List.mem_cons_self, q, hq.1, hq.2⟩
    · obtain ⟨hp0, hex⟩ := badP_bit ps h2
      exact ⟨List.mem_cons_of_mem _ hp0, hex⟩

theorem covM_sound : ∀ (l : List ℕ) (o t0 : ℕ), covM l o t0 = true →
    ∀ p q, o.testBit p = true → t0.testBit q = true →
      ∃ w ∈ l, w.testBit p = true ∧ w.testBit q = false
  | [], o, t0, h, p, q, hp, hq => by
    simp only [covM, Bool.or_eq_true, Nat.beq_eq] at h
    rcases h with rfl | rfl <;> simp at hp hq
  | w :: l, o, t0, h, p, q, hp, hq => by
    unfold covM at h
    have ho0 : o ≠ 0 := fun e => by subst e; simp at hp
    have ht0 : t0 ≠ 0 := fun e => by subst e; simp at hq
    have hf : (Nat.beq o 0 || Nat.beq t0 0) = false := by
      rw [Bool.or_eq_false_iff, nat_beq_false, nat_beq_false]
      exact ⟨ho0, ht0⟩
    simp only [hf, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h
    by_cases hwp : w.testBit p = true
    · by_cases hwq : w.testBit q = false
      · exact ⟨w, List.mem_cons_self, hwp, hwq⟩
      · have hwq1 : w.testBit q = true := by cases hw : w.testBit q <;> simp_all
        obtain ⟨u, hu, hup, huq⟩ := covM_sound l (o &&& w) (t0 &&& w) h.1 p q
          (by simp [Nat.testBit_and, hp, hwp]) (by simp [Nat.testBit_and, hq, hwq1])
        exact ⟨u, List.mem_cons_of_mem _ hu, hup, huq⟩
    · have hwp0 : w.testBit p = false := by cases hw : w.testBit p <;> simp_all
      have hsub : (o - (o &&& w)).testBit p = true := by
        rw [Nat.and_comm o w, and_sub_eq_xor w o, Nat.testBit_xor, Nat.testBit_and, hwp0, hp]; rfl
      obtain ⟨u, hu, hup, huq⟩ := covM_sound l (o - (o &&& w)) t0 h.2 p q hsub hq
      exact ⟨u, List.mem_cons_of_mem _ hu, hup, huq⟩

theorem badQ_bit_of {zers p q : ℕ} {l : List ℕ} : ∀ ps : List ℕ,
    p ∈ ps → zers.testBit q = true → (∀ w ∈ l, w.testBit p = true → w.testBit q = true) →
    (badQ zers l ps).testBit q = true
  | [], hp, _, _ => by simp at hp
  | p0 :: ps, hp, hz, hall => by
    simp only [badQ, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.1 hp with rfl | hp'
    · left; rw [accZ_bit]; exact ⟨hz, hall⟩
    · right; exact badQ_bit_of ps hp' hz hall

theorem badP_bit_of {zers p q : ℕ} {l : List ℕ} : ∀ ps : List ℕ,
    p ∈ ps → zers.testBit q = true → (∀ w ∈ l, w.testBit p = true → w.testBit q = true) →
    (badP zers l ps).testBit p = true
  | [], hp, _, _ => by simp at hp
  | p0 :: ps, hp, hz, hall => by
    simp only [badP, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.1 hp with rfl | hp'
    · left
      have hbit : (accZ p l zers).testBit q = true := (accZ_bit l zers).2 ⟨hz, hall⟩
      have hne : accZ p l zers ≠ 0 := fun e => by rw [e] at hbit; simp at hbit
      have hbf : Nat.beq (accZ p l zers) 0 = false := nat_beq_false.2 hne
      simp [hbf]
    · right; exact badP_bit_of ps hp' hz hall

theorem cov1S_mono {ones : List ℕ} {zers : ℕ} {l1 l2 : List ℕ}
    (hsub : ∀ w ∈ l1, w ∈ l2) (h1 : cov1S ones zers l1 = true) :
    cov1S ones zers l2 = true := by
  refine covM_ok l2 _ _ (fun q1 p2 hq1 hp2 => ?_)
  obtain ⟨hz1, p1, hp1, hall1⟩ := badQ_bit ones hq1
  obtain ⟨hp2m, q2, hz2, hall2⟩ := badP_bit ones hp2
  have hq1' := badQ_bit_of ones hp1 hz1 (fun w hw => hall1 w (hsub w hw))
  have hp2' := badP_bit_of ones hp2m hz2 (fun w hw => hall2 w (hsub w hw))
  obtain ⟨w, hw, hwq, hwp⟩ := covM_sound l1 _ _ h1 q1 p2 hq1' hp2'
  exact ⟨w, hsub w hw, hwq, hwp⟩

theorem bop_bool_imp (d : Bool) (ap aq bp bq : Bool)
    (h1 : (if d then ap || bp else ap && bp) = true)
    (h2 : ap = true → aq = true)
    (h3 : bp = true → bq = true) :
    (if d then aq || bq else aq && bq) = true := by
  cases d <;> cases ap <;> cases aq <;> cases bp <;> cases bq <;> simp_all

theorem bop_bool_pick (d : Bool) (aq ap bq bp : Bool)
    (h1 : (if d then aq || bq else aq && bq) = true)
    (h2 : (if d then ap || bp else ap && bp) = false)
    (hna : ¬(aq = true ∧ ap = false)) :
    bq = true ∧ bp = false := by
  cases d <;> cases aq <;> cases ap <;> cases bq <;> cases bp <;> simp_all

theorem fr_cov1_sep {m T zers : ℕ}
    (hT0 : ∀ q, zers.testBit q = true → T.testBit q = false)
    (hm0 : ∀ q, zers.testBit q = true → m.testBit q = true) :
    ∀ {k t : ℕ} {S : Finset ℕ}, Fr m T k t S → t = 1 →
      ∀ p1 q1 p2 q2, T.testBit p1 = true → zers.testBit q1 = true →
        T.testBit p2 = true → zers.testBit q2 = true → m.testBit p2 = true →
        (∀ w ∈ S, w.testBit p1 = true → w.testBit q1 = true) →
        (∀ w ∈ S, w.testBit p2 = true → w.testBit q2 = true) →
        ∃ w ∈ S, w.testBit q1 = true ∧ w.testBit p2 = false := by
  intro k t S h
  refine Fr.rec' (M := fun k t S => t = 1 →
      ∀ p1 q1 p2 q2, T.testBit p1 = true → zers.testBit q1 = true →
        T.testBit p2 = true → zers.testBit q2 = true → m.testBit p2 = true →
        (∀ w ∈ S, w.testBit p1 = true → w.testBit q1 = true) →
        (∀ w ∈ S, w.testBit p2 = true → w.testBit q2 = true) →
        ∃ w ∈ S, w.testBit q1 = true ∧ w.testBit p2 = false) ?_ ?_ ?_ k t S h
  · intro ht; exact absurd ht (by omega)
  · intro k s U a hF _ hs1 p1 q1 p2 q2 hp1 hq1 hp2 hq2 hm2 hS1 hS2
    have hs0 : s = 0 := by omega
    subst hs0
    obtain ⟨w1, hw1, hwp1, hwq1⟩ := fr_covM hT0 hF p1 q1 hp1 hq1
    have hw1_eq : w1 = a ^^^ m := by
      rcases Finset.mem_insert.1 hw1 with rfl | hwU
      · rfl
      · exfalso
        have h1 := hS1 w1 (Finset.mem_insert_of_mem hwU) hwp1
        rw [h1] at hwq1; exact Bool.noConfusion hwq1
    rw [hw1_eq, Nat.testBit_xor, hm0 q1 hq1] at hwq1
    have haq1 : a.testBit q1 = true := by cases h' : a.testBit q1 <;> simp_all
    obtain ⟨w2, hw2, hwp2, hwq2⟩ := fr_covM hT0 hF p2 q2 hp2 hq2
    have hw2_eq : w2 = a ^^^ m := by
      rcases Finset.mem_insert.1 hw2 with rfl | hwU
      · rfl
      · exfalso
        have h2 := hS2 w2 (Finset.mem_insert_of_mem hwU) hwp2
        rw [h2] at hwq2; exact Bool.noConfusion hwq2
    rw [hw2_eq, Nat.testBit_xor, hm2] at hwp2
    have hap2 : a.testBit p2 = false := by cases h' : a.testBit p2 <;> simp_all
    exact ⟨a, Finset.mem_insert_self a U, haq1, hap2⟩
  · intro k t U d a b _ _ ih ht p1 q1 p2 q2 hp1 hq1 hp2 hq2 hm2 hS1 hS2
    have hb1 : ∀ w ∈ insert (bop d a b) U, w.testBit p1 = true → w.testBit q1 = true := by
      intro w hw hwp
      rcases Finset.mem_insert.1 hw with rfl | hwU
      · rw [bop_bit] at hwp ⊢
        exact bop_bool_imp d (a.testBit p1) (a.testBit q1) (b.testBit p1) (b.testBit q1)
          hwp (hS1 a (by simp)) (hS1 b (by simp))
      · exact hS1 w (by simp [hwU]) hwp
    have hb2 : ∀ w ∈ insert (bop d a b) U, w.testBit p2 = true → w.testBit q2 = true := by
      intro w hw hwp
      rcases Finset.mem_insert.1 hw with rfl | hwU
      · rw [bop_bit] at hwp ⊢
        exact bop_bool_imp d (a.testBit p2) (a.testBit q2) (b.testBit p2) (b.testBit q2)
          hwp (hS2 a (by simp)) (hS2 b (by simp))
      · exact hS2 w (by simp [hwU]) hwp
    obtain ⟨w, hw, hwq, hwp⟩ := ih ht p1 q1 p2 q2 hp1 hq1 hp2 hq2 hm2 hb1 hb2
    rcases Finset.mem_insert.1 hw with rfl | hwU
    · by_cases ha : a.testBit q1 = true ∧ a.testBit p2 = false
      · exact ⟨a, by simp, ha.1, ha.2⟩
      · rw [bop_bit] at hwq hwp
        exact ⟨b, by simp, bop_bool_pick d (a.testBit q1) (a.testBit p2) (b.testBit q1) (b.testBit p2) hwq hwp ha⟩
    · exact ⟨w, by simp [hwU], hwq, hwp⟩

theorem cov1S_ok {m T zers : ℕ} {ones : List ℕ} {l : List ℕ}
    (hT1 : ∀ p ∈ ones, T.testBit p = true)
    (hT0 : ∀ q, zers.testBit q = true → T.testBit q = false)
    (hm1 : ∀ p ∈ ones, m.testBit p = true)
    (hm0 : ∀ q, zers.testBit q = true → m.testBit q = true)
    {k : ℕ} (hF : Fr m T k 1 l.toFinset) : cov1S ones zers l = true := by
  apply covM_ok
  intro q1 p2 hq1 hp2
  obtain ⟨hz1, p1, hp1_mem, hall1⟩ := badQ_bit ones hq1
  obtain ⟨hp2_mem, q2, hz2, hall2⟩ := badP_bit ones hp2
  obtain ⟨w, hwS, hwq, hwp⟩ := fr_cov1_sep hT0 hm0 hF rfl
    p1 q1 p2 q2 (hT1 p1 hp1_mem) hz1 (hT1 p2 hp2_mem) hz2 (hm1 p2 hp2_mem)
    (fun w hw => hall1 w (List.mem_toFinset.1 hw))
    (fun w hw => hall2 w (List.mem_toFinset.1 hw))
  exact ⟨w, List.mem_toFinset.1 hwS, hwq, hwp⟩

def cstz (z w : ℕ) : Bool := let wz := w &&& z; Nat.beq wz 0 || Nat.beq wz z

def Im (z : ℕ) (S : Finset ℕ) : Finset ℕ := S.image fun w => w &&& z

theorem mem_ClIm {z x : ℕ} {S : Finset ℕ} : x ∈ Cl z (Im z S) ↔ (∃ w ∈ S, w &&& z = x) ∨ x = 0 ∨ x = z := by
  simp [mem_Cl, Im]

theorem land_assoc (a b c : ℕ) : a &&& b &&& c = a &&& (b &&& c) := by
  apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_assoc]

theorem and_bop (d : Bool) (a b z : ℕ) : bop d a b &&& z = bop d (a &&& z) (b &&& z) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases d <;> simp only [bop, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases a.testBit i <;> cases b.testBit i <;> cases z.testBit i <;> rfl

theorem and_xm {m z : ℕ} (hz : z &&& m = z) (a : ℕ) : (a ^^^ m) &&& z = (a &&& z) ^^^ z := by
  apply Nat.eq_of_testBit_eq; intro i
  have h := congrArg (fun x => x.testBit i) hz
  simp only [Nat.testBit_and] at h
  simp only [Nat.testBit_and, Nat.testBit_xor]
  revert h
  cases a.testBit i <;> cases z.testBit i <;> cases m.testBit i <;> simp

theorem cstz_xm {m z : ℕ} (hz : z &&& m = z) (a : ℕ) : cstz z (a ^^^ m) = cstz z a := by
  unfold cstz; dsimp only
  rw [and_xm hz]
  by_cases h0 : a &&& z = 0
  · rw [h0]; simp
  · by_cases h1 : a &&& z = z
    · rw [h1]; simp
    · have e0 : (a &&& z) ^^^ z ≠ 0 := by
        intro e; apply h1; have := congrArg (· ^^^ z) e; simpa using this
      have e1 : (a &&& z) ^^^ z ≠ z := by
        intro e; apply h0; have := congrArg (· ^^^ z) e; simpa using this
      rw [nat_beq_false.2 e0, nat_beq_false.2 e1, nat_beq_false.2 h0, nat_beq_false.2 h1]

theorem bop_cstz {z a b : ℕ} (d : Bool) (ha : cstz z a = true) :
    bop d a b &&& z = 0 ∨ bop d a b &&& z = z ∨ bop d a b &&& z = b &&& z := by
  rw [and_bop]
  simp only [cstz, Bool.or_eq_true, Nat.beq_eq] at ha
  have hz : z &&& z = z := Nat.and_self z
  rcases ha with h | h <;> rw [h] <;> cases d
  · left; simp [bop]
  · right; right; simp [bop]
  · right; right; simp only [bop, Bool.false_eq_true, ite_false]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and]; cases b.testBit i <;> cases z.testBit i <;> rfl
  · right; left; simp only [bop, ite_true]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_or, Nat.testBit_and]; cases b.testBit i <;> cases z.testBit i <;> rfl

theorem bop_cstz2 {z a b : ℕ} (d : Bool) (ha : cstz z a = true) (hb : cstz z b = true) :
    cstz z (bop d a b) = true := by
  rcases bop_cstz (b := b) d ha with h | h | h
  · simp [cstz, Nat.beq_eq, h]
  · simp [cstz, Nat.beq_eq, h]
  · unfold cstz; rw [h]; exact hb

theorem card_ins_le (z x : ℕ) (U : Finset ℕ) :
    ((insert x U).filter fun w => cstz z w = true).card ≤
      (U.filter fun w => cstz z w = true).card + (if cstz z x = true then 1 else 0) := by
  rw [Finset.filter_insert]
  split_ifs with h
  · exact Finset.card_insert_le _ _
  · omega

theorem card_ins_nc (z x : ℕ) (U : Finset ℕ) (h : cstz z x = false) :
    ((insert x U).filter fun w => cstz z w = true).card = (U.filter fun w => cstz z w = true).card := by
  rw [Finset.filter_insert]; simp [h]

theorem card_ins_c (z x : ℕ) (U : Finset ℕ) (h : cstz z x = true) (hx : x ∉ U) :
    ((insert x U).filter fun w => cstz z w = true).card = (U.filter fun w => cstz z w = true).card + 1 := by
  rw [Finset.filter_insert, if_pos h, Finset.card_insert_of_notMem (by simp [hx])]

theorem card_mono_ins (z x : ℕ) (U : Finset ℕ) :
    (U.filter fun w => cstz z w = true).card ≤ ((insert x U).filter fun w => cstz z w = true).card :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert x U))

theorem proj {m T z : ℕ} (hz : z &&& m = z) (hT0 : T &&& z ≠ 0) (hT1 : T &&& z ≠ z) :
    ∀ {k t : ℕ} {S : Finset ℕ}, Fr m T k t S → (∀ q < k, ¬ Rch m T q t (Cl m S)) →
      ∃ q, q + (S.filter fun w => cstz z w = true).card ≤ k ∧ Rch z (T &&& z) q t (Cl z (Im z S)) := by
  intro k t S h hmin
  refine Fr.rec' (M := fun k t S => (∀ q < k, ¬ Rch m T q t (Cl m S)) →
    ∃ q, q + (S.filter fun w => cstz z w = true).card ≤ k ∧ Rch z (T &&& z) q t (Cl z (Im z S)))
    ?_ ?_ ?_ k t S h hmin
  · intro _
    refine ⟨0, ?_, .fin (mem_ClIm.2 (Or.inl ⟨T, Finset.mem_singleton_self T, rfl⟩))⟩
    have hc : cstz z T = false := by simp [cstz, nat_beq_false, hT0, hT1]
    rw [Finset.filter_singleton, if_neg (by simp [hc])]; simp
  · intro k t U a hF ih hm
    obtain ⟨hv, hm'⟩ := fresh_neg hm hF
    have hvU : a ^^^ m ∉ U := fun h => hv (Or.inl (Finset.mem_insert_of_mem h))
    obtain ⟨q, hq, hr⟩ := ih hm'
    by_cases hca : cstz z a = true
    · have hcv : cstz z (a ^^^ m) = true := by rw [cstz_xm hz]; exact hca
      refine ⟨q, ?_, hr.mono le_rfl (by omega) ?_⟩
      · have h1 := card_ins_le z a U
        rw [if_pos hca] at h1
        rw [card_ins_c z _ U hcv hvU] at hq
        omega
      · intro x hx
        rcases mem_ClIm.1 hx with ⟨w, hw, rfl⟩ | h0 | h1
        · rcases Finset.mem_insert.1 hw with rfl | hw
          · simp only [cstz, Bool.or_eq_true, Nat.beq_eq] at hcv
            rcases hcv with e | e <;> rw [e]
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          · exact mem_ClIm.2 (Or.inl ⟨w, Finset.mem_insert_of_mem hw, rfl⟩)
        · exact Or.inr (Or.inl h0)
        · exact Or.inr (Or.inr h1)
    · simp only [Bool.not_eq_true] at hca
      refine ⟨q + 1, ?_, ?_⟩
      · rw [card_ins_nc z a U hca]
        have := card_mono_ins z (a ^^^ m) U
        omega
      · refine .neg (a &&& z) (mem_ClIm.2 (Or.inl ⟨a, Finset.mem_insert_self a U, rfl⟩)) (hr.mono le_rfl le_rfl ?_)
        intro x hx
        rcases mem_ClIm.1 hx with ⟨w, hw, rfl⟩ | h0 | h1
        · rcases Finset.mem_insert.1 hw with rfl | hw
          · exact Set.mem_insert_iff.2 (Or.inl (and_xm hz a))
          · exact Set.mem_insert_iff.2 (Or.inr (mem_ClIm.2 (Or.inl ⟨w, Finset.mem_insert_of_mem hw, rfl⟩)))
        · exact Set.mem_insert_iff.2 (Or.inr (Or.inr (Or.inl h0)))
        · exact Set.mem_insert_iff.2 (Or.inr (Or.inr (Or.inr h1)))
  · intro k t U d a b _ hF ih hm
    obtain ⟨hv, hm'⟩ := fresh_two hm hF
    have hvU : bop d a b ∉ U := fun h => hv (Or.inl (by simp [h]))
    obtain ⟨q, hq, hr⟩ := ih hm'
    have hS : ∀ w ∈ insert (bop d a b) U, w &&& z ∈ Cl z (Im z (insert a (insert b U))) ∨
        (w = bop d a b) := by
      intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact Or.inr rfl
      · exact Or.inl (mem_ClIm.2 (Or.inl ⟨w, by simp [hw], rfl⟩))
    by_cases hc : cstz z a = true ∨ cstz z b = true
    · have hvin : bop d a b &&& z ∈ Cl z (Im z (insert a (insert b U))) := by
        rcases hc with hca | hcb
        · rcases bop_cstz d hca with e | e | e <;> rw [e]
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact mem_ClIm.2 (Or.inl ⟨b, by simp, rfl⟩)
        · rw [bop_comm]
          rcases bop_cstz d hcb with e | e | e <;> rw [e]
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact mem_ClIm.2 (Or.inl ⟨a, by simp, rfl⟩)
      refine ⟨q, ?_, hr.mono le_rfl le_rfl ?_⟩
      · have h1 := card_ins_le z a (insert b U)
        have h2 := card_ins_le z b U
        by_cases hcv : cstz z (bop d a b) = true
        · rw [card_ins_c z _ U hcv hvU] at hq
          split_ifs at h1 h2 <;> omega
        · simp only [Bool.not_eq_true] at hcv
          rw [card_ins_nc z _ U hcv] at hq
          rcases hc with hca | hcb
          · by_cases hcb : cstz z b = true
            · exact absurd (bop_cstz2 d hca hcb) (by rw [hcv]; simp)
            · rw [if_pos hca] at h1; rw [if_neg hcb] at h2; omega
          · by_cases hca : cstz z a = true
            · exact absurd (bop_cstz2 d hca hcb) (by rw [hcv]; simp)
            · rw [if_neg hca] at h1; rw [if_pos hcb] at h2; omega
      · intro x hx
        rcases mem_ClIm.1 hx with ⟨w, hw, rfl⟩ | h0 | h1
        · rcases hS w hw with h | rfl
          · exact h
          · exact hvin
        · exact Or.inr (Or.inl h0)
        · exact Or.inr (Or.inr h1)
    · push Not at hc
      simp only [Bool.not_eq_true] at hc
      refine ⟨q + 1, ?_, ?_⟩
      · have e1 : ((insert a (insert b U)).filter fun w => cstz z w = true).card =
            (U.filter fun w => cstz z w = true).card := by
          rw [card_ins_nc z a _ hc.1, card_ins_nc z b _ hc.2]
        rw [e1]
        have := card_mono_ins z (bop d a b) U
        omega
      · refine .two d (a &&& z) (b &&& z) (mem_ClIm.2 (Or.inl ⟨a, by simp, rfl⟩))
          (mem_ClIm.2 (Or.inl ⟨b, by simp, rfl⟩)) (hr.mono le_rfl le_rfl ?_)
        intro x hx
        rcases mem_ClIm.1 hx with ⟨w, hw, rfl⟩ | h0 | h1
        · rcases hS w hw with h | rfl
          · exact Set.mem_insert_iff.2 (Or.inr h)
          · exact Set.mem_insert_iff.2 (Or.inl (and_bop d a b z))
        · exact Set.mem_insert_iff.2 (Or.inr (Or.inr (Or.inl h0)))
        · exact Set.mem_insert_iff.2 (Or.inr (Or.inr (Or.inr h1)))

section S
variable (m T : ℕ) (ones : List ℕ) (zers : ℕ) (R : List (ℕ × ℕ × ℕ))

def nw (v : ℕ) (l : List ℕ) : Bool :=
  !(Nat.beq v 0) && !(Nat.beq v m) && !(l.any fun x => Nat.beq x v)

def rmv (a b : ℕ) (l : List ℕ) : List ℕ := l.filter fun x => !(Nat.beq x a) && !(Nat.beq x b)

def isT (l : List ℕ) : Bool :=
  match l with
  | [x] => Nat.beq x T
  | _ => false

def klt (d a b d' a' b' : ℕ) : Bool :=
  Nat.blt a a' || (Nat.beq a a' && (Nat.blt b b' || (Nat.beq b b' && Nat.blt d d')))

def alw (pr : ℕ × ℕ × ℕ × ℕ) (d a b : ℕ) : Bool :=
  Nat.beq pr.1 0 || Nat.beq a pr.1 || Nat.beq b pr.1 || klt pr.2.1 pr.2.2.1 pr.2.2.2 d a b

def trivz (z v : ℕ) (l : List ℕ) : Bool :=
  let vz := v &&& z; Nat.beq vz 0 || Nat.beq vz z || l.any fun w => Nat.beq (w &&& z) vz

def upd (v : ℕ) (l : List ℕ) (nz : List ℕ) : List ℕ :=
  (R.zip nz).map fun e => if trivz e.1.1 v l = true then e.2 else e.2 + 2

def updN (v : ℕ) (l : List ℕ) (nz : List ℕ) : List ℕ :=
  (R.zip nz).map fun e => if trivz e.1.1 v l = true then e.2 else e.2 + 3

def czc (z : ℕ) (l : List ℕ) : ℕ := l.countP fun w => cstz z w

def bok (k t : ℕ) (l : List ℕ) (nz : List ℕ) : Bool :=
  (R.zip nz).all fun e =>
    let req := if Nat.beq t 0 && Nat.beq (e.2 % 2) 0 then e.1.2.1 else e.1.2.2
    Nat.ble (req + czc e.1.1 l) (e.2 / 2 + k)

def kN (k t a : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) :
    List (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  match t with
  | 0 => []
  | s + 1 => if (alw pr 2 a a && nw m (a ^^^ m) l) = true then
      ([(s, (a ^^^ m) :: rmv a a l, (a ^^^ m, 2, a, a), updN R (a ^^^ m) l nz),
        (s, (a ^^^ m) :: a :: rmv a a l, (a ^^^ m, 2, a, a), updN R (a ^^^ m) l nz)].filter
        fun e => Nat.ble (e.2.1.length + e.1) (k + 1))
      else []

def kB (k t a b : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) (d : Bool) :
    List (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  let d' := if d then 1 else 0
  if (alw pr d' a b && nw m (bop d a b) l) = true then
    let v := bop d a b
    let pr2 := (v, d', a, b)
    let nz2 := upd R v l nz
    let rem := rmv a b l
    ([(t, v :: rem, pr2, nz2),
      (t, v :: a :: rem, pr2, nz2),
      (t, v :: b :: rem, pr2, nz2),
      (t, v :: a :: b :: rem, pr2, nz2)].filter
      fun e => Nat.ble (e.2.1.length + e.1) (k + 1))
  else []

def kids (k t : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) :
    List (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  l.flatMap fun a => kN m R k t a l pr nz ++
    l.flatMap fun b => if Nat.blt a b then kB m R k t a b l pr nz false ++ kB m R k t a b l pr nz true else []

def chkKB (Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool)
    (k t a b : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) (d : Bool) : Bool :=
  let d' := if d then 1 else 0
  if (alw pr d' a b && nw m (bop d a b) l) = true then
    let v := bop d a b
    let pr2 := (v, d', a, b)
    let nz2 := upd R v l nz
    let rem := rmv a b l
    let s := rem.length + t
    (if Nat.ble s k then Rec t (v :: rem) pr2 nz2 else true) &&
    (if Nat.ble (s + 1) k then Rec t (v :: a :: rem) pr2 nz2 && Rec t (v :: b :: rem) pr2 nz2 else true) &&
    (if Nat.ble (s + 2) k then Rec t (v :: a :: b :: rem) pr2 nz2 else true)
  else true

def chkKN (Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool)
    (k t a : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) : Bool :=
  match t with
  | 0 => true
  | s + 1 =>
    let v := a ^^^ m
    if (alw pr 2 a a && nw m v l) = true then
      let pr2 := (v, 2, a, a)
      let nz2 := updN R v l nz
      let rem := rmv a a l
      let sz := rem.length + 1 + s
      (if Nat.ble sz (k + 1) then Rec s (v :: rem) pr2 nz2 else true) &&
      (if Nat.ble (sz + 1) (k + 1) then Rec s (v :: a :: rem) pr2 nz2 else true)
    else true

def chkKids (Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool)
    (k t : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) : Bool :=
  l.all fun a =>
    (match t with
     | 0 => true
     | _ => chkKN m R Rec k t a l pr nz) &&
    l.all fun b => if Nat.blt a b then
      chkKB m R Rec k t a b l pr nz false && chkKB m R Rec k t a b l pr nz true
    else true

def prn (_m T : ℕ) (ones : List ℕ) (zers : ℕ) (R : List (ℕ × ℕ × ℕ)) (k t : ℕ) (l : List ℕ) (nz : List ℕ) : Bool :=
  Nat.blt (k + 2) (l.length + t) || !(bok R (k + 1) t l nz) ||
    (if Nat.beq t 0 then !(covM l T zers) else !(cov1S ones zers l))

def srch1 (T : ℕ) (l : List ℕ) : Bool :=
  match l with
  | [a, b] => !(Nat.beq (a &&& b) T || Nat.beq (a ||| b) T)
  | _ => true

def srch1N (m T : ℕ) (l : List ℕ) : Bool :=
  match l with
  | [a] => !Nat.beq (a ^^^ m) T
  | _ => true

def chk2p (T a b c : ℕ) : Bool :=
  let u := a &&& b
  let v := a ||| b
  Nat.beq u T || Nat.beq v T || Nat.beq (u &&& c) T || Nat.beq (u ||| c) T ||
    Nat.beq (v &&& c) T || Nat.beq (v ||| c) T

def srch2 (T : ℕ) (l : List ℕ) : Bool :=
  match l with
  | [a, b, c] => !(chk2p T a b c || chk2p T a c b || chk2p T b c a)
  | [a, b] => !(Nat.beq (a &&& b) T || Nat.beq (a ||| b) T)
  | [a] => !Nat.beq a T
  | _ => true

def srch (k : ℕ) : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool)
    (fun t l _ _ => !(Nat.beq t 0 && isT T l))
    (fun k Rec t l pr nz =>
      if Nat.beq k 0 && Nat.beq t 0 then srch1 T l
      else if Nat.beq k 0 && Nat.beq t 1 then srch1N m T l
      else if Nat.beq k 1 && Nat.beq t 0 then srch2 T l
      else prn m T ones zers R k t l nz || chkKids m R Rec k t l pr nz) k

def sJ (j : ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) : Bool :=
  srch m T ones zers R j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2

def ex1 (j : ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  match j with
  | (0, t, l, pr, nz) => [(0, t, l, pr, nz)]
  | (k + 1, t, l, pr, nz) =>
    if k = 0 ∧ t = 0 then [(1, 0, l, pr, nz)]
    else if k = 0 ∧ t = 1 then [(1, 1, l, pr, nz)]
    else if k = 1 ∧ t = 0 then [(2, 0, l, pr, nz)]
    else if prn m T ones zers R k t l nz = true then []
    else (kids m R k t l pr nz).map fun e => (k, e.1, e.2.1, e.2.2.1, e.2.2.2)

def exN : ℕ → List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) →
    List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)
  | 0, J => J
  | d + 1, J => exN d (J.flatMap (ex1 m T ones zers R))

end S

def chkBok1 : List (ℕ × ℕ × ℕ) → List ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | (z, l0, l1) :: _, n :: _, 0, k, t, l =>
    let req := if Nat.beq t 0 && Nat.beq (n % 2) 0 then l0 else l1
    Nat.blt (n / 2 + k) (req + czc z l)
  | _ :: rs, _ :: ns, i + 1, k, t, l => chkBok1 rs ns i k t l
  | _, _, _, _, _, _ => false

def chkMvBok1 : List (ℕ × ℕ × ℕ) → List ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool → Bool
  | (z, l0, l1) :: _, n :: _, 0, k, t, v, l, vrem, isNot =>
    let n2 := if trivz z v l then n else if isNot then n + 3 else n + 2
    let req := if Nat.beq t 0 && Nat.beq (n2 % 2) 0 then l0 else l1
    Nat.blt (n2 / 2 + k) (req + czc z vrem)
  | _ :: rs, _ :: ns, i + 1, k, t, v, l, vrem, isNot => chkMvBok1 rs ns i k t v l vrem isNot
  | _, _, _, _, _, _, _, _, _ => false

def chkCov1 (T zers code : ℕ) (l : List ℕ) : Bool :=
  let mp := 2 ^ (code / 64)
  let mq := 2 ^ (code % 64)
  !(Nat.beq (T &&& mp) 0) && !(Nat.beq (zers &&& mq) 0) &&
    l.all fun w => Nat.beq (w &&& mp) 0 || !(Nat.beq (w &&& mq) 0)

def chkList (f : ℕ → List ℕ → Option (List ℕ)) : List ℕ → List ℕ → Option (List ℕ)
  | [], tr => some tr
  | x :: xs, tr =>
    match f x tr with
    | none => none
    | some tr1 => chkList f xs tr1

def chkKBT (m : ℕ) (R : List (ℕ × ℕ × ℕ))
    (Rec : List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → List ℕ → Option (List ℕ))
    (k a b : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) (d : Bool) (tr : List ℕ) : Option (List ℕ) :=
  let d' := if d then 1 else 0
  if alw pr d' a b && nw m (bop d a b) l then
    let v := bop d a b
    let rem := rmv a b l
    let vrem := v :: rem
    match tr with
    | [] => none
    | tag :: tr1 =>
      if Nat.beq tag 0 then
        let pr2 := (v, d', a, b)
        let nz2 := upd R v l nz
        let s := rem.length
        match (if Nat.ble s k then Rec vrem pr2 nz2 tr1 else some tr1) with
        | none => none
        | some tr2 =>
          match (if Nat.ble (s + 1) k then Rec (v :: a :: rem) pr2 nz2 tr2 else some tr2) with
          | none => none
          | some tr3 =>
            match (if Nat.ble (s + 1) k then Rec (v :: b :: rem) pr2 nz2 tr3 else some tr3) with
            | none => none
            | some tr4 =>
              if Nat.ble (s + 2) k then Rec (v :: a :: b :: rem) pr2 nz2 tr4 else some tr4
      else
        if Nat.ble 3 k && chkMvBok1 R nz (tag - 1) k 0 v l vrem false then some tr1 else none
  else some tr

def chkKidsT (m : ℕ) (R : List (ℕ × ℕ × ℕ))
    (Rec : List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → List ℕ → Option (List ℕ))
    (k : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) (tr : List ℕ) : Option (List ℕ) :=
  chkList (fun a trA =>
    chkList (fun b trB =>
      if Nat.blt a b then
        match chkKBT m R Rec k a b l pr nz false trB with
        | none => none
        | some tr1 => chkKBT m R Rec k a b l pr nz true tr1
      else some trB) l trA) l tr

def chkT (m T zers : ℕ) (R : List (ℕ × ℕ × ℕ)) (k : ℕ) :
    List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → List ℕ → Option (List ℕ) :=
  Nat.rec (motive := fun _ => List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → List ℕ → Option (List ℕ))
    (fun l _ _ tr => if !(isT T l) then some tr else none)
    (fun k Rec l pr nz tr =>
      if Nat.beq k 0 then (if srch1 T l then some tr else none)
      else if Nat.beq k 1 then (if srch2 T l then some tr else none)
      else if Nat.blt (k + 2) l.length then some tr
      else match tr with
        | [] => none
        | tag :: tr1 =>
          if Nat.beq tag 0 then chkKidsT m R Rec k l pr nz tr1
          else if Nat.blt tag 64 then (if chkBok1 R nz (tag - 1) (k + 1) 0 l then some tr1 else none)
          else (if chkCov1 T zers (tag - 64) l then some tr1 else none)) k

def unp5 : List ℕ → List ℕ
  | [] => []
  | w :: ws =>
    (w % 4160) :: ((w / 4160) % 4160) :: ((w / 17305600) % 4160) :: ((w / 71991296000) % 4160) :: (w / 299483791360000) :: unp5 ws

def chkJobsT (m T zers : ℕ) (R : List (ℕ × ℕ × ℕ)) :
    List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) → List ℕ → Bool
  | [], _ => true
  | (k, _, l, pr, nz) :: js, tr =>
    match chkT m T zers R k l pr nz tr with
    | none => false
    | some tr1 => chkJobsT m T zers R js tr1

def chkKNT (m : ℕ) (R : List (ℕ × ℕ × ℕ))
    (Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → List ℕ → Option (List ℕ))
    (mv : Bool) (k t a : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) (tr : List ℕ) : Option (List ℕ) :=
  match t with
  | 0 => some tr
  | s + 1 =>
    let v := a ^^^ m
    if alw pr 2 a a && nw m v l then
      let rem := rmv a a l
      let vrem := v :: rem
      let pr2 := (v, 2, a, a)
      let sz := rem.length + 1 + s
      if mv && Nat.ble 3 k then
        match tr with
        | [] => none
        | tag :: tr1 =>
          if Nat.beq tag 0 then
            let nz2 := updN R v l nz
            match (if Nat.ble sz (k + 1) then Rec s vrem pr2 nz2 tr1 else some tr1) with
            | none => none
            | some tr2 =>
              if Nat.ble (sz + 1) (k + 1) then Rec s (v :: a :: rem) pr2 nz2 tr2 else some tr2
          else
            if chkMvBok1 R nz (tag - 1) k s v l vrem true then some tr1 else none
      else
        let nz2 := updN R v l nz
        match (if Nat.ble sz (k + 1) then Rec s vrem pr2 nz2 tr else some tr) with
        | none => none
        | some tr2 =>
          if Nat.ble (sz + 1) (k + 1) then Rec s (v :: a :: rem) pr2 nz2 tr2 else some tr2
    else some tr

def chkKBT_N (m : ℕ) (R : List (ℕ × ℕ × ℕ))
    (Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → List ℕ → Option (List ℕ))
    (mv : Bool) (k t a b : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) (d : Bool) (tr : List ℕ) : Option (List ℕ) :=
  let d' := if d then 1 else 0
  if alw pr d' a b && nw m (bop d a b) l then
    let v := bop d a b
    let rem := rmv a b l
    let vrem := v :: rem
    let pr2 := (v, d', a, b)
    let s := rem.length + t
    if mv && Nat.ble 3 k then
      match tr with
      | [] => none
      | tag :: tr1 =>
        if Nat.beq tag 0 then
          let nz2 := upd R v l nz
          match (if Nat.ble s k then Rec t vrem pr2 nz2 tr1 else some tr1) with
          | none => none
          | some tr2 =>
            match (if Nat.ble (s + 1) k then Rec t (v :: a :: rem) pr2 nz2 tr2 else some tr2) with
            | none => none
            | some tr3 =>
              match (if Nat.ble (s + 1) k then Rec t (v :: b :: rem) pr2 nz2 tr3 else some tr3) with
              | none => none
              | some tr4 =>
                if Nat.ble (s + 2) k then Rec t (v :: a :: b :: rem) pr2 nz2 tr4 else some tr4
        else
          if chkMvBok1 R nz (tag - 1) k t v l vrem false then some tr1 else none
    else
      let nz2 := upd R v l nz
      match (if Nat.ble s k then Rec t vrem pr2 nz2 tr else some tr) with
      | none => none
      | some tr2 =>
        match (if Nat.ble (s + 1) k then Rec t (v :: a :: rem) pr2 nz2 tr2 else some tr2) with
        | none => none
        | some tr3 =>
          match (if Nat.ble (s + 1) k then Rec t (v :: b :: rem) pr2 nz2 tr3 else some tr3) with
          | none => none
          | some tr4 =>
            if Nat.ble (s + 2) k then Rec t (v :: a :: b :: rem) pr2 nz2 tr4 else some tr4
  else some tr

def chkKidsTN (m : ℕ) (R : List (ℕ × ℕ × ℕ))
    (Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → List ℕ → Option (List ℕ))
    (mv : Bool) (k t : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) (tr : List ℕ) : Option (List ℕ) :=
  chkList (fun a trA =>
    let rN := match t with
      | 0 => some trA
      | _ => chkKNT m R Rec mv k t a l pr nz trA
    match rN with
    | none => none
    | some trN =>
      chkList (fun b trB =>
        if Nat.blt a b then
          match chkKBT_N m R Rec mv k t a b l pr nz false trB with
          | none => none
          | some tr1 => chkKBT_N m R Rec mv k t a b l pr nz true tr1
        else some trB) l trN) l tr

def chkTN (m T : ℕ) (ones : List ℕ) (zers : ℕ) (R : List (ℕ × ℕ × ℕ)) (mv : Bool) (k : ℕ) :
    ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → List ℕ → Option (List ℕ) :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → List ℕ → Option (List ℕ))
    (fun t l _ _ tr => if !(Nat.beq t 0 && isT T l) then some tr else none)
    (fun k Rec t l pr nz tr =>
      if Nat.beq k 0 && Nat.beq t 0 then (if srch1 T l then some tr else none)
      else if Nat.beq k 0 && Nat.beq t 1 then (if srch1N m T l then some tr else none)
      else if Nat.beq k 1 && Nat.beq t 0 then (if srch2 T l then some tr else none)
      else if Nat.blt (k + 2) (l.length + t) then some tr
      else match tr with
        | [] => none
        | tag :: tr1 =>
          if Nat.beq tag 0 then chkKidsTN m R Rec mv k t l pr nz tr1
          else if Nat.blt tag 64 then (if chkBok1 R nz (tag - 1) (k + 1) t l then some tr1 else none)
          else (if (if Nat.beq t 0 then chkCov1 T zers (tag - 64) l else !(cov1S ones zers l)) then some tr1 else none)) k

def unp9 : List ℕ → List ℕ
  | [] => []
  | w :: ws =>
    (w % 96) :: ((w / 96) % 96) :: ((w / 9216) % 96) :: ((w / 884736) % 96) ::
    ((w / 84934656) % 96) :: ((w / 8153726976) % 96) :: ((w / 782757789696) % 96) ::
    ((w / 75144747810816) % 96) :: (w / 7213895789838336) :: unp9 ws

def rep0 : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | n + 1, acc => 0 :: rep0 n acc

def decRGo : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | 0, _, s :: rest =>
    if Nat.blt s 48 then s :: decRGo 0 0 rest
    else if Nat.blt s 73 then (64 + (s - 48)) :: decRGo 0 0 rest
    else if Nat.blt s 94 then rep0 (s - 71) (decRGo 0 0 rest)
    else if Nat.beq s 94 then decRGo 1 0 rest
    else decRGo 3 0 rest
  | 1, _, p :: rest => decRGo 2 p rest
  | 2, p, q :: rest => (64 + p * 64 + q) :: decRGo 0 0 rest
  | _, _, x :: rest => x :: decRGo 0 0 rest

def decR (l : List ℕ) : List ℕ := decRGo 0 0 l

def chkJobsTN (m T : ℕ) (ones : List ℕ) (zers : ℕ) (R : List (ℕ × ℕ × ℕ)) (mv : Bool) :
    List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) → List ℕ → Bool
  | [], _ => true
  | (k, t, l, pr, nz) :: js, tr =>
    match chkTN m T ones zers R mv k t l pr nz tr with
    | none => false
    | some tr1 => chkJobsTN m T ones zers R mv js tr1

theorem ite_true_eq (p : Prop) [Decidable p] (y : Bool) :
    (if p then y else true) = (!decide p || y) := by
  by_cases hp : p <;> simp [hp]

theorem or_and_eq (b x y : Bool) : (b || (x && y)) = ((b || x) && (b || y)) := by
  cases b <;> cases x <;> cases y <;> rfl

theorem nat_ble_eq_decide (u v : ℕ) : Nat.ble u v = decide (u ≤ v) :=
  Bool.eq_iff_iff.2 (by simp [Nat.ble_eq])

theorem chkKB_eq (m : ℕ) (R : List (ℕ × ℕ × ℕ)) (Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool)
    (k t a b : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) (d : Bool) :
    chkKB m R Rec k t a b l pr nz d = (kB m R k t a b l pr nz d).all fun e => Rec e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  by_cases h : (alw pr (if d then 1 else 0) a b && nw m (bop d a b) l) = true
  · simp only [chkKB, kB, h, ite_true, List.all_filter, List.all_cons, List.all_nil,
      List.length_cons, Bool.and_true]
    have h1 : Nat.ble ((rmv a b l).length + 1 + t) (k + 1) = decide ((rmv a b l).length + t ≤ k) := by
      rw [nat_ble_eq_decide]; exact decide_eq_decide.2 (by omega)
    have h2 : Nat.ble ((rmv a b l).length + 1 + 1 + t) (k + 1) = decide ((rmv a b l).length + t + 1 ≤ k) := by
      rw [nat_ble_eq_decide]; exact decide_eq_decide.2 (by omega)
    have h3 : Nat.ble ((rmv a b l).length + 1 + 1 + 1 + t) (k + 1) = decide ((rmv a b l).length + t + 2 ≤ k) := by
      rw [nat_ble_eq_decide]; exact decide_eq_decide.2 (by omega)
    have b1 : Nat.ble ((rmv a b l).length + t) k = decide ((rmv a b l).length + t ≤ k) :=
      nat_ble_eq_decide _ _
    have b2 : Nat.ble ((rmv a b l).length + t + 1) k = decide ((rmv a b l).length + t + 1 ≤ k) :=
      nat_ble_eq_decide _ _
    have b3 : Nat.ble ((rmv a b l).length + t + 2) k = decide ((rmv a b l).length + t + 2 ≤ k) :=
      nat_ble_eq_decide _ _
    simp only [h1, h2, h3, b1, b2, b3, ite_true_eq, or_and_eq, Bool.and_assoc, decide_eq_true_eq]
  · simp [chkKB, kB, h]

theorem chkKN_eq (m : ℕ) (R : List (ℕ × ℕ × ℕ)) (Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool)
    (k t a : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) :
    chkKN m R Rec k t a l pr nz = (kN m R k t a l pr nz).all fun e => Rec e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  cases t with
  | zero => simp [chkKN, kN]
  | succ s =>
    by_cases h : (alw pr 2 a a && nw m (a ^^^ m) l) = true
    · simp only [chkKN, kN, h, ite_true, List.all_filter, List.all_cons, List.all_nil,
        List.length_cons, Bool.and_true]
      have h1 : Nat.ble ((rmv a a l).length + 1 + 1 + s) (k + 1) =
          decide ((rmv a a l).length + 1 + s + 1 ≤ k + 1) := by
        rw [nat_ble_eq_decide]; exact decide_eq_decide.2 (by omega)
      have b0 : Nat.ble ((rmv a a l).length + 1 + s) (k + 1) =
          decide ((rmv a a l).length + 1 + s ≤ k + 1) :=
        nat_ble_eq_decide _ _
      have b1 : Nat.ble ((rmv a a l).length + 1 + s + 1) (k + 1) =
          decide ((rmv a a l).length + 1 + s + 1 ≤ k + 1) :=
        nat_ble_eq_decide _ _
      simp only [h1, b0, b1, ite_true_eq, or_and_eq, Bool.and_assoc, decide_eq_true_eq]
    · simp [chkKN, kN, h]

theorem chkKids_eq (m : ℕ) (R : List (ℕ × ℕ × ℕ)) (Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool)
    (k t : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) :
    chkKids m R Rec k t l pr nz = (kids m R k t l pr nz).all fun e => Rec e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  simp only [chkKids, kids, List.all_flatMap, List.all_append]
  congr 1; funext a
  congr 1
  · cases t <;> simp [kN, chkKN_eq]
  · congr 1; funext b
    by_cases h : Nat.blt a b = true <;> simp [h, List.all_append, chkKB_eq]

def subs : List ℕ → List (List ℕ)
  | [] => [[]]
  | a :: l => (subs l).flatMap fun x => [x, a :: x]

def reqOf (ones : List ℕ) (zers m : ℕ) (b : List ℕ) : List ℕ :=
  b.filter fun w => !(covS ones zers m (b.filter fun x => !decide (x = w)))

def optOf (ones : List ℕ) (zers m : ℕ) (b : List ℕ) : List ℕ :=
  b.filter fun w => !decide (w = 0) && !decide (w = m) && covS ones zers m (b.filter fun x => !decide (x = w))

def jobs0R (ones : List ℕ) (zers m : ℕ) (R : List (ℕ × ℕ × ℕ)) (b : List ℕ) (L : ℕ) :
    List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (subs (optOf ones zers m b)).flatMap fun o => (List.range L).map fun k =>
    (k, 0, reqOf ones zers m b ++ o, ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), R.map fun _ => 0)

def bnc (m : ℕ) (b : List ℕ) : List ℕ :=
  b.filter fun w => !decide (w = 0) && !decide (w = m)

def bok0 (R : List (ℕ × ℕ × ℕ)) (L : ℕ) (acc : List ℕ) : Bool :=
  R.any fun r => Nat.ble L (r.2.2 + czc r.1 acc)

def subsCGo (ones : List ℕ) (zers : ℕ) (R : List (ℕ × ℕ × ℕ)) (L cap : ℕ) :
    List ℕ → List ℕ → List (List ℕ)
  | acc, [] => if Nat.ble acc.length cap && !bok0 R L acc then [acc] else []
  | acc, a :: r =>
    if Nat.blt cap acc.length || bok0 R L acc then []
    else
      subsCGo ones zers R L cap (acc ++ [a]) r ++
        (if cov1S ones zers (acc ++ r) then subsCGo ones zers R L cap acc r else [])

def subsC (ones : List ℕ) (zers : ℕ) (R : List (ℕ × ℕ × ℕ)) (L cap : ℕ) (xs : List ℕ) : List (List ℕ) :=
  if cov1S ones zers xs then subsCGo ones zers R L cap [] xs else []

def jobs0N (ones : List ℕ) (zers m : ℕ) (R : List (ℕ × ℕ × ℕ)) (b : List ℕ) (L : ℕ) :
    List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (subsC ones zers R L L (bnc m b)).flatMap fun l =>
    (List.range L).flatMap fun k =>
      ([0, 1].filter fun t => Nat.ble (l.length + t) (k + 1) && Nat.ble t k &&
          (if Nat.beq t 0 then covS ones zers m l else true)).map fun t =>
        (k, t, l, ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), R.map fun _ => 0)

def jobs0N1 (ones : List ℕ) (zers m : ℕ) (R : List (ℕ × ℕ × ℕ)) (b : List ℕ) (L : ℕ) :
    List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (subsC ones zers R L (L - 1) (bnc m b)).flatMap fun l =>
    (List.range L).flatMap fun k =>
      if Nat.blt 0 k && Nat.ble l.length k then
        [(k, 1, l, ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), R.map fun _ => 0)]
      else []

theorem filter_subs (p : ℕ → Bool) : ∀ l : List ℕ, l.filter p ∈ subs l
  | [] => by simp [subs]
  | a :: l => by
    have ih := filter_subs p l
    simp only [subs, List.mem_flatMap]
    refine ⟨l.filter p, ih, ?_⟩
    by_cases h : p a = true
    · simp [List.filter_cons, h]
    · simp [List.filter_cons, h]

theorem mem_of_mem_subsCGo {ones : List ℕ} {zers : ℕ} {R : List (ℕ × ℕ × ℕ)} {L cap : ℕ} :
    ∀ {rem acc l : List ℕ}, l ∈ subsCGo ones zers R L cap acc rem → ∀ x ∈ l, x ∈ acc ∨ x ∈ rem
  | [], acc, l, hl, x, hx => by
    simp only [subsCGo] at hl
    by_cases hc : (Nat.ble acc.length cap && !bok0 R L acc) = true
    · simp only [hc, ite_true, List.mem_singleton] at hl
      subst hl; exact Or.inl hx
    · simp only [hc, Bool.false_eq_true, ite_false] at hl
      simp at hl
  | a :: r, acc, l, hl, x, hx => by
    simp only [subsCGo] at hl
    by_cases hc : (Nat.blt cap acc.length || bok0 R L acc) = true
    · simp only [hc, ite_true] at hl
      simp at hl
    · simp only [hc, Bool.false_eq_true, ite_false, List.mem_append] at hl
      rcases hl with hl1 | hl2
      · rcases mem_of_mem_subsCGo hl1 x hx with hx1 | hx2
        · rcases List.mem_append.1 hx1 with hx1a | hx1b
          · exact Or.inl hx1a
          · simp only [List.mem_singleton] at hx1b; subst hx1b; exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem _ hx2)
      · by_cases hc2 : cov1S ones zers (acc ++ r) = true
        · simp only [hc2, ite_true] at hl2
          rcases mem_of_mem_subsCGo hl2 x hx with hx1 | hx2
          · exact Or.inl hx1
          · exact Or.inr (List.mem_cons_of_mem _ hx2)
        · simp only [hc2, Bool.false_eq_true, ite_false] at hl2
          simp at hl2

theorem mem_of_mem_subsC {ones : List ℕ} {zers : ℕ} {R : List (ℕ × ℕ × ℕ)} {L cap : ℕ}
    {xs l : List ℕ} (hl : l ∈ subsC ones zers R L cap xs) {x : ℕ} (hx : x ∈ l) : x ∈ xs := by
  simp only [subsC] at hl
  split_ifs at hl with hcov
  · rcases mem_of_mem_subsCGo hl x hx with h0 | h1
    · simp at h0
    · exact h1
  · simp at hl

theorem czc_append (z : ℕ) (a b : List ℕ) : czc z (a ++ b) = czc z a + czc z b := by
  simp only [czc, List.countP_append]

theorem bok0_mono {R : List (ℕ × ℕ × ℕ)} {L : ℕ} {a b : List ℕ}
    (ha : bok0 R L a = true) : bok0 R L (a ++ b) = true := by
  simp only [bok0, List.any_eq_true, Nat.ble_eq, czc_append] at ha ⊢
  rcases ha with ⟨r, hr, hle⟩
  exact ⟨r, hr, by omega⟩

theorem mem_subsCGo (ones : List ℕ) (zers : ℕ) (R : List (ℕ × ℕ × ℕ)) (L cap : ℕ) :
    ∀ (rem acc : List ℕ) (p : ℕ → Bool),
      (acc ++ rem.filter p).length ≤ cap →
      cov1S ones zers (acc ++ rem.filter p) = true →
      bok0 R L (acc ++ rem.filter p) = false →
      acc ++ rem.filter p ∈ subsCGo ones zers R L cap acc rem
  | [], acc, p, hlen, _, hbok => by
    simp only [List.filter_nil, List.append_nil, subsCGo] at hlen hbok ⊢
    simp [Nat.ble_eq, hlen, hbok]
  | a :: r, acc, p, hlen, hcov, hbok => by
    have hacc_len : acc.length ≤ cap := by
      simp only [List.length_append] at hlen
      omega
    have hblt : Nat.blt cap acc.length = false := by
      rw [← Bool.not_eq_true, Nat.blt_eq]; omega
    have hbok_acc : bok0 R L acc = false := by
      by_cases hb : bok0 R L acc = true
      · have hm := bok0_mono (b := (a :: r).filter p) hb
        rw [hm] at hbok
        exact Bool.noConfusion hbok
      · exact Bool.eq_false_iff.2 hb
    simp only [subsCGo, hblt, hbok_acc, Bool.false_or, Bool.false_eq_true, ite_false]
    by_cases hpa : p a = true
    · rw [List.mem_append]; left
      have heq : acc ++ (a :: r).filter p = (acc ++ [a]) ++ r.filter p := by
        simp [List.filter_cons, hpa, List.append_assoc]
      rw [heq] at hlen hcov hbok ⊢
      exact mem_subsCGo ones zers R L cap r (acc ++ [a]) p hlen hcov hbok
    · rw [List.mem_append]; right
      have hpf : p a = false := Bool.eq_false_iff.2 hpa
      have heq : acc ++ (a :: r).filter p = acc ++ r.filter p := by
        simp [List.filter_cons, hpf]
      rw [heq] at hlen hcov hbok ⊢
      have hcov_sub : cov1S ones zers (acc ++ r) = true := by
        refine cov1S_mono ?_ hcov
        intro w hw
        rcases List.mem_append.1 hw with hw1 | hw2
        · exact List.mem_append_left _ hw1
        · exact List.mem_append_right _ (List.mem_filter.1 hw2).1
      simp only [hcov_sub, ite_true]
      exact mem_subsCGo ones zers R L cap r acc p hlen hcov hbok

theorem mem_subsC (ones : List ℕ) (zers : ℕ) (R : List (ℕ × ℕ × ℕ)) (L cap : ℕ)
    (xs : List ℕ) (p : ℕ → Bool)
    (hlen : (xs.filter p).length ≤ cap)
    (hcov : cov1S ones zers (xs.filter p) = true)
    (hbok : bok0 R L (xs.filter p) = false) :
    xs.filter p ∈ subsC ones zers R L cap xs := by
  have hxs : cov1S ones zers xs = true := cov1S_mono (fun _ hx => (List.mem_filter.1 hx).1) hcov
  simpa [subsC, hxs] using mem_subsCGo ones zers R L cap xs [] p (by simpa using hlen) (by simpa using hcov) (by simpa using hbok)

def skipJ (m T : ℕ) (ones : List ℕ) (zers : ℕ) (R : List (ℕ × ℕ × ℕ))
    (j : ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) : Bool :=
  match j.1 with
  | 0 => true
  | k + 1 =>
    if Nat.beq k 0 && Nat.beq j.2.1 0 then srch1 T j.2.2.1
    else if Nat.beq k 0 && Nat.beq j.2.1 1 then srch1N m T j.2.2.1
    else if Nat.beq k 1 && Nat.beq j.2.1 0 then srch2 T j.2.2.1
    else prn m T ones zers R k j.2.1 j.2.2.1 j.2.2.2.2

theorem mem_of_mem_subs {a : ℕ} : ∀ {b l : List ℕ}, l ∈ subs b → a ∈ l → a ∈ b
  | [], l, hl, ha => by simp [subs] at hl; subst hl; simp at ha
  | x :: b, l, hl, ha => by
    simp only [subs, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with ⟨y, hy, rfl | rfl⟩
    · exact List.mem_cons_of_mem x (mem_of_mem_subs hy ha)
    · rcases List.mem_cons.1 ha with rfl | ha'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem x (mem_of_mem_subs hy ha')

theorem sJ_of_skip {m T : ℕ} {ones : List ℕ} {zers : ℕ} {R : List (ℕ × ℕ × ℕ)}
    {j : ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ}
    (hT : T ∉ j.2.2.1) (hs : skipJ m T ones zers R j = true) : sJ m T ones zers R j = true := by
  rcases j with ⟨k, t, l, pr, nz⟩
  cases k with
  | zero =>
    change !(Nat.beq t 0 && isT T l) = true
    cases l with
    | nil => simp [isT]
    | cons x xs =>
      cases xs with
      | nil =>
        have hnx : x ≠ T := fun h => hT (h ▸ List.mem_cons_self ..)
        simp [isT, Nat.beq_eq, hnx]
      | cons y ys => simp [isT]
  | succ k =>
    simp only [skipJ] at hs
    simp only [sJ, srch]
    split_ifs at hs ⊢
    · exact hs
    · exact hs
    · exact hs
    · simp [hs]

theorem chk_of_liveR {m T zers L : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ × ℕ)} {b : List ℕ}
    {J1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)}
    (hTb : T ∉ b)
    (hfilt : (jobs0R ones zers m R b L).filter (fun j => !(skipJ m T ones zers R j)) = J1)
    (hJ1 : J1.all (sJ m T ones zers R) = true) :
    (jobs0R ones zers m R b L).all (sJ m T ones zers R) = true := by
  rw [List.all_eq_true]
  intro j hj
  by_cases hs : skipJ m T ones zers R j = true
  · simp only [jobs0R, List.mem_flatMap, List.mem_map] at hj
    rcases hj with ⟨o, ho, k, _, rfl⟩
    refine sJ_of_skip (fun h => hTb ?_) hs
    rcases List.mem_append.1 h with hreq | hop
    · exact (List.mem_filter.1 hreq).1
    · exact (List.mem_filter.1 (mem_of_mem_subs ho hop)).1
  · have hmem : j ∈ J1 := by
      rw [← hfilt, List.mem_filter]
      exact ⟨hj, by simp [hs]⟩
    exact List.all_eq_true.1 hJ1 j hmem

theorem chk_of_liveN {m T zers L : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ × ℕ)} {b : List ℕ}
    {J1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)}
    (hTb : T ∉ b)
    (hfilt : (jobs0N ones zers m R b L).filter (fun j => !(skipJ m T ones zers R j)) = J1)
    (hJ1 : J1.all (sJ m T ones zers R) = true) :
    (jobs0N ones zers m R b L).all (sJ m T ones zers R) = true := by
  rw [List.all_eq_true]
  intro j hj
  by_cases hs : skipJ m T ones zers R j = true
  · simp only [jobs0N, List.mem_flatMap, List.mem_map, List.mem_filter] at hj
    rcases hj with ⟨l, hl', k, _, t, _, rfl⟩
    refine sJ_of_skip (fun h => hTb ?_) hs
    exact (List.mem_filter.1 (mem_of_mem_subsC hl' h)).1
  · have hmem : j ∈ J1 := by
      rw [← hfilt, List.mem_filter]
      exact ⟨hj, by simp [hs]⟩
    exact List.all_eq_true.1 hJ1 j hmem

theorem chk_of_liveN1 {m T zers L : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ × ℕ)} {b : List ℕ}
    {J1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)}
    (hTb : T ∉ b)
    (hfilt : (jobs0N1 ones zers m R b L).filter (fun j => !(skipJ m T ones zers R j)) = J1)
    (hJ1 : J1.all (sJ m T ones zers R) = true) :
    (jobs0N1 ones zers m R b L).all (sJ m T ones zers R) = true := by
  rw [List.all_eq_true]
  intro j hj
  by_cases hs : skipJ m T ones zers R j = true
  · simp only [jobs0N1, List.mem_flatMap] at hj
    rcases hj with ⟨l, hl', k, _, hif⟩
    split_ifs at hif with hcond
    · simp only [List.mem_singleton] at hif
      subst hif
      refine sJ_of_skip (fun h => hTb ?_) hs
      exact (List.mem_filter.1 (mem_of_mem_subsC hl' h)).1
    · simp at hif
  · have hmem : j ∈ J1 := by
      rw [← hfilt, List.mem_filter]
      exact ⟨hj, by simp [hs]⟩
    exact List.all_eq_true.1 hJ1 j hmem

theorem and_beq_false (a b c d : ℕ) (h : ¬(a = b ∧ c = d)) :
    (Nat.beq a b && Nat.beq c d) = false := by
  rw [Bool.and_eq_false_iff]
  by_cases hab : a = b
  · exact Or.inr (nat_beq_false.2 fun hcd => h ⟨hab, hcd⟩)
  · exact Or.inl (nat_beq_false.2 hab)

theorem exN_ok {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ × ℕ)} :
    ∀ (d : ℕ) (J : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)),
    (exN m T ones zers R d J).all (sJ m T ones zers R) = true → J.all (sJ m T ones zers R) = true := by
  intro d
  induction d with
  | zero => intro J h; exact h
  | succ d ih =>
    intro J h
    have h1 := ih _ h
    rw [List.all_eq_true] at h1 ⊢
    intro j hj
    have h2 : (ex1 m T ones zers R j).all (sJ m T ones zers R) = true := by
      rw [List.all_eq_true]
      intro e he
      exact h1 e (List.mem_flatMap.2 ⟨j, hj, he⟩)
    rcases j with ⟨k, t, l, pr, nz⟩
    cases k with
    | zero => simpa [ex1, sJ] using h2
    | succ k =>
      simp only [ex1] at h2
      split_ifs at h2 with h0 h1' h2' hp
      · obtain ⟨rfl, rfl⟩ := h0; simpa [sJ] using h2
      · obtain ⟨rfl, rfl⟩ := h1'; simpa [sJ] using h2
      · obtain ⟨rfl, rfl⟩ := h2'; simpa [sJ] using h2
      · have hb0 : (Nat.beq k 0 && Nat.beq t 0) = false := and_beq_false _ _ _ _ h0
        have hb1 : (Nat.beq k 0 && Nat.beq t 1) = false := and_beq_false _ _ _ _ h1'
        have hb2 : (Nat.beq k 1 && Nat.beq t 0) = false := and_beq_false _ _ _ _ h2'
        simp only [sJ, srch, hb0, hb1, hb2, Bool.false_eq_true, ite_false, hp, Bool.true_or]
      · have hb0 : (Nat.beq k 0 && Nat.beq t 0) = false := and_beq_false _ _ _ _ h0
        have hb1 : (Nat.beq k 0 && Nat.beq t 1) = false := and_beq_false _ _ _ _ h1'
        have hb2 : (Nat.beq k 1 && Nat.beq t 0) = false := and_beq_false _ _ _ _ h2'
        have hsr : srch m T ones zers R (k + 1) t l pr nz =
            (prn m T ones zers R k t l nz ||
              (kids m R k t l pr nz).all fun e => srch m T ones zers R k e.1 e.2.1 e.2.2.1 e.2.2.2) := by
          change (if Nat.beq k 0 && Nat.beq t 0 then srch1 T l
              else if Nat.beq k 0 && Nat.beq t 1 then srch1N m T l
              else if Nat.beq k 1 && Nat.beq t 0 then srch2 T l
              else prn m T ones zers R k t l nz || chkKids m R (srch m T ones zers R k) k t l pr nz) = _
          simp only [hb0, hb1, hb2, Bool.false_eq_true, ite_false]
          rw [chkKids_eq]
        have hpf : prn m T ones zers R k t l nz = false := Bool.eq_false_iff.2 hp
        rw [sJ, hsr, hpf, Bool.false_or, List.all_eq_true]
        intro e he
        exact (List.all_eq_true.1 h2) _ (List.mem_map.2 ⟨e, he, rfl⟩)

theorem bok_false_of_mem {R : List (ℕ × ℕ × ℕ)} {nz : List ℕ} {k t : ℕ} {l : List ℕ}
    {e : (ℕ × ℕ × ℕ) × ℕ} (hm : e ∈ R.zip nz)
    (hlt : e.2 / 2 + k < (if Nat.beq t 0 && Nat.beq (e.2 % 2) 0 then e.1.2.1 else e.1.2.2) + czc e.1.1 l) :
    bok R k t l nz = false := by
  rw [bok, List.all_eq_false]
  refine ⟨e, hm, ?_⟩
  simp only [Nat.ble_eq, decide_eq_false_iff_not]
  omega

theorem chkBok1_mem : ∀ (R : List (ℕ × ℕ × ℕ)) (nz : List ℕ) (i k t : ℕ) (l : List ℕ),
    chkBok1 R nz i k t l = true →
    ∃ e ∈ R.zip nz, e.2 / 2 + k < (if Nat.beq t 0 && Nat.beq (e.2 % 2) 0 then e.1.2.1 else e.1.2.2) + czc e.1.1 l
  | (z, l0, l1) :: _, n :: _, 0, k, t, l, hc =>
    ⟨((z, l0, l1), n), List.mem_cons_self, by simpa [chkBok1, Nat.blt_eq] using hc⟩
  | _ :: rs, _ :: ns, i + 1, k, t, l, hc => by
    obtain ⟨e, hm, hlt⟩ := chkBok1_mem rs ns i k t l hc
    exact ⟨e, List.mem_cons_of_mem _ hm, hlt⟩
  | [], _, _, _, _, _, hc => by simp [chkBok1] at hc
  | _ :: _, [], _, _, _, _, hc => by simp [chkBok1] at hc

theorem bok_false_of_chkBok1 {R : List (ℕ × ℕ × ℕ)} {nz l : List ℕ} {i k t : ℕ}
    (_ : nz.length = R.length) (hc : chkBok1 R nz i k t l = true) : bok R k t l nz = false :=
  let ⟨_, hm, hlt⟩ := chkBok1_mem R nz i k t l hc
  bok_false_of_mem hm hlt

theorem len_upd (v : ℕ) (l : List ℕ) (R : List (ℕ × ℕ × ℕ)) (nz : List ℕ) (h : nz.length = R.length) :
    (upd R v l nz).length = R.length := by
  simp [upd, List.length_zip, h]

theorem len_updN (v : ℕ) (l : List ℕ) (R : List (ℕ × ℕ × ℕ)) (nz : List ℕ) (h : nz.length = R.length) :
    (updN R v l nz).length = R.length := by
  simp [updN, List.length_zip, h]

theorem chkMvBok1_mem : ∀ (R : List (ℕ × ℕ × ℕ)) (nz l vrem : List ℕ) (i k t v : ℕ) (isNot : Bool),
    chkMvBok1 R nz i k t v l vrem isNot = true →
    ∃ e ∈ R.zip (if isNot then updN R v l nz else upd R v l nz),
      e.2 / 2 + k < (if Nat.beq t 0 && Nat.beq (e.2 % 2) 0 then e.1.2.1 else e.1.2.2) + czc e.1.1 vrem
  | (z, l0, l1) :: _, n :: _, l, vrem, 0, k, t, v, isNot, hc => by
    cases isNot
    · simp only [Bool.false_eq_true, ite_false, upd, List.zip_cons_cons, List.map_cons]
      refine ⟨((z, l0, l1), if trivz z v l then n else n + 2), List.mem_cons_self, ?_⟩
      simpa [chkMvBok1, Nat.blt_eq] using hc
    · simp only [ite_true, updN, List.zip_cons_cons, List.map_cons]
      refine ⟨((z, l0, l1), if trivz z v l then n else n + 3), List.mem_cons_self, ?_⟩
      simpa [chkMvBok1, Nat.blt_eq] using hc
  | r :: rs, n :: ns, l, vrem, i + 1, k, t, v, isNot, hc => by
    obtain ⟨e, hm, hlt⟩ := chkMvBok1_mem rs ns l vrem i k t v isNot hc
    cases isNot
    · simp only [Bool.false_eq_true, ite_false, upd, List.zip_cons_cons, List.map_cons] at hm ⊢
      exact ⟨e, List.mem_cons_of_mem _ hm, hlt⟩
    · simp only [ite_true, updN, List.zip_cons_cons, List.map_cons] at hm ⊢
      exact ⟨e, List.mem_cons_of_mem _ hm, hlt⟩
  | [], _, _, _, _, _, _, _, _, hc => by simp [chkMvBok1] at hc
  | _ :: _, [], _, _, _, _, _, _, _, hc => by simp [chkMvBok1] at hc

theorem bok_false_of_chkMvBok1 {R : List (ℕ × ℕ × ℕ)} {nz l : List ℕ} {i k t v a b : ℕ}
    (_ : nz.length = R.length) (hc : chkMvBok1 R nz i k t v l (v :: rmv a b l) false = true) :
    bok R k t (v :: rmv a b l) (upd R v l nz) = false ∧
    bok R k t (v :: a :: rmv a b l) (upd R v l nz) = false ∧
    bok R k t (v :: b :: rmv a b l) (upd R v l nz) = false ∧
    bok R k t (v :: a :: b :: rmv a b l) (upd R v l nz) = false := by
  obtain ⟨e, hmem, hlt0⟩ := chkMvBok1_mem R nz l (v :: rmv a b l) i k t v false hc
  simp only [Bool.false_eq_true, ite_false] at hmem
  have hcz1 : czc e.1.1 (v :: rmv a b l) ≤ czc e.1.1 (v :: a :: rmv a b l) := by
    simp only [czc, List.countP_cons]; split_ifs <;> omega
  have hcz2 : czc e.1.1 (v :: rmv a b l) ≤ czc e.1.1 (v :: b :: rmv a b l) := by
    simp only [czc, List.countP_cons]; split_ifs <;> omega
  have hcz3 : czc e.1.1 (v :: rmv a b l) ≤ czc e.1.1 (v :: a :: b :: rmv a b l) := by
    simp only [czc, List.countP_cons]; split_ifs <;> omega
  exact ⟨bok_false_of_mem hmem hlt0,
    bok_false_of_mem hmem (Nat.lt_of_lt_of_le hlt0 (Nat.add_le_add_left hcz1 _)),
    bok_false_of_mem hmem (Nat.lt_of_lt_of_le hlt0 (Nat.add_le_add_left hcz2 _)),
    bok_false_of_mem hmem (Nat.lt_of_lt_of_le hlt0 (Nat.add_le_add_left hcz3 _))⟩

theorem bok_false_of_chkMvBok1N {R : List (ℕ × ℕ × ℕ)} {nz l : List ℕ} {i k t v a : ℕ}
    (_ : nz.length = R.length) (hc : chkMvBok1 R nz i k t v l (v :: rmv a a l) true = true) :
    bok R k t (v :: rmv a a l) (updN R v l nz) = false ∧
    bok R k t (v :: a :: rmv a a l) (updN R v l nz) = false := by
  obtain ⟨e, hmem, hlt0⟩ := chkMvBok1_mem R nz l (v :: rmv a a l) i k t v true hc
  simp only [ite_true] at hmem
  have hcz1 : czc e.1.1 (v :: rmv a a l) ≤ czc e.1.1 (v :: a :: rmv a a l) := by
    simp only [czc, List.countP_cons]; split_ifs <;> omega
  exact ⟨bok_false_of_mem hmem hlt0,
    bok_false_of_mem hmem (Nat.lt_of_lt_of_le hlt0 (Nat.add_le_add_left hcz1 _))⟩

theorem covM_false_of_wit : ∀ (l : List ℕ) (P Q p q : ℕ),
    P.testBit p = true → Q.testBit q = true →
    (∀ w ∈ l, w.testBit p = false ∨ w.testBit q = true) → covM l P Q = false
  | [], P, Q, p, q, hP, hQ, _ => by
    have hP0 : P ≠ 0 := by intro h; subst h; simp at hP
    have hQ0 : Q ≠ 0 := by intro h; subst h; simp at hQ
    simp [covM, nat_beq_false.2 hP0, nat_beq_false.2 hQ0]
  | w :: l, P, Q, p, q, hP, hQ, hw => by
    have hP0 : P ≠ 0 := by intro h; subst h; simp at hP
    have hQ0 : Q ≠ 0 := by intro h; subst h; simp at hQ
    simp only [covM, nat_beq_false.2 hP0, nat_beq_false.2 hQ0, Bool.or_self,
      Bool.false_eq_true, ite_false, Bool.and_eq_false_iff]
    have hw' : ∀ u ∈ l, u.testBit p = false ∨ u.testBit q = true :=
      fun u hu => hw u (List.mem_cons_of_mem w hu)
    by_cases hwp : w.testBit p = true
    · left
      have hwq : w.testBit q = true := (hw w List.mem_cons_self).resolve_left (by simp [hwp])
      exact covM_false_of_wit l (P &&& w) (Q &&& w) p q
        (by simp [Nat.testBit_and, hP, hwp]) (by simp [Nat.testBit_and, hQ, hwq]) hw'
    · right
      have hwpf : w.testBit p = false := Bool.eq_false_iff.2 hwp
      rw [Nat.and_comm P w, and_sub_eq_xor w P]
      exact covM_false_of_wit l ((w &&& P) ^^^ P) Q p q
        (by simp [Nat.testBit_xor, Nat.testBit_and, hP, hwpf]) hQ hw'

theorem and_two_pow_beq_zero (x p : ℕ) : Nat.beq (x &&& 2 ^ p) 0 = !(x.testBit p) := by
  by_cases h : x.testBit p = true
  · have hne : x &&& 2 ^ p ≠ 0 := by
      intro hz
      have hb := congrArg (fun t => t.testBit p) hz
      simp only [Nat.testBit_and, Nat.testBit_two_pow, decide_true, Bool.and_true, h,
        Nat.zero_testBit] at hb
      exact Bool.noConfusion hb
    simp [nat_beq_false.2 hne, h]
  · have hf : x.testBit p = false := Bool.eq_false_iff.2 h
    have hz : x &&& 2 ^ p = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; simp [hf]
      · simp [hi]
    simp [hz, hf]

theorem covM_false_of_chkCov1 {T zers code : ℕ} {l : List ℕ}
    (hc : chkCov1 T zers code l = true) : covM l T zers = false := by
  simp only [chkCov1, Bool.and_eq_true, and_two_pow_beq_zero, Bool.not_not,
    Bool.or_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨hTp, hzq⟩, hl⟩ := hc
  refine covM_false_of_wit l T zers (code / 64) (code % 64) hTp hzq ?_
  intro w hw
  rcases hl w hw with h1 | h2
  · left; exact Bool.eq_false_iff.2 (by simpa using h1)
  · right; exact h2

theorem chkList_ok {f : ℕ → List ℕ → Option (List ℕ)} : ∀ (xs tr tr1 : List ℕ),
    chkList f xs tr = some tr1 → ∀ x ∈ xs, ∃ t0 t1, f x t0 = some t1
  | [], _, _, _, _, hx => by simp at hx
  | a :: xs, tr, tr1, h, x, hx => by
    simp only [chkList] at h
    cases hf : f a tr with
    | none => simp [hf] at h
    | some tm =>
      simp only [hf] at h
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact ⟨tr, tm, hf⟩
      · exact chkList_ok xs tm tr1 h x hx'

theorem srch_mvBok {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ × ℕ)} {k t : ℕ}
    {l : List ℕ} {pr : ℕ × ℕ × ℕ × ℕ} {nz : List ℕ}
    (hk : 3 ≤ k) (hb : bok R k t l nz = false) :
    srch m T ones zers R k t l pr nz = true := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  have h0 : (Nat.beq r 0 && Nat.beq t 0) = false := and_beq_false _ _ _ _ (by omega)
  have h1 : (Nat.beq r 0 && Nat.beq t 1) = false := and_beq_false _ _ _ _ (by omega)
  have h2 : (Nat.beq r 1 && Nat.beq t 0) = false := and_beq_false _ _ _ _ (by omega)
  change (if Nat.beq r 0 && Nat.beq t 0 then srch1 T l
    else if Nat.beq r 0 && Nat.beq t 1 then srch1N m T l
    else if Nat.beq r 1 && Nat.beq t 0 then srch2 T l
    else prn m T ones zers R r t l nz || chkKids m R (srch m T ones zers R r) r t l pr nz) = true
  rw [h0, h1, h2]
  simp only [Bool.false_eq_true, ite_false, prn, hb, Bool.not_false, Bool.true_or, Bool.or_true]

theorem chkKB_of_chkKBT {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ × ℕ)}
    {Rec : List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → List ℕ → Option (List ℕ)}
    {k a b : ℕ} {l : List ℕ} {pr : ℕ × ℕ × ℕ × ℕ} {nz : List ℕ} {d : Bool} {tr tr' : List ℕ}
    (ih : ∀ l1 pr1 nz1 t0 t1, nz1.length = R.length →
      Rec l1 pr1 nz1 t0 = some t1 → srch m T ones zers R k 0 l1 pr1 nz1 = true)
    (hlen : nz.length = R.length)
    (ht : chkKBT m R Rec k a b l pr nz d tr = some tr') :
    chkKB m R (srch m T ones zers R k) k 0 a b l pr nz d = true := by
  unfold chkKBT at ht
  unfold chkKB
  dsimp only at ht ⊢
  by_cases hg : (alw pr (if d then 1 else 0) a b && nw m (bop d a b) l) = true
  · simp only [hg, ite_true, Nat.add_zero] at ht ⊢
    cases tr with
    | nil => simp at ht
    | cons tag tr1 =>
      dsimp only at ht
      by_cases htag : tag = 0
      · have hb : Nat.beq tag 0 = true := by rw [Nat.beq_eq]; exact htag
        simp only [hb, ite_true] at ht
        have hlen2 : (upd R (bop d a b) l nz).length = R.length := len_upd _ _ _ _ hlen
        cases h1 : (if Nat.ble (rmv a b l).length k = true then
            Rec (bop d a b :: rmv a b l) (bop d a b, if d then 1 else 0, a, b) (upd R (bop d a b) l nz) tr1
            else some tr1) with
        | none => rw [h1] at ht; simp at ht
        | some tr2 =>
          rw [h1] at ht; dsimp only at ht
          cases h2 : (if Nat.ble ((rmv a b l).length + 1) k = true then
              Rec (bop d a b :: a :: rmv a b l) (bop d a b, if d then 1 else 0, a, b) (upd R (bop d a b) l nz) tr2
              else some tr2) with
          | none => rw [h2] at ht; simp at ht
          | some tr3 =>
            rw [h2] at ht; dsimp only at ht
            cases h3 : (if Nat.ble ((rmv a b l).length + 1) k = true then
                Rec (bop d a b :: b :: rmv a b l) (bop d a b, if d then 1 else 0, a, b) (upd R (bop d a b) l nz) tr3
                else some tr3) with
            | none => rw [h3] at ht; simp at ht
            | some tr4 =>
              rw [h3] at ht; dsimp only at ht
              simp only [Bool.and_eq_true]
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · by_cases hs1 : Nat.ble (rmv a b l).length k = true
                · simp only [hs1, ite_true] at h1 ⊢; exact ih _ _ _ _ _ hlen2 h1
                · simp [hs1]
              · by_cases hs2 : Nat.ble ((rmv a b l).length + 1) k = true
                · simp only [hs2, ite_true] at h2 h3 ⊢
                  exact Bool.and_eq_true_iff.2 ⟨ih _ _ _ _ _ hlen2 h2, ih _ _ _ _ _ hlen2 h3⟩
                · simp [hs2]
              · by_cases hs3 : Nat.ble ((rmv a b l).length + 2) k = true
                · simp only [hs3, ite_true] at ht ⊢; exact ih _ _ _ _ _ hlen2 ht
                · simp [hs3]
      · have hbf : Nat.beq tag 0 = false := nat_beq_false.2 htag
        simp only [hbf, Bool.false_eq_true, ite_false] at ht
        by_cases hm : (Nat.ble 3 k && chkMvBok1 R nz (tag - 1) k 0 (bop d a b) l (bop d a b :: rmv a b l) false) = true
        · simp only [Bool.and_eq_true, Nat.ble_eq] at hm
          obtain ⟨hk3, hmv⟩ := hm
          obtain ⟨hb1, hb2, hb3, hb4⟩ := bok_false_of_chkMvBok1 hlen hmv
          simp only [Bool.and_eq_true]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · by_cases hs1 : Nat.ble (rmv a b l).length k = true
            · simp only [hs1, ite_true]; exact srch_mvBok hk3 hb1
            · simp [hs1]
          · by_cases hs2 : Nat.ble ((rmv a b l).length + 1) k = true
            · simp only [hs2, ite_true]
              exact Bool.and_eq_true_iff.2 ⟨srch_mvBok hk3 hb2, srch_mvBok hk3 hb3⟩
            · simp [hs2]
          · by_cases hs3 : Nat.ble ((rmv a b l).length + 2) k = true
            · simp only [hs3, ite_true]; exact srch_mvBok hk3 hb4
            · simp [hs3]
        · simp [hm] at ht
  · simp [hg]

theorem srch_of_chkT {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ × ℕ)} :
    ∀ (k : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz tr tr' : List ℕ),
      nz.length = R.length → chkT m T zers R k l pr nz tr = some tr' →
      srch m T ones zers R k 0 l pr nz = true
  | 0, l, pr, nz, tr, tr', _, ht => by
    have ht' : (if !(isT T l) = true then some tr else none) = some tr' := ht
    show !(Nat.beq 0 0 && isT T l) = true
    cases h : isT T l with
    | true => simp [h] at ht'
    | false => rfl
  | k + 1, l, pr, nz, tr, tr', hlen, ht => by
    have hchk : chkT m T zers R (k + 1) l pr nz tr =
        (if Nat.beq k 0 then (if srch1 T l then some tr else none)
         else if Nat.beq k 1 then (if srch2 T l then some tr else none)
         else if Nat.blt (k + 2) l.length then some tr
         else match tr with
           | [] => none
           | tag :: tr1 =>
             if Nat.beq tag 0 then chkKidsT m R (chkT m T zers R k) k l pr nz tr1
             else if Nat.blt tag 64 then (if chkBok1 R nz (tag - 1) (k + 1) 0 l then some tr1 else none)
             else (if chkCov1 T zers (tag - 64) l then some tr1 else none)) := by
      cases tr <;> simp only [chkT]
    have hsrch : srch m T ones zers R (k + 1) 0 l pr nz =
        (if Nat.beq k 0 && Nat.beq 0 0 then srch1 T l
         else if Nat.beq k 0 && Nat.beq 0 1 then srch1N m T l
         else if Nat.beq k 1 && Nat.beq 0 0 then srch2 T l
         else prn m T ones zers R k 0 l nz || chkKids m R (srch m T ones zers R k) k 0 l pr nz) := by
      simp only [srch]
    rw [hchk] at ht
    rw [hsrch]
    have h00 : Nat.beq 0 0 = true := rfl
    have h11 : Nat.beq 1 1 = true := rfl
    by_cases hk0 : k = 0
    · subst hk0; simp only [h00, Bool.and_self, ite_true] at ht ⊢
      by_cases h : srch1 T l = true
      · exact h
      · simp [h] at ht
    · have hk0f : Nat.beq k 0 = false := nat_beq_false.2 hk0
      simp only [hk0f, Bool.false_and, Bool.false_eq_true, ite_false] at ht ⊢
      by_cases hk1 : k = 1
      · subst hk1; simp only [h11, h00, Bool.and_self, ite_true] at ht ⊢
        by_cases h : srch2 T l = true
        · exact h
        · simp [h] at ht
      · have hk1f : Nat.beq k 1 = false := nat_beq_false.2 hk1
        simp only [hk1f, Bool.false_and, Bool.false_eq_true, ite_false] at ht ⊢
        by_cases hlenl : Nat.blt (k + 2) l.length = true
        · simp only [prn, hlenl, Nat.add_zero, Bool.true_or]
        · have hlenlf : Nat.blt (k + 2) l.length = false := Bool.eq_false_iff.2 hlenl
          simp only [hlenlf, Bool.false_eq_true, ite_false] at ht
          cases tr with
          | nil => simp at ht
          | cons tag tr1 =>
            dsimp only at ht
            by_cases htag : tag = 0
            · have htb : Nat.beq tag 0 = true := by rw [Nat.beq_eq]; exact htag
              simp only [htb, ite_true] at ht
              unfold chkKidsT at ht
              have ih := fun l1 pr1 nz1 t0 t1 hl1 h => @srch_of_chkT m T zers ones R k l1 pr1 nz1 t0 t1 hl1 h
              apply Bool.or_eq_true_iff.2; right
              simp only [chkKids, List.all_eq_true, Bool.true_and]
              intro a ha b hb
              by_cases hab : Nat.blt a b = true
              · simp only [hab, ite_true, Bool.and_eq_true]
                obtain ⟨tA, tA', htA⟩ := chkList_ok l tr1 tr' ht a ha
                obtain ⟨tB, tB', htB⟩ := chkList_ok l tA tA' htA b hb
                simp only [hab, ite_true] at htB
                cases hf : chkKBT m R (chkT m T zers R k) k a b l pr nz false tB with
                | none => rw [hf] at htB; simp at htB
                | some t1 =>
                  rw [hf] at htB; dsimp only at htB
                  exact ⟨chkKB_of_chkKBT ih hlen hf, chkKB_of_chkKBT ih hlen htB⟩
              · simp [hab]
            · have htbf : Nat.beq tag 0 = false := nat_beq_false.2 htag
              simp only [htbf, Bool.false_eq_true, ite_false] at ht
              apply Bool.or_eq_true_iff.2; left
              by_cases hlt64 : Nat.blt tag 64 = true
              · simp only [hlt64, ite_true] at ht
                by_cases hb1 : chkBok1 R nz (tag - 1) (k + 1) 0 l = true
                · simp only [prn, bok_false_of_chkBok1 hlen hb1, Bool.not_false, Bool.true_or, Bool.or_true]
                · simp [hb1] at ht
              · have hlt64f : Nat.blt tag 64 = false := Bool.eq_false_iff.2 hlt64
                simp only [hlt64f, Bool.false_eq_true, ite_false] at ht
                by_cases hc1 : chkCov1 T zers (tag - 64) l = true
                · simp only [prn, h00, ite_true, covM_false_of_chkCov1 hc1, Bool.not_false, Bool.or_true]
                · simp [hc1] at ht

theorem all_sJ_of_chkJobsT {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ × ℕ)} :
    ∀ (J : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)) (tr : List ℕ),
      (∀ j ∈ J, j.2.1 = 0 ∧ j.2.2.2.2.length = R.length) →
      chkJobsT m T zers R J tr = true →
      J.all (sJ m T ones zers R) = true
  | [], _, _, _ => rfl
  | (k, t, l, pr, nz) :: js, tr, hinv, hchk => by
    simp only [chkJobsT] at hchk
    cases h0 : chkT m T zers R k l pr nz tr with
    | none => simp [h0] at hchk
    | some tr1 =>
      simp only [h0] at hchk
      have hhead := hinv (k, t, l, pr, nz) List.mem_cons_self
      have ht0 : t = 0 := hhead.1
      subst ht0
      have hs := @srch_of_chkT m T zers ones R k l pr nz tr tr1 hhead.2 h0
      have htail : js.all (sJ m T ones zers R) = true :=
        all_sJ_of_chkJobsT js tr1 (fun j hj => hinv j (List.mem_cons_of_mem _ hj)) hchk
      simp [sJ, hs, htail]

theorem jobs0R_t0_len (ones : List ℕ) (zers m : ℕ) (R : List (ℕ × ℕ × ℕ)) (b : List ℕ) (L : ℕ) :
    ∀ j ∈ jobs0R ones zers m R b L, j.2.1 = 0 ∧ j.2.2.2.2.length = R.length := by
  intro j hj
  simp only [jobs0R, List.mem_flatMap, List.mem_map] at hj
  rcases hj with ⟨_, _, _, _, rfl⟩
  simp

theorem exN_t0_len {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ × ℕ)} :
    ∀ (d : ℕ) (J : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)),
      (∀ j ∈ J, j.2.1 = 0 ∧ j.2.2.2.2.length = R.length) →
      ∀ j ∈ exN m T ones zers R d J, j.2.1 = 0 ∧ j.2.2.2.2.length = R.length
  | 0, _, hJ, j, hj => hJ j hj
  | d + 1, J, hJ, j, hj => by
    refine exN_t0_len d _ ?_ j hj
    intro x hx
    simp only [List.mem_flatMap] at hx
    rcases hx with ⟨⟨k, t, l, pr, nz⟩, hy, hxy⟩
    obtain ⟨ht0, hlen⟩ := hJ _ hy
    subst ht0
    cases k with
    | zero =>
      simp only [ex1, List.mem_singleton] at hxy
      subst hxy; exact ⟨rfl, hlen⟩
    | succ k =>
      simp only [ex1, Nat.zero_ne_one, and_false, ite_false] at hxy
      split_ifs at hxy with hk0 hk2 hp
      · simp only [List.mem_singleton] at hxy; subst hxy; exact ⟨rfl, hlen⟩
      · simp only [List.mem_singleton] at hxy; subst hxy; exact ⟨rfl, hlen⟩
      · simp at hxy
      · simp only [List.mem_map] at hxy
        rcases hxy with ⟨e, he, rfl⟩
        simp only [kids, List.mem_flatMap, List.mem_append, kN, List.not_mem_nil, false_or] at he
        rcases he with ⟨a, _, b, _, he⟩
        by_cases hab : Nat.blt a b = true
        · simp only [hab, ite_true] at he
          rcases List.mem_append.1 he with h | h
          · simp only [kB, Bool.false_eq_true, ite_false] at h
            by_cases hal : (alw pr 0 a b && nw m (bop false a b) l) = true
            · simp only [hal, ite_true, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h.1 with rfl | rfl | rfl | rfl <;> exact ⟨rfl, len_upd _ _ _ _ hlen⟩
            · simp only [hal, ite_false] at h; simp at h
          · simp only [kB, ite_true] at h
            by_cases hal : (alw pr 1 a b && nw m (bop true a b) l) = true
            · simp only [hal, ite_true, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h.1 with rfl | rfl | rfl | rfl <;> exact ⟨rfl, len_upd _ _ _ _ hlen⟩
            · simp only [hal, ite_false] at h; simp at h
        · simp only [hab, ite_false] at he; simp at he

theorem exN_filter_jobs0R_t0_len {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ × ℕ)}
    {b : List ℕ} {d L : ℕ} {p : (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) → Bool} :
    ∀ j ∈ exN m T ones zers R d ((jobs0R ones zers m R b L).filter p),
      j.2.1 = 0 ∧ j.2.2.2.2.length = R.length :=
  fun j hj => exN_t0_len d _ (fun x hx => jobs0R_t0_len ones zers m R b L x (List.mem_filter.1 hx).1) j hj

theorem chkKN_of_chkKNT {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ × ℕ)}
    {Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → List ℕ → Option (List ℕ)}
    {mv : Bool} {k t a : ℕ} {l : List ℕ} {pr : ℕ × ℕ × ℕ × ℕ} {nz : List ℕ} {tr tr' : List ℕ}
    (ih : ∀ t1 l1 pr1 nz1 t0 t2, nz1.length = R.length →
      Rec t1 l1 pr1 nz1 t0 = some t2 → srch m T ones zers R k t1 l1 pr1 nz1 = true)
    (hlen : nz.length = R.length)
    (ht : chkKNT m R Rec mv k t a l pr nz tr = some tr') :
    chkKN m R (srch m T ones zers R k) k t a l pr nz = true := by
  cases t with
  | zero => simp [chkKN]
  | succ s =>
    unfold chkKNT at ht
    unfold chkKN
    dsimp only at ht ⊢
    by_cases hg : (alw pr 2 a a && nw m (a ^^^ m) l) = true
    · simp only [hg, ite_true] at ht ⊢
      by_cases hmvb : (mv && Nat.ble 3 k) = true
      · simp only [hmvb, ite_true] at ht
        cases tr with
        | nil => simp at ht
        | cons tag tr1 =>
          dsimp only at ht
          by_cases htag : tag = 0
          · have hb : Nat.beq tag 0 = true := by rw [Nat.beq_eq]; exact htag
            simp only [hb, ite_true] at ht
            have hlen2 : (updN R (a ^^^ m) l nz).length = R.length := len_updN _ _ _ _ hlen
            cases h1 : (if Nat.ble ((rmv a a l).length + 1 + s) (k + 1) = true then
                Rec s ((a ^^^ m) :: rmv a a l) (a ^^^ m, 2, a, a) (updN R (a ^^^ m) l nz) tr1
                else some tr1) with
            | none => rw [h1] at ht; simp at ht
            | some tr2 =>
              rw [h1] at ht; dsimp only at ht
              simp only [Bool.and_eq_true]
              constructor
              · by_cases hs1 : Nat.ble ((rmv a a l).length + 1 + s) (k + 1) = true
                · simp only [hs1, ite_true] at h1 ⊢; exact ih _ _ _ _ _ _ hlen2 h1
                · simp [hs1]
              · by_cases hs2 : Nat.ble ((rmv a a l).length + 1 + s + 1) (k + 1) = true
                · simp only [hs2, ite_true] at ht ⊢; exact ih _ _ _ _ _ _ hlen2 ht
                · simp [hs2]
          · have hbf : Nat.beq tag 0 = false := nat_beq_false.2 htag
            simp only [hbf, Bool.false_eq_true, ite_false] at ht
            by_cases hm : chkMvBok1 R nz (tag - 1) k s (a ^^^ m) l ((a ^^^ m) :: rmv a a l) true = true
            · obtain ⟨hb1, hb2⟩ := bok_false_of_chkMvBok1N hlen hm
              have hk3 : 3 ≤ k := by
                simp only [Bool.and_eq_true, Nat.ble_eq] at hmvb
                exact hmvb.2
              simp only [Bool.and_eq_true]
              constructor
              · by_cases hs1 : Nat.ble ((rmv a a l).length + 1 + s) (k + 1) = true
                · simp only [hs1, ite_true]; exact srch_mvBok hk3 hb1
                · simp [hs1]
              · by_cases hs2 : Nat.ble ((rmv a a l).length + 1 + s + 1) (k + 1) = true
                · simp only [hs2, ite_true]; exact srch_mvBok hk3 hb2
                · simp [hs2]
            · simp [hm] at ht
      · have hmvbf : (mv && Nat.ble 3 k) = false := Bool.eq_false_iff.2 hmvb
        simp only [hmvbf, Bool.false_eq_true, ite_false] at ht
        have hlen2 : (updN R (a ^^^ m) l nz).length = R.length := len_updN _ _ _ _ hlen
        cases h1 : (if Nat.ble ((rmv a a l).length + 1 + s) (k + 1) = true then
            Rec s ((a ^^^ m) :: rmv a a l) (a ^^^ m, 2, a, a) (updN R (a ^^^ m) l nz) tr
            else some tr) with
        | none => rw [h1] at ht; simp at ht
        | some tr2 =>
          rw [h1] at ht; dsimp only at ht
          simp only [Bool.and_eq_true]
          constructor
          · by_cases hs1 : Nat.ble ((rmv a a l).length + 1 + s) (k + 1) = true
            · simp only [hs1, ite_true] at h1 ⊢; exact ih _ _ _ _ _ _ hlen2 h1
            · simp [hs1]
          · by_cases hs2 : Nat.ble ((rmv a a l).length + 1 + s + 1) (k + 1) = true
            · simp only [hs2, ite_true] at ht ⊢; exact ih _ _ _ _ _ _ hlen2 ht
            · simp [hs2]
    · simp [hg]

theorem chkKB_of_chkKBT_N {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ × ℕ)}
    {Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → List ℕ → Option (List ℕ)}
    {mv : Bool} {k t a b : ℕ} {l : List ℕ} {pr : ℕ × ℕ × ℕ × ℕ} {nz : List ℕ} {d : Bool} {tr tr' : List ℕ}
    (ih : ∀ t1 l1 pr1 nz1 t0 t2, nz1.length = R.length →
      Rec t1 l1 pr1 nz1 t0 = some t2 → srch m T ones zers R k t1 l1 pr1 nz1 = true)
    (hlen : nz.length = R.length)
    (ht : chkKBT_N m R Rec mv k t a b l pr nz d tr = some tr') :
    chkKB m R (srch m T ones zers R k) k t a b l pr nz d = true := by
  unfold chkKBT_N at ht
  unfold chkKB
  dsimp only at ht ⊢
  by_cases hg : (alw pr (if d then 1 else 0) a b && nw m (bop d a b) l) = true
  · simp only [hg, ite_true] at ht ⊢
    by_cases hmvb : (mv && Nat.ble 3 k) = true
    · simp only [hmvb, ite_true] at ht
      cases tr with
      | nil => simp at ht
      | cons tag tr1 =>
        dsimp only at ht
        by_cases htag : tag = 0
        · have hb : Nat.beq tag 0 = true := by rw [Nat.beq_eq]; exact htag
          simp only [hb, ite_true] at ht
          have hlen2 : (upd R (bop d a b) l nz).length = R.length := len_upd _ _ _ _ hlen
          cases h1 : (if Nat.ble ((rmv a b l).length + t) k = true then
              Rec t (bop d a b :: rmv a b l) (bop d a b, if d then 1 else 0, a, b) (upd R (bop d a b) l nz) tr1
              else some tr1) with
          | none => rw [h1] at ht; simp at ht
          | some tr2 =>
            rw [h1] at ht; dsimp only at ht
            cases h2 : (if Nat.ble ((rmv a b l).length + t + 1) k = true then
                Rec t (bop d a b :: a :: rmv a b l) (bop d a b, if d then 1 else 0, a, b) (upd R (bop d a b) l nz) tr2
                else some tr2) with
            | none => rw [h2] at ht; simp at ht
            | some tr3 =>
              rw [h2] at ht; dsimp only at ht
              cases h3 : (if Nat.ble ((rmv a b l).length + t + 1) k = true then
                  Rec t (bop d a b :: b :: rmv a b l) (bop d a b, if d then 1 else 0, a, b) (upd R (bop d a b) l nz) tr3
                  else some tr3) with
              | none => rw [h3] at ht; simp at ht
              | some tr4 =>
                rw [h3] at ht; dsimp only at ht
                simp only [Bool.and_eq_true]
                refine ⟨⟨?_, ?_⟩, ?_⟩
                · by_cases hs1 : Nat.ble ((rmv a b l).length + t) k = true
                  · simp only [hs1, ite_true] at h1 ⊢; exact ih _ _ _ _ _ _ hlen2 h1
                  · simp [hs1]
                · by_cases hs2 : Nat.ble ((rmv a b l).length + t + 1) k = true
                  · simp only [hs2, ite_true] at h2 h3 ⊢
                    exact Bool.and_eq_true_iff.2 ⟨ih _ _ _ _ _ _ hlen2 h2, ih _ _ _ _ _ _ hlen2 h3⟩
                  · simp [hs2]
                · by_cases hs3 : Nat.ble ((rmv a b l).length + t + 2) k = true
                  · simp only [hs3, ite_true] at ht ⊢; exact ih _ _ _ _ _ _ hlen2 ht
                  · simp [hs3]
        · have hbf : Nat.beq tag 0 = false := nat_beq_false.2 htag
          simp only [hbf, Bool.false_eq_true, ite_false] at ht
          by_cases hm : chkMvBok1 R nz (tag - 1) k t (bop d a b) l (bop d a b :: rmv a b l) false = true
          · obtain ⟨hb1, hb2, hb3, hb4⟩ := bok_false_of_chkMvBok1 hlen hm
            have hk3 : 3 ≤ k := by
              simp only [Bool.and_eq_true, Nat.ble_eq] at hmvb
              exact hmvb.2
            simp only [Bool.and_eq_true]
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · by_cases hs1 : Nat.ble ((rmv a b l).length + t) k = true
              · simp only [hs1, ite_true]; exact srch_mvBok hk3 hb1
              · simp [hs1]
            · by_cases hs2 : Nat.ble ((rmv a b l).length + t + 1) k = true
              · simp only [hs2, ite_true]
                exact Bool.and_eq_true_iff.2 ⟨srch_mvBok hk3 hb2, srch_mvBok hk3 hb3⟩
              · simp [hs2]
            · by_cases hs3 : Nat.ble ((rmv a b l).length + t + 2) k = true
              · simp only [hs3, ite_true]; exact srch_mvBok hk3 hb4
              · simp [hs3]
          · simp [hm] at ht
    · have hmvbf : (mv && Nat.ble 3 k) = false := Bool.eq_false_iff.2 hmvb
      simp only [hmvbf, Bool.false_eq_true, ite_false] at ht
      have hlen2 : (upd R (bop d a b) l nz).length = R.length := len_upd _ _ _ _ hlen
      cases h1 : (if Nat.ble ((rmv a b l).length + t) k = true then
          Rec t (bop d a b :: rmv a b l) (bop d a b, if d then 1 else 0, a, b) (upd R (bop d a b) l nz) tr
          else some tr) with
      | none => rw [h1] at ht; simp at ht
      | some tr2 =>
        rw [h1] at ht; dsimp only at ht
        cases h2 : (if Nat.ble ((rmv a b l).length + t + 1) k = true then
            Rec t (bop d a b :: a :: rmv a b l) (bop d a b, if d then 1 else 0, a, b) (upd R (bop d a b) l nz) tr2
            else some tr2) with
        | none => rw [h2] at ht; simp at ht
        | some tr3 =>
          rw [h2] at ht; dsimp only at ht
          cases h3 : (if Nat.ble ((rmv a b l).length + t + 1) k = true then
              Rec t (bop d a b :: b :: rmv a b l) (bop d a b, if d then 1 else 0, a, b) (upd R (bop d a b) l nz) tr3
              else some tr3) with
          | none => rw [h3] at ht; simp at ht
          | some tr4 =>
            rw [h3] at ht; dsimp only at ht
            simp only [Bool.and_eq_true]
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · by_cases hs1 : Nat.ble ((rmv a b l).length + t) k = true
              · simp only [hs1, ite_true] at h1 ⊢; exact ih _ _ _ _ _ _ hlen2 h1
              · simp [hs1]
            · by_cases hs2 : Nat.ble ((rmv a b l).length + t + 1) k = true
              · simp only [hs2, ite_true] at h2 h3 ⊢
                exact Bool.and_eq_true_iff.2 ⟨ih _ _ _ _ _ _ hlen2 h2, ih _ _ _ _ _ _ hlen2 h3⟩
              · simp [hs2]
            · by_cases hs3 : Nat.ble ((rmv a b l).length + t + 2) k = true
              · simp only [hs3, ite_true] at ht ⊢; exact ih _ _ _ _ _ _ hlen2 ht
              · simp [hs3]
  · simp [hg]

theorem srch_of_chkTN {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ × ℕ)} {mv : Bool} :
    ∀ (k t : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz tr tr' : List ℕ),
      nz.length = R.length → chkTN m T ones zers R mv k t l pr nz tr = some tr' →
      srch m T ones zers R k t l pr nz = true
  | 0, t, l, pr, nz, tr, tr', _, ht => by
    have ht' : (if !(Nat.beq t 0 && isT T l) = true then some tr else none) = some tr' := ht
    show !(Nat.beq t 0 && isT T l) = true
    cases h : (Nat.beq t 0 && isT T l) with
    | true => simp [h] at ht'
    | false => rfl
  | k + 1, t, l, pr, nz, tr, tr', hlen, ht => by
    have hchk : chkTN m T ones zers R mv (k + 1) t l pr nz tr =
        (if Nat.beq k 0 && Nat.beq t 0 then (if srch1 T l then some tr else none)
         else if Nat.beq k 0 && Nat.beq t 1 then (if srch1N m T l then some tr else none)
         else if Nat.beq k 1 && Nat.beq t 0 then (if srch2 T l then some tr else none)
         else if Nat.blt (k + 2) (l.length + t) then some tr
         else match tr with
           | [] => none
           | tag :: tr1 =>
             if Nat.beq tag 0 then chkKidsTN m R (chkTN m T ones zers R mv k) mv k t l pr nz tr1
             else if Nat.blt tag 64 then (if chkBok1 R nz (tag - 1) (k + 1) t l then some tr1 else none)
             else (if (if Nat.beq t 0 then chkCov1 T zers (tag - 64) l else !(cov1S ones zers l)) then some tr1 else none)) := by
      cases tr <;> simp only [chkTN]
    have hsrch : srch m T ones zers R (k + 1) t l pr nz =
        (if Nat.beq k 0 && Nat.beq t 0 then srch1 T l
         else if Nat.beq k 0 && Nat.beq t 1 then srch1N m T l
         else if Nat.beq k 1 && Nat.beq t 0 then srch2 T l
         else prn m T ones zers R k t l nz || chkKids m R (srch m T ones zers R k) k t l pr nz) := by
      simp only [srch]
    rw [hchk] at ht
    rw [hsrch]
    by_cases hk0 : (Nat.beq k 0 && Nat.beq t 0) = true
    · simp only [hk0, ite_true] at ht ⊢
      by_cases h : srch1 T l = true
      · exact h
      · simp [h] at ht
    · have hk0f : (Nat.beq k 0 && Nat.beq t 0) = false := Bool.eq_false_iff.2 hk0
      simp only [hk0f, Bool.false_eq_true, ite_false] at ht ⊢
      by_cases hk1 : (Nat.beq k 0 && Nat.beq t 1) = true
      · simp only [hk1, ite_true] at ht ⊢
        by_cases h : srch1N m T l = true
        · exact h
        · simp [h] at ht
      · have hk1f : (Nat.beq k 0 && Nat.beq t 1) = false := Bool.eq_false_iff.2 hk1
        simp only [hk1f, Bool.false_eq_true, ite_false] at ht ⊢
        by_cases hk2 : (Nat.beq k 1 && Nat.beq t 0) = true
        · simp only [hk2, ite_true] at ht ⊢
          by_cases h : srch2 T l = true
          · exact h
          · simp [h] at ht
        · have hk2f : (Nat.beq k 1 && Nat.beq t 0) = false := Bool.eq_false_iff.2 hk2
          simp only [hk2f, Bool.false_eq_true, ite_false] at ht ⊢
          by_cases hlenl : Nat.blt (k + 2) (l.length + t) = true
          · simp only [prn, hlenl, Bool.true_or]
          · have hlenlf : Nat.blt (k + 2) (l.length + t) = false := Bool.eq_false_iff.2 hlenl
            simp only [hlenlf, Bool.false_eq_true, ite_false] at ht
            cases tr with
            | nil => simp at ht
            | cons tag tr1 =>
              dsimp only at ht
              by_cases htag : tag = 0
              · have htb : Nat.beq tag 0 = true := by rw [Nat.beq_eq]; exact htag
                simp only [htb, ite_true] at ht
                unfold chkKidsTN at ht
                have ih := fun t1 l1 pr1 nz1 t0 t2 hl1 h => @srch_of_chkTN m T zers ones R mv k t1 l1 pr1 nz1 t0 t2 hl1 h
                apply Bool.or_eq_true_iff.2; right
                simp only [chkKids, List.all_eq_true, Bool.and_eq_true]
                intro a ha
                obtain ⟨tA, tA', htA⟩ := chkList_ok l tr1 tr' ht a ha
                dsimp only at htA
                cases hrN : (match t with | 0 => some tA | _ => chkKNT m R (chkTN m T ones zers R mv k) mv k t a l pr nz tA) with
                | none => rw [hrN] at htA; simp at htA
                | some trN =>
                  rw [hrN] at htA; dsimp only at htA
                  constructor
                  · cases t with
                    | zero => simp at hrN ⊢
                    | succ s => exact chkKN_of_chkKNT ih hlen hrN
                  · intro b hb
                    by_cases hab : Nat.blt a b = true
                    · simp only [hab, ite_true, Bool.and_eq_true]
                      obtain ⟨tB, tB', htB⟩ := chkList_ok l trN tA' htA b hb
                      simp only [hab, ite_true] at htB
                      cases hf : chkKBT_N m R (chkTN m T ones zers R mv k) mv k t a b l pr nz false tB with
                      | none => rw [hf] at htB; simp at htB
                      | some t1 =>
                        rw [hf] at htB; dsimp only at htB
                        exact ⟨chkKB_of_chkKBT_N ih hlen hf, chkKB_of_chkKBT_N ih hlen htB⟩
                    · simp [hab]
              · have htbf : Nat.beq tag 0 = false := nat_beq_false.2 htag
                simp only [htbf, Bool.false_eq_true, ite_false] at ht
                apply Bool.or_eq_true_iff.2; left
                by_cases hlt64 : Nat.blt tag 64 = true
                · simp only [hlt64, ite_true] at ht
                  by_cases hb1 : chkBok1 R nz (tag - 1) (k + 1) t l = true
                  · simp only [prn, bok_false_of_chkBok1 hlen hb1, Bool.not_false, Bool.true_or, Bool.or_true]
                  · simp [hb1] at ht
                · have hlt64f : Nat.blt tag 64 = false := Bool.eq_false_iff.2 hlt64
                  simp only [hlt64f, Bool.false_eq_true, ite_false] at ht
                  by_cases ht0 : Nat.beq t 0 = true
                  · simp only [ht0, ite_true] at ht
                    by_cases hc1 : chkCov1 T zers (tag - 64) l = true
                    · simp only [prn, ht0, ite_true, covM_false_of_chkCov1 hc1, Bool.not_false, Bool.or_true]
                    · simp [hc1] at ht
                  · have ht0f : Nat.beq t 0 = false := Bool.eq_false_iff.2 ht0
                    simp only [ht0f, Bool.false_eq_true, ite_false] at ht
                    cases hcv : cov1S ones zers l with
                    | true => simp [hcv] at ht
                    | false => simp only [prn, ht0f, Bool.false_eq_true, ite_false, hcv, Bool.not_false, Bool.or_true]

theorem all_sJ_of_chkJobsTN {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ × ℕ)} {mv : Bool} :
    ∀ (J : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)) (tr : List ℕ),
      (∀ j ∈ J, j.2.2.2.2.length = R.length) →
      chkJobsTN m T ones zers R mv J tr = true →
      J.all (sJ m T ones zers R) = true
  | [], _, _, _ => rfl
  | (k, t, l, pr, nz) :: js, tr, hinv, hchk => by
    simp only [chkJobsTN] at hchk
    cases h0 : chkTN m T ones zers R mv k t l pr nz tr with
    | none => simp [h0] at hchk
    | some tr1 =>
      simp only [h0] at hchk
      have hs := @srch_of_chkTN m T zers ones R mv k t l pr nz tr tr1 (hinv _ List.mem_cons_self) h0
      have htail : js.all (sJ m T ones zers R) = true :=
        all_sJ_of_chkJobsTN js tr1 (fun j hj => hinv j (List.mem_cons_of_mem _ hj)) hchk
      simp [sJ, hs, htail]

theorem jobs0N_len (ones : List ℕ) (zers m : ℕ) (R : List (ℕ × ℕ × ℕ)) (b : List ℕ) (L : ℕ) :
    ∀ j ∈ jobs0N ones zers m R b L, j.2.2.2.2.length = R.length := by
  intro j hj
  simp only [jobs0N, List.mem_flatMap, List.mem_map] at hj
  rcases hj with ⟨_, _, _, _, _, _, rfl⟩
  simp

theorem jobs0N1_len (ones : List ℕ) (zers m : ℕ) (R : List (ℕ × ℕ × ℕ)) (b : List ℕ) (L : ℕ) :
    ∀ j ∈ jobs0N1 ones zers m R b L, j.2.2.2.2.length = R.length := by
  intro j hj
  simp only [jobs0N1, List.mem_flatMap] at hj
  rcases hj with ⟨_, _, _, _, hif⟩
  split_ifs at hif with hcond
  · simp only [List.mem_singleton] at hif; subst hif; simp
  · simp at hif

theorem exN_len {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ × ℕ)} :
    ∀ (d : ℕ) (J : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)),
      (∀ j ∈ J, j.2.2.2.2.length = R.length) →
      ∀ j ∈ exN m T ones zers R d J, j.2.2.2.2.length = R.length
  | 0, _, hJ, j, hj => hJ j hj
  | d + 1, J, hJ, j, hj => by
    refine exN_len d _ ?_ j hj
    intro x hx
    simp only [List.mem_flatMap] at hx
    rcases hx with ⟨⟨k, t, l, pr, nz⟩, hy, hxy⟩
    have hlen := hJ _ hy
    cases k with
    | zero =>
      simp only [ex1, List.mem_singleton] at hxy
      subst hxy; exact hlen
    | succ k =>
      simp only [ex1] at hxy
      split_ifs at hxy with hk0 hk1 hk2 hp
      · simp only [List.mem_singleton] at hxy; subst hxy; exact hlen
      · simp only [List.mem_singleton] at hxy; subst hxy; exact hlen
      · simp only [List.mem_singleton] at hxy; subst hxy; exact hlen
      · simp at hxy
      · simp only [List.mem_map] at hxy
        rcases hxy with ⟨e, he, rfl⟩
        simp only [kids, List.mem_flatMap, List.mem_append] at he
        rcases he with ⟨a, _, h | ⟨b, _, h⟩⟩
        · cases t with
          | zero => simp [kN] at h
          | succ s =>
            simp only [kN] at h
            by_cases hal : (alw pr 2 a a && nw m (a ^^^ m) l) = true
            · simp only [hal, ite_true, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h.1 with rfl | rfl <;> exact len_updN _ _ _ _ hlen
            · simp only [hal, ite_false] at h; simp at h
        · by_cases hab : Nat.blt a b = true
          · simp only [hab, ite_true] at h
            rcases List.mem_append.1 h with hb | hb
            · simp only [kB, Bool.false_eq_true, ite_false] at hb
              by_cases hal : (alw pr 0 a b && nw m (bop false a b) l) = true
              · simp only [hal, ite_true, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hb
                rcases hb.1 with rfl | rfl | rfl | rfl <;> exact len_upd _ _ _ _ hlen
              · simp only [hal, ite_false] at hb; simp at hb
            · simp only [kB, ite_true] at hb
              by_cases hal : (alw pr 1 a b && nw m (bop true a b) l) = true
              · simp only [hal, ite_true, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hb
                rcases hb.1 with rfl | rfl | rfl | rfl <;> exact len_upd _ _ _ _ hlen
              · simp only [hal, ite_false] at hb; simp at hb
          · simp only [hab, ite_false] at h; simp at h

theorem exN_filter_jobs0N_len {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ × ℕ)}
    {b : List ℕ} {d L : ℕ} {p : (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) → Bool} :
    ∀ j ∈ exN m T ones zers R d ((jobs0N ones zers m R b L).filter p),
      j.2.2.2.2.length = R.length :=
  fun j hj => exN_len d _ (fun x hx => jobs0N_len ones zers m R b L x (List.mem_filter.1 hx).1) j hj

theorem exN_filter_jobs0N1_len {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ × ℕ)}
    {b : List ℕ} {d L : ℕ} {p : (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) → Bool} :
    ∀ j ∈ exN m T ones zers R d ((jobs0N1 ones zers m R b L).filter p),
      j.2.2.2.2.length = R.length :=
  fun j hj => exN_len d _ (fun x hx => jobs0N1_len ones zers m R b L x (List.mem_filter.1 hx).1) j hj

theorem mem_rmv {a b x : ℕ} {l : List ℕ} : x ∈ rmv a b l ↔ x ∈ l ∧ x ≠ a ∧ x ≠ b := by
  simp [rmv, Bool.and_eq_true, nat_beq_false, and_assoc]

theorem nw_ok {m v : ℕ} {l : List ℕ} {S : Finset ℕ} (hS : l.toFinset = S) (h : v ∉ Cl m S) :
    nw m v l = true := by
  have h1 : v ∉ S := fun hx => h (Or.inl hx)
  have h0 : v ≠ 0 := fun hx => h (Or.inr (Or.inl hx))
  have hm : v ≠ m := fun hx => h (Or.inr (Or.inr hx))
  have hl : v ∉ l := fun hx => h1 (by rw [← hS]; exact List.mem_toFinset.2 hx)
  simp only [nw, nat_beq_false.2 h0, nat_beq_false.2 hm, Bool.not_false, Bool.true_and,
    Bool.not_eq_true', List.any_eq_false]
  intro x hx
  rw [Nat.beq_eq]
  exact fun e => hl (e ▸ hx)

theorem nodup_single {l : List ℕ} {T : ℕ} (hl : l.Nodup) (h : l.toFinset = {T}) : l = [T] := by
  have h1 : l.length = 1 := by
    have := List.toFinset_card_of_nodup hl
    rw [h] at this
    simpa using this.symm
  cases l with
  | nil => simp at h1
  | cons x xs =>
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at h1; omega)
    subst hxs
    have hx : x ∈ ([x] : List ℕ).toFinset := by simp
    rw [h, Finset.mem_singleton] at hx
    rw [hx]

theorem mem_kN {m k t a : ℕ} {R : List (ℕ × ℕ × ℕ)} {l nz : List ℕ} {pr : ℕ × ℕ × ℕ × ℕ} (ha : a ∈ l)
    (hnw : nw m (a ^^^ m) l = true) (hal : alw pr 2 a a = true) :
    ∀ c ∈ [(a ^^^ m) :: rmv a a l, (a ^^^ m) :: a :: rmv a a l], c.length + t ≤ k + 1 →
      (t, c, (a ^^^ m, 2, a, a), updN R (a ^^^ m) l nz) ∈ kids m R k (t + 1) l pr nz := by
  intro c hc hsz
  refine List.mem_flatMap.2 ⟨a, ha, List.mem_append.2 (Or.inl ?_)⟩
  simp only [kN, hal, hnw, Bool.and_self, ite_true, List.mem_filter, Nat.ble_eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  refine ⟨?_, hsz⟩
  rcases hc with rfl | rfl <;> simp

theorem mem_kB {m k t a b : ℕ} {d : Bool} {R : List (ℕ × ℕ × ℕ)} {l nz : List ℕ} {pr : ℕ × ℕ × ℕ × ℕ}
    (ha : a ∈ l) (hb : b ∈ l) (hab : Nat.blt a b = true)
    (hnw : nw m (bop d a b) l = true) (hal : alw pr (if d then 1 else 0) a b = true) :
    ∀ c ∈ [bop d a b :: rmv a b l, bop d a b :: a :: rmv a b l,
        bop d a b :: b :: rmv a b l, bop d a b :: a :: b :: rmv a b l], c.length + t ≤ k + 1 →
      (t, c, (bop d a b, if d then 1 else 0, a, b), upd R (bop d a b) l nz) ∈ kids m R k t l pr nz := by
  intro c hc hsz
  refine List.mem_flatMap.2 ⟨a, ha, List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨b, hb, ?_⟩))⟩
  simp only [hab, ite_true]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  refine List.mem_append.2 ?_
  cases d
  · left
    simp only [Bool.false_eq_true, ite_false] at hal
    simp only [kB, Bool.false_eq_true, ite_false, hal, hnw, Bool.and_self, ite_true,
      List.mem_filter, Nat.ble_eq, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨by rcases hc with rfl | rfl | rfl | rfl <;> simp, hsz⟩
  · right
    simp only [ite_true] at hal
    simp only [kB, ite_true, hal, hnw, Bool.and_self,
      List.mem_filter, Nat.ble_eq, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨by rcases hc with rfl | rfl | rfl | rfl <;> simp, hsz⟩

theorem pick1 {l : List ℕ} {U : Finset ℕ} {a v : ℕ} {R : List ℕ → Prop} (hl : l.Nodup)
    (hmem : ∀ x, x ∈ l ↔ x = a ∨ x ∈ U) (hv : v ∉ l)
    (h0 : R (v :: rmv a a l)) (h1 : R (v :: a :: rmv a a l)) :
    ∃ c, c.Nodup ∧ c.toFinset = insert v U ∧ R c := by
  have hnd : (rmv a a l).Nodup := hl.filter _
  have hvr : v ∉ rmv a a l := fun h => hv (mem_rmv.1 h).1
  have har : a ∉ rmv a a l := fun h => (mem_rmv.1 h).2.1 rfl
  have hva : v ≠ a := fun h => hv ((hmem v).2 (Or.inl h))
  by_cases haU : a ∈ U
  · refine ⟨v :: a :: rmv a a l, List.nodup_cons.2 ⟨by simp [hva, hvr], List.nodup_cons.2 ⟨har, hnd⟩⟩, ?_, h1⟩
    ext x; simp only [List.mem_toFinset, List.mem_cons, mem_rmv, Finset.mem_insert, hmem]
    constructor
    · rintro (rfl | rfl | ⟨hx, _⟩)
      · exact Or.inl rfl
      · exact Or.inr haU
      · exact Or.inr (hx.resolve_left (by tauto))
    · rintro (rfl | hx)
      · exact Or.inl rfl
      · by_cases hxa : x = a
        · exact Or.inr (Or.inl hxa)
        · exact Or.inr (Or.inr ⟨Or.inr hx, hxa, hxa⟩)
  · refine ⟨v :: rmv a a l, List.nodup_cons.2 ⟨hvr, hnd⟩, ?_, h0⟩
    ext x; simp only [List.mem_toFinset, List.mem_cons, mem_rmv, Finset.mem_insert, hmem]
    constructor
    · rintro (rfl | ⟨hx, hxa, _⟩)
      · exact Or.inl rfl
      · exact Or.inr (hx.resolve_left hxa)
    · rintro (rfl | hx)
      · exact Or.inl rfl
      · exact Or.inr ⟨Or.inr hx, fun h => haU (h ▸ hx), fun h => haU (h ▸ hx)⟩

theorem pick2 {l : List ℕ} {U : Finset ℕ} {a b v : ℕ} {R : List ℕ → Prop} (hab : a ≠ b) (hl : l.Nodup)
    (hmem : ∀ x, x ∈ l ↔ x = a ∨ x = b ∨ x ∈ U) (hv : v ∉ l)
    (h0 : R (v :: rmv a b l)) (h1 : R (v :: a :: rmv a b l))
    (h2 : R (v :: b :: rmv a b l)) (h3 : R (v :: a :: b :: rmv a b l)) :
    ∃ c, c.Nodup ∧ c.toFinset = insert v U ∧ R c := by
  have hnd : (rmv a b l).Nodup := hl.filter _
  have hvr : v ∉ rmv a b l := fun h => hv (mem_rmv.1 h).1
  have har : a ∉ rmv a b l := fun h => (mem_rmv.1 h).2.1 rfl
  have hbr : b ∉ rmv a b l := fun h => (mem_rmv.1 h).2.2 rfl
  have hva : v ≠ a := fun h => hv ((hmem v).2 (Or.inl h))
  have hvb : v ≠ b := fun h => hv ((hmem v).2 (Or.inr (Or.inl h)))
  by_cases haU : a ∈ U
  · by_cases hbU : b ∈ U
    · refine ⟨v :: a :: b :: rmv a b l, List.nodup_cons.2 ⟨by simp [hva, hvb, hvr],
        List.nodup_cons.2 ⟨by simp [hab, har], List.nodup_cons.2 ⟨hbr, hnd⟩⟩⟩, ?_, h3⟩
      ext x; simp only [List.mem_toFinset, List.mem_cons, mem_rmv, Finset.mem_insert, hmem]
      constructor
      · rintro (rfl | rfl | rfl | ⟨hx, hxa, hxb⟩)
        · exact Or.inl rfl
        · exact Or.inr haU
        · exact Or.inr hbU
        · rcases hx with rfl | rfl | hx
          · exact absurd rfl hxa
          · exact absurd rfl hxb
          · exact Or.inr hx
      · rintro (rfl | hx)
        · exact Or.inl rfl
        · by_cases hxa : x = a
          · exact Or.inr (Or.inl hxa)
          · by_cases hxb : x = b
            · exact Or.inr (Or.inr (Or.inl hxb))
            · exact Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr hx), hxa, hxb⟩))
    · refine ⟨v :: a :: rmv a b l, List.nodup_cons.2 ⟨by simp [hva, hvr],
        List.nodup_cons.2 ⟨har, hnd⟩⟩, ?_, h1⟩
      ext x; simp only [List.mem_toFinset, List.mem_cons, mem_rmv, Finset.mem_insert, hmem]
      constructor
      · rintro (rfl | rfl | ⟨hx, _, hxb⟩)
        · exact Or.inl rfl
        · exact Or.inr haU
        · rcases hx with rfl | rfl | hx
          · exact Or.inr haU
          · exact absurd rfl hxb
          · exact Or.inr hx
      · rintro (rfl | hx)
        · exact Or.inl rfl
        · by_cases hxb : x = b
          · exact absurd (hxb ▸ hx) hbU
          · by_cases hxa : x = a
            · exact Or.inr (Or.inl hxa)
            · exact Or.inr (Or.inr ⟨Or.inr (Or.inr hx), hxa, hxb⟩)
  · by_cases hbU : b ∈ U
    · refine ⟨v :: b :: rmv a b l, List.nodup_cons.2 ⟨by simp [hvb, hvr],
        List.nodup_cons.2 ⟨hbr, hnd⟩⟩, ?_, h2⟩
      ext x; simp only [List.mem_toFinset, List.mem_cons, mem_rmv, Finset.mem_insert, hmem]
      constructor
      · rintro (rfl | rfl | ⟨hx, hxa, _⟩)
        · exact Or.inl rfl
        · exact Or.inr hbU
        · rcases hx with rfl | rfl | hx
          · exact absurd rfl hxa
          · exact Or.inr hbU
          · exact Or.inr hx
      · rintro (rfl | hx)
        · exact Or.inl rfl
        · by_cases hxa : x = a
          · exact absurd (hxa ▸ hx) haU
          · by_cases hxb : x = b
            · exact Or.inr (Or.inl hxb)
            · exact Or.inr (Or.inr ⟨Or.inr (Or.inr hx), hxa, hxb⟩)
    · refine ⟨v :: rmv a b l, List.nodup_cons.2 ⟨hvr, hnd⟩, ?_, h0⟩
      ext x; simp only [List.mem_toFinset, List.mem_cons, mem_rmv, Finset.mem_insert, hmem]
      constructor
      · rintro (rfl | ⟨hx, hxa, hxb⟩)
        · exact Or.inl rfl
        · rcases hx with rfl | rfl | hx
          · exact absurd rfl hxa
          · exact absurd rfl hxb
          · exact Or.inr hx
      · rintro (rfl | hx)
        · exact Or.inl rfl
        · exact Or.inr ⟨Or.inr (Or.inr hx), fun h => haU (h ▸ hx), fun h => hbU (h ▸ hx)⟩

def mvv (m d a b : ℕ) : ℕ := if d = 2 then a ^^^ m else bop (decide (d = 1)) a b

def dt (d : ℕ) : ℕ := if d = 2 then 1 else 0

def St (m : ℕ) (S S' : Finset ℕ) (d a b : ℕ) : Prop :=
  ∃ U, S = insert a (insert b U) ∧ S' = insert (mvv m d a b) U ∧ ((d = 2 ∧ b = a) ∨ (d < 2 ∧ a < b))

def FMv (m T k t : ℕ) (S : Finset ℕ) (d a b : ℕ) : Prop :=
  ∃ S', St m S S' d a b ∧ dt d ≤ t ∧ Fr m T k (t - dt d) S'

theorem mvv_bool (m a b : ℕ) (d : Bool) : mvv m (if d then 1 else 0) a b = bop d a b := by
  cases d <;> simp [mvv]

theorem fr_fm {m T k t : ℕ} {S : Finset ℕ} (h : Fr m T (k + 1) t S) : ∃ d a b, FMv m T k t S d a b := by
  unfold Fr at h
  rcases h with ⟨s, a, U, rfl, rfl, hF⟩ | ⟨d, a, b, U, hab, rfl, hF⟩
  · refine ⟨2, a, a, insert (a ^^^ m) U, ⟨U, ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩, by simp [dt], ?_⟩
    · simp
    · simp [mvv]
    · simp [dt]; exact hF
  · cases d with
    | false =>
      rcases Nat.lt_trichotomy a b with h1 | h1 | h1
      · refine ⟨0, a, b, insert (bop false a b) U,
          ⟨U, rfl, by simp [mvv], Or.inr ⟨by omega, h1⟩⟩, by simp [dt], ?_⟩
        simp only [dt, Nat.sub_zero]; exact hF
      · exact absurd h1 hab
      · refine ⟨0, b, a, insert (bop false a b) U,
          ⟨U, Finset.insert_comm a b U, by simp [mvv, bop_comm], Or.inr ⟨by omega, h1⟩⟩, by simp [dt], ?_⟩
        simp only [dt, Nat.sub_zero]; exact hF
    | true =>
      rcases Nat.lt_trichotomy a b with h1 | h1 | h1
      · refine ⟨1, a, b, insert (bop true a b) U,
          ⟨U, rfl, by simp [mvv], Or.inr ⟨by omega, h1⟩⟩, by simp [dt], ?_⟩
        simp only [dt, Nat.sub_zero]; exact hF
      · exact absurd h1 hab
      · refine ⟨1, b, a, insert (bop true a b) U,
          ⟨U, Finset.insert_comm a b U, by simp [mvv, bop_comm], Or.inr ⟨by omega, h1⟩⟩, by simp [dt], ?_⟩
        simp only [dt, Nat.sub_zero]; exact hF

theorem fm_fr {m T k t : ℕ} {S : Finset ℕ} {d a b : ℕ} (h : FMv m T k t S d a b) : Fr m T (k + 1) t S := by
  obtain ⟨S', ⟨U, rfl, rfl, hc⟩, hdt, hF⟩ := h
  rcases hc with ⟨rfl, rfl⟩ | ⟨hd, hab⟩
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by simp [dt] at hdt; omega⟩
    rw [Finset.insert_idem]
    simp only [mvv, ite_true, dt, Nat.add_sub_cancel] at hF
    exact .neg _ hF
  · have h2 : d ≠ 2 := by omega
    simp only [dt, h2, ite_false, Nat.sub_zero] at hF
    have hmv : mvv m d a b = bop (decide (d = 1)) a b := by simp [mvv, h2]
    rw [hmv] at hF
    exact .two (decide (d = 1)) a b (by omega) hF

theorem st_swap {m : ℕ} {S S1 S2 : Finset ℕ} {d1 a1 b1 d2 a2 b2 : ℕ}
    (h1 : St m S S1 d1 a1 b1) (h2 : St m S1 S2 d2 a2 b2)
    (ha : a2 ≠ mvv m d1 a1 b1) (hb : b2 ≠ mvv m d1 a1 b1) :
    ∃ S1', St m S S1' d2 a2 b2 ∧ St m S1' S2 d1 a1 b1 := by
  classical
  obtain ⟨U1, hS, hS1, hc1⟩ := h1
  obtain ⟨U2, hS1', hS2, hc2⟩ := h2
  generalize hv1 : mvv m d1 a1 b1 = v1 at hS1 ha hb
  generalize hv2 : mvv m d2 a2 b2 = v2 at hS2
  have mS : ∀ x, x ∈ S ↔ x = a1 ∨ x = b1 ∨ x ∈ U1 := fun x => by rw [hS]; simp
  have mS1 : ∀ x, x ∈ S1 ↔ x = v1 ∨ x ∈ U1 := fun x => by rw [hS1]; simp
  have mS1' : ∀ x, x ∈ S1 ↔ x = a2 ∨ x = b2 ∨ x ∈ U2 := fun x => by rw [hS1']; simp
  have mS2 : ∀ x, x ∈ S2 ↔ x = v2 ∨ x ∈ U2 := fun x => by rw [hS2]; simp
  have ha2S : a2 ∈ S := by
    have h := (mS1' a2).2 (Or.inl rfl)
    rcases (mS1 a2).1 h with h | h
    · exact absurd h ha
    · exact (mS a2).2 (Or.inr (Or.inr h))
  have hb2S : b2 ∈ S := by
    have h := (mS1' b2).2 (Or.inr (Or.inl rfl))
    rcases (mS1 b2).1 h with h | h
    · exact absurd h hb
    · exact (mS b2).2 (Or.inr (Or.inr h))
  have hv1U2 : v1 ∈ U2 := by
    rcases (mS1' v1).1 ((mS1 v1).2 (Or.inl rfl)) with h | h | h
    · exact absurd h.symm ha
    · exact absurd h.symm hb
    · exact h
  let U2' : Finset ℕ := S.filter (fun x => x ≠ a2 ∧ x ≠ b2) ∪
    ({a2, b2} : Finset ℕ).filter (fun x => x = a1 ∨ x = b1 ∨ x ∈ S2)
  let U1' : Finset ℕ := (insert v2 U2').filter (fun x => x ≠ a1 ∧ x ≠ b1) ∪
    ({a1, b1} : Finset ℕ).filter (fun x => x ∈ S2)
  have mU2' : ∀ x, x ∈ U2' ↔ (x ∈ S ∧ x ≠ a2 ∧ x ≠ b2) ∨ ((x = a2 ∨ x = b2) ∧ (x = a1 ∨ x = b1 ∨ x ∈ S2)) := by
    intro x; simp [U2']
  have mU1' : ∀ x, x ∈ U1' ↔ ((x = v2 ∨ x ∈ U2') ∧ x ≠ a1 ∧ x ≠ b1) ∨ ((x = a1 ∨ x = b1) ∧ x ∈ S2) := by
    intro x; simp [U1']
  have ha1 : a1 ∈ insert v2 U2' := by
    rw [Finset.mem_insert, mU2']
    by_cases h : a1 = a2 ∨ a1 = b2
    · exact Or.inr (Or.inr ⟨h, Or.inl rfl⟩)
    · push Not at h
      exact Or.inr (Or.inl ⟨(mS a1).2 (Or.inl rfl), h.1, h.2⟩)
  have hb1 : b1 ∈ insert v2 U2' := by
    rw [Finset.mem_insert, mU2']
    by_cases h : b1 = a2 ∨ b1 = b2
    · exact Or.inr (Or.inr ⟨h, Or.inr (Or.inl rfl)⟩)
    · push Not at h
      exact Or.inr (Or.inl ⟨(mS b1).2 (Or.inr (Or.inl rfl)), h.1, h.2⟩)
  refine ⟨insert v2 U2', ⟨U2', ?_, by rw [hv2], hc2⟩, ⟨U1', ?_, ?_, hc1⟩⟩
  · ext x
    rw [Finset.mem_insert, Finset.mem_insert, mU2']
    constructor
    · intro hx
      by_cases h1 : x = a2
      · exact Or.inl h1
      · by_cases h2 : x = b2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl ⟨hx, h1, h2⟩))
    · rintro (rfl | rfl | ⟨hx, _, _⟩ | ⟨rfl | rfl, _⟩)
      · exact ha2S
      · exact hb2S
      · exact hx
      · exact ha2S
      · exact hb2S
  · ext x
    rw [show x ∈ insert a1 (insert b1 U1') ↔ x = a1 ∨ x = b1 ∨ x ∈ U1' by simp, mU1']
    constructor
    · intro hx
      by_cases h1 : x = a1
      · exact Or.inl h1
      · by_cases h2 : x = b1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl ⟨(Finset.mem_insert.1 hx), h1, h2⟩))
    · rintro (rfl | rfl | ⟨hx, _, _⟩ | ⟨rfl | rfl, _⟩)
      · exact ha1
      · exact hb1
      · exact Finset.mem_insert.2 hx
      · exact ha1
      · exact hb1
  · ext x
    rw [hv1, Finset.mem_insert, mU1']
    constructor
    · intro hx
      by_cases hx1 : x = v1
      · exact Or.inl hx1
      · right
        by_cases hab : x = a1 ∨ x = b1
        · exact Or.inr ⟨hab, hx⟩
        · push Not at hab
          refine Or.inl ⟨?_, hab.1, hab.2⟩
          rcases (mS2 x).1 hx with hx' | hx'
          · exact Or.inl hx'
          · right
            rw [mU2']
            have hxS1 : x ∈ S1 := (mS1' x).2 (Or.inr (Or.inr hx'))
            have hxU1 : x ∈ U1 := ((mS1 x).1 hxS1).resolve_left hx1
            have hxS : x ∈ S := (mS x).2 (Or.inr (Or.inr hxU1))
            by_cases h2 : x = a2 ∨ x = b2
            · exact Or.inr ⟨h2, Or.inr (Or.inr hx)⟩
            · push Not at h2
              exact Or.inl ⟨hxS, h2.1, h2.2⟩
    · rintro (rfl | ⟨⟨rfl | hx, h1, h2⟩ | ⟨_, hx⟩⟩)
      · exact (mS2 _).2 (Or.inr hv1U2)
      · exact (mS2 _).2 (Or.inl rfl)
      · rw [mU2'] at hx
        rcases hx with ⟨hxS, h3, h4⟩ | ⟨_, hx⟩
        · rcases (mS x).1 hxS with rfl | rfl | hxU1
          · exact absurd rfl h1
          · exact absurd rfl h2
          · have hxS1 : x ∈ S1 := (mS1 x).2 (Or.inr hxU1)
            rcases (mS1' x).1 hxS1 with rfl | rfl | hx2
            · exact absurd rfl h3
            · exact absurd rfl h4
            · exact (mS2 x).2 (Or.inr hx2)
        · rcases hx with rfl | rfl | hx
          · exact absurd rfl h1
          · exact absurd rfl h2
          · exact hx
      · exact hx

theorem klt_total {d a b d' a' b' : ℕ} (h : klt d a b d' a' b' = false) (hne : ¬ (d = d' ∧ a = a' ∧ b = b')) :
    klt d' a' b' d a b = true := by
  simp only [klt, Bool.or_eq_false_iff, Bool.and_eq_false_iff, nat_beq_false, nat_blt_false] at h
  simp only [klt, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq]
  omega

theorem fm_min {m T k t : ℕ} {S : Finset ℕ} (h : ∃ d a b, FMv m T k t S d a b) :
    ∃ d a b, FMv m T k t S d a b ∧ ∀ d' a' b', FMv m T k t S d' a' b' → klt d' a' b' d a b = false := by
  classical
  have hA : ∃ a, ∃ d b, FMv m T k t S d a b := by
    obtain ⟨d, a, b, h⟩ := h; exact ⟨a, d, b, h⟩
  have hB : ∃ b, ∃ d, FMv m T k t S d (Nat.find hA) b := by
    obtain ⟨d, b, h⟩ := Nat.find_spec hA; exact ⟨b, d, h⟩
  have hD : ∃ d, FMv m T k t S d (Nat.find hA) (Nat.find hB) := Nat.find_spec hB
  refine ⟨Nat.find hD, Nat.find hA, Nat.find hB, Nat.find_spec hD, ?_⟩
  intro d' a' b' h'
  simp only [klt, Bool.or_eq_false_iff, Bool.and_eq_false_iff, nat_beq_false, nat_blt_false]
  have e1 : Nat.find hA ≤ a' := Nat.find_min' hA ⟨d', b', h'⟩
  refine ⟨by omega, ?_⟩
  by_cases ea : a' = Nat.find hA
  · right
    have h'' : FMv m T k t S d' (Nat.find hA) b' := ea ▸ h'
    have e2 : Nat.find hB ≤ b' := Nat.find_min' hB ⟨d', h''⟩
    refine ⟨by omega, ?_⟩
    by_cases eb : b' = Nat.find hB
    · right
      have h3 : FMv m T k t S d' (Nat.find hA) (Nat.find hB) := eb ▸ h''
      have e3 : Nat.find hD ≤ d' := Nat.find_min' hD h3
      omega
    · left; exact eb
  · left; exact ea

def Inv (m T k t : ℕ) (S : Finset ℕ) (pr : ℕ × ℕ × ℕ × ℕ) : Prop :=
  pr.1 ≠ 0 → pr.1 ∈ S ∧ pr.1 = mvv m pr.2.1 pr.2.2.1 pr.2.2.2 ∧
    ∀ k' d a b, k = k' + 1 → FMv m T k' t S d a b → a ≠ pr.1 → b ≠ pr.1 →
      klt d a b pr.2.1 pr.2.2.1 pr.2.2.2 = false

theorem inv_child {m T k t : ℕ} {S S1 : Finset ℕ} {d1 a1 b1 : ℕ} (hst : St m S S1 d1 a1 b1)
    (hdt : dt d1 ≤ t)
    (hmin : ∀ d' a' b', FMv m T k t S d' a' b' → klt d' a' b' d1 a1 b1 = false) :
    Inv m T k (t - dt d1) S1 (mvv m d1 a1 b1, d1, a1, b1) := by
  intro _
  obtain ⟨U, hS, hS1, hc⟩ := hst
  refine ⟨by rw [hS1]; exact Finset.mem_insert_self _ _, rfl, ?_⟩
  intro k' d a b hk hfm ha hb
  obtain ⟨S2, hst2, hdt2, hF2⟩ := hfm
  by_contra hlt
  simp only [Bool.not_eq_false] at hlt
  obtain ⟨S1', hs1, hs2⟩ := st_swap ⟨U, hS, hS1, hc⟩ hst2 ha hb
  have hfm' : FMv m T k t S d a b := by
    refine ⟨S1', hs1, ?_, ?_⟩
    · simp only [dt] at hdt hdt2 ⊢; split_ifs at hdt hdt2 ⊢ <;> omega
    · subst hk
      refine fm_fr ⟨S2, hs2, ?_, ?_⟩
      · simp only [dt] at hdt hdt2 ⊢; split_ifs at hdt hdt2 ⊢ <;> omega
      · have e : t - dt d - dt d1 = t - dt d1 - dt d := by omega
        rw [e]; exact hF2
  have := hmin d a b hfm'
  rw [this] at hlt
  exact Bool.false_ne_true hlt

def RF (m T : ℕ) (R : List (ℕ × ℕ × ℕ)) (B : Finset ℕ) : Prop :=
  ∀ e ∈ R, 1 ≤ e.2.2 ∧ e.2.2 ≤ e.2.1 ∧ e.1 &&& m = e.1 ∧
    (∀ q < e.2.1, ¬ Rch e.1 (T &&& e.1) q 0 (Cl e.1 (Im e.1 B))) ∧
    (∀ q < e.2.2, ¬ Rch e.1 (T &&& e.1) q 1 (Cl e.1 (Im e.1 B)))

def BInv (T : ℕ) (R : List (ℕ × ℕ × ℕ)) (t : ℕ) (nz : List ℕ) (S B : Finset ℕ) : Prop :=
  nz.length = R.length ∧
  ∀ e ∈ R.zip nz, t + e.2 % 2 ≤ 1 ∧
    ∀ q b, b ≤ t → Rch e.1.1 (T &&& e.1.1) q b (Cl e.1.1 (Im e.1.1 S)) →
      Rch e.1.1 (T &&& e.1.1) (q + e.2 / 2) (b + e.2 % 2) (Cl e.1.1 (Im e.1.1 B))

theorem zip_upd (v : ℕ) (l : List ℕ) : ∀ (R : List (ℕ × ℕ × ℕ)) (nz : List ℕ), nz.length = R.length →
    R.zip (upd R v l nz) = (R.zip nz).map (fun e => (e.1, if trivz e.1.1 v l = true then e.2 else e.2 + 2))
  | [], _, _ => by simp [upd]
  | r :: R, [], h => by simp at h
  | r :: R, n :: nz, h => by
    have ih := zip_upd v l R nz (by simpa using h)
    simp only [upd, List.zip_cons_cons, List.map_cons] at ih ⊢
    rw [ih]

theorem zip_updN (v : ℕ) (l : List ℕ) : ∀ (R : List (ℕ × ℕ × ℕ)) (nz : List ℕ), nz.length = R.length →
    R.zip (updN R v l nz) = (R.zip nz).map (fun e => (e.1, if trivz e.1.1 v l = true then e.2 else e.2 + 3))
  | [], _, _ => by simp [updN]
  | r :: R, [], h => by simp at h
  | r :: R, n :: nz, h => by
    have ih := zip_updN v l R nz (by simpa using h)
    simp only [updN, List.zip_cons_cons, List.map_cons] at ih ⊢
    rw [ih]

theorem zip_zero : ∀ (R : List (ℕ × ℕ × ℕ)) (e : (ℕ × ℕ × ℕ) × ℕ), e ∈ R.zip (R.map fun _ => 0) → e.2 = 0
  | [], e, h => by simp at h
  | r :: R, e, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact zip_zero R e h

theorem binv_root {T t : ℕ} (ht : t ≤ 1) {R : List (ℕ × ℕ × ℕ)} {S B : Finset ℕ} (h : S ⊆ B) :
    BInv T R t (R.map fun _ => 0) S B := by
  refine ⟨by simp, ?_⟩
  intro e he
  rw [zip_zero R e he]
  refine ⟨by omega, ?_⟩
  intro q b _ hr
  simp only [Nat.zero_div, Nat.add_zero, Nat.zero_mod]
  refine hr.mono le_rfl le_rfl ?_
  intro x hx
  rcases mem_ClIm.1 hx with ⟨w, hw, rfl⟩ | h0 | h1
  · exact mem_ClIm.2 (Or.inl ⟨w, h hw, rfl⟩)
  · exact Or.inr (Or.inl h0)
  · exact Or.inr (Or.inr h1)

theorem binv_childB {T v t : ℕ} {R : List (ℕ × ℕ × ℕ)} {nz l : List ℕ} {S S' B : Finset ℕ}
    (hB : BInv T R t nz S B) (hl : l.toFinset = S) (hsub : S' ⊆ insert v S)
    (hstep : ∀ e ∈ R, ∀ q b, Rch e.1 (T &&& e.1) q b (insert (v &&& e.1) (Cl e.1 (Im e.1 S))) →
      Rch e.1 (T &&& e.1) (q + 1) b (Cl e.1 (Im e.1 S))) :
    BInv T R t (upd R v l nz) S' B := by
  obtain ⟨hlen, hB⟩ := hB
  refine ⟨len_upd v l R nz hlen, ?_⟩
  intro e he
  rw [zip_upd v l R nz hlen, List.mem_map] at he
  obtain ⟨⟨r, n⟩, hrn, rfl⟩ := he
  have hrR : r ∈ R := (List.of_mem_zip hrn).1
  obtain ⟨hte, hb_imp⟩ := hB (r, n) hrn
  have hsub' : Cl r.1 (Im r.1 S') ⊆ insert (v &&& r.1) (Cl r.1 (Im r.1 S)) := by
    intro x hx
    rcases mem_ClIm.1 hx with ⟨w, hw, rfl⟩ | h0 | h1
    · rcases Finset.mem_insert.1 (hsub hw) with rfl | hw'
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (mem_ClIm.2 (Or.inl ⟨w, hw', rfl⟩))
    · exact Set.mem_insert_of_mem _ (Or.inr (Or.inl h0))
    · exact Set.mem_insert_of_mem _ (Or.inr (Or.inr h1))
  dsimp only
  split_ifs with htr
  · refine ⟨hte, ?_⟩
    intro q b hb hr
    have hvin : v &&& r.1 ∈ Cl r.1 (Im r.1 S) := by
      simp only [trivz, Bool.or_eq_true, Nat.beq_eq, List.any_eq_true] at htr
      rcases htr with (h0 | h1) | ⟨w, hw, hwe⟩
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr h1)
      · exact mem_ClIm.2 (Or.inl ⟨w, by rw [← hl]; exact List.mem_toFinset.2 hw, hwe⟩)
    refine hb_imp q b hb (hr.mono le_rfl le_rfl ?_)
    intro x hx
    rcases hsub' hx with rfl | hx'
    · exact hvin
    · exact hx'
  · have hmod : (n + 2) % 2 = n % 2 := by omega
    have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
    refine ⟨by omega, ?_⟩
    intro q b hb hr
    have h2 := hb_imp (q + 1) b hb (hstep r hrR q b (hr.mono le_rfl le_rfl hsub'))
    rw [hmod, hdiv]
    refine h2.mono (by omega) le_rfl Set.Subset.rfl

theorem binv_childN {T v s : ℕ} {R : List (ℕ × ℕ × ℕ)} {nz l : List ℕ} {S S' B : Finset ℕ}
    (hB : BInv T R (s + 1) nz S B) (hl : l.toFinset = S) (hsub : S' ⊆ insert v S)
    (hstep : ∀ e ∈ R, ∀ q b, Rch e.1 (T &&& e.1) q b (insert (v &&& e.1) (Cl e.1 (Im e.1 S))) →
      Rch e.1 (T &&& e.1) (q + 1) (b + 1) (Cl e.1 (Im e.1 S))) :
    BInv T R s (updN R v l nz) S' B := by
  obtain ⟨hlen, hB⟩ := hB
  refine ⟨len_updN v l R nz hlen, ?_⟩
  intro e he
  rw [zip_updN v l R nz hlen, List.mem_map] at he
  obtain ⟨⟨r, n⟩, hrn, rfl⟩ := he
  have hrR : r ∈ R := (List.of_mem_zip hrn).1
  obtain ⟨hte, hb_imp⟩ := hB (r, n) hrn
  dsimp only at hte hb_imp
  have hs0 : s = 0 := by omega
  have hn0 : n % 2 = 0 := by omega
  have hsub' : Cl r.1 (Im r.1 S') ⊆ insert (v &&& r.1) (Cl r.1 (Im r.1 S)) := by
    intro x hx
    rcases mem_ClIm.1 hx with ⟨w, hw, rfl⟩ | h0 | h1
    · rcases Finset.mem_insert.1 (hsub hw) with rfl | hw'
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (mem_ClIm.2 (Or.inl ⟨w, hw', rfl⟩))
    · exact Set.mem_insert_of_mem _ (Or.inr (Or.inl h0))
    · exact Set.mem_insert_of_mem _ (Or.inr (Or.inr h1))
  dsimp only
  split_ifs with htr
  · refine ⟨by omega, ?_⟩
    intro q b hb hr
    have hvin : v &&& r.1 ∈ Cl r.1 (Im r.1 S) := by
      simp only [trivz, Bool.or_eq_true, Nat.beq_eq, List.any_eq_true] at htr
      rcases htr with (h0 | h1) | ⟨w, hw, hwe⟩
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr h1)
      · exact mem_ClIm.2 (Or.inl ⟨w, by rw [← hl]; exact List.mem_toFinset.2 hw, hwe⟩)
    refine hb_imp q b (by omega) (hr.mono le_rfl le_rfl ?_)
    intro x hx
    rcases hsub' hx with rfl | hx'
    · exact hvin
    · exact hx'
  · have hmod : (n + 3) % 2 = 1 := by omega
    have hdiv : (n + 3) / 2 = n / 2 + 1 := by omega
    refine ⟨by omega, ?_⟩
    intro q b hb hr
    have h2 := hb_imp (q + 1) (b + 1) (by omega) (hstep r hrR q b (hr.mono le_rfl le_rfl hsub'))
    rw [hmod, hdiv]
    rw [hn0, Nat.add_zero] at h2
    refine h2.mono (by omega) le_rfl Set.Subset.rfl

theorem czc_card {z : ℕ} {l : List ℕ} {S : Finset ℕ} (hl : l.Nodup) (hS : l.toFinset = S) :
    czc z l = (S.filter fun w => cstz z w = true).card := by
  rw [← hS, ← List.toFinset_filter, List.toFinset_card_of_nodup (hl.filter _), czc, List.countP_eq_length_filter]

theorem bok_ok {m T k t : ℕ} {R : List (ℕ × ℕ × ℕ)} {nz l : List ℕ} {B : Finset ℕ}
    (hRF : RF m T R B) (hB : BInv T R t nz l.toFinset B) (hl : l.Nodup)
    (hF : Fr m T (k + 1) t l.toFinset) (hmin : ∀ q < k + 1, ¬ Rch m T q t (Cl m l.toFinset)) :
    bok R (k + 1) t l nz = true := by
  rw [bok, List.all_eq_true]
  intro e he
  have hrR : e.1 ∈ R := (List.of_mem_zip he).1
  obtain ⟨hL1, hL01, hz, himp0, himp1⟩ := hRF e.1 hrR
  have hT0 : T &&& e.1.1 ≠ 0 := by
    intro h; exact himp0 0 (by omega) (.fin (by rw [h]; exact Or.inr (Or.inl rfl)))
  have hT1 : T &&& e.1.1 ≠ e.1.1 := by
    intro h; exact himp0 0 (by omega) (.fin (by rw [h]; exact Or.inr (Or.inr rfl)))
  obtain ⟨q, hq, hr⟩ := proj hz hT0 hT1 hF hmin
  obtain ⟨hte, hb_imp⟩ := hB.2 e he
  have h2 := hb_imp q t le_rfl hr
  have hreq : (if Nat.beq t 0 && Nat.beq (e.2 % 2) 0 then e.1.2.1 else e.1.2.2) ≤ q + e.2 / 2 := by
    by_cases hc : (Nat.beq t 0 && Nat.beq (e.2 % 2) 0) = true
    · simp only [hc, ite_true]
      simp only [Bool.and_eq_true, Nat.beq_eq] at hc
      have h0 : t + e.2 % 2 = 0 := by omega
      rw [h0] at h2
      by_contra hlt
      exact himp0 _ (by omega) h2
    · simp only [hc, Bool.false_eq_true, ite_false]
      by_contra hlt
      exact himp1 _ (by omega) (h2.mono le_rfl (by omega) Set.Subset.rfl)
  rw [czc_card hl rfl]
  simp only [Nat.ble_eq]
  omega

theorem bop_two_mem (d1 d2 : Bool) (x y a b : ℕ)
    (ha : a = bop d1 x y ∨ a = x ∨ a = y)
    (hb : b = bop d1 x y ∨ b = x ∨ b = y) :
    bop d2 a b = x ∨ bop d2 a b = y ∨ bop d2 a b = x &&& y ∨ bop d2 a b = x ||| y := by
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb] <;> cases d1 <;> cases d2 <;>
    (first
      | (left; apply Nat.eq_of_testBit_eq; intro i;
          simp only [bop, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or];
          all_goals (cases Nat.testBit x i <;> cases Nat.testBit y i <;> rfl))
      | (right; left; apply Nat.eq_of_testBit_eq; intro i;
          simp only [bop, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or];
          all_goals (cases Nat.testBit x i <;> cases Nat.testBit y i <;> rfl))
      | (right; right; left; apply Nat.eq_of_testBit_eq; intro i;
          simp only [bop, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or];
          all_goals (cases Nat.testBit x i <;> cases Nat.testBit y i <;> rfl))
      | (right; right; right; apply Nat.eq_of_testBit_eq; intro i;
          simp only [bop, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or];
          all_goals (cases Nat.testBit x i <;> cases Nat.testBit y i <;> rfl)))

theorem chk2p_ne {T a b c : ℕ} (h : chk2p T a b c = false) (d1 d2 : Bool) :
    bop d1 a b ≠ T ∧ bop d2 (bop d1 a b) c ≠ T := by
  simp only [chk2p, Bool.or_eq_false_iff, nat_beq_false] at h
  cases d1 <;> cases d2 <;> simp only [bop, Bool.false_eq_true, ite_false, ite_true]
  · exact ⟨h.1.1.1.1.1, h.1.1.1.2⟩
  · exact ⟨h.1.1.1.1.1, h.1.1.2⟩
  · exact ⟨h.1.1.1.1.2, h.1.2⟩
  · exact ⟨h.1.1.1.1.2, h.2⟩

theorem srch2_pair {T p q s a1 b1 r : ℕ} {d1 d2 : Bool}
    (hp : p ≠ T) (hq : q ≠ T) (hcp : chk2p T p q s = false)
    (hab : (a1 = p ∧ b1 = q) ∨ (a1 = q ∧ b1 = p))
    (hr : r = p ∨ r = q ∨ r = s)
    (hT : bop d2 (bop d1 a1 b1) r = T) : False := by
  have hbop1 : bop d1 a1 b1 = bop d1 p q := by
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact bop_comm d1 q p
  rw [hbop1] at hT
  rcases hr with hr | hr | hr
  · have hm := bop_two_mem d1 d2 p q (bop d1 p q) r (Or.inl rfl) (Or.inr (Or.inl hr))
    rw [hT] at hm
    rcases hm with hm | hm | hm | hm
    · exact hp hm.symm
    · exact hq hm.symm
    · exact (chk2p_ne hcp false false).1 hm.symm
    · exact (chk2p_ne hcp true false).1 hm.symm
  · have hm := bop_two_mem d1 d2 p q (bop d1 p q) r (Or.inl rfl) (Or.inr (Or.inr hr))
    rw [hT] at hm
    rcases hm with hm | hm | hm | hm
    · exact hp hm.symm
    · exact hq hm.symm
    · exact (chk2p_ne hcp false false).1 hm.symm
    · exact (chk2p_ne hcp true false).1 hm.symm
  · rw [hr] at hT
    exact (chk2p_ne hcp d1 d2).2 hT

theorem srch2_three {T x y z a1 b1 r : ℕ} {d1 d2 : Bool}
    (hs : srch2 T [x, y, z] = true)
    (hnot : ∀ w ∈ ([x, y, z] : List ℕ), w ≠ T)
    (ha1 : a1 ∈ ([x, y, z] : List ℕ)) (hb1 : b1 ∈ ([x, y, z] : List ℕ)) (hab1 : a1 ≠ b1)
    (hr : r ∈ ([x, y, z] : List ℕ)) (hT : bop d2 (bop d1 a1 b1) r = T) : False := by
  simp only [srch2, Bool.not_eq_true', Bool.or_eq_false_iff] at hs
  have hx : x ≠ T := hnot x (by simp)
  have hy : y ≠ T := hnot y (by simp)
  have hz : z ≠ T := hnot z (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha1 hb1 hr
  rcases ha1 with ha | ha | ha <;> rcases hb1 with hb | hb | hb
  · exact hab1 (ha.trans hb.symm)
  · exact srch2_pair hx hy hs.1.1 (Or.inl ⟨ha, hb⟩) hr hT
  · exact srch2_pair hx hz hs.1.2 (Or.inl ⟨ha, hb⟩) (by rcases hr with h | h | h <;> simp [h]) hT
  · exact srch2_pair hx hy hs.1.1 (Or.inr ⟨ha, hb⟩) hr hT
  · exact hab1 (ha.trans hb.symm)
  · exact srch2_pair hy hz hs.2 (Or.inl ⟨ha, hb⟩) (by rcases hr with h | h | h <;> simp [h]) hT
  · exact srch2_pair hx hz hs.1.2 (Or.inr ⟨ha, hb⟩) (by rcases hr with h | h | h <;> simp [h]) hT
  · exact srch2_pair hy hz hs.2 (Or.inr ⟨ha, hb⟩) (by rcases hr with h | h | h <;> simp [h]) hT
  · exact hab1 (ha.trans hb.symm)

theorem srch_sound {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ × ℕ)} {B : Finset ℕ}
    (hT1 : ∀ p ∈ ones, T.testBit p = true)
    (hT0 : ∀ q, zers.testBit q = true → T.testBit q = false)
    (hm1 : ∀ p ∈ ones, m.testBit p = true)
    (hm0 : ∀ q, zers.testBit q = true → m.testBit q = true)
    (hRF : RF m T R B) :
    ∀ (k t : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ), t ≤ 1 → l.Nodup →
      srch m T ones zers R k t l pr nz = true → Inv m T k t l.toFinset pr → BInv T R t nz l.toFinset B →
      ¬ (Fr m T k t l.toFinset ∧ ∀ q < k, ¬ Rch m T q t (Cl m l.toFinset)) := by
  intro k
  induction k with
  | zero =>
    intro t l pr nz _ hl hs _ _ ⟨hF, _⟩
    have e : srch m T ones zers R 0 t l pr nz = !(Nat.beq t 0 && isT T l) := rfl
    rw [e] at hs
    unfold Fr at hF
    obtain ⟨rfl, hS⟩ := hF
    have hl1 : l = [T] := nodup_single hl hS
    subst hl1
    simp [isT] at hs
  | succ k ih =>
    intro t l pr nz ht1 hl hs hinv hB ⟨hF, hmin⟩
    by_cases hk0 : k = 0 ∧ t = 0
    · obtain ⟨rfl, rfl⟩ := hk0
      have e1 : srch m T ones zers R 1 0 l pr nz = srch1 T l := by simp [srch]
      rw [e1] at hs
      unfold Fr at hF
      rcases hF with ⟨s, a, U, ht, _, _⟩ | ⟨d, a, b, U, hab, hS, hF0⟩
      · omega
      · unfold Fr at hF0
        obtain ⟨_, hU⟩ := hF0
        have hTU : T ∈ insert (bop d a b) U := by rw [hU]; exact Finset.mem_singleton_self T
        have hbop : bop d a b = T := by
          rcases Finset.mem_insert.1 hTU with h | h
          · exact h.symm
          · exfalso
            refine hmin 0 (by omega) (.fin (Or.inl ?_))
            rw [hS]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
        have hU0 : U = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro x hx
          have hxm : x ∈ insert (bop d a b) U := Finset.mem_insert_of_mem hx
          rw [hU, Finset.mem_singleton] at hxm
          subst hxm
          refine hmin 0 (by omega) (.fin (Or.inl ?_))
          rw [hS]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
        subst hU0
        have hl2 : l.length = 2 := by
          have hc := List.toFinset_card_of_nodup hl
          rw [hS] at hc
          simp [hab] at hc
          exact hc.symm
        rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩
        · simp at hl2
        · simp at hl2
        · have hxS : x ∈ ([x, y] : List ℕ).toFinset := by simp
          have hyS : y ∈ ([x, y] : List ℕ).toFinset := by simp
          rw [hS] at hxS hyS
          have hxy : x ≠ y := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hl
            exact hl.1
          have heq : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
            simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hxS hyS
            rcases hxS with rfl | rfl <;> rcases hyS with rfl | rfl
            · exact absurd rfl hxy
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact absurd rfl hxy
          have hbx : bop d x y = T := by
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hbop
            · rw [bop_comm]; exact hbop
          cases d <;> simp only [srch1, bop, Bool.false_eq_true, ite_true, ite_false,
            Bool.not_eq_true', Bool.or_eq_false_iff, nat_beq_false] at hs hbx <;> simp_all
        · simp at hl2
    by_cases hk1 : k = 0 ∧ t = 1
    · obtain ⟨rfl, rfl⟩ := hk1
      have e1 : srch m T ones zers R 1 1 l pr nz = srch1N m T l := by simp [srch]
      rw [e1] at hs
      unfold Fr at hF
      rcases hF with ⟨s, a, U, ht, hS, hF0⟩ | ⟨d, a, b, U, hab, hS, hF0⟩
      · have hs0 : s = 0 := by omega
        subst hs0
        unfold Fr at hF0
        obtain ⟨_, hU⟩ := hF0
        have hTU : T ∈ insert (a ^^^ m) U := by rw [hU]; exact Finset.mem_singleton_self T
        have hneg : a ^^^ m = T := by
          rcases Finset.mem_insert.1 hTU with h | h
          · exact h.symm
          · exfalso
            refine hmin 0 (by omega) (.fin (Or.inl ?_))
            rw [hS]; exact Finset.mem_insert_of_mem h
        have hU0 : U = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro x hx
          have hxm : x ∈ insert (a ^^^ m) U := Finset.mem_insert_of_mem hx
          rw [hU, Finset.mem_singleton] at hxm
          subst hxm
          refine hmin 0 (by omega) (.fin (Or.inl ?_))
          rw [hS]; exact Finset.mem_insert_of_mem hx
        subst hU0
        have hl1 : l.length = 1 := by
          have hc := List.toFinset_card_of_nodup hl
          rw [hS] at hc
          simpa using hc.symm
        rcases l with _ | ⟨x, _ | ⟨y, _⟩⟩
        · simp at hl1
        · have hxS : x ∈ ([x] : List ℕ).toFinset := by simp
          rw [hS] at hxS
          simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hxS
          subst hxS
          simp [srch1N, nat_beq_false] at hs
          exact hs hneg
        · simp at hl1
      · unfold Fr at hF0; exact absurd hF0.1 (by omega)
    by_cases hk2 : k = 1 ∧ t = 0
    · obtain ⟨rfl, rfl⟩ := hk2
      have hsz := fr_size hF hmin
      rw [List.toFinset_card_of_nodup hl] at hsz
      have e2 : srch m T ones zers R 2 0 l pr nz = srch2 T l := rfl
      rw [e2] at hs
      unfold Fr at hF
      rcases hF with ⟨s, a, U, ht, _, _⟩ | ⟨d1, a1, b1, U1, hab1, hlS, hF1⟩
      · omega
      · have hmin1 : ¬Rch m T 0 0 (Cl m (insert (bop d1 a1 b1) U1)) :=
          (fresh_two (by simpa [← hlS] using hmin) hF1).2 0 Nat.zero_lt_one
        unfold Fr at hF1
        rcases hF1 with ⟨s, a, U, ht, _, _⟩ | ⟨d2, a2, b2, U2, hab2, hU1, hF0⟩
        · omega
        · unfold Fr at hF0
          obtain ⟨_, hU2eq⟩ := hF0
          have hTU2 : T ∈ insert (bop d2 a2 b2) U2 := by rw [hU2eq]; exact Finset.mem_singleton_self T
          have hbop2 : bop d2 a2 b2 = T := by
            rcases Finset.mem_insert.1 hTU2 with h | h
            · exact h.symm
            · exact absurd (.fin (Or.inl (by rw [hU1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))) hmin1
          have hU2e : U2 = ∅ := by
            apply Finset.eq_empty_of_forall_notMem
            intro x hx
            have hxm : x ∈ insert (bop d2 a2 b2) U2 := Finset.mem_insert_of_mem hx
            rw [hU2eq, Finset.mem_singleton] at hxm
            subst hxm
            exact hmin1 (.fin (Or.inl (by rw [hU1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))))
          subst hU2e
          have hU1_eq : insert (bop d1 a1 b1) U1 = {a2, b2} := by simpa using hU1
          have ha1l : a1 ∈ l := List.mem_toFinset.1 (by rw [hlS]; exact Finset.mem_insert_self _ _)
          have hb1l : b1 ∈ l := List.mem_toFinset.1 (by rw [hlS]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          have hnot_in_l : ∀ w ∈ l, w ≠ T := fun w hw e =>
            hmin 0 (by omega) (.fin (Or.inl (e ▸ List.mem_toFinset.2 hw)))
          rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, l'⟩⟩⟩⟩
          · simp at ha1l
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha1l hb1l
            exact hab1 (ha1l.trans hb1l.symm)
          · have hxy : x ≠ y := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hl; exact hl.1
            have ha2m : a2 = bop d1 x y ∨ a2 = x ∨ a2 = y := by
              have hmem : a2 ∈ insert (bop d1 a1 b1) U1 := by rw [hU1_eq]; exact Finset.mem_insert_self _ _
              rcases Finset.mem_insert.1 hmem with rfl | hmem
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha1l hb1l
                rcases ha1l with ha1l | ha1l <;> rcases hb1l with hb1l | hb1l <;> rw [ha1l, hb1l]
                · exact absurd (ha1l.trans hb1l.symm) hab1
                · exact Or.inl rfl
                · exact Or.inl (bop_comm d1 y x)
                · exact absurd (ha1l.trans hb1l.symm) hab1
              · have hu : a2 ∈ ([x, y] : List ℕ).toFinset := by
                  rw [hlS]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmem)
                exact Or.inr (by simpa using hu)
            have hb2m : b2 = bop d1 x y ∨ b2 = x ∨ b2 = y := by
              have hmem : b2 ∈ insert (bop d1 a1 b1) U1 := by rw [hU1_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              rcases Finset.mem_insert.1 hmem with rfl | hmem
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha1l hb1l
                rcases ha1l with ha1l | ha1l <;> rcases hb1l with hb1l | hb1l <;> rw [ha1l, hb1l]
                · exact absurd (ha1l.trans hb1l.symm) hab1
                · exact Or.inl rfl
                · exact Or.inl (bop_comm d1 y x)
                · exact absurd (ha1l.trans hb1l.symm) hab1
              · have hu : b2 ∈ ([x, y] : List ℕ).toFinset := by
                  rw [hlS]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmem)
                exact Or.inr (by simpa using hu)
            have hTmem := bop_two_mem d1 d2 x y a2 b2 ha2m hb2m
            rw [hbop2] at hTmem
            simp only [srch2, Bool.not_eq_true', Bool.or_eq_false_iff, nat_beq_false] at hs
            rcases hTmem with h | h | h | h
            · exact hnot_in_l x (by simp) h.symm
            · exact hnot_in_l y (by simp) h.symm
            · exact hs.1 h.symm
            · exact hs.2 h.symm
          · have hv_mem : bop d1 a1 b1 ∈ ({a2, b2} : Finset ℕ) := by rw [← hU1_eq]; exact Finset.mem_insert_self _ _
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
            have hex2 : ∃ r ∈ U1, (bop d1 a1 b1 = a2 ∧ r = b2) ∨ (bop d1 a1 b1 = b2 ∧ r = a2) := by
              rcases hv_mem with h | h
              · have hb2U : b2 ∈ U1 := by
                  have hm : b2 ∈ insert (bop d1 a1 b1) U1 := by rw [hU1_eq]; simp
                  rcases Finset.mem_insert.1 hm with h' | h'
                  · exact absurd (h'.trans h).symm hab2
                  · exact h'
                exact ⟨b2, hb2U, Or.inl ⟨h, rfl⟩⟩
              · have ha2U : a2 ∈ U1 := by
                  have hm : a2 ∈ insert (bop d1 a1 b1) U1 := by rw [hU1_eq]; simp
                  rcases Finset.mem_insert.1 hm with h' | h'
                  · exact absurd (h'.trans h) hab2
                  · exact h'
                exact ⟨a2, ha2U, Or.inr ⟨h, rfl⟩⟩
            obtain ⟨r, hrU, hr_eq⟩ := hex2
            have hT_form : bop d2 (bop d1 a1 b1) r = T := by
              rcases hr_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [h1, h2]; exact hbop2
              · rw [h1, h2, bop_comm]; exact hbop2
            have hrl : r ∈ ([x, y, z] : List ℕ) := List.mem_toFinset.1 (by rw [hlS]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hrU))
            exact srch2_three hs hnot_in_l ha1l hb1l hab1 hrl hT_form
          · simp only [List.length_cons] at hsz; omega
    have e0 : srch m T ones zers R (k + 1) t l pr nz =
        if Nat.beq k 0 && Nat.beq t 0 then srch1 T l
        else if Nat.beq k 0 && Nat.beq t 1 then srch1N m T l
        else if Nat.beq k 1 && Nat.beq t 0 then srch2 T l
        else
          (prn m T ones zers R k t l nz ||
            (kids m R k t l pr nz).all fun e => srch m T ones zers R k e.1 e.2.1 e.2.2.1 e.2.2.2) := by
      show (if Nat.beq k 0 && Nat.beq t 0 then srch1 T l
          else if Nat.beq k 0 && Nat.beq t 1 then srch1N m T l
          else if Nat.beq k 1 && Nat.beq t 0 then srch2 T l
          else prn m T ones zers R k t l nz ||
            chkKids m R (srch m T ones zers R k) k t l pr nz) = _
      rw [chkKids_eq]
    have hkb0 : (Nat.beq k 0 && Nat.beq t 0) = false := and_beq_false _ _ _ _ hk0
    have hkb1 : (Nat.beq k 0 && Nat.beq t 1) = false := and_beq_false _ _ _ _ hk1
    have hkb2 : (Nat.beq k 1 && Nat.beq t 0) = false := and_beq_false _ _ _ _ hk2
    simp only [hkb0, hkb1, hkb2, Bool.false_eq_true, ite_false] at e0
    rw [e0] at hs
    have hsz := fr_size hF hmin
    rw [List.toFinset_card_of_nodup hl] at hsz
    have hcv : (if Nat.beq t 0 then !(covM l T zers) else !(cov1S ones zers l)) = false := by
      by_cases ht : t = 0
      · subst ht
        have hc1 : covM l T zers = true := by
          apply covM_ok
          intro p q hp hq
          obtain ⟨w, hw, hp', hq'⟩ := fr_covM hT0 hF p q hp hq
          exact ⟨w, List.mem_toFinset.1 hw, hp', hq'⟩
        simp [hc1]
      · have ht1e : t = 1 := by omega
        subst ht1e
        have hc2 : cov1S ones zers l = true := cov1S_ok hT1 hT0 hm1 hm0 hF
        simp [hc2]
    have hbk : bok R (k + 1) t l nz = true := bok_ok hRF hB hl hF hmin
    have hp : prn m T ones zers R k t l nz = false := by
      have hd : Nat.blt (k + 2) (l.length + t) = false := nat_blt_false.2 (by omega)
      unfold prn
      rw [hd, hcv, hbk]
      rfl
    rw [hp, Bool.false_or, List.all_eq_true] at hs
    obtain ⟨d1, a1, b1, hfm1, hmin1⟩ := fm_min (fr_fm hF)
    obtain ⟨S1, hst1, hdt1, hF1⟩ := hfm1
    have hinv1 := inv_child hst1 hdt1 hmin1
    have hal : alw pr d1 a1 b1 = true := by
      simp only [alw, Bool.or_eq_true, Nat.beq_eq]
      by_cases h0 : pr.1 = 0
      · exact Or.inl (Or.inl (Or.inl h0))
      obtain ⟨hpv, hpe, hno⟩ := hinv h0
      by_cases hra : a1 = pr.1
      · exact Or.inl (Or.inl (Or.inr hra))
      by_cases hrb : b1 = pr.1
      · exact Or.inl (Or.inr hrb)
      right
      have hf := hno k d1 a1 b1 rfl ⟨S1, hst1, hdt1, hF1⟩ hra hrb
      refine klt_total hf ?_
      rintro ⟨rfl, rfl, rfl⟩
      obtain ⟨U, hS, hS1, _⟩ := hst1
      have hFr : Fr m T k (t - dt pr.2.1) (insert (mvv m pr.2.1 pr.2.2.1 pr.2.2.2) U) := hS1 ▸ hF1
      rw [← hpe] at hFr
      have hcl : pr.1 ∈ Cl m l.toFinset := Or.inl hpv
      apply hmin k (by omega)
      refine (hFr.rch).mono le_rfl (by omega) ?_
      intro x hx
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hcl
      · exact Or.inl (by rw [hS]; simp [hx])
    obtain ⟨U, hS, hS1, hc⟩ := hst1
    subst hS1
    rcases hc with ⟨rfl, hba⟩ | ⟨hd, hab⟩
    · subst b1
      simp only [dt, ite_true] at hdt1 hF1 hinv1
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      have e2 : insert a1 (insert a1 U) = insert a1 U := Finset.insert_eq_of_mem (Finset.mem_insert_self a1 U)
      rw [e2] at hS
      simp only [Nat.add_sub_cancel] at hF1 hinv1
      have hmv : mvv m 2 a1 a1 = a1 ^^^ m := by simp [mvv]
      rw [hmv] at hF1
      rw [hS] at hmin hB
      have hmem : ∀ x, x ∈ l ↔ x = a1 ∨ x ∈ U := by
        intro x; rw [← List.mem_toFinset, hS, Finset.mem_insert]
      have ha : a1 ∈ l := (hmem a1).2 (Or.inl rfl)
      obtain ⟨hv, hm'⟩ := fresh_neg hmin hF1
      have hnw : nw m (a1 ^^^ m) l = true := nw_ok hS hv
      have hvl : a1 ^^^ m ∉ l := fun h => hv (Or.inl (by rw [← hS]; exact List.mem_toFinset.2 h))
      have K := mem_kN (k := k) (t := s) (R := R) (nz := nz) ha hnw hal
      obtain ⟨c, hc1, hc2, hcmem⟩ := pick1
        (R := fun c => c ∈ [(a1 ^^^ m) :: rmv a1 a1 l, (a1 ^^^ m) :: a1 :: rmv a1 a1 l])
        hl hmem hvl (by simp) (by simp)
      have hszc : c.length + s ≤ k + 1 := by
        have h1 := fr_size hF1 hm'
        rwa [← hc2, List.toFinset_card_of_nodup hc1] at h1
      have hc3 := K c hcmem hszc
      have hB' : BInv T R s (updN R (a1 ^^^ m) l nz) c.toFinset B := by
        refine binv_childN hB hS ?_ ?_
        · rw [hc2]; intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
        · intro e he q b hr
          obtain ⟨_, _, hz, _⟩ := hRF e he
          refine .neg (a1 &&& e.1) (mem_ClIm.2 (Or.inl ⟨a1, Finset.mem_insert_self a1 U, rfl⟩)) ?_
          rw [← and_xm hz]; exact hr
      refine ih s c (a1 ^^^ m, 2, a1, a1) _ (by omega) hc1 (hs _ hc3) ?_ hB'
        ⟨by rw [hc2]; exact hF1, by rw [hc2]; exact hm'⟩
      rw [hc2, ← hmv]; exact hinv1
    · have hd2 : d1 ≠ 2 := by omega
      simp only [dt, hd2, ite_false, Nat.sub_zero] at hdt1 hF1 hinv1
      have hab' : a1 ≠ b1 := by omega
      have hmv : mvv m d1 a1 b1 = bop (decide (d1 = 1)) a1 b1 := by simp [mvv, hd2]
      rw [hmv] at hF1
      rw [hS] at hmin hB
      have hmem : ∀ x, x ∈ l ↔ x = a1 ∨ x = b1 ∨ x ∈ U := by
        intro x; rw [← List.mem_toFinset, hS, Finset.mem_insert, Finset.mem_insert]
      have ha : a1 ∈ l := (hmem a1).2 (Or.inl rfl)
      have hb : b1 ∈ l := (hmem b1).2 (Or.inr (Or.inl rfl))
      obtain ⟨hv, hm'⟩ := fresh_two hmin hF1
      have hnw : nw m (bop (decide (d1 = 1)) a1 b1) l = true := nw_ok hS hv
      have hvl : bop (decide (d1 = 1)) a1 b1 ∉ l :=
        fun h => hv (Or.inl (by rw [← hS]; exact List.mem_toFinset.2 h))
      have hdc : (if decide (d1 = 1) then 1 else 0) = d1 := by
        by_cases h1 : d1 = 1 <;> simp [h1] <;> omega
      have hal' : alw pr (if decide (d1 = 1) then 1 else 0) a1 b1 = true := by rw [hdc]; exact hal
      have K := mem_kB (k := k) (t := t) (R := R) (nz := nz) ha hb (by rw [Nat.blt_eq]; exact hab) hnw hal'
      rw [hdc] at K
      obtain ⟨c, hc1, hc2, hcmem⟩ := pick2
        (R := fun c => c ∈ [bop (decide (d1 = 1)) a1 b1 :: rmv a1 b1 l,
          bop (decide (d1 = 1)) a1 b1 :: a1 :: rmv a1 b1 l,
          bop (decide (d1 = 1)) a1 b1 :: b1 :: rmv a1 b1 l,
          bop (decide (d1 = 1)) a1 b1 :: a1 :: b1 :: rmv a1 b1 l])
        hab' hl hmem hvl (by simp) (by simp) (by simp) (by simp)
      have hszc : c.length + t ≤ k + 1 := by
        have h1 := fr_size hF1 hm'
        rwa [← hc2, List.toFinset_card_of_nodup hc1] at h1
      have hc3 := K c hcmem hszc
      have hB' : BInv T R t (upd R (bop (decide (d1 = 1)) a1 b1) l nz) c.toFinset B := by
        refine binv_childB hB hS ?_ ?_
        · rw [hc2]; intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (by simp [hx])
        · intro e he q b hr
          refine .two (decide (d1 = 1)) (a1 &&& e.1) (b1 &&& e.1)
            (mem_ClIm.2 (Or.inl ⟨a1, by simp, rfl⟩)) (mem_ClIm.2 (Or.inl ⟨b1, by simp, rfl⟩)) ?_
          rw [← and_bop]; exact hr
      refine ih t c (bop (decide (d1 = 1)) a1 b1, d1, a1, b1) _ ht1 hc1 (hs _ hc3) ?_ hB'
        ⟨by rw [hc2]; exact hF1, by rw [hc2]; exact hm'⟩
      rw [hc2, ← hmv]; exact hinv1

theorem badQ_zero_of_covS {zers : ℕ} {l : List ℕ} : ∀ ps : List ℕ,
    (ps.all fun p => Nat.beq (accZ p l zers) 0) = true → badQ zers l ps = 0
  | [], _ => rfl
  | p :: ps, h => by
    simp only [List.all_cons, Bool.and_eq_true, Nat.beq_eq] at h
    simp only [badQ, h.1, Nat.zero_or, badQ_zero_of_covS ps h.2]

theorem badP_zero_of_covS {zers : ℕ} {l : List ℕ} : ∀ ps : List ℕ,
    (ps.all fun p => Nat.beq (accZ p l zers) 0) = true → badP zers l ps = 0
  | [], _ => rfl
  | p :: ps, h => by
    simp only [List.all_cons, Bool.and_eq_true, Nat.beq_eq] at h
    simp only [badP, h.1, Nat.beq_refl, ite_true, Nat.zero_or, badP_zero_of_covS ps h.2]

theorem cov1S_of_covS {ones : List ℕ} {zers m : ℕ} {l : List ℕ}
    (h : covS ones zers m l = true) : cov1S ones zers l = true := by
  unfold cov1S
  rw [badQ_zero_of_covS ones h, badP_zero_of_covS ones h]
  cases l <;> simp [covM]

theorem bop_m {d : Bool} {b m : ℕ} (hb : b &&& m = b) : bop d m b = b ∨ bop d m b = m := by
  cases d
  · left
    apply Nat.eq_of_testBit_eq; intro i
    have h := congrArg (fun x => x.testBit i) hb
    simp only [bop, Bool.false_eq_true, ite_false, Nat.testBit_and] at h ⊢
    cases hm : m.testBit i <;> cases hb' : b.testBit i <;> simp_all
  · right
    apply Nat.eq_of_testBit_eq; intro i
    have h := congrArg (fun x => x.testBit i) hb
    simp only [bop, ite_true, Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : m.testBit i <;> cases hb' : b.testBit i <;> simp_all

theorem and_xm_self {a m : ℕ} (ha : a &&& m = a) : (a ^^^ m) &&& m = a ^^^ m := by
  apply Nat.eq_of_testBit_eq; intro i
  have h := congrArg (fun x => x.testBit i) ha
  simp only [Nat.testBit_and] at h
  simp only [Nat.testBit_and, Nat.testBit_xor]
  revert h
  cases a.testBit i <;> cases m.testBit i <;> simp

theorem fr_no_const {m T : ℕ} (hT0 : T ≠ 0) (hTm : T ≠ m) :
    ∀ {k t : ℕ} {S : Finset ℕ}, Fr m T k t S → (∀ w ∈ S, w &&& m = w) →
      (∀ q < k, ¬ Rch m T q t (Cl m S)) → 0 ∉ S ∧ m ∉ S := by
  intro k t S hF
  refine Fr.rec' (M := fun k t S => (∀ w ∈ S, w &&& m = w) →
      (∀ q < k, ¬ Rch m T q t (Cl m S)) → 0 ∉ S ∧ m ∉ S) ?_ ?_ ?_ k t S hF
  · intro _ _
    simp [hT0.symm, hTm.symm]
  · intro k t U a hF' ih hwm hmin
    obtain ⟨hv, hm'⟩ := fresh_neg hmin hF'
    have hwm' : ∀ w ∈ insert (a ^^^ m) U, w &&& m = w := by
      intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact and_xm_self (hwm a (by simp))
      · exact hwm w (Finset.mem_insert_of_mem hw)
    obtain ⟨h0U, hmU⟩ := ih hwm' hm'
    have ha0 : a ≠ 0 := by
      intro ha; apply hv; rw [ha]; simp [mem_Cl]
    have ham : a ≠ m := by
      intro ha; apply hv; rw [ha]; simp [mem_Cl]
    have h0u : 0 ∉ U := fun h => h0U (Finset.mem_insert_of_mem h)
    have hmu : m ∉ U := fun h => hmU (Finset.mem_insert_of_mem h)
    exact ⟨by simp [ha0.symm, h0u], by simp [ham.symm, hmu]⟩
  · intro k t U d a b _ hF' ih hwm hmin
    obtain ⟨hv, hm'⟩ := fresh_two hmin hF'
    have hwm' : ∀ w ∈ insert (bop d a b) U, w &&& m = w := by
      intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · rw [and_bop, hwm a (by simp), hwm b (by simp)]
      · exact hwm w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
    obtain ⟨h0U, hmU⟩ := ih hwm' hm'
    have ha0 : a ≠ 0 := by
      intro ha; apply hv; rw [ha]; cases d <;> simp [bop, mem_Cl]
    have hb0 : b ≠ 0 := by
      intro hb; apply hv; rw [hb, bop_comm]; cases d <;> simp [bop, mem_Cl]
    have ham : a ≠ m := by
      intro ha; apply hv; rw [ha]
      rcases bop_m (d := d) (hwm b (by simp)) with h | h <;> simp [h, mem_Cl]
    have hbm' : b ≠ m := by
      intro hb; apply hv; rw [hb, bop_comm]
      rcases bop_m (d := d) (hwm a (by simp)) with h | h <;> simp [h, mem_Cl]
    have h0u : 0 ∉ U := fun h => h0U (Finset.mem_insert_of_mem h)
    have hmu : m ∉ U := fun h => hmU (Finset.mem_insert_of_mem h)
    exact ⟨by simp [ha0.symm, hb0.symm, h0u], by simp [ham.symm, hbm'.symm, hmu]⟩

theorem imp_of_chkR {m T zers L : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ × ℕ)} {b : List ℕ}
    (hT1 : ∀ p ∈ ones, T.testBit p = true)
    (hT0 : ∀ q, zers.testBit q = true → T.testBit q = false)
    (hm1 : ∀ p ∈ ones, m.testBit p = true)
    (hm0 : ∀ q, zers.testBit q = true → m.testBit q = true)
    (hTne0 : T ≠ 0) (hTnem : T ≠ m) (hbm : ∀ w ∈ b, w &&& m = w)
    (hb : b.Nodup) (h0 : 0 ∈ b) (hmb : m ∈ b) (hRF : RF m T R b.toFinset)
    (hc : (jobs0R ones zers m R b L).all (sJ m T ones zers R) = true) :
    ∀ q < L, ¬ Rch m T q 0 (Cl m b.toFinset) := by
  intro q hq hr
  haveI := Classical.decPred (fun q => Rch m T q 0 (Cl m b.toFinset))
  obtain ⟨q0, hq0, hr0, hmin⟩ : ∃ q0 ≤ q, Rch m T q0 0 (Cl m b.toFinset) ∧
      ∀ q' < q0, ¬ Rch m T q' 0 (Cl m b.toFinset) :=
    have hex : ∃ q, Rch m T q 0 (Cl m b.toFinset) := ⟨q, hr⟩
    ⟨Nat.find hex, Nat.find_min' hex hr, Nat.find_spec hex, fun q' h => Nat.find_min hex h⟩
  obtain ⟨k, hk, t, ht0, S0, hS0, hF⟩ := hr0.fr
  have ht : t = 0 := by omega
  subst ht
  have hSb : ∀ x ∈ S0, x ∈ b := by
    intro x hx
    rcases hS0 hx with h1 | rfl | rfl
    · exact List.mem_toFinset.1 h1
    · exact h0
    · exact hmb
  have hsub : Cl m S0 ⊆ Cl m b.toFinset := by
    intro x hx
    rcases hx with hx | hx | hx
    · exact Or.inl (List.mem_toFinset.2 (hSb x hx))
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hx)
  have hmn : ∀ q' < k, ¬ Rch m T q' 0 (Cl m S0) :=
    fun q' hq' h' => hmin q' (by omega) (h'.mono le_rfl le_rfl hsub)
  have h0m : 0 ∉ S0 ∧ m ∉ S0 :=
    fr_no_const hTne0 hTnem hF (fun w hw => hbm w (hSb w hw)) hmn
  have hreq : ∀ w ∈ reqOf ones zers m b, w ∈ S0 := by
    intro w hw
    by_contra hwS
    have hcov : covS ones zers m (b.filter fun x => !decide (x = w)) = true := by
      apply covS_ok
      intro p hp q' hq'
      obtain ⟨u, huS, hup, huq⟩ := fr_covS hT1 hT0 hF p hp q' hq'
      refine ⟨u, List.mem_filter.2 ⟨hSb u huS, ?_⟩, hup, huq⟩
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro e; subst e; exact hwS huS
    simp only [reqOf, List.mem_filter, Bool.not_eq_true'] at hw
    rw [hcov] at hw
    exact absurd hw.2 (by decide)
  have ho : (optOf ones zers m b).filter (fun x => decide (x ∈ S0)) ∈ subs (optOf ones zers m b) :=
    filter_subs _ _
  have hnd_req : (reqOf ones zers m b).Nodup := hb.filter _
  have hnd_o : ((optOf ones zers m b).filter (fun x => decide (x ∈ S0))).Nodup := (hb.filter _).filter _
  have hnd : (reqOf ones zers m b ++ (optOf ones zers m b).filter (fun x => decide (x ∈ S0))).Nodup := by
    refine List.nodup_append.2 ⟨hnd_req, hnd_o, ?_⟩
    intro x hx1 y hy2 hxy
    subst hxy
    simp only [reqOf, optOf, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hx1 hy2
    rw [hy2.1.2.2] at hx1
    exact absurd hx1.2 (by decide)
  have hlS : (reqOf ones zers m b ++ (optOf ones zers m b).filter (fun x => decide (x ∈ S0))).toFinset = S0 := by
    ext x
    simp only [List.mem_toFinset, List.mem_append, List.mem_filter, reqOf, optOf,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    constructor
    · rintro (⟨hx, hcv⟩ | ⟨⟨_, _⟩, hxS⟩)
      · exact hreq x (List.mem_filter.2 ⟨hx, by simp [hcv]⟩)
      · exact hxS
    · intro hxS
      have hx0 : x ≠ 0 := fun e => h0m.1 (e ▸ hxS)
      have hxm : x ≠ m := fun e => h0m.2 (e ▸ hxS)
      by_cases hcv : covS ones zers m (b.filter fun y => !decide (y = x)) = true
      · exact Or.inr ⟨⟨hSb x hxS, ⟨⟨hx0, hxm⟩, hcv⟩⟩, hxS⟩
      · exact Or.inl ⟨hSb x hxS, Bool.eq_false_iff.2 hcv⟩
  rw [List.all_eq_true] at hc
  have hJ : (k, 0, reqOf ones zers m b ++ (optOf ones zers m b).filter (fun x => decide (x ∈ S0)),
      ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), R.map fun _ => 0) ∈ jobs0R ones zers m R b L :=
    List.mem_flatMap.2 ⟨_, ho, List.mem_map.2 ⟨k, List.mem_range.2 (by omega), rfl⟩⟩
  have h3 := hc _ hJ
  have hB : BInv T R 0 (R.map fun _ => 0)
      (reqOf ones zers m b ++ (optOf ones zers m b).filter (fun x => decide (x ∈ S0))).toFinset b.toFinset := by
    apply binv_root (Nat.zero_le 1); rw [hlS]; intro x hx; exact List.mem_toFinset.2 (hSb x hx)
  exact srch_sound hT1 hT0 hm1 hm0 hRF k 0 _ _ _
    (Nat.zero_le 1) hnd h3 (fun h => absurd rfl h) hB ⟨by rw [hlS]; exact hF, by rw [hlS]; exact hmn⟩

theorem mem_zip_map_zero {α : Type} {r : α} : ∀ {R : List α}, r ∈ R → (r, 0) ∈ R.zip (R.map fun _ => 0)
  | [], h => by simp at h
  | x :: R, h => by
    rcases List.mem_cons.1 h with rfl | h'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_zip_map_zero h')

theorem bok0_false {m T L k t : ℕ} {R : List (ℕ × ℕ × ℕ)} {l b : List ℕ}
    (hRF : RF m T R b.toFinset)
    (hB : BInv T R t (R.map fun _ => 0) l.toFinset b.toFinset)
    (hl : l.Nodup) (hSb : ∀ x ∈ l.toFinset, x ∈ b)
    (hkL : k < L) (hF : Fr m T k t l.toFinset)
    (hmn : ∀ q' < k, ¬ Rch m T q' t (Cl m l.toFinset))
    (hbok : bok0 R L l = true) : False := by
  simp only [bok0, List.any_eq_true, Nat.ble_eq] at hbok
  rcases hbok with ⟨r, hr, hle⟩
  obtain ⟨hL1, hL01, _, himp0, _⟩ := hRF r hr
  cases k with
  | zero =>
    unfold Fr at hF
    rcases hF with ⟨_, hlT⟩
    have hTb : T ∈ b := hSb T (hlT ▸ Finset.mem_singleton_self T)
    exact himp0 0 (by omega) (.fin (mem_ClIm.2 (Or.inl ⟨T, List.mem_toFinset.2 hTb, rfl⟩)))
  | succ k' =>
    have hb := List.all_eq_true.1 (bok_ok hRF hB hl hF hmn) (r, 0) (mem_zip_map_zero hr)
    simp only [Nat.ble_eq] at hb
    split_ifs at hb <;> omega

theorem imp_of_chkN {m T zers L : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ × ℕ)} {b : List ℕ}
    (hT1 : ∀ p ∈ ones, T.testBit p = true)
    (hT0 : ∀ q, zers.testBit q = true → T.testBit q = false)
    (hm1 : ∀ p ∈ ones, m.testBit p = true)
    (hm0 : ∀ q, zers.testBit q = true → m.testBit q = true)
    (hTne0 : T ≠ 0) (hTnem : T ≠ m) (hbm : ∀ w ∈ b, w &&& m = w)
    (hb : b.Nodup) (h0 : 0 ∈ b) (hmb : m ∈ b) (hRF : RF m T R b.toFinset)
    (hc : (jobs0N ones zers m R b L).all (sJ m T ones zers R) = true) :
    ∀ q < L, ¬ Rch m T q 1 (Cl m b.toFinset) := by
  intro q hq hr
  haveI := Classical.decPred (fun q => Rch m T q 1 (Cl m b.toFinset))
  obtain ⟨q0, hq0, hr0, hmin⟩ : ∃ q0 ≤ q, Rch m T q0 1 (Cl m b.toFinset) ∧
      ∀ q' < q0, ¬ Rch m T q' 1 (Cl m b.toFinset) :=
    have hex : ∃ q, Rch m T q 1 (Cl m b.toFinset) := ⟨q, hr⟩
    ⟨Nat.find hex, Nat.find_min' hex hr, Nat.find_spec hex, fun q' h => Nat.find_min hex h⟩
  obtain ⟨k, hk, t, ht1, S0, hS0, hF⟩ := hr0.fr
  have hSb : ∀ x ∈ S0, x ∈ b := by
    intro x hx
    rcases hS0 hx with h1 | rfl | rfl
    · exact List.mem_toFinset.1 h1
    · exact h0
    · exact hmb
  have hsub : Cl m S0 ⊆ Cl m b.toFinset := by
    intro x hx
    rcases hx with hx | hx | hx
    · exact Or.inl (List.mem_toFinset.2 (hSb x hx))
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hx)
  have hmn : ∀ q' < k, ¬ Rch m T q' t (Cl m S0) :=
    fun q' hq' h' => hmin q' (by omega) (h'.mono le_rfl ht1 hsub)
  have h0m : 0 ∉ S0 ∧ m ∉ S0 :=
    fr_no_const hTne0 hTnem hF (fun w hw => hbm w (hSb w hw)) hmn
  let l := (bnc m b).filter fun x => decide (x ∈ S0)
  have hnd : l.Nodup := (hb.filter _).filter _
  have hlS : l.toFinset = S0 := by
    ext x
    simp only [l, bnc, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    constructor
    · intro h; exact h.2
    · intro hxS
      have hx0 : x ≠ 0 := fun e => h0m.1 (e ▸ hxS)
      have hxm : x ≠ m := fun e => h0m.2 (e ▸ hxS)
      exact ⟨⟨hSb x hxS, ⟨hx0, hxm⟩⟩, hxS⟩
  have hcov0 : t = 0 → covS ones zers m l = true := by
    intro ht0
    subst ht0
    apply covS_ok
    intro p hp q' hq'
    obtain ⟨w, hwS, hwp, hwq⟩ := fr_covS hT1 hT0 hF p hp q' hq'
    exact ⟨w, List.mem_toFinset.1 (hlS ▸ hwS), hwp, hwq⟩
  have hcov1 : cov1S ones zers l = true := by
    by_cases ht0 : t = 0
    · exact cov1S_of_covS (hcov0 ht0)
    · have ht1e : t = 1 := by omega
      subst ht1e
      rw [← hlS] at hF
      exact cov1S_ok hT1 hT0 hm1 hm0 hF
  have hsz : S0.card + t ≤ k + 1 := fr_size hF hmn
  have hlen_l : l.length = S0.card := by rw [← List.toFinset_card_of_nodup hnd, hlS]
  have hB : BInv T R t (R.map fun _ => 0) l.toFinset b.toFinset := by
    apply binv_root ht1; rw [hlS]; intro x hx; exact List.mem_toFinset.2 (hSb x hx)
  by_cases hbok : bok0 R L l = true
  · exact bok0_false (k := k) (L := L) hRF hB hnd (by rw [hlS]; exact hSb) (by omega) (by rw [hlS]; exact hF)
      (by rw [hlS]; exact hmn) hbok
  · have hbokf : bok0 R L l = false := Bool.eq_false_iff.2 hbok
    have hl_mem : l ∈ subsC ones zers R L L (bnc m b) :=
      mem_subsC ones zers R L L (bnc m b) (fun x => decide (x ∈ S0)) (by change l.length ≤ L; omega) hcov1 hbokf
    have ht' : t ∈ ([0, 1].filter fun t => Nat.ble (l.length + t) (k + 1) && Nat.ble t k &&
        (if Nat.beq t 0 then covS ones zers m l else true)) := by
      refine List.mem_filter.2 ⟨?_, ?_⟩
      · by_cases ht0 : t = 0 <;> [simp [ht0]; simp [show t = 1 by omega]]
      · simp only [Bool.and_eq_true, Nat.ble_eq]
        refine ⟨⟨by omega, fr_t hF⟩, ?_⟩
        by_cases ht0 : t = 0
        · simp [ht0, hcov0 ht0]
        · simp [Nat.beq_eq, ht0]
    rw [List.all_eq_true] at hc
    have hJ : (k, t, l, ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), R.map fun _ => 0) ∈ jobs0N ones zers m R b L :=
      List.mem_flatMap.2 ⟨l, hl_mem, List.mem_flatMap.2 ⟨k, List.mem_range.2 (by omega), List.mem_map.2 ⟨t, ht', rfl⟩⟩⟩
    have h3 := hc _ hJ
    exact srch_sound hT1 hT0 hm1 hm0 hRF k t l _ _ ht1 hnd h3
      (fun h => absurd rfl h) hB ⟨by rw [hlS]; exact hF, by rw [hlS]; exact hmn⟩

theorem imp_of_chkN1 {m T zers L : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ × ℕ)} {b : List ℕ}
    (hT1 : ∀ p ∈ ones, T.testBit p = true)
    (hT0 : ∀ q, zers.testBit q = true → T.testBit q = false)
    (hm1 : ∀ p ∈ ones, m.testBit p = true)
    (hm0 : ∀ q, zers.testBit q = true → m.testBit q = true)
    (hTne0 : T ≠ 0) (hTnem : T ≠ m) (hbm : ∀ w ∈ b, w &&& m = w)
    (hb : b.Nodup) (h0 : 0 ∈ b) (hmb : m ∈ b) (hRF : RF m T R b.toFinset)
    (h0L : ∀ q < L, ¬ Rch m T q 0 (Cl m b.toFinset))
    (hc : (jobs0N1 ones zers m R b L).all (sJ m T ones zers R) = true) :
    ∀ q < L, ¬ Rch m T q 1 (Cl m b.toFinset) := by
  intro q hq hr
  haveI := Classical.decPred (fun q => Rch m T q 1 (Cl m b.toFinset))
  obtain ⟨q0, hq0, hr0, hmin⟩ : ∃ q0 ≤ q, Rch m T q0 1 (Cl m b.toFinset) ∧
      ∀ q' < q0, ¬ Rch m T q' 1 (Cl m b.toFinset) :=
    have hex : ∃ q, Rch m T q 1 (Cl m b.toFinset) := ⟨q, hr⟩
    ⟨Nat.find hex, Nat.find_min' hex hr, Nat.find_spec hex, fun q' h => Nat.find_min hex h⟩
  obtain ⟨k, hk, t, ht1, S0, hS0, hF⟩ := hr0.fr
  have hSb : ∀ x ∈ S0, x ∈ b := by
    intro x hx
    rcases hS0 hx with h1 | rfl | rfl
    · exact List.mem_toFinset.1 h1
    · exact h0
    · exact hmb
  have hsub : Cl m S0 ⊆ Cl m b.toFinset := by
    intro x hx
    rcases hx with hx | hx | hx
    · exact Or.inl (List.mem_toFinset.2 (hSb x hx))
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hx)
  have ht_ne0 : t ≠ 0 := by
    intro ht0
    subst ht0
    exact h0L k (by omega) (Rch.mono (Fr.rch hF) le_rfl le_rfl (fun x hx => hsub (Or.inl hx)))
  have ht : t = 1 := by omega
  subst ht
  have hmn : ∀ q' < k, ¬ Rch m T q' 1 (Cl m S0) :=
    fun q' hq' h' => hmin q' (by omega) (h'.mono le_rfl le_rfl hsub)
  have h0m : 0 ∉ S0 ∧ m ∉ S0 :=
    fr_no_const hTne0 hTnem hF (fun w hw => hbm w (hSb w hw)) hmn
  let l := (bnc m b).filter fun x => decide (x ∈ S0)
  have hnd : l.Nodup := (hb.filter _).filter _
  have hlS : l.toFinset = S0 := by
    ext x
    simp only [l, bnc, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    constructor
    · intro h; exact h.2
    · intro hxS
      have hx0 : x ≠ 0 := fun e => h0m.1 (e ▸ hxS)
      have hxm : x ≠ m := fun e => h0m.2 (e ▸ hxS)
      exact ⟨⟨hSb x hxS, ⟨hx0, hxm⟩⟩, hxS⟩
  have hcov1 : cov1S ones zers l = true := by
    rw [← hlS] at hF
    exact cov1S_ok hT1 hT0 hm1 hm0 hF
  have hsz : S0.card + 1 ≤ k + 1 := fr_size hF hmn
  have hlen_l : l.length = S0.card := by rw [← List.toFinset_card_of_nodup hnd, hlS]
  have hk1 : 1 ≤ k := fr_t hF
  have hB : BInv T R 1 (R.map fun _ => 0) l.toFinset b.toFinset := by
    apply binv_root le_rfl; rw [hlS]; intro x hx; exact List.mem_toFinset.2 (hSb x hx)
  by_cases hbok : bok0 R L l = true
  · exact bok0_false (k := k) (L := L) hRF hB hnd (by rw [hlS]; exact hSb) (by omega) (by rw [hlS]; exact hF)
      (by rw [hlS]; exact hmn) hbok
  · have hbokf : bok0 R L l = false := Bool.eq_false_iff.2 hbok
    have hl_mem : l ∈ subsC ones zers R L (L - 1) (bnc m b) :=
      mem_subsC ones zers R L (L - 1) (bnc m b) (fun x => decide (x ∈ S0)) (by change l.length ≤ L - 1; omega) hcov1 hbokf
    have hcond : (Nat.blt 0 k && Nat.ble l.length k) = true := by
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]
      omega
    rw [List.all_eq_true] at hc
    have hJ : (k, 1, l, ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), R.map fun _ => 0) ∈ jobs0N1 ones zers m R b L := by
      refine List.mem_flatMap.2 ⟨l, hl_mem, List.mem_flatMap.2 ⟨k, List.mem_range.2 (by omega), ?_⟩⟩
      simp [hcond]
    have h3 := hc _ hJ
    exact srch_sound hT1 hT0 hm1 hm0 hRF k 1 l _ _ le_rfl hnd h3
      (fun h => absurd rfl h) hB ⟨by rw [hlS]; exact hF, by rw [hlS]; exact hmn⟩

theorem rf_filter {m T : ℕ} {R : List (ℕ × ℕ × ℕ)} {B : Finset ℕ}
    (p : ℕ × ℕ × ℕ → Bool) (hRF : RF m T R B) : RF m T (R.filter p) B :=
  fun e he => hRF e (List.mem_filter.1 he).1

theorem rf_append {m T : ℕ} {A C : List (ℕ × ℕ × ℕ)} {B : Finset ℕ}
    (hA : RF m T A B) (hC : RF m T C B) : RF m T (A ++ C) B :=
  fun e he => (List.mem_append.1 he).elim (hA e) (hC e)

theorem rf_sub {m T z : ℕ} {R : List (ℕ × ℕ × ℕ)} {B : Finset ℕ}
    (hRF : RF m T R B) (hb : Finset ℕ) (heq : hb = Im z B) :
    RF z (T &&& z) (R.filter fun r => decide (r.1 &&& z = r.1)) hb := by
  intro r hr
  simp only [List.mem_filter, decide_eq_true_eq] at hr
  obtain ⟨hL1, hL01, _, himp0, himp1⟩ := hRF r hr.1
  have hrz : z &&& r.1 = r.1 := by rw [Nat.land_comm]; exact hr.2
  have hT : (T &&& z) &&& r.1 = T &&& r.1 := by
    rw [land_assoc, hrz]
  have hIm : Im r.1 hb = Im r.1 B := by
    rw [heq]
    ext x
    simp only [Im, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w, hw, by rw [land_assoc, hrz]⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w &&& z, ⟨w, hw, rfl⟩, by rw [land_assoc, hrz]⟩
  refine ⟨hL1, hL01, hr.2, ?_, ?_⟩
  · rw [hT, hIm]; exact himp0
  · rw [hT, hIm]; exact himp1

theorem rf_mono0 {m T z L0 : ℕ} {B : Finset ℕ}
    (hL : 1 ≤ L0) (hz : z &&& m = z)
    (hTb : T &&& z ∉ Cl z (Im z B))
    (himp0 : ∀ q < L0, ¬ Rch z (T &&& z) q 0 (Cl z (Im z B))) :
    RF m T [(z, L0, 1)] B := by
  intro e he
  simp only [List.mem_singleton] at he
  subst he
  refine ⟨le_refl 1, hL, hz, himp0, ?_⟩
  intro q hq hr
  dsimp only at hq
  have hq0 : q = 0 := by omega
  subst hq0
  exact hTb hr

def nv (m : ℕ) : GateOp → List ℕ → ℕ
  | .and, l => l.foldr (fun x acc => x &&& acc) m
  | .or, l => l.foldr (fun x acc => x ||| acc) 0
  | .not, l => l.headD 0 ^^^ m
  | _, _ => 0

def sim (m : ℕ) (gs : List Gate) (w : List ℕ) : List ℕ :=
  gs.foldl (fun w g => w ++ [nv m g.op (g.inputs.map fun i => w.getD i 0)]) w

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem nv_bit {m j : ℕ} (hm : m.testBit j = true) (o : GateOp)
    (ho : o ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (l : List ℕ) :
    (nv m o l).testBit j = o.eval (l.map fun x => x.testBit j) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ho
  rcases ho with rfl | rfl | rfl
  · induction l with
    | nil => simp [nv, GateOp.eval, hm]
    | cons x l ih =>
      simp only [nv, GateOp.eval, List.foldr_cons, Nat.testBit_and, List.map_cons, List.all_cons,
        id] at ih ⊢
      rw [ih]
  · induction l with
    | nil => simp [nv, GateOp.eval]
    | cons x l ih =>
      simp only [nv, GateOp.eval, List.foldr_cons, Nat.testBit_or, List.map_cons, List.any_cons,
        id] at ih ⊢
      rw [ih]
  · cases l with
    | nil => simp [nv, GateOp.eval, hm]
    | cons x l => simp [nv, GateOp.eval, hm]

theorem getD_bit (w : List ℕ) (i j : ℕ) :
    (w.map fun x => x.testBit j).getD i false = (w.getD i 0).testBit j := by
  induction w generalizing i with
  | nil => simp
  | cons x w ih =>
    cases i with
    | zero => simp only [List.map_cons, List.getD_cons_zero]
    | succ i => simp only [List.map_cons, List.getD_cons_succ]; exact ih i

theorem getD_P {p : ℕ → Prop} {w : List ℕ} (hw : ∀ x ∈ w, p x) (h0 : p 0) (i : ℕ) : p (w.getD i 0) := by
  induction w generalizing i with
  | nil => simpa using h0
  | cons x w ih =>
    cases i with
    | zero => simpa using hw x List.mem_cons_self
    | succ i => simpa using ih (fun y hy => hw y (List.mem_cons_of_mem _ hy)) i

theorem sim_bit {m j : ℕ} (hm : m.testBit j = true) : ∀ (gs : List Gate) (w : List ℕ),
    (∀ g ∈ gs, Ok g) →
    (sim m gs w).map (fun x => x.testBit j) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (w.map fun x => x.testBit j) := by
  intro gs
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hg
    simp only [sim, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' h' => hg g' (List.mem_cons_of_mem _ h'))]
    congr 1
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [nv_bit hm g.op (hg g List.mem_cons_self).1]
    simp only [List.map_map, Function.comp_def, getD_bit]

theorem nv_lt {m L : ℕ} (hm : m < 2 ^ L) (o : GateOp) (l : List ℕ) (hl : ∀ x ∈ l, x < 2 ^ L) :
    nv m o l < 2 ^ L := by
  cases o with
  | and =>
    induction l with
    | nil => simpa [nv] using hm
    | cons x l ih =>
      simp only [nv, List.foldr_cons] at ih ⊢
      exact Nat.and_lt_two_pow x (ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)))
  | or =>
    induction l with
    | nil => simp [nv]
    | cons x l ih =>
      simp only [nv, List.foldr_cons] at ih ⊢
      exact Nat.or_lt_two_pow (hl x List.mem_cons_self) (ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)))
  | not =>
    simp only [nv]
    refine Nat.xor_lt_two_pow ?_ hm
    cases l with
    | nil => simp
    | cons x l => exact hl x List.mem_cons_self
  | mod _ => simp [nv]
  | maj => simp [nv]

theorem sim_lt {m L : ℕ} (hm : m < 2 ^ L) : ∀ (gs : List Gate) (w : List ℕ), (∀ x ∈ w, x < 2 ^ L) →
    ∀ x ∈ sim m gs w, x < 2 ^ L := by
  intro gs
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    refine ih _ ?_
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw x hx
    · refine nv_lt hm _ _ ?_
      intro y hy
      simp only [List.mem_map] at hy
      obtain ⟨i, _, rfl⟩ := hy
      exact getD_P hw (Nat.two_pow_pos L) i

def notCnt : List Gate → ℕ
  | [] => 0
  | g :: gs => (match g.op with | .not => 1 | _ => 0) + notCnt gs

theorem notCnt_eq_filter (p : Gate → Bool) (hp : ∀ g, p g = true ↔ g.op = GateOp.not) :
    ∀ gs : List Gate, notCnt gs = (gs.filter p).length
  | [] => rfl
  | ⟨o, ins⟩ :: gs => by
    have ih := notCnt_eq_filter p hp gs
    cases o with
    | and =>
      have hp0 : p ⟨GateOp.and, ins⟩ = false := Bool.eq_false_iff.2 (fun h => by have := (hp _).1 h; cases this)
      simp [notCnt, hp0, ih]
    | or =>
      have hp0 : p ⟨GateOp.or, ins⟩ = false := Bool.eq_false_iff.2 (fun h => by have := (hp _).1 h; cases this)
      simp [notCnt, hp0, ih]
    | not =>
      have hp1 : p ⟨GateOp.not, ins⟩ = true := (hp _).2 rfl
      simp [notCnt, hp1, ih]
      omega
    | mod m1 =>
      have hp0 : p ⟨GateOp.mod m1, ins⟩ = false := Bool.eq_false_iff.2 (fun h => by have := (hp _).1 h; cases this)
      simp [notCnt, hp0, ih]
    | maj =>
      have hp0 : p ⟨GateOp.maj, ins⟩ = false := Bool.eq_false_iff.2 (fun h => by have := (hp _).1 h; cases this)
      simp [notCnt, hp0, ih]

theorem filter_decide_not (gs : List Gate) (inst : ∀ g : Gate, Decidable (g.op = GateOp.not)) :
    (gs.filter fun g => @decide (g.op = GateOp.not) (inst g)).length = notCnt gs :=
  (notCnt_eq_filter (fun g => @decide (g.op = GateOp.not) (inst g))
    (fun g => @decide_eq_true_iff (g.op = GateOp.not) (inst g)) gs).symm

theorem notCount_eq_notCnt (C : Circuit) : PEqualNP.NotBracket.notCount C = notCnt C.gates := by
  unfold PEqualNP.NotBracket.notCount
  exact filter_decide_not C.gates _

theorem sim_rch {m T L : ℕ} (hm : m = 2 ^ L - 1) : ∀ (gs : List Gate) (b : ℕ) (w : List ℕ) (S : Set ℕ),
    (∀ g ∈ gs, Ok g) → notCnt gs ≤ b → (∀ x ∈ w, x ∈ S) → (∀ x ∈ w, x < 2 ^ L) → 0 ∈ S → m ∈ S →
    (∃ i, (sim m gs w).getD i 0 = T) → Rch m T gs.length b S := by
  have hmL : m < 2 ^ L := by rw [hm]; exact Nat.sub_lt (Nat.two_pow_pos L) Nat.one_pos
  have hand : ∀ x, x < 2 ^ L → x &&& m = x := by
    intro x hx; rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]
  intro gs
  induction gs with
  | nil =>
    intro b w S _ _ hw _ h0 _ hT
    obtain ⟨i, hi⟩ := hT
    refine .fin ?_
    rw [← hi]
    exact getD_P hw h0 i
  | cons g gs ih =>
    intro b w S hg hb hw hwl h0 hmS hT
    have hg' : ∀ g' ∈ gs, Ok g' := fun g' h' => hg g' (List.mem_cons_of_mem _ h')
    have hrd : ∀ i, w.getD i 0 ∈ S := getD_P hw h0
    have hrl : ∀ i, w.getD i 0 < 2 ^ L := getD_P hwl (Nat.two_pow_pos L)
    have key : ∀ v b1, notCnt gs ≤ b1 → v = nv m g.op (g.inputs.map fun i => w.getD i 0) →
        (v ∈ S → Rch m T (g :: gs).length b1 S) ∧ Rch m T gs.length b1 (insert v S) := by
      intro v b1 hb1 hv
      have hvl : v < 2 ^ L := by
        rw [hv]; refine nv_lt hmL _ _ ?_
        intro y hy; simp only [List.mem_map] at hy; obtain ⟨i, _, rfl⟩ := hy; exact hrl i
      have hwl' : ∀ x ∈ w ++ [v], x < 2 ^ L := by
        intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hwl x hx
        · exact hvl
      have hT' : ∃ i, (sim m gs (w ++ [v])).getD i 0 = T := by rw [hv]; exact hT
      constructor
      · intro hvS
        refine (ih b1 (w ++ [v]) S hg' hb1 ?_ hwl' h0 hmS hT').mono (by simp only [List.length_cons]; omega) le_rfl Set.Subset.rfl
        intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact hvS
      · refine ih b1 (w ++ [v]) (insert v S) hg' hb1 ?_ hwl' (Or.inr h0) (Or.inr hmS) hT'
        intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr (hw x hx)
        · exact Or.inl rfl
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, ins⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    simp only at hlen
    have hlen' : (List.length gs) + 1 = (⟨o, ins⟩ :: gs : List Gate).length := rfl
    rcases hop with rfl | rfl | rfl
    · have hb1 : notCnt gs ≤ b := by simpa [notCnt] using hb
      match ins, hlen with
      | [], _ => exact (key m b hb1 (by simp [nv])).1 hmS
      | [i], _ =>
        have e : nv m .and ([i].map fun i => w.getD i 0) = w.getD i 0 := by
          simp only [nv, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          exact hand _ (hrl i)
        exact (key _ b hb1 e.symm).1 (hrd i)
      | [i, j], _ =>
        have e : nv m .and ([i, j].map fun i => w.getD i 0) = bop false (w.getD i 0) (w.getD j 0) := by
          simp only [nv, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, bop, Bool.false_eq_true, ite_false]
          rw [hand _ (hrl j)]
        rw [← hlen']
        exact .two false _ _ (hrd i) (hrd j) (key _ b hb1 e.symm).2
      | _ :: _ :: _ :: _, h => simp at h
    · have hb1 : notCnt gs ≤ b := by simpa [notCnt] using hb
      match ins, hlen with
      | [], _ => exact (key 0 b hb1 (by simp [nv])).1 h0
      | [i], _ =>
        have e : nv m .or ([i].map fun i => w.getD i 0) = w.getD i 0 := by
          simp [nv]
        exact (key _ b hb1 e.symm).1 (hrd i)
      | [i, j], _ =>
        have e : nv m .or ([i, j].map fun i => w.getD i 0) = bop true (w.getD i 0) (w.getD j 0) := by
          simp [nv, bop]
        rw [← hlen']
        exact .two true _ _ (hrd i) (hrd j) (key _ b hb1 e.symm).2
      | _ :: _ :: _ :: _, h => simp at h
    · have hnotc : notCnt gs + 1 ≤ b := by simpa [notCnt, Nat.add_comm] using hb
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have hb1 : notCnt gs ≤ b' := by omega
      match ins, hlen with
      | [], _ =>
        exact ((key m b' hb1 (by simp [nv])).1 hmS).mono le_rfl (by omega) Set.Subset.rfl
      | i :: r, _ =>
        have e : nv m .not ((i :: r).map fun i => w.getD i 0) = w.getD i 0 ^^^ m := by simp [nv]
        rw [← hlen']
        exact .neg _ (hrd i) (key _ b' hb1 e.symm).2

def enc (g : ℕ → Bool) (ps : List ℕ) : ℕ := ps.foldr (fun p acc => 2 * acc + (if g p then 1 else 0)) 0

theorem enc_bit (g : ℕ → Bool) : ∀ (ps : List ℕ) (j : ℕ),
    (enc g ps).testBit j = (decide (j < ps.length) && g (ps.getD j 0))
  | [], j => by simp [enc]
  | p :: ps, 0 => by
    simp only [enc, List.foldr_cons, Nat.testBit_zero, List.length_cons, List.getD_cons_zero]
    cases g p <;> simp
  | p :: ps, j + 1 => by
    have ih := enc_bit g ps j
    simp only [enc, List.foldr_cons] at ih ⊢
    rw [← Nat.testBit_div_two]
    have e : (2 * List.foldr (fun p acc => 2 * acc + if g p = true then 1 else 0) 0 ps +
        if g p = true then 1 else 0) / 2 = List.foldr (fun p acc => 2 * acc + if g p = true then 1 else 0) 0 ps := by
      split <;> omega
    rw [e, ih]
    simp

theorem enc_lt (g : ℕ → Bool) : ∀ ps : List ℕ, enc g ps < 2 ^ ps.length
  | [] => by simp [enc]
  | p :: ps => by
    have ih := enc_lt g ps
    simp only [enc, List.foldr_cons, List.length_cons, Nat.pow_succ] at ih ⊢
    split <;> omega

def natListEq : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && natListEq xs ys
  | _, _ => false

theorem eq_of_natListEq : ∀ {xs ys : List ℕ}, natListEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [natListEq, Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1, eq_of_natListEq h.2]
  | [], _ :: _, h => by simp [natListEq] at h
  | _ :: _, [], h => by simp [natListEq] at h

def jobEq (x y : ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) : Bool :=
  Nat.beq x.1 y.1 && Nat.beq x.2.1 y.2.1 && natListEq x.2.2.1 y.2.2.1 &&
  Nat.beq x.2.2.2.1.1 y.2.2.2.1.1 && Nat.beq x.2.2.2.1.2.1 y.2.2.2.1.2.1 &&
  Nat.beq x.2.2.2.1.2.2.1 y.2.2.2.1.2.2.1 && Nat.beq x.2.2.2.1.2.2.2 y.2.2.2.1.2.2.2 &&
  natListEq x.2.2.2.2 y.2.2.2.2

theorem eq_of_jobEq {x y : ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ} (h : jobEq x y = true) : x = y := by
  rcases x with ⟨k1, t1, l1, ⟨p1, p2, p3, p4⟩, nz1⟩
  rcases y with ⟨k2, t2, l2, ⟨q1, q2, q3, q4⟩, nz2⟩
  simp only [jobEq, Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hk, ht⟩, hl⟩, hp1⟩, hp2⟩, hp3⟩, hp4⟩, hnz⟩
  rw [hk, ht, eq_of_natListEq hl, hp1, hp2, hp3, hp4, eq_of_natListEq hnz]

def jobsEq : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) →
    List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) → Bool
  | [], [] => true
  | x :: xs, y :: ys => jobEq x y && jobsEq xs ys
  | _, _ => false

theorem eq_of_jobsEq : ∀ {xs ys : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)},
    jobsEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [jobsEq, Bool.and_eq_true] at h
    rw [eq_of_jobEq h.1, eq_of_jobsEq h.2]
  | [], _ :: _, h => by simp [jobsEq] at h
  | _ :: _, [], h => by simp [jobsEq] at h

theorem all_len_of_decide {R : List (ℕ × ℕ × ℕ)}
    {J : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)}
    (h : (J.all fun j => Nat.beq j.2.2.2.2.length R.length) = true) :
    ∀ j ∈ J, j.2.2.2.2.length = R.length := by
  intro j hj
  have h1 := List.all_eq_true.1 h j hj
  rwa [Nat.beq_eq] at h1

def TAB : ℕ := 6629817655
def AF (i j : Fin 6) : Bool := Nat.testBit TAB (6 * i.val + j.val)
def mm : ℕ := 2 ^ 36 - 1
def TT : ℕ := TAB
def ones : List ℕ := (List.range 36).filter fun p => TAB.testBit p
def zers : ℕ := mm ^^^ TT
def xs : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def base : List ℕ := xs ++ [0, mm]

def onesZ (z : ℕ) : List ℕ := ones.filter fun p => z.testBit p
def bz (z : ℕ) : List ℕ := (base.map fun w => w &&& z).dedup
def rok0 (e : ℕ × ℕ) : Bool :=
  decide (1 ≤ e.2) && decide (e.1 &&& mm = e.1) && !decide (TT &&& e.1 ∈ bz e.1) &&
    !decide (TT &&& e.1 = 0) && !decide (TT &&& e.1 = e.1)

def rok1 (e : ℕ × ℕ × ℕ) : Bool :=
  decide (1 ≤ e.2.2) && decide (e.2.2 ≤ e.2.1) && decide (e.1 &&& mm = e.1) &&
    !decide (TT &&& e.1 ∈ bz e.1) && !decide (TT &&& e.1 = 0) && !decide (TT &&& e.1 = e.1)

set_option maxHeartbeats 0 in
theorem xs_eq : xs = List.ofFn (fun i : Fin 6 => enc (fun p => decide (p / 6 = i.val)) (List.range 36)) ++
    List.ofFn (fun i : Fin 6 => enc (fun p => decide (p % 6 = i.val)) (List.range 36)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem tt_lt : TT < 2 ^ 36 := by decide +kernel

set_option maxHeartbeats 0 in
theorem tt_ne0 : TT ≠ 0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem tt_nem : TT ≠ mm := by decide +kernel

set_option maxHeartbeats 0 in
theorem base_and_mm : base.all (fun w => decide (w &&& mm = w)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem base_nd : base.Nodup := by decide +kernel

set_option maxHeartbeats 0 in
theorem tb0 : TT ∉ base := by decide +kernel

theorem hT1_root : ∀ p ∈ ones, TT.testBit p = true := by
  intro p hp
  simp only [ones, List.mem_filter] at hp
  exact hp.2

theorem hT0_root : ∀ q, zers.testBit q = true → TT.testBit q = false := by
  intro q hq
  by_cases hqn : q < 36
  · have hmm : mm.testBit q = true := by simp only [mm, Nat.testBit_two_pow_sub_one, hqn, decide_true]
    simp only [zers, Nat.testBit_xor, hmm] at hq
    cases hb : TT.testBit q <;> simp_all
  · have hlt : TT < 2 ^ q := lt_of_lt_of_le tt_lt (Nat.pow_le_pow_right (by omega) (by omega))
    exact Nat.testBit_eq_false_of_lt hlt

theorem hm1_root : ∀ p ∈ ones, mm.testBit p = true := by
  intro p hp
  simp only [ones, List.mem_filter, List.mem_range] at hp
  simp only [mm, Nat.testBit_two_pow_sub_one, hp.1, decide_true]

theorem hm0_root : ∀ q, zers.testBit q = true → mm.testBit q = true := by
  intro q hq
  by_cases hqn : q < 36
  · simp only [mm, Nat.testBit_two_pow_sub_one, hqn, decide_true]
  · have hlt : TT < 2 ^ q := lt_of_lt_of_le tt_lt (Nat.pow_le_pow_right (by omega) (by omega))
    have hmm : mm < 2 ^ q := by
      have : mm < 2 ^ 36 := by simp only [mm]; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
    have hz : zers.testBit q = false := by
      simp only [zers, Nat.testBit_xor, Nat.testBit_eq_false_of_lt hmm, Nat.testBit_eq_false_of_lt hlt, Bool.xor_false]
    simp [hz] at hq

theorem bz_eq (z : ℕ) : (bz z).toFinset = Im z base.toFinset := by
  ext x
  simp [bz, Im]

theorem imp0_entry_lit (Rp : List (ℕ × ℕ × ℕ)) (z L d T_lit zers_lit : ℕ)
    (ones_lit : List ℕ) (R_lit : List (ℕ × ℕ × ℕ)) (bz_lit : List ℕ)
    (hRF : RF mm TT Rp base.toFinset)
    (hok : rok0 (z, L) = true)
    (hT : TT &&& z = T_lit) (hz : zers &&& z = zers_lit)
    (ho : onesZ z = ones_lit)
    (hR : (Rp.filter fun r => decide (r.1 &&& z = r.1)) = R_lit)
    (hbz : bz z = bz_lit)
    (hchk : (exN z T_lit ones_lit zers_lit R_lit d
      ((jobs0R ones_lit zers_lit z R_lit bz_lit L).filter
        fun j => !(skipJ z T_lit ones_lit zers_lit R_lit j))).all
      (sJ z T_lit ones_lit zers_lit R_lit) = true) :
    ∀ q < L, ¬ Rch z (TT &&& z) q 0 (Cl z (Im z base.toFinset)) := by
  simp only [rok0, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hok
  rcases hok with ⟨⟨⟨⟨hL, hzmm⟩, hTb⟩, hne0⟩, hnem⟩
  have hbm : ∀ w ∈ bz z, w &&& z = w := by
    intro w hw
    simp only [bz, List.mem_dedup, List.mem_map] at hw
    rcases hw with ⟨x, _, rfl⟩
    rw [land_assoc, Nat.and_self]
  have h0e : 0 ∈ bz z := List.mem_dedup.2 (List.mem_map.2 ⟨0, by simp only [base, List.mem_append, List.mem_cons, true_or, or_true], by simp⟩)
  have hme : z ∈ bz z := List.mem_dedup.2 (List.mem_map.2
    ⟨mm, by simp only [base, List.mem_append, List.mem_cons, or_true, true_or], by rw [Nat.land_comm]; exact hzmm⟩)
  have hnd : (bz z).Nodup := List.nodup_dedup _
  have hrf_sub : RF z (TT &&& z) (Rp.filter fun r => decide (r.1 &&& z = r.1)) (bz z).toFinset :=
    rf_sub hRF (bz z).toFinset (bz_eq z)
  have hex := exN_ok d _ hchk
  rw [← hT, ← hz, ← ho, ← hR, ← hbz] at hex
  have hchk_e := chk_of_liveR hTb rfl hex
  rw [← bz_eq z]
  refine imp_of_chkR (m := z) (T := TT &&& z) (zers := zers &&& z) (L := L)
    (ones := onesZ z) (R := Rp.filter fun r => decide (r.1 &&& z = r.1)) (b := bz z)
    (fun p hp => by simp only [onesZ, List.mem_filter] at hp; simp only [Nat.testBit_and, hT1_root p hp.1, hp.2, Bool.and_self])
    (fun q hq => by simp only [Nat.testBit_and, Bool.and_eq_true] at hq ⊢; simp [hT0_root q hq.1])
    (fun p hp => (List.mem_filter.1 hp).2)
    (fun q hq => by simp only [Nat.testBit_and, Bool.and_eq_true] at hq; exact hq.2)
    hne0 hnem hbm hnd h0e hme hrf_sub hchk_e

theorem rf0_entry_of_imp0 (z L : ℕ) (hok : rok0 (z, L) = true)
    (himp : ∀ q < L, ¬ Rch z (TT &&& z) q 0 (Cl z (Im z base.toFinset))) :
    RF mm TT [(z, L, 1)] base.toFinset := by
  simp only [rok0, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hok
  rcases hok with ⟨⟨⟨⟨hL, hzmm⟩, hTb⟩, hne0⟩, hnem⟩
  refine rf_mono0 hL hzmm ?_ himp
  intro hcl
  rcases hcl with h1 | h0 | hm
  · exact hTb (by rw [← bz_eq z, List.mem_toFinset] at h1; exact h1)
  · exact hne0 h0
  · exact hnem hm

theorem imp1_entry_lit (Rp : List (ℕ × ℕ × ℕ)) (z L0 L1 d T_lit zers_lit : ℕ)
    (ones_lit : List ℕ) (R_lit : List (ℕ × ℕ × ℕ)) (bz_lit : List ℕ)
    (hRF : RF mm TT Rp base.toFinset)
    (hok : rok1 (z, L0, L1) = true)
    (h0L : ∀ q < L0, ¬ Rch z (TT &&& z) q 0 (Cl z (Im z base.toFinset)))
    (hT : TT &&& z = T_lit) (hz : zers &&& z = zers_lit)
    (ho : onesZ z = ones_lit)
    (hR : (Rp.filter fun r => decide (r.1 &&& z = r.1)) = R_lit)
    (hbz : bz z = bz_lit)
    (hchk : (exN z T_lit ones_lit zers_lit R_lit d
      ((jobs0N1 ones_lit zers_lit z R_lit bz_lit L1).filter
        fun j => !(skipJ z T_lit ones_lit zers_lit R_lit j))).all
      (sJ z T_lit ones_lit zers_lit R_lit) = true) :
    RF mm TT [(z, L0, L1)] base.toFinset := by
  simp only [rok1, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hok
  rcases hok with ⟨⟨⟨⟨⟨hL1, hL10⟩, hzmm⟩, hTb⟩, hne0⟩, hnem⟩
  have hbm : ∀ w ∈ bz z, w &&& z = w := by
    intro w hw
    simp only [bz, List.mem_dedup, List.mem_map] at hw
    rcases hw with ⟨x, _, rfl⟩
    rw [land_assoc, Nat.and_self]
  have h0e : 0 ∈ bz z := List.mem_dedup.2 (List.mem_map.2 ⟨0, by simp only [base, List.mem_append, List.mem_cons, true_or, or_true], by simp⟩)
  have hme : z ∈ bz z := List.mem_dedup.2 (List.mem_map.2
    ⟨mm, by simp only [base, List.mem_append, List.mem_cons, or_true, true_or], by rw [Nat.land_comm]; exact hzmm⟩)
  have hnd : (bz z).Nodup := List.nodup_dedup _
  have hrf_sub : RF z (TT &&& z) (Rp.filter fun r => decide (r.1 &&& z = r.1)) (bz z).toFinset :=
    rf_sub hRF (bz z).toFinset (bz_eq z)
  have hex := exN_ok d _ hchk
  rw [← hT, ← hz, ← ho, ← hR, ← hbz] at hex
  have hchk_e := chk_of_liveN1 hTb rfl hex
  have himp1 : ∀ q < L1, ¬ Rch z (TT &&& z) q 1 (Cl z (Im z base.toFinset)) := by
    rw [← bz_eq z]
    refine imp_of_chkN1 (m := z) (T := TT &&& z) (zers := zers &&& z) (L := L1)
      (ones := onesZ z) (R := Rp.filter fun r => decide (r.1 &&& z = r.1)) (b := bz z)
      (fun p hp => by simp only [onesZ, List.mem_filter] at hp; simp only [Nat.testBit_and, hT1_root p hp.1, hp.2, Bool.and_self])
      (fun q hq => by simp only [Nat.testBit_and, Bool.and_eq_true] at hq ⊢; simp [hT0_root q hq.1])
      (fun p hp => (List.mem_filter.1 hp).2)
      (fun q hq => by simp only [Nat.testBit_and, Bool.and_eq_true] at hq; exact hq.2)
      hne0 hnem hbm hnd h0e hme hrf_sub ?_ hchk_e
    rw [bz_eq z]
    exact fun q hq => h0L q (Nat.lt_of_lt_of_le hq hL10)
  intro e he
  simp only [List.mem_singleton] at he
  subst he
  exact ⟨hL1, hL10, hzmm, h0L, himp1⟩

theorem chk_rlit (L d_r m_lit z_lit : ℕ) (o_lit : List ℕ) (R_lit : List (ℕ × ℕ × ℕ)) (b_lit : List ℕ)
    (hm : mm = m_lit) (hz : zers = z_lit) (ho : ones = o_lit) (hb : base = b_lit)
    (h : (exN m_lit TT o_lit z_lit R_lit d_r
      ((jobs0N o_lit z_lit m_lit R_lit b_lit L).filter
        fun j => !(skipJ m_lit TT o_lit z_lit R_lit j))).all
      (sJ m_lit TT o_lit z_lit R_lit) = true) :
    ((jobs0N ones zers mm R_lit base L).filter
      fun j => !(skipJ mm TT ones zers R_lit j)).all
      (sJ mm TT ones zers R_lit) = true := by
  have h1 := exN_ok d_r _ h
  rw [hm, hz, ho, hb]
  exact h1

def ones0_0_0 : List ℕ := [8, 21, 24, 27]
def R0_0_0 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz0_0_0 : List ℕ := [832, 3407872, 218103808, 17039424, 68157696, 136315392, 0, 221512512]
def EJ0_0_0 := exN 221512512 153092352 ones0_0_0 68420160 R0_0_0 0
  ((jobs0R ones0_0_0 68420160 221512512 R0_0_0 bz0_0_0 6).filter
    fun j => !(skipJ 221512512 153092352 ones0_0_0 68420160 R0_0_0 j))
def TR_chk0_0_0 : List ℕ := [480970979238297600,6764160,486960655169331796,102659594860160,178492367789467026,41898941002880,424368563818701394,2421120,0,115618023809600,177893372067841609,41898936776320,486960672751821385,0,0,539370332761397018,102659594776960,174299597738907026,5932160,544461560485275026,116481919407360,174299591041639814,0,0,0,538471881543067026,41898941751680,174299591283918226,0,484564774420480000,6764160,174299594364315017,117057849717120,178492367789467014,116625906200960,539370332709479828,2421120,174299594571981382,102011668865600,174299576643380617,115618028868160,429459781488027026,102011673994880,174299594364315401,41898940204160,480970996716953600,116481919349120,174299576643379782,42114910593600,31167387026]
set_option maxHeartbeats 0 in
theorem chk0_0_0_chk : chkJobsT 221512512 153092352 68420160 R0_0_0 EJ0_0_0 (unp5 TR_chk0_0_0) = true := by decide +kernel
theorem chk0_0_0 : EJ0_0_0.all (sJ 221512512 153092352 ones0_0_0 68420160 R0_0_0) = true :=
  all_sJ_of_chkJobsT _ _ exN_filter_jobs0R_t0_len chk0_0_0_chk

theorem imp0_0_0 : ∀ q < 6, ¬ Rch 221512512 (TT &&& 221512512) q 0 (Cl 221512512 (Im 221512512 base.toFinset)) :=
  imp0_entry_lit R0_0_0 221512512 6 0 153092352 68420160 ones0_0_0 R0_0_0 bz0_0_0
    (fun _ he => by simp [R0_0_0] at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk0_0_0

theorem rfe0_0_0 : RF mm TT [(221512512, 6, 1)] base.toFinset :=
  rf0_entry_of_imp0 221512512 6 (by decide +kernel) imp0_0_0

def ones0_0_1 : List ℕ := [11, 19, 24, 25]
def R0_0_1 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz0_0_1 : List ℕ := [2240, 9175040, 587202560, 17039424, 34078848, 545261568, 0, 596379840]
def EJ0_0_1 := exN 596379840 50857984 ones0_0_1 545521856 R0_0_1 0
  ((jobs0R ones0_0_1 545521856 596379840 R0_0_1 bz0_0_1 6).filter
    fun j => !(skipJ 596379840 50857984 ones0_0_1 545521856 R0_0_1 j))
def TR_chk0_0_1 : List ℕ := [480970991196467200,6776640,388729990102939271,117273826583680,385435667671144029,121881270858880,235394273403495687,115690019352960,13394535175,0,22462668800,115618026775680,507026081321678098,116481920218560,231800476767642886,0,0,0,500137954033870098,55721270051200,774,0,238688595316121600,55793257619840,28190824018,0,121881264128000,480970997841818887,93444707607680,484564787815016071,6776640,487859123918234887,55721268453760,385435667671143174,120297460965760,486062221170074903,92652804994880,231800454512640774,92652804682880,231800467907175687,115618028327360,232099951698535698,94236611863680,388729988978075271,93444705427840,231800467924481671,115618021376000,484564787815016006,55721266323840,13411840774]
set_option maxHeartbeats 0 in
theorem chk0_0_1_chk : chkJobsT 596379840 50857984 545521856 R0_0_1 EJ0_0_1 (unp5 TR_chk0_0_1) = true := by decide +kernel
theorem chk0_0_1 : EJ0_0_1.all (sJ 596379840 50857984 ones0_0_1 545521856 R0_0_1) = true :=
  all_sJ_of_chkJobsT _ _ exN_filter_jobs0R_t0_len chk0_0_1_chk

theorem imp0_0_1 : ∀ q < 6, ¬ Rch 596379840 (TT &&& 596379840) q 0 (Cl 596379840 (Im 596379840 base.toFinset)) :=
  imp0_entry_lit R0_0_1 596379840 6 0 50857984 545521856 ones0_0_1 R0_0_1 bz0_0_1
    (fun _ he => by simp [R0_0_1] at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk0_0_1

theorem rfe0_0_1 : RF mm TT [(596379840, 6, 1)] base.toFinset :=
  rf0_entry_of_imp0 596379840 6 (by decide +kernel) imp0_0_1

def ones0_0_2 : List ℕ := [0, 2, 24, 27, 32]
def R0_0_2 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz0_0_2 : List ℕ := [13, 218103808, 13958643712, 1090519041, 4362076164, 8724152328, 0, 14176747533]
def EJ0_0_2 := exN 14176747533 4445962245 ones0_0_2 9730785288 R0_0_2 0
  ((jobs0R ones0_0_2 9730785288 14176747533 R0_0_2 bz0_0_2 7).filter
    fun j => !(skipJ 14176747533 4445962245 ones0_0_2 9730785288 R0_0_2 j))
def tc_chk0_0_2_0 : List ℕ := [28151480160460800,4823423596160,544461536067074142,130880176128000,65287468143206494,4823424424000,3374593626,0,0,117057847296000,29049928921395267,130880182892160,67383856430593818,4823423612800,3374593626,117345813291200,641494284467712195,4823424299200,28138907742,0,20065414021120000,7562880,0,129224383100800,486960644751360067,4823417110720,486960645910837338,4823425755200,20065442160025667,153917391659200,31461580995,6767189386880,20065442229249630,14038302998720,537589099593728195,1626726618,58399367454105667,117345812480000,28151479762432195,4823417643200,20065442160027742,130880176406720,0,486960675814913630,154205356310720,58399339315200067,14038303111040,58399376383797338,130880176939200,486960672959488000,130880176406720,487077702599047235,28156300964147418,6804259329920,544461536465912195,392858,28151507858316698,486960672959488000,278720,58399339315200000,488165348725350494,129255838807680,20065445612735905,487077702606123267,537587447168513630,28305681743872000,58415070538242142,811200,641648202377728195,15731102807680,94,20079453483315294,117086064334720,20065442160932698,640413403775254814,1678644826,0,154205356032097,67383856430593818,15694103434880,28151507849422938,117057847574720,486960645910836826,28151476388243520,129224377226880,65287497978062938,0,65287503515852800,4823417223040,65287494655387226,153917391126720,487091553066393697,4825043837120,29049928930289347,28151507849420800,117345819947200,28151480281600195,486960646438926400,544592412875374302,58415064879310942,811200,0,36999372800,0,14038302720000,37077489505,488158579916801818,4823423596160,3374593818,6767189386880,20065445084672094,14038309484160,0,0,117057847296000,20065442160025667,8910720,58399339315200000,14038303111040,546557950295553630,117057847574720,641494281093120195,14038303531200,31461582625,537573405491200000,4823417643200,20065442160027742,6764160,0,117057847296000,1159475267,4823423596160,20065415180596826,4823424424000,642392769535796826,130880182892160,640296349302272195,28151478014566400,8894080,488158581543526494,4823424299200,58399342689792067,129224376711040,546557950295553630,117057854763200,641494281093121795,14038310187200,546557950295552195,6767182730880,2138,0,65287503585076995,4823417110720,486960646430004826,4823417110720,486960646430003267,154421338830720,67383856430592195,117382818633600,486960675815190787,58413377624702426,58399339315201630,0,0,0,0,0,0,641648226692096195,811200,0,0,0,14038302720000,1630,0,58399339315200000,129255838712000,537573407126839262,58404162732939075,487078027632435267,117094853432960,58404163891507200,117373958977600,1630,544579094485628800,65404528136398595,6768341577920,20065445489466586,67,488158583291392000,154421336700800,544461534319206618,0,641494282252595200,117345819260800,65287503636994142,117057847574720,31461580867,0,1159475200,1818,1159475200,0,14038302720000,65287494724609630,544461533852346240,7565018,58399339315200195,129255838712000,28151480168023898,0,544578590540167040,1159476826,1159475200,65287497580032195,117057847687040,14038302720067,28151480160462942,4823423596160,153917391659200,640296377389260995,0,0,0,0,488158583291392000,0,0,20065414021120000,117057856206720,0,641494312554700800,4823417643200,28138907226,117057847574720,640296383048194142,117057854060160,20065442160025667,130880176406720,544461536067072000,130880185022080,486960646378088218,488158579917078720,117345821374080,1795,0,14038303531200,0,0,0,0,544461569691852800,15694102919040,486960672890265667,8894080,488158616916172867,117057854089280,65287497978062426,153917391126720,640296347087155267,117345812480000,544461564154062938,6767182730880,488158581076277338,488158579916800000,131168148092800,31530805022,0,28151476387840000,6764160,0,130880185038720,486960644751361818,0,486960644751360000,117057847574720,28208129630,0,486960644751360000,14038302998720,488158611378382938,6767181824000,486960646378086618,130880176406720,20065442229249818,14038309484160,0,0,67,0,640296349302273626,6764160,0,0,486960681750732867,117057847574720,58399367454107226,537573433708222080,640301169351981018,486960644751360067,20070237438860506,537578230067507294,117373960279680,486960648126230787,544615954031312858,544466357268789345,1159753920,1626728218,0,58399367523328000,28151480160460800,117345821374080,642392769466572995,7562880,640296347554408218,14038309500800,4823423596160,20065445603840067,14038311630720,20065451141634142,130880176406720,20065415180595200,6767182215040,58399367523329630,641611338949326720,1159476826,544461532692481818,153917391239040,20065417395713630,130880176128000,20065417793740867,117345812758720,544461569691852867,391040,488158608124928067,4823424394880,0,154205356032000,640296349302273795,14038309500800,14038303000858,14038302720000,3772620995,0,0,640296382927052800,278720,65287469891072094,0]
def tc_chk0_0_2_1 : List ℕ := [58399339315200000,14038303626880,0,0,4823416832000,537573433699329626,4823417738880,640296347087156826,4823416832000,58399367454105667,4823417738880,14075302094938,58399376392691418,640427226104621018,544461532692481818,6767182216858,4823423612800,3374593822,0,117057847296000,544461569761075267,488158581544337600,544578878511742938,20196295356724995,544461532692758720,153917391239040,4826791425630,58399342697355075,28151476396640538,117345812871040,20065415180596995,14038303531200,6767189386880,20065442229249630,14038302998720,2142]
def TR_chk0_0_2 : List ℕ := [tc_chk0_0_2_0,tc_chk0_0_2_1].flatten
set_option maxHeartbeats 0 in
theorem chk0_0_2_chk : chkJobsT 14176747533 4445962245 9730785288 R0_0_2 EJ0_0_2 (unp5 TR_chk0_0_2) = true := by decide +kernel
theorem chk0_0_2 : EJ0_0_2.all (sJ 14176747533 4445962245 ones0_0_2 9730785288 R0_0_2) = true :=
  all_sJ_of_chkJobsT _ _ exN_filter_jobs0R_t0_len chk0_0_2_chk

theorem imp0_0_2 : ∀ q < 7, ¬ Rch 14176747533 (TT &&& 14176747533) q 0 (Cl 14176747533 (Im 14176747533 base.toFinset)) :=
  imp0_entry_lit R0_0_2 14176747533 7 0 4445962245 9730785288 ones0_0_2 R0_0_2 bz0_0_2
    (fun _ he => by simp [R0_0_2] at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk0_0_2

theorem rfe0_0_2 : RF mm TT [(14176747533, 7, 1)] base.toFinset :=
  rf0_entry_of_imp0 14176747533 7 (by decide +kernel) imp0_0_2

def ones0_0_3 : List ℕ := [1, 5, 11, 25, 27]
def R0_0_3 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz0_0_3 : List ℕ := [42, 2688, 704643072, 33554562, 134218248, 536872992, 0, 704645802]
def EJ0_0_3 := exN 704645802 167774242 ones0_0_3 536871560 R0_0_3 0
  ((jobs0R ones0_0_3 536871560 704645802 R0_0_3 bz0_0_3 7).filter
    fun j => !(skipJ 704645802 167774242 ones0_0_3 536871560 R0_0_3 j))
def tc_chk0_0_3_0 : List ℕ := [537573407827456000,9430866818880,40430311833601821,55793256118080,40430343347098377,9430867268160,117697136701747337,9430866818880,232099967221657731,1609920,0,27860634776000,2267035271,129656324640960,39232378935193731,121881271170880,501036411862937731,55793257632320,0,131096150016000,500437444280217600,27860633161920,39232379004417821,129224376864960,230902016550401799,0,115900227256320000,9430863000000,232099940571035271,129224383271360,6697267587,129224379544000,39232405585817987,27860634776000,9718824960387,9430866818880,500437415362561821,27860639127360,39232378935195293,55793261883840,387,0,55793257715520,115900229592576387,120297456160960,537573434408857731,129224377929920,40430314100635293,9718824960000,115900229592577795,9718832535360,2267035293,0,0,121881265737920,500437417629593731,27860634776000,0,115900229592576000,120297456160960,500437428774400131,27860639019200,500437415362560387,27860632113600,115900240668160131,537573407829065920,507147940038327875,40439744960410013,9750346032960,40550611625472000,131127215286080,232698937403442375,545491080218294467,9721161216797,6951360,115900227256320000,129224376881600,507026065469747335,121881264672960,500437417629593731,27860634776000,0,238818269205401600,57379330490560,545359984067130057,129224376881600,117697136701748871,9718832535360,232099967221657737,29732405809600,500437428809011335,0,115900227256320000,387,0,0,3315520,0,0,6697267200,0,123686837345179421,121881265846080,39232378935194013,232128230890279360,507157184220877597,9433196576960,500437417637060931,232155731565444551,116029458329908893,232155731558400000,123714679909683335,6698877120,0,232128230883328000,39260239566746397,121910185009600,29732405809600,39232390460724995,232099938310951360,27860639127360,507026061039513993,537573434408857600,27860634776000,115900240668161795,7575360,115900258769819271,9430866818880,232099969436774531,1609920,0,2267035401,9430866818880,39232407835545731,120297462658880,232698919298561673,9430866818880,775,0,507026072184320387,9430860320960,115900240668161671,55793254400000,115900258319872387,129656325705920,13411840131,232099969367552135,120297458848320,40430318530868995,57377063473600,537573434408857600,27860633161920,40430314169856135,55505296683200,39232378935194371,9430866818880,232099967221659395,7467200,0,9430867268160,117697136701747337,9430866818880,500437446426112131,129224379544000,537573418903040000,27860633161920,537573436658587395,232155731561624000,123714673160499335,57405987520960,13793108291,9461923872960,39232405973493961,9430860322781,0,115900256173977600,120297456160960,545359997478400131,55793254961600,0,115909658116640960,238744404266700931,29761710671680,500437417699361091,131096150017671,0,0,0,0,232099938304000000,0,545489237395148800,131109599699520,13418792135,9437557588160,40430325629389001,116029451633202375,55806666240413,537629342728192000,9430859777821,123686808167936797,120441445159360,121881264672960,232099945001267335,39232376675735360,9430867268160,232099940571033731,131096156967360,500437444280217600,55793256009920,537573407758233731,9430867259840,40430314169856775,3224000,0,55793256009920,500437417629595293,55937243951680,39232376668160775,120297458840000,537573418903040775,55937240216000,120297463083200,238688581713921821,27860638503360,500437417698817821,0,27860631552000,500437446426112775,0,500437415362560000,9430867351360,39232405585817731,131096153240000,28917657735,0,29732408472000,537573434408857735,120297458848320,500437422059827200,55793257624000,500437446426112135,545491080219808320,500437415362560797,537693702950133191,545387851395381021,57390407139520,40430314177433181,545360012984217600,129224377929920,507026065469747335,9430860320960,115900240668161799,0,39232379004416000,9430860322781,120297458931520,500437417629593987,131096153240000,28917657735,0,39361632108032131,121910189269440,230902032440165575,3209155,1610307,57390407139520,230902005478024131,230957508429494467,507146369639936131,238688610631577600,29732412715200,31132776195,230902034652057987,55505292423360,120297455617693,232099945001268871,27860639035840,40430343347098375,9430860320960,232099969436776195,3224000,537573418903040387,55793257624000,232099951715841795,537573434408857600,27860633161920,230902034202113671,9718825521600,39232378935193731,120297463083200,31063552775,129224377929920,537573418833818371,129224383787200,27867328819975,3315520,238688611012300931,9430863091520,775,0,115900229523354013,129224383271360,115900233953587200,57377066227520,771,0,413,0,0,537573434789580931,27860638503360,537573407827456000,120297456160960,6697267587,27860632113600,39232383815373213,1718080,0,0,1609920,0,9430866818880,115900229523355271,129224383271360,500437417629595293,27860632096960,232099969367553671,537582836354292295,507146385145753731,544960,9430867351360,500437446426113671,9430866727360,545359997478401671,131096150577600,500437429155123200,9430861385920,545359997478401671,120297456177600,0,28917657600,9430861385920,537573407827457671,39352674130727360,121894679192000,545359984073513031,9718824960000,545360015580058013,120297456177600]
def tc_chk0_0_3_1 : List ℕ := [131,0,0,55793256009920,39232378935195293,121881271079360,387,0,500437444280217600,131096157591360,29298380935,0,538771340656640000,55793261883840,775,0,500437417629593600,121881271170880,29298380931,0,500437415362560000,0,115900227256320000,55793254400000,500437422059827587,55793254944960,115900258777286595,500465276001687747,232099938304000387,116029451633202375,27867328819613,0,0,0,0,0,0,500437417629593600,27860632096960,238744403885977987,9437557588160,115900256561652935,387,0,0,0,0,0,537601266122752000,9718824961821,238688610631578013,120297456160960,31063553671,115900233953587975,9430863000000,545359990763828893]
def TR_chk0_0_3 : List ℕ := [tc_chk0_0_3_0,tc_chk0_0_3_1].flatten
set_option maxHeartbeats 0 in
theorem chk0_0_3_chk : chkJobsT 704645802 167774242 536871560 R0_0_3 EJ0_0_3 (unp5 TR_chk0_0_3) = true := by decide +kernel
theorem chk0_0_3 : EJ0_0_3.all (sJ 704645802 167774242 ones0_0_3 536871560 R0_0_3) = true :=
  all_sJ_of_chkJobsT _ _ exN_filter_jobs0R_t0_len chk0_0_3_chk

theorem imp0_0_3 : ∀ q < 7, ¬ Rch 704645802 (TT &&& 704645802) q 0 (Cl 704645802 (Im 704645802 base.toFinset)) :=
  imp0_entry_lit R0_0_3 704645802 7 0 167774242 536871560 ones0_0_3 R0_0_3 bz0_0_3
    (fun _ he => by simp [R0_0_3] at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk0_0_3

theorem rfe0_0_3 : RF mm TT [(704645802, 7, 1)] base.toFinset :=
  rf0_entry_of_imp0 704645802 7 (by decide +kernel) imp0_0_3

def ones0_0_4 : List ℕ := [2, 4, 14, 15, 27]
def R0_0_4 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz0_0_4 : List ℕ := [28, 114688, 469762048, 67125252, 134250504, 268501008, 0, 469876764]
def EJ0_0_4 := exN 469876764 134266900 ones0_0_4 335609864 R0_0_4 0
  ((jobs0R ones0_0_4 335609864 469876764 R0_0_4 bz0_0_4 7).filter
    fun j => !(skipJ 469876764 134266900 ones0_0_4 335609864 R0_0_4 j))
def tc_chk0_0_4_0 : List ℕ := [65287484289331200,14038306780160,311463143014401040,74870948746880,100626585358541840,14038306821760,5589709776,0,0,70263504896000,3374593818,0,292296180367360000,1343680,0,23253189514880,292296183741952986,73935068554880,96733264609280323,15694106629760,292296183741953027,71127404508160,96733270198988995,75734847718400,292296180367360195,14038310187200,58399342689792976,14038310291200,292296183741952976,129224380646400,5589709123,15694103434880,58399356378521923,23253192668160,307643788787712323,65416694665421136,24205969781760,311463146787832195,907920,1040,0,0,0,0,0,537589099598054400,17997825818,0,0,0,0,0,0,0,311463143014400000,311463161013130880,544592412870006083,307644730489242586,65287466520581760,74870952166400,292296197257625795,70263512458880,323,58413377622021760,295361298676122627,73940652044480,96862494575308800,4101760,295421898461189760,100649838581761818,1397760,544590763091149136,14043893240000,100626570791328336,65418346696668496,292425421633945795,4110080,295889985863680000,5589708800,0,0,0,311463174475980800,25052975334400,292296197257625795,70263512458880,0,0,70983422128320,1795,0,311463148829083418,24189076853760,292296183741952348,24189079516160,295890002753947418,70281506780160,58399342690700698,812995,104220377395165136,15694103435075,65287466516480000,24194666080000,292296198141022595,58413377622022736,70280395161923,0,65287470289101840,73935068563200,5589709786,0,65287497978061776,130880177034880,292296183741953820,70263505707200,323,0,23253188608976,0,976,0,15694106854400,295291023870669018,96862494575309776,74870947840000,311463161012224000,96756517799286083,17063322627,295291018280960000,14043893240000,976,74870947840976,295291036053811536,70263505707200,130880180454400,58399356378521923,311463143018460160,74870955307200,31063552323,0,0,0,0,0,0,0,0,544461536465101840,70983422128320,292296197257625795,14038310282880,0,544461538282188800,70983422128320,96733281499545795,23253188608000,96733296070861786,75734847718400,58399344904909827,70263508956160,295890002753945795,14038306780160,292296180367360195,130880176939200,58399370378753820,70263505707200,292296197257625795,1343680,537573411080909840,23253189951680,292296183741952986,537573409263820800,23253189514880,0,311463143014400000,4326400,0,0,0,0,65287472106190595,70983422128320,307569870790042627,73935065052160,295291036053811200,73935061898880,96733270631629136,1343680,537573405491200000,70263509168320,58399342689792336,71127404508160,58399342689792976,7467200,65287497580032976,14038303635200,307569859316428995,129224380380160,537573422381466576,15694102528000,96733270198990595,70983422128320,65287483406747395,295291018280960000,70263505707200,65287472106189123,15694106800320,100626557271552336,0,0,292296180367360000,0,58399339315200000,129224380646400,65287470289100800,24908992688320,5987737946,0,0,58399356378521600,130880180188160,3374593027,0,96733296070860800,1343680,195,0,58399356205465795,15694106800320,218,0,0,295291035171225795,73935065093760,96733295672833040,70983418762880,544461549582745795,14038306992320,0,0,0,58399370378752976,14038306780160,311463146388992195,96733268389368000,70983419254083,70263505707200,16890267418,70983422182400,544461563756033040,74870952166400,65287466516480323,70263505707200,71001415680323,292296198141022595,544592412872710736,307644742447412186,70989008908480,96862494575308800,65287466520581760,70263505707200,0,65287483584128000,96807199671179866,58422595878400336,70280572277760,295890002761413776,295291023870668800,15694103925760,295291036486452240,58399356420704000,96756517798701018,311537083665102618,4326400,0,31063552000,0,74870947840000,31469049052,65287466516480323,70263505707200,17997824323,70983419199680,58399356205465795,130880180188160,0,70983422182400,96733268381901840,70263505707200,58399339315200976,14038306780160,104220376283546576,14038306780160,58399370811393818,74870949183680,31063553040,537573422554522586,70983417856000,100626557669581786,70263508956160,65287484514305040,14038304117760,292296197257626576,14038306830080,311463174510593818,75734847718400,3382059395,24205969781760,58399343088633795,292366443876528515,311477184691712986,130911240491200,58399370812737500,292366443873599875,0,0,65287466516480000,70983419199680,129224376320323,295291036053811418,129224380646400,5589710620,15694109995200,96733281672601923,104220376283545600,70263505707200,311463174475980995,131024166282880,96733281499545795,14038302720000,65287470289101776,70983421957760,58399370776781123,70263505709018,1343680,96733268381902595,23253192709760,96733264609280976,70263508956160,292296198140211418,129224380380160,65287483406745600,15694103925760,16890265923,0,307569885188300800,70983421916160,311463160787252186,15694109995200,311463160077721923]
def tc_chk0_0_4_1 : List ℕ := [311463159912132800,96733264609280000,129224377663680,17772852995,0,70263504896000,307569853726721795,0,295291018280960000,74870952112320,292296198140212227,70263505707200,58399356205465600,23253189419200,307569884790273795,537573423493084160,96756517805452675,96862494575309840,537589099593728000,100649810858189018,70989008908480,15694102528986,544461549582745795,295365889230143680,14043893240000,129224376320976,295291023870669018,96733281500889280,537596658684134723,15694102529808,295291035344281936,70263505707200,17997825040,96733268381901018,14038306821760,544461538282189776]
def TR_chk0_0_4 : List ℕ := [tc_chk0_0_4_0,tc_chk0_0_4_1].flatten
set_option maxHeartbeats 0 in
theorem chk0_0_4_chk : chkJobsT 469876764 134266900 335609864 R0_0_4 EJ0_0_4 (unp5 TR_chk0_0_4) = true := by decide +kernel
theorem chk0_0_4 : EJ0_0_4.all (sJ 469876764 134266900 ones0_0_4 335609864 R0_0_4) = true :=
  all_sJ_of_chkJobsT _ _ exN_filter_jobs0R_t0_len chk0_0_4_chk

theorem imp0_0_4 : ∀ q < 7, ¬ Rch 469876764 (TT &&& 469876764) q 0 (Cl 469876764 (Im 469876764 base.toFinset)) :=
  imp0_entry_lit R0_0_4 469876764 7 0 134266900 335609864 ones0_0_4 R0_0_4 bz0_0_4
    (fun _ he => by simp [R0_0_4] at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk0_0_4

theorem rfe0_0_4 : RF mm TT [(469876764, 7, 1)] base.toFinset :=
  rf0_entry_of_imp0 469876764 7 (by decide +kernel) imp0_0_4

def ones0_0_5 : List ℕ := [0, 4, 12, 15, 21]
def R0_0_5 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz0_0_5 : List ℕ := [25, 102400, 6553600, 266241, 2129928, 4259856, 0, 6656025]
def EJ0_0_5 := exN 6656025 2134033 ones0_0_5 4521992 R0_0_5 0
  ((jobs0R ones0_0_5 4521992 6656025 R0_0_5 bz0_0_5 7).filter
    fun j => !(skipJ 6656025 2134033 ones0_0_5 4521992 R0_0_5 j))
def tc_chk0_0_5_0 : List ℕ := [24557688664371200,4823420359680,311463143014401040,74870948181120,100626578574746640,4823420368000,5589709648,0,0,61048619008000,1159476626,0,253962255073280000,1343680,0,23253188949120,253962256232756050,73935066924160,96733264609280323,5903289808000,253962256232756227,61480570311680,96733270198988867,75302899942400,253962255073280067,4823422701760,20065415180596048,4823422780800,253962256232756048,101579722982400,5589709123,5903286613120,20065428730880323,23253192135680,307643788787712323,24659252029235536,24203754132480,311463144433737987,342160,1040,0,0,0,0,0,422577532899558400,17997825426,0,0,0,0,0,0,0,311463143014400000,311463161012565120,427166546068854083,307644730489242450,24557670895056000,74870952166400,253962269748428867,61048624940160,323,20070237441488000,254622285950157827,73940652044480,96834849917644800,3536000,254663882247632000,100649831832577426,1397760,427165472116531536,4829006819520,100626568575645648,24660330483144016,254063849467084867,3552640,255759157821440000,5589708800,0,0,0,311463167692185600,24621027558400,253962269748428867,61048624940160,0,0,61192605872320,1411,0,311463148829083026,24189076853760,253962256232755542,24189078983680,255759172496590226,61066620359680,20065415180937746,280131,102423474646472528,5903286613187,24557670891520000,24194665522560,253962272846409987,20070237441488848,61063294157123,0,24557672310580240,73935066940800,5589709650,0,24557695569306448,102659588437120,253962256232756630,61048619286720,323,0,23253188608848,0,848,0,5903290598400,254561228245708882,96834849917645648,74870947840000,311463161012224000,96756517799286083,14709761027,254561222656000000,4829006819520,848,74870947840848,254561240428851536,61048619286720,102659592422400,20065428730880323,311463143017927680,74870953709760,24418201923,0,0,0,0,0,0,0,0,427063887898420240,61192605872320,253962269748428867,4823422764160,0,427063892069068800,61192605872320,96733279284428867,23253188608000,96733289287066450,75302899942400,20065419610829827,61048622535680,255759172496588867,4823420359680,253962255073280067,102659588374720,20065438439323030,61048619286720,253962269748428867,1343680,422571635198669840,23253189951680,253962256232756050,422571631028019200,23253188949120,0,311463143014400000,4326400,0,0,0,0,24557676481230211,61192605872320,307569868436481027,73935064519680,254561240428851200,73935061333120,96733270527795536,1343680,422571629608960000,61048623280320,20065415180595536,61480570311680,20065415180596048,5869760,24557695309722448,4823417189760,307569859316428867,101579722183680,422571644284109648,5903286272000,96733270198990211,61192605872320,24557685566670211,254561222656000000,61048619286720,24557676481229123,5903290544320,100626555056435536,0,0,253962255073280000,0,20065414021120000,101579722982400,24557672310579200,24333062320320,5849293138,0,0,20065428730880000,102659591623680,1159476227,0,96733289287065600,1343680,67,0,20065428696268867,5903290544320,82,0,0,254561237331148867,73935064528000,96733289027482640,61192601941120,427063901154508867,4823421104320,0,0,0,20065438439322448,4823420359680,311463144173875267,96733266034208960,61192602998083,61048619286720,14675150226,61192605926400,427063910897562640,74870952166400,24557670891520323,61048619286720,61210599424323,253962272846409987,427166546070992848,307644742447412050,61198192652480,96834849917644800,24557670895056000,61048619286720,0,24557685605606400,96807199670613970,20088668369203536,61063332295680,255759172502459408,254561228245708800,5903287669760,254561240757658640,20065428806051200,96756517798168146,311537083665102226,4326400,0,24418201600,0,74870947840000,24683656406,24557670891520323,61048619286720,17997824323,61192602943680,20065428696268867,102659591623680,0,61192605926400,96733266028340240,61048619286720,20065414021120848,4823420359680,102423471320269648,4823420359680,20065438768129426,74870949183680,24418202640,422571644318720850,61192601600000,100626555316020050,61048622535680,24557688889345040,4823418229760,253962269748429648,4823420384640,311463167761409426,75302899942400,1165345027,24203754132480,20065415440459331,254023303696560387,311467967590708050,102684006576320,20065438769473110,254023303693631747,0,0,24557670891520000,61192602943680,101579718656323,254561240428851282,101579722982400,5589710230,5903292141760,96733279319040323,102423471320268800,61048619286720,311463167692185667,102947559212160,96733279284428867,4823416832000,24557672310580048,61192605136000,20065438698905923,61048619288146,1343680,96733266028340611,23253192144000,96733264609280848,61048622535680,253962272846131282,101579722183680,24557685566668800,5903287669760,14675149123,0,307569878404505600,61192605127680,311463160787252050,5903292141760,311463157724160323]
def tc_chk0_0_5_1 : List ℕ := [311463157695418560,96733264609280000,101579719999680,17772852611,0,61048619008000,307569853726721411,0,254561222656000000,74870952112320,253962272846132227,61048619286720,20065428696268800,23253188886720,307569878144923011,422571647610311680,96756517803821571,96834849917645840,422577532895232000,100649808504627282,61198192652480,5903286272850,427063901154508867,254636093605183680,4829006819520,101579718656848,254561228245708882,96733279285772480,422594882801894723,5903286273424,254561237365760336,61048619286720,17997825040,96733266028339282,4823420368000,427063892069069648]
def TR_chk0_0_5 : List ℕ := [tc_chk0_0_5_0,tc_chk0_0_5_1].flatten
set_option maxHeartbeats 0 in
theorem chk0_0_5_chk : chkJobsT 6656025 2134033 4521992 R0_0_5 EJ0_0_5 (unp5 TR_chk0_0_5) = true := by decide +kernel
theorem chk0_0_5 : EJ0_0_5.all (sJ 6656025 2134033 ones0_0_5 4521992 R0_0_5) = true :=
  all_sJ_of_chkJobsT _ _ exN_filter_jobs0R_t0_len chk0_0_5_chk

theorem imp0_0_5 : ∀ q < 7, ¬ Rch 6656025 (TT &&& 6656025) q 0 (Cl 6656025 (Im 6656025 base.toFinset)) :=
  imp0_entry_lit R0_0_5 6656025 7 0 2134033 4521992 ones0_0_5 R0_0_5 bz0_0_5
    (fun _ he => by simp [R0_0_5] at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk0_0_5

theorem rfe0_0_5 : RF mm TT [(6656025, 7, 1)] base.toFinset :=
  rf0_entry_of_imp0 6656025 7 (by decide +kernel) imp0_0_5

def ones0_0_6 : List ℕ := [10, 11, 13, 17, 31]
def R0_0_6 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz0_0_6 : List ℕ := [3200, 204800, 53687091200, 2147491968, 17179935744, 34359871488, 0, 53687299200]
def EJ0_0_6 := exN 53687299200 2147625984 ones0_0_6 51539673216 R0_0_6 0
  ((jobs0R ones0_0_6 51539673216 53687299200 R0_0_6 bz0_0_6 7).filter
    fun j => !(skipJ 53687299200 2147625984 ones0_0_6 51539673216 R0_0_6 j))
def tc_chk0_0_6_0 : List ℕ := [615439206871756800,3793920,273129230491853712,65656065745920,215628365809461283,51185816393920,0,0,232099938304000000,51185816314880,0,84085833728000,775,0,349797080612762403,85453671576000,212932991283918882,51185811456000,349797080612762787,65008144044480,273129230024602311,55793258268800,232099958828442768,65656066810880,232099950608283655,2957760,212933011219970055,51185816393920,349797080612762311,55793259258880,615439211457740800,84085836952000,212932989068800775,270433863602938880,615587133361076103,215694001623859938,65656061952000,0,0,0,0,0,0,65676274892800,273129253759128738,0,0,0,0,0,0,0,0,57809014481920,232099974351565712,0,273129233503027200,349862724373427911,240541313764045712,85489707272320,355487275975071440,273129230180352000,65656065745920,12304283683,349797068308480000,355571346181272000,65020447527360,213080930074521600,4937920,232151124120393920,355571366390989511,149906428680320,215628342242191842,0,623673208496333520,51853949056000,349797082208102883,85381681916935,355187776552960000,12304281600,212932975656960000,4858880,0,0,84085836952000,273129233503029282,65656065022080,20212942883,0,65008140288000,349797081720321187,8548800,0,84085833728000,273129230180354082,51833736115200,623824749862912738,85381681914880,349797083938661575,615490377061195088,273129217720320711,65656061952000,212932988119950672,85453672109191,0,232151136419738787,4858880,273129217725178880,65008143283200,349797081720321187,623525269394227200,85453671309760,232099958516941511,0,349797068308480000,51185811457168,0,1168,0,355487272648602512,55828820632000,273213319336755200,57750434302080,349797083938661575,232151124120390928,84106046669511,0,270433877494477712,51185816393920,0,149885882065920,212932995869901575,273129217725178880,65656070500800,232099954086707911,8548800,0,0,0,0,0,0,0,273129217720320000,65656065292480,270433899628341283,55793259337920,13411841168,0,84085836685760,270433899628339975,51185816393920,355487272648601600,84085836685760,273129230024603682,65656065820800,212932991283917575,85381681914880,212932995869901575,65656061952000,212933011219968711,85453671309760,349797088521421511,3224000,615439204656640912,55793257624000,349797080612762768,615439203704832000,51185814796480,13411841168,0,0,0,273129217720320000,65656065745920,775,0,0,212933011219969168,51833736344000,270433884139828103,65008145225920,355487275971276800,84085837484480,215628345406157603,51833736190080,212932987961242375,0,0,55793262948800,270433884122522768,147942118138880,615439205141196800,51185814413760,615439211786548103,84085838586880,349797068308482055,55793262948800,349797083935437575,84085842276800,803,212932987961242787,84085836685760,615439206871757703,2995200,0,0,55793257395200,232099973867008912,4858880,0,147942113280000,221019053650638855,0,0,221019038023680000,85453671426240,232099953930958882,51185816314880,212933011704525511,0,212932975656960000,51185811456000,0,84085833728000,221318537441997511,3074240,0,0,84085836685760,270433884139828387,65656064909760,349797103871490055,85453671576000,232099953930958882,65656066810880,232099951715842055,0,0,0,147942118138880,232099958516941575,212932989556580800,349881154145203911,240541291128320720,4937920,149957873361920,615439207027508387,65656066810880,212933011704525712,147942113280000,212932991439667911,84085838586880,85473881293575,270433884148490402,212984161472173392,212932975656960903,85453671311815,8548800,0,55793258193920,232151124120395088,355571366390989511,57824641401280,212932988119950663,270485049418197831,15782708112,0,0,0,270433863598080000,273277159838458880,149921445148800,349797104359269575,85381681916935,85453671309760,273129231616717520,20528310400,615439191244800711,65656064909760,212932995869901511,4858880,212932996198707911,4858880,0,85453672145920,232099974351565712,55793259258880,212932989553357968,65656064909760,232099973867008912,4858880,232099958516941511,84085838586880,232099954086707938,355487275971276800,84085836952000,270433863598082055,55793259337920,215628365342209168,65656065745920,349797088521421968,51833736876480,273129253750581282,66951909073920,355187796765901575,65021555352000,273129238266927248,349797068308480000,51185814413760,615439226807808775,3756480,0,232099938304000000,51185814680000,270433899161090055,84085838586880,270433863598082055,0,270433863598080000,85453673210880,232099954086708103,84085837484480,615587133361875088,273180415836059682,149971284632000,12312831111,57844582244800,212932988119951815,85453672109191,51185820004800,212933011704525712,212932996203566080,615490377060050631,232151136419739664,615439191249658880,51185814796480,84098138010787,51833741668800,273129238262068103,55793258193920,57809010689168,355487272648602403,149885881229760,232099958516941511,51185811456000,221019050483713168,84085836952000,349797104338739975,51185811457168]
def tc_chk0_0_6_1 : List ℕ := [240485520025088000,85453671309760,20212941511,84085836685760,270433876369613968,84085838586880,349797068308482055,51833736194240,349797080612762403,0,270433863598080000,85453673210880,623824753029837987,147942117073920,355487272648602403,55828820632000,215712435825868800,57750439780800,349797083938661575,232155731563334928,623673209136640912,51199226253760,4860048,0,0,51185814792320,12304282786,270433877494478855,65656066889920,12304283655,57809019236800,212932996198707911,221019058236620800,84085836952000,212933011687219975,4858880]
def TR_chk0_0_6 : List ℕ := [tc_chk0_0_6_0,tc_chk0_0_6_1].flatten
set_option maxHeartbeats 0 in
theorem chk0_0_6_chk : chkJobsT 53687299200 2147625984 51539673216 R0_0_6 EJ0_0_6 (unp5 TR_chk0_0_6) = true := by decide +kernel
theorem chk0_0_6 : EJ0_0_6.all (sJ 53687299200 2147625984 ones0_0_6 51539673216 R0_0_6) = true :=
  all_sJ_of_chkJobsT _ _ exN_filter_jobs0R_t0_len chk0_0_6_chk

theorem imp0_0_6 : ∀ q < 7, ¬ Rch 53687299200 (TT &&& 53687299200) q 0 (Cl 53687299200 (Im 53687299200 base.toFinset)) :=
  imp0_entry_lit R0_0_6 53687299200 7 0 2147625984 51539673216 ones0_0_6 R0_0_6 bz0_0_6
    (fun _ he => by simp [R0_0_6] at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk0_0_6

theorem rfe0_0_6 : RF mm TT [(53687299200, 7, 1)] base.toFinset :=
  rf0_entry_of_imp0 53687299200 7 (by decide +kernel) imp0_0_6

def ones1_0_0 : List ℕ := [8, 21, 24, 27]
def R1_0_0 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz1_0_0 : List ℕ := [832, 3407872, 218103808, 17039424, 68157696, 136315392, 0, 221512512]
def EJ1_0_0 := exN 221512512 153092352 ones1_0_0 68420160 R1_0_0 0
  ((jobs0N1 ones1_0_0 68420160 221512512 R1_0_0 bz1_0_0 6).filter
    fun j => !(skipJ 221512512 153092352 ones1_0_0 68420160 R1_0_0 j))
def TR_chk1_0_0 : List ℕ := [678144172090595136,189664173457590165,679476018189095472,189664173457589973,349874339416455216,681751120011858480,349911910089013845,3622782278965104,180235285119555646,349888214702412294,349911913642214208,64775168074072944,64812740485501449,681751119974777670,681751116664879688,348240314035520072,348240314035524144,3644915747816304,45386257660826160,180235073122523998,349878715568017946,180204378247844400,346287553288524314,64779672875881008,64782045610430982,3627503313670662,349911913679458366,349911913652978496,66576681576516144,349911522300842496,45160820081478192,349911569225028144,180235073088221040,681750775557591558,346960509126470517,45160823382699888,347636807742292848,351832609513198128,131502136250386992,3621216763385664,349874341263159934,349911522300400176,44935385838045744,145929538852803120,351832609513198128,349911910091672112,45160478963126832,346271873676613440,3644524388602416,349911913679295024,349911522300842496,158555468670033982,3644915767492628,131502138652021296,349911909565498176,349911909602511934,349911913642361712,158560318101312048,530279429571334674,145929699674804784,45160503678669360,158593381676094000,347639156026251090,349878715610485296,43958504105003568,3621241224594240,349911913679346526,43958504105003568,681751119974777664,349911913637265992,64812419133461040,349911913679737350,64779542416249392,346271898132730374,349874019953791536,45160432038498816,349911910332315696,349911910091672112,43958161638756912,681751116676385328,180197497401588584,67027553651446278,64812740485112158,347639156015514438,3614220892426800,67027945030341168,679478362348225392,349911913679734488,180197500749009456,346304965747470162,349911569480274480,349911593941094014,530228613515931456,349911913679737392,678111104470385520,681751122135663483,681750800273572440,346737423156167547,349911522263466816,349911569225028144,349881218769973104,678111104470385520,348240314035521416,678799715458798128,349911913637266293,349911913679532670,158555493131242558,158593385752957449,681751116421581321,349881169839833973,681751117615974960,349878846027647451,348242662308893232,349911913679732784,349894525649688432,201839188081121136,349911913660084058,348242664499034160,349911913679737417,678574277624646192,349911910089013845,348242662308893184,44935389173961264,189663782078308414,351773144382362160,44935044464890416,681751120012300848,680081869127596629,346271873671547355,349878821608935984,678574281215365680,158555813379490389,64775168111596038,43958507452420614,43958507452057438,43958161638756912,527297724418701360,349878715610485296,64779542378726208,43958507452420617,349911913679737392,681751119974777664,349911909602870120,346724895429315120,64812740485501488,64781890652095302,349873995492168201,349911567866516016,349911732554371632,158555468670423600,346304619971596809,678799715458798128,349911910077512264,349911913642214208,349911913660056384,349911593431485502,349911909602668894,3627503293989696,349911593941094014,678144168040128862,346960505790317016,349894501225910832,349911913679737392,3627503271203376,44935044464890416,678799715458798128,346960505790315381,349881169839837744,349911909602613598,349911522281189184,158555493131604528,349911732300009993,180217660634339184,678574277138502170,349874341305828213,349911522300842544,3644915732748096,349911593431642462,678144170213849136,681751120012298696,681751116410077064,681751120012298120,349911911266598792,144953048509766494,349911732554371632,347787098780650032,678144169545878064,158555811492774363,158593385728382802,158575997718286866,349911913660084050,3644915767218238,349911913637009470,349931482624475184,347636809285028400,348242662308893232,3644685210604080,44935389173961264,349911913679347774,679476015617591856,349911911278100373,347636809454893104,349911913652950896,349911913642214208,347776921386500976,681751119985514352,347636809285025672,43958116073525808,349911913679295024,346950329672747568,678144168515160624,678144168515156552,346950329672743496,349878715610485296,65599803443040816,349911913679374174,43958507452420656,43958161638808414,64775168111596080,681751120012300809,678144168515156552,65600194821931880,43958161639199280,681751120012300848,678789536005306952,349911913679733608,64812738072361008,678564105364099590,349911910077512264,349911732299567664,346724896618400304,678144170228009520,201839186229150168,180235073096155977,64795327989207570,349911913642214228,349874341305626974,64775168111596080,349911522300842502,679465842337829424,180197500749006536,349911913679732762,349878715585348464,64790501025305136,349889674182017876,144952657131262512,346304961707954736,43958113660389936,349911911266601520,189438557834069854,144952657131262512,37967872316254]
set_option maxHeartbeats 0 in
theorem chk1_0_0_chk : chkJobsTN 221512512 153092352 ones1_0_0 68420160 R1_0_0 false EJ1_0_0 (decR (unp9 TR_chk1_0_0)) = true := by decide +kernel
theorem chk1_0_0 : EJ1_0_0.all (sJ 221512512 153092352 ones1_0_0 68420160 R1_0_0) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N1_len chk1_0_0_chk

theorem rfe1_0_0 : RF mm TT [(221512512, 6, 6)] base.toFinset :=
  imp1_entry_lit R1_0_0 221512512 6 6 0 153092352 68420160 ones1_0_0 R1_0_0 bz1_0_0
    (fun _ he => by simp [R1_0_0] at he) (by decide +kernel) imp0_0_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk1_0_0

def ones1_0_1 : List ℕ := [11, 19, 24, 25]
def R1_0_1 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz1_0_1 : List ℕ := [2240, 9175040, 587202560, 17039424, 34078848, 545261568, 0, 596379840]
def EJ1_0_1 := exN 596379840 50857984 ones1_0_1 545521856 R1_0_1 0
  ((jobs0N1 ones1_0_1 545521856 596379840 R1_0_1 bz1_0_1 6).filter
    fun j => !(skipJ 596379840 50857984 ones1_0_1 545521856 R1_0_1 j))
def TR_chk1_0_1 : List ℕ := [349911913642241856,86416855443615600,86454427855016455,681751119974805318,681751116497664587,347635242264085067,349911707413713456,349911913662719856,349911666645241726,211080035187763056,349874341305827376,44784754799399472,679474452673516080,349892112141437107,681751116424235594,348465748278953683,349911756760748592,3644915750470512,45235968165204528,180235073122524286,349874184386843165,44183597241586224,346727243228041776,211080090368070192,180202796424811056,349911666645078557,86454427818525552,349888239121125894,470425243931184,3644911690253182,346737423156171312,45160432038118270,351833351502352944,45160432001961840,681751116510054960,349879636981629528,678111104507371870,86454427855013592,346802392052716038,180211398563912830,349911568120877586,346802392052716080,349878740028808318,349874337706265136,51397837485691440,349911913642241904,86454427855016496,180197500711513926,51397837485686790,3644915725029888,346802387975463262,346737423156171312,44183550316958256,346808654114643070,346802388538083888,3644915730121536,349911569225090494,678110998471815024,180235073122911955,348010970080009158,144141878846197630,349874184471777810,3644524388602368,346808654115033648,3644915767107454,180235073122681726,346737423156173766,45160823417393712,144132485752611166,3644915767492614,349911522300400176,3644915725029936,44784754799399472,349911909580492608,349911913679295024,346271898132451198,346304629059605040,349878846070116912,180197500749009456,167421328078786374,167421328105821770,52449472575914878,346304574405534046,678120456805797744,187448968912750296,349911909602873863,678111895418888542,349911911110885080,349888239121125936,3644912180316720,349878854223843888,678652556994335280,349878846027645625,349911913637270016,349911913642361664,52449527738995248,45160823417393712,349912117522522462,45160823380911936,52449527738995248,681751116424235568,681751116424231512,166819775241960121,349911756760748592,211155234606273072,346304629059605040,144165594173723184,541652089392967,346733509367222832,211155571331105662,349911910091667504,51998995467797374,349911910172178480,349911568120877616,346802388453149232,678144168517814832,86416851881540171,349911915766492998,44183550316567678,349911576274656382,349911910080170544,44183550316958256,349879522829455920,86454427855016448,349911913642241862,44183596137435696,678143834712309886,681751120011854411,678144172117377611,681751120012299001,681750783286641235,349911913637265995,86421254210408304,44183550316958214,211155179952591408,349911913679295024,348466531521120816,678144168524892720,349911912046052089,211155414497432112,349911913679739792,44784754799399472,349911568800407422,211155179952586800,144165594173723184,187411396501425990,528813929859568157,144132485795467824,349911913679737350,211155226452156286,466507377941950,346733509367222832,44785099678339632,678144172116991870,678144172117377619,144165594173721336,349911522283815751,678144168609827376,187411394904277752,349911522263466823,211080035204400574,349911756760810366,349911910172183088,348465748278956592,681751120012300800,349911910087244371,678647860447597104,348465750721247923,51998650588795440,681751115935437360,349911910172179123,346808650038170112,180197500712472432,51998995431640925,51998604089283120,51998995468177968,681750728616388416,51998995468174003,349911576954143614,3644912259938352,349896743458361904,349911913662590784,349892046931636080,349911913642241904,349892046931636080,681751117856623152,346727243228037707,349911913679732784,349879522791960432,86416855443615600,86416855443615558,349879522791960390,349911568121319984,678641594308416048,349911913679733419,678566453637468720,346727243705334347,51397446106796592,86454427855016496,86416855443615558,346802392052716039,346727243705338416,86454427855016496,86422036967239494,349911913679737351,44183941673398080,86421254246945328,349911913642241862,349911912046049328,349892112157101936,187411396512042864,131351457760487261,131351849156166526,131351692322345520,681751120012123582,678144172117378771,349911913679292595,349912117522911744,349888198368153456,349896857610539568,346304963636218416,678572715699786288,349911913679733331,144141878862139248,349911913657356119,349888198372577088,3644915767218046,349911913679346814,349892046911233150,86454427854737278,349888198368153431,348465748278956592,180215206397268528,349878740071666205,3629851570012992,349911667069814206,211080035204501854,349911756760957054,681751120012300800,678144172117377611,349911913679293176,86434561129370160,349911913679737350,3644570208637488,130750691173913136,681751120012020862,680304956532703403,678144172117379832,86454425699336363,86416855481111046,86454427855016454,86454425699334151,349874341263364615,86421254224490352,37967872578071]
set_option maxHeartbeats 0 in
theorem chk1_0_1_chk : chkJobsTN 596379840 50857984 ones1_0_1 545521856 R1_0_1 false EJ1_0_1 (decR (unp9 TR_chk1_0_1)) = true := by decide +kernel
theorem chk1_0_1 : EJ1_0_1.all (sJ 596379840 50857984 ones1_0_1 545521856 R1_0_1) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N1_len chk1_0_1_chk

theorem rfe1_0_1 : RF mm TT [(596379840, 6, 6)] base.toFinset :=
  imp1_entry_lit R1_0_1 596379840 6 6 0 50857984 545521856 ones1_0_1 R1_0_1 bz1_0_1
    (fun _ he => by simp [R1_0_1] at he) (by decide +kernel) imp0_0_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk1_0_1

def ones1_0_2 : List ℕ := [0, 2, 24, 27, 32]
def R1_0_2 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz1_0_2 : List ℕ := [13, 218103808, 13958643712, 1090519041, 4362076164, 8724152328, 0, 14176747533]
def EJ1_0_2 := exN 14176747533 4445962245 ones1_0_2 9730785288 R1_0_2 0
  ((jobs0N1 ones1_0_2 9730785288 14176747533 R1_0_2 bz1_0_2 6).filter
    fun j => !(skipJ 14176747533 4445962245 ones1_0_2 9730785288 R1_0_2 j))
def TR_chk1_0_2 : List ℕ := [180197500729356096,3644915767492634,346511988912738864,348547157276576304,349897632257069616,681751120012301088,349911912130101720,678143990992253566,681751120012538331,346494768241363808,3644914224937008,350137347923030110,348522111171482160,349911542895727152,346494764379032112,678144170574826032,218895088977103320,349911913934541360,681976554255733248,348240314035521984,350137347923169792,349911936251546160,23518744668983859,180199657239925296,349914286414287363,189438347815584624,237908667067716144,349874159925662234,349911913637270064,681751119972298608,3644734387765538,346494768241195102,346494768241365552,237908665158879792,349911913639735130,21529367935165296,349911764914917891,681750939312050736,201839007418269986,681751120012540442,189664173457591128,680081868601224048,349897632214600155,23744570291311152,1975664356650864,23744570291306544,349911909602869296,227770309472112,349874159925899614,3644911690633776,349911909602873904,349911522300400176,349894501185880944,21493770481488432,349911520411465754,349911913637270064,21529361903602224,349911520414119939,349911913679295024,349897632256864894,349911909817403952,680062299696714288,349911912130099490,351790742463072816,348242664836123184,349894501183443504,21865951596280368,201876760492429872,21865560197492570,680085782430405168,349911909602429408,1979578400131632,681751120012096606,21865951596036386,680085782410797936,348547155089082848,349911542895727152,348223097400781680,349911518438504496,681751120012303248,346494768240918818,349911730431447600,190039505817752112,349911542895522910,349911542895727152,349911542895308062,349911913679737392,678143801332952350,237946239441619424,348240314015916890,349911913679732784,681753468285670224,189438557833988568,349911913679760432,678126759663582768,349914261953104344,349894501225938480,349912117525589040,349911913937195520,349874341305831984,367929044991157104,349914261953336880,187785161501133360,349911913934569008,180197498840173104,346304965784813594,678144172120035891,349911936251544024,349911522303496752,349911913679737683,349894501183443504,678144196833366579,21491793372563936,349911522281235267,189438557834433072,201839188102382400,371779035292684833,349911762876486192,23744201630667312,349897632257069616,180197500732867440,23744570291311134,218294322373097086,218294173608251952,346514335299385392,349911912130103856,349911909562843968,351790532374565424,23518767132430896,349911913679737392,23744201630667312,349911545018676862,23744201630224944,349911912130103856,681750751351214640,189438739214158680,349911764914749790,349897697444418096,349911913679737344,349911542895308062,218895088976938078,678333970496898142,348547159165944098,678333973031368752,237946239441620096,3644915767497246,349911790055436382,349911913679737392,348522109345811283,240536776346620464,681976554255733296,348772589332515672,349911542895727152,349911762876067102,678333974573929008,346494764379027746,180197500749009456,201876760492429854,180235069282695171,678353543518671390,349911912137180000,349911789630460464,180235073125596720,201864851761844762,371761622796390945,348522110916678192,349911913679295024,189438347835265584,349911913679737344,371553601049252691,349911913679765331,349911912130099248,201876760449962496,348240316223015427,680079520368087600,7064001792885051,349876522215461406,7083966023520816,681751120011858462,681751120012298688,189438345926427074,681753468285665328,348522110916676056,681751119972068160,348522110916676034,349911913659853632,346304964213946416,201876760492429872,7101574147141466,7087097012212254,189663992332227102,3644764964246064,189663992332501342,349911913679732784,349911913679569246,351790348956871728,349911913679295024,7083966023520816,349897436551258970,180197500748567088,681751120012300826,678144170546512344,189664173457591104,680081872718320201,349911913679735616,201859372480130928,189663782059044698,216490848426054144,201859372457316912,7101574166352410,7064001792889374,21529365746471454,7101572257953818,680062303773577758,349911912108868416,349911913659853632,349911913663669056,349911790055157022,218895088976938078,678333970496898142,237946239441849824,349911913679737370,21529365746471472,237934371481905987,349873970521379361,349911762876486192,349894321801450032,349911909602703454,218895332270685744,348223093364150832,349911934064054832,349911936251546160,349911909602668894,349911913679765280,349911913679737392,350139514816606558,681751120012300848,3644913878122968,349911732299805022,349911913679737392,3644915747816256,349911732299805022,48]
set_option maxHeartbeats 0 in
theorem chk1_0_2_chk : chkJobsTN 14176747533 4445962245 ones1_0_2 9730785288 R1_0_2 false EJ1_0_2 (decR (unp9 TR_chk1_0_2)) = true := by decide +kernel
theorem chk1_0_2 : EJ1_0_2.all (sJ 14176747533 4445962245 ones1_0_2 9730785288 R1_0_2) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N1_len chk1_0_2_chk

theorem rfe1_0_2 : RF mm TT [(14176747533, 7, 6)] base.toFinset :=
  imp1_entry_lit R1_0_2 14176747533 7 6 0 4445962245 9730785288 ones1_0_2 R1_0_2 bz1_0_2
    (fun _ he => by simp [R1_0_2] at he) (by decide +kernel) imp0_0_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk1_0_2

def ones1_0_3 : List ℕ := [1, 5, 11, 25, 27]
def R1_0_3 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz1_0_3 : List ℕ := [42, 2688, 704643072, 33554562, 134218248, 536872992, 0, 704645802]
def EJ1_0_3 := exN 704645802 167774242 ones1_0_3 536871560 R1_0_3 0
  ((jobs0N1 ones1_0_3 536871560 704645802 R1_0_3 bz1_0_3 6).filter
    fun j => !(skipJ 704645802 167774242 ones1_0_3 536871560 R1_0_3 j))
def TR_chk1_0_3 : List ℕ := [678144172080770880,21790806848226155,678333191816139312,22091385839469217,678336322847298096,346802392052711717,678144170485463088,349911913637268217,211155571331486208,51397468655178288,348468100629189168,349911912047818800,86422151156912714,678652556994335239,349876310218558203,681751116510054960,348466531036741925,349911520667154480,349896857653006896,349876310220785520,681750782607168048,14315469956628769,346304965767579459,3644544898552368,349911913679560126,349911542810373310,3629859700524912,187448968912336318,349876310261027331,201839188082042688,346493985483575817,346794564474819120,201876760492010686,201876760492429827,187448632697147907,346304962270181383,43171053115986480,346497116514734595,86422036961886334,349911543150088711,346497116514734640,349879522786607230,349911909820058160,349879522829092990,346952678203570224,678333191816139312,349911913679733025,678633770807382576,349911592582054561,681751119972058992,681750798914618041,349911543150526757,349911575425700400,22091015310266928,349911913679737392,22091015310266928,349911910177486896,349879636941631296,535390625843760,681751120011920830,23744570291306811,678652552880990064,349896873917989561,681751120012531248,3644579551887675,349911913636853182,349911909602869296,346512771670111678,349911913679737392,349911545018676862,349911909839517744,349911910177491504,23744201630667312,52449495293956656,187416692214649392,349911910349125639,681751119972058992,201838817249575609,187411396504153929,346493985483575837,349911913679737344,3609312348404926,349911913636890046,349876310261027376,349911913679318206,14279866537923120,211155179952591363,23744570291311152,187448968912753200,187411396502366023,346304961667952455,14279866537923120,187411394892773379,3644915767492637,678353543518671408,346497116514732793,349896743458361904,536016863200135728,22091385839473200,349879441249718832,349911543150112318,349911912028359216,349911755656660414,43171053098839920,349879522786988547,22091015310266928,3644578362806832,3644578362425470,22091015309885566,348450879957815856,22090994460578352,349874341263364608,349876342875935280,50946598469620224,349911913679737392,86454424340379696,22091015310266887,678336322847298096,346497112655051045,86416855481111088,43171053115986461,346802388538083843,211305469448213040,187448968912755696,43171053098987335,201861720730685955,23744234075263517,3644547106853424,211305492166286974,530259308425253376,22091385839473200,680305737369309744,349911913679293177,3644915725029888,349874341305831984,23594280795684912,209652305845886398,187411396538847792,3644915767492637,681751120012300848,678144168257698105,3644915767053051,211305860827107888,22091049623867952,349911913679737392,43171051464603696,209652340159664643,346304961707954762,201844483794326064,349896873943461725,187433912843555376,346497116514737095,346497112437871152,535394140475952,346802392052537470,681751119969828912,348455572644870841,211155179952591408,349911909602873904,348466531250391600,678144168254163504,14277895949042425,14315469939615555,14300413887435267,349911913662719811,3644915767078078,346304965742173630,14315465879769648,349911913639495491,346304965767800640,14315469939615600,349911913639495491,349876310220785472,14279866537923120,349896661946320707,349911909602873929,349874341305831984,349911542810350128,349911755656621246,14315468305250352,209652305506324995,678333191816139312,348466533479921953,680305737369309744,349876310261023009,349876342833467952,681751119969833520,681750961989157157,21790806848225569,349911542810373310,3629696623759920,349911909602696638,348466531250391600,349911909816519216,681751119995098944,349911912028355233,678144172080678768,43138613343338789,349911909602873865,349911575765439024,3629696629524336,346794564474402430,349911910156257840,50646390007200958,349911543150088752,346952678033705520,678144168602749488,678144168257698085,685680121461029,349911913679295024,349911913679356030,349911522260637504,349911543150531120,349911575425318078,678144172117381680,349879522829454053,3644545747480702,681751120012300848,678791884366265003,349911913679733611,14315468305250352,678333191816139271,349911910165101227,349911757015552560,348468097105709616,50646390007583232,211305704162923056,346965202170722352,349879636981633536,201844288087879488,50646390007583261,201839188118524464,3644915767054877,681751115935260286,3644912244013729,349911909602696830,50646051753546288,3644915767497264,346794564474639934,349896694541764464,14315469956190768,201861720736450375,678333187739275805,3644917890859681,50646051753546288,14277897582727728,3644577513460231,681750781758086590,678144172117377697,681751120012296865,681750961479549601,50646390007579297,349911575425318078,349896857610539568,349911913679737344,349911756845706430,211155179952172222,349911913679560126,349896857635989312,349911913679737392,14279866497681264,349911913639495491,349911912046049328,21790435979285040,349911756845683248,14315469939615600,349911913639495491,21790435979285040,349911756845948350,21790806848229936,349911913679318206]
set_option maxHeartbeats 0 in
theorem chk1_0_3_chk : chkJobsTN 704645802 167774242 ones1_0_3 536871560 R1_0_3 false EJ1_0_3 (decR (unp9 TR_chk1_0_3)) = true := by decide +kernel
theorem chk1_0_3 : EJ1_0_3.all (sJ 704645802 167774242 ones1_0_3 536871560 R1_0_3) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N1_len chk1_0_3_chk

theorem rfe1_0_3 : RF mm TT [(704645802, 7, 6)] base.toFinset :=
  imp1_entry_lit R1_0_3 704645802 7 6 0 167774242 536871560 ones1_0_3 R1_0_3 bz1_0_3
    (fun _ he => by simp [R1_0_3] at he) (by decide +kernel) imp0_0_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk1_0_3

def ones1_0_4 : List ℕ := [2, 4, 14, 15, 27]
def R1_0_4 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz1_0_4 : List ℕ := [28, 114688, 469762048, 67125252, 134250504, 268501008, 0, 469876764]
def EJ1_0_4 := exN 469876764 134266900 ones1_0_4 335609864 R1_0_4 0
  ((jobs0N1 ones1_0_4 335609864 469876764 R1_0_4 bz1_0_4 6).filter
    fun j => !(skipJ 469876764 134266900 ones1_0_4 335609864 R1_0_4 j))
def TR_chk1_0_4 : List ℕ := [678144172097497920,21865951596037646,678333974573929008,22016241091660226,349874337443493936,681751120011858480,349911911793015074,3609336769753968,201876972488912350,349886600264471066,349911913651126080,201839188098871152,108096115224531484,681751119992527696,681751117265616399,347481038979516891,346494764164502064,3644915727264624,21865951596040752,21529365746172190,349894525644624387,108060617804272176,346269370477367811,108060519959548464,108060519959548432,3609320502514192,349911913679318302,349911913659853632,21865556376930864,349911522300842496,21865947745208880,349911731450221104,115310010974257008,681750751351214595,347481825814407483,116623478545477488,348223093324148592,351830098165289520,116623474724915760,3609336790084416,349874341262945758,349911522300400176,22842829457017392,681751119992417088,22016241091658020,3644915738784624,21529365746052382,347481825814174659,22016241091662384,21493770438602206,3644915767492611,349911522300400176,3644915725029936,22842463637721648,349911909562641216,349911913679295024,346269386784523774,346304595170677296,349876424413205040,115272438640464432,22842833277468483,22016241091892810,347481821736889822,201841369028153904,681750728590938627,116623083366366735,346514337186107952,201876496811020848,347481823067486211,349911913660084032,115309641334510128,349911913679737347,678353543518671408,237942103523643,346269476518285872,115272438640459824,349911913679737347,349876522217926464,116623478585181694,346514333108946430,201841369070621232,349911910932166659,349911522260609904,21529101980127792,347481040308811779,349911913639504704,21529101980127792,349911910932166659,108096115224112414,349911909817403920,21491793372566064,346304965744585539,349911649913393712,349911542895308062,530223810965314368,349911913637270064,22767318804976176,349931482595859264,346504939975765872,115310010985749360,346304595000365571,347481038979519024,21865580811588144,349874338558265904,3619594169883504,678144172116964990,3644911927279119,227766466791984,115796494980459934,21865951596040752,349911909602666782,349911913639504752,678108682810736496,681751119969829154,349911542895724046,346504940015562142,349911543999877680,346504940015562142,188686900357157424,349911913679295024,346496329896380976,678144170219162160,35919583054021070,108096115184317251,35939565447860762,349911522260628291,349894321843917360,21865560217145904,3644917890444574,349911913679737392,21493770441255792,3644915747613530,349876318372287024,678333974573929008,348223093364148686,349931112010338864,348223093580450352,35957157326148144,35921578328404803,349873970691248643,349911731450663472,3609336769753920,349894419688641072,349894419646173744,678108682850849328,349894419688636719,680071693016222256,115272438640462286,201839188118524419,22842833317581338,189664173457406590,189663992332227120,526861729185380400,349876522257928752,349911913679737392,115274521747837488,3629093272547139,349911913636852222,349911913679531422,188687291695939392,681751120012296240,348242664499035662,349876424370737712,349886592068276784,116547963053658672,346304595000807984,108070793613070896,349911913679737360,21529365746471472,108070793615305539,349911913679737360,349876318374521712,346494764379027504,349911913679737392,349911542895284784,346494764379027504,349894321801450032,349911913661641536,349886494237289328,349911913659853680,349886510544761712,681751118103464496,348223093364148674,35921578368619056,349894321843917315,3627323911793472,349911543065177566,678144172117174558,349911913679290658,349912117522911744,349886494225787760,349911913679737392,35921578328404848,349911913639523139,349876334681994048,349911913679530270,187785554733609792,21493770481488432,349911913659853658,346304963898095664,115310011014369840,201876760463818576,201859372457316890,116623214903628314,3644734642573872,204091701355655806,348242666385756720,201839188118524464,349911913661853532,21529365746471472,21511773881920336,678144172117381658,349911913679735451,3644732518909342,115310011014183550,21504052331205136,349911913679737370,116623214903772670,349911913679439358,349911911770896432,115796492224252464,349911911770901040,189663992332370398,35919584952242736,116548333837668892,21865951595742622,202363469066211888,116547963053216304,681751120012002718,349911522300840398,3644915767497264,349911913636850974,116548070071325232,116548333837668912,116548070071027102,678144172117381680,349874341305829826,681715541054771712,349911909817399586,347473211616147504,447024]
set_option maxHeartbeats 0 in
theorem chk1_0_4_chk : chkJobsTN 469876764 134266900 ones1_0_4 335609864 R1_0_4 false EJ1_0_4 (decR (unp9 TR_chk1_0_4)) = true := by decide +kernel
theorem chk1_0_4 : EJ1_0_4.all (sJ 469876764 134266900 ones1_0_4 335609864 R1_0_4) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N1_len chk1_0_4_chk

theorem rfe1_0_4 : RF mm TT [(469876764, 7, 6)] base.toFinset :=
  imp1_entry_lit R1_0_4 469876764 7 6 0 134266900 335609864 ones1_0_4 R1_0_4 bz1_0_4
    (fun _ he => by simp [R1_0_4] at he) (by decide +kernel) imp0_0_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk1_0_4

def ones1_0_5 : List ℕ := [0, 4, 12, 15, 21]
def R1_0_5 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz1_0_5 : List ℕ := [25, 102400, 6553600, 266241, 2129928, 4259856, 0, 6656025]
def EJ1_0_5 := exN 6656025 2134033 ones1_0_5 4521992 R1_0_5 0
  ((jobs0N1 ones1_0_5 4521992 6656025 R1_0_5 bz1_0_5 6).filter
    fun j => !(skipJ 6656025 2134033 ones1_0_5 4521992 R1_0_5 j))
def TR_chk1_0_5 : List ℕ := [116397652963154112,349911913934541360,35957157326314320,349911522303054339,681976554255728688,35957157326145237,22015849672553283,349888214702651952,115272438611853168,158593385753399824,349891345691103762,93642985768407600,679321032146735634,347636811856528911,349911910930397232,349911938140941360,371553601049247792,3644940228678208,349911913679458366,3644545832415454,681976554255728691,116398068803225100,349913870576865840,349912056369959472,367911212810162736,349911522300842496,349914258102274608,681751119985431360,346504944092627247,23293701764388672,681750856330891850,681725806597030197,349911913695215925,35957157348732382,35970852840786435,349873970691248643,3644524388602368,346496333756944944,349911915165676030,35957157325729246,349911910923323907,351868025396187936,349911910933056048,22015870477521456,349911913637297952,346304961707950128,349911522300842544,678344150425190448,349911909605081391,349911913679295024,346269386784523774,346304595170677296,349876424413205040,115272438640464432,22842833277468483,22016241091892810,347481821736889822,158557945366762032,681750728590938627,116623083361058319,346509640639369776,158593122071990832,347481823067486211,349911913652950848,115309641334510128,349911913679737347,678348846971933232,237942103523637,346269476518285872,115272438640459824,349911913679737347,349876473295509312,116623478585181694,346509636562208254,158557945409229360,349911910930397187,349911913637270352,93630775703491440,349913870545572688,116398044342047280,349911649743082320,116398044342047568,349911913679737680,349911938353254960,347479477540803072,678144172120063536,349931478770989356,349911913679732784,678108658349527920,681751122135664140,681750750331994421,346504944092628492,349911913637270304,367946653125694272,346304701848605235,347479474791467568,3644915727439680,349911544509187582,130825444800287232,349911649063604784,349874342837310000,349911913682391600,367911163847688048,116398044342042672,347629767036425040,681751119972187968,347629767036420399,349911913639624512,346304963205347376,35957157326148144,93668323604640579,93644551241519634,22015870477079058,3644668138738224,3609336769753986,351264519140332080,371741462918779440,349911522300844944,371779035292684848,349874341305833730,349911913679760432,476155087422442320,351754953417478704,349925632705810992,22016241091662384,22015870477102558,349911518440273968,3644913188031024,346304595170258398,349911666050978352,349911666050535984,115272068960604720,349911666050978307,93644551243874160,22842441938686482,131501747273126448,678344150425195056,347636811856529493,347636809285023792,351755092002225984,349911544509485616,349911913679737392,22842463637721648,678143957867700286,681751120011854127,3644915767494348,347629767036006910,93668323644854784,349888214675625808,349911543999435312,349911649743082032,349911649743552048,678144172116939315,349911910930398732,349911913679737392,93642985771089456,349911913679737360,371741462918807376,349911913679737392,349911913892074032,476155090001936160,349911697985966640,479762039269937712,115796886359560752,351264519140032990,349925611941222960,22015870477521456,481077070999441968,346496329896376368,367946653154499120,346304965784818176,371553601071370800,349911913679737408,35921578368619056,349876334681994051,35921578326151728,349911913695662595,351264516383914032,349912061978300976,349888214659945008,349911913679737344,349911649998030334,131501747272847422,679321028069593150,347636811856528911,679321029575227440,158593385753397333,3644915767497234,349911699430055998,349911913679737392,349911913695830080,349911911447967792,349925739383738928,681751119989053248,477331950031259151,681751120012300848,679321029400051215,349911913679734287,681751120012302528,479761773280691716,158567982647136816,349911913652950866,349911911432927280,349886575774651248,679763286221050704,116398064726362180,681751120012002526,349911522300839628,3644915767497264,349911913679732787,349886575774651248,93642985768407600,349886575774651216,349925611941057072,349911522300400176,349911938395303390,349886510575686192,4656]
set_option maxHeartbeats 0 in
theorem chk1_0_5_chk : chkJobsTN 6656025 2134033 ones1_0_5 4521992 R1_0_5 false EJ1_0_5 (decR (unp9 TR_chk1_0_5)) = true := by decide +kernel
theorem chk1_0_5 : EJ1_0_5.all (sJ 6656025 2134033 ones1_0_5 4521992 R1_0_5) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N1_len chk1_0_5_chk

theorem rfe1_0_5 : RF mm TT [(6656025, 7, 6)] base.toFinset :=
  imp1_entry_lit R1_0_5 6656025 7 6 0 2134033 4521992 ones1_0_5 R1_0_5 bz1_0_5
    (fun _ he => by simp [R1_0_5] at he) (by decide +kernel) imp0_0_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk1_0_5

def ones1_0_6 : List ℕ := [10, 11, 13, 17, 31]
def R1_0_6 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz1_0_6 : List ℕ := [3200, 204800, 53687091200, 2147491968, 17179935744, 34359871488, 0, 53687299200]
def EJ1_0_6 := exN 53687299200 2147625984 ones1_0_6 51539673216 R1_0_6 0
  ((jobs0N1 ones1_0_6 51539673216 53687299200 R1_0_6 bz1_0_6 6).filter
    fun j => !(skipJ 53687299200 2147625984 ones1_0_6 51539673216 R1_0_6 j))
def TR_chk1_0_6 : List ℕ := [349911913651144512,51322692701260608,349911909602873904,347477908509706800,3644578362806832,349911913679606782,3644578532294974,349911913636888606,349911650167816222,349911650167816318,346802387975471230,253386528222270000,116773376702206512,349911910164220464,349901431857220464,3644912251980336,349911909602492446,51322692737880576,51322692737750014,51322692737582398,351865673607297072,349911649828016688,349911798124368432,349911912476031024,349911804748973374,349901603093477232,79202959662643056,681751120012300816,349901488927457983,681718745469473328,351833449304605357,681751117263850032,349874003900695231,681751120011858480,100881882029998765,230732007945785872,349911910934820871,349911522264231792,86454164343476784,347483388584835079,349911913643126592,86454164343476784,349911910934820871,129737802593665150,349911910165105168,79202959691272752,346304965748198215,349911650168197680,349911576274665598,530226933846275904,349911913637270064,51547789746491952,349931482595850048,346803953455005552,100882219406100336,346304628294750727,347483387252888112,51397500080558640,349874338560920112,3619618631092080,678144172117002238,3644912270556685,535390625843760,681751120012177534,116473191298155178,680745647210498928,349879514633257642,530259308383228416,346803957568295472,349901440004718622,349911910164220464,349879514675430430,3644915767497264,349931927892262942,79240532036548464,349911913643117383,51548129153021760,51548126981313097,346272566744189760,3644524388602416,349911913679295024,349911522300842496,79202622456070462,349874341305827335,678118842394661424,79240532064731818,100882219434688519,679319466631156231,349879685861524159,116472797710520832,79240532064798718,347480256185109319,349879685903995440,116473185592920624,3619586016147264,349911913679606782,51548123468450352,349911913679737392,230700115876041264,230694771277877767,349911577973740039,51547735602119998,536959656055296,536955579191856,678657253541073456,678657249464206015,116473189089854989,349901488927163710,347477907948360240,349901440010956656,349911913679732784,100882219434311806,51547735590635335,681751116499438128,51548126981309101,349911910166870064,51548126980931902,349874341269221184,349911650167755312,347483387815119408,349874337791199792,116773504569119280,349911913679737392,51397837485691440,116773504569180286,349911913679737392,349911576274665598,349879522792845120,349911913679737392,349911910165100592,349879522792845120,349911805088567856,681751120012296240,681751118881143466,680750343793853098,129705403547569457,349879514675728931,86422028839169856,51322692737880611,349911913679732784,79202959691272752,349912117486291783,51322355248255488,349911804494344222,346304965784818224,349911576189669936,349911805088628766,79240530928711728,253386582111542119,678640815627489840,348911140406999722,349879539094442544,678144172117000510,681751120012296877,681751011421127341,51548126981309101,678143834627375134,349911913637266090,51322355247813168,3644915767492656,681751120012170238,681751118893529773,680686157655100639,230707013886594271,346272738009076231,349911913679732784,100882219434693168,230722033057560391,51547735602418211,349911910947211824,346304965748225856,347483391329751600,678144056561882110,349911913637266093,349900649093583408,348830513408954928,349886567620915056,349911804579402288,349886559467178864,681751118875839024,348830513408951818,129712505486234160,349879522829455888,349900649123318592,129712505449623360,253837788088029712,349911913637270064,79202959691272752,349911913679732743,349886616543332208,129712505486234160,349886616543332176,253386528222270000,346304961707954736,51397833970174512,3644915767115902,349911649573273726,349911912543270960,349901440010947440,86416855444491120,51322301347147619,51322692737757310,349911913679737392,349911518785321008,530259308383228464,347477908509706800,678640815627489840,348906443854953130,79202959691272752,86454427855016464,346801605779409415,678640811550626352,230694771277873834,349911522300842530,254889550706102832,3644651916218928,678144056561882110,681751118893530637,680686157655098893,349911912560967181,349911913667198832,3644915767497264,349911798124237822,116322635573088816,349911804579278974,349911913679737392,100882219422154560,3644915755659088,347480260298462206,349901440018937712,116472925238579760,349911806277974014,347477907948360240,1210914112983600,347477912025100414,116472924983775792,349911913679439166]
set_option maxHeartbeats 0 in
theorem chk1_0_6_chk : chkJobsTN 53687299200 2147625984 ones1_0_6 51539673216 R1_0_6 false EJ1_0_6 (decR (unp9 TR_chk1_0_6)) = true := by decide +kernel
theorem chk1_0_6 : EJ1_0_6.all (sJ 53687299200 2147625984 ones1_0_6 51539673216 R1_0_6) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N1_len chk1_0_6_chk

theorem rfe1_0_6 : RF mm TT [(53687299200, 7, 6)] base.toFinset :=
  imp1_entry_lit R1_0_6 53687299200 7 6 0 2147625984 51539673216 ones1_0_6 R1_0_6 bz1_0_6
    (fun _ he => by simp [R1_0_6] at he) (by decide +kernel) imp0_0_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk1_0_6

def mm_lit : ℕ := 68719476735
def zers_lit_r : ℕ := 62089659080
def ones_lit_r : List ℕ := [0, 1, 2, 4, 5, 8, 10, 11, 12, 13, 14, 15, 17, 19, 21, 24, 25, 27, 31, 32]
def RR_lit_r : List (ℕ × ℕ × ℕ) := [(221512512, 6, 6), (53687299200, 7, 6), (596379840, 6, 6), (469876764, 7, 6), (14176747533, 7, 6), (704645802, 7, 6), (6656025, 7, 6)]
def base_lit_r : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040, 0, 68719476735]
def J0L : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_r zers_lit_r mm_lit RR_lit_r base_lit_r (12)).filter
    fun j => !(skipJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r j)
theorem rf_root : RF mm TT RR_lit_r base.toFinset := (rf_append rfe1_0_0 (rf_append rfe1_0_6 (rf_append rfe1_0_1 (rf_append rfe1_0_4 (rf_append rfe1_0_2 (rf_append rfe1_0_3 rfe1_0_5))))))
theorem r_hmm : mm = mm_lit := by decide +kernel
theorem r_hz : zers = zers_lit_r := by decide +kernel
theorem r_ho : ones = ones_lit_r := by decide +kernel
theorem r_hb : base = base_lit_r := by decide +kernel

def EJ0 := exN mm_lit TT ones_lit_r zers_lit_r RR_lit_r 0 J0L
set_option maxHeartbeats 0 in
theorem chk_EJ0 : EJ0.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by decide +kernel

theorem chk : ((jobs0N ones zers mm RR_lit_r base (12)).filter
    fun j => !(skipJ mm TT ones zers RR_lit_r j)).all (sJ mm TT ones zers RR_lit_r) = true :=
  chk_rlit 12 0 mm_lit zers_lit_r ones_lit_r RR_lit_r base_lit_r r_hmm r_hz r_ho r_hb chk_EJ0
theorem range_getD (n j : ℕ) (h : j < n) : (List.range n).getD j 0 = j := by
  rw [List.getD_eq_getElem _ _ (by simp [h]), List.getElem_range]

theorem bits_xs (j : ℕ) (hj : j < 36) :
    xs.map (fun x => x.testBit j) = PEqualNP.Represents.oneEach
      (⟨j / 6, by omega⟩ : Fin 6) (⟨j % 6, by omega⟩ : Fin 6) := by
  rw [xs_eq]
  simp only [PEqualNP.Represents.oneEach, List.map_append, List.map_ofFn, Function.comp_def,
    enc_bit, List.length_range, hj, decide_true, Bool.true_and, range_getD _ _ hj]
  congr 1
  · congr 1; funext i; apply decide_eq_decide.2; rw [Fin.ext_iff]; exact eq_comm
  · congr 1; funext i; apply decide_eq_decide.2; rw [Fin.ext_iff]; exact eq_comm

theorem bridge (C : Circuit) (hC : FanInTwo C)
    (hN : PEqualNP.NotBracket.notCount C ≤ 1)
    (hR : PEqualNP.Represents.Represents AF C) :
    Rch mm TT C.size 1 (Cl mm xs.toFinset) := by
  have hwl : ∀ x ∈ xs, x < 2 ^ 36 := by
    intro x hx
    rw [xs_eq] at hx
    simp only [List.mem_append, List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have := enc_lt (fun p => decide (p / 6 = i.val)) (List.range 36)
      rwa [List.length_range] at this
    · have := enc_lt (fun p => decide (p % 6 = i.val)) (List.range 36)
      rwa [List.length_range] at this
  have hok : ∀ g ∈ C.gates, Ok g := fun g hg => hC g hg
  have hcnt : notCnt C.gates ≤ 1 := by
    rwa [← notCount_eq_notCnt]
  refine sim_rch (m := mm) (L := 36) rfl C.gates 1 xs _ hok hcnt ?_ hwl (Or.inr (Or.inl rfl))
    (Or.inr (Or.inr rfl)) ⟨C.output, ?_⟩
  · intro x hx; exact Or.inl (List.mem_toFinset.2 hx)
  · apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 36
    · have hmj : mm.testBit j = true := by
        simp only [mm, Nat.testBit_two_pow_sub_one, hj, decide_true]
      rw [← getD_bit, sim_bit hmj C.gates xs hok, bits_xs j hj]
      have h1 := hR (⟨j / 6, by omega⟩ : Fin 6) (⟨j % 6, by omega⟩ : Fin 6)
      simp only [Circuit.eval, Circuit.wires] at h1
      rw [h1]
      simp only [AF, TT]
      rw [Nat.div_add_mod]
    · have hlt : (sim mm C.gates xs).getD C.output 0 < 2 ^ 36 :=
        getD_P (sim_lt (by simp only [mm]; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos) C.gates xs hwl)
          (Nat.two_pow_pos _) _
      have hlt2 : (sim mm C.gates xs).getD C.output 0 < 2 ^ j :=
        lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_eq_false_of_lt hlt2]
      have hlt3 : TT < 2 ^ j := lt_of_lt_of_le tt_lt (Nat.pow_le_pow_right (by omega) (by omega))
      exact (Nat.testBit_eq_false_of_lt hlt3).symm

theorem lowR : ∀ q < 11 + 1, ¬ Rch mm TT q 1 (Cl mm xs.toFinset) := by
  intro q hq hr
  refine imp_of_chkN hT1_root hT0_root hm1_root hm0_root tt_ne0 tt_nem
    (fun w hw => of_decide_eq_true (List.all_eq_true.1 base_and_mm w hw))
    base_nd (by simp only [base, List.mem_append, List.mem_cons, true_or, or_true])
    (by simp only [base, List.mem_append, List.mem_cons, true_or, or_true])
    rf_root (chk_of_liveN tb0 rfl chk) q hq (hr.mono le_rfl le_rfl ?_)
  intro x hx
  rcases hx with hx | hx | hx
  · exact Or.inl (List.mem_toFinset.2 (List.mem_append_left _ (List.mem_toFinset.1 hx)))
  · exact Or.inr (Or.inl hx)
  · exact Or.inr (Or.inr hx)

end PEqualNP.Outside.L_meta_130808

theorem PEqualNP.Outside.L_meta_130808 :
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6629817655 (6 * i.val + j.val)) C →
  12 ≤ C.size) := by
  intro C hM _ hN hR
  by_contra hs
  exact PEqualNP.Outside.L_meta_130808.lowR C.size (by omega) (PEqualNP.Outside.L_meta_130808.bridge C hM hN hR)
