import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_130762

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

def TAB : ℕ := 3686755285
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

def ones0_0_0 : List ℕ := [4, 19, 21, 31]
def R0_0_0 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz0_0_0 : List ℕ := [26, 6815744, 27917287424, 2148007938, 8592031752, 17184063504, 0, 27924103194]
def EJ0_0_0 := exN 27924103194 2150105104 ones0_0_0 25773998090 R0_0_0 0
  ((jobs0R ones0_0_0 25773998090 27924103194 R0_0_0 bz0_0_0 6).filter
    fun j => !(skipJ 27924103194 2150105104 ones0_0_0 25773998090 R0_0_0 j))
def TR_chk0_0_0 : List ℕ := [613642310665113600,5416320,389927902476903702,93732676048960,422571665621914902,92220856170560,5555098883,0,0,147510165504000,96134302616270851,0,428261821644800000,102947553280000,428261846391810049,92220855504960,421972686409831841,1335360,0,0,623225792352051200,147510170920320,105717783905177921,24621023232000,96733270164377953,149813892970560,422571651777434881,147510170920320,24747010081,0,103739458871360,383638758900635681,23109211885760,431556148904857600,92220855504960,389927901905817921,149813892442240,428261827234509121,93732673390720,96134333039515649,5948800,383638772191335830,93732673261760,96733270164379649,23109207359680,613642323955814400,103739458871360,96134302581657921,1343680]
set_option maxHeartbeats 0 in
theorem chk0_0_0_chk : chkJobsT 27924103194 2150105104 25773998090 R0_0_0 EJ0_0_0 (unp5 TR_chk0_0_0) = true := by decide +kernel
theorem chk0_0_0 : EJ0_0_0.all (sJ 27924103194 2150105104 ones0_0_0 25773998090 R0_0_0) = true :=
  all_sJ_of_chkJobsT _ _ exN_filter_jobs0R_t0_len chk0_0_0_chk

theorem imp0_0_0 : ∀ q < 6, ¬ Rch 27924103194 (TT &&& 27924103194) q 0 (Cl 27924103194 (Im 27924103194 base.toFinset)) :=
  imp0_entry_lit R0_0_0 27924103194 6 0 2150105104 25773998090 ones0_0_0 R0_0_0 bz0_0_0
    (fun _ he => by simp [R0_0_0] at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk0_0_0

theorem rfe0_0_0 : RF mm TT [(27924103194, 6, 1)] base.toFinset :=
  rf0_entry_of_imp0 27924103194 6 (by decide +kernel) imp0_0_0

def ones0_0_1 : List ℕ := [2, 4, 7, 8, 31]
def R0_0_1 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz0_0_1 : List ℕ := [22, 1408, 23622320128, 2147483778, 4294967556, 17179870224, 0, 23622321558]
def EJ0_0_1 := exN 23622321558 2147484052 ones0_0_1 21474837506 R0_0_1 0
  ((jobs0R ones0_0_1 21474837506 23622321558 R0_0_1 bz0_0_1 7).filter
    fun j => !(skipJ 23622321558 2147484052 ones0_0_1 21474837506 R0_0_1 j))
def tc_chk0_0_1_0 : List ℕ := [613642297374412800,2171520,156330542966374922,37579465164800,98829687144448522,13894322657280,5555098186,0,0,13894320128000,0,42186899456000,321,0,67084372604621386,43770709303360,57800380610254880,23109208453760,182086150701977600,36931536982080,156330544645017921,13894322399360,175497511878041793,37579459049600,96134300366542849,802880,57800407191654986,13894322565760,175497505076940993,23109208453760,613642323955814400,43770709303360,57800377287577921,153635184970117760,613789798663517313,67121957754675424,37579456512000,0,0,0,0,0,0,37589597593600,156330575094092064,57950113630332106,9033523424,0,0,0,0,0,0,0,156330539089920000,13894321059840,0,96171876485243520,182235923038208330,36940569744000,16126050304608,156330575085568522,13894322299520,96134307167642186,0,153649082627789408,43780851487360,8879108481,23144666525760,608,622970092732416608,23762691438720,330,613667773416796800,98871843759106080,16129398937600,175497505078276353,613684475398534368,10556416586,43914690560000,1335360,0,0,0,37579465164800,156330545216102922,13894328780800,10141082186,0,36931534848000,35459175008,0,98829687144448000,23757129851520,98829657274982730,13894328780800,175497511878042186,613656182819305600,156330539089920193,57825856653436106,153649082627789024,43780851487360,175497507292860673,586,67084378298163200,43770710102080,321,37579456512000,175497505076942880,42186900258880,321,0,23109206016586,0,586,0,182086150701978122,96281812747162186,37579456512000,156330548123443200,96157406233949121,10521805313,182086145146880000,13899876028480,586,37579456512586,182086154024653130,42186900258880,149741897851520,57800382254285121,156330539092357760,37579465035840,96134306060083393,42186907979840,193,0,0,0,0,0,0,0,37579456512000,622926295062323424,36931543500800,175497505076941408,802880,0,153635220963328321,13894322657280,5555098186,43770709303360,156330544645019680,37579458783360,96134305904332993,42186900258880,57800382288896586,37579456512000,57800407191654593,42186900258880,175497511878041793,1335360,613642294051738122,23109207351360,175497505076941408,613642292373094400,13894322565760,5555097824,0,0,0,156330539089920000,37579457314880,522,0,0,57800407191654986,16126051639360,153635195489485313,36931537377280,8877773386,43770710102080,98829660026573024,23757129152640,96134302581657793,0,0,13894328651840,175497511878042113,147510168041600,613642298637721600,13894320930880,613642298637722113,42186901893760,67084369264642049,23109214539840,182086154024653121,42186907979840,57800377445766346,16126051236033,43770707968000,57800377287577921,36931537285760,98829686607974913,0,0,98829651148800000,37579457314880,175497505076942849,0,0,147510174027840,6091571713,0,0,105418300650291200,149741898209280,175497505076941313,23109207351360,3339982880,0,5555097600,802880,0,13894322565760,67084373141094913,0,0,57800371732480000,43770710405760,57800380610253408,147510167675520,622926296550606849,13894322262080,613642297530163786,13894320930880,0,0,0,57800407191654986,13894322565760,96157406233508033,10521805130,156330575085568000,37579459041280,156330549231003649,37579465164800,175497511878041793,1335360,156330544645019649,182128332047138880,43806712268800,57800380612424833,175539688638550273,153658299728794208,613665397702656000,10521805121,2049,0,175497505076941322,67121309677261408,23762684911680,96134333023543681,37579458684033,0,0,0,0,175497510614734849,623073805643162122,149745236463680,175497505078276353,613684475398534368,10556416586,98829661670605121,37579457443840,96134297029098146,147510165504000,57800380766003521,2437760,10521805121,0,182086154180403200,149741897851520,57800381873561793,16126052741760,156330544645017921,147510167675520,175497505076940993,2437760,57800381873561793,42186901893760,57800380766003554,182086154024652800,8523840,613642299018445313,37579457884800,175497511878042122,23757129814080,156330575120181280,39307249787520,175497505076940993,42186901893760,9033523810,57800381873561600,23109206818880,153635220426856449,2437760,57800377287577921,147510174027840,513,0,147510167941760,175497510614732800,2134080,0,36931537377280,153635194001203393,156372725991813760,149777363378240,96134333023011073,613656182818939841,175497501736960193,57947881899357386,153649082627789024,43780851487360,57800380766806273,57814266061262849,42197040537921,0,0,16126050304000,96134307548365121,67084404723814400,43770710102080,96134332485734922,147510165504000,182086150701977824,175497501738295360,13894321600640,622926289368781386,42186900258880,57800371732480321,16126052741760,182086155668685024,149741897015360,23109206016586,67084404723814400,43770709303360,10141081921]
def tc_chk0_0_1_1 : List ℕ := [42186900791360,153635188844134986,42186901893760,175497501736962049,23757128611840,175497507292057824,0,153635184967680000,43770710405760,622926294906573408,147510167675520,182086150701977824,96281812747162186,613789798662144000,98852795813990624,36937091280960,147510165504608,622926295062323521,182128332047138880,37585012944960,57800407355928961,42186900259201,16126058827840,96134307548365121,147510165504586,182086154024653130,37579458683520,10141081793,96134300903014624,23109208545280,175497505076942880]
def TR_chk0_0_1 : List ℕ := [tc_chk0_0_1_0,tc_chk0_0_1_1].flatten
set_option maxHeartbeats 0 in
theorem chk0_0_1_chk : chkJobsT 23622321558 2147484052 21474837506 R0_0_1 EJ0_0_1 (unp5 TR_chk0_0_1) = true := by decide +kernel
theorem chk0_0_1 : EJ0_0_1.all (sJ 23622321558 2147484052 ones0_0_1 21474837506 R0_0_1) = true :=
  all_sJ_of_chkJobsT _ _ exN_filter_jobs0R_t0_len chk0_0_1_chk

theorem imp0_0_1 : ∀ q < 7, ¬ Rch 23622321558 (TT &&& 23622321558) q 0 (Cl 23622321558 (Im 23622321558 base.toFinset)) :=
  imp0_entry_lit R0_0_1 23622321558 7 0 2147484052 21474837506 ones0_0_1 R0_0_1 bz0_0_1
    (fun _ he => by simp [R0_0_1] at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk0_0_1

theorem rfe0_0_1 : RF mm TT [(23622321558, 7, 1)] base.toFinset :=
  rf0_entry_of_imp0 23622321558 7 (by decide +kernel) imp0_0_1

def ones0_0_2 : List ℕ := [0, 4, 16, 17, 30]
def R0_0_2 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz0_0_2 : List ℕ := [49, 200704, 52613349376, 1073745921, 17179934736, 34359869472, 0, 52613550129]
def EJ0_0_2 := exN 52613550129 1073938449 ones0_0_2 51539611680 R0_0_2 0
  ((jobs0R ones0_0_2 51539611680 52613550129 R0_0_2 bz0_0_2 7).filter
    fun j => !(skipJ 52613550129 1073938449 ones0_0_2 51539611680 R0_0_2 j))
def tc_chk0_0_2_0 : List ℕ := [106017263456665600,4967407818880,348599138767361100,83797868544000,22760769458585954,4967404361920,0,0,97332232192000000,83797873120000,29648896538727564,79190430176000,106316751557120325,4967407727360,336020815100006400,145278435615040,604358292158566469,79190430413120,0,23397171200000,1164,0,336020832942080325,4967404237120,20664400640001996,1352000,97332237816321100,4967407727360,97332237816321100,83797869896000,106017282285158400,143694635119360,97332233386086469,22760768144712000,25484919101317,287040,604358292158567522,4967399711040,329432171690086754,23397172552000,1164,329432176120320000,83293934139520,20664416526540800,4967400896640,20664387228161996,4967407818880,97332237816321100,4842240,20664401747560396,106040659317216000,25519849879680,329432171811512709,97355629363517260,22844586155622754,597853445423104000,6126183564,1996,0,97332251228160069,336026286559641954,83314073506560,20664402153891747,4813189,604657809680015458,4967399711116,20664381603840000,145312977717440,604358292159918469,597775118897724620,6126182476,22760774269542400,106040659317216076,329575884158976325,1476800,6143488000,20664401747560418,4967399835840,22760769458586700,23397179503360,106017282285159500,23397175776000,6143489100,346502747918745954,23397179503360,22760788287079500,0,0,79190433903360,22760774269542476,143694628168000,346526149399040355,80793274848000,348599168070584204,4967399711116,0,0,0,0,97332233507227596,604501987304550469,145297476064000,97332251233003340,597793044727112354,6143488325,346502752729703564,4967404091520,348599133144516899,143694626816000,329432171690087564,1352000,106017268267623564,4967404237120,0,0,23397171200000,1100,0,20664387730022469,79190433994880,97332251228160325,83293934139520,1194087587,4967407818880,20664402145587269,83797876938880,0,329432171690087557,79190426952000,0,23397171200000,20664401747559500,143694627103040,97332251228161100,1352000,329432176120321100,23397172552000,329432171690087587,106017263456665600,8303360,597769653680742476,4967404237120,97332237816320069,83293929788160,355487280366900322,4813120,20664401626421218,83293929759040,604358310987060387,25484919100160,1996,0,97332237816320076,25556914656000,604358310000641157,4967407823040,329432172209254469,23397175776000,106316751557120325,80808784392960,19417170309,287040,0,0,0,0,0,0,597850421788959365,20687779969128418,80793278666880,69,0,0,0,336020815100006400,0,0,329432170496000000,0,20664382797926400,604503569404622284,22765755565363554,79224972153600,20687779969126400,80793275209920,97332233511801676,329511360923072965,23402795521164,0,22760787560243269,83797870016640,0,145278435615040,329432176120320076,83797869896000,0,23397171200000,4842240,23397171200000,0,4967399424000,23403297382476,20152022924,287040,346586545666150469,5491482530560,354,329432176622182400,23397175777164,23397171200000,83293929759040,329432176622182476,20664381605192000,5471346890880,97332251228160354,597769648748646400,79190425887040,597769667698278469,79190426952000,0,0,0,0,80774234399040,34922700869,0,0,19036160000,0,145278440170240,19036160069,79190425887040,329432189532161996,79190426952000,348599138767360325,4967399424000,348599167685018764,25484923626240,5624321100,97332266733978722,80774238688000,1157,0,0,0,329432171690086400,4967399711040,0,0,23397171200000,348599152179201996,5471339968640,97332232192001996,79190433903360,97332233507226700,23397179503360,34541977925,143694631483520,22760788287079564,143694628288640,346526149399040325,80793274848000,1122,355187811094939596,0,0,85381681989760,348599153286758754,79190433994880,0,83797868544000,19036160000,0,329432176120320000,80774238779520,0,0,329432176120321100,143694627103040,22760768143361996,25484919100160,329432190639719564,143694628168000,69,0,329432176120320000,143694627103040,5624321100,0,597769648748646400,79190430176000,0,0,597769653178880000,23397175776000,80793270273100,20664401631262597,97332232192000000,79190425887040,97332233507225669,143694635119360,20664382797926400,5471343072000,0,0,143694626816000,5624321996,4967400896640,22760773767680076,0,0,22760769337447500,287040,0,0,79190426952000,97332252214580322,20687778783343360,145312985608960,20664416531117900,597793044726048204,329432170496000325,97355629363517260,346526149399040354,80793278575360,329432171691438469,97355629371596876,23402795521164,25484923626240,0,80774234112000,5471338496069,336020848447897954,143694627103040,348599133143041164,143694628288640,1194087522,97332237816321100,4967404361920,97332237816322018,4842240,106017267765760325,80774235584640,604358292158567522,348599133144392000,83797868544000,336020848447897954,23397171487040,97332252335718400]
def tc_chk0_0_2_1 : List ℕ := [23397171516160,97332251608883525,83797876847360,97332232192000354,80774238779520,5624321164,0,604358310987059200,143694627103040,597853445424457122,348599133143041164,25484919101324,4967407727360,0,97332232192000000,83797873477760,329432205418700869,597769653682094400,348742827774525516,20748180666471557,143225230008640,97332237821162565,106017282285158400,80774242415360,22760768144712069,143694628288640,20664382797927557,23397172552000,25484923626240,20664401020724322,23397179594880,325]
def TR_chk0_0_2 : List ℕ := [tc_chk0_0_2_0,tc_chk0_0_2_1].flatten
set_option maxHeartbeats 0 in
theorem chk0_0_2_chk : chkJobsT 52613550129 1073938449 51539611680 R0_0_2 EJ0_0_2 (unp5 TR_chk0_0_2) = true := by decide +kernel
theorem chk0_0_2 : EJ0_0_2.all (sJ 52613550129 1073938449 ones0_0_2 51539611680 R0_0_2) = true :=
  all_sJ_of_chkJobsT _ _ exN_filter_jobs0R_t0_len chk0_0_2_chk

theorem imp0_0_2 : ∀ q < 7, ¬ Rch 52613550129 (TT &&& 52613550129) q 0 (Cl 52613550129 (Im 52613550129 base.toFinset)) :=
  imp0_entry_lit R0_0_2 52613550129 7 0 1073938449 51539611680 ones0_0_2 R0_0_2 bz0_0_2
    (fun _ he => by simp [R0_0_2] at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk0_0_2

theorem rfe0_0_2 : RF mm TT [(52613550129, 7, 1)] base.toFinset :=
  rf0_entry_of_imp0 52613550129 7 (by decide +kernel) imp0_0_2

def ones0_0_3 : List ℕ := [2, 13, 14, 25, 27]
def R0_0_3 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz0_0_3 : List ℕ := [14, 57344, 234881024, 33562626, 67125252, 134250504, 0, 234938382]
def EJ0_0_3 := exN 234938382 167796740 ones0_0_3 67141642 R0_0_3 0
  ((jobs0R ones0_0_3 67141642 234938382 R0_0_3 bz0_0_3 7).filter
    fun j => !(skipJ 234938382 167796740 ones0_0_3 67141642 R0_0_3 j))
def tc_chk0_0_3_0 : List ℕ := [498640528137523200,3789760,272829737701581711,65584077686400,268636990096384911,13894324229760,269235943955764175,802880,0,119865508651200,57800388605441667,7562880,544461561506305665,130088275603520,57800387255604890,65584071517120,536974468937421711,70191514402880,3339981775,0,506127624461721600,13894323859520,31461581775,70983421587520,506127622921525018,64720178835520,57800375072462465,69327618859200,0,65584070656000,272829737268942465,802880,57800400546304975,13894327645120,58399342655180993,119865508651200,268701537042433795,272829763175424000,64576192512000,57800375505101007,65584074712000,498640528379803265,70191521067200,498640512614401818,65584077686400,57800402761421711,70191521162880,975,541167210987520000,64576199542400,268636964432180097,64576192512000,268636992311502595,64720182134400,0,0,506127624063692800,64720178835520,268636964189902465,69327618859200,0,498640528379801600,65584071458880,498640512614400975,14902202003520,291996699915981711,70191517656000,498640543677953665,272895318000524545,272829733928960218,498656206720719555,272899941207963290,15697449539200,272829749701925391,0,119865507840000,544461561506304911,70191517331520,193,65584070656000,268636977920273690,541238194409108431,268650858510029786,71000294872000,269235943963326977,499239509010944000,121665297757120,537573421256602511,121665294029760,291996713448960193,0,64720175104000,3346907393,65600947405760,57800375505905475,292126784851603713,13897660109786,537587443793920000,65584070657818,295291033804083418,120009497358400,121665294029760,57800388605440193,7562880,58399370776780800,498760378123053018,0,0,0,0,0,537693414989194880,65584070657818,57800387497883395,65584074445760,57800388605441665,7562880,272829762742785665,129080397517760,57800387497883393,64576196243520,541167226510644890,70191514402880,57800375072461775,0,506127607398400000,70983421587520,268636977722880193,13894323867840,57800387497881600,13894327054400,57800403003699393,14038303531200,28848436865,291996725389824218,130880176930880,498640516387020800,64576200074880,28813824975,0,119865515307200,193,0,272829765390542465,119865511629760,544461536032461711,119865511571520,0,268636964622540800,64576196613760,291996712099124186,3731520,544461549755802497,129224380051520,288402907744974595,64576200074880,57800400546304899,14038306451520,963,0,291996696576001665,13894327054400,541167226510643393,14038309646400,537573434305024195,16877016000,61993160334643200,15694103434880,3772621697,0,0,3582259200,0,506127610980659200,119865511629760,537573434305024911,906880,65287495762944911,65584071562880,193,0,268636964622541775,70191514402880,15523124186,0,0,119865507840000,65287466516481795,70191514506880,3374592975,0,3772620800,0,0,61993148186112000,70983425373120,506127623163802497,119865515307200,268636960849920975,65584078173120,291996713448961665,64576196568000,295291035344282575,70983421587520,295291035344281600,0,0,544461532692480000,69327625610880,0,64576196613760,498640528172136090,65584077686400,498640528379803265,57814266060075200,65418378154189018,498760378122240000,544590641900032218,64607661655680,119865507840897,272829763175425807,129080397517760,291996728037580993,4056000,268636960849920000,71014696592320,268636977920273690,57814266056340431,295361213376820097,65615536026560,15694102528911,498640528379803265,64576200074880,28813824975,0,272958845351629711,121694111522880,291996725823267073,65357658034137818,57929455466188993,292066888089600000,291996696576000000,57814266053515073,295361213376820097,65587411439680,29253390593,536974441681102465,129080397829760,70191513601793,65287470289102618,14902199074880,29246464193,536974466722305665,64576200074880,268636990096385807,70191514402880,536974453673882511,13894327586880,57800375072461775,70191513600000,57800402761420993,130088272674880,3339980993,498640543677953665,64576199979200,15523124097,129224380051520,498640528137524097,121665297707200,269235943990375297,119865515307200,58399342655180993,69327622054080,1795,0,506127638669619200,13894323859520,272829749694361807,129224380109760,291996699915982465,14038306776000,291996696576001795,13894327595200,541167242051072195,13894327595200,506127624469239706,272894310125575450,268650858510029697,71000294872000,15530687898,64605010067520,544461564161528986,268701537043340698,268636989663744000,121665297707200,268636990096384899,119865511579840,193,0,58399354838324163,4006080,0,268636990103948570,537638125670044737,506247501720064899,121668631023680,58399342662743873,537642733113255066,57800371732480963,288416929386131713,69344283341786,0,288402891079680000,288467611255691073,506247476246221699,295291033804083200,15694109995200,28813824899,295291049742540993,69327622149760,506127622956135363,537573434305024000,130880183645120,541167239801344000,64576199542400,506127610980660097,65584074445760,544461536032462593,70191517656000,0,272829763175424000,119865511629760,291996699915980993,4056000,537573422364160193,70191517656000,57800387497883395,537573421014323200,129224383246400,506127622921524097,64720178835520,57800400546305795,14038303522880,31063552963,129224377122880,537573422156493763,129224383787200,272958974070681793,121694110990400,272829763176227073]
def tc_chk0_0_3_1 : List ℕ := [272829733928960000,119865514766400,498640544075982607,119865511629760,65287466516481818,65584077582400,544461536032462465,70983421587520,268636992121140097,70191514461120,1665,544461532692480000,119865511571520,272829737268940800,119865514766400,541167226510644865,57920240580301711,292066888089600000,0,0,0,0,0,0,0,0,130088275603520,295291033804084186,0,0,272829762742784911,70191517656000,57800375505905345,292126784851603713,272843631589069786,121694104866880,803073,0,0,0,0,0,58399339315200000,498640512621964675,64576193418880,498640528379802586,129224383246400,13894324184000,57800388605440193,13894327158400,1818,0,0,0,0,0,544461532692480000,14069765112000,6928065,119865514766400,506127624461722497,13894323859520,29246464975,0,536974437908480000,13894327586880,57800403194062618,0,0,70983421587520,268636990096384897,119865511629760,544461564154062490,4056000,0,65584070656000,29246465665,0,0,268636990096384000,119865514870400,0,130880176128000,31469049795]
def TR_chk0_0_3 : List ℕ := [tc_chk0_0_3_0,tc_chk0_0_3_1].flatten
set_option maxHeartbeats 0 in
theorem chk0_0_3_chk : chkJobsT 234938382 167796740 67141642 R0_0_3 EJ0_0_3 (unp5 TR_chk0_0_3) = true := by decide +kernel
theorem chk0_0_3 : EJ0_0_3.all (sJ 234938382 167796740 ones0_0_3 67141642 R0_0_3) = true :=
  all_sJ_of_chkJobsT _ _ exN_filter_jobs0R_t0_len chk0_0_3_chk

theorem imp0_0_3 : ∀ q < 7, ¬ Rch 234938382 (TT &&& 234938382) q 0 (Cl 234938382 (Im 234938382 base.toFinset)) :=
  imp0_entry_lit R0_0_3 234938382 7 0 167796740 67141642 ones0_0_3 R0_0_3 bz0_0_3
    (fun _ he => by simp [R0_0_3] at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk0_0_3

theorem rfe0_0_3 : RF mm TT [(234938382, 7, 1)] base.toFinset :=
  rf0_entry_of_imp0 234938382 7 (by decide +kernel) imp0_0_3

def ones0_0_4 : List ℕ := [6, 11, 18, 23, 24, 28]
def R0_0_4 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz0_0_4 : List ℕ := [3136, 12845056, 822083584, 17039424, 272630784, 545261568, 0, 834931776]
def EJ0_0_4 := exN 834931776 293865536 ones0_0_4 541066240 R0_0_4 0
  ((jobs0R ones0_0_4 541066240 834931776 R0_0_4 bz0_0_4 5).filter
    fun j => !(skipJ 834931776 293865536 ones0_0_4 541066240 R0_0_4 j))
set_option maxHeartbeats 0 in
theorem chk0_0_4 : EJ0_0_4.all (sJ 834931776 293865536 ones0_0_4 541066240 R0_0_4) = true := by decide +kernel

theorem imp0_0_4 : ∀ q < 5, ¬ Rch 834931776 (TT &&& 834931776) q 0 (Cl 834931776 (Im 834931776 base.toFinset)) :=
  imp0_entry_lit R0_0_4 834931776 5 0 293865536 541066240 ones0_0_4 R0_0_4 bz0_0_4
    (fun _ he => by simp [R0_0_4] at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk0_0_4

theorem rfe0_0_4 : RF mm TT [(834931776, 5, 1)] base.toFinset :=
  rf0_entry_of_imp0 834931776 5 (by decide +kernel) imp0_0_4

def ones0_0_5 : List ℕ := [7, 11, 19, 23, 25, 28]
def R0_0_5 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz0_0_5 : List ℕ := [3200, 13107200, 838860800, 34078848, 272630784, 545261568, 0, 851971200]
def EJ0_0_5 := exN 851971200 310904960 ones0_0_5 541066240 R0_0_5 0
  ((jobs0R ones0_0_5 541066240 851971200 R0_0_5 bz0_0_5 5).filter
    fun j => !(skipJ 851971200 310904960 ones0_0_5 541066240 R0_0_5 j))
set_option maxHeartbeats 0 in
theorem chk0_0_5 : EJ0_0_5.all (sJ 851971200 310904960 ones0_0_5 541066240 R0_0_5) = true := by decide +kernel

theorem imp0_0_5 : ∀ q < 5, ¬ Rch 851971200 (TT &&& 851971200) q 0 (Cl 851971200 (Im 851971200 base.toFinset)) :=
  imp0_entry_lit R0_0_5 851971200 5 0 310904960 541066240 ones0_0_5 R0_0_5 bz0_0_5
    (fun _ he => by simp [R0_0_5] at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk0_0_5

theorem rfe0_0_5 : RF mm TT [(851971200, 5, 1)] base.toFinset :=
  rf0_entry_of_imp0 851971200 5 (by decide +kernel) imp0_0_5

def ones0_0_6 : List ℕ := [8, 9, 20, 21, 27, 28]
def R0_0_6 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz0_0_6 : List ℕ := [1792, 7340032, 469762048, 68157696, 136315392, 272630784, 0, 477103872]
def EJ0_0_6 := exN 477103872 405799680 ones0_0_6 71304192 R0_0_6 0
  ((jobs0R ones0_0_6 71304192 477103872 R0_0_6 bz0_0_6 5).filter
    fun j => !(skipJ 477103872 405799680 ones0_0_6 71304192 R0_0_6 j))
set_option maxHeartbeats 0 in
theorem chk0_0_6 : EJ0_0_6.all (sJ 477103872 405799680 ones0_0_6 71304192 R0_0_6) = true := by decide +kernel

theorem imp0_0_6 : ∀ q < 5, ¬ Rch 477103872 (TT &&& 477103872) q 0 (Cl 477103872 (Im 477103872 base.toFinset)) :=
  imp0_entry_lit R0_0_6 477103872 5 0 405799680 71304192 ones0_0_6 R0_0_6 bz0_0_6
    (fun _ he => by simp [R0_0_6] at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk0_0_6

theorem rfe0_0_6 : RF mm TT [(477103872, 5, 1)] base.toFinset :=
  rf0_entry_of_imp0 477103872 5 (by decide +kernel) imp0_0_6

def ones1_0_0 : List ℕ := [4, 19, 21, 31]
def R1_0_0 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz1_0_0 : List ℕ := [26, 6815744, 27917287424, 2148007938, 8592031752, 17184063504, 0, 27924103194]
def EJ1_0_0 := exN 27924103194 2150105104 ones1_0_0 25773998090 R1_0_0 0
  ((jobs0N1 ones1_0_0 25773998090 27924103194 R1_0_0 bz1_0_0 5).filter
    fun j => !(skipJ 27924103194 2150105104 ones1_0_0 25773998090 R1_0_0 j))
set_option maxHeartbeats 0 in
theorem chk1_0_0_p0 : ((EJ1_0_0.drop 0).take 2).all (sJ 27924103194 2150105104 ones1_0_0 25773998090 R1_0_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_0_p1 : ((EJ1_0_0.drop 2).take 2).all (sJ 27924103194 2150105104 ones1_0_0 25773998090 R1_0_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_0_p2 : ((EJ1_0_0.drop 4).take 2).all (sJ 27924103194 2150105104 ones1_0_0 25773998090 R1_0_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_0_p3 : ((EJ1_0_0.drop 6).take 2).all (sJ 27924103194 2150105104 ones1_0_0 25773998090 R1_0_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_0_p4 : ((EJ1_0_0.drop 8).take 2).all (sJ 27924103194 2150105104 ones1_0_0 25773998090 R1_0_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_0_d5 : (EJ1_0_0.drop 10).all (sJ 27924103194 2150105104 ones1_0_0 25773998090 R1_0_0) = true := by decide +kernel

theorem chk1_0_0_d4 : (EJ1_0_0.drop 8).all (sJ 27924103194 2150105104 ones1_0_0 25773998090 R1_0_0) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_0.drop 8), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_0_p4, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 8 = 10 from rfl]
  exact chk1_0_0_d5

theorem chk1_0_0_d3 : (EJ1_0_0.drop 6).all (sJ 27924103194 2150105104 ones1_0_0 25773998090 R1_0_0) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_0.drop 6), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_0_p3, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 6 = 8 from rfl]
  exact chk1_0_0_d4

theorem chk1_0_0_d2 : (EJ1_0_0.drop 4).all (sJ 27924103194 2150105104 ones1_0_0 25773998090 R1_0_0) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_0.drop 4), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_0_p2, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 4 = 6 from rfl]
  exact chk1_0_0_d3

theorem chk1_0_0_d1 : (EJ1_0_0.drop 2).all (sJ 27924103194 2150105104 ones1_0_0 25773998090 R1_0_0) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_0.drop 2), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_0_p1, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 2 = 4 from rfl]
  exact chk1_0_0_d2

theorem chk1_0_0_d0 : (EJ1_0_0.drop 0).all (sJ 27924103194 2150105104 ones1_0_0 25773998090 R1_0_0) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_0.drop 0), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_0_p0, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 0 = 2 from rfl]
  exact chk1_0_0_d1

theorem chk1_0_0 : EJ1_0_0.all (sJ 27924103194 2150105104 ones1_0_0 25773998090 R1_0_0) = true := chk1_0_0_d0

theorem rfe1_0_0 : RF mm TT [(27924103194, 6, 5)] base.toFinset :=
  imp1_entry_lit R1_0_0 27924103194 6 5 0 2150105104 25773998090 ones1_0_0 R1_0_0 bz1_0_0
    (fun _ he => by simp [R1_0_0] at he) (by decide +kernel) imp0_0_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk1_0_0

def ones1_0_1 : List ℕ := [2, 4, 7, 8, 31]
def R1_0_1 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz1_0_1 : List ℕ := [22, 1408, 23622320128, 2147483778, 4294967556, 17179870224, 0, 23622321558]
def EJ1_0_1 := exN 23622321558 2147484052 ones1_0_1 21474837506 R1_0_1 0
  ((jobs0N1 ones1_0_1 21474837506 23622321558 R1_0_1 bz1_0_1 5).filter
    fun j => !(skipJ 23622321558 2147484052 ones1_0_1 21474837506 R1_0_1 j))
set_option maxHeartbeats 0 in
theorem chk1_0_1_p0 : ((EJ1_0_1.drop 0).take 2).all (sJ 23622321558 2147484052 ones1_0_1 21474837506 R1_0_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_1_p1 : ((EJ1_0_1.drop 2).take 2).all (sJ 23622321558 2147484052 ones1_0_1 21474837506 R1_0_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_1_p2 : ((EJ1_0_1.drop 4).take 2).all (sJ 23622321558 2147484052 ones1_0_1 21474837506 R1_0_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_1_p3 : ((EJ1_0_1.drop 6).take 2).all (sJ 23622321558 2147484052 ones1_0_1 21474837506 R1_0_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_1_p4 : ((EJ1_0_1.drop 8).take 2).all (sJ 23622321558 2147484052 ones1_0_1 21474837506 R1_0_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_1_d5 : (EJ1_0_1.drop 10).all (sJ 23622321558 2147484052 ones1_0_1 21474837506 R1_0_1) = true := by decide +kernel

theorem chk1_0_1_d4 : (EJ1_0_1.drop 8).all (sJ 23622321558 2147484052 ones1_0_1 21474837506 R1_0_1) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_1.drop 8), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_1_p4, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 8 = 10 from rfl]
  exact chk1_0_1_d5

theorem chk1_0_1_d3 : (EJ1_0_1.drop 6).all (sJ 23622321558 2147484052 ones1_0_1 21474837506 R1_0_1) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_1.drop 6), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_1_p3, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 6 = 8 from rfl]
  exact chk1_0_1_d4

theorem chk1_0_1_d2 : (EJ1_0_1.drop 4).all (sJ 23622321558 2147484052 ones1_0_1 21474837506 R1_0_1) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_1.drop 4), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_1_p2, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 4 = 6 from rfl]
  exact chk1_0_1_d3

theorem chk1_0_1_d1 : (EJ1_0_1.drop 2).all (sJ 23622321558 2147484052 ones1_0_1 21474837506 R1_0_1) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_1.drop 2), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_1_p1, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 2 = 4 from rfl]
  exact chk1_0_1_d2

theorem chk1_0_1_d0 : (EJ1_0_1.drop 0).all (sJ 23622321558 2147484052 ones1_0_1 21474837506 R1_0_1) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_1.drop 0), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_1_p0, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 0 = 2 from rfl]
  exact chk1_0_1_d1

theorem chk1_0_1 : EJ1_0_1.all (sJ 23622321558 2147484052 ones1_0_1 21474837506 R1_0_1) = true := chk1_0_1_d0

theorem rfe1_0_1 : RF mm TT [(23622321558, 7, 5)] base.toFinset :=
  imp1_entry_lit R1_0_1 23622321558 7 5 0 2147484052 21474837506 ones1_0_1 R1_0_1 bz1_0_1
    (fun _ he => by simp [R1_0_1] at he) (by decide +kernel) imp0_0_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk1_0_1

def ones1_0_2 : List ℕ := [0, 4, 16, 17, 30]
def R1_0_2 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz1_0_2 : List ℕ := [49, 200704, 52613349376, 1073745921, 17179934736, 34359869472, 0, 52613550129]
def EJ1_0_2 := exN 52613550129 1073938449 ones1_0_2 51539611680 R1_0_2 0
  ((jobs0N1 ones1_0_2 51539611680 52613550129 R1_0_2 bz1_0_2 5).filter
    fun j => !(skipJ 52613550129 1073938449 ones1_0_2 51539611680 R1_0_2 j))
set_option maxHeartbeats 0 in
theorem chk1_0_2_p0 : ((EJ1_0_2.drop 0).take 2).all (sJ 52613550129 1073938449 ones1_0_2 51539611680 R1_0_2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_2_p1 : ((EJ1_0_2.drop 2).take 2).all (sJ 52613550129 1073938449 ones1_0_2 51539611680 R1_0_2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_2_p2 : ((EJ1_0_2.drop 4).take 2).all (sJ 52613550129 1073938449 ones1_0_2 51539611680 R1_0_2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_2_p3 : ((EJ1_0_2.drop 6).take 2).all (sJ 52613550129 1073938449 ones1_0_2 51539611680 R1_0_2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_2_p4 : ((EJ1_0_2.drop 8).take 2).all (sJ 52613550129 1073938449 ones1_0_2 51539611680 R1_0_2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_2_d5 : (EJ1_0_2.drop 10).all (sJ 52613550129 1073938449 ones1_0_2 51539611680 R1_0_2) = true := by decide +kernel

theorem chk1_0_2_d4 : (EJ1_0_2.drop 8).all (sJ 52613550129 1073938449 ones1_0_2 51539611680 R1_0_2) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_2.drop 8), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_2_p4, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 8 = 10 from rfl]
  exact chk1_0_2_d5

theorem chk1_0_2_d3 : (EJ1_0_2.drop 6).all (sJ 52613550129 1073938449 ones1_0_2 51539611680 R1_0_2) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_2.drop 6), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_2_p3, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 6 = 8 from rfl]
  exact chk1_0_2_d4

theorem chk1_0_2_d2 : (EJ1_0_2.drop 4).all (sJ 52613550129 1073938449 ones1_0_2 51539611680 R1_0_2) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_2.drop 4), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_2_p2, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 4 = 6 from rfl]
  exact chk1_0_2_d3

theorem chk1_0_2_d1 : (EJ1_0_2.drop 2).all (sJ 52613550129 1073938449 ones1_0_2 51539611680 R1_0_2) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_2.drop 2), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_2_p1, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 2 = 4 from rfl]
  exact chk1_0_2_d2

theorem chk1_0_2_d0 : (EJ1_0_2.drop 0).all (sJ 52613550129 1073938449 ones1_0_2 51539611680 R1_0_2) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_2.drop 0), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_2_p0, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 0 = 2 from rfl]
  exact chk1_0_2_d1

theorem chk1_0_2 : EJ1_0_2.all (sJ 52613550129 1073938449 ones1_0_2 51539611680 R1_0_2) = true := chk1_0_2_d0

theorem rfe1_0_2 : RF mm TT [(52613550129, 7, 5)] base.toFinset :=
  imp1_entry_lit R1_0_2 52613550129 7 5 0 1073938449 51539611680 ones1_0_2 R1_0_2 bz1_0_2
    (fun _ he => by simp [R1_0_2] at he) (by decide +kernel) imp0_0_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk1_0_2

def ones1_0_3 : List ℕ := [2, 13, 14, 25, 27]
def R1_0_3 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz1_0_3 : List ℕ := [14, 57344, 234881024, 33562626, 67125252, 134250504, 0, 234938382]
def EJ1_0_3 := exN 234938382 167796740 ones1_0_3 67141642 R1_0_3 0
  ((jobs0N1 ones1_0_3 67141642 234938382 R1_0_3 bz1_0_3 5).filter
    fun j => !(skipJ 234938382 167796740 ones1_0_3 67141642 R1_0_3 j))
set_option maxHeartbeats 0 in
theorem chk1_0_3_p0 : ((EJ1_0_3.drop 0).take 2).all (sJ 234938382 167796740 ones1_0_3 67141642 R1_0_3) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_3_p1 : ((EJ1_0_3.drop 2).take 2).all (sJ 234938382 167796740 ones1_0_3 67141642 R1_0_3) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_3_p2 : ((EJ1_0_3.drop 4).take 2).all (sJ 234938382 167796740 ones1_0_3 67141642 R1_0_3) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_3_p3 : ((EJ1_0_3.drop 6).take 2).all (sJ 234938382 167796740 ones1_0_3 67141642 R1_0_3) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_3_p4 : ((EJ1_0_3.drop 8).take 2).all (sJ 234938382 167796740 ones1_0_3 67141642 R1_0_3) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_3_d5 : (EJ1_0_3.drop 10).all (sJ 234938382 167796740 ones1_0_3 67141642 R1_0_3) = true := by decide +kernel

theorem chk1_0_3_d4 : (EJ1_0_3.drop 8).all (sJ 234938382 167796740 ones1_0_3 67141642 R1_0_3) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_3.drop 8), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_3_p4, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 8 = 10 from rfl]
  exact chk1_0_3_d5

theorem chk1_0_3_d3 : (EJ1_0_3.drop 6).all (sJ 234938382 167796740 ones1_0_3 67141642 R1_0_3) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_3.drop 6), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_3_p3, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 6 = 8 from rfl]
  exact chk1_0_3_d4

theorem chk1_0_3_d2 : (EJ1_0_3.drop 4).all (sJ 234938382 167796740 ones1_0_3 67141642 R1_0_3) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_3.drop 4), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_3_p2, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 4 = 6 from rfl]
  exact chk1_0_3_d3

theorem chk1_0_3_d1 : (EJ1_0_3.drop 2).all (sJ 234938382 167796740 ones1_0_3 67141642 R1_0_3) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_3.drop 2), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_3_p1, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 2 = 4 from rfl]
  exact chk1_0_3_d2

theorem chk1_0_3_d0 : (EJ1_0_3.drop 0).all (sJ 234938382 167796740 ones1_0_3 67141642 R1_0_3) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_3.drop 0), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_3_p0, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 0 = 2 from rfl]
  exact chk1_0_3_d1

theorem chk1_0_3 : EJ1_0_3.all (sJ 234938382 167796740 ones1_0_3 67141642 R1_0_3) = true := chk1_0_3_d0

theorem rfe1_0_3 : RF mm TT [(234938382, 7, 5)] base.toFinset :=
  imp1_entry_lit R1_0_3 234938382 7 5 0 167796740 67141642 ones1_0_3 R1_0_3 bz1_0_3
    (fun _ he => by simp [R1_0_3] at he) (by decide +kernel) imp0_0_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk1_0_3

def ones1_0_4 : List ℕ := [6, 11, 18, 23, 24, 28]
def R1_0_4 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz1_0_4 : List ℕ := [3136, 12845056, 822083584, 17039424, 272630784, 545261568, 0, 834931776]
def EJ1_0_4 := exN 834931776 293865536 ones1_0_4 541066240 R1_0_4 0
  ((jobs0N1 ones1_0_4 541066240 834931776 R1_0_4 bz1_0_4 5).filter
    fun j => !(skipJ 834931776 293865536 ones1_0_4 541066240 R1_0_4 j))
set_option maxHeartbeats 0 in
theorem chk1_0_4_p0 : ((EJ1_0_4.drop 0).take 2).all (sJ 834931776 293865536 ones1_0_4 541066240 R1_0_4) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_4_p1 : ((EJ1_0_4.drop 2).take 2).all (sJ 834931776 293865536 ones1_0_4 541066240 R1_0_4) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_4_p2 : ((EJ1_0_4.drop 4).take 2).all (sJ 834931776 293865536 ones1_0_4 541066240 R1_0_4) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_4_p3 : ((EJ1_0_4.drop 6).take 2).all (sJ 834931776 293865536 ones1_0_4 541066240 R1_0_4) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_4_p4 : ((EJ1_0_4.drop 8).take 2).all (sJ 834931776 293865536 ones1_0_4 541066240 R1_0_4) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_4_p5 : ((EJ1_0_4.drop 10).take 2).all (sJ 834931776 293865536 ones1_0_4 541066240 R1_0_4) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_4_p6 : ((EJ1_0_4.drop 12).take 2).all (sJ 834931776 293865536 ones1_0_4 541066240 R1_0_4) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_4_p7 : ((EJ1_0_4.drop 14).take 2).all (sJ 834931776 293865536 ones1_0_4 541066240 R1_0_4) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_4_d8 : (EJ1_0_4.drop 16).all (sJ 834931776 293865536 ones1_0_4 541066240 R1_0_4) = true := by decide +kernel

theorem chk1_0_4_d7 : (EJ1_0_4.drop 14).all (sJ 834931776 293865536 ones1_0_4 541066240 R1_0_4) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_4.drop 14), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_4_p7, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 14 = 16 from rfl]
  exact chk1_0_4_d8

theorem chk1_0_4_d6 : (EJ1_0_4.drop 12).all (sJ 834931776 293865536 ones1_0_4 541066240 R1_0_4) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_4.drop 12), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_4_p6, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 12 = 14 from rfl]
  exact chk1_0_4_d7

theorem chk1_0_4_d5 : (EJ1_0_4.drop 10).all (sJ 834931776 293865536 ones1_0_4 541066240 R1_0_4) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_4.drop 10), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_4_p5, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 10 = 12 from rfl]
  exact chk1_0_4_d6

theorem chk1_0_4_d4 : (EJ1_0_4.drop 8).all (sJ 834931776 293865536 ones1_0_4 541066240 R1_0_4) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_4.drop 8), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_4_p4, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 8 = 10 from rfl]
  exact chk1_0_4_d5

theorem chk1_0_4_d3 : (EJ1_0_4.drop 6).all (sJ 834931776 293865536 ones1_0_4 541066240 R1_0_4) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_4.drop 6), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_4_p3, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 6 = 8 from rfl]
  exact chk1_0_4_d4

theorem chk1_0_4_d2 : (EJ1_0_4.drop 4).all (sJ 834931776 293865536 ones1_0_4 541066240 R1_0_4) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_4.drop 4), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_4_p2, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 4 = 6 from rfl]
  exact chk1_0_4_d3

theorem chk1_0_4_d1 : (EJ1_0_4.drop 2).all (sJ 834931776 293865536 ones1_0_4 541066240 R1_0_4) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_4.drop 2), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_4_p1, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 2 = 4 from rfl]
  exact chk1_0_4_d2

theorem chk1_0_4_d0 : (EJ1_0_4.drop 0).all (sJ 834931776 293865536 ones1_0_4 541066240 R1_0_4) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_4.drop 0), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_4_p0, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 0 = 2 from rfl]
  exact chk1_0_4_d1

theorem chk1_0_4 : EJ1_0_4.all (sJ 834931776 293865536 ones1_0_4 541066240 R1_0_4) = true := chk1_0_4_d0

theorem rfe1_0_4 : RF mm TT [(834931776, 5, 5)] base.toFinset :=
  imp1_entry_lit R1_0_4 834931776 5 5 0 293865536 541066240 ones1_0_4 R1_0_4 bz1_0_4
    (fun _ he => by simp [R1_0_4] at he) (by decide +kernel) imp0_0_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk1_0_4

def ones1_0_5 : List ℕ := [7, 11, 19, 23, 25, 28]
def R1_0_5 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz1_0_5 : List ℕ := [3200, 13107200, 838860800, 34078848, 272630784, 545261568, 0, 851971200]
def EJ1_0_5 := exN 851971200 310904960 ones1_0_5 541066240 R1_0_5 0
  ((jobs0N1 ones1_0_5 541066240 851971200 R1_0_5 bz1_0_5 5).filter
    fun j => !(skipJ 851971200 310904960 ones1_0_5 541066240 R1_0_5 j))
set_option maxHeartbeats 0 in
theorem chk1_0_5_p0 : ((EJ1_0_5.drop 0).take 2).all (sJ 851971200 310904960 ones1_0_5 541066240 R1_0_5) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_5_p1 : ((EJ1_0_5.drop 2).take 2).all (sJ 851971200 310904960 ones1_0_5 541066240 R1_0_5) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_5_p2 : ((EJ1_0_5.drop 4).take 2).all (sJ 851971200 310904960 ones1_0_5 541066240 R1_0_5) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_5_p3 : ((EJ1_0_5.drop 6).take 2).all (sJ 851971200 310904960 ones1_0_5 541066240 R1_0_5) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_5_p4 : ((EJ1_0_5.drop 8).take 2).all (sJ 851971200 310904960 ones1_0_5 541066240 R1_0_5) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_5_p5 : ((EJ1_0_5.drop 10).take 2).all (sJ 851971200 310904960 ones1_0_5 541066240 R1_0_5) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_5_p6 : ((EJ1_0_5.drop 12).take 2).all (sJ 851971200 310904960 ones1_0_5 541066240 R1_0_5) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_5_p7 : ((EJ1_0_5.drop 14).take 2).all (sJ 851971200 310904960 ones1_0_5 541066240 R1_0_5) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_5_d8 : (EJ1_0_5.drop 16).all (sJ 851971200 310904960 ones1_0_5 541066240 R1_0_5) = true := by decide +kernel

theorem chk1_0_5_d7 : (EJ1_0_5.drop 14).all (sJ 851971200 310904960 ones1_0_5 541066240 R1_0_5) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_5.drop 14), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_5_p7, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 14 = 16 from rfl]
  exact chk1_0_5_d8

theorem chk1_0_5_d6 : (EJ1_0_5.drop 12).all (sJ 851971200 310904960 ones1_0_5 541066240 R1_0_5) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_5.drop 12), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_5_p6, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 12 = 14 from rfl]
  exact chk1_0_5_d7

theorem chk1_0_5_d5 : (EJ1_0_5.drop 10).all (sJ 851971200 310904960 ones1_0_5 541066240 R1_0_5) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_5.drop 10), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_5_p5, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 10 = 12 from rfl]
  exact chk1_0_5_d6

theorem chk1_0_5_d4 : (EJ1_0_5.drop 8).all (sJ 851971200 310904960 ones1_0_5 541066240 R1_0_5) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_5.drop 8), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_5_p4, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 8 = 10 from rfl]
  exact chk1_0_5_d5

theorem chk1_0_5_d3 : (EJ1_0_5.drop 6).all (sJ 851971200 310904960 ones1_0_5 541066240 R1_0_5) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_5.drop 6), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_5_p3, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 6 = 8 from rfl]
  exact chk1_0_5_d4

theorem chk1_0_5_d2 : (EJ1_0_5.drop 4).all (sJ 851971200 310904960 ones1_0_5 541066240 R1_0_5) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_5.drop 4), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_5_p2, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 4 = 6 from rfl]
  exact chk1_0_5_d3

theorem chk1_0_5_d1 : (EJ1_0_5.drop 2).all (sJ 851971200 310904960 ones1_0_5 541066240 R1_0_5) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_5.drop 2), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_5_p1, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 2 = 4 from rfl]
  exact chk1_0_5_d2

theorem chk1_0_5_d0 : (EJ1_0_5.drop 0).all (sJ 851971200 310904960 ones1_0_5 541066240 R1_0_5) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_5.drop 0), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_5_p0, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 0 = 2 from rfl]
  exact chk1_0_5_d1

theorem chk1_0_5 : EJ1_0_5.all (sJ 851971200 310904960 ones1_0_5 541066240 R1_0_5) = true := chk1_0_5_d0

theorem rfe1_0_5 : RF mm TT [(851971200, 5, 5)] base.toFinset :=
  imp1_entry_lit R1_0_5 851971200 5 5 0 310904960 541066240 ones1_0_5 R1_0_5 bz1_0_5
    (fun _ he => by simp [R1_0_5] at he) (by decide +kernel) imp0_0_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk1_0_5

def ones1_0_6 : List ℕ := [8, 9, 20, 21, 27, 28]
def R1_0_6 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz1_0_6 : List ℕ := [1792, 7340032, 469762048, 68157696, 136315392, 272630784, 0, 477103872]
def EJ1_0_6 := exN 477103872 405799680 ones1_0_6 71304192 R1_0_6 0
  ((jobs0N1 ones1_0_6 71304192 477103872 R1_0_6 bz1_0_6 5).filter
    fun j => !(skipJ 477103872 405799680 ones1_0_6 71304192 R1_0_6 j))
set_option maxHeartbeats 0 in
theorem chk1_0_6_p0 : ((EJ1_0_6.drop 0).take 2).all (sJ 477103872 405799680 ones1_0_6 71304192 R1_0_6) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_6_p1 : ((EJ1_0_6.drop 2).take 2).all (sJ 477103872 405799680 ones1_0_6 71304192 R1_0_6) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_6_p2 : ((EJ1_0_6.drop 4).take 2).all (sJ 477103872 405799680 ones1_0_6 71304192 R1_0_6) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_6_p3 : ((EJ1_0_6.drop 6).take 2).all (sJ 477103872 405799680 ones1_0_6 71304192 R1_0_6) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_6_p4 : ((EJ1_0_6.drop 8).take 2).all (sJ 477103872 405799680 ones1_0_6 71304192 R1_0_6) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_6_p5 : ((EJ1_0_6.drop 10).take 2).all (sJ 477103872 405799680 ones1_0_6 71304192 R1_0_6) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_6_p6 : ((EJ1_0_6.drop 12).take 2).all (sJ 477103872 405799680 ones1_0_6 71304192 R1_0_6) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_6_p7 : ((EJ1_0_6.drop 14).take 2).all (sJ 477103872 405799680 ones1_0_6 71304192 R1_0_6) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_0_6_d8 : (EJ1_0_6.drop 16).all (sJ 477103872 405799680 ones1_0_6 71304192 R1_0_6) = true := by decide +kernel

theorem chk1_0_6_d7 : (EJ1_0_6.drop 14).all (sJ 477103872 405799680 ones1_0_6 71304192 R1_0_6) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_6.drop 14), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_6_p7, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 14 = 16 from rfl]
  exact chk1_0_6_d8

theorem chk1_0_6_d6 : (EJ1_0_6.drop 12).all (sJ 477103872 405799680 ones1_0_6 71304192 R1_0_6) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_6.drop 12), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_6_p6, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 12 = 14 from rfl]
  exact chk1_0_6_d7

theorem chk1_0_6_d5 : (EJ1_0_6.drop 10).all (sJ 477103872 405799680 ones1_0_6 71304192 R1_0_6) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_6.drop 10), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_6_p5, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 10 = 12 from rfl]
  exact chk1_0_6_d6

theorem chk1_0_6_d4 : (EJ1_0_6.drop 8).all (sJ 477103872 405799680 ones1_0_6 71304192 R1_0_6) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_6.drop 8), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_6_p4, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 8 = 10 from rfl]
  exact chk1_0_6_d5

theorem chk1_0_6_d3 : (EJ1_0_6.drop 6).all (sJ 477103872 405799680 ones1_0_6 71304192 R1_0_6) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_6.drop 6), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_6_p3, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 6 = 8 from rfl]
  exact chk1_0_6_d4

theorem chk1_0_6_d2 : (EJ1_0_6.drop 4).all (sJ 477103872 405799680 ones1_0_6 71304192 R1_0_6) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_6.drop 4), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_6_p2, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 4 = 6 from rfl]
  exact chk1_0_6_d3

theorem chk1_0_6_d1 : (EJ1_0_6.drop 2).all (sJ 477103872 405799680 ones1_0_6 71304192 R1_0_6) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_6.drop 2), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_6_p1, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 2 = 4 from rfl]
  exact chk1_0_6_d2

theorem chk1_0_6_d0 : (EJ1_0_6.drop 0).all (sJ 477103872 405799680 ones1_0_6 71304192 R1_0_6) = true := by
  rw [← List.take_append_drop 2 (EJ1_0_6.drop 0), List.all_append, Bool.and_eq_true]
  refine ⟨chk1_0_6_p0, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 0 = 2 from rfl]
  exact chk1_0_6_d1

theorem chk1_0_6 : EJ1_0_6.all (sJ 477103872 405799680 ones1_0_6 71304192 R1_0_6) = true := chk1_0_6_d0

theorem rfe1_0_6 : RF mm TT [(477103872, 5, 5)] base.toFinset :=
  imp1_entry_lit R1_0_6 477103872 5 5 0 405799680 71304192 ones1_0_6 R1_0_6 bz1_0_6
    (fun _ he => by simp [R1_0_6] at he) (by decide +kernel) imp0_0_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk1_0_6

def mm_lit : ℕ := 68719476735
def zers_lit_r : ℕ := 65032721450
def ones_lit_r : List ℕ := [0, 2, 4, 6, 7, 8, 9, 11, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 28, 30, 31]
def RR_lit_r : List (ℕ × ℕ × ℕ) := [(834931776, 5, 5), (52613550129, 7, 5), (234938382, 7, 5), (477103872, 5, 5), (27924103194, 6, 5), (23622321558, 7, 5), (851971200, 5, 5)]
def base_lit_r : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040, 0, 68719476735]
def J0L : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_r zers_lit_r mm_lit RR_lit_r base_lit_r (11)).filter
    fun j => !(skipJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r j)
theorem rf_root : RF mm TT RR_lit_r base.toFinset := (rf_append rfe1_0_4 (rf_append rfe1_0_2 (rf_append rfe1_0_3 (rf_append rfe1_0_6 (rf_append rfe1_0_0 (rf_append rfe1_0_1 rfe1_0_5))))))
theorem r_hmm : mm = mm_lit := by decide +kernel
theorem r_hz : zers = zers_lit_r := by decide +kernel
theorem r_ho : ones = ones_lit_r := by decide +kernel
theorem r_hb : base = base_lit_r := by decide +kernel

def EJ0 := exN mm_lit TT ones_lit_r zers_lit_r RR_lit_r 0 J0L
set_option maxHeartbeats 0 in
theorem chk_EJ0 : EJ0.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by decide +kernel

theorem chk : ((jobs0N ones zers mm RR_lit_r base (11)).filter
    fun j => !(skipJ mm TT ones zers RR_lit_r j)).all (sJ mm TT ones zers RR_lit_r) = true :=
  chk_rlit 11 0 mm_lit zers_lit_r ones_lit_r RR_lit_r base_lit_r r_hmm r_hz r_ho r_hb chk_EJ0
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

theorem lowR : ∀ q < 10 + 1, ¬ Rch mm TT q 1 (Cl mm xs.toFinset) := by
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

end PEqualNP.Outside.L_meta_130762

theorem PEqualNP.Outside.L_meta_130762 :
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 3686755285 (6 * i.val + j.val)) C →
  11 ≤ C.size) := by
  intro C hM _ hN hR
  by_contra hs
  exact PEqualNP.Outside.L_meta_130762.lowR C.size (by omega) (PEqualNP.Outside.L_meta_130762.bridge C hM hN hR)
