import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_130778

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

def TAB : ℕ := 4951766432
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

def ones0_0_0 : List ℕ := [5, 8, 10, 26, 29]
def R0_0_0 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz0_0_0 : List ℕ := [52, 3328, 872415232, 67109124, 268436496, 536872992, 0, 872418612]
def EJ0_0_0 := exN 872418612 603981088 ones0_0_0 268437524 R0_0_0 0
  ((jobs0R ones0_0_0 268437524 872418612 R0_0_0 bz0_0_0 7).filter
    fun j => !(skipJ 872418612 603981088 ones0_0_0 268437524 R0_0_0 j))
def tc_chk0_0_0_0 : List ℕ := [518106969055436800,2441920,175797015467008587,42258898056960,212034554671514187,41610972133120,6679962180,0,0,124544942080000,115600750179534532,51473784672960,518106971426304000,51473779614400,219222145278157378,50825857912960,386,0,0,126416718217920,115600773403648587,29660415557760,219222141955483548,41610976392960,115600755717325378,27788640256000,173101665117389532,27788641861760,525893567566848587,27932624453760,715,0,525893567566848587,51473778245760,518106971426304000,139015194980480,115600773403648587,27932624462080,33417113986,518106965890917058,52697628673730,173101641408718556,140239047553280,518106969055436800,126416717489920,525893544463872386,124544944521920,583394459280590556,1643200,0,715,0,126416718217920,525893567566848587,51473778245760,175796995530956800,51473783944960,123387351979009948,7196800,518106988991488715,42258893697280,116199740986369730,0,583394458865254400,124544942080000,115600750300672412,140239052711680,175796992658228930,1643787,518106969219220747,214173169720458690,30388634187,214130940761088715,124544950112960,6679963356,0,0,27788642660480,583436684467338891,118323896385843787,51000233506560,219222145280599428,41610972135051,0,0,0,0,0,51473776640000,6679963531,0,518106969211187200,42258893193920,41644386201986,115600755720299780,2404866,219222141962678786,583520842293161611,118323898479822556,28469980676800,118296127983032130,126416717419915,0,525893537628160000,6681567360,116199711047680000,578354674895775108,124718897971915,0,27788640256000,525893571045275531,42258893193920,525893547786548930,51473778245760,29973299915,518106992469914178,126416723808960,118296107745587595,124544943723200,173101661794713995,51473779052800,518106989026101131,518830615563168130,525893547786547200,41754954084480,518705960346829186,116227643678631680,115725295087002315,140272469754560,124544944521920,175797015916954187,124544943685760,518106959052800715,51473783836800,525893547786547586,124544944521920,173101638086042187,50825857380480,115600756132659906,0,0,0,583394458986393986,126416717381760,173101644073779908,27788642668800,219222141955481600,27788647560960,175797015467008587,41610976392960,116199717727641986,124688927646400,116199741020980930,139015194181760,124544943723200,214130910822400715,51473783836800,518106969055437195,140239046321920,518106992469913986,51473776640000,525893550001665730,124544943723200,6679963356,0,0,124544944484480,212034530962843531,50969839972480,173101644073779778,41610972033280,219222145278156800,41610977191680,118296127525888395,0,27788640256000,518106992469913986,0,0,173101631406080000,51473778254080,0,124544942080000,518106971426304000,124544945054400,518106992469914178,27932624462080,214130944239515330,1643915,518106971433501515,41610969089730,214130941211034187,124544950183680,214271162240512412,28443244856000,173101641410360578,578355898747769675,211561985633690332,41621130412160,12219359746,27818580549760,583394459288622172,1948,118323919938764800,28469980676800,7198530,115600743464960000,173129420053641346,175825428925952587,7304960,0,175797015916953600,518231503997323851,27788640257756,583394458986394012,51473779614400,175796992208283330,126416718217920,29938688587,518106992469914306,41610977120960,118296109960704395,124544943723200,175796997746074306,126416717419200,175797015467009931,126416718218635,124544945054400,518106992469914315,28436563525760,123387351979008578,175936010879284956,126446661660800,115600753624953346,578332861531719490,51473776641948,115600755838465730,140239051804800,173101641408717186,50825858021120,6679962306,52697630277760,214130917502363548,50825862172800,115600750144921986,126416718217920,175797015467008587,42258898056960,115600750144923330,518106959060832960,140239051804800,29938689948,124544949276800,173101664702056324,42258893697280,116199717727643330,41610970702080,212034534285517508,50969840613120,12252365378,52697631617280,118296109839566748,27788647452800,33417113988,0,212034524282880000,28436563525760,175797015916955356,42258897948800,175797015916955356,27788647452800,583394432699187586,28436561921948,118296127525888000,29660415595200,0,0,126416715776000,212034534285517378,124544943723200,118296127975834187,0,123387322040320000,42258890752000,518106965888512587,27788647560960,118296104422913931,1605760,0,0,41610977120960,518106971426304708,0,0,51473779614400,395,0,118296104717107588,27932624491200,0,0,52697628672000,525893547630797508,139015195017920,578303231054849730,8103680,525893550295859778,42258893156480,583394455957915330,51473784743680,0,525893571045273600,41610971492480,578303211274547908,126416722972800,33417114315,0,0,214130910822400000,139015195550400,518106992469915531,28443243487360,525893550303892892,175838596500355036,10002637378,578303211118796800,41610972133120,732,0,175797015467008000,42258897948800,12373504715,124544944521920,173101661794714187,41610977120960,0,0,587,0,0,214130944239515330,27788648288960,578303207796121600,41610977191680,175796992208281986,7196800,518106969055437378,2441920,0,0]
def tc_chk0_0_0_1 : List ℕ := [51473779614400,211435568917915531,1605760,0,42258890752000,115600750144923330,42258898784960,115600753623348930,212034534293549760,115628532108161995,115600743464960578,578355898746439490,140272755918748,0,0,0,0,0,0,0,0,525893550295859778,42258893156480,583394455957915330,51473784743680,0,118323896230092800,126423397343360,175796995689112066,518231503997323851,30388635356,518106971426304386,41610976392960,173101661344769931,28436564965120,0,0,27795320219356,0,0,0,0,33417113986,0,0,214181887374540800,51507196728000,115725295087001600,50982212686080,518106965891486795,1730,0,175848469463347200,124718870556800,50969839173760,175797015467008395,115600743472156800,50969845671680,6835712732,0,0,30388634187,578303234533273986,27788648359680,175796995686707586,126416722972800,214130923195904386,27788640256000,214130944239514315,124544945054400,29938688587,518106992469914178,41610977120960,173101661794713995,139015195017920,173101661794715330,51473779585280,173101631406081931,51473784672960,518106965888512715,124544950112960,518106969219220747,126416723082690,124544945054400,115600773403649931,2974400,214130940761088715,124544950112960,173101638241792386,41610976392960,10002637532,0,0,7129908930,41610976392960,578303213489664732,27788647452800,578303231054848578,124544944484480,115628532112522891,214255468137984587,214182384599040000,124574880768395,124544944484480,173101643658445508,2945280,0,175796985528320000,42258897957120,6679963330,0,116199740986369924,41640910180480,175796997783661131,518231503997322635,115652223921563332,138544672231680,124544949276800,175796997780685378,27788647452800,51473776640388,219222145278156800,50825862280960,1948,0,42258890752000,518106969211188956,51473778245760,123387351979009948,50969839972480,115600773853594187,27788648359680,214158850159822748,27818580549760,33719343691]
def TR_chk0_0_0 : List ℕ := [tc_chk0_0_0_0,tc_chk0_0_0_1].flatten
set_option maxHeartbeats 0 in
theorem chk0_0_0_chk : chkJobsT 872418612 603981088 268437524 R0_0_0 EJ0_0_0 (unp5 TR_chk0_0_0) = true := by decide +kernel
theorem chk0_0_0 : EJ0_0_0.all (sJ 872418612 603981088 ones0_0_0 268437524 R0_0_0) = true :=
  all_sJ_of_chkJobsT _ _ exN_filter_jobs0R_t0_len chk0_0_0_chk

theorem imp0_0_0 : ∀ q < 7, ¬ Rch 872418612 (TT &&& 872418612) q 0 (Cl 872418612 (Im 872418612 base.toFinset)) :=
  imp0_entry_lit R0_0_0 872418612 7 0 603981088 268437524 ones0_0_0 R0_0_0 bz0_0_0
    (fun _ he => by simp [R0_0_0] at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk0_0_0

theorem rfe0_0_0 : RF mm TT [(872418612, 7, 1)] base.toFinset :=
  rf0_entry_of_imp0 872418612 7 (by decide +kernel) imp0_0_0

def ones0_0_1 : List ℕ := [8, 10, 21, 32]
def R0_0_1 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz0_0_1 : List ℕ := [1792, 7340032, 30064771072, 4296016128, 8592032256, 17184064512, 0, 30072112896]
def EJ0_0_1 := exN 30072112896 4297065728 ones0_0_1 25775047168 R0_0_1 0
  ((jobs0R ones0_0_1 25775047168 30072112896 R0_0_1 bz0_0_1 6).filter
    fun j => !(skipJ 30072112896 4297065728 ones0_0_1 25775047168 R0_0_1 j))
def TR_chk0_0_1 : List ℕ := [221019048337817600,42114917083200,427662854062081428,102803573758080,178492349964699030,42114914154560,0,0,213531943239680000,0,0,0,175198042657998228,154493323749440,178492352404787913,153485446038080,175198017945600585,42114914154560,642692226382336585,102011675355200,1428,0,639098447657780630,103739457536000,424368557104129428,153485445505600,12338894946,0,51329799942720,638499455518412800,42906814895360,175198055083418185,102803579557120,427662866400973513,42114914158720,642692226382338132,5940480,638499455951054228,42114917029120,213531955578573385,51329797014080,213531953553817600,153485446038080,213531980135219785,2966080]
set_option maxHeartbeats 0 in
theorem chk0_0_1_chk : chkJobsT 30072112896 4297065728 25775047168 R0_0_1 EJ0_0_1 (unp5 TR_chk0_0_1) = true := by decide +kernel
theorem chk0_0_1 : EJ0_0_1.all (sJ 30072112896 4297065728 ones0_0_1 25775047168 R0_0_1) = true :=
  all_sJ_of_chkJobsT _ _ exN_filter_jobs0R_t0_len chk0_0_1_chk

theorem imp0_0_1 : ∀ q < 6, ¬ Rch 30072112896 (TT &&& 30072112896) q 0 (Cl 30072112896 (Im 30072112896 base.toFinset)) :=
  imp0_entry_lit R0_0_1 30072112896 6 0 4297065728 25775047168 ones0_0_1 R0_0_1 bz0_0_1
    (fun _ he => by simp [R0_0_1] at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk0_0_1

theorem rfe0_0_1 : RF mm TT [(30072112896, 6, 1)] base.toFinset :=
  rf0_entry_of_imp0 30072112896 6 (by decide +kernel) imp0_0_1

def ones0_0_2 : List ℕ := [5, 15, 16, 21]
def R0_0_2 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz0_0_2 : List ℕ := [56, 229376, 14680064, 2129928, 4259856, 8519712, 0, 14909496]
def EJ0_0_2 := exN 14909496 2195488 ones0_0_2 12714008 R0_0_2 0
  ((jobs0R ones0_0_2 12714008 14909496 R0_0_2 bz0_0_2 6).filter
    fun j => !(skipJ 14909496 2195488 ones0_0_2 12714008 R0_0_2 j))
def TR_chk0_0_2 : List ℕ := [422571647381811200,4330560,311762633849140241,74942945084800,327036324912129041,73935065609600,6697268228,0,0,101579718656000,115900233970894212,0,330929589452800000,79550382080000,330929608575489411,73935065264320,326736835254170710,1609920,0,0,428261839659929600,101579722986560,121590425989427587,28868509696000,116199717744947606,102947557897600,327036317937972227,101579722986560,19122689430,0,79910340169920,307569871499572630,27860636094720,332427015106867200,73935065264320,311762633503027587,102947557635520,330929596167373187,74942943757760,115900252003329411,4596800,307569878144922705,74942943678720,116199717744948611,27860633166080,422571654027161600,79910340169920,115900233953587587,1614080]
set_option maxHeartbeats 0 in
theorem chk0_0_2_chk : chkJobsT 14909496 2195488 12714008 R0_0_2 EJ0_0_2 (unp5 TR_chk0_0_2) = true := by decide +kernel
theorem chk0_0_2 : EJ0_0_2.all (sJ 14909496 2195488 ones0_0_2 12714008 R0_0_2) = true :=
  all_sJ_of_chkJobsT _ _ exN_filter_jobs0R_t0_len chk0_0_2_chk

theorem imp0_0_2 : ∀ q < 6, ¬ Rch 14909496 (TT &&& 14909496) q 0 (Cl 14909496 (Im 14909496 base.toFinset)) :=
  imp0_entry_lit R0_0_2 14909496 6 0 2195488 12714008 ones0_0_2 R0_0_2 bz0_0_2
    (fun _ he => by simp [R0_0_2] at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk0_0_2

theorem rfe0_0_2 : RF mm TT [(14909496, 6, 1)] base.toFinset :=
  rf0_entry_of_imp0 14909496 6 (by decide +kernel) imp0_0_2

def ones0_0_3 : List ℕ := [7, 18, 21, 24, 25]
def R0_0_3 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz0_0_3 : List ℕ := [704, 2883584, 184549376, 17039424, 34078848, 136315392, 0, 187433664]
def EJ0_0_3 := exN 187433664 52691072 ones0_0_3 134742592 R0_0_3 0
  ((jobs0R ones0_0_3 134742592 187433664 R0_0_3 bz0_0_3 7).filter
    fun j => !(skipJ 187433664 52691072 ones0_0_3 134742592 R0_0_3 j))
def tc_chk0_0_3_0 : List ℕ := [480970990071603200,5137600,369862510122394835,88909255697600,159025921368372827,37291498329280,0,0,365969193041920000,37291496424000,480970977940379283,121737288229440,24695091718,115618027312320,429759261749044422,101795698426240,518,0,0,117129843729600,155132631717274835,102731585328320,504031230186598918,87973370480320,155132603924480518,37291497297600,365969222305690121,37291493482880,487260156335514835,5936320,0,102011671515520,155132631717274835,37291498096320,427363379286939283,102731579392000,504031242006324806,115618026513600,9016218118,480970978118518342,103307509761606,506427112337204827,87973363712000,506427100517480006,117129845626560,487260137731994118,115618026513600,9189275227,427363370270720000,0,365969193041920000,88909256454720,480970990296577627,117129840746880,161421791335833600,38227385210560,24695091718,0,480970998187929600,121737283778240,365969193041921427,117129843729600,480970998187931027,102731579392000,424368560149915206,115618026513600,369862491345819206,2210195,480970990303578515,506516000447089926,159063206075905235,88933950788800,102731579393627,480970998049486406,0,0,87973363712000,504031229823182227,424485690351924827,87994738336960,155132628765018963,5084038,429759249572582278,37291498364243,155132603924480000,102036363690560,424368560520367387,504069448239265478,487375774356890131,38252075476160,1627,487260128542720000,102760710653120,6695049,155132603924480000,37291498329280,29125326227,0,427363370270720000,88909257328320,369862510122394835,102731586160320,87973363713609,366867665563444883,121161357848960,159025921368372627,38227383313600,159025921004954131,121161357936320,21147444809,0,0,0,0,0,504031245553971200,115618026513600,155132625296897235,366867665570444480,481008260421384147,506548281666253318,37532162474560,481869445000013766,88909250561609,366867665563444827,121737283690880,115618026513600,369862491293902035,115618028144320,427363379235022491,115618021376000,487260149915137606,115618026513600,365969202006222035,101795697627520,155132628758017414,0,0,0,155132612888782227,117129845593280,155132633049806217,37291491328000,156031064262862235,37291498096320,369862510122394835,87973370480320,481869444993331718,88189342683520,156031084423885318,115834001944960,115618023584960,427363379235022491,102731579392000,365969202231195206,115618027312320,480970998049485339,2154880,427363398063515027,38227384944320,155132632080692806,0,0,87973363712000,159025922337486406,102011671515520,365969222167246022,87973363712000,156031076446004635,87973370746560,159025921004954131,0,37291491328000,480970998049485318,0,0,427363370270720000,0,365969193041920000,115618027270720,480970977940379283,102731579392000,480970993619252806,121161356251520,506427100205979206,38227378177691,159025921004953600,38227380418240,539,0,0,365969214189364827,38227384070720,487260149915137606,2208960,0,88909250560000,480970978113434835,37291498096320,159025917907252883,37291493536960,0,0,121161351168000,480970993446196422,0,0,2208960,0,102731585328320,159025902539878921,37507467424960,0,0,103307509760000,487260149690164617,121161356305600,504031248651675206,121737287472320,429759261749043200,121737288570560,369862503477044827,117129845272960,1427,504031220858880000,87973370480320,369862506851636422,115618028377280,29125326427,0,0,427363370270720000,121161357104320,480970998049486483,38236344631680,9195211347,102759378121920,365969193048602566,117129843729600,365969222305691027,427451343639516051,429880426786305414,101823854637440,155132625077062214,5882758,1691,159147630500730560,155248230910157318,121766409103040,480970978120435411,1606,117138805047680,159025914589660038,117129843730131,0,369862510485811200,481086586950675283,121737281537627,161421772507342227,38227380384960,480970993619252883,88909252714880,369862510485812435,365969193048600960,101795694752960,159025917907252883,121161357848960,423470108775834131,88909256442240,504031249015091731,427452279527960960,28156212435,504031248651675027,38227384856960,480970993619252422,369862510488053440,481086586950675283,369899782785230427,121761982563520,155132612890991187,504070024169580486,102731579393691,365969220834715206,103307514843520,155132628394599814,121737281536000,429759249565901318,115618027312320,155132612888782214,88909252714880,480970990296577627,117129843729600,155132631717274835,37291497264320,29125325318,480970996716955206,115618021376000,424368553504564806,115618026513600,365969202058138118,87973369606720,424368557190657417,102011671515520,424368561620889600,37507467370880,159025918045697417,121161357848960,0,102011666432000,487260137731994118,88909257328320,487260149915137606,88909257328320,506427100154062406,37507472250560,504031230186598918,487377258387283283,366058123439924617,87982330167680,155248230910156800,121766412830400,518,0,0,0,504031229823180800,0,0,37291491328000,506427115717732041,1691,0,0,0,0,0,0,0,429759261749043200,121737288570560,369862503477044827,117129845272960,1427,365969193041920000,155169895418017478,369950464657614427,88938381022400,487260156705613766,480970993619251200,115618028377280]
def tc_chk0_0_3_1 : List ℕ := [429759261749043718,2208960,0,117129838592000,24702093907,37319286276480,159025917740132041,481086586947746387,0,0,88933950788800,27851392966,159025917734195718,88909257240960,37291491329606,9189275291,0,0,28156212435,155132633049805318,121161357104320,0,0,0,0,121161353322880,0,0,37291491328000,480970990296576518,121737287472320,369862491293901318,115618026513600,24695092827,102731581546880,427363394965812883,88909257240960,87973363713606,424368553504564883,121161357848960,159025914359604627,87973370480320,480970998049486035,121161357936320,504031242006323200,102731585328320,504031248651674131,87973370392960,87973363712000,365969217875457683,5969600,0,115618021376000,369862510122394835,102731585328320,480970990296576000,117129843729600,365969222167246022,0,0,5137600,0,0,121161357848960,29125326227,87973368795520,21372417606,0,0,427363394965811200,101795699545280,8964302214,0,369862482329600000,37291498008960,369862511454925318,88909257240960,88002489037318,369862506857572937,481086586950675283,369899782785230427,427363370277488320,121161357848960,24695092806,115618027312320,155132631717275283,87973365920960,429759261749044827,5083520,0,427363370270720000,38803315224960,365969221198131200,102731585361600,155132631717275283,115618026459520,480970990071604883,155132632087692480,504152382212204486,156133795894171291,102759378121920,159128649486643200,27799474560,424368560149914822,87973369606720,1417,0,88909250560000,480970990296577609,2154880,501036382945280000,37507471896960,504031242013005382,427452279527176147,481985066112410835,37316188574080,28959270601,365969220834715206,88909256454720,156031064262862406,24695091200,103307514843520,506427115659880027,0,0,487260149915136000,115618026513600,506427115884851718,38803315224960,369862506851636422,37291498096320,1691]
def TR_chk0_0_3 : List ℕ := [tc_chk0_0_3_0,tc_chk0_0_3_1].flatten
set_option maxHeartbeats 0 in
theorem chk0_0_3_chk : chkJobsT 187433664 52691072 134742592 R0_0_3 EJ0_0_3 (unp5 TR_chk0_0_3) = true := by decide +kernel
theorem chk0_0_3 : EJ0_0_3.all (sJ 187433664 52691072 ones0_0_3 134742592 R0_0_3) = true :=
  all_sJ_of_chkJobsT _ _ exN_filter_jobs0R_t0_len chk0_0_3_chk

theorem imp0_0_3 : ∀ q < 7, ¬ Rch 187433664 (TT &&& 187433664) q 0 (Cl 187433664 (Im 187433664 base.toFinset)) :=
  imp0_entry_lit R0_0_3 187433664 7 0 52691072 134742592 ones0_0_3 R0_0_3 bz0_0_3
    (fun _ he => by simp [R0_0_3] at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk0_0_3

theorem rfe0_0_3 : RF mm TT [(187433664, 7, 1)] base.toFinset :=
  rf0_entry_of_imp0 187433664 7 (by decide +kernel) imp0_0_3

def ones0_0_4 : List ℕ := [5, 13, 14, 32]
def R0_0_4 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz0_0_4 : List ℕ := [38, 155648, 40802189312, 2147491842, 4294983684, 34359869472, 0, 40802344998]
def EJ0_0_4 := exN 40802344998 4294991904 ones0_0_4 36507353094 R0_0_4 0
  ((jobs0R ones0_0_4 36507353094 40802344998 R0_0_4 bz0_0_4 6).filter
    fun j => !(skipJ 40802344998 4294991904 ones0_0_4 36507353094 R0_0_4 j))
def TR_chk0_0_4 : List ℕ := [633108750458163200,3798080,273428738095719313,65728062162880,288103423936308113,64576196368320,6662656898,0,0,70335496192000,115301266353563714,70335497918400,125483725487411200,70335500256320,277621490113845343,69183639453760,385,0,0,154277351126080,115301296240334913,1601600,0,28868509696000,115600750127616415,69255630608320,288103444374221697,3798080,0,633108751842613343,66735932993600,641793780407604162,27716652961920,277621481253376000,64576196243520,273428708174336385,154277351200960,292595670838681985,65728057387200,633108750735052800,64576196513920,642991736616653713,27716650561600,292595670821378143,27788649050240,633108734935040385,27716657754240,115301266336256927,27788641857600]
set_option maxHeartbeats 0 in
theorem chk0_0_4_chk : chkJobsT 40802344998 4294991904 36507353094 R0_0_4 EJ0_0_4 (unp5 TR_chk0_0_4) = true := by decide +kernel
theorem chk0_0_4 : EJ0_0_4.all (sJ 40802344998 4294991904 ones0_0_4 36507353094 R0_0_4) = true :=
  all_sJ_of_chkJobsT _ _ exN_filter_jobs0R_t0_len chk0_0_4_chk

theorem imp0_0_4 : ∀ q < 6, ¬ Rch 40802344998 (TT &&& 40802344998) q 0 (Cl 40802344998 (Im 40802344998 base.toFinset)) :=
  imp0_entry_lit R0_0_4 40802344998 6 0 4294991904 36507353094 ones0_0_4 R0_0_4 bz0_0_4
    (fun _ he => by simp [R0_0_4] at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk0_0_4

theorem rfe0_0_4 : RF mm TT [(40802344998, 6, 1)] base.toFinset :=
  rf0_entry_of_imp0 40802344998 6 (by decide +kernel) imp0_0_4

def ones0_0_5 : List ℕ := [5, 12, 14, 32]
def R0_0_5 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz0_0_5 : List ℕ := [37, 151552, 39728447488, 1073745921, 4294983684, 34359869472, 0, 39728599077]
def EJ0_0_5 := exN 39728599077 4294987808 ones0_0_5 35433611269 R0_0_5 0
  ((jobs0R ones0_0_5 35433611269 39728599077 R0_0_5 bz0_0_5 6).filter
    fun j => !(skipJ 39728599077 4294987808 ones0_0_5 35433611269 R0_0_5 j))
def TR_chk0_0_5 : List ℕ := [633108749333299200,3531840,254261775448679249,61120619214720,288103423936308049,59896761857920,6645351234,0,0,70335496192000,115001782562203714,70335497914240,125483725487411200,70335500256320,258155042550581342,69111648153600,384,0,0,154205359563840,115001812431669312,1597440,0,28868509696000,115600750110310814,69255630337920,288103444356916032,3531840,0,633108751842613342,62056498749440,641494295491380162,27644661665920,258155034797670400,59896761733120,254261745509990784,154205359638720,292595670838681984,61120614443200,633108749627494400,59896762273920,642991736599348049,27644659261440,292595670804072542,27788649050240,633108734935040384,27644666458240,115001782527591262,27788641853440]
set_option maxHeartbeats 0 in
theorem chk0_0_5_chk : chkJobsT 39728599077 4294987808 35433611269 R0_0_5 EJ0_0_5 (unp5 TR_chk0_0_5) = true := by decide +kernel
theorem chk0_0_5 : EJ0_0_5.all (sJ 39728599077 4294987808 ones0_0_5 35433611269 R0_0_5) = true :=
  all_sJ_of_chkJobsT _ _ exN_filter_jobs0R_t0_len chk0_0_5_chk

theorem imp0_0_5 : ∀ q < 6, ¬ Rch 39728599077 (TT &&& 39728599077) q 0 (Cl 39728599077 (Im 39728599077 base.toFinset)) :=
  imp0_entry_lit R0_0_5 39728599077 6 0 4294987808 35433611269 ones0_0_5 R0_0_5 bz0_0_5
    (fun _ he => by simp [R0_0_5] at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk0_0_5

theorem rfe0_0_5 : RF mm TT [(39728599077, 6, 1)] base.toFinset :=
  rf0_entry_of_imp0 39728599077 6 (by decide +kernel) imp0_0_5

def ones1_0_0 : List ℕ := [5, 8, 10, 26, 29]
def R1_0_0 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz1_0_0 : List ℕ := [52, 3328, 872415232, 67109124, 268436496, 536872992, 0, 872418612]
def EJ1_0_0 := exN 872418612 603981088 ones1_0_0 268437524 R1_0_0 0
  ((jobs0N1 ones1_0_0 268437524 872418612 R1_0_0 bz1_0_0 6).filter
    fun j => !(skipJ 872418612 603981088 ones1_0_0 268437524 R1_0_0 j))
def TR_chk1_0_0 : List ℕ := [349911913661871936,349911913638647664,678143809741474366,16455529753657733,3644537084564016,79202959690928158,346424320040295371,43141785143136816,346424320040292866,349911911961999408,346424316098333232,80177971022516784,349911909569774400,346421971766919216,64775168070506352,347100618693726731,349911748777333296,348392169946040880,3644750865093168,349911913679309662,346304603663733598,678939829103153712,346304660739785768,346438409680507440,14877098652846960,216266979698201136,346304660739789323,346438409680507440,194662559658005040,349882800585232898,349911913679311390,16455529753319230,346421967822305328,349911913679295024,681751116237556272,3608733434167493,349911913679328286,349875584578898782,194662861543623216,81605630800710146,346421971766923824,43170690740507184,347117057525200898,3644522673518640,349911534996804144,346421971727603568,349874337531082800,681716331966288432,16455529753657562,3644915767497264,14877111366358846,29305281629311536,43171053115544112,349911913638647618,43171053115986480,216266979658880836,681751119971404619,80177880573720773,346438409680507440,79240532065178112,80177880592304651,346424315963084830,349911913679737344,678107843016561694,16455529753658410,681721852039451184,347102184209301722,79202959691272704,349874337379797515,79202955765238320,346438409680507403,346438409680507392,79802160779285040,349911536780005918,43171053115544112,194626682369266187,678263522295992834,349911913679732936,349911522300844944,157318186093104,349911913679392606,349875584536433182,15102924292722718,80178275897233968,346438405603299358,194633751608087088,678277616013070850,3644610722463962,681751120012300848,80027986401607898,678939824985394032,3644915767493672,349911608634806110,16455152854356528,349911913679737392,16455152854356528,681751119979201344,16455529753657562,80027986368512832,349911913638841200,349911913638841200,349875731305515888,349911913679737392,349882629366334320,678107989743160176,349911913679735434,678143810166147934,349875584579322250,681751119971238768,346424320040288456,349911911964653616,3610127680395120,346421971766923824,348394519681873968,349877125592635200,216266979657111408,349896107469035356,349911534996804144,349911913679737392,43134699554394672,349877125594404674,346572257487796272,678263526372856368,3644915767492808,346424320039883326,346424316265543728,349911913638675312,349911913638675264,346576170933568368,681751119971238768,346421967822305674,80177884518339120,678263526372856368,346424320040288650,347102185110386736,678263523197073456,349911915803099530,349911913679309662,349911608804577840,64776411385090608,349911913679737346,79204202923705200,64775168072321860,15102924293062658,64812740485501440,3644915767497218,346424320039883806,15102545864938032,349911913679309662,349911913661844288,349911535251199006,204016428910377502,678939825026103838,346438409680503002,64775168111596080,349911522300842507,678265091888435760,349911913679732938,678415377613736496,678144168175417544,349873962877698248,349896083048944176,15102532914172464,346576175009026560,204016458338652720,349911913679551006,349911913638675264,831273404779056,3644911690288990,347100622770590256,79802552157751870,351865673942612016,204242254532483902,349911909753698352,349911749031694896,348394517452343856,678144168172767792,43133479026999965,216304552039200578,349911913679737355,43171053115986480,216288745861404482,349873962622456348,678144172116939312,678144172117377221,681751122135663653,14877111366697157,346421967690060336,346424315963429424,79211264092328496,349896107510127563,3615647753585472,349874036430770206,3644612506538496,80177971022089054,348379648998953520,678144172117381680,349931482624715816,678939829103153712,349911913679735453,678941391442954800,80027591846935594,349911913636925278,346304961707950128,349911522300842544,678261178099482672,349874036430668837,681751120011858480,349874036260798661,349911519123294768,349911749032137264,349896107467657776,678107818555789872,43171049038677029,681751120012531202,347098272782138405,349882604895785520,349896083006476874,80027681357025840,346304800882414128,194647034029330992,80027681356583452,3644750865093168,80027681356839454,348392173123588656,678144172117381680,349911913679733800,346304800882069342,349911913679737392,64783456172098416,64775168078496587,349911519123294731,346304800881971760,681750814967271984,3644915725025690,349911909602687806,79802157004540464,349911911962004016,204016655386709566,43134699511927344,349911913679737355,43133480741638729,204016428910563851,37967872233022]
set_option maxHeartbeats 0 in
theorem chk1_0_0_chk : chkJobsTN 872418612 603981088 ones1_0_0 268437524 R1_0_0 false EJ1_0_0 (decR (unp9 TR_chk1_0_0)) = true := by decide +kernel
theorem chk1_0_0 : EJ1_0_0.all (sJ 872418612 603981088 ones1_0_0 268437524 R1_0_0) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N1_len chk1_0_0_chk

theorem rfe1_0_0 : RF mm TT [(872418612, 7, 6)] base.toFinset :=
  imp1_entry_lit R1_0_0 872418612 7 6 0 603981088 268437524 ones1_0_0 R1_0_0 bz1_0_0
    (fun _ he => by simp [R1_0_0] at he) (by decide +kernel) imp0_0_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk1_0_0

def ones1_0_1 : List ℕ := [8, 10, 21, 32]
def R1_0_1 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz1_0_1 : List ℕ := [1792, 7340032, 30064771072, 4296016128, 8592032256, 17184064512, 0, 30072112896]
def EJ1_0_1 := exN 30072112896 4297065728 ones1_0_1 25775047168 R1_0_1 0
  ((jobs0N1 ones1_0_1 25775047168 30072112896 R1_0_1 bz1_0_1 6).filter
    fun j => !(skipJ 30072112896 4297065728 ones1_0_1 25775047168 R1_0_1 j))
def TR_chk1_0_1 : List ℕ := [678144172092244800,65600194821934208,678789539607532080,65750484317554568,349911592497123888,145929609049526832,681751120012296240,65599800097389418,681751120012296240,3622782305748885,349911913679476798,349911913654720320,349911913644988272,349911699430037566,347787097275029566,240536776346620464,240536776346620464,349911910332320330,349891239700251504,349911910332320304,681751119977431872,349911912476916584,349911798208939870,3614065928783710,349911913637270064,79202959666357056,346950333274968598,347776925500887600,347795707610613598,349911913644988272,64812740485501440,678122128346632713,349911913637267336,681751119977551728,158593154092352360,79202959691272713,349911592327696905,346950333274709086,1528713750684528,349911522300583006,346951898790548016,237945918259450416,347795709295933460,349911913644886848,237945918259450416,349874338892691476,349911910334089776,349889674219178014,346950329927546928,64812736408638000,3644915732628297,349911913679737392,1509925175511600,64812740485138270,1528713775600137,346951898790286174,349911913679374366,3644915767235422,65750254694685790,65750484317557296,678791105123106864,79202959691268970,349874341305831945,349911911287835184,65750163135386160,349911911287830576,3622871961879360,146756522457616944,349889780175264862,349911593431847472,1520103416665968,678143941560227902,349911913679733621,693511179245424,3644524388341822,681751119977551728,349911683122841685,681750905762419248,158593385752954965,64812740485501449,3622782263284244,145929930231697968,158593385753037886,678799715458798102,349911913679734677,678799711381934640,349891345733568405,679776597180338688,349889869866518613,146756201105134128,158571252291654192,349911911287830548,346304965749949296,64812510862889520,347795709295933449,678144172117381680,681729076241549216,346304965784814440,3644594415456816,349911909602510686,346950329927546928,347776925500887552,65599873469895216,349911913679737392,349881063848985408,146756522457616969,349911913679477854,146756522422747968,65599873469452848,681751117620398640,681751117620395936,239710180773280616,158593385753399856,681751119977551689,346960509126230901,349911913644988224,349911912382249008,349881080156457840,158555813344745328,65750092925146977,66577076543113246,65750252656071216,681751120011937822,349911522300841162,239710184120701488,349911909602873904,158562535957516848,349911913679737353,79209698541898608,64775168076745545,349911518953425417,349911593431847472,349881169839837744,678113428319949360,158592994374058869,678799715458798089,349911910343818101,346960505790314544,349889780175524400,66576756295586352,346304645536928304,158571252249186864,66576845986140692,349911593431847472,349911913679737392,66576756295586352,349911593431485502,346960505049371184,346960509126234672,349911593431485502,349881169847555904,349911913679737392,349911910343817264,349881169847555904,349911790055133744,348847734809774640,678144168769964592,64775166823842944,64812740472972105,64800872523551241,349911913667208009,349912117522772062,3644915767497264,65600194821795934,681751120012170334,680686941142334312,349911913679736032,349911913644988224,346960505014622064,349911522266093424,65599874574045744,240536776346257246,349911913636906846,678144172117377072,678144172117377896,349911913679736010,678143956933399390,349889674219538506,681751122195465072,349889674177070984,681751117599164976,349874109644343176,349911909602873904,349911913644886848,349911592497304414,349911909602612062,349881080156457792,65750092938662448,64812740485501488,349911522275705684,681751120012300848,678791102709972872,346950329198101354,349911913636906846,349911522275705664,679616131833451056,144952657131259784,349911913679475550,64775168111826480,144952657131262484,678144172117119838,158593385753398474,158593385730152276,79229267479024148,160357491254039074,3644685210604080,160357491254119486,347787101352153648,349911913679295024,349911913679737392,158571252266637168,3644915744249686,347776925500645438,349889674177073712,678121932657185328,351768292914808906,679626305443220016,346284308105185173,349911913701855792,159530899028120112,348772589332517424,237925581804458544,351853809203335714,3633047834600256,349911684056762206,349911522258115678,349911913679737392,351790743084152880,79218308912435760,159531129585455636,247750948044676126,347928776435225136,3644917941150576,349911522258113374,65750484317557321,678132304184484720,349911518953421672,349874341263364656,3644915767492656,159530738206118448,349874341305831936,65600071197332016,346304965784818176,395498672688]
set_option maxHeartbeats 0 in
theorem chk1_0_1_chk : chkJobsTN 30072112896 4297065728 ones1_0_1 25775047168 R1_0_1 false EJ1_0_1 (decR (unp9 TR_chk1_0_1)) = true := by decide +kernel
theorem chk1_0_1 : EJ1_0_1.all (sJ 30072112896 4297065728 ones1_0_1 25775047168 R1_0_1) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N1_len chk1_0_1_chk

theorem rfe1_0_1 : RF mm TT [(30072112896, 6, 6)] base.toFinset :=
  imp1_entry_lit R1_0_1 30072112896 6 6 0 4297065728 25775047168 ones1_0_1 R1_0_1 bz1_0_1
    (fun _ he => by simp [R1_0_1] at he) (by decide +kernel) imp0_0_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk1_0_1

def ones1_0_2 : List ℕ := [5, 15, 16, 21]
def R1_0_2 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz1_0_2 : List ℕ := [56, 229376, 14680064, 2129928, 4259856, 8519712, 0, 14909496]
def EJ1_0_2 := exN 14909496 2195488 ones1_0_2 12714008 R1_0_2 0
  ((jobs0N1 ones1_0_2 12714008 14909496 R1_0_2 bz1_0_2 6).filter
    fun j => !(skipJ 14909496 2195488 ones1_0_2 12714008 R1_0_2 j))
def TR_chk1_0_2 : List ℕ := [349911913639532352,349911913639532400,349911551303839294,346497112437452350,123912127744234032,349887391133520432,349911909828905520,3609344935977840,22842833317581360,349911699429855792,22842463637721648,122499384300458544,346304963123066897,43171049256307248,349911543150088707,349887382979793456,349911911017986096,681751120012058686,349911911447969391,167571226222075966,30056729107419722,115310011013961214,1289968545152849,349911909602873904,158593381907876400,349887301442523670,681750864569111088,346304965784813877,347556970561983024,158593381907876400,349911552238096899,115309641334510128,349911518450006019,22842829466749488,681750750841606704,346509640639366767,23293701776719728,346497112397813616,349876342875935280,22091382064728624,3609344923490112,349912117522492990,681716331966288432,349911543150084389,681751119972095856,349911543150526853,3644915767497264,22091015309848126,29305281629311536,43171053115544112,349911913639532355,29305281589991232,115310011014369792,346269394938548739,43170682586780208,678411467595108868,349876473293095301,23293446276321840,43135482312184368,349911911018870787,349911522260785008,158593130310652464,347557750658906115,349911522260729664,346580871598232112,349887391133102590,349911909834213936,349876473335278174,349911658236547632,349911522260785008,349911913639679856,346509636793846320,22842463637279280,349911522300842544,349911913637270064,115272068960186878,158593385753399825,122523902953371651,349876424413205009,158557945366762032,346304710342070787,347557750658910768,3644915727439680,349911544509196798,23293332634194432,349874341278105408,23293701804446256,681726589354824240,123837118847189301,115272438640464432,349911913652010833,349876473295509360,349911913679737417,158593385752957488,347556966445061955,349911544509485616,347556966445062000,346509640611643248,158593385753402256,158593385753399811,115272438600406851,22842833317576707,349911909828905520,678348842895069744,349887383022256437,349887382994534256,678108731733153648,349911913679734864,678143810675765758,351830187856282000,681751119972188016,349873971625525551,681751120012296240,3609426500960559,349911913679319550,349911913656443712,349911551303839294,159981606693006910,678336318770191966,346497116514730373,678336318987614256,43171053115982213,349911909602873859,349911913679737392,22091015310266928,349911551303848510,115310007239620656,22842441938686467,22842833317581360,22842833278362432,43136354760970825,30131482436130627,349912117522911744,678336318770434608,122486334430298512,22842833317581329,22842833317172830,122486334430298160,349911913652020049,349911658236547632,115274521747837488,349911913679294979,678344150425195056,346580867833215279,22842829466744880,115272438640464384,349911913679294979,346504940241799728,22842463637279280,530259308425695792,349876424370737712,22842463637279280,347937386770911792,158558687398384176,349891345733573591,3624347798083392,349873972135291390,349911544509485568,535573822054519344,349911913701855792,346505723000474160,681751120012300848,679851738163132816,22842463637276853,346304965784818176,349911909602869296,346304965784375856,237942329559600,3644915724621406,313873685991984,681751119969600574,349911913679290671,349911913679495230,346304570555086896,349912117483692912,679776593415326256,122486334430300245,43133480765084164,681751120012300823,349911911009140325,347549138906932798,349911543150531120,22090994460159550,678336322847298096,346497116514730373,22090994460578304,678336318770015806,346497116514730373,349911913679737392,678336322847298096,346572257487796517,43133480742081072,43171053115986449,346497112655055363,22091015309824560,349911913679737392,349876342833467952,22091015309824560,348000007394087472,122499384300458544,349876342875935249,3625000096978752,349911658236701278,22842441938267710,349911658236701278,3644913531308592,3644915767497264,346304965784583742,115310011014369840,349911913639532369,122499384300458544,349887391148270417,1289972622016320,22091385839473200,43133480742081072,43171053115986435,3644521718003715,681751119972095856,347549139124403813,678336318770434608,158555813379491429,123837374375318038,160357721811085822,160357507561493040,347556967900231728,678144169885616688,348012532933836885,160357721811377040,3644915767497264,349911913679504446,349891345705844592,115310011014369840,115285480329166673,346285180553974289,349874085778149936,349891345733571120,158593383091648560,22090994460578308,349911913637270064,347549138867902320,681751119989053296,347937388616007269,4119777840]
set_option maxHeartbeats 0 in
theorem chk1_0_2_chk : chkJobsTN 14909496 2195488 ones1_0_2 12714008 R1_0_2 false EJ1_0_2 (decR (unp9 TR_chk1_0_2)) = true := by decide +kernel
theorem chk1_0_2 : EJ1_0_2.all (sJ 14909496 2195488 ones1_0_2 12714008 R1_0_2) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N1_len chk1_0_2_chk

theorem rfe1_0_2 : RF mm TT [(14909496, 6, 6)] base.toFinset :=
  imp1_entry_lit R1_0_2 14909496 6 6 0 2195488 12714008 ones1_0_2 R1_0_2 bz1_0_2
    (fun _ he => by simp [R1_0_2] at he) (by decide +kernel) imp0_0_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk1_0_2

def ones1_0_3 : List ℕ := [7, 18, 21, 24, 25]
def R1_0_3 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz1_0_3 : List ℕ := [704, 2883584, 184549376, 17039424, 34078848, 136315392, 0, 187433664]
def EJ1_0_3 := exN 187433664 52691072 ones1_0_3 134742592 R1_0_3 0
  ((jobs0N1 ones1_0_3 134742592 187433664 R1_0_3 bz1_0_3 6).filter
    fun j => !(skipJ 187433664 52691072 ones1_0_3 134742592 R1_0_3 j))
def TR_chk1_0_3 : List ℕ := [678144172091479872,44709954930765621,679551162936906288,44709954930524743,349911740453294640,44709609966654000,158570469533864496,349911519811614739,43883362704167472,678144168514275888,681751120012298809,57598844695659079,65524658660351814,349878846070116912,136914125972447088,136914126009979411,349911740453736979,348315460370975280,349911740453737008,349911910086359088,349911593176681246,679548814663537152,349878707414288952,681751117528386096,349874102339962674,187411396538847792,3644676801630739,346737423156171312,136951353929617968,349878707414290963,349874341305441022,65525050074124848,678143826219225648,349911910091669305,681751117529270832,3611848157872728,349911913679375422,349878797147365150,180235070639884848,138715639474899462,346737423156171312,158593385753399808,138715639474899475,346732722532299838,349911913679737344,678111055585037374,45160823417390901,681728203792765488,347711952527475288,158555813379494400,349874337717766675,158555809791429168,346737423156171283,346737423156171264,137663616593613360,349911569225081182,57598844695220784,180202005513294355,678571928865133062,349911913679733330,349911522300844944,465725103819312,349911913679467294,349878797104898398,44709954930259006,138716034441859632,346737419079038014,180212189475820080,678576629488734726,349911675308409432,349911910076631600,678110965894039294,678144169634348857,349911522300398137,57598844695272190,678144168514275849,349911913637266279,346737423121293168,349911569225470512,139016222054208048,349911567781190398,3644594330522160,57565638472684080,349911913679737350,57567986746053168,180212189475820041,678563322606309894,349911674713866823,681751120012296240,45160823417389656,679548810560744304,349911913679734578,138490208819532336,45160478962856734,349911913679737392,45160478963126832,136914126009979440,681751119974925139,679548810586669656,349911910091669298,681751116424235568,349911910091668056,681751120012300848,681751116424231512,196426806892445490,136951698383884848,66576685129832262,681751116418927152,44709954930524754,3644570803622448,681751120012031038,681751116676381266,679551158860038738,679551158860039989,351790529039088210,349911568715862576,138715643062964784,136951698383884848,349911913642306374,136918581851902512,349881169847555910,349911909565442880,349911913636880158,349911913642306416,681750799763968560,44709954930524754,349911568715472670,349895292094960176,65524704175968816,57598844695658544,187432347327975942,65524704175526427,3644569869341232,196727433853457854,346724116273746480,349911913679737392,43883362704609840,65524728636758782,57567986703585840,136951698383884809,349911913642306374,136951695035578416,136920840391807494,349911568715862534,349911568715420208,158555468415619632,349911568715862537,57565638437934960,678144172117381638,158593385753397816,136951698365088585,180218443384410630,45160584451527195,349911569225470512,349911913679737392,346304963295590448,678574281215365680,158593385753395797,180218443392128841,3644915767497243,349874341262974750,136951378135994928,136914125972548422,349911909565442886,136914126009979440,681751120012300806,138490206320574247,349911522300842496,138490596595321392,678143998976315952,137664007972504152,678143932217676336,3644917975795495,681751120011910942,681751329522630453,678571928865131065,158570469491394357,187448964835885075,158560269178950163,349911913653835603,349911913679541310,349932026416402992,349911913679739792,349911740538401566,138716034441859632,138715795730969662,346282025078172480,3644524388602416,349911913679295024,349911522300842496,158555573479398142,349874341305827347,136913780111823408,138490600198422547,187448968912753152,678144172117381659,681751120012298809,3607103493440071,349931479021374000,196727539852104240,678144172117110526,678144174325679911,57598844695661113,57598844676876102,187432347327975942,139016267534504475,349911675308855856,349911913679737392,43883016806453808,678143998976120254,346304965784371783,349878707414290992,349888883265557040,681717913789321801,349911910076627527,349911913642204992,349911913660941120,346304792558547742,349888972999021104,3628286052664128,349911740453466910,196652243624833822,349911740453466910,349911911190514224,349911913679737392,681751117523073072,3644913963056946,679548814663537200,348315461055758130,137663662073909808,137664007972508208,346305169627721470,681750880112153136,680154665115895591,349888883308021543,349888883265557065,678121141745668656,137664007930038841,136920840434274864,136914125984050003,349911909576944467,347709604254105648,395498230320]
set_option maxHeartbeats 0 in
theorem chk1_0_3_chk : chkJobsTN 187433664 52691072 ones1_0_3 134742592 R1_0_3 false EJ1_0_3 (decR (unp9 TR_chk1_0_3)) = true := by decide +kernel
theorem chk1_0_3 : EJ1_0_3.all (sJ 187433664 52691072 ones1_0_3 134742592 R1_0_3) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N1_len chk1_0_3_chk

theorem rfe1_0_3 : RF mm TT [(187433664, 7, 6)] base.toFinset :=
  imp1_entry_lit R1_0_3 187433664 7 6 0 52691072 134742592 ones1_0_3 R1_0_3 bz1_0_3
    (fun _ he => by simp [R1_0_3] at he) (by decide +kernel) imp0_0_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk1_0_3

def ones1_0_4 : List ℕ := [5, 13, 14, 32]
def R1_0_4 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz1_0_4 : List ℕ := [38, 155648, 40802189312, 2147491842, 4294983684, 34359869472, 0, 40802344998]
def EJ1_0_4 := exN 40802344998 4294991904 ones1_0_4 36507353094 R1_0_4 0
  ((jobs0N1 ones1_0_4 36507353094 40802344998 R1_0_4 bz1_0_4 6).filter
    fun j => !(skipJ 40802344998 4294991904 ones1_0_4 36507353094 R1_0_4 j))
def TR_chk1_0_4 : List ℕ := [349911913637762880,349911913637762928,678143793434011198,7663594259792069,3644528930837040,108058542850337182,348622303913759249,237921700630417968,348622303913759263,349912124558751792,346353085058959920,123761974014890544,349911909575128896,237946239441621504,3644775835881985,100844647060498750,346353871839220241,43146506151055920,349911913679294977,226108984766516638,15478648032121392,100882219434265918,347555400941795153,346346827019108400,7663202838927216,43133480742081072,349887366672339473,349911909759011376,681751120012296240,349911537290036846,162014557086576,346353871839220272,8264360862961054,349875633501688368,16906006820625264,681751116091574832,349875780268770926,678108038706129310,43171053115981925,346421971766923777,43133916753700414,349931095787377153,43171053115986480,7663198851353090,349874777360355888,7663590315182640,7663202880901680,349911518356228656,349911913637762928,349911913637762928,349874777318381424,349911909560899392,346346827018684990,678144172117381680,108096111194978405,681751119969833474,108058538906007749,16906006861632017,43171053115549246,347556183685355329,349911913679732784,681751119970575216,108058158307198574,349911913652001617,347556185141557296,678207167811998256,349911915803099264,349874341305831984,100959561534000,237946239441332638,100963567194625,347556187803904414,349912117522477150,349911909674076720,346367957473774128,349911518279252016,8339896949087088,3644915767497264,681750735468441694,679395394136753774,678207167811995246,349911657981739136,349874337385105968,681726573047370288,123686829181698272,349874337369176112,8264752242283056,347555400928533360,349911537290039856,346443106199500656,349887366672339504,349874337300171312,349911909674076720,16906021850829360,100845148302660144,349874341305831938,349911909602873904,678107883744589680,681751120012297837,681750742093332704,346429016587028077,678282308482945584,3620368802562272,123686829182145072,349911909759006768,349875780241038144,237910106030653488,349911912205301762,15553406622749232,349911522259835712,8264752242283008,100882219393686384,537472818057908737,100882219393686384,349911527522112001,349898325281395248,14877103212974640,3644528930837040,678144030571847998,681751116067682405,678186029274808421,3644911822878821,43171053115986480,349911913679737345,681751120012300848,678261174069934181,346267894652780741,3644915725029936,43133480741644606,8264752200382274,8264360863388208,8264752242513456,8264752201276224,43134772937937456,3644915725522753,3644915767060030,681751120012142686,681751330891315309,680461506169457600,237921700587948992,237946235364753410,3644915767497217,351790532397889630,8264752242283056,349911913679300926,8264366085100080,100844539743959134,349911909560973121,3644524388160048,349874341305831984,8264752241840688,346267894652348734,349911913637270064,346294663338010942,349873955148649008,349898480244675120,15553401401037360,346353089080988160,8264752242283081,349911773747963998,351865673100343344,349911911016216624,349874842549164912,349911522259835760,347555402382882864,100844647060787760,681751120012300817,349874337284241518,349911913679737392,8264374323334558,8264360862951742,349911909560973168,349874337283356720,15553792779932208,108058542850198942,349911913638730562,678144172139500080,108058542850621646,3644915726490434,349911913679613502,3620303544932208,347549142983796286,349911909650188848,7663594259506750,349911526842634800,346421967737375280,7663594259796480,7663207422693936,346421967737370672,349911909650188848,349911913679737392,678186029322127920,3644911822878917,349911534996376126,7663207423136304,43133480742081072,3644528930836994,681750733175212606,3644915767492709,346346827018823230,7663207423136304,349911913679300158,349911913664553792,349911658066831774,226108984766785630,679395390059735134,348622303913756270,679395392679131184,349911915803102528,349911913679579230,349911806362587696,237921692476690992,349911913679737375,108071576385592176,237908667039980369,123687084879691811,237946239441621504,347556183727329823,3644915725771632,349874341305394750,678107035798000176,349898480244672101,680461507575728688,3644915767495616,681751120012176958,681751117348781677,680740950700376165,100857672427293989,349874777360355857,100857672428755776,224681625937433105,349911913637270064,349901391082738224,349911913679295024,346346824355596848,681751120012300848,679394608715447917,347555400969537133,349911913636981054,349911913637762928,349911909650184240,123085531573701168,346421971724456448,7663337882767920,3644915767207486,349911657302271550,48]
set_option maxHeartbeats 0 in
theorem chk1_0_4_chk : chkJobsTN 40802344998 4294991904 ones1_0_4 36507353094 R1_0_4 false EJ1_0_4 (decR (unp9 TR_chk1_0_4)) = true := by decide +kernel
theorem chk1_0_4 : EJ1_0_4.all (sJ 40802344998 4294991904 ones1_0_4 36507353094 R1_0_4) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N1_len chk1_0_4_chk

theorem rfe1_0_4 : RF mm TT [(40802344998, 6, 6)] base.toFinset :=
  imp1_entry_lit R1_0_4 40802344998 6 6 0 4294991904 36507353094 ones1_0_4 R1_0_4 bz1_0_4
    (fun _ he => by simp [R1_0_4] at he) (by decide +kernel) imp0_0_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk1_0_4

def ones1_0_5 : List ℕ := [5, 12, 14, 32]
def R1_0_5 : List (ℕ × ℕ × ℕ) := ([] : List (ℕ × ℕ × ℕ))
def bz1_0_5 : List ℕ := [37, 151552, 39728447488, 1073745921, 4294983684, 34359869472, 0, 39728599077]
def EJ1_0_5 := exN 39728599077 4294987808 ones1_0_5 35433611269 R1_0_5 0
  ((jobs0N1 ones1_0_5 35433611269 39728599077 R1_0_5 bz1_0_5 6).filter
    fun j => !(skipJ 39728599077 4294987808 ones1_0_5 35433611269 R1_0_5 j))
def TR_chk1_0_5 : List ℕ := [349911913636878144,349911913636878192,678143793434001982,449698469953733,3644520777110064,108058542850337182,348547159165948433,237921700630417968,348547159165948446,349912124558751792,346277157467540016,123761974014890544,349911909575119680,237946239441621504,3644767682155008,93630751270660318,346278727091409425,43146497997328944,349911913679294976,218895088976678302,15403503284310576,93668323644427486,347554618183996241,346271682271297584,449307048204144,43133480742081072,349887358518612497,349911909759011376,681751120012296240,349911537290036846,162014557086576,346278727091409456,975320325311902,349875633501688368,16906006820625264,681751116091574832,349875780268770926,678108038706129310,43171053115981829,346421971766923776,43133133995901502,349931087633650176,43171053115986480,449302976580098,349873994602566192,449694525344304,449307091063344,349911518356228656,349911913636878192,349911913636878192,349873994559706992,349911909560014656,346271682270874174,678144172117381680,108096111110043653,681751119969833474,108058538906007749,16906006861632017,43171053115540030,347556183684470592,349911913679732784,681751119969690480,108058150153471598,349911913652001617,347556185141557296,678132023064187440,349911915803099168,349874341305831984,25814728788528,237946239441332638,25818819383808,347556187803904414,349912117522467934,349911909589142064,346292812641028656,349911518194317360,1126001159248752,3644915767497264,681750727314705502,679395394136753774,678132023064184430,349911657896804384,349874337385105968,681726564893643312,123611684348952800,349874337369176112,975711704633904,347554618170743664,349911537290039856,346443106199491440,349887358518612528,349874337215236656,349911909589142064,16906021850829360,93630461601305136,349874341305831938,349911909602873904,678107875590853488,681751120012297836,681750742093332704,346429016587028076,678282308482945584,3620360648835296,123611684349399600,349911909759006768,349875780241038144,237910106030653488,349911912119482370,15553398384087600,349911522259835712,975711704633856,93668323603848048,537472809819247104,93668323603848048,349911519283450368,349897534369878576,14877095059247664,3644520777110064,678144022333177054,681751116067682309,678110884526997509,3644911822878725,43171053115986480,349911913679737344,681751120012300848,678261173984999429,346267103741264069,3644915725029936,43133480741635294,975711661839170,975320325739056,975711704864304,975711663627072,43134772937937456,3644915724638016,3644915767050814,681751120012133470,681751330891315212,680386361421646688,237921700587948896,237946235364753410,3644915767497216,351790532397889630,975711704633904,349911913679291614,975317308789296,93630643954120798,349911909560079168,3644524388160048,349874341305831984,975711704191536,346267103740822750,349911913637270064,346294663338001630,349873946909987376,349897697486885424,15553401401037360,346277161575387648,975711704633929,349911765594227806,351865673014523952,349911911015331888,349874051637648240,349911522259835760,347554619624208432,93630751270949424,681751120012300817,349874337199306766,349911913679737392,975333785685406,975320325293278,349911909560079216,349874337197537328,15553792779932208,108058542850198942,349911913638730562,678144172139500080,108058542850621646,3644915726490434,349911913679613502,3620303544932208,347549142983796286,349911909565254192,449698469668414,349911518688907824,346421967652440624,449698469958144,449303479128624,346421967652436016,349911909565254192,349911913679737392,678110884489382448,3644911822878917,349911534996376126,449303479570992,43133480742081072,3644520777110018,681750725021485630,3644915767492613,346271682271012414,449303479570992,349911913679290942,349911913663669056,349911658066831774,218895088976938078,679395390059725918,348547159165945454,679395392594196528,349911915803102528,349911913679570014,349911806362587696,237921684322964016,349911913679737374,108071576385592176,237908667039980369,123611940131880995,237946239441621504,347556183727329822,3644915724886896,349874341305385534,678106253040210480,349897697486882405,680386362827917872,3644915767495520,681751120012176958,681751117347896940,680740950700376069,93643768483728677,349873994602566161,93643768485190464,217392585399783953,349911913637270064,349901391082738224,349911913679295024,346271679606901296,681751120012300848,679393825956773484,347554618211747436,349911913636980958,349911913636878192,349911909565249584,123085531573701168,346421971724456448,449442092929584,3644915767207486,349911657302262334,48]
set_option maxHeartbeats 0 in
theorem chk1_0_5_chk : chkJobsTN 39728599077 4294987808 ones1_0_5 35433611269 R1_0_5 false EJ1_0_5 (decR (unp9 TR_chk1_0_5)) = true := by decide +kernel
theorem chk1_0_5 : EJ1_0_5.all (sJ 39728599077 4294987808 ones1_0_5 35433611269 R1_0_5) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N1_len chk1_0_5_chk

theorem rfe1_0_5 : RF mm TT [(39728599077, 6, 6)] base.toFinset :=
  imp1_entry_lit R1_0_5 39728599077 6 6 0 4294987808 35433611269 ones1_0_5 R1_0_5 bz1_0_5
    (fun _ he => by simp [R1_0_5] at he) (by decide +kernel) imp0_0_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) chk1_0_5

def mm_lit : ℕ := 68719476735
def zers_lit_r : ℕ := 63767710303
def ones_lit_r : List ℕ := [5, 7, 8, 10, 12, 13, 14, 15, 16, 18, 21, 24, 25, 26, 29, 32]
def RR_lit_r : List (ℕ × ℕ × ℕ) := [(872418612, 7, 6), (187433664, 7, 6), (40802344998, 6, 6), (14909496, 6, 6), (30072112896, 6, 6), (39728599077, 6, 6)]
def base_lit_r : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040, 0, 68719476735]
def J0L : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_r zers_lit_r mm_lit RR_lit_r base_lit_r (12)).filter
    fun j => !(skipJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r j)
theorem rf_root : RF mm TT RR_lit_r base.toFinset := (rf_append rfe1_0_0 (rf_append rfe1_0_3 (rf_append rfe1_0_4 (rf_append rfe1_0_2 (rf_append rfe1_0_1 rfe1_0_5)))))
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

end PEqualNP.Outside.L_meta_130778

theorem PEqualNP.Outside.L_meta_130778 :
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4951766432 (6 * i.val + j.val)) C →
  12 ≤ C.size) := by
  intro C hM _ hN hR
  by_contra hs
  exact PEqualNP.Outside.L_meta_130778.lowR C.size (by omega) (PEqualNP.Outside.L_meta_130778.bridge C hM hN hR)
