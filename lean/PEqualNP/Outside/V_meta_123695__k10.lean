import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123695__k10

namespace Sup

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.and, [11, 14]⟩, ⟨GateOp.and, [12, 16]⟩, ⟨GateOp.or, [17, 18]⟩], 19⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

def fullM : ℕ := 2 ^ 25 - 1

def evalOpN (m : ℕ) : GateOp → List ℕ → ℕ
  | GateOp.and, l => l.foldr (· &&& ·) m
  | GateOp.or, l => l.foldr (· ||| ·) 0
  | GateOp.not, l => m ^^^ l.headD 0
  | _, _ => 0

def evW (m : ℕ) (gs : List Gate) (w : List ℕ) : List ℕ :=
  gs.foldl (fun ws g => ws ++ [evalOpN m g.op (g.inputs.map fun i => ws.getD i 0)]) w

def initW : List ℕ :=
  (List.range 5).map (fun r => (List.range 5).foldl (fun acc c => acc ||| (1 <<< (5 * r + c))) 0) ++
  (List.range 5).map (fun c => (List.range 5).foldl (fun acc r => acc ||| (1 <<< (5 * r + c))) 0)

def outM : ℕ := (evW fullM C0.gates initW).getD C0.output 0

theorem testBit_evalOpN {m p : ℕ} (hm : m.testBit p = true) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (l : List ℕ) :
    (evalOpN m op l).testBit p = op.eval (l.map fun x => x.testBit p) := by
  rcases hop with rfl | rfl | rfl
  · induction l with
    | nil => simpa [evalOpN, GateOp.eval] using hm
    | cons x xs ih => simp only [evalOpN, List.foldr_cons, Nat.testBit_and, GateOp.eval, List.map_cons, List.all_cons, id_eq] at ih ⊢; rw [ih]
  · induction l with
    | nil => simp [evalOpN, GateOp.eval]
    | cons x xs ih => simp only [evalOpN, List.foldr_cons, Nat.testBit_or, GateOp.eval, List.map_cons, List.any_cons, id_eq] at ih ⊢; rw [ih]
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

theorem h_ops : ∀ g ∈ C0.gates, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := by
  simp [C0]

set_option maxHeartbeats 0 in
theorem h_init : ∀ (u : Fin 5) (v : Fin 5), initW.map (fun x => x.testBit (5 * u.val + v.val)) = PEqualNP.Represents.oneEach u v := by
  decide +kernel

theorem eval_eq_outM (u : Fin 5) (v : Fin 5) : C0.eval (PEqualNP.Represents.oneEach u v) = outM.testBit (5 * u.val + v.val) := by
  have hp : 5 * u.val + v.val < 25 := by have := u.isLt; have := v.isLt; omega
  have hm : fullM.testBit (5 * u.val + v.val) = true := by simp only [fullM, Nat.testBit_two_pow_sub_one, decide_eq_true hp]
  have h1 := evW_map hm C0.gates initW h_ops
  have h2 := congrArg (fun l => l.getD C0.output false) h1
  rw [h_init u v, getD_map_tb] at h2
  simpa [Circuit.eval, Circuit.wires, outM] using h2.symm

end Sup

set_option maxHeartbeats 0 in
theorem sup_main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10789095 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.V_meta_123695__k10.Sup.C0, PEqualNP.Outside.V_meta_123695__k10.Sup.m0, PEqualNP.Outside.V_meta_123695__k10.Sup.r0, by decide, ?_⟩
  intro u v
  rw [PEqualNP.Outside.V_meta_123695__k10.Sup.eval_eq_outM u v]
  refine congrArg (fun x : ℕ => Nat.testBit x _) (by decide +kernel)

namespace Inf

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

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

def Rch (m T : ℕ) (u : Bool) : ℕ → Set ℕ → Prop
  | 0, S => T ∈ S
  | q + 1, S => T ∈ S ∨ (u = true ∧ ∃ a ∈ S, Rch m T u q (insert (a ^^^ m) S)) ∨
      (∃ d a b, a ∈ S ∧ b ∈ S ∧ Rch m T u q (insert (bop d a b) S))

theorem Rch.fin {m T q : ℕ} {u : Bool} {S : Set ℕ} (h : T ∈ S) : Rch m T u q S := by
  cases q with
  | zero => unfold Rch; exact h
  | succ q => unfold Rch; exact Or.inl h

theorem Rch.neg {m T q : ℕ} {u : Bool} {S : Set ℕ} (hu : u = true) (a : ℕ) (ha : a ∈ S)
    (h : Rch m T u q (insert (a ^^^ m) S)) : Rch m T u (q + 1) S := by
  unfold Rch; exact Or.inr (Or.inl ⟨hu, a, ha, h⟩)

theorem Rch.two {m T q : ℕ} {u : Bool} {S : Set ℕ} (d : Bool) (a b : ℕ) (ha : a ∈ S) (hb : b ∈ S)
    (h : Rch m T u q (insert (bop d a b) S)) : Rch m T u (q + 1) S := by
  unfold Rch; exact Or.inr (Or.inr ⟨d, a, b, ha, hb, h⟩)

theorem Rch.rec' {m T : ℕ} {u : Bool} {M : ℕ → Set ℕ → Prop}
    (h0 : ∀ q S, T ∈ S → M q S)
    (h1 : ∀ q S a, u = true → a ∈ S → Rch m T u q (insert (a ^^^ m) S) → M q (insert (a ^^^ m) S) →
      M (q + 1) S)
    (h2 : ∀ q S d a b, a ∈ S → b ∈ S → Rch m T u q (insert (bop d a b) S) →
      M q (insert (bop d a b) S) → M (q + 1) S) :
    ∀ q S, Rch m T u q S → M q S := by
  intro q
  induction q with
  | zero => intro S h; unfold Rch at h; exact h0 0 S h
  | succ q ih =>
    intro S h
    unfold Rch at h
    rcases h with h | ⟨hu, a, ha, h⟩ | ⟨d, a, b, ha, hb, h⟩
    · exact h0 _ S h
    · exact h1 q S a hu ha h (ih _ h)
    · exact h2 q S d a b ha hb h (ih _ h)

theorem Rch.mono {m T q : ℕ} {u : Bool} {S : Set ℕ} (h : Rch m T u q S) :
    ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Rch m T u q' S' := by
  refine Rch.rec' (M := fun q S => ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Rch m T u q' S')
    ?_ ?_ ?_ q S h
  · intro q S hT q' S' _ hS; exact .fin (hS hT)
  · intro q S a hu ha _ ih q' S' hq hS
    cases q' with
    | zero => omega
    | succ r => exact .neg hu a (hS ha) (ih (by omega) (Set.insert_subset_insert hS))
  · intro q S d a b ha hb _ ih q' S' hq hS
    cases q' with
    | zero => omega
    | succ r => exact .two d a b (hS ha) (hS hb) (ih (by omega) (Set.insert_subset_insert hS))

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

theorem Fr.rch {m T k t : ℕ} {u : Bool} {S : Finset ℕ} (h : Fr m T k t S) (hu : t = 0 ∨ u = true) :
    Rch m T u k (S : Set ℕ) := by
  refine Fr.rec' (M := fun k t S => (t = 0 ∨ u = true) → Rch m T u k (S : Set ℕ)) ?_ ?_ ?_ k t S h hu
  · intro _; exact .fin (by simp)
  · intro k t U a _ ih hu
    have hu' : u = true := hu.resolve_left (Nat.succ_ne_zero t)
    refine .neg hu' a (by simp) ((ih (Or.inr hu')).mono le_rfl ?_)
    intro x hx
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx ⊢
    tauto
  · intro k t U d a b _ _ ih hu
    refine .two d a b (by simp) (by simp) ((ih hu).mono le_rfl ?_)
    intro x hx
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx ⊢
    tauto

theorem Rch.fr {m T q : ℕ} {u : Bool} {S : Set ℕ} (h : Rch m T u q S) :
    ∃ k ≤ q, ∃ t, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Fr m T k t S0 ∧ (t = 0 ∨ u = true) := by
  refine Rch.rec' (M := fun q S => ∃ k ≤ q, ∃ t, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Fr m T k t S0 ∧
    (t = 0 ∨ u = true)) ?_ ?_ ?_ q S h
  · intro q S h
    exact ⟨0, Nat.zero_le _, 0, {T}, by simpa using h, .last, Or.inl rfl⟩
  · intro q S a hu ha _ ih
    obtain ⟨k, hk, t, S1, hS1, hF, _⟩ := ih
    by_cases hv : a ^^^ m ∈ S1
    · refine ⟨k + 1, by omega, t + 1, insert a (S1.erase (a ^^^ m)), ?_,
        .neg a (by rwa [Finset.insert_erase hv]), Or.inr hu⟩
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff,
        Finset.mem_coe, Set.mem_singleton_iff] at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · have h3 := hS1 h1
        simp only [Set.mem_insert_iff] at h3
        tauto
    · refine ⟨k, by omega, t, S1, ?_, hF, Or.inr hu⟩
      intro x hx
      have h3 := hS1 hx
      simp only [Set.mem_insert_iff] at h3
      rcases h3 with rfl | h3
      · exact absurd hx hv
      · exact h3
  · intro q S d a b ha hb _ ih
    obtain ⟨k, hk, t, S1, hS1, hF, htu⟩ := ih
    by_cases hv : bop d a b ∈ S1
    · by_cases hab : a = b
      · subst hab
        refine ⟨k, by omega, t, S1, ?_, hF, htu⟩
        intro x hx
        have h3 := hS1 hx
        rw [bop_self] at h3
        simp only [Set.mem_insert_iff] at h3
        rcases h3 with rfl | h3
        · exact ha
        · exact h3
      · refine ⟨k + 1, by omega, t, insert a (insert b (S1.erase (bop d a b))), ?_,
          .two d a b hab (by rwa [Finset.insert_erase hv]), htu⟩
        intro x hx
        simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff,
          Finset.mem_coe, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | ⟨h1, h2⟩
        · exact ha
        · exact hb
        · have h3 := hS1 h1
          simp only [Set.mem_insert_iff] at h3
          tauto
    · refine ⟨k, by omega, t, S1, ?_, hF, htu⟩
      intro x hx
      have h3 := hS1 hx
      simp only [Set.mem_insert_iff] at h3
      rcases h3 with rfl | h3
      · exact absurd hx hv
      · exact h3

def Cl (m : ℕ) (S : Finset ℕ) : Set ℕ := {x | x ∈ S ∨ x = 0 ∨ x = m}

theorem mem_Cl {m x : ℕ} {S : Finset ℕ} : x ∈ Cl m S ↔ x ∈ S ∨ x = 0 ∨ x = m := Iff.rfl

theorem fresh_neg {m T k t a : ℕ} {u : Bool} {U : Finset ℕ} (hu : u = true)
    (hm : ∀ q < k + 1, ¬ Rch m T u q (Cl m (insert a U))) (hF : Fr m T k t (insert (a ^^^ m) U)) :
    a ^^^ m ∉ Cl m (insert a U) ∧ ∀ q < k, ¬ Rch m T u q (Cl m (insert (a ^^^ m) U)) := by
  constructor
  · intro hv
    refine hm k (by omega) ((hF.rch (Or.inr hu)).mono le_rfl ?_)
    intro x hx
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
    rcases hx with rfl | hx
    · exact hv
    · exact Or.inl (Finset.mem_insert_of_mem hx)
  · intro q hq hr
    refine hm (q + 1) (by omega) (.neg hu a (Or.inl (Finset.mem_insert_self a U)) (hr.mono le_rfl ?_))
    intro x hx
    simp only [mem_Cl, Finset.mem_insert] at hx
    simp only [Set.mem_insert_iff, mem_Cl, Finset.mem_insert]
    tauto

theorem fresh_two {m T k t a b : ℕ} {u : Bool} {d : Bool} {U : Finset ℕ} (htu : t = 0 ∨ u = true)
    (hm : ∀ q < k + 1, ¬ Rch m T u q (Cl m (insert a (insert b U))))
    (hF : Fr m T k t (insert (bop d a b) U)) :
    bop d a b ∉ Cl m (insert a (insert b U)) ∧ ∀ q < k, ¬ Rch m T u q (Cl m (insert (bop d a b) U)) := by
  constructor
  · intro hv
    refine hm k (by omega) ((hF.rch htu).mono le_rfl ?_)
    intro x hx
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
    rcases hx with rfl | hx
    · exact hv
    · exact Or.inl (by simp [hx])
  · intro q hq hr
    refine hm (q + 1) (by omega) (.two d a b (Or.inl (by simp)) (Or.inl (by simp)) (hr.mono le_rfl ?_))
    intro x hx
    simp only [mem_Cl, Finset.mem_insert] at hx
    simp only [Set.mem_insert_iff, mem_Cl, Finset.mem_insert]
    tauto

theorem fr_size {m T : ℕ} {u : Bool} : ∀ {k t : ℕ} {S : Finset ℕ}, (t = 0 ∨ u = true) → Fr m T k t S →
    (∀ q < k, ¬ Rch m T u q (Cl m S)) → S.card + t ≤ k + 1 := by
  intro k t S htu h
  refine Fr.rec' (M := fun k t S => (t = 0 ∨ u = true) → (∀ q < k, ¬ Rch m T u q (Cl m S)) →
    S.card + t ≤ k + 1) ?_ ?_ ?_ k t S h htu
  · intro _ _; simp
  · intro k t U a hF ih htu hm
    have hu : u = true := htu.resolve_left (Nat.succ_ne_zero t)
    obtain ⟨hv, hm'⟩ := fresh_neg hu hm hF
    have h1 := ih (Or.inr hu) hm'
    have hvU : a ^^^ m ∉ U := fun h => hv (Or.inl (Finset.mem_insert_of_mem h))
    rw [Finset.card_insert_of_notMem hvU] at h1
    have h2 := Finset.card_insert_le a U
    omega
  · intro k t U d a b _ hF ih htu hm
    obtain ⟨hv, hm'⟩ := fresh_two htu hm hF
    have h1 := ih htu hm'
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
      ∃ w ∈ S, w.testBit p = true ∧ w.testBit q = false := by
  intro k S h
  refine Fr.rec' (M := fun k t S => t = 0 → ∀ p ∈ ones, ∀ q, zers.testBit q = true →
      ∃ w ∈ S, w.testBit p = true ∧ w.testBit q = false) ?_ ?_ ?_ k 0 S h rfl
  · intro _ p hp q hq
    exact ⟨T, Finset.mem_singleton_self T, hT1 p hp, hT0 q hq⟩
  · intro _ t _ _ _ _ ht
    exact absurd ht (Nat.succ_ne_zero t)
  · intro k t U d a b _ _ ih ht p hp q hq
    obtain ⟨w, hw, hwp, hwq⟩ := ih ht p hp q hq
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

def accSep (p : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | (w, wn) :: l, acc => if acc = 0 then 0 else accSep p l (acc &&& (if w.testBit p then w else wn))

def accSepF (bp m : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | w :: l, acc =>
    if Nat.beq acc 0 then 0
    else accSepF bp m l (acc &&& (if Nat.beq (w &&& bp) 0 then w ^^^ m else w))

theorem and_one_shl_beq_zero (x p : ℕ) : Nat.beq (x &&& (2 ^ p)) 0 = !(x.testBit p) := by
  by_cases hxp : x.testBit p = true
  · rw [hxp]; simp only [Bool.not_true]
    rw [nat_beq_false]
    intro h
    have hb := congrArg (fun t => t.testBit p) h
    simp only [Nat.testBit_and, Nat.testBit_two_pow, beq_self_eq_true, hxp, Bool.and_true,
      Nat.zero_testBit] at hb
    exact Bool.false_ne_true hb.symm
  · have hxpf : x.testBit p = false := Bool.eq_false_iff.2 hxp
    rw [hxpf]; simp only [Bool.not_false]
    rw [Nat.beq_eq]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : p = i
    · subst hi; simp [hxpf]
    · simp [hi]

theorem accSepF_eq (p m : ℕ) : ∀ (l : List ℕ) (acc : ℕ),
    accSepF (2 ^ p) m l acc = accSep p (l.map fun w => (w, w ^^^ m)) acc
  | [], acc => by simp [accSepF, accSep]
  | w :: l, acc => by
    simp only [List.map_cons, accSepF, accSep]
    by_cases h0 : acc = 0
    · simp [Nat.beq_eq, h0]
    · have h0b : Nat.beq acc 0 = false := nat_beq_false.2 h0
      simp only [h0b, Bool.false_eq_true, ite_false, h0]
      rw [and_one_shl_beq_zero w p]
      cases hw : w.testBit p <;> simp [accSepF_eq p m l]

def sepS (ones : List ℕ) (zers m : ℕ) (l : List ℕ) : Bool :=
  ones.all fun p => Nat.beq (accSepF (2 ^ p) m l zers) 0

theorem accSep_zero {p q : ℕ} : ∀ (l : List (ℕ × ℕ)) (acc : ℕ), acc.testBit q = false →
    (accSep p l acc).testBit q = false
  | [], acc, h => h
  | (w, wn) :: l, acc, h => by
    simp only [accSep]
    split_ifs with h0 hp
    · simp
    · exact accSep_zero l _ (by simp [Nat.testBit_and, h])
    · exact accSep_zero l _ (by simp [Nat.testBit_and, h])

theorem accSep_false {p q m : ℕ} (hmq : m.testBit q = true) : ∀ (l : List ℕ) (acc : ℕ),
    (∃ w ∈ l, w.testBit p ≠ w.testBit q) →
    (accSep p (l.map fun w => (w, w ^^^ m)) acc).testBit q = false
  | [], _, ⟨_, h, _⟩ => by simp at h
  | w :: l, acc, ⟨u, hu, hne⟩ => by
    by_cases h0 : acc = 0
    · simp [accSep, h0]
    · simp only [List.map_cons, accSep, h0, ite_false]
      rcases List.mem_cons.1 hu with h | hu
      · rw [h] at hne
        by_cases hp : w.testBit p = true
        · have hq : w.testBit q = false := by cases hq' : w.testBit q <;> simp_all
          simp only [hp, ite_true]
          exact accSep_zero (l.map fun w => (w, w ^^^ m)) _ (by simp [Nat.testBit_and, hq])
        · have hnp : w.testBit p = false := Bool.eq_false_iff.2 hp
          have hq : w.testBit q = true := by cases hq' : w.testBit q <;> simp_all
          simp only [hnp, Bool.false_eq_true, ite_false]
          exact accSep_zero (l.map fun w => (w, w ^^^ m)) _ (by simp [Nat.testBit_and, Nat.testBit_xor, hq, hmq])
      · exact accSep_false hmq l _ ⟨u, hu, hne⟩

theorem sepS_ok {ones : List ℕ} {zers m : ℕ} {l : List ℕ}
    (hm0 : ∀ q, zers.testBit q = true → m.testBit q = true)
    (h : ∀ p ∈ ones, ∀ q, zers.testBit q = true → ∃ w ∈ l, w.testBit p ≠ w.testBit q) :
    sepS ones zers m l = true := by
  rw [sepS, List.all_eq_true]
  intro p hp
  rw [Nat.beq_eq, accSepF_eq]
  apply Nat.eq_of_testBit_eq
  intro q
  simp only [Nat.zero_testBit]
  by_cases hq : zers.testBit q = true
  · exact accSep_false (hm0 q hq) l zers (h p hp q hq)
  · simp only [Bool.not_eq_true] at hq
    exact accSep_zero (l.map fun w => (w, w ^^^ m)) zers hq

theorem fr_sepS {m T zers : ℕ} {ones : List ℕ}
    (hT1 : ∀ p ∈ ones, T.testBit p = true)
    (hT0 : ∀ q, zers.testBit q = true → T.testBit q = false)
    (hm1 : ∀ p ∈ ones, m.testBit p = true)
    (hm0 : ∀ q, zers.testBit q = true → m.testBit q = true) :
    ∀ {k t : ℕ} {S : Finset ℕ}, Fr m T k t S → ∀ p ∈ ones, ∀ q, zers.testBit q = true →
      ∃ w ∈ S, w.testBit p ≠ w.testBit q := by
  intro k t S h
  refine Fr.rec' (M := fun k t S => ∀ p ∈ ones, ∀ q, zers.testBit q = true →
      ∃ w ∈ S, w.testBit p ≠ w.testBit q) ?_ ?_ ?_ k t S h
  · intro p hp q hq
    exact ⟨T, Finset.mem_singleton_self T, by simp [hT1 p hp, hT0 q hq]⟩
  · intro k t U a _ ih p hp q hq
    obtain ⟨w, hw, hne⟩ := ih p hp q hq
    rcases Finset.mem_insert.1 hw with rfl | hw
    · refine ⟨a, by simp, ?_⟩
      simp only [Nat.testBit_xor, hm1 p hp, hm0 q hq] at hne
      cases ha : a.testBit p <;> cases hq' : a.testBit q <;> simp_all
    · exact ⟨w, by simp [hw], hne⟩
  · intro k t U d a b _ _ ih p hp q hq
    obtain ⟨w, hw, hne⟩ := ih p hp q hq
    rcases Finset.mem_insert.1 hw with rfl | hw
    · by_cases ha : a.testBit p ≠ a.testBit q
      · exact ⟨a, by simp, ha⟩
      · refine ⟨b, by simp, ?_⟩
        cases d <;> simp only [bop_bit, Bool.false_eq_true, ite_false, ite_true] at hne <;>
          cases ha1 : a.testBit p <;> cases hq1 : a.testBit q <;> cases hb1 : b.testBit p <;>
          cases hq2 : b.testBit q <;> simp_all
    · exact ⟨w, by simp [hw], hne⟩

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
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))

theorem proj {m T z : ℕ} {u : Bool} (hz : z &&& m = z) (hT0 : T &&& z ≠ 0) (hT1 : T &&& z ≠ z) :
    ∀ {k t : ℕ} {S : Finset ℕ}, (t = 0 ∨ u = true) → Fr m T k t S → (∀ q < k, ¬ Rch m T u q (Cl m S)) →
      ∃ q, q + (S.filter fun w => cstz z w = true).card ≤ k ∧ Rch z (T &&& z) u q (Cl z (Im z S)) := by
  intro k t S htu h hmin
  refine Fr.rec' (M := fun k t S => (t = 0 ∨ u = true) → (∀ q < k, ¬ Rch m T u q (Cl m S)) →
    ∃ q, q + (S.filter fun w => cstz z w = true).card ≤ k ∧ Rch z (T &&& z) u q (Cl z (Im z S)))
    ?_ ?_ ?_ k t S h htu hmin
  · intro _ _
    refine ⟨0, ?_, .fin (mem_ClIm.2 (Or.inl ⟨T, Finset.mem_singleton_self T, rfl⟩))⟩
    have hc : cstz z T = false := by simp [cstz, nat_beq_false, hT0, hT1]
    rw [Finset.filter_singleton, if_neg (by simp [hc])]; simp
  · intro k t U a hF ih htu hm
    have hu : u = true := htu.resolve_left (Nat.succ_ne_zero t)
    obtain ⟨hv, hm'⟩ := fresh_neg hu hm hF
    have hvU : a ^^^ m ∉ U := fun h => hv (Or.inl (Finset.mem_insert_of_mem h))
    obtain ⟨q, hq, hr⟩ := ih (Or.inr hu) hm'
    by_cases hca : cstz z a = true
    · have hcv : cstz z (a ^^^ m) = true := by rw [cstz_xm hz]; exact hca
      refine ⟨q, ?_, hr.mono le_rfl ?_⟩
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
      · refine .neg hu (a &&& z) (mem_ClIm.2 (Or.inl ⟨a, Finset.mem_insert_self a U, rfl⟩)) (hr.mono le_rfl ?_)
        intro x hx
        rcases mem_ClIm.1 hx with ⟨w, hw, rfl⟩ | h0 | h1
        · rcases Finset.mem_insert.1 hw with rfl | hw
          · exact Set.mem_insert_iff.2 (Or.inl (and_xm hz a))
          · exact Set.mem_insert_iff.2 (Or.inr (mem_ClIm.2 (Or.inl ⟨w, Finset.mem_insert_of_mem hw, rfl⟩)))
        · exact Set.mem_insert_iff.2 (Or.inr (Or.inr (Or.inl h0)))
        · exact Set.mem_insert_iff.2 (Or.inr (Or.inr (Or.inr h1)))
  · intro k t U d a b _ hF ih htu hm
    obtain ⟨hv, hm'⟩ := fresh_two htu hm hF
    have hvU : bop d a b ∉ U := fun h => hv (Or.inl (by simp [h]))
    obtain ⟨q, hq, hr⟩ := ih htu hm'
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
      refine ⟨q, ?_, hr.mono le_rfl ?_⟩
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
          (mem_ClIm.2 (Or.inl ⟨b, by simp, rfl⟩)) (hr.mono le_rfl ?_)
        intro x hx
        rcases mem_ClIm.1 hx with ⟨w, hw, rfl⟩ | h0 | h1
        · rcases hS w hw with h | rfl
          · exact Set.mem_insert_iff.2 (Or.inr h)
          · exact Set.mem_insert_iff.2 (Or.inl (and_bop d a b z))
        · exact Set.mem_insert_iff.2 (Or.inr (Or.inr (Or.inl h0)))
        · exact Set.mem_insert_iff.2 (Or.inr (Or.inr (Or.inr h1)))

section S
variable (m T : ℕ) (ones : List ℕ) (zers : ℕ) (R : List (ℕ × ℕ))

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
  (R.zip nz).map fun e => if trivz e.1.1 v l = true then e.2 else e.2 + 1

def czc (z : ℕ) (l : List ℕ) : ℕ := l.countP fun w => cstz z w

def bok (k : ℕ) (l : List ℕ) (nz : List ℕ) : Bool :=
  (R.zip nz).all fun e => Nat.ble (e.1.2 + czc e.1.1 l) (e.2 + k)

def kN (k t a : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) :
    List (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  match t with
  | 0 => []
  | s + 1 => if (alw pr 2 a a && nw m (a ^^^ m) l) = true then
      ([(s, (a ^^^ m) :: rmv a a l, (a ^^^ m, 2, a, a), upd R (a ^^^ m) l nz),
        (s, (a ^^^ m) :: a :: rmv a a l, (a ^^^ m, 2, a, a), upd R (a ^^^ m) l nz)].filter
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
      let nz2 := upd R v l nz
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

def prn (k t : ℕ) (l : List ℕ) (nz : List ℕ) : Bool :=
  Nat.blt (k + 2) (l.length + t) || !(bok R (k + 1) l nz) ||
    (if Nat.beq t 0 then !(covM l T zers) else !(sepS ones zers m l))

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

def getNth : List (ℕ × ℕ) → List ℕ → ℕ → (ℕ × ℕ × ℕ)
  | (z, lb) :: _, n :: _, 0 => (z, lb, n)
  | _ :: rs, _ :: ns, i + 1 => getNth rs ns i
  | _, _, _ => (0, 0, 0)

def chkBok1 : List (ℕ × ℕ) → List ℕ → ℕ → ℕ → List ℕ → Bool
  | (z, lb) :: _, n :: _, 0, k, l => Nat.blt (n + k) (lb + czc z l)
  | _ :: rs, _ :: ns, i + 1, k, l => chkBok1 rs ns i k l
  | _, _, _, _, _ => false

def chkMvBok1 : List (ℕ × ℕ) → List ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | (z, lb) :: _, n :: _, 0, k, v, l, vrem =>
    Nat.blt ((if trivz z v l then n else n + 1) + k) (lb + czc z vrem)
  | _ :: rs, _ :: ns, i + 1, k, v, l, vrem => chkMvBok1 rs ns i k v l vrem
  | _, _, _, _, _, _, _ => false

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

theorem ite_true_eq (p : Prop) [Decidable p] (y : Bool) :
    (if p then y else true) = (!decide p || y) := by
  by_cases hp : p <;> simp [hp]

theorem or_and_eq (b x y : Bool) : (b || (x && y)) = ((b || x) && (b || y)) := by
  cases b <;> cases x <;> cases y <;> rfl

theorem nat_ble_eq_decide (u v : ℕ) : Nat.ble u v = decide (u ≤ v) :=
  Bool.eq_iff_iff.2 (by simp [Nat.ble_eq])

theorem chkKB_eq (m : ℕ) (R : List (ℕ × ℕ)) (Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool)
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

theorem chkKN_eq (m : ℕ) (R : List (ℕ × ℕ)) (Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool)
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

theorem chkKids_eq (m : ℕ) (R : List (ℕ × ℕ)) (Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool)
    (k t : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) :
    chkKids m R Rec k t l pr nz = (kids m R k t l pr nz).all fun e => Rec e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  simp only [chkKids, kids, List.all_flatMap, List.all_append]
  congr 1; funext a
  congr 1
  · cases t <;> simp [kN, chkKN_eq]
  · congr 1; funext b
    by_cases h : Nat.blt a b = true <;> simp [h, List.all_append, chkKB_eq]

def pcs {α : Type} : List ℕ → List α → List (List α)
  | [], _ => []
  | s :: ss, l => l.take s :: pcs ss (l.drop s)

def subs : List ℕ → List (List ℕ)
  | [] => [[]]
  | a :: l => (subs l).flatMap fun x => [x, a :: x]

def jobs0 (R : List (ℕ × ℕ)) (b : List ℕ) (L : ℕ) (u : Bool) :
    List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (subs b).flatMap fun l => (List.range L).flatMap fun k =>
    (if u then List.range (k + 1) else [0]).map fun t => (k, t, l, ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), R.map fun _ => 0)

def reqOf (ones : List ℕ) (zers m : ℕ) (b : List ℕ) : List ℕ :=
  b.filter fun w => !(covS ones zers m (b.filter fun x => !decide (x = w)))

def optOf (ones : List ℕ) (zers m : ℕ) (b : List ℕ) : List ℕ :=
  b.filter fun w => !decide (w = 0) && !decide (w = m) && covS ones zers m (b.filter fun x => !decide (x = w))

def jobs0R (ones : List ℕ) (zers m : ℕ) (R : List (ℕ × ℕ)) (b : List ℕ) (L : ℕ) :
    List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (subs (optOf ones zers m b)).flatMap fun o => (List.range L).map fun k =>
    (k, 0, reqOf ones zers m b ++ o, ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), R.map fun _ => 0)

def bnc (m : ℕ) (b : List ℕ) : List ℕ :=
  b.filter fun w => !decide (w = 0) && !decide (w = m)

def subsSep (ones : List ℕ) (zers m : ℕ) (b : List ℕ) : List (List ℕ) :=
  (subs (bnc m b)).filter fun l => sepS ones zers m l

def jobs0N (ones : List ℕ) (zers m : ℕ) (R : List (ℕ × ℕ)) (b : List ℕ) (L : ℕ) :
    List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  ((subs (bnc m b)).filter fun l => Nat.ble l.length L && sepS ones zers m l).flatMap fun l =>
    (List.range L).flatMap fun k =>
      ((List.range (k + 1)).filter fun t => Nat.ble (l.length + t) (k + 1)).map fun t =>
        (k, t, l, ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), R.map fun _ => 0)

theorem filter_subs (p : ℕ → Bool) : ∀ l : List ℕ, l.filter p ∈ subs l
  | [] => by simp [subs]
  | a :: l => by
    have ih := filter_subs p l
    simp only [subs, List.mem_flatMap]
    refine ⟨l.filter p, ih, ?_⟩
    by_cases h : p a = true
    · simp [List.filter_cons, h]
    · simp [List.filter_cons, h]

theorem all_pcs {α : Type} (f : α → Bool) : ∀ (ss : List ℕ) (l : List α), l.length ≤ ss.sum →
    (∀ i < ss.length, ((pcs ss l).getD i []).all f = true) → l.all f = true
  | [], l, h, _ => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    subst this; rfl
  | s :: ss, l, h, hp => by
    rw [← List.take_append_drop s l, List.all_append, Bool.and_eq_true]
    refine ⟨by simpa [pcs] using hp 0 (by simp), all_pcs f ss (l.drop s) ?_ ?_⟩
    · simp only [List.sum_cons, List.length_drop] at h ⊢; omega
    · intro i hi
      simpa [pcs] using hp (i + 1) (by simp; omega)

def skipJ (m T : ℕ) (ones : List ℕ) (zers : ℕ) (R : List (ℕ × ℕ))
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

theorem sJ_of_skip {m T : ℕ} {ones : List ℕ} {zers : ℕ} {R : List (ℕ × ℕ)}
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

theorem chk_of_live {m T zers L : ℕ} {ones : List ℕ} {u : Bool} {R : List (ℕ × ℕ)} {b : List ℕ}
    {J1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)}
    (hTb : T ∉ b)
    (hfilt : (jobs0 R b L u).filter (fun j => !(skipJ m T ones zers R j)) = J1)
    (hJ1 : J1.all (sJ m T ones zers R) = true) :
    (jobs0 R b L u).all (sJ m T ones zers R) = true := by
  rw [List.all_eq_true]
  intro j hj
  by_cases hs : skipJ m T ones zers R j = true
  · have hsub : j.2.2.1 ∈ subs b := by
      simp only [jobs0, List.mem_flatMap, List.mem_map] at hj
      rcases hj with ⟨l, hl, _, _, _, _, rfl⟩
      exact hl
    exact sJ_of_skip (fun h => hTb (mem_of_mem_subs hsub h)) hs
  · have hmem : j ∈ J1 := by
      rw [← hfilt, List.mem_filter]
      exact ⟨hj, by simp [hs]⟩
    exact List.all_eq_true.1 hJ1 j hmem

theorem chk_of_liveR {m T zers L : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)} {b : List ℕ}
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

theorem chk_of_liveN {m T zers L : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)} {b : List ℕ}
    {J1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)}
    (hTb : T ∉ b)
    (hfilt : (jobs0N ones zers m R b L).filter (fun j => !(skipJ m T ones zers R j)) = J1)
    (hJ1 : J1.all (sJ m T ones zers R) = true) :
    (jobs0N ones zers m R b L).all (sJ m T ones zers R) = true := by
  rw [List.all_eq_true]
  intro j hj
  by_cases hs : skipJ m T ones zers R j = true
  · simp only [jobs0N, List.mem_flatMap, List.mem_map, List.mem_filter] at hj
    rcases hj with ⟨l, ⟨hl', _⟩, k, _, t, _, rfl⟩
    refine sJ_of_skip (fun h => hTb ?_) hs
    exact (List.mem_filter.1 (mem_of_mem_subs hl' h)).1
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

theorem exN_ok {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)} :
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
      intro x hx
      exact h1 x (List.mem_flatMap.2 ⟨j, hj, hx⟩)
    obtain ⟨k, t, l, pr, nz⟩ := j
    cases k with
    | zero => simpa [ex1] using h2
    | succ k =>
      show srch m T ones zers R (k + 1) t l pr nz = true
      have e : srch m T ones zers R (k + 1) t l pr nz =
          (if Nat.beq k 0 && Nat.beq t 0 then srch1 T l
           else if Nat.beq k 0 && Nat.beq t 1 then srch1N m T l
           else if Nat.beq k 1 && Nat.beq t 0 then srch2 T l
           else prn m T ones zers R k t l nz ||
             (kids m R k t l pr nz).all fun e => srch m T ones zers R k e.1 e.2.1 e.2.2.1 e.2.2.2) := by
        show (if Nat.beq k 0 && Nat.beq t 0 then srch1 T l
           else if Nat.beq k 0 && Nat.beq t 1 then srch1N m T l
           else if Nat.beq k 1 && Nat.beq t 0 then srch2 T l
           else prn m T ones zers R k t l nz ||
             chkKids m R (srch m T ones zers R k) k t l pr nz) = _
        rw [chkKids_eq]
      rw [e]
      by_cases hk0 : k = 0 ∧ t = 0
      · obtain ⟨rfl, rfl⟩ := hk0
        simp only [ex1, sJ, and_self, ite_true, List.all_cons, List.all_nil, Bool.and_true] at h2
        exact h2
      · have hkb0 : (Nat.beq k 0 && Nat.beq t 0) = false := and_beq_false _ _ _ _ hk0
        simp only [hkb0, Bool.false_eq_true, ite_false]
        by_cases hk1 : k = 0 ∧ t = 1
        · obtain ⟨rfl, rfl⟩ := hk1
          simp only [ex1, sJ, Nat.one_ne_zero, true_and, and_self, ite_false, ite_true,
            List.all_cons, List.all_nil, Bool.and_true] at h2
          exact h2
        · have hkb1 : (Nat.beq k 0 && Nat.beq t 1) = false := and_beq_false _ _ _ _ hk1
          simp only [hkb1, Bool.false_eq_true, ite_false]
          by_cases hk2 : k = 1 ∧ t = 0
          · obtain ⟨rfl, rfl⟩ := hk2
            simp only [ex1, sJ, Nat.one_ne_zero, false_and, and_self, ite_false, ite_true,
              List.all_cons, List.all_nil, Bool.and_true] at h2
            exact h2
          · have hkb2 : (Nat.beq k 1 && Nat.beq t 0) = false := and_beq_false _ _ _ _ hk2
            simp only [hkb2, Bool.false_eq_true, ite_false]
            by_cases hp : prn m T ones zers R k t l nz = true
            · simp [hp]
            · simp only [ex1, hk0, hk1, hk2, ite_false, hp, Bool.false_eq_true, List.all_map] at h2
              have h3 : (kids m R k t l pr nz).all (fun e => srch m T ones zers R k e.1 e.2.1 e.2.2.1 e.2.2.2) = true := by
                simpa [Function.comp_def, sJ] using h2
              simp [h3]

theorem getNth_mem : ∀ (R : List (ℕ × ℕ)) (nz : List ℕ) (i : ℕ), nz.length = R.length → i < R.length →
    (((getNth R nz i).1, (getNth R nz i).2.1), (getNth R nz i).2.2) ∈ R.zip nz
  | [], _, _, _, hi => by simp at hi
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | (z, lb) :: _, n :: _, 0, _, _ => by simp [getNth]
  | _ :: rs, _ :: ns, i + 1, hlen, hi => by
    simp only [getNth, List.zip_cons_cons, List.mem_cons]
    right
    exact getNth_mem rs ns i (by simpa using hlen) (by simp at hi; omega)

theorem getNth_upd (v : ℕ) (l : List ℕ) : ∀ (R : List (ℕ × ℕ)) (nz : List ℕ) (i : ℕ),
    nz.length = R.length → i < R.length →
    getNth R (upd R v l nz) i =
      ((getNth R nz i).1, (getNth R nz i).2.1,
        if trivz (getNth R nz i).1 v l = true then (getNth R nz i).2.2 else (getNth R nz i).2.2 + 1)
  | [], _, _, _, hi => by simp at hi
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | (z, lb) :: _, n :: _, 0, _, _ => rfl
  | (z, lb) :: rs, n :: ns, i + 1, hlen, hi => by
    have ih := getNth_upd v l rs ns i (by simpa using hlen) (by simp at hi; omega)
    simp only [upd, List.zip_cons_cons, List.map_cons, getNth] at ih ⊢
    exact ih

theorem bok_false_of_mem {R : List (ℕ × ℕ)} {k : ℕ} {l nz : List ℕ} {e : (ℕ × ℕ) × ℕ}
    (he : e ∈ R.zip nz) (hlt : e.2 + k < e.1.2 + czc e.1.1 l) : bok R k l nz = false := by
  rw [bok, List.all_eq_false]
  refine ⟨e, he, ?_⟩
  simp only [Bool.not_eq_true, nat_ble_false]
  omega

theorem chkBok1_mem : ∀ (R : List (ℕ × ℕ)) (nz l : List ℕ) (i k : ℕ),
    chkBok1 R nz i k l = true → ∃ e ∈ R.zip nz, e.2 + k < e.1.2 + czc e.1.1 l
  | (z, lb) :: _, n :: _, l, 0, k, hc =>
    ⟨((z, lb), n), List.mem_cons_self, by simpa [chkBok1, Nat.blt_eq] using hc⟩
  | _ :: rs, _ :: ns, l, i + 1, k, hc =>
    let ⟨e, hm, hlt⟩ := chkBok1_mem rs ns l i k hc
    ⟨e, List.mem_cons_of_mem _ hm, hlt⟩
  | [], _, _, _, _, hc => by simp [chkBok1] at hc
  | _ :: _, [], _, _, _, hc => by simp [chkBok1] at hc

theorem bok_false_of_chkBok1 {R : List (ℕ × ℕ)} {nz l : List ℕ} {i k : ℕ}
    (_ : nz.length = R.length) (hc : chkBok1 R nz i k l = true) : bok R k l nz = false :=
  let ⟨_, hm, hlt⟩ := chkBok1_mem R nz l i k hc
  bok_false_of_mem hm hlt

theorem len_upd (v : ℕ) (l : List ℕ) (R : List (ℕ × ℕ)) (nz : List ℕ) (h : nz.length = R.length) :
    (upd R v l nz).length = R.length := by
  simp [upd, List.length_zip, h]

theorem chkMvBok1_mem : ∀ (R : List (ℕ × ℕ)) (nz l vrem : List ℕ) (i k v : ℕ),
    chkMvBok1 R nz i k v l vrem = true →
    ∃ e ∈ R.zip (upd R v l nz), e.2 + k < e.1.2 + czc e.1.1 vrem
  | (z, lb) :: _, n :: _, l, vrem, 0, k, v, hc => by
    simp only [upd, List.zip_cons_cons, List.map_cons]
    exact ⟨((z, lb), if trivz z v l then n else n + 1), List.mem_cons_self, by
      simpa [chkMvBok1, Nat.blt_eq] using hc⟩
  | _ :: rs, _ :: ns, l, vrem, i + 1, k, v, hc => by
    obtain ⟨e, hm, hlt⟩ := chkMvBok1_mem rs ns l vrem i k v hc
    simp only [upd, List.zip_cons_cons, List.map_cons, List.mem_cons]
    exact ⟨e, Or.inr hm, hlt⟩
  | [], _, _, _, _, _, _, hc => by simp [chkMvBok1] at hc
  | _ :: _, [], _, _, _, _, _, hc => by simp [chkMvBok1] at hc

theorem bok_false_of_chkMvBok1 {R : List (ℕ × ℕ)} {nz l : List ℕ} {i k v a b : ℕ}
    (_ : nz.length = R.length) (hc : chkMvBok1 R nz i k v l (v :: rmv a b l) = true) :
    bok R k (v :: rmv a b l) (upd R v l nz) = false ∧
    bok R k (v :: a :: rmv a b l) (upd R v l nz) = false ∧
    bok R k (v :: b :: rmv a b l) (upd R v l nz) = false ∧
    bok R k (v :: a :: b :: rmv a b l) (upd R v l nz) = false := by
  obtain ⟨e, hmem, hlt0⟩ := chkMvBok1_mem R nz l (v :: rmv a b l) i k v hc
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

theorem covM_false_of_chkCov1 {T zers code : ℕ} {l : List ℕ}
    (hc : chkCov1 T zers code l = true) : covM l T zers = false := by
  simp only [chkCov1, Bool.and_eq_true, Bool.not_eq_true', and_one_shl_beq_zero,
    Bool.not_eq_false', Bool.or_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨hTp, hzq⟩, hl⟩ := hc
  refine covM_false_of_wit l T zers (code / 64) (code % 64) hTp hzq ?_
  intro w hw
  rcases hl w hw with h1 | h2
  · left; simpa using h1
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

theorem srch_mvBok {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)} {k : ℕ}
    {l : List ℕ} {pr : ℕ × ℕ × ℕ × ℕ} {nz : List ℕ}
    (hk : 3 ≤ k) (hb : bok R k l nz = false) :
    srch m T ones zers R k 0 l pr nz = true := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  have h0 : (Nat.beq r 0 && Nat.beq 0 0) = false := and_beq_false _ _ _ _ (by omega)
  have h1 : (Nat.beq r 0 && Nat.beq 0 1) = false := and_beq_false _ _ _ _ (by omega)
  have h2 : (Nat.beq r 1 && Nat.beq 0 0) = false := and_beq_false _ _ _ _ (by omega)
  change (if Nat.beq r 0 && Nat.beq 0 0 then srch1 T l
    else if Nat.beq r 0 && Nat.beq 0 1 then srch1N m T l
    else if Nat.beq r 1 && Nat.beq 0 0 then srch2 T l
    else prn m T ones zers R r 0 l nz || chkKids m R (srch m T ones zers R r) r 0 l pr nz) = true
  rw [h0, h1, h2]
  simp only [Bool.false_eq_true, ite_false, prn, hb, Bool.not_false, Bool.true_or, Bool.or_true]

def chkSep1 (ones : List ℕ) (m zers idx : ℕ) (l : List ℕ) : Bool :=
  Nat.blt idx ones.length && !(Nat.beq (accSepF (2 ^ (ones.getD idx 0)) m l zers) 0)

def chkKNT (m : ℕ) (R : List (ℕ × ℕ))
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
            let nz2 := upd R v l nz
            match (if Nat.ble sz (k + 1) then Rec s vrem pr2 nz2 tr1 else some tr1) with
            | none => none
            | some tr2 =>
              if Nat.ble (sz + 1) (k + 1) then Rec s (v :: a :: rem) pr2 nz2 tr2 else some tr2
          else
            if chkMvBok1 R nz (tag - 1) k v l vrem then some tr1 else none
      else
        let nz2 := upd R v l nz
        match (if Nat.ble sz (k + 1) then Rec s vrem pr2 nz2 tr else some tr) with
        | none => none
        | some tr2 =>
          if Nat.ble (sz + 1) (k + 1) then Rec s (v :: a :: rem) pr2 nz2 tr2 else some tr2
    else some tr

def chkKBT_N (m : ℕ) (R : List (ℕ × ℕ))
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
          if chkMvBok1 R nz (tag - 1) k v l vrem then some tr1 else none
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

def chkKidsTN (m : ℕ) (R : List (ℕ × ℕ))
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

def chkTN (m T : ℕ) (ones : List ℕ) (zers : ℕ) (R : List (ℕ × ℕ)) (mv : Bool) (k : ℕ) :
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
          else if Nat.blt tag 64 then (if chkBok1 R nz (tag - 1) (k + 1) l then some tr1 else none)
          else (if (if Nat.beq t 0 then chkCov1 T zers (tag - 64) l else chkSep1 ones m zers (tag - 64) l) then some tr1 else none)) k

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

def chkJobsTN (m T : ℕ) (ones : List ℕ) (zers : ℕ) (R : List (ℕ × ℕ)) (mv : Bool) :
    List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) → List ℕ → Bool
  | [], _ => true
  | (k, t, l, pr, nz) :: js, tr =>
    match chkTN m T ones zers R mv k t l pr nz tr with
    | none => false
    | some tr1 => chkJobsTN m T ones zers R mv js tr1

theorem getD_mem_of_lt : ∀ (xs : List ℕ) (i : ℕ), i < xs.length → xs.getD i 0 ∈ xs
  | _ :: _, 0, _ => List.mem_cons_self
  | _ :: xs, i + 1, hi => List.mem_cons_of_mem _ (getD_mem_of_lt xs i (by simp at hi; omega))

theorem sepS_false_of_chkSep1 {ones : List ℕ} {m zers idx : ℕ} {l : List ℕ}
    (hc : chkSep1 ones m zers idx l = true) : sepS ones zers m l = false := by
  simp only [chkSep1, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', nat_beq_false] at hc
  obtain ⟨hlt, hnz⟩ := hc
  rw [sepS, List.all_eq_false]
  refine ⟨ones.getD idx 0, getD_mem_of_lt ones idx hlt, ?_⟩
  simp only [Nat.beq_eq]
  exact hnz

theorem bok_false_of_chkMvBok1N {R : List (ℕ × ℕ)} {nz l : List ℕ} {i k v a : ℕ}
    (_ : nz.length = R.length) (hc : chkMvBok1 R nz i k v l (v :: rmv a a l) = true) :
    bok R k (v :: rmv a a l) (upd R v l nz) = false ∧
    bok R k (v :: a :: rmv a a l) (upd R v l nz) = false := by
  obtain ⟨e, hmem, hlt0⟩ := chkMvBok1_mem R nz l (v :: rmv a a l) i k v hc
  have hcz1 : czc e.1.1 (v :: rmv a a l) ≤ czc e.1.1 (v :: a :: rmv a a l) := by
    simp only [czc, List.countP_cons]; split_ifs <;> omega
  exact ⟨bok_false_of_mem hmem hlt0,
    bok_false_of_mem hmem (Nat.lt_of_lt_of_le hlt0 (Nat.add_le_add_left hcz1 _))⟩

theorem srch_mvBokN {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)} {k t : ℕ}
    {l : List ℕ} {pr : ℕ × ℕ × ℕ × ℕ} {nz : List ℕ}
    (hk : 3 ≤ k) (hb : bok R k l nz = false) :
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

theorem chkKN_of_chkKNT {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)}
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
      have hlen2 : (upd R (a ^^^ m) l nz).length = R.length := len_upd _ _ _ _ hlen
      by_cases hmvk : (mv && Nat.ble 3 k) = true
      · simp only [hmvk, ite_true] at ht
        cases tr with
        | nil => simp at ht
        | cons tag tr1 =>
          dsimp only at ht
          by_cases htag : tag = 0
          · have hb : Nat.beq tag 0 = true := by rw [Nat.beq_eq]; exact htag
            simp only [hb, ite_true] at ht
            cases h1 : (if Nat.ble ((rmv a a l).length + 1 + s) (k + 1) = true then
                Rec s ((a ^^^ m) :: rmv a a l) (a ^^^ m, 2, a, a) (upd R (a ^^^ m) l nz) tr1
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
            by_cases hm : chkMvBok1 R nz (tag - 1) k (a ^^^ m) l ((a ^^^ m) :: rmv a a l) = true
            · have hk3 : 3 ≤ k := by simp only [Bool.and_eq_true, Nat.ble_eq] at hmvk; exact hmvk.2
              obtain ⟨hb1, hb2⟩ := bok_false_of_chkMvBok1N hlen hm
              simp only [Bool.and_eq_true]
              constructor
              · by_cases hs1 : Nat.ble ((rmv a a l).length + 1 + s) (k + 1) = true
                · simp only [hs1, ite_true]; exact srch_mvBokN hk3 hb1
                · simp [hs1]
              · by_cases hs2 : Nat.ble ((rmv a a l).length + 1 + s + 1) (k + 1) = true
                · simp only [hs2, ite_true]; exact srch_mvBokN hk3 hb2
                · simp [hs2]
            · simp [hm] at ht
      · have hmvkf : (mv && Nat.ble 3 k) = false := Bool.eq_false_iff.2 hmvk
        simp only [hmvkf, Bool.false_eq_true, ite_false] at ht
        cases h1 : (if Nat.ble ((rmv a a l).length + 1 + s) (k + 1) = true then
            Rec s ((a ^^^ m) :: rmv a a l) (a ^^^ m, 2, a, a) (upd R (a ^^^ m) l nz) tr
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

theorem chkKB_of_chkKBT_N {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)}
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
    have hlen2 : (upd R (bop d a b) l nz).length = R.length := len_upd _ _ _ _ hlen
    by_cases hmvk : (mv && Nat.ble 3 k) = true
    · simp only [hmvk, ite_true] at ht
      cases tr with
      | nil => simp at ht
      | cons tag tr1 =>
        dsimp only at ht
        by_cases htag : tag = 0
        · have hb : Nat.beq tag 0 = true := by rw [Nat.beq_eq]; exact htag
          simp only [hb, ite_true] at ht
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
          by_cases hm : chkMvBok1 R nz (tag - 1) k (bop d a b) l (bop d a b :: rmv a b l) = true
          · have hk3 : 3 ≤ k := by simp only [Bool.and_eq_true, Nat.ble_eq] at hmvk; exact hmvk.2
            obtain ⟨hb1, hb2, hb3, hb4⟩ := bok_false_of_chkMvBok1 hlen hm
            simp only [Bool.and_eq_true]
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · by_cases hs1 : Nat.ble ((rmv a b l).length + t) k = true
              · simp only [hs1, ite_true]; exact srch_mvBokN hk3 hb1
              · simp [hs1]
            · by_cases hs2 : Nat.ble ((rmv a b l).length + t + 1) k = true
              · simp only [hs2, ite_true]
                exact Bool.and_eq_true_iff.2 ⟨srch_mvBokN hk3 hb2, srch_mvBokN hk3 hb3⟩
              · simp [hs2]
            · by_cases hs3 : Nat.ble ((rmv a b l).length + t + 2) k = true
              · simp only [hs3, ite_true]; exact srch_mvBokN hk3 hb4
              · simp [hs3]
          · simp [hm] at ht
    · have hmvkf : (mv && Nat.ble 3 k) = false := Bool.eq_false_iff.2 hmvk
      simp only [hmvkf, Bool.false_eq_true, ite_false] at ht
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

theorem srch_of_chkTN {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)} {mv : Bool} :
    ∀ (k t : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz tr tr' : List ℕ),
      nz.length = R.length → chkTN m T ones zers R mv k t l pr nz tr = some tr' →
      srch m T ones zers R k t l pr nz = true
  | 0, t, l, pr, nz, tr, tr', _, ht => by
    have ht' : (if !(Nat.beq t 0 && isT T l) = true then some tr else none) = some tr' := ht
    show !(Nat.beq t 0 && isT T l) = true
    cases h : Nat.beq t 0 && isT T l with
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
             else if Nat.blt tag 64 then (if chkBok1 R nz (tag - 1) (k + 1) l then some tr1 else none)
             else (if (if Nat.beq t 0 then chkCov1 T zers (tag - 64) l else chkSep1 ones m zers (tag - 64) l) then some tr1 else none)) := by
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
                  by_cases hb1 : chkBok1 R nz (tag - 1) (k + 1) l = true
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
                    by_cases hs1 : chkSep1 ones m zers (tag - 64) l = true
                    · simp only [prn, ht0f, Bool.false_eq_true, ite_false, sepS_false_of_chkSep1 hs1, Bool.not_false, Bool.or_true]
                    · simp [hs1] at ht

theorem all_sJ_of_chkJobsTN {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)} {mv : Bool} :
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
      have hhead := hinv (k, t, l, pr, nz) List.mem_cons_self
      have hs := @srch_of_chkTN m T zers ones R mv k t l pr nz tr tr1 hhead h0
      have htail : js.all (sJ m T ones zers R) = true :=
        all_sJ_of_chkJobsTN js tr1 (fun j hj => hinv j (List.mem_cons_of_mem _ hj)) hchk
      simp [sJ, hs, htail]

theorem jobs0N_len (ones : List ℕ) (zers m : ℕ) (R : List (ℕ × ℕ)) (b : List ℕ) (L : ℕ) :
    ∀ j ∈ jobs0N ones zers m R b L, j.2.2.2.2.length = R.length := by
  intro j hj
  simp only [jobs0N, List.mem_flatMap, List.mem_map, List.mem_filter] at hj
  rcases hj with ⟨_, _, _, _, _, _, rfl⟩
  simp

theorem all_len_of_decide {R : List (ℕ × ℕ)} {J : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)}
    (h : J.all (fun j => Nat.beq j.2.2.2.2.length R.length) = true) :
    ∀ j ∈ J, j.2.2.2.2.length = R.length :=
  fun j hj => by simpa [Nat.beq_eq] using List.all_eq_true.1 h j hj

theorem exN_len {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)} :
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
        rcases he with ⟨a, _, he | he⟩
        · cases t with
          | zero => simp [kN] at he
          | succ s =>
            simp only [kN] at he
            by_cases hal : (alw pr 2 a a && nw m (a ^^^ m) l) = true
            · simp only [hal, ite_true, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he.1 with rfl | rfl <;> exact len_upd _ _ _ _ hlen
            · simp only [hal, ite_false] at he; simp at he
        · rcases he with ⟨b, _, he⟩
          by_cases hab : Nat.blt a b = true
          · simp only [hab, ite_true] at he
            rcases List.mem_append.1 he with h | h
            · simp only [kB, Bool.false_eq_true, ite_false] at h
              by_cases hal : (alw pr 0 a b && nw m (bop false a b) l) = true
              · simp only [hal, ite_true, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at h
                rcases h.1 with rfl | rfl | rfl | rfl <;> exact len_upd _ _ _ _ hlen
              · simp only [hal, ite_false] at h; simp at h
            · simp only [kB, ite_true] at h
              by_cases hal : (alw pr 1 a b && nw m (bop true a b) l) = true
              · simp only [hal, ite_true, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at h
                rcases h.1 with rfl | rfl | rfl | rfl <;> exact len_upd _ _ _ _ hlen
              · simp only [hal, ite_false] at h; simp at h
          · simp only [hab, ite_false] at he; simp at he

theorem exN_filter_jobs0N_len {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)}
    {b : List ℕ} {d L : ℕ} {p : (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) → Bool} :
    ∀ j ∈ exN m T ones zers R d ((jobs0N ones zers m R b L).filter p),
      j.2.2.2.2.length = R.length :=
  fun j hj => exN_len d _ (fun x hx => jobs0N_len ones zers m R b L x (List.mem_filter.1 hx).1) j hj

theorem mem_rmv {a b x : ℕ} {l : List ℕ} : x ∈ rmv a b l ↔ x ∈ l ∧ x ≠ a ∧ x ≠ b := by
  simp [rmv, List.mem_filter, Nat.beq_eq, nat_beq_false]

theorem nw_ok {m v : ℕ} {l : List ℕ} {S : Finset ℕ} (hS : l.toFinset = S) (h : v ∉ Cl m S) :
    nw m v l = true := by
  simp only [mem_Cl, not_or] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h4 : (l.any fun x => Nat.beq x v) = false := by
    rw [List.any_eq_false]
    intro x hx e
    rw [Nat.beq_eq] at e
    subst e
    exact h1 (by rw [← hS]; exact List.mem_toFinset.2 hx)
  simp [nw, nat_beq_false, h2, h3, h4]

theorem nodup_single {l : List ℕ} {T : ℕ} (hl : l.Nodup) (h : l.toFinset = {T}) : l = [T] := by
  have hc := List.toFinset_card_of_nodup hl
  rw [h, Finset.card_singleton] at hc
  rcases l with _ | ⟨x, _ | ⟨y, l'⟩⟩
  · simp at hc
  · have hx : x ∈ ({T} : Finset ℕ) := by rw [← h]; simp
    simp only [Finset.mem_singleton] at hx
    rw [hx]
  · simp at hc

theorem mem_kN {m k t a : ℕ} {R : List (ℕ × ℕ)} {l nz : List ℕ} {pr : ℕ × ℕ × ℕ × ℕ} (ha : a ∈ l)
    (hnw : nw m (a ^^^ m) l = true) (hal : alw pr 2 a a = true) :
    ∀ c ∈ [(a ^^^ m) :: rmv a a l, (a ^^^ m) :: a :: rmv a a l], c.length + t ≤ k + 1 →
      (t, c, (a ^^^ m, 2, a, a), upd R (a ^^^ m) l nz) ∈ kids m R k (t + 1) l pr nz := by
  intro c hc hlen
  simp only [kids, List.mem_flatMap]
  refine ⟨a, ha, List.mem_append_left _ ?_⟩
  simp only [kN, hnw, hal, Bool.and_self, ite_true, List.mem_filter, List.mem_cons, List.mem_nil_iff,
    or_false, Prod.mk.injEq, true_and, and_true, Nat.ble_eq]
  exact ⟨by simpa using hc, hlen⟩

theorem mem_kB {m k t a b : ℕ} {d : Bool} {R : List (ℕ × ℕ)} {l nz : List ℕ} {pr : ℕ × ℕ × ℕ × ℕ}
    (ha : a ∈ l) (hb : b ∈ l) (hlt : a < b) (hnw : nw m (bop d a b) l = true)
    (hal : alw pr (if d then 1 else 0) a b = true) :
    ∀ c ∈ [bop d a b :: rmv a b l, bop d a b :: a :: rmv a b l, bop d a b :: b :: rmv a b l,
      bop d a b :: a :: b :: rmv a b l], c.length + t ≤ k + 1 →
      (t, c, (bop d a b, if d then 1 else 0, a, b), upd R (bop d a b) l nz) ∈ kids m R k t l pr nz := by
  intro c hc hlen
  simp only [kids, List.mem_flatMap]
  refine ⟨a, ha, List.mem_append_right _ (List.mem_flatMap.2 ⟨b, hb, ?_⟩)⟩
  have hltb : Nat.blt a b = true := by simp [Nat.blt_eq, hlt]
  rw [if_pos hltb]
  have hc' : (t, c, (bop d a b, if d then 1 else 0, a, b), upd R (bop d a b) l nz) ∈ kB m R k t a b l pr nz d := by
    simp only [kB, hnw, hal, Bool.and_self, ite_true, List.mem_filter, List.mem_cons, List.mem_nil_iff,
      or_false, Prod.mk.injEq, true_and, and_true, Nat.ble_eq]
    exact ⟨by simpa using hc, hlen⟩
  cases d
  · exact List.mem_append_left _ hc'
  · exact List.mem_append_right _ hc'

theorem pick1 {l : List ℕ} {U : Finset ℕ} {a v : ℕ} {R : List ℕ → Prop} (hl : l.Nodup)
    (hS : ∀ x, x ∈ l ↔ x = a ∨ x ∈ U) (hv : v ∉ l)
    (h1 : R (v :: rmv a a l)) (h2 : R (v :: a :: rmv a a l)) :
    ∃ c : List ℕ, c.Nodup ∧ c.toFinset = insert v U ∧ R c := by
  have ha : a ∈ l := (hS a).2 (Or.inl rfl)
  have hva : v ≠ a := fun e => hv (e ▸ ha)
  have hvr : v ∉ rmv a a l := fun h => hv (mem_rmv.1 h).1
  have har : a ∉ rmv a a l := fun h => (mem_rmv.1 h).2.1 rfl
  have hr : (rmv a a l).Nodup := hl.filter _
  by_cases haU : a ∈ U
  · refine ⟨_, ?_, ?_, h2⟩
    · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨har, hr⟩⟩
      simp only [List.mem_cons, not_or]
      exact ⟨hva, hvr⟩
    · ext x
      simp only [List.mem_toFinset, List.mem_cons, mem_rmv, hS, Finset.mem_insert]
      by_cases hxa : x = a
      · subst hxa; simp [haU]
      · simp [hxa]
  · refine ⟨_, ?_, ?_, h1⟩
    · exact List.nodup_cons.2 ⟨hvr, hr⟩
    · ext x
      simp only [List.mem_toFinset, List.mem_cons, mem_rmv, hS, Finset.mem_insert]
      by_cases hxa : x = a
      · subst hxa; simp [haU]
      · simp [hxa]

theorem pick2 {l : List ℕ} {U : Finset ℕ} {a b v : ℕ} {R : List ℕ → Prop} (hab : a ≠ b) (hl : l.Nodup)
    (hS : ∀ x, x ∈ l ↔ x = a ∨ x = b ∨ x ∈ U) (hv : v ∉ l)
    (h1 : R (v :: rmv a b l)) (h2 : R (v :: a :: rmv a b l)) (h3 : R (v :: b :: rmv a b l))
    (h4 : R (v :: a :: b :: rmv a b l)) :
    ∃ c : List ℕ, c.Nodup ∧ c.toFinset = insert v U ∧ R c := by
  have ha : a ∈ l := (hS a).2 (Or.inl rfl)
  have hb : b ∈ l := (hS b).2 (Or.inr (Or.inl rfl))
  have hva : v ≠ a := fun e => hv (e ▸ ha)
  have hvb : v ≠ b := fun e => hv (e ▸ hb)
  have hvr : v ∉ rmv a b l := fun h => hv (mem_rmv.1 h).1
  have har : a ∉ rmv a b l := fun h => (mem_rmv.1 h).2.1 rfl
  have hbr : b ∉ rmv a b l := fun h => (mem_rmv.1 h).2.2 rfl
  have hr : (rmv a b l).Nodup := hl.filter _
  by_cases haU : a ∈ U <;> by_cases hbU : b ∈ U
  · refine ⟨_, ?_, ?_, h4⟩
    · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨hbr, hr⟩⟩⟩
      · simp only [List.mem_cons, not_or]; exact ⟨hva, hvb, hvr⟩
      · simp only [List.mem_cons, not_or]; exact ⟨hab, har⟩
    · ext x
      simp only [List.mem_toFinset, List.mem_cons, mem_rmv, hS, Finset.mem_insert]
      by_cases hxa : x = a
      · subst hxa; simp [haU]
      · by_cases hxb : x = b
        · subst hxb; simp [hbU]
        · simp [hxa, hxb]
  · refine ⟨_, ?_, ?_, h2⟩
    · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨har, hr⟩⟩
      simp only [List.mem_cons, not_or]; exact ⟨hva, hvr⟩
    · ext x
      simp only [List.mem_toFinset, List.mem_cons, mem_rmv, hS, Finset.mem_insert]
      by_cases hxa : x = a
      · subst hxa; simp [haU]
      · by_cases hxb : x = b
        · subst hxb; simp [hbU, hxa]
        · simp [hxa, hxb]
  · refine ⟨_, ?_, ?_, h3⟩
    · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨hbr, hr⟩⟩
      simp only [List.mem_cons, not_or]; exact ⟨hvb, hvr⟩
    · ext x
      simp only [List.mem_toFinset, List.mem_cons, mem_rmv, hS, Finset.mem_insert]
      by_cases hxa : x = a
      · subst hxa; simp [haU, hab]
      · by_cases hxb : x = b
        · subst hxb; simp [hbU]
        · simp [hxa, hxb]
  · refine ⟨_, ?_, ?_, h1⟩
    · exact List.nodup_cons.2 ⟨hvr, hr⟩
    · ext x
      simp only [List.mem_toFinset, List.mem_cons, mem_rmv, hS, Finset.mem_insert]
      by_cases hxa : x = a
      · subst hxa; simp [haU, hab]
      · by_cases hxb : x = b
        · subst hxb; simp [hbU, hxa]
        · simp [hxa, hxb]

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
  rcases h with ⟨s, a, U, rfl, rfl, h⟩ | ⟨d, a, b, U, hab, rfl, h⟩
  · refine ⟨2, a, a, insert (a ^^^ m) U, ⟨U, by simp, by simp [mvv], Or.inl ⟨rfl, rfl⟩⟩, by simp [dt], ?_⟩
    simpa [dt] using h
  · rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · refine ⟨if d then 1 else 0, a, b, insert (bop d a b) U, ⟨U, rfl, by rw [mvv_bool], Or.inr ⟨?_, hlt⟩⟩,
        by cases d <;> simp [dt], ?_⟩
      · cases d <;> simp
      · cases d <;> simpa [dt] using h
    · refine ⟨if d then 1 else 0, b, a, insert (bop d a b) U, ⟨U, Finset.insert_comm _ _ _,
        by rw [mvv_bool, bop_comm], Or.inr ⟨?_, hlt⟩⟩, by cases d <;> simp [dt], ?_⟩
      · cases d <;> simp
      · cases d <;> simpa [dt] using h

theorem fm_fr {m T k t : ℕ} {S : Finset ℕ} {d a b : ℕ} (h : FMv m T k t S d a b) : Fr m T (k + 1) t S := by
  obtain ⟨S', ⟨U, rfl, rfl, hc⟩, hdt, hF⟩ := h
  rcases hc with ⟨rfl, hba⟩ | ⟨hd, hab⟩
  · subst b
    simp only [dt, ite_true] at hdt hF
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have e : insert a (insert a U) = insert a U := Finset.insert_eq_of_mem (Finset.mem_insert_self a U)
    rw [e]
    exact Fr.neg a (by simpa [mvv] using hF)
  · have hd2 : d ≠ 2 := by omega
    simp only [dt, hd2, ite_false, Nat.sub_zero] at hF
    exact Fr.two (decide (d = 1)) a b (by omega) (by simpa [mvv, hd2] using hF)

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

def RF (m T : ℕ) (u : Bool) (R : List (ℕ × ℕ)) (B : Finset ℕ) : Prop :=
  ∀ e ∈ R, 1 ≤ e.2 ∧ e.1 &&& m = e.1 ∧ ∀ q < e.2, ¬ Rch e.1 (T &&& e.1) u q (Cl e.1 (Im e.1 B))

def BInv (T : ℕ) (u : Bool) (R : List (ℕ × ℕ)) (nz : List ℕ) (S B : Finset ℕ) : Prop :=
  nz.length = R.length ∧ ∀ e ∈ R.zip nz, ∀ q, Rch e.1.1 (T &&& e.1.1) u q (Cl e.1.1 (Im e.1.1 S)) →
    Rch e.1.1 (T &&& e.1.1) u (q + e.2) (Cl e.1.1 (Im e.1.1 B))

theorem zip_upd (v : ℕ) (l : List ℕ) : ∀ (R : List (ℕ × ℕ)) (nz : List ℕ), nz.length = R.length →
    R.zip (upd R v l nz) = (R.zip nz).map (fun e => (e.1, if trivz e.1.1 v l = true then e.2 else e.2 + 1))
  | [], _, _ => by simp [upd]
  | r :: R, [], h => by simp at h
  | r :: R, n :: nz, h => by
    have ih := zip_upd v l R nz (by simpa using h)
    simp only [upd, List.zip_cons_cons, List.map_cons] at ih ⊢
    rw [ih]

theorem zip_zero : ∀ (R : List (ℕ × ℕ)) (e : (ℕ × ℕ) × ℕ), e ∈ R.zip (R.map fun _ => 0) → e.2 = 0
  | [], e, h => by simp at h
  | r :: R, e, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact zip_zero R e h

theorem binv_root {T : ℕ} {u : Bool} {R : List (ℕ × ℕ)} {S B : Finset ℕ} (h : S ⊆ B) :
    BInv T u R (R.map fun _ => 0) S B := by
  refine ⟨by simp, ?_⟩
  intro e he q hr
  rw [zip_zero R e he, Nat.add_zero]
  refine hr.mono le_rfl ?_
  intro x hx
  rcases mem_ClIm.1 hx with ⟨w, hw, rfl⟩ | h0 | h1
  · exact mem_ClIm.2 (Or.inl ⟨w, h hw, rfl⟩)
  · exact Or.inr (Or.inl h0)
  · exact Or.inr (Or.inr h1)

theorem binv_child {T v : ℕ} {u : Bool} {R : List (ℕ × ℕ)} {nz l : List ℕ} {S S' B : Finset ℕ}
    (hB : BInv T u R nz S B) (hl : l.toFinset = S) (hsub : S' ⊆ insert v S)
    (hstep : ∀ e ∈ R, ∀ q, Rch e.1 (T &&& e.1) u q (insert (v &&& e.1) (Cl e.1 (Im e.1 S))) →
      Rch e.1 (T &&& e.1) u (q + 1) (Cl e.1 (Im e.1 S))) :
    BInv T u R (upd R v l nz) S' B := by
  obtain ⟨hlen, hB⟩ := hB
  refine ⟨len_upd v l R nz hlen, ?_⟩
  intro e he q hr
  rw [zip_upd v l R nz hlen, List.mem_map] at he
  obtain ⟨⟨r, n⟩, hrn, rfl⟩ := he
  have hrR : r ∈ R := (List.of_mem_zip hrn).1
  have hsub' : Cl r.1 (Im r.1 S') ⊆ insert (v &&& r.1) (Cl r.1 (Im r.1 S)) := by
    intro x hx
    rcases mem_ClIm.1 hx with ⟨w, hw, rfl⟩ | h0 | h1
    · rcases Finset.mem_insert.1 (hsub hw) with rfl | hw'
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (mem_ClIm.2 (Or.inl ⟨w, hw', rfl⟩))
    · exact Set.mem_insert_of_mem _ (Or.inr (Or.inl h0))
    · exact Set.mem_insert_of_mem _ (Or.inr (Or.inr h1))
  simp only
  split_ifs with htr
  · have hvin : v &&& r.1 ∈ Cl r.1 (Im r.1 S) := by
      simp only [trivz, Bool.or_eq_true, Nat.beq_eq, List.any_eq_true] at htr
      rcases htr with (h0 | h1) | ⟨w, hw, hwe⟩
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr h1)
      · exact mem_ClIm.2 (Or.inl ⟨w, by rw [← hl]; exact List.mem_toFinset.2 hw, hwe⟩)
    refine hB _ hrn q (hr.mono le_rfl ?_)
    intro x hx
    rcases hsub' hx with rfl | hx'
    · exact hvin
    · exact hx'
  · have h2 := hB _ hrn (q + 1) (hstep r hrR q (hr.mono le_rfl hsub'))
    simpa [Nat.add_assoc, Nat.add_comm 1] using h2

theorem czc_card {z : ℕ} {l : List ℕ} {S : Finset ℕ} (hl : l.Nodup) (hS : l.toFinset = S) :
    czc z l = (S.filter fun w => cstz z w = true).card := by
  rw [← hS, ← List.toFinset_filter, List.toFinset_card_of_nodup (hl.filter _), czc, List.countP_eq_length_filter]

theorem bok_ok {m T k t : ℕ} {u : Bool} {R : List (ℕ × ℕ)} {nz l : List ℕ} {B : Finset ℕ}
    (hRF : RF m T u R B) (hB : BInv T u R nz l.toFinset B) (hl : l.Nodup) (htu : t = 0 ∨ u = true)
    (hF : Fr m T (k + 1) t l.toFinset) (hmin : ∀ q < k + 1, ¬ Rch m T u q (Cl m l.toFinset)) :
    bok R (k + 1) l nz = true := by
  rw [bok, List.all_eq_true]
  intro e he
  have hrR : e.1 ∈ R := (List.of_mem_zip he).1
  obtain ⟨hL, hz, himp⟩ := hRF e.1 hrR
  have hT0 : T &&& e.1.1 ≠ 0 := by
    intro h; exact himp 0 (by omega) (.fin (by rw [h]; exact Or.inr (Or.inl rfl)))
  have hT1 : T &&& e.1.1 ≠ e.1.1 := by
    intro h; exact himp 0 (by omega) (.fin (by rw [h]; exact Or.inr (Or.inr rfl)))
  obtain ⟨q, hq, hr⟩ := proj hz hT0 hT1 htu hF hmin
  have h2 := hB.2 e he q hr
  have h3 : e.1.2 ≤ q + e.2 := by
    by_contra hlt; exact himp _ (by omega) h2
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

theorem srch_sound {m T zers : ℕ} {ones : List ℕ} {u : Bool} {R : List (ℕ × ℕ)} {B : Finset ℕ}
    (hT1 : ∀ p ∈ ones, T.testBit p = true)
    (hT0 : ∀ q, zers.testBit q = true → T.testBit q = false)
    (hm1 : u = true → ∀ p ∈ ones, m.testBit p = true)
    (hm0 : u = true → ∀ q, zers.testBit q = true → m.testBit q = true)
    (hRF : RF m T u R B) :
    ∀ (k t : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ), (t = 0 ∨ u = true) → l.Nodup →
      srch m T ones zers R k t l pr nz = true → Inv m T k t l.toFinset pr → BInv T u R nz l.toFinset B →
      ¬ (Fr m T k t l.toFinset ∧ ∀ q < k, ¬ Rch m T u q (Cl m l.toFinset)) := by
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
    intro t l pr nz htu hl hs hinv hB ⟨hF, hmin⟩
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
      have hsz := fr_size htu hF hmin
      rw [List.toFinset_card_of_nodup hl] at hsz
      have e2 : srch m T ones zers R 2 0 l pr nz = srch2 T l := rfl
      rw [e2] at hs
      unfold Fr at hF
      rcases hF with ⟨s, a, U, ht, _, _⟩ | ⟨d1, a1, b1, U1, hab1, hlS, hF1⟩
      · omega
      · have hmin1 : ¬Rch m T u 0 (Cl m (insert (bop d1 a1 b1) U1)) :=
          (fresh_two htu (by simpa [← hlS] using hmin) hF1).2 0 Nat.zero_lt_one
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
    have hsz := fr_size htu hF hmin
    rw [List.toFinset_card_of_nodup hl] at hsz
    have hcv : (if Nat.beq t 0 then !(covM l T zers) else !(sepS ones zers m l)) = false := by
      by_cases ht : t = 0
      · subst ht
        have hc1 : covM l T zers = true := by
          apply covM_ok
          intro p q hp hq
          obtain ⟨w, hw, hp', hq'⟩ := fr_covM hT0 hF p q hp hq
          exact ⟨w, List.mem_toFinset.1 hw, hp', hq'⟩
        simp [hc1]
      · have hu : u = true := htu.resolve_left ht
        have hc2 : sepS ones zers m l = true := by
          apply sepS_ok (hm0 hu)
          intro p hp q hq
          obtain ⟨w, hw, hne⟩ := fr_sepS hT1 hT0 (hm1 hu) (hm0 hu) hF p hp q hq
          exact ⟨w, List.mem_toFinset.1 hw, hne⟩
        simp [Nat.beq_eq, ht, hc2]
    have hbk : bok R (k + 1) l nz = true := bok_ok hRF hB hl htu hF hmin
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
      refine (hFr.rch ?_).mono le_rfl ?_
      · rcases htu with h | h
        · left; simp only [dt] at hdt1 ⊢; split_ifs at hdt1 ⊢ <;> omega
        · right; exact h
      · intro x hx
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
      have hu : u = true := htu.resolve_left (Nat.succ_ne_zero s)
      have e2 : insert a1 (insert a1 U) = insert a1 U := Finset.insert_eq_of_mem (Finset.mem_insert_self a1 U)
      rw [e2] at hS
      simp only [Nat.add_sub_cancel] at hF1 hinv1
      have hmv : mvv m 2 a1 a1 = a1 ^^^ m := by simp [mvv]
      rw [hmv] at hF1
      rw [hS] at hmin hB
      have hmem : ∀ x, x ∈ l ↔ x = a1 ∨ x ∈ U := by
        intro x; rw [← List.mem_toFinset, hS, Finset.mem_insert]
      have ha : a1 ∈ l := (hmem a1).2 (Or.inl rfl)
      obtain ⟨hv, hm'⟩ := fresh_neg hu hmin hF1
      have hnw : nw m (a1 ^^^ m) l = true := nw_ok hS hv
      have hvl : a1 ^^^ m ∉ l := fun h => hv (Or.inl (by rw [← hS]; exact List.mem_toFinset.2 h))
      have K := mem_kN (k := k) (t := s) (R := R) (nz := nz) ha hnw hal
      obtain ⟨c, hc1, hc2, hcmem⟩ := pick1
        (R := fun c => c ∈ [(a1 ^^^ m) :: rmv a1 a1 l, (a1 ^^^ m) :: a1 :: rmv a1 a1 l])
        hl hmem hvl (by simp) (by simp)
      have hszc : c.length + s ≤ k + 1 := by
        have h1 := fr_size (Or.inr hu) hF1 hm'
        rwa [← hc2, List.toFinset_card_of_nodup hc1] at h1
      have hc3 := K c hcmem hszc
      have hB' : BInv T u R (upd R (a1 ^^^ m) l nz) c.toFinset B := by
        refine binv_child hB hS ?_ ?_
        · rw [hc2]; intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
        · intro e he q hr
          obtain ⟨_, hz, _⟩ := hRF e he
          refine .neg hu (a1 &&& e.1) (mem_ClIm.2 (Or.inl ⟨a1, Finset.mem_insert_self a1 U, rfl⟩)) ?_
          rw [← and_xm hz]; exact hr
      refine ih s c (a1 ^^^ m, 2, a1, a1) _ (Or.inr hu) hc1 (hs _ hc3) ?_ hB'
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
      obtain ⟨hv, hm'⟩ := fresh_two htu hmin hF1
      have hnw : nw m (bop (decide (d1 = 1)) a1 b1) l = true := nw_ok hS hv
      have hvl : bop (decide (d1 = 1)) a1 b1 ∉ l :=
        fun h => hv (Or.inl (by rw [← hS]; exact List.mem_toFinset.2 h))
      have hdc : (if decide (d1 = 1) then 1 else 0) = d1 := by
        by_cases h1 : d1 = 1 <;> simp [h1] <;> omega
      have hal' : alw pr (if decide (d1 = 1) then 1 else 0) a1 b1 = true := by rw [hdc]; exact hal
      have K := mem_kB (k := k) (t := t) (R := R) (nz := nz) ha hb hab hnw hal'
      rw [hdc] at K
      obtain ⟨c, hc1, hc2, hcmem⟩ := pick2
        (R := fun c => c ∈ [bop (decide (d1 = 1)) a1 b1 :: rmv a1 b1 l,
          bop (decide (d1 = 1)) a1 b1 :: a1 :: rmv a1 b1 l,
          bop (decide (d1 = 1)) a1 b1 :: b1 :: rmv a1 b1 l,
          bop (decide (d1 = 1)) a1 b1 :: a1 :: b1 :: rmv a1 b1 l])
        hab' hl hmem hvl (by simp) (by simp) (by simp) (by simp)
      have hszc : c.length + t ≤ k + 1 := by
        have h1 := fr_size htu hF1 hm'
        rwa [← hc2, List.toFinset_card_of_nodup hc1] at h1
      have hc3 := K c hcmem hszc
      have hB' : BInv T u R (upd R (bop (decide (d1 = 1)) a1 b1) l nz) c.toFinset B := by
        refine binv_child hB hS ?_ ?_
        · rw [hc2]; intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (by simp [hx])
        · intro e he q hr
          refine .two (decide (d1 = 1)) (a1 &&& e.1) (b1 &&& e.1)
            (mem_ClIm.2 (Or.inl ⟨a1, by simp, rfl⟩)) (mem_ClIm.2 (Or.inl ⟨b1, by simp, rfl⟩)) ?_
          rw [← and_bop]; exact hr
      refine ih t c (bop (decide (d1 = 1)) a1 b1, d1, a1, b1) _ htu hc1 (hs _ hc3) ?_ hB'
        ⟨by rw [hc2]; exact hF1, by rw [hc2]; exact hm'⟩
      rw [hc2, ← hmv]; exact hinv1

theorem imp_of_chk {m T zers L : ℕ} {ones : List ℕ} {u : Bool} {R : List (ℕ × ℕ)} {b : List ℕ}
    (hT1 : ∀ p ∈ ones, T.testBit p = true)
    (hT0 : ∀ q, zers.testBit q = true → T.testBit q = false)
    (hm1 : u = true → ∀ p ∈ ones, m.testBit p = true)
    (hm0 : u = true → ∀ q, zers.testBit q = true → m.testBit q = true)
    (hb : b.Nodup) (h0 : 0 ∈ b) (hmb : m ∈ b) (hRF : RF m T u R b.toFinset)
    (hc : (jobs0 R b L u).all (sJ m T ones zers R) = true) :
    ∀ q < L, ¬ Rch m T u q (Cl m b.toFinset) := by
  intro q hq hr
  haveI := Classical.decPred (fun q => Rch m T u q (Cl m b.toFinset))
  obtain ⟨q0, hq0, hr0, hmin⟩ : ∃ q0 ≤ q, Rch m T u q0 (Cl m b.toFinset) ∧
      ∀ q' < q0, ¬ Rch m T u q' (Cl m b.toFinset) :=
    have hex : ∃ q, Rch m T u q (Cl m b.toFinset) := ⟨q, hr⟩
    ⟨Nat.find hex, Nat.find_min' hex hr, Nat.find_spec hex, fun q' h => Nat.find_min hex h⟩
  obtain ⟨k, hk, t, S0, hS0, hF, htu⟩ := hr0.fr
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
  have hmn : ∀ q' < k, ¬ Rch m T u q' (Cl m S0) :=
    fun q' hq' h' => hmin q' (by omega) (h'.mono le_rfl hsub)
  have hl : b.filter (fun x => decide (x ∈ S0)) ∈ subs b := filter_subs _ b
  have hnd : (b.filter (fun x => decide (x ∈ S0))).Nodup := hb.filter _
  have hlS : (b.filter (fun x => decide (x ∈ S0))).toFinset = S0 := by
    ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hSb x h, h⟩⟩
  rw [List.all_eq_true] at hc
  have ht' : t ∈ (if u then List.range (k + 1) else [0]) := by
    cases u with
    | true => exact List.mem_range.2 (by have := fr_t hF; omega)
    | false =>
      have : t = 0 := htu.resolve_right (by simp)
      simp [this]
  have hJ : (k, t, b.filter (fun x => decide (x ∈ S0)), ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)),
      R.map fun _ => 0) ∈ jobs0 R b L u :=
    List.mem_flatMap.2 ⟨_, hl, List.mem_flatMap.2 ⟨k, List.mem_range.2 (by omega), List.mem_map.2 ⟨t, ht', rfl⟩⟩⟩
  have h3 := hc _ hJ
  have hB : BInv T u R (R.map fun _ => 0) (b.filter (fun x => decide (x ∈ S0))).toFinset b.toFinset := by
    apply binv_root; rw [hlS]; intro x hx; exact List.mem_toFinset.2 (hSb x hx)
  exact srch_sound hT1 hT0 hm1 hm0 hRF k t _ _ _ htu hnd h3 (fun h => absurd rfl h) hB
    ⟨by rw [hlS]; exact hF, by rw [hlS]; exact hmn⟩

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

theorem fr_no_const {m T : ℕ} {u : Bool} (hT0 : T ≠ 0) (hTm : T ≠ m) :
    ∀ {k t : ℕ} {S : Finset ℕ}, (t = 0 ∨ u = true) → Fr m T k t S → (∀ w ∈ S, w &&& m = w) →
      (∀ q < k, ¬ Rch m T u q (Cl m S)) → 0 ∉ S ∧ m ∉ S := by
  intro k t S htu hF
  refine Fr.rec' (M := fun k t S => (t = 0 ∨ u = true) → (∀ w ∈ S, w &&& m = w) →
      (∀ q < k, ¬ Rch m T u q (Cl m S)) → 0 ∉ S ∧ m ∉ S) ?_ ?_ ?_ k t S hF htu
  · intro _ _ _
    simp [hT0.symm, hTm.symm]
  · intro k t U a hF' ih htu hwm hmin
    have hu : u = true := htu.resolve_left (Nat.succ_ne_zero t)
    obtain ⟨hv, hm'⟩ := fresh_neg hu hmin hF'
    have hwm' : ∀ w ∈ insert (a ^^^ m) U, w &&& m = w := by
      intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact and_xm_self (hwm a (by simp))
      · exact hwm w (Finset.mem_insert_of_mem hw)
    obtain ⟨h0U, hmU⟩ := ih (Or.inr hu) hwm' hm'
    have ha0 : a ≠ 0 := by
      intro ha; apply hv; rw [ha]; simp [mem_Cl]
    have ham : a ≠ m := by
      intro ha; apply hv; rw [ha]; simp [mem_Cl]
    have h0u : 0 ∉ U := fun h => h0U (Finset.mem_insert_of_mem h)
    have hmu : m ∉ U := fun h => hmU (Finset.mem_insert_of_mem h)
    exact ⟨by simp [ha0.symm, h0u], by simp [ham.symm, hmu]⟩
  · intro k t U d a b _ hF' ih htu hwm hmin
    obtain ⟨hv, hm'⟩ := fresh_two htu hmin hF'
    have hwm' : ∀ w ∈ insert (bop d a b) U, w &&& m = w := by
      intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · rw [and_bop, hwm a (by simp), hwm b (by simp)]
      · exact hwm w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
    obtain ⟨h0U, hmU⟩ := ih htu hwm' hm'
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

theorem imp_of_chkR {m T zers L : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)} {b : List ℕ}
    (hT1 : ∀ p ∈ ones, T.testBit p = true)
    (hT0 : ∀ q, zers.testBit q = true → T.testBit q = false)
    (hTne0 : T ≠ 0) (hTnem : T ≠ m) (hbm : ∀ w ∈ b, w &&& m = w)
    (hb : b.Nodup) (h0 : 0 ∈ b) (hmb : m ∈ b) (hRF : RF m T false R b.toFinset)
    (hc : (jobs0R ones zers m R b L).all (sJ m T ones zers R) = true) :
    ∀ q < L, ¬ Rch m T false q (Cl m b.toFinset) := by
  intro q hq hr
  haveI := Classical.decPred (fun q => Rch m T false q (Cl m b.toFinset))
  obtain ⟨q0, hq0, hr0, hmin⟩ : ∃ q0 ≤ q, Rch m T false q0 (Cl m b.toFinset) ∧
      ∀ q' < q0, ¬ Rch m T false q' (Cl m b.toFinset) :=
    have hex : ∃ q, Rch m T false q (Cl m b.toFinset) := ⟨q, hr⟩
    ⟨Nat.find hex, Nat.find_min' hex hr, Nat.find_spec hex, fun q' h => Nat.find_min hex h⟩
  obtain ⟨k, hk, t, S0, hS0, hF, htu⟩ := hr0.fr
  have ht0 : t = 0 := htu.resolve_right (by simp)
  subst ht0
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
  have hmn : ∀ q' < k, ¬ Rch m T false q' (Cl m S0) :=
    fun q' hq' h' => hmin q' (by omega) (h'.mono le_rfl hsub)
  have h0m : 0 ∉ S0 ∧ m ∉ S0 :=
    fr_no_const hTne0 hTnem (Or.inl rfl) hF (fun w hw => hbm w (hSb w hw)) hmn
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
  have hB : BInv T false R (R.map fun _ => 0)
      (reqOf ones zers m b ++ (optOf ones zers m b).filter (fun x => decide (x ∈ S0))).toFinset b.toFinset := by
    apply binv_root; rw [hlS]; intro x hx; exact List.mem_toFinset.2 (hSb x hx)
  exact srch_sound hT1 hT0 (fun h => by simp at h) (fun h => by simp at h) hRF k 0 _ _ _
    (Or.inl rfl) hnd h3 (fun h => absurd rfl h) hB ⟨by rw [hlS]; exact hF, by rw [hlS]; exact hmn⟩

theorem imp_of_chkN {m T zers L : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)} {b : List ℕ}
    (hT1 : ∀ p ∈ ones, T.testBit p = true)
    (hT0 : ∀ q, zers.testBit q = true → T.testBit q = false)
    (hm1 : ∀ p ∈ ones, m.testBit p = true)
    (hm0 : ∀ q, zers.testBit q = true → m.testBit q = true)
    (hTne0 : T ≠ 0) (hTnem : T ≠ m) (hbm : ∀ w ∈ b, w &&& m = w)
    (hb : b.Nodup) (h0 : 0 ∈ b) (hmb : m ∈ b) (hRF : RF m T true R b.toFinset)
    (hc : (jobs0N ones zers m R b L).all (sJ m T ones zers R) = true) :
    ∀ q < L, ¬ Rch m T true q (Cl m b.toFinset) := by
  intro q hq hr
  haveI := Classical.decPred (fun q => Rch m T true q (Cl m b.toFinset))
  obtain ⟨q0, hq0, hr0, hmin⟩ : ∃ q0 ≤ q, Rch m T true q0 (Cl m b.toFinset) ∧
      ∀ q' < q0, ¬ Rch m T true q' (Cl m b.toFinset) :=
    have hex : ∃ q, Rch m T true q (Cl m b.toFinset) := ⟨q, hr⟩
    ⟨Nat.find hex, Nat.find_min' hex hr, Nat.find_spec hex, fun q' h => Nat.find_min hex h⟩
  obtain ⟨k, hk, t, S0, hS0, hF, htu⟩ := hr0.fr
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
  have hmn : ∀ q' < k, ¬ Rch m T true q' (Cl m S0) :=
    fun q' hq' h' => hmin q' (by omega) (h'.mono le_rfl hsub)
  have h0m : 0 ∉ S0 ∧ m ∉ S0 :=
    fr_no_const hTne0 hTnem htu hF (fun w hw => hbm w (hSb w hw)) hmn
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
  have hsep : sepS ones zers m l = true := by
    apply sepS_ok hm0
    intro p hp q' hq'
    obtain ⟨w, hwS, hne⟩ := fr_sepS hT1 hT0 hm1 hm0 hF p hp q' hq'
    exact ⟨w, List.mem_toFinset.1 (hlS ▸ hwS), hne⟩
  have hsz : S0.card + t ≤ k + 1 := fr_size htu hF hmn
  have hlen_l : l.length = S0.card := by rw [← List.toFinset_card_of_nodup hnd, hlS]
  have hl_mem : l ∈ (subs (bnc m b)).filter (fun l => Nat.ble l.length L && sepS ones zers m l) := by
    refine List.mem_filter.2 ⟨filter_subs _ _, ?_⟩
    simp only [Bool.and_eq_true, Nat.ble_eq]
    exact ⟨by omega, hsep⟩
  have ht' : t ∈ (List.range (k + 1)).filter (fun t => Nat.ble (l.length + t) (k + 1)) := by
    refine List.mem_filter.2 ⟨List.mem_range.2 (by have := fr_t hF; omega), ?_⟩
    simp only [Nat.ble_eq]
    omega
  rw [List.all_eq_true] at hc
  have hJ : (k, t, l, ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), R.map fun _ => 0) ∈ jobs0N ones zers m R b L :=
    List.mem_flatMap.2 ⟨l, hl_mem, List.mem_flatMap.2 ⟨k, List.mem_range.2 (by omega), List.mem_map.2 ⟨t, ht', rfl⟩⟩⟩
  have h3 := hc _ hJ
  have hB : BInv T true R (R.map fun _ => 0) l.toFinset b.toFinset := by
    apply binv_root; rw [hlS]; intro x hx; exact List.mem_toFinset.2 (hSb x hx)
  exact srch_sound hT1 hT0 (fun _ => hm1) (fun _ => hm0) hRF k t l _ _ htu hnd h3
    (fun h => absurd rfl h) hB ⟨by rw [hlS]; exact hF, by rw [hlS]; exact hmn⟩

theorem rf_filter {m T : ℕ} {u : Bool} {R : List (ℕ × ℕ)} {B : Finset ℕ}
    (p : ℕ × ℕ → Bool) (hRF : RF m T u R B) : RF m T u (R.filter p) B :=
  fun e he => hRF e (List.mem_filter.1 he).1

theorem rf_append {m T : ℕ} {u : Bool} {A C : List (ℕ × ℕ)} {B : Finset ℕ}
    (hA : RF m T u A B) (hC : RF m T u C B) : RF m T u (A ++ C) B :=
  fun e he => (List.mem_append.1 he).elim (hA e) (hC e)

theorem rf_sub {m T z : ℕ} {u : Bool} {R : List (ℕ × ℕ)} {B : Finset ℕ}
    (hRF : RF m T u R B) (hb : Finset ℕ) (heq : hb = Im z B) :
    RF z (T &&& z) u (R.filter fun r => decide (r.1 &&& z = r.1)) hb := by
  intro r hr
  simp only [List.mem_filter, decide_eq_true_eq] at hr
  obtain ⟨hL, _, himp⟩ := hRF r hr.1
  have hrz : z &&& r.1 = r.1 := by rw [Nat.land_comm]; exact hr.2
  refine ⟨hL, hr.2, ?_⟩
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
  rw [hT, hIm]
  exact himp

def nv (m : ℕ) : GateOp → List ℕ → ℕ
  | .and, l => l.foldr (fun x acc => x &&& acc) m
  | .or, l => l.foldr (fun x acc => x ||| acc) 0
  | .not, l => l.headD 0 ^^^ m
  | _, _ => 0

def sim (m : ℕ) (gs : List Gate) (w : List ℕ) : List ℕ :=
  gs.foldl (fun w g => w ++ [nv m g.op (g.inputs.map fun i => w.getD i 0)]) w

def Ok (u : Bool) (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 ∧
    (g.op = GateOp.not → u = true)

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

theorem sim_bit {m j : ℕ} {u : Bool} (hm : m.testBit j = true) : ∀ (gs : List Gate) (w : List ℕ),
    (∀ g ∈ gs, Ok u g) →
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

theorem sim_rch {m T L : ℕ} {u : Bool} (hm : m = 2 ^ L - 1) : ∀ (gs : List Gate) (w : List ℕ) (S : Set ℕ),
    (∀ g ∈ gs, Ok u g) → (∀ x ∈ w, x ∈ S) → (∀ x ∈ w, x < 2 ^ L) → 0 ∈ S → m ∈ S →
    (∃ i, (sim m gs w).getD i 0 = T) → Rch m T u gs.length S := by
  have hmL : m < 2 ^ L := by rw [hm]; exact Nat.sub_lt (Nat.two_pow_pos L) Nat.one_pos
  have hand : ∀ x, x < 2 ^ L → x &&& m = x := by
    intro x hx; rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]
  intro gs
  induction gs with
  | nil =>
    intro w S _ hw _ h0 _ hT
    obtain ⟨i, hi⟩ := hT
    refine .fin ?_
    rw [← hi]
    exact getD_P hw h0 i
  | cons g gs ih =>
    intro w S hg hw hwl h0 hmS hT
    have hg' : ∀ g' ∈ gs, Ok u g' := fun g' h' => hg g' (List.mem_cons_of_mem _ h')
    have hrd : ∀ i, w.getD i 0 ∈ S := getD_P hw h0
    have hrl : ∀ i, w.getD i 0 < 2 ^ L := getD_P hwl (Nat.two_pow_pos L)
    have key : ∀ v, v = nv m g.op (g.inputs.map fun i => w.getD i 0) →
        (v ∈ S → Rch m T u (g :: gs).length S) ∧ Rch m T u gs.length (insert v S) := by
      intro v hv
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
        refine (ih (w ++ [v]) S hg' ?_ hwl' h0 hmS hT').mono (by simp) le_rfl
        intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact hvS
      · refine ih (w ++ [v]) (insert v S) hg' ?_ hwl' (Or.inr h0) (Or.inr hmS) hT'
        intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr (hw x hx)
        · exact Or.inl rfl
    obtain ⟨hop, hlen, hnot⟩ := hg g List.mem_cons_self
    obtain ⟨o, ins⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    simp only at hlen hnot
    have hlen' : (List.length gs) + 1 = (⟨o, ins⟩ :: gs : List Gate).length := rfl
    rcases hop with rfl | rfl | rfl
    · match ins, hlen with
      | [], _ => exact (key m (by simp [nv])).1 hmS
      | [i], _ =>
        have e : nv m .and ([i].map fun i => w.getD i 0) = w.getD i 0 := by
          simp only [nv, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          exact hand _ (hrl i)
        exact (key _ e.symm).1 (hrd i)
      | [i, j], _ =>
        have e : nv m .and ([i, j].map fun i => w.getD i 0) = bop false (w.getD i 0) (w.getD j 0) := by
          simp only [nv, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, bop]
          rw [hand _ (hrl j)]; simp
        rw [← hlen']
        exact .two false _ _ (hrd i) (hrd j) (key _ e.symm).2
      | _ :: _ :: _ :: _, h => simp at h
    · match ins, hlen with
      | [], _ => exact (key 0 (by simp [nv])).1 h0
      | [i], _ =>
        have e : nv m .or ([i].map fun i => w.getD i 0) = w.getD i 0 := by
          simp [nv]
        exact (key _ e.symm).1 (hrd i)
      | [i, j], _ =>
        have e : nv m .or ([i, j].map fun i => w.getD i 0) = bop true (w.getD i 0) (w.getD j 0) := by
          simp [nv, bop]
        rw [← hlen']
        exact .two true _ _ (hrd i) (hrd j) (key _ e.symm).2
      | _ :: _ :: _ :: _, h => simp at h
    · match ins, hlen with
      | [], _ => exact (key m (by simp [nv])).1 hmS
      | i :: r, _ =>
        have e : nv m .not ((i :: r).map fun i => w.getD i 0) = w.getD i 0 ^^^ m := by simp [nv]
        rw [← hlen']
        exact .neg (hnot rfl) _ (hrd i) (key _ e.symm).2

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

def TAB : ℕ := 10789095
def AF (i : Fin 5) (j : Fin 5) : Bool := Nat.testBit TAB (5 * i.val + j.val)
def mm : ℕ := 2 ^ 25 - 1
def TT : ℕ := TAB
def ones : List ℕ := (List.range 25).filter fun p => TAB.testBit p
def zers : ℕ := mm ^^^ TT
def xs : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]
def base : List ℕ := xs ++ [0, mm]

def RL0 : List (ℕ × ℕ) := [(12582924, 3), (393228, 3), (9437193, 3), (393600, 3), (328000, 3), (9504, 3), (10560, 3), (10250, 3), (9225, 3), (327690, 3), (12300, 3), (12583296, 3), (9437472, 3), (19942419, 4), (19943008, 4), (23789590, 4), (23790272, 4)]
def RL1 : List (ℕ × ℕ) := [(28115776, 5), (27289626, 5), (27290432, 5), (28114970, 5), (11545611, 6), (439309, 6), (15138830, 6), (11545952, 6), (15139264, 6), (11534699, 5), (14680526, 5), (11627, 4), (459214, 4)]
def RL2 : List (ℕ × ℕ) := [(32441280, 7), (28340064, 7), (32440350, 7), (28339227, 7), (15139278, 7), (11545963, 7)]
def RL3 : List (ℕ × ℕ) := [(32441310, 8), (28340091, 8)]
def RR : List (ℕ × ℕ) := RL0 ++ RL1 ++ RL2 ++ RL3

def onesZ (z : ℕ) : List ℕ := ones.filter fun p => z.testBit p
def bz (z : ℕ) : List ℕ := (base.map fun w => w &&& z).dedup
def rok (e : ℕ × ℕ) : Bool :=
  decide (1 ≤ e.2) && decide (e.1 &&& mm = e.1) && !decide (TT &&& e.1 ∈ bz e.1) &&
    !decide (TT &&& e.1 = 0) && !decide (TT &&& e.1 = e.1)

def subJ (Rp Rc : List (ℕ × ℕ)) :
    List ((ℕ × ℕ) × List (ℕ × ℕ) × (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)) :=
  Rc.flatMap fun e =>
    let Rf := Rp.filter fun r => decide (r.1 &&& e.1 = r.1)
    ((jobs0N (onesZ e.1) (zers &&& e.1) e.1 Rf (bz e.1) e.2).filter
      fun j => !(skipJ e.1 (TT &&& e.1) (onesZ e.1) (zers &&& e.1) Rf j)).map fun j => (e, Rf, j)

def sR (x : (ℕ × ℕ) × List (ℕ × ℕ) × (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)) : Bool :=
  sJ x.1.1 (TT &&& x.1.1) (onesZ x.1.1) (zers &&& x.1.1) x.2.1 x.2.2

def J0all : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  jobs0N ones zers mm RR base (10)

def J0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  J0all.filter fun j => !(skipJ mm TT ones zers RR j)

def ones_lit_0_0 : List ℕ := [2, 23]
def RL_lit_0_0 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_0 : List ℕ := [12, 12582912, 4194308, 8388616, 0, 12582924]
def EJ_0_0 := exN 12582924 8388612 ones_lit_0_0 4194312 RL_lit_0_0 0
  ((jobs0N ones_lit_0_0 4194312 12582924 RL_lit_0_0 bz_lit_0_0 3).filter
    fun j => !(skipJ 12582924 8388612 ones_lit_0_0 4194312 RL_lit_0_0 j))
def ones_lit_0_1 : List ℕ := [2, 18]
def RL_lit_0_1 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_1 : List ℕ := [12, 393216, 131076, 262152, 0, 393228]
def EJ_0_1 := exN 393228 262148 ones_lit_0_1 131080 RL_lit_0_1 0
  ((jobs0N ones_lit_0_1 131080 393228 RL_lit_0_1 bz_lit_0_1 3).filter
    fun j => !(skipJ 393228 262148 ones_lit_0_1 131080 RL_lit_0_1 j))
def ones_lit_0_2 : List ℕ := [0, 23]
def RL_lit_0_2 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_2 : List ℕ := [9, 9437184, 1048577, 8388616, 0, 9437193]
def EJ_0_2 := exN 9437193 8388609 ones_lit_0_2 1048584 RL_lit_0_2 0
  ((jobs0N ones_lit_0_2 1048584 9437193 RL_lit_0_2 bz_lit_0_2 3).filter
    fun j => !(skipJ 9437193 8388609 ones_lit_0_2 1048584 RL_lit_0_2 j))
def ones_lit_0_3 : List ℕ := [7, 18]
def RL_lit_0_3 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_3 : List ℕ := [384, 393216, 131200, 262400, 0, 393600]
def EJ_0_3 := exN 393600 262272 ones_lit_0_3 131328 RL_lit_0_3 0
  ((jobs0N ones_lit_0_3 131328 393600 RL_lit_0_3 bz_lit_0_3 3).filter
    fun j => !(skipJ 393600 262272 ones_lit_0_3 131328 RL_lit_0_3 j))
def ones_lit_0_4 : List ℕ := [6, 18]
def RL_lit_0_4 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_4 : List ℕ := [320, 327680, 65600, 262400, 0, 328000]
def EJ_0_4 := exN 328000 262208 ones_lit_0_4 65792 RL_lit_0_4 0
  ((jobs0N ones_lit_0_4 65792 328000 RL_lit_0_4 bz_lit_0_4 3).filter
    fun j => !(skipJ 328000 262208 ones_lit_0_4 65792 RL_lit_0_4 j))
def ones_lit_0_5 : List ℕ := [5, 13]
def RL_lit_0_5 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_5 : List ℕ := [288, 9216, 1056, 8448, 0, 9504]
def EJ_0_5 := exN 9504 8224 ones_lit_0_5 1280 RL_lit_0_5 0
  ((jobs0N ones_lit_0_5 1280 9504 RL_lit_0_5 bz_lit_0_5 3).filter
    fun j => !(skipJ 9504 8224 ones_lit_0_5 1280 RL_lit_0_5 j))
def ones_lit_0_6 : List ℕ := [6, 13]
def RL_lit_0_6 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_6 : List ℕ := [320, 10240, 2112, 8448, 0, 10560]
def EJ_0_6 := exN 10560 8256 ones_lit_0_6 2304 RL_lit_0_6 0
  ((jobs0N ones_lit_0_6 2304 10560 RL_lit_0_6 bz_lit_0_6 3).filter
    fun j => !(skipJ 10560 8256 ones_lit_0_6 2304 RL_lit_0_6 j))
def ones_lit_0_7 : List ℕ := [1, 13]
def RL_lit_0_7 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_7 : List ℕ := [10, 10240, 2050, 8200, 0, 10250]
def EJ_0_7 := exN 10250 8194 ones_lit_0_7 2056 RL_lit_0_7 0
  ((jobs0N ones_lit_0_7 2056 10250 RL_lit_0_7 bz_lit_0_7 3).filter
    fun j => !(skipJ 10250 8194 ones_lit_0_7 2056 RL_lit_0_7 j))
def ones_lit_0_8 : List ℕ := [0, 13]
def RL_lit_0_8 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_8 : List ℕ := [9, 9216, 1025, 8200, 0, 9225]
def EJ_0_8 := exN 9225 8193 ones_lit_0_8 1032 RL_lit_0_8 0
  ((jobs0N ones_lit_0_8 1032 9225 RL_lit_0_8 bz_lit_0_8 3).filter
    fun j => !(skipJ 9225 8193 ones_lit_0_8 1032 RL_lit_0_8 j))
def ones_lit_0_9 : List ℕ := [1, 18]
def RL_lit_0_9 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_9 : List ℕ := [10, 327680, 65538, 262152, 0, 327690]
def EJ_0_9 := exN 327690 262146 ones_lit_0_9 65544 RL_lit_0_9 0
  ((jobs0N ones_lit_0_9 65544 327690 RL_lit_0_9 bz_lit_0_9 3).filter
    fun j => !(skipJ 327690 262146 ones_lit_0_9 65544 RL_lit_0_9 j))
def ones_lit_0_10 : List ℕ := [2, 13]
def RL_lit_0_10 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_10 : List ℕ := [12, 12288, 4100, 8200, 0, 12300]
def EJ_0_10 := exN 12300 8196 ones_lit_0_10 4104 RL_lit_0_10 0
  ((jobs0N ones_lit_0_10 4104 12300 RL_lit_0_10 bz_lit_0_10 3).filter
    fun j => !(skipJ 12300 8196 ones_lit_0_10 4104 RL_lit_0_10 j))
def ones_lit_0_11 : List ℕ := [7, 23]
def RL_lit_0_11 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_11 : List ℕ := [384, 12582912, 4194432, 8388864, 0, 12583296]
def EJ_0_11 := exN 12583296 8388736 ones_lit_0_11 4194560 RL_lit_0_11 0
  ((jobs0N ones_lit_0_11 4194560 12583296 RL_lit_0_11 bz_lit_0_11 3).filter
    fun j => !(skipJ 12583296 8388736 ones_lit_0_11 4194560 RL_lit_0_11 j))
def ones_lit_0_12 : List ℕ := [5, 23]
def RL_lit_0_12 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_12 : List ℕ := [288, 9437184, 1048608, 8388864, 0, 9437472]
def EJ_0_12 := exN 9437472 8388640 ones_lit_0_12 1048832 RL_lit_0_12 0
  ((jobs0N ones_lit_0_12 1048832 9437472 RL_lit_0_12 bz_lit_0_12 3).filter
    fun j => !(skipJ 9437472 8388640 ones_lit_0_12 1048832 RL_lit_0_12 j))
def ones_lit_0_13 : List ℕ := [0, 1, 21]
def RL_lit_0_13 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_13 : List ℕ := [19, 19456, 19922944, 1049601, 2099202, 16793616, 0, 19942419]
def EJ_0_13 := exN 19942419 2097155 ones_lit_0_13 17845264 RL_lit_0_13 0
  ((jobs0N ones_lit_0_13 17845264 19942419 RL_lit_0_13 bz_lit_0_13 4).filter
    fun j => !(skipJ 19942419 2097155 ones_lit_0_13 17845264 RL_lit_0_13 j))
def ones_lit_0_14 : List ℕ := [5, 6, 21]
def RL_lit_0_14 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_14 : List ℕ := [608, 19456, 19922944, 1049632, 2099264, 16794112, 0, 19943008]
def EJ_0_14 := exN 19943008 2097248 ones_lit_0_14 17845760 RL_lit_0_14 0
  ((jobs0N ones_lit_0_14 17845760 19943008 RL_lit_0_14 bz_lit_0_14 4).filter
    fun j => !(skipJ 19943008 2097248 ones_lit_0_14 17845760 RL_lit_0_14 j))
def ones_lit_0_15 : List ℕ := [1, 2, 21]
def RL_lit_0_15 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_15 : List ℕ := [22, 720896, 23068672, 2162690, 4325380, 17301520, 0, 23789590]
def EJ_0_15 := exN 23789590 2097158 ones_lit_0_15 21692432 RL_lit_0_15 0
  ((jobs0N ones_lit_0_15 21692432 23789590 RL_lit_0_15 bz_lit_0_15 4).filter
    fun j => !(skipJ 23789590 2097158 ones_lit_0_15 21692432 RL_lit_0_15 j))
def ones_lit_0_16 : List ℕ := [6, 7, 21]
def RL_lit_0_16 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_16 : List ℕ := [704, 720896, 23068672, 2162752, 4325504, 17302016, 0, 23790272]
def EJ_0_16 := exN 23790272 2097344 ones_lit_0_16 21692928 RL_lit_0_16 0
  ((jobs0N ones_lit_0_16 21692928 23790272 RL_lit_0_16 bz_lit_0_16 4).filter
    fun j => !(skipJ 23790272 2097344 ones_lit_0_16 21692928 RL_lit_0_16 j))
def ones_lit_1_0 : List ℕ := [6, 18, 21, 23]
def RL_lit_1_0 : List (ℕ × ℕ) := [(328000, 3)]
def bz_lit_1_0 : List ℕ := [832, 851968, 27262976, 2162752, 8651008, 17302016, 0, 28115776]
def EJ_1_0 := exN 28115776 10747968 ones_lit_1_0 17367808 RL_lit_1_0 0
  ((jobs0N ones_lit_1_0 17367808 28115776 RL_lit_1_0 bz_lit_1_0 5).filter
    fun j => !(skipJ 28115776 10747968 ones_lit_1_0 17367808 RL_lit_1_0 j))
def ones_lit_1_1 : List ℕ := [1, 13, 21, 23]
def RL_lit_1_1 : List (ℕ × ℕ) := [(10250, 3)]
def bz_lit_1_1 : List ℕ := [26, 26624, 27262976, 2099202, 8396808, 16793616, 0, 27289626]
def EJ_1_1 := exN 27289626 10493954 ones_lit_1_1 16795672 RL_lit_1_1 0
  ((jobs0N ones_lit_1_1 16795672 27289626 RL_lit_1_1 bz_lit_1_1 5).filter
    fun j => !(skipJ 27289626 10493954 ones_lit_1_1 16795672 RL_lit_1_1 j))
def ones_lit_1_2 : List ℕ := [6, 13, 21, 23]
def RL_lit_1_2 : List (ℕ × ℕ) := [(10560, 3)]
def bz_lit_1_2 : List ℕ := [832, 26624, 27262976, 2099264, 8397056, 16794112, 0, 27290432]
def EJ_1_2 := exN 27290432 10494016 ones_lit_1_2 16796416 RL_lit_1_2 0
  ((jobs0N ones_lit_1_2 16796416 27290432 RL_lit_1_2 bz_lit_1_2 5).filter
    fun j => !(skipJ 27290432 10494016 ones_lit_1_2 16796416 RL_lit_1_2 j))
def ones_lit_1_3 : List ℕ := [1, 18, 21, 23]
def RL_lit_1_3 : List (ℕ × ℕ) := [(327690, 3)]
def bz_lit_1_3 : List ℕ := [26, 851968, 27262976, 2162690, 8650760, 17301520, 0, 28114970]
def EJ_1_3 := exN 28114970 10747906 ones_lit_1_3 17367064 RL_lit_1_3 0
  ((jobs0N ones_lit_1_3 17367064 28114970 RL_lit_1_3 bz_lit_1_3 5).filter
    fun j => !(skipJ 28114970 10747906 ones_lit_1_3 17367064 RL_lit_1_3 j))
def ones_lit_1_4 : List ℕ := [0, 1, 13, 21, 23]
def RL_lit_1_4 : List (ℕ × ℕ) := [(9437193, 3), (10250, 3), (9225, 3)]
def bz_lit_1_4 : List ℕ := [11, 11264, 11534336, 1049601, 2099202, 8396808, 0, 11545611]
def EJ_1_4 := exN 11545611 10493955 ones_lit_1_4 1051656 RL_lit_1_4 0
  ((jobs0N ones_lit_1_4 1051656 11545611 RL_lit_1_4 bz_lit_1_4 6).filter
    fun j => !(skipJ 11545611 10493955 ones_lit_1_4 1051656 RL_lit_1_4 j))
def ones_lit_1_5 : List ℕ := [0, 2, 13, 15, 18]
def RL_lit_1_5 : List (ℕ × ℕ) := [(393228, 3), (9225, 3), (12300, 3)]
def bz_lit_1_5 : List ℕ := [13, 13312, 425984, 33793, 135172, 270344, 0, 439309]
def EJ_1_5 := exN 439309 303109 ones_lit_1_5 136200 RL_lit_1_5 0
  ((jobs0N ones_lit_1_5 136200 439309 RL_lit_1_5 bz_lit_1_5 6).filter
    fun j => !(skipJ 439309 303109 ones_lit_1_5 136200 RL_lit_1_5 j))
def ones_lit_1_6 : List ℕ := [1, 2, 18, 21, 23]
def RL_lit_1_6 : List (ℕ × ℕ) := [(12582924, 3), (393228, 3), (327690, 3)]
def bz_lit_1_6 : List ℕ := [14, 458752, 14680064, 2162690, 4325380, 8650760, 0, 15138830]
def EJ_1_6 := exN 15138830 10747910 ones_lit_1_6 4390920 RL_lit_1_6 0
  ((jobs0N ones_lit_1_6 4390920 15138830 RL_lit_1_6 bz_lit_1_6 6).filter
    fun j => !(skipJ 15138830 10747910 ones_lit_1_6 4390920 RL_lit_1_6 j))
def ones_lit_1_7 : List ℕ := [5, 6, 13, 21, 23]
def RL_lit_1_7 : List (ℕ × ℕ) := [(9504, 3), (10560, 3), (9437472, 3)]
def bz_lit_1_7 : List ℕ := [352, 11264, 11534336, 1049632, 2099264, 8397056, 0, 11545952]
def EJ_1_7 := exN 11545952 10494048 ones_lit_1_7 1051904 RL_lit_1_7 0
  ((jobs0N ones_lit_1_7 1051904 11545952 RL_lit_1_7 bz_lit_1_7 6).filter
    fun j => !(skipJ 11545952 10494048 ones_lit_1_7 1051904 RL_lit_1_7 j))
def ones_lit_1_8 : List ℕ := [6, 7, 18, 21, 23]
def RL_lit_1_8 : List (ℕ × ℕ) := [(393600, 3), (328000, 3), (12583296, 3)]
def bz_lit_1_8 : List ℕ := [448, 458752, 14680064, 2162752, 4325504, 8651008, 0, 15139264]
def EJ_1_8 := exN 15139264 10748096 ones_lit_1_8 4391168 RL_lit_1_8 0
  ((jobs0N ones_lit_1_8 4391168 15139264 RL_lit_1_8 bz_lit_1_8 6).filter
    fun j => !(skipJ 15139264 10748096 ones_lit_1_8 4391168 RL_lit_1_8 j))
def ones_lit_1_9 : List ℕ := [0, 1, 5, 6, 21, 23]
def RL_lit_1_9 : List (ℕ × ℕ) := [(9437193, 3), (9437472, 3)]
def bz_lit_1_9 : List ℕ := [11, 352, 11534336, 1048609, 2097218, 8388872, 0, 11534699]
def EJ_1_9 := exN 11534699 10485859 ones_lit_1_9 1048840 RL_lit_1_9 0
  ((jobs0N ones_lit_1_9 1048840 11534699 RL_lit_1_9 bz_lit_1_9 5).filter
    fun j => !(skipJ 11534699 10485859 ones_lit_1_9 1048840 RL_lit_1_9 j))
def ones_lit_1_10 : List ℕ := [1, 2, 6, 7, 21, 23]
def RL_lit_1_10 : List (ℕ × ℕ) := [(12582924, 3), (12583296, 3)]
def bz_lit_1_10 : List ℕ := [14, 448, 14680064, 2097218, 4194436, 8388872, 0, 14680526]
def EJ_1_10 := exN 14680526 10485958 ones_lit_1_10 4194568 RL_lit_1_10 0
  ((jobs0N ones_lit_1_10 4194568 14680526 RL_lit_1_10 bz_lit_1_10 5).filter
    fun j => !(skipJ 14680526 10485958 ones_lit_1_10 4194568 RL_lit_1_10 j))
def ones_lit_1_11 : List ℕ := [0, 1, 5, 6, 13]
def RL_lit_1_11 : List (ℕ × ℕ) := [(9504, 3)]
def bz_lit_1_11 : List ℕ := [11, 352, 11264, 1057, 2114, 8456, 0, 11627]
def EJ_1_11 := exN 11627 8291 ones_lit_1_11 3336 RL_lit_1_11 0
  ((jobs0N ones_lit_1_11 3336 11627 RL_lit_1_11 bz_lit_1_11 4).filter
    fun j => !(skipJ 11627 8291 ones_lit_1_11 3336 RL_lit_1_11 j))
def ones_lit_1_12 : List ℕ := [1, 2, 6, 7, 18]
def RL_lit_1_12 : List (ℕ × ℕ) := [(393228, 3)]
def bz_lit_1_12 : List ℕ := [14, 448, 458752, 65602, 131204, 262408, 0, 459214]
def EJ_1_12 := exN 459214 262342 ones_lit_1_12 196872 RL_lit_1_12 0
  ((jobs0N ones_lit_1_12 196872 459214 RL_lit_1_12 bz_lit_1_12 4).filter
    fun j => !(skipJ 459214 262342 ones_lit_1_12 196872 RL_lit_1_12 j))
def ones_lit_2_0 : List ℕ := [6, 7, 18, 21, 23]
def RL_lit_2_0 : List (ℕ × ℕ) := [(23790272, 4), (28115776, 5), (15139264, 6)]
def bz_lit_2_0 : List ℕ := [960, 983040, 31457280, 2162752, 4325504, 8651008, 17302016, 0, 32441280]
def EJ_2_0 := exN 32441280 10748096 ones_lit_2_0 21693184 RL_lit_2_0 0
  ((jobs0N ones_lit_2_0 21693184 32441280 RL_lit_2_0 bz_lit_2_0 7).filter
    fun j => !(skipJ 32441280 10748096 ones_lit_2_0 21693184 RL_lit_2_0 j))
def ones_lit_2_1 : List ℕ := [5, 6, 13, 21, 23]
def RL_lit_2_1 : List (ℕ × ℕ) := [(19943008, 4), (27290432, 5), (11545952, 6)]
def bz_lit_2_1 : List ℕ := [864, 27648, 28311552, 1049632, 2099264, 8397056, 16794112, 0, 28340064]
def EJ_2_1 := exN 28340064 10494048 ones_lit_2_1 17846016 RL_lit_2_1 0
  ((jobs0N ones_lit_2_1 17846016 28340064 RL_lit_2_1 bz_lit_2_1 7).filter
    fun j => !(skipJ 28340064 10494048 ones_lit_2_1 17846016 RL_lit_2_1 j))
def ones_lit_2_2 : List ℕ := [1, 2, 18, 21, 23]
def RL_lit_2_2 : List (ℕ × ℕ) := [(23789590, 4), (28114970, 5), (15138830, 6)]
def bz_lit_2_2 : List ℕ := [30, 983040, 31457280, 2162690, 4325380, 8650760, 17301520, 0, 32440350]
def EJ_2_2 := exN 32440350 10747910 ones_lit_2_2 21692440 RL_lit_2_2 0
  ((jobs0N ones_lit_2_2 21692440 32440350 RL_lit_2_2 bz_lit_2_2 7).filter
    fun j => !(skipJ 32440350 10747910 ones_lit_2_2 21692440 RL_lit_2_2 j))
def ones_lit_2_3 : List ℕ := [0, 1, 13, 21, 23]
def RL_lit_2_3 : List (ℕ × ℕ) := [(19942419, 4), (27289626, 5), (11545611, 6)]
def bz_lit_2_3 : List ℕ := [27, 27648, 28311552, 1049601, 2099202, 8396808, 16793616, 0, 28339227]
def EJ_2_3 := exN 28339227 10493955 ones_lit_2_3 17845272 RL_lit_2_3 0
  ((jobs0N ones_lit_2_3 17845272 28339227 RL_lit_2_3 bz_lit_2_3 7).filter
    fun j => !(skipJ 28339227 10493955 ones_lit_2_3 17845272 RL_lit_2_3 j))
def ones_lit_2_4 : List ℕ := [1, 2, 6, 7, 18, 21, 23]
def RL_lit_2_4 : List (ℕ × ℕ) := [(15138830, 6), (15139264, 6), (14680526, 5), (459214, 4)]
def bz_lit_2_4 : List ℕ := [14, 448, 458752, 14680064, 2162754, 4325508, 8651016, 0, 15139278]
def EJ_2_4 := exN 15139278 10748102 ones_lit_2_4 4391176 RL_lit_2_4 0
  ((jobs0N ones_lit_2_4 4391176 15139278 RL_lit_2_4 bz_lit_2_4 7).filter
    fun j => !(skipJ 15139278 10748102 ones_lit_2_4 4391176 RL_lit_2_4 j))
def ones_lit_2_5 : List ℕ := [0, 1, 5, 6, 13, 21, 23]
def RL_lit_2_5 : List (ℕ × ℕ) := [(11545611, 6), (11545952, 6), (11534699, 5), (11627, 4)]
def bz_lit_2_5 : List ℕ := [11, 352, 11264, 11534336, 1049633, 2099266, 8397064, 0, 11545963]
def EJ_2_5 := exN 11545963 10494051 ones_lit_2_5 1051912 RL_lit_2_5 0
  ((jobs0N ones_lit_2_5 1051912 11545963 RL_lit_2_5 bz_lit_2_5 7).filter
    fun j => !(skipJ 11545963 10494051 ones_lit_2_5 1051912 RL_lit_2_5 j))
def ones_lit_3_0 : List ℕ := [1, 2, 6, 7, 18, 21, 23]
def RL_lit_3_0 : List (ℕ × ℕ) := [(32441280, 7), (32440350, 7), (15139278, 7)]
def bz_lit_3_0 : List ℕ := [30, 960, 983040, 31457280, 2162754, 4325508, 8651016, 17302032, 0, 32441310]
def JL_3_0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_3_0 21693208 32441310 RL_lit_3_0 bz_lit_3_0 8).filter
    fun j => !(skipJ 32441310 10748102 ones_lit_3_0 21693208 RL_lit_3_0 j)
def JL_3_0_g0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 1, [983040, 31457280, 2162754, 4325508, 8651016], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_0.map fun _ => 0))]
def JL_3_0_g1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 2, [983040, 31457280, 2162754, 4325508, 8651016], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_0.map fun _ => 0)), (7, 3, [983040, 31457280, 2162754, 4325508, 8651016], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_0.map fun _ => 0))]
def JL_3_0_lit : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (JL_3_0_g0 ++ JL_3_0_g1)
set_option maxHeartbeats 0 in
theorem JL_3_0_eq : JL_3_0 = JL_3_0_lit := eq_of_jobsEq (by decide +kernel)
def ones_lit_3_1 : List ℕ := [0, 1, 5, 6, 13, 21, 23]
def RL_lit_3_1 : List (ℕ × ℕ) := [(28340064, 7), (28339227, 7), (11545963, 7)]
def bz_lit_3_1 : List ℕ := [27, 864, 27648, 28311552, 1049633, 2099266, 8397064, 16794128, 0, 28340091]
def JL_3_1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_3_1 17846040 28340091 RL_lit_3_1 bz_lit_3_1 8).filter
    fun j => !(skipJ 28340091 10494051 ones_lit_3_1 17846040 RL_lit_3_1 j)
def JL_3_1_g0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 1, [27648, 28311552, 1049633, 2099266, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_1.map fun _ => 0))]
def JL_3_1_g1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 2, [27648, 28311552, 1049633, 2099266, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_1.map fun _ => 0)), (7, 3, [27648, 28311552, 1049633, 2099266, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_1.map fun _ => 0))]
def JL_3_1_lit : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (JL_3_1_g0 ++ JL_3_1_g1)
set_option maxHeartbeats 0 in
theorem JL_3_1_eq : JL_3_1 = JL_3_1_lit := eq_of_jobsEq (by decide +kernel)
def mm_lit : ℕ := 33554431
def zers_lit_r : ℕ := 22765336
def ones_lit_r : List ℕ := [0, 1, 2, 5, 6, 7, 13, 15, 18, 21, 23]
def RR_lit_r : List (ℕ × ℕ) := [(12582924, 3), (393228, 3), (9437193, 3), (393600, 3), (328000, 3), (9504, 3), (10560, 3), (10250, 3), (9225, 3), (327690, 3), (12300, 3), (12583296, 3), (9437472, 3), (19942419, 4), (19943008, 4), (23789590, 4), (23790272, 4), (28115776, 5), (27289626, 5), (27290432, 5), (28114970, 5), (11545611, 6), (439309, 6), (15138830, 6), (11545952, 6), (15139264, 6), (11534699, 5), (14680526, 5), (11627, 4), (459214, 4), (32441280, 7), (28340064, 7), (32440350, 7), (28339227, 7), (15139278, 7), (11545963, 7), (32441310, 8), (28340091, 8)]
def base_lit_r : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416, 0, 33554431]
def J0L : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_r zers_lit_r mm_lit RR_lit_r base_lit_r (10)).filter
    fun j => !(skipJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r j)

set_option maxHeartbeats 0 in
theorem xs_eq : xs = List.ofFn (fun i : Fin 5 => enc (fun p => decide (p / 5 = i.val)) (List.range 25)) ++
    List.ofFn (fun i : Fin 5 => enc (fun p => decide (p % 5 = i.val)) (List.range 25)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem tt_lt : TT < 2 ^ 25 := by decide +kernel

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
  by_cases hqn : q < 25
  · have hmm : mm.testBit q = true := by
      simp only [mm, Nat.testBit_two_pow_sub_one, hqn, decide_true]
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
  by_cases hqn : q < 25
  · simp only [mm, Nat.testBit_two_pow_sub_one, hqn, decide_true]
  · have hlt : TT < 2 ^ q := lt_of_lt_of_le tt_lt (Nat.pow_le_pow_right (by omega) (by omega))
    have hmm : mm < 2 ^ q := by
      have : mm < 2 ^ 25 := by simp only [mm]; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
    have hz : zers.testBit q = false := by
      simp only [zers, Nat.testBit_xor, Nat.testBit_eq_false_of_lt hmm, Nat.testBit_eq_false_of_lt hlt, Bool.xor_false]
    simp [hz] at hq

theorem bz_eq (z : ℕ) : (bz z).toFinset = Im z base.toFinset := by
  ext x
  simp [bz, Im]

theorem rf_step (Rp Rc : List (ℕ × ℕ))
    (hRF : RF mm TT true Rp base.toFinset)
    (hok : Rc.all rok = true)
    (hchk : (subJ Rp Rc).all sR = true) :
    RF mm TT true Rc base.toFinset := by
  intro e he
  have h1 := List.all_eq_true.1 hok e he
  simp only [rok, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at h1
  rcases h1 with ⟨⟨⟨⟨hL, hz⟩, hTb⟩, hne0⟩, hnem⟩
  refine ⟨hL, hz, ?_⟩
  have hsub : ((jobs0N (onesZ e.1) (zers &&& e.1) e.1
      (Rp.filter fun r => decide (r.1 &&& e.1 = r.1)) (bz e.1) e.2).filter
      fun j => !(skipJ e.1 (TT &&& e.1) (onesZ e.1) (zers &&& e.1)
        (Rp.filter fun r => decide (r.1 &&& e.1 = r.1)) j)).all
      (sJ e.1 (TT &&& e.1) (onesZ e.1) (zers &&& e.1)
        (Rp.filter fun r => decide (r.1 &&& e.1 = r.1))) = true := by
    rw [List.all_eq_true]
    intro j hj
    exact List.all_eq_true.1 hchk (e, Rp.filter fun r => decide (r.1 &&& e.1 = r.1), j)
      (List.mem_flatMap.2 ⟨e, he, List.mem_map.2 ⟨j, hj, rfl⟩⟩)
  have hbm : ∀ w ∈ bz e.1, w &&& e.1 = w := by
    intro w hw
    simp only [bz, List.mem_dedup, List.mem_map] at hw
    rcases hw with ⟨x, _, rfl⟩
    rw [land_assoc, Nat.and_self]
  have h0e : 0 ∈ bz e.1 := List.mem_dedup.2 (List.mem_map.2 ⟨0, by simp only [base, List.mem_append, List.mem_cons, true_or, or_true], by simp⟩)
  have hme : e.1 ∈ bz e.1 := List.mem_dedup.2 (List.mem_map.2
    ⟨mm, by simp only [base, List.mem_append, List.mem_cons, or_true, true_or], by rw [Nat.land_comm]; exact hz⟩)
  have hnd : (bz e.1).Nodup := List.nodup_dedup _
  have hrf_sub : RF e.1 (TT &&& e.1) true (Rp.filter fun r => decide (r.1 &&& e.1 = r.1)) (bz e.1).toFinset :=
    rf_sub hRF (bz e.1).toFinset (bz_eq e.1)
  have hchk_e : (jobs0N (onesZ e.1) (zers &&& e.1) e.1
      (Rp.filter fun r => decide (r.1 &&& e.1 = r.1)) (bz e.1) e.2).all
      (sJ e.1 (TT &&& e.1) (onesZ e.1) (zers &&& e.1)
        (Rp.filter fun r => decide (r.1 &&& e.1 = r.1))) = true :=
    chk_of_liveN (m := e.1) (T := TT &&& e.1) (zers := zers &&& e.1) (L := e.2)
      (ones := onesZ e.1) (R := Rp.filter fun r => decide (r.1 &&& e.1 = r.1)) (b := bz e.1)
      hTb rfl hsub
  rw [← bz_eq e.1]
  exact imp_of_chkN (m := e.1) (T := TT &&& e.1) (zers := zers &&& e.1) (L := e.2)
    (ones := onesZ e.1) (R := Rp.filter fun r => decide (r.1 &&& e.1 = r.1)) (b := bz e.1)
    (fun p hp => by
      simp only [onesZ, List.mem_filter] at hp
      simp only [Nat.testBit_and, hT1_root p hp.1, hp.2, Bool.and_self])
    (fun q hq => by
      simp only [Nat.testBit_and, Bool.and_eq_true] at hq ⊢
      simp [hT0_root q hq.1])
    (fun p hp => (List.mem_filter.1 hp).2)
    (fun q hq => by simp only [Nat.testBit_and, Bool.and_eq_true] at hq; exact hq.2)
    hne0 hnem hbm hnd h0e hme hrf_sub hchk_e

theorem rf_entry (Rp : List (ℕ × ℕ)) (z L d : ℕ)
    (hRF : RF mm TT true Rp base.toFinset)
    (hok : rok (z, L) = true)
    (hchk : (exN z (TT &&& z) (onesZ z) (zers &&& z) (Rp.filter fun r => decide (r.1 &&& z = r.1)) d
      ((jobs0N (onesZ z) (zers &&& z) z (Rp.filter fun r => decide (r.1 &&& z = r.1)) (bz z) L).filter
        fun j => !(skipJ z (TT &&& z) (onesZ z) (zers &&& z) (Rp.filter fun r => decide (r.1 &&& z = r.1)) j))).all
      (sJ z (TT &&& z) (onesZ z) (zers &&& z) (Rp.filter fun r => decide (r.1 &&& z = r.1))) = true) :
    RF mm TT true [(z, L)] base.toFinset := by
  refine rf_step Rp [(z, L)] hRF (by simp [hok]) ?_
  have h1 := exN_ok d _ hchk
  simpa [subJ, sR] using h1

theorem rf_entry_sel (Rp : List (ℕ × ℕ)) (keep : List ℕ) (z L d : ℕ)
    (hRF : RF mm TT true Rp base.toFinset)
    (hok : rok (z, L) = true)
    (hchk : (exN z (TT &&& z) (onesZ z) (zers &&& z)
      ((Rp.filter fun r => decide (r.1 ∈ keep)).filter fun r => decide (r.1 &&& z = r.1)) d
      ((jobs0N (onesZ z) (zers &&& z) z
        ((Rp.filter fun r => decide (r.1 ∈ keep)).filter fun r => decide (r.1 &&& z = r.1)) (bz z) L).filter
        fun j => !(skipJ z (TT &&& z) (onesZ z) (zers &&& z)
          ((Rp.filter fun r => decide (r.1 ∈ keep)).filter fun r => decide (r.1 &&& z = r.1)) j))).all
      (sJ z (TT &&& z) (onesZ z) (zers &&& z)
        ((Rp.filter fun r => decide (r.1 ∈ keep)).filter fun r => decide (r.1 &&& z = r.1))) = true) :
    RF mm TT true [(z, L)] base.toFinset := by
  refine rf_entry (Rp.filter fun r => decide (r.1 ∈ keep)) z L d ?_ hok hchk
  exact rf_filter (fun r => decide (r.1 ∈ keep)) hRF

theorem rf_entry_lit (Rp : List (ℕ × ℕ)) (keep : List ℕ) (z L d T_lit zers_lit : ℕ)
    (ones_lit : List ℕ) (R_lit : List (ℕ × ℕ)) (bz_lit : List ℕ)
    (hRF : RF mm TT true Rp base.toFinset)
    (hok : rok (z, L) = true)
    (hT : TT &&& z = T_lit) (hz : zers &&& z = zers_lit)
    (ho : onesZ z = ones_lit)
    (hR : ((Rp.filter fun r => decide (r.1 ∈ keep)).filter fun r => decide (r.1 &&& z = r.1)) = R_lit)
    (hbz : bz z = bz_lit)
    (hchk : (exN z T_lit ones_lit zers_lit R_lit d
      ((jobs0N ones_lit zers_lit z R_lit bz_lit L).filter
        fun j => !(skipJ z T_lit ones_lit zers_lit R_lit j))).all
      (sJ z T_lit ones_lit zers_lit R_lit) = true) :
    RF mm TT true [(z, L)] base.toFinset := by
  refine rf_entry_sel Rp keep z L d hRF hok ?_
  rw [hT, hz, ho, hR, hbz]
  exact hchk

theorem chk_rlit (d_r m_lit z_lit : ℕ) (o_lit : List ℕ) (R_lit : List (ℕ × ℕ)) (b_lit : List ℕ)
    (hm : mm = m_lit) (hz : zers = z_lit) (ho : ones = o_lit) (hR : RR = R_lit) (hb : base = b_lit)
    (h : (exN m_lit TT o_lit z_lit R_lit d_r
      ((jobs0N o_lit z_lit m_lit R_lit b_lit (10)).filter
        fun j => !(skipJ m_lit TT o_lit z_lit R_lit j))).all
      (sJ m_lit TT o_lit z_lit R_lit) = true) :
    J0.all (sJ mm TT ones zers RR) = true := by
  have h1 := exN_ok d_r _ h
  unfold J0 J0all
  rw [hm, hz, ho, hR, hb]
  exact h1

set_option maxHeartbeats 0 in
theorem item_e_0_0 : EJ_0_0.all (sJ 12582924 8388612 ones_lit_0_0 4194312 RL_lit_0_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_1 : EJ_0_1.all (sJ 393228 262148 ones_lit_0_1 131080 RL_lit_0_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_2 : EJ_0_2.all (sJ 9437193 8388609 ones_lit_0_2 1048584 RL_lit_0_2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_3 : EJ_0_3.all (sJ 393600 262272 ones_lit_0_3 131328 RL_lit_0_3) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_4 : EJ_0_4.all (sJ 328000 262208 ones_lit_0_4 65792 RL_lit_0_4) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_5 : EJ_0_5.all (sJ 9504 8224 ones_lit_0_5 1280 RL_lit_0_5) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_6 : EJ_0_6.all (sJ 10560 8256 ones_lit_0_6 2304 RL_lit_0_6) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_7 : EJ_0_7.all (sJ 10250 8194 ones_lit_0_7 2056 RL_lit_0_7) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_8 : EJ_0_8.all (sJ 9225 8193 ones_lit_0_8 1032 RL_lit_0_8) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_9 : EJ_0_9.all (sJ 327690 262146 ones_lit_0_9 65544 RL_lit_0_9) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_10 : EJ_0_10.all (sJ 12300 8196 ones_lit_0_10 4104 RL_lit_0_10) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_11 : EJ_0_11.all (sJ 12583296 8388736 ones_lit_0_11 4194560 RL_lit_0_11) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_12 : EJ_0_12.all (sJ 9437472 8388640 ones_lit_0_12 1048832 RL_lit_0_12) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_13 : EJ_0_13.all (sJ 19942419 2097155 ones_lit_0_13 17845264 RL_lit_0_13) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_14 : EJ_0_14.all (sJ 19943008 2097248 ones_lit_0_14 17845760 RL_lit_0_14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_15 : EJ_0_15.all (sJ 23789590 2097158 ones_lit_0_15 21692432 RL_lit_0_15) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_16 : EJ_0_16.all (sJ 23790272 2097344 ones_lit_0_16 21692928 RL_lit_0_16) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_0 : EJ_1_0.all (sJ 28115776 10747968 ones_lit_1_0 17367808 RL_lit_1_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_1 : EJ_1_1.all (sJ 27289626 10493954 ones_lit_1_1 16795672 RL_lit_1_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_2 : EJ_1_2.all (sJ 27290432 10494016 ones_lit_1_2 16796416 RL_lit_1_2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_3 : EJ_1_3.all (sJ 28114970 10747906 ones_lit_1_3 17367064 RL_lit_1_3) = true := by decide +kernel

def TR_item_e_1_4 : List ℕ := [14586022644479808,7327008369547969,7289831535441505,7215869078470802,7327403995157185,3834038532252818,7328190701991166,25399716533293921,18185824255887602,364416028306159154,11047077080580288,7304891230936896,21869082586073281,21793558861149793,21869103140720834,683593365145199809,371818951991840663,25250213266744417,368061743310096625,7289839732958304,7327403910678672,18036321554221250,7289831535008546,21755195488595232,151096926947522,21793942210623265,18110691442276176,353593627217962032,21793167608330017,7289831450064724,349875527800532210,7365759039710353,678874856087725202,346457607759416277,371553217960974144,349881952641859778,7440883701806642,14279866495027347,14578872072643683,158563424672630978,14617227204338698,14578880226379777,3796791248482366,678294149518579774,14654775117063469,73790660238713953,166123866212233,18223795866019010,18222684748199426,7364976240775729,7366350356121697,360770717169165409,14504893392296592,360938993615836222,158571252249200784,7289839688716820,367946274134771858,678294461573208866,18072340556435349,14580058482823920,14654811979602722,14593915461113667,346503374724446210,21793562978701874,18072337496998178,14579671220831427,364317571756113744,346454868150042626,678108972691708560,526766643340167469,227395257698594,21790415682295870,14617610429939905,7326629304385729,360809463593945280,364302911738529890,14618800959478514,145929542972590320,18375255592392766,10861555414321321,349875931496265217,158555430157437170,3833968039575764,360771516064539842,418595778908080321,18149433876449282,14504135096991987,364416038049724610,360770330036994242,145929547227469634,364378057133045762,81004564182270050,371741075659662627,7290251409019632,360770725406960737,4480134596739073,7440125066334963,349913475170408306,11047073172273072,100844263963468897,367984641335334723,158556983524697234,678950001005419019,360809879478913077,364310526936867937,349913475331900515,10859985821887585,10972336111243824,360807914576001073,21717627370260288,18185824213844067,360936074413822465,14692759211284995,350061807762505827,346306527181969968,364340879565967922,7450272602044560,172984791456087842,3758827624888148,526841408852095294,678296426704119123,346493622899295265,349931095282220592,190605833556553,21829961258856766,7441690792928306,10971924177729121,353556829447244114,678934345849620769,266561814851617,7291796625686305,10822499059433713,7290614252989680,14503739640357984,350064185423726739,14542865213456161,11123853673964737,73189439492170898,350176181871776643,7364976409847809,349949881678823568,7330135407874657,7365759084831840,364303311057027170,346342155146339473,7364980529538146,14548336366003347,227020356117840,14580062602601666,14580062602606369,151863336124608,18186211557914401,14428582621692193,7365767235918433,678221286034051970,7290606914943265,14430139947915074,7365132984582433,14428665895359550,7304874906555454,678258150813803714,7982547716830093,678347472857057378,678183892787341269,158556208962235693,678182931684440171,14586870624005013,29950]
set_option maxHeartbeats 0 in
theorem item_e_1_4_chk : chkJobsTN 11545611 10493955 ones_lit_1_4 1051656 RL_lit_1_4 false EJ_1_4 (decR (unp9 TR_item_e_1_4)) = true := by decide +kernel
theorem item_e_1_4 : EJ_1_4.all (sJ 11545611 10493955 ones_lit_1_4 1051656 RL_lit_1_4) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_4_chk

def TR_item_e_1_5 : List ℕ := [14586022644479808,364453205096899681,7326621194024546,114290876851346,7253041919772866,678107402928935617,100883401726445874,360921089218397386,353633168800986817,11008717914488930,14504901546028178,7302502186232640,14580824805338401,14505301080405602,14580845361736897,683593357076416802,371742241642630770,18037100321400002,375350001004145905,7291405248537696,14541299698738320,21642478366860482,14580441580151907,368059782208702658,18111466302032065,18111058659025922,346419244389924961,7290614250335475,360809100923397360,360770725236188257,678146932326509762,7291414135684047,349913479452328033,7440121030621104,25248647665788003,364341291168250608,73340116121724048,7330147680950881,7289831579231379,73339733996273810,346343337436751184,7402623311628289,683599728711647042,7328190915192098,7478868318861552,7327008579677353,357089019980875875,3608138469584017,418445106059899678,7441686546214174,346344115948268592,346531595967019344,7440924300572210,349911929944286304,350061811965886610,10860377200335408,368059783183692094,679398521219795235,100844659421015341,21548563825374723,418596178185004323,357125438561287920,351790534456344867,100844272244171664,3759606092934339,346342950135180385,25400115290023009,21754412730786914,375275248279308386,360807535407366484,353676583361848419,7364972462529025,7291013825405953,364529992948987682,11047068842830993,375355956876134498,100846233003603649,357089423590379818,7365759039710352,678870159540987026,346457599605689295,371553217960034112,357170944257147074,11047480985571986,7289831579692034,115273625136482497,7289831458160458,14503735393634546,368021485297944769,73339848318325490,367984621208254704,115280001010345058,14429497066276714,14617614632887394,346456817539725457,7290614292337296,7290628606047937,350025026216085601,678257296969241328,350026738327103439,123837118847193793,360770725322007601,18260565268580545,115274004155629299,346455251459702993,14579667187978802,21794341660969203,14579786561579518,364304199645296448,14654807860695600,21830723642898435,371779439031371618,346268975206219585,18072703440626930,14664168127840034,360922384645083891,123836979133665840,7327412106859297,7252267315714800,7290622361581154,18261747601454832,14580058568638608,7290626524273538,14591518262673217,14504516199277346,368060149000337281,357390006700926195,346380515557226497,151088731204802,368060556729590978,346381280772512496,14578101716636402,123836995355747475,375272887089222338,368672640791159856,73189419037212481,115272051510067345,349883363191956682,113508203996401,7289831577010417,7214678679025300,11047068967574018,367984629265572960,7290997517067362,7404114172294946,353668780169035873,14618417734310640,14618018116749315,14540525010634849,10823607883146434,7364193526352017,368060548574103696,3909100683783266,678333970669151330,115273616897803213,678182922662805802,226234766703567,73339716504251902,21792776030502721,7454186294687230,14578872850299072,15191746975088449,7450272434976578,227139729649150,115272908794045538,240290504746186]
set_option maxHeartbeats 0 in
theorem item_e_1_5_chk : chkJobsTN 439309 303109 ones_lit_1_5 136200 RL_lit_1_5 false EJ_1_5 (decR (unp9 TR_item_e_1_5)) = true := by decide +kernel
theorem item_e_1_5 : EJ_1_5.all (sJ 439309 303109 ones_lit_1_5 136200 RL_lit_1_5) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_5_chk

def TR_item_e_1_6 : List ℕ := [14590759965207360,364453205096899681,7326621194024547,114290876851346,7253041919782179,678107402928935617,136952880675646775,360845993817621808,353709096306587329,11008717914488930,21719580178590866,7306456748285760,21869082585188545,21718414113338979,21869103140711617,683593365230143683,371742241642631255,25250213352564003,375275639015000305,7290622490748000,21755195488576656,14428582577022146,21868699360011362,368059774139910338,25325362007829793,18111058574091266,346420027146829921,7290614250326355,360809092769670480,360770725236188257,678146924257717443,7290623739084309,21790435978838113,7290251409019632,360770725322016865,115571468382879745,350026599713882302,158594564094801458,11160181546804336,7289835781732129,158557920905148097,7328594353052176,25336483351658640,527833914365491489,10972331949026590,18223516428369409,10858827823660897,346380122764551361,346381293080065681,3758423930560320,7289848009801918,7440879283872962,172985170432753345,357200970484156630,75927592323314,346268192476156656,3795205264883762,678346494706653746,14654811979588914,14580584119295811,14540534774567618,7290630768116931,364314277652180112,14616831664535234,530259512269096032,14668081916788274,7289448396083955,7326621152004243,7366158616568929,7440907780334689,14590621351692099,346457216211116930,678108943982910145,375274827589996033,7289823381276768,10972331949008210,368022597181194430,14505297087144962,10972340116171585,375285549445917793,7327016523712800,7328186753393760,22861209076807681,158555809560084771,21868674940417744,364415369593231875,367986194486972977,21790435978838305,21869478125872225,117074083900124451,7442086078817376,678333995171030304,678145754153633301,136916471541973077,7441694445118563,527833914365491297,21644216891698366,21906655170536547,346531962802452625,7291397050126992,7291419517564609,350025026216979553,678332449871663856,350026779095738901,160357507561493185,360770725406942257,14277893720436001,25286599231810851,349875919011946558,14692759211284995,14655990109547811,23312078073280706,23067898135511235,14580058397004528,357090344621328578,21869486088514754,347937386858528355,25324583366689106,190626240877104,21829961258857246,14616048949217545,14277918028732224,25436505416002659,10898344903044195,11008713795628033,346379743829468498,25551587163216626,158556208879959650,378956553461176150,357389227894816611,353746664688992353,678107390954503920,368136076547969109,7441678562347296,25436913146588306,364302927833785534,368136468098514482,23312076441873505,350176090571905586,11058981267179616,354698065760460862,117073951660841473,357125552837296226,353482076079203427,375198516817187330,21716840272421521,115073635078896,25474860591916129,21717635260317793,7291804736922771,25250210294446081,25514014788426289,18261747643908290,10822409371984994,346457216209766690,14428582705313377,21792771855300097,375273665642308947,678334002900083904,7290607428974882,7214678731855682,23312077563672675,7215593631842497,21734232001857598,678257416978385089,8433416288609591,678198748877015329,678198724416729621,160357458639136050,117073959814987971,678257284836169537,311]
set_option maxHeartbeats 0 in
theorem item_e_1_6_chk : chkJobsTN 15138830 10747910 ones_lit_1_6 4390920 RL_lit_1_6 false EJ_1_6 (decR (unp9 TR_item_e_1_6)) = true := by decide +kernel
theorem item_e_1_6 : EJ_1_6.all (sJ 15138830 10747910 ones_lit_1_6 4390920 RL_lit_1_6) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_6_chk

def TR_item_e_1_7 : List ℕ := [7296982106830656,21905089444846273,14655598815573601,21643660828016978,7477709713298115,3834038532271442,21906288084789502,10972724018860897,10971928466049266,364416044783500850,25476434345705664,21882972306235200,7291001510774977,7365759041042017,7291021980487777,683592566079071425,371817386476252055,10822437995406433,368060177792747665,14579655044558112,7477693404531024,18035530472835169,7290614292798241,7477693404521568,75935871673441,7365367703296803,10896779345868624,353593627386946608,7365375858793249,7440120946571092,349875519646805138,21718406041454833,678874856089494770,346457607759416277,681750753231476544,73790988599642885,50388088175663664,58235614210796840,21869494605030046,73790593313753282,360922596724797502,21794349769583810,364529920305051842,347035651472406578,50349354029807426,678874856344317128,145929600556287957,357275711876843522,347035649881688306,14653629475513586,19953307527718178,21643269450034466,18036309280707267,172983234875406531,145929538982859464,21793566884550718,346418869403879713,346381696566613824,360696519948851760,357200970484142593,367985811556869362,679626303650768066,58761627359203221,364414850176722238,100844259801670753,50404138745614856,678221689558616264,11008705768834965,368060943944931841,364528020805189779,349913091999910032,368149953893115024,21754420975696704,21679276222536432,7440911857221122,18261763908927216,14504913820827984,7290626438454146,14593915461113665,14579677254542113,368061714685776771,350176110911078643,346530014401443841,152646093057217,367985411981798594,360696437052627696,190230656850433,678257292893727938,152266903605141,158556608580211585,678107934701729578,76339356845005,7289914853332030,43139396058228003,21908220516702728,21869478125872225,43172614639190354,361300627723474763,681865798150476528,378767497008541749,21869885814451491,678718304532007203,25438870124643381,347110794671980129,81004564182288674,360960152798287753,364310526936867937,349913475162031393,25287777403315299,25401693208269360,360958204496295985,21873432437553984,58160473367749729,678219313002449185,349913475204721559,7289048777209584,114678135986688,364339705428841200,58761639547753152,14504135011247422,7825997793835201,25255011309520993,7295351417054401,347099053350256225,10858807525607570,349931482646160385,58761627487916809,21680833540594465,25324571009613603,7328207137729825,14504118703746145,8045951953287361,11048626332979297,188669174778193,7326641450585758,7289048947074100,360960152622193347,10860397509039937,7366949484724371,360960936155854945,7976285784566881,25289347776952372,7291409204238144,353558398953881091,25586811218617680,7364996838779907,346418070250613955,21644451568793234,14655990024170640,43133109877126947,11009105214327082,367984637419290721,368059770021454946,7291780274857058,353593631465570497,7329352649651907,7326625227973634,14654012998395074,100850570531611198,81004481035674634,678106995326198786,678950001006291861,8057692464630837,678257292893444158,90913886817333,14503735656585025,7297047328741438,81520795166974,158556292196419874,14518770696299722,619927948792894]
set_option maxHeartbeats 0 in
theorem item_e_1_7_chk : chkJobsTN 11545952 10494048 ones_lit_1_7 1051904 RL_lit_1_7 false EJ_1_7 (decR (unp9 TR_item_e_1_7)) = true := by decide +kernel
theorem item_e_1_7 : EJ_1_7.all (sJ 11545952 10494048 ones_lit_1_7 1051904 RL_lit_1_7) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_7_chk

def TR_item_e_1_8 : List ℕ := [7301719427558208,364454770612497697,7476927166969442,264588697857362,21680849975888066,678108968446284483,136952896983091991,360772414585390288,353633168800986818,25436525801619745,14655191041650002,21884537823584064,14579259289740385,14503727326164578,14579279759453281,683592574317732962,371743024400411735,18035551111505090,375199711508505745,7289831749119264,14691597433906512,7214686872118369,14578892372026465,367984621153428577,18110675220646081,10897945457126401,346344099640344769,7440120988148979,360884229363754224,360772290751776865,678146916019055714,21717624407244309,58235679860392035,7442106420220656,360922596555727969,115947192121049091,350030554271466142,158594580317339186,25587973126481200,21869498680082211,158561834694115011,7478884020303376,18122587560935760,527833914365491395,10973897381487358,11009620638521857,25286619402452835,346530412260191329,346531598883159697,3759989450563392,7441744214311582,7820516811875425,172984387676723907,357200970483271798,75927591429266,346268192476156656,3795205264883762,678722218445707826,7364980529538834,7295457370595138,7476969248985793,7289889203635298,364314318419930448,7327791126019777,530259512269096032,7829909865119282,21867529385562867,7476910646732115,7290231280856355,7364980274734369,7301621582723906,346382087769875329,678108161394980547,375198900254255622,21717614962713696,10973897379652850,368022597180310174,7290634846970881,10973905546816321,375210404697222433,14616057060467904,7403347722839328,15647313286969347,158555809475150018,15034416678600400,364415369593231874,368140438540177969,58235679860392131,14579671309544739,117074083900115138,21793950324550944,678258083889736896,678145754155402773,136915688784183381,21798295836355880,527833914365491491,14429538344116894,14617614632887586,346456818054641809,7440912111555216,21868709681364675,350026608039119139,678258862484820720,350030692884705813,160357507561493187,360921031125986353,50347372583798979,18072703357037768,349875136253272126,7403718673635842,7366166728289474,16098182283442273,59137417853337698,7290235101565680,357094258410267745,14584400108439649,347937386858528354,18110679423123698,115481407246896,14540920720369438,7327008411559081,50347397147793216,18222625933609160,25325370032376002,25436505544280065,346530025170496754,18336900376042226,158556208879065697,378955762464724822,357390785340737378,353671519858016545,678107390953609968,368060149212228693,21793542553248960,18223017270921362,364302927832901278,368060540507970098,16098180566206563,350175307728296498,11058981266295072,354698065759576126,117073951659956739,357125553261969697,353483641763767586,375348822622032385,14502944484352657,265363130700528,18262546539291939,14655586329723171,7441311644642643,18035548058695683,18300110759041585,11047085317914721,25249418108052577,346382087769400513,7215469588348514,14503731316766209,375198520893613299,678262812709874784,21867905746483975,7215461404710721,16098181773834434,7214810874052705,14670625708525630,678182272230564961,22861207783361303,678273893624816833,678349013911457301,160357458639145746,117073968137699426,678182140003424065,791]
set_option maxHeartbeats 0 in
theorem item_e_1_8_chk : chkJobsTN 15139264 10748096 ones_lit_1_8 4391168 RL_lit_1_8 false EJ_1_8 (decR (unp9 TR_item_e_1_8)) = true := by decide +kernel
theorem item_e_1_8 : EJ_1_8.all (sJ 15139264 10748096 ones_lit_1_8 4391168 RL_lit_1_8) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_8_chk

set_option maxHeartbeats 0 in
theorem item_e_1_9 : EJ_1_9.all (sJ 11534699 10485859 ones_lit_1_9 1048840 RL_lit_1_9) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_10 : EJ_1_10.all (sJ 14680526 10485958 ones_lit_1_10 4194568 RL_lit_1_10) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_11 : EJ_1_11.all (sJ 11627 8291 ones_lit_1_11 3336 RL_lit_1_11) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_12 : EJ_1_12.all (sJ 459214 262342 ones_lit_1_12 196872 RL_lit_1_12) = true := by decide +kernel

def tc_e_2_0_0 : List ℕ := [3619651246036800,364565547191478046,59137762818120241,678118907624938035,681902196512451078,681901413754651415,115947180101939815,115946784476297041,21648144997873250,350212113663851331,349912368205775184,681825936527917296,59513502949117447,18222732481909296,357164568351931249,117073955991624290,190605769484542,15647316115564798,681752709953445745,378806259911953175,3644587535378686,681794713700869918,158593010640833298,346883012681545744,59137750756505424,369128209774662195,18072727865745216,59513478452305728,117074343165345986,117074351319086835,678726132108577011,678145741798303511,14580824846903058,172989667086202370,172983629675165192,371705910586080776,117073955664893808,678147307480721662,7476969673664279,678107119329464978,681790274549868311,15647316030997271,59137355302516659,364564810846421089,346348559473330419,172989667086663216,117073951831135016,364568274739669246,21679276351256212,7439354709042097,158555442557440561,349913100104248144,77493234419954,346342542363574942,7821299656373808,357202190142263858,136951694356294464,8433416417803784,371532918922352521,357164568854378498,350137091715713086,364566710418393648,14616073408767742,357127380397509265,117073956034077936,350105796863928574,371522050033310257,361314721559070960,15647318111043122,357276560286012002,172995912797700337,50384948991653384,360809080325881353,349886649144384289,353669147646769200,368590451265783454,10972323709904112,679765634465725248,58310775778721877,160131900308136190,58235746109628478,117074017396465726,167705688547390,679776593746212866,679776594438961926,678712825394253330,678713608668692565,14578099268107797,158561736856510274,678119665892530000,136914515158875767,172995888343329622,136926433867751254,59513207077016182,18073490324106048,14616073373395825,678145750521334417,355140324605050374,18111470167872048,378844204858329745,14580042089559889,678145354577238673,678722222778690647,14618421682440978,124438203700936945,136953288361106066,136920147331820360,136913797353116168,18036321993902696,679325724580948849,350026974997955346,354688672707500737,616018362688752,59137750756938435,371781380142549602,136913759347534899,228190291181576,678146149652746802,14584497933258837,350030652158965584,3608925346309918,136951706792434371,678722218319637704,3684078078356087,59137351097826819,25248655650083331,21798393721321008,346530008613694272,350061824088760176,59137351188654960,346267789121186878,14579667062346243,15043806348982274,371554383892866242,360808298990259027,25287382471292977,59137417853337844,357180402581328482,678144583839905714,360770745579356946,160507640965778064,59137355302516417,59137351226970721,136971296121484801,349887317763750728,188661147582288,346883012157063838,357276107176058739,357202536209990302,59137355301184752,136914142572698163,15043809772518920,346883012681545730,25362275624543473,350139696367814302,357126263571170498,7254211979593970,357164177485215890,136914921084625969,57578162554870472,123235953220588342,681826668539493936,678722218362530325,371553598380424710,50347001504291379,681976225598884048,50385747971959399,349987058599205392,350101341041467200,353637510319987536,349875529505819280,354689456787933744,353632879766149684,14616081619024753,357164617767916130,15035196695427121,349911657472587362,364416420935158323,350137091715711742,346458391711566384,679313987498281108,347550705830837766,349962462497788465,378817254788981954,349876697777607507,58236009508675392,115947175856062658,18373699423849009,57561272661961776,353633144211957041,14654922391540323,350100175081466929,50347005671439216,346418209457174032,18111515645965872,50347001504286914,681976558474665808,189072826722919,681826293341517411,10896902242791175,679313989453570994,349911919589309202,681826672490273331,349914294654715975,354688672708809314,115946784647046384,14591453061468816,349915050195794257,360770337935940147,3946013070276289,115946847198462622,159305367110032126,123236002143150142,115946846179173022,58310824693156034,87823637719874,59513254810297441,115946788596261118,117074018415626014,160131900308080702,58235795286663838,116848698579175486,678256510049853502,678712825910018135,160507797057110802,115946919647780926,59513140573250206,117074083900170910,160357342791999550,679765634537333952,678258077453237015,14579712498421350,679776599262719038,15647312594222610,158567998912766014,678273779472629968,172983349940670066,158561834708302678,115946912428130512,678181481319115006,14429497320624199,160507797226979522,57573466027351872,158568121219369160,679765634537333776,678712827114142487,1670389501410055,116022056241864766,115946911494053950,59513140573250206,117074083900170910,136931146702463038,116021934636447952,50364266765600830,136926409406551880,678269197084326736,679776594436308498,678712826589494802,678712825925057286,679776594438962709,57563357168076885,50364380931102536,678194052336672592,14579647277416519,15035195502111554,117074083645292738,58310899011110686,117073968052922110,57567195791771710,158568121224723272,116848517515351888,167575228031230,678181530241475230,59137359865953047,158555483703560254,158561736856501078,59513084792322256,136915361849550622,172983227231287505,8433416295751510,50353308157484830,136926409406551880,136926433855208272,158561736856501072,15035195506562896,678262820877019968,58235746364246791,7833823736907838,678187765806835966,616015451437842,50347830633046078,678269197084437320,172984059484777557,15035196767090888,679313983208778814,158557049303934738,59513084779935856,116022106353182494,59513140573324030,58235795286739006,117074018840224414,57567203947323454,59513205802991816,679325724750716737,679325725952097047,160357392135292437,160357458639200926,58235630347175710,160507681716052030,14429538089388094,678712825910900930,1292318181735957,678181530411429118,679323376996597842,679325726463475799,678712825910018130,59513140573176594,117074083900170910,160357342791999550,57573580166995776,679325725274388776,115946781732257877,50348613815453470,678712825328983880,679776593756831250,679389912163401813,678258076928588550,158561736849378933,679323377750390998,679778160039477335,116848583237783154,172989667056724801,678712825244049224,58235795286609429,14429489421829918,116848583237912638,679325725259348162,115946798039710470,160507683074950942,123236002143094558,136927192159917890,678722218325139280,158561745003105813,678722218579795792,679774246165593606,678726132803059799,117074017481197077,117074018415495363,50347047875256382,136920188107560784]
def tc_e_2_0_1 : List ℕ := [162870541590352,58310891112112894,158561875464636478,158568879529405264,14429373579878224,1219521707292866,57578276713724738,136926433867751240,678198765190717270,15043807028460295,678713609347283138,678713608667807239,58310760673622790,172985623641540670,136926409401243464,136926433862286152,172989528448702294,158568121224723272,136926409406551888,678194027875334992,678726133992144402,57573580161615959,172995912811588424,679313983391050582,678712827112372998,679323377676074517,160507797226998551,136926409394137921,50353438622284616,158568121231939400,678713608001820502,117074018840179221,115946796833982238,59513140658313982,160357458384472126,136931146716616512,50353438629500744,678713607989305168,59513099898306069,59137483083302974,160132024395842206,50348613815453758,14584400058166088,678726132278446082,678258077014407943,50348547927227925,158561736864601928,679402434851416912,678712826685046293,679325725259348743,7821300990524949,59513140658259742,58310775094996222,160357392135309314,116848649656738462,117074132992402174,160357392135495454,116848698748969726,57562508246393086,679323376399592264,1671955032029975,353669175616094878,136952095172474930,58235618160230504,115947196412023345,18036322676034145,18072377756025075,59513474382372723,371553609457410718,349913149519309054,57560897294130003,350101349360639816,50347376751061875,349987058641681928,136952501654865982,15035195319280336,679325728652785299,136951722847716102,679325728866900688,152250767328006,371555574295044862,116848921068170494,5042]
def TR_item_e_2_0 : List ℕ := [tc_e_2_0_0,tc_e_2_0_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_0_chk : chkJobsTN 32441280 10748096 ones_lit_2_0 21693184 RL_lit_2_0 false EJ_2_0 (decR (unp9 TR_item_e_2_0)) = true := by decide +kernel
theorem item_e_2_0 : EJ_2_0.all (sJ 32441280 10748096 ones_lit_2_0 21693184 RL_lit_2_0) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_0_chk

def tc_e_2_1_0 : List ℕ := [3615737452664640,364565946680747326,350101357373182466,678114993836041534,681901417661221829,18223004996094743,72588661256931891,350136972851300546,682051393788646033,357125481237833495,349913150963122417,682051385550426672,18223474301200151,15183919554531842,50384581988147714,81004477042432523,172983230015645950,15271592544097064,18298932636376944,378843878870760962,14579713857431806,357094299186192192,368172541923365712,378769533018297170,353562414494980609,14617247510034288,172989667085308418,346530096087372392,346530013383997492,59513074845456240,59513078955299664,349875528330889873,346456850159946288,353639972788939006,58761627964323889,346455708957130946,100850627606844478,681976179227653736,158593406308476685,371629200322663211,158593406266897970,678145749952053034,678107790145595149,346879102316553997,371597154014698179,678333986976614642,59513158154650391,349915061276688578,678107011465986387,349874732643592230,360776245055883408,3644928639945361,58762022814131518,73189419110074704,364339701310493758,21680109767764222,346344491232945072,526698326956949137,678107933342864446,681751144432356101,681827044252761141,18225369664046021,357095717970329090,346455271554914161,15271588215968400,678112661869641218,58762047317272333,526804228430350993,346886925945967678,371555163214760593,354324690334407216,7252324898296464,18225369620711570,357126288286487091,681715113203201856,360770334542936934,678114080575207105,145929600470699909,7289205648925342,166140172948798,679626305283078146,679626304250592301,678256511001606918,678712826942503685,678712043413224501,15941629791222533,43139396060006592,158561736858408776,100853041119786826,679626304435501066,679626304250593175,837535481248518,172989585522947905,158571268566054740,81004476719167307,619931984412866,100884575862302014,3796442546959976,346418919340665406,357103545548226050,350061971259520656,371517594149800180,3758431955351184,58762055514085630,678718304531103938,58762018864171991,361306894151490384,100850627651452561,100844268041226440,349875527807268680,349880321858991984,73940870537658193,357094217687187792,75956050851648,357094217684542800,3646098015973630,18338062238393662,346423663459694400,681828621441639742,190638426343319,678112580292558339,21906267953431309,3834759162548928,15039896154921022,361306893895810562,18074285312440176,349955466600038688,100882227716269392,364317588062235944,25249026814158142,371597154012025393,678144625793705278,58761718830269197,79877305528432273,18116260311716496,350062203304972802,681719528184423742,100881844407061261,357353616496785224,681826289308010784,7329360972377869,346380897586378560,681826264805228546,10972081049399053,18035588649521906,100882223560783680,357125442508979720,72588327287478195,15259846804881602,371523509514270530,349911600226629264,357200640764269394,364491557005478547,678145737717891312,18225353524267789,364340484589278050,354092994028652738,73790972382541680,10971920145535536,350137343932638526,681751927280498496,371630324270906125,100845442135434289,43148789152160456,346418944481235764,681827044252764723,678718304573572149,50347001419353029,72588327286819019,347023129835230032,347023129752082992,364309613761052305,43133476793965298,678144172372181192,371517215684475957,681827044252764720,144727222889595957,14584391933907600,50354865560277506,678862336251879946,347023129835226053,43133488896688372,681902216812721684,681750745154538438,360811033231934406,15183920151710450,50347001419352258,72588652427335499,347023129836999504,349876294296003120,43133488861796163,346418918746486282,681750814797854256,21643648723087398,43171053413709360,357095717927415080,357125805520653982,678862336166535838,43133488980739013,347099057214322186,3648042934138708,18147860208544318,21644125927110192,50385731876402832,360807515621996840,100852127957574580,681753464378247368,43171844028385157,349875931622349332,346425163738716721,350136968946504336,681751902821907264,357128937235594181,43134275816727601,100852127892988426,172998913377687368,43134667254060872,679626303741941576,678712826079002517,678868594964970246,43133876239869901,7304891220320084,100852193131222849,7222685347583816,14429357282948929,58235778979322110,81004538447255614,14579737469376574,678122054938091328,15033630656085911,843797543565506,58160535112655422,7289205479168062,172989667060143937,158563294220113748,50355648284940116,50353438622284616,158564207438567240,15190183079294996,145929600470783038,50355770589960001,73189582434542600,81004538447171902,100850570537794370,679627870798657544,678863115574624149,678726132792441606,678874856955624198,679613779526134677,678258077283367703,50348563026169749,678258076248225994,100860085994638293,678189355789777738,144727227790572486,15190181547153218,50362831708713022,100853041117132619,158561875472513866,678313653070510187,100845833555037133,151872003422410,73189510410038590,72588326607416638,81004564182288578,50353291855189824,158564207437682504,158563294220113738,50355648285013834,146079906953232584,58160469477611329,145929600555800638,145929625611524158,58160494612887554,79802321600943166,43133959559063806,678868594031646548,678943740490464205,678712825910017062,678950001520294679,172983993936428085,678718304621125448,43148935918799925,678712043420301512,43134815020854165,50355705360217928,678112523223275336,678712825910017941,58761694538966997,678272328110187166,43134734163069901,58160552014577864,678950001011644226,678874856955624197,678868595742653190,843797275491078,7833823744057153,158561793926407486,58761717556248779,678950001011644225,144727228639918861,43140961581096769,158561875469859659,679626303572145995,58761693095077645,678187806575489086,50348711490177815,15196443598706506,678107835498111550,58160478144412710,158561875472652098,50353300010686282,50362815419062088,158561875469859656,14436581137422155,679626304249706688,678943739726052102,678950002554551045,43134667236331405,50354987830400840,158564142207866696,678876421611386699,678712826944274325,678950001520295829,100860020701103149,172991933796409160,14593850223335252,678950001006299138,158561728697402421,100853041117068116,158571268563326795,50353291865880395,158571252255872840,678950001519409172,81004539890986757,79877367824552254,58160633551950910,100850562377996542,50348563033356106,50354857370769227,158561736856657736,100860085939967819,100850570540513099,679620042364336234,158556985116310295,43148919618459467,50355770590033736,678874856772483080,678258076425173766,678868594709281749]
def tc_e_2_1_1 : List ℕ := [678868594879151045,15190183079295767,81004538447171230,59513157475275070,100850570537794370,678726132792440840,678874856955624198,8735561311207317,58761709997138590,72588425811187774,72663471440161342,678107934701734082,22247526460078853,145929618137164030,100852136046325054,158556999881023306,145929600470679754,145929618137162398,100852136048075422,172991216268435274,678712042645419860,59513157475182541,50347146144524542,100850570539702088,100860102246537034,678264370088712010,73189502256238485,100844318828686654,100860102247421768,100853041117224776,158956746430283,58160560847856190,100853041117224771,158564085129934667,678712042484397899,678718304700559317,612102002228181,59513158154742430,678950001519409154,678712043337137111,59513092004690901,73189501576844350,146079891495228478,100850627607812350,14429373579786058,678712043167267010,678950001006300101,158561736851129397,100852258359278410,678950001705203723,678712043151342541,678950001703435014,678943739457977301,73189427690650374,73940933596815934,14429422832928770,58235778979209790,58160560168408126,145328468308515070,58235778979209790,58160535112767550,146079906953419006,678712042468530238,81004539890987061,79877317884743998,59513140488426046,145929625611441214,100860102247421760,50353438625077064,678712042473707339,59513099896536117,58761718150894654,145328468308430494,58160536556573758,172989528436168514,158564207435774792,100850570548549451,678189290559961931,678726132807482317,18072393893611415,7976285614241616,190601613932400,371555574251692606,678726136184629822,678144979421283078,72663825662264070,18261756409858561,346418920190389488,361450917894076418,350137035829030128,371629541428185937,58160469505058110,681715113156629282,681828617753082933,58235618244299725,73790972334208849,73189814564957378,14586870667830194,681940543454631744,347037219477210069,357351696795161424,4460932414]
def TR_item_e_2_1 : List ℕ := [tc_e_2_1_0,tc_e_2_1_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_1_chk : chkJobsTN 28340064 10494048 ones_lit_2_1 17846016 RL_lit_2_1 false EJ_2_1 (decR (unp9 TR_item_e_2_1)) = true := by decide +kernel
theorem item_e_2_1 : EJ_2_1.all (sJ 28340064 10494048 ones_lit_2_1 17846016 RL_lit_2_1) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_1_chk

def tc_e_2_2_0 : List ℕ := [3619651246036800,364565547191431966,23068283868928561,678118907624938035,681902196512451073,681901413754650935,115571456362885730,115571060737242961,21644231208924770,350212113663805251,349912327437140304,681825895759282416,23444023999925762,18222732057236016,357164568351885169,117073955991624290,190605769438462,15647316115518718,681752709949022065,378806259911952695,3644546766697726,681790799911875358,158593010640832818,346507288517818384,23068271807313744,369128209774662195,18072727861321536,23443999498690368,117074343165345986,117074351319086835,678350408369522931,678145741798303031,14580824846902578,172985753297253890,172983629675165187,371705869817445891,117073955664893808,678147307480675582,7476928905028919,678107119329464978,681790274549867831,15647316030996791,23067876353324979,364564770077786209,346344645684381939,172985753297714736,117073951831135011,364568274739623166,21679276351256212,7439354709042097,158555442557440561,349913100104248144,77493234419954,346342542363574462,7441662128371248,357202148948955698,136951694351870784,8433416417803779,371532878153717641,357164568425281538,350137091291039806,364566710413969968,14616073408767262,357127380397509265,117073956034077936,350101883074934014,371518136244361777,360938997820016880,15647318111043122,357276519092703842,172995912797700337,14315470042461699,360809080325881348,349886649144384289,353669147222095920,368210813737734334,10972323709904112,679761720676730688,21865572661379157,160131900308136190,21790543421382718,117073976203157566,167705688547390,679776593317115906,679776594438961441,678333187866250770,678333970711593045,14578099268107797,158557782294457154,678119665892530000,136914515158875767,172995888338905942,136926433867751254,23443728127824502,18073490319682368,14616073368972145,678145750096661137,355136410391428609,18111470167872048,378844204853906065,14580042089559889,678145354577238673,678346499039636567,14618421682440498,124438162932302065,136953288361106066,136916233538448195,136913756584481283,18036321569229411,679325724576525169,350026974997954866,354684758918552257,240294623634672,23068271807746755,371781379717876322,136913759347534899,228190291181571,678146149652746802,14580584144310357,350026738370017104,3608925346263838,136951706792434371,678346494580583619,3684078078356087,23067872148635139,25248655650083331,21794479932372528,346530008609270592,350061824088760176,23067872235039600,346267789121186878,14579667062346243,14668082185254914,371554383892866242,360808298990259027,25287382046619697,23067898135511284,357180402581328482,678144583839905714,360770745579356466,160507640541104784,23067876353324737,23067872277779041,136971296121484801,349887276995069763,188661147582288,346507288418009278,357276107176012659,357202536209989822,23067876351993072,136914142572698163,14668086033464835,346507288517818370,25362275624543473,350139696367767742,357126222802535618,7254211979593970,357164177060542610,136914921084625969,21508642837043907,122860229481534262,681826668539493936,678346494623476245,371553598376001025,14277522555099699,681976184830249168,14316269022767714,349987058599205392,350101341041421120,353633555762404176,349875529501395600,354685542994561584,353632879341476404,14616081618978673,357164576574607970,14655559167424561,349911657047914082,364416420935158323,350137091291037982,346458391707142704,679310073709332628,347546792037465601,349962421729153585,378817214020347074,349876697777607507,21790806820383552,115571452117008578,18373699419425329,21491793712770096,353633144211957041,14654921966867043,350100175081466929,14277526717777776,346418209032500752,18111474452657712,14277522555095234,681976558474619728,189072826722914,681826293341517411,10896901818117410,679310075664622514,349911919584885042,681826672490273331,349914294654715970,354684758919860834,115571060907992304,14591412292833936,349915050191370577,360770337935940147,3946012645603009,115571082690773182,158929602602342686,122860278404096062,115571081246764222,21865580811602114,87823637719874,23443775436432481,115571064857207038,117073977646991134,160131900308080702,21790592598371518,116848698579175486,678256510049853502,678333187952918615,160507797057110322,115571195484053566,23443620430703806,117074083900124350,160357342791999550,679761720748385472,678258077453236535,14579671305113185,679776599262719038,15647312165125650,158567958144131134,678273738703995088,172983349940670066,158557920919308118,115571188689076432,678181481319068926,14429497320624194,160507797226979522,21503946309525312,158568121219369155,679761720748385296,678333189586139447,1670389072312610,115646332078137406,115571187330326590,23443620430703806,117074083900124350,136931146702463038,115646210897393872,14294747047774270,136926409406551875,678269197079856976,679776594436308498,678333189057068562,678333187972380961,679776594438962709,21493878218885205,14294901981910851,678194052332248912,14579646848319554,14655557974108994,117074083645292738,21865696322864926,117073968052921630,21493762284996670,158568121220253507,116848517515351888,167534459396350,678181530241428670,23067880492087607,158555442510252094,158557782294447958,23443605843130576,136915320656196382,172983227231287505,8433416291281750,14279874650709790,136926409406551875,136926433850738512,158557782294447952,14655557978560336,678258866319436608,21790543676000546,7458099997853758,678183852017841406,240291712383282,14278310915219518,678269197080013635,172984018716142677,14655559234664643,679310069419830334,158557008110626098,23443605826320496,115646382614082334,23443620430823710,21790592598493246,117073978071542974,21493770440548414,23443726429126851,679325724746246977,679325725952096567,160357350941984277,160357458639154366,21790427658929950,160507640522743870,14429538089388094,678333187953801410,1292318181735957,678181530411429118,679323376571924562,679325726463475799,678333187952918610,23443620430676274,117074083900124350,160357342791999550,21504101213334336,679325724849715491,115571057993203797,14279094097626910,678333187800981315,679776593332157970,679385998370029653,678258076924164385,158557782291795573,679323377745967318,679778160039477335,116848542044474994,172985753267776321,678333187716046659,21790592598363669,14429489421829918,116848542044604478,679325724830251202,115571074300655905,160507642306316062,122860278404040478,136927192159917890,678346494581661520,158557790445522453,678346494836271952,679774246165593601,678350408639332439,117073976287888917,117073977646860483,14277528157429822,136916274318612304]
def tc_e_2_2_1 : List ℕ := [162829772909392,21865688423820574,158557961675687998,158568879529405264,14429373575454544,1219521707292866,21508797760063298,136926433867751235,678198765186247510,14668083289405730,678333971814856898,678333970710707714,21865557985376545,172985582448232510,136926409401243459,136926433862240067,172985573891118934,158568121220253507,136926409406551888,678194027870865232,678350410253090322,21504101212424279,172995912811588419,679310069602102102,678333189584369953,679323377676074517,160507797226998071,136926409389714241,14280045879674691,158568121231939395,678333970473817942,117073978071544341,115571073094928158,23443620515813662,160357458384472126,136931146716616512,14280045891360579,678333970456832848,23443620520017429,23068004134111294,160132024395841726,14279094097627198,14580445500582723,678350408539392002,678258077009983778,14279068978036245,158557782307018563,679402434851416912,678333189157043733,679325724830251298,7441663462522389,23443620515759902,21865572406750462,160357350942001154,116848649656691902,117074132992355614,160357350942187294,116848698748923166,21492988103893246,679323376399592259,1671954607356215,353669175616094398,136952095172474930,21790415471984739,115571472672969265,18036322676034145,18072336562716915,23443995433134963,371553609457364158,349913108325954814,21491418344938323,350101349360593731,14277897797446515,349987058641681923,136952501654865982,14655557791277776,679325728652785299,136951722847715617,679325728866900688,152250767327521,371555574294998302,116848921068170494,5042]
def TR_item_e_2_2 : List ℕ := [tc_e_2_2_0,tc_e_2_2_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_2_chk : chkJobsTN 32440350 10747910 ones_lit_2_2 21692440 RL_lit_2_2 false EJ_2_2 (decR (unp9 TR_item_e_2_2)) = true := by decide +kernel
theorem item_e_2_2 : EJ_2_2.all (sJ 32440350 10747910 ones_lit_2_2 21692440 RL_lit_2_2) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_2_chk

def tc_e_2_3_0 : List ℕ := [3615737452664640,364565946680701246,350101357373182466,418414745401815358,23444007608406530,350101357373182466,18072328328133274,79501581873861456,23443995610041264,23443596015072816,378775324416987698,14617623551931646,378731115718437936,364310363902606896,23443687359189889,350101923843562177,173020799095589712,371517219375183555,23444024001262846,172983225939621118,3870358124617539,350138934078338302,364302948260507710,100882223556360000,349875527844331011,3684636438552432,678147299326137406,158593381930902839,350136978922340459,681826678517076624,681751119971174711,23443987394876373,678144959088924529,346418878571938093,81004864216625470,357165448603268928,353717274621270625,3841171729100017,357127399531738366,371749074253065410,7450272379570324,7450272336665089,364454766801898033,14617638969440115,244204380389619,346418879421378622,346532748305177428,8042037224795138,360807902070280706,350064559688726305,681751515692316720,678108581229183277,349875520430193613,353725098101033712,21644447792283936,81004501461136897,367910806204502881,81004868125802690,371630312162883130,350663385577904883,18074269696707217,81004477084005936,244208245358786,100884575862255934,18224193358001763,23443612288653193,350137364234172048,349957880103223536,360770334113843761,368098532881970881,3720065502984240,14315094885658942,10971920103524164,681940706403483794,1521665092272021,146079842247161953,158571252248758274,158557782301636436,159079046104916,678333189414505250,158595755314822197,14579646778570571,678333188565158739,678950001781291989,145929618306958285,145929559362492670,80403406199811262,678342582500898912,679627870027169687,158555810970778677,23443991554443467,681977337058326336,364454570719208749,18036321564806592,357200962388808528,346418873690430020,349987849341714672,360785784915560594,187878349633396,18073960938041662,371630335733692272,681903766021304638,14579663165503789,14664168391882754,678342584909611202,357353616532488493,681976187304173376,346503374501069101,681751535809471587,346350165801320749,349951552811094721,678342580792086864,371518095474837805,364339474872399697,678371950769232724,25248660912931117,364339717449776833,364467861250845987,349914258004996414,21878068035678526,678143801082106610,360770745578480941,678108577246530097,14505398627846039,681751120057417776,100846713863365933,158555443529323107,350025421757773643,681901417628485440,360920615286334765,678108666543413808,353632774362218797,353717270514289154,357277293487112019,21644061291836979,21878063915448145,353743900531766929,172985583382820400,100844663496542324,7450272337084515,346269737831680561,100901821250032131,14277522470165955,371561058776991947,371703890553730704,350664168462636528,349987054520572658,357350864788961330,346503380659297011,678143793098267185,349951552853566765,3722408788324414,346381306198046401,371593240180609872,360996917958462001,360809080326766226,495655168496006977,371517215953434675,347110798707676656,346419326106777650,100845834321180674,350664152072017347,357201035757328944,14617630940871315,350137344018387458,346419269717243952,158594176673763891,349987217425242635,681751116064185169,364342833021893569,18373367961507322,357201113215947408,14585924835473233,378737372724904179,422803901007585841,678108161310935234,350137429419830305,18301272621857427,3720138230513952,346418877553178170,681750814373180976,21643648723087393,25512037678167600,8042041428682755,346493985568510466,418444714594811377,378738155482274448,418443956257854099,357125434483078659,10933585270410430,418633754508808993,423932654260532737,371517590242816318,351415599548357040,349987054523245106,364340487976593458,79501581790691522,350212575057606193,418520250849268369,494905771389031344,371742649473201406,682480434003646274,678934345935403297,7289049553091533,8735560901579137,22692231048407137,7289132095542334,678256510049834302,678333189414502295,678950001091198869,151872265306005,172983374571886846,81004489104048596,368135673065083966,7289205479168062,419927620922364289,678934350707890042,678350408624290081,678950001788369185,73189583963359125,8733999451576130,7216260210726778,14286226411026308,678333187876165443,145929535000197409,14323066977376510,172985573874124618,158563424673515331,683216838110287690,678258077283367223,14279084076978069,73790593314204874,678868595742659426,72287690900945185,145929556817014846,768652020873026,22692238182570238,79501660392952894,19538508746421502,14578098244466953,14580062609798978,100853041118902080,14580123847685962,371741158977999934,81004556028570814,678874861064450110,14654775967267885,490635909141165888,21790576291359746,80403479583512638,22404077151180862,682555578743494515,3885618775505207,145929617457704254,21790501208756542,21790437847428286,145929626290918462,7458100188788832,678107861318201662,681947375933207447,681940316160600981,678333188643011533,145929534989581365,73790601463950526,14279964342607681,73189436877748419,678108185779377986,81004493265842125,14285508883126131,14285443662157635,7222685340321603,678183892786476286,81004498272986413,7450273270904834,678342581743565043,418650160078662549,158557961676441467,679626303567722315,22692172952577325,678183892786540606,14279232540985655,371742716339772202,7458100848801794,678350409321462003,21790435979373525,21790576291076158,81004499122351294,150381053514814,678333189414505250,146080241015372853,14429521357214782,14285508919667906,158564142207866691,678876421611386699,678333189416271765,678950001091198869,100860020701103149,172991933796409155,14593850223335252,678950001006299138,679626307898377269,368746220763003169,145328468308515070,679626307899279219,25482859100800917,80403406199813374,81004562483605822,367999680750245182,14579672239467838,678333192667794622,678950001091197239,678943740490464309,7976285826104365,23443760063343934,368752482041649406,158563359486335038,678333187699033931,15190181615942613,73189835561023682,678350409229454842,79501594837434263,80403406199811262,14279094097571134,678108666503153475,678333187972380961,679626304433732565,21790421223192865,145929560381615422,678333192674072638,15947891071470529,172985974442740512,100860085939083075,678868594875611146,15196443593361719,678333189414505248,14654776749374421,146079906953324734,73189583963451454,73189427867601698,146079850726520062,14285508876748608,172991216259495747,18802021329598292,100852258354092094,678108748046726986,679627870034245933,678950001110661421,367910340656966701,678350408667763774,678342581736487989]
def tc_e_2_3_1 : List ℕ := [1513838211546145,100845833649002355,100860085939083075,678874856937928707,678950005166328119,73790993545280471,158557961675641150,158563359450003275,172999060138745675,678868594291685492,14579646762535213,678258080534820094,14279068553362485,158557782300825411,678876421612271434,14317839433120821,158564207437682499,14286226404722506,173023212832372515,18261739412545347,21790576291359936,173023220986188862,681954355531192148,679626303821496213,73189583963827489,367910415738853630,158557961676526654,14279083916949323,81004499122800011,158555582822256958,158557880154414923,3841008614498123,23443624604178291,22692239201702974,145328468308430014,368098921922597950,21790437847428286,145929626290918462,21790502227897534,172991151021681982,418421806488870723,678145746041068080,346344604958205901,350101341151985907,14280045919484403,14277905992143363,7966896851538435,346457224541509488,18036321573653282,158595358957189920,21790831394373130,18262636019283602,18072731810585376,371593142345373552,678144971318556529,681751128253621537,681753093427907541,81004884773899213,681940543492620482,347037219477210069,357351655601853264,4460932414]
def TR_item_e_2_3 : List ℕ := [tc_e_2_3_0,tc_e_2_3_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_3_chk : chkJobsTN 28339227 10493955 ones_lit_2_3 17845272 RL_lit_2_3 false EJ_2_3 (decR (unp9 TR_item_e_2_3)) = true := by decide +kernel
theorem item_e_2_3 : EJ_2_3.all (sJ 28339227 10493955 ones_lit_2_3 17845272 RL_lit_2_3) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_3_chk

def TR_item_e_2_4 : List ℕ := [160507616110046496,679778158919622910,32801077918976087,14277934618703236,382675024110998128,347546790594683134,32575378804209072,679323376659732341,32801868914542098,21879800489023876,21983786603624784,21904722527579427,136916478615481635,347559316176255376,136927192144712113,25251375174184241,29159423809634494,679385996966426116,679398521090634338,681715892049474162,353784637700095489,124062553345430641,681715892049472900,382640220859448833,32875851983219520,353794012956030340,338962749613342,115571448254851870,115571061166810180,393270857670574270,679385996966011536,21908999453305345,313119295962627,32951110781592862,346495744435622545,32955799089660094,346530029248710289,390754237828064542,115571195483853457,346530038505196182,14315103128862910,393245144183909200,116848521960514948,679385996927493412,21679284587730433,349912325719457763,32575378803720625,14280657744522528,382675024195941891,375461133415888949,25703038395510046,353708704760021283,32541206709146211,29159330387171716,3619488171312960,32541210445409284,353709589604405905,124062812950883619,393234829707626308,346492471019042404,32575252255511044,14290963717879441,353794012998036880,14316260827917120,681715899988217872,14290963760804450,14334680222332528,357165359348336464,21680446238544387,346530029248673329,357176317533612864,21493770481488433,353518494616710435,32465018194486704,115571655960183172,678143805289915684,346494804768582242,353744864326669924,122860101234659716,21944638967943556,14335080055797168,115571480909032048,389851343319126673,385956755994714724,3719803883508049,353707881273124126,357551250388582032,338188485136899,32576169800328478,346530029248719990,357581378540816158,353824142522337795,353743929284793457,136970909035324800,25661968071823889,3684844539758448,32916563570322436,14320175053925184,353707881233610256,346605960576563761,346625109899629155,353709850398488163,116849117096354307,357476896553172625,32541206706045270,678108984923165329,21494561777400098,14277905696222019,678409147693034787,385981421510247937,678143813782081924,32500527804639842,122860097497525109,378742069275664944,681750757470956548,115571187245224225,29159721638622768,25251009359689780,21869507006328094,21869498427457827,30059448633294723,32575272890232094,21865580811588100,115571448293649699,393650490912030910,681715533285439541,678144217307518465,389889707753356898,21865556480906358,122860236021525790,21869865384998545,21493770439016784,21865560177388145,25251799265307460,14315102998687056,122860236021498256,115571493393965712,4099339363958974,29169493328019646,25251008299827172,122860097497515888,21493770439030897,25251896923771505,681715944890320752,354684760235884033,14277947019596209,21867554146250128,357125813761656149,382675803723970564,378742860143815966,678144209148892036,160508048338512385,346494809310847492,3910299410824707,353784640505177476,14277535042282084,346270161572480848,29159322106028592,21867154231897156,25663114055361456,29083353533605155,32576169800328478,346492823939394678,678144963499614768,681715534388705570,383616269587944961,346531180026973297,678333974618631358,530224875241990754,25362534935052478,21530153898915888,683629779946881329,21529782012111361,353709856598764145,346530408227094912,526953363561386499,681791049323375806,353707877196547682,346530397355002512,28893184538591422,679310069421893041,25738258803583489,30059452412412195,14315103549421632,21684401181881968,32540811252941141,349911542895953329,351830841642109443,346567976734759348,357090214161719908,353518498705065841,349916615706954243,375390685129003920,3609699905323198,21684356205913156,14279866495041507,21790435978875267,375350388217680432,378746928853576894,386056949354523652,21868670868001156,122860121784417795,3685651747236868,21867158432268478,302943450014352,21532920856068286,29083353789325841,349911699430055998,21491430832563124,21869494617369425,29158526564222787,3946273654215268,14280241993934110,21869494606329219,375350388307486033,14280771981639555,353785048614881091,353709483605955601,30059448336147742,14290833257833059,3722824674764163,28893286161137854,353820219461374564,357165368593791025,353708705310336438,14277536145492579,29159325810837328,378767492723354692,4060980031422388,682127630929281315,389889707753356898,681791044951015542,28868123421610274,349987837113377380,393245796511591060,679776594507090531,4099335543081045,21945536258467102,353784640759124259,4021051580761920,3986226917434654,349876324745082147,349887276980937264,115571089488923620,346570732650668976,158555821918975536,30525976480633366,21945789090243504,25327306502258691,375350392214480163,32916922294473603,29159329962452356,357101172785802048,25251008301181444,679310069760313200,678148905696511489,29159432048186881,3724806026907989,383616273744543934,346494804763738225,393570747286908094,21548943270503862,25251375256884209,25362538767599472,32540057030135857,349911542895953334,389854084034382339,346494764165423690,3610080286788241,25737997749829969,678109735190827057,353824134880870485,25251018040719409,30135379918012707,21528999339259968,158613004006258193,375351179343330934,375386399412097636,14334680183390592,122860496986339395,353819860482424368,681826269050615812,115571448294065762,160357925740424208,349962421774745616,32466094573142353,678108984923165712,32501025052397874,32575378804167701,23067896792500032,378767918159645668,678109763360802673,346570079930479105,25251375174188644,375350392214480163,122860131130723203,21491434694108446,25251008268856145,29168702426990448,115571060822177284,3684579782944132,389864282819936446,679310073582382366,678148864887657985,338177272856162,30059452412126494,678148507141065361,30059452412008034,346584976830821813,30135377198757892,357539146397208912,681750863380025904,14315103123858721,4096302141653296,678145001038465686,21529757085992449,122860496986338819,3649617794714115,349962421729154161,115571448294547971,347470867715166870,14277526713778517,393274090323703312,14316297774451299,357166562277869392,382675435799463744,530338791001974046,530224092436424068,353745086814125572,346309299852272926,122860500807500116,14279874692120689,393611723772806992,346608305123641152,353743929284792932,353823778394215299,346270130304104452,357542241033835153,389777357549357667,683630570444811121,25738262535860737,21529371226945584,32465792713605411,681830696435913360,3648825818903138,14315103549121822,357205699742680912,681715904546359104,48228865]
set_option maxHeartbeats 0 in
theorem item_e_2_4_chk : chkJobsTN 15139278 10748102 ones_lit_2_4 4391176 RL_lit_2_4 false EJ_2_4 (decR (unp9 TR_item_e_2_4)) = true := by decide +kernel
theorem item_e_2_4 : EJ_2_4.all (sJ 15139278 10748102 ones_lit_2_4 4391176 RL_lit_2_4) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_4_chk

def TR_item_e_2_5 : List ℕ := [146079824530369824,678943739115788542,32801077918975021,21875845931440516,350253274364098897,382675032685901233,316413406093872,350666916182461630,172986505603347889,357201736950177620,21870689296748980,21869861562510627,73189447478240547,393166044874045252,80403319271375236,21987666704056612,346576203428069808,357884693571829252,30375682522399158,25662323144305155,678109812272087331,346610238139055137,3685619181501552,386021313243039610,79501969344458019,350663410085603332,346605590514683328,678868598993223267,100844284559672269,353708700943841098,349877109796535907,100844643247663153,25326153010575178,678148868624781745,21870286120729549,3985835663162979,73189423396187578,382564263968695588,32575643719370595,368249609297614272,386397819777065616,21645213951117120,382675802705676099,21869861562510627,389893253518255441,29159684942893444,393611715571820548,100882635319471446,367912211814264203,357201736975269363,422238737779780899,33217525447000176,393645765571863940,422051650472687664,353714954461281936,357133245677080894,349877521259822596,375386023965317142,28893184119526042,347095145550505397,349882572326469270,346304602910803776,357133633225413267,338188570071555,28894028150246590,346605186011655456,25251017088743472,29617977019023651,21679296522781129,3644911987905073,353709548835859774,349881887409864196,22469829739598692,349987845517000995,21905097598997040,349877109836349027,393159702370505617,145930134035948880,32540057034080592,3684832596716597,80403910246310980,25737553121379888,678109727037100081,25737553162074145,3609332925092688,349951842480324100,21679342468683792,383164622460371377,346492464813080113,353764643788394884,25287382072336899,266945122714033,678409938896514238,367947432048900385,347787097617715491,349876318799167924,21790415854670261,33216342946440483,678143813692714272,346494780811700257,678109359905741232,378775361448494113,158571252252753796,29197294009864724,21869494654150660,29158526564222787,3945490896425476,29082566908210522,25251008256470453,375388743438757200,21790435978880451,678148085866996854,678109812271681825,682464636312294433,350177264832909601,3690719125751616,32500128144605572,346495653045932592,21869914306946160,79501578059759952,29159326136503486,379068075787461750,21683989244842324,422806232806285827,21869914821861936,79501578053566800,349874386490659200,393203116506309168,145929699674896899,422764795990024752,32765882570173828,21950892834472324,382677784109978640,353709271742672160,32575721096148528,347095139688695669,357091005500522932,145929538856821296,346583411318334001,21870289339205044,21904730722008576,25551587287531011,29198467851522100,303743019557380,25667027839407610,29082570775815459,32500193287376062,33217199422641269,393645765826704772,422051691920799792,14315886051098736,32956104695924547,28893634692613680,79501977503032656,300970667856433,373397823586594180,828145598953009,367946685792295300,346567666763026993,346535097423920640,158555454576584064,349877521319270228,21904718805669696,350324851877641731,382675024574185584,32465272424682390,382562302869532036,346605964696124931,25286648196158308,346567976734709232,357090206007992836,79501969345762800,145930134074928144,25287386747273232,385946955706798128,32727886246702368,21907046380027684,357391979741422420,353823391347024913,32575672553330112,382675807289516885,21867158687026366,678409147690795396,378767493655346209,14277926421177268,32841801961860395,25326528075722019,678372370773765411,29194130280223777,25326153047190577,29164788633618289,21982191557848132,357542281765767025,393650494688476608,350671213408854576,353708704885667376,353748993216385635,25326944049406752,14315885841411409,353819441423647115,347095140282321942,29683724641662384,21907853984305594,302943445581411,357133657431845434,14315885842369726,678934349843802635,29194126839430177,21950892834532470,526881337780958644,678109730774630691,418746887979320353,357467100022743984,682092402375444288,21907862092027799,25551587288415843,29193771219849268,303743019557380,29156252009794750,29122149261169152,300616240435588,349877517525762339,32725566212336981,530714918644536826,32801086116500068,29683728925512246,418448258282211939,25287423479696496,350665705568913265,79502177056117302,678144587957453092,389888553446720545,349915521829787285,32520068381293059,357125442512491011,346605181935681123,25291295820534628,346493981407598064,14315103123946033,32465666250376715,79501667527360944,21869914306946160,389553593541968208,347095143426304560,25626711911602608,32466053804544337,14315885882528617,350328373461356555,338188145398275,28864209675539091,350362863664054320,25737165984978577,346530400080021364,4095425451497856,29091959707530531,14277538819280062,382682481453002027,386281967891904144,350664180948030960,22692173090587060,25251008297181700,21905505370303824,79501615255420803,3644557518081214,382682847441816766,386397816044779492,79501581793350720,349912720856236416,4095865751910915,357133245753604662,681791040744090814,393165947061956641,3644524349270928,349912329480442467,14322906164478288,29213703299174795,349987845520539702,350625813205363258,353744304363325302,79501993550834878,422090837377468228,21912994484900410,349877109836349027,29164788633618289,32540501918329444,79501969430282688,382675435836609604,14277538864486462,357091396920157643,25361825345284608,828145598939569,353748206423297136,389888920372866238,32466086338111542,25326519966231601,32466053851877428,79501977503913408,353745079427437107,347095143511723198,79501581792466038,32801077917647232,350671184913734064,357090279730140726,678143813398571568,353819074497584161,350662994245527601,54]
set_option maxHeartbeats 0 in
theorem item_e_2_5_chk : chkJobsTN 11545963 10494051 ones_lit_2_5 1051912 RL_lit_2_5 false EJ_2_5 (decR (unp9 TR_item_e_2_5)) = true := by decide +kernel
theorem item_e_2_5 : EJ_2_5.all (sJ 11545963 10494051 ones_lit_2_5 1051912 RL_lit_2_5) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_5_chk

def tc_e_3_0_g0_0 : List ℕ := [3999916616149824,122860229481678910,678144172202026270,681827052912557569,353706764641036801,347546790633849169,681825897898776432,386031272887417365,678369602496324195,1219520372743701,346494768329839152,682055357519614467,3648051134744085,390769897439715939,349876298285706580,346493985823017022,357100544933784917,21529361924121886,679325728779330051,678144963119147541,158597296800972309,225838236464752,357429519577497790,266571256711825,682052225129510499,357165358909941026,678333974914253086,678369606660735266,678144960287522325,379071244888751637,678108707269600372,678333189584371778,1671954588777985,160132024395841726,21790543421382718,117073976203157566,160507797227184190,678108576809512222,679385998284209665,350287637419673186,347470863099512640,349915824795437713,378742860143078256,122860525239945024,349876685502337584,354684759146777520,14280005151281808,378742069272540688,349951443377260560,115571060736819217,346530396206227968,386281600854276432,682054830006856512,682126843711546657,678346495939492146,21682819227480577,347470863387480624,357100381859710993,349876685716868020,679385998813285392,379067706239369301,350215623746818612,115571082691118640,115571060823048483,349951839807490704,349876294352129040,3648044039588880,349911547101462718,349986667008411504,21790435979284995,349986793556607267,347546790888666624,678333974913667587,21790415555150114,349876686905952912,25287381817648414,14279866541462064,357201736946435920,679310069420583744,679310854063702082,682126578965350487,357429552192711170,115571187245191829,23068308415477296,158557790459860800,346280500316915537,679386001472423473,14277906077084258,346494768581113360,354760686423692355,379068855829051444,349986793556612020,122860533382327153,347470863131792308,385945927795731313,378772226086266142,357128973200157745,22921481937996913,115571060823048480,21494137783601808,678333974914589201,115571187245215010,3948360918962736,160357505947759390,21865686725127358,379071239819378878,378742069229216693,3723970456079280,347546794795352254,683634068296362868,679776594931760641,678333971814856993,158929708175918610,117074082201608446,678108576809512126,678333189072109074,679323378188336661,115571056874897010,350291551632123166,678333970497650878,357175534808090114,357175526607485041,21493941681014592,21493762299915089,122860533426840593,1203869381359249,14318601497985214,357125858735252368,679385996938570560,357201736979606594,681755033773402996,354700418236574229,681827051809290294,158555813380385858,21530156702690128,117074347497017873,385956755976550321,115646332078379568,682202514624681073,136914126013525058,122860525325773635,354698070302052912,349887277024704145,116848649402353200,679325724616619665,117074347497014882,357426908046816913,385981135997133457,357175526621202288,678144221095937905,349912694188949570,357175526621202240,357129755929626481,357201472104240144,679310073881842179,347546790639168001,378847073262730800,350363308292269342,347922514376446518,21790847588124528,386057348926958782,349891190784202560,357175689724482576,21548967362500465,14290833277458262,678123620450813776,385981390380350977,3619488200053776,681750855226322206,357502364974597634,357130538970661054,347471646100568112,678333970497959478,357100390055855618,678147311307576433,393245013753741602,679761720919996752,349987058428430402,21503938136560177,354684763079889507,678147303153849364,385955965061482562,357128936678255806,115646332077960382,378843159558832414,357165358909992054,21865688423797393,349891190813652625,378817377093997584,349911952199797686,393245013724130160,682051707129424704,347922518790446593,21529365746480688,350362831146052433,682126627887715252,349891190818073089,115571492884763568,346494764164202686,678369655339379569,679310073623531810,354684760235884033,679310069461710486,21865560221566562,349911697816240414,357200689431826997,357577468925045622,349987849650063168,14277640950931971,350363308292568688,681825893975659011,25251007877343746,21493770481488816,357175526621202243,158929580229438580,354684760235882545,3723196941126289,14280254095343806,386286717145466704,357126588365027376,14277905737095454,681826264804813648,122860525357165057,21504729048086064,355136414324544003,354684763334693424,354685542994561972,678144698243375670,349911919584886370,357175526649942960,353706756115285873,349915833373833553,353718868250645429,354684760235887542,357130511410973329,115571058488653872,349912696861956382,681827052912561072,122860493078447714,350287421555151985,357125807221000752,357201472104718901,4096302141358270,347922518960019742,115571452120561204,136927192188483217,378771418781812241,122860500893024446,21529365750605086,678333970498005617,678144963119147522,21533276777232674,357205659428353648,21530152795650100,263031332055664,21865688423942206,386057328798449950,21865560557779057,21532502173174417,122860236021530115,679310069460816528,115571460269860130,4024553380480945,21494141645635870,679325729037645904,122860101278427650,136926433894519729,122860101360287344,14318598246418992,357426021502863171,357175689695926129,378817377065441088,679325724620204980,122860500893328674,354700418155172400,679310071289107348,679310854063701505,21865686810036311,122860500896872081,21529406519530512,378847346630681200,21534068198357044,357201367550175856,122860227868227220,14315467708053552,346530029159351824,385984152791152180,679310853537286704,385982172713467490,346531190995961664,354684760235887536,25286600378824758,21532537636208926,349987107406113616,353708661357951024,679310069461710481,353708664370939490,682052216890848816,21491793802553857,679385996966472305,357100520515496546,25336458934272336,678118744553485969,385955965061482082,357204081426066622,14315467708053552,346530029159351824,21790435979294260,378843159558832414,390830165373824118,21504101211137137,354700418494920785,385981389955681201,679325724871409952,25591104584959490,357426908046807985,21532505412224884,122860101247036241,357551250349183536,393245796482804596,347471646140842272,21530148848433269,21529365751784752,14277898092391025,347922515690698768,682051483139904053,349911911006486017,349987849310324597,682202506386470448,115571492884760162,349887276981352081,349911697816585776,393245005600019476,357201472104382654,681827055727822656,349915860084475970,679386001553483038,21491793372609122,122860227783329302,347470867629789744,393245005603567249,349911657047605438,379068866798045045,678148874569267252,158596522689706290,349911657047941744,357201473803421621,21865959794469696,682016475243331870,21503938184342017]
def tc_e_3_0_g0_1 : List ℕ := [681750904148660753,14279866542343681,349915052952681987,21865560273340277,21534067688753809,115571460357914115,122860236021645502,678118744507470480,347546794796542465,357101172813648437,115571061247436062,349911911006489713,681750753054345024,349886486116713985,354684763334394046,21491528502071953,21532496862610966,349876298200306193,350287637395359555,681755812708239220,681827052912557569,357175526655257089,678144221095937905,349987846665813602,378742860154423104,115571460355375294,115571187245634481,115571060823062641,354684762995549470,353747055855610467,21680434149976945,21534067773684049,14290042390069539,4025385488807536,681751637899306270,14290042346727937,353744813705384560,122860227782840982,122860500807504529,376326450454722193,393234838075943862,14290042346731153,353744813705384560,14277905696222550,14319380986509328,349911546721781584,263398265210740,378767497263519934,346495175887601854,122860101280186710,393235209111172707,347546792037464117,678333192246121393,346494809098480129,678333187740169782,349876695059676673,681754251132817968,122860098515811841,21504729048086641,357201472104682097,357165465246356067,122860098515814961,21905505835679280,357175526649942673,357201472104239668,349887277027349475,393245005570393972,21879661889341296,21867566548935313,21869906238559344,4100215930306750,386256544009961662,346530185778512062,349876424708743728,349915823620503555,25286233460231088,386057369356872579,3920067162556224,349986667133297950,21533287777205808,21905122072587075,385985314571659779,21504729091465872,357577490570065937,681826264720008478,14277632711788130,350212101292141072,25251428003964240,347546794795651587,349887276981343152,390754242283926864,354760687827307441,22921481494743606,21684401224349283,22921480091598486,3649347443326518,679385997224460478,357200954262503714,682202400267691344,389778558780690721,115571187245634193,21865960049250966,21530144683091284,393234944195548049,393649296135220272,679385996966426166,349915052909326946,21905122101318192,115571060823062064,353744821943756062,21491422592979600,357165730207098161,22845553989138435,3609691666960948,122860227782864062,678144954875167057,21530145831009793,353745078576348689,679310073541218966,393234838286037505,21503938136569489,350363198063766353,21503938138785600,357125809469161073,386432261200309536,349986793556754622,21790541977293941,3648047223329283,122860121869467838,357125817627722064,682126841502775344,14279866542343681,14315478198418947,21869494604973891,3619488171312960,349986667557842206,14277905820974640,681825897802165072,25287383221550690,350292333966410019,678333974662411824,25361483013882146,357125805647101590,357175526607185182,22921484678194462,393234837902479920,21493762285303441,682126476805794641,21503938136557154,350287270473231171,21790550215954993,25286600463764112,357577089720538032,14315474260454208,25362163725783568,21865584649586496,357125813800953118,14315478620553406,21530152793042224,681825898352475761,14290042390078754,1279792722553456,354684763507811614,350212236039157393,346507288261290865,357200689346929205,347546792037468817,23067900642880560,115571484735459888,122860492653833091,349911657047463028,681827056096002238,393475299463841281,678144963541755166,679385998284209665,21491801527174754,385956755944270659,357201472189617168,14277938352247446,115571452172322640,679386001473267025,14277906077084258,389813782880774992,354760686429037201,350212500880902006,122860227782841461,393471230758507152,678146932366309489,21881977747303010,346531180026972816,357090585368592720,25261175541721920,357426388545454270,350363573168371825,679386001131763254,353708676476367458,21491842339629888,378742860184043811,25286599020335619,115571081331675792,349916607467403600,21503938136569489,679385997221230083,350367527721527906,357165358909945393,357165358912170816,346494768581691454,393245013755985456,375385612403174686,21865580812039728,122860097409936675,678346494627018385,347546794796533249,349874341277985652,679385996966453763,347470867290048001,122860501317997104,678344969705772145,3946282911186433,378742069228880062,678118744550831664,378742069276067906,347922515690698801,679310073623499316,682126843751351906,678144963114714625,349886486112290402,347546791951644721,347470867290972720,3720851822757744,354760690586075326,386056280744962705,14290042346777718,14277906161164816,21866000575490896,3101328]
def TR_item_e_3_0_g0 : List ℕ := [tc_e_3_0_g0_0,tc_e_3_0_g0_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_3_0_g0_chk : chkJobsTN 32441310 10748102 ones_lit_3_0 21693208 RL_lit_3_0 false JL_3_0_g0 (decR (unp9 TR_item_e_3_0_g0)) = true := by decide +kernel
theorem item_e_3_0_g0 : JL_3_0_g0.all (sJ 32441310 10748102 ones_lit_3_0 21693208 RL_lit_3_0) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_0_g0_chk

def TR_item_e_3_0_g1 : List ℕ := [136930975488165769,21508642839407427,349891190770300534,678346496025315893,21530156743840050,349911914190266998,349951593579729457,353721188156424382,393249710300493361,357128569510627248,21491793372570961,353721188155839094,679323380505039747,21881979064203570,349914673721636784,357576674108258640,681829395767847744,681751120312222002,679385997195099762,3649620807281970,3644924431716963,681751902814794526,346531178963986962,21869624651590513,349912325443843728,682126843727932272,678108577250949409,158929979756691762,21865951596045648,136952489379918622,136914125969894211,136930975517800035,393273561949162467,3720851937326737,122860123228304158,357180231354831504,357090194078618737,124062816858296980,357200583182578462,682202779387259761,158929600837073186,393499031055833374,173040795715134097,347922518421215043,350287634745538608,357201366190748446,681755034141582622,21530157083551010,21491793715880566,681751160780935798,346494764397608449,393174565552682640,357090214162135153,23443726514517649,349911922257893662,393646988647295856,678123449210363764,21529366171141730,21530156702690129,681755033801304689,357201472104235298,355136414635542385,376778101694953110,347486524488755862,158555862387730993,678143801248445968,158557782335571554,378818004931868272,122860125821585470,21491793797239729,682127255725189745,678144963117378069,379042811338366485,349987576315074481,354684758921630352,23068300601525813,682126851876341568,348087677670144289,681825893890724497,21790815002838529,678372737477502238,349911946637919842,349962421729154069,679310069675346961,357200987175568897,357126592284453769,21491801486060404,385984523660981777,681754259509078848,357176488790607361,350187065061078960,347470864975121428,683629746861335476,678333191901955585,21530156743805205,385981393139477014,347471652086318640,29079476601868950,3720068674353264,348087680428032190,678333191901083185,349911962692339778,350337362710417968,376327229048944177,354685545758053489,349961630817673782,354760686427240086,679310073537680022,678144963119147521,681755817069565441,357126592232679937,21529414725036937,357577098083947107,117074551001347734,21491842379871792,681751531986080272,357201769678562690,14316249973045297,357201745107425091,349911946351733617,681830698134606389,3946310217291285,378842649830572318,174785521516037952,681826272999667344,385986094656142946,357400969004634672,393245013753801366,678147336103242289,349990977611152897,378843470507980848,115571081333597470,681715895915303478,678148603793631745,346511202078967297,173024357290721470,354684763334693379,122860489980529590,379068907596314262,354684758918132790,349911699429855888,385981023203573950,681830991162690480,681751117339049570,678147352161179234,21491790613495297,347470863341893649,21494149759420273,357130514255897105,21491801526293521,21493762285303313,357201473803384337,679386001383606334,354760690586381589,679385998370032278,357205656855953685,679385997180057649,681826272914720257,21869914393177173,378843167712568606,3619488222227574,3644659135247134,115571452455452208,357426123590334096,122860101360757393,115571452200763582,4096302141243025,1203865471710723,25286211757818046,21529373990441904,393270062177314097,14315478194995390,21530148589661475,21494149855856465,683629738792561265,378843473351984641,682202514624680497,393245005599139106,357400960850917009,386361821071697182,683629734886401312,681825894021256705,347470863128249954,349911542900616053,349986691554527092,350290773844604976,357205385893188145,25587182609123136,21684356124042531,349887276980928048,14315466134573667,21548943359862064,14315466094760465,385956755930544016,378768308349691966,357125805647097118,349915827445456704,349911952216602672,353706723954261937,349911648809473590,25286603182143025,115571060737703568,353709080380897201,21790415468915761,681751120015425168,14277897587148289,21905921166561891,349912305018399625,347470867204697424,158594164647966769,21530148588776760,678144954874756625,357126592226918690,21504729048086160,21491842805429873,357201737031370577,682131546203240496,681751116149964289,679310073542994433,354684760235884033,393646548799499185,122860501147708465,353708700553991281,393245005570393968,122860696582781041,678147311303152278,14318609142455906,122860101699565072,21503938179949204,3724765301592977,678144954961000323,25287394559074391,353708659955229984,21529373986050385,21865560302135921,3720068725229376,122860525228457520,357125809426689310,115571056915183249,393271249052123326,115571452455904372,379219156704313534,393649296146712432,349911952199799798,357480810299220529,1203869633509488,21530148504017182,357090344624139089,357426172597206673,678144212886016662,115571501123431490,357426025830118174,136914134249535030,679323380508578691,349915876479516978,383540348281213584,14315510724977950,393245005600028272,21548967391996465,14315469961056785,160357330517423632,21491826073348656,357100381907445041,355301572270017073,22921480051324566,350213272669702804,350287637928994078,357126600437286793,3645747536717086,378842649826148542,21530177268369216,354684762998549105,354684765119215254,378842376716444214,357556126275261361,444506909233]
set_option maxHeartbeats 0 in
theorem item_e_3_0_g1_chk : chkJobsTN 32441310 10748102 ones_lit_3_0 21693208 RL_lit_3_0 false JL_3_0_g1 (decR (unp9 TR_item_e_3_0_g1)) = true := by decide +kernel
theorem item_e_3_0_g1 : JL_3_0_g1.all (sJ 32441310 10748102 ones_lit_3_0 21693208 RL_lit_3_0) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_0_g1_chk

def tc_e_3_1_g0_0 : List ℕ := [678950000882166144,347110795455806517,678950000877556278,681830178973822005,21683601645945909,81004476749151793,25364096497930752,158596554295134768,346492860229486186,357133245753600336,158593381930996798,25662022935667691,79501577923515312,681751120355578416,3719689779115981,3647296664621571,350139728820294195,350625418045051779,681750753061607281,350671196893004065,349882572280886928,21680479107910846,379189187047642032,347110798706371587,158558202466191220,158555813346514763,379071239868094283,683216072744440758,21790576291360801,678950005761038590,369430351837380493,145929699674362656,145929559362408766,682510091127450814,349912693253782561,683224673569680432,422764516295398293,350664184773628944,3648829899760176,349986752788073662,158555443529811504,678333188565158699,386056538234487767,357502324205081621,350287645532706240,22692543788795761,79501981280851392,349986691509829680,21790806807988084,14277897922467322,389813799568200203,14277930206040624,678147336106725899,22692543821965345,379075911646938778,422050565938549680,350288460953645374,378772226000829073,346534321971391541,349882572280924176,385981388807782324,26015917161961726,349911542688736176,346312402068842837,25286236218883636,418447870046826814,25250999721878160,14279964387070512,346501058631726923,378767908602340276,419927625275724340,346492868508795171,371553295409680944,371782166663670096,682051707165671715,346304965745001505,678333191900659248,350671229590192417,14277906162022032,357880384795097099,357125439619855921,349882572280459582,100883010350634480,378738155486238147,357090194079549457,22692584676414388,357200583182650558,678144987456915317,357126596562568225,25286599059729598,21868671077632656,3948703250306554,681947212916617534,379071284535541653,350625821743047604,678143802267689524,371782167173186593,349912692615020880,683262046903629456,21790576291360801,683223988656237886,678146216450404247,73189501576741153,678868595742652467,419249752657017901,350671209119714494,393195289269044789,678144168933636144,14323375228042273,350287719380293059,350290768450042517,418451759840429722,379071240329286768,14278056581288502,357201736979601803,422054785333905268,351377285193266832,357501533294633617,349911954415208308,4095470461151422,385981425346521668,349911910495996561,349957032124151669,14318609227384369,357133718589166091,350665318057629169,350671209120059958,393195289269044789,357126669692195472,393203197878096963,418669357893470016,79501667527844496,367949784190801008,25288976381262384,158564207429088820,385981393138629419,357126669692195472,419174612116591683,3945495268394928,350139728820294195,357125891857077123,14315466772887601,378774933127488011,418408696416619440,14318597821745808,81004564182302211,81004564182274608,158555846507586480,422050912346755883,530559583476512400,158564044363843460,350144781722308148,350663361582564912,379071207711770261,349912078410502800,14315466687952945,378842690513723914,385951268515633536,357133657645431120,349911962602983984,350287637436578592,350362831088965105,393203115998876592,681977337352846899,678859201782135745,4100530063197121,73790581040248388,349911938226746948,393495555315847733,14315469956679508,351377285150361418,79501973133772608,494903705433592752,79501973170475664,349987058430239664,79501667527807536,490586045232960624,346503379086752880,422806232845214256,347019998803365936,357128569631374901,3720843282038266,419234097287582266,681751128166028116,393165947065910305,418443972613968533,25289734168180282,357133242484837296,3609692091288766,682126529958508100,681751152587391265,349919818931681569,350370218370968692,422767103110391857,419249752446970992,81004901167167030,158558161612608048,25591096431245770,158594176673801136,349987217425261067,682052481846278641,14318601497396257,682051747891857226,25287014900276257,349915085484885658,357133718929785178,418443931842237937,349912696862385600,81004876361907120,393166110136960560,351414808640377632,350108169598858800,681827048367294000,357133669665915957,393202725127470577,22692152528036420,681827055680512570,422050912346752045,100852975923909265,158555821533267467,347110798707676619,350212188730545168,678934349884446196,79501973166979105,357125974200350832,14315466687952945,378843473356448266,385951268515633536,158555850325650622,81004876362701194,347035653878469168,14323066977823636,678122054929041226,357204876246062017,351422656597822654,349911995301987888,72288077801817654,379068907600765873,393165164309010816,14316253055055524,349913870541047626,350212125755976250,14315470381343569,14286128566191946,349994495051232779,393203197873723729,490808315790968640,14285345846036112,3644916277160458,385985308125072574,349927650585137809,393195289268999184,14277898092335674,346531345860580235,347095139398083217,378732272998667760,350663361370182288,371628778372158294,349881789531506547,3660179634695284,347095143465716926,3652776049697908,349987091128277434,14318633569535856,79501581754877771,682052482570867248,21684348605086753,386056578162654768,393159750525384244,350362476527473200,385997125253534262,79502055044124720,349987140389491248,682202070121370161,357133677816103969,349911910495991857,357129755873434037,3720069527284282,349987221587031706,393165947062375444,349915521829211326,79502055129059376,349987140389491248,79502055213906961,378842650594398768,100844696000402356,378738318560778627,350099775548920894,346530424829262672,386057320988337073,347095144320718324,371783732688769824,385981425328804176,72288085548077722,350177264707226640,79501667527900657,357208391223268464,349911954415208305,376642684596096190,347095143979296822,25264469632799280,422050953543694896,349987846939200432,357129719405918266,349911910495996848,346503374754988320,393460725186528816,393503703227547120,349916643691624090,422772977666672448,350671209120069168,393195289269044789,678148094060150256,14315466772888609,357125850747403787,347095143551084597,350362476527482416,393160065125120016,346530477702297648,418443923650037617,347095139644012090,79501667527816752,682126476842046096,350634019758982177,678144172120081923,14280245941120033,678333192155877891,378767579226587425,349911934957172784,350625838046041155,350212492637816694,349994580365874293,393503703566354074,357577089932036208,4100110021559856,145930012197267514,346538260221051216,350287267568615760,21905085672350256,4020640019284084,418446749074885822,25361747884380720,357427253015106100,385981393138117923,4404191163250704,26038099540675774,79501582637397553,378729924470494656,353748988542352944,357208781795288355]
def tc_e_3_1_g0_1 : List ℕ := [382600661828571700,422351496307985328,346495258314385978,346494785063791536,678934345721762358,25257261780616225,349919818932617328,350145216278107584,349876771456209411,378767497263943683,25737100884099418,25286237026187376,422764787960151696,21790848127394352,21869865724382398,21790415469335664,349986691518336190,14316285414311472,350362859593844555,347095143551090112,22469833007857200,418414582327693872,21904723077004944,349882572324229680,349911608040165940,682052482614219747,681755813375294497,349876319477742625,25290928694537332,25589530701107766,14322906115407408,357125503830032267,3652824883557891,357125854569929050,14320162638899715,681825897842868099,350362416098268193,3644993231023392,79501973211640126,349876697732485680,79502050587538947,349915052864618833,393275129713371702,21869947771642417,26000486479872291,21683577184764244,25474513931112963,25361381306939952,367946649332282880,347095139643657406,14277897582736950,350670821818028843,349987058942519856,349914282337424160,349987083228124222,25288976381262723,21869890100983348,357125810327322915,347095140282321942,350099771686977073,25286603221505526,422246964422693424,349911913684156752,21790435979294641,422238729630897600,25251375852735120,357125805647101584,14316253520956606,349876383940127243,357200950354168464,347095139643588384,350625417793795638,14279964340234800,346530395951387147,3720844125984244,349986752788419130,349991755823688241,14316248849476954,681825897842867819,357125891857072417,347095139356034880,79501981321558518,490553540226077616,357126593080251408,349882572290180977,349912072932213024,349916606413300277,14277946471925616,357129724107870731,14320167352718833,349919818718980619,682059220941869712,79501973251867681,3644916277114800,25294040193862846,349987136781077136,682201621548287856,393495864226266145,347095144272988278,357133331407901233,21790814962144704,347095143550651582,682201621548287856,21680487267324961,349916659661984259,378767126108252209,357427171218618001,79501581788041872,3644923881412090,3644923926528346,357201765734860666,14279866495455888,349911921793652171,678934349887108662,346494780686528545,678934350228616848,678148909517685793,357201366194240545,368736826758750773,357125809893834298,14319391916561040,21790435979331082,21790815001989456,346492456874339518,14316248900768310,14315470041576971,22469833008327179,418451360221943290,490590717313209264,494903704920538128,14323305688257456,350667274946793995,347095139390083729,349919790179997168,357133245753522202,14277897668201662,681751152628094411,4100530149016609,79501581791581690,25288951413090874,79502013895759296,386060451250203838]
def TR_item_e_3_1_g0 : List ℕ := [tc_e_3_1_g0_0,tc_e_3_1_g0_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_3_1_g0_chk : chkJobsTN 28340091 10494051 ones_lit_3_1 17846040 RL_lit_3_1 false JL_3_1_g0 (decR (unp9 TR_item_e_3_1_g0)) = true := by decide +kernel
theorem item_e_3_1_g0 : JL_3_1_g0.all (sJ 28340091 10494051 ones_lit_3_1 17846040 RL_lit_3_1) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_1_g0_chk

def TR_item_e_3_1_g1 : List ℕ := [22692173972416009,3720473422950718,683254055736734014,494265757070758189,393195288424076209,100846713818239536,385985308116580803,350362782184306320,25287386194285588,378768438594611761,349914677837985648,682467061882484592,21684352128150829,349912072932217396,100883002192662577,100882219437817347,100852878038169419,21679704167989539,681751120097272369,357090214598720461,494189829521183376,21878068294439472,100883002192662531,14315469957103107,494264982337910595,422126800739947076,393198421152624958,678144963028907665,349882572324225325,357504664749580848,349987107350790432,357126588365174592,100882219434348862,357090190127953739,14319383830700688,349927728047880003,393649287942136756,347110794778104726,351414849409012275,22692552060708913,378783160237086197,349911922045801396,351379384608084533,393199986665092656,681827055671808049,357501553826053057,393199994817925680,14277918200155062,79501973171360267,349916611926062660,357201031695488016,357126641158621681,683633701424228785,393196071181861941,350141261972231616,349915041544845649,681751598829212213,14315478917244193,350663361124865859,678144963032438260,379038897548532789,357125817632380848,357501573985670064,357133241815976885,357127852103843856,379067770190790673,349987142088184372,357839684576469553,79501582127789616,349876310261036593,350212492679408830,378770705331549749,73941261795772272,14277898010939952,418632943807517291,386057320477844026,173025123740559409,357125842427762132,350139704859968400,393199985306138161,158612954702565936,418448620229939819,357200962373795472,385981392968704564,681750816071422512,357128941350085921,158593431509710897,14335039241114507,490771901281227274,3720068674344048,349987066583984698,349916610736120657,347019994641388080,72287686337942640,72288077886761524,349916687690421360,349957717028725297,350362864553218609,393199985313649297,357126592232674800,14315470007519113,350362831191593571,14277930287003281,418447054719677962,357201737060139120,347095140282321552,14277897582773814,14316301727028106,379068124753635850,79501582306584628,386732471106212400,349911544679392368,357880436990563828,357129723258524794,357880384795097137,418633742452165822,681715895915303478,530713340563932193,158555813379148990,346503379426398740,422055601592652816,385986122640815770,349911996023923825,357096468121588854,386432420114354736,14316260870458558,14286128601180683,367947444065877803,347095143551052346,678934345936338966,4100530063197217,349986687433026672,79501973252756931,422053998744807939,357090218706139248,25361826238352016,349916610735738046,349987066586678160,682051707162667060,354309035179033633,349994515136500368,385985306927485498,14315502575167537,386432261115831755,423929535373698336,79501981280435856,174785554168091188,25364128773132579,355002558580707888,145929538853688336,393160096933148213,79501577965977888,346530395951388096,25286607468735028,530334502056147504,349876322664680638,385952051230078522,14318601072307540,678144954874756611,3644916195705889,393909163527933118,25586811348705840,349911942430119024,393199754578039345,21680434138019376,350177268572656176,3644964698706480,349911910495991859,372308175696646656,349911913764672000,349876310282726737,367947436761465123,21908228671291440,25257261781504656,346493981407597104,357125809469571120,3690719125751616,354309035392677946,350628137017067376,385981401292263988,3645775985702545,81004868216515774,422351138475201072,393203115996440638,393495868268297712,678144649236273270,79501981405686061,350212125752824368,393195288758160574,349957717079560752,4095478615233073,349957717076464227,422051283554978448,683630529619143226,378767545761458209,375950722548552336,3724023226656240,347095145589484035,349986691510719025,79501581872976433,21644431652049840,25287015025414800,347095143466956340,357090206008407605,379526376694196880,350217222342235062,393195333273205300,393650886067370548,378768279596928458,378768279602236800,14320166503551034,357090303855458123,357576710574472848,350002322208870960,378782782145247793,678144963029783664,73189814690599213,350292334304850238,682134875512174128,357133637472142369,349987058942465521,350287634235052948,678144955384871472,3945502912463905,393203116041440446,25361796810751537,350663389917529920,350362476527473590,349987842056803344,349987066972784497,349916610286393152,79501973466949684,357130506865697329,350666492698706833,146079828351964081,4095792408144438]
set_option maxHeartbeats 0 in
theorem item_e_3_1_g1_chk : chkJobsTN 28340091 10494051 ones_lit_3_1 17846040 RL_lit_3_1 false JL_3_1_g1 (decR (unp9 TR_item_e_3_1_g1)) = true := by decide +kernel
theorem item_e_3_1_g1 : JL_3_1_g1.all (sJ 28340091 10494051 ones_lit_3_1 17846040 RL_lit_3_1) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_1_g1_chk

set_option maxHeartbeats 0 in
theorem item_r0 : J0L.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rf : RF mm TT true RR base.toFinset := by
  have rok_0_0 : rok (12582924, 3) = true := by decide +kernel
  have rfe_0_0 : RF mm TT true [(12582924, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 12582924 3 0 8388612 4194312 ones_lit_0_0 RL_lit_0_0 bz_lit_0_0
      (fun _ he => by simp at he) rok_0_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_0
  have rok_0_1 : rok (393228, 3) = true := by decide +kernel
  have rfe_0_1 : RF mm TT true [(393228, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 393228 3 0 262148 131080 ones_lit_0_1 RL_lit_0_1 bz_lit_0_1
      (fun _ he => by simp at he) rok_0_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_1
  have rok_0_2 : rok (9437193, 3) = true := by decide +kernel
  have rfe_0_2 : RF mm TT true [(9437193, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 9437193 3 0 8388609 1048584 ones_lit_0_2 RL_lit_0_2 bz_lit_0_2
      (fun _ he => by simp at he) rok_0_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_2
  have rok_0_3 : rok (393600, 3) = true := by decide +kernel
  have rfe_0_3 : RF mm TT true [(393600, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 393600 3 0 262272 131328 ones_lit_0_3 RL_lit_0_3 bz_lit_0_3
      (fun _ he => by simp at he) rok_0_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_3
  have rok_0_4 : rok (328000, 3) = true := by decide +kernel
  have rfe_0_4 : RF mm TT true [(328000, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 328000 3 0 262208 65792 ones_lit_0_4 RL_lit_0_4 bz_lit_0_4
      (fun _ he => by simp at he) rok_0_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_4
  have rok_0_5 : rok (9504, 3) = true := by decide +kernel
  have rfe_0_5 : RF mm TT true [(9504, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 9504 3 0 8224 1280 ones_lit_0_5 RL_lit_0_5 bz_lit_0_5
      (fun _ he => by simp at he) rok_0_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_5
  have rok_0_6 : rok (10560, 3) = true := by decide +kernel
  have rfe_0_6 : RF mm TT true [(10560, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 10560 3 0 8256 2304 ones_lit_0_6 RL_lit_0_6 bz_lit_0_6
      (fun _ he => by simp at he) rok_0_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_6
  have rok_0_7 : rok (10250, 3) = true := by decide +kernel
  have rfe_0_7 : RF mm TT true [(10250, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 10250 3 0 8194 2056 ones_lit_0_7 RL_lit_0_7 bz_lit_0_7
      (fun _ he => by simp at he) rok_0_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_7
  have rok_0_8 : rok (9225, 3) = true := by decide +kernel
  have rfe_0_8 : RF mm TT true [(9225, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 9225 3 0 8193 1032 ones_lit_0_8 RL_lit_0_8 bz_lit_0_8
      (fun _ he => by simp at he) rok_0_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_8
  have rok_0_9 : rok (327690, 3) = true := by decide +kernel
  have rfe_0_9 : RF mm TT true [(327690, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 327690 3 0 262146 65544 ones_lit_0_9 RL_lit_0_9 bz_lit_0_9
      (fun _ he => by simp at he) rok_0_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_9
  have rok_0_10 : rok (12300, 3) = true := by decide +kernel
  have rfe_0_10 : RF mm TT true [(12300, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 12300 3 0 8196 4104 ones_lit_0_10 RL_lit_0_10 bz_lit_0_10
      (fun _ he => by simp at he) rok_0_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_10
  have rok_0_11 : rok (12583296, 3) = true := by decide +kernel
  have rfe_0_11 : RF mm TT true [(12583296, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 12583296 3 0 8388736 4194560 ones_lit_0_11 RL_lit_0_11 bz_lit_0_11
      (fun _ he => by simp at he) rok_0_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_11
  have rok_0_12 : rok (9437472, 3) = true := by decide +kernel
  have rfe_0_12 : RF mm TT true [(9437472, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 9437472 3 0 8388640 1048832 ones_lit_0_12 RL_lit_0_12 bz_lit_0_12
      (fun _ he => by simp at he) rok_0_12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_12
  have rok_0_13 : rok (19942419, 4) = true := by decide +kernel
  have rfe_0_13 : RF mm TT true [(19942419, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 19942419 4 0 2097155 17845264 ones_lit_0_13 RL_lit_0_13 bz_lit_0_13
      (fun _ he => by simp at he) rok_0_13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_13
  have rok_0_14 : rok (19943008, 4) = true := by decide +kernel
  have rfe_0_14 : RF mm TT true [(19943008, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 19943008 4 0 2097248 17845760 ones_lit_0_14 RL_lit_0_14 bz_lit_0_14
      (fun _ he => by simp at he) rok_0_14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_14
  have rok_0_15 : rok (23789590, 4) = true := by decide +kernel
  have rfe_0_15 : RF mm TT true [(23789590, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 23789590 4 0 2097158 21692432 ones_lit_0_15 RL_lit_0_15 bz_lit_0_15
      (fun _ he => by simp at he) rok_0_15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_15
  have rok_0_16 : rok (23790272, 4) = true := by decide +kernel
  have rfe_0_16 : RF mm TT true [(23790272, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 23790272 4 0 2097344 21692928 ones_lit_0_16 RL_lit_0_16 bz_lit_0_16
      (fun _ he => by simp at he) rok_0_16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_16
  have rf0 : RF mm TT true RL0 base.toFinset := rf_append rfe_0_0 (rf_append rfe_0_1 (rf_append rfe_0_2 (rf_append rfe_0_3 (rf_append rfe_0_4 (rf_append rfe_0_5 (rf_append rfe_0_6 (rf_append rfe_0_7 (rf_append rfe_0_8 (rf_append rfe_0_9 (rf_append rfe_0_10 (rf_append rfe_0_11 (rf_append rfe_0_12 (rf_append rfe_0_13 (rf_append rfe_0_14 (rf_append rfe_0_15 (rfe_0_16))))))))))))))))
  have rok_1_0 : rok (28115776, 5) = true := by decide +kernel
  have rfe_1_0 : RF mm TT true [(28115776, 5)] base.toFinset :=
    rf_entry_lit (RL0) [328000] 28115776 5 0 10747968 17367808 ones_lit_1_0 RL_lit_1_0 bz_lit_1_0
      (rf0) rok_1_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_0
  have rok_1_1 : rok (27289626, 5) = true := by decide +kernel
  have rfe_1_1 : RF mm TT true [(27289626, 5)] base.toFinset :=
    rf_entry_lit (RL0) [10250] 27289626 5 0 10493954 16795672 ones_lit_1_1 RL_lit_1_1 bz_lit_1_1
      (rf0) rok_1_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_1
  have rok_1_2 : rok (27290432, 5) = true := by decide +kernel
  have rfe_1_2 : RF mm TT true [(27290432, 5)] base.toFinset :=
    rf_entry_lit (RL0) [10560] 27290432 5 0 10494016 16796416 ones_lit_1_2 RL_lit_1_2 bz_lit_1_2
      (rf0) rok_1_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_2
  have rok_1_3 : rok (28114970, 5) = true := by decide +kernel
  have rfe_1_3 : RF mm TT true [(28114970, 5)] base.toFinset :=
    rf_entry_lit (RL0) [327690] 28114970 5 0 10747906 17367064 ones_lit_1_3 RL_lit_1_3 bz_lit_1_3
      (rf0) rok_1_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_3
  have rok_1_4 : rok (11545611, 6) = true := by decide +kernel
  have rfe_1_4 : RF mm TT true [(11545611, 6)] base.toFinset :=
    rf_entry_lit (RL0) [9437193, 10250, 9225] 11545611 6 0 10493955 1051656 ones_lit_1_4 RL_lit_1_4 bz_lit_1_4
      (rf0) rok_1_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_4
  have rok_1_5 : rok (439309, 6) = true := by decide +kernel
  have rfe_1_5 : RF mm TT true [(439309, 6)] base.toFinset :=
    rf_entry_lit (RL0) [393228, 9225, 12300] 439309 6 0 303109 136200 ones_lit_1_5 RL_lit_1_5 bz_lit_1_5
      (rf0) rok_1_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_5
  have rok_1_6 : rok (15138830, 6) = true := by decide +kernel
  have rfe_1_6 : RF mm TT true [(15138830, 6)] base.toFinset :=
    rf_entry_lit (RL0) [12582924, 393228, 327690] 15138830 6 0 10747910 4390920 ones_lit_1_6 RL_lit_1_6 bz_lit_1_6
      (rf0) rok_1_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_6
  have rok_1_7 : rok (11545952, 6) = true := by decide +kernel
  have rfe_1_7 : RF mm TT true [(11545952, 6)] base.toFinset :=
    rf_entry_lit (RL0) [9504, 10560, 9437472] 11545952 6 0 10494048 1051904 ones_lit_1_7 RL_lit_1_7 bz_lit_1_7
      (rf0) rok_1_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_7
  have rok_1_8 : rok (15139264, 6) = true := by decide +kernel
  have rfe_1_8 : RF mm TT true [(15139264, 6)] base.toFinset :=
    rf_entry_lit (RL0) [393600, 328000, 12583296] 15139264 6 0 10748096 4391168 ones_lit_1_8 RL_lit_1_8 bz_lit_1_8
      (rf0) rok_1_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_8
  have rok_1_9 : rok (11534699, 5) = true := by decide +kernel
  have rfe_1_9 : RF mm TT true [(11534699, 5)] base.toFinset :=
    rf_entry_lit (RL0) [9437193, 9437472] 11534699 5 0 10485859 1048840 ones_lit_1_9 RL_lit_1_9 bz_lit_1_9
      (rf0) rok_1_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_9
  have rok_1_10 : rok (14680526, 5) = true := by decide +kernel
  have rfe_1_10 : RF mm TT true [(14680526, 5)] base.toFinset :=
    rf_entry_lit (RL0) [12582924, 12583296] 14680526 5 0 10485958 4194568 ones_lit_1_10 RL_lit_1_10 bz_lit_1_10
      (rf0) rok_1_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_10
  have rok_1_11 : rok (11627, 4) = true := by decide +kernel
  have rfe_1_11 : RF mm TT true [(11627, 4)] base.toFinset :=
    rf_entry_lit (RL0) [9504] 11627 4 0 8291 3336 ones_lit_1_11 RL_lit_1_11 bz_lit_1_11
      (rf0) rok_1_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_11
  have rok_1_12 : rok (459214, 4) = true := by decide +kernel
  have rfe_1_12 : RF mm TT true [(459214, 4)] base.toFinset :=
    rf_entry_lit (RL0) [393228] 459214 4 0 262342 196872 ones_lit_1_12 RL_lit_1_12 bz_lit_1_12
      (rf0) rok_1_12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_12
  have rf1 : RF mm TT true RL1 base.toFinset := rf_append rfe_1_0 (rf_append rfe_1_1 (rf_append rfe_1_2 (rf_append rfe_1_3 (rf_append rfe_1_4 (rf_append rfe_1_5 (rf_append rfe_1_6 (rf_append rfe_1_7 (rf_append rfe_1_8 (rf_append rfe_1_9 (rf_append rfe_1_10 (rf_append rfe_1_11 (rfe_1_12))))))))))))
  have rok_2_0 : rok (32441280, 7) = true := by decide +kernel
  have rfe_2_0 : RF mm TT true [(32441280, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [28115776, 23790272, 15139264] 32441280 7 0 10748096 21693184 ones_lit_2_0 RL_lit_2_0 bz_lit_2_0
      (rf_append (rf0) rf1) rok_2_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_0
  have rok_2_1 : rok (28340064, 7) = true := by decide +kernel
  have rfe_2_1 : RF mm TT true [(28340064, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [27290432, 19943008, 11545952] 28340064 7 0 10494048 17846016 ones_lit_2_1 RL_lit_2_1 bz_lit_2_1
      (rf_append (rf0) rf1) rok_2_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_1
  have rok_2_2 : rok (32440350, 7) = true := by decide +kernel
  have rfe_2_2 : RF mm TT true [(32440350, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [28114970, 15138830, 23789590] 32440350 7 0 10747910 21692440 ones_lit_2_2 RL_lit_2_2 bz_lit_2_2
      (rf_append (rf0) rf1) rok_2_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_2
  have rok_2_3 : rok (28339227, 7) = true := by decide +kernel
  have rfe_2_3 : RF mm TT true [(28339227, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [27289626, 11545611, 19942419] 28339227 7 0 10493955 17845272 ones_lit_2_3 RL_lit_2_3 bz_lit_2_3
      (rf_append (rf0) rf1) rok_2_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_3
  have rok_2_4 : rok (15139278, 7) = true := by decide +kernel
  have rfe_2_4 : RF mm TT true [(15139278, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [15138830, 15139264, 14680526, 459214] 15139278 7 0 10748102 4391176 ones_lit_2_4 RL_lit_2_4 bz_lit_2_4
      (rf_append (rf0) rf1) rok_2_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_4
  have rok_2_5 : rok (11545963, 7) = true := by decide +kernel
  have rfe_2_5 : RF mm TT true [(11545963, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [11545611, 11545952, 11534699, 11627] 11545963 7 0 10494051 1051912 ones_lit_2_5 RL_lit_2_5 bz_lit_2_5
      (rf_append (rf0) rf1) rok_2_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_5
  have rf2 : RF mm TT true RL2 base.toFinset := rf_append rfe_2_0 (rf_append rfe_2_1 (rf_append rfe_2_2 (rf_append rfe_2_3 (rf_append rfe_2_4 (rfe_2_5)))))
  have chk_e_3_0 : JL_3_0.all (sJ 32441310 10748102 ones_lit_3_0 21693208 RL_lit_3_0) = true := by
    rw [JL_3_0_eq, JL_3_0_lit]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨item_e_3_0_g0, item_e_3_0_g1⟩
  have rok_3_0 : rok (32441310, 8) = true := by decide +kernel
  have rfe_3_0 : RF mm TT true [(32441310, 8)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [15139278, 32441280, 32440350] 32441310 8 0 10748102 21693208 ones_lit_3_0 RL_lit_3_0 bz_lit_3_0
      (rf_append (rf_append (rf0) rf1) rf2) rok_3_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      chk_e_3_0
  have chk_e_3_1 : JL_3_1.all (sJ 28340091 10494051 ones_lit_3_1 17846040 RL_lit_3_1) = true := by
    rw [JL_3_1_eq, JL_3_1_lit]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨item_e_3_1_g0, item_e_3_1_g1⟩
  have rok_3_1 : rok (28340091, 8) = true := by decide +kernel
  have rfe_3_1 : RF mm TT true [(28340091, 8)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [11545963, 28340064, 28339227] 28340091 8 0 10494051 17846040 ones_lit_3_1 RL_lit_3_1 bz_lit_3_1
      (rf_append (rf_append (rf0) rf1) rf2) rok_3_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      chk_e_3_1
  have rf3 : RF mm TT true RL3 base.toFinset := rf_append rfe_3_0 (rfe_3_1)
  exact rf_append (rf_append (rf_append (rf0) rf1) rf2) rf3

theorem r_hmm : mm = mm_lit := by decide +kernel
theorem r_hz : zers = zers_lit_r := by decide +kernel
theorem r_ho : ones = ones_lit_r := by decide +kernel
theorem r_hR : RR = RR_lit_r := by decide +kernel
theorem r_hb : base = base_lit_r := by decide +kernel

theorem chk : J0.all (sJ mm TT ones zers RR) = true :=
  chk_rlit 0 mm_lit zers_lit_r ones_lit_r RR_lit_r base_lit_r r_hmm r_hz r_ho r_hR r_hb
    item_r0

theorem range_getD (n j : ℕ) (h : j < n) : (List.range n).getD j 0 = j := by
  rw [List.getD_eq_getElem _ _ (by simp [h]), List.getElem_range]

theorem bits_xs (j : ℕ) (hj : j < 25) :
    xs.map (fun x => x.testBit j) = PEqualNP.Represents.oneEach
      (⟨j / 5, by omega⟩ : Fin 5) (⟨j % 5, by omega⟩ : Fin 5) := by
  rw [xs_eq]
  simp only [PEqualNP.Represents.oneEach, List.map_append, List.map_ofFn, Function.comp_def,
    enc_bit, List.length_range, hj, decide_true, Bool.true_and, range_getD _ _ hj]
  congr 1
  · congr 1; funext i; apply decide_eq_decide.2; rw [Fin.ext_iff]; exact eq_comm
  · congr 1; funext i; apply decide_eq_decide.2; rw [Fin.ext_iff]; exact eq_comm

theorem bridge (C : Circuit) (hC : FanInTwo C) (hR : PEqualNP.Represents.Represents AF C) :
    Rch mm TT true C.size (Cl mm xs.toFinset) := by
  have hwl : ∀ x ∈ xs, x < 2 ^ 25 := by
    intro x hx
    rw [xs_eq] at hx
    simp only [List.mem_append, List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have := enc_lt (fun p => decide (p / 5 = i.val)) (List.range 25)
      rwa [List.length_range] at this
    · have := enc_lt (fun p => decide (p % 5 = i.val)) (List.range 25)
      rwa [List.length_range] at this
  have hok : ∀ g ∈ C.gates, Ok true g := by
    intro g hg
    obtain ⟨ho, hl⟩ := hC g hg
    exact ⟨ho, hl, fun _ => rfl⟩
  refine sim_rch (m := mm) (L := 25) rfl C.gates xs _ hok ?_ hwl (Or.inr (Or.inl rfl))
    (Or.inr (Or.inr rfl)) ⟨C.output, ?_⟩
  · intro x hx; exact Or.inl (List.mem_toFinset.2 hx)
  · apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 25
    · have hmj : mm.testBit j = true := by
        simp only [mm, Nat.testBit_two_pow_sub_one, hj, decide_true]
      rw [← getD_bit, sim_bit hmj C.gates xs hok, bits_xs j hj]
      have h1 := hR (⟨j / 5, by omega⟩ : Fin 5) (⟨j % 5, by omega⟩ : Fin 5)
      simp only [Circuit.eval, Circuit.wires] at h1
      rw [h1]
      simp only [AF, TT]
      rw [Nat.div_add_mod]
    · have hlt : (sim mm C.gates xs).getD C.output 0 < 2 ^ 25 :=
        getD_P (sim_lt (by simp only [mm]; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos) C.gates xs hwl)
          (Nat.two_pow_pos _) _
      have hlt2 : (sim mm C.gates xs).getD C.output 0 < 2 ^ j :=
        lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_eq_false_of_lt hlt2]
      have hlt3 : TT < 2 ^ j := lt_of_lt_of_le tt_lt (Nat.pow_le_pow_right (by omega) (by omega))
      exact (Nat.testBit_eq_false_of_lt hlt3).symm

theorem lowR : ∀ q < 9 + 1, ¬ Rch mm TT true q (Cl mm xs.toFinset) := by
  intro q hq hr
  refine imp_of_chkN hT1_root hT0_root hm1_root hm0_root tt_ne0 tt_nem
    (fun w hw => of_decide_eq_true (List.all_eq_true.1 base_and_mm w hw))
    base_nd (by simp only [base, List.mem_append, List.mem_cons, true_or, or_true])
    (by simp only [base, List.mem_append, List.mem_cons, true_or, or_true])
    rf (chk_of_liveN tb0 (by dsimp only [J0, J0all]) chk) q hq (hr.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx | hx
  · exact Or.inl (List.mem_toFinset.2 (List.mem_append_left _ (List.mem_toFinset.1 hx)))
  · exact Or.inr (Or.inl hx)
  · exact Or.inr (Or.inr hx)

end Inf

theorem inf_main : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10789095 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hM, _, hs, hR⟩
  exact PEqualNP.Outside.V_meta_123695__k10.Inf.lowR C.size (by omega) (PEqualNP.Outside.V_meta_123695__k10.Inf.bridge C hM hR)

end PEqualNP.Outside.V_meta_123695__k10

theorem PEqualNP.Outside.V_meta_123695__k10 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10789095 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10789095 (5 * i.val + j.val)) C →
  10 ≤ C.size) :=
  ⟨PEqualNP.Outside.V_meta_123695__k10.sup_main, fun C h1 h2 h3 => by
    by_contra h
    exact PEqualNP.Outside.V_meta_123695__k10.inf_main ⟨C, h1, h2, by omega, h3⟩⟩
