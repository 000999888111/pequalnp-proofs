import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123866__k10

namespace Sup

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.not, [1]⟩, ⟨GateOp.and, [5, 10]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [8, 16]⟩, ⟨GateOp.or, [11, 15]⟩, ⟨GateOp.or, [17, 18]⟩], 19⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16030913 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.V_meta_123866__k10.Sup.C0, PEqualNP.Outside.V_meta_123866__k10.Sup.m0, PEqualNP.Outside.V_meta_123866__k10.Sup.r0, by decide, ?_⟩
  intro u v
  rw [PEqualNP.Outside.V_meta_123866__k10.Sup.eval_eq_outM u v]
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

def TAB : ℕ := 16030913
def AF (i : Fin 5) (j : Fin 5) : Bool := Nat.testBit TAB (5 * i.val + j.val)
def mm : ℕ := 2 ^ 25 - 1
def TT : ℕ := TAB
def ones : List ℕ := (List.range 25).filter fun p => TAB.testBit p
def zers : ℕ := mm ^^^ TT
def xs : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]
def base : List ℕ := xs ++ [0, mm]

def RL0 : List (ℕ × ℕ) := [(98400, 3), (164000, 3), (328000, 3), (393600, 3), (165, 3), (337920, 3), (405504, 3), (99, 3), (845600, 4), (459214, 4)]
def RL1 : List (ℕ × ℕ) := [(710304, 5), (22197, 5), (372064, 6), (439712, 6), (360811, 6), (426413, 6), (14057888, 5), (11895136, 5), (236768, 5), (229607, 4), (473536, 4)]
def RL2 : List (ℕ × ℕ) := [(980896, 7), (492015, 7), (507360, 7), (14071200, 7), (14057901, 7), (11895147, 7)]
def RL3 : List (ℕ × ℕ) := [(31389600, 8), (507375, 8), (16220655, 8)]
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

def ones_lit_0_0 : List ℕ := [6, 15]
def RL_lit_0_0 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_0 : List ℕ := [96, 98304, 32800, 65600, 0, 98400]
def EJ_0_0 := exN 98400 32832 ones_lit_0_0 65568 RL_lit_0_0 0
  ((jobs0N ones_lit_0_0 65568 98400 RL_lit_0_0 bz_lit_0_0 3).filter
    fun j => !(skipJ 98400 32832 ones_lit_0_0 65568 RL_lit_0_0 j))
def ones_lit_0_1 : List ℕ := [7, 15]
def RL_lit_0_1 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_1 : List ℕ := [160, 163840, 32800, 131200, 0, 164000]
def EJ_0_1 := exN 164000 32896 ones_lit_0_1 131104 RL_lit_0_1 0
  ((jobs0N ones_lit_0_1 131104 164000 RL_lit_0_1 bz_lit_0_1 3).filter
    fun j => !(skipJ 164000 32896 ones_lit_0_1 131104 RL_lit_0_1 j))
def ones_lit_0_2 : List ℕ := [6, 18]
def RL_lit_0_2 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_2 : List ℕ := [320, 327680, 65600, 262400, 0, 328000]
def EJ_0_2 := exN 328000 262208 ones_lit_0_2 65792 RL_lit_0_2 0
  ((jobs0N ones_lit_0_2 65792 328000 RL_lit_0_2 bz_lit_0_2 3).filter
    fun j => !(skipJ 328000 262208 ones_lit_0_2 65792 RL_lit_0_2 j))
def ones_lit_0_3 : List ℕ := [7, 18]
def RL_lit_0_3 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_3 : List ℕ := [384, 393216, 131200, 262400, 0, 393600]
def EJ_0_3 := exN 393600 262272 ones_lit_0_3 131328 RL_lit_0_3 0
  ((jobs0N ones_lit_0_3 131328 393600 RL_lit_0_3 bz_lit_0_3 3).filter
    fun j => !(skipJ 393600 262272 ones_lit_0_3 131328 RL_lit_0_3 j))
def ones_lit_0_4 : List ℕ := [0, 7]
def RL_lit_0_4 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_4 : List ℕ := [5, 160, 33, 132, 0, 165]
def EJ_0_4 := exN 165 129 ones_lit_0_4 36 RL_lit_0_4 0
  ((jobs0N ones_lit_0_4 36 165 RL_lit_0_4 bz_lit_0_4 3).filter
    fun j => !(skipJ 165 129 ones_lit_0_4 36 RL_lit_0_4 j))
def ones_lit_0_5 : List ℕ := [11, 18]
def RL_lit_0_5 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_5 : List ℕ := [10240, 327680, 67584, 270336, 0, 337920]
def EJ_0_5 := exN 337920 264192 ones_lit_0_5 73728 RL_lit_0_5 0
  ((jobs0N ones_lit_0_5 73728 337920 RL_lit_0_5 bz_lit_0_5 3).filter
    fun j => !(skipJ 337920 264192 ones_lit_0_5 73728 RL_lit_0_5 j))
def ones_lit_0_6 : List ℕ := [12, 18]
def RL_lit_0_6 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_6 : List ℕ := [12288, 393216, 135168, 270336, 0, 405504]
def EJ_0_6 := exN 405504 266240 ones_lit_0_6 139264 RL_lit_0_6 0
  ((jobs0N ones_lit_0_6 139264 405504 RL_lit_0_6 bz_lit_0_6 3).filter
    fun j => !(skipJ 405504 266240 ones_lit_0_6 139264 RL_lit_0_6 j))
def ones_lit_0_7 : List ℕ := [0, 6]
def RL_lit_0_7 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_7 : List ℕ := [3, 96, 33, 66, 0, 99]
def EJ_0_7 := exN 99 65 ones_lit_0_7 34 RL_lit_0_7 0
  ((jobs0N ones_lit_0_7 34 99 RL_lit_0_7 bz_lit_0_7 3).filter
    fun j => !(skipJ 99 65 ones_lit_0_7 34 RL_lit_0_7 j))
def ones_lit_0_8 : List ℕ := [10, 15, 18]
def RL_lit_0_8 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_8 : List ℕ := [800, 25600, 819200, 33824, 270592, 541184, 0, 845600]
def EJ_0_8 := exN 845600 295936 ones_lit_0_8 549664 RL_lit_0_8 0
  ((jobs0N ones_lit_0_8 549664 845600 RL_lit_0_8 bz_lit_0_8 4).filter
    fun j => !(skipJ 845600 295936 ones_lit_0_8 549664 RL_lit_0_8 j))
def ones_lit_0_9 : List ℕ := [6, 7, 18]
def RL_lit_0_9 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_9 : List ℕ := [14, 448, 458752, 65602, 131204, 262408, 0, 459214]
def EJ_0_9 := exN 459214 262336 ones_lit_0_9 196878 RL_lit_0_9 0
  ((jobs0N ones_lit_0_9 196878 459214 RL_lit_0_9 bz_lit_0_9 4).filter
    fun j => !(skipJ 459214 262336 ones_lit_0_9 196878 RL_lit_0_9 j))
def ones_lit_1_0 : List ℕ := [7, 10, 12, 15]
def RL_lit_1_0 : List (ℕ × ℕ) := [(164000, 3)]
def bz_lit_1_0 : List ℕ := [672, 21504, 688128, 33824, 135296, 541184, 0, 710304]
def EJ_1_0 := exN 710304 38016 ones_lit_1_0 672288 RL_lit_1_0 0
  ((jobs0N ones_lit_1_0 672288 710304 RL_lit_1_0 bz_lit_1_0 5).filter
    fun j => !(skipJ 710304 38016 ones_lit_1_0 672288 RL_lit_1_0 j))
def ones_lit_1_1 : List ℕ := [0, 7, 10, 12]
def RL_lit_1_1 : List (ℕ × ℕ) := [(165, 3)]
def bz_lit_1_1 : List ℕ := [21, 672, 21504, 1057, 4228, 16912, 0, 22197]
def EJ_1_1 := exN 22197 5249 ones_lit_1_1 16948 RL_lit_1_1 0
  ((jobs0N ones_lit_1_1 16948 22197 RL_lit_1_1 bz_lit_1_1 5).filter
    fun j => !(skipJ 22197 5249 ones_lit_1_1 16948 RL_lit_1_1 j))
def ones_lit_1_2 : List ℕ := [6, 10, 11, 15, 18]
def RL_lit_1_2 : List (ℕ × ℕ) := [(98400, 3), (328000, 3), (337920, 3)]
def bz_lit_1_2 : List ℕ := [352, 11264, 360448, 33824, 67648, 270592, 0, 372064]
def EJ_1_2 := exN 372064 298048 ones_lit_1_2 74016 RL_lit_1_2 0
  ((jobs0N ones_lit_1_2 74016 372064 RL_lit_1_2 bz_lit_1_2 6).filter
    fun j => !(skipJ 372064 298048 ones_lit_1_2 74016 RL_lit_1_2 j))
def ones_lit_1_3 : List ℕ := [7, 10, 12, 15, 18]
def RL_lit_1_3 : List (ℕ × ℕ) := [(164000, 3), (393600, 3), (405504, 3)]
def bz_lit_1_3 : List ℕ := [416, 13312, 425984, 33824, 135296, 270592, 0, 439712]
def EJ_1_3 := exN 439712 300160 ones_lit_1_3 139552 RL_lit_1_3 0
  ((jobs0N ones_lit_1_3 139552 439712 RL_lit_1_3 bz_lit_1_3 6).filter
    fun j => !(skipJ 439712 300160 ones_lit_1_3 139552 RL_lit_1_3 j))
def ones_lit_1_4 : List ℕ := [0, 6, 15, 18]
def RL_lit_1_4 : List (ℕ × ℕ) := [(98400, 3), (328000, 3), (99, 3)]
def bz_lit_1_4 : List ℕ := [11, 352, 360448, 32801, 65602, 262408, 0, 360811]
def EJ_1_4 := exN 360811 294977 ones_lit_1_4 65834 RL_lit_1_4 0
  ((jobs0N ones_lit_1_4 65834 360811 RL_lit_1_4 bz_lit_1_4 6).filter
    fun j => !(skipJ 360811 294977 ones_lit_1_4 65834 RL_lit_1_4 j))
def ones_lit_1_5 : List ℕ := [0, 7, 15, 18]
def RL_lit_1_5 : List (ℕ × ℕ) := [(164000, 3), (393600, 3), (165, 3)]
def bz_lit_1_5 : List ℕ := [13, 416, 425984, 32801, 131204, 262408, 0, 426413]
def EJ_1_5 := exN 426413 295041 ones_lit_1_5 131372 RL_lit_1_5 0
  ((jobs0N ones_lit_1_5 131372 426413 RL_lit_1_5 bz_lit_1_5 6).filter
    fun j => !(skipJ 426413 295041 ones_lit_1_5 131372 RL_lit_1_5 j))
def ones_lit_1_6 : List ℕ := [7, 15, 18, 20, 22, 23]
def RL_lit_1_6 : List (ℕ × ℕ) := [(164000, 3), (393600, 3)]
def bz_lit_1_6 : List ℕ := [416, 425984, 13631488, 1081376, 4325504, 8651008, 0, 14057888]
def EJ_1_6 := exN 14057888 13926528 ones_lit_1_6 131360 RL_lit_1_6 0
  ((jobs0N ones_lit_1_6 131360 14057888 RL_lit_1_6 bz_lit_1_6 5).filter
    fun j => !(skipJ 14057888 13926528 ones_lit_1_6 131360 RL_lit_1_6 j))
def ones_lit_1_7 : List ℕ := [6, 15, 18, 20, 21, 23]
def RL_lit_1_7 : List (ℕ × ℕ) := [(98400, 3), (328000, 3)]
def bz_lit_1_7 : List ℕ := [352, 360448, 11534336, 1081376, 2162752, 8651008, 0, 11895136]
def EJ_1_7 := exN 11895136 11829312 ones_lit_1_7 65824 RL_lit_1_7 0
  ((jobs0N ones_lit_1_7 65824 11895136 RL_lit_1_7 bz_lit_1_7 5).filter
    fun j => !(skipJ 11895136 11829312 ones_lit_1_7 65824 RL_lit_1_7 j))
def ones_lit_1_8 : List ℕ := [6, 7, 10, 11, 12, 15]
def RL_lit_1_8 : List (ℕ × ℕ) := [(98400, 3), (164000, 3)]
def bz_lit_1_8 : List ℕ := [224, 7168, 229376, 33824, 67648, 135296, 0, 236768]
def EJ_1_8 := exN 236768 40128 ones_lit_1_8 196640 RL_lit_1_8 0
  ((jobs0N ones_lit_1_8 196640 236768 RL_lit_1_8 bz_lit_1_8 5).filter
    fun j => !(skipJ 236768 40128 ones_lit_1_8 196640 RL_lit_1_8 j))
def ones_lit_1_9 : List ℕ := [0, 6, 7, 15]
def RL_lit_1_9 : List (ℕ × ℕ) := [(98400, 3)]
def bz_lit_1_9 : List ℕ := [7, 224, 229376, 32801, 65602, 131204, 0, 229607]
def EJ_1_9 := exN 229607 32961 ones_lit_1_9 196646 RL_lit_1_9 0
  ((jobs0N ones_lit_1_9 196646 229607 RL_lit_1_9 bz_lit_1_9 4).filter
    fun j => !(skipJ 229607 32961 ones_lit_1_9 196646 RL_lit_1_9 j))
def ones_lit_1_10 : List ℕ := [6, 7, 11, 12, 18]
def RL_lit_1_10 : List (ℕ × ℕ) := [(328000, 3)]
def bz_lit_1_10 : List ℕ := [448, 14336, 458752, 67648, 135296, 270592, 0, 473536]
def EJ_1_10 := exN 473536 268480 ones_lit_1_10 205056 RL_lit_1_10 0
  ((jobs0N ones_lit_1_10 205056 473536 RL_lit_1_10 bz_lit_1_10 4).filter
    fun j => !(skipJ 473536 268480 ones_lit_1_10 205056 RL_lit_1_10 j))
def ones_lit_2_0 : List ℕ := [7, 10, 12, 15, 18]
def RL_lit_2_0 : List (ℕ × ℕ) := [(845600, 4), (710304, 5), (439712, 6)]
def bz_lit_2_0 : List ℕ := [928, 29696, 950272, 33824, 135296, 270592, 541184, 0, 980896]
def EJ_2_0 := exN 980896 300160 ones_lit_2_0 680736 RL_lit_2_0 0
  ((jobs0N ones_lit_2_0 680736 980896 RL_lit_2_0 bz_lit_2_0 7).filter
    fun j => !(skipJ 980896 300160 ones_lit_2_0 680736 RL_lit_2_0 j))
def ones_lit_2_1 : List ℕ := [0, 6, 7, 15, 18]
def RL_lit_2_1 : List (ℕ × ℕ) := [(459214, 4), (360811, 6), (426413, 6), (229607, 4)]
def bz_lit_2_1 : List ℕ := [15, 480, 491520, 32801, 65602, 131204, 262408, 0, 492015]
def EJ_2_1 := exN 492015 295105 ones_lit_2_1 196910 RL_lit_2_1 0
  ((jobs0N ones_lit_2_1 196910 492015 RL_lit_2_1 bz_lit_2_1 7).filter
    fun j => !(skipJ 492015 295105 ones_lit_2_1 196910 RL_lit_2_1 j))
def ones_lit_2_2 : List ℕ := [6, 7, 10, 11, 12, 15, 18]
def RL_lit_2_2 : List (ℕ × ℕ) := [(372064, 6), (439712, 6), (236768, 5), (473536, 4)]
def bz_lit_2_2 : List ℕ := [480, 15360, 491520, 33824, 67648, 135296, 270592, 0, 507360]
def EJ_2_2 := exN 507360 302272 ones_lit_2_2 205088 RL_lit_2_2 0
  ((jobs0N ones_lit_2_2 205088 507360 RL_lit_2_2 bz_lit_2_2 7).filter
    fun j => !(skipJ 507360 302272 ones_lit_2_2 205088 RL_lit_2_2 j))
def ones_lit_2_3 : List ℕ := [7, 10, 12, 15, 18, 20, 22, 23]
def RL_lit_2_3 : List (ℕ × ℕ) := [(439712, 6), (14057888, 5)]
def bz_lit_2_3 : List ℕ := [416, 13312, 425984, 13631488, 1082400, 4329600, 8659200, 0, 14071200]
def EJ_2_3 := exN 14071200 13931648 ones_lit_2_3 139552 RL_lit_2_3 0
  ((jobs0N ones_lit_2_3 139552 14071200 RL_lit_2_3 bz_lit_2_3 7).filter
    fun j => !(skipJ 14071200 13931648 ones_lit_2_3 139552 RL_lit_2_3 j))
def ones_lit_2_4 : List ℕ := [0, 7, 15, 18, 20, 22, 23]
def RL_lit_2_4 : List (ℕ × ℕ) := [(426413, 6), (14057888, 5)]
def bz_lit_2_4 : List ℕ := [13, 416, 425984, 13631488, 1081377, 4325508, 8651016, 0, 14057901]
def EJ_2_4 := exN 14057901 13926529 ones_lit_2_4 131372 RL_lit_2_4 0
  ((jobs0N ones_lit_2_4 131372 14057901 RL_lit_2_4 bz_lit_2_4 7).filter
    fun j => !(skipJ 14057901 13926529 ones_lit_2_4 131372 RL_lit_2_4 j))
def ones_lit_2_5 : List ℕ := [0, 6, 15, 18, 20, 21, 23]
def RL_lit_2_5 : List (ℕ × ℕ) := [(360811, 6), (11895136, 5)]
def bz_lit_2_5 : List ℕ := [11, 352, 360448, 11534336, 1081377, 2162754, 8651016, 0, 11895147]
def EJ_2_5 := exN 11895147 11829313 ones_lit_2_5 65834 RL_lit_2_5 0
  ((jobs0N ones_lit_2_5 65834 11895147 RL_lit_2_5 bz_lit_2_5 7).filter
    fun j => !(skipJ 11895147 11829313 ones_lit_2_5 65834 RL_lit_2_5 j))
def ones_lit_3_0 : List ℕ := [7, 10, 12, 15, 18, 20, 22, 23]
def RL_lit_3_0 : List (ℕ × ℕ) := [(980896, 7), (14071200, 7)]
def bz_lit_3_0 : List ℕ := [928, 29696, 950272, 30408704, 1082400, 4329600, 8659200, 17318400, 0, 31389600]
def EJ_3_0 := exN 31389600 13931648 ones_lit_3_0 17457952 RL_lit_3_0 0
  ((jobs0N ones_lit_3_0 17457952 31389600 RL_lit_3_0 bz_lit_3_0 8).filter
    fun j => !(skipJ 31389600 13931648 ones_lit_3_0 17457952 RL_lit_3_0 j))
def ones_lit_3_1 : List ℕ := [0, 6, 7, 10, 11, 12, 15, 18]
def RL_lit_3_1 : List (ℕ × ℕ) := [(492015, 7), (507360, 7)]
def bz_lit_3_1 : List ℕ := [15, 480, 15360, 491520, 33825, 67650, 135300, 270600, 0, 507375]
def EJ_3_1 := exN 507375 302273 ones_lit_3_1 205102 RL_lit_3_1 0
  ((jobs0N ones_lit_3_1 205102 507375 RL_lit_3_1 bz_lit_3_1 8).filter
    fun j => !(skipJ 507375 302273 ones_lit_3_1 205102 RL_lit_3_1 j))
def ones_lit_3_2 : List ℕ := [0, 6, 7, 15, 18, 20, 21, 22, 23]
def RL_lit_3_2 : List (ℕ × ℕ) := [(492015, 7), (14057901, 7), (11895147, 7)]
def bz_lit_3_2 : List ℕ := [15, 480, 491520, 15728640, 1081377, 2162754, 4325508, 8651016, 0, 16220655]
def JL_3_2 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_3_2 196910 16220655 RL_lit_3_2 bz_lit_3_2 8).filter
    fun j => !(skipJ 16220655 16023745 ones_lit_3_2 196910 RL_lit_3_2 j)
def JL_3_2_g0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 1, [15, 480, 491520, 1081377, 8651016], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_2.map fun _ => 0))]
def JL_3_2_g1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 2, [15, 480, 491520, 1081377, 8651016], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_2.map fun _ => 0)), (7, 3, [15, 480, 491520, 1081377, 8651016], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_2.map fun _ => 0))]
def JL_3_2_lit : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (JL_3_2_g0 ++ JL_3_2_g1)
set_option maxHeartbeats 0 in
theorem JL_3_2_eq : JL_3_2 = JL_3_2_lit := eq_of_jobsEq (by decide +kernel)
def mm_lit : ℕ := 33554431
def zers_lit_r : ℕ := 17523518
def ones_lit_r : List ℕ := [0, 6, 7, 10, 11, 12, 15, 18, 20, 21, 22, 23]
def RR_lit_r : List (ℕ × ℕ) := [(98400, 3), (164000, 3), (328000, 3), (393600, 3), (165, 3), (337920, 3), (405504, 3), (99, 3), (845600, 4), (459214, 4), (710304, 5), (22197, 5), (372064, 6), (439712, 6), (360811, 6), (426413, 6), (14057888, 5), (11895136, 5), (236768, 5), (229607, 4), (473536, 4), (980896, 7), (492015, 7), (507360, 7), (14071200, 7), (14057901, 7), (11895147, 7), (31389600, 8), (507375, 8), (16220655, 8)]
def base_lit_r : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416, 0, 33554431]
def J0L : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_r zers_lit_r mm_lit RR_lit_r base_lit_r (10)).filter
    fun j => !(skipJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r j)
def J0L_g0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 1, [992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_ex0 := exN mm_lit TT ones_lit_r zers_lit_r RR_lit_r 1 J0L_g0
def J0L_g1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 2, [992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_lit : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (J0L_g0 ++ J0L_g1)
set_option maxHeartbeats 0 in
theorem J0L_eq : J0L = J0L_lit := eq_of_jobsEq (by decide +kernel)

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
theorem item_e_0_0 : EJ_0_0.all (sJ 98400 32832 ones_lit_0_0 65568 RL_lit_0_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_1 : EJ_0_1.all (sJ 164000 32896 ones_lit_0_1 131104 RL_lit_0_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_2 : EJ_0_2.all (sJ 328000 262208 ones_lit_0_2 65792 RL_lit_0_2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_3 : EJ_0_3.all (sJ 393600 262272 ones_lit_0_3 131328 RL_lit_0_3) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_4 : EJ_0_4.all (sJ 165 129 ones_lit_0_4 36 RL_lit_0_4) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_5 : EJ_0_5.all (sJ 337920 264192 ones_lit_0_5 73728 RL_lit_0_5) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_6 : EJ_0_6.all (sJ 405504 266240 ones_lit_0_6 139264 RL_lit_0_6) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_7 : EJ_0_7.all (sJ 99 65 ones_lit_0_7 34 RL_lit_0_7) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_8 : EJ_0_8.all (sJ 845600 295936 ones_lit_0_8 549664 RL_lit_0_8) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_9 : EJ_0_9.all (sJ 459214 262336 ones_lit_0_9 196878 RL_lit_0_9) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_0 : EJ_1_0.all (sJ 710304 38016 ones_lit_1_0 672288 RL_lit_1_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_1 : EJ_1_1.all (sJ 22197 5249 ones_lit_1_1 16948 RL_lit_1_1) = true := by decide +kernel

def TR_item_e_1_2 : List ℕ := [14579663196515616,346530029248235859,14580046294281314,7290626609645761,21645731452796737,18112252883217649,346496476234392818,353632765278196417,346494805148132547,79204530605930499,353708717920473605,79240528158622032,21794341705288517,14582084389899072,79206567504464066,264201181263365,678258100957300222,263426577187306,25436538835121761,346651316113913953,353633535932373556,353643862073721169,14616059184741940,349911546846511298,346533528309184560,21718401922152478,349986663014695202,371555945204184624,115460893785600,115276087263444529,371528214212016976,14616452644950576,115946780568864866,115310008004917585,115311980182348997,14579663082531653,37270361215402227,371516808428108066,115946887372416097,21792404978717520,530259512269105248,18147852349346355,350137752865486896,347474776875642050,3644627285173395,21718413942142562,678295648235538625,21869078808674790,14578097554852081,7326655037402305,353708680677996190,7366925109381219,7289831537197153,18110675220645889,7290634593061057,14504126857464001,353706336185080418,7364193566602754,10897961805693169,14693154709957920,263015028550992,21868328450368609,21717639634894896,14657196522765169,264205513387203,25474864623797374,346379723618531472,25288564320723892,346379731772258352,21754412688762147,7440120991236193,7365763117458531,86426733509457601,368098911903762637,375198516816749809,360883442528654209,18035913792761664,353556462529967906,77505253097665,7326633381719234,357314857792658209,353716593318383713,25324958325030720,14691197815455888,349913895248176323,7291393228514448,7289839860802705,7328586241778785,94605778909209745,7291984118916290,7290634594383601,353557245329358435,10823298889093778,346493223068092564,11008722117436417,678146133132974595,353744691316781583,21755294179988016,79205307926252355,7478105096125253,7301694966349632,79206567503570017,21871124927548229,364490027329711395,36894513899105331,7289827584666915,21871124924387425,36894547361143299,350212138873501726,116623107805921010,79202992561436257,526877407518722885,364304477305506627,349950289240433762,75952222486417,21905868166456417,115272454907685985,116322508258693744,79206567545175696,353556067200745061,7289460540417313,346502697530720402,367986186543831555,50350951728424033,7329356683623949,50357213791635649,115073634641005,349961671585834224,678294483068270785,353557225072863466,679091681108441185,349914258947194090,7289831535893328,79215218607011617,10971916150957165,349913874779389513,7326625187266753,350112034465445523,11083981354504801,349913874704698225,368022193360118882,353556829447225488,14663491196829795,36593926755891024,7290218837910864,364527954473900544,79203758756097120,347252473790765573,7289831450060019,25476034810894851,7289823381737616,360770733433281121,76722579814274,367984225741897827,350176132015575938,353706356614054082,7441719668066593,357200575282335747,678182156214723075,21757564148051434,21871124967702723,10823200288975680,364605064312808738,353558394923452706,50348555000718337,7327795372729453,59137375558533364,14503731572892769,11047852036311602,3908318010485905,21718397803706398,36894514927122529,58536210451249251,58911925091743390,7289823384861507,7598213644761118,678266759114708638,381186908661234,94680825314162787,7598213644723202,7293084618176542,37270245713227586,21645658076285761,7365759041498209,75550]
set_option maxHeartbeats 0 in
theorem item_e_1_2_chk : chkJobsTN 372064 298048 ones_lit_1_2 74016 RL_lit_1_2 false EJ_1_2 (decR (unp9 TR_item_e_1_2)) = true := by decide +kernel
theorem item_e_1_2 : EJ_1_2.all (sJ 372064 298048 ones_lit_1_2 74016 RL_lit_1_2) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_2_chk

def TR_item_e_1_3 : List ℕ := [14579663196515616,346530029248235859,14580046294281314,7290626609645761,21645731452796737,18112252883217649,346496476234392818,353632765278196417,346494805148132547,79204530691749891,353708717920473605,79240528158622032,21794341705288517,14582084389899072,79206567504464066,264201181263365,678258100957309438,263426577187306,25436538835121761,346651316113913953,353633535932373556,353644644831510865,14616059184741940,349911546846511298,346533528395003952,21718401922152478,349986663014695202,371555945204184624,115460893785600,115276087263444529,371529005123542865,14616452644950576,123235821106514018,115310008005802321,115311980182348997,14579663083416389,37270369369129203,371516808428992802,123235927994999905,21792404978717520,530259512269105248,18147852349346355,350137752950421552,347550704381242562,3644627370108051,21718413942142562,678295648235538625,21869078808674791,14578097554852081,7326655037402305,353708680677996286,7366925109381219,7289831537197153,18110675220645889,7290634593061057,14504126857464001,353706336185080418,7364193566602754,10897961805693169,14693154709957920,263015028550992,21868328450368609,21717639634894896,14657204676501361,264205513387203,25474864623806686,346379723619416208,25288564320723892,346379731773143088,21754412688762147,7440120991236193,7365763117458531,93640637453022913,368098911903762637,375198516816749809,360883442528654209,18035913792770880,353556462529967906,77505253097665,7326633381719234,357314857792658209,353716593318383713,25324958325915456,14691197815455888,349913895248176323,7291393228514448,7289839860802705,7328586241778785,94605778909209745,7291984118916290,7290634594383601,353557245329358435,10823298889093778,346493223068092564,11008722117436417,678146133132974595,353744691316781679,21755294179988016,79205307926252355,7478105097019205,7302477725024064,79206567503570017,21871124927548229,364490027329711395,36894513899105331,7289827584666915,21871124924387425,36894547361143299,350212138873501726,123837003595759346,79202992561436257,526877407518722885,364304477305506627,349950289240433762,75952222486417,21905868166456417,115272454907685985,123611548796342897,79206567545175696,353556067200745061,7289460540417313,346502697530720402,367986186543831555,57564855671989345,7329356683623949,57571117735200961,115073634641005,349962462497350896,678294483068270785,353557225072863466,679091681108441185,349914258947194090,7289831535893328,79216001364801313,10971916150957165,349913874779389513,7326625187266753,350112817223235219,11083989593166433,349913874704698225,368022193360118882,353556829447225488,14663491196829795,36669071503701840,7290218837910864,364527954473900544,79203758756097120,347252473790765573,7289831450060019,25476034810894851,7289823381737616,360770733433281121,76722579814274,367984225741897827,350176132015575938,353706356614054082,7441719753001249,357200575282335747,678182156214723075,21757564148051434,21871124967702723,10823200288975680,364605064312808738,353558394923452706,57562450790556673,7327795372729453,59137375558533364,14503731572892769,11047852036311602,3908318010485905,21718397803706398,36894514927122529,58536210452133987,58911925091743486,7289823384870723,7598213644761118,678266759114708734,381969666450930,94755970061973603,7598213644723202,7293084618176542,37270245713236802,21645666230012737,7365759041498209,75550]
set_option maxHeartbeats 0 in
theorem item_e_1_3_chk : chkJobsTN 439712 300160 ones_lit_1_3 139552 RL_lit_1_3 false EJ_1_3 (decR (unp9 TR_item_e_1_3)) = true := by decide +kernel
theorem item_e_1_3 : EJ_1_3.all (sJ 439712 300160 ones_lit_1_3 139552 RL_lit_1_3) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_3_chk

def TR_item_e_1_4 : List ℕ := [21794325350851776,357125430380083539,14615669885856866,115276087220521058,371516570686466885,3758819427251762,7290622573461650,37270229569348705,364339319526504958,136914521509988593,3758819384503105,346456050353318686,357202544322918910,37270237638150385,18074268912892414,18148239440377513,7403343601738896,10822425946601473,357277289494737694,357314100724039778,136913751151331377,14578101461403952,25361376975175779,7365771187140243,14654065530493538,21867142168922306,7328202975936002,364377721799605057,349989027555276387,14692388346303074,360921063399372482,14504506048249345,7364201765008944,136914146608850019,349875527814392656,346418984995066370,350138171875147971,678373528389309264,386018594177699346,25665861645453506,14579646848363811,21793567096728917,386321521529023779,21829981431725905,7738475581232931,7440911858516162,357200567465227824,14653629475504371,18036329621258019,21794141724802850,25286232354343107,357315756185420067,3834746764748112,349876697690903041,353862080566954081,371594748619676210,14542074387758594,346418078491491841,10821642919888994,371779463913228578,18036321299417329,50347772204138305,21719188629831269,7290622488093793,23067898135520403,7289843808061634,7290997603776145,3834339120423937,7327004462134942,112737592304883,346342933827726433,7289823381276865,14580454066007137,14579654956950625,14580453895695602,7401782334671042,226632927126625,367984612999706401,14580837247362243,7738347841500722,18072320088094366,25362143555572368,21794342131611939,25476442329139248,21867142255211568,353558411397227618,36594522148285729,7327004502804675,25326523742727315,353707913847205056,7254216267448659,367984612999706403,7365359592926305,353594409975318768,3833177170987201,346342933827284065,18261748083603457,115077753110065,357201736974729313,349874349460439041,349986663057618576,357201736975185553,357163781334087507,7290227033676336,346507288502363187,7289839818353762,351753351337995360,357125805393599569,349989410777780736,3833568548103266,76722621825169,346342933827726433,21718006339862113,25362159863054115,360770725237073090,346530017015857441,346381305101826051,7291005884900451,8428720945084466,25362538796335201,116623214903623779,368136476038112353,21905880481976883,115272067730379459,25361768481924208,21869890060741970,25401297622477874,18074684755593265,25401285264928034,349913892288713571,10972307402906307,10858424361942672,7327008369967393,116623083385880208,25436521892860419,368134906572209810,10933569087634945,350100187355391072,7403351969138978,14654020812383233,7289831450078304,11047464298142352,136915304265557090,7327408071605763,14668086247110145,10821638929282802,353593623310073954,346342954211582978,25326144678901442,18112244727711937,353556878114368609,8431067848472112,21756781345140001,21719192621313264,7441686632890659,228174023126306,14580453897451011,368021418756056067,10896797263555635,25625932944390432,7291445718122689,152792521294850,404129261031533377,115274008275876672,7303896884782181,11047073002407938,613665886372131,22166176450167454,11050322008680094,7214687294157598,37495684282936417,678256518385806145,136914513569031663,14503735482236739,271595618]
set_option maxHeartbeats 0 in
theorem item_e_1_4_chk : chkJobsTN 360811 294977 ones_lit_1_4 65834 RL_lit_1_4 false EJ_1_4 (decR (unp9 TR_item_e_1_4)) = true := by decide +kernel
theorem item_e_1_4 : EJ_1_4.all (sJ 360811 294977 ones_lit_1_4 65834 RL_lit_1_4) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_4_chk

def TR_item_e_1_5 : List ℕ := [21794325350851776,357125430465018195,14615669885856866,115276087220521058,371517353445141317,3758819427251762,7290622573461650,37270229569348705,364339327680231934,136914521509988593,3758819385387842,346456050353327902,357202544322918910,37270237638150385,18074268912892414,18148239440377513,7403343601738896,10822425946601473,357277289494737694,357314100724039778,136913751151331377,14578101461403953,25361376975175779,7365771187140243,14654856442010210,21867142168922306,7328202975936002,364378512712015681,349989027555276387,14692388346303074,360921854310889154,14504506048249345,7364201765008944,136914146608850019,349875527815277393,346418993148793346,350138171875147971,678373528389309264,386093738925510258,25665861645453506,14579646848363811,21793567096728917,386321521529023779,21829981431725905,15027524272609059,7440911858516162,357200575703889456,14653629475504371,18036329621258019,21794141724802850,25286232354343107,357315764339147043,3834746764748112,349876697690903041,353862863324743777,371594756773403186,14542074387758594,346418078491491841,10821642919888994,371779463998163234,18036321299417329,57561667993976641,21719188629831269,7290622488093793,23067898135520403,7289843808061634,7290997603776145,3834339120423937,7327004462135038,112737592304883,346342933827726433,7289823381276865,14580454066007137,14579654956950625,14580453895695602,7401782334671042,226632927126625,367984612999706401,14580837247362243,15027388379149874,18072320088094462,25362143555572368,21794342132496675,25476442329139248,21867142255211568,353558411397227618,36669666896096545,7327004502804675,25326523742727315,353707913847205056,7254216267448659,367984612999706403,7365359592926305,353594409975318768,3833177170987201,346342933827284065,18261748083603457,115077753110066,357201736974729313,349874349460439041,349986663057618576,357201736975194865,364452821871736659,7290227033676336,346507288502372403,7289839818353762,351753351337995360,357125805393599569,349989418931507712,3833568548103266,76722621825170,346342933827726433,21718006339862113,25362159863054115,360770725237073090,346530017015857441,346381305187645443,7291005884900451,8503865777829938,25362538796335201,123837118847189091,368136476038112353,21905880481976883,115272067730379459,25361768481924209,21869890060741970,25401297622477874,18074684755593265,25401285264928034,349913892373648227,10972307402906307,10858424361942672,7327008369967393,123836979175718544,25436521892860419,368134906572209810,10933569087634945,350100187355391072,7403351969138978,14654020812383233,7289831450078304,11047464298142448,136915304265557090,7327408071605763,14668086247110145,10821638929282802,353593623310073954,346342954211582978,25326144678901442,18112244727711937,353557669025885281,8506212596282928,21756781345140001,21719192621313264,7441686632890659,228174023126306,14580453897451011,368021418756056067,10971942011366451,25625932944390432,7291453871849665,152792521294946,404129261032418113,115274016430497600,7379041632592997,11047073087342594,613665886372131,22241321282922238,11050322008689406,7214695532819230,37495684282936417,678256518386690881,136914513569031663,14503735482236739,271595618]
set_option maxHeartbeats 0 in
theorem item_e_1_5_chk : chkJobsTN 426413 295041 ones_lit_1_5 131372 RL_lit_1_5 false EJ_1_5 (decR (unp9 TR_item_e_1_5)) = true := by decide +kernel
theorem item_e_1_5 : EJ_1_5.all (sJ 426413 295041 ones_lit_1_5 131372 RL_lit_1_5) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_5_chk

set_option maxHeartbeats 0 in
theorem item_e_1_6 : EJ_1_6.all (sJ 14057888 13926528 ones_lit_1_6 131360 RL_lit_1_6) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_7 : EJ_1_7.all (sJ 11895136 11829312 ones_lit_1_7 65824 RL_lit_1_7) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_8 : EJ_1_8.all (sJ 236768 40128 ones_lit_1_8 196640 RL_lit_1_8) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_9 : EJ_1_9.all (sJ 229607 32961 ones_lit_1_9 196646 RL_lit_1_9) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_10 : EJ_1_10.all (sJ 473536 268480 ones_lit_1_10 205056 RL_lit_1_10) = true := by decide +kernel

def tc_e_2_0_0 : List ℕ := [3692423256615744,375310871141005342,37495663854810769,350213287788132382,37496059226138398,79241311399463473,357101213539392005,357317319965170227,57564920901818928,136951722929572049,349880362663343912,346655233672816414,95206834335315458,678108165429385777,349950673498946034,364340504368495390,361083025169300254,346655233887312433,18072703357033250,136917799051677890,136953263986200773,350028303885596264,371669966755577666,364308154200553106,678333987457878914,18073518812873490,346454901483370033,375274456681678992,59137775179775808,18072378690753171,21679326585300766,15043806091524099,364339721906606594,37270229486201858,357125829981808414,346492831901990449,37270245963981555,25440023878341121,57564920966400194,136954454513481425,347258739929052685,364565147955190320,136917774590497008,361083025252873832,364340504623274544,357126238854517634,3719681586146161,187878304396801,678143916334606558,357126596957583855,375274831582837246,57564880148275008,79241315077781105,375274831581467237,369192391793211266,57598840665317184,36669475153433105,368072346720227522,681977333065541374,681751116326910442,36894909567616615,375274831581067294,349987846674659377,93630376200420962,353632888429489361,36894547361125009,79206567547359793,357203706270128645,8497602300395666,681751646562484464,681750732755396074,349912701922425322,151875737049745,14579786306775262,36894547361162160,357426915435833566,681826791734973073,79206567547817580,364416415523274341,123611586334364305,349988620257741360,346531611746308659,15715416040985426,354768513963199344,681864615858304611,79206567545163372,57561272450049125,353865215547560561,678145753898832387,354768514393061866,123611548752986352,123611586334843778,361079111379875473,79206567504910896,364390294860813125,681750766214779537,371817798112494058,3719693767044144,14812113551386846,361079111381654018,21682407256427376,79202971964800657,346418136073640453,681826693720822417,360920627686361578,14580471049818772,681829029043011120,79204541474074090,678145753898827877,349911526769179114,225830041141442,346342534209746974,57561280603789872,36894897124692593,681826260938647294,14579663069998570,136917733886447860,347550704395047757,36669138258360145,357201765642392112,364339702255274640,357200982928410864,14582084449983025,346455255368514334,378843828085656384,93669893628770352,678490526091207281,357201753282636591,101969869495177777,349953093907531920,378843853304959728,364380885445202160,79240537550075953,14616048921919301,364316740079127412,3720068757080259,14812109474379265,3909112830743426,678145481425512190,357126589228530159,375274831581141790,93640686379010880,357352023801968657,349911559627482910,681826272999690434,14616065255326956,123235825271427316,357101213543893824,57598840874483760,678146924170105349,347550708499228138,7477306017117744,678146924131762032,14591453063695975,36669138258350928,350137091716010544,21871165737222432,346648967844973104,349987849637681712,8497602302165136,681751646562484464,681750732755414802,21680459792234991,10860805778406960,349876714039935216,357351272379824638,57560893302657218,378881400470150993,115273624972077940,678717521778281297,357354396536520295,350139720742654609,349911546726306624,681865048597741105,353746387883852263,346532748258714768,681865146442432656,346379723878644207,346380116017526832,346380123020306206,57560943155286576,678144172246553105,678722222780468839,93668348106945127,37270249825817101,678116469632384832,36669178092268135,37270336329668830,93636772587427870,79216001366556877,57564945374579533,93643817420860229,347550705830836237,346492827911831184,347550704425451856,349911534669990771,36669466876354417,7477302195081410,681750765959975425,346304965743683820,368524703474155344,3722812529688433,115310826641899011,94755981900672293,93630751270516225,94605811269313549,346419248421676034,346380131129283458,7327013895125041,25487441457490800,371553601048837920,14579663070930718,679389916958710658,371554389291940330,349911918148078224,357352837939611888,14591453082278448,360883055099263006,371628366790827840,57598850180560944,678715960504481393,349989406700913418,36669083647578675,349880313742313616,371628489589461552,349962462497820912,347252474775882385,357128158041557328,94755973705777248,375274831581499586,678110207559404352,57561660694740591,93634334636285773,79206608282913613,15414833541298381,679091681452603584,678488174180187370,987042380988018,36894645630196510,14429463771461662,679396172946482974,123837045208843018,37270295560960030,58310800486807294,115282308514260190,93640621149167429,79212805104706573,679093245684522829,37270296240409836,94605811269351934,79202703483787294,57571142202731341,79216001369358161,679396172871324493,678258077014407655,94605714104731882,36894645884926462,14431770431346910,123611684603914750,36894612590540830,123611652243810526,93631179976455934,14591493797925709,58911933082733378,94605811948903198,94605738820163614,94756002920360446,7595865453746398,93640621144717054,57567293647948621,136914521522872133,14591493797925709,1292316980354882,93631277821253662,94605672671852753,678266775421315582,58310899010981490,115273625136622366,94605673438918856,36669178347136798,93634399862590274,115273608831737677,37495706022660293,79204171154642974,136917733836570437,93640637456621389,678110183098195789,679393824935788143,58536210452134375,57571142195525374,95206838546184293,678262820869840706,37270368689652495,678107811206846686,679398521486949991,37270254975400426,57564920909048640,79204146454451045,57571142200049485,678335641813527365,36894644950598127,123611586334517470,14429464196134942,36894645885036766,58686549366548254,36894645884953822,36669113541993502,58686548432238622,679093245514727232,7595865715489263,57567203947240222,679093246206425288,36669112862451948,14578097554548478,136917799055769410,14431794891540689,94605811948903198,36669113796843550,94756068574849822,136924061118040896,115285480329139021,79206567517836113,57564855676504909,679093246621366373,679398522162003564,123235822008024298,37270336329595390,94756003175164702,679091679999147843,679091680436042226,679396173213579762,679396173206501863,94756068574701804,36669112862598910,679093245514653505,36669178516931820,94380245974509310,36669211131959518,36669178347108094,115272183112382974,679393824601448261,94755961915324914,678194720936913694,1289968961699047,678260562284887874,679396173895711210,679093245941889514,678496785188273386,679093245941889522,94755961905592807]
def tc_e_2_0_1 : List ℕ := [678185327842440958,14809761505328370,123611652243810526,123611684603914750,36894612590540830,93631179976455934,14591493797925709,679393824673056770,678258077024140050,678258059690392042,678715957713550098,678715956689911407,58686482956401135,58686548432238622,115285504790347584,79206567507200849,79208981013039944,115276087225073480,115276021995183953,678488173828153169,678717523226475271,57560943155291916,57564880137658181,7302453255852872,57564855679177537,79208932090678097,115276087224999752,8501516480821265,37270295561070334,678269955378290496,58536259361253996,678722218487867902,679097942226783474,678490522446478959,679091681452604647,678488174180187370,987042380988018,94605778909358590,36669112862489086,57560983924037854,8200937151746885,36669178347136798,79208981017463618,115276087225073485,115276021995183953,115273631176657745,115285504786836293,136917774601620293,678494437251987473,678488174177533162,679393824935788146,678490523133032938,37270254975401191,678335641813527360,79204953912312303,7602127435579213,678185327843400478,37270237638132199,7289962586552062,123611651734166302,94605713424627454,123837021002512126,136915361934428354,93631277821142033,678260537830738769,678185327842394898,15717760541375724,57574338458381086,678258075748543304,57561017048451858,347252473705812593,368293007213056656,37270629145760497,353862863238510334,14616045000198288,15720108385227507,357352813436930928,354466369893321264,350028214194618001,361978496391297072,361079111378976912,124062413334631059,79208981049236162,58686878279038760,93636723663622704,115310010972787217,681826289274915653,346346121509388775,18072328368739009,4994]
def TR_item_e_2_0 : List ℕ := [tc_e_2_0_0,tc_e_2_0_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_0_chk : chkJobsTN 980896 300160 ones_lit_2_0 680736 RL_lit_2_0 false EJ_2_0 (decR (unp9 TR_item_e_2_0)) = true := by decide +kernel
theorem item_e_2_0 : EJ_2_0.all (sJ 980896 300160 ones_lit_2_0 680736 RL_lit_2_0) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_0_chk

def tc_e_2_1_0 : List ℕ := [3610918594575168,11084641806395038,378843065921355312,32575643674228369,50350951732902720,349912729095404353,136954046615699092,3644915810853985,357201350223050398,50347376574999408,375426323800013189,681751124317850161,353561501489439846,353782312357778065,678109344022909584,346382479578249702,379142837441492016,678346499039192500,349912692445593906,29095873537140148,350137768140500638,371553209669939998,379105644176538480,368211767297757841,678109376637817392,357126600720854502,357392391287896896,349911550897703475,346507292366449438,50384619230197681,678144168083879525,375461915412806406,10821639055800288,29471597574957888,678346498698559876,50347372497970482,50384565765601157,136914121976034821,50385731622031875,7595086986362984,342493353092016,353869125301740190,59137393137357457,28945588075471969,136951315371961488,115310802139130979,50347405370783333,136914668024527685,349915052910219649,353556976004200033,357167030423966305,136916902903878576,136952481442517379,136916233578533475,3871136888934915,113919927415582,378770258444794366,375503767809090193,10933952273132401,378808644413979504,36593931128694148,3719730839703940,349911544254264094,3607796475744913,3720489900292606,37270624855276030,378956149664983873,353570894629945152,357201769678580881,29095873764931635,346573993717200484,350178059569144656,3871141007381424,7602127349660158,136917253048771684,681977369674441827,50350951793037798,349877916506815301,357166545577145953,349875120035920756,349987845624104928,357162994503106368,357167030466659473,368212790767168320,28858755552376371,346270532641395076,32500890306630288,3685290515730436,683630554166088240,50385739818258918,50384948870052673,50347384686540293,29236769997207941,349912367781115441,681827055633202033,381190856786694,357125422168023940,50387693185488433,378805513421274625,380646115620189745,357351272548323844,368021406524134032,10822042368004705,353822208755771038,58236014001279844,371854608661467696,50350951728871344,23068276054507105,350212105919255089,10822017906832944,353822213133439537,7327051302224017,346383249802931093,7295359510674240,7738738965591985,3720056522946480,375461915112940132,357126621063293833,378808644413979456,353819448720075550,10900032512168592,678147303191888017,7454186554669542,678144172372190353,36594318177690726,32500894932472753,50384953370626564,3948658450818433,349951593623118480,10858844218751856,378843065921355409,7289835653440608,7552838152336944,7252283975259024,378843449019093508,349874754638796433,28894333790200464,379033271947556452,36594530387399044,36593931128689296,349955409526336368,3945923379712560,3720851427267460,37270241672541697,28893551032821120,28859138615163316,349987066581505636,357200584792561585,58235626354217521,349990193583765648,353862080821334064,7252654658904676,353593643440029840,375461547851948932,375503768238569476,136917701210962752,349914261996463203,681714354900335424,353561501493421542,349953061292642736,379068499869705886,678487391411779636,7294503625832550,346380110532633745,50384561651988528,350212888676607077,349949930219426644,357126196856108977,7738384870352016,32500498969819968,681942557123486212,678147307564732518,357426392585877990,36593931131380324,349912309685364382,378845776743123507,678144172075366033,115946784563439366,36593926759402321,7330143561228958,3648042769992240,7820521189586590,681939760606129249,7738739220391014,29194913121150622,29160132850252608,36593931131376004,678186816109913758,353594401826420838,354688672707039745,682016903524002963,371781000299298918,50347820698204992,36593931088876133,379070844321052318,353862080869054516,3645698568366964,36593935414834846,349949930265027505,50347820740179792,349950272931265345,681939789157038912,371781379574120550,29160132850252608,50350951728898948,375426324052628065,678186812080797700,681751148893213158,7294503625832550,678144172117386385,681939760650347622,7738767843370470,678146545106302468,682016899239678438,349911917804796006,50347820698205043,371781000299298913,346342982325009216,3648055292569246,357201350223013534,115073635115859,7738352255444638,357201732985910833,11161744221026352,7738734978943777,50347820697265822,29196503012537857,7738343893832068,32725933128317811,371779035293578896,32689168058317632,50347820740179844,379070848143517057,301418656201536,7738767846061726,349911913680184990,678487391072048019,7820517200247270,346380118686351504,354688672707067731,50386913912471184,349911649233474529,32725933127406003,32465703447314259,50347820743299456,678144979336347653,357200950358587494,36594526353449572,349955409526336368,3945923379712560,678144954960548740,678186816409866726,349911918399338982,346873619322653520,28859553897463345,371553609503347588,357089044271736478,357090344686379953,50348163409040017,357426784466449928,36593963448537648,353561507693651377,353561501490762288,7217866528842291,50353300003111056,357427203791551297,353819860482839088,378730368635009860,349911909688702897,36593935415461297,36594354867688368,357125805477246622,346648189068965760,678147336063848881,349990193583765606,3870346021664688,10821634639216180,50359562064995472,29156953148388880,50347820743746436,349911913723094113,7738943108267521,32575289537438353,357201350223008692,354688672791536688,353561501574844801,32538515531152944,32766636536920900,29159301928260484,50348155255313044,682016899197187600,678146520390755430,346382462931056742,3946281936680784,10821634640110131,7290226905818256,50347820698204993,11162554240656769,683629763426205840,50385727927379046,678144180484357729,11103810754471014,371516472883597968,349989015322930564,32541206709146116,678409947265656196,353819860531034214,357392391349363636,371553609503347248,357200962672425792,10822017906386590,357100422634994545,28893575493112753,678445175102017920,378843420655761510,349989832903021204,349911918099436176,349989407001958276,112725318366769,28968312555454608,349912696480902196,7738767593853843,357426784466883408,10822017906833040,3720460274122560,32538850027697668,3647264381052574,116848517713371748,50347409231766964,36593930834574145,10821692265182878,357166717146468912,75186873635377,37270626979051153,32500170269987473,29236774100221732,32576063892001152,353518869729268224,29471597572166064,357427179372331057,50350951729363776,346348461633076037,371516811518071297,349961671586272083,7738759476426577,371553598294603829,368249580418498948,338184410909523,36593935415267716,50347384940450304]
def tc_e_2_1_1 : List ℕ := [32576426392255297,678487391027422129,371554380372916710,32766273696070512,349911909564447601,357088636628329105,50346989617821744,353519281453169477,678106999361060500,346380893248878342,378996070649651861,50388863034737808,32801110579510085,50347820697712228,50347409192423811,29159688640232257,678487390984950148,375461549185186086,678337101746293584,357125805477209382,368209659997863744,50347820742861360,29194138177786371,371779035250254436,375235310807479347,32876642625758878,678337101528219792,3873118540981350,375426719507986078,3719730839271070,346648188767847934,681751144558439856,7820517200247270,58235618115993744,678143784858329758,50384948927505894,32876226743242757,678146553348941233,357427211945703174,11196971504865844,11162554282229856,58235679860392033,349912692403140629,10859015358489744,354695721992911680,349990197570851376,369123509111293489,378767521516170288,340532596740531,371553598302571349,357125833930752004,382377967401521808,678107415328957825,10824007674590982,50388862782837168,379070848143517061,304549690899264,22166559425701534,349911522300423838,36594526264966707,7738352255481502,349912313255274142,7738347628279344,50347772375616001,678144196918338145,10822054641067110,50347776065426016,353561501447912261,681942109136933424,32465670832401894,7738384870347697,379071211279016497,681717122837719945,50384948990755590,350213279508762629,58235655399667633,353862084557984305,346648190892434068,353593619023984177,357166117814778000,50350536398393904,351790952588813189,349989835322119824,3870350098993200,681827047605974686,353593623055269990,357200689771192990,300974744719924,50350511979676036,350213283544070977,353822571597938832,678410338521994129,375426691009274982,371593941913008960,347481821821805616,22166559426143617,349914257961408048,349911909903679584,349877113575215716,371745038119762752,346380926287532545,367949792385262517,346379723273074608,7289835568505953,116623148909470366,346383274518913636,375198904522658305,379108783609528465,378846759221715556,34342360710280708,357200595410494608,357429910871752848,357128153753900545,3644936452624945,353784607805330259,29197289892782692,29236770326329732,50405333566547377,50347384685646433,36594330660453985,58235626269720672,357426001708656286,353781868191994516,7738384870384228,357125809558058928,346873623058086793,350140483419130416,112729353196180,28894362412402174,353822188329902736,32540810953020337,368250099749683636,50350951728898704,678144987492291077,378769849237518822,50384948950674289,50347376532840961,50384973370577285,346347610031706721,367949788310555187,50346989780203440,357200962672425793,36594322166588062,58236017690202768,379068504451306320,353721188244321792,678147307613342256,36593952741458406,349912696401754992,357163410678396574,354087518889899572,378808644452405808,678144168126347185,378846164084991750,58235614124115505,349949486011687582,681751120436540976,357126588234998886,678109739016845333,375426324139751910,29236769986595764,28936190948032900,678186816409876126,357351243797965926,678410753935702848,50347376617734918,29160132850252609,357351243677236084,50347384644063792,10821638759404129,36594351006317427,58235655399257758,378846163997406817,385982171394794497,58235618411951664,3870749883775486,7738771922925214,678487395185653348,50347400993105670,7738767846494597,353782312357372420,50387721133667998,349912696397331267,50350951772213907,7738763468788328,346873618935199390,353784604155333169,678144950884122676,371554380372916710,682016894781520752,371553609503342694,350213283540942336,7294503578526864,136914146437658545,357164164943691376,36594318136605552,353822604552189598,29194549988309041,22166160143008180,7738763469230736,371555949408035376,58235655399257758,58235618411951617,378808717836400513,11159909879321139,349953134640823104,378846164082341377,50384565681094753,357430310361911905,29196478338610846,349876424374778688,371628745882477060,3945918798149278,371554025343465118,346648185079223188,58235655399667633,381190858560144,381190901944708,378770636108911152,378808644474533425,375461907004279444,378808644413979456,353561501538077572,349986699918365328,350138159606937648,10908642848292960,349955409524839300,7738384870347600,681753468286117534,357126624930751590,378769490975199892,10822026102580273,350137380623524510,678447523421808000,46458342]
def TR_item_e_2_1 : List ℕ := [tc_e_2_1_0,tc_e_2_1_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_1_chk : chkJobsTN 492015 295105 ones_lit_2_1 196910 RL_lit_2_1 false EJ_2_1 (decR (unp9 TR_item_e_2_1)) = true := by decide +kernel
theorem item_e_2_1 : EJ_2_1.all (sJ 492015 295105 ones_lit_2_1 196910 RL_lit_2_1) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_1_chk

def tc_e_2_2_0 : List ℕ := [3767510928273216,32878216802055838,32464921028792880,382599875115150674,346494809179865525,678145375434848592,21869865385012714,385953698294083392,349876318843851268,349877916506815299,25401338856018628,25251379005164402,86419228430232914,349877989886331277,36593926925778672,681715896336023093,360926542704329190,346605177862371358,346531635868216611,86416896249336245,115272079836660013,346532377530608453,36593927012514675,50347013947236867,25251873311960360,21869885984293296,36593951427182883,678109372010247838,21869495033150214,346570740891975410,25251024899216112,21869877834611568,21873440588626752,364454399874931395,21909003235135875,21873440588626752,21981437208018723,22022874149917060,21906288214327632,32690729673096000,368136492517684658,3760434244316499,350136994550364670,393423095396795952,678487397183843619,346648185079216614,58235679860392368,21869881864081968,36593968029728498,3759993607744803,360959390630093470,50347388977100446,364455194862883208,21869885983897246,32465769101360979,115946784650627088,371519603916120912,368174064891129123,346530424458129289,364489706272306846,50384581992557859,25436562956554757,681941342600774066,364529548658885867,346873622973152137,346530424958811890,361034539030052405,368894949992663332,389778567398545534,679092462794866224,50384581988134374,346495192234765160,346609095726399216,349877513065826596,678108947976613205,29462205253663979,349876318545248690,349876322622232606,364339334488338240,21645214125502272,21869865353686851,3607339571113251,94606079923004062,50386930221252100,3644928210014216,364304477421347523,79259742245929251,349913495634250565,346530029248245072,25251012120545568,346570740849051939,29841065112043248,360959390165564981,32466534428966404,32616367718427940,265770988268882,346570740936668548,360997741561024944,349914261955341673,94681420359335760,94680820806013490,350030554275806066,350102119960779792,364340903817060937,21904722528441027,50350503783509330,364715449597370888,530224084326952227,346606739296663198,21945397732121379,21870685906385328,537472833477530352,346495176097178307,28895528565121731,678108960463307189,86416852476083435,361001687463309133,681750749229649924,3644545027314922,3795201400920190,21867158349988990,21869498466949246,94680820806009123,36593968029816958,29159325800276638,385981388556084196,50350951731110933,389818100534013221,346494784934154244,21871092319718261,346605544945981776,347474776919017493,86457983010965040,21869494606826317,25701876783152643,678487392095680566,385943857247159046,21871092350624304,25251012293055030,3795201487112214,22627945880737918,29193763529719299,346577850436746048,678148497923940867,21877395187287563,36894534455061508,21869910445078174,678487391238836739,346605182577949158,58235679860396740,29841841709420932,364304114240744736,386397082075327779,360999371800378176,86416872258410787,393646181338165072,678712825227940278,22853381490064134,346570740807036195,58235614421806368,346494911906166814,94305097361590659,32951102967936291,36894530378198020,36894547361143344,389778179886738723,50350951793033283,86426733520170821,350289219202892173,29166435677182468,25701876916701892,364314359186791443,21945397775934576,94680858087922179,368174064891129123,86474041904950563,361301410902330061,368171716659807792,86426733551058485,368136879774598669,3610918655120451,28895137186226883,94680853420511616,25436908899855797,364341699396195843,349913907815846691,32615952695806467,22248309463824816,530600227986046467,21904722529114128,25251012293055030,21906654962223126,678487390984032771,678144168384703974,21869877954899434,346530436680208899,29159684942893440,58235646996030482,389778179886785182,683631300485620803,346570744629510634,371518580966234403,32951013616636611,360957796452974953,678144172078034256,21869877955341802,86474824662740259,86416851659097613,36594318344928781,58235650733556096,350327578665048190,389815752302664242,36594525970322448,21906671272786800,32465666165396310,21981536067060146,21906671313448272,368289872448731190,86420430682094400,364719383517118861,681866992597662528,21869494647865830,678487391026085667,679092463867116006,386133243902596331,29841841711595952,389778196529940868,347478690707965731,29156199016278578,86420430722285859,25476442499902765,678148502215781715,347253257534552550,389815752302691893,58235618288116272,386360667616518814,50347009785425187,50353300006271813,21906671478428168,21869494605421251,50350951728875858,3759614374970888,58235720968812190,360922979994149616,678371184321560547,21869495461362922,58235618332344387,678487391026085860,360998915612775174,382640603023863122,21909415261187954,94680841487625507,32465769101449342,94680821274965424,25701880736241790,115946911408919286,29159738031886896,94680923741946293,360998108393030302,389778196529484336,682092044068995742,679092467044682214,21869494604984555,94681412250730563,36593968029816958,29159325800276638,385981388556084196,50350951731110933,389818100534013221,346494784934154244,21871092319718261,346605544945981776,347474776919017493,86457983010965040,21869494606826317,25701876783152643,361681048430334870,25436909364435070,58235618157166371,679091684244452740,368176416986557930,29156227973232286,79242110070571061,25440806426471725,94681416327593475,32465666165396018,350101753167422110,94681416282472181,94680820806013968,381190816093008,678712825606611460,364344035103011051,350327578665392880,349884211244599728,389813403991735108,346530043388985316,364340903817060864,678145370844888771,389778546844681450,678108972692598098,346609455559982315,263398253723664,32465694742838837,29159688641089968,21877395150679876,32466102689295651,349876893596715024,32875869293498883,349884219333745205,389778179886743236,364341699396205635,349913907815846691,32615952695806467,22248309463824816,530600227986046467,21904722529114128,25251012293055030,86474017440650070,25440803416558381,346567968580097091,32850909207765508,25440806890962435,94680923741951043,86416851659093042,346530400244628301,25436888917254814,58236005714462211,350250110105394192,36593927099140611,681715896166242430,350101757076554987,364715140516162898,50347372455106851,346577842320141704,606625314324771,3610486910140420,21906651178640067,36593927099136048,385953698326829182,349876710178527794,360961742859991872,346494822130309150,28861902173044803,79241731087274980,364715429467848397,346609499803435299,346530038259234864,385956103632418180,364339342633228414,32615992942507678]
def tc_e_2_2_1 : List ℕ := [21871092353269586,50349724765056342,94680821062204229,86416876080438288,364490035492368205,338547333639459,29159359004418718,360922605309278258,29158922359729493,79206567547359748,389817317776223525,3760018158320448,21906288252887710,22627167200151890,25477266361619523,50357254559404467,21904730936543624,21871124967301874,50349749481041238,346573895876508485,346573895872513540,678145778870976292,58235614425761298,361032973729479166,21871092353684019,683634068805971235,50347372842990054,50386147634649608,382601073721936709,347253257534556963,389815752302691893,86416851659097650,28861902132378445,346605545200292836,385981437689018014,530261701798948178,50384965637552158,25402488236043560,350253672856732082,678146153857482243,346567968580138470,22248308731323364,4060193410405443]
def TR_item_e_2_2 : List ℕ := [tc_e_2_2_0,tc_e_2_2_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_2_chk : chkJobsTN 507360 302272 ones_lit_2_2 205088 RL_lit_2_2 false EJ_2_2 (decR (unp9 TR_item_e_2_2)) = true := by decide +kernel
theorem item_e_2_2 : EJ_2_2.all (sJ 507360 302272 ones_lit_2_2 205088 RL_lit_2_2) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_2_chk

def TR_item_e_2_3 : List ℕ := [3695554291313472,172983605299836001,15720112503682669,346883016107718145,353594014561614334,353595571802431296,124062841195268977,353556430003178352,678183310060609344,10860401534110191,346883016234230977,350066121083238910,7327008664632286,681751128127730496,681752726339439863,18111492288923250,353873043139341170,349962552188831953,681865419000863282,349959461926266356,151382617313753186,678144172543843301,18111466488675575,14588452450759488,3644915767098334,123235837414396464,151379897824203266,172983604959171365,679101859965620840,386031941489904111,357464348307966192,172983609436359408,357200575197368840,136914925036925813,353632765463972369,136952886168926210,15723240114862097,79241372238795362,346886925818043077,349950672563088244,36894933734722416,37645953351764162,375514730621975518,368528613187558130,37270271524861585,678144577139329584,386020151770430231,353873039490501265,59513142017070193,400484378133591600,350062208334673968,368296921001567426,59513074963826882,11385604130720400,37270271524452382,357351243677392704,172983252011443445,349914006680265224,678144168436419266,681750791355433455,37270629143986671,393498995785616112,678143916844215070,3945507159214871,18448860895914238,37645995688635025,18111458076797833,95582557873299314,353635227319325335,136954829584588030,364312108800604337,18186990158771761,172996671094327537,350178609688672328,353674634847572881,349911913680251134,364414595073643106,37645957597169904,59513519257017553,360883060512012336,94756068574696368,3648047011439665,165807281547335902,57598844695225553,349911934452877928,354088301898972673,350250456382682878,14504114583949874,94606071687880512,37270624897262737,36669471635262146,36669467084700768,57560885108200272,15414837134704133,354467939088978529,15035195318954206,681751520108153713,36894933775761898,36669471635262146,386133288408829779,7215869163916848,357098123321529168,93668818004817840,678713607983941841,372080401247324935,678490526216803539,678146529054081514,353637510363759367,372004465850726544,678490522446477364,681751140567368466,57560893564926442,357652317064661192,93630800364550174,14579712498857485,682051345206465074,682241138747984362,372004465848072679,57601972293580851,346886927238445064,360883046989288177,3948674711861758,18072353294890750,165769733594852210,18075063735972689,3688419772145523,378768687284710558,350103464913189696,57564855717549218,151088992605029,57599252466658462,681976562378148677,94756369373873782,371525914902975312,371554400086834033,79259726067651312,15723243788751461,36894509781968066,79240939753808638,678146520475685765,18373286382226199,368516089450838066,371553629976119952,18074702672368560,678144699942059575,3945507159214871,7252357852616734,350112817223226145,79242093895366850,357126303659659877,15717764229866688,346883016189989665,115272446794676734,353594026750593137,173023525606892736,678144979294769765,367985399708289514,681750791101076112,3608555112088042,357128154737031169,37270233602898430,350137352395929698,59137351182301104,530297693166389762,681790001949430561,382411663735505682,349911625112538768,349880403389064339,350175324977515152,123837371369409361,79240153574651906,347252477781358189,681790001694654000,386208919618045162,682277627437060656,678108169465087210,14588346490178327,350137344917260848,678258454754672688,368894165195558503,678498349632901680,349880338202159343,400785696190351970,18223400594423616,123461650852798272,530335232925387315,37270233565028161,371553605522012258,360847097078365438,123836983250789378,349912696395073730,347252477828336498,681723417513475730,59513074922245743,400483949936912638,94380241854629713,57598466205141557,11046673426429741,679091681445530160,985475792684266,346423704264036912,357201761493519216,678498350033221681,349874337879669519,12737471106203280,346886926217459763,115276127989584432,350176493930720081,163685914315632,361680269405333758,678145767241960081,136951698383439082,357251527539081416,14434183936373568,350062657021933058,18111466230469488,349884211191155575,678494435812641600,681790257901781778,369204137405891818,37645957767919731,678144212970552286,368040987742390767,14618397267836784,115278435539016290,678146569313121800,59513474502190580,123837021427143216,371522050034194992,3617213278915444,393270841447955422,350112874303484736,115285480359548066,151089674736497,79240157248215070,382375235614214989,383622535977030193,357350955145749745,58912320813907776,371553598047767138,123837374629795870,18599503594452629,349913973386069234,357089423594517363,368528614601766960,349987488237601008,346308887730378385,678144172117381971,18148675665218327,368894162489554993,371554429052865072,353673069586797457,165769713416065585,18075063735972689,350112874299314739,3611032787834018,393270841278114046,386362595729783616,353633144350629696,368290659024636146,349914715119751728,681865402788274033,136917709360644591,346883016234226381,357127828152243025,189448410904318,357652230349614238,36894509950547998,681751524265413553,346651320055044586,14819936926677022,357278941598971536,59137393562030833,357169403200983600,681825886684531202,4061901277810284,349912704590883070,37270621216295618,681901442339217216,4100126749222663,136952888827624414,349880362663343720,346659147461848222,48094]
set_option maxHeartbeats 0 in
theorem item_e_2_3_chk : chkJobsTN 14071200 13931648 ones_lit_2_3 139552 RL_lit_2_3 false EJ_2_3 (decR (unp9 TR_item_e_2_3)) = true := by decide +kernel
theorem item_e_2_3 : EJ_2_3.all (sJ 14071200 13931648 ones_lit_2_3 139552 RL_lit_2_3) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_3_chk

def TR_item_e_2_4 : List ℕ := [375198508789549248,165769453896464208,15720112587723266,346883016191758945,346380893290019326,346381676007275328,385956886435297296,681977337311232243,349875698689032692,151382620995176641,16154555350040165,7368270176632752,681726613816899121,124062817030816244,18036321472115568,124062845452692288,357125809526811504,165769709426837136,14579786816672258,14619987287364144,136927192191589346,16154559341498993,678110248324422192,349875515529225711,364340110438439472,115309682357515922,151380305675559941,124062425479420421,3950191267181424,346456062499121950,346435274572086238,681976983640679664,3720876145496564,681714760205825278,678144180356942023,23443999454675143,346423537241405950,346659143700662932,16154573522932752,14580083028054672,681751574537896176,349875133661233366,678145003797579408,678183318330458326,37270271524866543,18223779559652160,165769356221637168,368098252892683874,678144959347935889,681750742772809942,37270633050556911,681714734137196352,349988620013550063,16154958875212658,136927192192040784,371892948929155601,151344065884405393,151383404092244165,18297762404004677,165782775304516848,349916232986989058,23443987354730352,350338275972970225,378768304102956912,16154695489098387,349989053753184821,682201984553828233,349875906822291767,389738634243618865,14819936970438290,346511206579677744,357203347465190208,7289060923754547,678108748081577522,124363395763716407,58311162522952802,10933956266729328,681719479307564784,357126204884659687,11085028520140659,357426384617060353,371628749917763326,357091820488434430,36669463481535123,58310758997969090,23443987866831938,371930107631030833,681750790421156403,385981437603171079,389742947547121489,7252277419406590,10934747217594000,7217874681275134,364305716279566992,57598515104528209,371782174567813637,57564855720212116,57561288803504645,165769379578658408,364754566932848450,353869129463934193,678488173784317969,23068275801901543,37645971396825840,58311162437589552,14596068239549182,16154559639222102,364340487976106974,346417328854251262,36669076004782323,173023533929624830,371592530848830051,36669075623474737,36669466916168446,151341942137541267,165808847143747781,371892948929155586,187878347325073,360734323304761441,681825877585482384,681751902897950319,349986705055147794,10859989899622080,681901417619638320,3646477292028215,350025034410506258,357352022619966096,350287641537698642,360695584693099058,7370642912039568,123837382783858225,123837382789157520,14580078950762690,346342546484140272,22842446186746417,136914933229834896,357088624793602664,368023363502677104,357204085220818801,681715121567814432,678144180356942023,115310789921323207,346423537241814531,173020802389093296,22842446186746371,357090385434628752,16154559383542518,357090344623291200,136914134419395074,350063010353203400,16154959088669328,364452463149811442,378767509239122114,346504940060018737,346504940241799921,346456429591426608,360733536278531184,136952489509218814,678144979593828867,4020688428485108,349875529581968350,371517202983688753,364341283005159938,14665737763620912,371554391920656240,357126592568882737,350064295920604272,683629755015071473,18072739961653551,151343274972870192,357126592186667525,349987054479620928,23443599967810418,346417723678708226,18036445555261683,350099775634208496,681715113288081265,681901434054918343,364342078169137351,389742168907759344,678147336273514654,15027775639170359,349875576383141522,368097737871444528,678262739538688510,23068288116099378,349875576425599536,37646397857341296,349911909750159413,681792341010052898,3871561474179567,136953671544715006,58311162608767491,346874405815885680,37645957686114046,349876448875280162,16154958960995184,37646353113500208]
set_option maxHeartbeats 0 in
theorem item_e_2_4_chk : chkJobsTN 14057901 13926529 ones_lit_2_4 131372 RL_lit_2_4 false EJ_2_4 (decR (unp9 TR_item_e_2_4)) = true := by decide +kernel
theorem item_e_2_4 : EJ_2_4.all (sJ 14057901 13926529 ones_lit_2_4 131372 RL_lit_2_4) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_4_chk

def TR_item_e_2_5 : List ℕ := [375198508789549248,158555549952898896,15644967839912449,346883016191758945,346380893290019326,346381676006381376,385956103677507600,681977337311232243,349874907777516020,151382620995176641,8865514812391013,7368270176632752,681725831059109425,116848921240977908,18036321472115568,116848949661969216,357125809525926768,158555813636998800,14579778662945281,14619987287364144,136926409433799650,8865518803849840,678110248324422192,349875515529225711,364340102284712496,115309682357515922,151380305675559941,116848529689582085,3950191267181424,346456062499112734,346359347066485726,681976983640679664,3720876145496564,681714760205825278,678144180356941926,23443999454675046,346347609735805438,346659143700662932,8865524746621968,14580083028054672,681751574537896176,349875133576298613,678145003797579408,678183318330458229,37270271524866543,18223779558758208,158555460431798832,368098244738956897,678144959347935889,681750734534148213,37270633050556911,681714734137196352,349988619927730671,8865918336669554,136926409434251088,371892948929155600,151344065884405393,151383404092244165,18297762404004677,158568096756888816,349916224748327425,23443987354730352,350337493215180529,378768304102956912,8865646797722259,349989053753184821,682201984553828233,349875906822291767,389738634157799473,14819936970438290,346511206579677744,357203347464296256,7289060923754547,678108748081577522,117074355226067255,58236017775141986,10933956266720112,681719471153837808,357126204884659686,11085028520131443,357426384617060353,371628749917763230,357091812334707358,36594318732839571,58235614250158274,23443987865947202,371930107631030833,681750790336221747,385981437603171078,389742947547121489,7252277419406590,10934747217594000,7217866527548062,364305708125840016,50384619229755217,371782174567813637,50350951776646804,50347393013666309,158555483703885416,364754566932848449,353869129463934193,678487391026528273,23068275801901542,37645963158164208,58236017689778736,14520140733948574,8865519101572950,364340487976106974,346417328769316510,36593931256971507,173023533929624830,371591739937313379,36593930875663921,36594322168357534,151341942137541267,158594951353909445,371892948929155585,187878347325073,353519644757133409,681825877585482384,681751902897950223,349986705055147794,10859989899621984,681901417619638320,3646477292028215,350025034410506257,357352022619966096,350287641537698641,353481688903260721,7370642912039568,116623486994019889,116623486999319184,14580078950762690,346342546398320880,22842446185861681,136914933229834896,357088624793602664,368023363502667888,357204085219934065,681715121567814432,678144180356941926,115310789921323110,346347609736214019,173020802304158640,22842446185861635,357090385434628752,8865518845884054,357090344622397248,136914134419395074,349987865605392584,8865918466085520,357163422612162290,378767509239122114,346504940060009521,346504940241799921,346455646833636912,353519640488692848,136952489509209598,678144979593828867,4020688428485108,349875521343306718,371517202897869361,364340492093643266,14665737763611696,371554391920656240,357126592567998001,350064287766877296,683629755015071377,18072739961653551,151342484061353520,357126592186667525,349987054478726976,23443599967810418,346417723678708226,18036437316600051,350099775634208400,681715113288072049,681901434054918246,364342078084202598,389742168822824688,678147336273505342,7738735101521207,349874785471624850,368097737871444528,678186812033087998,23068288116099378,349874785514082864,37646397856447344,349911909664340021,681792341010052898,3871561389244911,136953671544714910,58236017860956675,346873623058086768,37645957686113950,349876448875280162,8865918423346032,37646353113500208]
set_option maxHeartbeats 0 in
theorem item_e_2_5_chk : chkJobsTN 11895147 11829313 ones_lit_2_5 65834 RL_lit_2_5 false EJ_2_5 (decR (unp9 TR_item_e_2_5)) = true := by decide +kernel
theorem item_e_2_5 : EJ_2_5.all (sJ 11895147 11829313 ones_lit_2_5 65834 RL_lit_2_5) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_5_chk

def TR_item_e_3_0 : List ℕ := [3695586906258240,4174060543847521,378842649826123006,350138126690512030,115310790348655536,349987845658102277,10936701455579185,371631880990075539,681751907504737392,393197640853939703,79241312167414710,367984613221747205,392150063043601,378842641675860958,350213287744007326,136952478142843826,349912717222169101,10936700434593841,371631880990066323,681751923812191344,393197640853930775,151380270065798070,353556430272023045,350064551793775347,378917794701227952,37270633015323511,364565534920261488,350136994975474704,37645953223942704,95582981813359248,682053264689882257,681717237030864492,682280280586498668,681717237030864487,165769750533401191,3945511152013937,357201449511775390,364417206480985968,371631114857728752,151379502597131376,682280280587368229,682056444475303412,364493555596247540,400682166698562101,357176358329695198,173021173656533040,346659147377201773,57601975981625904,123236224971231761,368300835344807762,57601975981625904,376406291743999601,172996703709286420,681901417918287749,682202013048871415,361089287231137559,361086935280340176,364644997105775712,95206842575755825,37646345637481104,682057194616452192,11160972372502004,346659147461847262,3720900606355678,165812793632255134,349887440057223185,400448371020462288,678144971314105201,124363395853959959,681751177174209170,393645803108549098,346651319760915316,375514726461480144,151380281006650231,378920142933465989,678258063463082206,357502373042531828,3948370007418097,354100821610146046,79241319291308593,79242097836455525,681750791780110853,364312019109603948,3617229618575282,346454901483071710,93630397473879696,681751911008816753,357204098136914410,357164552561085168,346886929852881553,364340496512067838,357201741179070718,4170600770420930,390170305230715870,368528617773153940,682277129827895857,372005256771090932,379223058453608499,59513091103321246,18601093576512150,346655233759891970,37270233517963774,115310793736497984,37270633220854277,349880362624991040,349955507412933168,124363403917048318,151341963856464528,364339721911915013,124363395763432606,151341950549676150,681902974985204549,37645969490667282,346419256833308305,682056392126777910,14578473918414454,18041197071743808,349913503662690867,151343103916288562,354100822007298053,386058886244651810,375273270315284115,14429377867599797,371629553441192926,124363034661814466,682201996652897520,375273262389344756,678256514513653687,18523592141508214,151398705960172510,364340508458793797,393197641851456724,357126646647901110,124363387609668862,378769103208249269,353873039490496567,354776346001451571,349913126247593521,400450364393962462,357201481192248242,371707021537643377,37645957855517233,151380272808569086,349913475514349573,151379486282598962,379223062128419717,357201794097902400,347562445923901299,364339702603855921,364339701578446896,151345566213121822,379146023377113605,36894909616054080,123611956440233716,428414929776]
set_option maxHeartbeats 0 in
theorem item_e_3_0_chk : chkJobsTN 31389600 13931648 ones_lit_3_0 17457952 RL_lit_3_0 false EJ_3_0 (decR (unp9 TR_item_e_3_0)) = true := by decide +kernel
theorem item_e_3_0 : EJ_3_0.all (sJ 31389600 13931648 ones_lit_3_0 17457952 RL_lit_3_0) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_3_0_chk

set_option maxHeartbeats 0 in
theorem item_e_3_1 : EJ_3_1.all (sJ 507375 302273 ones_lit_3_1 205102 RL_lit_3_1) = true := by decide +kernel

def tc_e_3_2_g0_0 : List ℕ := [3610918594575168,350515440362824801,4246865089750032,357201382837958302,3948625874833968,678219712870856350,679325728693478706,367984625490848277,357504697279370163,346507288517823409,3723191589436224,371554030858872478,678107043909761904,357126624927213030,378811131300707136,10934768936471089,158593389889079859,23068276054502512,353862080439155568,11160197726003760,50385764280738965,349987845310401025,36593930788950576,350290797030946462,350515440362830128,379072772335056912,10899959132224320,349911921833913118,349950068832812886,353869129378540798,357163964623281985,7595082568880689,350212892205823636,50347376575045491,407998840472238917,36593930746483489,353721184164357790,50347820697758256,346507288374993413,353725102199591568,371783731797407280,7738771665484608,349951634348866368,681751519629866643,678147336273946095,3608130276440166,117073960320218782,23068267819389073,3869980585873969,371553248101082782,7738352255881872,349987869771577392,37645961884144561,7738763468797491,7289831534110366,117073955693505363,11163300903406228,158593382319274032,357501533293131664,682353069419488276,23443596077414711,349987066580858110,357125414401751088,357200625560974992,11275682867877696,357125418090263326,393470602888550256,349912720941622422,50388088176566931,8865518810102600,678198553400342065,36594322251891183,357090385389991582,117074355566695062,346873623100052257,349876489600153246,389666624710915728,58236018029964385,357126592188939120,158555821618192944,357576722848447297,8865518804292385,346507288378979998,678144954960101424,11310458786593254,371553601303638814,8865518845457662,371553625509997630,678146545361535073,678112523259799302,357351248022976629,357204868049723953,50350951728898998,678198553399015493,357164210782255590,346304961936640561,3869980585874064,349914261957094462,3613266870598512,378842649828666430,349911938523764544,381187166980944,353556442442050657,368026231277118096,357427167185106864,349953061292634910,10936700422207537,678144168103758387,36594322125373559,349987845350377534,353594006322980638,681751517462281780,681830969418547511,10934739106340373,357091812334707358,50388088345081492,7289464962304520,58235618157636241,678220095774804913,678147336273946095,136914913232566758,349915052949557859,23068300225084224,11160173734631568,151380301348754452,678112661827155557,681825881535860853,349990193923504614,3645698482400926,7606045254428926,357126588235445809,349990193582078785,23068275673167745,378842641630009152,349990193582078784,8640484093491073,346342933657870897,357504697280264496,346507288517823793,379068891246139200,353873039151642673,678487395185644176,350363569044160998,50388084656584752,379219156620572168,346648185079221556,354087514727207856,678198553363676020,10933956390085943,682130007482402742,244204166735348,7606045254382846,36594330327774769,23443599922131553,36594330279105173,50384957399774878,379071203017738760,23443595887223905,386056569991230718,346308101280774197,382943097968841360,36593968030179985,357201349716552720,379071215101066800,678143842441372318,357200954641614342,346659144622553139,36593968030143120,50347376491880256,378768287708176997,378842258410896241,682052481804736657,172983250822349574,346648188857513475,349949914674651795,36594318732839857,386285143505859120,58235679860912785,378845776756389936,37645963158164116,36594330320687665,378842645705832094,353560009145513521,350212890120934036,9015804350484627,50350951772209301,50384957399742437,353574812534100584,11160197729123184,50385772516746241,678222456050530277,378842287450080006,353862084522212209,172983252010996849,36594330661320483,50391211307890225,349987078873331720,378844994325072721,371594862771877534,386059697346268081,158555483703931537,173021984977605217,37646357130690147,407666714460189504,349951634394379825,681827047605957886,407702162999928119,386019531474150046,357315819678955155,357351673523074993,50347376493622132,4250778499611464,682355417182914622,158555809945369350,357129005779869505,59513507002497076,678144172117436982,349916281570096245,23443622299685424,376342101443474545,50384619230197297,346873618934282117,349986675513562992,349877916548790288,349876489600554288,350331133306360374,172983601270246705,346382911888151043,682052514422750072,375366785238319590,681750751011475969,36594387355226886,681827071981745814,681719471158257414,346380524289589734,350137776544151088,682352731076977299,350212138534159110,379223094916772497,682052514425404224,50347413309506310,682052152085733992,393195325196353842,357094160572676928,393534006255641136,58235679860838960,349987058427604084,353574809707788344,3651177836893104,50385731663197438,346648189447190408,349911584003658773,357130176340714128,354087514728976952,678198553363676020,407666714498491703,357394739599729204,379072780620157592,379072443720697824,8865518805789556,349911914153683829,50347417726112592,357203822076301928,59513117301084820,173021181473180977,681830178980811265,678144205075571831,172987253582128247,50385732343976840,385985367803939336,678148515716396977,357090344667768582,58235618119237441,3720106003548720,371553998498908222,353869129463026513,678148876864484212,357203699770393367,407698221057329808,681751935431506752,681826273211990133,349912301210450406,22166176450466448,678108609469961137,3870350095859829,173023525946697982,681751903110751304,349990193764252134,346359347026799473,59513078955299472,349987062904736304,173021185487250480,346342967968780808,357127804795221553,407923683453531792,357203716247762590,371556736390384272,349950052524913918,36593931470197392,9015814412154526,7252711735887796,681826272999653526,3645368849212902,353862084642486241,50347805152919092,386057385364345448,393270830616095998,36593968029701044,349987062563223697,9015808599009840,158555817519598513,681828613076606800,9016207962624495,678144180356492542,4246106450744853,23443637162849950,173021960182925621,36593968029701187,393195292724312209,379184368153033536,349876448875280308,349951634393485873,3684636438552432,678144963538501729,678112523257190711,357200999295989877,4061860461864241,346343104630011550,678144963029792305,8865910268172774,357126596365699728,357205322107332382,11275682867877696,8865518930391838,349987841184902206,357427195765618224,58235622277833361,389642721805542046,8865519526246033,349987841269873150,7289081899103902,678148126760858160,8421674798343654,349989403024378512,357426787955014464,36594322125133680,382943098526649168,36593968030216849,357201761693824560,58235622277833652]
def tc_e_3_2_g0_1 : List ℕ := [1207779004588702,50387305757157022,678150442589124097,371554380130500102,381187166980657,378808644409947649,37646356748212032,50347385025394512,346359351144669797,371519603914756752,357126262551356062,378844986171345556,346648188732373825,50347046855841072,353725102285438472,346873623099194929,678198553361104756,23443599922090295,50384953044159024,23443999709492741,378807217557272112,357125440468751184,681977345128823664,3613266907288038,357426412922512030,357126592187326328,378844990284571294,682052506184088437,23443600346736102,678112523257176724,357426417231968373,117073956206606641,350137344079415956,375503771891727217,681750790336221697,385981400741107221,389931559818251185,58236018159771456,350327358088058688,36593939288618641,173024313083836465,378843473354651715,375503772267723262,50347022394659860,353725102199628869,375503772012471217,346511202077714206,678147311262228336,349911909820938357,681828613118881438,371519718066939380,681750734534153142,22166555049354534,36593927099140656,173021185833656880,681750734534153091,22166555049354534,678487395185653296,58236034001246694,681976587341822832,158555878695125766,36594387867958081,389931559491778614,158555821497449281,357200954175559489,8865556087509648,23068300261796502,58236033998541648,8865524746621584,681976554341552688,4095780565432806,172987294307892190,346511206579659363,682052522618516112,379034192805544710,385947509653698097,23443987865947057,37646357130662544,378842649785524032,682052506184088433,151345492829061894,50353300002258725,158555846339458664,681827080604073793,8865515411749638,23443622299249726,393271216179227281,353574809707788344,407698233112977264,681976185254908755,357125813779544166,23443605821920081,158555821880047537,371969045461057345,393649312659881520,378845777337661492,10898491499377438,678110248367341392,378810992729319174,172984171430486686,349912327437144680,349914661530623856,3726371589355056,50385739907167486,389794576878581768,50348192584988304,388231995050789,50388088430961310,353725097929390088,4096592153722512,357125850578461342,353725101909015412,386586472554091297,172983653966953438,151379486119802883,353873043847429637,678110174989973040,681751968088431383,36594346631685431,357126633080517886,353725097867506942,353862084642928657,50384594769034804,3948621946145288,36593968029742750,678147352585418398,353721184466909670,353721188240810881,678144996154335792,50348204523141237,158556379851191816,682051707242205697,371558293747808562,379184441533175616,158556379851210385,349878030659121985,349916618465164854,371518111740252723,349911560731567774,349874907777547921,379071239821048798,151345606939416384,678144954876083717,408005111033248230,8865519100261630,349989406700518366,346873619577457296,357163948315809600,9015936548148534,681830178637098238,9015808345040372,357125831189383729,385945968549782456,681715695933619059,23443599924717044,349949930264547889,3948674798126737,23067882082872382,678198553400342454,353873039490496629,678144172796859505,678186816371343671,350136978922783220,681976554217435968,349915835707352166,158556379851210582,3720876359270209,4250417348553790,681982849357214974,151379137015824695,678148909773405701,37270621049075829,50350951772223414,5]
def TR_item_e_3_2_g0 : List ℕ := [tc_e_3_2_g0_0,tc_e_3_2_g0_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_3_2_g0_chk : chkJobsTN 16220655 16023745 ones_lit_3_2 196910 RL_lit_3_2 false JL_3_2_g0 (decR (unp9 TR_item_e_3_2_g0)) = true := by decide +kernel
theorem item_e_3_2_g0 : JL_3_2_g0.all (sJ 16220655 16023745 ones_lit_3_2 196910 RL_lit_3_2) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_2_g0_chk

def TR_item_e_3_2_g1 : List ℕ := [158559388580477833,349874736817968976,357204900965414552,349877916506815352,393614508002066262,678144168683260849,349955548179777045,115310814552378480,357205297391728229,389931559433888881,23068300647103348,678146516967246481,349878030698300949,50385731748577104,3720109401897800,158555813465369621,117074367456671824,378843453283060278,37646356761483072,50387297264156688,50347425925462853,3946285974380357,346659147461838910,389683063050518065,7294507742974753,349880264822159184,389625921013054320,7291543608423985,349880264819532432,353862080442694512,357200954259863476,682167991322211889,346380923163949175,681976586919960433,117074355226076951,346648188856628737,349986728751948435,379334657644213918,349950052525367953,7289436123910800,7454192367886899,50384948870052673,678147303149434373,349949881897334886,681751117270928304,378769461975771669,349911910003193905,353721184078538398,173040746278713264,375235694031721345,371556728088505488,349886649148535616,371516811520725555,349913909004932017,678143785365683760,3946277602382135,50347385025408097,10937087549568101,349951634394380112,50404550423648112,349912327436706917,349987062503975998,678487391024730672,681826264718091366,354700418153399829,678144963029350324,8865910480454127,378767102036686896,10933956306068016,349914298648426320,678143786639703601,379068858928779575,357126624927212640,678144987574576276,681826264760116724,378807176739078261,357426784574355505,158594164520177808,378842645706241921,357126637119372096,50384949124856692,7330147595122565,23443604044544905,350212889951064625,50350951728871440,50385772431811685,357166957082899976,151341950289503376,347474780994958853,349987849638764352,349953175402772401,3607909908632400,357429527985911038,349991176059726481,357205387592379512,407698677828449336,3607909910402352,357131808359691934,173021177972514680,404222368396829571,117073992935526960,8865975454659124,378730490982889392,382375227576734257,50391219636413086,379068891627705128,158599647815765904,50388471315887617,158599647815717384,349918175745603088,378768279641775936,393235009087431312,530865171197130292,350213283927108862,354700414461818929,681976586913767284,357204085333484663,36593936858682000,349987078875105940,678498349635556273,349987058512488981,678487391030923923,346511202311191014,404222368399474800,3876243072901779,353725102200040510,682352706615760176,378805635730723302,8865519189207697,50388116690226101,3869980585911365,346359351144197182,357126238090548240,407662800669499248,8865518845920817,407664227611833265,681751517291942833,349953061293094005,353573242918194000,350251051992703637,50347805152901233,378808644452405864,371518177013457552,681751124322274225,357088628563043445,678107390740812438,681751910924698095,678112621058506869,7289444530667634,378805611265970740,357502311932078737,386056582268746560,50384948954987377,116252060087909,349987841269873630,389794576816816798,357726967962564241,4246865089750033,58235655399257758,678144197090452126,349912725371468271,681755825010677568,158555821880042996,681755463611306785,36594330320692535,678144988002825886,357350852419071282,50384949124856692,530487139864868741,682354675699726846,115272471341224053,349915052828851013,37270824725040435,115272447048995376,349916610184648517,379068883729666712,357426802217783953,530563067456288694,371932505082032926,36594326472505392,3720876402074740,681976168777628638,530484750822859893,357125817707819518,8865910269591360,349912696441950771,353873039490496561,407701360497014833,357126600341053301,158596525193601694,357204868011643393,378810992683307576,368001038601337342,526706741874314355,407664341763501118,378842678282221204,8865515411754289,23443991300095536,357125850323154483,37270234202319892,357426058785219219,530222302570854910,357204134255442910,683632877981004436,371554383807931703,382428830137835328,357125818132956720,23443622299243344,678726132155085457,50385731749466229,389642726137619045,3720884127626164,240294708164254,136951707047704222,357126624800446275,379031069971033150,136914167463469110,678110174985540483,36594322255439634,681826273338094366,393159823614296370,357126624803847050,23443604385970232,158596525192689310,117074347157279344,357427167227620273,678487391070354240,50384957059575558,378844989950523269,357126600342795072,357126638408354640,50385793474345008,378768328859875205,353725104075241009,23443599922094736,350101923848026945,357203699770839601,23443600261824052,371553605768858161,3644924261411902,353862084898190590,378842650081288854,378844986171347857,681753115337495188,8865918378502671,23443599921200788,357431090417257108,50404550553064084,357351251866744328,23443600175986224,357204134217544560,379369083442779700,357204134255878801,52]
set_option maxHeartbeats 0 in
theorem item_e_3_2_g1_chk : chkJobsTN 16220655 16023745 ones_lit_3_2 196910 RL_lit_3_2 false JL_3_2_g1 (decR (unp9 TR_item_e_3_2_g1)) = true := by decide +kernel
theorem item_e_3_2_g1 : JL_3_2_g1.all (sJ 16220655 16023745 ones_lit_3_2 196910 RL_lit_3_2) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_2_g1_chk

def tc_r0_ex0_p0_0 : List ℕ := [172983217764640414,8114067896500813,43415758831564806,158555426122358592,86644055614685776,683671752694628934,43738246535982357,172983258468882240,23443596311897571,353483841529239654,115272630221220865,22937135206671569,29158536921809257,86654402058295104,531615190180608,44411343073406014,678110910323668998,27167175118402871,5410524018783936,158555442427971070,34344307278545200,115272175553151267,158613399181984898,455606734749816,23443596311899198,678110950735838309,367910067593338390,678118858659864588,227978036408943,533920637562449344,8865514983704350,23443596070502208,16154555607058284,14559295910316864,8865515241124135,36894505928665994,451661265175110,9034580397028606,158555467317316416,7592163321895009,902650087222278,678111741903034536,461694159422816470,124362992626355047,678110950148297670,9034574103982197,23443596316422245,7665563608362816,678162563868229993,678108618680501871,8865515045515894,174785122054204716,50347007531090209,158555454997275941,678108748037778833,79202586615459951,30150248242315693,527067804938066508,29770023469898319,90324017531827297,79202696009423616,7524000200982824,8865515045528544,174785122054204716,678108579016016161,244204125614614,678107574081572350,43738246601507050,158555443362305856,678110950734050424,117149096836510007,244204128296067,92054819092785406,115272174958615296,25624367846406161,27128215929652224,116623083342698304,86647357244380992,21876524726944105,58536199144456800,172983234028050240,302953762455843,23443596059758750,14559295912086336,678110950744722240,455606735431797,1820678314044478,43667698802108542,678108650467276806,353483837286886677,231785827541004,25624367422647358,86654402045927232,43743743250340608,455662966136640,678111741902124286,172983258903122134,44279026341626979,43367896279618566,678111497034715968,43363305814929719,86643485201568768,7667310106995270,172983258899767104,678110909370883203,451700257370423,678162562904733747,29157737177088791,534284760008669191,43745992835164318,14804348020973376,519402192674171910,7376693109940032,79867813614535,23443596316387582,453241310783052,3832431581087902,59513080865910814,43511173650975552,21924312874260288,59513074854967302,7674183868023366,79867813614540,23443596316387582,3832431150081612,59513080865892862,529176966709056,461694035857952926,48773687818445671,7448772492343297,23443596311934543,50574961106289228,519401409915921990,14515444151967552,124287847969655616,86810953606337199,29762139072218694,15628542203419201,115272110408276736,48774527564709986,7448772492343297,23443596311934543,44197823203301964,460288078185027,678108707269339390,619927925687530,94605672149040094,48773735825061894,43675520085301056,527517010064710755,22548163440476262,8414646328647073,115272110408276736,172983259496724481,23443596311944323,108376713471127116,44187655505762695,519409920634850112,94605672489679974,51492922135778310,15403108296240960,23443596316429164,7721123859901446,158555426294762695,455663143536304,22022880396274846,158555467319970624,43527578867326081,29099787287649409,55907790515896897,158555475564761474,44413718434376273,455664256727046,25474118517847294,50404962276679692,455631195930917,172983258903096382,455663135794755,455663135934622,79202588973182014,44186073682729544,534730857377937414,43893126752450206,455662982707206,25474118520501502,531615189049356,117073951661281438,124362992626355047,8865515241508806,43743686516693292,22022874108518208,43439730618166372,51035074658896704,455663233308480,455693545075966,86792991290968126,94605672488792832,678110954280975942,87029367997870197,43743662817215046,455663147498304,678125185951364350,8865515241124146,21734036486614058,534730905854549094,22544386313214581,678111487870528614,678110950738567402,23443596316422455,29023859782943139,453412279867980,43439909995718302,527443528677120169,75954003444289,19919359318378558,44578822578887809,36894505765902218,451661265175110,678110909034657022,27167175117527351,5410524018783840,165769338218703358,21885891495773489,115272183621943684,51627621933122689,7346232241993735,43371222823656015,367913398563495744,941657750176105,226226528041032,29099787285088318,1220303089364425,534355671519481342,43667692507424830,678110909049649158,43743661376025911,12739383551277888,116623089202217760,23443596071386944,158555442600935427,678108578355106753,678108684334989429,678109368210370871,519409915355529430,678110950735838401,678108684590475381,7306244906932714,158613440078002182,455606734749816,23443596311899198,8415253946751077,51035058256453644,95582554211367744,44265719464399878,158555426131058496,86644055614685776,683671752694628934,43736648405493995,172983258468882240,678110909034683811,678110909460249911,79202963728550122,15717760173343885,683669404421259553,21734036483909867,43511352775442016,26225566184355843,115272183621943684,51627621933122689,7346232241993735,43371222823656015,43437627458445120,3757268063554368,115272630220871710,22861207701070960,534176616176934720,8865514981906558,21885891495552003,1220303089364358,534355671519481342,43514271980542078,678110909049649158,86796888852077879,678111033202901574,519409996893482218,22931655913783104,273182981087040,526706741772611008,678107166214745382,227978036408847,8200160593303198,3682117208291331,678109139597252638,678109368151010615,519409996892799190,678110950735829185,22166135349396597,451661265175110,87549094209975550,22166135185158026,451661265175110,451692536198398,678144559696009246,94680822841455850,678108562538692897,8414651420301623,51035058256453644,95582554211367744,43367896279618566,43744232562545472,452246979206976,117073951659521278,44185916985016326,158613392343840774,455606734749816,23443596311899198,43527578867278949,10896019139101249,123836984992056096,526853321149934690,303734759602179,902650021440574,678111741903034632,43745992896044661,172983258482153280,282991407483363,678162563869999250,117073951829371407,21999440570333187,15628543408355331,174785721864265740,678110950148290561,36313683077440629,165769363113275041,90399146015490640,115272174958615296,461691705320866097,683667877552745764,92349114413586,86810953603794430,168276620906857,50648929861267486,533920637565131907,43667692509120286,678110909049649158,94110212469047,8865515241060382,43362459773633089,519409899473435424,165769371354600001]
def tc_r0_ex0_p0_1 : List ℕ := [463571823680546,455663143536352,23462371971525790,158555467317279552,43527578867326081,172983258903094753,530446823809164483,519410305805018115,678108577928822592,21871092373615222,263789631018816,172983234011952382,303735172773891,902650021440574,678111741903016200,108527989457149557,43743768645796422,43437586265136960,367911441244804896,678118858659864588,22861207701098983,29465335172947776,158555442601294730,23443596099551521,117149096578968678,50628774858669888,36593926944528266,43743646339891782,21720754572484416,44503677831076995,519410305805244192,22931655913783104,22251439383109440,8865514983588864,92349114412393,43527578864764414,36594531070488384,353483251995967779,678109139597601795,678109368146614583,519409915355529430,678110950735801537,36593926926419061,43743646339891782,7738344021417792,50347007552312268,44186073682729541,7590451485063174,263789694987270,22022874169345203,172983234026059779,8414646928422915,51035058086584332,44502895069903680,678110950797775872,43738213986590326,108288303623608128,172983258903094758,50574006368188419,940092424824390,94605673436264520,282601487480835,46965492108373054,244204125640993,440052771877107358,678108586596415492,519409899472748855,531615958972418,678110950736817214,678110951052564791,36525052225107477,5410523933869922,235699615974910,492355000223806,86659098593117629,22094912836436259,117149096579161920,115272069639635235,94605672126874754,678110950144758727,36532097469001845,86810953606356097,44187592397488710,174935407664019462,5410525890161472,678119641417139710,273183025104106,282585582600544,44498198523849790,8114067503741760,22544386313193324,79203151272010755,172983234433951309,302953762455843,23443596059758750,14559295919164224,678110950744722240,455606395693173,7738344021208126,50405003049941007,22544386313214533,282584145927270,22627163182990513,47266071854487360,678108748037784288,94605678093643887,86644438018873932,51626816517243462,43743669124478983,468093492780864,111890631412334651,914415914894016,346276855773565115,90850122928638832,906898287430538,4433638061094969,86416501186815027,940093091906689,346304570972711422,907339863048204,47190943327022265,903408318415884,15628543092524315,346276782427079141,411196063396443272,86651271062324358,36454995359471136,79202666878737996,61318216135655427,683711534056256645,4283349028209130,3832863218870398,47566667066076337,902617406899212,115272145148783675,939313424545249,418415407267526832,8116806950682793,44491153703841999,353482850599750657,7290271751768065,76318886278656,367911498318462873,21717627191138305,7559874903671328,88224018843257859,353490678216917580,411201934195230735,353489608097316876,353520814792594380,47416345889145420,46965948462379493,172983258978490176,413300189897480,911191390167504,360705007894359227,455583292785324,346304570715318526,37646557543710728,158555467865756448,911171266329601,425629343091623099,619927910651424,87506059257888816,3832424689531488,4208115897926257,3832424689527985,396765230411078833,346270953170515974,40503117976441344,360706653726475404,367946262666916999,683676716376351756,44194689199486482,353490678216922656,411235112644577295,108668019729678348,367912688657417568,86656750366852230,379735931000352,87023578349972254,3607013805244224,87098364790310064,367912688657417568,86731895114663047,15628543053655584,346276782427079141,367912688657413256,86656750366852230,43663110670030368,36894506729178534,36708210367271424,79260953044802124,136914195284417093,90249306935428240,906849365068682,4433638067288121,36446115735908983,37008789358514688,411201926041108143,411203905447182348,90850098382394316,90249257966681094,46965948465033701,115272145148415559,346271303090774785,425631691457004687,90850098382394316,678116005036186183,638731380077775,905740349387952,3832435732176057,112642100298004657,425666035594751328,905740283921568,411203903309264688,495486704618378,534768384885580857,460726353442846,678115996916023927,346304571309831279,1136606150690220,109116126052753019,4283258822439456,534063133367414928,10820852858733214,425620659840556140,190993028087910,678149256009729365,346267878779299127,346267789006907521,14654016905822211,3907551433840224,115946785027925137,78292172257152,346268575658437778,3907541283471553,11121553728405841,25774656739135489,396765059736600673,360695971784595459,121327968402433,526881313280360592,411194498122285345,76832664860160,346268172049818775,530897651692840129,226681764572257,10896412427735099,7334440662878305,7326613082750977,270051523942752,375123763408011412,14505765673411681,404926084169999808]
def TR_item_r0_ex0_p0 : List ℕ := [tc_r0_ex0_p0_0,tc_r0_ex0_p0_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_ex0_p0_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true ((J0L_ex0.drop 0).take 9) (decR (unp9 TR_item_r0_ex0_p0)) = true := by decide +kernel
theorem item_r0_ex0_p0 : ((J0L_ex0.drop 0).take 9).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (fun _ hj => (exN_len 1 J0L_g0 (all_len_of_decide (by decide))) _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) item_r0_ex0_p0_chk

def tc_r0_ex0_p1_0 : List ℕ := [108705489322668937,90549555988382208,678152387893293962,459581678521655,44119956681917625,619934158218251,151341921669612145,92349163930661,37645953567188020,827554196376587,1133499209988145,51636227958816816,619934158227471,37645957384492658,978634603514891,1131126475438130,534739487822364720,3907579970398462,4433630255069233,36483562236554302,59513078912496204,36708213382889487,173041533080231052,678144563793157544,8865519737343476,59513679188956032,678144563793160800,8865519737343476,36689406854534016,39676818265474469,411201860813947311,353489608097316876,353521597550384076,3907536906682956,425629342967815633,827554195892832,58318781883144913,109373180905787904,534776209161260736,535814026050526,455972731474078,346304570715318526,37646557543710728,158555467865756544,36450025703165953,87055974168036492,678149260934925324,382377222734615,37646560675345584,8865515279061888,534770730144207744,44223471261105118,111890953485195072,346270953170515974,40503117976441344,360706653726475404,357125516826883207,90173796331574160,90775246745024936,136971756679343712,87552225277379728,108595968244974732,425624939539835915,836417481560076,92065304997790902,4040698396548683,8640085324051056,87029404177784844,678150039701302080,346276489876844655,87098365347757551,87130339653764448,403987575243871584,87472791621549888,87473232611426316,411201506113982412,346310833368738624,411203850830273957,387941806672829580,116848522171626054,375134367284453388,411201506113982412,678150039701302080,911228379070575,87098365353057744,425624939539509696,387907013455073292,346269435707280396,37203014150373888,346276440873446411,1131958538851680,46965533544770745,4433642467623948,382346269529997840,58613816340532236,37234223601947136,907339869250571,47040678292581561,4433642467623948,3606992740437502,360705031634683056,353487245351105676,425629676891899014,87506845660399104,108668797342287270,87029425494785376,346313181687944544,79260590276001797,382381095080420360,346267910960335884,3607049816948741,87104627415770160,119705974652257728,90607447874609353,346271303085507936,425631691836698208,58613816340048480,82959899866251276,411201576444759648,90607448044478599,162797319112032,908100957745680,87477929021474064,346271797145093162,87473309466673157,109115335144295439,109120015421969952,495486747671904,375134722013528592,460726353891276,346276435851225598,44448905165193228,1136667166646412,109116126052753019,90287239051400736,36980735613347247,158555515739876233,87477906043110529,75937526120617,23067872573056798,534888908950219584,678107574072043774,151093826823285,526706741770943614,86416566913400934,50346991053766766,8865514874732641,76719527442433,7382172409068766,101894712687542016,683667877552727330,7444141749633318,8865514812118848,678107184304029793,8276081803895915,79260506528219332,1214823845856397,43527578867427838,453271118474976,678110925826927678,678111032608358517,534740258179390775,8865515236710526,912002346574853,43746011090584200,79202582451782308,678118060781274254,80489903825204556,905740348534560,86653048354622363,102420726772653888,678162563869999273,678111040762086927,453279272196407,43521487923522622,44498198522271552,50803142311010112,86951067247328064,101594134811114304,396772969413233676,80311866517210464,534774643933152299,3832476670670878,86651271062324401,92349123025440,86953488732436510,86654408331091776,8114067677201952,8865515810442252,678115614840993804,367910650336822583,14591518248149004,583253862266887,158555475309950206,57560999228061713,8414647310648462,3607339316282120,360706653631808691,683676773449795599,360734711119479274,903408318415884,678107957126351771,902634561405418,114283126584574,8428719635694771,678111033117966913,678110926336635191,678115615002920470,115272145997772102,346304574363055586,534739487822037792,3832476670670878,86651271062324401,92349123025440,86953488732436510,86654408331091776,90248940394726944,79202666878742112,367946261732966403,353490385072472076,79260953045197836,353520818511676421,902617406899212,678107166214835099,902634476470762,534895171018585342,519410305802946046,158555467072318272,461694053594235457,534776209155099456,3832476670670878,86651271062324401,92349123025440,86953488732436510,86654408331091776,36446115735914016,90399523037778432,111965797822579200,87734629026611904,527779137534046752,62144808361583669,346304574787728872,346276493352472524,172983250660962816,90850102025306117,43663450702437128,678110158906767363,387906972714270822,8865515023368677,911171261509440,346267837576691760,36673825468165632,44228947182529344,904476673567878,43775729817920313,58358508072473088,403987599705047525,387941806670175372,36449162087215398,109154009277692736,411194502911472007,90850122673834864,40352827716408362,902576637785573,456356962567352,380118608953393,534767601872610101,86800859977100350,678108943901542442,80607749354613,43818883413884976,172983250696278528,50877034440081413,403987566070923748,534774643638600108,678150822461128757,90174096910070988,380069682689568,168282913554480,90549449650124309,58349900752008684,90174088756518720,346270957036942088,678110158906767363,57941688530239590,87512321909071680,411201481652801484,86647357227415013,90850122669409536,47324435225177676,678110159277491331,4040698311585894,8114072089375056,425629636116185573,90174088756348896,380069676619658,379736438833488,346271107221209136,403987566070927872,90925243041882252,109374747323936352,90850449620829228,353522976148685964,379703487726723,4040697632440373,36676927532151989,346304570732034053,534058485158661135,8865514986255893,3606956641419749,29385552268985808,403987599705047528,411203826369147462,36489820904188970,112416640660813829,418415382126936672,111900322126252912,4024762202572128,940495800328752,86567589142185369,23443596821698368,87628152736152384,90248884003296204,678108748037868288,108300785969950955,403987566835341024,37012045795827899,86567589142208645,23443596821698368,683676407720687628,5410523848966378,14671995708959230,683676449241367202,36161828067134699,44413089749208672,158555475303404551,93630478177253393,353489606943179918,61694751000343695,530258917047681032,959269681900030,958096560008254,93630479108144254,832953201722510,94606276423681489,940096182339072,530221438496913465,94605672082618380,86647357235441472,1171006683335424]
def tc_r0_ex0_p1_1 : List ℕ := [37208493454926001,346276855779231759,534732464072803369,158555446418912789,353481733366134241,394493624004096,36457425138696241,111890653074764167,87477978714440882,353522449171690538,678116075095835378,86735026106007751,231680001171264,94606276383997150,115272630221211653,43359328742474320,22140304605517632,678110910060024780,172983262544704629,1220303092047267,87628152744070654,383502787083395328,380069859538956,115329579916645008,165769417758082178,94605678093644354,678115696214725440,94605676734690635,940878940128768,87177399460431321,346277263350219360,4283352632180741,959269681900030,678116469617208382,519409898708337995,90248969183147148,4040204342658063,172983237998589461,91000415982117893,346270957036942088,678110158906767363,43746376014987366,4024762202530947,940495800328752,86567589142185369,23443596821698368,87628152736152384,90248884003296204,678108748037868288,108300785969950955,403987566835341024,37012045795827899,61393650347410565,411201852654040416,644993100029760,354420986831189809,913577215656975,3645694452520990,346276497937356336,906443540989129,158555432245507272,12624327845591041,7290721222852806,985482036025152,158555426124921982,50346991053766753,8114067396624481,151864365496321,109269840113586334,1171006685107008,87177399460431024,94606280195452512,940096182339072,530221439511705657,94605672082618380,91977269687267136,92349113288844,7675820560734238,7738343613315073,112416641080860673,346277263350219360,4283352632180741,959269681900030,678116469617208382,519409898708337995,90248969183147148,940876141797804,172983647850726586,91000415982117893,387899586081834336,36161828063631845,111815784276065088,346270957036946016,36486688955480067,80607787356672,50877030886096945,90248940989228164,386377171486213585,90287596831560192,80607756032352,172983307409602572,101894712776865795,8865514875729036,50347178334683233,77543143225347,23067872572845118,534888908950219584,678107574071830174,985475750713461,7306244902583422,79261075338279744,48693895799224333,678110925765205824,4809317963323509,109156813150354462,4024762237988448,940495800328752,86567589142185369,23443596821698368,87628152736152384,90248884003296204,678108748037868288,108300785969950955,403987566835341024,942566846636219,357087882837207550,86654408286191664,92349123024384,79203151271569054,911229111613453,413297226823736,346279204052591664,40052588973393036,394493621649413,527526003809009713,4283352632180789,4283352632180789,375130082511038110,379678395709452,86952257700544560,941001415991727,914415914005978,116849121654131771,90850049971080204,1131958538850816,47566667066076345,902617406899212,379739534994491,353489985118283902,346273325303445516,51636227958489600,384324063593484,15403112627024500,678116005036674060,90174088756344015,36895110065238528,86416924755553632,90249258013066369,946355447181797,939313424527390,411203851339872048,906881979976586,4433638061094969,384324063519795,8114072089375353,940096437636108,346304570715253246,87104626821218316,90173824690089408,396772981123208064,80311866517210464,375164671679890854,86656750366852230,87029758910404128,425629254459654629,115272141502768139,939313424573185,90850098548874768,4283349111378986,360705446423711518,36446898493698630,87205480896139776,411201506453721036,375168764801461056,43738198808145504,985475760915471,86949126669385776,43776337605959238,914415849833484,90474402832404539,4283349025559594,3908007966681886,36157131524857297,90173799295008773,109155574798582181,37206170587639685,142863]
def TR_item_r0_ex0_p1 : List ℕ := [tc_r0_ex0_p1_0,tc_r0_ex0_p1_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_ex0_p1_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true ((J0L_ex0.drop 9).take 39) (decR (unp9 TR_item_r0_ex0_p1)) = true := by decide +kernel
theorem item_r0_ex0_p1 : ((J0L_ex0.drop 9).take 39).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (fun _ hj => (exN_len 1 J0L_g0 (all_len_of_decide (by decide))) _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) item_r0_ex0_p1_chk

def tc_r0_ex0_p2_0 : List ℕ := [36451534991639593,3682573723383660,1129544981601456,112491785575118745,90249233504652300,678150822460737578,36485128346775659,36486688955487180,3607046805750053,29168002384478256,4040698057205772,527520084876178613,346304574617924751,113700330987467340,678115696461493539,387906980867997813,86651271016363301,108471443569293324,90174088756344196,36487292913567072,346270952574203907,22547383467950688,36154000484112192,86651277307786373,367912640099054604,87471226146525696,37199389829349888,382377190994309,87022416433701936,36451534821770282,906486944808972,87751160287765307,411201503100966432,90174088756344584,22826464681061676,40503118239204483,29168005524406277,1136662413355020,36448015735164921,109119966489870821,86912729453625888,109167450441403407,90850102515123552,86829756524541411,678108952102995372,36491386422426731,22252719526140780,86796535954277391,425629253865117024,3682190784725477,4283348813357232,86659104885646133,22547383467946760,25248676458829632,382339224709891212,120917333519761548,58314738868716684,678110159062110156,92349122457707,29168294938804560,36457335476453861,32462575899882628,109113769625657475,90850102515123744,905691712665604,425629373210764091,353525511918897120,387906606019625472,8114072089375013,86829756525038604,534733984481412111,29761279192223902,87174210726904800,40052566433969641,22581000794060260,36299265424958211,678115695278536709,346304570583416949,86946825449448204,346270952574203907,911158605362307,87477904303719216,36447653647729706,1136662452634085,425631691117266395,411203900300236320,36449145779766314,943827574952448,36446083120918713,86651277308218380,411201478047012384,36486689912787552,36486688955487180,86946485916893484,40052566433973290,346304574363055587,3607339284546048,87514670446129488,33214077654322191,112124640370656684,87480354637625868,91046473332625259,914415914363915,90850049971080251,1131958538850816,47566667066076345,902617406899212,379739534994491,353489985118283902,346273325303445516,51636227958489600,384324063593484,15403112627024500,678116005036674060,90174088756344015,36895110065238528,86416924755553632,90249258013066369,946355447181797,939313424527390,411203851339872048,906881979976586,4433638061094969,384324063519795,8114072089375353,940096437636108,346304570715253246,87104626821218316,403982086767073728,827383614309509,41561698985542711,40352798966095970,39751612487959081,403982086766400864,678107028248102021,425629290218959974,39676818223936997,605092155803424,527034734060175889,411196381500515429,86986308079853376,3606964631521824,36182196540703248,353484819721670501,376563403588613,36148583265841688,40352798966100576,39901905933484037,61393300156528128,346271511764611680,4283295555700320,906107375822494,376897880835611,36150086744506897,36449597557754112,39901905933484033,39826781995156992,375131294178264768,346276489920091308,411201506453720940,113706176956610312,906535697402892,346304570715317049,113738621908480140,425629371841229091,29992547045081573,382378567470613636,36451530532455564,346304575297433568,36487292484428556,379647548522787,111890920921400789,90549462563721701,108436318231003680,411201477877824864,4433642467145189,904901904884784,376062674122590778,386377171446924303,90515379306880608,906082921355616,353518894146766427,382348316502213265,353489606945834117,61694751000343729,425629375196038568,58321816273242060,22021370233270568,86651271012980544,111815776124485644,1129585743139301,411201478047689913,36491386418048832,90174096916250112,942122394096015,86800859977584528,678108952055269418,425632025119306869,4433666928311808,86870500707483697,943349689360805,61751860903785945,90591314966143680,906082921364832,90363524302325339,1131130278199104,373479270793878576,29235265957639311,21873449966768640,678108593716400076,911139238379637,411201486200734032,86794630901273184,678150822460737578,346270957481078891,346276811687207043,32612861790098473,346305358055223264,380075971388172,379647548522833,21869861317412309,353522818308354828,411201881568018971,430053490037589177,357201345599815692,353487221004875244,90474700365628424,3607428975506784,376062674200704817,913577215656975,108246010542419998,87480649955036172,58657521548136960,21871077509164328,346276490125547328,22021370233274976,86651271012980544,29160117985296396,22552867420770912,86794660551427491,346271392781840736,904130582856288,4433638061094969,92355407558163,87509972873917973,87471226146525696,942130547822991,4433666928775056,58322182168166449,227823757682979,425632025119271998,36487293289468416,382337438831378016,87469366950043109,3832423334365152,4433666928721968,58616067367738704,1167976628860037,353493071783572665,382346339558736820,378729631874581637,386377174622168112,90515379306880608,906082921355616,353518894146766427,40053063630832273,425629683084166565,382345972301645772,3607339276514789,3682557415812629,4040204342603952,112191137104573973,527525914147657248,4283352887086133,382381095120668117,678115996879408140,90173820108026991,1139035913667072,109122388115421650,86951965225007244,58356942561986736,534771516256137701,36451531010700341,1164747668438028,22021763337364667,3606989089314624,26075326400300497,62144805307069935,79203045273253733,36677363767161997,87751188397080581,411201503100966432,90174088756344584,22826464681061676,40503118239204483,29168005524406277,411203826879178764,913943113658857,1165530425767451,21912522587644084,387941806678192710,346270952897676300,1136666572107360,109113777779383643,1136565252150816,943661580006585,945188195517849,1165930043724720,1136605515044308,58651259708880059,90287198197498464,115272142019481611,387859616851899361,86946825449448204,346270952574203907,353527077441559971,112642103351632899,37017399662383589,534776209164734976,58321816272885790,22021370233270568,86656750317508416,3606998094397452,86871284343375312,40110177345740072,86656750366852227,44413285612931616,87826333144900620,373478855667652128,86798511703831696,158555442771150890,346276488945973249,29235347070566403,90850122671174116,678150822460737578,346270957481078891,29992538892240003,904991380440196,913943113769145,87514670446130642,87209989869221004,90738849527512416,112116074023609357,36486706515739829,36486693417664524,425631984389554572,86946825449448204,346270952574203907,86838367460973987,108246009912118284]
def tc_r0_ex0_p2_1 : List ℕ := [109193918893673484,304534020392076,58322108787277872,229389273263235,87469423960534078,29272793584172544,527779140411589644,86946802898338959,36486689881075562,58322108816032133,22021370233270563,86651271012980544,29272793743835148,87506062988018700,904130582851875,40503117010286649,90850123431493637,904130582851884,40503117016479801,1136614510116869,943661580006585,945188195517849,1165930043724720,1136605515044308,411198387323647163,946355194487816,61618762596925495,411204282470867429,1136663217931404,397600736115143867,90559686488962188,346305357610500588,58322182168267791,8865514985375786,90474402832367621,158555443365693482,8640684288046081,379662460748940,534993036116088862,22058898301266046,3607339318936037,91000388468284752,86871284304104460,36451530671016972,534776209163850245,3607046772250654,58657521548133840,678108593725424936,353518467105954933,36449554920984591,8640080587044867,37201469316269196,113706136226857349,112098845239299084,411201844535624844,36457539534693132,87480237839155491,36487293289468416,86416470002958629,36456972593247361,90174096910098820,906535762440780,425629367429014329,411203826114343203,36489820904157673,90249233551885455,119706056189448591,534774643892528329,86416924755521045,25248676509942913,58352249959724556,58318684312622028,229389273263235,87469366884445246,3607046773046784,21946213108824528,534774643638572460,913943113667093,165827336021388347,87697092924601346,87174271444893708,158555442771150890,346276488945973249,87477904268356899,678150822460737578,346270957481078891,87513104922505347,21879463043276067,421907481658380,86796535954203696,425629253865117024,8866119125583648,90549446002362336,86829760172703756,947137948325292,113738621908563127,40503118239204483,534770730144207360,136914195284389397,37054954751165569,40052160604368005,346276493352005093,108471447541919232,90925243048932486,527525988178075116,353490756399383573,4283279927783712,86944846976326992,111929284197573120,90591511716048768,90738066769713504,111929284197573120,8414647304597376,4040204342179349,346305353309402645,947920713698319,683676789757284240,40052249493996778,1164747667959269,4283348729656368,425629683140345905,382377001908193056,229389272581260,904130517712944,87477981467305017,90606661305781263,943227808105824,375130025432792121,86946427873769484,91000412966490624,109119669770788997,418791171180737713,87697933361843343,10733100]
def TR_item_r0_ex0_p2 : List ℕ := [tc_r0_ex0_p2_0,tc_r0_ex0_p2_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_ex0_p2_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true ((J0L_ex0.drop 48).take 100) (decR (unp9 TR_item_r0_ex0_p2)) = true := by decide +kernel
theorem item_r0_ex0_p2 : ((J0L_ex0.drop 48).take 100).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (fun _ hj => (exN_len 1 J0L_g0 (all_len_of_decide (by decide))) _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) item_r0_ex0_p2_chk

set_option maxHeartbeats 0 in
theorem item_r0_ex0_d3 : (J0L_ex0.drop 148).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by decide +kernel

theorem item_r0_ex0_d2 : (J0L_ex0.drop 48).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by
  rw [← List.take_append_drop 100 (J0L_ex0.drop 48), List.all_append, Bool.and_eq_true]
  refine ⟨item_r0_ex0_p2, ?_⟩
  rw [List.drop_drop]
  rw [show 100 + 48 = 148 from rfl]
  exact item_r0_ex0_d3

theorem item_r0_ex0_d1 : (J0L_ex0.drop 9).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by
  rw [← List.take_append_drop 39 (J0L_ex0.drop 9), List.all_append, Bool.and_eq_true]
  refine ⟨item_r0_ex0_p1, ?_⟩
  rw [List.drop_drop]
  rw [show 39 + 9 = 48 from rfl]
  exact item_r0_ex0_d2

theorem item_r0_ex0_d0 : (J0L_ex0.drop 0).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by
  rw [← List.take_append_drop 9 (J0L_ex0.drop 0), List.all_append, Bool.and_eq_true]
  refine ⟨item_r0_ex0_p0, ?_⟩
  rw [List.drop_drop]
  rw [show 9 + 0 = 9 from rfl]
  exact item_r0_ex0_d1

theorem item_r0_ex0 : J0L_ex0.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := item_r0_ex0_d0

def TR_item_r0_g1 : List ℕ := [346279220354428971,683676740838445068,382382660600967270,119029383218388012,411203932869234889,263789640537036,50347445806752816,90549902192653441,87477888291766373,7738344575047200,346305357120937064,1130336139460620,7738947954377906,4283349757272768,4433638995413758,108362657117308085,346276782427968000,353483339715884161,4283352632180739,4433638995404446,353490311512471733,108289044603601935,346276782427968000,111890627592597697,227807996116320,50347445806752816,90549902192653441,346269745720995722,7738348350325344,943228147840140,3607070290192030,108293366078816305,90925246942682500,87525762307048800,94681421171492272,22588042599830016,87469311002882016,263794386415776,57791774074264277,18034841396634625,411201860814024192,91000416576320644,411201576695135114,678115646817141132,90174096907416775,683676410597881344,411201852689351915,7599062865641772,947921006003340,396773759684543953,944793663851535,939313509443230,353490388717160592,346277271504356367,112191137784119904,346277271503946624,382338927820915296,7590459193012815,346304571347833440,8161816795841676,108480055123281036,87472090410190863,353520819360641184,353490678216922368,411201891727902735,3682195158971532,940876180587696,425660559337296344,360707713160232975,346276855811507244,411204200930102128,86416924749795468,40277629672547342,353518466505131904,4283353037472780,3682191517738032,37009572378182832,353490751569104837,1164747752977548,534768381537289394,14584384380469781,37054960989078536,382381094482329605,346267910960308229,380465810818656,414082947623422,36375602944573976,90174088759031136,940093392766464,93630576355348665,419558607489038,3607013553878548,411201891597386929,353490385703735808,97988853151941120,61919317531869888,678150821864383973,403982477594984655,79260529467239429,411195986040370669,8414650995623904,43702933382337024,380102297546213,87475139904061488,101894717357213740,419558642422368,90249233504155156,346311616173047136,346305354073883232,36454995328131084,387907046069068812,346278046042939397,39901906612569696,411198346973431872,411195998792125322,101819572524468192,419558643307008,379744459647505,417214743229584,353518466175055928,51102383583485957,90174088803189220,111890628358746624,678150821911086432,403982469442143563,346271360161075205,943831353770592,911232074170425,403987948746671287,411196412423365647,39676826389229376,379682713291008,90607809961976880,87478279120360800,1171006715073120,678150039153274033,378463395789034,353518466175055929,36449532322209797,37008789358514688,1172572232418735,375132365557779508,411201500264100880,86954260024111596,367917776697997736,346276855814161452,411204200930102128,380102295359628,39676826428933300,411201852690235877,86983181463564841,346313181645610469,906246413959776,108595943157474489,534768381539943557,22249148657173013,36303513510970376,40052615350054373,4433639244056832,425629367428986096,36373254669439488,939310628812128,411201860814020112,375126537926917164,36449157939121164,530897745375332360,36975553756103813,98214283923601829,61919317531869792,36489820310517221,39751963023017103,36449141871569381,403982510217855459,10821324765404645,108588539145121061,549167279401714176,90474317607961109,36449507899446816,41599663795966560,36454640967484428,353518471087239663,411204200930915820,108588530989207500,414082948156428,538111604560573974,4283291651338270,913519583429141,79260533199913019,4283291653125603,913519583429141,29162465407549499,346276782398416901,411204200930980328,87697880094132268,396768573652309536,41599663795963301,905749045871628,346313181645610519,40352774911935072,3682573723717637,90249241657882128,375167199289923936,425629286741063813,417814340276736,22021365930670136,425629367429465093,1131126242775552,1138954414326960,946355238274226,549202435480767024,39676826427163157,396768223427839872,353490751569153039,37011920645362176,353519253845057669,387907005296894987,411198387742531589,379679410508741,4208151147605529,425631634165970160,367912998645793064,1131122462340869,346271303090774843,1136972047418511,36682598881595579,36451505948346240,90850102959288480,90474386524595904,36449186463402026,39751962974407008,94606275783182112,382338870744757733,36524273456111621,36339531118314917,61318212487990287,411196412423029248,36485906560455264,91000416576255461,353518470237898080,1136605515042831,1136963893691867,40110177176276027,367912998645798144,538111604732663813,382339289901783070,414082948128773,36449223408839188,403982510170130784,1131126288791040,36673466288256539,947920961807808,411203903309264688,346305357885261868,108588522835464197,346305357885326880,40111742436650592,375126886282794336,1170223324739045,346305354113582267,40110176921071200,36449223408162048,39751962973522272,36491386676332320,425631694889336844,111891010573578732,425631695059298316]
set_option maxHeartbeats 0 in
theorem item_r0_g1_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g1 (decR (unp9 TR_item_r0_g1)) = true := by decide +kernel
theorem item_r0_g1 : J0L_g1.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g1_chk

set_option maxHeartbeats 0 in
theorem rf : RF mm TT true RR base.toFinset := by
  have rok_0_0 : rok (98400, 3) = true := by decide +kernel
  have rfe_0_0 : RF mm TT true [(98400, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 98400 3 0 32832 65568 ones_lit_0_0 RL_lit_0_0 bz_lit_0_0
      (fun _ he => by simp at he) rok_0_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_0
  have rok_0_1 : rok (164000, 3) = true := by decide +kernel
  have rfe_0_1 : RF mm TT true [(164000, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 164000 3 0 32896 131104 ones_lit_0_1 RL_lit_0_1 bz_lit_0_1
      (fun _ he => by simp at he) rok_0_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_1
  have rok_0_2 : rok (328000, 3) = true := by decide +kernel
  have rfe_0_2 : RF mm TT true [(328000, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 328000 3 0 262208 65792 ones_lit_0_2 RL_lit_0_2 bz_lit_0_2
      (fun _ he => by simp at he) rok_0_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_2
  have rok_0_3 : rok (393600, 3) = true := by decide +kernel
  have rfe_0_3 : RF mm TT true [(393600, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 393600 3 0 262272 131328 ones_lit_0_3 RL_lit_0_3 bz_lit_0_3
      (fun _ he => by simp at he) rok_0_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_3
  have rok_0_4 : rok (165, 3) = true := by decide +kernel
  have rfe_0_4 : RF mm TT true [(165, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 165 3 0 129 36 ones_lit_0_4 RL_lit_0_4 bz_lit_0_4
      (fun _ he => by simp at he) rok_0_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_4
  have rok_0_5 : rok (337920, 3) = true := by decide +kernel
  have rfe_0_5 : RF mm TT true [(337920, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 337920 3 0 264192 73728 ones_lit_0_5 RL_lit_0_5 bz_lit_0_5
      (fun _ he => by simp at he) rok_0_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_5
  have rok_0_6 : rok (405504, 3) = true := by decide +kernel
  have rfe_0_6 : RF mm TT true [(405504, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 405504 3 0 266240 139264 ones_lit_0_6 RL_lit_0_6 bz_lit_0_6
      (fun _ he => by simp at he) rok_0_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_6
  have rok_0_7 : rok (99, 3) = true := by decide +kernel
  have rfe_0_7 : RF mm TT true [(99, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 99 3 0 65 34 ones_lit_0_7 RL_lit_0_7 bz_lit_0_7
      (fun _ he => by simp at he) rok_0_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_7
  have rok_0_8 : rok (845600, 4) = true := by decide +kernel
  have rfe_0_8 : RF mm TT true [(845600, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 845600 4 0 295936 549664 ones_lit_0_8 RL_lit_0_8 bz_lit_0_8
      (fun _ he => by simp at he) rok_0_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_8
  have rok_0_9 : rok (459214, 4) = true := by decide +kernel
  have rfe_0_9 : RF mm TT true [(459214, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 459214 4 0 262336 196878 ones_lit_0_9 RL_lit_0_9 bz_lit_0_9
      (fun _ he => by simp at he) rok_0_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_9
  have rf0 : RF mm TT true RL0 base.toFinset := rf_append rfe_0_0 (rf_append rfe_0_1 (rf_append rfe_0_2 (rf_append rfe_0_3 (rf_append rfe_0_4 (rf_append rfe_0_5 (rf_append rfe_0_6 (rf_append rfe_0_7 (rf_append rfe_0_8 (rfe_0_9)))))))))
  have rok_1_0 : rok (710304, 5) = true := by decide +kernel
  have rfe_1_0 : RF mm TT true [(710304, 5)] base.toFinset :=
    rf_entry_lit (RL0) [164000] 710304 5 0 38016 672288 ones_lit_1_0 RL_lit_1_0 bz_lit_1_0
      (rf0) rok_1_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_0
  have rok_1_1 : rok (22197, 5) = true := by decide +kernel
  have rfe_1_1 : RF mm TT true [(22197, 5)] base.toFinset :=
    rf_entry_lit (RL0) [165] 22197 5 0 5249 16948 ones_lit_1_1 RL_lit_1_1 bz_lit_1_1
      (rf0) rok_1_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_1
  have rok_1_2 : rok (372064, 6) = true := by decide +kernel
  have rfe_1_2 : RF mm TT true [(372064, 6)] base.toFinset :=
    rf_entry_lit (RL0) [98400, 328000, 337920] 372064 6 0 298048 74016 ones_lit_1_2 RL_lit_1_2 bz_lit_1_2
      (rf0) rok_1_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_2
  have rok_1_3 : rok (439712, 6) = true := by decide +kernel
  have rfe_1_3 : RF mm TT true [(439712, 6)] base.toFinset :=
    rf_entry_lit (RL0) [164000, 393600, 405504] 439712 6 0 300160 139552 ones_lit_1_3 RL_lit_1_3 bz_lit_1_3
      (rf0) rok_1_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_3
  have rok_1_4 : rok (360811, 6) = true := by decide +kernel
  have rfe_1_4 : RF mm TT true [(360811, 6)] base.toFinset :=
    rf_entry_lit (RL0) [98400, 328000, 99] 360811 6 0 294977 65834 ones_lit_1_4 RL_lit_1_4 bz_lit_1_4
      (rf0) rok_1_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_4
  have rok_1_5 : rok (426413, 6) = true := by decide +kernel
  have rfe_1_5 : RF mm TT true [(426413, 6)] base.toFinset :=
    rf_entry_lit (RL0) [164000, 393600, 165] 426413 6 0 295041 131372 ones_lit_1_5 RL_lit_1_5 bz_lit_1_5
      (rf0) rok_1_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_5
  have rok_1_6 : rok (14057888, 5) = true := by decide +kernel
  have rfe_1_6 : RF mm TT true [(14057888, 5)] base.toFinset :=
    rf_entry_lit (RL0) [164000, 393600] 14057888 5 0 13926528 131360 ones_lit_1_6 RL_lit_1_6 bz_lit_1_6
      (rf0) rok_1_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_6
  have rok_1_7 : rok (11895136, 5) = true := by decide +kernel
  have rfe_1_7 : RF mm TT true [(11895136, 5)] base.toFinset :=
    rf_entry_lit (RL0) [98400, 328000] 11895136 5 0 11829312 65824 ones_lit_1_7 RL_lit_1_7 bz_lit_1_7
      (rf0) rok_1_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_7
  have rok_1_8 : rok (236768, 5) = true := by decide +kernel
  have rfe_1_8 : RF mm TT true [(236768, 5)] base.toFinset :=
    rf_entry_lit (RL0) [98400, 164000] 236768 5 0 40128 196640 ones_lit_1_8 RL_lit_1_8 bz_lit_1_8
      (rf0) rok_1_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_8
  have rok_1_9 : rok (229607, 4) = true := by decide +kernel
  have rfe_1_9 : RF mm TT true [(229607, 4)] base.toFinset :=
    rf_entry_lit (RL0) [98400] 229607 4 0 32961 196646 ones_lit_1_9 RL_lit_1_9 bz_lit_1_9
      (rf0) rok_1_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_9
  have rok_1_10 : rok (473536, 4) = true := by decide +kernel
  have rfe_1_10 : RF mm TT true [(473536, 4)] base.toFinset :=
    rf_entry_lit (RL0) [328000] 473536 4 0 268480 205056 ones_lit_1_10 RL_lit_1_10 bz_lit_1_10
      (rf0) rok_1_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_10
  have rf1 : RF mm TT true RL1 base.toFinset := rf_append rfe_1_0 (rf_append rfe_1_1 (rf_append rfe_1_2 (rf_append rfe_1_3 (rf_append rfe_1_4 (rf_append rfe_1_5 (rf_append rfe_1_6 (rf_append rfe_1_7 (rf_append rfe_1_8 (rf_append rfe_1_9 (rfe_1_10))))))))))
  have rok_2_0 : rok (980896, 7) = true := by decide +kernel
  have rfe_2_0 : RF mm TT true [(980896, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [710304, 439712, 845600] 980896 7 0 300160 680736 ones_lit_2_0 RL_lit_2_0 bz_lit_2_0
      (rf_append (rf0) rf1) rok_2_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_0
  have rok_2_1 : rok (492015, 7) = true := by decide +kernel
  have rfe_2_1 : RF mm TT true [(492015, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [360811, 426413, 459214, 229607] 492015 7 0 295105 196910 ones_lit_2_1 RL_lit_2_1 bz_lit_2_1
      (rf_append (rf0) rf1) rok_2_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_1
  have rok_2_2 : rok (507360, 7) = true := by decide +kernel
  have rfe_2_2 : RF mm TT true [(507360, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [372064, 439712, 236768, 473536] 507360 7 0 302272 205088 ones_lit_2_2 RL_lit_2_2 bz_lit_2_2
      (rf_append (rf0) rf1) rok_2_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_2
  have rok_2_3 : rok (14071200, 7) = true := by decide +kernel
  have rfe_2_3 : RF mm TT true [(14071200, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [439712, 14057888] 14071200 7 0 13931648 139552 ones_lit_2_3 RL_lit_2_3 bz_lit_2_3
      (rf_append (rf0) rf1) rok_2_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_3
  have rok_2_4 : rok (14057901, 7) = true := by decide +kernel
  have rfe_2_4 : RF mm TT true [(14057901, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [426413, 14057888] 14057901 7 0 13926529 131372 ones_lit_2_4 RL_lit_2_4 bz_lit_2_4
      (rf_append (rf0) rf1) rok_2_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_4
  have rok_2_5 : rok (11895147, 7) = true := by decide +kernel
  have rfe_2_5 : RF mm TT true [(11895147, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [360811, 11895136] 11895147 7 0 11829313 65834 ones_lit_2_5 RL_lit_2_5 bz_lit_2_5
      (rf_append (rf0) rf1) rok_2_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_5
  have rf2 : RF mm TT true RL2 base.toFinset := rf_append rfe_2_0 (rf_append rfe_2_1 (rf_append rfe_2_2 (rf_append rfe_2_3 (rf_append rfe_2_4 (rfe_2_5)))))
  have rok_3_0 : rok (31389600, 8) = true := by decide +kernel
  have rfe_3_0 : RF mm TT true [(31389600, 8)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [980896, 14071200] 31389600 8 0 13931648 17457952 ones_lit_3_0 RL_lit_3_0 bz_lit_3_0
      (rf_append (rf_append (rf0) rf1) rf2) rok_3_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_3_0
  have rok_3_1 : rok (507375, 8) = true := by decide +kernel
  have rfe_3_1 : RF mm TT true [(507375, 8)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [492015, 507360] 507375 8 0 302273 205102 ones_lit_3_1 RL_lit_3_1 bz_lit_3_1
      (rf_append (rf_append (rf0) rf1) rf2) rok_3_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_3_1
  have chk_e_3_2 : JL_3_2.all (sJ 16220655 16023745 ones_lit_3_2 196910 RL_lit_3_2) = true := by
    rw [JL_3_2_eq, JL_3_2_lit]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨item_e_3_2_g0, item_e_3_2_g1⟩
  have rok_3_2 : rok (16220655, 8) = true := by decide +kernel
  have rfe_3_2 : RF mm TT true [(16220655, 8)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [492015, 14057901, 11895147] 16220655 8 0 16023745 196910 ones_lit_3_2 RL_lit_3_2 bz_lit_3_2
      (rf_append (rf_append (rf0) rf1) rf2) rok_3_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      chk_e_3_2
  have rf3 : RF mm TT true RL3 base.toFinset := rf_append rfe_3_0 (rf_append rfe_3_1 (rfe_3_2))
  exact rf_append (rf_append (rf_append (rf0) rf1) rf2) rf3

theorem r_hmm : mm = mm_lit := by decide +kernel
theorem r_hz : zers = zers_lit_r := by decide +kernel
theorem r_ho : ones = ones_lit_r := by decide +kernel
theorem r_hR : RR = RR_lit_r := by decide +kernel
theorem r_hb : base = base_lit_r := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk : J0.all (sJ mm TT ones zers RR) = true := by
  have chk_J0L : J0L.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by
    rw [J0L_eq, J0L_lit]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨(exN_ok 1 J0L_g0 (item_r0_ex0)), item_r0_g1⟩
  exact chk_rlit 0 mm_lit zers_lit_r ones_lit_r RR_lit_r base_lit_r r_hmm r_hz r_ho r_hR r_hb chk_J0L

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
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16030913 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hM, _, hs, hR⟩
  exact PEqualNP.Outside.V_meta_123866__k10.Inf.lowR C.size (by omega) (PEqualNP.Outside.V_meta_123866__k10.Inf.bridge C hM hR)

end PEqualNP.Outside.V_meta_123866__k10

theorem PEqualNP.Outside.V_meta_123866__k10 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16030913 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16030913 (5 * i.val + j.val)) C →
  10 ≤ C.size) :=
  ⟨PEqualNP.Outside.V_meta_123866__k10.sup_main, fun C h1 h2 h3 => by
    by_contra h
    exact PEqualNP.Outside.V_meta_123866__k10.inf_main ⟨C, h1, h2, by omega, h3⟩⟩
