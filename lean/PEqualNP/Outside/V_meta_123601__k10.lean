import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123601__k10

namespace Sup

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [2, 11]⟩, ⟨GateOp.or, [6, 14]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.or, [17, 18]⟩], 19⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9637987 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.V_meta_123601__k10.Sup.C0, PEqualNP.Outside.V_meta_123601__k10.Sup.m0, PEqualNP.Outside.V_meta_123601__k10.Sup.r0, by decide, ?_⟩
  intro u v
  rw [PEqualNP.Outside.V_meta_123601__k10.Sup.eval_eq_outM u v]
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

def TAB : ℕ := 9637987
def AF (i : Fin 5) (j : Fin 5) : Bool := Nat.testBit TAB (5 * i.val + j.val)
def mm : ℕ := 2 ^ 25 - 1
def TT : ℕ := TAB
def ones : List ℕ := (List.range 25).filter fun p => TAB.testBit p
def zers : ℕ := mm ^^^ TT
def xs : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]
def base : List ℕ := xs ++ [0, mm]

def RL0 : List (ℕ × ℕ) := [(10485770, 3), (5280, 3), (6336, 3), (10486080, 3), (164000, 3), (5248000, 3), (12595200, 3), (3244032, 3), (5406720, 3), (10813440, 3), (12976128, 3), (5125, 3), (6150, 3), (163845, 3), (642656, 4), (642067, 4), (27033625, 4), (372064, 4), (371723, 4)]
def RL1 : List (ℕ × ℕ) := [(20545555, 5), (744128, 5), (743446, 5), (473536, 5), (236551, 6), (236768, 6), (11894795, 6), (473102, 5), (15139264, 6), (14057888, 6), (13645216, 6), (7347424, 6), (229607, 5), (7399, 4)]
def RL2 : List (ℕ × ℕ) := [(29196315, 7), (777952, 7), (15744480, 7), (16220640, 7), (777239, 7), (506895, 7), (507360, 7), (236775, 7)]
def RL3 : List (ℕ × ℕ) := [(16236000, 8), (777975, 8), (507375, 8)]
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

def ones_lit_0_0 : List ℕ := [1, 23]
def RL_lit_0_0 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_0 : List ℕ := [10, 10485760, 2097154, 8388616, 0, 10485770]
def EJ_0_0 := exN 10485770 8388610 ones_lit_0_0 2097160 RL_lit_0_0 0
  ((jobs0N ones_lit_0_0 2097160 10485770 RL_lit_0_0 bz_lit_0_0 3).filter
    fun j => !(skipJ 10485770 8388610 ones_lit_0_0 2097160 RL_lit_0_0 j))
def ones_lit_0_1 : List ℕ := [5, 12]
def RL_lit_0_1 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_1 : List ℕ := [160, 5120, 1056, 4224, 0, 5280]
def EJ_0_1 := exN 5280 4128 ones_lit_0_1 1152 RL_lit_0_1 0
  ((jobs0N ones_lit_0_1 1152 5280 RL_lit_0_1 bz_lit_0_1 3).filter
    fun j => !(skipJ 5280 4128 ones_lit_0_1 1152 RL_lit_0_1 j))
def ones_lit_0_2 : List ℕ := [6, 12]
def RL_lit_0_2 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_2 : List ℕ := [192, 6144, 2112, 4224, 0, 6336]
def EJ_0_2 := exN 6336 4160 ones_lit_0_2 2176 RL_lit_0_2 0
  ((jobs0N ones_lit_0_2 2176 6336 RL_lit_0_2 bz_lit_0_2 3).filter
    fun j => !(skipJ 6336 4160 ones_lit_0_2 2176 RL_lit_0_2 j))
def ones_lit_0_3 : List ℕ := [6, 23]
def RL_lit_0_3 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_3 : List ℕ := [320, 10485760, 2097216, 8388864, 0, 10486080]
def EJ_0_3 := exN 10486080 8388672 ones_lit_0_3 2097408 RL_lit_0_3 0
  ((jobs0N ones_lit_0_3 2097408 10486080 RL_lit_0_3 bz_lit_0_3 3).filter
    fun j => !(skipJ 10486080 8388672 ones_lit_0_3 2097408 RL_lit_0_3 j))
def ones_lit_0_4 : List ℕ := [5, 17]
def RL_lit_0_4 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_4 : List ℕ := [160, 163840, 32800, 131200, 0, 164000]
def EJ_0_4 := exN 164000 131104 ones_lit_0_4 32896 RL_lit_0_4 0
  ((jobs0N ones_lit_0_4 32896 164000 RL_lit_0_4 bz_lit_0_4 3).filter
    fun j => !(skipJ 164000 131104 ones_lit_0_4 32896 RL_lit_0_4 j))
def ones_lit_0_5 : List ℕ := [12, 20]
def RL_lit_0_5 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_5 : List ℕ := [5120, 5242880, 1049600, 4198400, 0, 5248000]
def EJ_0_5 := exN 5248000 1052672 ones_lit_0_5 4195328 RL_lit_0_5 0
  ((jobs0N ones_lit_0_5 4195328 5248000 RL_lit_0_5 bz_lit_0_5 3).filter
    fun j => !(skipJ 5248000 1052672 ones_lit_0_5 4195328 RL_lit_0_5 j))
def ones_lit_0_6 : List ℕ := [12, 23]
def RL_lit_0_6 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_6 : List ℕ := [12288, 12582912, 4198400, 8396800, 0, 12595200]
def EJ_0_6 := exN 12595200 8392704 ones_lit_0_6 4202496 RL_lit_0_6 0
  ((jobs0N ones_lit_0_6 4202496 12595200 RL_lit_0_6 bz_lit_0_6 3).filter
    fun j => !(skipJ 12595200 8392704 ones_lit_0_6 4202496 RL_lit_0_6 j))
def ones_lit_0_7 : List ℕ := [16, 20]
def RL_lit_0_7 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_7 : List ℕ := [98304, 3145728, 1081344, 2162688, 0, 3244032]
def EJ_0_7 := exN 3244032 1114112 ones_lit_0_7 2129920 RL_lit_0_7 0
  ((jobs0N ones_lit_0_7 2129920 3244032 RL_lit_0_7 bz_lit_0_7 3).filter
    fun j => !(skipJ 3244032 1114112 ones_lit_0_7 2129920 RL_lit_0_7 j))
def ones_lit_0_8 : List ℕ := [17, 20]
def RL_lit_0_8 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_8 : List ℕ := [163840, 5242880, 1081344, 4325376, 0, 5406720]
def EJ_0_8 := exN 5406720 1179648 ones_lit_0_8 4227072 RL_lit_0_8 0
  ((jobs0N ones_lit_0_8 4227072 5406720 RL_lit_0_8 bz_lit_0_8 3).filter
    fun j => !(skipJ 5406720 1179648 ones_lit_0_8 4227072 RL_lit_0_8 j))
def ones_lit_0_9 : List ℕ := [16, 23]
def RL_lit_0_9 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_9 : List ℕ := [327680, 10485760, 2162688, 8650752, 0, 10813440]
def EJ_0_9 := exN 10813440 8454144 ones_lit_0_9 2359296 RL_lit_0_9 0
  ((jobs0N ones_lit_0_9 2359296 10813440 RL_lit_0_9 bz_lit_0_9 3).filter
    fun j => !(skipJ 10813440 8454144 ones_lit_0_9 2359296 RL_lit_0_9 j))
def ones_lit_0_10 : List ℕ := [17, 23]
def RL_lit_0_10 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_10 : List ℕ := [393216, 12582912, 4325376, 8650752, 0, 12976128]
def EJ_0_10 := exN 12976128 8519680 ones_lit_0_10 4456448 RL_lit_0_10 0
  ((jobs0N ones_lit_0_10 4456448 12976128 RL_lit_0_10 bz_lit_0_10 3).filter
    fun j => !(skipJ 12976128 8519680 ones_lit_0_10 4456448 RL_lit_0_10 j))
def ones_lit_0_11 : List ℕ := [0, 12]
def RL_lit_0_11 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_11 : List ℕ := [5, 5120, 1025, 4100, 0, 5125]
def EJ_0_11 := exN 5125 4097 ones_lit_0_11 1028 RL_lit_0_11 0
  ((jobs0N ones_lit_0_11 1028 5125 RL_lit_0_11 bz_lit_0_11 3).filter
    fun j => !(skipJ 5125 4097 ones_lit_0_11 1028 RL_lit_0_11 j))
def ones_lit_0_12 : List ℕ := [1, 12]
def RL_lit_0_12 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_12 : List ℕ := [6, 6144, 2050, 4100, 0, 6150]
def EJ_0_12 := exN 6150 4098 ones_lit_0_12 2052 RL_lit_0_12 0
  ((jobs0N ones_lit_0_12 2052 6150 RL_lit_0_12 bz_lit_0_12 3).filter
    fun j => !(skipJ 6150 4098 ones_lit_0_12 2052 RL_lit_0_12 j))
def ones_lit_0_13 : List ℕ := [0, 17]
def RL_lit_0_13 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_13 : List ℕ := [5, 163840, 32769, 131076, 0, 163845]
def EJ_0_13 := exN 163845 131073 ones_lit_0_13 32772 RL_lit_0_13 0
  ((jobs0N ones_lit_0_13 32772 163845 RL_lit_0_13 bz_lit_0_13 3).filter
    fun j => !(skipJ 163845 131073 ones_lit_0_13 32772 RL_lit_0_13 j))
def ones_lit_0_14 : List ℕ := [5, 6, 16]
def RL_lit_0_14 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_14 : List ℕ := [608, 19456, 622592, 33824, 67648, 541184, 0, 642656]
def EJ_0_14 := exN 642656 65632 ones_lit_0_14 577024 RL_lit_0_14 0
  ((jobs0N ones_lit_0_14 577024 642656 RL_lit_0_14 bz_lit_0_14 4).filter
    fun j => !(skipJ 642656 65632 ones_lit_0_14 577024 RL_lit_0_14 j))
def ones_lit_0_15 : List ℕ := [0, 1, 16]
def RL_lit_0_15 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_15 : List ℕ := [19, 19456, 622592, 33793, 67586, 540688, 0, 642067]
def EJ_0_15 := exN 642067 65539 ones_lit_0_15 576528 RL_lit_0_15 0
  ((jobs0N ones_lit_0_15 576528 642067 RL_lit_0_15 bz_lit_0_15 4).filter
    fun j => !(skipJ 642067 65539 ones_lit_0_15 576528 RL_lit_0_15 j))
def ones_lit_0_16 : List ℕ := [0, 20, 23]
def RL_lit_0_16 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_16 : List ℕ := [25, 819200, 26214400, 1081345, 8650760, 17301520, 0, 27033625]
def EJ_0_16 := exN 27033625 9437185 ones_lit_0_16 17596440 RL_lit_0_16 0
  ((jobs0N ones_lit_0_16 17596440 27033625 RL_lit_0_16 bz_lit_0_16 4).filter
    fun j => !(skipJ 27033625 9437185 ones_lit_0_16 17596440 RL_lit_0_16 j))
def ones_lit_0_17 : List ℕ := [5, 6, 16]
def RL_lit_0_17 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_17 : List ℕ := [352, 11264, 360448, 33824, 67648, 270592, 0, 372064]
def EJ_0_17 := exN 372064 65632 ones_lit_0_17 306432 RL_lit_0_17 0
  ((jobs0N ones_lit_0_17 306432 372064 RL_lit_0_17 bz_lit_0_17 4).filter
    fun j => !(skipJ 372064 65632 ones_lit_0_17 306432 RL_lit_0_17 j))
def ones_lit_0_18 : List ℕ := [0, 1, 16]
def RL_lit_0_18 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_18 : List ℕ := [11, 11264, 360448, 33793, 67586, 270344, 0, 371723]
def EJ_0_18 := exN 371723 65539 ones_lit_0_18 306184 RL_lit_0_18 0
  ((jobs0N ones_lit_0_18 306184 371723 RL_lit_0_18 bz_lit_0_18 4).filter
    fun j => !(skipJ 371723 65539 ones_lit_0_18 306184 RL_lit_0_18 j))
def ones_lit_1_0 : List ℕ := [0, 1, 16, 20]
def RL_lit_1_0 : List (ℕ × ℕ) := [(3244032, 3)]
def bz_lit_1_0 : List ℕ := [19, 622592, 19922944, 1081345, 2162690, 17301520, 0, 20545555]
def EJ_1_0 := exN 20545555 1114115 ones_lit_1_0 19431440 RL_lit_1_0 0
  ((jobs0N ones_lit_1_0 19431440 20545555 RL_lit_1_0 bz_lit_1_0 5).filter
    fun j => !(skipJ 20545555 1114115 ones_lit_1_0 19431440 RL_lit_1_0 j))
def ones_lit_1_1 : List ℕ := [6, 12, 16, 17]
def RL_lit_1_1 : List (ℕ × ℕ) := [(6336, 3)]
def bz_lit_1_1 : List ℕ := [704, 22528, 720896, 67648, 135296, 541184, 0, 744128]
def EJ_1_1 := exN 744128 200768 ones_lit_1_1 543360 RL_lit_1_1 0
  ((jobs0N ones_lit_1_1 543360 744128 RL_lit_1_1 bz_lit_1_1 5).filter
    fun j => !(skipJ 744128 200768 ones_lit_1_1 543360 RL_lit_1_1 j))
def ones_lit_1_2 : List ℕ := [1, 12, 16, 17]
def RL_lit_1_2 : List (ℕ × ℕ) := [(6150, 3)]
def bz_lit_1_2 : List ℕ := [22, 22528, 720896, 67586, 135172, 540688, 0, 743446]
def EJ_1_2 := exN 743446 200706 ones_lit_1_2 542740 RL_lit_1_2 0
  ((jobs0N ones_lit_1_2 542740 743446 RL_lit_1_2 bz_lit_1_2 5).filter
    fun j => !(skipJ 743446 200706 ones_lit_1_2 542740 RL_lit_1_2 j))
def ones_lit_1_3 : List ℕ := [6, 12, 16, 17]
def RL_lit_1_3 : List (ℕ × ℕ) := [(6336, 3)]
def bz_lit_1_3 : List ℕ := [448, 14336, 458752, 67648, 135296, 270592, 0, 473536]
def EJ_1_3 := exN 473536 200768 ones_lit_1_3 272768 RL_lit_1_3 0
  ((jobs0N ones_lit_1_3 272768 473536 RL_lit_1_3 bz_lit_1_3 5).filter
    fun j => !(skipJ 473536 200768 ones_lit_1_3 272768 RL_lit_1_3 j))
def ones_lit_1_4 : List ℕ := [0, 1, 12, 16, 17]
def RL_lit_1_4 : List (ℕ × ℕ) := [(5125, 3), (6150, 3), (163845, 3)]
def bz_lit_1_4 : List ℕ := [7, 7168, 229376, 33793, 67586, 135172, 0, 236551]
def EJ_1_4 := exN 236551 200707 ones_lit_1_4 35844 RL_lit_1_4 0
  ((jobs0N ones_lit_1_4 35844 236551 RL_lit_1_4 bz_lit_1_4 6).filter
    fun j => !(skipJ 236551 200707 ones_lit_1_4 35844 RL_lit_1_4 j))
def ones_lit_1_5 : List ℕ := [5, 6, 12, 16, 17]
def RL_lit_1_5 : List (ℕ × ℕ) := [(5280, 3), (6336, 3), (164000, 3)]
def bz_lit_1_5 : List ℕ := [224, 7168, 229376, 33824, 67648, 135296, 0, 236768]
def EJ_1_5 := exN 236768 200800 ones_lit_1_5 35968 RL_lit_1_5 0
  ((jobs0N ones_lit_1_5 35968 236768 RL_lit_1_5 bz_lit_1_5 6).filter
    fun j => !(skipJ 236768 200800 ones_lit_1_5 35968 RL_lit_1_5 j))
def ones_lit_1_6 : List ℕ := [0, 1, 16, 20, 23]
def RL_lit_1_6 : List (ℕ × ℕ) := [(10485770, 3), (3244032, 3), (10813440, 3)]
def bz_lit_1_6 : List ℕ := [11, 360448, 11534336, 1081345, 2162690, 8650760, 0, 11894795]
def EJ_1_6 := exN 11894795 9502723 ones_lit_1_6 2392072 RL_lit_1_6 0
  ((jobs0N ones_lit_1_6 2392072 11894795 RL_lit_1_6 bz_lit_1_6 6).filter
    fun j => !(skipJ 11894795 9502723 ones_lit_1_6 2392072 RL_lit_1_6 j))
def ones_lit_1_7 : List ℕ := [1, 12, 16, 17]
def RL_lit_1_7 : List (ℕ × ℕ) := [(6150, 3)]
def bz_lit_1_7 : List ℕ := [14, 14336, 458752, 67586, 135172, 270344, 0, 473102]
def EJ_1_7 := exN 473102 200706 ones_lit_1_7 272396 RL_lit_1_7 0
  ((jobs0N ones_lit_1_7 272396 473102 RL_lit_1_7 bz_lit_1_7 5).filter
    fun j => !(skipJ 473102 200706 ones_lit_1_7 272396 RL_lit_1_7 j))
def ones_lit_1_8 : List ℕ := [6, 16, 17, 23]
def RL_lit_1_8 : List (ℕ × ℕ) := [(10486080, 3), (10813440, 3), (12976128, 3)]
def bz_lit_1_8 : List ℕ := [448, 458752, 14680064, 2162752, 4325504, 8651008, 0, 15139264]
def EJ_1_8 := exN 15139264 8585280 ones_lit_1_8 6553984 RL_lit_1_8 0
  ((jobs0N ones_lit_1_8 6553984 15139264 RL_lit_1_8 bz_lit_1_8 6).filter
    fun j => !(skipJ 15139264 8585280 ones_lit_1_8 6553984 RL_lit_1_8 j))
def ones_lit_1_9 : List ℕ := [5, 17, 20, 23]
def RL_lit_1_9 : List (ℕ × ℕ) := [(164000, 3), (5406720, 3), (12976128, 3)]
def bz_lit_1_9 : List ℕ := [416, 425984, 13631488, 1081376, 4325504, 8651008, 0, 14057888]
def EJ_1_9 := exN 14057888 9568288 ones_lit_1_9 4489600 RL_lit_1_9 0
  ((jobs0N ones_lit_1_9 4489600 14057888 RL_lit_1_9 bz_lit_1_9 6).filter
    fun j => !(skipJ 14057888 9568288 ones_lit_1_9 4489600 RL_lit_1_9 j))
def ones_lit_1_10 : List ℕ := [5, 12, 20, 23]
def RL_lit_1_10 : List (ℕ × ℕ) := [(5280, 3), (5248000, 3), (12595200, 3)]
def bz_lit_1_10 : List ℕ := [416, 13312, 13631488, 1049632, 4198528, 8397056, 0, 13645216]
def EJ_1_10 := exN 13645216 9441312 ones_lit_1_10 4203904 RL_lit_1_10 0
  ((jobs0N ones_lit_1_10 4203904 13645216 RL_lit_1_10 bz_lit_1_10 6).filter
    fun j => !(skipJ 13645216 9441312 ones_lit_1_10 4203904 RL_lit_1_10 j))
def ones_lit_1_11 : List ℕ := [5, 6, 12, 20]
def RL_lit_1_11 : List (ℕ × ℕ) := [(5280, 3), (6336, 3), (5248000, 3)]
def bz_lit_1_11 : List ℕ := [224, 7168, 7340032, 1049632, 2099264, 4198528, 0, 7347424]
def EJ_1_11 := exN 7347424 1052768 ones_lit_1_11 6294656 RL_lit_1_11 0
  ((jobs0N ones_lit_1_11 6294656 7347424 RL_lit_1_11 bz_lit_1_11 6).filter
    fun j => !(skipJ 7347424 1052768 ones_lit_1_11 6294656 RL_lit_1_11 j))
def ones_lit_1_12 : List ℕ := [0, 1, 5, 6, 16, 17]
def RL_lit_1_12 : List (ℕ × ℕ) := [(164000, 3), (163845, 3)]
def bz_lit_1_12 : List ℕ := [7, 224, 229376, 32801, 65602, 131204, 0, 229607]
def EJ_1_12 := exN 229607 196707 ones_lit_1_12 32900 RL_lit_1_12 0
  ((jobs0N ones_lit_1_12 32900 229607 RL_lit_1_12 bz_lit_1_12 5).filter
    fun j => !(skipJ 229607 196707 ones_lit_1_12 32900 RL_lit_1_12 j))
def ones_lit_1_13 : List ℕ := [0, 1, 5, 6, 12]
def RL_lit_1_13 : List (ℕ × ℕ) := [(5280, 3)]
def bz_lit_1_13 : List ℕ := [7, 224, 7168, 1057, 2114, 4228, 0, 7399]
def EJ_1_13 := exN 7399 4195 ones_lit_1_13 3204 RL_lit_1_13 0
  ((jobs0N ones_lit_1_13 3204 7399 RL_lit_1_13 bz_lit_1_13 4).filter
    fun j => !(skipJ 7399 4195 ones_lit_1_13 3204 RL_lit_1_13 j))
def ones_lit_2_0 : List ℕ := [0, 1, 16, 20, 23]
def RL_lit_2_0 : List (ℕ × ℕ) := [(27033625, 4), (20545555, 5), (11894795, 6)]
def bz_lit_2_0 : List ℕ := [27, 884736, 28311552, 1081345, 2162690, 8650760, 17301520, 0, 29196315]
def EJ_2_0 := exN 29196315 9502723 ones_lit_2_0 19693592 RL_lit_2_0 0
  ((jobs0N ones_lit_2_0 19693592 29196315 RL_lit_2_0 bz_lit_2_0 7).filter
    fun j => !(skipJ 29196315 9502723 ones_lit_2_0 19693592 RL_lit_2_0 j))
def ones_lit_2_1 : List ℕ := [5, 6, 12, 16, 17]
def RL_lit_2_1 : List (ℕ × ℕ) := [(642656, 4), (744128, 5), (236768, 6)]
def bz_lit_2_1 : List ℕ := [736, 23552, 753664, 33824, 67648, 135296, 541184, 0, 777952]
def EJ_2_1 := exN 777952 200800 ones_lit_2_1 577152 RL_lit_2_1 0
  ((jobs0N ones_lit_2_1 577152 777952 RL_lit_2_1 bz_lit_2_1 7).filter
    fun j => !(skipJ 777952 200800 ones_lit_2_1 577152 RL_lit_2_1 j))
def ones_lit_2_2 : List ℕ := [5, 6, 12, 20, 23]
def RL_lit_2_2 : List (ℕ × ℕ) := [(13645216, 6), (7347424, 6)]
def bz_lit_2_2 : List ℕ := [480, 15360, 15728640, 1049632, 2099264, 4198528, 8397056, 0, 15744480]
def EJ_2_2 := exN 15744480 9441376 ones_lit_2_2 6303104 RL_lit_2_2 0
  ((jobs0N ones_lit_2_2 6303104 15744480 RL_lit_2_2 bz_lit_2_2 7).filter
    fun j => !(skipJ 15744480 9441376 ones_lit_2_2 6303104 RL_lit_2_2 j))
def ones_lit_2_3 : List ℕ := [5, 6, 16, 17, 20, 23]
def RL_lit_2_3 : List (ℕ × ℕ) := [(15139264, 6), (14057888, 6)]
def bz_lit_2_3 : List ℕ := [480, 491520, 15728640, 1081376, 2162752, 4325504, 8651008, 0, 16220640]
def EJ_2_3 := exN 16220640 9633888 ones_lit_2_3 6586752 RL_lit_2_3 0
  ((jobs0N ones_lit_2_3 6586752 16220640 RL_lit_2_3 bz_lit_2_3 7).filter
    fun j => !(skipJ 16220640 9633888 ones_lit_2_3 6586752 RL_lit_2_3 j))
def ones_lit_2_4 : List ℕ := [0, 1, 12, 16, 17]
def RL_lit_2_4 : List (ℕ × ℕ) := [(642067, 4), (743446, 5), (236551, 6)]
def bz_lit_2_4 : List ℕ := [23, 23552, 753664, 33793, 67586, 135172, 540688, 0, 777239]
def EJ_2_4 := exN 777239 200707 ones_lit_2_4 576532 RL_lit_2_4 0
  ((jobs0N ones_lit_2_4 576532 777239 RL_lit_2_4 bz_lit_2_4 7).filter
    fun j => !(skipJ 777239 200707 ones_lit_2_4 576532 RL_lit_2_4 j))
def ones_lit_2_5 : List ℕ := [0, 1, 12, 16, 17]
def RL_lit_2_5 : List (ℕ × ℕ) := [(371723, 4), (236551, 6), (473102, 5)]
def bz_lit_2_5 : List ℕ := [15, 15360, 491520, 33793, 67586, 135172, 270344, 0, 506895]
def EJ_2_5 := exN 506895 200707 ones_lit_2_5 306188 RL_lit_2_5 0
  ((jobs0N ones_lit_2_5 306188 506895 RL_lit_2_5 bz_lit_2_5 7).filter
    fun j => !(skipJ 506895 200707 ones_lit_2_5 306188 RL_lit_2_5 j))
def ones_lit_2_6 : List ℕ := [5, 6, 12, 16, 17]
def RL_lit_2_6 : List (ℕ × ℕ) := [(372064, 4), (473536, 5), (236768, 6)]
def bz_lit_2_6 : List ℕ := [480, 15360, 491520, 33824, 67648, 135296, 270592, 0, 507360]
def EJ_2_6 := exN 507360 200800 ones_lit_2_6 306560 RL_lit_2_6 0
  ((jobs0N ones_lit_2_6 306560 507360 RL_lit_2_6 bz_lit_2_6 7).filter
    fun j => !(skipJ 507360 200800 ones_lit_2_6 306560 RL_lit_2_6 j))
def ones_lit_2_7 : List ℕ := [0, 1, 5, 6, 12, 16, 17]
def RL_lit_2_7 : List (ℕ × ℕ) := [(236551, 6), (236768, 6), (229607, 5), (7399, 4)]
def bz_lit_2_7 : List ℕ := [7, 224, 7168, 229376, 33825, 67650, 135300, 0, 236775]
def EJ_2_7 := exN 236775 200803 ones_lit_2_7 35972 RL_lit_2_7 0
  ((jobs0N ones_lit_2_7 35972 236775 RL_lit_2_7 bz_lit_2_7 7).filter
    fun j => !(skipJ 236775 200803 ones_lit_2_7 35972 RL_lit_2_7 j))
def ones_lit_3_0 : List ℕ := [5, 6, 12, 16, 17, 20, 23]
def RL_lit_3_0 : List (ℕ × ℕ) := [(15744480, 7), (16220640, 7)]
def bz_lit_3_0 : List ℕ := [480, 15360, 491520, 15728640, 1082400, 2164800, 4329600, 8659200, 0, 16236000]
def EJ_3_0 := exN 16236000 9637984 ones_lit_3_0 6598016 RL_lit_3_0 0
  ((jobs0N ones_lit_3_0 6598016 16236000 RL_lit_3_0 bz_lit_3_0 8).filter
    fun j => !(skipJ 16236000 9637984 ones_lit_3_0 6598016 RL_lit_3_0 j))
def ones_lit_3_1 : List ℕ := [0, 1, 5, 6, 12, 16, 17]
def RL_lit_3_1 : List (ℕ × ℕ) := [(777952, 7), (777239, 7), (236775, 7)]
def bz_lit_3_1 : List ℕ := [23, 736, 23552, 753664, 33825, 67650, 135300, 541200, 0, 777975]
def JL_3_1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_3_1 577172 777975 RL_lit_3_1 bz_lit_3_1 8).filter
    fun j => !(skipJ 777975 200803 ones_lit_3_1 577172 RL_lit_3_1 j)
def JL_3_1_g0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 1, [23552, 753664, 33825, 67650, 135300], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_1.map fun _ => 0))]
def JL_3_1_g1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 2, [23552, 753664, 33825, 67650, 135300], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_1.map fun _ => 0)), (7, 3, [23552, 753664, 33825, 67650, 135300], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_1.map fun _ => 0))]
def JL_3_1_lit : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (JL_3_1_g0 ++ JL_3_1_g1)
set_option maxHeartbeats 0 in
theorem JL_3_1_eq : JL_3_1 = JL_3_1_lit := eq_of_jobsEq (by decide +kernel)
def ones_lit_3_2 : List ℕ := [0, 1, 5, 6, 12, 16, 17]
def RL_lit_3_2 : List (ℕ × ℕ) := [(506895, 7), (507360, 7), (236775, 7)]
def bz_lit_3_2 : List ℕ := [15, 480, 15360, 491520, 33825, 67650, 135300, 270600, 0, 507375]
def JL_3_2 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_3_2 306572 507375 RL_lit_3_2 bz_lit_3_2 8).filter
    fun j => !(skipJ 507375 200803 ones_lit_3_2 306572 RL_lit_3_2 j)
def JL_3_2_g0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 1, [15360, 491520, 33825, 67650, 135300], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_2.map fun _ => 0))]
def JL_3_2_g1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 2, [15360, 491520, 33825, 67650, 135300], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_2.map fun _ => 0)), (7, 3, [15360, 491520, 33825, 67650, 135300], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_2.map fun _ => 0))]
def JL_3_2_lit : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (JL_3_2_g0 ++ JL_3_2_g1)
set_option maxHeartbeats 0 in
theorem JL_3_2_eq : JL_3_2 = JL_3_2_lit := eq_of_jobsEq (by decide +kernel)
def mm_lit : ℕ := 33554431
def zers_lit_r : ℕ := 23916444
def ones_lit_r : List ℕ := [0, 1, 5, 6, 12, 16, 17, 20, 23]
def RR_lit_r : List (ℕ × ℕ) := [(10485770, 3), (5280, 3), (6336, 3), (10486080, 3), (164000, 3), (5248000, 3), (12595200, 3), (3244032, 3), (5406720, 3), (10813440, 3), (12976128, 3), (5125, 3), (6150, 3), (163845, 3), (642656, 4), (642067, 4), (27033625, 4), (372064, 4), (371723, 4), (20545555, 5), (744128, 5), (743446, 5), (473536, 5), (236551, 6), (236768, 6), (11894795, 6), (473102, 5), (15139264, 6), (14057888, 6), (13645216, 6), (7347424, 6), (229607, 5), (7399, 4), (29196315, 7), (777952, 7), (15744480, 7), (16220640, 7), (777239, 7), (506895, 7), (507360, 7), (236775, 7), (16236000, 8), (777975, 8), (507375, 8)]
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
theorem item_e_0_0 : EJ_0_0.all (sJ 10485770 8388610 ones_lit_0_0 2097160 RL_lit_0_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_1 : EJ_0_1.all (sJ 5280 4128 ones_lit_0_1 1152 RL_lit_0_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_2 : EJ_0_2.all (sJ 6336 4160 ones_lit_0_2 2176 RL_lit_0_2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_3 : EJ_0_3.all (sJ 10486080 8388672 ones_lit_0_3 2097408 RL_lit_0_3) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_4 : EJ_0_4.all (sJ 164000 131104 ones_lit_0_4 32896 RL_lit_0_4) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_5 : EJ_0_5.all (sJ 5248000 1052672 ones_lit_0_5 4195328 RL_lit_0_5) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_6 : EJ_0_6.all (sJ 12595200 8392704 ones_lit_0_6 4202496 RL_lit_0_6) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_7 : EJ_0_7.all (sJ 3244032 1114112 ones_lit_0_7 2129920 RL_lit_0_7) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_8 : EJ_0_8.all (sJ 5406720 1179648 ones_lit_0_8 4227072 RL_lit_0_8) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_9 : EJ_0_9.all (sJ 10813440 8454144 ones_lit_0_9 2359296 RL_lit_0_9) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_10 : EJ_0_10.all (sJ 12976128 8519680 ones_lit_0_10 4456448 RL_lit_0_10) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_11 : EJ_0_11.all (sJ 5125 4097 ones_lit_0_11 1028 RL_lit_0_11) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_12 : EJ_0_12.all (sJ 6150 4098 ones_lit_0_12 2052 RL_lit_0_12) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_13 : EJ_0_13.all (sJ 163845 131073 ones_lit_0_13 32772 RL_lit_0_13) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_14 : EJ_0_14.all (sJ 642656 65632 ones_lit_0_14 577024 RL_lit_0_14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_15 : EJ_0_15.all (sJ 642067 65539 ones_lit_0_15 576528 RL_lit_0_15) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_16 : EJ_0_16.all (sJ 27033625 9437185 ones_lit_0_16 17596440 RL_lit_0_16) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_17 : EJ_0_17.all (sJ 372064 65632 ones_lit_0_17 306432 RL_lit_0_17) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_18 : EJ_0_18.all (sJ 371723 65539 ones_lit_0_18 306184 RL_lit_0_18) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_0 : EJ_1_0.all (sJ 20545555 1114115 ones_lit_1_0 19431440 RL_lit_1_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_1 : EJ_1_1.all (sJ 744128 200768 ones_lit_1_1 543360 RL_lit_1_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_2 : EJ_1_2.all (sJ 743446 200706 ones_lit_1_2 542740 RL_lit_1_2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_3 : EJ_1_3.all (sJ 473536 200768 ones_lit_1_3 272768 RL_lit_1_3) = true := by decide +kernel

def TR_item_e_1_4 : List ℕ := [7296973953094464,21905089444846273,14655598815573601,21643660828016978,7477709713298115,3834038447336786,21906288084733630,10972724017976161,10971928466049266,364416044783500850,25476434345705664,21879009590445888,7291001510774977,7365759041042017,7291021980487777,683592566079071425,371817386476251569,10822437995406433,368060177792747665,14579655044558112,7477693404531024,18035530472835169,7290614292798241,7477693404521568,75935871673441,7365367703296803,10896779345868624,353593627386946608,7365375858793249,7440120946571092,349875519646805138,21718406041454833,678870942300546290,346457607759416272,364339338478543680,349881911873224898,21793530533672498,14279083737237843,14580454067334434,122493904954804418,14617243683449866,14580445913597955,3796791418351198,678294149093859934,14579630540909772,73414936075005219,162169307744137,18223795866037442,18222684323526146,21793566885696049,21794141937568033,360922572180385059,14655182887918224,360859152323056222,122497818742425936,21719196870677007,360732378344933714,678294461571439394,18072324248980912,14504913735013104,7290626693258018,14589960899060545,346427447133026305,7289835739697714,10858433468498017,14579663067104449,364313617198530384,346454868065107970,678107407176129168,526765860582368460,76323004287073,14576519894180446,14617610599809218,7476918969876674,360959753091336384,364304477254109474,7404905168755442,109484340284344560,18375247438619230,10861571722660201,349875931496283651,122485951208245490,3833959887618159,360921805560179810,418595778907195585,18149433876449282,14505700612571379,364416037620627649,360920619531731138,109484344539177793,364379622647740418,80628840018542689,364452035293652065,7442106420220656,360922596555727969,4480134594969603,21717643457843954,349913475340231538,25474881061191600,93630384482872611,368136480039035714,122487504745375058,678946087218240011,360960152836065328,364310486168233057,349913475162031393,25287777403315299,25401693208269360,360958203981379633,7291417528682304,18187389644488801,360781822205121027,7328573925825025,350061807762505825,346306527181969968,364340879565967922,7374345010624656,129701408561542945,3758028388881231,526691111372606686,678296443011572882,346344898749383713,349931095280432688,190605833556553,7327024930475230,7289852090969138,25401297750326881,353556845754688658,678934345849620577,116272232507425,21718022859634467,25249507881320689,7440120990803088,7289843852289120,350064169116272979,14693154709059361,25550079653127265,73114294746129554,350175398689313665,21717639549167619,349949897901343056,21908216653042275,21718406086585632,364303311057027362,346492460949415057,21794353932266785,14698626031512723,75939948979344,7291021979151553,7291022064072481,151080495169632,10973881113795363,7215469589643361,7365759082182241,678220503445246849,21867905231567041,14428574517224257,14578987581112417,7215552438637150,7451209844593246,678183005641328738,22406425507539372,678193228804727906,678333350601926608,122487529078269132,678182148922226795,7372934066416048,20158]
set_option maxHeartbeats 0 in
theorem item_e_1_4_chk : chkJobsTN 236551 200707 ones_lit_1_4 35844 RL_lit_1_4 false EJ_1_4 (decR (unp9 TR_item_e_1_4)) = true := by decide +kernel
theorem item_e_1_4 : EJ_1_4.all (sJ 236551 200707 ones_lit_1_4 35844 RL_lit_1_4) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_4_chk

def TR_item_e_1_5 : List ℕ := [7296973953094464,21905089444846273,14655598815573601,21643660828016978,7477709713298115,3834038447336786,21906288084779710,10972724017976161,10971928466049266,364416044783500850,25476434345705664,21879009590445888,7291001510774977,7365759041042017,7291021980487777,683592566079071425,371817386476251569,10822437995406433,368060177792747665,14579655044558112,7477693404531024,18035530472835169,7290614292798241,7477693404521568,75935871673441,7365367703296803,10896779345868624,353593627386946608,7365375858793249,7440120946571092,349875519646805138,21718406041454833,678870942300546290,346457607759416272,681750753231430464,73415264860588709,50388088175663664,51021718420958503,21869494605020830,73414869574699202,360922596724797022,21794349769583810,364529920300628162,347031737254361138,50349354028913474,678870942555368647,109484389714315216,357275711876843522,347031736092739826,14653629475513586,19953307527718178,21643269450034466,18036309280707267,129699860131952835,109484336294613703,21793566884504158,346418869403879713,346381696565729088,360696478755543600,357200970484142593,367985811556869362,679246666122765506,51472586821553584,364414850176712926,93630364011832417,50404138745614855,678221689558616263,11008705768834480,368060943944931841,364528012566528147,349913091999910032,368145999335531664,21754420974811968,21679276222536432,7440911857221122,18261763908927216,14504913820827984,7290626438454146,14589960899060545,14579677254542113,368061714685776771,350176110911078643,346530013972346881,152646093057217,367985411981798594,360696437052627696,190230656850433,678257292893727938,152266903604656,122487129631019905,678107893508421418,76339356845004,7289914428658270,43138613300438307,21908220516702727,21869478125872225,43172614639190354,361225482975663947,681865798150476528,378767497008541744,21869885814451491,678642377026406691,25438870124643376,347106880883031649,80628840018561314,360960152797403017,364310486168233057,349913475162031393,25287777403315299,25401693208269360,360958204406052913,21872649679764288,50946577577911393,678219313002449185,349913475204721073,7289048777209584,114678135986688,364339705428841200,51472599010104000,14504135011238110,7750069858252993,25254220398004321,7294568659264705,347099053350256225,10858807525607570,349931482646160385,51472586950267657,21680833540594465,25324571009613603,7328207137729825,14504118703746145,8045951953287361,11048626332979297,188669174778193,7326641450585758,7289048947074100,360960152622193347,10860397509039937,7366949484724371,360960936154970209,7975503026777185,25289347772528692,7291409204238144,353558398953881091,25586811218617680,7364996838779907,346418070250613955,21644451568793234,14655990024170640,43133109877126947,11009105214327082,367984637419290721,368059770021454946,7291780274857058,353593631465570497,7329352649651907,7326625227973634,14654012998395074,93635891983973950,80628757296620554,678106995326198786,678946087217342896,8053778675682352,678257292893397598,86991944141872,14503735656538945,7297006560059998,80729883640510,122486812822554914,14514816138716362,540086654243422]
set_option maxHeartbeats 0 in
theorem item_e_1_5_chk : chkJobsTN 236768 200800 ones_lit_1_5 35968 RL_lit_1_5 false EJ_1_5 (decR (unp9 TR_item_e_1_5)) = true := by decide +kernel
theorem item_e_1_5 : EJ_1_5.all (sJ 236768 200800 ones_lit_1_5 35968 RL_lit_1_5) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_5_chk

def TR_item_e_1_6 : List ℕ := [7289831746455840,353744707710920016,7290239221361761,7364980445055073,21653599808222018,11048638520180880,353643095622961298,75935831855809,349987066580828257,371516053224112129,371628350428893744,14294111058883441,357201761496975171,21794349896967411,678219092762886481,14665138292155681,172995121930890434,265379439486261,678182255838362590,14580066594963745,357351803642539198,533903441604862706,3722612632081968,678144587958351697,368136871705324535,346457609386407938,21717619165228222,7290214760595745,347846586825729121,357088637903207331,11997732255252481,7338770119369825,357125933009249569,456069896071303824,11011457650056481,14541704498626752,378843432839181218,678144571649584224,526690724155501559,349949115144880417,151640539856294401,7252655847520177,21793159452828816,10821642836714592,7328191040954974,151343095846118401,378807038127069711,7289831661521088,14690814676135200,7440504255784033,7365767279708257,21717631395809475,360770725237524577,14579658822362305,10822433662845120,21755211924321793,14578101460961426,21829557564417121,21790427870251203,368134926831774910,14579663071302435,346418086519135106,18185836357292643,3909112831208785,346343341428688993,14428982109643873,346342946143684802,346343724569350656,7289947043603038,678107382714482785,346382079827560417,378806638945821506,360807922624467892,10897961732858688,14504901546004993,76318969913954,18035534464754785,10898752717665985,367984625189161250,18036321343654128,10822804674868032,10858432536000097,18036321468392545,11047863829879441,14504913820855443,14503731317646388,14429373488543571,360770721118175472,375312424383489121,14504909660379936,11047060899219648,14504510125541520,371555969665812723,21868703651418672,368060556772523810,151640535739613186,368172894831303312,14615669969464514,364491584904347475,14579663069998419,346457381065261299,371572794966344016,227395259910434,349913882974247475,3608925447287616,18297766775487070,3833964260891426,7365750929335489,7327803442853569,14579036843217698,350099791941219842,681939772880495714,678107782036539361,14579664700522484,7290243512773826,371629545203377249,7290239307171936,375274452561891986,371779830323984162,11085036885711699,346454877891410017,10822429895201715,10935138553998505,349986683569775809,14429373488548105,14504114541482498,153068289981097058,347846586866883120,357278448515235984,346418861289523201,122485955366504499,18072328242673359,14542074388634306,357276494547929090,364529140757125779,14429769115064881,360771133049948354,151867541302515,14428965888009410,10822425679429776,7290247417542145,360809879479156322,75939737974657,10822409412692066,21793558944725090,14578109954873904,368171708379291457,109785322885073090,11011074214210850,367983846422433986,11085057183762481,113137039554196,8342616300968449,346342946141906113,14502948941182512,7404900922014626,678107000551016545,7291013826290999,7327819790572080,678296422682104753,19162701773172001,11047207621180611,21790419675063262,7364984435666112,14503060075981971,87024559198174,172984408199055554,7216382507590863,226987785135070,7290622447395938,2875202]
set_option maxHeartbeats 0 in
theorem item_e_1_6_chk : chkJobsTN 11894795 9502723 ones_lit_1_6 2392072 RL_lit_1_6 false EJ_1_6 (decR (unp9 TR_item_e_1_6)) = true := by decide +kernel
theorem item_e_1_6 : EJ_1_6.all (sJ 11894795 9502723 ones_lit_1_6 2392072 RL_lit_1_6) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_6_chk

set_option maxHeartbeats 0 in
theorem item_e_1_7 : EJ_1_7.all (sJ 473102 200706 ones_lit_1_7 272396 RL_lit_1_7) = true := by decide +kernel

def TR_item_e_1_8 : List ℕ := [14579654958729408,14578089314872560,7365375815427169,14580454065988705,7289831620836866,360770733561111649,7289851836165217,7364197518280896,7326629517178561,14578093309004017,21829565718144097,51848326995453123,353708700937585342,7364984523674403,346418086518250178,10823365223060163,3758823333817682,346342933742340193,21906267828710401,21794333420077104,7328186711387233,160507789073319166,3647264040451587,360807535196108446,11047068925535331,3797549503423539,21680837492440318,350100171219576144,10971920270734896,7289831534114306,25250225369490674,21755990476966032,14653641749451555,349876442374668626,346494788667712658,21831905752418448,368174064806194512,3684449325590782,21754433115104353,7442098438136977,619928477743201,7289456675471043,357165346934596707,346423744989766994,7216635614630497,10823200367608510,346494401578022593,152767707040410915,371779051684821598,14655632699687614,353708700851718338,678108947976152067,371607354324469744,353707909941134014,21869528489525950,678646290815345955,18051315874164401,679697534695463761,3872722916240368,18149617631688195,25251395386397186,23233017691892930,678108169550928528,51848718373916656,14653234147595089,21719588207542369,152016263679845520,678108564751445281,21869495882496678,678182139989959971,679689708480904902,3872722745477094,681789104192351521,21869474260462288,50349341539888225,3796783096020501,347850500910806686,7295449204426611,131201312456692225,349911546721930942,21881357866469184,7329352691414686,349890440645606209,51848324873437010,10971928171423009,7291419514928976,21867129854295888,371516428207526448,349876442374673138,678333995212631090,678107382503916198,52299586774961873,150301898740560,14616049202675810,350137908447238801,360921399676876803,21718422391385330,227024392730208,678369235409160483,21869881949907952,153293736581655840,3871693292774544,346342933658732738,11048234994321506,7289835611858113,21719188674492001,360845136656465566,353594410016463361,10822476466815265,7214686788077617,11086618535313409,349911522555674112,371555945204203347,51021775916891806,371781383565672094,346418869402976354,50348157054400514,21793600050052615,51021775917287619,678108177617504354,129700626243435270,678333232839163399,371554380287982246,351828492094739283,346304967910841235,50347372624952880,25400510703747175,681715121271044928,7364976242541222,7289835611862530,18040275685357153,7828348721495710,364303694282660449,7289971504811614,131126167623499873,51021734642132065,371780600807882398,8579793369249793,364565155773643586,346798474441288705,50352517246676115,7254236651770375,131126023577433602,14560085927711233,346380106414634544,349888173891328752,7254208416729601,14579255424328850,10821650990441568,7327408197272158,50348554788381697,371521169390108167,14578093308119232,10972315599971427,353557237218522626,21718006384080578,7440895719622657,14583617286953474,189456220440914,7365809404196354,681865031784190563,14579259376454321,7364972418287954,678182523216030816,371516444643273414,371516807568623712,7327004382682994,678294074269408080,10858815677114135,681750744897955105,7290218796328727,10858432467142464,129700254639320400,7214736216508519,7369811188116673,678262902401011294,678107166977388198,7305535357471511,15785860124115646,50347005581198014,7369860110478439,80770651491934,7753982529108574,7440170459922721,678182922748625184,50347821459926694,21792767861597287,227930811006622,153293868822299902,67266544894]
set_option maxHeartbeats 0 in
theorem item_e_1_8_chk : chkJobsTN 15139264 8585280 ones_lit_1_8 6553984 RL_lit_1_8 false EJ_1_8 (decR (unp9 TR_item_e_1_8)) = true := by decide +kernel
theorem item_e_1_8 : EJ_1_8.all (sJ 15139264 8585280 ones_lit_1_8 6553984 RL_lit_1_8) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_8_chk

def TR_item_e_1_9 : List ℕ := [7440113088350496,357125439047841939,21904718662149217,151353434516253891,371521308007194447,3759610423703090,14580454107562226,109784911292614850,364339368873632734,172984791456516433,3759610386308935,346531195186119934,357202544323896286,109784927515143505,25288164787758046,25362135316035241,14692392293124336,10823217711888386,357277297648511230,357314965443772611,172983238255143985,21867133846201462,10933569088045153,14655602637200019,21722458062454371,7289069246475555,7328186666694147,364382508042749761,349989035709003361,21755978416231011,360775560141485763,21794329343669762,14653234063111728,172983625386402913,349876318816198486,346494961847702019,43144875406541089,357200978678595183,23313641799112561,43138613300438352,43135458235444527,7289831547426639,8345747503770625,7289848012317697,679238055787083457,43133501213993381,173040766705073679,263031339681622,129701012935910691,349911547017721351,21642886054978609,7819734099640609,21867912782599731,75939778667616,353594014689173758,3608517743078451,360847039960217090,25288173976467697,10823611973437248,371517223282606370,21794716773108003,21719192623082784,21905896959877822,151343116147289091,371602665889440879,14579654830442688,14618010048851184,21869537152870654,18148247679499921,14428590817886499,109559481127354561,353746256874357027,368060540505325154,7441287099402338,367984621112721505,14579671307756642,7478476162320720,7289848012317794,14503727536285010,18261739319897185,14654424507678864,10859989984118928,109559535395738402,349986691509396674,678182144109290593,21679267982996177,678143789104997571,21717615005182373,10896779430351458,8355146540889889,367985008244441379,113512152587042,371591569133300835,7289460540854785,11047068841033971,346419647914494049,10897170979567297,14467728662268003,18036321468392546,58160493937188672,18147468833150787,349911518266884339,357126588108928657,113903616840192,43138613344227984,43171844112437767,14615661779933000,364339367344733758,678146133217900177,25255092847224485,21873432434890562,3608521734104258,346305750836730721,678144172074923568,7477302624565925,43133501297152513,152658281152711,346418869318069442,7290997517956706,7295351359592257,7289848012764769,368058983060284514,51848310601299458,10972706977110721,160282185813402961,349911526506635230,151341530330986129,14578872091407190,58160535027655777,7290227033657904,160282181652037682,357094152412711105,678712042552407745,43133493015586565,3683283172710920,7291784522493027,526690727936409697,349880256623058910,18186985950543553,10858432515651216,14540904158036066,160282181694076560,11008713835860481,367984617076569746,10933577241343490,43133876241638496,58160481691368968,346342925588627137,151088563528897,22172384922117314,14580449990014465,10827301269326016,18035538753084099,357277294143982371,152658154216226,14428974082448162,10972307487831841,360770729313955009,368059786159044097,357125813679753024,7290616096733185,7476910690973232,75935745169920,7291397050583329,18035522318647440,7214703264506977,7254232404618291,155817554487550,108657764372275009,15043022979886273,15033631675299937,52299187115436286,678120342640183393,151342362432719537,14972574781458543,7294568596448259,14653234063614526,129717201990225886,678186974901602127,59513091742809524,7290614207906494,8359836978566979,151342304936567038,678256502578919535,7289840895474455,67266496803]
set_option maxHeartbeats 0 in
theorem item_e_1_9_chk : chkJobsTN 14057888 9568288 ones_lit_1_9 4489600 RL_lit_1_9 false EJ_1_9 (decR (unp9 TR_item_e_1_9)) = true := by decide +kernel
theorem item_e_1_9 : EJ_1_9.all (sJ 14057888 9568288 ones_lit_1_9 4489600 RL_lit_1_9) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_9_chk

def TR_item_e_1_10 : List ℕ := [7440113088350496,357125439047841939,21904718662149217,151349520727305411,371521308007194442,3759610423703090,14580454107562226,73715432343423170,364339368873586654,172984791456516433,3759610386308935,346531195186119934,357202544323850206,73715448565951825,25288164787711966,25362135316035241,14692392293124336,10823217287215106,357277297648511230,357314924675137731,172983238255143985,21867133846201462,10933569088045153,14655602637200019,21722417293819491,7289069246475555,7328186666694147,364382467274068801,349989035709003361,21755978416231011,360775519372850883,21794329343669762,14653234063111728,172983625386402913,349876318816198486,346494961847702019,43140961617592609,357200978678595178,23313641794688881,43138613300438352,43135458235444522,7289831543002954,7970023764716545,7289848012317697,678862332048029377,43133501213992901,173040766705073674,263031339635542,93631533986719011,349911547017721351,21642886054978609,7819734099640609,21867912782599731,75939778667616,353594014689173758,3608517743078451,360847039960217090,25288173547370737,10823611968967488,371517223282606370,21794716773108003,21719192623082784,21905896959831262,151343116147289091,371598711331857514,14579654830442688,14618010048851184,21869537152870654,18148247679499921,14428590817886499,73114278439108801,353746256874357027,368060540505325154,7441287099402338,367984621112721505,14579671307756642,7478476162320720,7289848012317794,14503727536285010,18261739319897185,14654424507678864,10859989984118928,73114332282819362,349986691509396674,678182144109290593,21679267982995692,678143789104997571,21717615005181893,10896779430351458,7975509012887329,367985008244441379,113512152587042,371591569133300835,7289460540854785,11047068841033971,346419647914494049,10897170979567297,14467728662268003,18036321468392546,58160493932764992,18147468833150787,349911518266884339,357126588108928657,113903616840192,43138613344227984,43171844112437767,14615661779933000,364339367344733758,678146133217900177,25255092847224485,21873432434890562,3608521734104258,346305750836730721,678144172074923568,7477302624565925,43133501297152513,152658281152711,346418869318069442,7290997517956706,7295351359592257,7289848012764769,368058983060284514,51472586862245378,10972706977110721,160282185813402961,349911526506635230,151341530330986129,14578872091407190,58160535027655777,7290227033657904,160282181652037682,357094152412711105,678712042552407745,43133493015586565,3683283172710920,7291784522493027,526690727936409697,349880256623058910,18186985950543553,10858432515651216,14540904158036066,160282181694076560,11008713835860481,367984617076569746,10933577241343490,43133876241638496,58160481691368968,346342925588627137,151088563528897,22172384922117314,14580449990014465,10827301269326016,18035538753084099,357277294143982371,152658154216226,14428974082448162,10972307487831841,360770729313955009,368059786159044097,357125813679706944,7290616096733185,7476910690973232,75935745169920,7291397050583329,18035522318647440,7214703264506977,7254232404618291,155817554487550,72588285423083329,15039109190937793,15033631675299937,52299187115436286,678116428851234913,151342362432719532,14972574781458538,7294568596448259,14653234063614526,93647682272353246,678186934132921162,59513091742809044,7290614207906014,7984113239512899,151342304936567038,678256502578919530,7289840470801175,67266496803]
set_option maxHeartbeats 0 in
theorem item_e_1_10_chk : chkJobsTN 13645216 9441312 ones_lit_1_10 4203904 RL_lit_1_10 false EJ_1_10 (decR (unp9 TR_item_e_1_10)) = true := by decide +kernel
theorem item_e_1_10 : EJ_1_10.all (sJ 13645216 9441312 ones_lit_1_10 4203904 RL_lit_1_10) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_10_chk

def TR_item_e_1_11 : List ℕ := [14655582336052512,21643652674290000,25250209105826307,678334386382276946,360883043601169068,678371184151691090,22409556498893868,7439338444921489,15189398645414403,25436896752877058,368136076592203826,14578892458748931,25324571010498050,367984621112730721,7364976284150882,25324571009590273,7289843935454305,14541303691994400,353556821378907937,152016431126745889,18222617823225123,14503731529098337,18260976861029474,7327403909784673,10822425601692553,14691601424955216,11083858627028112,10822808818782818,14542086619229329,353556821378907937,151088605996321,18112644259891299,678108560886462242,14691597433925588,21872649676216128,43138613303110947,349875527801850055,43140961618500336,43170682335980554,21792005615536327,349875527801859267,357201370108385138,50354979678581568,50387313656977927,50352517246676263,51021722581876423,73715448608843088,50386530901390995,678874073586527431,368064510991452116,25326136695937777,21869494519813730,14616045085575360,357200950355071728,678221286123469632,3796012652858028,22409556668762402,3795992315919168,51021722412621022,14616844149501122,7479267243245762,346530395996080320,357090581463386402,7403339653176049,51472594974394611,18224175185133790,11085440450513257,349875915103895043,93630368301926641,3758815139834983,21680882927926942,14580829137005762,346422823619051714,72588281466793104,357089818877116418,346418861291739888,678182140076212322,76727425481669,349986744974076478,7289831535450866,14504130857391936,349875527808964489,189037796014224,364339330315826832,72588260997513410,350006248308930145,7364193568800865,14505676151390449,72588281466350690,14429381770124066,93631929612779810,364415628772638922,10823196290678978,678221352280014576,357170919751306188,7291413273093457,21869498425277953,151349520727309827,25436509370799946,357090218535826944,7441735890632254,349879473870427968,7289831578802835,678114202890138433,678182543557411493,364491584731377620,73715448397390947,151349520729517251,3609691624958986,151343503532523070,350025032417628885,346531961424950928,22172380886859504,7477709881416240,21869478337324129,7440121031067984,151343095931057953,364452817897681749,10823583465335809,7750068570565921,151341929863594323,7289848030196565,346493396077318753,7970806394634530,11010682875986067,349873954045830241,3794809894083312,364302149364601392,72588342914791152,678257292891939937,367984622743273460,7364996591090496,25249426279658377,368021795584555249,7214690991006819,349931498954070601,349874901575074033,10896779389215888,7289839900173408,367992489119095299,21717614962718211,8808357185823984,678296438935165490,226241507535860,14958485141668131,227028509844769,357276095016178273,7328573925425374,346803170945564257,371516807316487681,14655990024170595,50347009870397662,11085440364698215,21794337627020067,360958591099856160,151084783936609,14578876319818849,14669720643373153,75939948979344,7290997517970625,7291005756618529,151080495169632,7744589452311361,152016267462147742,75161311046206,153068465664894050,152817743775937,50946746510288161,7372966681322689,14959268067115104,151342477858916449,93630528102933610,93639071945511765,16022253757741159,678874073420288832,51021726403472372,14578947152225569,73715603907898369,170763363]
set_option maxHeartbeats 0 in
theorem item_e_1_11_chk : chkJobsTN 7347424 1052768 ones_lit_1_11 6294656 RL_lit_1_11 false EJ_1_11 (decR (unp9 TR_item_e_1_11)) = true := by decide +kernel
theorem item_e_1_11 : EJ_1_11.all (sJ 7347424 1052768 ones_lit_1_11 6294656 RL_lit_1_11) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_11_chk

set_option maxHeartbeats 0 in
theorem item_e_1_12 : EJ_1_12.all (sJ 229607 196707 ones_lit_1_12 32900 RL_lit_1_12) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_13 : EJ_1_13.all (sJ 7399 4195 ones_lit_1_13 3204 RL_lit_1_13) = true := by decide +kernel

def tc_e_2_0_0 : List ℕ := [3618860333626176,375311645660281438,109784911249691187,357351256072518238,23444007609758974,151379502427261584,357426397845674607,357125805625822082,353633262674098178,364339336259041200,360938997819143422,349912720942955472,682015700442046272,362066165089468727,173020802261668080,375312403955372643,357201353921223327,679249797114120386,681902216730003767,360938997904518455,346511202311190769,364304281180258032,23443596015957506,346456816847910142,151379498202690814,364453213379811951,23443600219785458,681901405664168834,678350408581408055,151341546807429431,364640687989972815,21867142210942706,7458101205350401,364339729893118466,25513635555611138,21680051947518147,526766264276369044,357351019610842078,364339458564968690,14616839914877808,3909496224020020,364340901774304222,14616839989223280,678146928247881268,23444007607518644,353594401778239683,679697534526022849,172995121886194672,360938997736395459,173032527619644049,347846586842990403,21790437847847760,349911942346962577,357201733111958066,3872726995323121,355060487965308094,681825897842840112,3909112914788641,349965544649942175,353558790375215664,14277926249636830,346419024320286933,353707877429660307,3722414608009873,353708702462393955,357165350769226609,364339705262524657,353572492501513825,173021957756467202,151380276841152291,346492827884832591,187874145819984,109785306494910000,375274831836303554,122502515288721602,173024341022951637,3848991112120323,152767879454223550,350062203175387059,360921772988186451,122526271385934435,122486062680106191,346267793112989493,122525089094205264,21790535437771989,151640539772696065,25476613344179856,14277914060502673,353669931506939907,379031846143726320,349914039124849918,364415645209250547,369503146605376322,14289381913125696,109785327132653667,14654775307254003,173023547750037696,172999842907087695,679697534526474069,364567512239163376,678146532877919520,364303323587121136,122523920280930865,25436521641167055,364463906693253217,3646477334080702,23443991260282416,350176107914021427,681754275507308832,14279479450464692,678145753983771747,18276750075986209,18111470335091808,350025430081245844,353557224835761984,265526287103230,681976554255728979,14579663069998391,682856899779023092,458121940504070128,18336904495363728,683593740002999956,357125810702471152,360846817173508706,364318313744365392,371779442978781790,364565139759429264,10907868244239456,364415628901796450,18150200514044736,349913476874188852,350176106920933203,10897170808361715,357276910389783742,14293956135702722,131652156736738005,357174898812983856,456066765084838129,350064551448476254,375274839905957439,369488274236822402,14316256835979072,108357556326289941,368075428829024450,458345780822799550,349890399902135967,14616839957737011,349911689577435700,678108181569159410,14594535171608545,357201077799080496,375274839821153233,14277913933542960,347846586826613877,458195890776004561,349911921833211070,14277518563627202,378881400473634645,151640706963600340,151640539686425520,371781006160218672,349987066667974992,458120909183376432,358215424875975313,14315469959296611,347846586880592085,681789479264211459,10822145522487265,10933732202844817,357164172885055441,357104295704484913,16007380536513218,349911689578016692,454664483125489392,357104295666763647,357212695681995312,353706740009552113,347846586867302737,458122706913286992,346492856321699377,357287448996062544,357125805520719454,3647667833492031,14580845231694435,458123114725277232,10897285088830755,349950392348898961,21680466708252914,349874732813466528,151640539686876816,151641053414143632,14580947153249616,460001725480913090,14277673480451326,678350412490166805,350176110827037985,357090206050884144,364604306059556497,14627990251786800,360883829621028094,3723191590281120,18373062236567103,357201734912396114,10896775480005168,351040271349584062,357426397846107793,678144180283937666,355300793631131617,174710393403038353,364339733926215313,19163093110465584,3909112914802562,122486356573894719,678183713416995669,678296538475932961,678256510304434487,122497875863647220,14279866513809231,369503146867931139,172984775148619647,678146297902221507,151381860380522785,678333193060672335,122497851401994529,678182132006964015,14279191348129057,454719639055288131,151640562064684222,151640708576967646,109484455793389395,14279866497681217,678258075565246677,16024601439223777,172984791339850946,369503150942352195,678118084068602739,21790435979418913,122500224107568960,5011388040494901,151344065939864830,172997315240970063,109484456133156789,679472105649850178,21790435978839476,122497818757908289,151358155542917973,368152893782060853,153068409862955998,153068409523216990,122497818742989406,14279866513606482,109484332301334627,14291730223637086,14278293099104067,681955162753655634,109785034784517409,8793490053069790,678118116715362910,151640553678945712,1594465657767745,152833291444034,110010765469971266,21790584614625886,3846667298172094,369280064998833118,151355782791560158,679472101569415989,109484356674061744,679249801445080030,678333188985404848,21790535097581857,369280060709455681,151353434518135390,152768126974288719,152768122899909408,14317595741594590,679246667839125603,151399079421366256,456072245635926831,14439671392693438,151640708576967646,122486845438029651,173023154737523727,7305616908149586,14279866497883969,678270721825917141,678197925394810871,681938734932119521,172984799605369844,679472102085212373,131426614884650999,131652448507846466,109785327059395443,14429480843308222,678350408539513822,682842012620960183,1140463081175329,367920565137406942,678193228803973726,131126167623518519,679697534539920194,15568253628366260,172995121904476992,109784935753764789,122497851359747904,681940169498776431,153293843766981044,151640536859228511,678333187709825919,8354358871014836,122500167017133310,678333187972380882,109484455792813345,14578097554586206,172985753266910018,172984780328749269,110010765469971267,21790584614625886,153294141209472190,109785083706413907,682856956803511155,681938710470946081,110010761395550519,109484505055044574,21790584359821918,122488303345256257,678183835712283477,21790435978838320,122488425651160896,14279988801807477,122488425667086147,679249798357142307,152767830871574516,172985753272043329,16024601419757583,122488425649568350,109784927362249539,173023551300642046,14289381907881795,678118084068565827,109484341487548705,122497818744840001,151381469236571343,122502547917075279,530463383781958479,679249797344114882,109785328168681463,678122837733899518,109785328168681456,14326989089874526]
def tc_e_2_0_1 : List ℕ := [151343871656933667,151381467455993871,109784919465769071,226983539164994,21790437847409761,109784919275762878,14317595401855582,679249798357142307,14654775202893812,8793484787121406,678268406210984542,678183713404453175,172984947986674096,678333189501204693,23443612280508407,371628864001990466,16024601165428464,349913475264144241,349914282570533521,3720855717333747,10935297718447294,3646258455255601,350136973021616691,678144683124663262,353633148375516592,678108181653670129,23443987394416631,22917994627650099,122488425648944785,151381055522502261,21790807020753711,360808297781704753,375274839779007216]
def TR_item_e_2_0 : List ℕ := [tc_e_2_0_0,tc_e_2_0_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_0_chk : chkJobsTN 29196315 9502723 ones_lit_2_0 19693592 RL_lit_2_0 false EJ_2_0 (decR (unp9 TR_item_e_2_0)) = true := by decide +kernel
theorem item_e_2_0 : EJ_2_0.all (sJ 29196315 9502723 ones_lit_2_0 19693592 RL_lit_2_0) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_0_chk

def tc_e_2_1_0 : List ℕ := [3615696683983680,364565946680738014,350101357373182466,678114953067397342,681901417661221829,18223004996094641,72588661256931891,350136972851300546,682051393788646033,357125472574498481,349913142299787505,682051385550426672,18223474301200049,15183919554531842,50384581988147714,80628753303378443,129699855276606142,15267678755148583,18298932635436912,378843870207426050,14579705194087102,357093467505100608,368172533260030800,378769532593623890,353561623583463937,14617247509140336,129705460666126850,346530095662699111,346530013293754420,51848310568706928,51848314678596432,349875528240646801,346456850155522608,353639932020294334,51472587340855345,346455700718469314,93635940905488990,681976179227653735,122523927359284908,371629191659328299,122523927317706290,678145749952053034,678107790145595052,346803174810953388,371596363103181507,678333986976614642,51848393453273777,349915061276688578,678107011465986387,349874732643592230,360775462298093712,3644928555010705,51472982276473054,73114274362263888,364339701310493278,21680101104419518,346344491232945072,526698286188314257,678107892574229086,681751144432356005,681827044252761136,18225369664046021,357095717970329090,346455271554868081,15267674427019920,678111830189489666,51473006779623084,526804228340107921,346807084651418206,371555163214760593,354320776545458736,7252324898296464,18225369620711570,357126287861813811,681715113202307904,360770334542936934,678114080575207105,109484389628726693,7289164370673310,162177461592286,679246667325978626,679246666637655084,678256510997183142,678637681765595813,678636898664528944,15565123289954981,43138613302216896,122491475151381319,93639104561304394,679246666902190090,679246666637655473,836752719035046,129705419867968321,122497826905543503,80628752975680331,540090689863874,93670680072454366,3796433883625063,346418911102003774,357099631759277570,350061930490885776,371517594149800180,3758431955351184,51473014976389822,678642377025503426,51472978326522833,361230966645889872,93635940950097553,93630372251388103,349875527806374727,349879530946581360,73490002050793297,357093426775671120,75956049957696,357093426773026128,3646098015973054,18338062238384350,346422872547283776,681828621441630430,190638426342833,678111789381041667,21906267953431212,3834759162548928,14963968649273950,361230966390210050,18074285311546224,349954675688522016,93668331926431056,364313625350925607,25249026814148830,371596363100508721,678144617555034334,51472677867946668,79877305528432273,18115469400199824,350062203304972802,681718737272897758,93667948617222828,357353616495891271,681826289308010784,7329360972377772,346380897585484608,681826264805228546,10972039771156140,18035580410860274,93668327770051392,357125442508979719,72588319048816563,15259846804881602,371523509513376578,349911600226629264,357200640764269394,364491557005478547,678145737717891312,18225353524267692,364340484503458658,354017066523052226,73415248642593648,10971920145535536,350137343932629214,681751927279604544,371630324270906028,93631546345595953,43144875363211975,346418944056562479,681827044252764723,678642377067971632,50347001419353029,72588319048157387,347023129835230032,347023129752082992,364309613761052305,43133476793965298,678144172372181191,371517215599541296,681827044252764720,108657743940404272,14583609176117904,50354865560277506,678862336251879946,347023129835226053,43133488896688372,681902216812721679,681750745154538438,360811033231934406,15183920151710450,50347001419352258,72588652427335499,347023129836999504,349876294296003120,43133488861796163,346418910592759306,681750814797854256,21643648723087398,43171053413709360,357095717927415079,357125805520653982,678862336166526622,43133488980739013,347099057214322186,3648042934138708,18147860208544318,21644125927110192,50385731876402832,360807515621996839,93638232167736244,681753464378247367,43171844028384677,349875931622349327,346425163738716721,350136968946504336,681751902821907264,357128937235594181,43134275816727601,93638232103150090,129711624849708871,43134667249637191,679246666213054279,678637681331191216,678867812207180454,43133876239869900,7300928508069711,93638289187657537,7222644578902855,14429357278516033,51021841996128958,80628806554427998,14579737384395358,678118092222302016,14958485908274609,839883750193346,50946631169080894,7289164285813342,129705460636538689,122493815270922063,50355648284940111,50352606941248327,122494687720694599,15189399891523599,109484389628809822,50355729821325121,73114396918096903,80628806554390750,93635891989281602,679247450083768327,678863115574623664,678646291412957862,678870943162251942,679238055787080112,678258076853385905,50348563026169264,678258076163291338,93642235647216592,678189315020258122,108657748836957126,15189398784893762,50358868997402206,93639104557765451,122491564843170634,678313652645836907,93631937765198796,151871918487754,73114365237554398,72588318453689566,80628840018561218,50352509096515392,122494687719809863,122493815270922058,50355648285004618,109559559432241351,50946573683349313,109484389713781342,109484422838297182,50946598822164482,79802280407634526,43133959134380734,678867811272972111,678942957303577548,678637681077271590,678946087646411441,129700618768301104,678642377114584903,43144973207489584,678636898668067015,43134774167284144,50355697206481735,678111740465439559,678637681077271984,51472645337982928,678268373552594590,43134733738396620,50946656139804871,678946087221811010,678870943162251941,678867812555766438,839883401607846,7753982448568129,122491524065689822,51472677018599627,678946087221811009,108657749261630124,43140961580156737,122491564839631691,679246666043249483,51472644403701420,678186974895337054,50348670296869553,15192529808873290,678107827344375358,50946582264331302,122491564843262786,50352517252896586,50358860857008967,122491564839631687,14436540368741195,679246666636769472,678942956963838630,678946088335620773,43134667236330924,50354947060881223,122494655104901959,678871725064639307,678637681766481328,678946087646412208,93642202968589356,129708550899173191,14589928280613711,678946087217350658,122491466990421040,93639104557710159,122497826901940043,50352509103657803,122497818748213063,678946087645526031,80628807488597669,79877359585890526,50946696908542558,93635883830321854,50348563032462154,50354857369884491,122491475148736327,93642235592500043,93635891992875851,679243535866607722,122487505737136817,43144965059991371,50355729821389639,678870942898599943,678258076424288934,678867811866557392]
def tc_e_2_1_1 : List ℕ := [678867812121361349,15189399891524273,80628806554390174,51848393113637086,93635891989281602,678646291412957191,678870943162251942,8355140940479920,51472669374545566,72588384617833054,72663463286434366,678107893508425922,22172381707844261,109484415024235198,93638240256486622,122487520930891594,109484389628707018,109484415024234142,93638240258227870,129707800756291402,678636897897599823,51848393113544652,50347104866271934,93635891992027975,93642243745342282,678264370084242250,73114357083753904,93630414375513310,93642243746227015,93639104557811527,158956746430283,50946664633335358,93639104557811523,122494606179849035,678636897732154187,678642377194958800,536174067530704,51848393453365918,678946087645526018,678636898584017873,51848327727102928,73114356744098398,109559535395836510,93635940906410686,14429373578892106,678636898329213122,678946087217351621,122491475144148016,93638321799920458,678946087910946827,678636898318597068,678946087910062758,678942956615252944,73114282857904806,73490056446606910,14429414679201794,51021841996054078,50946664293634654,109183844186792638,51021841996054078,50946631169155678,109559559432381118,678636897720672862,80628807488598064,79877317884743902,51848368057949758,109484422838260318,93642243746227008,50352606944879431,678636897725011787,51848335534898224,51472677528310366,109183844186754718,50946632103400030,129705370938464066,122494687717063495,93635891996451659,678189282405350219,678646291422690252,18072393893610929,7975502856451920,190601613038448,371555574251683390,678646294890080830,678144979421282982,72663825662263974,18261756405434881,346418911527054576,361450917809141762,350137035404356848,371629541343251281,50946573715210462,681715113156629282,681828617668148272,51021722454461388,73415248595154769,73114669817146562,14586829899195314,681940543453747008,347032522930471888,357351688641434448,4460932318]
def TR_item_e_2_1 : List ℕ := [tc_e_2_1_0,tc_e_2_1_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_1_chk : chkJobsTN 777952 200800 ones_lit_2_1 577152 RL_lit_2_1 false EJ_2_1 (decR (unp9 TR_item_e_2_1)) = true := by decide +kernel
theorem item_e_2_1 : EJ_2_1.all (sJ 777952 200800 ones_lit_2_1 577152 RL_lit_2_1) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_1_chk

set_option maxHeartbeats 0 in
theorem item_e_2_2 : EJ_2_2.all (sJ 15744480 9441376 ones_lit_2_2 6303104 RL_lit_2_2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_2_3 : EJ_2_3.all (sJ 16220640 9633888 ones_lit_2_3 6586752 RL_lit_2_3) = true := by decide +kernel

def tc_e_2_4_0 : List ℕ := [3615696683983680,364565946680691934,350101357373182466,418414704633171166,15779243331703298,350101357373182466,18072328328133274,79501581873861456,15779231243094960,15778831738369584,378775324416987698,14617623551921854,378731115718437936,364310363902606896,15778922657813377,350101092163410625,129737424352136016,371517219375183554,15779259724549822,129699851200581310,3870358123677506,350138934078328510,364302948260507230,93668327765627712,349875527844331010,3683804757460848,678147299326136926,122523902981711057,350136970259005547,681826669853741712,681751119971174609,15779223118173136,678144959088878449,346418870333276364,80629140477562078,357164657690858304,353641347115670113,3841130960465137,357127399531728574,371749033484430530,7374344873969812,7374344831064577,364454766716078641,14617638968546163,164363085840627,346418870758043230,346532748305177428,8042037224795138,360807902070280706,350063776930936513,681751515606497328,678108581229183180,349875520425769932,353645256716241648,21644447792283936,80628777722082817,360696869641605985,80629144386748610,371630312162883130,350663385577904883,18074269692283537,80628753344951856,164366950809794,93670680072408286,18224184694666850,15778848011903881,350137364234172048,349957839334588656,360770334113843761,368098532881970881,3720065498560560,14315094885649630,10971920103524164,681865520887038098,1141244721544624,109559494385547361,122497818741983234,122487520594645839,159038276585295,678258044237597378,122525485453229104,14579646774137675,678258043812924146,678946087991458768,109484415109104588,109484348520473278,80328261027317950,678266654569740384,679247449740492209,122486331596028976,15779227277740235,681977337057432384,364453739039057100,18036321478987200,357200962384384848,346418873690430015,349987849341714672,360781822204250258,187878348739444,18073960428424414,371630335732798320,681903766021295326,14579663079684300,14588240800462850,678266657404010690,357353616532488396,681976187304118080,346427446995468492,681751535809471587,346350116878958796,349950761899578049,678266653286486352,371517304563321036,364339433594156881,678371950769232724,25248652674269388,364339717449776833,364463906693262627,349914258004987102,21802140530068702,678143801082106610,360770745578480844,678108577160710705,14504607716328881,681751120057417776,93632027162010828,122485956341469794,350025421756879691,681901417628485440,360920615286334668,678107875631897136,353632766123557068,353641342922869250,357277293487112019,21644053053175347,21802136409847633,353743900531766929,129702200405128752,93630767706703983,7374344831484002,346269737745861169,93687925460193795,14277522470165954,371561050538330315,371703890553730704,350664168462636528,349987054520572658,357350864703141938,346427453153696499,678143793098267185,349950761942049996,3722408788323934,346381297959384769,371592449269093200,360996917872642609,360809080326766226,459209965806867265,371517215949010995,347106884918728176,346419326020958258,93631938531342338,350664152072017346,357201035757328944,14617630940871315,350137344017502722,346419261559093296,122524697724572211,349987176656607755,681751116064185073,364342833021893569,18373367961507322,357201072447312528,14585924835473233,378737372724904179,422803901007585841,678108161310935234,350137429419830305,18301272621857427,3720138230513952,346418869399451194,681750814373180976,21643648723087393,25436892930356784,8042041428682755,346418840820699650,418444714594811377,378738155482274448,418443956257854099,357125434483078659,10933585270410430,418632971751019297,423932654260532737,371517590242807006,351039875809302480,349987054523245106,364340487976593458,79501581790691522,350212575057606193,418520250849268369,458835501528322992,364453608931118782,682476479441593154,678934345850468545,7289049552206796,8355140525543329,15403190425823329,7289131670868574,678256510049788126,678258044237594033,678946087217315248,151872264420784,129699958554567358,80628765364985295,360846632442499678,7289164285813342,419547200546328481,678934350703420282,678270567244806337,678946087994996929,73114397937305008,8354361838592834,7215477452891002,14286218257290111,678258043128308546,109484332226132161,14323025784021694,129701416376420170,122493904954804034,682841114366763850,678258076853385425,14279084076977584,73414869575141578,678867812555772770,72287690896521409,109484353704095326,764738231915330,15403197644874430,79501660308017758,19162784582684350,14578098243582217,14580054456062786,93639104560419648,14580123762742090,364452118015677022,80628831864834238,678870947275501150,14579631219457068,454562467480654656,14576639308204034,80328293642347102,22403294393344606,682551624185865074,3806560234322129,109484414684523742,14576605418918110,14576533394245822,109484423177998942,7378258803996768,678107860893519070,681872190416752049,681865130559220144,678258043894315980,109484332216400944,73414869571160254,14279173430150977,73114291700840642,678108177625604930,80628769441844172,14285468114445170,14285435503960898,7222644570801986,678183061106314942,80628766295270604,7374345765304322,678266654233540850,418570318779689392,122487651046213499,679246666038825803,15403124261201100,678183061106388574,14279191347677393,364453675377449674,7378259554252802,678270568022489330,14576532035808208,14576639307883102,80628766719953086,150380628841054,678258044237597378,109559885424704560,14429480503644766,14285468150139074,122494655104901954,678871725064639307,678258044238478768,678946087217315248,93642202968589356,129708550899173186,14589928280613711,678946087217350658,679246670285440048,361531542210951361,109183844186792638,679246670285457266,25407673583470000,80328261027319486,80628838744542430,360781822248165598,14579664000806110,678258047919099070,678946087217314001,678942957303577648,7975502983380012,15778954933071070,361534672462815934,122493872382485086,678258042950338379,15189398773218256,73114682655062210,678270567934021114,79501594836549041,80328261027317950,14279085434236126,678107875590752066,678258043134326977,679246666901306320,14576525003372737,109484349454707934,678258047926215262,15568253543467969,129702591545559744,93642235591615298,678867812117821450,15192529804413137,678258044237597376,14579631572466640,109559559432333502,73114397937397342,73114283118906050,109559494627118782,14285468107228992,129707800751821634,18798066772005711,93638321795572318,678107916366566218,679247449744029900,678946087231469772,360696444867128364,678270567372329566,678266654230002736]
def tc_e_2_4_1 : List ℕ := [1137331710278689,93631937859117938,93642235591615298,678870943148980226,678946091292444881,73415261647190993,122487651046297822,122493872347075403,129711722687465291,678867811448076399,14579646762535116,678258080533925566,14279068548938800,122487520593797954,678871725065524042,14317048520719408,122494687719809858,14286218250110794,129739055250618050,18186594664679234,14576639308204224,129739063404434014,681875288840659791,679246666208558512,73114397937764545,360696478755660478,122487651047182942,14279083916940107,80628766720401323,122486062679757022,122487610289227595,3765863865747275,15778860242494322,15403198579118686,109183844186754238,360884234711634526,14576533394245822,109484423177998942,14576606353115326,129707768128924894,418417843776620354,678145746041068080,346343814046689228,350101341151101171,14279214239332851,14277905992143362,7966896851538434,346457224541463408,18036321483410210,122525880007998144,14576935604534794,18261845107766930,18072731810585280,371592359587537776,678144971318547313,681751128253621441,681753093427907536,80629161034845132,681940543491735746,347032522930471888,357351647448126288,4460932318]
def TR_item_e_2_4 : List ℕ := [tc_e_2_4_0,tc_e_2_4_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_4_chk : chkJobsTN 777239 200707 ones_lit_2_4 576532 RL_lit_2_4 false EJ_2_4 (decR (unp9 TR_item_e_2_4)) = true := by decide +kernel
theorem item_e_2_4 : EJ_2_4.all (sJ 777239 200707 ones_lit_2_4 576532 RL_lit_2_4) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_4_chk

def tc_e_2_5_0 : List ℕ := [3615696683983680,364565946681576670,350102140130972163,418414704633171166,15779243331703299,350102140130972163,25286232357517978,79501581873861456,15779231243094960,15778831823304240,378775324416987698,21906664089571006,378731906629060656,364310363902597680,15778922657813377,350101092163419841,129737432505862992,371518010286700226,15779259724549822,129699859440127678,3870358123677506,350138933993393854,364302948260507230,93668327765627712,349876318840773122,3683804757460848,678147299241202270,122523902896776401,350136970259005547,681826669853741712,681751119972068561,15779223203107792,678144959173813105,346494797838876876,80629140562496734,357164657690858304,353641347115679329,3841130960465233,357127399531728574,371749033484430627,7374344873969812,7374344831958529,364453983958288945,21906679506195315,164363000021331,346419653515832926,346457603557366612,8042037224785923,360807902070280707,350063776930936513,681751515606497328,678107790316781772,349875520425769932,353645256716241648,14429769244655808,80628769568355841,360697652399395681,80629144386748707,371630312162883130,350663385578798835,25288165482121873,80628753344951856,164366950809891,93670680072408286,25438080484505186,15778856250565513,350137364233287312,349957839334588752,360770334028909105,368173677629781697,3720065498560560,14315103039376606,10971920102639427,681866303644827794,1141244721544624,109559502539274337,122497818741992451,122487520594645839,234183024396111,678258044237597379,122525485453229104,21869470154511179,678258043812924146,678946087991458768,109484415109104588,109484348520473278,80328261027317950,678266654569740384,679247449740492209,122486331596028976,15779227277749547,681977337057432384,364453739039057100,25251008180342208,357200962384384848,346494809349757503,349987849341714768,360781822204250258,263031335211892,25287856218262750,371630335732798320,681903766021295326,21869494528850124,21802136590301187,678266657404010787,357353616532488396,681976179150391104,346427446995468492,681751527655744610,346350116878958796,349950761899578049,678266653287370992,371517304563330252,364339433594156881,678296805936496468,18034756884431052,364339717448882881,364463906693262530,349914258005871838,14588244740230366,678143792929264370,360770737424753868,678107786249194033,14504607716328881,681751120056533040,93632027162010828,122485956341469794,350025421756879691,681901417628485440,360845470624343244,678107875631897136,353708693629157580,353641342922869251,357277285333385043,14429374505547315,14588240620009297,353668755868890769,129701417647339056,93630767706703983,7374344832368738,346268954988071473,93687925460193794,14277530624786882,371561050538339627,371703890553730704,350664168462636528,349987054605507314,357350872856868914,346427453154590451,678143801337813553,349950761942049996,3722408788323934,346381297959384769,371592449269093200,360921773124831793,360809080326766226,459209965806867265,371518006860527667,347106884918728176,346495253526558770,93632729442859011,350664152072017346,357201035757328944,21906671478520467,350137344102437379,346495189064693808,122524697724572211,349987176656607755,681751116150013681,364342833021893569,25587263751345658,357201072447312528,21874965373122385,378737372724904275,422803901007585841,678108944154553635,350137429420715041,25515168411695763,3720138145579200,346419652157240890,681750814373180976,14430535691029537,18222997140518448,8042041428682754,346418840820699650,418444714594811377,378738155482283664,418443956256969363,357125442636805634,10933577115798718,418557827003208481,423932654260532737,371518373086416094,351039875809302480,349987054608179762,364340487977478194,79501581790691619,350212575057606193,418520250849268369,458835501528322992,364454399927570110,682476479441593155,678934345850468545,7289049552206796,8355140525543329,15403190425823329,7289131670868574,678331662952210654,678258044237594033,678946087217315248,227807923748272,129699958554567358,80628773604531663,360846632442499678,7289164285813342,419547200546328481,678934350703420282,678270567244806337,678946087994996929,73114397937305008,8354361838592835,7215477452891002,14286218257290111,678258043213243202,109484332226132161,14323025784021694,129701416376420170,122493904954804034,682841114366763850,678334012512712913,14279875073438128,73414877814688042,678867812555772771,72287690896521409,109484361857822302,764738316849987,15403197644874430,79501660308017758,26376680372522686,21867146934958441,21869877836436291,93639104560419648,21869947058180938,364452118015677022,80628831864834238,678870947275501150,21793527009295404,454562467480654656,14576639308204035,80328293642347102,15189398604391006,682551624185865074,3806560234322129,109484414684523742,14576605418918110,14576533394245822,109484423177998942,7378258803996768,678108643651308766,681872190417636785,681865913317009840,678258043894315980,109484332216400944,73414869571160254,14279173430150977,73114299854567714,678108960468329283,80628777596455884,14285468114445170,14285435503960898,7222644570801986,678183061106314942,80628766295270604,7374345765304323,678266654233540946,418570318779689392,122487651046213499,679246666038825803,15403124261201100,678183061106388574,14279974105476305,364454458135248586,7378259554252803,678270568022489426,14576532035808208,14576639307883102,80628766719953086,225525376651870,678258044237597379,109559885424704560,21644159051272798,14285468150139171,122494655104901954,678871725064639307,678258044238478768,678946087217315248,93642202968589356,129708550899173186,21878968818262863,678946087303179267,679246670286324784,361531542210951361,109183844186792638,679246670285457266,18193777793631664,80328261027319486,80628838744542430,360781822248165598,21869487296244958,678258047919099070,678946087217314001,678942957303577648,7975502983380012,15778954933071070,361534672547750590,122493872382485086,678258042950338379,22403294563056592,73114682655062307,678270567934021114,79501602990276017,80328261027317950,14279868192025822,678107875590752066,678258043134326977,679246666901306320,14576525003372737,109484349454707934,678258047926215262,22782149419134913,129701808787770048,93642235591615298,678867812117821450,22406425680080081,678258044237597376,21793527362304976,109559559432333502,73114397937397342,73114283118906051,109559494627118782,14285468107228992,129707800751821634,26011962561844047,93638321796457054,678107916366566218,679247449744029900,678946087231469772,360697227624918060,678270567287394910,678266654230002736]
def tc_e_2_5_1 : List ℕ := [1137331710278689,93632728685699954,93642235591615298,678870943148980226,678946091292454097,73415261647190993,122487651047182558,122493872347075403,129711722687465291,678867811448076399,21869470143802572,678334016193253054,14279851306728496,122487520593797954,678871725065524042,14317048520719408,122494687719809858,14286218250110794,129739055250618050,25401273297241922,14576639308204320,129739063404434014,681875288840659791,679246666208558512,73114397937764545,360697261513450174,122487651046298206,14279874828456779,80628766720401323,122486062679757022,122487610289227595,3765863865747275,15778852088767346,15403198579118686,109183844186754238,360959379459445342,14576533394245822,109484423177998942,14576606353115326,129707768128924894,418417843776620354,678145746041077296,346343814046689228,350102123908890963,14279214239332851,14277905992143362,7966896851538434,346532377527935856,25251008184765219,122525888161725120,14576935604534794,25475740897605266,25286627600432832,371592359587537776,678144971318547313,681751128253621441,681753101582528464,80629161034845132,681941326334460195,347032522930471888,357351647448126288,4460932318]
def TR_item_e_2_5 : List ℕ := [tc_e_2_5_0,tc_e_2_5_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_5_chk : chkJobsTN 506895 200707 ones_lit_2_5 306188 RL_lit_2_5 false EJ_2_5 (decR (unp9 TR_item_e_2_5)) = true := by decide +kernel
theorem item_e_2_5 : EJ_2_5.all (sJ 506895 200707 ones_lit_2_5 306188 RL_lit_2_5) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_5_chk

def tc_e_2_6_0 : List ℕ := [3615696683983680,364565946680738014,350101357373182466,678114953067397342,681901417661221829,18223004996094641,72588661256931891,350136972851300546,682051393788646033,357125472574498481,349913142299787505,682051385550426672,18223474301200049,15183919554531842,50384581988147714,80628753303378443,129699855276606142,15267678755148583,18298932635436912,378843870207426050,14579705194087102,357093467505100608,368172533260030800,378769532593623890,353561623583463937,14617247509140336,129705460666126850,346530095662699111,346530013293754420,51848310568706928,51848314678596432,349875528240646801,346456850155522608,353639932020294334,51472587340855345,346455700718469314,93635940905488990,681976179227653735,122523927359284908,371629191659328299,122523927317706290,678145749952053034,678107790145595052,346803174810953388,371596363103181507,678333986976614642,51848393453273777,349915061276688578,678107011465986387,349874732643592230,360775462298093712,3644928555010705,51472982276473054,73114274362263888,364339701310493278,21680101104419518,346344491232945072,526698286188314257,678107892574229086,681751144432356005,681827044252761136,18225369664046021,357095717970329090,346455271554868081,15267674427019920,678111830189489666,51473006779623084,526804228340107921,346807084651418206,371555163129825937,354320776545458736,7252316744569488,18225369620711570,357126287861813811,681715113202307904,360770334458002182,678114080575207105,109484389628726693,7289164370673310,162177461592286,679246667325978626,679246666637655084,678256510997183142,678637681765595813,678636898664528944,15565123289954981,43138613302216896,122491475151381319,93639104561304394,679246666902190090,679246666637655473,836752719035046,129705419867968321,122497826905543503,80628752975680331,540090689863874,93670680072454366,3796433883625063,346418911102003774,357099631759277570,350061930490885776,371517594149800180,3758431955351184,51473014976389822,678642377025503426,51472978326522833,361230966645889872,93635940950097553,93630372251388103,349875527806374727,349879530946581360,73490002050793297,357093426775671120,75956049957696,357093426773026128,3646098015973054,18338062238384350,346422872547283776,681828621441630430,190638426342833,678111789381041667,21906267953431212,3834759162548928,14963968649273950,361230966390210050,18074285311546224,349954675688522016,93668331926431056,364313625350925607,25249026814148830,371596363100508721,678144617555034334,51472677867946668,79877305528432273,18115469400199824,350062203304972802,681718737272897758,93667948617222828,357353616495891271,681826289308010784,7329360972377772,346380897585484608,681826264805228546,10972039771156140,18035580410860274,93668327770051392,357125442508979719,72588319048816563,15259846804881602,371523509513376578,349911600226629264,357200640764269394,364491557005478547,678145737717891312,18225353524267692,364340484503458658,354017066523052226,73415248642593648,10971920145535536,350137343932629214,681751927279604544,371630324185971372,93631546345595953,43144875363211975,346418944056562479,681827044252764723,678642377067971632,50347001419353029,72588319048157387,347023129835230032,347023129752082992,364309613761052305,43133476793965298,678144172372181191,371517215599541296,681827044252764720,108657743940404272,14583609176117904,50354865560277506,678862336251879946,347023129835226053,43133488896688372,681902216812721679,681750745154538438,360811033231934406,15183920151710450,50347001419352258,72588652427335499,347023129836999504,349876294296003120,43133488861796163,346418910592759306,681750814797854256,21643648723087398,43171053413709360,357095717927415079,357125805520653982,678862336166526622,43133488980739013,347099057214322186,3648042934138708,18147860208544318,21644125927110192,50385731876402832,360807515621996839,93638232167736244,681753464378247367,43171844028384677,349875931622349327,346425163738716721,350136968946504336,681751902821907264,357128937235594181,43134275816727601,93638232103150090,129711624849708871,43134667249637191,679246666213054279,678637681331191216,678867812207180454,43133876239869900,7300928508069711,93638289187657537,7222644578902855,14429357278516033,51021841996128958,80628806554427998,14579737384395358,678118092222302016,14958485908274609,839883750193346,50946631169080894,7289164285813342,129705460636538689,122493815270922063,50355648284940111,50352606941248327,122494687720694599,15189399891523599,109484389628809822,50355729821325121,73114396918096903,80628806554390750,93635891989281602,679247450083768327,678863115574623664,678646291412957862,678870943162251942,679238055787080112,678258076853385905,50348563026169264,678258076163291338,93642235647216592,678189315020258122,108657748836957126,15189398784893762,50358868997402206,93639104557765451,122491564843170634,678313652645836907,93631937765198796,151871918487754,73114365237554398,72588318453689566,80628840018561218,50352509096515392,122494687719809863,122493815270922058,50355648285004618,109559559432241351,50946573683349313,109484389713781342,109484422838297182,50946598822164482,79802280407634526,43133959134380734,678867811272972111,678942957303577548,678637681077271590,678946087646411441,129700618768301104,678642377114584903,43144973207489584,678636898668067015,43134774167284144,50355697206481735,678111740465439559,678637681077271984,51472645337982928,678268373552594590,43134733738396620,50946656139804871,678946087221811010,678870943162251941,678867812555766438,839883401607846,7753982448568129,122491524065689822,51472677018599627,678946087221811009,108657749261630124,43140961580156737,122491564839631691,679246666043249483,51472644403701420,678186974895337054,50348670296869553,15192529808873290,678107827344375358,50946582264331302,122491564843262786,50352517252896586,50358860857008967,122491564839631687,14436540368741195,679246666636769472,678942956963838630,678946088335620773,43134667236330924,50354947060881223,122494655104901959,678871725064639307,678637681766481328,678946087646412208,93642202968589356,129708550899173191,14589928280613711,678946087217350658,122491466990421040,93639104557710159,122497826901940043,50352509103657803,122497818748213063,678946087645526031,80628807488597669,79877359585890526,50946696908542558,93635883830321854,50348563032462154,50354857369884491,122491475148736327,93642235592500043,93635891992875851,679243535866607722,122487505737136817,43144965059991371,50355729821389639,678870942898599943,678258076424288934,678867811866557392]
def tc_e_2_6_1 : List ℕ := [678867812121361349,15189399891524273,80628806554390174,51848393113637086,93635891989281602,678646291412957191,678870943162251942,8355140940479920,51472669374545566,72588384617833054,72663463286434366,678107893508425922,22172381707844261,109484415024235198,93638240256486622,122487520930891594,109484389628707018,109484415024234142,93638240258227870,129707800756291402,678636897897599823,51848393113544652,50347104866271934,93635891992027975,93642243745342282,678264370084242250,73114357083753904,93630414375513310,93642243746227015,93639104557811527,158956746430283,50946664633335358,93639104557811523,122494606179849035,678636897732154187,678642377194958800,536174067530704,51848393453365918,678946087645526018,678636898584017873,51848327727102928,73114356744098398,109559535395836510,93635940906410686,14429373578892106,678636898329213122,678946087217351621,122491475144148016,93638321799920458,678946087910946827,678636898318597068,678946087910062758,678942956615252944,73114282857904806,73490056446606910,14429414679201794,51021841996054078,50946664293634654,109183844186792638,51021841996054078,50946631169155678,109559559432381118,678636897720672862,80628807488598064,79877317884743902,51848368057949758,109484422838260318,93642243746227008,50352606944879431,678636897725011787,51848335534898224,51472677528310366,109183844186754718,50946632103400030,129705370938464066,122494687717063495,93635891996451659,678189282405350219,678646291422690252,18072393893610929,7975502856451920,190601613038448,371555574251683390,678646294890080830,678144979421282982,72663825662263974,18261756405434881,346418911527054576,361450917809141762,350137035404356848,371629541343251281,50946573715210462,681715113156629282,681828617668148272,51021722454461388,73415248595154769,73114669817146562,14586829899195314,681940543453747008,347032522930471888,357351688641434448,4460932318]
def TR_item_e_2_6 : List ℕ := [tc_e_2_6_0,tc_e_2_6_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_6_chk : chkJobsTN 507360 200800 ones_lit_2_6 306560 RL_lit_2_6 false EJ_2_6 (decR (unp9 TR_item_e_2_6)) = true := by decide +kernel
theorem item_e_2_6 : EJ_2_6.all (sJ 507360 200800 ones_lit_2_6 306560 RL_lit_2_6) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_6_chk

def TR_item_e_2_7 : List ℕ := [109559477094313248,678942956357952190,32801077918975020,21875837777713540,350253274358790481,382675032685901233,312458848510512,350666916182461630,129703089586075057,357201736945698639,21870689296748980,21869861562510627,73114302730429731,393166036720309060,80328174523564420,21987666704056612,346576203428069808,357884693571829252,29996044994396598,25662323144305155,678109812272087331,346610238139055137,3685619181501552,386021313243039610,79501969344458019,350663410085603332,346605590514683328,678867816235433571,93630388769833932,353708700943831882,349877109796535907,93630747457824817,25326153010565962,678148868624781745,21870286119844812,3985835663162979,73114278648376762,382564263968695588,32575643719370595,361034930749986240,386397819777065616,21645213951117120,382675802704791363,21869861562510627,389893253518255441,29159684942893444,393611715571820548,93668739529633110,360698316023531915,357201736975269362,422163593031970083,33217517293273200,393645765571863940,422051650387753008,353714954461281936,357133245677080798,349877521259822596,375386023965317142,28893184119526042,347095145550505397,349882572326469270,346304602910803776,357133633225413266,338188570071555,28894028150246590,346605186011655456,25251017088743472,29617194261233955,21679296522781129,3644911987905073,353709548835859678,349881879256137220,22469829739598692,349987845517000995,21905097598997040,349877109836349027,393159702370505617,109484931347703120,32540057034080592,3684832596716597,80328765498500164,25737553121379888,678109727037100081,25737553162074145,3609332925092592,349951842480324100,21679342383749136,383164622460371377,346492464813080113,353764643788394884,25287382072336899,266945122714033,678409930742778046,360733536174127297,347407460088828195,349876318799167924,14576520064831925,33215560188650787,678143813692714272,346494780811700257,678109351752014256,378775361448494113,122497818745969540,29197294009864719,21869494654150660,29157743805548355,3945490896425476,29007422160399706,25251008256470453,375388743438757200,14576532035315139,678148085866996854,678109812271681729,682464636312294433,350177264832909505,3690719125751616,32500128144605572,346495653045932592,21869914306946160,79501578059759952,29159326136503486,379068075787461750,21683989244842324,422806232806285827,21869914821861936,79501578052682064,349874386490659200,393203116506309168,109484455793342979,422764795990024752,32765882570173828,21950892834472324,382677784109978640,353709271742672160,32575721096148528,347095139687810933,357091005500522932,109484336168575536,346579456760750641,21870289339205044,21904730722008576,25551587287531011,29198467851522100,303743019557380,25667027839407610,29007426028004643,32500193287376062,33217199422641269,393645765826704772,422051691920799792,14315885966164080,32956104695924546,28893634692613680,79501977503032656,300970667856433,366183927796755844,828145598953009,360732790002456964,346567666763026993,346535097423920640,122485975627392384,349877521314800463,21904718801199936,350324851877641731,382675024574185584,32465271995585430,382562302869532036,346605964696124931,25286648111223652,346567976734709232,357089423250203140,79501969345762800,109484931386682384,25287386747273232,385946955706798128,32651958741101856,21906263622228676,357391979741422324,353823391347024913,32575672553330112,382675807289516789,21867158687026366,678408364933005700,378767493655346209,14277926421177268,32841793808133419,25326528075722019,678372370773765411,29194130194404385,25326153046296625,29164788633618289,21981408800058436,357542281765767025,393650494688476608,350671205170192944,353708704885667376,353748993215500899,25326944049406656,14315885841411409,353819441423647115,347095140282321942,29683724641662384,21907853984305594,302160687791715,357133649278118458,14315885842369726,678934349843802635,29194126839430177,21950892834532470,526881337780958644,678109730774630691,418746105221530657,357467100022743984,682092402375444288,21907862092027313,25551587288415843,29193771219849268,303743019557380,29156252009794750,29122149261169152,300616240435588,349877517525762339,32650421464526165,530714918644536826,32801086116500068,29683728840577590,418448258282211939,25287423479696496,350664922810238833,79502177056117302,678144587957453092,389888553446720545,349915521829787285,32520068381293059,357125442512491011,346605181935681123,25291295735599972,346418836659787248,14315103123946033,32465666250376715,79501667527360944,21869914306946160,389553593541968208,347095143426304560,25626711911602608,32466053804544337,14315885882528521,350328373461356555,338188145398275,28864209675539090,350362863664054320,25737165984978577,346530400080021364,4095425451497856,29016032201930019,14277538819280062,382682473214340395,386281967891904144,350664180948030960,15403132552937908,25251008297181700,21905505370303824,79501615255420803,3644557518081214,382682847441816766,386397816044779492,79501581793350720,349912712702509440,4095865751910915,357133245753604662,681791040744081598,393165947061956641,3644524349270928,349912329480442467,14322906164478288,29213703299174795,349987845520539702,350625805051636282,353744304363325302,79501985397098686,422090837377468228,21912994484900410,349877109836349027,29164788633618289,32540501918329444,79501969430282688,382675435836609604,14277538864439902,357091396920157643,25361825345284608,828145598939569,353748206423297136,389888920372857022,32466086338111542,25326519966231601,32466053851877428,79501977503913408,353745079426552370,347095143511723198,79501581792466038,32801077917647232,350671184913734064,357090279730140726,678143813398571568,353819074497584161,350662994245527601,54]
set_option maxHeartbeats 0 in
theorem item_e_2_7_chk : chkJobsTN 236775 200803 ones_lit_2_7 35972 RL_lit_2_7 false EJ_2_7 (decR (unp9 TR_item_e_2_7)) = true := by decide +kernel
theorem item_e_2_7 : EJ_2_7.all (sJ 236775 200803 ones_lit_2_7 35972 RL_lit_2_7) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_7_chk

set_option maxHeartbeats 0 in
theorem item_e_3_0 : EJ_3_0.all (sJ 16236000 9637984 ones_lit_3_0 6598016 RL_lit_3_0) = true := by decide +kernel

def tc_e_3_1_g0_0 : List ℕ := [678946087093171104,347106881662434352,678946087088607798,681830178973822000,21683601645945904,80628753010097713,25363313740141056,122527075345058352,346492860229486186,357133245753600336,122523902981804638,25662022510994411,79501577923515312,681751120355578416,3719689779115980,3646513906831875,350063801314693682,350625418045051779,681750753061561201,350671196893003969,349882572280886928,21680479107910846,379189146279007152,347106884917423107,122488723516114804,122486334397277003,379071239868048203,682840340766725046,14576639308205089,678946091972043454,361836035331767724,109484455792808640,109484348520435934,682510090702768318,349912693253782561,682848949830617136,422764475017154992,350664184773628944,3648829899760176,349986752788073662,122485956341958192,678258043812924107,386056538234487761,357502324205081621,350287645532706240,15403503251146609,79501981280851392,349986691509829680,14576911017265012,14277897922467322,389813791414473227,14277930206040624,678147336106725899,15403503284316193,379075911646938778,422050565938549680,350288460953636062,378772226000829073,346534321971391541,349882572280924176,385981388807773108,26011962604331710,349911542688736176,346312402068842837,25286236218883636,418447870046817502,25250216964088464,14279173475553840,346501058630832971,378767908602340276,419547204989932084,346492868508795171,364339399619842608,364493126126020944,682051707165671715,346304965745001505,678258047152848432,350671229590192321,14277906162022032,357880384795097099,357125431381194289,349882572280450270,93669114560796144,378738155486238146,357090194079549457,15403544138765236,357200583182650558,678144987456915317,357126596562568225,25286599059720382,21793526244887184,3948703250306554,681872068164373726,379071284450606512,350625821743047604,678143794029027892,364493126635537441,349912692615020880,682886323164575376,14576639308205089,682848256763456734,678145433267940785,73114356743995585,678867812555765810,419245838783134764,350671200965987518,393195289269044789,678144168933636144,14323375137799201,350287719380293058,350290768450042517,418451759840429722,379071240329286768,14278015812653622,357201736979601323,422054785333905268,351001561454212752,357501533294587537,349911954415208308,4095470461151422,385981425342097983,349911910495996561,349957023970415477,14318609227384369,357133718589166091,350664535299839473,350671200966332982,393195289269044789,357126669692195472,393203197878096963,418669357893470016,79501667527844496,360735888400962672,25288185469745712,122494687711262260,385981393138629323,357126669692195472,419170698327643203,3945495268394928,350063801314693682,357125891857077123,14315466772887601,378774933127488011,418408696412195760,14318597817322128,80628840018574850,80628840018547248,122486367558394800,422050912346755787,530559583051839120,122494565414651775,350069636544515631,350663361582564912,379071207711770261,349912037217194640,14315466687952945,378842690513723914,385951268515633056,357133649406769488,349911962602983984,350287637432154816,350362831088965105,393203115997991856,681902192605036082,678859201782135745,4100530063197121,73414857301194303,349911930073019967,393495554891174453,14315469956679412,351001561411307338,79501973133772608,458834226484401072,79501973170475664,349987058429354928,79501667527807536,454516566283768944,346427451581152368,422806232845214256,347019998803319856,357128561477647925,3720843282038266,419234097287582266,681751128166028020,393165947065910305,418443972613968533,25289734168180282,357133242484837296,3609692091288766,682126529958508095,681751152587391169,349919818846746817,350370218370968692,422767103110391857,419245838658022512,80629177428112950,122488682663416368,25591096431245770,122524697724609456,349987176656626187,682052481846278641,14318601497396257,682051747891857226,25287014900276257,349915085484885658,357133718929785178,418443931842237937,349912696862339520,80629152622853040,393166069368325680,351039084901323456,350032984082413104,681827048367294000,357133669665915952,393202725127470577,15403111990387263,681827055680512570,422050912346752044,93639071980343953,122486342584075787,347106884918728139,350212188305871888,678934349884446196,79501973166979105,357125933007042672,14315466687952945,378843473356448266,385951268515633056,122486371376449726,80629152623646634,347031740089520688,14323025784469396,678118092217730890,357204876246015937,351046924705041598,349911995301987888,72288077801817654,379068907600765873,393165164309010336,14316253055055519,349913087783257930,350212125755091514,14315470381343473,14286128566191946,349994495051232779,393203197873723729,454738836841776960,14285345846036112,3644916277160458,385985307700399294,349923736711254673,393195289268999184,14277898092335674,346531305091945355,347095139398083217,378732272913733104,350663361285247632,364414882582319862,349881789531506546,3656265845746804,347095143465716926,3652776049697908,349987091128276954,14318633569535856,79501581754877771,682052482570867248,21684348605086753,386056578158231088,393159750525384244,350362476527473200,385993211464585782,79502055044078640,349987140389491248,682202070121370161,357133677816103969,349911910495991857,357129755873433557,3720069527284282,349987180818396826,393165947062375444,349915521829211326,79502055129013296,349987140389491248,79502055213906961,378842650594398768,93630800206140340,378738277792143266,350024630801109598,346530416675535600,386057320988337073,347095144320718324,364494692151120576,385981425328804176,72288085543654042,350177264622291984,79501667527900657,357208391223268464,349911954415208305,376263047068093630,347095143979296822,25260515075215920,422050953543694896,349987846509218736,357129719320098874,349911910495996848,346427447249387808,393460725186528816,393503703227547120,349916643691624090,422772977666672448,350671200966342192,393195289269044789,678148094060150256,14315466772888609,357125850747403787,347095143551084597,350362476527482416,393160065125120016,346530477617362992,418443923650037617,347095139644012090,79501667527816752,682126476842046096,350634019758982177,678144172119197187,14280245941120033,678258047408067074,378767579226587329,349911926803445808,350625838046041155,350212492637816694,349994580365874293,393503703566354074,357577089932036208,4100110021559856,109484809509021754,346538260221051216,350287259329954128,21905085672350256,4020640019284084,418446749074885822,25361747884380720,357427252930171444,385981393138117923,4404191163250704,26038099540675774,79501582637397553,378729924470494656,353748988542352944,357208781795288355]
def tc_e_3_1_g0_1 : List ℕ := [382600661828571700,422351496307985328,346495258314385978,346494785063791536,678934345721762358,25257261780616225,349919818932617328,350070071530296768,349876771456209411,378767497263897603,25737100884099418,25286237026187376,422764787960151696,14576952337556016,21869865724382398,14576519679497328,349986691518336190,14316285414311472,350362859593844555,347095143551090112,22469833007857200,418414582327693872,21904723077004944,349882572324229680,349911608040165940,682052482614219747,681755813375294497,349876319477742625,25290928694537332,25588747943318070,14322906115407408,357125503830032267,3652824883557891,357125854569929050,14320162638899715,681825897842868098,350362416098268193,3644993231023392,79501973211630814,349876697732485680,79502050587538947,349915052864618833,393275129713371702,21869947771642417,26000486479872291,21683577184764244,25399369182417411,25361381306939952,360732753542444544,347095139643657406,14277897582736950,350670821818028747,349987058942519856,349913491425907392,349987075074396766,25288185469746051,21869881862321716,357125810327322915,347095140282321942,350024626939166257,25286603221505526,422171819674882608,349911913684156752,14576532035729329,422163584883086784,25251375852735120,357125805647101584,14316253520956606,349876383940127243,357200950269233808,347095139643588288,350625417793795638,14279173428718128,346530395951387147,3720844125984244,349986752788419130,349991755823688241,14316248849476954,681825897842867819,357125891857072321,347095139356034880,79501981321558518,454484061276885936,357126593080251408,349882572290180977,349912032163578144,349916606413300277,14277946471925616,357129724107870731,14320167352718833,349919818718980619,682059220941869712,79501973251867681,3644916277114800,25294040193862846,349987136781077136,682201621548287856,393495864226266145,347095144272988278,357133331407901233,14576919172306368,347095143550651582,682201621548287856,21680487267324961,349916659661984259,378767126108252209,357427171218618001,79501581788041872,3644923881412090,3644923926528346,357201765734860666,14279083737666192,349911921793652171,678934349887108662,346494780686528545,678934350228616848,678148909517685793,357201366109305889,361522930968912437,357125809893834298,14319391912137360,14576532035765770,14576919212151120,346492456874330302,14316248900768310,14315470041576971,22469833008327179,418451360221943290,454521238364017584,458834225971346448,14323305688257456,350667274946793995,347095139390083729,349919790179997168,357133245753522202,14277897668201662,681751152628094411,4100530149016609,79501581791581690,25288168654416442,79502013895759296,386060451250194622]
def TR_item_e_3_1_g0 : List ℕ := [tc_e_3_1_g0_0,tc_e_3_1_g0_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_3_1_g0_chk : chkJobsTN 777975 200803 ones_lit_3_1 577172 RL_lit_3_1 false JL_3_1_g0 (decR (unp9 TR_item_e_3_1_g0)) = true := by decide +kernel
theorem item_e_3_1_g0 : JL_3_1_g0.all (sJ 777975 200803 ones_lit_3_1 577172 RL_lit_3_1) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_1_g0_chk

def TR_item_e_3_1_g1 : List ℕ := [15403125196059145,3720465184279774,682878331997670622,458196278121520332,393195288424076209,93632027116884528,385985307691907522,350362782179882640,25287386194285588,378768397825976881,349914677837091696,682466270970958704,21684352128150732,349912032163582516,93669106402778161,93668323647979010,93638982247437131,21679704167989538,681751120097272369,357090214512901068,458120350571991696,21802140703904304,93669106402778115,14315469957103106,458195503387824962,422126800315273791,393198420727942366,678144963028907665,349882572324225228,357504664749534768,349987107350790432,357126588364280640,93668323644510430,357090190127059787,14319383830654608,349923773489402690,393649287942136756,347106880898913174,351039125669958194,15403511523059761,378779246448137717,349911921960866740,351002829188878901,393199986240419376,681827055671761969,357501545582083009,393199994393252400,14277909956185014,79501973171360267,349916611501389375,357201031691064336,357126641158621681,683633701424228305,393196071181861936,350066117139486144,349915041540421969,681751598404538933,14315478917244097,350663361124819778,678144963032438260,379038856779897904,357125817632380848,357501573985670064,357133241730157493,357127069346044944,379067770190790673,349987142088184372,357839684575584817,79501582127789616,349875527503246897,350212492679399614,378770705331549749,73490393308907376,14277898010939952,418557799059706475,386057320477844026,129741749001529393,357125842427762127,350063777354367888,393199985306138161,122543475753374256,418448620229939819,357200962372901520,385981392968704564,681750815646749232,357128941350085825,122523952556095537,14335039241114507,454627277584224778,3720068674344048,349987066583099962,349916610736120561,347019994641388080,72287686337942640,72288077886761524,349916687690421360,349957717028725297,350362864553218609,393199985313649297,357126592232674800,14315470007519113,350362831187169890,14277930287003281,418447054719677962,357201737060129904,347095140282321552,14277897582773814,14316301727028106,379068124753635850,79501582306584628,386732462442877488,349911536016057456,357880436990563828,357129723258524794,357880384795097137,418633742452165822,681715895915303478,530713340563932193,122486334429957310,346427451920798223,422055601592652816,385986122640815770,349911996023923825,357096468121588854,386432379345719856,14316260869573822,14286128601180683,360733548276030155,347095143551052346,678934345936338966,4100530063197217,349986687433026672,79501973252756931,422053998744807939,357090218621204592,25361826238352016,349916610735738046,349987066586678160,682051707162667060,354309035179033633,349994506982773392,385985306927485498,14315502575167537,386432261115831755,423929535373698336,79501981280435856,138340351479845428,25363346015342883,354622138294915632,109484336165442576,393160096933148213,79501577965977888,346530395951388096,25286607468735028,530334502056147504,349876322664680638,385952051230078522,14318601072307540,678144954874756610,3644916195705889,393909163527933118,25586811348705840,349911942430119024,393199713299796529,21680434138019376,350177268571771440,3644964698706480,349911910495991858,365094279906808320,349911913764672000,349875527524937041,360733540971626787,21908228671291440,25257261781504656,346418836659786288,357125809469571120,3690719125751616,354309035307743290,350628137016182640,385981401292263988,3645775985702545,80629144477452478,422351138050527792,393203115996394078,393495868268297712,678144649236273270,79501981405685964,350212125752824368,393195288758160574,349957717079560752,4095478615233073,349957717076464227,422051283470043792,683630529619143226,378767545761458209,375950722548552336,3724023226656240,347095145589484035,349986691510719025,79501581872976433,21644431652049840,25287006871687824,347095143466956340,357089423250617909,379526376694196880,350217222342235062,393195333273205300,393650886067370548,378768279596927978,378768279602236320,14320166503504954,357089512943047499,357576710574472848,349998408419922480,378778860117637681,678144963029783664,73114669942788300,350292334304840926,682134875512174128,357133637472142369,349987058942465521,350287634235052948,678144955384871472,3945502912463905,393203116041440446,25361796810742321,350663389917529920,350362476527473590,349987842056803344,349987066972784497,349916610281923392,79501973466949684,357130506865697329,350666492698706833,109559480915907505,4095792408144438]
set_option maxHeartbeats 0 in
theorem item_e_3_1_g1_chk : chkJobsTN 777975 200803 ones_lit_3_1 577172 RL_lit_3_1 false JL_3_1_g1 (decR (unp9 TR_item_e_3_1_g1)) = true := by decide +kernel
theorem item_e_3_1_g1 : JL_3_1_g1.all (sJ 777975 200803 ones_lit_3_1 577172 RL_lit_3_1) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_1_g1_chk

def tc_e_3_2_g0_0 : List ℕ := [678946087093171104,347106881662434352,678946087088607798,681830178973822000,21683601645945904,80628753010097713,25363313740141056,122527075345058352,346492860229486186,357133245753600336,122523902981804638,25662022510994411,79501577923515312,681751120355578416,3719689779115980,3646513906831875,350063801314693682,350625418045051779,681750753061561201,350671196893003969,349882572280886928,21680479107910846,379189146279007152,347106884917423107,122488723516114804,122486334397277003,379071239868048203,682840340766725046,14576639308205089,678946091972043454,361836035331767724,109484455792808640,109484348520435934,682510090702768318,349912693253782561,682848949830617136,422764475017154992,350664184773628944,3648829899760176,349986752788073662,122485956341958192,678258043812924107,386056538234487761,357502324205081621,350287645532706240,15403503251146609,79501981280851392,349986691509829680,14576911017265012,14277897922467322,389813791414473227,14277930206040624,678147336106725899,15403503284316193,379075911646938778,422050565938549680,350288460953636062,378772226000829073,346534321971391541,349882572280924176,385981388807773108,26011962604331710,349911542688736176,346312402068842837,25286236218883636,418447870046817502,25250216964088464,14279173475553840,346501058630832971,378767908602340276,419547204989932084,346492868508795171,364339399619842608,364493126126020944,682051707165671715,346304965745001505,678258047152848432,350671229590192321,14277906162022032,357880384795097099,357125431381194289,349882572280450270,93669114560796144,378738155486238146,357090194079549457,15403544138765236,357200583182650558,678144987456915317,357126596562568225,25286599059720382,21793526244887184,3948703250306554,681872068164373726,379071284450606512,350625821743047604,678143794029027892,364493126635537441,349912692615020880,682886323164575376,14576639308205089,682848256763456734,678145433267940785,73114356743995585,678867812555765810,419245838783134764,350671200965987518,393195289269044789,678144168933636144,14323375137799201,350287719380293058,350290768450042517,418451759840429722,379071240329286768,14278015812653622,357201736979601323,422054785333905268,351001561454212752,357501533294587537,349911954415208308,4095470461151422,385981425342097983,349911910495996561,349957023970415477,14318609227384369,357133718589166091,350664535299839473,350671200966332982,393195289269044789,357126669692195472,393203197878096963,418669357893470016,79501667527844496,360735888400962672,25288185469745712,122494687711262260,385981393138629323,357126669692195472,419170698327643203,3945495268394928,350063801314693682,357125891857077123,14315466772887601,378774933127488011,418408696412195760,14318597817322128,80628840018574850,80628840018547248,122486367558394800,422050912346755787,530559583051839120,122494565414651775,350069636544515631,350663361582564912,379071207711770261,349912037217194640,14315466687952945,378842690513723914,385951268515633056,357133649406769488,349911962602983984,350287637432154816,350362831088965105,393203115997991856,681902192605036082,678859201782135745,4100530063197121,73414857301194303,349911930073019967,393495554891174453,14315469956679412,351001561411307338,79501973133772608,458834226484401072,79501973170475664,349987058429354928,79501667527807536,454516566283768944,346427451581152368,422806232845214256,347019998803319856,357128561477647925,3720843282038266,419234097287582266,681751128166028020,393165947065910305,418443972613968533,25289734168180282,357133242484837296,3609692091288766,682126529958508095,681751152587391169,349919818846746817,350370218370968692,422767103110391857,419245838658022512,80629177428112950,122488682663416368,25591096431245770,122524697724609456,349987176656626187,682052481846278641,14318601497396257,682051747891857226,25287014900276257,349915085484885658,357133718929785178,418443931842237937,349912696862339520,80629152622853040,393166069368325680,351039084901323456,350032984082413104,681827048367294000,357133669665915952,393202725127470577,15403111990387263,681827055680512570,422050912346752044,93639071980343953,122486342584075787,347106884918728139,350212188305871888,678934349884446196,79501973166979105,357125933007042672,14315466687952945,378843473356448266,385951268515633056,122486371376449726,80629152623646634,347031740089520688,14323025784469396,678118092217730890,357204876246015937,351046924705041598,349911995301987888,72288077801817654,379068907600765873,393165164309010336,14316253055055519,349913087783257930,350212125755091514,14315470381343473,14286128566191946,349994495051232779,393203197873723729,454738836841776960,14285345846036112,3644916277160458,385985307700399294,349923736711254673,393195289268999184,14277898092335674,346531305091945355,347095139398083217,378732272913733104,350663361285247632,364414882582319862,349881789531506546,3656265845746804,347095143465716926,3652776049697908,349987091128276954,14318633569535856,79501581754877771,682052482570867248,21684348605086753,386056578158231088,393159750525384244,350362476527473200,385993211464585782,79502055044078640,349987140389491248,682202070121370161,357133677816103969,349911910495991857,357129755873433557,3720069527284282,349987180818396826,393165947062375444,349915521829211326,79502055129013296,349987140389491248,79502055213906961,378842650594398768,93630800206140340,378738277792143266,350024630801109598,346530416675535600,386057320988337073,347095144320718324,364494692151120576,385981425328804176,72288085543654042,350177264622291984,79501667527900657,357208391223268464,349911954415208305,376263047068093630,347095143979296822,25260515075215920,422050953543694896,349987846509218736,357129719320098874,349911910495996848,346427447249387808,393460725186528816,393503703227547120,349916643691624090,422772977666672448,350671200966342192,393195289269044789,678148094060150256,14315466772888609,357125850747403787,347095143551084597,350362476527482416,393160065125120016,346530477617362992,418443923650037617,347095139644012090,79501667527816752,682126476842046096,350634019758982177,678144172119197187,14280245941120033,678258047408067074,378767579226587329,349911926803445808,350625838046041155,350212492637816694,349994580365874293,393503703566354074,357577089932036208,4100110021559856,109484809509021754,346538260221051216,350287259329954128,21905085672350256,4020640019284084,418446749074885822,25361747884380720,357427252930171444,385981393138117923,4404191163250704,26038099540675774,79501582637397553,378729924470494656,353748988542352944,357208781795288355]
def tc_e_3_2_g0_1 : List ℕ := [382600661828571700,422351496307985328,346495258314385978,346494785063791536,678934345721762358,25257261780616225,349919818932617328,350070071530296768,349876771456209411,378767497263897603,25737100884099418,25286237026187376,422764787960151696,14576952337556016,21869865724382398,14576519679497328,349986691518336190,14316285414311472,350362859593844555,347095143551090112,22469833007857200,418414582327693872,21904723077004944,349882572324229680,349911608040165940,682052482614219747,681755813375294497,349876319477742625,25290928694537332,25588747943318070,14322906115407408,357125503830032267,3652824883557891,357125854569929050,14320162638899715,681825897842868098,350362416098268193,3644993231023392,79501973211630814,349876697732485680,79502050587538947,349915052864618833,393275129713371702,21869947771642417,26000486479872291,21683577184764244,25399369182417411,25361381306939952,360732753542444544,347095139643657406,14277897582736950,350670821818028747,349987058942519856,349913491425907392,349987075074396766,25288185469746051,21869881862321716,357125810327322915,347095140282321942,350024626939166257,25286603221505526,422171819674882608,349911913684156752,14576532035729329,422163584883086784,25251375852735120,357125805647101584,14316253520956606,349876383940127243,357200950269233808,347095139643588288,350625417793795638,14279173428718128,346530395951387147,3720844125984244,349986752788419130,349991755823688241,14316248849476954,681825897842867819,357125891857072321,347095139356034880,79501981321558518,454484061276885936,357126593080251408,349882572290180977,349912032163578144,349916606413300277,14277946471925616,357129724107870731,14320167352718833,349919818718980619,682059220941869712,79501973251867681,3644916277114800,25294040193862846,349987136781077136,682201621548287856,393495864226266145,347095144272988278,357133331407901233,14576919172306368,347095143550651582,682201621548287856,21680487267324961,349916659661984259,378767126108252209,357427171218618001,79501581788041872,3644923881412090,3644923926528346,357201765734860666,14279083737666192,349911921793652171,678934349887108662,346494780686528545,678934350228616848,678148909517685793,357201366109305889,361522930968912437,357125809893834298,14319391912137360,14576532035765770,14576919212151120,346492456874330302,14316248900768310,14315470041576971,22469833008327179,418451360221943290,454521238364017584,458834225971346448,14323305688257456,350667274946793995,347095139390083729,349919790179997168,357133245753522202,14277897668201662,681751152628094411,4100530149016609,79501581791581690,25288168654416442,79502013895759296,386060451250194622]
def TR_item_e_3_2_g0 : List ℕ := [tc_e_3_2_g0_0,tc_e_3_2_g0_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_3_2_g0_chk : chkJobsTN 507375 200803 ones_lit_3_2 306572 RL_lit_3_2 false JL_3_2_g0 (decR (unp9 TR_item_e_3_2_g0)) = true := by decide +kernel
theorem item_e_3_2_g0 : JL_3_2_g0.all (sJ 507375 200803 ones_lit_3_2 306572 RL_lit_3_2) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_2_g0_chk

def TR_item_e_3_2_g1 : List ℕ := [15403125196059145,3720465184279774,682878331997670622,458196278121520332,393195288424076209,93632027116884528,385985307691907522,350362782179882640,25287386194285588,378768397825976881,349914677837091696,682466270970958704,21684352128150732,349912032163582516,93669106402778161,93668323647979010,93638982247437131,21679704167989538,681751120097272369,357090214512901068,458120350571991696,21802140703904304,93669106402778115,14315469957103106,458195503387824962,422126800315273791,393198420727942366,678144963028907665,349882572324225228,357504664749534768,349987107350790432,357126588364280640,93668323644510430,357090190127059787,14319383830654608,349923773489402690,393649287942136756,347106880898913174,351039125669958194,15403511523059761,378779246448137717,349911921960866740,351002829188878901,393199986240419376,681827055671761969,357501545582083009,393199994393252400,14277909956185014,79501973171360267,349916611501389375,357201031691064336,357126641158621681,683633701424228305,393196071181861936,350066117139486144,349915041540421969,681751598404538933,14315478917244097,350663361124819778,678144963032438260,379038856779897904,357125817632380848,357501573985670064,357133241730157493,357127069346044944,379067770190790673,349987142088184372,357839684575584817,79501582127789616,349875527503246897,350212492679399614,378770705331549749,73490393308907376,14277898010939952,418557799059706475,386057320477844026,129741749001529393,357125842427762127,350063777354367888,393199985221203505,122543475753374256,418448620229939819,357200962372901520,385981392968704563,681750815646749232,357128941350085825,122523952556095537,14335039241114507,454627277584224778,3720068674344048,349987066583099962,349916610736111345,347019994641388080,72287686337942640,72288077886761524,349916687690421360,349957717028725297,350362864553218609,393199985313649297,357126592232674800,14315470007519113,350362831187169890,14277930287003281,418447054719677962,357201737060129904,347095140282321552,14277897582773814,14316301727028106,379068124753635850,79501582306584628,386732462442877488,349911536016057456,357880436990563828,357129723258524794,357880384795097137,418633742452165822,681715895915303478,530713340563932193,122486334429957310,346427451920798223,422055601592652816,385986122640815770,349911996023923825,357096468121588854,386432379345719856,14316260869573822,14286128601180683,360733548276030155,347095143551052346,678934345936338966,4100530063197217,349986687433026672,79501973252756931,422053998744807939,357090218621204592,25361826238352016,349916610735738046,349987066586678160,682051707162667060,354309035179033633,349994506982773392,385985306927485498,14315502575167537,386432261115831755,423929535373698336,79501981280435856,131126455690007092,25363346015342883,354622138294915632,109484336165442576,393160096933148213,79501577965977888,346530395951388096,25286607468735028,530334502056147504,349876322664680638,385952051230078522,14318601072307539,678144954874756610,3644916195705889,393909163527933118,25586811348705840,349911942430119024,393199713299796529,21680434138019376,350177268571771440,3644964698706480,349911910495991858,365094279906808320,349911913764672000,349875527524937041,360733540971626787,21907445913501744,25257261781504656,346418836659786288,357125809469571120,3690719125751616,354309035307743290,350628137016182640,385981401292263988,3645775985702545,80629144477452478,422351138050527792,393203115996384862,393495868268297712,678144649236273270,79501981405685964,350212125752824368,393195288758160574,349957717079560752,4095478615233073,349957717076464227,422051283470043792,683630529619143226,378767545761458209,375950722548552336,3724023226656240,347095145589484035,349986691510719025,79501581872976433,21644431652049840,25287006871687824,347095143466956340,357089423250617909,379526376694196880,350217222342235062,393195333273205300,393650886067370548,378768279596927978,378768279602236320,14320166503504954,357089512943047499,357576710573588112,349998408419922480,378778860117637681,678144963029783664,73114669942788300,350292334304840926,682134875512174128,357133637472142369,349987058942465521,350287634235052948,678144955384871472,3945502912463905,393203116041440446,25361796809857585,350663389917529920,350362476527473590,349987842056803344,349987066972784497,349916610281923392,79501973466949684,357130506865697329,350666492698706833,109559480915907505,4095792408144438]
set_option maxHeartbeats 0 in
theorem item_e_3_2_g1_chk : chkJobsTN 507375 200803 ones_lit_3_2 306572 RL_lit_3_2 false JL_3_2_g1 (decR (unp9 TR_item_e_3_2_g1)) = true := by decide +kernel
theorem item_e_3_2_g1 : JL_3_2_g1.all (sJ 507375 200803 ones_lit_3_2 306572 RL_lit_3_2) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_2_g1_chk

set_option maxHeartbeats 0 in
theorem item_r0 : J0L.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rf : RF mm TT true RR base.toFinset := by
  have rok_0_0 : rok (10485770, 3) = true := by decide +kernel
  have rfe_0_0 : RF mm TT true [(10485770, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 10485770 3 0 8388610 2097160 ones_lit_0_0 RL_lit_0_0 bz_lit_0_0
      (fun _ he => by simp at he) rok_0_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_0
  have rok_0_1 : rok (5280, 3) = true := by decide +kernel
  have rfe_0_1 : RF mm TT true [(5280, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 5280 3 0 4128 1152 ones_lit_0_1 RL_lit_0_1 bz_lit_0_1
      (fun _ he => by simp at he) rok_0_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_1
  have rok_0_2 : rok (6336, 3) = true := by decide +kernel
  have rfe_0_2 : RF mm TT true [(6336, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 6336 3 0 4160 2176 ones_lit_0_2 RL_lit_0_2 bz_lit_0_2
      (fun _ he => by simp at he) rok_0_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_2
  have rok_0_3 : rok (10486080, 3) = true := by decide +kernel
  have rfe_0_3 : RF mm TT true [(10486080, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 10486080 3 0 8388672 2097408 ones_lit_0_3 RL_lit_0_3 bz_lit_0_3
      (fun _ he => by simp at he) rok_0_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_3
  have rok_0_4 : rok (164000, 3) = true := by decide +kernel
  have rfe_0_4 : RF mm TT true [(164000, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 164000 3 0 131104 32896 ones_lit_0_4 RL_lit_0_4 bz_lit_0_4
      (fun _ he => by simp at he) rok_0_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_4
  have rok_0_5 : rok (5248000, 3) = true := by decide +kernel
  have rfe_0_5 : RF mm TT true [(5248000, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 5248000 3 0 1052672 4195328 ones_lit_0_5 RL_lit_0_5 bz_lit_0_5
      (fun _ he => by simp at he) rok_0_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_5
  have rok_0_6 : rok (12595200, 3) = true := by decide +kernel
  have rfe_0_6 : RF mm TT true [(12595200, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 12595200 3 0 8392704 4202496 ones_lit_0_6 RL_lit_0_6 bz_lit_0_6
      (fun _ he => by simp at he) rok_0_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_6
  have rok_0_7 : rok (3244032, 3) = true := by decide +kernel
  have rfe_0_7 : RF mm TT true [(3244032, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 3244032 3 0 1114112 2129920 ones_lit_0_7 RL_lit_0_7 bz_lit_0_7
      (fun _ he => by simp at he) rok_0_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_7
  have rok_0_8 : rok (5406720, 3) = true := by decide +kernel
  have rfe_0_8 : RF mm TT true [(5406720, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 5406720 3 0 1179648 4227072 ones_lit_0_8 RL_lit_0_8 bz_lit_0_8
      (fun _ he => by simp at he) rok_0_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_8
  have rok_0_9 : rok (10813440, 3) = true := by decide +kernel
  have rfe_0_9 : RF mm TT true [(10813440, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 10813440 3 0 8454144 2359296 ones_lit_0_9 RL_lit_0_9 bz_lit_0_9
      (fun _ he => by simp at he) rok_0_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_9
  have rok_0_10 : rok (12976128, 3) = true := by decide +kernel
  have rfe_0_10 : RF mm TT true [(12976128, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 12976128 3 0 8519680 4456448 ones_lit_0_10 RL_lit_0_10 bz_lit_0_10
      (fun _ he => by simp at he) rok_0_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_10
  have rok_0_11 : rok (5125, 3) = true := by decide +kernel
  have rfe_0_11 : RF mm TT true [(5125, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 5125 3 0 4097 1028 ones_lit_0_11 RL_lit_0_11 bz_lit_0_11
      (fun _ he => by simp at he) rok_0_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_11
  have rok_0_12 : rok (6150, 3) = true := by decide +kernel
  have rfe_0_12 : RF mm TT true [(6150, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 6150 3 0 4098 2052 ones_lit_0_12 RL_lit_0_12 bz_lit_0_12
      (fun _ he => by simp at he) rok_0_12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_12
  have rok_0_13 : rok (163845, 3) = true := by decide +kernel
  have rfe_0_13 : RF mm TT true [(163845, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 163845 3 0 131073 32772 ones_lit_0_13 RL_lit_0_13 bz_lit_0_13
      (fun _ he => by simp at he) rok_0_13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_13
  have rok_0_14 : rok (642656, 4) = true := by decide +kernel
  have rfe_0_14 : RF mm TT true [(642656, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 642656 4 0 65632 577024 ones_lit_0_14 RL_lit_0_14 bz_lit_0_14
      (fun _ he => by simp at he) rok_0_14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_14
  have rok_0_15 : rok (642067, 4) = true := by decide +kernel
  have rfe_0_15 : RF mm TT true [(642067, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 642067 4 0 65539 576528 ones_lit_0_15 RL_lit_0_15 bz_lit_0_15
      (fun _ he => by simp at he) rok_0_15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_15
  have rok_0_16 : rok (27033625, 4) = true := by decide +kernel
  have rfe_0_16 : RF mm TT true [(27033625, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 27033625 4 0 9437185 17596440 ones_lit_0_16 RL_lit_0_16 bz_lit_0_16
      (fun _ he => by simp at he) rok_0_16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_16
  have rok_0_17 : rok (372064, 4) = true := by decide +kernel
  have rfe_0_17 : RF mm TT true [(372064, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 372064 4 0 65632 306432 ones_lit_0_17 RL_lit_0_17 bz_lit_0_17
      (fun _ he => by simp at he) rok_0_17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_17
  have rok_0_18 : rok (371723, 4) = true := by decide +kernel
  have rfe_0_18 : RF mm TT true [(371723, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 371723 4 0 65539 306184 ones_lit_0_18 RL_lit_0_18 bz_lit_0_18
      (fun _ he => by simp at he) rok_0_18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_18
  have rf0 : RF mm TT true RL0 base.toFinset := rf_append rfe_0_0 (rf_append rfe_0_1 (rf_append rfe_0_2 (rf_append rfe_0_3 (rf_append rfe_0_4 (rf_append rfe_0_5 (rf_append rfe_0_6 (rf_append rfe_0_7 (rf_append rfe_0_8 (rf_append rfe_0_9 (rf_append rfe_0_10 (rf_append rfe_0_11 (rf_append rfe_0_12 (rf_append rfe_0_13 (rf_append rfe_0_14 (rf_append rfe_0_15 (rf_append rfe_0_16 (rf_append rfe_0_17 (rfe_0_18))))))))))))))))))
  have rok_1_0 : rok (20545555, 5) = true := by decide +kernel
  have rfe_1_0 : RF mm TT true [(20545555, 5)] base.toFinset :=
    rf_entry_lit (RL0) [3244032] 20545555 5 0 1114115 19431440 ones_lit_1_0 RL_lit_1_0 bz_lit_1_0
      (rf0) rok_1_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_0
  have rok_1_1 : rok (744128, 5) = true := by decide +kernel
  have rfe_1_1 : RF mm TT true [(744128, 5)] base.toFinset :=
    rf_entry_lit (RL0) [6336] 744128 5 0 200768 543360 ones_lit_1_1 RL_lit_1_1 bz_lit_1_1
      (rf0) rok_1_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_1
  have rok_1_2 : rok (743446, 5) = true := by decide +kernel
  have rfe_1_2 : RF mm TT true [(743446, 5)] base.toFinset :=
    rf_entry_lit (RL0) [6150] 743446 5 0 200706 542740 ones_lit_1_2 RL_lit_1_2 bz_lit_1_2
      (rf0) rok_1_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_2
  have rok_1_3 : rok (473536, 5) = true := by decide +kernel
  have rfe_1_3 : RF mm TT true [(473536, 5)] base.toFinset :=
    rf_entry_lit (RL0) [6336] 473536 5 0 200768 272768 ones_lit_1_3 RL_lit_1_3 bz_lit_1_3
      (rf0) rok_1_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_3
  have rok_1_4 : rok (236551, 6) = true := by decide +kernel
  have rfe_1_4 : RF mm TT true [(236551, 6)] base.toFinset :=
    rf_entry_lit (RL0) [5125, 6150, 163845] 236551 6 0 200707 35844 ones_lit_1_4 RL_lit_1_4 bz_lit_1_4
      (rf0) rok_1_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_4
  have rok_1_5 : rok (236768, 6) = true := by decide +kernel
  have rfe_1_5 : RF mm TT true [(236768, 6)] base.toFinset :=
    rf_entry_lit (RL0) [5280, 6336, 164000] 236768 6 0 200800 35968 ones_lit_1_5 RL_lit_1_5 bz_lit_1_5
      (rf0) rok_1_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_5
  have rok_1_6 : rok (11894795, 6) = true := by decide +kernel
  have rfe_1_6 : RF mm TT true [(11894795, 6)] base.toFinset :=
    rf_entry_lit (RL0) [10485770, 3244032, 10813440] 11894795 6 0 9502723 2392072 ones_lit_1_6 RL_lit_1_6 bz_lit_1_6
      (rf0) rok_1_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_6
  have rok_1_7 : rok (473102, 5) = true := by decide +kernel
  have rfe_1_7 : RF mm TT true [(473102, 5)] base.toFinset :=
    rf_entry_lit (RL0) [6150] 473102 5 0 200706 272396 ones_lit_1_7 RL_lit_1_7 bz_lit_1_7
      (rf0) rok_1_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_7
  have rok_1_8 : rok (15139264, 6) = true := by decide +kernel
  have rfe_1_8 : RF mm TT true [(15139264, 6)] base.toFinset :=
    rf_entry_lit (RL0) [10486080, 10813440, 12976128] 15139264 6 0 8585280 6553984 ones_lit_1_8 RL_lit_1_8 bz_lit_1_8
      (rf0) rok_1_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_8
  have rok_1_9 : rok (14057888, 6) = true := by decide +kernel
  have rfe_1_9 : RF mm TT true [(14057888, 6)] base.toFinset :=
    rf_entry_lit (RL0) [164000, 5406720, 12976128] 14057888 6 0 9568288 4489600 ones_lit_1_9 RL_lit_1_9 bz_lit_1_9
      (rf0) rok_1_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_9
  have rok_1_10 : rok (13645216, 6) = true := by decide +kernel
  have rfe_1_10 : RF mm TT true [(13645216, 6)] base.toFinset :=
    rf_entry_lit (RL0) [5280, 5248000, 12595200] 13645216 6 0 9441312 4203904 ones_lit_1_10 RL_lit_1_10 bz_lit_1_10
      (rf0) rok_1_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_10
  have rok_1_11 : rok (7347424, 6) = true := by decide +kernel
  have rfe_1_11 : RF mm TT true [(7347424, 6)] base.toFinset :=
    rf_entry_lit (RL0) [5280, 6336, 5248000] 7347424 6 0 1052768 6294656 ones_lit_1_11 RL_lit_1_11 bz_lit_1_11
      (rf0) rok_1_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_11
  have rok_1_12 : rok (229607, 5) = true := by decide +kernel
  have rfe_1_12 : RF mm TT true [(229607, 5)] base.toFinset :=
    rf_entry_lit (RL0) [164000, 163845] 229607 5 0 196707 32900 ones_lit_1_12 RL_lit_1_12 bz_lit_1_12
      (rf0) rok_1_12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_12
  have rok_1_13 : rok (7399, 4) = true := by decide +kernel
  have rfe_1_13 : RF mm TT true [(7399, 4)] base.toFinset :=
    rf_entry_lit (RL0) [5280] 7399 4 0 4195 3204 ones_lit_1_13 RL_lit_1_13 bz_lit_1_13
      (rf0) rok_1_13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_13
  have rf1 : RF mm TT true RL1 base.toFinset := rf_append rfe_1_0 (rf_append rfe_1_1 (rf_append rfe_1_2 (rf_append rfe_1_3 (rf_append rfe_1_4 (rf_append rfe_1_5 (rf_append rfe_1_6 (rf_append rfe_1_7 (rf_append rfe_1_8 (rf_append rfe_1_9 (rf_append rfe_1_10 (rf_append rfe_1_11 (rf_append rfe_1_12 (rfe_1_13)))))))))))))
  have rok_2_0 : rok (29196315, 7) = true := by decide +kernel
  have rfe_2_0 : RF mm TT true [(29196315, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [20545555, 11894795, 27033625] 29196315 7 0 9502723 19693592 ones_lit_2_0 RL_lit_2_0 bz_lit_2_0
      (rf_append (rf0) rf1) rok_2_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_0
  have rok_2_1 : rok (777952, 7) = true := by decide +kernel
  have rfe_2_1 : RF mm TT true [(777952, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [744128, 642656, 236768] 777952 7 0 200800 577152 ones_lit_2_1 RL_lit_2_1 bz_lit_2_1
      (rf_append (rf0) rf1) rok_2_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_1
  have rok_2_2 : rok (15744480, 7) = true := by decide +kernel
  have rfe_2_2 : RF mm TT true [(15744480, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [13645216, 7347424] 15744480 7 0 9441376 6303104 ones_lit_2_2 RL_lit_2_2 bz_lit_2_2
      (rf_append (rf0) rf1) rok_2_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_2
  have rok_2_3 : rok (16220640, 7) = true := by decide +kernel
  have rfe_2_3 : RF mm TT true [(16220640, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [15139264, 14057888] 16220640 7 0 9633888 6586752 ones_lit_2_3 RL_lit_2_3 bz_lit_2_3
      (rf_append (rf0) rf1) rok_2_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_3
  have rok_2_4 : rok (777239, 7) = true := by decide +kernel
  have rfe_2_4 : RF mm TT true [(777239, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [743446, 236551, 642067] 777239 7 0 200707 576532 ones_lit_2_4 RL_lit_2_4 bz_lit_2_4
      (rf_append (rf0) rf1) rok_2_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_4
  have rok_2_5 : rok (506895, 7) = true := by decide +kernel
  have rfe_2_5 : RF mm TT true [(506895, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [236551, 473102, 371723] 506895 7 0 200707 306188 ones_lit_2_5 RL_lit_2_5 bz_lit_2_5
      (rf_append (rf0) rf1) rok_2_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_5
  have rok_2_6 : rok (507360, 7) = true := by decide +kernel
  have rfe_2_6 : RF mm TT true [(507360, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [473536, 236768, 372064] 507360 7 0 200800 306560 ones_lit_2_6 RL_lit_2_6 bz_lit_2_6
      (rf_append (rf0) rf1) rok_2_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_6
  have rok_2_7 : rok (236775, 7) = true := by decide +kernel
  have rfe_2_7 : RF mm TT true [(236775, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [236551, 236768, 229607, 7399] 236775 7 0 200803 35972 ones_lit_2_7 RL_lit_2_7 bz_lit_2_7
      (rf_append (rf0) rf1) rok_2_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_7
  have rf2 : RF mm TT true RL2 base.toFinset := rf_append rfe_2_0 (rf_append rfe_2_1 (rf_append rfe_2_2 (rf_append rfe_2_3 (rf_append rfe_2_4 (rf_append rfe_2_5 (rf_append rfe_2_6 (rfe_2_7)))))))
  have rok_3_0 : rok (16236000, 8) = true := by decide +kernel
  have rfe_3_0 : RF mm TT true [(16236000, 8)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [15744480, 16220640] 16236000 8 0 9637984 6598016 ones_lit_3_0 RL_lit_3_0 bz_lit_3_0
      (rf_append (rf_append (rf0) rf1) rf2) rok_3_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_3_0
  have chk_e_3_1 : JL_3_1.all (sJ 777975 200803 ones_lit_3_1 577172 RL_lit_3_1) = true := by
    rw [JL_3_1_eq, JL_3_1_lit]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨item_e_3_1_g0, item_e_3_1_g1⟩
  have rok_3_1 : rok (777975, 8) = true := by decide +kernel
  have rfe_3_1 : RF mm TT true [(777975, 8)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [236775, 777952, 777239] 777975 8 0 200803 577172 ones_lit_3_1 RL_lit_3_1 bz_lit_3_1
      (rf_append (rf_append (rf0) rf1) rf2) rok_3_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      chk_e_3_1
  have chk_e_3_2 : JL_3_2.all (sJ 507375 200803 ones_lit_3_2 306572 RL_lit_3_2) = true := by
    rw [JL_3_2_eq, JL_3_2_lit]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨item_e_3_2_g0, item_e_3_2_g1⟩
  have rok_3_2 : rok (507375, 8) = true := by decide +kernel
  have rfe_3_2 : RF mm TT true [(507375, 8)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [236775, 506895, 507360] 507375 8 0 200803 306572 ones_lit_3_2 RL_lit_3_2 bz_lit_3_2
      (rf_append (rf_append (rf0) rf1) rf2) rok_3_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      chk_e_3_2
  have rf3 : RF mm TT true RL3 base.toFinset := rf_append rfe_3_0 (rf_append rfe_3_1 (rfe_3_2))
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
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9637987 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hM, _, hs, hR⟩
  exact PEqualNP.Outside.V_meta_123601__k10.Inf.lowR C.size (by omega) (PEqualNP.Outside.V_meta_123601__k10.Inf.bridge C hM hR)

end PEqualNP.Outside.V_meta_123601__k10

theorem PEqualNP.Outside.V_meta_123601__k10 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9637987 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9637987 (5 * i.val + j.val)) C →
  10 ≤ C.size) :=
  ⟨PEqualNP.Outside.V_meta_123601__k10.sup_main, fun C h1 h2 h3 => by
    by_contra h
    exact PEqualNP.Outside.V_meta_123601__k10.inf_main ⟨C, h1, h2, by omega, h3⟩⟩
