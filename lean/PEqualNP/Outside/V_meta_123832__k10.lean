import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123832__k10

namespace Sup

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.and, [0, 5]⟩, ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.and, [4, 12]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [10, 16]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.or, [11, 18]⟩], 19⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15994945 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.V_meta_123832__k10.Sup.C0, PEqualNP.Outside.V_meta_123832__k10.Sup.m0, PEqualNP.Outside.V_meta_123832__k10.Sup.r0, by decide, ?_⟩
  intro u v
  rw [PEqualNP.Outside.V_meta_123832__k10.Sup.eval_eq_outM u v]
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

def TAB : ℕ := 15994945
def AF (i : Fin 5) (j : Fin 5) : Bool := Nat.testBit TAB (5 * i.val + j.val)
def mm : ℕ := 2 ^ 25 - 1
def TT : ℕ := TAB
def ones : List ℕ := (List.range 25).filter fun p => TAB.testBit p
def zers : ℕ := mm ^^^ TT
def xs : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]
def base : List ℕ := xs ++ [0, mm]

def RL0 : List (ℕ × ℕ) := [(294921, 3), (6336, 3), (328000, 3), (405504, 3), (5125, 3)]
def RL1 : List (ℕ × ℕ) := [(28115776, 5), (23091904, 5), (439309, 5), (22041621, 5), (360811, 5), (30306304, 5), (27033625, 5)]
def RL2 : List (ℕ × ℕ) := [(32471040, 6), (31388672, 6), (32441280, 6), (29197152, 6), (24141536, 6), (31359005, 6), (29196315, 6), (24140823, 6), (507375, 7)]
def RL3 : List (ℕ × ℕ) := [(29197179, 7), (32472000, 7), (31388701, 7), (24141559, 7)]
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

def ones_lit_0_0 : List ℕ := [0, 18]
def RL_lit_0_0 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_0 : List ℕ := [9, 294912, 32769, 262152, 0, 294921]
def EJ_0_0 := exN 294921 262145 ones_lit_0_0 32776 RL_lit_0_0 0
  ((jobs0N ones_lit_0_0 32776 294921 RL_lit_0_0 bz_lit_0_0 3).filter
    fun j => !(skipJ 294921 262145 ones_lit_0_0 32776 RL_lit_0_0 j))
def ones_lit_0_1 : List ℕ := [6, 12]
def RL_lit_0_1 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_1 : List ℕ := [192, 6144, 2112, 4224, 0, 6336]
def EJ_0_1 := exN 6336 4160 ones_lit_0_1 2176 RL_lit_0_1 0
  ((jobs0N ones_lit_0_1 2176 6336 RL_lit_0_1 bz_lit_0_1 3).filter
    fun j => !(skipJ 6336 4160 ones_lit_0_1 2176 RL_lit_0_1 j))
def ones_lit_0_2 : List ℕ := [6, 18]
def RL_lit_0_2 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_2 : List ℕ := [320, 327680, 65600, 262400, 0, 328000]
def EJ_0_2 := exN 328000 262208 ones_lit_0_2 65792 RL_lit_0_2 0
  ((jobs0N ones_lit_0_2 65792 328000 RL_lit_0_2 bz_lit_0_2 3).filter
    fun j => !(skipJ 328000 262208 ones_lit_0_2 65792 RL_lit_0_2 j))
def ones_lit_0_3 : List ℕ := [12, 18]
def RL_lit_0_3 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_3 : List ℕ := [12288, 393216, 135168, 270336, 0, 405504]
def EJ_0_3 := exN 405504 266240 ones_lit_0_3 139264 RL_lit_0_3 0
  ((jobs0N ones_lit_0_3 139264 405504 RL_lit_0_3 bz_lit_0_3 3).filter
    fun j => !(skipJ 405504 266240 ones_lit_0_3 139264 RL_lit_0_3 j))
def ones_lit_0_4 : List ℕ := [0, 12]
def RL_lit_0_4 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_4 : List ℕ := [5, 5120, 1025, 4100, 0, 5125]
def EJ_0_4 := exN 5125 4097 ones_lit_0_4 1028 RL_lit_0_4 0
  ((jobs0N ones_lit_0_4 1028 5125 RL_lit_0_4 bz_lit_0_4 3).filter
    fun j => !(skipJ 5125 4097 ones_lit_0_4 1028 RL_lit_0_4 j))
def ones_lit_1_0 : List ℕ := [6, 18, 21, 23]
def RL_lit_1_0 : List (ℕ × ℕ) := [(328000, 3)]
def bz_lit_1_0 : List ℕ := [832, 851968, 27262976, 2162752, 8651008, 17302016, 0, 28115776]
def EJ_1_0 := exN 28115776 10747968 ones_lit_1_0 17367808 RL_lit_1_0 0
  ((jobs0N ones_lit_1_0 17367808 28115776 RL_lit_1_0 bz_lit_1_0 5).filter
    fun j => !(skipJ 28115776 10747968 ones_lit_1_0 17367808 RL_lit_1_0 j))
def ones_lit_1_1 : List ℕ := [6, 12, 21, 22]
def RL_lit_1_1 : List (ℕ × ℕ) := [(6336, 3)]
def bz_lit_1_1 : List ℕ := [704, 22528, 23068672, 2099264, 4198528, 16794112, 0, 23091904]
def EJ_1_1 := exN 23091904 6295616 ones_lit_1_1 16796288 RL_lit_1_1 0
  ((jobs0N ones_lit_1_1 16796288 23091904 RL_lit_1_1 bz_lit_1_1 5).filter
    fun j => !(skipJ 23091904 6295616 ones_lit_1_1 16796288 RL_lit_1_1 j))
def ones_lit_1_2 : List ℕ := [0, 12, 18]
def RL_lit_1_2 : List (ℕ × ℕ) := [(294921, 3)]
def bz_lit_1_2 : List ℕ := [13, 13312, 425984, 33793, 135172, 270344, 0, 439309]
def EJ_1_2 := exN 439309 266241 ones_lit_1_2 173068 RL_lit_1_2 0
  ((jobs0N ones_lit_1_2 173068 439309 RL_lit_1_2 bz_lit_1_2 5).filter
    fun j => !(skipJ 439309 266241 ones_lit_1_2 173068 RL_lit_1_2 j))
def ones_lit_1_3 : List ℕ := [0, 12, 20, 22]
def RL_lit_1_3 : List (ℕ × ℕ) := [(5125, 3)]
def bz_lit_1_3 : List ℕ := [21, 21504, 22020096, 1049601, 4198404, 16793616, 0, 22041621]
def EJ_1_3 := exN 22041621 5246977 ones_lit_1_3 16794644 RL_lit_1_3 0
  ((jobs0N ones_lit_1_3 16794644 22041621 RL_lit_1_3 bz_lit_1_3 5).filter
    fun j => !(skipJ 22041621 5246977 ones_lit_1_3 16794644 RL_lit_1_3 j))
def ones_lit_1_4 : List ℕ := [0, 6, 18]
def RL_lit_1_4 : List (ℕ × ℕ) := [(294921, 3)]
def bz_lit_1_4 : List ℕ := [11, 352, 360448, 32801, 65602, 262408, 0, 360811]
def EJ_1_4 := exN 360811 262209 ones_lit_1_4 98602 RL_lit_1_4 0
  ((jobs0N ones_lit_1_4 98602 360811 RL_lit_1_4 bz_lit_1_4 5).filter
    fun j => !(skipJ 360811 262209 ones_lit_1_4 98602 RL_lit_1_4 j))
def ones_lit_1_5 : List ℕ := [12, 18, 22, 23]
def RL_lit_1_5 : List (ℕ × ℕ) := [(405504, 3)]
def bz_lit_1_5 : List ℕ := [28672, 917504, 29360128, 4329472, 8658944, 17317888, 0, 30306304]
def EJ_1_5 := exN 30306304 12849152 ones_lit_1_5 17457152 RL_lit_1_5 0
  ((jobs0N ones_lit_1_5 17457152 30306304 RL_lit_1_5 bz_lit_1_5 5).filter
    fun j => !(skipJ 30306304 12849152 ones_lit_1_5 17457152 RL_lit_1_5 j))
def ones_lit_1_6 : List ℕ := [0, 18, 20, 23]
def RL_lit_1_6 : List (ℕ × ℕ) := [(294921, 3)]
def bz_lit_1_6 : List ℕ := [25, 819200, 26214400, 1081345, 8650760, 17301520, 0, 27033625]
def EJ_1_6 := exN 27033625 9699329 ones_lit_1_6 17334296 RL_lit_1_6 0
  ((jobs0N ones_lit_1_6 17334296 27033625 RL_lit_1_6 bz_lit_1_6 5).filter
    fun j => !(skipJ 27033625 9699329 ones_lit_1_6 17334296 RL_lit_1_6 j))
def ones_lit_2_0 : List ℕ := [12, 18, 21, 22, 23]
def RL_lit_2_0 : List (ℕ × ℕ) := [(30306304, 5)]
def bz_lit_2_0 : List ℕ := [30720, 983040, 31457280, 2164736, 4329472, 8658944, 17317888, 0, 32471040]
def EJ_2_0 := exN 32471040 14946304 ones_lit_2_0 17524736 RL_lit_2_0 0
  ((jobs0N ones_lit_2_0 17524736 32471040 RL_lit_2_0 bz_lit_2_0 6).filter
    fun j => !(skipJ 32471040 14946304 ones_lit_2_0 17524736 RL_lit_2_0 j))
def ones_lit_2_1 : List ℕ := [12, 18, 20, 22, 23]
def RL_lit_2_1 : List (ℕ × ℕ) := [(30306304, 5)]
def bz_lit_2_1 : List ℕ := [29696, 950272, 30408704, 1082368, 4329472, 8658944, 17317888, 0, 31388672]
def EJ_2_1 := exN 31388672 13897728 ones_lit_2_1 17490944 RL_lit_2_1 0
  ((jobs0N ones_lit_2_1 17490944 31388672 RL_lit_2_1 bz_lit_2_1 6).filter
    fun j => !(skipJ 31388672 13897728 ones_lit_2_1 17490944 RL_lit_2_1 j))
def ones_lit_2_2 : List ℕ := [6, 18, 21, 22, 23]
def RL_lit_2_2 : List (ℕ × ℕ) := [(28115776, 5)]
def bz_lit_2_2 : List ℕ := [960, 983040, 31457280, 2162752, 4325504, 8651008, 17302016, 0, 32441280]
def EJ_2_2 := exN 32441280 14942272 ones_lit_2_2 17499008 RL_lit_2_2 0
  ((jobs0N ones_lit_2_2 17499008 32441280 RL_lit_2_2 bz_lit_2_2 6).filter
    fun j => !(skipJ 32441280 14942272 ones_lit_2_2 17499008 RL_lit_2_2 j))
def ones_lit_2_3 : List ℕ := [6, 18, 20, 21, 23]
def RL_lit_2_3 : List (ℕ × ℕ) := [(28115776, 5)]
def bz_lit_2_3 : List ℕ := [864, 884736, 28311552, 1081376, 2162752, 8651008, 17302016, 0, 29197152]
def EJ_2_3 := exN 29197152 11796544 ones_lit_2_3 17400608 RL_lit_2_3 0
  ((jobs0N ones_lit_2_3 17400608 29197152 RL_lit_2_3 bz_lit_2_3 6).filter
    fun j => !(skipJ 29197152 11796544 ones_lit_2_3 17400608 RL_lit_2_3 j))
def ones_lit_2_4 : List ℕ := [6, 12, 20, 21, 22]
def RL_lit_2_4 : List (ℕ × ℕ) := [(23091904, 5)]
def bz_lit_2_4 : List ℕ := [736, 23552, 24117248, 1049632, 2099264, 4198528, 16794112, 0, 24141536]
def EJ_2_4 := exN 24141536 7344192 ones_lit_2_4 16797344 RL_lit_2_4 0
  ((jobs0N ones_lit_2_4 16797344 24141536 RL_lit_2_4 bz_lit_2_4 6).filter
    fun j => !(skipJ 24141536 7344192 ones_lit_2_4 16797344 RL_lit_2_4 j))
def ones_lit_2_5 : List ℕ := [0, 18, 20, 22, 23]
def RL_lit_2_5 : List (ℕ × ℕ) := [(27033625, 5)]
def bz_lit_2_5 : List ℕ := [29, 950272, 30408704, 1081345, 4325380, 8650760, 17301520, 0, 31359005]
def EJ_2_5 := exN 31359005 13893633 ones_lit_2_5 17465372 RL_lit_2_5 0
  ((jobs0N ones_lit_2_5 17465372 31359005 RL_lit_2_5 bz_lit_2_5 6).filter
    fun j => !(skipJ 31359005 13893633 ones_lit_2_5 17465372 RL_lit_2_5 j))
def ones_lit_2_6 : List ℕ := [0, 18, 20, 21, 23]
def RL_lit_2_6 : List (ℕ × ℕ) := [(27033625, 5)]
def bz_lit_2_6 : List ℕ := [27, 884736, 28311552, 1081345, 2162690, 8650760, 17301520, 0, 29196315]
def EJ_2_6 := exN 29196315 11796481 ones_lit_2_6 17399834 RL_lit_2_6 0
  ((jobs0N ones_lit_2_6 17399834 29196315 RL_lit_2_6 bz_lit_2_6 6).filter
    fun j => !(skipJ 29196315 11796481 ones_lit_2_6 17399834 RL_lit_2_6 j))
def ones_lit_2_7 : List ℕ := [0, 12, 20, 21, 22]
def RL_lit_2_7 : List (ℕ × ℕ) := [(22041621, 5)]
def bz_lit_2_7 : List ℕ := [23, 23552, 24117248, 1049601, 2099202, 4198404, 16793616, 0, 24140823]
def EJ_2_7 := exN 24140823 7344129 ones_lit_2_7 16796694 RL_lit_2_7 0
  ((jobs0N ones_lit_2_7 16796694 24140823 RL_lit_2_7 bz_lit_2_7 6).filter
    fun j => !(skipJ 24140823 7344129 ones_lit_2_7 16796694 RL_lit_2_7 j))
def ones_lit_2_8 : List ℕ := [0, 6, 12, 18]
def RL_lit_2_8 : List (ℕ × ℕ) := [(439309, 5), (360811, 5)]
def bz_lit_2_8 : List ℕ := [15, 480, 15360, 491520, 33825, 67650, 135300, 270600, 0, 507375]
def EJ_2_8 := exN 507375 266305 ones_lit_2_8 241070 RL_lit_2_8 0
  ((jobs0N ones_lit_2_8 241070 507375 RL_lit_2_8 bz_lit_2_8 7).filter
    fun j => !(skipJ 507375 266305 ones_lit_2_8 241070 RL_lit_2_8 j))
def ones_lit_3_0 : List ℕ := [0, 6, 18, 20, 21, 23]
def RL_lit_3_0 : List (ℕ × ℕ) := [(29197152, 6), (29196315, 6)]
def bz_lit_3_0 : List ℕ := [27, 864, 884736, 28311552, 1081377, 2162754, 8651016, 17302032, 0, 29197179]
def EJ_3_0 := exN 29197179 11796545 ones_lit_3_0 17400634 RL_lit_3_0 0
  ((jobs0N ones_lit_3_0 17400634 29197179 RL_lit_3_0 bz_lit_3_0 7).filter
    fun j => !(skipJ 29197179 11796545 ones_lit_3_0 17400634 RL_lit_3_0 j))
def ones_lit_3_1 : List ℕ := [6, 12, 18, 21, 22, 23]
def RL_lit_3_1 : List (ℕ × ℕ) := [(32471040, 6), (32441280, 6)]
def bz_lit_3_1 : List ℕ := [960, 30720, 983040, 31457280, 2164800, 4329600, 8659200, 17318400, 0, 32472000]
def EJ_3_1 := exN 32472000 14946368 ones_lit_3_1 17525632 RL_lit_3_1 0
  ((jobs0N ones_lit_3_1 17525632 32472000 RL_lit_3_1 bz_lit_3_1 7).filter
    fun j => !(skipJ 32472000 14946368 ones_lit_3_1 17525632 RL_lit_3_1 j))
def ones_lit_3_2 : List ℕ := [0, 12, 18, 20, 22, 23]
def RL_lit_3_2 : List (ℕ × ℕ) := [(31388672, 6), (31359005, 6)]
def bz_lit_3_2 : List ℕ := [29, 29696, 950272, 30408704, 1082369, 4329476, 8658952, 17317904, 0, 31388701]
def EJ_3_2 := exN 31388701 13897729 ones_lit_3_2 17490972 RL_lit_3_2 0
  ((jobs0N ones_lit_3_2 17490972 31388701 RL_lit_3_2 bz_lit_3_2 7).filter
    fun j => !(skipJ 31388701 13897729 ones_lit_3_2 17490972 RL_lit_3_2 j))
def ones_lit_3_3 : List ℕ := [0, 6, 12, 20, 21, 22]
def RL_lit_3_3 : List (ℕ × ℕ) := [(24141536, 6), (24140823, 6)]
def bz_lit_3_3 : List ℕ := [23, 736, 23552, 24117248, 1049633, 2099266, 4198532, 16794128, 0, 24141559]
def EJ_3_3 := exN 24141559 7344193 ones_lit_3_3 16797366 RL_lit_3_3 0
  ((jobs0N ones_lit_3_3 16797366 24141559 RL_lit_3_3 bz_lit_3_3 7).filter
    fun j => !(skipJ 24141559 7344193 ones_lit_3_3 16797366 RL_lit_3_3 j))
def mm_lit : ℕ := 33554431
def zers_lit_r : ℕ := 17559486
def ones_lit_r : List ℕ := [0, 6, 12, 18, 20, 21, 22, 23]
def RR_lit_r : List (ℕ × ℕ) := [(294921, 3), (6336, 3), (328000, 3), (405504, 3), (5125, 3), (28115776, 5), (23091904, 5), (439309, 5), (22041621, 5), (360811, 5), (30306304, 5), (27033625, 5), (32471040, 6), (31388672, 6), (32441280, 6), (29197152, 6), (24141536, 6), (31359005, 6), (29196315, 6), (24140823, 6), (507375, 7), (29197179, 7), (32472000, 7), (31388701, 7), (24141559, 7)]
def base_lit_r : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416, 0, 33554431]
def J0L : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_r zers_lit_r mm_lit RR_lit_r base_lit_r (10)).filter
    fun j => !(skipJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r j)
def J0L_g0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 1, [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 1, [31, 992, 31744, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [31, 992, 31744, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 1, [31, 992, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [31, 992, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g2 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 1, [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g3 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 1, [992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g4 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 0, [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_ex4 := exN mm_lit TT ones_lit_r zers_lit_r RR_lit_r 1 J0L_g4
def J0L_g5 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 1, [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 1, [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g6 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 1, [31, 992, 31744, 32505856, 1082401, 2164802, 4329604, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [31, 992, 31744, 32505856, 1082401, 2164802, 4329604, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 1, [31, 992, 1015808, 32505856, 1082401, 2164802, 4329604, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g7 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 2, [31, 992, 1015808, 32505856, 1082401, 2164802, 4329604, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 1, [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g8 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 1, [992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 1, [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g9 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 1, [31, 992, 31744, 1015808, 1082401, 2164802, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [31, 992, 31744, 1015808, 1082401, 2164802, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 1, [31, 992, 31744, 32505856, 1082401, 2164802, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [31, 992, 31744, 32505856, 1082401, 2164802, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g10 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 1, [31, 992, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [31, 992, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 1, [31, 31744, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [31, 31744, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g11 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 1, [992, 31744, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [992, 31744, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 1, [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g12 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 1, [31, 992, 31744, 1015808, 1082401, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [31, 992, 31744, 1015808, 1082401, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 1, [31, 992, 31744, 32505856, 1082401, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [31, 992, 31744, 32505856, 1082401, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 1, [31, 992, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g13 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 2, [31, 992, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 1, [31, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g14 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 2, [31, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 1, [992, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [992, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g15 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 1, [31, 992, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 1, [31, 992, 31744, 1015808, 2164802, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [31, 992, 31744, 1015808, 2164802, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 1, [31, 992, 31744, 32505856, 2164802, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g16 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 2, [31, 992, 31744, 32505856, 2164802, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 1, [31, 992, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [31, 992, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 1, [31, 31744, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [31, 31744, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g17 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 1, [992, 31744, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [992, 31744, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g18 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 1, [31, 992, 31744, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 1, [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g19 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 1, [31, 992, 31744, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 1, [31, 992, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 1, [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g20 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 1, [992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g21 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 0, [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_lit : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (J0L_g0 ++ (J0L_g1 ++ (J0L_g2 ++ (J0L_g3 ++ (J0L_g4 ++ (J0L_g5 ++ (J0L_g6 ++ (J0L_g7 ++ (J0L_g8 ++ (J0L_g9 ++ (J0L_g10 ++ (J0L_g11 ++ (J0L_g12 ++ (J0L_g13 ++ (J0L_g14 ++ (J0L_g15 ++ (J0L_g16 ++ (J0L_g17 ++ (J0L_g18 ++ (J0L_g19 ++ (J0L_g20 ++ J0L_g21)))))))))))))))))))))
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
theorem item_e_0_0 : EJ_0_0.all (sJ 294921 262145 ones_lit_0_0 32776 RL_lit_0_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_1 : EJ_0_1.all (sJ 6336 4160 ones_lit_0_1 2176 RL_lit_0_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_2 : EJ_0_2.all (sJ 328000 262208 ones_lit_0_2 65792 RL_lit_0_2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_3 : EJ_0_3.all (sJ 405504 266240 ones_lit_0_3 139264 RL_lit_0_3) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_4 : EJ_0_4.all (sJ 5125 4097 ones_lit_0_4 1028 RL_lit_0_4) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_0 : EJ_1_0.all (sJ 28115776 10747968 ones_lit_1_0 17367808 RL_lit_1_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_1 : EJ_1_1.all (sJ 23091904 6295616 ones_lit_1_1 16796288 RL_lit_1_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_2 : EJ_1_2.all (sJ 439309 266241 ones_lit_1_2 173068 RL_lit_1_2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_3 : EJ_1_3.all (sJ 22041621 5246977 ones_lit_1_3 16794644 RL_lit_1_3) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_4 : EJ_1_4.all (sJ 360811 262209 ones_lit_1_4 98602 RL_lit_1_4) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_5 : EJ_1_5.all (sJ 30306304 12849152 ones_lit_1_5 17457152 RL_lit_1_5) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_6 : EJ_1_6.all (sJ 27033625 9699329 ones_lit_1_6 17334296 RL_lit_1_6) = true := by decide +kernel

def TR_item_e_2_0 : List ℕ := [378842657866693440,347262650977499186,361690445299438128,173021965589039664,172983621353356813,349911626216624653,347262653719473310,1295452011543408,349987058514028606,95207241739096896,681751120012961854,349986667134470421,364320702797589360,165769715261164080,354472635633956369,678145750941584017,3645698525303061,679393828790721310,349911522300840213,357106807038998064,348087677678996113,123611940100693824,349911657897260592,93669122773555056,465617]
set_option maxHeartbeats 0 in
theorem item_e_2_0_chk : chkJobsTN 32471040 14946304 ones_lit_2_0 17524736 RL_lit_2_0 false EJ_2_0 (decR (unp9 TR_item_e_2_0)) = true := by decide +kernel
theorem item_e_2_0 : EJ_2_0.all (sJ 32471040 14946304 ones_lit_2_0 17524736 RL_lit_2_0) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_0_chk

def TR_item_e_2_1 : List ℕ := [378842657866693440,347262650977499186,361690445299438128,173021965589039664,172983621353356813,349911626216624653,347262653719473310,1295452011543408,349987058514028510,95207241739096896,681751120012961758,349986667134470420,364320694643862384,165769715260279344,354472635633956369,678145750941584017,3645698525303060,679393828790721310,349911522300840212,357106798885271088,348086894921206417,123611940100693824,349911657897260592,93669122773545840,465617]
set_option maxHeartbeats 0 in
theorem item_e_2_1_chk : chkJobsTN 31388672 13897728 ones_lit_2_1 17490944 RL_lit_2_1 false EJ_2_1 (decR (unp9 TR_item_e_2_1)) = true := by decide +kernel
theorem item_e_2_1 : EJ_2_1.all (sJ 31388672 13897728 ones_lit_2_1 17490944 RL_lit_2_1) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_1_chk

def TR_item_e_2_2 : List ℕ := [378842657865799488,346886927152625715,361314721560384048,173021965503220272,172983621353347592,349911585447989768,346886929980409918,1219524505048944,349987058514913438,59137770942692160,681751120012961950,349986667134470422,364320710946892656,158555819472210480,354096911894902288,678146533274700433,3645698525303062,679313987496126238,349911522300840214,357106815192725040,348088460346542737,115947175819566912,349911649233925680,50385756188261232,474928]
set_option maxHeartbeats 0 in
theorem item_e_2_2_chk : chkJobsTN 32441280 14942272 ones_lit_2_2 17499008 RL_lit_2_2 false EJ_2_2 (decR (unp9 TR_item_e_2_2)) = true := by decide +kernel
theorem item_e_2_2 : EJ_2_2.all (sJ 32441280 14942272 ones_lit_2_2 17499008 RL_lit_2_2) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_2_chk

def TR_item_e_2_3 : List ℕ := [378842657865799488,346886927152625714,361314721560384048,173021965503220272,172983621353356808,349911585447989768,346886929980409918,1219524505048944,349987058514028510,59137762788965184,681751120012961758,349986667134470420,364320694639438704,158555819470441008,354096911894902288,678145750516910737,3645698525303060,679313987496126238,349911522300840212,357106798885271088,348086894830963345,115947175819566912,349911649233925680,50385748034515824,465616]
set_option maxHeartbeats 0 in
theorem item_e_2_3_chk : chkJobsTN 29197152 11796544 ones_lit_2_3 17400608 RL_lit_2_3 false EJ_2_3 (decR (unp9 TR_item_e_2_3)) = true := by decide +kernel
theorem item_e_2_3 : EJ_2_3.all (sJ 29197152 11796544 ones_lit_2_3 17400608 RL_lit_2_3) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_3_chk

def TR_item_e_2_4 : List ℕ := [378842657861375808,346810999222351922,361238794054783536,165808069288708656,165769725563518471,349911577209328135,346811002474763326,843800761571184,349987058514028510,51472998507838272,681751120012961758,349986667134470420,364320694638498672,158555819470441008,354017070600353291,678145750426667665,3645698525303060,678938263757062366,349911522300840212,357106798885271088,348086894406290065,79877696869481280,349911608465290800,50385748034515824,465611]
set_option maxHeartbeats 0 in
theorem item_e_2_4_chk : chkJobsTN 24141536 7344192 ones_lit_2_4 16797344 RL_lit_2_4 false EJ_2_4 (decR (unp9 TR_item_e_2_4)) = true := by decide +kernel
theorem item_e_2_4 : EJ_2_4.all (sJ 24141536 7344192 ones_lit_2_4 16797344 RL_lit_2_4) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_4_chk

def TR_item_e_2_5 : List ℕ := [378842657864905536,346511203327752243,360938997821329968,173021965417400880,172983621353347587,349911544679354883,346511206241346526,1143596998554480,349987058514913438,165771816740542368,174860658138862200,681751128123569808,349913477134301490,347410590779107486,357201367550120497,174860267016123166,136914126094914098,349892919416166915,349987058427543600,682879082225690782,349876489600551190,349911914954641983,371790785068722334]
set_option maxHeartbeats 0 in
theorem item_e_2_5_chk : chkJobsTN 31359005 13893633 ones_lit_2_5 17465372 RL_lit_2_5 false EJ_2_5 (decR (unp9 TR_item_e_2_5)) = true := by decide +kernel
theorem item_e_2_5 : EJ_2_5.all (sJ 31359005 13893633 ones_lit_2_5 17465372 RL_lit_2_5) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_5_chk

def TR_item_e_2_6 : List ℕ := [378842657864905536,346511203327752243,360938997821329968,173021965417400880,172983621353347587,349911544679354883,346511206241346526,1143596998554480,349987058514913342,158557920950704032,174785513391051384,681751128123569808,349913477133416754,347410590779107390,357201367550120497,174785122268312350,136914126094914098,349892911262439939,349987058427543600,682879082225690686,349876489600551189,349911914954641983,371790785068722238]
set_option maxHeartbeats 0 in
theorem item_e_2_6_chk : chkJobsTN 29196315 11796481 ones_lit_2_6 17399834 RL_lit_2_6 false EJ_2_6 (decR (unp9 TR_item_e_2_6)) = true := by decide +kernel
theorem item_e_2_6 : EJ_2_6.all (sJ 29196315 11796481 ones_lit_2_6 17399834 RL_lit_2_6) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_6_chk

def TR_item_e_2_7 : List ℕ := [378842657860481856,346435275397478451,360863070315729456,165808069202889264,165769725563509250,349911536440693250,346435278735699934,767873255076720,349987058514913342,158557089270552000,174785513391051384,681751128123569808,349913477133416652,347034867040053310,357201358886785585,174785122268302558,93630751355884082,349892911258016258,349987058427543600,682503358486636606,349875698689034517,349911914529968698,371786871279773758]
set_option maxHeartbeats 0 in
theorem item_e_2_7_chk : chkJobsTN 24140823 7344129 ones_lit_2_7 16796694 RL_lit_2_7 false EJ_2_7 (decR (unp9 TR_item_e_2_7)) = true := by decide +kernel
theorem item_e_2_7 : EJ_2_7.all (sJ 24140823 7344129 ones_lit_2_7 16796694 RL_lit_2_7) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_7_chk

def TR_item_e_2_8 : List ℕ := [10859594281177920,18072394488156721,93668723136797186,678144172169253706,346455260175219756,353557216664764513,18111074880674401,3615664068154226,7328198854906078,349911910420794000,371598711374767201,18073490066537280,10858457420075570,50385348396873217,678144172165659461,346380114997426854,360847039961088194,10897170851280578,3612484110154609,14616448481001118,349911909990812400,371594748664350914]
set_option maxHeartbeats 0 in
theorem item_e_2_8_chk : chkJobsTN 507375 266305 ones_lit_2_8 241070 RL_lit_2_8 false EJ_2_8 (decR (unp9 TR_item_e_2_8)) = true := by decide +kernel
theorem item_e_2_8 : EJ_2_8.all (sJ 507375 266305 ones_lit_2_8 241070 RL_lit_2_8) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_8_chk

set_option maxHeartbeats 0 in
theorem item_e_3_0 : EJ_3_0.all (sJ 29197179 11796545 ones_lit_3_0 17400634 RL_lit_3_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_3_1 : EJ_3_1.all (sJ 32472000 14946368 ones_lit_3_1 17525632 RL_lit_3_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_3_2 : EJ_3_2.all (sJ 31388701 13897729 ones_lit_3_2 17490972 RL_lit_3_2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_3_3 : EJ_3_3.all (sJ 24141559 7344193 ones_lit_3_3 16797366 RL_lit_3_3) = true := by decide +kernel

def TR_item_r0_g0 : List ℕ := [46890396569567808,46890437386420230,389555925895840326,681835628649030,456425336789905,43967121833614228,51216625537538112,47190959301593094,360706604798804550,43814920872057414,65492562105995136,51063987684907014,65413503485185824,65456163274222080,43816832331830880,346271695059774144,488442092327424,719354966115029,353491493552907313,360699934500329478,360706963012079623,566717156047878,47116180918960757,353488329943552512,450929809746528,382341226407497328,12737034839780358,12700286077261923,36182196160303297,827423993668705,226241674739857,367909476580786322,7367330673672195,43360876169644325,488440988172385,117413924152848,367911433088640434,76343347021839,7293345747960432,7441295082808331,7292611871447043,12700265776971552,346268172050251779,14503727494702561,346269362578898789,7440121370787841,18410475529202789,32462543454787683,263006917263457,7328961314096593,7291409620041696,226254202642944,526878183186137232,28972997125079137,7346222797464675,7442473295029443,454794506413157,32838279340769328,360695580701589602,12702218341100547,21758318539416786,28972997125079137,43660272615662691,226229231826432,7328178560729235,346304570413548101,263789461868641,396765467041637717,7440708439157761,346272085838767301,11196591970862592,10971182190353376,265354976568000,346267821779960979,7440121370787841,382339216514589889,389553943984579874,25774660729728100,14694712245200041,75944153705761,7627192030200432,7556744085700705,360706979315100675,112717632678913,382337267862749232,389551163819848707,11046302478342148,527070010691161248,353486023377519467,82959900364828235,867296150774795,353482067839675489,7346198251367617,10820852264070338,112717207563554,451659865522516,367909476576362834,111815393322230785,375123376314791616,7293345708625921,7292611874055171,94664432406247008,375989877222022656,65752445765763078,44147539895459808,44115054895946019,7219016340171264,1017585213318241,7590426833728656,451675962423264,367909476577247666,43739347472759809,7454186169002784,678109776132833862,367909529447367959,43511165497322377,455659399586592,47124766755478609,491572831961094,11196576003124321,10820851925216546,43359347090161536,75964367282880,43771816582742163,47115806315120655,455573458925619,3912647432113776,47266095805913712,367914362312393142,21881983948849255,7328961739653795,43791475175636356,459511825034208,375127371471182928,10820852094182411,7346198252257344,25248643843747010,32462543624610916,83034970878394373,360695580660020832,7346190436051969,346267822758690914,10820852094182497,25323869791748160,367909476449859168,360695979939216385,36410761472901217,263790310307328,11046286169524369,981672036199584,47124783062978641,491572407287820,25398933339368545,375123787824080068,360697146046415332,75952138023939,1132463968911506,47196022171097712,455573282056704,82959850849278581,459487247874054,25633393342766160,7779830287785792,28931536738801440,43777319665435300,47040661991983110,831297197979699,3912647432067696,83034996188581488,678108985646875686,367909529447367959,367914197543758729,47418708689464326,353489920432570950,75928485888587,36221342263658640,346307701448245345,353489903573050469,360697545456952610,11046290413593700,115848239588521,36370848937817232,21830332294988833,7556744085700897,12702259109735425,21718426255912132,10820851927852129,21717660060366432,75964707021888,114283959976081,3907539456500883,263790310303248,342848167603441,396765467039868342,90483310699128678,44147539858300416,43742906560862305,7219016340171360,115848239588449,226257855722640,451675922596177,367909476577247666,109040125158669313,368399474930870976,382345176975878976,43736641399264235,174935407775574912,683631691573865479,490789644641586,94240572888739155,460857321856608,46890371900087476,375132027249285708,227024306021382,10971141423501458,21718006258448256,7440932665327584,360703848283932673,90248989971733062,86794965207614316,454036730499078,43361022511264368,46890372581277702,678107411552010828,367909529447367959,43587109480246153,459532417218336,43361022511623794,47190951572520966,835211655364660,25633401496548433,7779830287785792,43587110835279648,21867916856191776,47124783062932567,7368107313130368,39676850839277569,18410492176395361,32612857411590243,527484036692607073,346272119008395846,7293790083724326,83034995768672267,835210986928134,43513599382485076,172983246667683846,530446783589941944,54329701675430686,43777327861661472,47275863468362598,346271719180386912,678115691191177350,87055190853756210,43771820022190086,342901420776001,81039898831102,453241493017491,397067986747294419,455618202837030,43361022511623795,79841298971381766,382345176978418176,43736641399264235,174935407775575104,683631691573865479,47115818285193522,397068003180394272,104977604113072704,47266120755472896,3607046676610656,346277269660520497,79429172578504710,43511548640523273,112116355118383110,7666146588289728,43735449981081707,7294528655074176,367948606020166947,455964576408582,360706922247868464,7665636875480070,346271743512281478,455577264672774,7441735474529717,83185651667598439,44113135112608393,346272118496137728,906849370727437,346278794411888688,43359693629313030,530221389819245574,375125019126212161,25549308023594017,7516831299315433,360699901923852391,7665596106835974,346275657301229867,459491053621254,50578490104972369,367909525206771075,3682186665454368,942440898807412,346271702740107888,353486014285972038,43416076651333647,79468702186172449,455593657070603,21717672043005364,97613443247275113,32763160051739232,3682142117167684,1362594329986132,460286342333329,79485531138920884,43399222982176323,375127669002977286,28933084929759073,490793465816931,22469111535714194,488441375700864,83035036957556788,28936216024580064,367948606020167523,48777975664487435,346276782390398982,530296538300255329,375125761289659969,43547168530862113,7740755062659078,3832390887589153,491572667631219,353489895421996369,305284204072105,375127669002590356,526957241085015552,50579484813720679,47040738767612929,43517427983046432,3907576319496196,3982762260578352,55986408456837457,7740748951318177,45126432]
set_option maxHeartbeats 0 in
theorem item_r0_g0_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g0 (decR (unp9 TR_item_r0_g0)) = true := by decide +kernel
theorem item_r0_g0 : J0L_g0.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g0_chk

def TR_item_r0_g1 : List ℕ := [54104292444340896,302160820958215,7440952796621712,151105124918116,50649158244381936,21829549452264290,14765943158931842,19915372144438274,29082599396582692,187862041230530,302153127690960,396765850648117489,3757645079129092,3607009047890163,188645393507856,189427726642417,396767847929039282,187862043608259,14503760236118544,14730531396176066,36407630781481155,353482475610949729,360696371572012034,32688022547644418,3757257859815936,191775830584370,187862041193717,396767790854719926,34343122955461645,14580095048073218,14654824188060962,346270145336695296,14841091769564257,18109900788691970,360696388006379714,7455007698988036,153437050994881,151871537185008,346271303086285968,189427558551749,526804360298742,29010177865286160,14619567451373763,18485628515666308,29008229168800609,7627195979730432,21833463244751042,14767508674511042,19916905045109767,18034759858950244,14580445827769829,14580450157681152,302181708225024,7291201493828023,14580445828248578,346272868597451044,360696371404750853,32687998086518786,367947827417996448,346304570753286818,382338474526328933,389552345854986530,105127539473682628,685508888858112,83034995425441877,353489581498255207,14581212916875945,14580046125711365,14654824188079299,21793562765079649,190993113022850,339717052376592,353482875063945649,3757257774895201,416427316227122,302153127690484,353482475912626417,346277269661432836,36486000200965163,382343611977252871,51361435640093675,346272567544775239,29007438811104295,32462641469344034,382338050617451621,18185045450213570,340500234871872,54254916244538067,15403108386843655,47040663110694914,36446874097453058,389854143996549314,51216686430355108,68607216082510857,375131252560297639,151080578795527,302169224595701,7627192118673936,14770639705669826,346274458576432135,360733988704288423,93630413488030375,51329733444467906,51060856608198528,14917798487079744,43435247160743616,29385555198405312,397331768439415876,527329894600867687,533507151200935,375128137921527696,32462547533402121,21795130406657184,302535887496674,39676435380044020,21830332804595906,18185065831876802,29082605429597668,36257340989634432,396767790852950212,21830332210053986,18485628515684546,14617219179774148,346267817701590528,18109904691741893,389552345856755907,982438486539650,54261960433911697,566717240918025,25474102212151490,7555178656825730,190210314585600,18185045449338101,1283536007355456,54410700718735056,531533740543488,533449439493845,68532059692027102,678108202718331751,14917798299361558,50876925467383488,54556672980474244,360700342819652263,79880449848316615,375689298312138240,353485664065064448,191853543638697,47040645089749150,29383267803236354,36484341131575876,68607228736051394,346268596051169287,14505301250491682,39676850840162308,18109961767766209,32612857411553475,526954892511707810,346268987425189058,14506084006770146,14655190873531401,14581652409944068,29063034952524576,29082599439040707,187862041175138,302153131229713,396765850651656433,3757645079165956,3907572071418099,188645393507856,189427726642417,396767847929039286,68841623329613671,346272518418144768,43818059462409899,14433694887808608,416427316660610,151863250793904,151879689142513,367914181281251570,51179452102978564,531900269858496,65077022948392659,68607175568716809,47040663110694919,36446874097453058,50649533232187398,54404855089699204,65608809203138455,533653915719360,51179443949289364,566717410796551,11046294492254402,7329744412508546,191775830164992,18185045449338293,51063205178811456,65608809209356135,533074579085184,682173420421012,54104276096208094,375128134396674729,29325425199073159,683630908900116484,454032899131596,360700342822352402,51024866688963271,375689298313907712,353489577854012928,191853543638889,47040645089749150,29533557298857986,36484341131575876,54404855094122690,375125728665913536,14578908679065605,14580450157681632,527615951657664,456943822995891,36751652369584852,346275665961026405,678111761094728359,383053483769186508,174860263243146242,683630908900116486,490006890427596,50840151401613554,527145946951597063,50649558498018153,65488648317949536,15403108558464011,533119207800482,531883923002068,155393734240414,452450491257746,29161682692670066,54636159424232886,54254916244538025,15403108386843655,346307762810060450,65606905296369511,51211928607709152,14917798487079744,360699503449167552,14807836799797254,531529744159394,346304570881195735,65808856806198240,65639720481938400,84844323620098560,50877332056424461,43435661905829376,346272868601040384,367947827418042240,18335335539539209,14806695448102279,3907559672764610,68832646669338674,346272538454724192,3757298543581056,36597131317914674,346272534638812032,14936192768987143,14582794442655942,50836991656817668,55990289632195591,353518466678977543,68607264826658688,68832980381634240,54404850414413545,47266104048109056,65231153616213504,68532059692486658,36224481873222528,14882223248806082,367914572316868996,36598680526030855,346275665539891401,457958152949767,43438956220220305,14882223248806082,68682707189010630,460074685174368,346272518452544404,375160936719532039,3757645083534343,375124220146803603,191776430887586,86720985888977809,360735493238508098,1017585727382208,533653915632529,3682150355829460,1510535638057876,533074578113425,50654627394749140,531513263306402,527030820439327440,14731542542407878,360697953318493056,14955969798803136,51025273274779111,65338362638175744,48770939000742923,18335335116617282,3757270347012300,456943823880914,346274083968123604,50705100881510411,65231141128391524,14936200920059913,14582811257976006,50836991656836100,375129705482173447,82959862821092546,381220117894752,54104276098022644,43438960080373632,29007487443290306,51026822525293728,367947827418042528,18335335542193417,39676850844171655,353482891373237760,14881889117620873,3757685849082054,448461241778]
set_option maxHeartbeats 0 in
theorem item_r0_g1_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g1 (decR (unp9 TR_item_r0_g1)) = true := by decide +kernel
theorem item_r0_g1 : J0L_g1.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g1_chk

def tc_r0_g2_0 : List ℕ := [46890372108386880,36296495021454343,21719979882400105,346268571839908105,14805097397609954,14655182719804419,14581603487582214,18109905201299232,21943840118566153,346268604368139458,14579658821910534,14580828883510275,367947044745150624,346304570838220994,353482858752952421,360696762699172130,32988573421553860,25248651998365538,14579654834059776,14729960782144898,14503760745726245,346268962962229345,389552345854986530,18034768267508932,367947044660206176,21833463240327362,14770639709208770,353483690433527811,14805111497951247,526692684916284576,7290646995290402,346271702740107554,21905476916332032,25699520230843394,190210441937092,7292571103872241,396765874898343938,451659824842946,14580038012240496,18410483682920739,3607000894199905,18109900787337744,360696387879001056,7366346110310402,346272085840546177,18109900700665344,18485624441461344,265355487061056,346269354596582739,14579002873331714,382338433757694338,389552329547532578,18560781841886404,151080641616480,14581236739313910,346304570838221381,188644798974145,396767032557226325,46890371771306592,151863632073216,151879689142513,396766633409446134,43739331166190595,456160893626976,43814492212599413,50987277420576783,36521929513954176,19916505850447874,14808220105937091,18335338850184388,25323796490895365,367914181150333536,18034764022056962,152270894633568,10820884669268596,14619567451373858,54630260366395587,455618032967305,46970555313181300,47266095811226112,456405419557494,456739175652048,14729960719319764,7326613170925440,14730376389534818,21793974530466818,565934181876386,367914225824622289,678107778506883751,15142449613393173,353485598995994208,54179420590983366,54404855088805155,46970563466484343,54104267946945216,7365767115165702,21795140728848577,346270932425304576,18410483682920641,367911449401411874,54179420763930630,51063205012005937,346272526309948224,346307754656324166,11121512538737670,79433467726252233,29007487179639366,22206056373781060,43587516914325795,7738347585867360,531101208085159,68607171236784190,14879499795588098,353486772544573826,50764215657811974,527070011292260359,456014130021031,375128113545281136,229364511501318,14729960782172407,18335343101331559,14582386244058624,14580449817951840,180649946944899074,375124962132182305,14657159996393585,227448216696002,43435254428172529,153441080990400,46890339156394225,21796282033897344,14580450157681248,50799822724270086,353970117835614720,346286624448448527,14579647231427239,227036705614951,39676435298648692,21833463241212098,18485628600600770,51060857588205124,54104279923150854,531542098575985,531101166124757,66745740421703326,530296502416146723,21873000456300190,382640203366917126,456400790673986,54179420763986548,50347030595273329,43814475904702657,79357941659921280,21874187157212259,22097342185231305,54179412351483073,50650723842255456,353486764391298055,454032643488576,174785118407737398,353482536763026729,453241816906633,14919364024566481,360699535177814402,50990461445266086,491572492240902,14655386902312131,375124570583648356,25323796490503680,47040628609571424,190210739249856,375124962132182355,14654147621142530,382338441912305763,360696762699172130,18560781502138564,153445222439520,14578872159375602,346307701871149253,188644883908801,396767065171249493,47190918147641952,227008379884416,452458680385777,396765850648117490,375127332747623427,1165579348142982,51028371694541424,54254557441681920,14654807652814854,36858499102015684,188644798964833,189427556773109,367911449401412022,54254561010213895,51063205012005894,174785118063196992,683630126144971785,54179416255813734,21872633704082016,390043510573722869,54404855091915456,111895625575029367,7738947399707328,47459811547063966,678113306565732864,346272522656855142,54329697852926981,413296602269280,65455413130856496,36488254792301376,413296627046885,21869486368505908,36524306155889667,39676850842779654,353519249091259685,414862142626274,375162563041754838,153437090826247,375127693461080211,353482475992252513,151871576601602,367913414745981174,534317573304548935,357162995091318430,393457952751224881,50577878364862518,488441419550592,50347079388905473,11271724572524545,451700253315073,10821267679454352,3682117190624450,455581432166449,455173659132528,360732361956931636,36561051270696965,227798995913189,7218983721231409,75984412299271,360732361993224340,21867912615186433,46965866916160801,79357941659921280,15144798650213570,79433467726261538,50346989273696838,50347017809971393,50347372417477921,678146908163466241,3607001233947750,15123059709060766,353482536763026722,14508399325510537,21722295118390274,54520646120866371,455581432166406,678146908245295728,7740745121277030,3682117191527521,360695963633919217,3912647432509446,375131199655674480,7738947651825506,50346997426575947,353486764390837537,50346997685766342,563586164196001,43588699290482737,158555467355264064,157733851033464,7738343600051089,46965528619702563,18413643338869632,389555477438202438,566717240536134,47190926259791042,151863632073600,151879689142513,367914181281251574,375127340900428803,489284771581831,43815258672224976,50987277421079040,174785118063196992,683630126144971785,46965520465984614,21872633704082016,390041945058143477,54630289335347904,46971346225158871,451708151823242,43849716314025076,7749351125346816,568282241203008,3757249621186707,526727893091549332,43396091991687265,360732361956931596,7665555274536961,10821267679887366,3682109036906785,10820892697371793,7365759082173312,75956129031170,50347389273440887,36074566880188609,50347372418813958,36560268554011105,151871492994534,47416393372492849,79357941659921280,14585138465836226,14883446395392969,50649134286569570,22206056287961668,375127286364832035,3682145642011015,346310050191419038,14585323451646630,50404521886373472,29383178308171777,375127677156713478,396769805123448103,531892077203623,43434503898726099,488445283160070,534511644368045099,43360134444131998,46965528619706880,43510399220256962,3682153880676864,50840118955681438,346271747458710535,353488136078426790,43363988727496905,46965528619706976,21872633704082304,390043510573722869,54630289335347904,382374053312256055,48774820172120080,1132275456046086,108716508146239536,46890375972973056,346272126611876352,375160153997574727,19953282979390471,22169690115397830,14580502994996137]
def tc_r0_g2_1 : List ℕ := [14586708060435458,353519249005891587,46965520720789155,47191293009465024,367947044575317504,18335400514541833,375127669003475239,22319635241636352,65153648192145602,14620350252534818,389555909330047584,455997187397478,46890384127100976,346286628179947104,46890461906496384,54104271423082368,43491196937991175,526769399424642723,21868704202245321,14729960725544928,18110283757715328,566717191815750,43514310839796337,455581852913674,530221731978019440,382338849767703753,14729960727300963,18110283757715520,493137961353798,375127332747595826,346272085851586566,375161719477321735,3682500334838791,43474367814919059,65157558308564642,389551962807651170,353519253250403524,54254948226029858,360706930397171719,180578332846216326,21869600603857927,51060856693064367,565934437569216,452442749645425,188648789124766,151993796401396,50405329109256241,180611188282948897,47190958958887203,43439160358688256,46890372068167690,70448205489302016,152052567442274,174785122308999601,14585146619480355,19951717463387426,14880649584826567,346307701869380166,158555491442873856,15106083821153592,25699520401173707,455585503306755,527105965192446578,488441501319751,488441412847248,43474367899853714,65082413560753826,375124171226214242,353519253505207492,54254931918575906,683822301164485639,353485769806006374,367910267276584130,360700692796062727,43491213245399046,43514309011139138,3607371894472710,174785118658650000,65078503359400130,14621133010324323,396769805119885920,756166577656416,455590091151604,70448205149945908,15256022967503714,396766633409446083,455589708010080,43052279629878]
def TR_item_r0_g2 : List ℕ := [tc_r0_g2_0,tc_r0_g2_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_g2_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g2 (decR (unp9 TR_item_r0_g2)) = true := by decide +kernel
theorem item_r0_g2 : J0L_g2.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g2_chk

def tc_r0_g3_0 : List ℕ := [68607253403763552,14503727247446025,36298085164065961,21719971791484416,7365759042539713,346268172050251781,353485215188001893,11346869404836964,7518413119694377,346267821864241345,14503731316310017,7291788352054277,367946261987342496,346304570413547617,353488338059240549,360699110977840418,32988557114090596,36223696592584705,36145431002774112,36370849341238657,7440121200495554,346268172050251781,389554694127461477,39751584077399140,367946261902407168,112717249118305,417993085265428,396765450732414390,7364982398552082,526842999126997152,21717631271089253,346267788951159265,21755187334891008,11271720412505097,112717590626788,21720354532476051,396765067592669185,75936088433761,14504110510178448,10896065977992481,3907539116762209,68607228390516240,360698735981615712,7293549808392197,346268172053357955,68607162990872064,40127303572314720,115066160424000,21721341255746067,7291552056763393,346268172053357953,353484815734591489,11346865162131461,77501664180384,36147762967745046,346307701444706405,714658628183137,396765467039868241,10820851968545280,677094108959616,376531171246993,396765059740140054,140678404109319169,460857574872672,87252852995759284,65865938002043922,14879451063108480,41558217680259077,7368906379235425,10820855915394148,39751579831910405,367915738512213984,10820884709541889,76343388148320,10820884584333456,14845002292888033,90699723008124003,1362594583134720,47275863468356785,90474326313878112,608277248705334,909181331878801,36370848941310868,21717639423171552,346270920196036613,7590793666940929,716223507628897,367915807562711952,174709973276394345,379739492058054,73082780333909616,36454620499646976,375198569730201988,65869928645871457,353485664407848969,7292955137016969,7517618552485153,376930491973637,382343921215054992,115066160409797,353490678981329811,68757518437319529,45103270293992457,530221349258920421,346271727418095797,15145581245644806,79390430479623843,43663024922397893,86643501282565802,488441373954533,375127375548884688,3607009047927172,65602225566711509,383054266529699424,68982952646334048,375128139970622359,686095362704553,7289142799059122,526919333894277217,14505341765428325,7326613038957025,417209987778048,90323995109059729,346270938289288896,148260595925143393,7364976282814563,346268172053362848,902560586452993,367909500783624722,7329744070115425,714658287601152,39826814271188117,347206308282644160,90324134411166729,375129703437272940,77550183134217,375123755212711347,382337268240089185,75944069231625,346274075479966227,68607318654927369,353486805964555113,61851596268488841,678107419158200928,7928162280956180,387859615916212225,65076943322088297,29235273686636641,65865154904115076,683425531524108,151341534746358675,80232674338392,346271702706098064,22509766531104774,346307734276421186,7405672383490080,7296159719615041,488441371273058,51177520007231088,3607009047931776,36788051113316981,382343595872846985,610649728455657,68992711895763122,90474350811219081,7646793888900192,112717547302273,382337267862749232,360695580660495365,11046351400667148,7646773078181664,7455001628344420,112717547301985,902528355926160,367909476577247762,7515304509127681,7440121033311936,3907539116762597,68682340438484112,118196512096224,346267793155866679,36145451300769793,86644263308318688,75964367292096,347206308327751831,112200925576907625,65865154734309984,360701125965407241,7292955137016969,21718483671758209,11121434906637411,39826724579329536,115066160424000,360702226497799059,68757518437319817,45103270293992457,7702337712734218,46890405238003200,346272085843209506,39977797344998886,360737160843867265,90707187583338348,387904331927717577,353486826179003093,191776259229705,3832402607686903,526804603013432212,18185420351324162,191776259234688,7289831875627255,14580038012244480,18410483682957513,346304570371974242,353485607322502656,903400506160130,68682373694816498,36145447231868979,346270920154841188,7627191989096449,14654440736861185,28972997300256865,68757546176888841,349911522730175337,393648892992428736,47459811547547616,43546381611259488,264576210269190,36447579839425878,3607339274708451,21905477341922640,151341534746735619,46890330877081176,36486693417664513,451663899959808,21868707937601424,7290623295406132,534279948276003851,75943990970449,11196604115629589,32462963244270145,68832650572812294,353486447201456640,382345890339244041,382338450105832416,36446785321697474,382343546151134214,25248664227184608,22358693803921920,68915210718127203,45103270293992460,530221349258920033,46890371642618933,14656006252058112,3607372233815526,7291038210499691,14503793243422662,488441371277280,382340423779366512,346272868604104711,68982927757798368,65150573897374565,22359476564366304,353490311342583081,382343961993873411,911228719698921,90634399265655986,21720746716693353,3907539116799076,717788978980368,417992745544949,367909883887592886,65658608087482377,87281407981574016,68607253368824852,11196641870807817,349874019721737024,387859615916212233,43514304806781801,29235273686641152,911138691621991,65608511750905013,387904307216242848,360702279245759093,43508886527859603,68982907453075302,360697537308557088,25398953298215808,25248664142245225,25399316185842246,22021333138866240,21904698064158725,382339224673644387,3606988922828067,528435147718704,396766641477353809,116635168475148,46890363832788958,36486693417664513,68532063002745223,7294544475485193,828174983675956,65790613356033173,50877340205304009,7777481950495300,29422300355592289,54480333547487241,353486446483553287,353488370680350729,68757465055910880,677909440973954,68607587710108567,87286181941823337,683763398530560,346271891930284181,346272132849205350,683738935050246,7743081254317301,382345176930587521,15111233048402018,488441412846145,36145463875090032,563586160657249,50840118956160048,683356137274375,353490364341385109,4067649787245417,397483623622297778,68832988570682208,44242330576928256,353495085433828224,527328268827628224,491572699694796,68607224397749425,68832988533089288,65057764057551360,526696594796492933,36233907093264486,379645769332608,79067204554900,3606989130695669,360702266467599504,346274466769502793,12739387104617484,7898099612516844,379645771982473,7293778448486548,79087499560133,346304574363055638,3982749179397985,51230817009092497]
def tc_r0_g3_1 : List ℕ := [3757636929471360,1390961399170228,717010297390994,714659569322160,61618751088722644,82198487619168,36521185320972436,14543639820325445,7741115777000549,346274474884337761,58617208502747233,530446852681744992,87325254346614625,7289864574628709,7289872648681344,36370849068712803,3607339274713152,382343921224861200,389560173438288480,68532112265250828,46965594104350921,360701129099662944,3757314851035008,375126568394075184,43363811348592769,7369305830479969,376515164657763,346275257638598070,911138688078336,1394092396283958,66804537077674898,129940149602465280,683747089698823,367918469762568242,346308485099229321,36462468544906752,490010453397989,346304571051937780,540893872237921,65009614347141748,7721987898396673,346270954526816262,9033791389433956,7289872348741729,7593965473360994,51211149710376961,530597141837572704,87325254346614625,174709973655122789,43663807595160673,7405672215389281,346267793410274689,353485664099504640,360704284592403465,346274466734610444,353486797008461676,360701451097924628,36972422675481769,43663061280310377,43360925007532033,36411544528856737,3607339282283521,360736276684613136,86984579876291433,36449161322805317,47416413583881716,90248895289972608,11121431850505920,451706368214985,39977014418401246,14503727834486884,40202448660329481,65037783307567109,68607586907218951,12739387104672777,7894211011131264,36596323954271881,7441327704351846,4132969712031749,65602192442572848,911529643185120,43052451268662]
def TR_item_r0_g3 : List ℕ := [tc_r0_g3_0,tc_r0_g3_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_g3_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g3 (decR (unp9 TR_item_r0_g3)) = true := by decide +kernel
theorem item_r0_g3 : J0L_g3.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g3_chk

def tc_r0_ex4_p0_0 : List ℕ := [7289864493254261,43416099158567998,36221348315271650,7292962911172609,12700253549906497,29083382154372195,7289864153450689,678107126208725286,21885891493368502,109183753139530560,65165352463982400,21838159660750656,165769322260543491,227978036389255,14657147939865949,21719213095855393,36145431171698857,7366574414205029,7382172409878627,22032267200047200,116397648935608128,7454186145275712,72663405706902336,226258213091334,28940887451881630,172983235032004609,12700262547654056,7442477882422466,136913739531171843,21720160790341739,14879483764614241,678111487860778085,7365009404658164,678106997023114083,507227133553926,7593590224108510,678106997023114083,93630380574101766,21719205954257000,50346989274590377,28935432697033829,19237063697676297,468904027356463395,678108594898796644,7289847906150167,153429191027906,44416008954197662,678108561101189952,7520141451471462,8640080740343616,7516048537993057,48693805161615462,7595082530583360,76106717807809,51923455309505182,174935407574661123,507227135486784,7593590224108510,50346989291354121,7382172409851096,172983217960368960,7440962815328547,519401477097455881,14503727665013761,73715432258486117,36145415034528769,108732884652518596,21943840118554465,7981764875864163,21792800477394528,81004472723690304,678108579016015971,136913928237416658,678107069132636451,16154555776027701,678107021667416065,21952637731630391,15403109068569408,23443595890778977,94101993179233,14729976983421096,21795907303720035,87057173071969,136913738750899345,15647311909481579,78284122896385,8055344107351198,75936020511626,172983218040688798,151341538484284707,14541291607818360,169254894708001,158555426290248766,28932303443263704,165769330244401153,152660277587138,7590801820328926,108732884655154273,77510707034113,30151030994751646,136913755248506887,12700368036495480,21943850135519329,519401477097455811,14506075598644225,158555436246153217,76865014361377,678125185951364350,169254894708018,18560761119583294,11422026470144832,7738344615960384,169263048441699,526991706714656926,28949619922707651,12701819062850017,50346989274590308,11196575750071781,28947932273783908,136913738976460898,678107095037706538,136913928237418086,43659923106889827,7595082535007040,76742982678531,58686482612360254,678107020742866947,14804315977412076,678107011549796160,28932480788613222,130152081275790721,77501430641762,226225495731358,43659922597281960,172983266634986304,12702007954833699,41479909032914020,158555434613853889,678108201908825185,174935407646352598,174935407664019457,36593926756051776,94101993216481,94126454369448,7825213317051646,165769322080748643,519402877842493553,678118116670101985,30138506870105574,528493834469474,23460017410209022,12624325873560745,382337268202109760,28933867282249730,158555439624103108,94126454369569,1282923710772478,36147126721538302,5410432053098502,678107003650717342,21868083582879942,23443595907784512,94126454367073,14560118585554174,14732293638961154,526693605945928803,7364976284750209,14804306823020738,7345399187929920,678110942428084230,174108815250564310,12624326397278209,50347064352375361,21727064874839525,678110918052722689,174108815250564310,79074930705508,14804339437928616,29008416447936480,14503751934649634,14804339437928549,7290020596875459,678107011549796160,8351226551717397,149764405709832292,7306244902462563,79074930069794,7294503536538792,678107019705311040,76897629262102,18861340110069982,78284103653184,21809963988838558,15403109071223616,678107794456028450,136913755313122578,1143592828609637,8865514815501982,7376888622228769,678107019708803904,526693605945930358,8865514811925812,75984411838657,50346997681353982,9033791348745317,165769322165063424,678107005261775064,174709973655070386,7593590224723969,678107794814337123,165769322165028981,12703394428158168,21943644596342981,7292995223519329,7306244904250469,16154555776032768,73565142680282113,28987878504904707,7590426919511137,507227176009923,165769362682474462,78472570798178,7303896630956830,36147771121471657,109183753142913313,7327396537251846,678107118564606242,21885891493359669,1822243828902720,678111487860798238,678108561139925972,21800766412956789,93630364116203526,227978036389272,7591780355136766,7292966642138880,14730531397060801,7289864192360549,76106717734177,93630364182726718,529284830920815,9032225830532350,7306244902462633,79075186633922,77501260772520,29023859778676894,172983217715951619,172983332868784227,18861340125837336,678107011634730816,21944019242209558,526842370694593248,14654187793041889,12700277839466785,7291397137314916,489223767195939,93630364015502302,529284830920816,23460017410209022,12624325873569961,158555434613843429,77501430614305,228583533773057,7458099913877758,1822243841233728,678111300325077790,75974389542164,29023859778463966,172983219673872387,19914158337492387,14578890330931301,7292970976232548,43359385393889571,79458082845504,158555426290340638,28932480788604112,136913756436707329,683667789643579498,165769321910245654,7458099913700546,151341571099210947,7365367639572600,678107967316623459,174709973655069813,7440157722157057,8865514917402432,14663385367842914,21718210184100672,109784911609332004,8865514811967072,77510707034113,30151030994751646,136913755248506887,12624325874206008,7440121373898336,8865514952589412,165769335498876194,94126454369666,75941860472062,21719196868914238,151341575175162241,678106995644694648,21944019242209558,23443595887389504,16154555349581665,43660696696169858,353537252369298240,16248469891958881,136913755228378944,172983235958341730,151341571284940824,7293353922920568,8865514917402432,169263048434978,174935407646363806,353936573163878401,678113249151670854,21793739937058006,227090261312355,158555426042559454,14579060115308664,79066862798019,21944631112438846,28987882815384673,7289839776319777,14654882896478309,678107110410879077,7293011232836564,51923455313928000,7454186145275712,73715432176382784,451692444137474,30669216653345950,172983218314917889,1173354015274093,76724618251486,158555426292082942,14579060115308664,21718406128813348,117073951661288545,7297022866517185,50346998633281537,28936394577552869,226226619168771,30677050514665246,14508602997876001,21867913225156609,50346991244851201,151341530330576088,678107812310876280]
def tc_r0_ex4_p0_1 : List ℕ := [174709973230396902,50346997783934977,58686482783020517,21773998512027650,14515639664256097,7606041137713442,36593926851621696,231100913820773,59513075348827294,226227210172417,165769322080748704,158555426120405191,7441091831070840,9033791344358596,36593926842774336,678107045690671201,136913928237417239,678107184473899107,7593590224079348,165769332036876291,94126454351239,83035058535016702,151350191454487115,165769387140068856,21868705493859362,73715432431039682,73715432173544454,36145415034528781,21793551488169985,93931742155915108,7289831538538080,93630364182595685,529284830921304,16246121618693374,78290133820515,14505309403768030,10896095298926593,158555426460116065,9036139617709259,1822243838680896,16249252654183198,172983217975317312,678118053646762104,678112279286372556,9036139892816660,678110991460173025,22021522368925463,158564054714352483,7291413618149592,7516040904667968,678107011655052096,36182979933743540,21879824949716065,169263048434881,165827287010241694,43602927304531800,165771066558477120,23443662813070008,977672890738942,79896854050017361,678675550889950,43828353382535326,678562723094649222,75952227836182,77509334967262,7590801830945758,8433416119624801,174860262728690882,678111717628459010,527084202082970903,678274481475237894,353491094272935190,678938463141157931,678113257304468756,43511354812173526,172988755776701092,51042265470130872,678110958465002304,529341907065524,43978659182127070,530783341000710,304534151360158,79066695898174,29008237406655550,14506858356019369,7981764876758306,36593926851621696,469760502408293,95582554298018974,226227210172417,93630364267300000,79066776342744,36222125128586302,151341531530213377,75968867008714,995651602147582,77647772346622,15195660665022430,678110909374430016,7533366796636438,95582553806167872,93630478593641479,158555481162504770,21886103322353475,174785207859394569,75960716839106,78292092766270,158555426120591134,678108577150135600,7300952962903316,678107028202076162,28944222155460886,534283911423866886,174860460366522526,16154573437993540,678348842858571934,21867914584111415,174785207773575177,678110909034673443,109935201051040230,43359351782961990,678110990996634432,29310562906528727,174860311751866374,51716790858655398,8433416119624800,151341546894585026,678107893848146040,174860262726055398,678111717628459010,469809424772375,158555473008777952,29400569948814146,678934549352236129,36374779205842197,44114704873095749,9033791866518336,174935464738338823,531690265313863,50347030556373790,43675520089624133,158555466892765150,678111718223002178,51178467532078389,43375723856068706,68907783008381086,681969400704198,165769323883149313,36146211722072263,21945415749285889,28987882900319329,7365775432983841,14729944832999525,37645953227062080,7292971914246145,95582553794620224,7454186145275712,73715432176382784,226258362630626,8057692387861150,81602329716002,12700278178405630,7601403446231138,382337267862371136,29009020608460801,7601377291690851,7440121034210112,7516180861747297,117073952359381824,7833823658044609,12700253397887808,14503915367497827,151341530415501603,50346989272840613,7516099324477537,59513074856976192,65165352463982400,173657946866521920,9036139617709249,8189212257902400,21773998163441665,29019366903260257,678107029553086756,7595082530409908,158555493308971009,59513075347802224,226227210172417,50346989443335329,50346989443556472,7516099324477537,678107028364001476,36223853292169638,678107184728703073,136913928237417239,678107184473899107,7595082530408948,50346999398578185,174935407475607672,69058072861194241,51180626825774310,172990280693514985,43527578867306904,304590796777630,76718422547710,93630364351683838,21795122253828408,21944655488591041,109784911129998144,7595082530408545,117073951838410560,21717639507944737,7515852850473792,7289849465247552,7590510321795170,678107802651448128,94101993170406,79074930126814,7981764875184094,229404938646721,8057692381669438,37197447284312163,174710022512818182,533107407992838,29175143865138142,174860311838570502,151341530332364164,151341530586219183,50346989624927343,9032225828760773,7516963619536993,117073951764977472,7455581007455521,158562554173784929,454904667574680,544970485437502,29175143865138142,174860311666931718,678113265544990567,43739137328957492,7444883242515264,21792035405445121,75937714550785,678108585475632286,7300952962903316,678107028364001762,21729535454105877,43813456513652929,678113257306418023,678111881105654902,43587282487625014,30677044739217216,7894936428282436,44427750325466785,36596283866212318,174710022512818182,14661910056434496,158562472806384482,151341555141246840,93630364351562314,7515853102485720,678108577320907873,36231680870066132,22485483960252000,528377914791744,9032225828855038,7515852903383329,7440903797446464,7516237088489573,174709973272854723,7292971501959169,95582553794620224,7454186145275712,73715432193192768,158555442470289890,21792851180716248,172983219673872385,158555467241801389,46965518361115211,43375723856077929,29157744317130910,14433394971967585,7601484983500900,678106995242153568,158555426292911734,21792891949351128,136913740724680711,151341595561019064,29158569557932907,678565862279535087,8865515236601108,50731348084079430,52319514962064192,678111742685067273,678113265548492082,528559064369204,43753224938740702,457962325751814,678106995756200158,678106995241321078,678108585391443574,36231680870067476,16248469891954272,528377914791744,45101704778148094,65001585436136544,52317949605755712,165774020237918787,454032397504920,158555467234133617,678111693760051791,681979760999734,23067872663300350,37645953651736231,7895294620922694,678783477098824898,50740691900232981,378121449924862]
def TR_item_r0_ex4_p0 : List ℕ := [tc_r0_ex4_p0_0,tc_r0_ex4_p0_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_ex4_p0_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true ((J0L_ex4.drop 0).take 33) (decR (unp9 TR_item_r0_ex4_p0)) = true := by decide +kernel
theorem item_r0_ex4_p0 : ((J0L_ex4.drop 0).take 33).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (fun _ hj => (exN_len 1 J0L_g4 (all_len_of_decide (by decide))) _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) item_r0_ex4_p0_chk

def tc_r0_ex4_p1_0 : List ℕ := [172988698785546912,227057646404280,172983217622264062,19914990951923832,29851234761323618,21719977505105379,36148594392179825,266920495654082,8057692387861150,231100913866947,136913739005879518,678107004922036321,7447328669574644,50347005923588928,14654100138689400,93630380848330758,440048458978431096,173657946846899043,7738343595666721,526842966787209217,7366558106751361,23460017408419299,36593926757839680,7590428040443905,124362992380400448,7515853016675713,7302389970567267,9022832736160133,678107419151026467,169263048453911,93630364266693790,678107028364001392,7443414880626630,678107967401558309,15403109063206582,678106995583663971,7606041137715474,50346989455242048,695145823479269,678107003565885502,28944222155468470,678107011613322341,36593926754264564,172983222115771873,16248469899055208,227024326425408,7757896148215966,678106996768309348,94101993170130,36593926755924958,678107967316624229,165769338304376070,43584795515879640,7738344618481920,678110933810830185,678111881190617303,36224662717725910,21646491951366533,7515454330699970,12702701446299749,7592758886329444,83143384133089,678107011889472478,234223791252966,21719188717979710,678107019767049317,678106996602873812,174108815333748198,95582553789146497,158555436246153219,50346989442681227,678107184473899121,50346989446211540,678107967316623653,678111708097254453,21806662242392556,158564821164688227,86735808858526104,50589619647015070,7892571598186750,14729153937610560,7440130641696576,36370981263311043,678108749819609185,87057173064980,527066068789638814,678110910391840132,21806263976722389,158564894293427043,86958894828589464,50589619647015070,50347030471633150,451700596224581,65394887846162494,51792718364329251,8509343626128480,30673913198257636,151341532301703171,36593926755923055,158555436246153217,21924312109664656,678636318634334321,65455046038455572,679012026065934724,678633970360976662,65152861700790551,52317949619008320,36751400190149286,43677085605111365,65379901290801118,9015804988812489,29235270395565897,7590402808012608,28987902022311744,151341546811401317,77617108942954,234223791253009,678107003565885502,28944222155497740,678107019767049317,36182978914674644,21727203488179681,158555436246153219,174860263151594603,78285982611458,7379041376906014,73715432193192768,158555442810028131,14654100138688728,93630374138492934,43739437156208760,86660664113360233,158555475132311614,29157803109366433,7219507420790889,21868036697161924,23460017408419298,151341532301703171,79066988642415,8509343626324126,451790201964100,36464159939883070,679015939854910755,8865515322466581,43587109498871623,52318732122878784,43739854092436038,678110909465553504,29160273410907093,174860311753635846,43735914570194790,36075082341482601,21944811935563873,109784911142384448,158555426502574179,14654140907323608,165769332036876289,451796063588465,544970486368318,158555475386091217,29158536944794273,678795202158216483,151341571356643605,530768916265553,136913780204284702,151341571103644322,65414287784098373,65018976743845157,678110933748181054,14958699002321111,65317207711214786,21946196691639337,678107011552264035,21793550963549670,678113445347131681,52224034725219381,678107021667416067,526693605945911250,14654807733740929,7595082527745122,108732884656223040,231100913866853,80779038469678750,28987878504904705,14503735566158113,678107110410879077,14503760446686164,158555492634802179,81602329716011,678125185951400734,79229595166002,7593590224154590,158555493308971011,22185687731236043,172983217975317312,526692776472281192,79229595165889,36220559781934750,7365000892640642,7289864153496384,695145823478883,93630364182726718,529284830921007,9032225828808958,9022832735284393,76718759537858,7289831874771934,165769331428177923,94126454351239,1137330761935102,678805754833150,16236728526202942,678107811631399203,9036139617718966,14581807590629184,7440129374616384,14731515958726757,226241550001347,7595082526899166,678106995594457920,50811343768416780,174559683741179712,678107011552264035,14581220689290740,21867920954293056,678107967401558305,7604475620364982,116397648935608128,7454186145275712,72663405706902336,226258213091329,29399583517730974,172983218724550657,12700262547654056,14805148100788322,21718406128813348,7289906444697889,36450665698784064,678660108466177,52224034299791422,238928491736449,8055344107286302,77501536091018,172983217785046174,75936085779560,392145346291678,678659328194206,9022832736364606,678107184473899105,21720787267682804,50346999398578185,58686482783020248,21773998512027650,79229595184513,7593590224200670,158555493308971009,22185687726812368,172983266891578176,12702007954833512,678107029553086563,7291397393851878,678107967316624228,174860262897668358,678107020232374274,526695994987914738,14521779420669217,678107802461119778,86943020885478,50347005583834078,78334806786257,7833823652931838,14971791936973993,79075184845924,392145346291678,678113265458230942,7458173126463765,59513074841889600,7454186145275712,37645953244001088,678113257647799104,21810819958329621,165769332036876291,94126454351239,450884884637950,695259985446046,451659827562577,302161753876126,76718422519774,7590801820282846,7440928313315809,7289864192360546,158555443295729665,45097008231214288,172983266891578176,7441092850286701,7515852859210560,7441711112770368,353481759778996322,678108568911455329,7448119581101580,95582553806167872,21881977724952384,81004472815785792,169263048481058,174935407476696286,50347031080974337,43443823791818314,678723783840286278,451661458028855,695259985455358,29385551380793425,14433394971967779,7441092850286692,353481684711994176,16248469891950049,76734823864128,8509343626324126,43965248076841636,165788295398636426,165774964033640856,59287641123142466,7441876032779518,151350191454487105,14503793446454136,66145365203217698,678675980871742,43452629641794814,165774069075345988,109784911293546072,109784911123630087,28931519244690433,158555436246153217,16249252649757904,172983266891578176,678111880850767992,678111496531247526,52318731788237492,79896854049942820,7899208396629982,677884898387041,50741670179489950,52319514957640512,678111742685067270,8865515496766770,678110925444028233,529341907065524,43978659182127070,43966731036018541,86958894828552484,47266095638866078]
def tc_r0_ex4_p1_1 : List ℕ := [44051243826825804,9027529282898208,21867937135202788,73715432342556770,678110127480059905,22485483960247782,528378169595712,9032225828855038,151341530586006819,36450665686232170,9027529282898209,16248469893719332,77509678307136,8209547391856414,1822243842063168,9033791344341790,50347021895856960,169254894726245,678107011637285950,536384605531415,15837587796244702,174785216605009929,679012026065934627,21945438588803350,28930786361653251,21718545778391042,28944222155458849,678107184473899297,36148594392181172,678107184728703649,43511190275121426,66744958265726784,87334618570280641,151341571271026750,7667929981533317,174935465587685383,531690265313863,50347030556373790,158555467232391749,678111693760051786,43964571742241013,227840109695808,152645929069726,228573769100446,8357488614238174,678106995587168261,14741073907699989,678107184728703651,678110925572170002,678111881020702198,678110909717708262,43587282402718196,151341595652395393,678111710068390768,50953816046436118,172983283453688640,51025786787921592,678561173886523877,7894936428284180,678783468945097929,51116415639287061,151129847294206,174935481214777351,302161584485382,76718422547710,14729748895063294,73715432342538339,678106996448901121,22485483960284646,76734823864128,8509343629862110,7604475622124740,145121712387526825,172983217784997987,7595082527745133,73715432193192768,16249252654199905,678107019723789120,94101993170610,36593926754201566,678107967316623653,165769362765555765,50798829069730008,43677868362900649,43664561480689630,65317207459969161,22170864681347326,7516040904667968,678106995254719296,678107011638076902,16248469891951890,76734823864128,8509343626324126,151341595747698340,29157746031508331,678565862279534689,37645953736718612,43587093021548361,52318732122888000,79809324887900745,158562554173784931,52299179473932504,678110950244956998,15403109067676902,51640863354879558,9032225828760768,678107184473899300,36450665686215092,158555436246153217,174860262726921328,454009135970306,23201781236316958,174785192568502281,678786591822511298,678110933747084567,678110909038221798,29160273410907573,174860313025886214,43815022029232999,678561182040250465,36750519587637524,678783468945098027,172983258726158613,29161716897430087,29009786962572100,151341546807890089,39751695679684714,678108644075962465,174108815249690133,678111717628459014,526858767839537399,83143384114561,21717639425701009,158555436246153219,16249252654181579,136913739026125632,12700353172930666,14578955390877796,10896004995720291,73715432193192768,169263048480869,80779038469743838,28987878504904705,7292189926176769,109183753142913313,7327396537251841,678107901322395938,9036139617710133,1822243838680896,9033791344341790,21721145447936832,81004472815785792,169263048481058,174935407476696286,151130454865921,174710023020656646,7293052941493254,151341555047418343,151341530586219183,7289864192360559,678107967316623459,174860262727798293,678111717628459010,527159346830781719,174785192228763657,678110933748907202,7599210093730869,158555467067728993,678111718223002193,43965354500030708,172983258990793536,51025786787921592,174785192228763657,678558825613154594,51490573862770966,302976702114046,174785216605009929,29012958671072454,28930786361653252,21718423472486402,94101993188641,7293353860244446,124362992302635840,678107184728703652,678110933810831634,65304897107918805,158564894293427041,21867953550576216,174860313025001478,172988796630270628,51709746043017912,678111742685067270,87055973612485938,174710022935721990,678558825613154405,51491356620560662,678561892354255102,50498844713146572,172985753262486336,678109392523736568,678107019787436468,174709973402037522,353481685906176001,678107967316623461,165769321996921365,43584877053149400,678111733075258176,174860866533621810,454197159422206,174860280899511262,678350409235642375,7593558034722071,151346342895354433,21868704206152728,174785192655206409,73940866840766023,36750877780276038,678791312830448931,165769362938089749,151347052376635970,678108585388769967,353492806127332628,169254894707813,165769322081110078,529284830920920,45101704778148094,51716790863069477,36751660523055070,29158534975399781,174785192653436937,678570550672546082,50741474658031894,76767855503614,174785192568502281,29089635979852994,678110974728045124,43362630747151797,30677044753372992,174935464740108295,678110900878302055,52318731788238260,36448382899233892,174710023361280006,677884646287968,50741670179489950,52319514953244480,23067929754427206,43675520174512807,36449190413920222,8865531805934689,21868703627286345,678558825614924355,678186885716547862,197726174519]
def TR_item_r0_ex4_p1 : List ℕ := [tc_r0_ex4_p1_0,tc_r0_ex4_p1_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_ex4_p1_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true ((J0L_ex4.drop 33).take 135) (decR (unp9 TR_item_r0_ex4_p1)) = true := by decide +kernel
theorem item_r0_ex4_p1 : ((J0L_ex4.drop 33).take 135).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (fun _ hj => (exN_len 1 J0L_g4 (all_len_of_decide (by decide))) _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) item_r0_ex4_p1_chk

set_option maxHeartbeats 0 in
theorem item_r0_ex4_d2 : (J0L_ex4.drop 168).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by decide +kernel

theorem item_r0_ex4_d1 : (J0L_ex4.drop 33).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by
  rw [← List.take_append_drop 135 (J0L_ex4.drop 33), List.all_append, Bool.and_eq_true]
  refine ⟨item_r0_ex4_p1, ?_⟩
  rw [List.drop_drop]
  rw [show 135 + 33 = 168 from rfl]
  exact item_r0_ex4_d2

theorem item_r0_ex4_d0 : (J0L_ex4.drop 0).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by
  rw [← List.take_append_drop 33 (J0L_ex4.drop 0), List.all_append, Bool.and_eq_true]
  refine ⟨item_r0_ex4_p0, ?_⟩
  rw [List.drop_drop]
  rw [show 33 + 0 = 33 from rfl]
  exact item_r0_ex4_d1

theorem item_r0_ex4 : J0L_ex4.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := item_r0_ex4_d0

def tc_r0_g5_0 : List ℕ := [104977221312578112,18410537596119552,21829550011444514,46890429631327104,684921309120384,36221383140231413,534318296144413061,7298074873471774,79732915215777805,51024870088197411,534319860425813284,375127314819739870,22508983596929856,375127669008737379,3982745274983531,43736787018862750,7291413912748612,458801958873984,346277198489260756,65001079391440902,165769346797862880,367951741376855714,32763159482102592,564368921985703,566716983948913,109635225470043600,382343546407735303,7292229241227458,93688332847999872,678146908163512323,21717708982779084,165769338433536867,346271702702110274,7667308070129670,43699802435224129,75989083281798,73114878032216692,65001079651553286,305300256653280,346271735657615518,3982729305968646,43735205196278839,43735071168981504,527181892656505824,457946308510278,97387646501809392,47190959530348128,86718657913215364,7294332947005829,68532063342483951,382341206368604167,375123372244144519,677093914402663,43670848087167604,29161282697418624,678107166215205894,677884817950196,7291446525002356,145011420998724480,533482056557667,29197648826634868,10820893117814592,172983633459656353,375127318982403651,677884817954304,527181109642211957,346272118458136998,14731933754972257,54404805657268898,22208404774561705,11121472036344198,22471447743093313,3907584557881152,15108179157789751,375128117753021282,7294927534295046,7947400991796096,455590135333729,678109368155443637,43664969166870645,396806537962502016,36600198836065056,14585138126475270,47341248794588169,346272555101912809,1014454651060514,375127310584268401,36446817682686631,92057404000555012,29798024305241298,54479999879479876,47190910546013572,43371851088827113,678675650757504,51063987681793204,158555460431320032,7668722911205953,82214290575366,43371851092117108,43587186683088768,304142176194432,65152861705223134,16154559425613696,3907575898813926,382343546399377296,346272901214156262,47190975266311014,29383239794753186,29438791051650916,86946811005184612,51024902618170659,43675520086900704,3757290729560452,7702337165536318,454032647442438,375123437851706838,54404846437439334,25624416678594048,22322074947195267,43587133899670371,3832435392450432,375127286286986494,382343546405537280,15146363743801922,375127373515345923,451659827920905,491572233456240,109635225470043601,375127285867204615,51027238750666761,46965528874478884,454439822054282,83260437831825460,717006645863715,15105847191413904,172983641616018722,43475151164600163,227844009548166,73114878033101524,43511247293239302,7289835526117248,14585144154587526,3907584559936521,65605449686658103,32763159480163296,527103617426916007,346271727459631692,360700692793805382,25549287825132390,36448370750971011,527105964807623047,68832638174564743,21907825784360065,79874295202380,396805755204746206,455575054127904,51024490520491536,227843839683552,375127302341183092,375127375556395015,151341555046570372,50763408943630181,4133360668907527,43663061379594291,65082469935223680,527182675414286304,14916232996061865,7294332947005826,65310570325757958,50801038058704903,65166231098216451,7292204695116672,375128134195433478,29160868717854817,151341929783129094,43474368406884197,111890582999193988,491572152995520,375129652060210899,28931934665032898,346271743485720580,29160903882627169,172983625306371078,346307701827806787,43475151164673893,375125765611641220,346272118458151783,50649166904141292,683943413023108,43587133944809716,79428789437023104,382341222434912259,3757290729569956,65605449686658103,32913448975784832,686291601457831,15108049125034612,29438791051678087,86648980285293124,7667137186910217,455607584096547,360699918192442804,43375723895887008,43362857275342854,112191166156216326,537909417994944,306115543545364,534319078221841012,375127314819739870,7329744539145024,36449917494165795,15141671100536929,172983641616018722,346307701827806787,43475151164600165,47190963287808390,39676488336857833,29158534975399781,18335392618410816,531529570769475,14618785253410519,303735418758439,488441375697982,50839336197891604,44044988051930119,43511165498101632,43663061379594244,65076990630695808,396807320720310240,455607584101152,382343595154882612,51026855101323554,831680156865696,43771816789826160,47341281751888902,72968022316247622,14580454064758272,7291405291030372,25474106199665761,3606972784344864,353485207026340368,29195300299364642,25399051567529472,338151620846689,46890347395055955,830114678444544,389552745599041873,360699535218509668,83034962816274529,981672036194598,43743293868249169,14580453815599110,32462555601282147,43662258302123808,382338858216854016,353484848517163875,43435258288303201,32612853594811589,47266095810723851,151341571567191467,47153329761789605,371741117322341387,346304623285426758,459528296989734,25323869961585745,14690798452717536,227016409531778,679442044355185,490006891322449,10971186689240355,7289089631733121,7290418814779489,78316634327142,7328179748045140,367909883882284131,488440948829185,10896078213365808,117413924166240,353491493548059894,12702634266138627,7515265864283233,115065525141793,3607000894154067,382337691769415184,32612832950409314,360706963009425409,7289837650289761,46890347353482529,367909476660417024,11046286169109505,11046290413617216,3607339279154976,7346614004721168,11196596046892609,389551171843920672,7290423103988834,114283194679590,22101565734439443,83035052849221638,683675575822910027,7218983720790450,7290418861679713,367911824554239074,77126104802305,28935033117475056,7368890199146594,353484448727966400,29081808400582671,32687977613244192,39676818224332806,353519249811406945,7290418905022561,29232114246550086,7289093621865031,302935674037729,7404106061021331,14578872391153536,32462539295611392,346268612775748802,7402541353242725,375131228268957894,1135834637064774,22171785451592306,353489557336916547,43739359944432723,346271702952503808,346267789081694209,29232101972173835,46890331213271209,46890380052444864,353489594244120587,455614933602923,47341199360361074,79882038810293952,14579255212876896,7590418764906340,115065652553089,11121431129653395,353483250596320128,25398973769573387,382339249129530048,12700269685278735,21870260883680353,7627196319414048,7291005596034049,11046306975874848,375123392622245664,10820893117621609,82959814068567936,4057841268546144]
def tc_r0_g5_1 : List ℕ := [18110283764770320,43509606141985057,367909875731699713,43774947568834757,47040735375553542,451775163230790,346267788909576816,21717631268405091,11046290413612129,377680634436288,18109892550436368,375123388716140833,7290230984893453,11046290413612417,3606956478660288,12702242801821200,7515657075962977,353484816241964544,353489911729468513,7326612997383179,367909883882311779,526730240898238465,29043445200528483,7290623337431137,79465574886820137,43436020874969378,29161684005622464,371741157666302982,455618331869771,10820892694708848,25248643506667392,82959810247388329,65005710710552160,3757287078213216,44114716511014512,382337267857989216,10820852179559435,44148326343432867,7219000576770630,7515265864283233,21717623369475241,346307701447360803,18410492006507621,264572686762081,7479250810601619,455573275596672,115065695895696,454790646301008,530597088843153458,868078479043681,43434838416457873,360733927891917504,371741116941628224,367913475896280102,371741076213498483,28933084420088928,43509622446784803,375123787824513030,36146605053984769,75972351568897,382337349396053907,10821275835393035,367909476408262754,25699512415528105,452479017872448,346271747458305648,112717632236550,115065695895700,346267829679996816,367909900190180363,21774014291358913,47341219658868193,353489524676900544,7289824273072715,11196596046897120,7346198291157792,46965496429421762,360699531138971328,267703249904646,14843436095177334,346271694557358912,382341564799464960,7440143628146699,28933085528663140,453616335324107,43776512699499792,382341564796838400,21717639995885583,7627195979717475,50573218503730849,82959850591782913,346271747713067808,3682142541844992,25323873950030449,389555468742610950,7442485613215787,346271727340293219,47190991699280454,7295119311122016,346304570379070755,7402541187769445,453245468176033,43774164426130515,835593982972416,29345590051071025,360706963012079627,7516855757848614,346271817277182052,21943057931854859,7627195979671395,50573218503749281,83185285092673542,346271747628133152,3682142541844992,21873200386333297,50573589418229769,10971190342738946,47115850900101793,346272110344180512,353519249810526720,22469111425566726,133595526]
def TR_item_r0_g5 : List ℕ := [tc_r0_g5_0,tc_r0_g5_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_g5_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g5 (decR (unp9 TR_item_r0_g5)) = true := by decide +kernel
theorem item_r0_g5 : J0L_g5.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g5_chk

def tc_r0_g6_0 : List ℕ := [25248643715432736,25248749504689153,7555961033081955,32537684044735489,353484036963837025,34341940792000609,32763118542962701,346267789205962849,7292603717259364,7552047240847872,346267813412339809,360706539143430529,11121455440466017,977701171111297,7292595563532720,32462539548664320,346267789210386529,7328178937635940,7289831535446020,7328178513432580,7329744029002753,226229316775201,28968300366898321,21754404577064832,28987901927000079,32462539548637056,353481685000224865,21717627190668388,25248659813646337,25248643718971492,301374149548129,227790756357266,77917015904592,28931539203007824,7290230982686688,21718047023544096,7480816284386401,346267788911806465,11121430958014753,353491094141927521,11121447286729825,75956043654433,7327395925042517,7329744198844417,108286321248569185,7480033525956096,375124937586720769,7291780190825569,353489512277344224,227794747401313,10896013149447313,28933467560340577,7480033525956096,10896078209416704,353483266564915297,10820851924313185,108491020649680899,7480033525956096,25248643506192385,75956468327713,7440504170849616,375124953933545569,367909476321558625,21867912655405153,7328178767771328,77521559261473,346267809208083796,21868303904253027,7290222828959712,21718055177271072,7480816284386401,10896013021151329,10820851924783105,12701818935411939,11121447393312769,21717643837842721,21754404577064544,21754404577064832,7290222844002147,7329744200185344,375124953933545569,7291820959460449,346267789121028195,77521559279715,77501260735824,7442069690852688,7291780190830080,10895996672566276,7289831580991779,7329744198844417,7346206573608961,7329744200185344,382337284166673411,21717627190677603,25248684274827265,25248643715432547,302939665081441,10971255572112534,7442069690870881,77884400991744,21755187334849872,7327395755652099,389553528272781409,7327395755191393,78871086872448,7292562948597172,7552047240847872,353481684956430339,353483250260115841,526915766807829601,78284063637889,7292595563505072,7552047240847872,226225242980353,76359655793809,7328178937635985,7289831535446020,7327395755652099,11121455376741984,11046286168197121,979238234935297,375124943701582993,75939906088033,7327395925042512,21755970092644224,21718014423678819,7327395925047168,353483250260115745,21717643413169249,25248643506192385,25248643718971489,11196575707594849,7290230985335905,375123372280381539,25248643715432547,226229316784225,75939821134997,7289836035646611,7290247291912035,10896012979600896,7496479591944193,7480033524186624,25248643506192385,301374319389793,10896078209412432,10895996714582305,301374149520481,10896013149447318,7440121073960353,7480033524186624,7291780190830080,10896012980020235,360697146005283841,7289836035674209,7496479591944193,7476902493028224,25248643506192385,353481701218320769,7329744198411553,7290222828959328,7328178513451012,7329744029002753,11121447286730017,353483250257461537,301390287086689,25248643673859217,25248643718971489,389553511924187137,367909476322443361,108284372638728289,301957311739584,21719571770483860,346267805217044064,346267809547822179,226225452220515,76359655793809,7328178937635985,21717623115122692,7476902495244289,7291780190830080,7327395755652099,11271744872363616,11046286168197121,346269346271935489,526727111015895552,113500011331684,375160940280161425,375123755219823457,78667159191553,7326613038956693,1167878699103744,7555178527442354,11121434906715648,382337650999042560,32612869558517761,360735493237618368,25323808890498049,11121814055794272,28987906087595520,382337650999042944,7440512326788097,3907539116785152,10971170042075280,346307701444706595,10971565331461632,78088375079712,3606956177817749,353491460933603377,77917017653091,10896013025575056,78088374194688,115848280278480,346267809547840656,10896078209872897,10896017055579648,112717503922275,113500815114292,3606956176933201,112718399063188,7476902534578324,10820855915362272,353521597404414049,32612849428147201,112717464123072,353481688690901044,3832394454365187,7330526788764822,346268204707189248,346267795027092493,21758318368247811,115852229752416,113501409887568,25248643549102416,7440544939507584,10820896683996672,488440948372992,301753170395280,7330526998659217,526877399406481920,266137945768033,10896025549022545,112717673791587,339716966989872,346271719049332182,7326616988860417,7327400170913376,3682105382970048,115848242021524,263006744739984,266141810304144,301957355079121,11121434906600884,10820855915361792,353522380163088673,7328178811109953,28969087201145859,375162501848044416,375124943702025229,226608381462531,12702218341109809,353483665972356114,113500180316449,346268172049837200,3832394369421313,346267805260382645,28968304358412289,113504381075040,375124943702071347,375160936459419649,375123755209197409,226608381444097,353489512318894516,360697150081262595,360706930394535940,3907539116762401,263790310735920,339717136868401,78088374190230,112717249118356,7327395796746672,28969087201136643,375162501848044608,353483665971920739,353484416113468419,3907539116762401,360737058753626160,32612947357805569,25248647834800297,112717209319008,353483254206480436,360699498354668547,3907535296038916,382338837365833776,4057849124983392,301027491348626,101298683228590512,604884918772224,32537724896121269,228601966436740,346277212585759156,36373226003159428,382342771882377224,29193735035898244,7291413463523136,979246643876736,7290997433939376,367910271181670594,360698336366713536,367912228375167074,28942624024990131,7365008897708928,360698344520431296,10971170211926112,29157352595638373,29159717179138848,353489912107204996,7290803779338628,14578872158458752,18260206505911298,367910271181702656,304125866040000,360695592803935056,29159713353540339,32763175619051533,136913763508421092,14503723586850927,7590809974376451,28931135597540356,227012159513568,303750920208529,29159330298237363,58068956109146116,32462596627407840,346273292975210788,303746799228292,7383166992452018,21717631352918017,346304570923155842,18109904861546693,29195300255072450,32727886288731648,32653148884425408,346273292971672612,43587900516336004,29197649251312224,360697929967613954,28942624090460594,32612857415534596,14807058412143218,264572218745858]
def tc_r0_g6_1 : List ℕ := [29007479068360850,58015300337602948,604326045211081,32462596712337840,172983242457613636,29006296651459800,154239976387874,353482875059521680,302552238293186,360698340524986803,367912228375167074,29197649251307955,109634621884130306,7590410486415745,28932313976944320,301365995807616,346267821567836596,367911849099036673,94084388290953604,361034506715964000,58015300353534827,16250035410215424,21795124249755939,3606968534077633,353488338056595984,32612857496488130,371590810924723204,364566309606918148,604325705490820,29234474621374900,32537765836809227,301485666926788,8355929386296050,360698328593400196,36409615916788420,10971157727379650,14582007264720576,169271202189700,367911832876075060,367910271181702656,360734710311281666,371741100419875202,18185065961914756,371741104327329793,304134023319940,29159684565111216,32537692453303307,683670056058501124,32616359270951346,364566310073639616,32612853506329060,360697545452528690,28932310156216321,301365995807904,264572262089143,29157768563982482,304158480966432]
def TR_item_r0_g6 : List ℕ := [tc_r0_g6_0,tc_r0_g6_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_g6_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g6 (decR (unp9 TR_item_r0_g6)) = true := by decide +kernel
theorem item_r0_g6 : J0L_g6.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g6_chk

def TR_item_r0_g7 : List ℕ := [1093512759607680,14619567921841968,263007300805638,488441969133364,604680399664564,29063405357844725,11121434906711235,75935871664229,7290214675237013,50573605766824130,75952267596576,32688002159806516,14504510341859497,341286727984225,32763525889591348,7366350185012832,353481692899147873,112717296037057,151863292330516,3832439300720693,3606984926438549,94084771134375986,530221385738433024,7366566260496577,382340040085241953,342069485806272,58053232156493618,97387662809267712,7366350269882976,50875358980571233,7627195979675136,18410483682911425,12701435582859361,7328178513856610,7290622786701315,3832418830164864,61318204248361010,353485623330869760,7666344148497419,7366570675283042,7365579956748673,29084164912171106,360699893729003524,61618718007577060,32462600700746185,19950931775324933,346268204664736036,14503731315877345,14504118620156930,526808393404418,341282654244915,32688002159806513,12737817728484388,7290614377747010,3907563918142465,353491493592269234,375139057810507780,14578872221712392,346267821695252352,14503763931254785,7291005588071433,7365563479425314,76722663877730,375124953977828498,3757636927171588,375129234519921074,864948295484928,21943098212336881,28931527059591170,7366566325068480,303718347786338,36409196383764914,7591984197092546,7326613378700160,7327395886104770,76718588544194,7365791698846034,7328179023022082,341287068183559,32613228281364915,346307702000362272,191776596738053,21943065937395601,32988960129918050,14579654915377323,360697945324903200,14807054042007556,339721127498114,21904694242163763,25248765982012417,27135481368379683,25398973940364294,302955802749219,346278769949371732,227811394640163,21869861270971728,25248684444742662,7516841421551619,108510605985927169,7401757871702309,18260190237819073,265355147731970,264209377010929,8355923100237651,75931922230466,112717208429713,3682121520540817,113500180316449,116630997378192,228198359559313,25323804730912084,172983234220720753,14578505069995224,227036620671073,14615657526113523,227399293426464,353483661892414803,367911437462765666,21904695178620243,263006875275270,10821267679463620,14654041345354945,360695588643422210,226616535180291,21720403452411798,7364980358784194,10896000748126176,114282769121377,3832390419481009,109634621798301750,7289480841578689,10896017140491457,389552733494982240,25699528297866243,25624367327983200,25248647579973216,21909390791519235,25624440860203299,302955802712355,21869861274086740,21906260819836512,375123372174434112,227032459757760,14582386285609584,151875480476448,371515657936896243,357351631059280899,453241521810435,228173901032784,112717380059472,12702202033186032,7290997434805348,10896000748125696,75948059796674,7326613293760661,25249075569690625,353483251419985923,21728728300612945,25323808638329859,346269750093251665,10820868231794691,10820880376542720,14692363799316673,7289065297871426,353482075995595777,360695588728356865,43511564947516611,302951983284288,375127308288617812,789831147875619,115650506538446160,16250035409321472,29008237281804675,10820860426174467,14616436421984450,25474094183158560,25364100193049184,25513990413074112,375124938789500931,10896000748102752,21755970178463328,21717231651749760,10820856000315264,29006667728303616,21909391045886016,21907042517712576,353483266694119296,527067638126489187,346271719220971491,29082780644475171,14506083922678656,39676818225245187,14616436506919106,228190208919554,353481696929152851,21869889973157523,25549263435939846,346267813288034307,25323804560609281,18034747884048553,112717250003233,7403323686340753,353484416115265540,3757274252236897,21728728235142480,109635225174111840,263817998134561,25364100202325329,75935999098368,338151663305040,360699502517757073,228190208477379,10896000748121185,43435242320574048,25398973939023552,227807277023811,7364609281255678,413300444654788,18109904861546736,367911054109780994,18109913060376867,371741096088658945,43511186093801763,28858322814304128,526841001040564225,112717294249345,14541291587469648,526807734088402946,77501563306273,10896016970622193,25699536536974944,10896025209288192,367909875773669761,25248660022891680,683669273300711427,25326527820900786,357351631949790816,226249619226627,7327396052435088,346267793070508226,25398941240484867,7252279544540451,353482075995595777,10971149659066369,7252251094563843,353482075995651075,346268180203987971,453245807923393,227811224743254,21644064775499091,25248770225616384,47266095614851680,375126103490526912,375127669010532202,453608144879619,14655596646630005,10820856255096303,11196575663380992,14578880226375168,367914172868301696,3907535128395648,12702226496578609,75943898902562,75935871664277,3907551519461427,353483666014372177,7289839837808646,122863240586737632,346304574702757346,4057832860010593,11272128017900689,3682484024758273,346277981282402641,12737038831276038,11196575664252962,75935832768192,4057841015101491,27132390852821329,338151877899274,1165526646129652,382337267859678098,112717646392513,76718506917936,7365759126193393,113500135208544,360695588643883152,189427471819874,3606976772711574,43511573099013169,346304574363068928,75943907739817,75935746068821,541305973915582706,14578880227255489,353483641510751619,14580820730668043,47040661308966918,27135505534976064,346275216872165382,21849509577277446,10820856255096003,14578872114217061,14578876148636544,367914172869186624,3682516640104320,526879747847946577,7364984438394049,114287223785569,353482883214594099,367911441289249347,47040738597306240,530221393892275561,14543639904199778,3907539116763747,18109908854351376,353483250299947177,10820856000292033,7403323686331586,25398945314298049,3682508485939204,346271719219200337,12737038831276038,18335335115696162,18185077978408129,21775567574564544,7365767195206852,864947655770403,452450607169873,360699893730340082,375123502699324681,14578876063729152,25323788336744617,7365763031643744,50610770579589122,389551954560574466,396804189683824320,353519253165473664,43511573099031555,530221731974484864,7367340864605377,114287223785569,14504516370054195,21718813474769089,864947655770404,360696371612221777,43547164327379235,396804189387428928]
set_option maxHeartbeats 0 in
theorem item_r0_g7_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g7 (decR (unp9 TR_item_r0_g7)) = true := by decide +kernel
theorem item_r0_g7 : J0L_g7.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g7_chk

def tc_r0_g8_0 : List ℕ := [375124937626976352,1465334812910689,375127291979375761,72214897804517473,7329744283350624,129982479591555073,7329744623089248,375127285858329606,678106999318192225,375124937839361303,377436362352096,36483558247277713,346270923931793184,22054983612530785,11086198703341056,346267806506956801,21683173621736592,353483259854192737,346269745720931425,21679259875246177,76318885868545,36145830451269360,7290214677467139,7290255443867424,172983217743397633,7590043525359096,379674389689633,7326616988464275,76327040042784,371515658104995987,367909480568291472,7452008908858515,36145430963748965,346269737565849603,10896005126652001,7514866161358849,7590801866195042,346268571667403113,346268188359079009,27169522966609923,7364976285947905,11121447562753536,226229231844864,338151494320468,117418000131216,346268220972198960,346268204666532961,14766725788876803,10896053748691971,10895996718121921,11271720455405665,375130423012303969,28931910204662881,346379715119789952,10971280033735688,226259829504001,36448358266450996,7627195979675424,7291005594264577,39676439244621600,371590790200639491,678106999533109345,7327004291363346,346267789092891530,488453091374593,112717207982928,346268172049818916,14504110468153345,10896090524052961,58087681055548417,75951967680192,7326613208826000,36145426924150368,7514866161321987,346267801139295744,346267788912265057,25248647495033954,39826741226485248,338151496089889,389553911371441296,72215284947232225,7290222828959328,11271777487718408,7329744283346017,57843521693171713,7327396519589760,10896053748655110,301404577314817,36227628723483700,115065824214624,3832390419481104,39676439329514642,371665934948450307,678106999533109345,7327004291363346,25248643505755104,263006745624866,76335196382352,77497098089621,25248643545563285,263006704074624,7331309802464400,7328178513451016,7330526786792449,527216345799100513,353487164049064705,28934839422222433,36298052466873216,39676818224360453,7402540886949985,346268188367456257,367909863792574757,76347592418451,10858416146401054,75953342534593,46891496771960976,10820851966361088,112717207563648,7326613293760656,353485997945828450,36145414736805985,7291388897298444,10820872222815744,7291005588993025,28893155662430789,77142412247041,75936002393232,346268172049818864,360699526893551619,32462543624638565,339717391234560,7327396179883154,7327395755652106,360701059837133953,37891722777044065,379670402143104,76318889361459,3832390420365555,39676439329514642,371741079696261123,367909480570060897,7452008908858515,10820852107619210,346272085965275280,28856757296936499,338151492550755,10971174035727504,10896379812790273,376514736841729,346379715119785106,25248647495034144,353482891366086144,396765063599404129,18410471707557889,14503752019588704,25248647495038464,7328178852705792,32988552762116256,346267801054356577,36145797836783617,346268172050307076,4057849082953732,376954996949138,346268229125925936,346269737565831169,7405671746469985,382344312725766533,10895996714582113,360695584989978721,396765063684301921,375125328878469217,12706123992219649,752637929803782,527253123145531825,491572614760129,530296554947401873,375124947184788581,375124953892414467,79083254080515,10821275833218192,7515689731523425,112721199058947,21717663885739155,10896017310379218,39751600469732641,116635242341475,10821275833218192,41594184155239200,360697561761770593,389551196267080993,14744034007847424,677097804100611,346307701573490739,11046290243728896,227790760781161,7443276566298964,10896420582771073,389551196310410016,75821115898335744,389590293426836448,602364742942570,638730487333297,21717661888218865,79083254108163,7292979215778960,7326612999157248,7402541199275520,346306136060962273,263790157243493,32612845436642545,3607371891390528,526729458181570704,375124953892018275,353489512279127425,32612845098230787,7498049098102848,28933867347766755,488440988172385,3682194564326544,346306136485635217,3682178341908581,11271781648244881,12706115822604292,353485989790765064,21943057761985544,21755187505627008,40052162813765091,4057849422263808,11196983271859346,112721199058948,43361463112335506,21794749134990433,28931535553476192,382376397637882944,346271343850045441,367909875773670145,57843521861884896,7293553710543744,7591992394383748,7592008890299904,10820852179550209,18109910383607809,3757335660868705,25323806173013520,360704223439870944,346307701658388484,10971145665787392,303718266381673,226225414204564,360699494409142609,27278717593356292,7515282087687553,46890334864548963,353485981628610048,3757335660836448,382344703977268752,360701459251213920,27128077743597097,346268172049855781,353482622419599457,7328178852738145,346271303088059904,353482891368026209,10971573485220961,3907975386268513,367909883880947760,7665577697258497,226225414213731,4057849124978933,27278774713221266,367909500742051109,112717210199329,3606956176048752,10971174035285041,10820888530698241,57824670360499210,396804189217559616,104977221312577632,11196575727072768,18034747756609634,346277204426280963,10820852264521729,10820852009726977,1167874966398145,7480033779631538,36185327229469922,7365400191710305,11121430917344641,339717391234752,11121430917344402,301374234441504,25549630097098804,29232101971754592,32612946932676480,7590414857048233,28931527144060896,112717422526561,346269737565416594,21754404577085281,375123380226209280,360699526893551619,10971170042075237,112717422526561,346269370776846483,14540508957116257,346268204665159681,10971174035275779,301753132793857,11196983265232949,10971145835652265,115848409890817,226812521448720,11196579654411412,526730241155245250,11121431267690595,76351502071296,21719987741491344,7327395800285281,25323804644631563,375123372238812768,7440512325009411,7291984122487296,10820852266710528,346267792900652928,79465570981143563,7327395925931616,37199593792733573,346268172050288641,14540508833218657,115848238731553,21792767906709651,375162501847159680,7290230985787395,11046290158813056,27128077828536096,346268172049855873,76318887628801,346267792985573520,227008040145408,11272128013034550,346267793325302953,1014454226387234,263006703830353,7366546214102164,526877399406477701,11121447562759873,76351502499841,75952055264405,346267805258613076,10820855915403745]
def tc_r0_g8_1 : List ℕ := [346269770180306209,454790685680641,14729544750071952,14729167685772289,263789461389313,7326613039841428,526877399406477701,7366957555332193,7515265866494977,360695963631734785,10820896683992353,526954109624796672,264572218755361,360706571756568724,10820872562549857,453229245642528,7293345747959952,353481684763147872,367909892036453387,360695588728356865,7346218717946978,360699910035572737,14504518576548865,375123394492157955,25248643844161537,25549247041353216,28987906087595616,11121431000514432,28931551522960896,113500010447139,12702210188682386,112717250003233,452450438185109,360698328214742258,10896001002925345,526840622144829216,266920533688417,360696371443237009,28969083252080929,375162501848044416,375124943702025229,14654399961139203,12702218341109764,10896017310379218,7590801822437379,367911457551590785,10820852094643201,367909859465330789,226229401723872,113500009562452,4057824961096851,12701827301916720,353482075995163009,346268180204015619,367909867615519009,11121447286734912,11121455462561280,115848239588713,36410761601234064,115848408600865,353489512320663697,32612845098230787,10971157730927785,227020313212896,375124937627862481,367909867573521411,7496483582518561,375123755214028801,864164686113795,3757262277289201,353483641517811216,7346218717965410,360699918187530243,28932310156225537,11121431149131648,36407630403712512,115848495277249,7328961314095251,526916153942102019,360697569913746529,360697928848902145,526880534638376640,353483258583712033,375125720343220705,367909875727248387,40052162813764897,7366547916338688,10971145750740672,114286884065381,12703001111295027,7290622786719748,367909883882754052,10820852094633985,346272085838767465,76343348809729,43659889602822480,353483250596319936,113500135210851,115065523373141,7403323686340752,375123771519731718,367909883880975363,43565958710995969,25549226826020352,353482850597451552,346267793070535777,12701822884038144,375125328887804929,14579255213337601,353482858752947904,266920492778881,36184544473449076,10971540870276290,48665376]
def TR_item_r0_g8 : List ℕ := [tc_r0_g8_0,tc_r0_g8_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_g8_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g8 (decR (unp9 TR_item_r0_g8)) = true := by decide +kernel
theorem item_r0_g8 : J0L_g8.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g8_chk

def tc_r0_g9_0 : List ℕ := [346270985721741984,531553692285607,51029211531101909,346274116294726538,36221350439503881,189427767312580,14579459397568754,346268571922206913,113500050273792,32687981696296273,367947827672799744,346304570923155650,353482858758283776,14635259680278723,86907249715563170,531570084563234,51181017623461776,50801805357996192,66091371985939968,346272534901131271,7516064929489927,7326616988482660,7365006859760642,10820860418221057,28936215621172514,531553692243744,367914225909188309,3612818584600231,43965217926891216,353487955169465952,18034760283605476,14654824188088610,86907249715567200,54329702190405216,50875008240273600,14433295525913376,14635242778282178,14732300838980258,18185049524445888,190993241318690,346268584067401781,679445992488967,396765850562298097,97688188718595076,14805101813193312,14579663324793097,382338466374362212,54104234946237120,360697953265390080,32612837030360066,360698328211236000,19916497441916930,29009020250170466,28968304358002176,50650340447646722,18335355412456224,527994634572768,153432757813296,353487995769957269,18035171624355844,396767416083186051,18560769614825737,15106455068806848,51214277265053280,69058081087054861,529226906168167,14579679549063888,39751608453599618,29138191422202560,25248668135934049,36298068812370432,367911841371324000,3757636927180804,3606992740482483,353488338059268240,41558625029113440,11046335175982468,529160756484481,51185714166661586,54179420848565952,29082599311675680,21870277509644160,32462572079503872,346269403347545379,21905477511745825,54404875130278183,54254581940847271,346272534894062599,14615654047322119,713875532894212,41558184814076977,50649516922512484,682173419070240,354195552336510672,54329710344132192,50649573998629344,14434885662783264,526766264189190338,29007479110846658,3982692358066466,189427557215282,68607187707248692,189427556777568,18185065831877047,14635255265450688,302177292494114,14729544753610996,527607373321824,190993285546227,375124167226755125,18034797147015433,68532047035015872,4132977523785312,25324179552866448,50649148096413890,367914572274908164,51663580233735457,111965732092348425,14579647909135783,19916521987590341,29008237321654466,28968304527825792,50650315988235266,18335355327503136,152270895518688,346272534464521106,346270552941219842,360696363334207492,34380287982319104,353488370671568258,152658153796610,14635630082083154,54630252637360802,54404871395784480,54254581944386215,93688337526008839,14502997480504522,14505097192538305,360695605036262497,151479941105667,21717627105715536,7591984197755906,113501029662818,360695604953106579,7741099469998085,151084484444165,75943903085717,43434838373142673,526836889387109,14579647398642579,153437005896192,14617219178889554,21868703670468480,68532026569284096,346269363516721443,25323796582497792,50801396397567170,527595064344583,154236115353840,155785282569456,43435262748230544,535447310009477,51060856908496947,14581995672011433,153457303574496,353520814949222640,54335547818081961,29008237321636032,50799437589381506,360696779003510791,7366965708570628,153432757840903,382338099624782741,18035147164935177,367914181193663139,346274103885369120,50649126177079975,32612841273973248,14581811405431680,338934929817799,14654033258840306,346270137183855457,367914572274908162,68607212635128675,353488370671503744,18035171624355844,396767424106881891,367914572274852866,29007438810219169,54254528898292896,15189398604265248,1089599310398112,541611249962287824,101523726266517986,18034813626135749,54179473246981728,346272510260916384,531900232206345,360736276291781520,3607339280076576,43847747267255184,375128459910600480,34498932526900237,65302384149744098,14590213827268813,564369175020196,54404874960436946,531908423520864,353488015983034416,50810006733295200,111965735561025216,382342380167794368,36372235625206464,50650732165828804,32537753262558912,346304574363074212,531892115178153,68532401424827091,19953279455040096,306075879097831,32838295905681412,34347444808975684,453241565180936,29193735207555505,94138431151362050,29196866068849152,58014913032953953,346271719178544096,375126527647227268,340626191293839,15189398605174226,21792767947001860,341282738285570,367912240310274099,29045010717001825,29196865899399172,866549649936772,112116004855419313,360706564790157700,29159419734434607,32763175619051533,93630388769390692,21793546882289866,14504134927592450,29006288499078148,152658408154080,303718390235377,29159330298237362,58068956194089988,32462596627407840,346273292975210692,303746799228292,112116004855852467,360697954454471044,29196209350647183,32462596627808267,454008015470596,21945829549216177,371741100213850944,29157810306509188,368249185305174816,21867916869863431,367910666640967872,29158526817709058,527218718703372676,346273292975211076,29193735204873604,151977660825614,108521156741862868,30021892651003584,228602391137668,29013806061490609,367911824553350016,375125728667249666,32763142830763012,187862210164512,29195300383386866,353491102511571840,527480942478004612,346273292975212516,30023457953357188,111890562458683396,58015293499442596,29196866238718464,353489536741188096,228602051399044,32727886286580958,303727190692804,54333199542463923,227790800727744,18260210664622274,29159317813704480,111965707206512655,360706564791927172,29159419734434607,29193734868258824,382345120155746305,678109372052696452,15189404890319820,32688002248289284,21718032033448659,14467749173563779,367910666639649796,32913432328587361,342848253399840,190210357887411,32612853507204338,346270129287174148,34347803203630085,32537724982391816,34347835807875080,57787517823860749,43511589410480640,375126527647231488,19916896891373583,7364984606402209,3907563918133249,353484448771277235,32763151167611915,32612857411677696,115848874820836,14504526899700624,32838662480569537,382375615135781856,382342777746435076,641861599888132,30022675406882064,360698311905988613,61318204248360975,353485622991131136,14954610082968587,14504514498340323,36297090622587265,29006671806932065,360700684640529412,61618709854743649,10820913331231177,15592536402297601,360706930395402242,25624449038223364,21717672038585952,375161719046916197,3757274337595396,527480905914483988,15592535896229860,353484432423604226,61318179787180047,353489536780080000,7740714293093387,14506878994237633]
def tc_r0_g9_1 : List ℕ := [14505113757450625,29006696437982305,360700684640529412,341283673009249,339718198985138,10821267685675442,353483674132750848,7365009072891145,541385036396504162,25398933084546146,32687998083385445,21867916771266336,360698336408273284,5184]
def TR_item_r0_g9 : List ℕ := [tc_r0_g9_0,tc_r0_g9_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_g9_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g9 (decR (unp9 TR_item_r0_g9)) = true := by decide +kernel
theorem item_r0_g9 : J0L_g9.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g9_chk

def tc_r0_g10_0 : List ℕ := [18034772301840576,18034853798900738,14769856907855042,32537692283397122,353484061425055106,34342731958321348,32763126696689677,346268580117479618,14581644255793348,14765943116505600,346268596255064258,18185045493547394,29063046760639490,32462547703257984,375124179584287970,14729972778289348,14769856905454080,527595231559682,14580062434511091,152279008561346,152262699337971,32537692282964212,151871701745858,302165230915824,367910271351539952,18335351315239106,151891702991234,14581611640867253,346270145422533216,378875154548930,50649145924405492,14618002064104224,29043445200537794,14615653621321733,18410496000219648,18185045449780226,526918119160181762,367911832837128578,153811907481794,151892042729905,14731901146220976,14579683622406601,14619567581452800,346270944529318082,19916505724354754,18034878429904898,346268579951149442,14581636102066562,18410496170508290,14731901142700226,14766725874295296,14581232575727810,18034772431454210,18034755997925858,153457303569796,29009403220543921,375124166971536578,18034878322446530,346268579951149442,29007458554909058,14615653790735328,153437008084994,153844522371504,152262699338161,18260190197139700,29007454692999556,14618784906828288,29007829553011200,32838271274640386,18185045451531266,526991698392422402,153437050995170,375124183363897776,978483928910020,346268610398491057,36221379145648325,18109900701522912,18335334985630085,41556627574751618,39676443581113364,154220062703810,14582418859837968,151871490782213,50874951164212464,14615653875669504,36257340990376322,18034780415311879,353484057690095618,151891787925988,346270145424279989,346270145466728642,39676443640842434,353482475995791554,29007870322526405,346268579909608032,377309639015906,29007458554890480,14620350337473312,18260190239588738,36221725345499330,302535887510016,14766725876041968,14766725876511746,389553520204874114,14766726044141762,154015920530304,14731892985416116,14765943116505600,353482475867062274,353482475740987778,18260190239588738,14618784822543746,375124163276832964,153457218598084,14580037973330352,382338059067556036,527595440799940,14580062434511091,153852676116674,29007474947279281,14580062432746368,29007862166149824,41556644052960482,39901877569769474,151895992172738,302165230925041,353496595828525299,151900196456933,14844218898106897,18034755956794370,14805472214993093,14618784909482496,14617219136444928,367911849099484128,36257340990376130,29043445200998405,32537708758522368,32537692496167109,18485624483020994,375124185404098946,14581232490793156,29007862167919200,303730406738185,36372014836697332,32763126694500864,65227223135158658,14766725876064864,18260190197162592,14579663115977092,152262701111904,18034755953707251,18034755997925860,353487971309174788,353482495994382724,29158143508039876,375124163236158528,18335351315239106,346270944528433346,302164891177154,14581611640867056,32537692495282372,389553520163742722,360696371529941186,14579663114207426,151900196457001,14582394398657041,36408413416315392,379657912338626,346268583812155636,152295316015298,152262699337971,14617219306309877,302740070423328,14580037973330164,346270145422533216,346268584151921858,153437046571394,153852676098481,14618002318903729,14579663070440452,29043445200998405,29007829551241728,14766725876511746,18485640748048992,18185045449780226,346268563599955970,526802255763706368,188644844077252,375160940280198577,375124537977613154,153811907887106,14615653661540597,360735496973867520,32763142894920480,375124537978011650,187862043377666,367914181106073845,3907559673179140,353482883255697651,375160153617589250,526954896543891460,18034756167795074,18109904691682272,413296325296514,340500235272244,375126886241224947,3982704461222400,19916921392791795,153836370883588,97387613887325232,18335335177640544,152287162712066,19916913237295633,375126103497129986,14618784654213122,679454570488320,188644839653617,346270520324081905,353487975214436357,377688789476354,346280327306367024,346270520324542468,187862256157058,375124537967874288,190997147441760,346270145465844147,14765947022168069,188649128876640,382340413162985522,18335718040928452,14860677106755072,382340411374459392,375160153828589762,353496595828948996,154627280584706,18410504198160624,563585820917954,346268579947610640,32462922438033415,382338441911854084,346270552979669378,375124537967890274,342065580991490,346272868597450993,367911836697673733,14618005969803268,3607339278680071,3982692103244208,32913436487749873,154015964729952,187862081864212,3682109162520816,32688373027406068,346268600459366665,346268954811617282,18109900871811076,32688022587020256,353522380038363936,18260597715393120,526803038435676864,190210358771909,341286558124272,188646331106547,18335335241318644,151875395541600,346307701784445168,18260210834933762,346307701784445122,382338441913213440,526806955321219680,14615653665079492,152450619019872,413296328835504,18034776506124720,353519249046995812,192558801125570,151875650783281,32462922479174160,18110283757249545,375124586892438530,346268987425186660,346270520326275077,3907543535576066,367950954544358449,14860677361895426,18109904691682176,151875480494592,18035130899497488,3757258030159876,29063050920658997,18109904606765952,346307701784445314,382338441911443968,367912232159205984,346304574702793922,3682524792070656,190214729404657,18034780413597746,18034878260081666,19925499282555074,18260222812517383,15595666546085282,111890651979792386,1880201836560625,527743150115014896,375127294138123874,564388750706882,14619567834482928,153437006315526,375124171221855454,29082603387636096,375124167056466432,18335335113483266,29082603302705760,151875480495072,14579667314952434,18260234958136322,50649516931369154,28857540055620480,14765947361445986,7365767452443843,32687998169209344,389551958636124768,14579683792275913,302943785287873,14616436420215221,346270544787502084,389589510712845314,29617190183066112,14581216777881890,188645012177283,18485624484790513,192558589678176,342065496508657,14615653662425329,14580086893927104,14619569024222882,14590246439531727,354646421326867968,346272493707823106,346278755802415298,353519269303044290,50649142062514370,14615654045538816,18034756121811456,526802254701147648,14540508873050500,353482858754260994,36222532561824962,18034759858955232]
def tc_r0_g10_1 : List ℕ := [346309267217744258,153503166431426,29617196468230801,353488338268029122,188665096591983,346268580078551280,346268954810695682,18260206589518946,28857169314109730,188645010407618,302943784403185,14618002233978099,29984336371685383,15594100858105728,111965694721090575,375124164212883650,18335367622794434,346280704539623618,1128757117123778,93630372421257456,153424943401354,14616436590084337,21832680442309635,190993074098784,338151577485553,14620350338353393,14618001894709255,14618784652462082,353519269303044290,19918853996839106,18034796722802709,18034796722360514,18034755997926050,11121443060337024,14732097037369540,353482475652513986,21793941917319170,18335351253740551,527599219548672,152246435217843,18148239527603422,151888486945730,68609119801697521,187862082891360,353482850598340996,7291005589831682,50724290927066402,151887627901728,188645010407665,21831898109626612,367914181108728482,375128076855232706,153420739117250,29213320158904468,32462551438599362,227020228287072,14785540937238771,10896004911703104,353482858754260994,346269003732643010,29007837705397252,389589510755750976,152246391888384,73114877653642462,353488338268029124,188665096591983,32462547705004272,14503739554552416,187862041635843,14580062433626353,153424690799618,188644840538545,152270853949684,153424688606454,338934336159990,21829549452263665,18485665209686020,18185045449780226,377289426769922,353482850612081712,367913813982241647,346268987425207503,1880591899419663,346280327316099120,346272868597911558,29043445585380002,14581229180136290,29118590078386467,14655215376728258,375161719174304640,101146811915658242,346304574702816768,227799002106313,14729969001333077,152658663376898,54555494599222327,29232999221622025,18110010605198208,112116355118848704,367947044575271424,3607009047936194,14585142607626288,14729969003102693,192558716191010,14729977029233905,353482475867532485,346268962962662409,43436428353432770,375125838995197728,360696754553849858,19925523532744706,346280696175808518,14730327479107591,22019009416907209,18260614021957828,266137864377024,190214729432305,3682492177600562,566718425810643,54104275671552240,14785903310934912,36260472108239049,265355487037827,29009615428878579,14730759785466338,353488338057028610,367914189219545090,18260235125849283,3607339319820962,29084948265413520,367950954458990978,14787098299533314,18185045534291140,353488338056614181,21793933761831938,353483641509862176,360696770895348386,5184]
def TR_item_r0_g10 : List ℕ := [tc_r0_g10_0,tc_r0_g10_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_g10_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g10 (decR (unp9 TR_item_r0_g10)) = true := by decide +kernel
theorem item_r0_g10 : J0L_g10.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g10_chk

def tc_r0_g11_0 : List ℕ := [375126539790993888,1540512175666661,375128107352110609,15784355929596389,346281129895920002,379788456936978,36483559947778802,346680294454347648,58091203397078888,36483558418958208,353487197003711141,80328170322432485,36145451342758370,147884880340653024,151080620359875,40052191564136689,417210328355328,152804920412592,190993071449332,380045218821360,39901926746502677,7290696846606821,14503735563107333,32462567746067232,36258123835339778,7292175645722688,526990911471055874,18034747717699970,32462551693412449,36277350069164544,151080833623104,190993071449328,375124163106963888,346268954810723330,346271352046682306,18034784829748416,32462551778347105,14656756390451712,36483558503892960,36483558249526281,36487472038447109,39977177552963045,37462788156378821,133532261721686034,605114113130981,379682713286161,380037068145168,379682628351504,39713999644561630,379654781227973,39690907869856272,39676468079937024,187862295988608,7401757871702448,353488354364040289,7292995563258341,14579647020444680,32462567746066944,7366933099865090,28893156003053761,151471788244997,379654177637904,346268954808502416,367910259038208004,18034776506124481,340499810179584,36483558588786198,36483558249489417,389556675952018181,133757685251454437,360699096231052997,379788541867506,36449540475468530,605667715499520,50877307607234068,36483558503892576,36228484609127812,14469278172074496,353482483891175620,7290997434335234,79490688736032,346271343853160496,21832680482537668,7366142182146050,40127360990386180,39826757537934341,346270952899408901,41561348840128997,39751637251313672,15264543353868677,93688321084932101,39680732016424139,347657176383800832,14581212573598181,346271303084064770,65000997855019012,353484852421529376,39901934556952037,187862211053573,18410479903310064,367914172826746464,18034756122230789,19917663341262816,29007046793475268,18034759858936320,302156992281697,14615653831410196,36148953330035719,40052224396256263,367915771300045829,36449161577570789,683670846624970757,54108523596074028,346680294492510720,36222899943113189,18034759858954752,152270852170849,380037103092240,39901869330675217,14465408799127013,346270520324505602,7402540718850244,417993086610433,353482108609204272,346267821612098405,346270520324505602,389554307079349346,36223339781677921,187862040723458,301378268823984,187862251733526,18260614022842608,3606956521099968,187862341976546,29043445411086576,28932322385484384,36486689619986496,36449516014290528,36485123765114888,36487472038447109,416431305935328,530522968524720,302162388222772,414079337891572,416431306147346,639514817972016,61618750748984020,50574576442581600,11121431102245348,11121430915570272,3757245630985824,382340398931509781,642648392123904,7290663216694803,36220967044042753,3982688197125220,36145846800285841,605463192802464,360699102860379025,133757822820866112,39676578027835586,353487200779814496,3682161949460352,7740714294881328,29232884984334529,25323800481580129,417992789753954,7518404964879888,346270952640586850,380028911763463,7293353902572432,680228750306312,605471347409809,133757685294760755,39826761355150848,61318159398913728,54179530662814249,526993284205195872,375123380565113954,14504514158601506,115069981566145,382340782034187314,367950954886742017,367946262157658117,353487579765329768,36225256137569668,7364984481644644,14694712199184481,346271327542619143,7290614551143461,39676468039197889,346270956546756096,65001034545030151,353486413902648096,367915775032783881,7740714294881288,151080751319138,4057824748732757,20068001799930003,360695580490147205,563586035033281,3606989130695184,39901869331080241,39676439075143685,58125249351742473,389589511010554944,104977221312577728,18410479925451264,18034780456452291,346277196273438723,32462547448025090,18034756039111682,190993244885186,7291405332578546,19916905085342592,346277198396805124,14503751786483714,50649158327524320,302165145985824,18335726154427444,29234458398841440,18185049354558336,341282482150080,29063050920658992,18410479606965120,302161155812547,29008033859764464,14504110465982976,7401757875241155,367914181023793825,39676443323673604,14655182719389961,32462551778351616,36259689177930240,382339628276921856,526956462059051808,14618002109202818,346268987424299520,375124169097077773,14619567620358338,346268987425207490,79083170030596,28944059423081908,375124166971513728,29047359200035010,152658238326146,346268579948495089,346268579969774692,346268954808493442,713875278090244,353487975213985009,29232892883257634,18185065662012288,526955675143887552,346268987425172066,342065496047620,21795124545285360,3757257860272130,14618002107433204,28933875480278116,32462551438612992,227391139718016,346304574363055345,18110332679187652,377884949156544,375124949729298677,19915323230011394,377713250648066,375125753043044597,21793941917319170,526802254913470561,18335334859142020,377713250648066,10820860163887541,14615653916344993,3606992740482145,526803037458076080,14615653621764292,18335338935132768,18335351507212800,18185049524445696,526802254913470561,14655215334270052,14581244980196357,346271303086718978,14635259340558529,18335339104997571,18260581405275840,346304570753286818,14785532358838657,360698320064111618,21793933761859586,32687998085606404,375124562430806281,14504134932006914,19915347681921219,14504110469074946,29007458554894848,18185049439511424,190993157282496,29063050920658993,39977022399404928,14729944326059520,14581807541747908,32838275177694816,25474126840552032,29045793687110306,382338433760373602,21793941915558916,353483641509862176,360696770893578626,14635242863323008,18034760113740672,32612841273987266,227020313221728,23148308793950644,152254546071554,14731509884092660,382340398931509442,342069400852992,4133001984067827,34342740070023216,353482858752077186,346268987423843332,360696754583470274,18335335007771712,18335351252408832,18185049439511232,21794137988530466,14507241497579524,29009020082540546,14580828883510281,14578904836219680,18185049779249952,18260581447729347,14580242280087746,32612840934280704,353488329902891904,346306918730278083,25323800481580417,14580242197807298,54254528728441632,302169138771744,189427769082100,526955675268612338,7627192118673794,29008237324713988,18109913100208514,18410495917941604,29008241482554144]
def tc_r0_g11_1 : List ℕ := [375161719176074016,14655215334304610,14731526403896928,116631377805506,302943806558448,7328178643009779,360696770892693890,19916905085342688,29008237322096644,14635267239481538,375124537972703236,187862043396098,3832439300278609,34343114799550608,717789106372802,14615653663310257,367914181193663139,50704742283881476,32612841273973248,353483633356153728,346270932340319330,34342751956907520,360698320064148482,21793933761859586,353483641509862176,191776000656770,7328961823703284,18260589561661730,47780544]
def TR_item_r0_g11 : List ℕ := [tc_r0_g11_0,tc_r0_g11_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_g11_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g11 (decR (unp9 TR_item_r0_g11)) = true := by decide +kernel
theorem item_r0_g11 : J0L_g11.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g11_chk

def tc_r0_g12_0 : List ℕ := [46890429184475712,46890453693874182,396769014467592870,93934905524214438,14579662910275594,14579663070643394,389552329548426436,154219807019616,229397252014608,353482907674429873,189428701593796,14579459312634103,346268571837272257,117413839222272,25323796410836401,367947044999944704,346304570838220994,27129219010592256,389552345858562338,32537692451064674,14580242111103170,86832105011970247,44297829346756994,97462795508278278,14578134074579527,14560102448842946,36220575751391330,29232497344324709,346269762027464161,14618005884868610,43546381823509061,396765850648117445,353482500157956963,360697937852869637,1131920763190950,51028428770630258,21793550541078535,3606996904879490,27128477020529808,360695971783222465,7515314956478306,54104271677844583,54179412736279110,346271743982545927,46890372108390918,14653278992259655,389552345858958339,21849142986492770,54254528388680066,51028388007280416,151871325318150,86832105011970289,151871488579970,14582794101802224,1167874795680962,7291405337002226,3682532946235395,39676479843354867,32913420010417441,21835028841726146,353482858753385474,36221356469892290,226225496475842,18260573298426100,21721137290919938,14581619795036166,375124183873519776,7291054510442511,14654799579145059,39676479843364036,32913420435081505,265355190633122,18260573298426100,14654053426839558,230147270826048,14845784453481073,396766633410330916,18109901042141449,15407816817840288,353485640318681667,982471186382413,18034755953689873,14579663132805314,375124953979570373,14618005884868610,43509636670708608,151891787939520,112115980424282359,21868708107410112,29006663823083785,7627974876463394,14766726005194947,375125328879823879,14618005884868610,455581513373280,36335616898498800,353482467545244675,14710766677060709,18185082479069763,32537692451096640,50649148091105474,367914613043543043,531545708353921,43739347472308852,36594530559945888,21869470438392387,25323804730017986,21717643498163808,21868703521828201,29083374259020288,367911066598281702,3682500332212227,7627192416885075,39827124031436355,22022880393968643,7328961611385315,54254565591829539,21868703521828128,29158535204578176,29088111401851392,10820876895102340,50801388242964771,43850091933499684,51061639411501062,46890372072181536,21793933764947232,3757287082655616,37646556769134290,50649516921627747,455956422262560,361184796383247984,54329702190377664,18560777429744521,44112323522101922,14579663324793024,7292188048573732,375124570583648546,360699893726800997,25474090147052740,367947044999945088,43435252303921346,375125328879796230,14504538704763363,3757286568642720,14635670850718130,54179384150486594,54404846935488288,54179412736279110,50404962786978823,14502989326768325,353481693023038657,36220950736561158,7364976367756129,7289864152989698,50799423573393604,114283957321825,7627192413345939,36594530176794817,18185037379642561,10971141938399333,453245553146983,14582011343340146,14580242198692034,36222924149490052,36371721897087366,32612837202436608,455980879909058,18034788568597104,533982508595675331,346268604368141278,51325448824609059,367914263027779596,43814475904707072,14808984521803782,18185078150535170,360734710743484613,54335547818081958,29008237321636032,43510397051732258,375124546122006534,50574017993656803,530672225603176224,267703339272387,529161042199153,47116172723669427,531101165677056,18034788568597104,25549243133483616,346268604368127845,389552345858958339,14635230721090946,18109904606751841,360699522985300128,14580429902512806,18185082054410304,14655386902317120,188644845846820,54329709873365714,353482907675314368,301777595808770,3606996819097246,389556243349291056,43443862769286150,22094171658612386,346271719132496845,455964572869638,360706922244311088,488441462012934,47116156457779824,43771819677106182,97613076967396032,54179416255813922,54254561003693664,47416389037862784,14654807824877931,18034788653669962,47190954794352290,455980917035712,360699539038322736,456763636846272,54330052247618164,14654820301434123,489224214901347,455972725288272,360699539038322736,346272110305316544,360733927933481472,15412550036401159,25248659728334022,21908608033701901,43566032096280592,360699518911053792,14663793056044323,22656141722544000,97462766715429901,375124957883099427,25248757889820963,43359327006622275,25624408183340544,14655965480718627,227041120420130,153436920072244,3832411016162547,7328961485734178,227802986072450,21869498764127569,25398978017200131,43511548646255907,21904694074474368,4057841017322304,367910666639216834,367911465705326689,18260202680773824,7403323388166340,25624383762825507,47118520993508643,22620946327234921,22659272668767744,97462762638557187,453633747813603,753824629288272,21869877585964368,346271719220117280,346269374723709219,21906260014703907,50347013906101254,534056491136609477,25474094225667742,367911450542703315,14578113945909027,367910666639649795,15407046294128737,22656924480333696,97462844175836163,375124954953646419,25549263497521443,43359327003083715,21904695093689856,21908608288091330,36593926926206980,21717631228576034,21795128535440160,227004090711936,346269354469392724,353483266778588162,108436244126368035,368174040429952704,43511581268248422,43511173735841280,21907825530306048,360699510587457024,302955972581667,25513990411761310,227799255110595,54332416783789395,302935548520032,18260202510895298,21869502671992608,346269375063447843,43511185793885475,21906259844857824,50404929745222464,565962674826437,11049042044760337,368174040429957409,18260194357177536,227032544687904,382338841487376725,353482875060857859,227815218883586,21644064605629777,346279954226876928,43586734156515178,375124537968846528,353483641520013315,27135505573872579,43359726244184079,43586734156512768,50574576270924288,75943899786337,25474493504802865,490006677164640,375127669008756050,14658713516261377,3682100883170497,353483657863299413,72421586714525664,375124537968846816,353491469089062915,346275249526407747,43511573099022351,21754408568154624,19916921354323974,11196576089819809,541307539384289378,7364976324378914,565934139426914,94083580816294225,353483641511202818,375125328880690189,346275249489282922,18034849549965409,360698352675941666,8719147264288009,266141810304098,112116363269483572,151774440402747072,21868707512904576,10821267684311046,526954110092771907]
def tc_r0_g12_1 : List ℕ := [375124162980510818,25474094055762819,21792767863366923,25474094225634816,29081812476170016,112721538373923,530371667165239632,14504511698205794,20066428129738849,263789461840993,54329677299173520,29081812646002272,353483657860645155,978838617789408,1279047037372656,97539855862155504,452454811499785,15442245856512243,97387609652121603,353482868051510498,152246407809229,346280327313869044,36221354684504258,382341972645494791,21793562765088962,14729960978528258,29007479111717760,152262700646403,375124171092590836,21943848610695170,151875480485856,14579667314952433,18260235043080194,50649516930484418,14615653875669888,153437093526336,367911066341698615,14805488522889219,14653633511715842,21943852430547936,18185049439502304,382338062846281925,1580201038006466,15442245856512245,97387609652121603,353482868051510498,152246396307661,14580037981292788,152254588082880,18034796722342131,346270928220979874,152679130398914,22022880392600306,353485998149271746,36258926888508109,152270856622274,18185057678149827,228581756361408,14618002233987315,22620151086216199,15443028604675968,97462758476768269,375124164042129602,18335367622776002,50649516934051010,14615654555146752,14657196518295842,360696395948659584,18260206505035779,21680825600987138,14805488522907650,21943852345622016,14619567834487776,14616436378655520,360696371486612352,18260190238708418,14618786266433186,14580445828202503,18335375714009095,50346997553037794,533980555392338213,18185045450241694,353485998149271794,529160747604685,360696371569772787,14805488523773954,50650711694835074,14618002318908192,14618785076693186,14615653621284869,50404921676430144,490026930555173,18187002174377233,14580062434511045,152642017953794,36258906548404562,382338063016169666,382338066882429314,353483649664026626,228582008948738,152287164942581,152254545610995,18677]
def TR_item_r0_g12 : List ℕ := [tc_r0_g12_0,tc_r0_g12_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_g12_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g12 (decR (unp9 TR_item_r0_g12)) = true := by decide +kernel
theorem item_r0_g12 : J0L_g12.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g12_chk

def tc_r0_g13_0 : List ℕ := [126619291482587328,50704811588344320,346268673757998048,353491460934488067,375160155146413058,375127669012292461,382341976550342114,14710383706226694,382338849767648454,353482475783897091,360735493070412672,54254528643916802,563586714524448,14880256285999636,32687994260450594,382374832164793539,189432056531330,382352937289380913,190993197957325,50685915369407760,187863019688448,527599389828146,27164826800751312,32838296073357890,25474094140714179,14711953211546592,21944631368051914,188645181161666,367913414615086322,97763378309683396,353491469088215043,375124546122015746,123013941681021805,18034849549979136,14654840434246851,3982696266821002,375124570624327923,367950172041381892,3757258115048450,375139041499524145,527595314724871,27164826804290256,18335343183612482,25474126755622282,14711953211546400,21950110502728899,490006590456002,367914197372876017,18260235125849284,346304570756825762,14656438566734185,18260605868230851,21794936884793952,72327602698242530,18109937391520036,367911832794684096,50686698297950402,382374832208122848,18034764148113600,18034870106354690,14694712159159490,25398941240494082,360697166303422754,27128836083548355,25549230821031951,346268580032544962,14580861497994435,14690798368685568,346268588101337282,18109900745736482,21849142817074178,25248651828484992,375124171345626530,14654819876751555,14694712157634048,527595230674946,14580062433626355,152279007676610,152254545610995,25398941240051956,151871617695938,227020483095792,367910271266605296,18335343161502914,151883549264162,14580837036804437,346269362664734400,453237144570050,50649145924405492,14618001979169568,21829549410699458,14615653621321734,18410487846492672,18109900701969410,526842191654581250,367911050079338786,153029149682882,151883889002834,14655981796116816,14579675468679529,14619567495633408,346286591532269762,19915722966565058,18034878344970242,346268579951149346,14580853344267554,18410487931846658,14655981788163266,14692363884264960,14580449902872770,18034764192792578,18034755997925954,152666476960035,21794732826642770,375124166971720898,18034878322437314,346268579951149346,21793562765061410,14615653705800672,152654249410562,153061764581712,152254545611090,18260190197139700,21793558903161123,14618784991762944,21793933762288128,25624375483926530,18109900702844930,527066843140224002,152654293205954,375124175295105360,1128765270804675,679926888843144530,144432123158221077,36221725341563906,14621556749322723,360696371487077386,375124166971522850,533980163843583170,357163183901272126,3606968493803569,346268220972346561,14578880271482977,679926882558454656,144432123158221077,36221378806397954,753034018554050,18034755953707253,154220059165152,360732363923699760,36224106229776386,14619567665074178,151088645822976,10820862050089008,3606960125523840,76351500297362,452454386817173,151871575247088,346268571752300784,112717313021760,7289844104438932,360695979937382403,43435621134922754,21869078509214208,25398945317357571,14580445957816514,14618784652443651,158613358436794371,7251468355049304,10820872732420898,18410471454090338,371665939197874178,227020568094914,18034755954149714,187862043838944,18034757839927344,382340411289525120,265355147299299,346271710978769525,227016278802626,14580078741080307,14618001894663171,452454386817218,346269366569945328,14580837036813506,14580837036818400,18410487846939651,153045458012354,375124177250371924,152666307127491,14580820729350480,18185045450217984,18185045449789443,14618001894663171,21793966377198435,25549230736097282,346268588186272706,21793562765061315,25624375483926530,367914181066721282,14579667230026946,360696383970232610,227016365506755,151875650341108,14654812062763249,158613358522632207,18601456305641304,151129224686594,144432714521936117,14621132945037120,266141980187136,346271303085180144,1504505657055936,14580095047854142,346271303081899205,413296287271106,18185053858754064,346268584066964448,187862041626627,15932299022291141,678110142921398784,50404926088565013,144429787586986177,263006789446658,3832402522687730,346271507138249044,18335339020468229,14860674645345984,678110134515941396,50404926088565013,39827107765518529,18034755969632450,39676443578053826,382374832205468544,154219764132867,21904694457532944,360736275868877093,360696375816938498,367911050078458658,158574383345387714,364491168977544216,530371646574317570,389552370316158622,18185428524275520,678121093099805568,389551563137878293,7329744028975105,75939736209506,158555438265157872,18601456305641304,151129224677378,18185428551500021,16248469908769321,3606992740468896,14805097357639922,14615653878323712,7215852686105088,14560095569131008,11121430957129843,3607145451159650,7738947017441426,10820852009726977,114286714170146,375123376059992212,151088647145473,10821267679454352,346268579952038496,375124191432717314,346285963311759362,50404925833763520,346268580205953217,360732362336501957,14805472215453698,14582015418456960,187862086292064,678143776834584769,50404917680024853,151088691806305,10820864239386676,10971524560601089,7289843849639808,14618785036866144,14616436378655232,367911058187967456,187862041184450,678143776834584769,50404917680024853,151088691806305,7328961397260532,21717623199619776,3982692188173824,375127709809213586,18034764148113602,189456093048098,151883719133525,14654812147697905,14580853344274274,18185045450217984,14635247027245059,14618784737843712,18034878344970242,227028636813602,25398973939009776,25398941366550723,227803155941570,18185045449328885,14618001894663171,453237144570050,346269366569945332,14655981788163266,14580837036818112,18410487931874306,21793966376306978,151875735285001,21793933774679280,14615653705800192,152654249428994,360696383715428692,152287161403587,152254545610995,158613358436370676,18526311557830488,530371646571644930,389552370316158622,174785119507922786,226632843565057,346268204708069520,375123376059989857,346285963311492289,7289836035651264,10820855915366498,346268172050703553,266920492124257,367910271181670642,187862041654275,14560094040468673,14503735520133427,9034574148108385,50404917595102272,137215108699619425,346268575828288610,21758318410236097,115852399621632,115848239367314,526779570986680466,76318885555393,1820678312282260,683668138643195952,3606960550192230,346267797108424850]
def tc_r0_g13_1 : List ℕ := [7326613082483905,112717292488801,18410862747598900,346268571752314560,76318885859329,25624758537464885,346268579949412032,346268987423437826,169254895140866,7738947099721972,375124163069399042,360697529146392578,18410492006516930,3982696266839333,375127709809213683,18034755994386626,367910271606353090,382338062846281922,152254546495682,375124951855319283,151875395546306,18034764107434322,18034755997925954,360696379640758275,360696383970232515,21793958227003587,43435246229347104,227391139699584,14654811723024624,153045457141728,14619567494744402,14616436378655520,1792992]
def TR_item_r0_g13 : List ℕ := [tc_r0_g13_0,tc_r0_g13_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_g13_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g13 (decR (unp9 TR_item_r0_g13)) = true := by decide +kernel
theorem item_r0_g13 : J0L_g13.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g13_chk

def TR_item_r0_g14 : List ℕ := [119405395692748992,18410479840516608,346274854198074048,1130114928480960,187862085402864,18034760283605328,346268954808506880,19916122326668160,1164743764070403,14690798412890352,18034760283609600,14618002022498978,3682113282330627,14617219178889460,353518466376798720,25549238951345952,360696787157237762,18034764107876354,50685136815057408,151875650354976,18035130899497584,3682113282339843,266920663532885,375161723037960531,27129227175346178,263006789455874,3607155984845045,1315033259001172,14690798412890448,382339216515488640,18034760028838178,151875565411008,346307701869379920,189427599213123,526880534383789298,190993197958754,25624383677006160,152658153331200,353482866950013168,18260202510900096,346307701869379874,382338450065161728,527106751469738688,3606964504069058,360706922239905842,14583578745164930,14616436423754694,375124537967975722,25398941284271042,548443942198055424,174785118403979326,375124187569033824,122788515594894530,187862083637856,353486391371944948,18410545262320224,18335338850175938,18034755954177034,18034792473881088,488441412845762,189427643007024,3606972572860658,174785737787965780,25624441137089090,353482476970793568,346268995578473475,753420682285058,346268579949379925,18035130859241478,3682524793383939,346272085843200243,18185045574947328,25474094183158752,526805389805649888,187862764880067,14615653661540592,353520031807443648,25549238951345952,346275249486151682,14655182720679938,50686702415534784,152658408144672,375124949899610165,1167878784047904,14955567886872818,108441715189579993,191779820329154,14615653664194804,548446290471424704,174785118403979326,190993113911904,50649264325159154,18185428549735008,174785725514931072,16308375366501026,382374832504523714,346268971116417026,46890343018285250,382374832205468544,46890339113511939,228173938168704,353482866950897906,18335335092706272,25549621943818752,18335347003902217,375124175125378560,18185078149595139,25474086029431488,367947044660206560,3907579885406402,189427897810992,265355062806578,227595281891573,263008103694580,21831114966958416,21831119001833474,375160936418284512,72293962306081922,151993796649987,50649541427036497,190993117450848,263006831444210,375127668999014642,3982696307495424,3682524833612019,266137905743187,346269362707169520,14690802274357254,50686702415534784,452454641598240,14690802274320436,227407489602528,3983071168834613,1435737123744979,137830739424954192,73605064105705056,72931110489557002,72927981836550154,36594530902375104,44078297895614110,382344345801414432,75971503283420167,144429856592062561,73682560609486868,50404990741954580,3644911652207429,51291410927196914,382344345801414336,346270968607905798,36823303578521280,36593968029696965,530371679869587463,396770179902060190,7296884637110784,14959267820301610,14470061350561253,360696391699313859,346268971115947106,14465364849820610,36222508102874122,7291030048842240,72892362273214466,145037623009245792,678114115103785930,4133042752703142,190210313659586,29084947796459856,383983473351360,346272126615373872,346268987423401058,14730759869939715,361485375717800928,72929544124658707,72931892397990922,76046656926921610,73680991441275082,347807466950091648,145818383994390538,51021719115195168,683674828817302466,347056018622466726,147884916708163590,72929544544466928,451661114866368,346268579905236915,36222508100173826,151080581007366,75896318445107187,75896277719779114,759442462269332,148185606615756725,683675136280758154,393457948890642918,360700436246890378,492355503553417,36453437961366870,22434621904947092,678114440402633667,4057898348169894,360696387796715810,7290997434335234,83404482108192,346272126615373872,14730360082117827,21718418017245696,73683339884592096,72928761366569760,147884946936593376,50404988363811860,21793546797410501,14654807880644834,360737058586872301,382338458234791394,360701076279536660,19916506614417418,14635255265464514,29610961076275586,360696387793204420,151871490763796,29008033734804912,29007446753397026,72516279940467938,14506866810519748,14580242282742148,14729952628445389,32462547451131075,14767508633905634,7629541878417505,382338450065167300,340501340768452,677925914739699,21794138029232688,753021576531170,14805472215002356,14618784655328453,360702641833574885,752275251284162,7591592777711859,683675159010094100,39676447653120678,93933299514654723,140671020902004194,36453422536852176,14805121612253191,360702641788065797,7328962927853762,1503687584217792,346269362663404467,36222508099289090,526804320061442,75896253215291379,389558221038176736,14805101388589347,367916928717883394,145068502023042067,367916930443544468,51021719106343892,452491671989186,46898541597378384,360698744941502976,7304778124298122,75745988188955424,346268954808502320,360697961464676355,382344325078459490,753017070560746,187862081864309,154227958088016,72931891795052981,145068502023042067,148260670675647168,75821132945894410,21806850121823242,140746198263971712,3757323089705568,75896586710287348,14579026997050252,10895996672128512,375128492567004961,360710607894359046,50406556239586176,346270968607583525,25398953637871104,353496573578308899,375127685347152864,144357031305676807,7289839730299392,567503559502945,19921210507985524,7552047329308225,7289843849639808,7290618453702528,72214926644187744,382374832884945984,14879465341332490,11046290498528353,153428766354914,11196966957778997,72927978223731649,790589869309632,375139106739975217,148185850376540354,367946261902490112,14578872497333098,43359327132268416,76747125054144,541831204986126483,7290614466201698,346272085846812865,360706572061360134,39901910095913664,3757396558225345,148260673299734450,50406556239586176,25248659983248677,382339224671892963,382374833694506784,360700676500967430,7421412388202787,29046576146789670,14504510168008705,3682105128612865,346268220980180501,353489137166943188,20071891125933024,21793567014908931,375130808199825701,7421412388184355,14543639820186822,189427470935233,367909883885832629,7443266509062153,19914932009935970,14654815972411875,488444938085396,529968684073680,367924348694366258,382351756952070245,367916928717611712,14504510507311978,342065324860709,115069896631538,7443266509108273,7365367576765538,488441497780802,148035560878127088,39676509275848801,360736277277818881,75971772193301184,46895712]
set_option maxHeartbeats 0 in
theorem item_r0_g14_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g14 (decR (unp9 TR_item_r0_g14)) = true := by decide +kernel
theorem item_r0_g14 : J0L_g14.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g14_chk

def tc_r0_g15_0 : List ℕ := [119405012892254400,18410479840516608,18034764149883076,353482850598801411,375125753722954754,11121439421424482,18410479818375361,29007454690345156,25474469086494817,108510602078481673,7291397095686341,14580445998117890,21793958223916039,375160936418284416,7291013741807618,367947044490346368,7291812807500643,29008237577794562,527069195318357186,7591213582544066,375124537967874241,50648758628557922,36221354599546656,14729977027683174,25549234640017920,72329168127121920,389552741308970496,526881317226306336,14618002024268066,346268987424299520,36221733495235587,360706922239905796,36221757955990370,144580076783170563,122938395444891649,151895995711777,21833463287236852,153441081022754,346268579949379826,346268579969783907,25248651998340386,18185078319054720,14730343778184676,526880530409347776,22019400620616290,346269778335816192,14729960721107234,375160936417399680,21793958223916034,226241634715201,263006829674736,18185061759437140,29008612312104970,3682113197423618,14619568089941621,346268987424299520,36221733495235587,360706922239905796,18335335199761250,7516056776242186,27129210857312257,18335334859154016,382344325163403746,43359343184922915,7290626437605888,21871426786541574,21794920574681284,264572304602308,7290647037739249,7496491736268672,753045824471233,36221350610267477,21793151007571974,21795124438236960,11121443145276192,452454642017281,152646389858928,25398941240706290,18335339020085856,14768291476555973,227022269819907,566716852961523,227016407983251,188644925473012,18335351293968625,7293040280488201,14579663325216770,3682500331327492,14618784737609043,7289864959426756,18185045534272705,14808619553605993,50799435504975840,265355487060768,14808242528677107,18185049439502304,32612837072339330,18260597714508480,526803821363335776,36259689307963586,266137990023362,153820062729459,18335334987399412,14579671307761344,18035179781170277,14618002024272480,25248680704530529,14730735471151491,18109912930343616,3757253872311168,19915355876327666,14579663325253634,21943854387154948,151864613264256,453233324270932,367910267488764146,367910267195941731,14730335621379075,14580062474310336,346268579969788416,375125328879796230,7367724008322243,453225383755969,367910267488764146,265355062371171,7328961822818549,21849147061586306,346269355787672448,14654824126138467,19915726997463936,18109905031425127,3832406772964128,27129243512439027,10971149829820418,36221350610267425,526841783797487622,353482875060424898,367911049948876802,353522384026753824,11121447371669280,227016408001729,46890347267442288,25549234724952576,7290642914888162,360696379558505479,189427556779874,36258906887258453,50651106901954754,527066847299796768,188644839653954,304509388456276,753428834657522,27128848013338128,360699885574419458,302161241198594,18185065831876851,353482891367867235,14504134932025346,190214474591428,66014662141375537,908900022961253,101682193784059248,75935744395776,14509989387814800,1394092051706978,7291397098340498,3607388197549057,18034751790204051,32462543794517091,21829549712375909,396765491505030163,36145420813218913,75935999960258,11046669354860693,7441286929118213,7593141940291596,382340427342203040,7290271751768082,7440121030623073,18034752129868900,32462543794480227,112717591511909,11046669354860693,65602155900321793,11196580079126112,378113163264098,12737034839780592,360704622891184225,346270944743036929,36149136784930276,719354542325865,909181334458707,65608809208465297,65644417547196480,1089599693946825,7346223050499169,75935999960257,11046669354860689,10896008816895173,76746955171020,133532258010661111,7289836120585920,7292179808363689,7291788386107491,22320375064967232,389551554943008773,68532018287251968,76327081579104,911138307425808,28934699244650642,10820884882046981,69058032160712233,911162772371232,7292962566145201,7290614293447780,7291405292792929,7440912197844672,4057828697323296,353487955255667760,360698720608871426,7646773672682692,11046298312526017,683449641898086,65836599878109361,68607228907308192,7292179808363616,7291788386992995,7440121094340672,7444854353198592,77566663094116,389557491662685363,68757518437319817,353519326379198313,685770015081609,90173705612526770,7595144188540608,378863013971044,43398440942764176,68757518402929344,396765442582226400,679442426145801,36221346190992481,7292962651972777,389551587557502052,68607195649970688,39826814272068192,118196515644096,10971284449047991,7346190265727136,75960206337313,75952180003729,367915771258012182,389551587557944321,3682166156333568,12741731726257393,360704573965256161,396765084240746497,7293554220082660,719354536133097,65611165629321555,87507625878176736,10954011129265161,7289118083073509,7346190265722337,32537684041639105,29013732933627074,382337675460219074,65040131580954625,15180046489977410,396765071753545740,14805097228042177,608292581193504,21717623114662802,7290418904137825,51249900300973156,307648361042305,32612918735250769,382346285795906404,346276468636075881,457987500049257,680224758793105,907297947353233,683667722895132722,79099561092213,68607244572328849,360704281202942988,457987753972428,79099434354579,87394149053006743,7290622786249824,7292179809027172,382340822798804257,360704590272636194,11046290413667812,367946262242146272,65301583006237153,382337659160248321,7443280683970753,3757335322877088,7647209303455154,69058035468777313,68907832355225376,68532108660376425,39809569824746505,36294990738048097,21999432312253537,32537716826416322,360698736153259203,382338850363979044,22320754216372242,389554311158424583,21717639764082627,22326641460730560,61543622103400128,14503760193766080,29288485333546370,14766726043248005,29236077172003970,360698736918979586,51213494674437508,65001030807541344,36221436306703968,7290622786443146,79732898913641477,681073129488969,65639720998167603,7628570946110124,14617220031775201,90324402716741093,716301092865897,7515282085880929,7890989581661185,11196612354332160,678692159815778,12741731386518771,389554677820081249,367915763143673868,716227709322724,353488016067638161,713875190031369,14544422622167569,39676435169485993,40127307731550816,7293549807931684,113500006908387,90324085098185623,75935670405129,114283704287760,28931557637403894,360696020706017285]
def tc_r0_g15_1 : List ℕ := [716224145107977,11346869150069861,353484053526173856,677130333714433,1089599650137264,353496165676057488,12857245161854985,66359866059731054,911521454958437,360709278673176625,940092878306313,68757835673568145,65865158376219657,90399205808607936,68682450767795904,72515505315267744,36148685281145957,90324052906181477,367946261902481376,90249241696764489,367913459459229708,346309267644187785,75936150443808,680226117792916,360701451094828176,90249241696764585,367915807732598791,940096267674633,101127242972694578,100995397634452321,8307408847735296,104601497204146177,346268197741659457,375123376144917614,527216345714175073,58012536352408129,8303494718928576,11121430958015425,7327397199726337,453225000259592,7329744453215377,36145418770391425,36110965201855489,7328961613145377,79062868440960,36370865289461908,7326612997387776,360695580489267072,7289835695977249,11121504299541512,39751579873935649,378863349110785,75952096837779,375123404643139732,10820884794485761,10820851926087360,75935745626113,375130423012764819,57787212053357665,57787517819008608,7328179956856416,902532218268673,76327047079057,10971198497793169,353484033017905921,359042400328384613,716235862975589,11047476527411568,367909476617982051,7440528632491013,7329744028542052,72215309404880744,353485614795830880,7327396353254497,301374319435873,382337304549663890,115065822422496,115848238731411,367909892034278451,10896000663205153,375123376059982948,7328179956851809,57843521948003329,353487196618864512,7327396179846241,7327395755642890,601953140846691,79458072929426,7293360145282899,368998284934559520,28933088667282433,367913014911673824,7292179978693633,76351508259937,7290222830724241,10971165881585672,65339744444900353,368023750807030272,28933088667282433,36445618658377825,11046290413598496,115848238731363,367909892034278451,367909883880947717,7326612997411105,898944]
def TR_item_r0_g15 : List ℕ := [tc_r0_g15_0,tc_r0_g15_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_g15_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g15 (decR (unp9 TR_item_r0_g15)) = true := by decide +kernel
theorem item_r0_g15 : J0L_g15.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g15_chk

def tc_r0_g16_0 : List ℕ := [116631377806656,112718353268880,353496190137237648,58012952066867048,353488733510579904,61393405878121344,43396875130812288,36182979511728000,28933085099609953,11121814055790051,375160153575560160,57787501518194689,530296514178808416,36148562287838309,389551579445330017,115852229752608,115849003780083,641865549422736,7328961314096881,25324179554165772,526955675778220801,375125002814407781,11046286171284963,28933088411133483,68757452489991651,28933088665941504,375128857495425025,10896037611070474,375128851415925509,21723885580879876,3606956148631011,346268196556996756,61543560857688960,605084341837993,375130808187430033,640296892104288,36145479928366514,7302356001607684,21720754551043872,7327395758730625,11046290158868256,3907608509288547,32763175403618641,7592041275840192,375160153531364465,78284188438561,65301968138941776,11046290413598208,367948606014885987,346277960938340353,379756181726702,39838066340116848,37159078221679104,36485906522858501,39826757537915924,36485906692949810,104601530150857736,375126539791132133,39751735155794405,50649166779384581,39977063340590688,36145447691453189,3982712745899616,353481709164152929,416427570137089,360699127279100978,11121431170397377,36482775491261952,360698744478648192,36449161577575109,39977079648445448,10896029669228741,7590406958134660,114282767351908,416427569694962,360699127279100978,346268204664754277,346270952641038337,65304740875862501,379682713433641,36483558503889264,36483558503892864,36482779313768453,353487979719968544,154248215086565,360698715596437009,379649909044754,39838066338761234,29160092461156032,36145406884359176,18185041370691264,29271227634165218,375128884372341509,36485906522453477,14807853108612968,353486414243268194,36483558500312549,7255382378701829,39826761355109569,39977046734045569,39977046689384452,413296199677632,36485906181829777,36485123765096456,36485906522849285,346306180817139173,41561348840128997,601949323579400,39751629097154065,353482500456973157,364452067779379685,360698744178469349,414979857695429,65228813071682066,75935663802144,14617219433693330,36374387577458789,39901926746926089,39977079648040421,39751612828582085,86680853159371781,361109651589499392,29232892973058053,360698744479067140,414861714363077,28934658217672850,304916778432288,360699127279100978,360695979940921345,36485906181829825,36485123765096456,36485906522849285,417210029311296,413296580101488,353496972895027728,375128107352524805,1281765885520904,353496595834294321,39751628840128520,36145805994971143,7518396904261801,7291005587214337,378891802165249,39977397219133493,605116871815872,12737817727599505,11121430918248578,75935830104864,4133002241986608,41562514395759122,605463155232789,360699102821044273,353487979760620032,14560477180978185,7404888868393068,115065481798754,72440931645850132,36146197537966178,360699094670837765,32688030870844610,416427868717829,14618785164937012,57787493363573777,7373594835961440,375123380230656098,416431220995872,3907592584888757,360699127317135891,605667718107648,50877307596579988,530296506025072224,375123372153974977,367915746503135330,12854073355840513,28932301748127842,39676528935613930,679466802830016,367915363192157619,3682113366869477,72440336975871889,367949388773532770,14561688347394049,18034755868772545,360699094670469505,303750963136517,39826753201419795,3606992995700744,73382760115716148,119029366245998608,346274965504919050,375135973738114000,346305438743096266,359049515048829898,367913468083176145,40202501571574441,753821107127909,126393605879511026,126318460548206643,349911522386897905,76237478239541952,47190987389306887,54254899341661248,753030151387008,459148936416913,396770171748745106,21874990428393984,14579271528293482,7289827882002723,7628757507293186,72252457907060835,752234397793152,346268571709834132,77501645586532,346274907154808980,72903794691539914,21755970865166112,21720754108662723,353482075993844737,72253240876320961,72214502180682624,7440157721581440,10896000663172992,72931109209777345,76046619500218378,75745988189227018,527830097901539338,123015948387878890,73457122881079304,126393551532352529,123953611246682122,75859406183761930,75821132929082314,353490687729599377,75896317766564465,43511297322387466,376514659579680,14541291587469457,7440153943671938,360706612652702496,360702702853964746,72904128104458858,375135970349643648,534618233833154513,1285733008599697,75878599552464722,752242976156544,75971480095771634,75896276912110464,753029430313970,7518404963312694,39751616522368704,76046566451872033,68832670617363459,39977014159849056,36182979295838308,375130548158201955,346274908516418513,764836793156554,534593185753754256,7290610469923057,36145422996720962,360737058584217806,375124562442316994,360701059802213393,19916506699370506,29063030366933188,29608612631258501,360696387794946244,377305648376849,29233467808367857,29234462562404449,72290829387802946,14654808031887556,36372218893074820,7518421419411662,18034756038641857,14767508633905346,21831898959857954,375124554275328962,340501085964484,357163043550069747,101371055942781120,11196649133623490,14579663111553505,14579667314952457,14617219815028800,18260255512332290,1279825507718016,114886907560947,77101644064414,14589080538826801,68620070263219490,527595950504544,151871490294770,14617219815023862,360697158404568768,126468749436578410,113499965334579,76726699131409,75971413676012978,14436026850208034,7331310309888002,151871490754570,1242237506717330,123927081806556148,73456340153071392,366263340808367057,353488339456230241,15217736964751978,72929544719173634,72898375899442481,353481684657044064,14579263367046149,11046302479190020,3682117283106826,113500689925057,7327395797631504,77534175560162,759699064056820,73424331973224434,72904128108001152,759699058752000,75746040754480624,75745991407587840,346305353939292864,36308248765364928,346269370904699909,566720716751139,1290808833639028,359200121661739058,10821235107005953,7289835695912832,3907918280107106,360700692796016688,25249026658401962,346279546755542309,10971186519412608,7365041598220225,360695996244435456,360695996244403493,18335709845628002,75821490851245346,527405761678938624,375123372242420929,7289839690066945,114287053916545,18560834504478768,375135512891521632,527857416105196224,614506104227818]
def tc_r0_g16_1 : List ℕ := [360703016617955378,65076730478498304,14504925838685473,360696762704471137,47190914110596292,7368123686976096,759283380504770,15217595251164049,21880836225959330,360706612653075462,367913524689045520,353494624593825802,75937019625610,10820860163859601,346280313078453120,54254650949430144,527404978876036800,375123372153947329,36295716504610178,115069811696833,25699585460686896,75971764039546464,75971731461640704,14503731655615755,75746044577433697,527404978706167680,375123372153947329,360695580492819554,11046351485620226,14561728860852000,36295712344590529,14503727325717769,353518470153004225,14586308194222089,122864153804605447,119179627956067104,75971480138224512,7371246562638624,375124154826738147,367949388773984260,14561729116028929,18034755868772545,353488329909089569,3757253877163020,759690898764434,375135190895324401,3907609911562944,424036271091]
def TR_item_r0_g16 : List ℕ := [tc_r0_g16_0,tc_r0_g16_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_g16_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g16 (decR (unp9 TR_item_r0_g16)) = true := by decide +kernel
theorem item_r0_g16 : J0L_g16.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g16_chk

def tc_r0_g17_0 : List ℕ := [10895996714582112,10896143439679493,7329744368944609,10971174375032833,360695584565323873,12703384453644769,11121463530906642,353484848387948641,7290247293674593,7327396098455136,353481685081620581,39676435468517477,7646769430834181,10895996672165760,375126503142557381,7292966642132065,7329744371824224,680225098982401,36148953326958099,79482531492961,76318885389843,10971141419934868,79066819658213,75972690847249,367912643916211729,39977014478349797,379649843536993,7590809973925012,353481684702967488,677097803658721,65304711952082068,7629540265576224,7327396094911589,36182978914996233,39977014414653024,10820851928312833,526690328403824641,367909476663951461,376906030359653,376519067219090,36145814157075601,7590414857057449,7630323019826784,353500471269458021,41555836921577957,39751734756271105,353481685084274789,36145830453027941,39977014078891009,7290230992413793,7328178856244832,7289868310815845,10895996672566277,10895996717237093,75939906170977,7290230986257554,375126539791205857,39751735155729509,353481685084274789,7590447217124453,7627974746457984,75936085337089,76351503873169,76318885389458,39901869330637972,7289831918960737,7329744711562848,7290222828959328,11121463870654465,10820851924764673,527294617417469953,376514781512641,375126507261011089,1353400533955681,679926106084451474,122712942852451604,14504118622829569,7332516210779329,360698744135798794,375123408759830309,533904260884079717,349874143278688222,3682105087887408,346269786487898211,7291397095686243,679926099799780224,122712942852451604,14503739470101505,752243107037281,10895996672124052,76718629454016,360732363922815025,14504933991932929,7329744113946625,77501429724768,10895998643288113,3606976432996320,226640995937426,677097803695252,75935748695185,353481701008638097,113499985867584,7291433996283029,360697545452971009,65001389155209221,7290222828959328,10971178197092353,36445993730703841,7630323023766529,151399454410957825,21680042607571800,10896001172777473,11121431088983329,371665963574120449,75940076021861,10895996672575634,414078957462720,10895998643288113,375124159072590816,115065481798849,353487946804200340,79099433680993,36148961480648211,36485123765059585,677097803695201,353481688775402641,36145814145574369,36446393133283200,39977014078909441,376914184086625,375126509218931860,75939821217889,36145805991883921,39826724919031392,39826724583297025,36485123765059585,7293378321338209,11121463870645249,353481684741882817,7292966642132449,11121463870654465,367915771296516097,7590447386994149,360695584820081761,79066819658209,75972605912596,7289835865777296,151399454407428114,11387560430859096,11121435056581633,678119519515424928,353484828469898516,10896001003367426,360732362078159113,151341660791525377,7364976330571896,7327395882565730,18109904691668161,375124554274424929,113499965795333,7364197600994450,353484946191762545,174709973315340385,375123769648561153,11046295680427106,377696942318593,367909892078469361,3606968279262049,7403323305885842,18034878175331441,94101993179233,346307701446273175,7302355659643584,7364984436536928,113504296131168,7290239136878640,190993113907298,189427471819921,39977397215594548,7630327270508549,151399454410976257,3644911669146456,7331733453445874,115848281839296,360732363922815030,1203129385537537,114286714382302,11121431126999382,21868303904271457,678107386536113760,400671805537992980,375123769606471777,526728679372864513,94101993317474,360732362078159095,76718503415809,76327040010385,225446558966929,115500420979762512,7329744030744579,360732363922814979,375123769648551937,22844814630331491,7329744071889408,360695996244426336,21755187336619105,3606960210923523,14428973870982292,353482100454578688,10971524580700992,18335330846848992,18335326831902817,115848282051072,360695996244412561,11121814055789761,11121431084545632,382337457090531936,7291812806164417,114286714638337,3606976432991377,21755970137751698,375130049927970913,346267788952043617,7292962611265633,353481684699465504,353482100454583297,533944919465063232,75935960137873,7328961652949140,7289848183961280,3907571901544032,375130049927970962,10895996714582113,414874029007969,75939906069652,36145419025130640,36145830453034853,39826724919031392,7646769091104769,7630323019826784,39751734756271105,75940075975781,10971231110968465,10971141463278049,75972605912549,39826724582827540,36485123765059585,677097803658337,353481688775402644,36145814151767521,36446393133283008,39977014078909441,7293378324833377,75972690847273,7593932868167185,36182978914567776,376515076589569,360698715681334420,79482531492961,76318885389843,151399454410515604,11312415683048280,530371638672721925,526731806457594001,94101993308259,10895996716352022,526727892838519488,7480033526366211,360732363922814992,21719188630738945,7290222831166465,21905477042798691,10971145750717733,115065824633857,7439342348805268,8417025174924784,7443268539102816,389551352880370560,375123769648524293,77535149663331,367912627693692050,113499965804545,27128444406976562,346269753873321985,22844816754720867,21718038869835264,10971524580700992,25549226636687424,7480033567511040,76058053263361,77501430604945,346268180248658257,21717627275626368,353483665972356097,346268196556111971,7328190827607936,375123380138173441,151341921624941573,533943354059882616,75935875203217,113500007793172,375123779671246994,375123380223550657,717010212239136,353484819806561428,79482531492961,76318885389843,36482775151518868,79653848237856,7590801820198420,353481684702967488,353481689030280673,75968402522209,76351503873170,36485124104402066,7289864153902081,7327395755642889,7290222832498272,36183761672785925,39977014414653120,10820851928312833,353481676546166785,527028473188717152,414861759480289,375161723122968722,375126894409105253,376906034340865,7627975128613012,346307705479116384,11121431319000864,375126894409540609,414078957020161,367915770998784148,3907535465917441,360695996285976723,375160936293107717,526729462130598913,39751579876589669,10971145580853120,714658330017889,115066164372532,375130025428755603,3907535507919456,41556252333441171,76343347040257,133532262045517873,39977046753560256,79482531898369,41556252334328210,375123763380151297]
def tc_r0_g17_1 : List ℕ := [7630323359966209,902532301862496,114283105321106,353482075996923026,360704194901397513,1882940175452161,353496595828101169,353482075993853953,113500010446949,375126894394057873,115852229752512,353481684743651475,7327399831621641,114287053948608,375130423011889200,39977413565055457,151401024083630688,375130506580116600,8567365631754245,375130421219833440,375160936332460517,9033797799797761,346304572343138316,72816055956808897,360732363565414272,151399870162560001,7326616988501112,82980610376652,11121504344211601,714657990279265,353481684741882769,10896387973604361,375126902551775233,353482100497023077,7298443841852545,7326613042496457,11046290158826996,39977018150893440,360695996252370624,68607232296625249,11046286549946976,65001405496693632,353519252995659360,360735493365891553,115848282931301,375126509219401778,353485207024985098,375161719050888197,526729462130608129,39751579876589669,10896000748190592,414861714372192,115066164381748,3757661388776595,115069811697170,683818395538968624,346271115637271828,902529415047265,367909892034711600,375161719390626817,9033797799816193,346304572343138316,7966533713448961,375160154210806657,115848282051072,346274052943074290,7296876376339968,11121435246772236,75939821139648,353521597914906769,11046290498961409,353521597914906721,375126902547789408,527030823879194304,7627975131267553,79653889774272,1541250218852497,10896001002943633,360733927850312833,115848282931301,376518982680626,10896388011197329,39827124030965772,375126918855699457,353482100454608737,353482075993826324,3907567741077505,367949388776638514,151401024253771777,10820852688826488,375123755212749697,375160154210809632,360695979940958209,7290230983123969,353519253250463328,346268196556111973,41556244179719040,360695971783692289,3907604431512673,414861714809905,115066164381748,3682516644504723,360735493322990641,11046701922928320,46010880]
def TR_item_r0_g17 : List ℕ := [tc_r0_g17_0,tc_r0_g17_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_g17_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g17 (decR (unp9 TR_item_r0_g17)) = true := by decide +kernel
theorem item_r0_g17 : J0L_g17.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g17_chk

def tc_r0_g18_0 : List ℕ := [11196576044679264,10820888530269696,1468453870056960,28971431738459665,15180413195814917,36233872443887620,36182979256039296,36182979256924032,346307701573029985,11121430979262240,21757535948999041,7515681537125473,367909883887629409,115069896631777,360699110968578096,3682105213086817,375123378184694832,7515681537125473,39751579831504993,10895996672788322,346267813372536005,367915754652880901,11046290413667811,14804312438458849,39676439159682433,226261931669376,39751600214993043,3606960380811265,115848242906260,302152787952147,527029255858913812,76718887797217,238773826630804,7455017890464916,39977046690707328,7289835865777345,10971174290098188,21755187674592960,7627975086161769,375123755209181283,14729561025693889,360698736024945793,144410214433583713,353481692898263139,7327395800285285,382340423351117185,115852229752512,65151287393550483,10895996842030249,11121434991576576,752637925795010,378863052226801,68832980374947895,10820856255178921,133532262045094082,76718906390208,36148582671280276,10896001002925156,77501557113001,72254806137972244,7364976282810240,7327396477109091,18109961767830817,12703783859785825,360698711605383269,7366174796169217,526727892668645665,7518812564745313,7292179808833546,25323857557669057,29235816039481445,112717591511137,7328965261814932,7441295089886217,376520855685125,114283698978962,367909500743829748,7646773332944356,375123755213171713,28933867348208649,76046525702752128,36446384983108706,360695996247057506,76522857730560,15219942891070612,7289847842448673,360695580553004736,39977050680861898,680253465904513,12703384452759699,11121467521508554,36184544684951232,382337304634630848,1393312942536480,115848242906258,304501104719379,346268376022155412,7628757549318244,21717627275589504,389557442019271777,115852229752416,18560826348512403,36201806124922464,39676439244580225,36146209936651968,375160153574675136,14804722074763109,12700669135168610,22920726168216961,7440121075728865,36409196298830977,7446421823597569,375123755213171713,367946261902402945,7346259401684065,353488329902416901,360704199064080385,21831897600009700,36409196298830977,75974475820033,717006262764051,11121431170378899,22920726168216745,28933084420531201,39826753456223329,10820884716212065,7292184054216576,375160153575559968,7518812564733793,7515282085885632,353483682284685409,346270944745866341,7440536786217985,3606960380783617,7346194342133812,7515282085885824,7290419325272161,39751649052341856,32612828875274112,7441311396916325,75941864441857,942440845934738,367915762806147314,11046290413667812,713875190695777,14543639863493137,367911042177761666,10896013106971585,375126886240337765,36221757955541004,32612861448585601,346270958670988992,367916154097029121,3832390380561697,451292523135123,346271749593966096,43997250353781223,14886301215545856,346271747543221543,43771816110348775,29311744692631202,65155992481990662,46890371987237472,22170881194721857,367914227905069158,22175153115992646,50577164907660486,678143777170784837,43735914635590962,50652281804821060,346271735823096387,367914580432616550,534322209124832064,50652273651066526,36633065071860291,7667169969503334,29387674997950470,15106500426672960,454831288473798,360699519168526032,367913439288558150,4057865394417319,22175161270638480,43363269117822150,29344024534224384,23067876309111366,43515927277228999,346271703127649954,455597989190119,305691384315314,43363982529037010,47023469513216064,43664969167257606,454040882989633,305292361026001,346271735827483870,21947020074270726,530221740091942467,155019172212391,43664586451284766,43514365747456512,677917976003426,396769380834180433,46965524548119847,230976866751552,346271703127651102,51176753643995142,43588699412595555,43510774038714048,47115814552012806,48781114848940519,43664630951762310,14916232950999552,3982728800342599,29311564039296912,43664586451716102,51175982685547008,23067876224158275,43588699380732871,346271735823096388,46965525224942694,14886120732982562,93630771618997251,43773202291655234,14507674279871045,382341964832871074,29387674997950470,36521179628645184,51175979039932422,43588699412595267,43510774036059840,54329702188124166,4057869805747302,7669876669781904,54104267777458182,353482484281381443,23067876309111366,346271703128080327,65228796847872487,360699535218041863,227077474287268,3832443461210737,493138048942705,683390101580407,70421195934231792,678108609769881609,50801804252928486,29310414931865088,231304934836809,7444842468573406,51080824657281601,22174786706135617,59137355088479430,46890371987187270,46890371987237376,490789649954304,346271702700359383,7745987713406982,155377429245609,43363265301063454,29311193038514688,488441376147462,50836987924522512,396770188052671494,488441458898406,305316822206933,7519228579152094,360736276291781185,36523527900135145,7669485886417728,51211149709990375,36600588268554819,14885717117681670,47115806397391878,54104267432038560,56023545110653920,43514355128795239,346304570796694084,43472019878674277,346271747628128646,18109933910115840,456384653089347,527631978297084819,46965541026318921,375128093166266880,68682348766557039,36633848082693318,3907576069558855,29311564039296913,65080073215051782,36596324374571616,23067876139646982,43588699380732871,7444826157598564,454843428821569,36600604576939152,367914555966504966,534322209124832064,50652273651066526,43514321247876579,56021196497546112,22174771497468295,7669469488601289,43738548399489030,46890372110156356,32612869982799360,453274475987527,51080824662590068,677917429323552,43363265300997745,305328537257472,50404962457368626,7444826157598561,488441375723905,50836987924522512,7627192418184199,367914572276230656,568282665876288,346271777778789271,491572490029254,305292361026001,21947020414471390,360733145264161347,14881840532389609,7669469489605440,51211149709990375,36600588271209027,14885717117681670,47115814551118857,54404846594920608,56023545110653536,43363242106749223,346304570796694084,43472020133478245,346271747628128646,18109958371296768,531529400900163,382341597408203379,54254557186880367,375127310749059653,532092008494087,7703902679390835,346270968867576103,353482508401104384,15403711758805824,21867912869548614,10820885090402886,51025648897327785,112717552642848,564368623000464]
def tc_r0_g18_1 : List ℕ := [47416384972339251,50649166737994634,47266107865749892,306121618100928,43736648665625374,51177878469476929,43588699412595267,39676818228374208,43736611968572257,43849309136822976,4057869805752192,50577527669757844,39676435512791619,46965483950298624,50737560907088262,29083373919433610,7627195979717188,455589708006057,346272110305312178,353483259089780837,678146125530857862,500]
def TR_item_r0_g18 : List ℕ := [tc_r0_g18_0,tc_r0_g18_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_g18_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g18 (decR (unp9 TR_item_r0_g18)) = true := by decide +kernel
theorem item_r0_g18 : J0L_g18.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g18_chk

def tc_r0_g19_0 : List ℕ := [1093513099346208,14544422578603152,346267792985564451,346277188118827010,75936085364737,21868699783800144,376522890559489,526954892425889236,978455521788289,21717655774691472,21868699783800289,32612857411590241,7329744072769633,76335195967492,25549638250834996,10896017055561312,1164743722009057,301957355962514,14544422579709268,346267788910479651,7293378321727491,7292579259156486,226229656500000,10820852309164176,76335195976708,11196991418969141,78304741696873,11121443060327570,25474081823516160,346267809547840681,7365759297647617,108359523456307205,7326613042495589,10820852139295009,353489512279998432,75956128607425,113500180316307,7593141939840146,353489512318899072,75956128607425,375126503146979475,11121431267688289,7476902493009408,14540508789899232,266137905079393,115069811696785,360695979939188788,79091237947396,14504110465499188,76327041364995,25699927746456630,11196575896942368,346268204666044417,346267795027092493,382337284421505027,115848578451745,22018211704194384,25248643505764224,11196575835895680,346271735355015265,11046302475632641,36145418855266272,10821235064979462,382339224668326273,11271724657044579,115848578447136,375124970200089936,32838263204521155,346272085838767202,360695580493234177,11046302478342148,11046290328793056,346304570413548097,382339224668316773,389553911369671970,21773985921395812,367909883880975363,151104955917409,115848239367316,25248643504026768,266137819264512,526954892425889233,76718548058497,7289864191475860,382339224670086245,360698328214742306,11121435161404516,10896013110509857,76335195967492,97688596149218356,11121447286734432,21754404620402980,12702218341109762,227795087158482,228577844948113,10820851924350097,7326613042495589,382377180396557280,7290230985787393,346268172094931045,353483674125650305,375123779717234785,21774002228836416,151867241805696,375123380223329428,21717623454842881,353489512280892288,360697146176037891,11046286170888196,10971259648114560,112717207549728,353489512281292852,360697146176037891,11046286170888196,367911449396094121,28933084420549633,375123378184704001,75936085327873,226225325749680,389553515997981940,367949388773099524,21774002314235905,353483266523365248,346267788910498273,28968300370907137,382337272019723328,1168661796632352,301957355962514,75935831012500,7293345751498896,7441327699485699,7292579259156486,367909476342806304,7290239136869379,3907535125745763,382338837365401104,32913432284332322,367911047909979840,7290239136869377,367948606014885987,25624367307214849,25248647834805120,3832394538852960,346278388670152706,14580078740202338,25248676416159939,18034845877394304,346268571670946688,14654807862902978,375123372239706624,526954896543909890,979246688108930,14503760239657200,21793563189725281,32763130599721154,14618002107433634,302552197189634,32763534041558068,18109904691681888,187862255272033,29063050920658994,18410479606946688,302161070877890,7630323401097456,14769856947880130,14580062434962439,346267825855317504,29045010931089602,382377180481491936,382339630404274178,263006791216132,338935269556468,14618784654443762,36296499517235712,122863250697965569,36257341034594689,32462547577602244,21830332763036640,18185061757215746,188644843192516,36148146108844274,353487955296785280,302164976093474,7591633501262066,301500596888448,346270169924370676,21829549625672066,190993073227970,360735493070407921,18260194442563586,7516060935824064,18034784320573445,18109905031416098,189432056531330,382340413162994740,190993197957316,526803820426396944,36260472062214340,375123372239707104,7455007698960388,153437050110145,18410504198160624,346272485497897154,153453316423685,14617219181543666,3606992740482145,18109900788222480,360696387963935712,32763118286453762,151080641616384,382340407214426356,563585780238628,151863632069136,367911833006997746,3757645079165956,346271303086295283,18109900700665344,18185045450218464,360698328211212553,14579663325235202,367911833005228420,526805385817734148,36407630785020100,18034759858931809,188644843192610,29063050920658994,39977022399423360,14503727328403968,21833463241212098,14769074190090434,14580062434962439,152254546500576,3907559715176884,353491493593153779,375124185404540932,21793933761850370,144485367250199424,353482475740987587,7327395885220036,376518727452866,153453354025492,18410887209682997,7290626692391616,18034784320573445,18109905031416100,189432056531332,375124185404587060,32763134678777858,190993243097353,375124179291485424,188645393516644,189427726642417,396767815314131380,3757645079110658,375126886241224947,18109957776754176,18185061757672032,360696762697421065,14579663325235202,367910267489648836,19916913197104132,36447159584968708,14654799874621825,18109908899463362,302552197189634,18335742461881399,21793563104790793,14580462049846274,79482535428098,18185066086680816,3907547525790724,32688373028290805,21792772193292553,3907571731697858,188644798965264,526803820214971637,32612841104099522,29007454652324544,32688022547672071,346307701743770400,18410479733440613,152450405360643,36258906548404658,14618002064099522,396767420026495680,377888893328160,416427529863413,339717093949680,1243802217203763,152450446491888,36823682388824309,14815287349235716,151084484034432,153441335789808,18335326708058352,19916122326667872,14815289473486851,7364980273872768,14579679422546113,14693929399835232,14580062434077703,21830332297642178,375163284691653504,360696762696066051,18034768352388194,19916122326667872,382338050617921539,346269362666490242,14540513118050786,25699520230843394,14618002022498978,112721538374114,267703335733488,190214729395441,382338847645636660,375125753044380675,360706930394480642,36221757955999586,94746479588355,21730171786970452,14657159996398464,18410488101297024,375124171261575458,153441081022658,14617219178004722,3907575896555522,14655190873983504,29045011055860896,25549224535001090,190993156531465,227391140607216,14579679418122581,14616436422869187,375124554319528132,25474089977142144,375127286028655392,14654811723056640,14729956555775136,396804972060283968,36222548874584934,353483633356591108,14805111497951247,29007870326954880,187862170337377,7292571103872241,375124187528810498,7591201568687042,346304570838221377,18109900787337410,346271702699433024]
def tc_r0_g19_1 : List ℕ := [21868731974467590,21793990837920770,7406454420209860,353482850599686145,18335334859137890,14581241069267140,3607000894200290,18109900701517968,265355147313216,452454642017335,14507241537798768,151877521105922,188644840538449,14767508632062192,14580449987816738,227036960414400,18335351384211795,75745934671104361,14805472214983781,188644843192706,21849146977084466,25549230904672128,14503727328459264,21832680483422402,14770639705669826,14580062434077703,152254546500480,3907551561449910,353483666015256819,375124177250813967,302161241189378,526803037500506452,190993074545666,10971153904453970,451659824842945,21793562765475892,375124546167570627,7290626692382784,18034784320573446,18109905201285411,189431971596675,375124177250860084,526880530648222178,346268987424313538,25549230818977250,375124546122467521,360696762699172130,18560781502138564,367947044660206176,3907579885406402,526803037542098448,18109904691686690,43435250134571616,367910275430195904,360696762699172130,18560781502138564,18335343161507712,346269355787672064,375124163068053603,32763126566191394,18260622175689408,526803037501395840,360696387838279874,43660680474553441,14615653576610688,21830332299411650,389591076271330464,227595281011296,227016407983252,14507241541337712,151877521105922,188644925473009,14767508632062192,14580449987853602,527615951657664,375127294140776787,526766639049229824,188644925472962,302161026613489,152270853949682,389551958636129521,367951737217222660,18410512370946050,18034792813592448,3832410846288480]
def TR_item_r0_g19 : List ℕ := [tc_r0_g19_0,tc_r0_g19_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_g19_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g19 (decR (unp9 TR_item_r0_g19)) = true := by decide +kernel
theorem item_r0_g19 : J0L_g19.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g19_chk

def TR_item_r0_g20 : List ℕ := [346268204666505312,375126509219374099,29013712633378177,129982455129061248,353484832083149282,353484840236876257,416427399843941,7646773333377072,377436362356608,375126519407570068,112717547283841,65001421762606224,75939991009056,346268212818490512,382337675506188385,39826761355114464,112717592396065,7646773333377073,11121463700338560,10820884539248740,7290214722109541,7480816962356832,7290239136869385,346268172096700517,353483674130958817,382337675507073121,11121430979262528,11121455461676832,39826867268666880,7364980613625001,375125133528811392,144579324515991557,376522935238755,7329744029426836,7290214675660805,28969866816800736,7290230983133189,346310049676506624,678663319237733,36371248395199733,416427421091520,375123389994353808,375123376144917697,376514991645697,346271343849612432,10971565332369505,115065526916064,4132969369150611,678659284795920,378863052226805,69058455387015222,29007450740975785,133532261705332608,76718566651584,7518433755359380,353482067843665923,7440149482884961,11121431000496000,7292995181531146,10821283987341313,714658629067969,10820851924313233,65151287730640032,28931531134293600,21721186212415493,10896000663209856,29272010391070249,36145439200641985,346309266960285797,714658628183137,396765467039868241,346267788953817600,112717207551841,68532018284593680,379645769341536,3832390377907634,714658627298832,414862054124785,396765467039868342,527027688902099329,36295713153221089,375125720682972768,3607355582595077,7329744032744595,7440129993867748,346268172053357667,360695580493280257,11046351400704005,112717207549728,389554298670818837,367950171530889220,10971284449489921,11046290498528425,346271335698576866,32462578024492033,76335193313281,36145431045144724,3607388197069925,382343546229433488,117418170005088,4132969369150611,678659284795920,378863052226805,40202872227661878,7591205768574121,41556219680968708,23146160411649409,36145431046914529,40052162813769216,32612865565372513,118196556300385,75939991437362,10820851924976784,346267792900670976,86943264385655813,367909476279132864,68607195605779968,39826814272068576,115065480946368,526727110250594839,7455001627459685,36145439157302880,346267825940215296,7328178813764065,382377963154347168,7518812564770657,36145439157302976,346268172096700517,353483674130958433,382337675507957857,41556244179719232,7292179978702849,379651883286533,7326613038956688,7291409280284160,65000998151848037,75936126472992,75952183542673,367915738643104274,7346190096313345,10820888530269696,7327395926360065,367909476322443653,79449958121569,353483262784521360,7328178814648801,12740948672943264,375123787828088841,360699102821892097,470017]
set_option maxHeartbeats 0 in
theorem item_r0_g20_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g20 (decR (unp9 TR_item_r0_g20)) = true := by decide +kernel
theorem item_r0_g20 : J0L_g20.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g20_chk

def tc_r0_g21_0 : List ℕ := [101086890170402857,16154555413280352,65449509915248833,37645953394701313,165769325986312033,11121430915593319,7440911943220032,678109376131316064,526691208750309332,136913739363072001,678107386546726003,21907825107379991,76718693136385,678106995412930809,7533448399366580,101969857355019072,93630364624041985,10896094516866355,7329744034052928,76897629250851,138790783881197625,153429886384129,678117268682507230,19915039874285879,353491085953889088,7292963095197697,14504689208927713,75952140199202,1437909753242590,453371511400702,30669216652617886,151341531875260417,109784911121870024,29011523017916257,979255656658945,7289882323255441,16154555349579648,78288773981474,678121231393826782,172983366333038806,132294491781144,10896094687677406,7289864155413312,14578882092269665,15489977593761891,172983266882712384,678107967061819512,86209185485492,678121231393826782,678108627683574260,152694675219654,158555450921325214,15403109111857259,77672233320289,172983217871860510,7895661518112867,117073951659528386,165827246766962691,76889475523992,7456534398205150,7441686562231104,65449509914557248,678107778003487009,375134509804299750,8659633121934144,678107778011605824,383746836538854,167493861347476,678108748037881054,30507202330086743,14504689208927713,75960207231266,678107508843923518,136913928237418284,36593926884163683,451692456523777,30669216652617886,158555427665098753,238137580201059,14595285440775328,7289938549997668,678107011635624768,14805113536816998,109935200621067072,242638608715777,678107957126411038,136913928237418294,7531679146558563,14578882092269665,18335343267671139,37645953227062080,161353933268069,174935407986102334,50346999395923969,79101087252581,678109353450209524,678108731730307404,158555427901343538,14520140692964452,382337374873780324,396765110226714914,132294311294989,23084293669385374,678107013500436580,678109376131311948,7601369198995703,36593926757867328,7606041136386049,678107019889290048,21795129469707575,149764389232509025,8056909622781027,108284397230914368,375123455387172965,50346989630208001,7306244902490419,158555427901347648,7440187786592371,50347072506101954,102571015689418761,93630373190055939,124362992197168324,23201732239570947,76114871460961,7457317155948190,678107019889179456,28941792344810613,36220559787177986,678146908943333377,678107143790198901,678107027941992306,11121464037409271,93131871307875,678108748037834398,30582347077897079,158555427235117057,304501105594561,37198230036869086,50346990140700673,7606041136800869,29006834624903136,151341530332308866,172983364974084207,158555491535960088,22484701203351672,151341531875260417,678107101747544365,165769321911985452,137588467868467505,7454186145275712,37645953227021184,158555491353787200,23450624315836536,165769323454937089,7981764877661283,8057692380609001,115848238708320,11872878649355326,109784911121879234,80929327962505057,29088119129122082,7297830085469679,14520140692770817,678107011603562596,158555574413624564,174935409021204481,678107582312426304,678107029048806740,7289835610974261,21719979560318977,151863935514625,174935407985300446,151865220151297,7895661519967198,1442606310650688,236563910933470,14663385367816414,165769321912980288,7290418659950897,678107011634740032,29006834624898918,28933085534828545,158555426461443074,23368451184525423,92349128715072,678125185951511614,30582346992952626,29006834624898145,36260472108229921,7327396112578561,678107786160798528,9036139623017590,678107027962506048,14543639860838900,50347005599692802,136913756924215401,30582346948687891,76106717740899,227431907603230,678116836705741054,678107802524839014,86209185466583,23084293669376158,8209547394462818,7378870407091008,678107779950772419,16229700184975206,158555427229808642,7515414071672929,526852530238399971,678106996602873217,21718548816603093,50346998208608258,14819936926666857,8865514823482176,678110289092766721,78430529923892,75952392386206,8865519142793278,65900378496964416,22937135204939041,165769321924390057,375123405190791269,154374342986113,7382172408184030,14654025231645984,681765741720384,90188204260318,7529330872673950,393710861657381,21718434664461982,65449509933791234,15122081433664320,678107021654163721,14579043045223218,85516118692321,678118060356600157,151341530672047308,76066375320879,7595082527000638,382337302169714885,679442019563521,151341538654349374,28941792344829136,50346990649423874,375123381748826227,678110289092158563,9034574109226470,227196041232579,172983226108706014,8209547394462818,678107794371117792,65449509999307895,136913738769414145,678107028111870355,7302380184531477,375123404692002624,14661224459421985,158555426805135362,14729177934102625,1062186028397376,90188204260318,7529330872665310,73790576920493664,172983226109054981,8865515926665218,15403109072246592,36147950247764834,28932309834577921,12701934741160037,8433416119626340,73715432261138016,21717794087249377,152646693304323,174860263151716318,88622688651649,8651805542951710,37645953223491456,7895661519914592,452444192833731,93630372420577438,526851739326883320,87848084579441,678107410997326993,28933090024891509,162984678672673,151341538739144350,37645954338207761,8640080584602432,136913738851694593,392145346077988,678107794352505361,28937829633509495,101969857454782466,7533244661686080,382337269639741609,411192885329068322,132310618748941,7606041136921822,7366551818010724,678107070321721733,14804315977412076,678107011557749568,28934812754528358,21719971406592001,483333498518962273,7454186145275712,678110941649599296,21724838907358484,95432264306076480,7291397655705601,127589789776704,678125185951491742,174709973658608946,36593927113291777,14583544073275777,136913755228378944,19914208109199475,37645953239558976,36146197642328065,26300671012878340,15403109071223616,22785280193701154,7455580500667200,14578987920851041,37645953223523136,153428784887809,151341571099211422,28934765868810360,158555435388844033,43359360932708465,37871387487433536,77501604068160,14520140693204638,161353933268353,151341555131516158,14804893608247402,7440129362359104,7515274187151168,12248619732744193,1822243841233728,678111300325077790,7597626318925076,165769330074531841,90171896786306,7374344842665022,7981764875007241,7516056691924800,136913756265068545,683667789643579498]
def tc_r0_g21_1 : List ℕ := [151341530330568982,7981764875007183,7591209592568640,678107184473899585,7440129226802614,117149096499379008,94101993216097,7440157721587966,81154762297998144,14663385367842914,151341530331626304,7290418661720367,7440911954703168,14729177875912512,94101993220704,93630364015502398,228705754742990,7458099913665310,15571384403862697,7440131050242148,9033791348782276,14504118631381824,165769330748700673,76865014361392,678125185951364350,94101993216306,50346989276783688,7440905569370313,16154555446121280,678107143535395108,7606041137695031,353481735487684777,190992986514913,151341554876655262,678118027741692202,59287640656684236,75937289877505,7590801820264702,227032548236160,8055344107332574,151341530605894538,678107102257152103,21882099839543060,80811418199137,7364976327917713,50347113444606147,138790783881197577,152647128594433,7895661519082750,93630414630224068,102796449765636110,14510152206017378,10895997201168385,21795116475589733,108732884665070400,174935409013241857,65449510085274432,453233172068354,30669216652617886,151341531875260417,87057173081288,151341536445963934,22703873383600327,353481735487684707,28931523235292257,238145733937345,617579589584542,678107957126411038,136913928237418294,15120515917661283,353481735487684707,7515265778427361,8865514903993152,161353933268258,174935407986148318,158555436243499009,157391221976257,8276081806607326,1442606306227008,984097600093150,151341544601331358,8276081804808293,73715432428371936,15837563256256513,152646790625282,7606041136875166,7590517031633092,526852530238418020,73790576922240385,152006194898021,50346997596483550,14729195879203017,678106995423574848,151341678623786229,174935409020319749,678107582312426304,678107787600210261,678107794309162964,375124937587172852,79067121334273,174935407983521854,50346991242196993,7982547632796773,678116559308208000,158555427901343538,678107836092579950,22937135206672236,7607606651514025,375123372412271424,153429123741698,14731509843524830,50347006871943170,136913797692850281,138640494638610451,174935408838064129,678107582312426304,37645953310173046,375124962045699457,678110305399612897,29537348887619046,528371528564930,9032225828956414,50347023753609317,678107786453581925,82246474165365,678121231393826974,12700320473088214,138490204789306176,172983242246648834,172983217700717677,7590443648090213,79229595170688,21795124630369054,7455580509532992,678107003404907328,678106995244822374,115848242243637,8647108996250590,1294665078509665,678107166214847710,86991943248693,151341538654210846,14729227305025739,1062186019577664,236563910933470,14588240632501918,7365043463454985,14729194186896192,136913756265068547,77656437015653,158555434359170014,7606041135925355,375123405190791361,43671019057063009,678107802481670976,90122974407285,394493619446932,65449510086915742,43434626204584225,678107802481670976,22785280195481868,7455580500667200,678107003408446272,79229595166566,153428766502558,158555426120414878,678107802506232303,158555533135382133,136913740298237953,7289898290970727,36450665689964352,8865514898634624,153429451094018,678117268682507518,19914999105650999,14619567327703872,14560086667769860,50346990140700673,151341538484302949,678108561013454021,90074052045236,678125185951473886,169254894781746,93630380490134494,78294038151365,22634990698246942,15403109072108352,73715432173551457,29009803452069890,678108676605935905,533912198282487762,678107011552471198,73715432173545908,36220559971203074,165769326240998497,21718406217480207,165769332035991561,678107410997290096,21720787267683287,172983227825829897,58686482783020235,678108560862099458,678107011613323700,36148594392181269,7443414880634981,169254894781825,93630380490180574,78416174186702,7458099913702174,7440708114938688,678107802558624576,7591217745209014,678118132977514368,158555491435128294,77625432539352,244204123882270,77647772346622,50347023583740052,16248469899027941,678108577170520896,7516227662531916,23443595903314752,132295088093188,7590801820292158,14578904817598561,132295512766468,77509499491294,158555426377025182,11121430915593323,30150248237853793,95357119553786688,92349128715072,1137330762036286,526692040430545150,78293294069761,7590801820292158,50346989442671713,7440987021705417,16154555446121280,678107184728703652,21800758259241234,16154555441642304,151341531445278724,37645954768189453,678108365249835840,678107794308296660,301378400659302,78290135730238,75968699887678,7366616877957364,7291462787334339,678109475671179459,678116559308204364,151341564641478450,172983341022511219,132294491781144,151341538739191870,21717623284549930,678107386536579075,101969857349564373,678111716354439170,94085685718295,79141940822161,678109353535144180,678116559308204364,158555427901343538,12700262547654062,138490204793729856,151341554877539810,678107070151852335,7533448399366194,101969857362096960,93630364793911297,7292970889749619,375160937497638913,117149096494015681,168276625357632,8280778350802078,39751655165853793,81154762292639616,153429451094018,678117268682461342,19915039874285879,7365791663649600,28987894979573764,10895997964695553,22409556455532005,15109557309729889,678110925436941120,7527952721924374,23443595895352128,109784911124512609,81004472797022401,113500052038753,43362557448487060,124287847554825024,678107078305579108,678121182471398711,375123389902555415,7627975103821825,158555434958862339,16249252654181569,136913739026125632,151341548588826739,8433416120288559,375123372412221024,678107802462889059,15109557309722132,101969857618670400,138490204975773697,8658067608990528,14578987920851113,7289897271754851,678107386537021539,678108193755118005,86209185486453,678121231393780990,12700401925423221,678107019800834880,14729177875720524,10896112690200677,117149096493135744,172983218384812035,16154556894296067,1822243843980096,151341536445854494,228573684016239,39751614142414996,678107843736698977,101969857351305333,678111716354439170,94085685718295,375123408759864286,678108568930007042,302331872693094,244204123946206,12703547227550494,37645953308596032,151341531112617986,65449510043517039,136913739865602050,19]
def TR_item_r0_g21 : List ℕ := [tc_r0_g21_0,tc_r0_g21_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_g21_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g21 (decR (unp9 TR_item_r0_g21)) = true := by decide +kernel
theorem item_r0_g21 : J0L_g21.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g21_chk

set_option maxHeartbeats 0 in
theorem rf : RF mm TT true RR base.toFinset := by
  have rok_0_0 : rok (294921, 3) = true := by decide +kernel
  have rfe_0_0 : RF mm TT true [(294921, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 294921 3 0 262145 32776 ones_lit_0_0 RL_lit_0_0 bz_lit_0_0
      (fun _ he => by simp at he) rok_0_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_0
  have rok_0_1 : rok (6336, 3) = true := by decide +kernel
  have rfe_0_1 : RF mm TT true [(6336, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 6336 3 0 4160 2176 ones_lit_0_1 RL_lit_0_1 bz_lit_0_1
      (fun _ he => by simp at he) rok_0_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_1
  have rok_0_2 : rok (328000, 3) = true := by decide +kernel
  have rfe_0_2 : RF mm TT true [(328000, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 328000 3 0 262208 65792 ones_lit_0_2 RL_lit_0_2 bz_lit_0_2
      (fun _ he => by simp at he) rok_0_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_2
  have rok_0_3 : rok (405504, 3) = true := by decide +kernel
  have rfe_0_3 : RF mm TT true [(405504, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 405504 3 0 266240 139264 ones_lit_0_3 RL_lit_0_3 bz_lit_0_3
      (fun _ he => by simp at he) rok_0_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_3
  have rok_0_4 : rok (5125, 3) = true := by decide +kernel
  have rfe_0_4 : RF mm TT true [(5125, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 5125 3 0 4097 1028 ones_lit_0_4 RL_lit_0_4 bz_lit_0_4
      (fun _ he => by simp at he) rok_0_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_4
  have rf0 : RF mm TT true RL0 base.toFinset := rf_append rfe_0_0 (rf_append rfe_0_1 (rf_append rfe_0_2 (rf_append rfe_0_3 (rfe_0_4))))
  have rok_1_0 : rok (28115776, 5) = true := by decide +kernel
  have rfe_1_0 : RF mm TT true [(28115776, 5)] base.toFinset :=
    rf_entry_lit (RL0) [328000] 28115776 5 0 10747968 17367808 ones_lit_1_0 RL_lit_1_0 bz_lit_1_0
      (rf0) rok_1_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_0
  have rok_1_1 : rok (23091904, 5) = true := by decide +kernel
  have rfe_1_1 : RF mm TT true [(23091904, 5)] base.toFinset :=
    rf_entry_lit (RL0) [6336] 23091904 5 0 6295616 16796288 ones_lit_1_1 RL_lit_1_1 bz_lit_1_1
      (rf0) rok_1_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_1
  have rok_1_2 : rok (439309, 5) = true := by decide +kernel
  have rfe_1_2 : RF mm TT true [(439309, 5)] base.toFinset :=
    rf_entry_lit (RL0) [294921] 439309 5 0 266241 173068 ones_lit_1_2 RL_lit_1_2 bz_lit_1_2
      (rf0) rok_1_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_2
  have rok_1_3 : rok (22041621, 5) = true := by decide +kernel
  have rfe_1_3 : RF mm TT true [(22041621, 5)] base.toFinset :=
    rf_entry_lit (RL0) [5125] 22041621 5 0 5246977 16794644 ones_lit_1_3 RL_lit_1_3 bz_lit_1_3
      (rf0) rok_1_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_3
  have rok_1_4 : rok (360811, 5) = true := by decide +kernel
  have rfe_1_4 : RF mm TT true [(360811, 5)] base.toFinset :=
    rf_entry_lit (RL0) [294921] 360811 5 0 262209 98602 ones_lit_1_4 RL_lit_1_4 bz_lit_1_4
      (rf0) rok_1_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_4
  have rok_1_5 : rok (30306304, 5) = true := by decide +kernel
  have rfe_1_5 : RF mm TT true [(30306304, 5)] base.toFinset :=
    rf_entry_lit (RL0) [405504] 30306304 5 0 12849152 17457152 ones_lit_1_5 RL_lit_1_5 bz_lit_1_5
      (rf0) rok_1_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_5
  have rok_1_6 : rok (27033625, 5) = true := by decide +kernel
  have rfe_1_6 : RF mm TT true [(27033625, 5)] base.toFinset :=
    rf_entry_lit (RL0) [294921] 27033625 5 0 9699329 17334296 ones_lit_1_6 RL_lit_1_6 bz_lit_1_6
      (rf0) rok_1_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_6
  have rf1 : RF mm TT true RL1 base.toFinset := rf_append rfe_1_0 (rf_append rfe_1_1 (rf_append rfe_1_2 (rf_append rfe_1_3 (rf_append rfe_1_4 (rf_append rfe_1_5 (rfe_1_6))))))
  have rok_2_0 : rok (32471040, 6) = true := by decide +kernel
  have rfe_2_0 : RF mm TT true [(32471040, 6)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [30306304] 32471040 6 0 14946304 17524736 ones_lit_2_0 RL_lit_2_0 bz_lit_2_0
      (rf_append (rf0) rf1) rok_2_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_0
  have rok_2_1 : rok (31388672, 6) = true := by decide +kernel
  have rfe_2_1 : RF mm TT true [(31388672, 6)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [30306304] 31388672 6 0 13897728 17490944 ones_lit_2_1 RL_lit_2_1 bz_lit_2_1
      (rf_append (rf0) rf1) rok_2_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_1
  have rok_2_2 : rok (32441280, 6) = true := by decide +kernel
  have rfe_2_2 : RF mm TT true [(32441280, 6)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [28115776] 32441280 6 0 14942272 17499008 ones_lit_2_2 RL_lit_2_2 bz_lit_2_2
      (rf_append (rf0) rf1) rok_2_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_2
  have rok_2_3 : rok (29197152, 6) = true := by decide +kernel
  have rfe_2_3 : RF mm TT true [(29197152, 6)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [28115776] 29197152 6 0 11796544 17400608 ones_lit_2_3 RL_lit_2_3 bz_lit_2_3
      (rf_append (rf0) rf1) rok_2_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_3
  have rok_2_4 : rok (24141536, 6) = true := by decide +kernel
  have rfe_2_4 : RF mm TT true [(24141536, 6)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [23091904] 24141536 6 0 7344192 16797344 ones_lit_2_4 RL_lit_2_4 bz_lit_2_4
      (rf_append (rf0) rf1) rok_2_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_4
  have rok_2_5 : rok (31359005, 6) = true := by decide +kernel
  have rfe_2_5 : RF mm TT true [(31359005, 6)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [27033625] 31359005 6 0 13893633 17465372 ones_lit_2_5 RL_lit_2_5 bz_lit_2_5
      (rf_append (rf0) rf1) rok_2_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_5
  have rok_2_6 : rok (29196315, 6) = true := by decide +kernel
  have rfe_2_6 : RF mm TT true [(29196315, 6)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [27033625] 29196315 6 0 11796481 17399834 ones_lit_2_6 RL_lit_2_6 bz_lit_2_6
      (rf_append (rf0) rf1) rok_2_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_6
  have rok_2_7 : rok (24140823, 6) = true := by decide +kernel
  have rfe_2_7 : RF mm TT true [(24140823, 6)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [22041621] 24140823 6 0 7344129 16796694 ones_lit_2_7 RL_lit_2_7 bz_lit_2_7
      (rf_append (rf0) rf1) rok_2_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_7
  have rok_2_8 : rok (507375, 7) = true := by decide +kernel
  have rfe_2_8 : RF mm TT true [(507375, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [439309, 360811] 507375 7 0 266305 241070 ones_lit_2_8 RL_lit_2_8 bz_lit_2_8
      (rf_append (rf0) rf1) rok_2_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_8
  have rf2 : RF mm TT true RL2 base.toFinset := rf_append rfe_2_0 (rf_append rfe_2_1 (rf_append rfe_2_2 (rf_append rfe_2_3 (rf_append rfe_2_4 (rf_append rfe_2_5 (rf_append rfe_2_6 (rf_append rfe_2_7 (rfe_2_8))))))))
  have rok_3_0 : rok (29197179, 7) = true := by decide +kernel
  have rfe_3_0 : RF mm TT true [(29197179, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [29197152, 29196315] 29197179 7 0 11796545 17400634 ones_lit_3_0 RL_lit_3_0 bz_lit_3_0
      (rf_append (rf_append (rf0) rf1) rf2) rok_3_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_3_0
  have rok_3_1 : rok (32472000, 7) = true := by decide +kernel
  have rfe_3_1 : RF mm TT true [(32472000, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [32471040, 32441280] 32472000 7 0 14946368 17525632 ones_lit_3_1 RL_lit_3_1 bz_lit_3_1
      (rf_append (rf_append (rf0) rf1) rf2) rok_3_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_3_1
  have rok_3_2 : rok (31388701, 7) = true := by decide +kernel
  have rfe_3_2 : RF mm TT true [(31388701, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [31388672, 31359005] 31388701 7 0 13897729 17490972 ones_lit_3_2 RL_lit_3_2 bz_lit_3_2
      (rf_append (rf_append (rf0) rf1) rf2) rok_3_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_3_2
  have rok_3_3 : rok (24141559, 7) = true := by decide +kernel
  have rfe_3_3 : RF mm TT true [(24141559, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [24141536, 24140823] 24141559 7 0 7344193 16797366 ones_lit_3_3 RL_lit_3_3 bz_lit_3_3
      (rf_append (rf_append (rf0) rf1) rf2) rok_3_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_3_3
  have rf3 : RF mm TT true RL3 base.toFinset := rf_append rfe_3_0 (rf_append rfe_3_1 (rf_append rfe_3_2 (rfe_3_3)))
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
    exact ⟨item_r0_g0, item_r0_g1, item_r0_g2, item_r0_g3, (exN_ok 1 J0L_g4 (item_r0_ex4)), item_r0_g5, item_r0_g6, item_r0_g7, item_r0_g8, item_r0_g9, item_r0_g10, item_r0_g11, item_r0_g12, item_r0_g13, item_r0_g14, item_r0_g15, item_r0_g16, item_r0_g17, item_r0_g18, item_r0_g19, item_r0_g20, item_r0_g21⟩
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
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15994945 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hM, _, hs, hR⟩
  exact PEqualNP.Outside.V_meta_123832__k10.Inf.lowR C.size (by omega) (PEqualNP.Outside.V_meta_123832__k10.Inf.bridge C hM hR)

end PEqualNP.Outside.V_meta_123832__k10

theorem PEqualNP.Outside.V_meta_123832__k10 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15994945 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15994945 (5 * i.val + j.val)) C →
  10 ≤ C.size) :=
  ⟨PEqualNP.Outside.V_meta_123832__k10.sup_main, fun C h1 h2 h3 => by
    by_contra h
    exact PEqualNP.Outside.V_meta_123832__k10.inf_main ⟨C, h1, h2, by omega, h3⟩⟩
