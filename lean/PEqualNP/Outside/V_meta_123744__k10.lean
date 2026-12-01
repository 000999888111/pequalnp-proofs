import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123744__k10

namespace Sup

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.and, [8, 13]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.or, [17, 18]⟩], 19⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11804901 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.V_meta_123744__k10.Sup.C0, PEqualNP.Outside.V_meta_123744__k10.Sup.m0, PEqualNP.Outside.V_meta_123744__k10.Sup.r0, by decide, ?_⟩
  intro u v
  rw [PEqualNP.Outside.V_meta_123744__k10.Sup.eval_eq_outM u v]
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

def TAB : ℕ := 11804901
def AF (i : Fin 5) (j : Fin 5) : Bool := Nat.testBit TAB (5 * i.val + j.val)
def mm : ℕ := 2 ^ 25 - 1
def TT : ℕ := TAB
def ones : List ℕ := (List.range 25).filter fun p => TAB.testBit p
def zers : ℕ := mm ^^^ TT
def xs : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]
def base : List ℕ := xs ++ [0, mm]

def RL0 : List (ℕ × ℕ) := [(393600, 3), (393228, 3), (328000, 3), (295200, 3), (6291462, 3), (12582924, 3), (12672, 3), (9504, 3), (10560, 3), (9225, 3), (12583296, 3), (12300, 3), (294921, 3), (22708245, 4), (22708896, 4), (371723, 4)]
def RL1 : List (ℕ × ℕ) := [(27033625, 5), (27034400, 5), (11627, 6), (14694414, 6), (14057888, 6), (14057485, 6), (14694848, 6), (360811, 6), (14798, 6), (14680526, 6), (372064, 4)]
def RL2 : List (ℕ × ℕ) := [(31359005, 7), (31359904, 7), (14694862, 8), (372075, 7)]
def RR : List (ℕ × ℕ) := RL0 ++ RL1 ++ RL2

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

def ones_lit_0_0 : List ℕ := [7, 18]
def RL_lit_0_0 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_0 : List ℕ := [384, 393216, 131200, 262400, 0, 393600]
def EJ_0_0 := exN 393600 262272 ones_lit_0_0 131328 RL_lit_0_0 0
  ((jobs0N ones_lit_0_0 131328 393600 RL_lit_0_0 bz_lit_0_0 3).filter
    fun j => !(skipJ 393600 262272 ones_lit_0_0 131328 RL_lit_0_0 j))
def ones_lit_0_1 : List ℕ := [2, 18]
def RL_lit_0_1 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_1 : List ℕ := [12, 393216, 131076, 262152, 0, 393228]
def EJ_0_1 := exN 393228 262148 ones_lit_0_1 131080 RL_lit_0_1 0
  ((jobs0N ones_lit_0_1 131080 393228 RL_lit_0_1 bz_lit_0_1 3).filter
    fun j => !(skipJ 393228 262148 ones_lit_0_1 131080 RL_lit_0_1 j))
def ones_lit_0_2 : List ℕ := [6, 18]
def RL_lit_0_2 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_2 : List ℕ := [320, 327680, 65600, 262400, 0, 328000]
def EJ_0_2 := exN 328000 262208 ones_lit_0_2 65792 RL_lit_0_2 0
  ((jobs0N ones_lit_0_2 65792 328000 RL_lit_0_2 bz_lit_0_2 3).filter
    fun j => !(skipJ 328000 262208 ones_lit_0_2 65792 RL_lit_0_2 j))
def ones_lit_0_3 : List ℕ := [5, 18]
def RL_lit_0_3 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_3 : List ℕ := [288, 294912, 32800, 262400, 0, 295200]
def EJ_0_3 := exN 295200 262176 ones_lit_0_3 33024 RL_lit_0_3 0
  ((jobs0N ones_lit_0_3 33024 295200 RL_lit_0_3 bz_lit_0_3 3).filter
    fun j => !(skipJ 295200 262176 ones_lit_0_3 33024 RL_lit_0_3 j))
def ones_lit_0_4 : List ℕ := [2, 21]
def RL_lit_0_4 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_4 : List ℕ := [6, 6291456, 2097154, 4194308, 0, 6291462]
def EJ_0_4 := exN 6291462 2097156 ones_lit_0_4 4194306 RL_lit_0_4 0
  ((jobs0N ones_lit_0_4 4194306 6291462 RL_lit_0_4 bz_lit_0_4 3).filter
    fun j => !(skipJ 6291462 2097156 ones_lit_0_4 4194306 RL_lit_0_4 j))
def ones_lit_0_5 : List ℕ := [2, 23]
def RL_lit_0_5 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_5 : List ℕ := [12, 12582912, 4194308, 8388616, 0, 12582924]
def EJ_0_5 := exN 12582924 8388612 ones_lit_0_5 4194312 RL_lit_0_5 0
  ((jobs0N ones_lit_0_5 4194312 12582924 RL_lit_0_5 bz_lit_0_5 3).filter
    fun j => !(skipJ 12582924 8388612 ones_lit_0_5 4194312 RL_lit_0_5 j))
def ones_lit_0_6 : List ℕ := [7, 13]
def RL_lit_0_6 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_6 : List ℕ := [384, 12288, 4224, 8448, 0, 12672]
def EJ_0_6 := exN 12672 8320 ones_lit_0_6 4352 RL_lit_0_6 0
  ((jobs0N ones_lit_0_6 4352 12672 RL_lit_0_6 bz_lit_0_6 3).filter
    fun j => !(skipJ 12672 8320 ones_lit_0_6 4352 RL_lit_0_6 j))
def ones_lit_0_7 : List ℕ := [5, 13]
def RL_lit_0_7 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_7 : List ℕ := [288, 9216, 1056, 8448, 0, 9504]
def EJ_0_7 := exN 9504 8224 ones_lit_0_7 1280 RL_lit_0_7 0
  ((jobs0N ones_lit_0_7 1280 9504 RL_lit_0_7 bz_lit_0_7 3).filter
    fun j => !(skipJ 9504 8224 ones_lit_0_7 1280 RL_lit_0_7 j))
def ones_lit_0_8 : List ℕ := [6, 13]
def RL_lit_0_8 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_8 : List ℕ := [320, 10240, 2112, 8448, 0, 10560]
def EJ_0_8 := exN 10560 8256 ones_lit_0_8 2304 RL_lit_0_8 0
  ((jobs0N ones_lit_0_8 2304 10560 RL_lit_0_8 bz_lit_0_8 3).filter
    fun j => !(skipJ 10560 8256 ones_lit_0_8 2304 RL_lit_0_8 j))
def ones_lit_0_9 : List ℕ := [0, 13]
def RL_lit_0_9 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_9 : List ℕ := [9, 9216, 1025, 8200, 0, 9225]
def EJ_0_9 := exN 9225 8193 ones_lit_0_9 1032 RL_lit_0_9 0
  ((jobs0N ones_lit_0_9 1032 9225 RL_lit_0_9 bz_lit_0_9 3).filter
    fun j => !(skipJ 9225 8193 ones_lit_0_9 1032 RL_lit_0_9 j))
def ones_lit_0_10 : List ℕ := [7, 23]
def RL_lit_0_10 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_10 : List ℕ := [384, 12582912, 4194432, 8388864, 0, 12583296]
def EJ_0_10 := exN 12583296 8388736 ones_lit_0_10 4194560 RL_lit_0_10 0
  ((jobs0N ones_lit_0_10 4194560 12583296 RL_lit_0_10 bz_lit_0_10 3).filter
    fun j => !(skipJ 12583296 8388736 ones_lit_0_10 4194560 RL_lit_0_10 j))
def ones_lit_0_11 : List ℕ := [2, 13]
def RL_lit_0_11 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_11 : List ℕ := [12, 12288, 4100, 8200, 0, 12300]
def EJ_0_11 := exN 12300 8196 ones_lit_0_11 4104 RL_lit_0_11 0
  ((jobs0N ones_lit_0_11 4104 12300 RL_lit_0_11 bz_lit_0_11 3).filter
    fun j => !(skipJ 12300 8196 ones_lit_0_11 4104 RL_lit_0_11 j))
def ones_lit_0_12 : List ℕ := [0, 18]
def RL_lit_0_12 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_12 : List ℕ := [9, 294912, 32769, 262152, 0, 294921]
def EJ_0_12 := exN 294921 262145 ones_lit_0_12 32776 RL_lit_0_12 0
  ((jobs0N ones_lit_0_12 32776 294921 RL_lit_0_12 bz_lit_0_12 3).filter
    fun j => !(skipJ 294921 262145 ones_lit_0_12 32776 RL_lit_0_12 j))
def ones_lit_0_13 : List ℕ := [0, 2, 20]
def RL_lit_0_13 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_13 : List ℕ := [21, 688128, 22020096, 1081345, 4325380, 17301520, 0, 22708245]
def EJ_0_13 := exN 22708245 1048581 ones_lit_0_13 21659664 RL_lit_0_13 0
  ((jobs0N ones_lit_0_13 21659664 22708245 RL_lit_0_13 bz_lit_0_13 4).filter
    fun j => !(skipJ 22708245 1048581 ones_lit_0_13 21659664 RL_lit_0_13 j))
def ones_lit_0_14 : List ℕ := [5, 7, 20]
def RL_lit_0_14 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_14 : List ℕ := [672, 688128, 22020096, 1081376, 4325504, 17302016, 0, 22708896]
def EJ_0_14 := exN 22708896 1048736 ones_lit_0_14 21660160 RL_lit_0_14 0
  ((jobs0N ones_lit_0_14 21660160 22708896 RL_lit_0_14 bz_lit_0_14 4).filter
    fun j => !(skipJ 22708896 1048736 ones_lit_0_14 21660160 RL_lit_0_14 j))
def ones_lit_0_15 : List ℕ := [0, 13, 18]
def RL_lit_0_15 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_15 : List ℕ := [11, 11264, 360448, 33793, 67586, 270344, 0, 371723]
def EJ_0_15 := exN 371723 270337 ones_lit_0_15 101386 RL_lit_0_15 0
  ((jobs0N ones_lit_0_15 101386 371723 RL_lit_0_15 bz_lit_0_15 4).filter
    fun j => !(skipJ 371723 270337 ones_lit_0_15 101386 RL_lit_0_15 j))
def ones_lit_1_0 : List ℕ := [0, 18, 20, 23]
def RL_lit_1_0 : List (ℕ × ℕ) := [(294921, 3)]
def bz_lit_1_0 : List ℕ := [25, 819200, 26214400, 1081345, 8650760, 17301520, 0, 27033625]
def EJ_1_0 := exN 27033625 9699329 ones_lit_1_0 17334296 RL_lit_1_0 0
  ((jobs0N ones_lit_1_0 17334296 27033625 RL_lit_1_0 bz_lit_1_0 5).filter
    fun j => !(skipJ 27033625 9699329 ones_lit_1_0 17334296 RL_lit_1_0 j))
def ones_lit_1_1 : List ℕ := [5, 18, 20, 23]
def RL_lit_1_1 : List (ℕ × ℕ) := [(295200, 3)]
def bz_lit_1_1 : List ℕ := [800, 819200, 26214400, 1081376, 8651008, 17302016, 0, 27034400]
def EJ_1_1 := exN 27034400 9699360 ones_lit_1_1 17335040 RL_lit_1_1 0
  ((jobs0N ones_lit_1_1 17335040 27034400 RL_lit_1_1 bz_lit_1_1 5).filter
    fun j => !(skipJ 27034400 9699360 ones_lit_1_1 17335040 RL_lit_1_1 j))
def ones_lit_1_2 : List ℕ := [0, 5, 6, 13]
def RL_lit_1_2 : List (ℕ × ℕ) := [(9504, 3), (10560, 3), (9225, 3)]
def bz_lit_1_2 : List ℕ := [11, 352, 11264, 1057, 2114, 8456, 0, 11627]
def EJ_1_2 := exN 11627 8289 ones_lit_1_2 3338 RL_lit_1_2 0
  ((jobs0N ones_lit_1_2 3338 11627 RL_lit_1_2 bz_lit_1_2 6).filter
    fun j => !(skipJ 11627 8289 ones_lit_1_2 3338 RL_lit_1_2 j))
def ones_lit_1_3 : List ℕ := [2, 13, 21, 23]
def RL_lit_1_3 : List (ℕ × ℕ) := [(6291462, 3), (12582924, 3), (12300, 3)]
def bz_lit_1_3 : List ℕ := [14, 14336, 14680064, 2099202, 4198404, 8396808, 0, 14694414]
def EJ_1_3 := exN 14694414 10493956 ones_lit_1_3 4200458 RL_lit_1_3 0
  ((jobs0N ones_lit_1_3 4200458 14694414 RL_lit_1_3 bz_lit_1_3 6).filter
    fun j => !(skipJ 14694414 10493956 ones_lit_1_3 4200458 RL_lit_1_3 j))
def ones_lit_1_4 : List ℕ := [5, 7, 18, 20, 23]
def RL_lit_1_4 : List (ℕ × ℕ) := [(393600, 3), (295200, 3), (12583296, 3)]
def bz_lit_1_4 : List ℕ := [416, 425984, 13631488, 1081376, 4325504, 8651008, 0, 14057888]
def EJ_1_4 := exN 14057888 9699488 ones_lit_1_4 4358400 RL_lit_1_4 0
  ((jobs0N ones_lit_1_4 4358400 14057888 RL_lit_1_4 bz_lit_1_4 6).filter
    fun j => !(skipJ 14057888 9699488 ones_lit_1_4 4358400 RL_lit_1_4 j))
def ones_lit_1_5 : List ℕ := [0, 2, 18, 20, 23]
def RL_lit_1_5 : List (ℕ × ℕ) := [(393228, 3), (12582924, 3), (294921, 3)]
def bz_lit_1_5 : List ℕ := [13, 425984, 13631488, 1081345, 4325380, 8650760, 0, 14057485]
def EJ_1_5 := exN 14057485 9699333 ones_lit_1_5 4358152 RL_lit_1_5 0
  ((jobs0N ones_lit_1_5 4358152 14057485 RL_lit_1_5 bz_lit_1_5 6).filter
    fun j => !(skipJ 14057485 9699333 ones_lit_1_5 4358152 RL_lit_1_5 j))
def ones_lit_1_6 : List ℕ := [6, 7, 13, 21, 23]
def RL_lit_1_6 : List (ℕ × ℕ) := [(12672, 3), (10560, 3), (12583296, 3)]
def bz_lit_1_6 : List ℕ := [448, 14336, 14680064, 2099264, 4198528, 8397056, 0, 14694848]
def EJ_1_6 := exN 14694848 10494144 ones_lit_1_6 4200704 RL_lit_1_6 0
  ((jobs0N ones_lit_1_6 4200704 14694848 RL_lit_1_6 bz_lit_1_6 6).filter
    fun j => !(skipJ 14694848 10494144 ones_lit_1_6 4200704 RL_lit_1_6 j))
def ones_lit_1_7 : List ℕ := [0, 5, 6, 18]
def RL_lit_1_7 : List (ℕ × ℕ) := [(328000, 3), (295200, 3), (294921, 3)]
def bz_lit_1_7 : List ℕ := [11, 352, 360448, 32801, 65602, 262408, 0, 360811]
def EJ_1_7 := exN 360811 262241 ones_lit_1_7 98570 RL_lit_1_7 0
  ((jobs0N ones_lit_1_7 98570 360811 RL_lit_1_7 bz_lit_1_7 6).filter
    fun j => !(skipJ 360811 262241 ones_lit_1_7 98570 RL_lit_1_7 j))
def ones_lit_1_8 : List ℕ := [2, 6, 7, 13]
def RL_lit_1_8 : List (ℕ × ℕ) := [(12672, 3), (10560, 3), (12300, 3)]
def bz_lit_1_8 : List ℕ := [14, 448, 14336, 2114, 4228, 8456, 0, 14798]
def EJ_1_8 := exN 14798 8388 ones_lit_1_8 6410 RL_lit_1_8 0
  ((jobs0N ones_lit_1_8 6410 14798 RL_lit_1_8 bz_lit_1_8 6).filter
    fun j => !(skipJ 14798 8388 ones_lit_1_8 6410 RL_lit_1_8 j))
def ones_lit_1_9 : List ℕ := [2, 6, 7, 21, 23]
def RL_lit_1_9 : List (ℕ × ℕ) := [(6291462, 3), (12582924, 3), (12583296, 3)]
def bz_lit_1_9 : List ℕ := [14, 448, 14680064, 2097218, 4194436, 8388872, 0, 14680526]
def EJ_1_9 := exN 14680526 10485956 ones_lit_1_9 4194570 RL_lit_1_9 0
  ((jobs0N ones_lit_1_9 4194570 14680526 RL_lit_1_9 bz_lit_1_9 6).filter
    fun j => !(skipJ 14680526 10485956 ones_lit_1_9 4194570 RL_lit_1_9 j))
def ones_lit_1_10 : List ℕ := [5, 6, 13, 18]
def RL_lit_1_10 : List (ℕ × ℕ) := [(328000, 3)]
def bz_lit_1_10 : List ℕ := [352, 11264, 360448, 33824, 67648, 270592, 0, 372064]
def EJ_1_10 := exN 372064 270432 ones_lit_1_10 101632 RL_lit_1_10 0
  ((jobs0N ones_lit_1_10 101632 372064 RL_lit_1_10 bz_lit_1_10 4).filter
    fun j => !(skipJ 372064 270432 ones_lit_1_10 101632 RL_lit_1_10 j))
def ones_lit_2_0 : List ℕ := [0, 2, 18, 20, 23]
def RL_lit_2_0 : List (ℕ × ℕ) := [(22708245, 4), (27033625, 5), (14057485, 6)]
def bz_lit_2_0 : List ℕ := [29, 950272, 30408704, 1081345, 4325380, 8650760, 17301520, 0, 31359005]
def EJ_2_0 := exN 31359005 9699333 ones_lit_2_0 21659672 RL_lit_2_0 0
  ((jobs0N ones_lit_2_0 21659672 31359005 RL_lit_2_0 bz_lit_2_0 7).filter
    fun j => !(skipJ 31359005 9699333 ones_lit_2_0 21659672 RL_lit_2_0 j))
def ones_lit_2_1 : List ℕ := [5, 7, 18, 20, 23]
def RL_lit_2_1 : List (ℕ × ℕ) := [(22708896, 4), (27034400, 5), (14057888, 6)]
def bz_lit_2_1 : List ℕ := [928, 950272, 30408704, 1081376, 4325504, 8651008, 17302016, 0, 31359904]
def EJ_2_1 := exN 31359904 9699488 ones_lit_2_1 21660416 RL_lit_2_1 0
  ((jobs0N ones_lit_2_1 21660416 31359904 RL_lit_2_1 bz_lit_2_1 7).filter
    fun j => !(skipJ 31359904 9699488 ones_lit_2_1 21660416 RL_lit_2_1 j))
def ones_lit_2_2 : List ℕ := [2, 6, 7, 13, 21, 23]
def RL_lit_2_2 : List (ℕ × ℕ) := [(6291462, 3), (12672, 3), (14694414, 6), (14694848, 6), (14798, 6), (14680526, 6)]
def bz_lit_2_2 : List ℕ := [14, 448, 14336, 14680064, 2099266, 4198532, 8397064, 0, 14694862]
def JL_2_2 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_2_2 4200714 14694862 RL_lit_2_2 bz_lit_2_2 8).filter
    fun j => !(skipJ 14694862 10494148 ones_lit_2_2 4200714 RL_lit_2_2 j)
def JL_2_2_g0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 1, [14, 448, 14336, 2099266, 4198532], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 2, [14, 448, 14336, 2099266, 4198532], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 3, [14, 448, 14336, 2099266, 4198532], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 1, [14, 448, 14680064, 2099266, 4198532], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 2, [14, 448, 14680064, 2099266, 4198532], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 3, [14, 448, 14680064, 2099266, 4198532], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 1, [14, 14336, 14680064, 2099266, 4198532], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 2, [14, 14336, 14680064, 2099266, 4198532], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 3, [14, 14336, 14680064, 2099266, 4198532], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 1, [448, 14336, 14680064, 2099266, 4198532], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 2, [448, 14336, 14680064, 2099266, 4198532], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 3, [448, 14336, 14680064, 2099266, 4198532], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 1, [14, 448, 14336, 14680064, 2099266, 4198532], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0))]
def JL_2_2_g1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 2, [14, 448, 14336, 14680064, 2099266, 4198532], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 1, [14, 448, 14336, 2099266, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 2, [14, 448, 14336, 2099266, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 3, [14, 448, 14336, 2099266, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 1, [14, 448, 14680064, 2099266, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 2, [14, 448, 14680064, 2099266, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 3, [14, 448, 14680064, 2099266, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 1, [14, 14336, 14680064, 2099266, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 2, [14, 14336, 14680064, 2099266, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 3, [14, 14336, 14680064, 2099266, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 1, [448, 14336, 14680064, 2099266, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 2, [448, 14336, 14680064, 2099266, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 3, [448, 14336, 14680064, 2099266, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0))]
def JL_2_2_g2 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 1, [14, 448, 14336, 14680064, 2099266, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 2, [14, 448, 14336, 14680064, 2099266, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 1, [14, 448, 14336, 4198532, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 2, [14, 448, 14336, 4198532, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 3, [14, 448, 14336, 4198532, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 1, [14, 448, 14680064, 4198532, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 2, [14, 448, 14680064, 4198532, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 3, [14, 448, 14680064, 4198532, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 1, [14, 14336, 14680064, 4198532, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 2, [14, 14336, 14680064, 4198532, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 3, [14, 14336, 14680064, 4198532, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 1, [448, 14336, 14680064, 4198532, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0))]
def JL_2_2_g3 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 2, [448, 14336, 14680064, 4198532, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 3, [448, 14336, 14680064, 4198532, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 1, [14, 448, 14336, 14680064, 4198532, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 2, [14, 448, 14336, 14680064, 4198532, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 1, [14, 448, 14336, 2099266, 4198532, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 2, [14, 448, 14336, 2099266, 4198532, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 1, [14, 448, 14680064, 2099266, 4198532, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 2, [14, 448, 14680064, 2099266, 4198532, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0))]
def JL_2_2_g4 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 1, [14, 14336, 14680064, 2099266, 4198532, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 2, [14, 14336, 14680064, 2099266, 4198532, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 1, [448, 14336, 14680064, 2099266, 4198532, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 2, [448, 14336, 14680064, 2099266, 4198532, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 0, [14, 448, 14336, 14680064, 2099266, 4198532, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0))]
def JL_2_2_g5 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 1, [14, 448, 14336, 14680064, 2099266, 4198532, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0))]
def JL_2_2_lit : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (JL_2_2_g0 ++ (JL_2_2_g1 ++ (JL_2_2_g2 ++ (JL_2_2_g3 ++ (JL_2_2_g4 ++ JL_2_2_g5)))))
set_option maxHeartbeats 0 in
theorem JL_2_2_eq : JL_2_2 = JL_2_2_lit := eq_of_jobsEq (by decide +kernel)
def ones_lit_2_3 : List ℕ := [0, 5, 6, 13, 18]
def RL_lit_2_3 : List (ℕ × ℕ) := [(371723, 4), (11627, 6), (360811, 6), (372064, 4)]
def bz_lit_2_3 : List ℕ := [11, 352, 11264, 360448, 33825, 67650, 270600, 0, 372075]
def EJ_2_3 := exN 372075 270433 ones_lit_2_3 101642 RL_lit_2_3 0
  ((jobs0N ones_lit_2_3 101642 372075 RL_lit_2_3 bz_lit_2_3 7).filter
    fun j => !(skipJ 372075 270433 ones_lit_2_3 101642 RL_lit_2_3 j))
def mm_lit : ℕ := 33554431
def zers_lit_r : ℕ := 21749530
def ones_lit_r : List ℕ := [0, 2, 5, 6, 7, 13, 18, 20, 21, 23]
def RR_lit_r : List (ℕ × ℕ) := [(393600, 3), (393228, 3), (328000, 3), (295200, 3), (6291462, 3), (12582924, 3), (12672, 3), (9504, 3), (10560, 3), (9225, 3), (12583296, 3), (12300, 3), (294921, 3), (22708245, 4), (22708896, 4), (371723, 4), (27033625, 5), (27034400, 5), (11627, 6), (14694414, 6), (14057888, 6), (14057485, 6), (14694848, 6), (360811, 6), (14798, 6), (14680526, 6), (372064, 4), (31359005, 7), (31359904, 7), (14694862, 8), (372075, 7)]
def base_lit_r : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416, 0, 33554431]
def J0L : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_r zers_lit_r mm_lit RR_lit_r base_lit_r (10)).filter
    fun j => !(skipJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r j)
def EJ0 := exN mm_lit TT ones_lit_r zers_lit_r RR_lit_r 0 J0L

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
theorem item_e_0_0 : EJ_0_0.all (sJ 393600 262272 ones_lit_0_0 131328 RL_lit_0_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_1 : EJ_0_1.all (sJ 393228 262148 ones_lit_0_1 131080 RL_lit_0_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_2 : EJ_0_2.all (sJ 328000 262208 ones_lit_0_2 65792 RL_lit_0_2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_3 : EJ_0_3.all (sJ 295200 262176 ones_lit_0_3 33024 RL_lit_0_3) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_4 : EJ_0_4.all (sJ 6291462 2097156 ones_lit_0_4 4194306 RL_lit_0_4) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_5 : EJ_0_5.all (sJ 12582924 8388612 ones_lit_0_5 4194312 RL_lit_0_5) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_6 : EJ_0_6.all (sJ 12672 8320 ones_lit_0_6 4352 RL_lit_0_6) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_7 : EJ_0_7.all (sJ 9504 8224 ones_lit_0_7 1280 RL_lit_0_7) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_8 : EJ_0_8.all (sJ 10560 8256 ones_lit_0_8 2304 RL_lit_0_8) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_9 : EJ_0_9.all (sJ 9225 8193 ones_lit_0_9 1032 RL_lit_0_9) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_10 : EJ_0_10.all (sJ 12583296 8388736 ones_lit_0_10 4194560 RL_lit_0_10) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_11 : EJ_0_11.all (sJ 12300 8196 ones_lit_0_11 4104 RL_lit_0_11) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_12 : EJ_0_12.all (sJ 294921 262145 ones_lit_0_12 32776 RL_lit_0_12) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_13 : EJ_0_13.all (sJ 22708245 1048581 ones_lit_0_13 21659664 RL_lit_0_13) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_14 : EJ_0_14.all (sJ 22708896 1048736 ones_lit_0_14 21660160 RL_lit_0_14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_15 : EJ_0_15.all (sJ 371723 270337 ones_lit_0_15 101386 RL_lit_0_15) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_0 : EJ_1_0.all (sJ 27033625 9699329 ones_lit_1_0 17334296 RL_lit_1_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_1 : EJ_1_1.all (sJ 27034400 9699360 ones_lit_1_1 17335040 RL_lit_1_1) = true := by decide +kernel

def TR_item_e_1_2 : List ℕ := [7289847885800544,7289048778098832,14505692373034275,7290622533657794,14655582336047617,360770725324219586,7289843681544291,21716852502988896,14690806563986113,7289052770470033,14540516940967011,7738351791842402,353632765192382110,7289831536317218,346344499132282561,10822491924927170,3758032422291698,346419660228240675,14617243512686595,14504526601961520,21906267956555043,80403397366589758,3647264040442370,21831143294882554,3835146507512931,100844663622626403,18036309238235338,349911934278617283,346344898705173795,10971924347593730,10822800665949794,368060552694752449,18185828080592016,25436888689867584,25286224116575234,18036317478233330,100884192850289858,21867521317226787,25325374068090145,7289839818349297,360845104636045630,21793566887041587,18223783807509793,353743908740315137,50349329518961856,360921398044575937,14615669885419011,43140961573816418,50387321642153482,7289839773711169,188661106418785,72588261082448017,50387302067784240,50385352558224577,14579663069150017,7738352255434993,371591952915810818,72588342914786401,346417707625192081,346343329261804081,7290997646681136,357089489157689954,72588260997974258,371591617632745106,7440129100293312,10822425721929552,14579675978743299,14580107361405264,21869494604974274,371779035301625144,21794349771353139,14468103867783025,14690814677019842,3796783265889850,22166555056888378,681750749232295582,15034413244889862,58235618157576432,346530477617455774,364339787605798227,14508399644426067,346531594633759010,346494796971393267,346418853180918003,364564768763068464,364339326753847346,349950672635019456,361301410474578483,3869963853760848,346493214998429378,10934351845839696,678108165514390846,14542482076287949,10896004825860336,7365750971811938,354237021631826019,14578097554856787,7326695636149443,360770721373515070,7290214760181025,7291417605193825,25326153002516065,3720464168592531,353558778229587649,7450272336655971,21719188629808464,371779035249779808,346307314312544403,371515645707664944,349911921919293264,7290214760628051,347099053136560225,14578876194181731,7289831577908929,21717671826456722,7404497523975838,371781383650997858,530484950631214176,349911522301073232,357089023929890355,357126196942808208,7441682681230849,21869869506969697,353594010359522595,364379255129295696,58160881054531587,226241550066238,7289889033167422,364339705344795745,43139396058251091,364565155810747496,25512041626748931,371779035293574338,3684844526496819,21905089443570238,346267792943097001,43133497219400016,3870358124843528,7326625144831681,346343732722639873,10898756623816513,353556845754679393,360770354200037616,7440903787534849,10821638846113010,25400107223460961,7214694941343891,10821651074482275,371516436489549409,50349720770459330,7327012614939745,353631974702450786,371591581237355664,21718422096749856,21831139520161104,10822413447959376,349874754213911376,346492460909150305,349949898031527745,346379715290557776,10858832156325744,346342991240429859,3869979145519440,7215860925638302,14503775992399971,353558443632206398,77607003503138,404129245230886234,353482467457268545,678257285839267009,678108561264682757,7365024950364101,150297820554242,10897953566607649,14503743631402129,100844268046580593,100852193129527105,2783041]
set_option maxHeartbeats 0 in
theorem item_e_1_2_chk : chkJobsTN 11627 8289 ones_lit_1_2 3338 RL_lit_1_2 false EJ_1_2 (decR (unp9 TR_item_e_1_2)) = true := by decide +kernel
theorem item_e_1_2 : EJ_1_2.all (sJ 11627 8289 ones_lit_1_2 3338 RL_lit_1_2) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_2_chk

def TR_item_e_1_3 : List ℕ := [21875845940803392,87617214680352962,353633547991311505,349913487392844862,357162994583479536,3645303154463281,349949486053652113,8264366084666929,353631982435034305,354318428333979650,7290622446511299,683600495162849089,14616456678919213,14691190522558609,350006240029561490,353669933850186409,10858506936975458,16099747800791089,160507615980874946,14579663070175486,678334382260287121,368136492357040237,16099745913690720,100846995378393698,349912704636398881,360922188956101968,678183705422807331,100845046679694445,3834755128719169,526878989465528638,360883450599416062,18262917457016641,18262917448950627,349912325403136610,350062615193384739,25286607445450560,21869094901584675,346418086645195969,14579663070887426,80403322881567986,25286232357081406,14690818669381824,360929641120151234,7440899628400225,14579263452432386,22479222109395651,353669567039525523,353631982432831682,80403322883320894,81004564182274851,18072328327603491,7289835568505953,353556837686347873,7289843766478945,353670329326758793,14691589237278914,18111857510596752,7437772924453009,25286224203261025,21869873538283152,25326156996205058,76335449536320,21492576088335651,7289440325987425,21719170286586145,353557224989264066,21905089445279329,10896795736930032,21755978245924129,14579663068210273,7402548656729330,11047068925535523,7327403909793891,18186610964908323,7289831535008355,14428982108777619,18260964927715010,367985016568498513,10822017992223840,18111074838184082,14541312099198051,158555833807173314,25401277120223051,7366933219304737,7327008412015297,353556912765473569,9016199764641793,75935745156337,7289849793311998,349911930157507778,14505480120444001,10972311480661246,172985753254344289,173040359018711235,7365363499017315,18072403406747377,11047456354526305,353631982390795105,346511202078984336,7289048862591120,18187401833068081,678107794307383393,353556831249416277,353594789080257170,100845042578233152,357275732090517313,100846713820475710,22692152573139459,25401298533267601,21755197290756387,7291502794340160,21869494603195489,21644060189893635,160357921792238691,349911526587937054,7289052854068466,21680438000329923,23312076187936082,226241295634994,7216655827313955,21924662550488163,7289065254528097,346494961677828242,113508120398160,10821634683006049,21492192948106800,347171066939455788,7290626650325330,21867134014301281,346381288705064545,226245711794832,7477697568190750,3758028514841281,7289052812485921,18185041373340769,353558370501637872,21491410275703298,7291788514859521,357165342772793953,10935517788518545,75948102264094,678107798384256097,368021814338351157,353631974110562401,7215473621836899,14503731401696545,21491406198826081,7381585168985196,353483266735227025,349988253162228001,7253049989463696,353595192818927857,21719192708874531,7291389068495043,114290792824419,7477693404973249,18035938158303747,21755199651259729,14505288933418224,678182312999199936,678190138543089709,14430165501561890,678935128439494465,678333970541723714,14664168294590517,172984083096611902,7289823381285699,7299982934120259,9015821475821760,158555442521732929,7290002509332587,158557790786254657,21642496625157324,21878064085406782,80403324662532193,14664168314173249,234158562323518,15271588255345726,244204209653857]
set_option maxHeartbeats 0 in
theorem item_e_1_3_chk : chkJobsTN 14694414 10493956 ones_lit_1_3 4200458 RL_lit_1_3 false EJ_1_3 (decR (unp9 TR_item_e_1_3)) = true := by decide +kernel
theorem item_e_1_3 : EJ_1_3.all (sJ 14694414 10493956 ones_lit_1_3 4200458 RL_lit_1_3) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_3_chk

def TR_item_e_1_4 : List ℕ := [7300936668883776,364454770612497697,7476927166969442,264588697857362,21680849975888066,678108968446284483,136952896983091991,360772406431663311,353633168800986818,25436525801619745,14655191041650002,21884537823584064,14579259289740385,14503727326164578,14579279759453281,683592574317732962,371743024400411735,18035551111505090,375199711508505745,7289831749119264,14691597433906512,7214686872118369,14578892372026465,367984621153428577,18110675220646081,10897945457126401,346344099640344769,7440120988148979,360884229363754224,360772290751776865,678146916019055714,21717624321424820,58160535027646563,7442106420220656,360922596555727969,108658151583399939,350030546117729854,151380684527500850,25587973126481199,21869498680082211,151347938904276675,7478884020303375,18121796649419088,527757986774071491,10973897381487358,11009612399860225,25286619402452835,346530412260191329,346531598883159697,3759989450563392,7441744214302270,7819734054085729,172984387676723907,357200970483271798,75927591429266,346268192476156656,3795205264883762,678722218445707826,7364980529538834,7295457370595138,7476969248985793,7289889203635298,364313527508413776,7327791126019777,530259512269096032,7829909865119282,21867529385562867,7476910646732115,7290231280856355,7364980274734369,7300830670313282,346382087769875329,678108161394980547,375198900254255525,21717614962713696,10973897379652850,368022597180300862,7290634846970881,10973905545931585,375209621939432737,14616057060467904,7403347722839328,15571385695549443,151341913685311682,15033633920810703,364415361354570242,368140430386450993,58160535027646659,14579671309544739,109785035123804354,21793950324550944,678258083889736896,678145754155402676,136915688698363988,21798287682628904,527757986774071587,14429538259182142,14617614632887586,346456817968822417,7440912111555216,21868709681364675,350026608039119139,678258862484820720,350030692884705716,160282362728747715,360921031125986353,43133476793960643,18072703357037768,349875136253272030,7403718673635842,7366166728289474,16097399524767841,59137417853337698,7290235101565680,357094258410267745,14584391954712673,347936604100738658,18110679423123698,115481407246896,14540920720369438,7327008411559081,43133501357945664,18222625933609160,25325370032376002,25436505544280065,346530025170496754,18336900376042226,151342313089227361,378955762464715606,357390785340737378,353671519858016545,678107390953609968,368060149212228692,21793542553248960,18223017270921362,364302927832901182,368060540507970098,16097397808416867,350175307728296498,11058190354778400,354622921011765214,109784911122307587,357125553261969697,353483641763767586,375348822622032385,14502944484352657,265363130700528,18262546539291939,14655586329723171,7441311644642643,18035547972876291,18300110759041585,11047085317914721,25249418108052577,346382087769400513,7215469588348514,14503731316766209,375198520893613299,678262804556147808,21867905661549319,7215461403816769,16097398930225346,7214802635391073,14670617554789342,678182272145630305,22785280277760791,678273885471089857,678349013911457204,160282305652673298,109784927600050274,678182140002530113,791]
set_option maxHeartbeats 0 in
theorem item_e_1_4_chk : chkJobsTN 14057888 9699488 ones_lit_1_4 4358400 RL_lit_1_4 false EJ_1_4 (decR (unp9 TR_item_e_1_4)) = true := by decide +kernel
theorem item_e_1_4 : EJ_1_4.all (sJ 14057888 9699488 ones_lit_1_4 4358400 RL_lit_1_4) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_4_chk

def TR_item_e_1_5 : List ℕ := [7300936668883776,364453987854698689,7401774180496995,189443864217842,14466945947397411,678108185687610050,136952888829373751,360771623673873711,353709096306587330,18222621858054337,21794724926401778,14595497285934912,21868299827389537,21717623116887651,21868320297102433,683592582471459939,371743024400411735,25249438747616547,375200494267180177,7289831664175296,21830348475933936,7214686872118369,21867924755948641,367984621238363233,25324571011378465,10897945457117185,346344882398134465,7364976240338259,360884229363754320,360771507993987169,678146916103990371,14503728531586484,349913479452328034,7289831535893424,10820864240732353,364341291172720368,109785318893135088,14619188218600034,14579663113331955,109784937109192946,346344120195434640,14691705042594818,683603683273700163,7328199067158818,14542475042175312,7402153327469737,357089802738665665,3608921312308465,454514593162818814,7289831620832542,346420043538803760,346381290593040528,7289835739706930,349911929944286304,350061811965886610,10860377200335408,367984638860555038,679778158831856737,136914138283484466,21548547601979907,454740810035733603,357125422338750192,351790534456344673,136913759347090320,3758032423627875,346342933658741954,10973106553964642,7326621151994977,375198522137570403,360882663848607892,353605352487929953,14503723502777858,7291796668130305,364528468202052385,18260964630899857,375209621938087011,136916494795519682,357090198279377007,14505292924471536,679249797069874418,346532744439329204,371553226118230848,357174898814730531,18262159533200018,14579663113792515,151343895083019554,14579662911796047,21793566843694418,368096671239073058,109785092199879410,368060556872005968,151353434518014147,21644216807212911,21906655170536643,346531962716633233,7366550036599440,14580460055222978,350025817128496322,678333232629453552,350026779095748020,160282362728747714,360845878309374001,25474461144247586,151344265862592243,346530396037644598,21867933121565234,7289848056554835,7441859470696414,364304240413977408,7289831578784304,7327787319834625,371779447270917987,346269757968479041,25286599315399826,7454186125180707,360771312475722483,160282181651157552,14541316135359266,14466171345108720,7366558020917859,25476434387753712,21719592368455920,7291417434914691,21884513362375489,21794347649327905,368136076590872450,357390797612442963,346455652580407297,227008168013089,367986202893306147,346381280861880048,21867150408897266,160282206113670387,375197750580073155,369052278234236976,109634621814862657,151341530374324465,349887276980914287,188661020608849,14504510209573009,7214678763959956,18260964757412355,368060548702390464,14579255381870787,14693162864565027,353743908698751169,7479666776323824,7328969511183361,7401765813986401,18035938242339939,7289056931383537,368134910564115600,3908317925975139,678333970754086081,151342321326982578,678258850169290863,75953853906356,109784919190774750,7289847946146626,14671995788585950,7440130391095392,22785280382333761,14668082103167809,77674185171934,151342428936554691,244204208759919]
set_option maxHeartbeats 0 in
theorem item_e_1_5_chk : chkJobsTN 14057485 9699333 ones_lit_1_5 4358152 RL_lit_1_5 false EJ_1_5 (decR (unp9 TR_item_e_1_5)) = true := by decide +kernel
theorem item_e_1_5 : EJ_1_5.all (sJ 14057485 9699333 ones_lit_1_5 4358152 RL_lit_1_5) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_5_chk

def TR_item_e_1_6 : List ℕ := [7297764865505088,364454770612497697,7476927166969442,264588697857362,21680849975888066,678108968446284483,100883418033900311,360772373392082123,353633168800986818,25436525801619745,14655191041650002,21884537823584064,14579259289740385,14503727326164578,14579279759453281,683592574317732962,371743024400411735,18035551111505090,375199711508505745,7289831749119264,14691597433906512,7214686872118369,14578892372026465,367984621153428577,18110675220646081,10897945457126401,346344099640344769,7440120988148979,360884229363754224,360772290751776865,678146916019055714,21717623982570549,58235679860392035,7442106420220656,360922596555727969,79877713171857411,350030554271420062,158594580317339186,25587973126481195,21869498680082211,158561793925480131,7478884020303371,18118673771987280,527458190201764035,10973897381487358,11009579869886977,25286619402452835,346530412260191329,346531598883159697,3759989450563392,7441744214265502,7820516811875425,172984387676723907,357200970483271798,75927591429266,346268192476156656,3795205264883762,678718304656759346,7364980529538829,7295416601960258,7476968824312513,7289889203635298,364310404630981968,7327791126019777,530259512269096032,7825996076170802,21867529385562867,7476910646732115,7290231280856355,7364980274734369,7297707789351746,346382087769875329,678108161394980547,375198900254255142,21717614962713696,10973897379652850,368022597180264094,7290634846970881,10973905542346561,375206450139639073,14616057060467904,7403347722839328,15271589123241987,158555809475150018,15034416678600395,364415328824596994,368140438540177969,58235679860392131,14579671309544739,81004564182288578,21793950324550944,678258083889736896,678145754155402293,100846209410318421,21798295836355880,527458190201764131,14429538344116894,14617614632887586,346456817629968529,7440912111555216,21868709681364675,350026608039119139,678258862484820720,350030692884705333,160357507561493187,360921031125986353,50347372583798979,18072703357037768,349875136253272126,7403718673635842,7366166728289474,16098182283442273,58761693689610338,7290235101565680,357094217641632865,14584400108439649,347937386858528354,18110679423123698,115481407246896,14540920720368958,7327008411559081,50347397147793216,18222625933609160,25325370032376002,25436505544280065,346530025170496754,18336900376042226,158556208879065697,378955762464724822,357390785340737378,353671519858016545,678107390953609968,368060149212228693,21793542553248960,18223017270921362,364302927832855198,368060540507970098,16098180566206563,350175307728296498,11055067477346592,354318428231573566,81004472710765059,357125512493334817,353483641763767586,375348822622032385,14502944484352657,265363130700528,18262546539291939,14655586329723171,7441311644642643,18035547634022403,18300110759041585,11047085317914721,25249418108052577,346382087769400513,7215469588348514,14503731316766209,375198520893613299,678262812709874784,21867905317387015,7215461400287041,16098181349161154,7214770105417825,14670625708479550,678182231461930081,22485484044307223,678273893624816833,678348973142821941,160357417870510861,81004489188507746,678182139999000385,791]
set_option maxHeartbeats 0 in
theorem item_e_1_6_chk : chkJobsTN 14694848 10494144 ones_lit_1_6 4200704 RL_lit_1_6 false EJ_1_6 (decR (unp9 TR_item_e_1_6)) = true := by decide +kernel
theorem item_e_1_6 : EJ_1_6.all (sJ 14694848 10494144 ones_lit_1_6 4200704 RL_lit_1_6) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_6_chk

def TR_item_e_1_7 : List ℕ := [7290630643590240,14578089314854032,7366941416835363,7289831537206369,7441694700811777,360846660898612321,14579658822362307,21791989097957472,7476910689203906,7289060923312369,7326621152013411,7738359945569377,353556829447235230,14579663069532961,346419643880102594,18035646150283969,3758823333799058,346344515480429859,7328202974143491,7289848054333488,21906276110282019,116848641248144158,3647264040433153,21755998546187007,3835146508397763,136914142571818083,10821630691491951,349911934278607971,346420043452984611,10972707106277377,10822017907275361,367984625190036577,10971924137036016,25436888604932928,25286215878798337,10821638930614418,136953663644869729,21867521231398179,25324591309415714,14504510127315697,360769960312908574,21717639381431859,11009887932736802,353743908744738818,50349329434027104,360922180717421665,7326621194042883,43144875362755681,50387321642153487,7289831535049537,113508119070818,108657739946705137,50387302492457520,50385344490316897,7289831535049537,7738352255434897,371592736098273793,108657862632622178,346342562877381265,346418474009605681,14504110593795120,357088747168535137,108657740032091282,371591617632745106,14654016735519840,18035530515316560,7289853107977731,7290284065957200,21869494604964961,371779035306094904,21719204937722931,7254208077944689,7476910648519777,3796783265889855,22166555061302847,681750749232295582,7820517455051526,58235618157576336,346530518300271262,364339828799106387,7294503854587731,346531594718684449,346494788732731539,346342925675308179,364564768763068464,364339318600120370,349949881722617952,361301410474578483,3869964278434128,346493214998429377,10934351845839696,678107382756647710,7328586201515442,18109892546897040,7289823381267553,354612745285936323,7289048777661267,14615777367106659,360771504131351326,14580038140554530,14580458143727809,25326153003400802,3720456013990131,353633923062333122,7454186124728931,21794333462553936,371779035249779808,346307314312544403,371515645707664944,349911921919293264,14580038141001555,347474776876499137,7289843810259555,14579663112009410,21792816574267634,7329352691230366,371781383650997857,530484950631214272,349911522301073232,357089806687689267,357126196857882864,14655578471069185,21869869591904450,353669155107333411,364379255129295696,58160881055416323,227024392790590,14579712328606270,364339705344805058,43139396058251091,364565155810756808,25512041541805059,371779035293574241,3684844527381555,21905089444454974,346268583854622985,43133497219400016,3870358124843528,7401778046369474,346418094713554946,18112652413654850,353557628598288578,360770354200028304,14654016819574274,18035534635951250,25400889896316001,7214686788501651,10821650989547715,371516428336707170,50349720770459329,7327012530889825,353556829954640065,371591573084513520,21717639338960160,21755994772359504,18035526480892752,349875537396374352,346492460909150402,349950680789363521,346379715289673040,18072727946210160,346343773998219555,3869979059700048,14428974042621598,7289880203437155,353558443632206398,77647772147713,404054100483075423,353481692853205826,678182141516138593,678108561264691973,14503775992392101,75161142420481,18111066683581729,7290630599362801,136913738757110641,136925626636348225,2829121]
set_option maxHeartbeats 0 in
theorem item_e_1_7_chk : chkJobsTN 360811 262241 ones_lit_1_7 98570 RL_lit_1_7 false EJ_1_7 (decR (unp9 TR_item_e_1_7)) = true := by decide +kernel
theorem item_e_1_7 : EJ_1_7.all (sJ 360811 262241 ones_lit_1_7 98570 RL_lit_1_7) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_7_chk

def TR_item_e_1_8 : List ℕ := [7290630642705504,14540516940948576,14505684219307299,7290622533667010,7441694741505121,360846660898612321,14579658822362307,25249426178172000,7476910775032417,7289060923312369,7327403909803107,7738359943799905,353556829447235230,14579663069532961,353633539669940930,18110757858513409,3758823333799056,353558802649163043,14430531404492067,353708696604985442,368134918848336384,21719271269017918,678108948231859489,353743916839659650,349875902881363778,346531203215037264,25250600407430976,14655182887899939,153037386994178,10896783421860961,10822017993094850,367984625190036577,10896779389225200,7289835526923555,7289848056559105,368173282133321041,678183681129302113,346379743657820258,678107782163948643,7289440367551789,349873954045848675,350136952555028304,11086618535313459,678183685333138944,346344474713536610,10821638973537840,50346993264731233,681976167163854347,681789096123540578,7289831536736354,50349353597941345,346454868528295009,21492204924773619,7254236651779585,371573194477741059,350137347880702537,357088632761553409,7437764730922128,371516440268256912,7476910646750496,264596851584337,346344474753377566,25362159862652787,678713612186433024,678108560927616775,7289832135703303,346344474713536609,57560905661511216,7437772763504456,346417316076409488,14580849266518850,349911526587835678,25361360795156307,349911527021328434,7327004376941859,3720843233284608,21528998828385022,346495180047072769,7289823381272065,346347605784536259,7289048777656659,14615661855974499,353557608339612958,357125430964008962,349875527717781699,346418486261439075,681940567909583042,21680058980330797,353633923063213155,7290626736158307,14430253836367681,14580433682551633,357201358082141283,25249443670720610,678331658873456689,21754421055277158,18036317351264593,679014186975175874,681978902614918279,7290622451791974,18186610964014177,57560897249883744,681977040037728780,681865015390488678,14579662989441126,50347820697279170,353593701192941761,57570334977402003,14468132442502764,7327801404412560,7401778171974192,346426745561745601,57560889225337489,353561505610102380,21718397803677747,346418873395822081,22545756354724129,21491414478637250,14579663075306305,21493770865929506,21500815265786696,21682028231447052,50385360798674114,21793558733734184,86790634810656963,678144963074029392,371525050563675266,21869494940298910,678712825910020656,3644911860075270,678258125078667934,21869889806353442,357125512068772126,14508399644426067,346530811875969314,346494796971393267,346418853180918003,357350872973230128,357125430964009009,21492979953942720,50347009614233089,346353089126552168,7214678845802547,353557216709005827,18075060601141393,357164580408293184,151080579219649,14429365419755665,50348938098502754,151875526049388,347104532526492866,7254216916383841,21793151087640817,7290223127124577,360883442572899841,75935871678243,21792759751231777,10821634683844705,346342155187922161,353557612205079363,7738751366046864,10972707062473825,353556046858894945,100883026612076736,357350856495906915,21492205179595779,346494397501173032,22692160556532051,349875119946516771,681752298440835171,7820516772080941,346454884370792737,3869979101310242,7440112963593886,7738351833425182,22166160236329153,22692148417981250,86790618291759937,50347772035873059,678182923344033985,151080494708845,58310775184177249,50347772035872771,14505268294305889,7291396965630145,15034412645083970,14654008752547102,7291372591134817,678718304626194433,236377576618093]
set_option maxHeartbeats 0 in
theorem item_e_1_8_chk : chkJobsTN 14798 8388 ones_lit_1_8 6410 RL_lit_1_8 false EJ_1_8 (decR (unp9 TR_item_e_1_8)) = true := by decide +kernel
theorem item_e_1_8 : EJ_1_8.all (sJ 14798 8388 ones_lit_1_8 6410 RL_lit_1_8) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_8_chk

def TR_item_e_1_9 : List ℕ := [14579663196515616,346530029248235859,14580046294281314,7290626609645761,21642649340516161,18112252883217649,346493394125595890,353632765278196417,346494805148132547,50348947952646147,353708684965827073,50384944999268688,21794341701712705,14578920740256576,50347820699044034,264201181263361,678258068002709566,263426577186918,25436505880475233,346347605748234337,353633535932373556,353648599389094225,14616059184741940,349911546846511298,346533528815253552,21718401922115230,349986663014695202,371555945204184624,115460893785600,158556379893677617,371532878140271446,14616452644950576,158929576316651618,158593382315735377,158595354921379009,14579663087886145,8865695974883571,371516807999895842,158929642011829345,21792404978717520,530259512269105248,18147852349346355,350137753379518512,347922514331348162,3644586176799891,21718413942142562,678295648235538625,21869078808674402,14578097554852081,7326622932102337,353708680677958942,7366925109381219,7289831537197153,18110675220645889,7290634593061057,14504126857464001,353706336185080418,7364193566602754,10897961805693169,14693154709957920,263015028550992,21868328450368609,21717639634894896,14654032873122673,264205513387203,25474864623852286,346379723275253904,25288564320723892,346379731428980784,21754412688762147,7440120991236193,7365763117458531,57567203946247873,368098911903762632,375198516816749809,360883442528654209,18035913788301120,353556462529967906,77505253097665,7326633381719234,357314857792658209,353712646914527329,25324958330394432,14691197815455888,349913895248176323,7291393228514448,7289839860802705,7328586241778785,58235679860401297,7291984118916290,7290634594383601,353557245329358435,10823257780720274,346493223068092564,11008722117436417,678146133132974595,353744691316782165,21755253071614512,50349724763323203,7478105101396801,7306440440813376,50347820698149985,21867961277905729,364490027329711395,7738351748508723,7289827584666915,21867961278320737,7738352255900163,350212105918817950,160357351031815922,50347409402082913,526877407515147073,364304477301046083,349950289240433762,75952222486417,21905868166456417,158555829646716001,159305304006480502,50347820739755664,353556067200745057,7289460540417313,346498751126864018,367986186543831555,21492204923004001,7329356683623944,21497684228425921,115073634641000,349966335517664496,678294482640058561,353557225072862982,678712825910016097,349914258518981382,7289831535893328,50364380916758305,10971916150957160,349913874779389513,7326625187266753,350116779934545555,11084029937128033,349913874700237681,368022193360118882,353556829447225488,14659544792973411,7437764605294416,7290218837910864,364527954473900544,50348175596743776,346873619020552705,7289831450060019,25476034810894851,7289823381737616,360770733433281121,76722579814274,367984225741897827,350176099060929410,353706356614054082,7441686713420065,357200575282335747,678182156214723075,21757564148051046,21867961321636035,10823200284598080,364605064312808738,353558394923452706,21492971841364993,7327795372729448,23443620348395764,14503731572892769,11047851701881394,3908318010485905,21718397803669150,7738352348313697,22166152082602083,23293314629379358,7289823381285699,7294503622321822,678262812710805790,77476886258807,58310767030450275,7294503622321154,7290002509342366,8865531036278594,21642494425758529,7365759041498209,29950]
set_option maxHeartbeats 0 in
theorem item_e_1_9_chk : chkJobsTN 14680526 10485956 ones_lit_1_9 4194570 RL_lit_1_9 false EJ_1_9 (decR (unp9 TR_item_e_1_9)) = true := by decide +kernel
theorem item_e_1_9 : EJ_1_9.all (sJ 14680526 10485956 ones_lit_1_9 4194570 RL_lit_1_9) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_9_chk

set_option maxHeartbeats 0 in
theorem item_e_1_10 : EJ_1_10.all (sJ 372064 270432 ones_lit_1_10 101632 RL_lit_1_10) = true := by decide +kernel

def tc_e_2_0_0 : List ℕ := [3618860333626176,364565547191431966,23068283868928561,454487347228432947,23444007692917297,122860508961692208,349989416129124915,173024316562332720,378731116143111171,349951634390416944,357090385389967920,173024316519423262,364313503087907331,18148255833779810,679249797114115825,678108189721568567,353643095666765111,173021193894917374,682052102785553091,678144168273623351,136952111716172082,109785302627272899,349876448834300736,368148979779747987,3844294606969392,188257581888766,14671999907788030,369052282184126978,369052282269061778,172985753253464258,136914142360822371,14579675171831907,23443622299694736,23443600178631312,350138934056171856,679249797110703070,172983637619205431,360772674168010851,172983218906810929,173021585192842851,368070887245561347,7454186168518804,371706234970065409,349874754638119106,23443622299699536,679249797070777395,378920167266797879,353706719497404049,353558386980297652,109784911293070896,364339717618002718,454476241981007042,10858807522944193,349913092107810962,136914134249991454,25251138331656291,151398672855939410,678108189696813903,109785314732230946,681751120266814750,122860509217810850,681826668539493936,353669159225780660,23443719889163185,18073490319682368,14616073368972145,371555179028531857,349950673670591330,346456046362300702,357090385403409216,3647264380605073,678145758103549633,23067876182115764,371818581208717872,10972323709904112,160282361199925152,1671954588776691,679775812188125281,151381623902581170,16099746100540239,681955978158047424,15569820774514100,21865737261690048,160132016157060382,368136451662759938,124062537207981022,7231311996051264,109634647613775646,109785092454883582,679249797111652126,357127788317442359,350136978498118896,364454570719208642,355136410391433120,18111470167872048,378844204853906065,14580042089559889,678145354577238673,678346499039636567,14618421682440498,124438162932302065,136953288361106066,136916233538448195,136913756584481283,18036321569229411,679249797070924657,350026974997954866,18073608334465729,360920249808984625,353633686265387568,3872722999866142,240290337111651,350024260063012176,160282185899245296,371517215271308018,136951710843161137,360920615328811299,14668086034349618,124438162932302019,346492831903727953,346494935179994259,349876685461635216,678108569097226801,681750753052115250,681751136278621271,151344025115314482,346530004615429649,151871490745584,14579672664077086,371781383650997905,3721242848783614,18338062322397982,353633686224841536,378918575016233808,23067876226793713,357126987728245392,360787350433362718,353558541474667201,346344645684386640,454715731340066353,350139696196248862,678258572943025346,357176317564109106,357277680801511152,136914142317894193,678145762138379043,23068267563663666,23067898135511234,357176464329005712,18075080083512195,364414854312776546,360770354200037570,357201353879792449,23067884464146528,158929755739329266,347546791883520051,151380276927386448,682842826381662831,18075080081720930,136915317685246562,349987584553532931,349913495672778386,18072491483533873,21865556312805939,14595326081782370,21503163574964784,353633266687763055,353632769144060881,3720847479597888,353632773427635166,350137347895323505,21530939586225118,349911938113071951,11159015817452830,679386002330589938,21491793373447778,358253767650562673,346531187075268436,18298138917353520,458121255591015938,378807026066809443,349912326846560304,19199882896460016,7327004545705155,351001141700940339,349911534588521329,14580046296050545,122860610842125506,357176317564113506,10934368027670449,454703241611727745,460002133209724513,349912480573911838,357164951565095760,350140487277680926,349998408585372912,349987176658368098,678370010112322417,18075055624088162,10972323709908578,454715730445165215,158929602602342686,122860278319161310,21865572577046355,136925626630892830,158929584343842927,7290004714124542,151344025128741759,136914521436287823,109785328763226934,160282305482989534,369580639782979586,679775810305600371,455755229325639767,109785327152122707,14579827754869726,678182140074205150,16099746187034690,14580453642347714,160282776972063554,678268406210929438,162201976613972,15720108572371777,682857739547995102,136913748111341874,1143593099317167,15720108572371777,679778158577928384,108432486994085975,109784927515143454,21492188870484958,681956002576981846,151341703255305506,151353287762438998,173023551312030550,679249798360681251,109634802959059028,679235707526280002,151381622373296564,681950482514389846,109634745458314676,371790505078955998,151353434561377534,678123595994231631,109784935750267314,151344065939873758,227768080545903,678269955375581378,109634621712058658,124062537038111710,14579785457298718,681938710471058398,109785035124256034,679248231554444254,367910430432373847,678350408452874206,109784937109202231,151381860465457203,23443605842245839,15720108598031134,679778158578068446,136914637356878114,160282597662406870,151381566656291614,109785331221211983,152662062276574,21492988103828254,109785328168679619,23443604231141472,678346494666550081,160282181836488116,678346498911367966,172984173382159796,21542293713696867,682840341126789315,151343112320787762,23443605826320495,108432486739309342,151344065929190686,23444015992795983,21493144553464798,173032523373800259,109784927600916579,109785035123815678,369578295671530462,109634802704393182,21508789648803842,136925642956234563,21865572576461014,136925642950013811,1671955796441105,136916233555258177,151358938301620047,23068292253723471,109785327152122656,14579827754869726,151343894655868894,678350408625220431,1142029194837428,368061518583769983,679248235885273342,679775812189894962,14627812102651490,151381442923361090,160507739726816470,124062594538892254,678193245113084738,678350408643755442,678268406210791511,109785034954388564,21865680185149442,109785327047877406,109635135408515955,109634802959086846,151343226473160670,172995105593502545,15571384674564099,21503310301817664,109785424992418083,23068053481201438,21491521961686270,136915312602608451,136931122254541635,23443719889738755,199742102905630,21865680185158942,151344065885840350,151354983739566927,14429373575454543,1143594115872962,678333972341279522,679774246079774807,21865566140872994,14579672664187678,681950352043993983,21491579038215458,678334011066381123,679248232845097271,160132016157613362,681941130221428702,679775811595353524,109635038671289778,173000584896260929,109784927363161923,109785034953944350,372644493827514622,136925642981875678,678259037546818383,23067882105847895,173023156181082910]
def tc_e_2_0_1 : List ℕ := [679249798360681251,21865557984493652,151344065886725086,682841905193364303,678350408625176642,1669607348780468,23068053481137118,21540738112627678,679249797325535235,109784937533893922,151390861905044254,172995121905380175,14618125640936643,678350408539392002,678258077009983778,681940153191316916,109634745628635764,136925642951810880,109785327133543217,21865696492725214,172985582038625089,21492963574603587,369578295673159875,21865680015401950,160132016157237502,172985582044836723,21508814078290774,8355923354990787,23443622299378462,350138131912270078,353567934568143458,367946677573514014,353605768246153777,18262130784281566,681940547357174592,350101923886901666,368152893779268243,18111470422676018,357251462269037376,350101883120472866,357125830026416928,681828234025595760,21865556313705906,109785302628595490,109635017293905459,350111292520555250,21865556269454163,124438556821215842,3946788693997201]
def TR_item_e_2_0 : List ℕ := [tc_e_2_0_0,tc_e_2_0_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_0_chk : chkJobsTN 31359005 9699333 ones_lit_2_0 21659672 RL_lit_2_0 false EJ_2_0 (decR (unp9 TR_item_e_2_0)) = true := by decide +kernel
theorem item_e_2_0 : EJ_2_0.all (sJ 31359005 9699333 ones_lit_2_0 21659672 RL_lit_2_0) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_0_chk

def tc_e_2_1_0 : List ℕ := [3618860333626176,364565547191478046,59137762818120241,678118116713421363,681902196512450981,681901413754651415,108658139564290663,108657743938647889,21648144997873250,350212113662957379,349912368205775184,681825936527917296,59513502949117351,18222724328182320,357164568351037297,109784915453975138,190605769484542,15571388609964286,681752709953445745,378806259911953175,3644587535378686,681794713700869918,151379114850994962,346883012681545743,59137750756505424,369052282269061683,18072727865745216,59513478452305728,109785302627696834,109785310781437683,678726132108577011,678145741798303511,14580824846903058,172989667086202370,172983629675165192,371705910586080776,109784915126350704,678147307480721662,7476969673664279,678107111090803346,681790274549868311,15571388525396759,59137355302516659,364564810846421089,346348559473330419,172989667086663216,109784911293485864,364568274739669246,21679276351256212,7439354709042097,151341546767602225,349913100104248143,77493234419954,346342542363565630,7821299656373808,357202190142263858,136951694356294464,8357488912203272,371532918921458569,357164568854378498,350137091715703774,364566710333458992,14616073408767742,357127380311689873,109784915496428784,350105796863928574,371522050033310257,361314721559070960,15571390605442610,357276560286012002,172995121886183665,43171053201815048,360809080325881353,349885858232867617,353669147646769200,368589668507993662,10972323709904112,679765634464831296,58310775777837140,160131900308136190,58160593208090590,109784976773881822,167705688547294,679775810987538434,679775811595352837,678712042636463538,678713608668692564,14578099268107700,151347832912944962,678119665891636047,136914515158875767,172995105585539926,136925642956234582,59513198838354550,18073490324106048,14616073373395825,678145750521334417,355140324605050277,18111470167872048,378844204858329745,14580042089559889,678145354577238673,678722222778690647,14618421682440978,124438203700936945,136953288361106066,136920147331820360,136913797353116168,18036321993902696,679249797075348337,350026974997955346,354612745201900225,616018362688752,59137750756938435,371781380142549602,136913759347534899,228190291181576,678146149652746802,14584497933258836,350030652158965584,3608925346309918,136951706792434371,678722218319637704,3684078078356087,59137351097826819,25248655650083331,21798393721321008,346530008613694272,350061824088760176,59137351188654960,346267789121186782,14579667062346243,15043806348982274,371554383892866242,360808298990259027,25287382471292977,59137417853337844,357180402581328482,678144583839905714,360770745579356946,160507640965778064,59137355302516417,59137351226970721,136971296121484801,349887317762856776,188661147582288,346883012157054526,357276107176058739,357202536209980990,59137355301184752,136914142572698163,15043809772518920,346883012681545730,25362275539608817,350139696367814206,357126263571170498,7254211979593970,357164177485215890,136914921084625969,57578162554870472,123235944981926710,681826668539493936,678722218362530228,371553598380424613,43133105714453043,681976225598884047,43171852182121063,349987058599205391,350101341041467200,353637510319987536,349875529505819280,354614311955188272,353632871527488052,14616081618130801,357164617767916130,15035196609607729,349911657472587362,364416420849338931,350137091715702526,346458391626631728,679238059992680596,347550705830837669,349962462497788465,378816463877465282,349876697777607507,58160864760864576,108658135318413506,18373699338029617,57561272661961776,353633144211957041,14654914152878691,350100175081466929,43133109881591664,346418209457174031,18111515645965872,43133105714448578,681976558474665807,189072826722919,681826293341517411,10896894004129543,679238061947970482,349911919589309202,681826672490273331,349914294654715975,354612745203208802,108657744109397232,14591453061468816,349915050195794257,360770337935940147,3946004831614657,108657806660804158,159305367110032126,123236002058215390,108657805556589118,58310824693156034,87040879045442,59513254810297441,108657748058611966,109784977877967646,160131900308071390,58160650453918270,109634802704393182,678256510049853406,678712043151343703,160507796972176146,108657879110131678,59513140488315454,109785035123860030,160282198044188638,679765634537333952,678258077453237015,14579712498421349,679775816504929246,15571385087737266,151353312211410910,678273779472629967,172983349855735410,151347938917570390,108657863736754383,678181473080453374,14429497320624199,160507797226979522,57572683269562176,151353434518014152,679765634537333775,678712044356352791,1669606742735623,108808152298299358,108657862802677726,59513140488315454,109785035123860030,136931146702462942,108808038760790223,43150370975753182,136925626648752968,678268406172800847,679775811593584050,678712043745885618,678712043167267589,679775811595353524,57563349014349908,43150476986643272,678193261425155919,14579647277416519,15035195502111554,109785034953916610,58310899011101470,109784927515272958,57567187638035422,151353434523359048,109634621725504335,167575228031230,678181530156540478,59137359865953047,151341587828777950,151347832912926550,59513084791437519,136915361764615966,172983227230402769,8357488790150998,43139412367646494,136925626648752968,136925642943682383,151347832912926543,15035195506553679,678262820876135232,58160593377774343,7833823736898526,678187765806835966,616015365618450,43133934843207646,678268406172920648,172984059484777556,15035196766206152,679238055703178206,151343153514096402,59513084779935855,108808210478409502,59513140488380158,58160650453984222,109784978302575166,57567203947323358,59513197564330184,679249797245116225,679249798360677143,160282247302546868,160282305652728382,58160485599355678,160507681716051934,14429538089378782,678712043153111234,1292318095916468,678181530411429118,679248232248787026,679249798957875287,678712043151343698,59513140488241938,109785035123860030,160282198044188638,57572789255479104,679249797768788264,108657741109674068,43134718025605918,678712042571194184,679775810999041458,679389912163401812,678258076842769157,151347832905813620,679248233001695446,679778160038592599,109634687447944818,172989667055840065,678712042486259528,58160650453863860,14429481183159070,109634687448064990,679249797752862914,108657757417126661,160507683074941726,123236002058150686,136927192159908674,678722218325139279,151347849213267380,678722218579795791,679774246079774117,678726132803059799,109784976943547828,109784977877846211,43133152085417950,136920188106666831]
def tc_e_2_1_1 : List ℕ := [162079630073679,58310882873451262,151347979674788830,151354983739566927,14429373579878223,1143594115872962,57578268559988546,136925642956234568,678198765190717270,15043806943525639,678713609261463746,678713608666922407,58310760672738053,172985623641531358,136925626642559816,136925642949875528,172989520294966102,151353434523359048,136925626648752975,678193245117536079,678726133992144306,57572789250099287,172995121899187016,679238055884565334,678712044353698565,679248232843328948,160507797226998551,136925626636348225,43139542832437064,151353434529690440,678713608001811286,109784978302529972,108657756296323870,59513140658313982,160282305482925022,136931146715722560,43139542838768456,678713607989305167,59513099898305972,59137474929566686,160132016157171262,43134718025606110,14584391903554376,678726132278446082,678258077014407943,43134652051570100,151347832921027400,679402434850532175,678712043927256500,679249797752863495,7821300989640116,59513140658250526,58310775094996222,160282247302563842,109634745628238398,109785092454753022,160282247302749982,109634802959131390,57562508246393086,679248231650896712,1671955032029975,353669175616085566,136952095087540274,58160473412419688,108658155874374193,18036322590214753,18072377756025075,59513474381487987,371553609457410622,349913149434374398,57560897294130003,350101349360639816,43133480961223539,349987058641681928,136952501654856670,15035195319280335,679249801147184787,136951722847716101,679249801361300175,152250767328005,371555574295044862,109635025278332158,5042]
def TR_item_e_2_1 : List ℕ := [tc_e_2_1_0,tc_e_2_1_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_1_chk : chkJobsTN 31359904 9699488 ones_lit_2_1 21660416 RL_lit_2_1 false EJ_2_1 (decR (unp9 TR_item_e_2_1)) = true := by decide +kernel
theorem item_e_2_1 : EJ_2_1.all (sJ 31359904 9699488 ones_lit_2_1 21660416 RL_lit_2_1) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_1_chk

def tc_e_2_2_g0_0 : List ℕ := [346269371029881216,32766665074053700,353483278671200260,683594518643666499,364452052375223437,132303405496370,28933175212684606,14502944609501761,7252251432044643,43361658757573729,14917051974984288,367913781914075714,80403314733110118,227415609833280,3682142596675634,678186812032156082,25401680722455654,455989582135878,8865524747290227,309303319099200,3759985199628720,367913480860644670,678198553358096212,353483250469853301,7665555274039393,678106991249353828,28935434474422389,87617210984792353,7515261615846718,11046326936832003,158556379850744833,43359701779916161,7515265693497120,100844675561687043,32537708426852171,32763143174012931,353483633736548788,7497282732715587,23443595973476354,7366350269869347,678107822759645281,7294509821445431,21793151003604576,353484424271177089,367913781366442182,346270153660332938,47043368092394502,47115810222124038,382339249132152458,375125720772068934,353483633358369795,43527578863048586,25248668155361286,683668297894390368,346270141173999661,226249706861569,346270145355240433,452462625455620,172985753253464691,43436403890463747,7251468439762946,3832435307474020,32462539312387009,32763122700793344,683706836783038753,32462564615830573,367913814275064148,382339249132147590,346305353384153094,353483633358360580,455972723057667,301384471708275,340499851739380,683706836783038800,301540961167501,346306919113359696,263006966937484,25248668009398898,353484029064964800,29009823135722788,378729569924702090,683629738664693957,678107032187849485,678107101050390637,360697146090670861,25323804730450947,227823584477521,8264357171398994,100901825032726846,3684057691944769,39829472302551984,14615653875646853,375126515247071234,22692743757693122,533979474684235778,14580543330986302,14729956640713826,14655190873974241,14691581126475360,360959361881439936,14513878726391810,346268572769540064,29007845860036610,25398949603484160,21905505367649573,172983250528206528,154631695021270,375124155008078736,151875735303361,18112632031061232,11121463532353417,36155566095906821,100844260903835520,39826740889433571,25323804562341892,375124172236342801,533979474684235781,14580543330986302,189427640813666,8264356956832080,100901825032726846,346605149618140993,379030152976238595,86087052195721,353483633357891902,228964810752485,19917294639953328,14580445827797187,14734746622752576,156665605321730,377309808848113,25286599020824496,36334055247012867,173041178555418627,40016926908315478,414107493756292,154250258337797,21945805081362481,14861871547172448,353519249131934208,14430967626235392,377680635740165,188644800282676,683668888787847217,228585913733207,32462568170735857,353483283043123536,527029282994683491,14615653791385058,14615653790730435,100846713817811139,14664174371832003,18185057508280517,537435281574199778,346268180247773281,416427315333123,534016933372625140,7289839774319713,353483657816431200,37739874096120289,377314903135104,36483558117212596,39751600130007936,376620498837386,25477591921510323,375126495328599648,25248668053688165,25474106539427520,14861871547172448,32537704594969061,39977050850754048,20067170118893952,14654824126145381,14615654471062466,14655188922260256,382338059026424835,228173899677701,683821526556837937,25248672380925037,21945813236467392,346270561095403104,360697537301022723,346270151455531877,533980171997319363,18260194102550782,25248671956231013,14616436504264898,683854781868984288,25248672380925037,32688010143254208,382340435580845568,346270178247967104,18113414789745124,678943744976535556,678110513489557549,349873987522444333,488493860051525,454835615220336,15331860524197489,36973554132870148,79148820533760,346272085842306718,151129224658949,50347003545363696,7372852527412417,79877305569134786,526802255038236866,50347372416676126,29687638424814049,534208317360252388,678938259469676830,349873966319764518,36150086785185841,151129224663552,451667723849374,150689581204080,50347372414013086,29269662242439361,353485631447912454,47045716368026214,683670846710790149,18113406636018829,50347034123166726,357275703892147009,46965483869773705,14615653790716512,7738343684563970,36259314022426270,14503776056524802,14616436633450176,46965516391268354,376605019948273,50347820697302162,353484069792842209,527028524613163108,19917679646942878,50347021972699968,3682109038666945,353482866905786014,678943738774545414,380049461131309,36407630827929604,32462567834969092,353485611057853898,36427590642438533,488441287255008,346271747458250257,39751624931328006,58235618114712841,7738347585816772,353484041216311298,36258123812783616,353518466480327234,3682141745605440,678110159207153713,46890722168377634,46965520381036128,353970117834730368,36276954784598022,377884818234048,47190918447581424,678108161691353666,349873962205722726,50346997515897026,18224167030520641,29009803263446498,455581767555337,50347820697698928,353819045408753857,87166949488321542,21865556526576382,353485990163644802,3757278588277350,353485989785088766,302148713299973,15335780636786928,18109937221650629,76534958311104,367913773208724533,188645096227009,76531094618736,678106995305850100,7328178853595238,43399227138651648,57619208590309152,14508399367913964,353485981631711237,489224002535909,87166440468081169,32462564141233157,36073792823722609,46965504243451872,415269319362144,32537712494297092,46965520720783872,32612861553034944,155039041631497,86791221794046580,346270932510202752,14916232612537350,187862895809474,46890343188182261,20067969142577760,14880821145744582,18092272177502405,551938225669710438,57561268206413470,36484341129806220,526916586299719945,346270528987453680,551863419306402822,346270536634274110,382340782034159622,380037066375172,230159413177394,353744683334710610,80403910161334563,413687496380734,346271002579603774,46895410564946448,43664219061152256,367925930309085984,678146908117008962,414083032576141,3606988760856628,380028911331646,353483340073316638,100844260142077585,346270920119580491,376518727490064,10896029287032289,39676479843382371,36907013477643360,36147062848688640,375126539706100224,36450323234123284,679778164782148614,455210686266455,36229275521045328,79072895624064,36149499878971678,7326613171266432,18335359321187333,18034768352397414,10820884539257952,266138074063974,8264357170072081,43697062235318590,678110171038728198,379030149757975693]
def tc_e_2_2_g0_1 : List ℕ := [36148545682145765,7326613171266432,36144664551899142,36907014423361537,7327395929018880,36144664551899142,25248676164010465,100844296407673440,39713999652550475,360699514661661701,263817998134755,43399223319914832,530221381579261728,346270920155726307,43771816029367302,491575968852480,346271009799629331,346270936427817792,488441292585792,7591001670577680,115848588192650,22057331841709200,36482775614226913,454835614837632,14540508877253235,14883365954322626,530221393892132352,375124154953236962,58310758957280353,36202189014319106,10820860089521089,43435237990676064,14841087993446881,375126592958982626,346270956631649862,100902220489801734,229743488185547,36224856375773521,382042714733376,413296537683504,678107786579242132,379030152803273479,376547350855685,413296665035092,385141189322209,353481685080735892,263007046904833,86791222048850545,22058538511970590,368399474968886880,25248680449717253,346270956801550944,25399324295332368,47190954624450144,36278520124599072,367910650331740032,489223915831778,376604595284496,25248676979718196,346270956801550944,80403938402586629,346272085840969733,46965496259589221,300970374612768,346271731150777777,36229275586105828,3644520613470720,384448057058785,22054984035434832,25398945232413699,80403910163104037,384448057509893,353520815375628338,80403314731368292,39676479843382371,360699502861467653,455610219282438,3757262023361136,18034760198698224,382338051718054082,527102834033060736,100844675560352062,100844342441109995,263010779182561,346305354075519026,36222508101943300,36907014423361541,3682183521720288,29272010857316688,18034759858959552,353482479602454533,360697545453855746,152450445607106,378871290004084,678107786280173808,491576393484397,382338133255323891,36907019680923652,346271002579505664,80403918315946275,21875845931384837,346271711281790981,21491442974256000,7590997890957612,346270920119580480,86791222011248646,3607339274901312,21904698063819838,353483649664035846,375160153997574726,29759652103891974,36907013477643433,39676479928303104,678115621695112704,158555809303069749,489223915831777,229376740313427,264572304556369,21868703670482162,3682113027088992,14560509795444382,7402540587936961,14616436378199046,367913805865648322,25624375402051586,384448121667264,32612862265178162,3757286488140384,87166342414762612,678107027921200131,7552830338363437,87166945746772998,3682508483893056,346270528480455742,43664219024403462,47190918102575904,14560501644385056,7404888861333697,14615653620409347,47266062777759746,376620543798048,100902217353836596,304533646129163,678107582693572944,353483250469853301,100844292503715844,79072935838284,32763150904403230,100902216535474465,367947040517830668,678107582650423104,353483250469853301,678110517569470468,15340477144616077,25323808894009348,14579663409727680,7738347840662112,489223831785984,158556379851215475,21719971344679393,29006300980505184,3907547440372224,346271343850499134,7404889116100704,7215094393473027,375126585738854501,11046331012377700,384448066910016,25248668825998229,132331251755712,46965491931425854,50976]
def TR_item_e_2_2_g0 : List ℕ := [tc_e_2_2_g0_0,tc_e_2_2_g0_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_2_g0_chk : chkJobsTN 14694862 10494148 ones_lit_2_2 4200714 RL_lit_2_2 true JL_2_2_g0 (decR (unp9 TR_item_e_2_2_g0)) = true := by decide +kernel
theorem item_e_2_2_g0 : JL_2_2_g0.all (sJ 14694862 10494148 ones_lit_2_2 4200714 RL_lit_2_2) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_2_2_g0_chk

def tc_e_2_2_g1_0 : List ℕ := [32462922476519808,14880250277803275,678107786579242180,417210073584390,18109908980859312,346271747628105408,100902220484111232,353483274976100843,342065583664134,25323808720177488,47115810216405696,29063054976763680,36276942553565473,264572304583873,346272118454606064,25248652257540098,15034412561025602,14805129992947680,21793583324554084,346271714843323586,346270145512799040,158613757803095043,302951555970529,415644940173648,384448122961968,490006673621429,353484029234820627,29160895389134116,32462564054966784,21721557287071157,227806810794890,28931567636252305,32462567830992480,46970563466484145,678106995162098694,357162994765707565,7294509780074593,7327396014400614,7738343594795520,21865580812256545,58310763331848195,21792816594183170,683630126518763715,7291584330605879,32537688117645601,452450862899808,7219008182412913,76718684289025,537510389511665715,100844300570325310,10896021218239587,21867913117241856,375127326672551616,7219008182020998,353483250511380577,22692173971783777,683631691613687809,305283781960821,21491406157676691,158612958734773059,375460732777568065,47115810304395267,7458100188795796,11196579998121988,158612983324213397,11196579994177633,28856374323909504,29309974058967648,382674628612366848,50406495599158275,346605149618076481,14508399415677894,7294503577213440,678107043973454115,7738347585816678,7294503537405219,346270528478675235,18109908770317158,227791263306240,357163011063457438,455964948431285,7219008182412913,367909476284388289,353482067842329697,21774364816223233,7290222833378689,14615653619992515,360697162482219840,339717136435465,353481733366106736,353485606731899908,7515282150042630,47268802335826950,47115810222133254,353483633355236448,28935432693651338,3907539201701376,346270145355240435,527066855283654148,152654288781698,158555434698779710,14578962865818721,32688018466831872,158555434699685376,28931689943884801,32688018466831872,544874619545353728,10820880376558846,77688606242400,10896000663195792,375123795978240004,7328178682859689,300587231259654,346270520326275121,21869460206871555,302164891181664,187882342125168,526842183499939728,28936190905574401,353483266734785089,489224133918724,451683947167635,47190951101399377,346270528478486304,346268962963120994,50347396878649538,263007003082945,14690798539196017,226233521897641,8865518887911314,3832435307474020,47040636679241617,21870652180271904,32462563843514880,151875395564736,14618784907275504,151186255404938,346270944487758771,14616464830000322,678146907822520201,14729956810573922,14655190873974244,14691581126475360,368173257671278272,14505268380973058,14504510250506016,302165061042048,36334051340922288,228182347579683,21865556525165906,353482504448901602,151186255404937,14580070589127603,353744683377154560,36305855761404770,7291372508472192,77476801303493,7593558966366526,75560886042913,75936088453438,265391582515730,14664174329816401,7437768934344576,22692148410864578,360697146008389826,678108169296129026,530446815652755554,21717623281886494,379070811832647360,228964810752485,14431313993315760,377680635740165,18410479618413748,367910271351553536,353483633358803138,3682113112000802,22692751913189714,18109909025574914,25477591921929218,353744683336466112,36276954866878467,14615653790735232,158572817764337859,14664174370062550,14617219220481221,683780415933468677,187866371082349,39901877609103696,18109912760474496,32763150986803083,375126539791007232,160357326402078889,10896012982702085,7290622627861637,14580543396897793,263006958090048,32537700349130257,100902220569017856,304505350567011,39754319400576432,7290620408079840,21720387147171841,14861855239681632,7327395755173349,28859920946989059,338151747359328,263789674168656,341282823423506,236382831987024,18335359450349809,367910271266618880,76543197401093,114282934567059,263007003083281,346270133275112977,29009823135732292,32462563882443264,7297707789351817,386319189349886784,490842133420613,454835615247987,14655557793900145,87166949441421316,417609439064830,7517696096112286,683596084709524033,378875579223175,7290623301138485,36977467880236038,29157377056814688,353484819806561377,76800547160256,353482891366966942,43663065606052229,47115806352763488,36222141009540723,14615653790716512,7738343684563970,36261686756976286,57570335041545218,19917292814696652,36229226608926528,46965483861295108,46967424278022338,87166937380317792,417609439064830,40092854413797022,46965520469901316,382338140900115985,36229226598261605,14506108298099520,382338051123516000,678108169298764802,386319189351610466,454390900457957,32541198215722416,7289840008143360,12700253634872928,353485598488372706,46890372112810465,527028472084566816,29763565932184034,159747649053794,683854777793858165,490006802810982,7438372055332370,36977461678679234,7517650742687328,46965508618420801,353970117834730368,36276954869541894,14615653790735040,57570334976526534,377310110515404,353482850600110129,151895950654346,417210115129968,3757253789111377,14617219516858608,7738947119237088,488441032851458,353482850600137970,683744025384566786,346270536634189926,12737817941280774,385181892486626,376906034783665,534242367870861748,36183762012054814,46965516393037828,32838263036412433,386319189392327233,338155442049029,491572444004784,377884946498161,683668497957913010,36258906547519778,18109937221655232,544724676418139138,488440992596065,339717348753555,3982712870634096,25398933426496515,21905505367649573,10971141419073216,43362445931062373,7328961695430240,22241883301590912,7327795202879230,375126674496247392,7440125361435937,40017709666027200,75968403406945,22241875147895957,3907571986474177,21549721483865854,7445575834141164,21718038873360481,7329744372271105,380069676431040,353481701598785278,36973554132418705,7329744370055040,7629540305338467,375127286243217413,678713614272673254,43663440677484295,37725001612770912,382337272189601664,353744683336885249,376514903605731,58311354521765909,43700225881449214,15035195362623264,683631691953426437,18335363651095682,18109913100208710,7329744378030985,7289889202967520,14841870581367270,376514903605730,368399474930862101,58310824693137889,530296526540722181,375126592958411038,229776442832404,39906973480117585,385141134486409,36185327187937204,11046290245051393]
def tc_e_2_2_g1_1 : List ℕ := [375126592958973459,116630996963333,7437764987486353,21645646475526625,22020167073627744,264572431105632,11196575706710113,11121838521836550,7326613338955660,7665559434966816,353482075993425888,7328178513432581,36301165237127136,10971141589808640,79449917027329,375127701617009713,57567204012644838,683669308744139240,349873962372053090,43735205618712770,21548563870970882,14655557831491779,43751488188602880,21491443144084038,40093637176055926,491572359070176,7401757831677267,678108169298764802,417210077143106,40052191866919198,371779423066317696,36201809949189123,36145797836351041,48848827940831713,678107786239033346,417210077143106,346270934253994612,25474122846849122,382338140474769602,526991702552432645,39676451395544545,39906973480154117,349873986752814986,14615653876319525,452487341427270,8117964731723379,452458680873986,8117964733926000,346270912173241349,14512353778225157,353483633358789504,14582794186533894,417210082421568,80403930333366196,488441116901381,25549259440961040,50405732967836256,683668089724354568,10820888530265186,488440947068929,36482775151988787,353482100454569856,21720760265124865,7326613422061056,21646037807576165,263789674173024,58311395331932786,36221733498802181,368400279854333957,7365390085767170,527031602735344130,100844260141851649,43696671149261281,491572363493862,7590997976777041,382340435495906406,375126517542988806,14635242863221344,151875480513408,377721403942174,43771816026916176,12701443741470722,46890363573361440,346272126608300544,678107031933042533,46890351172039778,375126927012546048,346269354765571680,41486592393222]
def TR_item_e_2_2_g1 : List ℕ := [tc_e_2_2_g1_0,tc_e_2_2_g1_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_2_g1_chk : chkJobsTN 14694862 10494148 ones_lit_2_2 4200714 RL_lit_2_2 true JL_2_2_g1 (decR (unp9 TR_item_e_2_2_g1)) = true := by decide +kernel
theorem item_e_2_2_g1 : JL_2_2_g1.all (sJ 14694862 10494148 ones_lit_2_2 4200714 RL_lit_2_2) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_2_2_g1_chk

def tc_e_2_2_g2_0 : List ℕ := [32462555898544512,36219805136621670,537735856315171009,29007862166229310,18260226802216037,188644840538306,18034755996156242,18260227057010953,14615653620004226,3982688028997634,7437764732682868,7217418203919362,76359654024289,7328178513626449,346267797487985763,14505349726287744,7329744409858560,7289831704868544,160357929776160576,7289856251421701,18335363311374434,375124953701758656,393123688035840,7364976285487249,75935745598469,488440947483797,46890330873974835,21866159604110112,415644513735168,11196575663367316,302951555933282,11121464130294768,160357929774327172,7289856251421701,7329748019586241,153061767231264,678333976742016338,21866155481281826,80607746672740,530334840692302896,76327042850878,301378183889332,47190918108276144,75928060330565,376514800100500,22692148409558064,10896033532880065,7294503539160576,353518466161397765,14430185038292065,526992089602295810,7553612928043202,151129160082434,14580046125720625,18260227057443842,266920577104704,7328178512953682,43438373096929248,22241883343164192,11121467606443201,342065240377345,533905846529172624,76327042850878,353481692894724532,43664219024412677,378096306416522,683632091020249012,12700257708193069,7289864491530048,28932305653375584,7595946715783680,36297245201011392,14579675383786368,678110525723215874,377310063670370,7255382378259742,360695580534379008,491572063568453,190214559544563,14505268295190768,7289093791738848,36145420809648000,11046322943566945,22692148410023424,11121463711814593,36447664943939425,10820880461472865,416427613913186,14468495411211550,3907547440367716,353485239640337470,527031602739836809,7518404981864450,346268979270116354,683593752196417539,12700257708193542,7289864491603776,10820880631346784,7327396113684362,43434459223073664,100902183923225376,132294351127011,75936088453438,75943940456881,7255382378259742,39977018235823201,346305353383724928,14690798579220865,151129226903232,678107786280173812,416427316671573,14916232823538001,12703792014839810,353485598743194725,490006677160417,375124154994635380,158555434360356866,375126927009897046,36221725343278086,21719971812750505,367913813980460640,346270552941650789,160357326484396227,530296909299643394,47040636679235041,301011143210784,29309974058954161,382339644588343300,7667512085390308,353483270686467075,58236217928529891,683632082866545310,346605149618030709,8866110119371777,339717008130433,360958579125830064,683596475639838723,371741117028121350,10820876385687433,58235679860396640,172983219481696032,353483633357937219,23443595887417225,112717463233633,353483633736548786,43735036004209347,346267788908751648,678106999318146148,158613350378158381,10824366098359489,7306251103581792,367909867573493764,43359318638106505,76335193276420,530221406375781022,346605149618908222,47115805972718595,301378160874338,7365367577199024,7366142183482633,28931689941682274,14635234794419712,678107781991010402,21980621832201333,346605149622477312,25323808978990084,353483649959952678,678712831684766691,266174340305670,43359481457243477,25549251202308102,43738949793158112,338934358752768,28968320751879312,32462567830992384,43416068789993808,7290222830724481,266137989182406,455614060345397,32688014310372243,8865518972861952,530296513839014688,46965491931424321,346267788908751648,7291502859248643,11046290158817382,526727110163005707,10820876427090529,678712831554654816,266174340305670,3912647432500565,100844274155629630,14880254120202348,375127709768994820,7422500741879616,367910650332205060,367913781364211716,526727110163005706,10820860120498274,11121435161450689,19914540461604868,28987885660668289,367913390110507297,346305353383683169,353483674126958596,563139836176720899,346270520327676574,382339216517686275,80403314769395881,455618117790820,12737817808994736,489223874285670,338152050807987,58236217966559568,353483633358323718,263006958163776,3606962294882933,46965491931425854,21719977544913696,353484029064964704,29160112631344420,32687998294860288,21871064109837747,25323804772499040,50353300001830227,678712831470600680,263043309146886,158564990186883410,14615653791385068,152646264225987,25248668146513922,526991685989742050,14580445868458370,14664174371832002,18185057508280517,151879644463108,158555434404151778,36220555534289014,302552194065506,36219784924809456,19914940248625417,21718414112016866,14805103343786688,339717136426178,679776593062349136,100845148367731797,228981496873347,14465364381379921,3833972287193092,683593364888654018,226225422121261,14578505073995090,28859542135336036,29234829311156832,368249185302520320,25323804901214211,683671245509984594,379030149412043526,353483658197729669,21492204923045475,7437772925135329,36447664946706240,25323808809074692,22692148410864531,414861884237285,29009833417691141,8264360990375424,353483657819080898,100902216504489989,25248668051027425,36224290026210912,338934422864261,36305861823627600,25248667976644613,25248668113847904,19917288308736482,32838271273746436,377289426304512,36220571671871380,14541291714894720,533980171997324064,36185327527653694,25323804562341892,14560085889221137,7516060850857057,22692768432546819,32462564098306366,36445602519023952,346270528479117316,415673009340196,368061714433198128,75936088443434,375126902549554321,338155526983685,264572432843184,58236234189078865,263006959325189,25248672295990801,36222230766012000,375126676109333376,548636117091434500,25248668051009854,151880660384352,353483633357891902,39751600130003429,12700259704116096,76730732651617,375126511296282963,563063908671111172,3682117189740862,304533720494398,263007000428880,32462563711648273,303751173243270,58235679861065136,36276942845952005,14429373914110464,14583169003143173,47266062851257536,7738352255434946,14465364421165061,50347372414353413,14583169002719624,382338062761374912,14879459303442818,488493860051522,454835615220336,679010273189342835,29160512503724162,393123642218378,46890372070393872,454823600063091,7738343939377778,36220159827256990,18072312020163072,360698719630805190,14916232612546562,526918930497995234,76108754591806,40093637171781694,367913798220644934,360699527362908966,50347820697306822,14506866466357633,14583209771358720,18185069909164080,7290638882242754,10971174118901958,7289839944004609,43588279452349538]
def tc_e_2_2_g2_1 : List ℕ := [47040661481089920,36560321337416306,376563404012352,36220159828182770,18224167031364288,152246394544996,346268572174329502,46890371731544304,43435246233342000,14617219391226050,386319164898484032,14582794141827458,18185049524450496,14506872628147202,47266062892794050,3832435137632454,160357326484396276,36487112849530942,32462580358840704,379458528215429,50347025963735285,346271335699452299,14583169005380452,377326371124681,678110517571700976,3606993080202342,3607000894200432,86791222051504756,39676476110192645,679776599519612933,455194208943189,375756698576497,29160475477484690,346271743853346821,360699527362908966,57570335042029254,50347026346770924,346270944665631563,414131954965013,3757278331302917,46890363745963678,36220159827297888,346418905922689536,14786327731636229,7517650742682721,7289831875624801,43775729814758406,491576223656448,353484906014140946,75960470043456,353486022400779934,360699094702227845,47040661482393606,683671245766558322,386018611299073159,353485990163644805,50347820697306726,375769055232481,46965500210774549,376563403114080,3606992954524180,526954109753033186,904075267277282,46890363619344628,14883747993967200,14582798346534918,353482275928716480,43360492693211234,346270561092712032,36162023645989062,7552830256953024,7589664465085446,10896037443892225,346270129415442437,158616509680230912,14582386248459382,29160475477936133,375160153960857605,14508405784479750,36484341131575778,36221342367840864,353484906013463232,346270944660710406,413296457573382,490006931964530,360698712028066323,36484341129806210,39751624591188576,3757278329994122,353484424270394110,416427573666822,11121430981460018,3606956134474921,7738343638106260,11046331097330882,489224002535906,353483246392096273,21871064109819459,382010093595530,530258913186301488,39713999644468510,346267821570490465,382010157315265,11196575704941072,346755439287977472,367913423027589126,8117964733921062,683594160349040645,349873987597646978,86791217633132837,116630996926469,58235679860392464,683629343676481541,3606992740464770,46890363660153118,382010157319680,21865560598914192,112717548168289,46895410564946448,43664219061152256,86790618675768096,227827832979937,36183761672307025,451692145115233,76343350994065,39677600981726356,533905838378154816,39713999644468510,346267821570490465,385141188474049,11196575704941072,21548946879825408,346270928136045036,346268188357291105,43362828731593829,46890371985468288,36184597598362224,382042714733376,21548930575910448,380032983807180,43436412043347504,58311354434185728,75972393566690,346270934209803413,7365400191673538,375123376314833089,10820852009257153,346271009799620066,526731023655124997,346268579947610594,76718548942945,77134302315120,376687745630736,4474900]
def TR_item_e_2_2_g2 : List ℕ := [tc_e_2_2_g2_0,tc_e_2_2_g2_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_2_g2_chk : chkJobsTN 14694862 10494148 ones_lit_2_2 4200714 RL_lit_2_2 true JL_2_2_g2 (decR (unp9 TR_item_e_2_2_g2)) = true := by decide +kernel
theorem item_e_2_2_g2 : JL_2_2_g2.all (sJ 14694862 10494148 ones_lit_2_2 4200714 RL_lit_2_2) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_2_2_g2_chk

def tc_e_2_2_g3_0 : List ℕ := [25398973980573984,57935100530110757,47115806270902277,21867912777499155,375126495332585477,367913773210484741,378097495455749,346269391073575444,11121467776328688,36261267180235945,346268212818458112,375160206444780101,527030090298612198,10820892694717921,22059321269659105,367913394398868842,378097495455749,27165609388671508,25248676121109509,21491442804386400,346304570756825580,375160153997574726,21720760265124870,25549255491453505,10971141419073120,489224129541121,683671220752011315,7440125361436802,367909900187973312,375126910703078501,18411670180249441,116630996926469,488441329680912,46895410564937332,86791222051564320,22058538511970590,368399474968886880,375126503101839365,346271335699415573,86790622282822921,14582794230300865,678110533879587843,349873990992443522,375126503250051077,377705096930306,489223915831824,375126894395615760,353481698968888321,14544422576640002,382337271849858242,76318888944481,375162502230254741,7590997975892066,10820892693390339,417633900144097,21552481689854979,488441158042081,39901914426553872,678107027898630313,39676480183122050,25248680449717539,47191293009455616,7440153709266720,266138078035974,488441416385137,346270977524478483,376530853658112,3606997369356624,86790618675708532,380028912685061,527030037597487444,86790618295713793,346272093994733573,346304570756825573,489223874294953,353484029149885968,301411053601060,28934707519374768,14582794185225481,346304570717961024,7438368191643939,50347372415238149,46890355338243368,47191293009838086,534213429571929888,346304574363119902,25399324337799745,346272085843241568,21491442974256000,10896086531009004,367913781364211717,8884286493610948,158612587822476577,7306440421155958,47191317470623302,353485207024597898,160357330729354752,36145587703578721,346307701408413701,25324204010913796,25248660153403398,39751971135233929,346270194765992640,7298498691532805,490006929310278,46890372070821936,50404954462507059,3946281557621576,50404546350567984,21755188202747912,160357507561488868,43698264905641057,39676826383874953,346270194765992832,58235614723462085,158555809303069157,678145342390428684,36483558075640917,306897966922560,25248651661264944,530521964391647810,353490466007753374,29272010857316641,11196575663367264,360695586606769153,353485598488390753,50404917680455681,39676826419200099,21718022562363264,7444793031238753,3907571731702272,77483000236081,353485198871248945,7330526786331745,3832435137590880,367913773208282260,375128900105615232,11121467521512960,353482108608291937,346270194765987937,25323808890078720,21549346839300102,39789927155432257,353484823842275331,14540509088022625,57935630650835329,21491789297909861,43771815897072097,367913805864763973,21549363740817413,46890714014198796,3687188727458592,7219008182007412,7290418603806721,678106999318560773,39901873403077933,678110130264356448,679013410505205894,357088237350028422,683596883227124884,100844349999612205,11046669311066115,7327399746216961,87166937426743297,50347380568983557,353484432463823336,375161719514038854,36977461682678790,39751987442687882,265355401213632,7328178512953681,353485602564356064,50404917680483334,414861756825699,382337272019690644,22166135174873092,76327042671457,360695588684562869,43664219024412677,382042714733450,29081833461142420,39902260630099776,375126511213559814,14540509086253153,353483633736548737,36162023580550851,11121814055785248,50404171743166561,678146125447692776,678112523278857990,7554395942434566,385296045115395,353483633358351411,100902218295195653,11046323028943883,490789687099681,7346190140964961,414861714367969,113500176777363,375126517369139518,14540509086253153,678110542032448513,530521960998648582,47040636679299742,19917371670336384,346270928520047716,14654041430308032,36276946879924422,18034756467701761,18185049354562755,21832684347119814,375126511169784386,14540509088022625,36162023580509377,7291568033003402,47115810219451395,7450272337655689,346269460167954721,3606992995272480,3909141496636802,375123771516626017,3682125262540805,50406507317072016,367909867573060712,353483266522485125,43771815898845792,58236234276672000,346267804961820677,349953599821690368,39676826381165712,75993328876416,7293353860546608,58236217843138563,29164886469070853,393123688049761,7292205124171825,39977397219576390,413296457591814,683819961081495892,46890359665506054,341282828123018,36297269872755216,21491438728822345,77483003342113,7328965261861534,346269745723124742,375160936718647300,21720760265124870,548632986062497153,112721453413438,7326616988427409,375127677154077702,32763151499809926,393123688054272,7738343976075697,21491442974242374,375126910705097281,353483633358323718,7515306550607717,490789560148995,375126560683813395,37739874053210116,155039041626720,7738343978730100,36676106219704325,377317792719744,77483003323678,226225584075070,683670837778514449,7593559645814882,415644939288865,7515298457468980,548633002370393091,7593949158831166,353483250257461345,300970375031814,305312229780913,32466053468344756,43547164415894496,7458100188795843,353484461085917473,46970563466488420,527066100873718464,7738347585835106,7289849793286944,678143777001799969,75984477345894,3757263039066430,10824007735609345,7329364879352929,22692152658935812,7364576669692222,7289823850610692,7290239136850945,3832789825598976,3606956641429150,7215514304680034,678107781991010401,7458106115662950,7458099959660833,43435282834432608,14879499796081248,382338833376337728,32537684043620160,683671702498251264,18185054618714214,353485615897313377,43519751326531969,50346997431810050,382339233120190753,47196022171102179,451830457866122,10820876385489744,263043309146210,172985753253906769,7669464985248867,7289472688312324,10820880631342177,527066053923377856,346270151456402494,367909647251678403,172983608996216836,158555817414337635,301371770235457,3835129947467184,353485615897342270,100846713817806676,346270145293320771,7289823850177731,375123376144940544,28932105972856608,678146124978796032,3682101072476471,375127709768994820,11196579994177632,346270137183623040,678198553358312641,25248667921809525,10820876384619074,76106717743202,32763146737738756,25323808975004160,533941005910440844,7290997433902750,7458099915433058,226225410647233,46965516857082289,28970648705788608,7289880267138625,22692152400192288]
def tc_e_2_2_g3_1 : List ℕ := [353520035668436065,22692755775983713,46965500082542689,28931519412140544,530221352868656736,25323829023089953,375127331042262720,11121455395296390,455573273163744,683705271011770800,7289849793282165,7328178554536322,7515306611205121,21719977678080003,346270137607678656,7290002573485059,678145342261690758,533941788838929709,367911865321124158,158613733341932545,526728675422896513,7365767235895682,537510389332303680,382337683616574526,28988260606070785,28896287118262561,29234829311156832,378729569912223626,353484420231463301,25549259440933056,14635238873061984,25513207694622914,36334055247012867,25323808723273731,22692173971784211,236376812213189,263402073566451,100853840175630674,367911147602036931,88368662156705280,679778158577956034,22692747962004781,36221741649409536,346268954811156484,346307701744217090,378871293542665,14616436504264944,263006788995337,3682113112000850,14618002021613906,346268954808509282,14579663070431235,25549234640013577,346605149618920128,25398953556913156,360697537596064037,415673179209411,40017709666890046,530521960399704576,14504518281461954,21718409948444160,151869366056544,7590027216135316,29046576487495488,14560085928149281,353520031677392066,190993371365568,14635238914621779,263006833213634,8264361160258610,7292995192542149,25474102294864899,14808024756242016,21719979626821440,22692173971788480,29091959971566533,360959361922146816,88368662372990981,22692743717024062,375126902549987332,154219772731200,683670855020454142,32462563936352373,353485223630143827,301475731387444,14579663366357331,226225422127970,28859513471631890,526992293824565856,14654824127023394,152450404946114,29007458724769008,39977022316234946,25323816704057856,25398953468421123,152751816820320,678108169295696116,100903786339387490,353483258495238339,683706053769564960,14513878630877485,683668497619058980,228585998666029,32462568085828849,25323808720191264,36276954863795904,346270145506578697,36221929354119363,14580054279890114,7290646994175170,3907567826896899,152751817221168,188644927242484,77483000669470,226225326616894,14664174584214770,353483657817311429,346271319390633988,100844268042221450,14616436504264897,18335335040472002,683821139336658432,346268579909585197,360697529148171267,172090373]
def TR_item_e_2_2_g3 : List ℕ := [tc_e_2_2_g3_0,tc_e_2_2_g3_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_2_g3_chk : chkJobsTN 14694862 10494148 ones_lit_2_2 4200714 RL_lit_2_2 true JL_2_2_g3 (decR (unp9 TR_item_e_2_2_g3)) = true := by decide +kernel
theorem item_e_2_2_g3 : JL_2_2_g3.all (sJ 14694862 10494148 ones_lit_2_2 4200714 RL_lit_2_2) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_2_2_g3_chk

def tc_e_2_2_g4_0 : List ℕ := [32462580358840704,683670446529675653,349873987516251174,346755439287945413,353970117834730368,21491442979974150,534241988170518723,678938259469593886,349873966663042086,3687188727417073,353484816237536926,3682141736749109,151875395537090,3682137912920305,14580242284511426,353482479601993925,18109937221650626,7738348010517888,7591201525813253,678183680963404806,526919322087502946,152246394621598,43736200124802718,491575968852480,86790618675708529,21549366796280836,346308485015549964,346270920447688898,36150086737429058,36973547932193376,50355648340665312,455610346242539,454835615247984,39831820578580081,357163019140276032,79877305908901248,14732683898277893,3982716649387202,18109904606742722,3606988835653634,413296283732161,113500390007953,14508399325492417,451659527553506,7738352255434897,526919297371518146,7738343594856094,488441376175109,360699885577064499,530296518942111749,29164829392991237,36221378890881121,678115662463747776,7738343636337702,50347380571665413,678107003481695713,47040653069863014,353970117834730368,47115810052245510,534205676225102355,353819045408846590,7738347676492806,18149413495219870,376563404012352,46965483860857873,18034772259396192,14580054279019104,36146193289496544,14541291631498848,10896000663177314,382337271934802018,376563403072992,7327396179874034,40052166933976032,187862213708041,489223832666353,382340394897131761,341282821929792,360698720056345201,376563404012352,678186811991508722,28859933597414502,548595014532862464,353486022398125342,14586748317241538,43435621134038018,46965520721166342,18034780477736736,14880245966457028,39676463960574146,14805129969893643,43472019537128330,14579736874652256,43435621176021600,14805089581496928,3682137488283842,18034755869627377,32838295774298690,490006547168140,346270928182069489,353486014285087302,360698725793433606,14579695599077762,39751608453580994,15335780635907040,7365841084814304,377305775309377,489224174174834,377884946498162,14883365194122674,18260226717313920,382338058896801986,14617219136440518,14805129992947680,14805129991164101,367913773212752069,353485981631269058,151895960395658,14508399367914097,7738947097068005,353485989783226850,683705274791814149,46965488190770311,151129159653984,7738947098837525,353485989783668738,25323804520317410,25323804901214214,57935043793742161,349873970735923205,382337271849858144,46890372066822337,46965516734582832,375126503106309001,7295326891748358,7738347841081349,21491438815494149,368399474972393964,7817386420353029,3682137871319521,7480033909015011,7218225424613381,7329744028984325,353482067843638273,382340399825958917,385141188455957,14916232867562832,346270977184039010,346272085843241472,7306285565864832,3682145981740129,19916097826563742,57935035217756165,50347025879187461,415644942828012,375126503100199198,382340488748143200,360698712456451011,3837478223075861,679761726953076340,36502352203089986,375126894435677281,357162998575445093,75972736844305,40091288898318622,22545756571023365,187862295974400,39713999686944912,36257342689923942,22545756310058880,21491410444273248,22241280305332716,46890375633220803,86790716303671824,379030152931992579,86790643344801893,18034780413542403,414869953964544,360695580406138416,46965516435947617,76522858615584,7329744410738833,40052158866063457,346271319430889569,3682100886257665,12700253422486033,14544422576603141,488441329680482,679761726953076340,7293382737050690,25323808850666502,86790684113437201,14465364421165061,14654399962005509,76318888928258,86790618377561237,683596512698794465,451663815031874,11121464466487347,58310759212079904,36973547891048453,488493860056032,679010273189342835,79486947211394,25549259440960561,346270956801550944,11121430960669152,36201810115966560,14543639903319552,57561268206422209,39713999653333832,346268954811142656,346270911872882883,14578880272367713,386319189359618880,264576294743045,375126560344093009,21717623118670849,346269737569416193,353486014285087302,36672975187651590,36145431169012224,7627191989515776,3682133497672705,451675795210129,36203359493994000,7440137719382593,375160936718665733,10820885475251334,678110525721437185,413296198788390,11121467606876208,36182978918072161,21549366965744739,21717623159783916,413296372647937,86791222048850544,360695596797149189,7444793035210753,414079168020962,375126592958982292,367909875726806113,488441327911205,346271009799647860,18034756803908545,7290997433902178,58235614509367398,43359322628994145,43359726243345409,21549366880796256,353481684744536556,3606993165100133,226266012958608,46890376057894417,385141189363488,7326613338670224,367913773208752130,75947889936578,58235614504943765,417209988169733,36973554217353364,39901873403082624,346304570757709921,489223874294953,7738943232587280,7667993405620516,678109343770365796,22248309295725318,14508399580314432,678108593561149248,678108651040632583,678110925845523750,158555443529374850,44112298936219211,36224556549341664,58235614213027369,14579745113309473,7590434993666880,377314662463492,43519751289576766,15034418848854334,59513075006349982,79576722936373059,50346989872632678,14661950141141096,50404138831005961,460326640315496,377330195010622,304519278064702,80403314812766309,100844259820222469,678107778506883275,242719974770790,57560899333497598,14506858862936278,678110126780252353,100844268044756085,152036430538947,57560893216369726,36150086695882966,158613358437246145,14580519292699211,7364984521522058,21491415135074310,7306244904010956,36371632797057601,14513878630868161,7364976450693314,14579663599024131,44127171331743552,22692148842654528,678108560842679138,14586870623165207,678109361773805762,12702691508981858,50349338053116193,22019826648416449,21722295370152768,44191357729532736,86087569664832,100844300914562110,57618849919187521,36226095586762568,7598409086637888,21491430574639393,382042717350731,527069184954543358,81004473051128062,172983250718438594,87166342200674508,7289839858590821,172983251175782404,80403380464583041,678200118876611230,19917288437068917,57563290579304737,12779395232367180,7299982841048162,7598343846924389,44191357470287040,304501368526656,77688540767329,172983223817119390,76759271599203,526698326953849150,50347006087200961,7289833315959267,7289847844429632,8132837131929794,36222181778147497]
def tc_e_2_2_g4_1 : List ℕ := [159305299938219840,678106995242149153,384358366090279,28936190905134142,8865515153488704,14560118586427489,81004472712078434,81602329725029,7817385739134622,22692148835678016,58236217508468544,8264356831328064,7289831553546245,14579655020623873,683667798052110818,158555458820229895,7458099913663595,828924195382370,28947932275581598,36676099935894336,36221350353868608,172983217784988937,14506941674225768,678108593561149248,678108561264700518,41557492335210247,29233850710892352,7289823636126528,155002437623616,16098186681586750,7290002507609281,19915901962822753,541126901291332801,8057692384118882,75954003443809,83779374910750,92349116163742,77549927604286,7306244906002078,678114838871838889,678106995409356866,158613382896666935,81004472711193697,44127171330693221,160507797057792581,158556379850781889,159305300268918241,22166135432803582,678110134606654276,683596509189029013,7306244903358551,678110126780252353,16087221788157045,683668497663424320,7738343595648295,678183687249011906,81004473050934359,159305300272550974,22241280180614398,678108560766593860,36300376280808487,43660060449085248,158555458839011209,678110165007059243,29014596972989591,30515013370488289,226225250528064,21734036485771582,50347820707116864,8865524746617315,7438368319958117,451684039292737,14508405530203198,678107019797305152,100844276112663846,29014597037565419,36148629043741249,77688540767235,43363982484829438,158555443529318978,50346989358400619,7289833315959267,23443595889205056,36221342381291524,7365563361072960,678107078560383458,303122784201799,57560885062660414,158555458910435339,50346989779746913,14503729105797603,7516048621815266,678107028724955137,678110713769909301,43359343117645941,100845148309355328,21494627002810755,679025145586895052,23443596227885205,678107770274444542,8264357254112373,100844259820222469,14579744688636097,7364984436550538,14579663599024131,678110713768304448,29010610924076085,22470611903870784,678198553360966754,100852975880156277,159756168762030923,678110118547813630,43663607915600949,36977461680448898,86790618547439809,158555458735285443,100844293277399041,100848973757350486,8865524746617315,80403380464582757,226255820858014,460326643017982,14654041201218622,678107027863305024,8264357254776877,14513878636296000,7514491259335874,158555467829458947,377330194916843,3940286821630]
def TR_item_e_2_2_g4 : List ℕ := [tc_e_2_2_g4_0,tc_e_2_2_g4_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_2_g4_chk : chkJobsTN 14694862 10494148 ones_lit_2_2 4200714 RL_lit_2_2 true JL_2_2_g4 (decR (unp9 TR_item_e_2_2_g4)) = true := by decide +kernel
theorem item_e_2_2_g4 : JL_2_2_g4.all (sJ 14694862 10494148 ones_lit_2_2 4200714 RL_lit_2_2) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_2_2_g4_chk

def TR_item_e_2_2_g5 : List ℕ := [534130041619317120,301394453373598,25398945229335889,14692364138179466,7590809980182336,346271711281790980,393009535904640,36257341085890612,3607014312055488,379646107748400,353483665973785342,346272118495248966,3907569544582086,7627195979736382,22692148749757540,21491443144111302,11196575831255521,172983600845162499,36907013478500556,7595946716668800,360696754542800066,455972723066883,227772500299824,3682145981740176,14579662987764478,21549362806536197,226237470916609,375126503267986034,7591592738027328,453330742588611,678110550185715121,21866159898759458,14579295990552384,158555841880393731,21491797449867745,21718406040349153,32537720987380416,227790765324170,160357929987539185,7328178895164000,14582785870494528,39826769679138822,683670845850024768,79877301534720102,46890351341918306,47115810216787974,377696941894538,14654017671542836,301370588411909,58235614509367824,678107419154998276,7438368319948898,346269354519849792,360696379558514694,10971175837029315,14917015581327649,683672019821678594,22692152739935334,28931918355749568,14881122322269696,36150086698988549,7515648918715274,14578920739768326,25549255115421698,14692364138179466,47190918448014340,393009535904352,36257341085890612,100844296407655104,353484815773041219,376515337107461,534213470340965425,43359322629059326,100902204261582720,43772598741565931,230903531458562,678106999572968690,39676463705797734,375126511425527616,36257341080589254,360698793649574784,7444793035210756,22166738932433185,346268172050011968,353520031695943682,227839423067236,158555442935458321,451688021821441,14654049453914164,534205602425714689,346276456065691390,43362857274910082,382042773121920,346270528481338516,376530788201666,683670838712795380,21718014451089517,7438368404888256,25248668054999045,36145472277381602,92349118872458,360697146260576400,353519249259534144,534319078016710464,346270552941830398,453330742588611,22692148455113233,50347026303464646,21720028971756008,8865519142759104,376685708986469,36146955706269841,360697146259663754,88368657999777798,534212736505104578,47040636676673854,1585984882560]
set_option maxHeartbeats 0 in
theorem item_e_2_2_g5_chk : chkJobsTN 14694862 10494148 ones_lit_2_2 4200714 RL_lit_2_2 true JL_2_2_g5 (decR (unp9 TR_item_e_2_2_g5)) = true := by decide +kernel
theorem item_e_2_2_g5 : JL_2_2_g5.all (sJ 14694862 10494148 ones_lit_2_2 4200714 RL_lit_2_2) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_2_2_g5_chk

def tc_e_2_3_0 : List ℕ := [100844659595409216,349913503792428874,29195712016989841,361001744527827460,350032176905463454,29158624450957874,50347820741534404,32577622097859073,368145062093961266,22692173972226480,371749008989288256,364490019216216627,100846713826768704,7289831577015073,681864233734176912,100882239861915757,100883784952927018,100883401852953699,22692152401164097,678342580834088499,22692539830054189,350107321610826046,58761627654726387,7327028837543230,10823984057410706,681714048924071521,349911555131630893,58761627619424064,100850627606782611,681716292512366984,681826273085472877,349988237785940077,346605174926350993,678718305220737028,364453209300280429,678718305390606386,360807898375203949,367994772374976097,681716292512385168,28941670306069261,100844647060377988,100844655433611080,353556935197194056,357239309520738913,28941670306073233,357319651885498756,678718305220737072,7299983106423085,678868594069202064,364339725698119981,7450272379561105,8264364989478770,357239309518545409,28941670306073233,100844647060783492,371555620241523075,678342581057009713,100844655214520077,364377778877527880,346568473687380721,10972307403011952,360770830980282001,22692148420594369,349987453926222142,10897170990156339,100846713818258162,360770799722107395,367994772598344193,678144567627532848,353556829628578093,346353085058959921,32615282808354624,8264423160746547,371554383894194494,22692152529778465,22692173971812670,368021797902167473,100846713818248849,678342584997204771,7976285913498925,353594797319817360,58761693690075890,678143809576936272,357316443567369997,32507967705052992,58761693690066436,530374794038125104,357096565915887262,357127391343605616,7738347759649202,3609410193105457,350024272123733662,100847391934993970,371523574779793931,360807514896978483,681789475102095168,350100276791132461,349911913895622337,58761636614198788,350062211499853968,3720068796446256,354243284343502945,678192291380044945,28931518948303981,353593623097295236,357201749290719986,100845148303226688,349911921797756744,28895124786624050,32651587452008304,8264956085453188,100845034663638768,28969092379915882,8264360948341392,357125446929163582,357090981969876484,58761636613526064,354243283567179460,8264369061918529,364416415522394257,58761636613526160,346606323681249840,100845148303107120,3607738892720737,360771116659339582,43134267800991792,22692543864878698,7289835654345022,10934747302934017,678192291338918641,350137347884236909,678342585080378977,100881849585190189,364417198368182977,346353091204378942,530336801618523984,681788700539933425,357088233316092205,678144954876065328,28859122144032877,100881860672475840,681826273043576641,100845148302655789,346353089166374593,358124133058706,360770326002160368,678342584870244914,8264760397784173,530336018774016384,354318428613583876,10903930035282433,350625805177209264,32468907142693252,346273373957308848,32501294215631281,346607112499942034,10971141377020560,349875128098911792,350062199396656273,32462934706269073,3610482578477712,346343325805099009,346380510110054256,350025030461979456,100901804772704401,349911921833473537,22692539799484465,22692747666037298,357091376282320944,50347384855534130,50354857364097416,364489608002867905,357125821748365828,29159713313257297,360697986345664944,364341352270297968,29159301928720944,43133981984520000,364490802016975690,350063784959021811,28941670306073232,338546991219076,72588269616197950,22692543994492657,7738352255881732,339341900396592,678186812032621106,7738735270496358,50353300001793694,7214744370221864,8264768804541264,364490019216216627,100844259801670803,349874736806393667,371516420316197449,349914261953106768,7450272432180048,58236021811869504,681901409677820400,678107394774770797,346497895419918637,7450276457323058,58235679860848201,360807922551011376,346269460170700608,349912113530536080,50347006681753918,10823983555295240,346607134710921025,7820516866701316,681714342670127905,100844259843281005,353784669462577251,681864233734619569,368249194261758726,29462204181828100,418409490622150464,28941674289243454,349988640208680816,360931170120956785,346353089252193841,678192291339379204,353594401832613997,678144967190724338,8264756404104301,8264366085109252,360780876583833988,100846713818267185,350138155186943809,100882215657437041,678144571778285667,346342933838739757,236376812206129,7290218837021188,22692173971783825,371554000624808254,8264752242306483,7450272378253630,350137801005336722,364453209301166398,346503375142926387,58160469382069107,349950265096007998,3613266870598513,339742529235262,681752685655277956,360931166304122989,678192291337139761,357126604512344173,678144971268896496,678342581057009965,346570740892827949,371553601303614244,8264756404076548,357164160611578174,360732394820510545,364529633931514416,360807902112314929,526850769888000049,100844655214966276,32465694703122243,100882235742160947,360931166134258179,8264760565897873,346387575631114558,32468841869539009,353819518366496257,58236034169300113,29159330170872478,32575281131169840,58761631478550960,422125653824907696,360998532472951354,346347605743008649,350064556337318449,32463909416379121,357091376238968836,32500919141061362,346605548901120048,368145061869266590,678413102269630897,371779116829950726,10824570024270384,349874765257162849,367984616907133779,349880264776157328,368145061869712993,349911934406461584,346353091207446960,72588269026976403,346568759291197585,678192291338015473,32575639898198125,678342580875662160,346342933701190957,7327408070753088,678219712870814258,357090972714428357,354237022274112001,360807514853188753,357125814188299153,3647268202226785,349987453926240574,678146536868525713,349877468902865670,43133488939160400,683630529789841928,364340900925259885,346353089252212273,346567972362024841,364341287168266992,349911926134592401,349987853640185905,349931478847984272,346380501996454345,678342580833636913,100844647276677421,681826273126741832,357276902194888813,7217626250433312,32463714030336434,357200595411827184,357200591716362290,58761631353323952,371669449289306547,72588260955078192,353561505566303377,360931166079432289,357200571077167201,349914258518987666,22692152527999537,349989406828885872,350063010352428937,29461421424950834,357278055945495602,349912309685797296,29196478297456274,32465695084356100,357276889921517376,3610104575021712,678145762348950916,100844643323667558,357091368169798467,346872836818778161,349913483321333568,346872836176925233,350137356210984816,353556829447700016,353482076078323393,349987074694797169]
def tc_e_2_3_1 : List ℕ := [43172622753232752,8264360997476168,353717270290478640,3682496380515888,371553996591304851,367909480274117040,349952254291266145,364565535005919748,678144168379851313,346570741234318085,678192291339812688,346879098888173677,357164164771140145,58761636613526257,353717270290911792,364340912010634558,43133497092882577,361300631876817416,11046689777668849,7819738174743697,357164164772020609,29461421424932689,678192291339780528,357200950440923917,32501289840136945,357201345851081136,346607901205812049,29157058891708224,353593623183118852,353556833738199649,10858815858456625,100883006227768417,32501281727997027,349880256622416432,357201741095396499,43171452691983410,349880256622416584,361300631876822113,371629145373037201,7819738386200160,371703890594027328,8264366084657907,353594030783644080,100846713818258065,371553597312136803,354086731967653008,349951552811113008,353785203152165523,32502455906711041,361033340772791905,58160889335669904,29159329916068414,346571099696277554,29194134439864369,29159688681322128,364341670414682500,32501281772229266,350025074967232944,100844659339577860,58161068592911139,346568363745269572,349911913934550770,58160473453126753,351753742758445152,100844659515640368,349877472295408419,357126600342175632,29162473008763396,346624743871084080,349912692699959952,10902299248267920,346380497920507396,350061820035577488,349951552811103794,3870349972001424,7290227035450465,353594475626697409,354237021462380641,349874740881423169,7289831577908881,354086738167882896,22692543865307593,3644919929742433,349987453926240574,353521218087138866,349914257836904499,32538854015673168,10822046618272132,100845148347790993,349911925870952835,681826273086389764,357239309349077293,353593649646065472,678342584954419056,8264382392780077,3610083130790448,364564780908728833,346353089166374547,100901800834288274,349911921833473537,349914258100507537,8264748389677105,3720060516220466,368247645053219134,357201757444428336,7217626250433312,357241653631430066,3720068630102161,422125653824447038,58761631523193264,350027761917137328,7738343594316336,346380889510388881,3758419809331774,357126205010735422,350064755376846337,3645115831088688,28894329798234628,100844655214523952,530410380680001219,349912712829915697,678145375441041457,32726732321360837,357091364353996608,357278447238566450,43133981983548100,100883793105787498,360997830781747585,360931170156291742,3644941035120286,368515310550590110,7329352661125680,407586286350268224,10861159788237363,7299987135975984,364347146085138578,346344604960412211,22692556097353584,8264764697135664,29467683486379443,364414491204305328,349988648659130929,100850627607183792,8264360993919368,346344604960891633,364308056355838561,681751141039360705,678144967190710381,346268172176796973,43171452607026000,10934352905767304,58761636613526257,346605157698292464,29158624409057139,8264360863388164,100844655345083710,29162538198005571,22692157664785968,678109743309256512,100883422758353005,100883002363255393,353717274327957889,29091964079863346,58761627369785904,58761627539655460,364304199687206640,22692568368978673,32463427837284868,8264366084658000,8264768635556689,371669079352398340,3721242933588286,112729353220414,7450276497584446,350137343846301840,350137743433320961,357163883129217598,360772396495870561,364308056355820225,349911530456776801,681751141039360705,681750733353007213,678146524553447533,346344604961292397,100884579983456112,100883205995525955,349986667009282755,100844655469346448,346503374554576899,349989406956606000,360807914342486473,100883002362347977,8264760395599873,364304199687206544,346570708201814065,100882235700564480,350064559688274721,8264382392111762,678342584994550320,3796012439636269,100883793358367038,357283569862342465,32694341387908849,422166716303067696,100901788382103984,32726014707561987,28969165083976754,349877089241560946,357127370993673886,58761652920980209,346606343842669104,357351264321583152,10973595436946256,681864624192932400,357276890005006277,364417194427988019,100844647061254462,350062203302350851,357240593393459716,8264748808162033,678145367783241456,403907226925]
def TR_item_e_2_3 : List ℕ := [tc_e_2_3_0,tc_e_2_3_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_3_chk : chkJobsTN 372075 270433 ones_lit_2_3 101642 RL_lit_2_3 false EJ_2_3 (decR (unp9 TR_item_e_2_3)) = true := by decide +kernel
theorem item_e_2_3 : EJ_2_3.all (sJ 372075 270433 ones_lit_2_3 101642 RL_lit_2_3) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_3_chk

def TR_item_r0 : List ℕ := [353503041732774624,168197036981329853,211555564611284860,367926838137086999,211346953894504445,360716937672609820,124988056846261084,211481818662251548,220550081925597696,346290736008169855,304158504849438,22692752051237182,346270164109914430,526956543596395492,28938572133415297,9471394903818336,100901401885642849,375130449761679747,14729398292660068,346270212437741674,754615286070244,528195596372840881,72292389128488321,382337268965581921,301370753912932,72292389128488321,28933190228322625,14804307420226945,72292826881041803,29213336467243105,526925955906996217,82988974061953,28938572133415297,76046517743182858,181663213249991044,211555564611303281,396787982137380882,100853840175449022,202162079784077667,1452271126018849,16608369879911377,172983217717914748,22692748046903638,83771816521633,225209602480684183,2331949457497920,101230917869949845,384481234526381664,132494608088083,137161100755824958,236376545921973,152920573052711230,212885308559990719,204210006924729055,205746550216229760,203288692682660766,205971983525380992,225928166172616373,220550065534255129,2332620803803999,29910071884419511,216719914944853898,360703049599549828,526958843456955370,28938572133415297,29091959705272724,28938572133147774,29179677766374260,526958806471410629,7966941509948737,29159522361151972,29083822288439155,302964550954300,152997079541050704,144580873725476448,25323861829285156,29083391032688931,683669382764728608,101222356447817005,12702234656093475,21717623287195011,32988569008482242,12703400887712736,14654033130569571,33063697278987370,14696277587371107,21924662482805866,7516837411191268,7966933330535716,375124970965792036,29194517626085404,9469616545319908,28931674080209092,14729190445163630,526915754764674154,36370922408914753,7515283188050030,79507065223849060,32988552531664897,29194517707859906,22692150129070537,14729398281815438,9471377426780266,754619618617540,180656225312477617,204116650746094176,225773179961246976,404002454208850961,534064690641568035,23748114230094142,205821591064372227,12702259411845461,151718257064717955,202216978614592515,151718257064715361,36297375875757961,12702259111514126,21727807289653550,23748117544572213,12701825025078051,8794294300929148,7480816282202401,7216415377551555,8267512333287267,7450278621052899,36145447309274211,75956638197794,353497339866728792,678122063501903139,9320311358650477,21717003601539267,23222084691520622,205896633720726545,202216889396923203,125022997680251935,205896758259525216,182626251955258015,88368660315800160,209278522207891774,225976068544179842,223706171160311743,138656942642893993,8283338450150516,9544191378937824,118196520929761,145856748792517784,223867147919800351,22692173972461536,205896735835186190,403993487680636757,22692148473043228,145722258949296878,678108666500490271,138656942642894125,204208202912655284,218633646246372960,168272189872254844,384555597176415840,205896847883012764,375144745323924127,218788079676423100,220550081926643741,2291917468253215,29910861060934564,29990696494992289,301370169939076,216756591468577200,526954110430740868,28938572133415297,75821136155284439,12715933252059744,7966941509926756,72292810573588804,153373600171524193,7289856262509961,216718831019355460,32537757433153921,229136047795367808,205896758427804689,100902431000791903,211556848893190467,110351630066591232,203064061412213664,202162079784077679,227313117553851169,9319750852009056,223857100736383987,28941703081261225,382337269048866916,100902346952896727,2203582001865027,224780265631515408,21728049704666016,209278938411566403,229232969646384782,353505414549605089,375134721983907868,22750869534096403,9319751978121313,212885309410239475,375144932947233535,2202912971553724,204340910534556339,396787998466737120,220550065719610302,396788566574481439,396788542438479241,100903774122143044,32537711053513827,29179681746024960,33063725898496512,7966941509947561,137367765031525252,21889076202344809,21869555500491936,144580873766143988,25323861829285156,151830750466147200,14729398090076329,76042015248490,353496557105400245,101306675685888457,108970875635475844,72292389130485604,375126111644406145,225778659263308825,21664020455391840,7450314357694495,21879092476403726,23973531066464140,25399157141306976,25474195975597372,21738773946171552,205971991993822850,526841206583012643,151718257064717953,202142152032890499,180575776646820961,7291414464074612,21773999196076321,124216626938342524,227763979643027040,353494459572549216,2278840646931389,536180092403312503,224721153731424574,360716823367781119,211533257215477180,209278522208003726,225976068544179842,12723736053113887,528132332855587037,101127080145549422,21870285356354979,213185657791237441,100902340497616514,2203582001865027,224780265631515408,36155841284342688,7441711307294021,382360996417372897,2353983637499882,1091166779476753,1470803546605009,7291509164985752,152920573052820686,353520816812745619,353494443268030493,2126386017690647,375144906001305651,220024060624088092,353505550621119648,220324551510355945,21891395356172448,211570822856125455,3682300732899840,108436651524428881,213336191889207072,382360999365444096,375144930463343645,375144914155898908,4133208317359132,404000313830784048,229154693884973664,396788175184978961,103324820407280665,2331872572092384,184104864517988305,382347556036121184,21966964013528078,2141627824376737,4501825490]
set_option maxHeartbeats 0 in
theorem item_r0_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true EJ0 (decR (unp9 TR_item_r0)) = true := by decide +kernel
theorem item_r0 : EJ0.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_r0_chk

set_option maxHeartbeats 0 in
theorem rf : RF mm TT true RR base.toFinset := by
  have rok_0_0 : rok (393600, 3) = true := by decide +kernel
  have rfe_0_0 : RF mm TT true [(393600, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 393600 3 0 262272 131328 ones_lit_0_0 RL_lit_0_0 bz_lit_0_0
      (fun _ he => by simp at he) rok_0_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_0
  have rok_0_1 : rok (393228, 3) = true := by decide +kernel
  have rfe_0_1 : RF mm TT true [(393228, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 393228 3 0 262148 131080 ones_lit_0_1 RL_lit_0_1 bz_lit_0_1
      (fun _ he => by simp at he) rok_0_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_1
  have rok_0_2 : rok (328000, 3) = true := by decide +kernel
  have rfe_0_2 : RF mm TT true [(328000, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 328000 3 0 262208 65792 ones_lit_0_2 RL_lit_0_2 bz_lit_0_2
      (fun _ he => by simp at he) rok_0_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_2
  have rok_0_3 : rok (295200, 3) = true := by decide +kernel
  have rfe_0_3 : RF mm TT true [(295200, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 295200 3 0 262176 33024 ones_lit_0_3 RL_lit_0_3 bz_lit_0_3
      (fun _ he => by simp at he) rok_0_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_3
  have rok_0_4 : rok (6291462, 3) = true := by decide +kernel
  have rfe_0_4 : RF mm TT true [(6291462, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 6291462 3 0 2097156 4194306 ones_lit_0_4 RL_lit_0_4 bz_lit_0_4
      (fun _ he => by simp at he) rok_0_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_4
  have rok_0_5 : rok (12582924, 3) = true := by decide +kernel
  have rfe_0_5 : RF mm TT true [(12582924, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 12582924 3 0 8388612 4194312 ones_lit_0_5 RL_lit_0_5 bz_lit_0_5
      (fun _ he => by simp at he) rok_0_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_5
  have rok_0_6 : rok (12672, 3) = true := by decide +kernel
  have rfe_0_6 : RF mm TT true [(12672, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 12672 3 0 8320 4352 ones_lit_0_6 RL_lit_0_6 bz_lit_0_6
      (fun _ he => by simp at he) rok_0_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_6
  have rok_0_7 : rok (9504, 3) = true := by decide +kernel
  have rfe_0_7 : RF mm TT true [(9504, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 9504 3 0 8224 1280 ones_lit_0_7 RL_lit_0_7 bz_lit_0_7
      (fun _ he => by simp at he) rok_0_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_7
  have rok_0_8 : rok (10560, 3) = true := by decide +kernel
  have rfe_0_8 : RF mm TT true [(10560, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 10560 3 0 8256 2304 ones_lit_0_8 RL_lit_0_8 bz_lit_0_8
      (fun _ he => by simp at he) rok_0_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_8
  have rok_0_9 : rok (9225, 3) = true := by decide +kernel
  have rfe_0_9 : RF mm TT true [(9225, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 9225 3 0 8193 1032 ones_lit_0_9 RL_lit_0_9 bz_lit_0_9
      (fun _ he => by simp at he) rok_0_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_9
  have rok_0_10 : rok (12583296, 3) = true := by decide +kernel
  have rfe_0_10 : RF mm TT true [(12583296, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 12583296 3 0 8388736 4194560 ones_lit_0_10 RL_lit_0_10 bz_lit_0_10
      (fun _ he => by simp at he) rok_0_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_10
  have rok_0_11 : rok (12300, 3) = true := by decide +kernel
  have rfe_0_11 : RF mm TT true [(12300, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 12300 3 0 8196 4104 ones_lit_0_11 RL_lit_0_11 bz_lit_0_11
      (fun _ he => by simp at he) rok_0_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_11
  have rok_0_12 : rok (294921, 3) = true := by decide +kernel
  have rfe_0_12 : RF mm TT true [(294921, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 294921 3 0 262145 32776 ones_lit_0_12 RL_lit_0_12 bz_lit_0_12
      (fun _ he => by simp at he) rok_0_12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_12
  have rok_0_13 : rok (22708245, 4) = true := by decide +kernel
  have rfe_0_13 : RF mm TT true [(22708245, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 22708245 4 0 1048581 21659664 ones_lit_0_13 RL_lit_0_13 bz_lit_0_13
      (fun _ he => by simp at he) rok_0_13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_13
  have rok_0_14 : rok (22708896, 4) = true := by decide +kernel
  have rfe_0_14 : RF mm TT true [(22708896, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 22708896 4 0 1048736 21660160 ones_lit_0_14 RL_lit_0_14 bz_lit_0_14
      (fun _ he => by simp at he) rok_0_14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_14
  have rok_0_15 : rok (371723, 4) = true := by decide +kernel
  have rfe_0_15 : RF mm TT true [(371723, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 371723 4 0 270337 101386 ones_lit_0_15 RL_lit_0_15 bz_lit_0_15
      (fun _ he => by simp at he) rok_0_15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_15
  have rf0 : RF mm TT true RL0 base.toFinset := rf_append rfe_0_0 (rf_append rfe_0_1 (rf_append rfe_0_2 (rf_append rfe_0_3 (rf_append rfe_0_4 (rf_append rfe_0_5 (rf_append rfe_0_6 (rf_append rfe_0_7 (rf_append rfe_0_8 (rf_append rfe_0_9 (rf_append rfe_0_10 (rf_append rfe_0_11 (rf_append rfe_0_12 (rf_append rfe_0_13 (rf_append rfe_0_14 (rfe_0_15)))))))))))))))
  have rok_1_0 : rok (27033625, 5) = true := by decide +kernel
  have rfe_1_0 : RF mm TT true [(27033625, 5)] base.toFinset :=
    rf_entry_lit (RL0) [294921] 27033625 5 0 9699329 17334296 ones_lit_1_0 RL_lit_1_0 bz_lit_1_0
      (rf0) rok_1_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_0
  have rok_1_1 : rok (27034400, 5) = true := by decide +kernel
  have rfe_1_1 : RF mm TT true [(27034400, 5)] base.toFinset :=
    rf_entry_lit (RL0) [295200] 27034400 5 0 9699360 17335040 ones_lit_1_1 RL_lit_1_1 bz_lit_1_1
      (rf0) rok_1_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_1
  have rok_1_2 : rok (11627, 6) = true := by decide +kernel
  have rfe_1_2 : RF mm TT true [(11627, 6)] base.toFinset :=
    rf_entry_lit (RL0) [9504, 10560, 9225] 11627 6 0 8289 3338 ones_lit_1_2 RL_lit_1_2 bz_lit_1_2
      (rf0) rok_1_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_2
  have rok_1_3 : rok (14694414, 6) = true := by decide +kernel
  have rfe_1_3 : RF mm TT true [(14694414, 6)] base.toFinset :=
    rf_entry_lit (RL0) [6291462, 12582924, 12300] 14694414 6 0 10493956 4200458 ones_lit_1_3 RL_lit_1_3 bz_lit_1_3
      (rf0) rok_1_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_3
  have rok_1_4 : rok (14057888, 6) = true := by decide +kernel
  have rfe_1_4 : RF mm TT true [(14057888, 6)] base.toFinset :=
    rf_entry_lit (RL0) [393600, 295200, 12583296] 14057888 6 0 9699488 4358400 ones_lit_1_4 RL_lit_1_4 bz_lit_1_4
      (rf0) rok_1_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_4
  have rok_1_5 : rok (14057485, 6) = true := by decide +kernel
  have rfe_1_5 : RF mm TT true [(14057485, 6)] base.toFinset :=
    rf_entry_lit (RL0) [393228, 12582924, 294921] 14057485 6 0 9699333 4358152 ones_lit_1_5 RL_lit_1_5 bz_lit_1_5
      (rf0) rok_1_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_5
  have rok_1_6 : rok (14694848, 6) = true := by decide +kernel
  have rfe_1_6 : RF mm TT true [(14694848, 6)] base.toFinset :=
    rf_entry_lit (RL0) [12672, 10560, 12583296] 14694848 6 0 10494144 4200704 ones_lit_1_6 RL_lit_1_6 bz_lit_1_6
      (rf0) rok_1_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_6
  have rok_1_7 : rok (360811, 6) = true := by decide +kernel
  have rfe_1_7 : RF mm TT true [(360811, 6)] base.toFinset :=
    rf_entry_lit (RL0) [328000, 295200, 294921] 360811 6 0 262241 98570 ones_lit_1_7 RL_lit_1_7 bz_lit_1_7
      (rf0) rok_1_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_7
  have rok_1_8 : rok (14798, 6) = true := by decide +kernel
  have rfe_1_8 : RF mm TT true [(14798, 6)] base.toFinset :=
    rf_entry_lit (RL0) [12672, 10560, 12300] 14798 6 0 8388 6410 ones_lit_1_8 RL_lit_1_8 bz_lit_1_8
      (rf0) rok_1_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_8
  have rok_1_9 : rok (14680526, 6) = true := by decide +kernel
  have rfe_1_9 : RF mm TT true [(14680526, 6)] base.toFinset :=
    rf_entry_lit (RL0) [6291462, 12582924, 12583296] 14680526 6 0 10485956 4194570 ones_lit_1_9 RL_lit_1_9 bz_lit_1_9
      (rf0) rok_1_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_9
  have rok_1_10 : rok (372064, 4) = true := by decide +kernel
  have rfe_1_10 : RF mm TT true [(372064, 4)] base.toFinset :=
    rf_entry_lit (RL0) [328000] 372064 4 0 270432 101632 ones_lit_1_10 RL_lit_1_10 bz_lit_1_10
      (rf0) rok_1_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_10
  have rf1 : RF mm TT true RL1 base.toFinset := rf_append rfe_1_0 (rf_append rfe_1_1 (rf_append rfe_1_2 (rf_append rfe_1_3 (rf_append rfe_1_4 (rf_append rfe_1_5 (rf_append rfe_1_6 (rf_append rfe_1_7 (rf_append rfe_1_8 (rf_append rfe_1_9 (rfe_1_10))))))))))
  have rok_2_0 : rok (31359005, 7) = true := by decide +kernel
  have rfe_2_0 : RF mm TT true [(31359005, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [27033625, 14057485, 22708245] 31359005 7 0 9699333 21659672 ones_lit_2_0 RL_lit_2_0 bz_lit_2_0
      (rf_append (rf0) rf1) rok_2_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_0
  have rok_2_1 : rok (31359904, 7) = true := by decide +kernel
  have rfe_2_1 : RF mm TT true [(31359904, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [27034400, 14057888, 22708896] 31359904 7 0 9699488 21660416 ones_lit_2_1 RL_lit_2_1 bz_lit_2_1
      (rf_append (rf0) rf1) rok_2_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_1
  have chk_e_2_2 : JL_2_2.all (sJ 14694862 10494148 ones_lit_2_2 4200714 RL_lit_2_2) = true := by
    rw [JL_2_2_eq, JL_2_2_lit]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨item_e_2_2_g0, item_e_2_2_g1, item_e_2_2_g2, item_e_2_2_g3, item_e_2_2_g4, item_e_2_2_g5⟩
  have rok_2_2 : rok (14694862, 8) = true := by decide +kernel
  have rfe_2_2 : RF mm TT true [(14694862, 8)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [6291462, 12672, 14694414, 14694848, 14798, 14680526] 14694862 8 0 10494148 4200714 ones_lit_2_2 RL_lit_2_2 bz_lit_2_2
      (rf_append (rf0) rf1) rok_2_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      chk_e_2_2
  have rok_2_3 : rok (372075, 7) = true := by decide +kernel
  have rfe_2_3 : RF mm TT true [(372075, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [11627, 360811, 371723, 372064] 372075 7 0 270433 101642 ones_lit_2_3 RL_lit_2_3 bz_lit_2_3
      (rf_append (rf0) rf1) rok_2_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_3
  have rf2 : RF mm TT true RL2 base.toFinset := rf_append rfe_2_0 (rf_append rfe_2_1 (rf_append rfe_2_2 (rfe_2_3)))
  exact rf_append (rf_append (rf0) rf1) rf2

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
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11804901 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hM, _, hs, hR⟩
  exact PEqualNP.Outside.V_meta_123744__k10.Inf.lowR C.size (by omega) (PEqualNP.Outside.V_meta_123744__k10.Inf.bridge C hM hR)

end PEqualNP.Outside.V_meta_123744__k10

theorem PEqualNP.Outside.V_meta_123744__k10 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11804901 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11804901 (5 * i.val + j.val)) C →
  10 ≤ C.size) :=
  ⟨PEqualNP.Outside.V_meta_123744__k10.sup_main, fun C h1 h2 h3 => by
    by_contra h
    exact PEqualNP.Outside.V_meta_123744__k10.inf_main ⟨C, h1, h2, by omega, h3⟩⟩
