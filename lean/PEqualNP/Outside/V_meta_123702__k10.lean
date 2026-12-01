import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123702__k10

namespace Sup

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.or, [17, 18]⟩], 19⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790118 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.V_meta_123702__k10.Sup.C0, PEqualNP.Outside.V_meta_123702__k10.Sup.m0, PEqualNP.Outside.V_meta_123702__k10.Sup.r0, by decide, ?_⟩
  intro u v
  rw [PEqualNP.Outside.V_meta_123702__k10.Sup.eval_eq_outM u v]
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

def TAB : ℕ := 10790118
def AF (i : Fin 5) (j : Fin 5) : Bool := Nat.testBit TAB (5 * i.val + j.val)
def mm : ℕ := 2 ^ 25 - 1
def TT : ℕ := TAB
def ones : List ℕ := (List.range 25).filter fun p => TAB.testBit p
def zers : ℕ := mm ^^^ TT
def xs : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]
def base : List ℕ := xs ++ [0, mm]

def RL0 : List (ℕ × ℕ) := [(393228, 3), (12583296, 3), (327690, 3), (393600, 3), (10560, 3), (12672, 3), (3244032, 3), (3075, 3), (5125, 3), (3148800, 3), (10250, 3), (12300, 3), (98307, 3), (163845, 3), (26240025, 4), (27033625, 4), (26425, 4), (820025, 4)]
def RL1 : List (ℕ × ℕ) := [(28114970, 5), (27289626, 5), (688821, 5), (22197, 5), (11545611, 6), (11894795, 6), (14694848, 6), (13741, 6), (426413, 6), (11906048, 5), (439712, 5), (371723, 4)]
def RL2 : List (ℕ × ℕ) := [(28339227, 7), (29196315, 7), (951229, 7), (30653, 7), (11906059, 7), (439725, 7)]
def RL3 : List (ℕ × ℕ) := [(29223963, 8), (980925, 8)]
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

def ones_lit_0_0 : List ℕ := [2, 18]
def RL_lit_0_0 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_0 : List ℕ := [12, 393216, 131076, 262152, 0, 393228]
def EJ_0_0 := exN 393228 262148 ones_lit_0_0 131080 RL_lit_0_0 0
  ((jobs0N ones_lit_0_0 131080 393228 RL_lit_0_0 bz_lit_0_0 3).filter
    fun j => !(skipJ 393228 262148 ones_lit_0_0 131080 RL_lit_0_0 j))
def ones_lit_0_1 : List ℕ := [7, 23]
def RL_lit_0_1 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_1 : List ℕ := [384, 12582912, 4194432, 8388864, 0, 12583296]
def EJ_0_1 := exN 12583296 8388736 ones_lit_0_1 4194560 RL_lit_0_1 0
  ((jobs0N ones_lit_0_1 4194560 12583296 RL_lit_0_1 bz_lit_0_1 3).filter
    fun j => !(skipJ 12583296 8388736 ones_lit_0_1 4194560 RL_lit_0_1 j))
def ones_lit_0_2 : List ℕ := [1, 18]
def RL_lit_0_2 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_2 : List ℕ := [10, 327680, 65538, 262152, 0, 327690]
def EJ_0_2 := exN 327690 262146 ones_lit_0_2 65544 RL_lit_0_2 0
  ((jobs0N ones_lit_0_2 65544 327690 RL_lit_0_2 bz_lit_0_2 3).filter
    fun j => !(skipJ 327690 262146 ones_lit_0_2 65544 RL_lit_0_2 j))
def ones_lit_0_3 : List ℕ := [7, 18]
def RL_lit_0_3 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_3 : List ℕ := [384, 393216, 131200, 262400, 0, 393600]
def EJ_0_3 := exN 393600 262272 ones_lit_0_3 131328 RL_lit_0_3 0
  ((jobs0N ones_lit_0_3 131328 393600 RL_lit_0_3 bz_lit_0_3 3).filter
    fun j => !(skipJ 393600 262272 ones_lit_0_3 131328 RL_lit_0_3 j))
def ones_lit_0_4 : List ℕ := [6, 13]
def RL_lit_0_4 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_4 : List ℕ := [320, 10240, 2112, 8448, 0, 10560]
def EJ_0_4 := exN 10560 8256 ones_lit_0_4 2304 RL_lit_0_4 0
  ((jobs0N ones_lit_0_4 2304 10560 RL_lit_0_4 bz_lit_0_4 3).filter
    fun j => !(skipJ 10560 8256 ones_lit_0_4 2304 RL_lit_0_4 j))
def ones_lit_0_5 : List ℕ := [7, 13]
def RL_lit_0_5 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_5 : List ℕ := [384, 12288, 4224, 8448, 0, 12672]
def EJ_0_5 := exN 12672 8320 ones_lit_0_5 4352 RL_lit_0_5 0
  ((jobs0N ones_lit_0_5 4352 12672 RL_lit_0_5 bz_lit_0_5 3).filter
    fun j => !(skipJ 12672 8320 ones_lit_0_5 4352 RL_lit_0_5 j))
def ones_lit_0_6 : List ℕ := [15, 21]
def RL_lit_0_6 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_6 : List ℕ := [98304, 3145728, 1081344, 2162688, 0, 3244032]
def EJ_0_6 := exN 3244032 2129920 ones_lit_0_6 1114112 RL_lit_0_6 0
  ((jobs0N ones_lit_0_6 1114112 3244032 RL_lit_0_6 bz_lit_0_6 3).filter
    fun j => !(skipJ 3244032 2129920 ones_lit_0_6 1114112 RL_lit_0_6 j))
def ones_lit_0_7 : List ℕ := [1, 10]
def RL_lit_0_7 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_7 : List ℕ := [3, 3072, 1025, 2050, 0, 3075]
def EJ_0_7 := exN 3075 1026 ones_lit_0_7 2049 RL_lit_0_7 0
  ((jobs0N ones_lit_0_7 2049 3075 RL_lit_0_7 bz_lit_0_7 3).filter
    fun j => !(skipJ 3075 1026 ones_lit_0_7 2049 RL_lit_0_7 j))
def ones_lit_0_8 : List ℕ := [2, 10]
def RL_lit_0_8 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_8 : List ℕ := [5, 5120, 1025, 4100, 0, 5125]
def EJ_0_8 := exN 5125 1028 ones_lit_0_8 4097 RL_lit_0_8 0
  ((jobs0N ones_lit_0_8 4097 5125 RL_lit_0_8 bz_lit_0_8 3).filter
    fun j => !(skipJ 5125 1028 ones_lit_0_8 4097 RL_lit_0_8 j))
def ones_lit_0_9 : List ℕ := [10, 21]
def RL_lit_0_9 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_9 : List ℕ := [3072, 3145728, 1049600, 2099200, 0, 3148800]
def EJ_0_9 := exN 3148800 2098176 ones_lit_0_9 1050624 RL_lit_0_9 0
  ((jobs0N ones_lit_0_9 1050624 3148800 RL_lit_0_9 bz_lit_0_9 3).filter
    fun j => !(skipJ 3148800 2098176 ones_lit_0_9 1050624 RL_lit_0_9 j))
def ones_lit_0_10 : List ℕ := [1, 13]
def RL_lit_0_10 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_10 : List ℕ := [10, 10240, 2050, 8200, 0, 10250]
def EJ_0_10 := exN 10250 8194 ones_lit_0_10 2056 RL_lit_0_10 0
  ((jobs0N ones_lit_0_10 2056 10250 RL_lit_0_10 bz_lit_0_10 3).filter
    fun j => !(skipJ 10250 8194 ones_lit_0_10 2056 RL_lit_0_10 j))
def ones_lit_0_11 : List ℕ := [2, 13]
def RL_lit_0_11 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_11 : List ℕ := [12, 12288, 4100, 8200, 0, 12300]
def EJ_0_11 := exN 12300 8196 ones_lit_0_11 4104 RL_lit_0_11 0
  ((jobs0N ones_lit_0_11 4104 12300 RL_lit_0_11 bz_lit_0_11 3).filter
    fun j => !(skipJ 12300 8196 ones_lit_0_11 4104 RL_lit_0_11 j))
def ones_lit_0_12 : List ℕ := [1, 15]
def RL_lit_0_12 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_12 : List ℕ := [3, 98304, 32769, 65538, 0, 98307]
def EJ_0_12 := exN 98307 32770 ones_lit_0_12 65537 RL_lit_0_12 0
  ((jobs0N ones_lit_0_12 65537 98307 RL_lit_0_12 bz_lit_0_12 3).filter
    fun j => !(skipJ 98307 32770 ones_lit_0_12 65537 RL_lit_0_12 j))
def ones_lit_0_13 : List ℕ := [2, 15]
def RL_lit_0_13 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_13 : List ℕ := [5, 163840, 32769, 131076, 0, 163845]
def EJ_0_13 := exN 163845 32772 ones_lit_0_13 131073 RL_lit_0_13 0
  ((jobs0N ones_lit_0_13 131073 163845 RL_lit_0_13 bz_lit_0_13 3).filter
    fun j => !(skipJ 163845 32772 ones_lit_0_13 131073 RL_lit_0_13 j))
def ones_lit_0_14 : List ℕ := [10, 13, 23]
def RL_lit_0_14 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_14 : List ℕ := [25, 25600, 26214400, 1049601, 8396808, 16793616, 0, 26240025]
def EJ_0_14 := exN 26240025 8397824 ones_lit_0_14 17842201 RL_lit_0_14 0
  ((jobs0N ones_lit_0_14 17842201 26240025 RL_lit_0_14 bz_lit_0_14 4).filter
    fun j => !(skipJ 26240025 8397824 ones_lit_0_14 17842201 RL_lit_0_14 j))
def ones_lit_0_15 : List ℕ := [15, 18, 23]
def RL_lit_0_15 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_15 : List ℕ := [25, 819200, 26214400, 1081345, 8650760, 17301520, 0, 27033625]
def EJ_0_15 := exN 27033625 8683520 ones_lit_0_15 18350105 RL_lit_0_15 0
  ((jobs0N ones_lit_0_15 18350105 27033625 RL_lit_0_15 bz_lit_0_15 4).filter
    fun j => !(skipJ 27033625 8683520 ones_lit_0_15 18350105 RL_lit_0_15 j))
def ones_lit_0_16 : List ℕ := [5, 10, 13]
def RL_lit_0_16 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_16 : List ℕ := [25, 800, 25600, 1057, 8456, 16912, 0, 26425]
def EJ_0_16 := exN 26425 9248 ones_lit_0_16 17177 RL_lit_0_16 0
  ((jobs0N ones_lit_0_16 17177 26425 RL_lit_0_16 bz_lit_0_16 4).filter
    fun j => !(skipJ 26425 9248 ones_lit_0_16 17177 RL_lit_0_16 j))
def ones_lit_0_17 : List ℕ := [5, 15, 18]
def RL_lit_0_17 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_17 : List ℕ := [25, 800, 819200, 32801, 262408, 524816, 0, 820025]
def EJ_0_17 := exN 820025 294944 ones_lit_0_17 525081 RL_lit_0_17 0
  ((jobs0N ones_lit_0_17 525081 820025 RL_lit_0_17 bz_lit_0_17 4).filter
    fun j => !(skipJ 820025 294944 ones_lit_0_17 525081 RL_lit_0_17 j))
def ones_lit_1_0 : List ℕ := [1, 18, 21, 23]
def RL_lit_1_0 : List (ℕ × ℕ) := [(327690, 3)]
def bz_lit_1_0 : List ℕ := [26, 851968, 27262976, 2162690, 8650760, 17301520, 0, 28114970]
def EJ_1_0 := exN 28114970 10747906 ones_lit_1_0 17367064 RL_lit_1_0 0
  ((jobs0N ones_lit_1_0 17367064 28114970 RL_lit_1_0 bz_lit_1_0 5).filter
    fun j => !(skipJ 28114970 10747906 ones_lit_1_0 17367064 RL_lit_1_0 j))
def ones_lit_1_1 : List ℕ := [1, 13, 21, 23]
def RL_lit_1_1 : List (ℕ × ℕ) := [(10250, 3)]
def bz_lit_1_1 : List ℕ := [26, 26624, 27262976, 2099202, 8396808, 16793616, 0, 27289626]
def EJ_1_1 := exN 27289626 10493954 ones_lit_1_1 16795672 RL_lit_1_1 0
  ((jobs0N ones_lit_1_1 16795672 27289626 RL_lit_1_1 bz_lit_1_1 5).filter
    fun j => !(skipJ 27289626 10493954 ones_lit_1_1 16795672 RL_lit_1_1 j))
def ones_lit_1_2 : List ℕ := [2, 5, 7, 15]
def RL_lit_1_2 : List (ℕ × ℕ) := [(163845, 3)]
def bz_lit_1_2 : List ℕ := [21, 672, 688128, 32801, 131204, 524816, 0, 688821]
def EJ_1_2 := exN 688821 32932 ones_lit_1_2 655889 RL_lit_1_2 0
  ((jobs0N ones_lit_1_2 655889 688821 RL_lit_1_2 bz_lit_1_2 5).filter
    fun j => !(skipJ 688821 32932 ones_lit_1_2 655889 RL_lit_1_2 j))
def ones_lit_1_3 : List ℕ := [2, 5, 7, 10]
def RL_lit_1_3 : List (ℕ × ℕ) := [(5125, 3)]
def bz_lit_1_3 : List ℕ := [21, 672, 21504, 1057, 4228, 16912, 0, 22197]
def EJ_1_3 := exN 22197 1188 ones_lit_1_3 21009 RL_lit_1_3 0
  ((jobs0N ones_lit_1_3 21009 22197 RL_lit_1_3 bz_lit_1_3 5).filter
    fun j => !(skipJ 22197 1188 ones_lit_1_3 21009 RL_lit_1_3 j))
def ones_lit_1_4 : List ℕ := [1, 10, 13, 21, 23]
def RL_lit_1_4 : List (ℕ × ℕ) := [(3075, 3), (3148800, 3), (10250, 3)]
def bz_lit_1_4 : List ℕ := [11, 11264, 11534336, 1049601, 2099202, 8396808, 0, 11545611]
def EJ_1_4 := exN 11545611 10494978 ones_lit_1_4 1050633 RL_lit_1_4 0
  ((jobs0N ones_lit_1_4 1050633 11545611 RL_lit_1_4 bz_lit_1_4 6).filter
    fun j => !(skipJ 11545611 10494978 ones_lit_1_4 1050633 RL_lit_1_4 j))
def ones_lit_1_5 : List ℕ := [1, 15, 18, 21, 23]
def RL_lit_1_5 : List (ℕ × ℕ) := [(327690, 3), (3244032, 3), (98307, 3)]
def bz_lit_1_5 : List ℕ := [11, 360448, 11534336, 1081345, 2162690, 8650760, 0, 11894795]
def EJ_1_5 := exN 11894795 10780674 ones_lit_1_5 1114121 RL_lit_1_5 0
  ((jobs0N ones_lit_1_5 1114121 11894795 RL_lit_1_5 bz_lit_1_5 6).filter
    fun j => !(skipJ 11894795 10780674 ones_lit_1_5 1114121 RL_lit_1_5 j))
def ones_lit_1_6 : List ℕ := [6, 7, 13, 21, 23]
def RL_lit_1_6 : List (ℕ × ℕ) := [(12583296, 3), (10560, 3), (12672, 3)]
def bz_lit_1_6 : List ℕ := [448, 14336, 14680064, 2099264, 4198528, 8397056, 0, 14694848]
def EJ_1_6 := exN 14694848 10494144 ones_lit_1_6 4200704 RL_lit_1_6 0
  ((jobs0N ones_lit_1_6 4200704 14694848 RL_lit_1_6 bz_lit_1_6 6).filter
    fun j => !(skipJ 14694848 10494144 ones_lit_1_6 4200704 RL_lit_1_6 j))
def ones_lit_1_7 : List ℕ := [2, 5, 7, 10, 13]
def RL_lit_1_7 : List (ℕ × ℕ) := [(12672, 3), (5125, 3), (12300, 3)]
def bz_lit_1_7 : List ℕ := [13, 416, 13312, 1057, 4228, 8456, 0, 13741]
def EJ_1_7 := exN 13741 9380 ones_lit_1_7 4361 RL_lit_1_7 0
  ((jobs0N ones_lit_1_7 4361 13741 RL_lit_1_7 bz_lit_1_7 6).filter
    fun j => !(skipJ 13741 9380 ones_lit_1_7 4361 RL_lit_1_7 j))
def ones_lit_1_8 : List ℕ := [2, 5, 7, 15, 18]
def RL_lit_1_8 : List (ℕ × ℕ) := [(393228, 3), (393600, 3), (163845, 3)]
def bz_lit_1_8 : List ℕ := [13, 416, 425984, 32801, 131204, 262408, 0, 426413]
def EJ_1_8 := exN 426413 295076 ones_lit_1_8 131337 RL_lit_1_8 0
  ((jobs0N ones_lit_1_8 131337 426413 RL_lit_1_8 bz_lit_1_8 6).filter
    fun j => !(skipJ 426413 295076 ones_lit_1_8 131337 RL_lit_1_8 j))
def ones_lit_1_9 : List ℕ := [10, 13, 15, 18, 21, 23]
def RL_lit_1_9 : List (ℕ × ℕ) := [(3244032, 3), (3148800, 3)]
def bz_lit_1_9 : List ℕ := [11264, 360448, 11534336, 1082368, 2164736, 8658944, 0, 11906048]
def EJ_1_9 := exN 11906048 10789888 ones_lit_1_9 1116160 RL_lit_1_9 0
  ((jobs0N ones_lit_1_9 1116160 11906048 RL_lit_1_9 bz_lit_1_9 5).filter
    fun j => !(skipJ 11906048 10789888 ones_lit_1_9 1116160 RL_lit_1_9 j))
def ones_lit_1_10 : List ℕ := [5, 7, 10, 13, 15, 18]
def RL_lit_1_10 : List (ℕ × ℕ) := [(393600, 3), (12672, 3)]
def bz_lit_1_10 : List ℕ := [416, 13312, 425984, 33824, 135296, 270592, 0, 439712]
def EJ_1_10 := exN 439712 304288 ones_lit_1_10 135424 RL_lit_1_10 0
  ((jobs0N ones_lit_1_10 135424 439712 RL_lit_1_10 bz_lit_1_10 5).filter
    fun j => !(skipJ 439712 304288 ones_lit_1_10 135424 RL_lit_1_10 j))
def ones_lit_1_11 : List ℕ := [1, 10, 13, 15, 18]
def RL_lit_1_11 : List (ℕ × ℕ) := [(327690, 3)]
def bz_lit_1_11 : List ℕ := [11, 11264, 360448, 33793, 67586, 270344, 0, 371723]
def EJ_1_11 := exN 371723 304130 ones_lit_1_11 67593 RL_lit_1_11 0
  ((jobs0N ones_lit_1_11 67593 371723 RL_lit_1_11 bz_lit_1_11 4).filter
    fun j => !(skipJ 371723 304130 ones_lit_1_11 67593 RL_lit_1_11 j))
def ones_lit_2_0 : List ℕ := [1, 10, 13, 21, 23]
def RL_lit_2_0 : List (ℕ × ℕ) := [(26240025, 4), (27289626, 5), (11545611, 6)]
def bz_lit_2_0 : List ℕ := [27, 27648, 28311552, 1049601, 2099202, 8396808, 16793616, 0, 28339227]
def EJ_2_0 := exN 28339227 10494978 ones_lit_2_0 17844249 RL_lit_2_0 0
  ((jobs0N ones_lit_2_0 17844249 28339227 RL_lit_2_0 bz_lit_2_0 7).filter
    fun j => !(skipJ 28339227 10494978 ones_lit_2_0 17844249 RL_lit_2_0 j))
def ones_lit_2_1 : List ℕ := [1, 15, 18, 21, 23]
def RL_lit_2_1 : List (ℕ × ℕ) := [(27033625, 4), (28114970, 5), (11894795, 6)]
def bz_lit_2_1 : List ℕ := [27, 884736, 28311552, 1081345, 2162690, 8650760, 17301520, 0, 29196315]
def EJ_2_1 := exN 29196315 10780674 ones_lit_2_1 18415641 RL_lit_2_1 0
  ((jobs0N ones_lit_2_1 18415641 29196315 RL_lit_2_1 bz_lit_2_1 7).filter
    fun j => !(skipJ 29196315 10780674 ones_lit_2_1 18415641 RL_lit_2_1 j))
def ones_lit_2_2 : List ℕ := [2, 5, 7, 15, 18]
def RL_lit_2_2 : List (ℕ × ℕ) := [(820025, 4), (688821, 5), (426413, 6)]
def bz_lit_2_2 : List ℕ := [29, 928, 950272, 32801, 131204, 262408, 524816, 0, 951229]
def EJ_2_2 := exN 951229 295076 ones_lit_2_2 656153 RL_lit_2_2 0
  ((jobs0N ones_lit_2_2 656153 951229 RL_lit_2_2 bz_lit_2_2 7).filter
    fun j => !(skipJ 951229 295076 ones_lit_2_2 656153 RL_lit_2_2 j))
def ones_lit_2_3 : List ℕ := [2, 5, 7, 10, 13]
def RL_lit_2_3 : List (ℕ × ℕ) := [(26425, 4), (22197, 5), (13741, 6)]
def bz_lit_2_3 : List ℕ := [29, 928, 29696, 1057, 4228, 8456, 16912, 0, 30653]
def EJ_2_3 := exN 30653 9380 ones_lit_2_3 21273 RL_lit_2_3 0
  ((jobs0N ones_lit_2_3 21273 30653 RL_lit_2_3 bz_lit_2_3 7).filter
    fun j => !(skipJ 30653 9380 ones_lit_2_3 21273 RL_lit_2_3 j))
def ones_lit_2_4 : List ℕ := [1, 10, 13, 15, 18, 21, 23]
def RL_lit_2_4 : List (ℕ × ℕ) := [(327690, 3), (3244032, 3), (3075, 3), (11545611, 6), (11906048, 5), (371723, 4)]
def bz_lit_2_4 : List ℕ := [11, 11264, 360448, 11534336, 1082369, 2164738, 8658952, 0, 11906059]
def EJ_2_4 := exN 11906059 10789890 ones_lit_2_4 1116169 RL_lit_2_4 0
  ((jobs0N ones_lit_2_4 1116169 11906059 RL_lit_2_4 bz_lit_2_4 7).filter
    fun j => !(skipJ 11906059 10789890 ones_lit_2_4 1116169 RL_lit_2_4 j))
def ones_lit_2_5 : List ℕ := [2, 5, 7, 10, 13, 15, 18]
def RL_lit_2_5 : List (ℕ × ℕ) := [(393228, 3), (5125, 3), (13741, 6), (426413, 6), (439712, 5)]
def bz_lit_2_5 : List ℕ := [13, 416, 13312, 425984, 33825, 135300, 270600, 0, 439725]
def EJ_2_5 := exN 439725 304292 ones_lit_2_5 135433 RL_lit_2_5 0
  ((jobs0N ones_lit_2_5 135433 439725 RL_lit_2_5 bz_lit_2_5 7).filter
    fun j => !(skipJ 439725 304292 ones_lit_2_5 135433 RL_lit_2_5 j))
def ones_lit_3_0 : List ℕ := [1, 10, 13, 15, 18, 21, 23]
def RL_lit_3_0 : List (ℕ × ℕ) := [(28339227, 7), (29196315, 7), (11906059, 7)]
def bz_lit_3_0 : List ℕ := [27, 27648, 884736, 28311552, 1082369, 2164738, 8658952, 17317904, 0, 29223963]
def JL_3_0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_3_0 18434073 29223963 RL_lit_3_0 bz_lit_3_0 8).filter
    fun j => !(skipJ 29223963 10789890 ones_lit_3_0 18434073 RL_lit_3_0 j)
def JL_3_0_g0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 1, [27, 28311552, 1082369, 2164738, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_0.map fun _ => 0))]
def JL_3_0_g1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 2, [27, 28311552, 1082369, 2164738, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_0.map fun _ => 0)), (7, 3, [27, 28311552, 1082369, 2164738, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_0.map fun _ => 0))]
def JL_3_0_lit : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (JL_3_0_g0 ++ JL_3_0_g1)
set_option maxHeartbeats 0 in
theorem JL_3_0_eq : JL_3_0 = JL_3_0_lit := eq_of_jobsEq (by decide +kernel)
def ones_lit_3_1 : List ℕ := [2, 5, 7, 10, 13, 15, 18]
def RL_lit_3_1 : List (ℕ × ℕ) := [(951229, 7), (30653, 7), (439725, 7)]
def bz_lit_3_1 : List ℕ := [29, 928, 29696, 950272, 33825, 135300, 270600, 541200, 0, 980925]
def JL_3_1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_3_1 676633 980925 RL_lit_3_1 bz_lit_3_1 8).filter
    fun j => !(skipJ 980925 304292 ones_lit_3_1 676633 RL_lit_3_1 j)
def JL_3_1_g0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 1, [29, 928, 33825, 135300, 270600], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_1.map fun _ => 0))]
def JL_3_1_g1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 2, [29, 928, 33825, 135300, 270600], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_1.map fun _ => 0)), (7, 3, [29, 928, 33825, 135300, 270600], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_1.map fun _ => 0))]
def JL_3_1_lit : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (JL_3_1_g0 ++ JL_3_1_g1)
set_option maxHeartbeats 0 in
theorem JL_3_1_eq : JL_3_1 = JL_3_1_lit := eq_of_jobsEq (by decide +kernel)
def mm_lit : ℕ := 33554431
def zers_lit_r : ℕ := 22764313
def ones_lit_r : List ℕ := [1, 2, 5, 6, 7, 10, 13, 15, 18, 21, 23]
def RR_lit_r : List (ℕ × ℕ) := [(393228, 3), (12583296, 3), (327690, 3), (393600, 3), (10560, 3), (12672, 3), (3244032, 3), (3075, 3), (5125, 3), (3148800, 3), (10250, 3), (12300, 3), (98307, 3), (163845, 3), (26240025, 4), (27033625, 4), (26425, 4), (820025, 4), (28114970, 5), (27289626, 5), (688821, 5), (22197, 5), (11545611, 6), (11894795, 6), (14694848, 6), (13741, 6), (426413, 6), (11906048, 5), (439712, 5), (371723, 4), (28339227, 7), (29196315, 7), (951229, 7), (30653, 7), (11906059, 7), (439725, 7), (29223963, 8), (980925, 8)]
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
theorem item_e_0_0 : EJ_0_0.all (sJ 393228 262148 ones_lit_0_0 131080 RL_lit_0_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_1 : EJ_0_1.all (sJ 12583296 8388736 ones_lit_0_1 4194560 RL_lit_0_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_2 : EJ_0_2.all (sJ 327690 262146 ones_lit_0_2 65544 RL_lit_0_2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_3 : EJ_0_3.all (sJ 393600 262272 ones_lit_0_3 131328 RL_lit_0_3) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_4 : EJ_0_4.all (sJ 10560 8256 ones_lit_0_4 2304 RL_lit_0_4) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_5 : EJ_0_5.all (sJ 12672 8320 ones_lit_0_5 4352 RL_lit_0_5) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_6 : EJ_0_6.all (sJ 3244032 2129920 ones_lit_0_6 1114112 RL_lit_0_6) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_7 : EJ_0_7.all (sJ 3075 1026 ones_lit_0_7 2049 RL_lit_0_7) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_8 : EJ_0_8.all (sJ 5125 1028 ones_lit_0_8 4097 RL_lit_0_8) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_9 : EJ_0_9.all (sJ 3148800 2098176 ones_lit_0_9 1050624 RL_lit_0_9) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_10 : EJ_0_10.all (sJ 10250 8194 ones_lit_0_10 2056 RL_lit_0_10) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_11 : EJ_0_11.all (sJ 12300 8196 ones_lit_0_11 4104 RL_lit_0_11) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_12 : EJ_0_12.all (sJ 98307 32770 ones_lit_0_12 65537 RL_lit_0_12) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_13 : EJ_0_13.all (sJ 163845 32772 ones_lit_0_13 131073 RL_lit_0_13) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_14 : EJ_0_14.all (sJ 26240025 8397824 ones_lit_0_14 17842201 RL_lit_0_14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_15 : EJ_0_15.all (sJ 27033625 8683520 ones_lit_0_15 18350105 RL_lit_0_15) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_16 : EJ_0_16.all (sJ 26425 9248 ones_lit_0_16 17177 RL_lit_0_16) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_17 : EJ_0_17.all (sJ 820025 294944 ones_lit_0_17 525081 RL_lit_0_17) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_0 : EJ_1_0.all (sJ 28114970 10747906 ones_lit_1_0 17367064 RL_lit_1_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_1 : EJ_1_1.all (sJ 27289626 10493954 ones_lit_1_1 16795672 RL_lit_1_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_2 : EJ_1_2.all (sJ 688821 32932 ones_lit_1_2 655889 RL_lit_1_2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_3 : EJ_1_3.all (sJ 22197 1188 ones_lit_1_3 21009 RL_lit_1_3) = true := by decide +kernel

def TR_item_e_1_4 : List ℕ := [7440129100293312,364340117277006576,21800701183150178,80403314899046691,14579663070073150,21869471922981118,371705464213761315,14578083111962878,346494782466146498,21794341618483442,1802320238472483,146079828348457202,346530789324032254,14579736450430512,25588354181826814,357089798767491121,357125813524740387,14580520227454706,19913553689665346,21831510298155262,27167982038304866,14655574268135619,14467321105961570,80403318763550210,349949286075884835,353707917966955154,81004472797224771,15949456459190786,10898353960040500,3684457481458274,14655574183634210,368135713581027937,7477297906309731,7442077927320867,23163353925138529,14655386861153379,21829565675252931,368136863382634419,18110832091398289,679627869125667984,7366550036605847,3684465634761218,349950269111013406,10820869865847121,350062211328671376,25550025893932131,172999060136764515,678107753453841716,10860377157846049,79501577754092641,80403910119765553,172984420672072995,7327012447277684,379032484812088657,357127771334031361,349874740923614497,21644459724275809,346418094882544515,350061833857775954,10822433916349635,346269347118148707,7216272814035553,681827043525543987,241284920168471,7291001553223870,14579654830442688,14430531404464368,18112240907417090,678258450722064626,353744291700062209,678296039402986129,15271588215549217,7364193611281968,21643236620573186,18147848061510147,375275610476080178,14578884558931970,18035530473724418,353556829618873441,7364976285044835,18035530471941121,7289851919311969,21754416724070592,346342925589078625,145929699674362465,25362159862588610,21717627319821409,25550025807209571,7328969426248801,10823216522139529,21831917897627571,11161351733151889,10822833279963939,21755982325008528,346342925589078817,7290622405813441,14277522470160577,173020808332726475,10896008859367011,14618792849988144,357125440468776190,79202572518440593,7289831536855872,357090279394249537,8049082087816752,172985170434711361,21794329218244419,14504501929789777,172991909317796784,357126987728245347,76323047194466,158555813379070608,187882381689035,346418869318078658,7291013825410562,7291502796109633,7289848012783393,375272878850122850,22692148452472322,10972706977110625,22692152571798867,357125422296371230,678144567616492176,145929543058401322,158556208919749968,3607738901120852,7440121158110398,75927591429411,357088245249397392,3645698610216961,526690744243435057,349951552811634718,18337291753618945,79501577796564528,11123779231830817,530259516387763536,346457999052071472,14503731656500225,7440895716963984,7289052895660179,25251073059824738,25474852433770273,14429365419331777,7441873872242786,151879685626704,346380497959873730,7402931924336881,3758020364215490,1802303931442465,682014522170341008,678108189806079287,14541699316294666,152658493950288,10972307530308482,25474864837321825,10897178962526401,357165350935345155,21716840357333136,11122213843215458,7291005670794388,7254623743700065,23443603956921598,14505449712067682,7447924146438334,14671995875315902,1801916586492094,14277616069036129,172984157329508352,15271588257122400,7213911927524163,75952053513314,678183892787517694,21885891662325037,7232665756935266,14662015371991294,29950]
set_option maxHeartbeats 0 in
theorem item_e_1_4_chk : chkJobsTN 11545611 10494978 ones_lit_1_4 1050633 RL_lit_1_4 false EJ_1_4 (decR (unp9 TR_item_e_1_4)) = true := by decide +kernel
theorem item_e_1_4 : EJ_1_4.all (sJ 11545611 10494978 ones_lit_1_4 1050633 RL_lit_1_4) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_4_chk

def TR_item_e_1_5 : List ℕ := [7290622361576544,364340100799683312,7376864161056961,116848517417422945,14579663070119710,7289825332103422,371705464213742689,14578083111962878,346342927454945474,7364984521457906,1802320238453857,146079828348457202,346380499828410622,14579777219065392,11160562602150142,357089798767491121,357125813524740193,14578995905183474,19913553689665346,7328573968898302,12740174151174338,14503719256934593,14467320934322786,116848521451795970,349949286076769377,353557612163879570,117073951746416449,15949456459190786,18110676509669428,3682883640513122,14503719257367650,367985407777952354,7327008410688097,14504118704188513,8735562345461953,7291201405824097,7401774180510913,367985008371414963,18110832091398385,679627869125649552,14578872157137815,3682883640089090,349951834624869886,25248645138069649,350062211328652944,11122218005013601,172999060138534177,678107753453823092,10860377157846529,115571056873172065,116849112639911473,172985203429844065,14540908235346548,379030902989055121,357127771758704643,349876306439193697,7215102627250465,346418078406105985,350061817550321810,18036313228846273,346267782027224161,7214690991002210,681827043525543987,90995425431575,14504897343062206,7365759040604352,14428965887115504,18110675220198914,678258450806999282,353594002204440577,678296039487920785,15647311954584865,7364201765008944,7215445040896514,18147848147329537,375274044790613042,7289844021282818,18036321553340929,353556845754688610,7290622531915873,18036321470180353,7366545875248227,7326641450963136,346419635768418915,145929699674362465,10934351803819202,7289852047608099,11122217920079137,7479258920110371,25249426278782857,7404118165117875,25589159450413393,25249842101850913,7328198897289360,346418853010629411,14654807691273410,14277522470160579,173020808332726480,25323800439062115,14618801003715120,357125440468776190,115272059621359249,14654807818813248,357090320162930499,15642615405657648,172985170434711363,7364972122988355,14654791510345873,172995863875380144,357126995965137507,227395302384482,158555813379070608,187882381689040,346418869487947970,21793950238735874,21869624640088897,14578872074878753,375272895242511554,23067872361414146,25399723952724577,23067876310861971,357125430450144766,678144575941857936,145929559365864975,158556225397091472,3607755382867796,21717639549665470,75927678133345,357088245249397392,3645698610216961,526842599255520817,349951593582085630,18337291839419907,115571056915643952,25550021603382049,530259516387781776,346457999137006128,14504522568910851,21718397801028240,14578101587036403,10823322249667778,11048626369682211,14429365419331778,7291584376621250,151863378172752,346380497959855298,14616827714175217,3758803122014402,1802303931442274,682015313166792336,678108189806079287,14616844064114703,151092979255440,10973873045878658,11047073258530081,10897179047460961,357163785424189441,7289065085110608,18336109464069218,14504901460632724,7254607434458209,23443603956036862,14503884196497602,7451838020321470,14671995788611774,1801916588261566,14277656835901538,172985722845078528,15647311994407104,7213911927570241,227007999452354,678259037534443774,7458099997732146,14446561545013346,7301743875479806,29950]
set_option maxHeartbeats 0 in
theorem item_e_1_5_chk : chkJobsTN 11894795 10780674 ones_lit_1_5 1114121 RL_lit_1_5 false EJ_1_5 (decR (unp9 TR_item_e_1_5)) = true := by decide +kernel
theorem item_e_1_5 : EJ_1_5.all (sJ 11894795 10780674 ones_lit_1_5 1114121 RL_lit_1_5) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_5_chk

def TR_item_e_1_6 : List ℕ := [14586805403154240,364453205096899681,7326621194024546,114290876851346,7253041919772866,678107402928935617,100883401726446359,360921097372124363,353633168800986817,11008717914488930,14504901546028178,7306456748285760,14580824805338401,14505301080405602,14580845361736897,683593357076416802,371742241642631255,18037100321400002,375350001004145905,7291405248537696,14541299698738320,21642478366860482,14580441580151907,368059782208702658,18111466302032065,18111058659025922,346419244389924961,7290614250335475,360809100923397360,360770725236188257,678146932326509762,7291414225927221,58235679860392033,7290251409019632,360770725406960737,79877713173626881,350030554271420062,158594564179736114,11160181546804331,7289835781732129,158561793925461697,7328594353061387,18118673771987088,527458190201764033,10972332034007806,25437371449563649,10858827824545633,346380122764551457,346381293080065681,3758423934984000,7289889203064478,7820516811875619,172985953190533825,357200970485041462,75927593208146,346268192476156656,3795205264883762,678718304656759346,14580458143295245,21873497677258562,14540575118529218,7291454719214882,364310404630981776,21905872203069123,530259512269096032,15039891866009138,7289448481018611,7326621152898195,7366941374358625,7366545790313569,21875788864650050,346532360959812482,678108161225129665,375349972337806374,7289823381276768,10972331949008114,368022597182033566,14504514329355267,10972340196636481,375356739635260513,7327016522827968,7328186752509024,15271589123241985,158555809475150018,15034416678581963,364415328824596994,367990149044556337,58235679860392129,14579654830433377,81004564182288578,7366158573216864,678258067580495040,678145754153632821,100846209410318421,7370504254891112,527458190201763937,14429538344116894,14617614632887394,346456817629968529,7290614292337296,7290628606047937,350025026216085601,678257296969241328,350030692884686901,160357507561493185,360770725322007601,50347372583798977,18072703526907080,349876701768851518,14617614463474178,21793958392900802,16098182283442466,58761693689610434,14580058397004528,357094217641651395,14584400108439842,347937386858528354,18110687576850674,265770902868528,14616065469064510,21829944739065097,50347396977923904,18222609626155112,10897562145245282,11008713794734081,346379735674856690,18336900460976882,158556208879065698,378956545222514518,357389219740204898,353671519856246881,678107390953609968,368060931800158293,7365750971812032,18223017355856018,364302927832855198,368060540507970098,16098180567091297,350176090486086194,11055067478231136,354318428231573566,81004472711649793,357125512493334626,353482076079203426,375198516817187330,14502944482583185,115073635078896,18260964801193057,14503739470479457,7291021979133075,18037096842147841,18300110844860977,18261747558973730,10822409371984994,346532360957577410,14428582705313377,14578876065461761,375273665643193587,678262812709856448,7290606999878407,7214678812366658,16098181349161058,7216335620997409,14520336211973182,678257376209759425,8057692549555991,678198748877015233,678198683648085045,160357417870501645,81004480864911650,678257284831745857,791]
set_option maxHeartbeats 0 in
theorem item_e_1_6_chk : chkJobsTN 14694848 10494144 ones_lit_1_6 4200704 RL_lit_1_6 false EJ_1_6 (decR (unp9 TR_item_e_1_6)) = true := by decide +kernel
theorem item_e_1_6 : EJ_1_6.all (sJ 14694848 10494144 ones_lit_1_6 4200704 RL_lit_1_6) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_6_chk

def TR_item_e_1_7 : List ℕ := [7291413400495200,346379723273512083,21719580009145539,7364980446824738,7213985311066946,25324591309434193,346342232181196946,353707135250305730,346342933657838689,43135834071250945,353556821715964416,43171049294364816,7289831534155584,7289089290196800,43133133998564641,113911685641728,678332421753975838,113137081565189,11008706062146146,346271678156814530,353707115164604980,353565545526116497,21754810224981556,349911530539057441,346383238470285360,7366537848029758,349986663014695009,371555945204184624,115460893785600,79202653756669489,371525050561489740,21905485113807408,86790618503212227,79240528627513489,79242509472712992,21719188809971520,825125487575379,371517590757685345,86790684113455298,7439758146851664,530259512269105248,25361748139184691,350137744367597616,347171066854124835,3644586176799987,7364976199653985,678220511471576162,7290214805716994,7289048777656657,14615654381724770,353556825666748702,7290214760180929,7290622531879009,25325362007829505,14580441580151906,7366158659054690,353556054928995937,14653234189186563,18111074923561105,7328977579091040,112725361271952,7291030218688706,7365759083495472,7289064828988273,113915847877729,11047863955600126,346454876091857136,10860780724904884,346454867938129968,7401774010623073,7290622407131330,14655594566633665,57567203947141826,368174064721241384,375274452561906001,360958595261207426,25250592250994496,353556462615787299,75939737518370,14540521018696801,357314066881150754,353562349265178818,10897949499558720,7327012615815312,349913878941607009,14578868251469040,14579654830875889,14617626864371906,58160535027665137,14579459226805345,14503731317208817,353633172919893601,18035587970044562,346343716331136244,18222609584572417,678146141285816833,353594410060687498,7402606154814000,43134263457011521,14541711386766144,14587563700620096,43133133997689026,7289089290196800,364490027327923297,449319450387507,14579650880087137,7289089292390594,449303479589377,350212097680147006,87391784428420850,43133513612253794,526727126257293120,364302911615588161,349951072081397857,151863251657617,7327787091158210,79202975956706498,87166346108981868,43133134038382224,353631195641101920,14578501078960226,346348453475746034,368059773928905217,21491422165223618,14618397221273096,21497684229319970,190226622007496,349958507939776848,678369627386984738,353633152579357445,678712043151341762,349914258518096645,14579663070887760,43142567858035490,18186594783519944,349913883018935881,14615673878642978,350108862665651859,18297844189696610,349913882938890097,368097346261665987,353632765192372464,7295351354671297,223868898630480,14580042132474000,364528737317500416,43135062564676800,346872836347697664,14579662900119699,11049025819129345,14579646678061200,360845870027355746,75939822909315,368059370488824001,350175308064478081,353556050810978401,14503719338320994,357200566959624193,678258067411100161,7404901006943237,7289089334820961,18035538627557184,364603498882163809,353631982309410913,21492197067442178,14616835996207304,22692156648653140,7365771443266754,18262538308569650,3909108837068017,7364968299823678,449311809779810,22091015488518337,22466730472243486,14579646675839809,14432471904780862,678187659808383262,2332051752973,58310775098357857,7218576114960387,14578170597311038,825034866794305,7213920088282946,14503735563494594,28990]
set_option maxHeartbeats 0 in
theorem item_e_1_7_chk : chkJobsTN 13741 9380 ones_lit_1_7 4361 RL_lit_1_7 false EJ_1_7 (decR (unp9 TR_item_e_1_7)) = true := by decide +kernel
theorem item_e_1_7 : EJ_1_7.all (sJ 13741 9380 ones_lit_1_7 4361 RL_lit_1_7) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_7_chk

def TR_item_e_1_8 : List ℕ := [7289831662405824,346454876260869363,7290222913898593,7440125192865889,14427921869586243,10897566180977809,346417417697651858,353556829533049537,346418869402985570,43134268980344834,353632749221564928,43171049124495600,14504510166718272,7289089290196800,43133133996794977,189056433452544,678182132258400766,188281829376005,18222601851993699,346271678156814627,353557608426773044,353569500083699953,7327018646198836,349911538692784225,346458383642769456,14503723374477886,349986663014695105,371555945204184624,115460893785600,115272173474496049,371528964350438225,7327403953574448,122860097282516065,115310007576705265,115311972200260704,7289831549315904,1200890419937427,371518373515475137,122860163062656099,14503364441068368,530259512269105248,10933956559508019,350137744796694576,347546790594063457,3644586176799891,14503727239902817,678220495249056867,14579255428300802,7289048777656465,21904695344056417,353632753172349214,14504893307790434,7364976453992642,10896779429913601,21867924755948643,7440520563237985,353631207916353121,7289056972528129,25324970544414865,7404114172299456,187878348638448,14580853599937827,14505301121974320,7364209576799089,189060680632418,18262550657001214,346530028993395024,18074668445950900,346530012685940784,14690822701999298,7364976243425571,7289835611858210,57567203948017345,368023758916396136,375350388307061905,360808314003362691,10823583429107520,353556462701606689,151867244003425,21754416807659617,357314066881132323,353637494012989731,18112628051656512,7402157449445616,349913887096227938,21868691547801936,7441686632457553,21756377991343203,58160535027674449,21869282608063585,21792780009469681,353709100510428770,10822474937995922,346418086475769172,25436505458469890,678146149524478466,353669563048054383,14691646692463152,43135046214801218,21830751928838976,21880558800322368,43133133998583075,14578129827845952,364490027328817346,449327689943091,21869474175535298,14578129830924579,449303479589378,350212097680147006,123836995356212978,43133513612263011,526802279243765568,364303694458312514,349951854925016257,227798996813713,14616827628807459,115272454906792227,123235825059058289,43133134038391440,353706348542639712,7439750037826755,346423598224441682,368135709673167362,21491422165232739,7329356683623944,21497684228416609,265379609373992,349962421728734352,678219337891362913,353707514570272517,678712043151341859,349914258518096645,21869494433331024,43146522415628067,25401273161278760,349913891001908809,21904722570018913,350112817223235219,11083989168493155,349913891177551729,368022209667591457,353708684630065488,7370496103366946,223868984459088,21869865427903728,364527954475660800,43134279806896224,346872836432632320,21719204854557843,18261356178322946,21717615046349040,360770725279544929,75939823794049,368134515236634722,350175308064478081,353631203712516193,21793542633759937,357200567043674114,678183713575690754,14693949699213317,14578129872470114,25250209021504320,364604281724888257,353707901661284545,21492188998640641,21755586869240936,23067888625483924,7289852089623649,25474860433525298,3909883441130641,14503719171097150,449311809779907,22090999181064290,22842462365024542,7291388980915010,7218576200761918,678187659808383262,2332052646930,58310766944630978,7218576200788993,7439460323918398,1200758605848385,14427815878121283,21717639592003681,29470]
set_option maxHeartbeats 0 in
theorem item_e_1_8_chk : chkJobsTN 426413 295076 ones_lit_1_8 131337 RL_lit_1_8 false EJ_1_8 (decR (unp9 TR_item_e_1_8)) = true := by decide +kernel
theorem item_e_1_8 : EJ_1_8.all (sJ 426413 295076 ones_lit_1_8 131337 RL_lit_1_8) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_8_chk

set_option maxHeartbeats 0 in
theorem item_e_1_9 : EJ_1_9.all (sJ 11906048 10789888 ones_lit_1_9 1116160 RL_lit_1_9) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_10 : EJ_1_10.all (sJ 439712 304288 ones_lit_1_10 135424 RL_lit_1_10) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_11 : EJ_1_11.all (sJ 371723 304130 ones_lit_1_11 67593 RL_lit_1_11) = true := by decide +kernel

def tc_e_2_0_0 : List ℕ := [3615737452664640,364414858204742686,378731506288227938,678106293808399390,681904540794342433,18222996843252023,79501969323183024,158564207428651202,14277897541172843,14315486222089835,81004477084899947,682016487111903891,346418869506914615,172983625428423313,368752486163894787,378844685919871632,158557880136964753,357201736942196555,173022767269705584,25332569560498275,81004499122328209,158564207474196817,378842646574577675,158564207429098035,353499667701811403,360713563746002161,357351247919701872,15271592249253746,79501581787608915,346344686495479730,152266817788417,350061816128670910,361522935385132222,14277910706436146,172991835976255691,173021177418015939,681750724681732803,364339318171024417,678934350137940578,18072711595671863,678147315612240436,353670720641023029,1802304229170000,23443622299722290,10858436571285698,364565135659087923,81004900696939009,100844663539032723,353633144178972483,357164568177555744,346503378579702051,21867141999057651,7458099914520577,14277905821389410,360938997692628587,828145638752400,349874728735732030,25332479911968912,378813463264788724,678124974126988947,681976554469411893,357427582981383479,350108169601057106,81004564182302544,353646927884556169,378767900620224336,81004868122809406,364493142060484416,678258150814467312,354324694411691338,81004477084881554,378842645792490526,825422209479934,3720867733854961,346268547247781377,371630319596199744,14586870623593200,349912327437181489,371554008905909278,10821630901639921,172983600841144464,1801998290981571,681715113154435634,679617693273066829,14586870623590282,349912327437181489,79501581958349854,678108169464644638,79204146951665965,825422209896960,825454825690033,346275596060250673,678144575856075506,3946277601921034,353632749645894718,349912327437181584,3720068839343134,14436389898179614,678117150667072706,825446670197773,825422463370270,349911530709834481,354992382731211504,18336900301245362,371553613249301041,14578170596526962,22692148536527042,346275596104041502,378804763278392880,25362159607337905,364301826908433505,349987837236343102,21650285517992254,681826676482663153,22692551977460746,681901014941761827,681751910882691373,346342232226742573,353706723701669377,21878068035234962,3607037461610784,18072707306914846,79204938114912913,3796778974546752,371554008905024542,15255933023441812,145103370621147746,347778491019121200,349912700687817362,349987462003832882,7254994737388273,79202653715054736,100844647315610208,353489491851867843,145102942516820018,7229730157857602,14293336469686081,150307521214659,146079914087930110,146079850726592830,80177896707813694,144426666274754590,146079914852183230,14429383593201982,678350408377448642,21790413216350209,80403316678758430,146079989169981694,678333189396805728,678943740490464289,678350410085873975,678943739028881281,353725098771660695,378767900585465664,81004868122809406,364493142060484416,14586707548670784,347778491356210417,364317482106699312,346456042243840753,346357977028411536,15255937303395888,158564044354116098,14315877642981888,378888444981895787,14317051949572656,14579663077951307,14586707558319936,346342321915983458,350032861776499201,678144192757042366,346530787375409185,158555813431265136,681976248616189440,14286128600236321,191421355783787,681789952262311102,14315494417811349,21643648725312107,14315483080341553,678143784860057195,14505300781352853,681751119972492336,360928850251549729,14318605276568500,357087866994210827,378730340262379056,678108577915390608,14586707591481239,349876310261027664,3644532500486206,14277522469358782,350062199353737323,361522931224218814,116256094475092,18035917860695230,14315478109945440,79501973126676779,678334002942104400,14277910706437153,347095139613456395,346531178709633266,3644911649475120,14579736450075838,172983604916275057,349875124030457667,678934351925568434,100844272033155082,825043197413187,353489491850098224,353489492189846068,364301826950877744,364339705303660466,378769849326028608,14586707613174002,346342542407235121,1651631169521473,79501581788042161,378842654710614674,678218933598000048,349915058616711169,350065347330226224,825031171280062,23443685660492830,678272238417376510,678182133468542986,14654776749375361,172983225769908286,100860102247237460,100860102240362315,158564117739405507,14293173380308820,100860102247320387,14579646763622219,148750477886494,79204928603756352,172991933778714443,7229746483107648,79501602297729214,23443686679894078,144426666274838590,146079915106987198,14579673088823614,172985753255233728,145929625356552195,21790574592226558,80403479753297950,145929625356563710,14277518231472961,79211288520428363,678122054938091339,678950001110662186,678342581725870391,23443620430704682,79501594147541182,145102943439720478,148887987196990,678182139905015998,679626304518668161,678107755172837377,678342581736487201,145929536451166101,14579736449974462,14277528581928190,172991835943630667,678943738790240084,678350409314384949,14278286561753399,158564142198835028,158564142216732491,678350408547437396,678943740492233770,79211353741295927,678950000922331968,8042037491055661,14280045878873278,172991999026224971,79218414868073283,100852975882865472,678107753537881923,679626304518668161,678333188643010849,678943739726052397,1521665111734583,14286201943744322,172999060145703744,100844267717596995,14446562405824523,678941390520170690,14436385617623041,148887987094846,14277518231500608,678342580969641792,79203346952142730,158557782291793748,678350408537622356,148733853678634,825053208285502,81004472792608798,23443686679735486,678197183378429762,678934345680599041,828142380694573,80403406199886142,146079826265311486,825191821727998,1050551832085534,145103034065081374,80177881585895618,75160885413698,145929699844413502,148813839139870,81004636631540833,81004562483763262,1801910468644030,148740459321598,172984791463234370,1801924910973140,8051432035504994,79501667527463998,1801999310296126,15949456595094338,14293352759429374,79501586775717995,172991835943704385,15262977846196416,14578276596832510,80177880586346306,1801999989672190,678340338345178944,678107753454682007,14446561630833717,100860102247320384,678117146716495691,678124975842441217,678943740490465173,80403405265520641,14286226419947329,678181365130217291,678950001788368897,1801999310194581,825191821543678,14277616068318238,7215446716102656,1801999310378014,14429340957689665,678256689261959422,148726016724887,148724148244798,172991835933873214]
def tc_e_2_0_1 : List ℕ := [79205107995481923,100844341086025536,678114798460701507,22692313264619821,79203371579670718,158557961683519316,14429340960546635,678941390500725001,678350409321462071,22476873890839585,144426666274679998,14578276604709696,100844253598878910,678107755172837664,79202581453781015,172991909320187723,678350409321461952,678123408628168705,679626303566690593,678350408624289793,678950002543049781,678114798444695434,148724148161578,679617693315081217,678107755171068981,678333187698114455,678182140171303981,15255933015472138,80177896707766466,172983225598101698,79202580330202947,172983298981727051,100846615973169984,172984791456184139,678941390501830467,678124975070952490,14277518412724535,679617693332084544,79202580756610965,172991933796409163,80177880586346324,23443687359214846,79218414870626494,828143142451299,80403406199886142,146079850726520062,678107754406656096,679627870034246701,79204129876289581,80177880566661323,79204220586494014,678941390774974667,678943740492232727,172991999009194295,678950000922359636,79204219567286317,22692148502989632,22692149255902270,678265218068253505,678124975078029623,678350409321463703,678114799992946583,14664169071360301,23443612280488130,825043187692798,100844341083243550,678350408387180547,678943739028879361,14446562405824535,678941391452682434,148732135520266,1651710494048446,21790502227897534,80403405265604638,1801934929725694,679617693399140354,22466879191058325,23443760742830110,80177905028026558,23443686679894270,158555434018507586,14293336451991380,100860102247320387,678256509895925579,79202582219963434,172991999011184459,678941390508788547,678350409321462071,679627869347691553,236378253441322,172985573874208798,79204146033346371,172991999018142548,172985573874235203,678334100753848131,678950001110661409,81004472792589313,21790576290993214,80403339271377214,23443686679811134,14277667195286782,15262977836081675,14436390068310676,346342158798082704,375310851563506224,361532324973169584,148815538288276,371855440936161840,682052959898768112,3645323538776077,14315869489692862,346418944481714699,14578276640906114,350024251483312372,349951055612889936,10858815676237632,187878356785008,349911519113678878,379068465126592752,158594984225050942,375281570424047819,681751115911973474,149152097166359,3946755654406992]
def TR_item_e_2_0 : List ℕ := [tc_e_2_0_0,tc_e_2_0_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_0_chk : chkJobsTN 28339227 10494978 ones_lit_2_0 17844249 RL_lit_2_0 false EJ_2_0 (decR (unp9 TR_item_e_2_0)) = true := by decide +kernel
theorem item_e_2_0 : EJ_2_0.all (sJ 28339227 10494978 ones_lit_2_0 17844249 RL_lit_2_0) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_0_chk

def tc_e_2_1_0 : List ℕ := [3619651246036800,364414858204743166,378731506288227938,678106334577034750,681904540794342913,18222996843252023,115571448272374704,158568121217599682,14277897541172848,14315486222089840,117073956034091632,682016487111903891,346418869506914615,172983625428423313,369128209902948867,378844726688506512,158557920905599633,357201736946620240,173022767269751664,25336483349446755,117073978071519889,158568121263145297,378842646999250960,158568121218046515,353499667701811408,360713563746002161,357351247919701872,15647315988307826,115571060736800595,346344686495479730,152266817788417,350061816128716990,361898659124232382,14277911131109426,172995749765204176,173021177418015939,681750724681732803,364339318171024897,679310073876994658,18072711595671863,678147315612240436,353670720641023509,1802304229170000,23443622299722290,10858436571285698,364565135659087923,117074379646130689,136914142488224403,353633144183396163,357164568181979424,346507292368650531,21867141999057651,7458099914520577,14277905821389410,360938997692628592,1203869377806480,349874728735732510,25336434469552272,378817377053737204,678124974126988947,681976554469412373,357427582981383479,350112083390005586,117074083900129104,353646968657614729,378767900620224336,117074347072047166,364493142064908096,678258191583102192,354700418150745903,117073956034073234,378842645792491006,1201145948534014,3720867733854961,346268547247781377,371630319596199744,14590784412541680,349912327437181489,371554008905909758,10821630901639921,172983600841144464,1802039059616451,681715113154435634,679621607062015794,14590784412538767,349912327437181489,115571060907542014,678108169464645118,115273626325530930,1201145948951040,1201178564744113,346279509849199153,678144575856075506,3946277601921039,353632750070614078,349912327437181584,3720068839343614,14440303687128574,678121064456021186,1201170409251858,1201146202424830,349911530709834481,354996296520159984,18336900305669042,371553613253724721,14578211365207922,23067872275581122,346279509892990462,378804804047027760,25362159607337905,364301867677068385,349987837236343582,21654199306941214,681826676482663153,23068275716514831,681901015366435107,681751910882691378,346342272995377458,353706723701669377,21881981824183442,3607078230245664,18072707306915326,115274417488777873,3796778974592832,371554008905025022,15631656766919572,145479094360201826,347782404808069680,349912700687817362,349987462008256562,7254994737388273,115272173432881296,136914126264801888,353493405640816323,145478666260297778,7229730157903682,14293336469686081,150307521214659,146079954856564990,146079850726639390,116623099396059934,144426666274801150,146079956045491390,14429383593248542,678350408381872322,21790413216350209,116848519367050750,146079989169981694,678333189396805728,679323378018467329,678350410085873975,679323376556883841,353725099200757655,378767900589889344,117074347072047166,364493142064908096,14590621337665344,347782405145158897,364317522875334192,346456042243840753,346357977028411536,15631661042449968,158567958143064578,14315877642981888,378892358770844272,14317051949572656,14579663082374992,14590621351692096,346342321915983458,350036775565447681,678144192757088446,346530787375409665,158555813435688816,681976289384824320,14290042389184801,191421355783792,681789993030992062,14315494417811349,21643648725312112,14315483505014833,678143784860057200,14505300781352853,681751119972492336,360932764040498689,14318605276568500,357087867418884112,378730340262379056,678108578340063888,14590621380429719,349876310261027664,3644532500486206,14277522469404862,350062199353737328,361898654963318974,116256094475092,18035917860695230,14315478109945440,115571452075868464,678334002942104400,14277911131110913,347470863356934160,346531178709633266,3644911649475120,14579777218756798,172983604916275057,349875124034881347,679310075664622514,136913750982346767,1200766940890947,353493405639046704,353493405978794548,364301867719512624,364339705303660466,378769849330452288,14590621402122482,346342542407235121,1651631169521473,115571060737233841,378842655135287954,678218933598000048,349915058616711169,350065347754899504,1200754910380222,23443726429128190,678272279186011390,678182133468542991,14654776749375361,172983225769908286,136929581200852820,136929581189554000,158568072296988867,14293173380308820,136929581200981827,14579646763622224,148750477886974,115274407552948032,172995888336297808,7229746483107648,115571081246920894,23443727873202238,144426666274838590,146079956300295358,14579673088870174,172985753255233728,145929666549860355,21790574592226558,116848682441590270,145929666549871870,14277518235942721,115284722031673168,678122054938091344,679325724849716751,678346495939492151,23443620430705167,115571073096732862,145478667603494398,148888411916350,678182139905015998,679626304943341441,678107755172837377,678346495954532641,145929536451166101,14579777218609342,14277528581928190,172995749737048912,679323376318242644,678350409743482389,14278286561753399,158568096756418388,158568096774315856,678350408551907156,679323378020236815,115284746479436087,679325724661432128,8417761234533906,14280045878919358,172995912815173456,115287893817311043,136926409389686592,678107753537881923,679626304943341441,678333189072107809,679323377678728722,1521665111734583,14290156501327682,172999060150173504,136913746666788675,14446562834921488,679321028048173250,14440299410995201,148888411768606,14277518235970368,678346494763013952,115272825901334415,158557782291793748,678350408537622356,148733853679119,1200776947386142,117073951741800958,23443727873043646,678197183378429762,679310069419653121,1203866548846098,116848649656813342,146079826265311486,1200915560782078,1426316764448254,145478798572770814,116623084698814658,75160885413698,145929699844413502,148854607775230,117074116005405793,117074082201589822,1801910468690110,148740459321598,172984791467704130,1801924910973140,8431069563507554,115571187245336638,1802040503650366,15949456599564098,14293352759429374,115571066149582960,172995749737076545,15642615378622656,14578276596832510,116623083274592066,1802040758307070,678344292902808384,678107753454682007,14446561630834197,136929581200981824,678121060505444176,678124975842441217,679323378018467733,116848649147074561,14290180977530689,678181365130217296,679325725952096257,1802040503502741,1200915560597758,14277656836953598,7215446716102656,1802040503686654,14429340957689665,678256689261959422,148726016724887,148724148291358,172995749722867774]
def tc_e_2_1_1 : List ℕ := [115274586949097283,136913860803898176,678118712249696067,23068037003673906,115272850528862398,158557961687942996,14429340960546640,679321028028727561,678350409746135351,22856511423266305,144426666274679998,14578276609179456,136913732548116670,678107755172837664,115272060827645975,172995863877771088,678350409746135232,678123408628168705,679626303566690593,678350408624289793,679325726286528021,678118712233643919,148724148162063,679621607104029697,678107755171069461,678333187698114455,678182140175728146,15631656754526223,116623099396012226,172983225598101698,115272059279394627,172983339750408016,136916094922407744,172984791456230224,679321028029833027,678124975500049935,14277518412724535,679621607121033024,115272059705802645,172995888353992528,116623083274592084,23443728127849726,115287893819818174,1203866885929059,116848649656813342,146079850726520062,678107754831329376,679627870458920466,115273608825481746,116623083254907088,115273740728993854,679321028302977232,679323378020235287,172995912798142775,679325724661459796,115273739285113362,23067872246513472,23067873419675710,678269172630306625,678124975502702903,678350409746136983,678118713781895063,14668083289405746,23443612280488130,1200766926746878,136913860801070590,678350408387180547,679323376556881921,14446562834921495,679321029405358274,148732135520271,1651751262683326,21790543421205694,116848649147205118,1801934929725694,679621607188088834,22842602930112405,23443760742876670,116623107716272318,23443727873202430,158555434018553666,14293336451991380,136929581200981827,678256509895925584,115272061169155599,172995912800132944,679321028041260867,678350409746135351,679627869352115713,240292046813487,172985573874255358,115273624982538051,172995912811560788,172985573874281283,678334141526906691,679325724849715489,117073951741780993,21790576291039294,116848541959669534,23443727873165374,14277667195286782,15642615364084240,14440303857259156,346342158798082704,375310851988179504,361911962925845424,148856306923156,371855482129470000,682053001092076272,3645323538776082,14315869489692862,346418985250349584,14578276640906114,350024251483312372,349951055617313616,10858815676237632,187878361208688,349911519538398718,379068465126592752,158594984225097502,375285524981631184,681751115911973474,149152097166359,3946796847715152]
def TR_item_e_2_1 : List ℕ := [tc_e_2_1_0,tc_e_2_1_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_1_chk : chkJobsTN 29196315 10780674 ones_lit_2_1 18415641 RL_lit_2_1 false EJ_2_1 (decR (unp9 TR_item_e_2_1)) = true := by decide +kernel
theorem item_e_2_1 : EJ_2_1.all (sJ 29196315 10780674 ones_lit_2_1 18415641 RL_lit_2_1) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_1_chk

def tc_e_2_2_0 : List ℕ := [3688509463243584,375310871140958782,1426184905619089,350213287788085822,1426580276900638,43171832025598513,357101172770757120,357313406176221747,21491528163678768,136951722929572049,349876448874395427,346279509933716254,59137355386123778,678108165429385777,349950673074272274,364340504368449310,360707301430200094,346279510148258353,18072703357033250,136913885262729410,136953263986200768,350024390096647779,371666052962205506,364304240411604626,678333987033205634,18073518812873010,346454860290061873,375274456681678992,23068296226160448,18072337922118291,21679285816619806,14668081927796739,364339721906606594,1200750537010178,357125829981762334,346492831901990449,1200767014789875,25440023878341121,21491528228260034,136954454513481425,346883016189998600,364565147955190320,136913860801548528,360707301513819747,364340504623274544,357126198085882754,3719681581722481,187878304396801,678143915909932798,357126596532910095,375274831582791166,21491446641453888,43171836128589425,375274831581467232,369188478004262786,21529361711655744,224272465187345,368072305951592642,681977333065540894,681751115897812997,449706879370850,375274831581020734,349987846670235697,57560897251229282,353632888004816081,449303479571089,43133134040584753,357203706270128640,8493688511447186,681751646137811184,681750732755395589,349912701918001157,151875737049745,14579785882101502,449303479608240,357426915011159806,681826791310299793,43133134041042535,364416415523274336,123235821402002065,349988619828644400,346531570553000499,15711502252036946,354764600169781104,681864615858304611,43133134038388327,21491793500857440,353485578019558001,678145753898832387,354764600175015941,123235825013932272,123235821402481538,360699473851872913,43133133998135856,364390254092132160,681750725021471377,371817798112493573,3719693767044144,14432476023383806,360699473853651458,21682407251957616,43133493015608977,346418094880332288,681826652527514257,360920627686361093,14580429856510612,681829029043011120,43135062524881925,678145753898827872,349911526340081669,225830041141442,346342534209700414,21491801654598192,449694436446833,681826260938646814,14579663069998085,136913779328864500,347546790606053192,223894801479505,357201765642392112,364339701826177680,357200982928410864,14578129892399665,346455255368468254,378843828081186624,57600414250481712,678110888563204721,357201753282636591,65524666806932017,349949139349948560,378843812111651568,364376930887618800,43171058596460593,14616048921919296,364316740074657652,3720068757080259,14432471946376705,3909112830743426,678145481000838430,357126588803856399,375274831581095710,57567293636400960,357352023797544977,349911518434128670,681826272999690434,14616065255326471,122860101532373236,357101172770789184,21529361925292080,678146924170105344,347546794710279173,7477306017117744,678146924127338352,14591412295061090,223894801470288,350137091291337264,21867251948273952,346269329892297264,349987849637681712,8493688513216656,681751646137811184,681750732755414322,21680459787810831,10860764585098800,349876714039935216,357351272379778558,21491414353465538,378881400470104913,115273624967654260,678337884245808977,357354396532096610,350139720742654609,349911546721836864,681865007404432945,353746387459178498,346532748258714768,681865146017759376,346379723449546767,346380116013103152,346380123020260126,21491423012786736,678144172246553105,678346499041414754,57598869157753442,1200770876625416,678112515074801472,223934210714210,1200816187122430,57563379849241150,43146522417365192,21491552631969608,57574338471668544,347546792037464072,346492827911831184,347546790636503376,349911534665521011,224264183638897,7477302195081410,681750724766667265,346304965743683335,368148979735101264,3722812525264753,115310826641899011,58310779212426528,57561272321324545,58160608156394504,346419248421676034,346380131129283458,7327013890701361,25487400684432240,371553601048837920,14579663070884638,679386003169762178,371554389287516165,349911917718981264,357352837939611888,14591412313643568,360883055099216446,371628366790781760,21529371226945584,678336322976478833,349989406700912933,223880959332915,349876359184730256,371628489164788272,349962421729186032,346872836818782865,357128158041557328,58310771017531488,375274831581499586,678106252997351232,21492181316451951,57560901129464648,43133215540303688,15035195588622536,678712043924601024,678108536227511045,607404423888498,449442941904670,14429422578106942,679396172946436894,123837004015534373,1200775418413630,21865556605206814,115278353956630270,57567187637922624,43139371597931528,678713608152050504,1200776522582791,58160608156386814,43133224109875774,21497708691532616,43146522415742801,679396172866854728,678258077009983490,58160470647850757,449443196634622,14427815873716990,123235960864860670,449368708940350,123235887736121086,57561659833909534,14591453024821064,22842454129071938,58160609260611358,58160495363236414,58310759038806526,7216227925697278,57567187637895454,21493900905338696,136914521522826048,14591453024821064,1292316975885122,57561798447342142,58160469558933713,678262820863732222,21865696322735730,115273625136622366,58160470750673091,223934465536798,57561007119980354,115273608827267912,1426186304833728,43134651012096574,136913779278987072,57567203945376584,678106228536142664,679389910717742703,22091007334791170,21497708688703774,59137359167895648,678258866307787586,1200889315787055,678107770013491966,679398521062276706,1200775597111301,21491528166484800,43134667080586080,21497708688850760,678331687255944000,449441837678607,123235821402154750,14429423002780222,449443196790526,22241305909621534,449443196661502,223870085066302,22241304550638142,678713607982300992,7216227758389263,21493770440419102,678713608253749443,223868980897543,14578097554547998,136913885262397250,14427840333957329,58160609260611358,223870339916350,58310824693295902,136920147324622656,115285480329092936,43133134011014993,21491422165260104,678713608664266848,679398521732906599,122860097839872773,1200816187049470,58310759293610782,678712042466721603,678712042483365906,679396172788906002,679396172777404418,58310824693147399,223868981044510,678713607982181185,223934635377415,57935043286263070,224008018993918,223934465507614,115272183112336894,679389910812453696,58310758802405394,678194680168278814,1289968532601602,678256648491515714,679396173471037445,678713607984789509,678121061020121861,678713607984789522,58310758788249602]
def tc_e_2_2_1 : List ℕ := [678181373284811038,14430123548228370,123235887736121086,123235960864860670,449368708940350,57561659833909534,14591453024821064,679389910884108290,678258077024139570,678258059261294597,678336320185547058,678336318732811887,22241279839057935,22241304550638142,115285504790347584,43133133995956049,43135588270430019,115272173431701315,115272067433130833,678108536295680849,678337885694048546,21491423012791591,21491446626413376,7302412482748227,21491422167932737,43135498579433297,115272173431581507,8497602262775825,1200775418570014,678269955373820736,22091015479700071,678346494748813822,678722218487728914,678110884489379439,678712043924601602,678108536227511045,607404423888498,58160535027804670,223868980889086,21491463781491454,7821299619274560,223934465536798,43135588274853698,115272173431701320,115272067433130833,115273631172187985,115285504782412608,136913860808202048,678118713508509713,678108536224856837,679389910717742706,678110885180356613,1200775597112066,678331687255944000,43135433769811983,7226403692101448,678181373285771038,1200758688940034,7289962161832222,123235886801757982,58160469543026974,123836980233830686,136915320741120194,57561798447277073,678256624037320529,678181373284811058,15717760112278279,21504859509189406,678258075748543299,21491538099259698,346872836177810033,367913369685054096,1201150196568817,353483225710461214,14616045000198288,15720108385227507,357352813432461168,354086731940645424,350024259637034641,361974582173251632,360699473850974352,124062413334631059,43135588311096002,22241675590792995,57563290156847664,115310010972787217,681826289270445888,346342166951804930,18072328368739009,4994]
def TR_item_e_2_2 : List ℕ := [tc_e_2_2_0,tc_e_2_2_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_2_chk : chkJobsTN 951229 295076 ones_lit_2_2 656153 RL_lit_2_2 false EJ_2_2 (decR (unp9 TR_item_e_2_2)) = true := by decide +kernel
theorem item_e_2_2 : EJ_2_2.all (sJ 951229 295076 ones_lit_2_2 656153 RL_lit_2_2) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_2_chk

def tc_e_2_3_0 : List ℕ := [3688468694562624,375310871140958782,1050461166565009,350213287788085822,1050856537846078,43171832021174833,357097258981808640,357313365407586867,21491487395043888,100882243980380364,349876408105760547,346275596144767294,58761631647069698,678108165429385777,349950673069848589,364340504368448830,360703387641251134,346275596359309873,18072703357033250,100844365544902850,100883785037009088,350024349328012899,371666012193524546,364304199642969746,678333987028781954,18073518812873005,346454860290061873,375274456681678992,22692572487060288,18072337497445011,21679285391946046,14664168134424579,364339721906606594,825026797956098,357125829981761854,346492831901990449,825043275735795,25440023878341121,21491487459625154,100884975564289740,346879102401050120,364565147955190320,100844341083721968,360703387724871267,364340504623274544,357126197661209474,3719681581676401,187878304396801,678143875141251838,357126596528486410,375274831582790686,21491446637030208,43171836128589420,375274831581467232,368812754265208706,21529361711655744,224272465187340,368068392162644162,681977333065494814,681751115897812997,449706879370370,375274831581020734,349987846245562417,57560897251229282,353632847236181196,449303479571089,43133134040584753,357203706270128640,8117964772393106,681751605369176304,681750732755395589,349912701493327877,151875737049745,14579745113420542,449303479608240,357426874242478846,681826750541664913,43133134041042055,364416415523274336,87166342452810385,349988619828644400,346531570553000499,15335778512982866,354388876430727024,681864615858304611,43133134038387847,21491793500857440,353485578019557996,678145753898832387,354388876435961861,87166346064740592,87166342453289858,360699473851872913,43133133998135856,364386340298760000,681750725021471377,371817798112493573,3719693767044144,14432476023337726,360699473853651458,21682407251957616,43133493015608977,346418094880332288,681826652527514257,360920627686361093,14580429856510612,681829029043011120,43135062524881925,678145753898827872,349911526340081669,225830041141442,346342534209700414,21491801654598192,449694436446828,681826260938600734,14579663069998085,100844300379672820,347171066862575432,223894376806225,357201765642392112,364339701826177680,357200982928410864,14578129892399665,346455255368467774,378843828081186624,57600414250481712,678110888563204716,357201753282636106,65524666806932017,349949139349948560,378843812111651568,364376930887618800,43171058171787313,14616048917449536,364312785517074292,3720068757080259,14432471946376705,3909112830743426,678145440232157470,357126588799432714,375274831581095230,57567252867766080,357352023372871692,349911518434128190,681826272999690434,14616065255326471,86790622583181556,357097258981840704,21529361925292080,678146924170105344,347171070971225093,7477306017117744,678146924127292272,14587498506112130,223894376797008,350137050522702384,21867211179639072,346269329887873584,349987849637681712,8117964774162576,681751605369176304,681750732755414317,21680459363137546,10860764585098800,349876714039935216,357351272379778078,21491414353465538,378881400465681228,79204146018416500,678337884245808972,357354396107422850,350139720742654609,349911546721836864,681865007404432945,353746346690543618,346532748258714768,681865105249124496,346379723449546762,346380115588429872,346380123020259646,21491423012786736,678144172246553100,678342585252465794,57598869157752962,825047137571336,678112515070331712,223934210713730,825092448068350,57563339080606270,43142567859781832,21491511863334728,57570383909615424,347171067873736712,346492827911831184,347171066897449296,349911534665521011,224264183638897,7477302195081410,681750724766667265,346304965743683335,368145065946152784,3722812525218673,79241347692707331,58310779212426528,57561272321324545,58160567387759624,346419248421676034,346380131129283458,7327013466028081,25483486895437680,371553601048837920,14579663070884158,679010279430708098,371554388862842885,349911917718981264,357352837939611888,14587498524695088,360883055099216446,371628366786358080,21529370802272304,678336322976478828,349989406700912933,223880959332915,349876359184730256,371628448396153392,349958507940237552,346872836818782865,357128158041557328,58310771017531488,375274831581499586,678106252997351232,21492181316451466,57560901125040968,43133174771668808,15035195584198856,678712043495504064,678108536223087365,607404423888013,449401748596030,14429422578106942,679016535418433854,87391801327288613,825051679359550,21865556605206814,79208875007438590,57567187637922624,43139371597931528,678713608152050504,825052358855431,58160567387751454,43133183341240894,21497708691486536,43142567858113356,679016535338852168,678258076585310210,58160470223177477,449402003325982,14427815873716990,87166440722314270,449368708940350,87166408362210046,57561659833909534,14587539235872584,22466730390017858,58160568067302718,58160494938563134,58310759038759966,7216227925697278,57567187637895454,21493860136703816,100845042569210688,14587539235872584,912679447882562,57561757678707262,58160469554510028,678262820863685662,21865655129427085,79204146187384126,58160470321576131,223934465536318,57560966351345474,79204129878076232,1050462141106368,43134651012096574,100844300325325632,57567203945376584,678106228536142664,679014186978688138,22091007334791170,21497708688703774,58761635428841568,678258866307787586,825124808098090,678107770013491966,679018883529849986,825051858057221,21491487397803840,43134667076162400,21497708688804680,678331687251474240,449401069043722,87166342452916990,14429423002780222,449402003436286,22241305484947774,449402003353342,223869660393022,22241304550638142,678713607982254912,7216227758389258,21493770440418622,678713608249325763,223868980897543,14578097554501918,100844365544524610,14427840333957324,58160568067302718,223869915243070,58310824693249342,100850627606796096,79212046817894216,43133134006591308,21491422165260104,678713608664266848,679018884204903559,86790618890681093,825092447994910,58310759293564222,678712042466675523,678712042478942221,679016535256479757,679016535249401858,58310824693147399,223868980998430,678713607982181185,223934635377415,57935043286216990,223967250359038,223934465507614,79202662969836574,679014187068975936,58310758797981709,678190766379283774,910331004599042,678256607722834754,679016535938611205,678713607984789509,678117147231173381,678713607984789517,58310758788249602]
def tc_e_2_3_1 : List ℕ := [678181373284811038,14430123548228365,87166408362210046,87166440722314270,449368708940350,57561659833909534,14587539235872584,679014187145054210,678258076595042605,678258059261294597,678336319756450093,678336318732811402,22241279839057930,22241304550638142,79212071279102784,43133133995956044,43135547501795139,79202653713828675,79202588483939148,678108536295680844,678337885269375266,21491423012791591,21491446626413376,7298498693799747,21491422167932737,43135498579433292,79202653713754947,8121878523721740,825051679469854,678266000816237376,22091015479699591,678342580959818782,678718304698780429,678110884489378954,678712043495504642,678108536223087365,607404423888013,58160535027758110,223868980888606,21491463781491454,7821299619274560,223934465536318,43135547506218818,79202653713828680,79202588483939148,79204152222996300,79212071275591488,100844341090375488,678114799294887948,678108536220433157,679014186978688141,678110885175932933,825051858057986,678331687251474240,43135433769811978,7222489903106888,678181373285770558,825034949885954,7289921393197342,87166407852565822,58160469543026974,87391777120911646,100845841791928514,57561757678642188,678256583268685644,678181373284811053,15338122584275719,21500904951559486,678258075744073539,21491496905951533,346872836177810028,367913369685054096,825426457514737,353483225710461214,14616045000198288,15340470857224947,357352813432461168,354086731936221744,350024259637034641,361598858434197552,360699473850974352,87617210646385299,43135547542461122,22241675590792995,57563290156847664,79240532023595532,681826289270445888,346342166951804930,18072328368739009,4994]
def TR_item_e_2_3 : List ℕ := [tc_e_2_3_0,tc_e_2_3_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_3_chk : chkJobsTN 30653 9380 ones_lit_2_3 21273 RL_lit_2_3 false EJ_2_3 (decR (unp9 TR_item_e_2_3)) = true := by decide +kernel
theorem item_e_2_3 : EJ_2_3.all (sJ 30653 9380 ones_lit_2_3 21273 RL_lit_2_3) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_3_chk

def TR_item_e_2_4 : List ℕ := [80403910336512480,10895996672217406,678108560804610678,364415238986252183,825630213984768,100852975880111134,825622188144107,36453927006291552,353894973001934113,678110509879788005,77607003497482,11310466836884501,353483258369610240,12701027983242337,357201936830886913,151088648016432,382338826067313694,14504502100571477,22058897358578691,1521666555623425,683633689146275472,346270919864629258,7222496020968965,389554286696349701,346305353133346757,489223704393216,3607113006803286,8735560672444560,10825369130635872,7593932940270435,346271311701836259,43359709932541445,132294348486240,7590414687151249,7450272602044417,47307532622170080,7364576712586848,14428599266672930,18073710637360297,7402540672060298,25248651742209193,173041158257832963,117022307475284,376671438853777,79202964192363024,3682492222915680,8594071585301,158614561364129424,10820884709532692,389554286696349701,132677450228741,353482271810224754,22692751784953536,360733144751898722,382377963110547461,1521671333220960,79202955576407088,346271311276277952,264572264743081,7627192327959600,7629540262037568,10896000668024837,382337854927607809,7364976325263457,825026796209664,7330958848918558,146080419579887713,90995423634433,14578872114217493,11196575707599840,172983225854241793,11238053689515860,367909908383269344,530672608573931525,76722579403777,353481677393062032,382337271849830593,367950171530889217,18260182818411458,382337272019695104,145930130427544032,10820851924490302,11271720457175376,112745659788579,353894190244144469,678108177913872869,77509158773761,11235322089046032,825027643529280,7330526829241345,353894190240609888,21878064181728097,18185045450651232,683594518853320899,18109912845394954,7291502793361249,353482866906227713,18034755783800833,378072181205089,364415237780834832,3682133666270089,353483266650734787,39676451392880977,36071851815567459,353481693257517120,25248643504441347,10820868448523232,414123716298720,7330526850484752,12700253462750211,36145838603220480,533904999643938913,21754404578821150,7439738186760673,346267793070508131,545100436972339541,377721403048990,353522384026739856,7450278706298885,228173897954307,25248655818639601,22018984990212361,284149443723459,378096900941136,3795992060627472,21680042800251075,36110965239447841,530221385398667328,12700644673582081,19914149552951808,40052175131064384,7443256204108899,3607339278251520,36257341053671473,25248666138181923,3682145642001701,346267789041402146,76730647753826,7290222829839505,10820851925202624,14545205334420481,152637937772642,21642869661290736,113499965353155,77134387249297,413296245670178,113500092727440,389590297375417490,7440920098311266,113500006908099,79259750866400307,22692148587924299,346305756738384190,22692747622252080,36453902545110624,21719588079707235,25699557263247363,36482819907696099,22692148537444032,236376812206083,530638982605242000,7476902834532670,75536174481985,75939906069649,21716840360425493,7496479676413920,7366553943165027,11196591969936482,7440127145916384,75948059805793,14880625116513310,21831114927149760,36072267826000899,3606964692568128,22692751997239632,678147690535064064,114282894764949,10820872223253558,417993213542691,530375951528903184,25323808638329859,100846713883291202,386056924768124931,22692152489951237,18109900539574273,22692148578551809,387864720060834819,376938687730272,825026977511473,264180798263904,353481680537225237,75972775786176,7496479722406177,526690340548135011,349912704697876322,14544854638765296,18109900787365057,25398941322774534,417993084873696,25323810717893136,346269460235217504,100844642945447904,530221385483993091,19914540461650945,79202580543422305,353483266904654112,530221772743119552,382337655226285922,3757636925844962,7291389028663586,75943900659555,75939736642608,526727892666876150,7291829113187521,346268172092276833,10820855915799553,192558547206337,14580070589546736,7291397049703008,75940160878176,526803037499621526,7327399831171870,11196966959262528,151945634709794,152450404522036,22466714337810673,7447924326021121,386360634788757505,678107077626101954,11083850573691186,375124163026946016,192558672843842,188644843192848,25323796554651697,533943353929842531,7291021894217758,7290214676554753,11046292329042432,367909558663735394,7365367577198594,14579296023090048,683596124929627008,526878182119155745,7292963416356865,75939736642562,117413882560854,14277516439339057,21717623199643115,114282892998336,346271311701836310,678145387149706757,77607003497482,7289444232101909,382337276012946433,18485620701668449,3983071167484992,3982679915987473,189427557196803,79202996342793553,113899412228928,10820884539216917,7290418603336802,116631039836449,533905398245819422,361109651547784222,21642482571568134,76327041337346,11271724572109921,39751616947074049,382337859088074240,12700644671775747,75935746520067,14505292904113301,18110316370835136,353481677393067072,282583887012866,10971149573681470,19914573118542432,27315898674656449,360698728167613729,226999845282822,413296327950486,382337855054512276,21759101124687456,75940160873569,7327395755836562,3682109036012834,7290418603825203,12700660979257346,75935917237249,7289843935048758,367950171530916865,7330526786820098,353482100455456609,86289409]
set_option maxHeartbeats 0 in
theorem item_e_2_4_chk : chkJobsTN 11906059 10789890 ones_lit_2_4 1116169 RL_lit_2_4 true EJ_2_4 (decR (unp9 TR_item_e_2_4)) = true := by decide +kernel
theorem item_e_2_4 : EJ_2_4.all (sJ 11906059 10789890 ones_lit_2_4 1116169 RL_lit_2_4) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_4_chk

def TR_item_e_2_5 : List ℕ := [87617806121927136,113899413124414,526727505236148147,10858811814823777,87391780309062432,346307338731369502,825027642855984,346267788952043617,825026720060257,39901902291597120,14504518236791809,36445292209474368,39676468082591520,360695573182218768,825027643533408,346271311362097249,678106293830530565,353482075993383946,537586716284043269,36446051608437790,10971141461955072,36078072987138098,360703383529863169,360695580447237121,36220559590799041,7364976368615522,79458070284770,346267781177868862,683631320657573761,346270912633700362,7450272336660577,360695588983607808,678114798274805953,151488095302666,7368115551750385,825027642856128,7594137161662944,607403739589633,3832781672300592,351865703835878544,3645119568227376,79260504703893649,39751583822954496,346680294495045408,12700257453352105,353480942454626112,79202580585882769,7330151629163328,39752965964630017,10820888615199888,36484349157711552,360695584480343521,825634248865321,353520422975342593,19914548614898737,537510389418805345,346271319388422718,530411175670593024,10971141483636193,39714394802519954,7218576034412545,22692148409558017,36220159824621886,79260504620728418,375124537970500800,79260887846781125,368321981819489088,3947072506246656,36110186601458693,530221385653470816,11028288896335969,57618817335267845,3606988749834252,3607347471777938,76522817044370,346681091264806898,36146214861765216,683854781699077632,360732365942731786,3757628811903458,678713614187258885,151467709179655,7327395840121392,10895996757510145,39906166259856578,21491443063996421,683668106239279200,76722493990178,36219817262375569,414123716298336,353481684615365182,76722578924737,360695580405212688,100901405196302209,39751579916412099,678107031933040224,10972307317966853,21865556313709248,79202653778764801,360695988556923360,22692173972461441,375124562894389730,377290187822978,14430123591598227,7594137161662944,375124167056894977,151463634518017,36258123705680017,375535877654398464,151084568945833,7291013741365393,7591018065149953,7401757829289792,357163002779664481,207830814032404,7215478039333008,346268180203987969,353482084147110914,14805089222943745,530561465164445184,353481688690468321,76711195902049,346270928018363473,360695963633485825,18034780330948491,375124537970514528,151463634121993,39751612362344690,76526804583936,114282850517233,36183574140141648,39751962972143618,14805472215651840,79072934957568,36182979063604272,36277309340319842,353484811738202114,910332030899045,188257325760339,22692751870745233,87391776274247998,349873962543821854,7291502857930946,87391776280467264,18109900997886437,152254545606240,36220616940331582,375126539710906373,152751751350149,100901792415633648,10895996674012995,39676467784836098,7291502858373360,7819734054965952,75552436371461,43133086176593042,39826728655266920,87391874966321664,7327008367359457,678712042510824960,678712042467505925,18374073132387077,346273308734183232,360695586604594272,449303479128769,7627587402364585,14502944609501281,7214690863171685,79202971880728033,41634503613186240,346304570970912773,346306922891200705,10825369175319554,14503763995370593,353482850598368787,3607013633260128,377297621581968,530526257331978768,236376812206082,18109900616588212,18034755869223938,375128891953210420,75935746473989,3759194289890353,7591018062947378,10820884878997008,683742884346740737,346271303569352453,58161077126194226,3836687310692926,58161068929124496,825031129153541,3757653235049474,7251468173457460,12738600356004965,3739629567984145,19951713472361665,18109900659916997,346271311238234306,87166945555697669,187862295098976,353482467587260561,3757636965634848,346270920539690161,346304570754175488,825026797721472,530221740130861253,36107838412573154,84562197235296,11121443060788275,75941860893698,18260182300926238,7327395840112128,7591283142230185,76318929621600,353482467457213681,39906190721000545,375539008682903040,360884216962059072,360696371402667914,353485235689980097,449303479128677,7289056850393089,7290418645794914,346271311234713697,7328961313210465,11121431000491009,7290222829396994,7289448270018432,7326613380464737,360809076377281538,7329744113472384,678146915889437280,376123273454893,367912615424163987,678114798274400258,150379016758282,346271327546139653,18185037273944069,7290247290577922,7591018062952128,14578880226370753,683705271182529216,7402540843607045,3907543620068617,7591001925814322,537510397484500994,375123779673883678,360695588984276066]
set_option maxHeartbeats 0 in
theorem item_e_2_5_chk : chkJobsTN 439725 304292 ones_lit_2_5 135433 RL_lit_2_5 true EJ_2_5 (decR (unp9 TR_item_e_2_5)) = true := by decide +kernel
theorem item_e_2_5 : EJ_2_5.all (sJ 439725 304292 ones_lit_2_5 135433 RL_lit_2_5) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_5_chk

def tc_e_3_0_g0_0 : List ℕ := [4073561076501312,23443622299341886,3720851851965694,23443622299268350,353489491850098225,100844276066265750,149119563649539,353489487773230416,349873974348078960,681750726550737457,21681225089381377,3645303959158417,353725101945226270,681751598150177379,349949180076550186,681751124055963985,353745857223605290,681830186832401522,3645327790835735,681901797700007523,79202588956812599,353743926817706592,681751903154724720,678144959185140023,349915458468299063,349915827638993950,80403710227375392,79240536353964146,25290147925578336,364415238198854686,349987845486458930,145102943443138614,145929535665566014,14280045877103424,158557782309672788,678114830735972180,79501742779466794,23443686679894270,825052359022846,22692173971784734,825030915946032,158571162567493440,678340234236377108,349987062471211018,357577066148516400,100844655725062902,678114830720857923,17204373633335,80177906047060222,357577460798747902,349986663861388318,354316080223402032,386131315248958320,349911519113581201,825052359292512,3644915772815089,3644920099603486,681751902855030097,678144951702042925,825422254129162,14279964382647312,825027643307523,364339754696710801,357090303853177586,346275596144839870,393307699605852816,825052358841072,346275596144839870,825422209943088,21679671554874481,385981388806869554,682126843708541760,681751120057418029,679626303574654871,21684368265735178,79205026448733745,346530788220326507,349911917723400530,681751120054422336,353518861619782957,678943742892986979,21650282341742893,357090194505079536,146080269160174706,349911917971145758,825471217189152,357090190802883312,346530400070372542,21878064850586737,349911917723400195,385981388806451518,349912326587378878,357163075866037104,678144172074568512,678342582498245665,678342582509746186,364490382947106826,3644964689859126,354309039256339486,825052358840976,349987062759658033,353489491850629150,350363953116486147,393345582203589650,360922685991473713,349912391817613968,100882227588890208,349951439085926219,385981388518869552,79204938114493630,364491560227801920,681901039657751286,681825894909936673,79501989479703562,678144180270662686,349874035371205933,393647719237470960,678342582498251670,148723981793290,21790411517842462,148724912740414,172983300084007102,172985753263306580,79202653716510548,825030874920768,349912301871367198,393275133756983861,81004472891652145,79202565125215294,357163075868718912,349987054317489265,350363613888875376,346275591940574070,681713241703773749,681755033803023370,349987107525101578,678342580807633728,349913487354349450,682202779455485810,353489491854508042,681755031389878322,364344401806167946,682202771256537406,678145741668661249,364317482108447626,353717274368715408,100844365588231830,349913528207036928,682202779455485810,681755029691185162,825030916826122,3720851851936798,825027642852382,353489491854512689,3644924346837654,79205316203742238,79202653756687872,678148876988619360,825430788311050,678148082085594142,364376971699578157,346530812935893310,23443687359190032,357501921400259614,3644924346837649,79205316118807582,79211264092328544,678148876988619264,1802312509851658,682201992832156702,678144959185140023,681751533769703735,3644956537906186,100882227758728222,349949180076129899,353725101945226270,357163075866037059,357201367125005042,825118268134512,23444040307373713,530409986113393201,79501667527545886,79218414868158526,357163075866037059,825471216318577,353489491850089009,3644924346837750,79202968270296094,678117146845026932,354309039260319754,79245228696851088,357276898072562496,357178731039525696,357201342663824113,353489487740030064,357204876330825362,678114798282750001,825471217200010,357502316055777841,353744684009722416,682126843793476465,100844341127922730,100844365544552256,145102946631317088,1050489624089329,678148127099647536,678124974168992650,357163075910626186,349949286117472369,357201781787478578,350024349285218160,678144723383555088,825422294836525,354992382696241201,353489491850098322,100882227674258065,385981392673732419,825027642852382,386361030241420318,385982962188171312,364392626812020049,354318432773604670,678117150751117923,682126449185194285,79202653714169866,25361756039434752,678114798540212785,79202976169485322,678342580833646176,364415636808677386,349911917980863025,357463654857635957,357238220614212149,346531570977670174,382345071843391541,353725102456165393,1802312128959025,350288461456147486,349951634390836515,357126608576940912,825438576282432,22692543992732306,678117150667114129,22692584590599181,79241327265895061,357200995075435200,79244441991808030,79240572790999872,79202968270576224,354992382696241152,349912464945910422,349876408062937970,357125414903917104,364715817190562449,79245236851044670,349951552811113056,357201505484057233,385943514322172016,364376971655875442,145103354355354432,100883010855827185,678342585334289091,79202967930870061,678114802563614324,79245236851467565,825438606727776,22692149256264721,364376971704006289,386034314181530160,100883790692628530,79211190665903712,353725102456164980,3720839429343792,79205316118807582,79240532107299659,346275596569876992,681901178016305714,1050897306029962,100844365591761458,353489487774165507,681901104633214563,825462977651722,350287242853086864,678144585024996382,825055377122314,825027643298832,825471217193713,825030831887089,393173065223211840,825422294831856,350363569234365169,79202976422982910,145103338091653728,678350408412418704,79240581073354762,364340119016839680,79242101624425009,678148086033386304,145103378774409226,678333187739275825,825422209016842,393196067313338928,14317031362153104,364415681647134531,364301826910838592,173021226339955966,364376971700458083,357205280913977662,3799119181805424,364415401273578526,349987845231654962,145102944543773814,393271220234341105,530260873983516528,825191821726750,145929535920342334,364467771559507776,79202963992398962,357178731021830976,385981396672597105,100882268447307313,100882236166820544,100846713817921344,825031340628579,79202653757572754,1050465497808576,100883790692633233,349915460593121088,100844655300380309,393248209971022659,79202653714184305,682202779470498624,681751943538729994,349913519963947018,357200587429410624,364490546021660208,353717270247213936,349912301871822435,678144971234478965,825430407865354,364310437290988081,1050461886284830,678144213057209662,1050897222855562,386361030241861969,100844652803143730,825471132268131,354992382696241201,100882219520531090,22692152487868227]
def tc_e_3_0_g0_1 : List ℕ := [100883788993940113,385981025756018499,393248210014725408,21867235639949041,100882227677778485,825462977647587,22692173971784734,678106293766387729,346503378581471242,357178837020636816,79244442031621150,681751508204385792,360703383564849045,349987890152503154,347788667037184318,14277503017023504,364339713922758155,353706723529584958,346494781362009649,385943514277579637,825438643522416,357277269915063312,678342581057009713,357126588117301258,79202653713828672,825422633685600,678114802483066993,100844647061667850,825422251133763,385982175816705361,22692584632716096,393232554858051217,353489487773272177,678342580832807523,825462937838602,79205026448724529,346503374755877472,22692173972230801,346530005462094385,22692152400251765,100883781127767070,678114798315950595,22692176904241162,100846713860706960,825027643298403,678342580838079121,357205283847291181,681901797699556466,393571028466165037,357087931120908096,681755034225476638,21679704254711818,79202565125116419,349986691469702976,350024251440821810,349876408065523440,21869865385873920,385945797793052304,678114798320383632,682127634667290634,25288164799985965,357087931118567715,349911913721758750,349912696863094275,8594037951120,100883043047375902,825430363619619,3684844528367424,349986688577373214,357090218411530755,350066129419160112,21650281407466032,825031001765475,21684368097165648,79202565125116515,350287270545880896,349957790412277298,349949180078784240,21869873539600992,79205026448733841,353744684010164832,79202653716409686,678148127099647488,364340483907139594,353717270514289685,79202955828985490,349949091487974912,678144962989094449,353489487740025133,349987849339995651,236376812210736,100886141547676702,22692543907783971,3684877140593472,350061808609199134,357165363244276227,350062990234274353,264193069648704,357126197661306910,79240532110073667,347102184209324544,681826680642308978,1050897221084173,825422633239582,825422379320350,364490781804233758,350287270543199040,8594030892146,364339705344787486,347095139393622673,346304973898413938,349949180119016785,25323869533473648,22692552105300629,25362136076452178,353744304056308752,825430367167779,364379234952905758,353745074755170622,825422338750320,386096087034763875,79203000889898642,25290512815896576,357201506587706398,678144959164025712,681751910929122337,25661960043752458,364344410005046787,393271604116001424,825422297952574,681830174728324126,21869494357211146,21683610224358915,100844655300380259,678369614474409795,678144958918834186,3720472245319690,79241315332314142,385981396961486112,79244441744062467,357201370014649152,357165335550694128,357126592741397232,79245236810446656,22692173972249184,22692552400355665,227807235469630,349986663861388318,22692173972277266,350287266639214128,22692173971788433,349913475372811294,22692543821969425,364376971655803198,357201370102629987,346275591943255920,825030872238965,353717274536313886,21878068203781681,357090303895598737,386060080175581200,825030872238961,385982958233876451,21644060113783440,357090581516438544,682126473901625955,3645694415222794,364376971655775262,100844647060369726,349912696394713923,678148884931442544,825422209016842,145102942516824624,825438521774641,349911917723400240,825422208566302,393271216008884542,22692152613372958,349911519114078865,79241310712908341,386132070316644960,825027642856469,79205026448733745,25323869533865472,353717270514289680,825422251133808,393307699611166033,364415261982774386,4024553380490258,350026609224675646,22692152443074578,346530788219880478,678144180441862805,346277944845003658,25326242268051317,100846713860716176,357090214334229795,79202653761112080,678114798315959808,349911921793231882,349913479195326002,79205026448733841,350061836214831936,350287266391013425,100844341083698834,349911929987186979,79205026451060544,386056537546194432,100846713860706865,357501944931609891,825030872238965,357202519732984419,825051438697009,100844663453615134,145102942774282947,364376971703997168,3719690665161022,349986826936383075,349912325654940534,349951552853571221,357165448600978992,79242106244531230,349911519114032640,79244442001520693,353717274537644544,79202653714192944,22692152612943360,364415262914839582,357276099010000752,678342580833646229,100882998082418698,825031254375939,79205026492957008,386361030241866336,346503374466988086,825052358840978,100882998339881713,25248724785593859,353717270514289392,4544497200]
def TR_item_e_3_0_g0 : List ℕ := [tc_e_3_0_g0_0,tc_e_3_0_g0_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_3_0_g0_chk : chkJobsTN 29223963 10789890 ones_lit_3_0 18434073 RL_lit_3_0 false JL_3_0_g0 (decR (unp9 TR_item_e_3_0_g0)) = true := by decide +kernel
theorem item_e_3_0_g0 : JL_3_0_g0.all (sJ 29223963 10789890 ones_lit_3_0 18434073 RL_lit_3_0) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_0_g0_chk

def TR_item_e_3_0_g1 : List ℕ := [14293246761077641,14286128567076683,357171612818526731,678934347387260017,79240572833810314,357201745299675668,347095139390092949,79202653723477873,681751120436974100,350062252187970442,357090593522762016,349986752787976848,349911546736905073,14277518221657969,364416411657848640,79205316203317536,145102947051557396,25326144467882544,14279964383531568,346501058629045067,364414479017974418,678114802482181681,4020639466319905,347778491102295555,79501603317226129,349911682188116259,349986691476670322,349876310220785521,347778488605101072,385982175811392049,364414854296425493,14279964387070512,682126843711095083,79501581789807649,14315469956218512,21790435979294211,349889690501876547,825438576282432,357277680963062974,357096468070734577,385982179687844592,23443988134024086,393196120184393758,681751120012923934,346275591985163146,3721642814785394,357126600465682462,79211353740512118,145103338430498324,678145738059413137,678117150836934538,357280800489880629,349913247704142481,80177971956844085,357577468912760640,350287405927199038,349987849509557278,350287678162307958,364376971655959582,364416432297053042,385982212311602070,386018659025736433,353725102454935582,357202523776629072,681754664800425072,364376971698684215,357240674886013489,360703383564489022,357090385399805808,530410380721228656,349911921833903134,386061237967140914,79202654052162672,678941395129225824,349911917980858669,350364363946822467,357126197661882001,357087931118590608,357096468114952752,681751128123214656,79241310722636077,349987058597472864,350062998387996720,357200649597055294,825031339743798,79218398607856176,357578259736660800,360931166079865392,825117589154544,530334461332560624,825422634124318,681755034225476638,357201753369338890,349876489665194640,346275591984281616,349874035338120048,357276487157273137,678148876818740882,349876489643062583,3644924091532318,361532328224617726,100901796534065809,346277944333629024,386018659025754773,79242105734139934,349912737163348800,678144180356937365,3645707104576525,383847970050147646,353491840127900304,357463654857672240,346275591985165873,678114802397238289,678144212887790602,681827055842396461,349990980456932362,100901804688658992,357238245117851328,1050465584936976,79202959777138417,357276576848316000,22692173972249234,349987890197058098,145103346116720448,1050856878896693,825031004410418,346503374504166430,357463654867113792,385943514321277493,346275596145204240,386057328377168926,364490826524545585,100844341086025536,382345071144925155,681751124304164401,22692747665138989,681826817130435121,349874035372081162,825430319926133,357277269915063312,678114798317775413,678148126760789002,357200958518507530,393571563423994417,350287267568644414,22692543992267806,22692173971812670,21869906582721168,364415238198854686,353489487740024882,386019014349888053,678370389163283093,825422383300618,681827834564909667,22692551977460746,22692543911313699,825055715553598,683630529708455665,349988632097780746,364414858542811968,825030914634046,79205026492076688,357577066148516352,100844647485461046,678342584996329155,350363613931702282,683630517644181792,681751532034736138,346275591984267274,349986687648417650,349986691469703024,350062241544124464,385985075860542002,353706739796777616,25361353318662481,825422169208464,22692748089825891,825422168784528,346304571218662128,346494781362000432,346530812936311346,349951552811094673,3645698526171744,349951552810648606,8594286137952,825422293956145,393345993925218961,3720069094607136,349987857581889790,3720472282939683,357163075865964862,357501166291809792,825422294841027,382572853450265329,25365267107615377,526842570718794339,349876322746003774,22692152612488222,364304110131104784,357090581516438065,385981805536547377,79202653714220592,385985314656585216,79202653757526576,357163075866037056,22692149255803634,382379149521179280,681902188401231505,22692543907774765,825027643307523,350291591977259761,3645739295696160,357501541532692798,22692152867318787,681752726297869968,349951552875675658,349911909857687184,353717270290036368,100844280232432272,825030959855427,22692543958775616,825055375814974,357202560502494769,825030831905526,825117588656786,681751898926336562,172983299024544791,385943514320402040,683591860356221808,79211190666332461,3719690665597440,22692543822429840,357204868092154417,350026697558559552,79240548797314706,22692747836782176,364339713414035474,145103550516712081,678145737633855030,364414858250362762,349964835231892510,678934345946024977,14280286624728394,357201737145948683,349986752787977328,79202580330202993,385981392799701524,357276112861280304,357275793325622302,530409598007137394,357165448648262686,681755029691190384,357126600807539722,393196075477685138,349990976260164240,357126600425895744,681825893989791794,22692543826387978,267316075267102,825430492377406,364376971698707473,346275598188925585,349874035371210293,350265503914578481,21878063959242389,350062981823089298,530263222384952350,100883785120580638,678144188511540291,357126600806666135,50]
set_option maxHeartbeats 0 in
theorem item_e_3_0_g1_chk : chkJobsTN 29223963 10789890 ones_lit_3_0 18434073 RL_lit_3_0 false JL_3_0_g1 (decR (unp9 TR_item_e_3_0_g1)) = true := by decide +kernel
theorem item_e_3_0_g1 : JL_3_0_g1.all (sJ 29223963 10789890 ones_lit_3_0 18434073 RL_lit_3_0) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_0_g1_chk

def tc_e_3_1_g0_0 : List ℕ := [3688468694562624,364566310027592254,364342441299743377,449706583553908,449307387942768,22692543910470192,364489995051915121,100844300315091700,350174573593818915,678108666500937364,357125439619842349,378767496842182942,100844365544423710,357087890395068003,681713266164982416,357087890393312557,681713200938668596,349955466600047621,1050465158493841,43171061355160894,100882252136314560,378843812112093792,43170658125636336,678144172204095072,350174638781163277,86791009590098257,682051707157307956,449706624574765,100844365544880049,378879867214681920,357202544367564434,681754259324196672,678117150667072813,449307430806533,678117150754656817,681901409848550701,357204089549666605,360705731805886513,349912329561962353,681753101497694016,353717270290059266,87392171729147715,353491836016052883,350174638781158129,43133199226159441,100882252136342208,350024349328012899,43133133998683968,350213292077741760,100846604040663358,349951467496011360,100882219479496560,227786596448067,360957821757751870,263418427003728,449302976575779,349987062759682366,360920623566583443,43135433774692276,678108581184960192,346269737831675909,449698554892944,357278859001332286,100844365544552256,100883002196022156,43135433814081123,681751115897812992,346269370519839749,43135829100384816,904068939700032,21491463611659294,21497684227577676,79208875014561600,100844341090375488,678115711327739715,678712043495503882,678108536223087365,607404768935053,825092448068926,58310824523379742,21491446626487104,57560901121529672,79212071275536200,357200978638436160,349911519113581395,79240944973275984,378770627870249760,357315738096236352,79243663393290096,79202984364444480,22692539711895552,21531710197338672,79243663351141164,368145061836503040,357126589129443889,22692539969358387,21493774982605872,79243663099018764,349987845229005312,353489487774995088,678371954846174016,371555651922149386,368145066286315056,350099469574401073,25288951625395248,678144987532200817,904068949358602,87391776696350014,43135498576752190,79204961221244736,79202612955810624,679018883522862924,350213283586032781,100844671777666611,825430617543171,349911938228089150,371856158463717694,346503374500198033,3647652232951299,346275592240427326,367917283432005408,357090303855458160,371555554756465200,86790619138429635,22692544077648816,3644545917768339,86790619138425886,681753476442935952,22692543907802413,22692173972249136,678114798275718192,378842641547084077,79204936930251312,353717270256826368,350102144206951203,3684844823330355,21644064312344067,21905896788984862,25251097520212800,79202653756641843,678144955089719808,368821364824258570,368145066031502160,21644431356570627,678369606363022366,825621942122506,825092448105214,223934465618974,21491487402172224,21491422172411712,100846624126823232,357315738096208716,364339721524054848,346275596105054064,368145061839157300,3720089022810673,678144963029411134,679016536268618501,678712043495505034,87617210434468999,371630723965453342,58761628459799376,350099494075823763,357202519820108830,350024324866376734,825026722707508,1050527370904606,58160568067228990,100844251815261214,378845022782748492,349989414896793456,100882227633223536,349989012135203520,43133086175925170,43135547509776192,43142567858113347,678108617588837184,357354404270881933,357315738139915828,22692543781828464,825418098952848,678108666500928144,682053280827476269,349912704592134925,449706838357876,346503374457329520,678144172118779198,682051699003576322,357125439619842349,346503378916344094,357127370868017808,1050460956412850,678146520730117438,681754259198066693,681977341314643981,353717274368655365,357279242196405073,350064547341322992,79241335431547824,79243679573669568,100844667411909120,349912712794208072,825055340525376,357426776652904272,79243675293726769,79205026448309952,346530812936320704,58761631392284402,357165734163167283,349955466642064414,357163075909734961,825454994674416,100844365544898483,378811049766156096,349912712833482385,825055340525376,100883023562820147,3721650534217536,357202973409215806,371707021788051312,357238179845568146,349987845911136820,349912301446694206,678117150837840816,100844647233325069,100844647146192480,100882227637647168,100883785037013696,79205026448724672,357427195729016640,364641857964767088,349913109345606193,364566310452266014,364342441299743377,681827047567128436,378767101848698885,678147319797521138,349987862218586122,367919627595724851,357202973409679921,22692544033978224,825027643335216,3835129954056240,58761628459795774,357163100370036049,79202976339350256,349913112319724352,3832471659580274,79202992307578174,360959362557829824,58761628459799376,371743529718717268,678145745828837232,1050856793081861,449698555359550,357165448600951345,361306889788377648,353485578062034577,681752291216988720,375734681610928429,21908237081596561,375127261355115550,681825894910419696,678145342642569221,58762055555924269,681827055756572306,364489599764643845,360703387597114228,79202565125116754,100885366860028800,346879098241021544,349911913721858928,79241339244017520,360703387982347872,8598235181374,58762030925345086,79243687642471249,364340500214598336,825026720058290,357200970866861374,22692543951697779,22692552147325874,681902645941965649,681902983347987466,367917283517359405,375131179346660212,368145066288084722,678144172074568561,364602430360867597,100853668947345745,681753856732550024,364490011405762573,678144962988767089,79212046810310413,825422296601376,364490011359415152,678144585025479409,371515722700908301,825430319926129,678112580289876912,681901417835071498,364565172118635277,349951552810748784,354092994030432574,378769841684531761,825027643298545,825438520023698,100882216006760498,681976562409460424,378769058492332042,682052477899000466,357279242451204106,100882223735818992,100844365544907459,378879932444571456,22692149510607794,378770233559339667,22692152528902994,357165448645170098,22692176949049152,349949114889205296,360699469775439166,349987471335609265,681751507779257662,364493125786208261,378807135972783986,682052869952967313,678117146549520394,25323894038366221,25401387016180273,364339717449730611,825055336101696,100844652123671091,681753073719541352,357126612578483338,100844365588250256,1050465075356352,100844679635891956,378882280717912899,22692560130317234,360703383787321393,21679288369182577,357279238235456830,360931170156733731,360703383529867824,79202565125116659,371705451950393856,678144168264780722,371668662334273546,678106293808864080]
def tc_e_3_1_g0_1 : List ℕ := [357279242451204106,349912717046106864,364490019176085364,371668275025311604,346879098199015248,79243663098134065,100885358789457600,25363321513873923,678114802350000963,3720448707379210,378767126988943678,678147319797521138,25248684060721157,21644149627975540,100846713820474659,378767504996356611,22692148831130544,350213283923116368,678108576982040112,100846991481550853,100883002277454531,263418764990979,449302976575779,349951830505419070,378917786422767934,22692172827852337,228186170971058,357240593348351811,228186170970770,346530030178075198,678144955045040739,357126625012174853,357238179845240640,681751907071216180,357090303895593997,681788345682494014,375348406699210757,449327475385635,678110888604331344,378917416484536325,825446627380032,825031171621200,100883785293132094,25251097520568099,349911543829562398,346503378661986964,100846624299448176,678114798315950595,357200954177569069,346275596315059536,79202992305734686,681826260907505664,825030831025162,357200950364785200,825455120845680,79202565125586480,371703923459389248,682051698963412849,346275591983392045,357125439619846800,346275596403082270,349914270071125824,678143777551704627,22692543906889738,378844595294565936,346503378534239092,357090303852776305,79202976169919518,371555554756465536,22692149255803587,378769091116976884,678144979422638398,79202653716852013,79240540303840032,357315738139049664,349913867386973472,25476531763645248,681791040745422387,22692152616486922,79240540263708480,79242097667471040,678143842356837888,364304199685423405,350024324867726066,678712042509116158,378992939366301706,357097258981786654,22692543994483632,825438517369778,357276877858042174,100881849584959779,21907437845179395,79202992266049392,3945527330835264,349989012389561662,100882227803092850,100846713864246144,825030917743395,349951830216952656,678143805159536448,349876685726595082,678144188594258974,3607037419171117,368174065820959774,681751911135808368,349915040858290477,360960540093287232,346275591950186548,681751911138490228,678342585081250093,21869494602744109,100844341083343680,21905122060302147,349914261953134083,22692149255803826,825031169851728,3947084695269694,346495172065423678,349911946466320944,228194494603824,678114798530522403,825027642851338,357426801368461630,349911938397957411,681901039657751088,353483641775241221,79202964023825040,364341686829741888,368136581780966208,21867211134540720,357201736977411409,346530853704503860,25330156067588928,346277944335828286,346275596145194833,378918569179644958,357204109964084254,678331663204248914,364564768723292461,22692172784569204,350214090803703124,378731901744447220,22692149255803728,349988656685091696,378919767817423730,22692149255803826,825055251167040,825446670202512,227807235920208,346275591950186787,79205026448752177,349988632226592576,364564772629935986,21869498807908083,678114798282749955,25361744032217389,349911913935430947,43172614778959920,349949119095797568,678145745831809584,3645331652275210,21905880566465086,3684844568503299,22692149255799838,79204916755616451,21644064565378560,349913108455125310,3607037416147826,100844647319153955,364602430360516416,25326242311740144,346503374503764528,364304485459998770,25361352893989438,349958597630783806,21878064213152305,228178060600323,43172614809973054,678114798317720160,25476531806481709,825055505971008,227811267638928,360703383529863459,678144172117381970,346503374501953837,449303479589379,21491398381764240,678370389118603875,349876685462105093,346530030178074915,364491560227755890,367917279564819747,378919347997685808,681827047477770048,681825869769719813,21491398382174509,100883002532221548,346503374462568963,3609410153707008,25437671528560227,932512798]
def TR_item_e_3_1_g0 : List ℕ := [tc_e_3_1_g0_0,tc_e_3_1_g0_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_3_1_g0_chk : chkJobsTN 980925 304292 ones_lit_3_1 676633 RL_lit_3_1 false JL_3_1_g0 (decR (unp9 TR_item_e_3_1_g0)) = true := by decide +kernel
theorem item_e_3_1_g0 : JL_3_1_g0.all (sJ 980925 304292 ones_lit_3_1 676633 RL_lit_3_1) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_1_g0_chk

def TR_item_e_3_1_g1 : List ℕ := [21497773918620553,357202544331746124,364490002876492608,346492835772364660,357125806371649872,357426017425968048,349911584598196798,364640284590059806,21491826160900850,58761652921459212,346879102316991123,100850627653194288,357319651885502984,346879102402392382,371631873730300464,371518376908460593,58762047200062272,378729553300734288,3945128010449182,349880321854886787,58762022728264512,357090303895585105,357426021630247966,825430365389088,346492827614117810,22692551943416689,346879098199015058,681825897810127728,58762022772031778,364339705513846078,100882219436928048,681750748977929091,364304109996196994,349883363202591555,378886194517404480,87166941630128881,43174200458147568,368145061833996096,100881849584973361,349880321895584352,678144987539306352,79241322977575693,364490003046408000,100882235706439540,100844679677493032,361602772232882696,354092998275823348,350030611390330801,364340501231160048,22692149015137202,346503378663784083,58762030925317438,79202630610178800,530337600600611712,357172444540699198,681752681413397136,364342844617721861,100901796534056596,678144172205855232,57598841602160645,449698555786860,378844215426086640,354161876676950064,357126222377645716,65524655762772529,43133480827034160,678342580833646176,682051699343288458,22692148831568173,43133488852948803,346271682271302336,530337600811726656,371525050605700126,681751116579064464,349914270110368898,361598858441275444,22692576436895376,349949180119896721,349989439357946736,357127005135656592,21493860130017937,371778737892235788,349911909821827633,79202959946961552,681753476481518400,678144180525908269,349912692327463213,357127763176788528,346947981139408753,357125805359511601,375358957659096094,683632087065884592,346879102401921034,349990194262362674,1051060550441617,79202976000523824,681827047483004736,357201737146811149,361602772232878128,357201745181613939,357127375112238960,1050465243428593,364339721568274174,87166342877483570,825430447683217,364641455200522802,825031171643953,825438516484658,371779846812776496,349911938312584948,346277946460525488,100844663369163508,22692576574512960,360705735914190481,364340504666166000,378811767287024448,350026697602267057,57560990805840529,350063768692708041,678114798282750004,357202524034087213,350024284055328576,3647296782784368,57561272366879427,353743925968360044,825422166199152,357165339079048754,79202959988198211,100882219519632384,368145065947037283,378882562276297584,43133489236896817,678369610693380384,3646110545952778,681976942447818339,79202588954149637,353743998842294880,681752685577052016,350065346403907594,449303226536498,21905093562398258,25288581560652530,350033693499132192,825055292695294,825031001310238,87166346404065598,79242876228487825,3948658404825600,825031171625619,22692576396736370,346503378579715731,350137760831230704,79240532192234353,3945523263584256,79242880424878654,357202544367555072,100882227630495625,378879867257541315,678110884530559728,349990205936035117,21641736124690750,25287014862600195,378767497178414641,43133488896278065,346271682271320576,349915061317957440,378920933844982704,371628778541709193,678114798319489586,681751911179529226,678144180525908269,364341266664929581,825031169856048,678144196663936030,364340492318325037,65374756725902258,364304199642988176,87016052454640562,449731084875313,100844300317290814,681902196304951587,678334011489958189,25326724277386085,264967632913438,378920130498021987,353485573984300323,3609410197068528,678108581184075363,682051699089360002,43135837126705453,346271678156818944,678334100788150846,79259730227675146,678144954877406496,349876318884083722,364640284210844304,678108576982473264,378767493016611850,349876318808888163,79202959691268144,349911542905067328,349987841187577489,364564768508739219,22692148578118996,364565147911387011,21869583933238609,678342580833636912,349987058472251237,825030915052131,371553601218675742,825454995577392,22692540021572638,378920130787828275,378769474117436446,21878063917203794,364339721736737524,375358957883799555,79208940237673396,100883785036995456,379071202751433219,100882248196995122,350174932494469635,371554054726187764,354092994032620082,349987543784424478,349913083950134833,378770641079781936,100844679847334546,681826677668172584,347171067149599501,86790622410634804,57600406094105328,100844647060824585,350064939640804232,530559887589462676,378919351936549918,43172622675228721,25287798802862696,357126600722264830,58311154421931840,350065346403912240,79242126343059504,364340504666166144,349986688578049970,678144963029792499,349911519113604397,22692148586108786,350065334503443267,349913475085259665,100844663368241714,364640312755501347,378920913255814032,412145902129]
set_option maxHeartbeats 0 in
theorem item_e_3_1_g1_chk : chkJobsTN 980925 304292 ones_lit_3_1 676633 RL_lit_3_1 false JL_3_1_g1 (decR (unp9 TR_item_e_3_1_g1)) = true := by decide +kernel
theorem item_e_3_1_g1 : JL_3_1_g1.all (sJ 980925 304292 ones_lit_3_1 676633 RL_lit_3_1) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_1_g1_chk

set_option maxHeartbeats 0 in
theorem item_r0 : J0L.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rf : RF mm TT true RR base.toFinset := by
  have rok_0_0 : rok (393228, 3) = true := by decide +kernel
  have rfe_0_0 : RF mm TT true [(393228, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 393228 3 0 262148 131080 ones_lit_0_0 RL_lit_0_0 bz_lit_0_0
      (fun _ he => by simp at he) rok_0_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_0
  have rok_0_1 : rok (12583296, 3) = true := by decide +kernel
  have rfe_0_1 : RF mm TT true [(12583296, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 12583296 3 0 8388736 4194560 ones_lit_0_1 RL_lit_0_1 bz_lit_0_1
      (fun _ he => by simp at he) rok_0_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_1
  have rok_0_2 : rok (327690, 3) = true := by decide +kernel
  have rfe_0_2 : RF mm TT true [(327690, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 327690 3 0 262146 65544 ones_lit_0_2 RL_lit_0_2 bz_lit_0_2
      (fun _ he => by simp at he) rok_0_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_2
  have rok_0_3 : rok (393600, 3) = true := by decide +kernel
  have rfe_0_3 : RF mm TT true [(393600, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 393600 3 0 262272 131328 ones_lit_0_3 RL_lit_0_3 bz_lit_0_3
      (fun _ he => by simp at he) rok_0_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_3
  have rok_0_4 : rok (10560, 3) = true := by decide +kernel
  have rfe_0_4 : RF mm TT true [(10560, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 10560 3 0 8256 2304 ones_lit_0_4 RL_lit_0_4 bz_lit_0_4
      (fun _ he => by simp at he) rok_0_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_4
  have rok_0_5 : rok (12672, 3) = true := by decide +kernel
  have rfe_0_5 : RF mm TT true [(12672, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 12672 3 0 8320 4352 ones_lit_0_5 RL_lit_0_5 bz_lit_0_5
      (fun _ he => by simp at he) rok_0_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_5
  have rok_0_6 : rok (3244032, 3) = true := by decide +kernel
  have rfe_0_6 : RF mm TT true [(3244032, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 3244032 3 0 2129920 1114112 ones_lit_0_6 RL_lit_0_6 bz_lit_0_6
      (fun _ he => by simp at he) rok_0_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_6
  have rok_0_7 : rok (3075, 3) = true := by decide +kernel
  have rfe_0_7 : RF mm TT true [(3075, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 3075 3 0 1026 2049 ones_lit_0_7 RL_lit_0_7 bz_lit_0_7
      (fun _ he => by simp at he) rok_0_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_7
  have rok_0_8 : rok (5125, 3) = true := by decide +kernel
  have rfe_0_8 : RF mm TT true [(5125, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 5125 3 0 1028 4097 ones_lit_0_8 RL_lit_0_8 bz_lit_0_8
      (fun _ he => by simp at he) rok_0_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_8
  have rok_0_9 : rok (3148800, 3) = true := by decide +kernel
  have rfe_0_9 : RF mm TT true [(3148800, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 3148800 3 0 2098176 1050624 ones_lit_0_9 RL_lit_0_9 bz_lit_0_9
      (fun _ he => by simp at he) rok_0_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_9
  have rok_0_10 : rok (10250, 3) = true := by decide +kernel
  have rfe_0_10 : RF mm TT true [(10250, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 10250 3 0 8194 2056 ones_lit_0_10 RL_lit_0_10 bz_lit_0_10
      (fun _ he => by simp at he) rok_0_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_10
  have rok_0_11 : rok (12300, 3) = true := by decide +kernel
  have rfe_0_11 : RF mm TT true [(12300, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 12300 3 0 8196 4104 ones_lit_0_11 RL_lit_0_11 bz_lit_0_11
      (fun _ he => by simp at he) rok_0_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_11
  have rok_0_12 : rok (98307, 3) = true := by decide +kernel
  have rfe_0_12 : RF mm TT true [(98307, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 98307 3 0 32770 65537 ones_lit_0_12 RL_lit_0_12 bz_lit_0_12
      (fun _ he => by simp at he) rok_0_12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_12
  have rok_0_13 : rok (163845, 3) = true := by decide +kernel
  have rfe_0_13 : RF mm TT true [(163845, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 163845 3 0 32772 131073 ones_lit_0_13 RL_lit_0_13 bz_lit_0_13
      (fun _ he => by simp at he) rok_0_13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_13
  have rok_0_14 : rok (26240025, 4) = true := by decide +kernel
  have rfe_0_14 : RF mm TT true [(26240025, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 26240025 4 0 8397824 17842201 ones_lit_0_14 RL_lit_0_14 bz_lit_0_14
      (fun _ he => by simp at he) rok_0_14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_14
  have rok_0_15 : rok (27033625, 4) = true := by decide +kernel
  have rfe_0_15 : RF mm TT true [(27033625, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 27033625 4 0 8683520 18350105 ones_lit_0_15 RL_lit_0_15 bz_lit_0_15
      (fun _ he => by simp at he) rok_0_15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_15
  have rok_0_16 : rok (26425, 4) = true := by decide +kernel
  have rfe_0_16 : RF mm TT true [(26425, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 26425 4 0 9248 17177 ones_lit_0_16 RL_lit_0_16 bz_lit_0_16
      (fun _ he => by simp at he) rok_0_16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_16
  have rok_0_17 : rok (820025, 4) = true := by decide +kernel
  have rfe_0_17 : RF mm TT true [(820025, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 820025 4 0 294944 525081 ones_lit_0_17 RL_lit_0_17 bz_lit_0_17
      (fun _ he => by simp at he) rok_0_17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_17
  have rf0 : RF mm TT true RL0 base.toFinset := rf_append rfe_0_0 (rf_append rfe_0_1 (rf_append rfe_0_2 (rf_append rfe_0_3 (rf_append rfe_0_4 (rf_append rfe_0_5 (rf_append rfe_0_6 (rf_append rfe_0_7 (rf_append rfe_0_8 (rf_append rfe_0_9 (rf_append rfe_0_10 (rf_append rfe_0_11 (rf_append rfe_0_12 (rf_append rfe_0_13 (rf_append rfe_0_14 (rf_append rfe_0_15 (rf_append rfe_0_16 (rfe_0_17)))))))))))))))))
  have rok_1_0 : rok (28114970, 5) = true := by decide +kernel
  have rfe_1_0 : RF mm TT true [(28114970, 5)] base.toFinset :=
    rf_entry_lit (RL0) [327690] 28114970 5 0 10747906 17367064 ones_lit_1_0 RL_lit_1_0 bz_lit_1_0
      (rf0) rok_1_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_0
  have rok_1_1 : rok (27289626, 5) = true := by decide +kernel
  have rfe_1_1 : RF mm TT true [(27289626, 5)] base.toFinset :=
    rf_entry_lit (RL0) [10250] 27289626 5 0 10493954 16795672 ones_lit_1_1 RL_lit_1_1 bz_lit_1_1
      (rf0) rok_1_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_1
  have rok_1_2 : rok (688821, 5) = true := by decide +kernel
  have rfe_1_2 : RF mm TT true [(688821, 5)] base.toFinset :=
    rf_entry_lit (RL0) [163845] 688821 5 0 32932 655889 ones_lit_1_2 RL_lit_1_2 bz_lit_1_2
      (rf0) rok_1_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_2
  have rok_1_3 : rok (22197, 5) = true := by decide +kernel
  have rfe_1_3 : RF mm TT true [(22197, 5)] base.toFinset :=
    rf_entry_lit (RL0) [5125] 22197 5 0 1188 21009 ones_lit_1_3 RL_lit_1_3 bz_lit_1_3
      (rf0) rok_1_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_3
  have rok_1_4 : rok (11545611, 6) = true := by decide +kernel
  have rfe_1_4 : RF mm TT true [(11545611, 6)] base.toFinset :=
    rf_entry_lit (RL0) [3075, 3148800, 10250] 11545611 6 0 10494978 1050633 ones_lit_1_4 RL_lit_1_4 bz_lit_1_4
      (rf0) rok_1_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_4
  have rok_1_5 : rok (11894795, 6) = true := by decide +kernel
  have rfe_1_5 : RF mm TT true [(11894795, 6)] base.toFinset :=
    rf_entry_lit (RL0) [327690, 3244032, 98307] 11894795 6 0 10780674 1114121 ones_lit_1_5 RL_lit_1_5 bz_lit_1_5
      (rf0) rok_1_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_5
  have rok_1_6 : rok (14694848, 6) = true := by decide +kernel
  have rfe_1_6 : RF mm TT true [(14694848, 6)] base.toFinset :=
    rf_entry_lit (RL0) [12583296, 10560, 12672] 14694848 6 0 10494144 4200704 ones_lit_1_6 RL_lit_1_6 bz_lit_1_6
      (rf0) rok_1_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_6
  have rok_1_7 : rok (13741, 6) = true := by decide +kernel
  have rfe_1_7 : RF mm TT true [(13741, 6)] base.toFinset :=
    rf_entry_lit (RL0) [12672, 5125, 12300] 13741 6 0 9380 4361 ones_lit_1_7 RL_lit_1_7 bz_lit_1_7
      (rf0) rok_1_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_7
  have rok_1_8 : rok (426413, 6) = true := by decide +kernel
  have rfe_1_8 : RF mm TT true [(426413, 6)] base.toFinset :=
    rf_entry_lit (RL0) [393228, 393600, 163845] 426413 6 0 295076 131337 ones_lit_1_8 RL_lit_1_8 bz_lit_1_8
      (rf0) rok_1_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_8
  have rok_1_9 : rok (11906048, 5) = true := by decide +kernel
  have rfe_1_9 : RF mm TT true [(11906048, 5)] base.toFinset :=
    rf_entry_lit (RL0) [3244032, 3148800] 11906048 5 0 10789888 1116160 ones_lit_1_9 RL_lit_1_9 bz_lit_1_9
      (rf0) rok_1_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_9
  have rok_1_10 : rok (439712, 5) = true := by decide +kernel
  have rfe_1_10 : RF mm TT true [(439712, 5)] base.toFinset :=
    rf_entry_lit (RL0) [393600, 12672] 439712 5 0 304288 135424 ones_lit_1_10 RL_lit_1_10 bz_lit_1_10
      (rf0) rok_1_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_10
  have rok_1_11 : rok (371723, 4) = true := by decide +kernel
  have rfe_1_11 : RF mm TT true [(371723, 4)] base.toFinset :=
    rf_entry_lit (RL0) [327690] 371723 4 0 304130 67593 ones_lit_1_11 RL_lit_1_11 bz_lit_1_11
      (rf0) rok_1_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_11
  have rf1 : RF mm TT true RL1 base.toFinset := rf_append rfe_1_0 (rf_append rfe_1_1 (rf_append rfe_1_2 (rf_append rfe_1_3 (rf_append rfe_1_4 (rf_append rfe_1_5 (rf_append rfe_1_6 (rf_append rfe_1_7 (rf_append rfe_1_8 (rf_append rfe_1_9 (rf_append rfe_1_10 (rfe_1_11)))))))))))
  have rok_2_0 : rok (28339227, 7) = true := by decide +kernel
  have rfe_2_0 : RF mm TT true [(28339227, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [27289626, 26240025, 11545611] 28339227 7 0 10494978 17844249 ones_lit_2_0 RL_lit_2_0 bz_lit_2_0
      (rf_append (rf0) rf1) rok_2_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_0
  have rok_2_1 : rok (29196315, 7) = true := by decide +kernel
  have rfe_2_1 : RF mm TT true [(29196315, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [28114970, 11894795, 27033625] 29196315 7 0 10780674 18415641 ones_lit_2_1 RL_lit_2_1 bz_lit_2_1
      (rf_append (rf0) rf1) rok_2_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_1
  have rok_2_2 : rok (951229, 7) = true := by decide +kernel
  have rfe_2_2 : RF mm TT true [(951229, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [688821, 426413, 820025] 951229 7 0 295076 656153 ones_lit_2_2 RL_lit_2_2 bz_lit_2_2
      (rf_append (rf0) rf1) rok_2_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_2
  have rok_2_3 : rok (30653, 7) = true := by decide +kernel
  have rfe_2_3 : RF mm TT true [(30653, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [22197, 13741, 26425] 30653 7 0 9380 21273 ones_lit_2_3 RL_lit_2_3 bz_lit_2_3
      (rf_append (rf0) rf1) rok_2_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_3
  have rok_2_4 : rok (11906059, 7) = true := by decide +kernel
  have rfe_2_4 : RF mm TT true [(11906059, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [327690, 3244032, 3075, 11545611, 11906048, 371723] 11906059 7 0 10789890 1116169 ones_lit_2_4 RL_lit_2_4 bz_lit_2_4
      (rf_append (rf0) rf1) rok_2_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_4
  have rok_2_5 : rok (439725, 7) = true := by decide +kernel
  have rfe_2_5 : RF mm TT true [(439725, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [393228, 5125, 13741, 426413, 439712] 439725 7 0 304292 135433 ones_lit_2_5 RL_lit_2_5 bz_lit_2_5
      (rf_append (rf0) rf1) rok_2_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_5
  have rf2 : RF mm TT true RL2 base.toFinset := rf_append rfe_2_0 (rf_append rfe_2_1 (rf_append rfe_2_2 (rf_append rfe_2_3 (rf_append rfe_2_4 (rfe_2_5)))))
  have chk_e_3_0 : JL_3_0.all (sJ 29223963 10789890 ones_lit_3_0 18434073 RL_lit_3_0) = true := by
    rw [JL_3_0_eq, JL_3_0_lit]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨item_e_3_0_g0, item_e_3_0_g1⟩
  have rok_3_0 : rok (29223963, 8) = true := by decide +kernel
  have rfe_3_0 : RF mm TT true [(29223963, 8)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [11906059, 28339227, 29196315] 29223963 8 0 10789890 18434073 ones_lit_3_0 RL_lit_3_0 bz_lit_3_0
      (rf_append (rf_append (rf0) rf1) rf2) rok_3_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      chk_e_3_0
  have chk_e_3_1 : JL_3_1.all (sJ 980925 304292 ones_lit_3_1 676633 RL_lit_3_1) = true := by
    rw [JL_3_1_eq, JL_3_1_lit]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨item_e_3_1_g0, item_e_3_1_g1⟩
  have rok_3_1 : rok (980925, 8) = true := by decide +kernel
  have rfe_3_1 : RF mm TT true [(980925, 8)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [439725, 951229, 30653] 980925 8 0 304292 676633 ones_lit_3_1 RL_lit_3_1 bz_lit_3_1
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
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790118 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hM, _, hs, hR⟩
  exact PEqualNP.Outside.V_meta_123702__k10.Inf.lowR C.size (by omega) (PEqualNP.Outside.V_meta_123702__k10.Inf.bridge C hM hR)

end PEqualNP.Outside.V_meta_123702__k10

theorem PEqualNP.Outside.V_meta_123702__k10 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790118 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790118 (5 * i.val + j.val)) C →
  10 ≤ C.size) :=
  ⟨PEqualNP.Outside.V_meta_123702__k10.sup_main, fun C h1 h2 h3 => by
    by_contra h
    exact PEqualNP.Outside.V_meta_123702__k10.inf_main ⟨C, h1, h2, by omega, h3⟩⟩
