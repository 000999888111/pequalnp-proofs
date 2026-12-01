import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123619__k10

namespace Sup

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.and, [7, 11]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.and, [4, 16]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.or, [12, 18]⟩], 19⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9670787 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.V_meta_123619__k10.Sup.C0, PEqualNP.Outside.V_meta_123619__k10.Sup.m0, PEqualNP.Outside.V_meta_123619__k10.Sup.r0, by decide, ?_⟩
  intro u v
  rw [PEqualNP.Outside.V_meta_123619__k10.Sup.eval_eq_outM u v]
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

def TAB : ℕ := 9670787
def AF (i : Fin 5) (j : Fin 5) : Bool := Nat.testBit TAB (5 * i.val + j.val)
def mm : ℕ := 2 ^ 25 - 1
def TT : ℕ := TAB
def ones : List ℕ := (List.range 25).filter fun p => TAB.testBit p
def zers : ℕ := mm ^^^ TT
def xs : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]
def base : List ℕ := xs ++ [0, mm]

def RL0 : List (ℕ × ℕ) := [(5243040, 3), (12583296, 3), (5248000, 3), (12595200, 3), (10813440, 3), (12976128, 3), (165, 3), (198, 3), (5125, 3), (6150, 3), (27034400, 4), (27059200, 4), (7347424, 4)]
def RL1 : List (ℕ × ℕ) := [(22708896, 5), (22729728, 5), (721622, 5), (15139264, 6), (14057888, 6), (7347207, 6), (13644813, 6), (14070784, 6), (7340263, 6), (13631917, 6), (7399, 4), (13645216, 4)]
def RL2 : List (ℕ × ℕ) := [(31359904, 7), (31388672, 7), (13645229, 7), (7347431, 7)]
def RL3 : List (ℕ × ℕ) := [(15744495, 8)]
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

def ones_lit_0_0 : List ℕ := [7, 20]
def RL_lit_0_0 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_0 : List ℕ := [160, 5242880, 1048608, 4194432, 0, 5243040]
def EJ_0_0 := exN 5243040 1048704 ones_lit_0_0 4194336 RL_lit_0_0 0
  ((jobs0N ones_lit_0_0 4194336 5243040 RL_lit_0_0 bz_lit_0_0 3).filter
    fun j => !(skipJ 5243040 1048704 ones_lit_0_0 4194336 RL_lit_0_0 j))
def ones_lit_0_1 : List ℕ := [7, 23]
def RL_lit_0_1 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_1 : List ℕ := [384, 12582912, 4194432, 8388864, 0, 12583296]
def EJ_0_1 := exN 12583296 8388736 ones_lit_0_1 4194560 RL_lit_0_1 0
  ((jobs0N ones_lit_0_1 4194560 12583296 RL_lit_0_1 bz_lit_0_1 3).filter
    fun j => !(skipJ 12583296 8388736 ones_lit_0_1 4194560 RL_lit_0_1 j))
def ones_lit_0_2 : List ℕ := [12, 20]
def RL_lit_0_2 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_2 : List ℕ := [5120, 5242880, 1049600, 4198400, 0, 5248000]
def EJ_0_2 := exN 5248000 1052672 ones_lit_0_2 4195328 RL_lit_0_2 0
  ((jobs0N ones_lit_0_2 4195328 5248000 RL_lit_0_2 bz_lit_0_2 3).filter
    fun j => !(skipJ 5248000 1052672 ones_lit_0_2 4195328 RL_lit_0_2 j))
def ones_lit_0_3 : List ℕ := [12, 23]
def RL_lit_0_3 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_3 : List ℕ := [12288, 12582912, 4198400, 8396800, 0, 12595200]
def EJ_0_3 := exN 12595200 8392704 ones_lit_0_3 4202496 RL_lit_0_3 0
  ((jobs0N ones_lit_0_3 4202496 12595200 RL_lit_0_3 bz_lit_0_3 3).filter
    fun j => !(skipJ 12595200 8392704 ones_lit_0_3 4202496 RL_lit_0_3 j))
def ones_lit_0_4 : List ℕ := [16, 23]
def RL_lit_0_4 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_4 : List ℕ := [327680, 10485760, 2162688, 8650752, 0, 10813440]
def EJ_0_4 := exN 10813440 8454144 ones_lit_0_4 2359296 RL_lit_0_4 0
  ((jobs0N ones_lit_0_4 2359296 10813440 RL_lit_0_4 bz_lit_0_4 3).filter
    fun j => !(skipJ 10813440 8454144 ones_lit_0_4 2359296 RL_lit_0_4 j))
def ones_lit_0_5 : List ℕ := [17, 23]
def RL_lit_0_5 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_5 : List ℕ := [393216, 12582912, 4325376, 8650752, 0, 12976128]
def EJ_0_5 := exN 12976128 8519680 ones_lit_0_5 4456448 RL_lit_0_5 0
  ((jobs0N ones_lit_0_5 4456448 12976128 RL_lit_0_5 bz_lit_0_5 3).filter
    fun j => !(skipJ 12976128 8519680 ones_lit_0_5 4456448 RL_lit_0_5 j))
def ones_lit_0_6 : List ℕ := [0, 7]
def RL_lit_0_6 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_6 : List ℕ := [5, 160, 33, 132, 0, 165]
def EJ_0_6 := exN 165 129 ones_lit_0_6 36 RL_lit_0_6 0
  ((jobs0N ones_lit_0_6 36 165 RL_lit_0_6 bz_lit_0_6 3).filter
    fun j => !(skipJ 165 129 ones_lit_0_6 36 RL_lit_0_6 j))
def ones_lit_0_7 : List ℕ := [1, 7]
def RL_lit_0_7 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_7 : List ℕ := [6, 192, 66, 132, 0, 198]
def EJ_0_7 := exN 198 130 ones_lit_0_7 68 RL_lit_0_7 0
  ((jobs0N ones_lit_0_7 68 198 RL_lit_0_7 bz_lit_0_7 3).filter
    fun j => !(skipJ 198 130 ones_lit_0_7 68 RL_lit_0_7 j))
def ones_lit_0_8 : List ℕ := [0, 12]
def RL_lit_0_8 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_8 : List ℕ := [5, 5120, 1025, 4100, 0, 5125]
def EJ_0_8 := exN 5125 4097 ones_lit_0_8 1028 RL_lit_0_8 0
  ((jobs0N ones_lit_0_8 1028 5125 RL_lit_0_8 bz_lit_0_8 3).filter
    fun j => !(skipJ 5125 4097 ones_lit_0_8 1028 RL_lit_0_8 j))
def ones_lit_0_9 : List ℕ := [1, 12]
def RL_lit_0_9 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_9 : List ℕ := [6, 6144, 2050, 4100, 0, 6150]
def EJ_0_9 := exN 6150 4098 ones_lit_0_9 2052 RL_lit_0_9 0
  ((jobs0N ones_lit_0_9 2052 6150 RL_lit_0_9 bz_lit_0_9 3).filter
    fun j => !(skipJ 6150 4098 ones_lit_0_9 2052 RL_lit_0_9 j))
def ones_lit_0_10 : List ℕ := [15, 20, 23]
def RL_lit_0_10 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_10 : List ℕ := [800, 819200, 26214400, 1081376, 8651008, 17302016, 0, 27034400]
def EJ_0_10 := exN 27034400 9469952 ones_lit_0_10 17564448 RL_lit_0_10 0
  ((jobs0N ones_lit_0_10 17564448 27034400 RL_lit_0_10 bz_lit_0_10 4).filter
    fun j => !(skipJ 27034400 9469952 ones_lit_0_10 17564448 RL_lit_0_10 j))
def ones_lit_0_11 : List ℕ := [15, 20, 23]
def RL_lit_0_11 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_11 : List ℕ := [25600, 819200, 26214400, 1082368, 8658944, 17317888, 0, 27059200]
def EJ_0_11 := exN 27059200 9469952 ones_lit_0_11 17589248 RL_lit_0_11 0
  ((jobs0N ones_lit_0_11 17589248 27059200 RL_lit_0_11 bz_lit_0_11 4).filter
    fun j => !(skipJ 27059200 9469952 ones_lit_0_11 17589248 RL_lit_0_11 j))
def ones_lit_0_12 : List ℕ := [7, 12, 20]
def RL_lit_0_12 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_12 : List ℕ := [224, 7168, 7340032, 1049632, 2099264, 4198528, 0, 7347424]
def EJ_0_12 := exN 7347424 1052800 ones_lit_0_12 6294624 RL_lit_0_12 0
  ((jobs0N ones_lit_0_12 6294624 7347424 RL_lit_0_12 bz_lit_0_12 4).filter
    fun j => !(skipJ 7347424 1052800 ones_lit_0_12 6294624 RL_lit_0_12 j))
def ones_lit_1_0 : List ℕ := [7, 15, 17, 20]
def RL_lit_1_0 : List (ℕ × ℕ) := [(5243040, 3)]
def bz_lit_1_0 : List ℕ := [672, 688128, 22020096, 1081376, 4325504, 17302016, 0, 22708896]
def EJ_1_0 := exN 22708896 1212544 ones_lit_1_0 21496352 RL_lit_1_0 0
  ((jobs0N ones_lit_1_0 21496352 22708896 RL_lit_1_0 bz_lit_1_0 5).filter
    fun j => !(skipJ 22708896 1212544 ones_lit_1_0 21496352 RL_lit_1_0 j))
def ones_lit_1_1 : List ℕ := [12, 15, 17, 20]
def RL_lit_1_1 : List (ℕ × ℕ) := [(5248000, 3)]
def bz_lit_1_1 : List ℕ := [21504, 688128, 22020096, 1082368, 4329472, 17317888, 0, 22729728]
def EJ_1_1 := exN 22729728 1216512 ones_lit_1_1 21513216 RL_lit_1_1 0
  ((jobs0N ones_lit_1_1 21513216 22729728 RL_lit_1_1 bz_lit_1_1 5).filter
    fun j => !(skipJ 22729728 1216512 ones_lit_1_1 21513216 RL_lit_1_1 j))
def ones_lit_1_2 : List ℕ := [1, 7, 16, 17]
def RL_lit_1_2 : List (ℕ × ℕ) := [(198, 3)]
def bz_lit_1_2 : List ℕ := [22, 704, 720896, 65602, 131204, 524816, 0, 721622]
def EJ_1_2 := exN 721622 196738 ones_lit_1_2 524884 RL_lit_1_2 0
  ((jobs0N ones_lit_1_2 524884 721622 RL_lit_1_2 bz_lit_1_2 5).filter
    fun j => !(skipJ 721622 196738 ones_lit_1_2 524884 RL_lit_1_2 j))
def ones_lit_1_3 : List ℕ := [7, 16, 17, 23]
def RL_lit_1_3 : List (ℕ × ℕ) := [(12583296, 3), (10813440, 3), (12976128, 3)]
def bz_lit_1_3 : List ℕ := [448, 458752, 14680064, 2162752, 4325504, 8651008, 0, 15139264]
def EJ_1_3 := exN 15139264 8585344 ones_lit_1_3 6553920 RL_lit_1_3 0
  ((jobs0N ones_lit_1_3 6553920 15139264 RL_lit_1_3 bz_lit_1_3 6).filter
    fun j => !(skipJ 15139264 8585344 ones_lit_1_3 6553920 RL_lit_1_3 j))
def ones_lit_1_4 : List ℕ := [7, 15, 17, 20, 23]
def RL_lit_1_4 : List (ℕ × ℕ) := [(5243040, 3), (12583296, 3), (12976128, 3)]
def bz_lit_1_4 : List ℕ := [416, 425984, 13631488, 1081376, 4325504, 8651008, 0, 14057888]
def EJ_1_4 := exN 14057888 9601152 ones_lit_1_4 4456736 RL_lit_1_4 0
  ((jobs0N ones_lit_1_4 4456736 14057888 RL_lit_1_4 bz_lit_1_4 6).filter
    fun j => !(skipJ 14057888 9601152 ones_lit_1_4 4456736 RL_lit_1_4 j))
def ones_lit_1_5 : List ℕ := [0, 1, 12, 20]
def RL_lit_1_5 : List (ℕ × ℕ) := [(5248000, 3), (5125, 3), (6150, 3)]
def bz_lit_1_5 : List ℕ := [7, 7168, 7340032, 1049601, 2099202, 4198404, 0, 7347207]
def EJ_1_5 := exN 7347207 1052675 ones_lit_1_5 6294532 RL_lit_1_5 0
  ((jobs0N ones_lit_1_5 6294532 7347207 RL_lit_1_5 bz_lit_1_5 6).filter
    fun j => !(skipJ 7347207 1052675 ones_lit_1_5 6294532 RL_lit_1_5 j))
def ones_lit_1_6 : List ℕ := [0, 12, 20, 23]
def RL_lit_1_6 : List (ℕ × ℕ) := [(5248000, 3), (12595200, 3), (5125, 3)]
def bz_lit_1_6 : List ℕ := [13, 13312, 13631488, 1049601, 4198404, 8396808, 0, 13644813]
def EJ_1_6 := exN 13644813 9441281 ones_lit_1_6 4203532 RL_lit_1_6 0
  ((jobs0N ones_lit_1_6 4203532 13644813 RL_lit_1_6 bz_lit_1_6 6).filter
    fun j => !(skipJ 13644813 9441281 ones_lit_1_6 4203532 RL_lit_1_6 j))
def ones_lit_1_7 : List ℕ := [12, 15, 17, 20, 23]
def RL_lit_1_7 : List (ℕ × ℕ) := [(5248000, 3), (12595200, 3), (12976128, 3)]
def bz_lit_1_7 : List ℕ := [13312, 425984, 13631488, 1082368, 4329472, 8658944, 0, 14070784]
def EJ_1_7 := exN 14070784 9605120 ones_lit_1_7 4465664 RL_lit_1_7 0
  ((jobs0N ones_lit_1_7 4465664 14070784 RL_lit_1_7 bz_lit_1_7 6).filter
    fun j => !(skipJ 14070784 9605120 ones_lit_1_7 4465664 RL_lit_1_7 j))
def ones_lit_1_8 : List ℕ := [0, 1, 7, 20]
def RL_lit_1_8 : List (ℕ × ℕ) := [(5243040, 3), (165, 3), (198, 3)]
def bz_lit_1_8 : List ℕ := [7, 224, 7340032, 1048609, 2097218, 4194436, 0, 7340263]
def EJ_1_8 := exN 7340263 1048707 ones_lit_1_8 6291556 RL_lit_1_8 0
  ((jobs0N ones_lit_1_8 6291556 7340263 RL_lit_1_8 bz_lit_1_8 6).filter
    fun j => !(skipJ 7340263 1048707 ones_lit_1_8 6291556 RL_lit_1_8 j))
def ones_lit_1_9 : List ℕ := [0, 7, 20, 23]
def RL_lit_1_9 : List (ℕ × ℕ) := [(5243040, 3), (12583296, 3), (165, 3)]
def bz_lit_1_9 : List ℕ := [13, 416, 13631488, 1048609, 4194436, 8388872, 0, 13631917]
def EJ_1_9 := exN 13631917 9437313 ones_lit_1_9 4194604 RL_lit_1_9 0
  ((jobs0N ones_lit_1_9 4194604 13631917 RL_lit_1_9 bz_lit_1_9 6).filter
    fun j => !(skipJ 13631917 9437313 ones_lit_1_9 4194604 RL_lit_1_9 j))
def ones_lit_1_10 : List ℕ := [0, 1, 7, 12]
def RL_lit_1_10 : List (ℕ × ℕ) := [(165, 3)]
def bz_lit_1_10 : List ℕ := [7, 224, 7168, 1057, 2114, 4228, 0, 7399]
def EJ_1_10 := exN 7399 4227 ones_lit_1_10 3172 RL_lit_1_10 0
  ((jobs0N ones_lit_1_10 3172 7399 RL_lit_1_10 bz_lit_1_10 4).filter
    fun j => !(skipJ 7399 4227 ones_lit_1_10 3172 RL_lit_1_10 j))
def ones_lit_1_11 : List ℕ := [7, 12, 20, 23]
def RL_lit_1_11 : List (ℕ × ℕ) := [(5243040, 3)]
def bz_lit_1_11 : List ℕ := [416, 13312, 13631488, 1049632, 4198528, 8397056, 0, 13645216]
def EJ_1_11 := exN 13645216 9441408 ones_lit_1_11 4203808 RL_lit_1_11 0
  ((jobs0N ones_lit_1_11 4203808 13645216 RL_lit_1_11 bz_lit_1_11 4).filter
    fun j => !(skipJ 13645216 9441408 ones_lit_1_11 4203808 RL_lit_1_11 j))
def ones_lit_2_0 : List ℕ := [7, 15, 17, 20, 23]
def RL_lit_2_0 : List (ℕ × ℕ) := [(27034400, 4), (22708896, 5), (14057888, 6)]
def bz_lit_2_0 : List ℕ := [928, 950272, 30408704, 1081376, 4325504, 8651008, 17302016, 0, 31359904]
def EJ_2_0 := exN 31359904 9601152 ones_lit_2_0 21758752 RL_lit_2_0 0
  ((jobs0N ones_lit_2_0 21758752 31359904 RL_lit_2_0 bz_lit_2_0 7).filter
    fun j => !(skipJ 31359904 9601152 ones_lit_2_0 21758752 RL_lit_2_0 j))
def ones_lit_2_1 : List ℕ := [12, 15, 17, 20, 23]
def RL_lit_2_1 : List (ℕ × ℕ) := [(27059200, 4), (22729728, 5), (14070784, 6)]
def bz_lit_2_1 : List ℕ := [29696, 950272, 30408704, 1082368, 4329472, 8658944, 17317888, 0, 31388672]
def EJ_2_1 := exN 31388672 9605120 ones_lit_2_1 21783552 RL_lit_2_1 0
  ((jobs0N ones_lit_2_1 21783552 31388672 RL_lit_2_1 bz_lit_2_1 7).filter
    fun j => !(skipJ 31388672 9605120 ones_lit_2_1 21783552 RL_lit_2_1 j))
def ones_lit_2_2 : List ℕ := [0, 7, 12, 20, 23]
def RL_lit_2_2 : List (ℕ × ℕ) := [(12583296, 3), (165, 3), (13644813, 6), (13631917, 6), (13645216, 4)]
def bz_lit_2_2 : List ℕ := [13, 416, 13312, 13631488, 1049633, 4198532, 8397064, 0, 13645229]
def EJ_2_2 := exN 13645229 9441409 ones_lit_2_2 4203820 RL_lit_2_2 0
  ((jobs0N ones_lit_2_2 4203820 13645229 RL_lit_2_2 bz_lit_2_2 7).filter
    fun j => !(skipJ 13645229 9441409 ones_lit_2_2 4203820 RL_lit_2_2 j))
def ones_lit_2_3 : List ℕ := [0, 1, 7, 12, 20]
def RL_lit_2_3 : List (ℕ × ℕ) := [(7347424, 4), (7347207, 6), (7340263, 6), (7399, 4)]
def bz_lit_2_3 : List ℕ := [7, 224, 7168, 7340032, 1049633, 2099266, 4198532, 0, 7347431]
def EJ_2_3 := exN 7347431 1052803 ones_lit_2_3 6294628 RL_lit_2_3 0
  ((jobs0N ones_lit_2_3 6294628 7347431 RL_lit_2_3 bz_lit_2_3 7).filter
    fun j => !(skipJ 7347431 1052803 ones_lit_2_3 6294628 RL_lit_2_3 j))
def ones_lit_3_0 : List ℕ := [0, 1, 7, 12, 20, 23]
def RL_lit_3_0 : List (ℕ × ℕ) := [(13645229, 7), (7347431, 7)]
def bz_lit_3_0 : List ℕ := [15, 480, 15360, 15728640, 1049633, 2099266, 4198532, 8397064, 0, 15744495]
def EJ_3_0 := exN 15744495 9441411 ones_lit_3_0 6303084 RL_lit_3_0 0
  ((jobs0N ones_lit_3_0 6303084 15744495 RL_lit_3_0 bz_lit_3_0 8).filter
    fun j => !(skipJ 15744495 9441411 ones_lit_3_0 6303084 RL_lit_3_0 j))
def mm_lit : ℕ := 33554431
def zers_lit_r : ℕ := 23883644
def ones_lit_r : List ℕ := [0, 1, 7, 12, 15, 16, 17, 20, 23]
def RR_lit_r : List (ℕ × ℕ) := [(5243040, 3), (12583296, 3), (5248000, 3), (12595200, 3), (10813440, 3), (12976128, 3), (165, 3), (198, 3), (5125, 3), (6150, 3), (27034400, 4), (27059200, 4), (7347424, 4), (22708896, 5), (22729728, 5), (721622, 5), (15139264, 6), (14057888, 6), (7347207, 6), (13644813, 6), (14070784, 6), (7340263, 6), (13631917, 6), (7399, 4), (13645216, 4), (31359904, 7), (31388672, 7), (13645229, 7), (7347431, 7), (15744495, 8)]
def base_lit_r : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416, 0, 33554431]
def J0L : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_r zers_lit_r mm_lit RR_lit_r base_lit_r (10)).filter
    fun j => !(skipJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r j)
def J0L_g0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 1, [31, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_ex0 := exN mm_lit TT ones_lit_r zers_lit_r RR_lit_r 1 J0L_g0
def J0L_g1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 2, [31, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_ex1 := exN mm_lit TT ones_lit_r zers_lit_r RR_lit_r 1 J0L_g1
def J0L_g2 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 3, [31, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 1, [992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g3 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 2, [992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_lit : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (J0L_g0 ++ (J0L_g1 ++ (J0L_g2 ++ J0L_g3)))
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
theorem item_e_0_0 : EJ_0_0.all (sJ 5243040 1048704 ones_lit_0_0 4194336 RL_lit_0_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_1 : EJ_0_1.all (sJ 12583296 8388736 ones_lit_0_1 4194560 RL_lit_0_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_2 : EJ_0_2.all (sJ 5248000 1052672 ones_lit_0_2 4195328 RL_lit_0_2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_3 : EJ_0_3.all (sJ 12595200 8392704 ones_lit_0_3 4202496 RL_lit_0_3) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_4 : EJ_0_4.all (sJ 10813440 8454144 ones_lit_0_4 2359296 RL_lit_0_4) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_5 : EJ_0_5.all (sJ 12976128 8519680 ones_lit_0_5 4456448 RL_lit_0_5) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_6 : EJ_0_6.all (sJ 165 129 ones_lit_0_6 36 RL_lit_0_6) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_7 : EJ_0_7.all (sJ 198 130 ones_lit_0_7 68 RL_lit_0_7) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_8 : EJ_0_8.all (sJ 5125 4097 ones_lit_0_8 1028 RL_lit_0_8) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_9 : EJ_0_9.all (sJ 6150 4098 ones_lit_0_9 2052 RL_lit_0_9) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_10 : EJ_0_10.all (sJ 27034400 9469952 ones_lit_0_10 17564448 RL_lit_0_10) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_11 : EJ_0_11.all (sJ 27059200 9469952 ones_lit_0_11 17589248 RL_lit_0_11) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_12 : EJ_0_12.all (sJ 7347424 1052800 ones_lit_0_12 6294624 RL_lit_0_12) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_0 : EJ_1_0.all (sJ 22708896 1212544 ones_lit_1_0 21496352 RL_lit_1_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_1 : EJ_1_1.all (sJ 22729728 1216512 ones_lit_1_1 21513216 RL_lit_1_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_2 : EJ_1_2.all (sJ 721622 196738 ones_lit_1_2 524884 RL_lit_1_2) = true := by decide +kernel

def TR_item_e_1_3 : List ℕ := [7289831662405824,14690814676135200,7440512409511009,7365767279708257,21717631394924739,360770725237515361,14579658822362305,10822433662854336,21754429166532193,14578101460961425,21830340322206817,44559286456043715,353707135252127326,14579663071302435,353631982308088514,18110840245129731,3758823333817680,353557237218527329,14428965802189921,353556841593784514,367985411938865664,7289996560425214,678107382714510433,353593627344038983,349875902890303298,346380913802580816,10822808836693824,14504893392278305,76327123603970,18110679212565601,10823583508674241,367984625189152034,25325370034145520,14654037119837281,7291397094833667,368022976158606481,678563318657304673,346530016847757895,678107782162179361,14653625483152151,349873954045830241,350136952555028304,11086618535313459,678563322861141504,346724112670636615,25249438706941488,122485967472347427,681976208357144085,681790661640023623,7440137768909383,122492266053926499,346454910146258022,57565638431557875,21682028231456262,371573194477741057,350137347880702537,357088673954861571,43882967419186512,371520394825849488,7326637460333664,114290876851345,346724112451295998,10934351810168691,679472887242456576,678106995242150609,21717624573574865,346724112670636321,129699847252440624,43882991768143698,346417299768955536,14579283755409218,349911567781190398,10933585353064275,349911527879522354,21754796126487649,3720843231515136,57598461470215870,346343325035871750,14503719341864451,346731157101487297,7289048777656467,14615703049291873,353632753087470334,357125431822202882,349875527716012129,346419268849350241,681940567910467778,7252267315701527,353632357547615329,7290626736158305,14434249167101761,14503723419161425,357201357912253537,10822476466815074,678181369378719793,7326629305722448,18036325504991377,679773462031190210,681978902614919249,14579663422962256,18186610965793058,129699855148285536,681977122424345110,681865031868697168,14579663422962256,122490773921880770,353744073075179718,129717201992730963,14468132442502774,21830737731900048,14615673961812528,346434654676912323,129699863431174801,353945056927938166,7365750887752755,346418090636262913,8873326042103905,57560893257959618,14579663084199750,57561667820430434,57578162570403666,7254236651770390,122524302387815618,7365767154057330,159305316278225089,678144963072259920,371532918910208071,7289889967449694,679472101824219696,3644911860076240,678258207465377374,7290243213707239,357125594030807806,7678055001669459,346380506072893538,346342941960192243,346418853009279219,357350856495906864,357125431822202929,57562458733265088,122485951205162502,346736640441733746,14429357223561267,353633144214606337,18075061459335409,357164564109778752,151088732946626,14429373574367377,122487895996867778,151875526049398,347863807667414210,14468113564416097,7366142351573137,7290222957246049,360808313962682883,75935871678241,7365751099213922,25250217604135010,346417308089469169,353707909943878465,44559677793356016,10972715216200994,353556054842752610,173021984510460096,357350856495906920,57561667906249729,346344107835663474,59513095135789203,349875902702536801,681752298269196385,8579791826298647,346454868063338594,3869962793856098,14503719171153502,44559278261656318,58987071214368866,59513074854174530,159305300018601795,122488304037083233,678182924197804134,151089077533271,131201172840462626,122487521279293441,7671010032470118,14503727239889089,15793687705558850,7290606224923390,7671010548234338,679477580115720193,619929751763543]
set_option maxHeartbeats 0 in
theorem item_e_1_3_chk : chkJobsTN 15139264 8585344 ones_lit_1_3 6553920 RL_lit_1_3 false EJ_1_3 (decR (unp9 TR_item_e_1_3)) = true := by decide +kernel
theorem item_e_1_3 : EJ_1_3.all (sJ 15139264 8585344 ones_lit_1_3 6553920 RL_lit_1_3) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_3_chk

def TR_item_e_1_4 : List ℕ := [14579663196515616,346530029248235859,14580046294281314,7290626609645761,21645772221477697,18112252883217649,346496517003027698,353632765278196417,346494805148132547,115274010065614851,353708718345146885,115310007107813712,21794341705334597,14582125158580032,115276087222290626,264201181263365,678258101382029278,263426577187311,25436539259795041,346655229907286113,353633535932373556,353648599389094225,14616059184741940,349911546846511298,346533528824100912,21718401922152958,349986663014695202,371555945204184624,115460893785600,151345606981271089,371532918912491350,14616452644950576,159305300055705698,151379487379667281,151381459131540677,14579663087886149,37646134301491443,371516808858089762,159305448137499745,21792404978717520,530259512269105248,18147852349346355,350137753379518512,347926428120296642,3644668563416211,21718413942142562,678295648235538625,21869078808674791,14578097554852081,7326655462075585,353708680677996286,7366925109381219,7289831537197153,18110675220645889,7290634593061057,14504126857464001,353706336185080418,7364193566602754,10897961805693169,14693154709957920,263015028550992,21868328450368609,21717639634894896,14657204676501361,264205513387203,25474864623853246,346379723619416208,25288564320723892,346379731773143088,21754412688762147,7440120991236193,7365763117458531,129714070959797953,368098911903762642,375198516816749809,360883442528654209,18035913797240640,353556462529967906,77505253097665,7326633381719234,357314857792658209,353720547875967073,25324958330385216,14691197815455888,349913895248176323,7291393228514448,7289839860802705,7328586241778785,131051022790763665,7291984118916290,7290634594383601,353557245329358435,10823340082401938,346493223068092564,11008722117436417,678146133132974595,353744691316782164,21755335373296176,115274786875490115,7478105101442885,7306432287077184,115276087221396577,21871165696229189,364490027329711395,37270237638159411,7289827584666915,21871165693022305,37270271524870659,350212139298175486,160282206284005106,115272471510627937,526877407518768965,364304477309976387,349950289240433762,75952222486417,21905868166456417,151341933856877665,160056751484588662,115276087263002256,353556067200745061,7289460540417313,346506652088303762,367986186543831555,57564855671989345,7329356683623954,57575031524149441,115073634641010,349966376286299376,678294483497367745,353557225072863951,679471319065540705,349914259376291535,7289831535893328,115289434871576353,10971916150957170,349913874779389513,7326625187266753,350116771780818579,11084030361801313,349913874709167985,368022193360118882,353556829447225488,14667445754413155,36669071503701840,7290218837910864,364527954473900544,115273237705288800,347632111318768133,7289831450060019,25476034810894851,7289823381737616,360770733433281121,76722579814274,367984225741897827,350176132440249218,353706356614054082,7441719753001249,357200575282335747,678182156214723075,21757564148051439,21871165736337603,10823200289021760,364605064312808738,353558394923452706,57562450790556673,7327795372729458,59513099297587444,14503731572892769,11047852040735282,3908318010485905,21718397803706878,37270239095273569,58911934620285027,59287648830797566,7289823384870723,7602127433710078,678270713672338174,381969666450935,131201172754643043,7602127433671682,7293125386811902,37645969452336962,21645666234482497,7365759041498209,76030]
set_option maxHeartbeats 0 in
theorem item_e_1_4_chk : chkJobsTN 14057888 9601152 ones_lit_1_4 4456736 RL_lit_1_4 false EJ_1_4 (decR (unp9 TR_item_e_1_4)) = true := by decide +kernel
theorem item_e_1_4 : EJ_1_4.all (sJ 14057888 9601152 ones_lit_1_4 4456736 RL_lit_1_4) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_4_chk

def TR_item_e_1_5 : List ℕ := [7289839689606240,7216643683418256,10823208523485697,678182531369306258,360958188348979404,678220894654281554,7981764919226412,14502944567499409,22403294435252737,11009105173200387,367986569937546290,7290618369647617,10896779516622337,368060556857886913,7289831537224899,10896779430807553,14504530637703362,21830352382485600,353557604051762978,151640706963018530,25436521852609633,21793562978264258,25475663563278531,14616452602045634,18037112387982217,21755199565444944,18297762656412912,18035921935766115,21755982409933969,353556821293973282,76718462257249,25324974535044193,678106995285948195,21755211967670228,7289831535450816,346494805147713266,7259772949240368,364304114410595425,21867928917765121,353594870787391779,73715515405963921,371705460391692478,14576523799283902,678146153729181886,678334398611079361,364491584817639380,151342313090107582,14576529922716490,7289847886247715,7291419515808913,349874736976134241,349874736763355427,368136484274115217,357352817511158593,151344286460144690,357163785578152042,678144569410271282,357238926338467009,368134906362504483,349874736976134241,10823599900196353,360922588615669392,678182140162059459,360847451903441100,360772290923185490,25362942490322067,115473339348528,21829561726225630,360846628367284274,10896779431683168,14576519639264547,418670923656319491,357090601635790851,346494797036002032,418557827387179203,357133714466762074,14579663112903408,526841413014398978,678219316824960346,18147456894912481,346495192234753729,18073494360097008,18222617864372067,21867150237723650,364302536709547152,21719584215204291,21794337370008864,357089015736429790,7253832747253489,368670296680022256,73114274368115521,7289048862586513,7326621192702050,73715432214242401,11008725982932958,357088636712802816,350063373278099186,14503731530430288,767869952145601,151343100049946162,11010683130789994,7981765128894049,73715515405991715,360732374138898528,350040844277886049,10933956433887073,11009097062793218,7253429136427057,10821634767926881,14617231196267617,21793175548830817,16022254692022561,18110667194763458,265363131580560,14615665936387294,8808358902183986,151341921710327905,18222609795130486,349911538822047934,7214695027186418,11010682875985921,364489994712586752,422765545749332018,678333228637086913,368060558402600948,14654803579029312,10821634784916361,368096940332366161,7215481902523585,349931498954070601,349875684332863825,18111457936853232,14503743673869408,346382084627274241,25249426260894817,350025973828494529,153068314568795282,7289048862135074,349949889919263888,7252259076172946,346427451158155779,113508119517744,11083870688301889,7289835823323648,360855238787053345,7477701640519827,11011062111897698,10896771277956243,368059778090689776,18110683288544403,3758811317323923,349951047705326782,14505300910098674,14542865300160002,10822409372008035,151640551876773986,14428590813043393,7216252438312126,8808363047199840,14430149877086307,14504128573814881,75161319994177,21792784255727713,14510934965746654,93646899514636510,678258165094437706,93630365728193492,8808357967902914,14503735560840193,7215486023266270,7365051362571454,289]
set_option maxHeartbeats 0 in
theorem item_e_1_5_chk : chkJobsTN 7347207 1052675 ones_lit_1_5 6294532 RL_lit_1_5 false EJ_1_5 (decR (unp9 TR_item_e_1_5)) = true := by decide +kernel
theorem item_e_1_5 : EJ_1_5.all (sJ 7347207 1052675 ones_lit_1_5 6294532 RL_lit_1_5) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_5_chk

def TR_item_e_1_6 : List ℕ := [21794325350851776,357125430469441875,14615669885856866,151349520727296098,371517394213822282,3758819427251762,7290622573461650,73715432257594465,364339328104951774,172984000459180273,3758819385433922,346456050353328382,357202544322965470,73715440326396145,18074268912938974,18148239440377513,7403343601738896,10822426375698433,357277289494738174,357314141917347938,172983230100523057,14578101461403958,25361376975175779,7365771187140243,14654897210645090,21867142168922306,7328202975936002,364378553480696641,349989027555276387,14692388346303074,360921895079524034,14504506048249345,7364201765008944,172983625558041699,349875527819747158,346419034342101506,350138213068456131,678377442178257744,422163217874702423,26045499173456066,14579646848363811,21793567096728922,422766724217269539,21830022200360785,15403289204971299,7440911858516162,357200576128562736,14653629475504371,18036329621258019,21794141724802850,25286232354343107,357315805532455203,3834746764748112,349876697690903041,354242500852746337,371598711330986546,14542074387758594,346418078491491841,10821642919888994,371779505191471394,18036321299417329,93631146947638081,21719188629831274,7290622488093793,23443622299247763,7289843808061634,7290997603776145,3834339120423937,7327004462181598,112737592304883,346342933827726433,7289823381276865,14580454066007137,14579654956950625,14580453895695602,7401782334671042,226632927126625,367984612999706401,14580837247362243,15403112118203954,18072320088141022,25362143555572368,21794342561593635,25476442329139248,21867142255257648,353558411397227618,73114869584342305,7327004502804675,25326523742727315,353707913847205056,7254216267448659,367984612999706403,7365359592926305,353594409975318768,3833177170987201,346342933827284065,18261748512700417,115077753110066,357201736974729313,349874349460439041,349986663057618576,357201736975194865,364452821871736659,7290227033676336,346511202291320883,7289839818353762,351753351337995360,357125805393599569,349989418931507712,3833568548103266,76722621825170,346342933827726433,21718006339862113,25362159863054115,360770725237073090,346530017015857441,346381305192069123,7291005884900451,8883503734929458,25362538796335201,160282362728743011,368136476038112353,21905880481976883,151341546679571139,25361768481924214,21869890060741970,25401297622477874,18074684755593265,25401285264928034,349913892802745187,10972307402906307,10858424361942672,7327008369967393,160282181863964304,25436521892860419,368134906572209810,10933569087634945,350100187355391072,7403351969138978,14654020812383233,7289831450078304,11047464298142448,172984783214748770,7327408071605763,14672000036058625,10821638929282802,353593623310073954,346342954211582978,25326144678901442,18112244727711937,353557709794520161,8885850124285488,21756781345140001,21719192621313264,7441686632890659,228174023126306,14580453897451011,368021418756056067,10971942436039731,26001656687868192,7291494640484545,152833289930306,440198739981655873,151343495379735360,7382955421541482,11047073087342594,993303414374691,22617086215331038,11054276566273246,7214695957492990,73940886971182177,678256518391160641,172983992518223828,14503735486706499,276019298]
set_option maxHeartbeats 0 in
theorem item_e_1_6_chk : chkJobsTN 13644813 9441281 ones_lit_1_6 4203532 RL_lit_1_6 false EJ_1_6 (decR (unp9 TR_item_e_1_6)) = true := by decide +kernel
theorem item_e_1_6 : EJ_1_6.all (sJ 13644813 9441281 ones_lit_1_6 4203532 RL_lit_1_6) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_6_chk

def TR_item_e_1_7 : List ℕ := [14579663196515616,346530029248235859,14580046294281314,7290626609645761,21649686014849857,18112252883217649,346500430791976178,353632765278196417,346494805148132547,115274010070038531,353708759113781770,115310007107813712,21794341709758282,14586038951952192,115280001011239106,264201181263370,678258142150664158,263426577187791,25436580028429921,347030954071013473,353633535932373556,353648599389094225,14616059184741940,349911546846511298,346533528824100912,21718401922199038,349986663014695202,371555945204184624,115460893785600,151349520770219569,371532959685595990,14616452644950576,159681023794759778,151379487384090961,151381459131540682,14579663087886154,73715613250683123,371516808858089762,159681171876553825,21792404978717520,530259512269105248,18147852349346355,350137753379518512,347930341909245122,3644668563416211,21718413942142562,678295648235538625,21869078808675276,14578097554852081,7326696230710465,353708680678042846,7366925109381219,7289831537197153,18110675220645889,7290634593061057,14504126857464001,353706336185080418,7364193566602754,10897961805693169,14693154709957920,263015028550992,21868328450368609,21717639634894896,14661159238554481,264205513387203,25474864623853246,346379724048513168,25288564320723892,346379732202240048,21754412688762147,7440120991236193,7365763117458531,129714070959797953,368098911903762642,375198516816749809,360883442528654209,18035913797240640,353556462529967906,77505253097665,7326633381719234,357314857792658209,353720547875967073,25324958330385216,14691197815455888,349913895248176323,7291393228514448,7289839860802705,7328586241778785,131051022790763665,7291984118916290,7290634594383601,353557245329358435,10823340082401938,346493223068092564,11008722117436417,678146133132974595,353744691316782164,21755335373296176,115274786879913795,7478105101488970,7306432287077184,115280001010345057,21875079489601354,364490027329711395,73339716587351091,7289827584666915,21875079481970785,73339791242697219,350212180066856446,160282206284005106,115272471510627937,526877407523192650,364304477309976387,349950289240433762,75952222486417,21905868166456417,151341933856877665,160056751484588662,115280001051950736,353556067200745066,7289460540417313,346506652088303762,367986186543831555,93638289178764385,7329356683623954,93644551241976001,115073634641010,349966417054934256,678294483497367745,353557225072863951,679471319065540705,349914259376291535,7289831535893328,115289434871576353,10971916150957170,349913874779389513,7326625187266753,350116771780818579,11084030786474593,349913874709167985,368022193360118882,353556829447225488,14667445754413155,73114274191947600,7290218837910864,364527954473900544,115273237705288800,347632111318768138,7289831450060019,25476034810894851,7289823381737616,360770733433281121,76722579814274,367984225741897827,350176173208884098,353706356614054082,7441760946309409,357200575282335747,678182156214723075,21757564148051919,21875079525286083,10823200293445440,364605064312808738,353558394923452706,93631929739748353,7327795372729458,95582578246779124,14503731572892769,11047852465408562,3908318010485905,21718397803752958,73339718044465249,94981413569476707,95357127780035806,7289823389340483,7977851172810238,678270713672338654,761607194453975,131201173179316323,7977851172725762,7297039175806462,73715448405952322,21649620792065857,7365759041498209,122110]
set_option maxHeartbeats 0 in
theorem item_e_1_7_chk : chkJobsTN 14070784 9605120 ones_lit_1_7 4465664 RL_lit_1_7 false EJ_1_7 (decR (unp9 TR_item_e_1_7)) = true := by decide +kernel
theorem item_e_1_7 : EJ_1_7.all (sJ 14070784 9605120 ones_lit_1_7 4465664 RL_lit_1_7) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_7_chk

def TR_item_e_1_8 : List ℕ := [7289839689606240,7216643683418256,10823208523485697,678182531369306258,360958187919882439,678220894654281554,7606041180171847,14502944567499409,22023656907250177,11009105173200387,367986569937546290,7290618369647617,10896779516622337,368060556857886913,7289831537224899,10896779430807553,14504530637703362,21830352382485600,353557604051762978,151640706963018530,25436521852609633,21793562978264258,25475663563278531,14616452602045634,18037112383512457,21755199565444944,18297762656412912,18035921935766115,21755982409933969,353556821293973282,76718462257249,25324974535044193,678106995285948195,21755211967669748,7289831535450816,346494805147713266,7255818391657008,364304114410595425,21867928917765121,353594830018756899,37645995688137361,371705460391692478,14576523799283902,678146153729181886,678334398611079361,364491584817638900,151342313090107582,14576529918292805,7289847886247715,7291419515808913,349874736976134241,349874736763355427,368136484274115217,357352817511112513,151344286460144690,357163785578152037,678144569405847602,357238926338467009,368134906362504483,349874736976134241,10823599900196353,360922588615669392,678182140162059459,360847451899017415,360772290923185490,25362942490322067,115473339348528,21829561726225150,360846628367284274,10896779431683168,14576519639264547,382601444707127811,357090601635790851,346494797036002032,382488348437987523,357129759909178709,14579663112903408,526841413014352898,678219316824960341,18147456894912481,346495192234753729,18073494355673328,18222617864372067,21867150237723650,364302536709547152,21719584215203811,21794337370008864,357089015736383230,7253832747253489,368290659152019696,36669071675400001,7289048862586513,7326621192702050,37645953265050721,11008725982886878,357088636712802816,350063373278099186,14503731530430288,392145788418241,151343100049946162,11010683130789989,7606041389839969,37645995688165155,360732374138898528,350040844277886049,10933956433887073,11009097062793218,7253429136427057,10821634767926881,14617231196267617,21793175548830817,16022254692022561,18110667194763458,265363131580560,14615665936386814,8808358902183986,151341921710327905,18222609795130486,349911538822001854,7214695027186418,11010682875985921,364489994712586752,386320343061086258,678333228637086913,368060558402600948,14654803574605632,10821634784916361,368096940332366161,7215481902523585,349931498954070601,349875684332863825,18111457936853232,14503743673869408,346382084202600961,25249426260894817,350025973828494529,153068314568795282,7289048862135074,349949889919263888,7252259076172946,346423537369207299,113508119517744,11083870688255809,7289835823323648,360851324998104865,7477701640519827,11011062111897698,10896771277956243,368059778090689776,18110683288544403,3758811317323923,349951047705326782,14505300910098674,14542865300160002,10822409372008035,151640551876773986,14428590813043393,7216252433888446,8808363047199840,14430149877086307,14504128573814881,75161315570497,21792784255727713,14507021176798174,57577379796809470,678258124321333061,57560886779001332,8808357543229634,14503735560840193,7215486023220190,7365010593936574,289]
set_option maxHeartbeats 0 in
theorem item_e_1_8_chk : chkJobsTN 7340263 1048707 ones_lit_1_8 6291556 RL_lit_1_8 false EJ_1_8 (decR (unp9 TR_item_e_1_8)) = true := by decide +kernel
theorem item_e_1_8 : EJ_1_8.all (sJ 7340263 1048707 ones_lit_1_8 6291556 RL_lit_1_8) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_8_chk

def TR_item_e_1_9 : List ℕ := [21794325350851776,357125430469441875,14615669885856866,151345606938347618,371517394213822277,3758819427251762,7290622573461650,37645953308402785,364339328104905694,172984000459180273,3758819385433922,346456050353328382,357202544322919390,37645961377204465,18074268912892894,18148239440377513,7403343601738896,10822425951025153,357277289494738174,357314101148713058,172983230100523057,14578101461403958,25361376975175779,7365771187140243,14654856442010210,21867142168922306,7328202975936002,364378512712015681,349989027555276387,14692388346303074,360921854310889154,14504506048249345,7364201765008944,172983625558041699,349875527819747158,346419034342101506,350138171875147971,678373528389309264,386093738925510743,25665861645453506,14579646848363811,21793567096728917,386321521529023779,21829981431725905,15027565465917219,7440911858516162,357200575703889456,14653629475504371,18036329621258019,21794141724802850,25286232354343107,357315805532455203,3834746764748112,349876697690903041,353862863324743777,371594756773403186,14542074387758594,346418078491491841,10821642919888994,371779463998163234,18036321299417329,57561667994022721,21719188629831269,7290622488093793,23443622299247763,7289843808061634,7290997603776145,3834339120423937,7327004462135038,112737592304883,346342933827726433,7289823381276865,14580454066007137,14579654956950625,14580453895695602,7401782334671042,226632927126625,367984612999706401,14580837247362243,15027388379149874,18072320088094462,25362143555572368,21794342132496675,25476442329139248,21867142255211568,353558411397227618,36669666896096545,7327004502804675,25326523742727315,353707913847205056,7254216267448659,367984612999706403,7365359592926305,353594409975318768,3833177170987201,346342933827284065,18261748088027137,115077753110066,357201736974729313,349874349460439041,349986663057618576,357201736975194865,364452821871736659,7290227033676336,346511202291320883,7289839818353762,351753351337995360,357125805393599569,349989418931507712,3833568548103266,76722621825170,346342933827726433,21718006339862113,25362159863054115,360770725237073090,346530017015857441,346381305187645443,7291005884900451,8883503734929458,25362538796335201,160282362728743011,368136476038112353,21905880481976883,151341546679571139,25361768481924214,21869890060741970,25401297622477874,18074684755593265,25401285264928034,349913892802745187,10972307402906307,10858424361942672,7327008369967393,160282181863964304,25436521892860419,368134906572209810,10933569087634945,350100187355391072,7403351969138978,14654020812383233,7289831450078304,11047464298142448,172984783214748770,7327408071605763,14672000036058625,10821638929282802,353593623310073954,346342954211582978,25326144678901442,18112244727711937,353557669025885281,8885850124285488,21756781345140001,21719192621313264,7441686632890659,228174023126306,14580453897451011,368021418756056067,10971942436039731,25625932948814112,7291453871849665,152833289930306,404129261032464193,151343495379689280,7382955421541477,11047073087342594,617579675320611,22241321282968318,11050362777324286,7214695532819710,37871408021990497,678256518391160641,172983992518223348,14503735482282819,276019298]
set_option maxHeartbeats 0 in
theorem item_e_1_9_chk : chkJobsTN 13631917 9437313 ones_lit_1_9 4194604 RL_lit_1_9 false EJ_1_9 (decR (unp9 TR_item_e_1_9)) = true := by decide +kernel
theorem item_e_1_9 : EJ_1_9.all (sJ 13631917 9437313 ones_lit_1_9 4194604 RL_lit_1_9) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_9_chk

set_option maxHeartbeats 0 in
theorem item_e_1_10 : EJ_1_10.all (sJ 7399 4227 ones_lit_1_10 3172 RL_lit_1_10) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_11 : EJ_1_11.all (sJ 13645216 9441408 ones_lit_1_11 4203808 RL_lit_1_11) = true := by decide +kernel

def tc_e_2_0_0 : List ℕ := [3696377818668864,375310871141005822,37871387593864849,350213287788132862,37871782965192958,115310790353078833,357105127328340485,357317360733805107,57564961670453808,173021201878763734,349880403431978792,346659147461765374,131652037023561218,678108165429385777,349950673928042999,364340504368495870,361086938958249214,346659147676260913,18072703357033250,172987318769504450,173022742935392453,350028344654231144,371670007524258626,364308194969187986,678333987462302594,18073518812873495,346454901908043313,375274456681678992,59513498918875968,18072379115426451,21679327009974526,15047719884896259,364339721906606594,37645953225255938,357125829981808894,346492831901990449,37645969703035635,25440023878341121,57564961735035074,173023933462673110,347638377457055250,364565147955190320,172987294308323568,361086939041822312,364340504623274544,357126239279190914,3719681586192241,187878304396801,678143957527961278,357126596962007540,375274831582837726,57564920921333568,115310794026972790,375274831581467237,369568115532265346,57598840665317184,36669475153433110,368076260509176002,681977333065587454,681751116331334127,37270633306671175,375274831581067774,349987847103756337,129699855149612642,353632929622797526,37270271524852369,115276087265186353,357203706270128645,8873326039449746,681751687331119344,681750732755396079,349912702347098607,151875737049745,14579827500129982,37270271524889520,357426956629188286,681826832928281233,115276087265644625,364416415523274341,160056789447283345,349988620262165040,346531612170981939,16095053568987986,355148151491247984,681864615858304611,115276087262990417,57561272450049125,353869129336509046,678145753898832387,355148151925488111,160056751441232112,160056789447762818,361083025168823953,115276087222737456,364394249422866245,681750766639452817,371817798112494063,3719693767044144,14816027340381886,361083025170602498,21682407256473456,115272450913992337,346418136073640453,681826694145495697,360920627686361583,14580471474492052,681829029043011120,115274020423265775,678145753898827877,349911526773602799,225830041141442,346342534209747454,57561280603789872,37270620863746678,681826260938693374,14579663069998575,172987253604274420,347926428138571602,36669138683033425,357201765642392112,364339702684371600,357200982928410864,14582125218617905,346455255368514814,378843828085702464,129739372582385712,678494439880155766,357201753282637076,138415072183423537,349953134676166800,378843853729633008,364380926213837040,115310016923940913,14616048926389061,364320694636756852,3720068757080259,14816023263327745,3909112830743426,678145522194193150,357126589657627124,375274831581188350,129714119885832000,357352024226641942,349911559627483390,681826272999690434,14616065255327441,159305304220618996,357105127332888384,57598840874483760,678146924170105349,347926432238282223,7477306017117744,678146924131808112,14595366852644935,36669138683024208,350137132484645424,21871206505857312,346648967849396784,349987849637681712,8873326041219216,681751687331119344,681750732755414807,21680460216908276,10860805778406960,349876714039935216,357351272379825118,57560893302657218,378881400474574678,151343103921315700,678721435567275862,357354396961194055,350139720742654609,349911546726352704,681865048597741105,353746428652487143,346532748258714768,681865187211067536,346379723883067892,346380116442200112,346380123020306686,57560943579959856,678144172246553110,678726136569417799,129737827056137287,37645973564871186,678120424194437952,36669218860903495,37646101262077630,129706292305300990,115289434873331922,57564986147684178,129717250932105029,347926429994563602,346492827911831184,347926428164505936,349911534674460531,36669466876354417,7477302195081410,681750765959975425,346304965743684305,368528617263103824,3722812529734513,151380305591090691,131201184588918053,129700230219707905,131051054726194194,346419248421676034,346380131129283458,7327014319798321,25491355246485360,371553601048837920,14579663070931198,679765640697764738,371554389716613615,349911918152501904,357352837939611888,14595366871226928,360883055099263486,371628366795251520,57598850605234224,678719874293429878,349989406700913423,36669083647578675,349880354510948496,371628530358096432,349966376286769392,347632112732981905,357128158041557328,131201176394023008,375274831581499586,678110248328085312,57561661123838036,129703813589901138,115276128005209938,15794471073724626,679471319409703104,678488174184611535,1366680338088023,37270410562605310,14429504540097022,679775810474486014,160282248321762063,37646019724687870,58310800911480574,151355742021035710,129714054655942469,115286197842846738,679472883212525394,37646020404137681,131051054726233054,115272223201660414,57575096760360786,115289434876179286,679775810403796818,678258077439080935,131050917217651407,37270410817289182,14431770431393470,160056928485515230,37270377522903550,160056896125411006,129700658925647614,14595448359978834,59287656821833538,131051055830503678,131050941933129214,131201205608652766,7595865453792958,129714054651492094,57567334421053266,172984000476487493,14595448359978834,1671954508357442,129700797539126782,131050875364522198,678270729978945502,58310940204290135,151343104085860606,131050876556261576,36669219540445438,129703919584886594,151343087780929362,37871430186387653,115273650103881214,172987253558866757,129714070963396434,678110183098195794,679773462468214868,58911934620285415,57575096753108734,131652041234430053,678262820869840706,37646133197341460,678107811206893246,679778159019376711,37645979143551471,57564961677729600,115273625408066405,57575096757678930,678335682586632005,37270409458287092,160056789447483070,14429505389443582,37270410817445566,59062273530276094,37270410817316542,36669113966667262,59062272171293182,679472883042775872,7595865715489268,57567203947286782,679472883738851528,36669112862452433,14578097554594558,172987318773642050,14431835660175574,131051055830503678,36669114221563390,131201312456450302,172997494624862016,151358913840383826,115276087240132438,57564855676550994,679472884574042213,679778160119103569,159305301386313423,37646101261958110,131201206288130302,679471317527196483,679471317968468471,679775810746006007,679775810734504423,131201312456256209,36669112862644990,679472883042656065,36669219710240465,130449724923747070,36669252325314238,36669219540416254,151341703254883294,679773462133874501,131201164607994359,678198634725908734,1669606489702087,678260603053568834,679775811852810735,679472883469892079,678500699406319311,679472883469892087,131201164593838567]
def tc_e_2_0_1 : List ℕ := [678185327842440958,14809761505328855,160056896125411006,160056928485515230,37270377522903550,129700658925647614,14595448359978834,679773462201059330,678258077453237015,678258059694815727,678719871931595543,678719870483284052,59062206695455220,59062272171293182,151358938301592384,115276087225073494,115278500730912584,151345606942946120,151345500944375638,678488173828153174,678721437444520711,57560943579965201,57564920906293061,7306407813482312,57564855679223617,115278451808550742,151345606942826312,8881154013247510,37646019724843774,678273909935873856,58911983524981841,678726132276862942,679477579754786519,678494436239851604,679471319409704647,678488174184611535,1366680338088023,131051022790959070,36669112862489566,57561025117392574,8580574684219205,36669219540445438,115278500739759938,151345606942946130,151345500944375638,151343110130319190,151358938298081093,172987294323916613,678498351465609238,678488174181957327,679773462468214871,678494437351078383,37645979143552711,678335682586632000,115274432861503988,7606041224573778,678185327843447038,37645961377186279,7290003355186942,160056895615766782,131050916112873214,160282224115431166,172984840883620034,129700797538968598,678260578603843414,678185327842394903,16097398069378769,57578293016011006,678258075753013064,57561058241760023,347632111233815158,368296921002005136,37646352884814577,353862863238510334,14616045000198288,16099745913230067,357352813436977008,354846007425747504,350028214194618001,362354220130351152,361083025167925392,160507616022876819,115278500767062722,59062602018092840,129706243381449264,151379489921978902,681826289279385413,346346121509388775,18072328368739009,4994]
def TR_item_e_2_0 : List ℕ := [tc_e_2_0_0,tc_e_2_0_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_0_chk : chkJobsTN 31359904 9601152 ones_lit_2_0 21758752 RL_lit_2_0 false EJ_2_0 (decR (unp9 TR_item_e_2_0)) = true := by decide +kernel
theorem item_e_2_0 : EJ_2_0.all (sJ 31359904 9601152 ones_lit_2_0 21758752 RL_lit_2_0) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_0_chk

def tc_e_2_1_0 : List ℕ := [3696377818668864,375310871141051902,73940866543056529,350213287788178942,73941261914430718,115310790777752113,357105168096975370,357321274522753587,93638354408593968,173021201878763734,349884317220927277,347034871200865534,131652037023561218,678108165429385777,349950673928043479,364340504368541950,361462662697349374,347034871415314993,18072703357033250,172991232558452930,173022742935392458,350032258443179629,371673921317630786,364312108758136466,678333987886975874,18073518812873975,346454942676678193,375274456681678992,95582977872491328,18072419884061331,21679367778655486,15423444048623619,364339721906606594,73715432174447618,357125829981854974,346492831901990449,73715448652227315,25440023878341121,93638354473175234,173023933462673110,347638377457055250,364565147955190320,172991208097272048,361462662780876397,364340504623274544,357126280047825794,3719681590615921,187878304396801,678143957527961278,357126597386681300,375274831582883806,93638313659519808,115310794026972790,375274831581467242,369572029321213826,93668319618978624,73114677841678870,368076301277810882,681977333065587934,681751116756007887,73340112255862860,375274831581113854,349987847103756337,129699855149612642,353632929622797526,73339791242678929,115280001054134833,357203706270128650,8877239828398226,681751687755792624,681750732755396559,349912702351522767,151875737049745,14579827500129982,73339791242716080,357426956629188286,681826832928281233,115280001054593105,364416415523274346,160056830215918225,349988620686838320,346531652939616819,16095053568987986,355148151495671664,681864615858304611,115280001051938897,93630751399240810,354244853075563126,678145753898832387,355148152350161871,160056751441232112,160056830216397698,361458748907878033,115280001011685936,364394249422866250,681750807408087697,371817798112494543,3719693767044144,15191751079435966,361458748909656578,21682407260897136,115272450913992337,346418177266948618,681826734914130577,360920627686362063,14580512243126932,681829029043011120,115274020423266255,678145753898827882,349911527198276559,225830041141442,346342534209793534,93630759552981552,73340099812938358,681826260938693854,14579663069999055,172991167393222900,347930341927520082,73114382139914065,357201765642392112,364339702684371600,357200982928410864,14586039007566385,346455255368560894,378843828090126144,129739373007058992,678870163619209846,357201753282637076,138415072183423537,349957048465115280,378843894498267888,364384840002785520,115310016928364593,14616048926389066,364320694641180532,3720068757080259,15191747002381825,3909112830743426,678145522618866910,357126589657627604,375274831581188350,129714119890255680,357352024231065622,349911600820837630,681826272999690434,14616065255327441,159681027959673076,357105168105946944,93668319823675440,678146924170105354,347930346027231183,7477306017117744,678146924136231792,14595407621279820,73114382139904848,350137132909318704,21875120294805792,347028605802072624,349987849637681712,8877239830167696,681751687755792624,681750732755415287,21680460221332436,10860846971715120,349876714039935216,357351272379871198,93630372251848898,378881400474620758,151343103925739380,679097159310753622,357354396965617740,350139720742654609,349911546730776384,681865089791049265,353746429077160908,346532748258714768,681865187635740816,346379724307741652,346380116446623792,346380123020352766,93630463297786416,678144172246553110,679101860308471884,129737827056137292,73715452514062866,678120424194437952,73114421973822540,73715580211269310,129710206094249470,115289434873331922,93638378885824338,129717250932105034,347930343787935762,346492827911831184,347930341953454416,349911534674460531,73114669569069937,7477302195081410,681750807153283585,346304965743684305,368904341002157904,3722812534158193,151380305591090691,131201184588918058,129700230219707905,131051055150867474,346419248421676034,346380131129283458,7327014324222001,25491396019543920,371553601048837920,14579663070977278,679769554486713218,371554389721037775,349911918577175184,357352837939611888,14595407639861808,360883055099309566,371628366795297600,93668329558849584,679095598032483958,349989406700913903,73114286335824435,349884268299896976,371628530782769712,349966417055404272,347632112732981905,357128158041557328,131201176394023008,375274831581499586,678114162121457472,93631140073029716,129707768147530578,115280041794158418,15794471498397906,679471319409703104,678867812137287375,1366680338088023,73339889511796990,14429504964816382,679775810474532094,160282289090397423,73715539442560510,94756044368407774,151355742021081790,129714054660412234,115286238611481618,679472883216995154,73715540121964241,131051055150952414,115272223626333694,93644575713976146,115289434880602966,679775810403796818,678258077443505100,131050957986286287,73339889766526942,14435724988976830,160056928485515230,73339856472141310,160056896125411006,129700700119002334,14595448359978834,95357135775448898,131051055830503678,131050982701764094,131201246801960926,7975502981795518,129714054651538654,93640727159193426,172984000476533578,14595448359978834,1671954512827202,129700797963800062,131050875789195478,678270729978945502,94756142892535895,151343104085860606,131050876556261581,73114422228737278,129707833373835074,151343087785399122,73940949904214218,115273691297189374,172991167347815242,129714070967866194,678114137660248914,679773462892888148,94981413569477580,93644575702346974,131652041663527018,678266775431893826,73715612571206900,678107852400201406,679778159444049996,73715458092743631,93638354420293440,115273625832739690,93644575711294290,678339596375580490,73339888832152532,160056830216117950,14429505389489662,73339889766637246,95131793248148734,73339889766554302,73114357423593982,95131792313839102,679472883047199552,7975503672589268,93640637454061822,679472884163524813,73114356744006353,14578097554595038,172991232567014210,14435749449124054,131051055830503678,73114357678444030,131201312456450302,172997494629285696,151358913840383826,115280001029080918,93638289187749714,679472884578465898,679778160119103569,159681025125367503,73715580211195870,131201247056765182,679471317531620163,679471318393142231,679775811170679767,679775811163601868,131201312456256209,73114356744199390,679472883047125825,73114422398486225,130825448662801630,73114455013559998,73114422228708574,151341703254929374,679773462133920586,131201165032668119,678198675494543614,1669606918799052,678264516846940994,679775811852811215,679472883898989519,678876423145373391,679472883898989527,131201165022936012]
def tc_e_2_1_1 : List ℕ := [678189282400070878,15189399462428375,160056896125411006,160056928485515230,73339856472141310,129700700119002334,14595448359978834,679773462201059330,678258077453237495,678258060119489487,679095595670650103,679095594647011412,95131686073744340,95131792313839102,151358938301592384,115280001018445654,115282414524284749,151349520736318285,151349455506428758,678867811360625494,679097161183575276,93630463297792241,93638313648902986,7306407817905997,93638289190422337,115282365601922902,151349520736244557,8881154437920790,73715539442670814,678273909940343616,94981503242808401,679101856015917022,679477579754786519,678870160403578964,679471319409704652,678867812137287375,1366680338088023,131051022790959070,73114356744089566,93630504066584254,8580574684219210,73114422228737278,115282414528708418,151349520736318290,151349455506428758,151343110130319190,151358938298081098,172991208112865098,678874075209086998,678867812134633167,679773462892888151,678870161090132943,73715458092744396,678339596375580480,115274474054812628,7981764968051538,678189282401030398,73715440326378444,7290003779906782,160056895615766782,131050957306227934,160282264884112606,172984882076928194,129700797963641878,678264492392791894,678189282399978743,16097398498475729,93647771965202686,678258075753013069,93630537190952183,347632111233815158,368672644741059216,73715831834006257,354242500766559454,14616045000198288,16099745913230067,357352813441400688,354846007850420784,350032168752201361,362358134348396592,361458748906979472,160507616022876819,115282414556011202,95132080967284525,129710157170397744,151379489921978902,681826289279385418,346350076066972620,18072328368739009,4994]
def TR_item_e_2_1 : List ℕ := [tc_e_2_1_0,tc_e_2_1_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_1_chk : chkJobsTN 31388672 9605120 ones_lit_2_1 21783552 RL_lit_2_1 false EJ_2_1 (decR (unp9 TR_item_e_2_1)) = true := by decide +kernel
theorem item_e_2_1 : EJ_2_1.all (sJ 31388672 9605120 ones_lit_2_1 21783552 RL_lit_2_1) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_1_chk

def tc_e_2_2_0 : List ℕ := [683632474344677257,346267789014841844,375124146714579457,346305353319954434,678350408369518272,357163390252450103,1671956221121428,8885850122963710,346474436965185120,1671954373808689,353482524277623550,349874369844318816,15027987593576496,3682667905174270,678144172074923522,346268579912202439,57618413724897936,76359695597666,353518466247641854,353498285431867584,3832398617467392,678262739497509936,357163389996761287,683632474456384564,172983609035587783,530523505529634818,7290671113380094,678107834885813760,678143776704538100,18260573252438215,3907926420627264,113544810418225,10822017822773808,15027401032423008,537774570042343008,57560895167249374,3722412824469314,346379715120259729,173040363011063809,15027384223512598,11121822251979360,151463633633281,75944490781438,683592969434185872,57560893808246983,11046677463032834,367910315922322944,57560919374264928,23443599963663362,10820851966775904,156535292957184,7290671113626675,678146125019484672,160507615985252551,371741079652024321,678107834822172553,346305365359478983,15027401031750192,530446795479023810,15027384218241790,683632091057356994,346267797655191751,3682109121896256,14616436377305140,14542857061489248,14615653619091649,678262739497081440,12701431590045895,357126013356097537,15027384217784976,14616835741403902,3907543195404481,10896004955013265,15027401031745730,207447165550176,4040612189955120,526766671665423408,346270928180304528,367910273350140098,353482875059521730,57618446340690432,353518466252912642,117063059761346,526729458142651536,11196579654606814,3832781672766432,346268563555221648,346308488237334529,386319164931145921,357351631058391552,683782763867076192,353520818681029847,537435627722749440,678146129053895422,353519253250385383,346304570390765451,367909490590585344,132718216237058,16099745911916688,375124546162266912,7348138793243232,353519640299160770,349987062633813504,683668872519745730,375124538009419975,353518466250350400,3686406010311264,353518478307021360,3832781672816523,353484815821682736,351792497423457888,7327399831188624,160508223260997120,7326613039846176,173041537401239040,367910258994413782,346267801054798850,18110304524210978,353482479856795633,375124546121587200,76722493996898,678106999233193104,371591198096246983,10820856298890242,8883508263496752,7421718025470146,537435635877370656,3832398617463550,18035139009006334,14465368285701122,14542857103053408,683705274791380994,346267801309169863,152246433452640,349933044021182353,18109904608079113,15027401032427714,3947863375738464,159305899142734993,57561300862014048,57561272533656674,3832798022452418,15027388123898929,537774570042343008,115850042659777,346267792986025008,57619192323539045,11046677462148118,353519248961180640,3607339317171072,367910271521416273,346305357205752002,10820858082071328,11046300478345728,151920136641312,76318885850161,346305357206203440,156541747991328,678144563453813809,353520818511169735,353482858752726528,36669670800417794,57564855737044993,346304582516745317,346305353220871009,7595865326223554,353482476202824192,57618446598148706,15027384220950341,349911522344199169,76775388364802,14578872418547760,530221361277197184,187866031344382,353633344062750868,14582059924202640,18110308432085186,36669666810286082,3832394368951394,375160940619909360,349911518309402208,57618809224445953,14616827590385477,14809767320314752,14584326872633952,349873986662571840,367947042289079184,346270976761605121,10820860669924224,57618438358597730,3682134089072834,678488179984957680,379030128470360551,14809767275188276,375124163068993344,115065522487393,75943989983280,530447973395742864,375124188033562366,375124167056443636,36146254272547010,57618409563542016,112717251772610,151080838871091,526805018642958580,18335742461458174,346267789039637088,15027388378265088,10820852015413250,57618438358597730,375124166971499714,57618409566638688,189044161781570,683592969434227539,14579711650842823,346268172050279426,683593353335738881,371741083904489671,18260190237819074,349911522344199170,11046294412579682,115852314696480,353482476202819824,534019709759150737,346267797409216513,3833580737148001,10821023745131664,3606956220754946,154268344535187,3720847307941104,173042340289897396,18110283798380643,207822235631713,151113699754225,76775390171185,12701427430441008,58310758872331776,375160940619909314,346304570498486880,3907926464790722,346304965742355985,36669088401961153,3946281552732672,3608122033420030,353519253315417648,3606989341266816,379070811576483889,353482858963501321,10820858040502370,159305479903051874,18147456682587648,14584326876652416,10821239182983649,15027999953366018,36669071629324896,530522343581516257,75943900210178,7370437455544464,18035130855711746,526805389720705920,346284283643569345,375160936419164353,367910642218697186,353482467584606473,12701044416282818,7326612998272512,14584326831060480,357201341648215872,14540508832818048,57619975081803552,353481696929571842,11046677462654784,353483058516604704,353482471769426018,18260190237823488,18035139052343808,18109900743082249,151871489860610,12815738943764113,3682109081125129,367909512885052561,36183001338828288,346268575743796225,353521601524196353,346683823017693696,18111879975375360,530522310965727744,12701427430450178,349986675224065536,530522310924582913,346304570713040019,353482858752726816,346268172050486880,353482092302390784,3682484024071776,353482475610949777,530221756435665792,14616440369243138,37739091253400160,3872307077273472,113120731658065,678107769973604594,346307705394186551,160282362729420340,3720056441121794,3889939299291792,346268734486668336,346268979269687904,14540508786779138,3907547355856897,346268579907117310,18260190237823490,3682508485043042,346268579865329904,14669647431685632,39676435210174661,3814782361141776,360734530843468851,3832390420370208,3682500330405939,3607363777462800,3607355625504913,349873962289348659,167681245049737,152246391888820,416060228192500,678107003460014736,10933562682097735,7215482075480257,113500050269282,151875735275664,167681290001041,18335709846982708,3682109036017440,18297750468722930,190809740436482,151667647570992,367910850096709680,346268962962662402,7365359423033952,3946281552723552,678106999233193104,151088645818567,346268584151894257,7215469586546785,3682104958273634,18185049439911988,3947447746229760,152250466977986,18035130855269425]
def tc_e_2_2_1 : List ℕ := [371741087974346690,18297746521477632,160282181695403616,357087882792517634,14805097188240432,3816368223003845,534019285426037808,678143780780526334,15027388123456999,10821243259851360,14542074432848137,37739091419730528,346644882602168832,156541537889521,57561268204191793,3607339275602117,3832402523111475,367946261732542705,3720056438048256,11030235470383632,18110275603522562,534019285425609600,57561292664949502,18335338850608133,530221381537632768,18111462033171649,14618784651558913,18262155076130400,14580037971565152,346268628489609098,10896408649433329,190214262669361,3645694407297790,15027384218227635,346268979270107138,10896404317770409,57561292705632864,18297750424043522,75544326010464,3607347470893200,18260186203448208,375160936374061152,346269158862230016,526746695245332674,7365363626866224,15027384259819008,7402939951565566,3645694407297218,18034755953693619,3907549398956640,683671220793999603,367946257783064647,112721623723009,3606992740887600,346268172051367057,346271303081866848,3607339319825184,190210377793584,353518470475333681,15027388123889665,530221740130865664,530221740087960578,57561276398174306,14465378352660674,346306922636396787,3606970445959776,346268176192159633,353482850726634338,57618434024276162,7606047381258358,367909859420679169,530522319077881440,526802258689542389,14615657611490306,151867242233858,151467753194736,19915323260535024,14580046165971936,533980156029585506,3607347429515518,350006664023590032,353521601524200962,367909476235743845,7328785879803073,112717208434176,346304570372407344,10971524560601089,3606956176937472,3682484149031476,683667710656588801,7327400001021428,10820860119613537,353482271812883040,353520814435186560,10820851925262144,7370431085445218,112721453393089,533979752124174385,357088021656902398,16099752157728770,678107378423960160,36146254272547015,151463675220480,160282181736534867,349912896373264992,7328961356581057,7370431217252354,3720447989885953,10821023744458946,353481676631986178,7370431086334848,7291021894631425,159305899227687937,18335718000709634,367910642218697186,3682109036012738,7370431042112254,14468128068810336,14579666975646722,367946257827313440,358968417188530441,151088732517936,11046290414043024,3832399123517952,3606968534059057,151092638180403,156535427414065,14578484769741651,7365767321719296,15027384177529440,683668497449640962,377309978710087,353481692982313200,18260190260388866,353482475737453152,14579651053491072,3682109139738506,10822429628679408,18335334900695234,11196581863610880,346268979268830816,10896404273971201,3907926420111361,353518470153298996,3606964880785920,76318885868593,188644862251056,7365563480310001,7404888861720577,3606992825370721,14584333117566000,14503760531624736,353520814435195776,190210356117769,346267797127483441,113500050283104,190214305173553,11046294412579824,3907926420576768,3907549395182643,3907926420572305]
def TR_item_e_2_2 : List ℕ := [tc_e_2_2_0,tc_e_2_2_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_2_chk : chkJobsTN 13645229 9441409 ones_lit_2_2 4203820 RL_lit_2_2 true EJ_2_2 (decR (unp9 TR_item_e_2_2)) = true := by decide +kernel
theorem item_e_2_2 : EJ_2_2.all (sJ 13645229 9441409 ones_lit_2_2 4203820 RL_lit_2_2) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_2_chk

def tc_e_2_3_0 : List ℕ := [57561276445138752,57562507403108165,3945527375436482,57601992120552190,350025865878758501,7595869744614142,364453657459826544,357127020932829842,29160141003988800,364415408662901950,678143809577341488,349953069446784199,375461910738782974,357166513003437888,678109376722747824,15027775808145607,678410762128335408,357276095022348487,339333998879377,350025865881892606,32576830677214084,7293019388387136,346380510153319009,11160610165559856,361151904165378097,3646102770017424,15027779673110066,378731159585404560,43883395278446400,15027775556880481,678144576361679614,350178055490930887,57561280560870913,357127020932829893,678262739538660094,682017261780575719,678143784949364935,7293019432992967,378731159584520114,57562507402169086,3948654628772354,15027779590834942,32501701735593988,375424790640205632,15027388506985348,3948267196238590,32652354068564734,349987070744880052,678262739498846974,682054858914250951,375462705815599303,378731159543881536,349911925997068944,360851324745960190,678145359119934196,375464271331178695,57562507441543824,304121872392002,346379732019137278,678488173782529633,375461140300019911,678147336063848836,678144184481986759,357089015910611143,57562507403108160,375426327917155010,15027401031750580,32576434544591236,360996999059165572,357090989613323184,29237552739768196,10933610406599422,379070848266937441,378805857880356916,57561309102016656,360807943220246038,678488174250080404,353556829489250791,36669112862441906,28931518904514096,36669075879186820,678146940351037584,11124562201952743,364416411579962257,57598857060268036,364416037009735782,681827451762185136,14335047225419239,678109738928357493,43883367121209313,357166520987295556,355060482660680112,29237556773487024,349912313297773200,28894342027949616,32615984579977924,15027384389898674,378918993425615614,15027787698978960,364378512712015684,678262739672217604,357128936557885639,3720851385242545,350061824661867262,15027416838420529,364602720033608068,378842263073395634,57598861176097534,15027401032201730,375461939365263409,379071235741045392,357125825820893065,350065350854167294,151398700275272064,15027779546159637,375423333072966576,357426392671701696,3646514026782576,15027384430600900,349949123213249278,678145750206423601,349950276965634247,357753101732401,349987453886440080,15027388338033024,357391955232443134,683595313716141936,349990193669585095,3645698568648624,357200570992227892,683632902654038449,357125817624662215,29195317025920900,12740202604306993,78683849745792,43882979648878133,10821243344984830,379067692563583632,11009500632926016,10953529411286782,357203722451046961,32616359607596592,349990222032543625,28893551201372926,375279116326078900,349988620000283377,349952651823532798,357126592228282752,3683723283325872,15027787702117008,28858718311193236,351866101247562340,357125817624220081,3683055460225924,14576532035291326,14576519850707134,364302520231348080,379071215144017776,350062998297753648,15027388209313534,15027791734264512,681751122094103090,357279242360961223,29157743850656402,3720464249997502,14576911019034814,28859117903529796,29159721295345296,357501537414199344,349912301297190768,349965544606581169,681716678754493444,349965544606175719,375461125601020420,14293956138967006,29194929175122453,382493012288845828,364415632934455486,3945498835194244,32575684612737790,14280649590768048,10821634767894530,32802280726837636,339341986220596,7289839771011838,3608130314060209,32652138499283710,3644528508855220,681863849661451006,360696420112122055,364469312633315186,10858811559100512,681751122135662689,350062199232510151,159305336705005106,15027775552917892,10821634727256624,15027795811639104,346379725063310064,57564415717526450,364455585986125634,346380123061886784,353597151416924208,353594020385770464,15027779545712830,378881400158664336,364378512711960432,678145745830035600,678258042993266881,357390051207598273,349931099740391614,14317039683095088,34380287725750082,350063764748094194,14576548346252210,379033275894810814,681751540057946164,353783103268884679,15027426597077424,678144180274242244,29156561860147399,364455553497228340,364339709634944832,357126209090708356,15027384388165488,29159326136421118,364341270732120818,360998499896985648,378918993086304864,32800699404602110,360732761527214834,681751122137450953,15027779716890823,375426291270924292,364414850007667396,349988652615191474,15027401031764734,57561288759747505,346379747990445890,678143809577360017,57561304937140423,7346606234517890,347926429994564021,375462705724499089,10900701117338548,3983882463761137,364455158041073854,386358298827830837,32801473416771120,28933871215809266,378881400180335760,364603898031284977,362289254879840446,360851324785353457,530336022812467057,32650788380461246,681791823376238400,32575419572392129,349987841184928128,350025865878753796,32575281222634084,346379715377676457,349950276926240304,153068697582985993,530222551596122209,7326645571142064,350024626809543216,360995759989899361,378731159542080388,364303368004838497,28895124785739312,32766274075599556,14576515903033780,378918993429153982,350065346437103760,14316268997735282,355075356814424450,30450044514208180,357127012444687102,15027388507888512,357275720452151956,14576919171047280,375462709928774398,3683723283289012,57599627794076548,28893559525415522,526954146274087296,681751152797534974,349932277913223367,682051703214422066,350063377612408820,28893559355099902,678262739499307444,678147332028097735,350025429868056775,378879851253975601,378806304332782324,32764740686092996,530224875197747908,7555215091175425,14278696946127840,350062602670393154,355140323951731393,364378060774236769,32615955785765521,350213679164114356,349913507862071857,57560913858613632,364603947000067586,378919356061174322,357127379196040080,3646513982491390,678145742050927300,364491572501654516,681714346789901042,151380664440000500,15027388254835398,346346904310553138,153068697879846720,151379102790240914,364341303535629141,30450046271698992,349891337556587332,14316257107768128,375461125601016213,32576063892447888,353819438231500849,305340641321616,14315893950008062,349877109457221141,153068318561585808,350062219482561502,346423533208768900,32541210444690290,353557228938306240,378883122503455105,32501841954338692,151341913597294132,3911069870060374,7330139573842802,364603946954052097,346423537452121054,160282215981987841,153068677281386884,10821634727256624,153068681249583936,346379725063310064,151345060985424818,364455586003055445,360734108545258132]
def tc_e_2_3_1 : List ℕ := [10933573081358302,8883506095004400,29322877330538593,350061980687276689,151341933896676865,376717046628948885,378919352165888881,364489772266944001,153068697922240658,361034934656998128,364452451220003570,681827842507161744,678573498542525012,379069653876904532,30450048673817280,678262739539120564,357427966550261959,15027401031745970,350212114157488894,357201732983284369,364303367964204864,57564024839410320,10859594615525762,302209610568240,32803830435760894,153068458785661682,153068290066064305,350027399290429252,364641458386908721,681827846559003504,364603946953642183,375279116499007538,681826269139301234,15027787700787188,32800855429741534,29012118456310468,14278299241849584,347936605857331590,375462705724499088,14278297073767104,382375256114792838,346305365319205008,43432107000657409,43432510823355360,678258043078173840,7327006092640244,11160968638021729,28969474462458769,360695576496481008,681751122094103280,678144987659962567,346346121551874247,357088797365589554,349965544606180080,151640570068683268,357166512877773360,681716678798352192,10861583824097767,350063412052317744,364489607499521906,360995759989899412,378731159542080388,364303368004838497,28895116547077681,32766274075599556,3796375623340468,350062219482366340,364455190872249024,32500498968907780,349950277306681778,349931499063105216,364341266832149232,378731159543881540,7254638056512196,3796783349027472,57599623678915442,364303367962823042,681751136407800574,346423537452377287,44860448570153714,678144954876056452,350025865924755655,375279122566144708,364303368005285808,375423555607554961,3644923922108977,15027979652670340,375279120442778352,682052477818484786,15027779716927687,375463896125723377,346423533339654148,350025430210007474,378879851253975600,378731159584971508,353781487093750468,43432098808025522,386094908946382992,357427570752995472,11159007300034368,349988619950807230,32766649103209008,3795205351611145,349988636513459140,57560913858613632,28872192177787490,346423537284286516,347861465466462962,378767901083816498,346606751658152498,678144569405847602,350215636066744820,360846628239919870,57599635735977844,151640572683557762,357465195911619121,34079321388264048,346423537286042160,364318191481808305,32575680500447236,678144176280069552,3608154777915463,10822022087712626,357125809596977904,57560889096162046,346380110533956118,346380110490802942,364302931909681010,360696000534483698,29012122529611920,349913475252472465,3774523122316801,360851329203259582,14576915221079185,681754267648641214,364302915730007239,151341934195777344,15027788014405445,360851329201485362,15027401032197265,7370435503378945,15027401031750289,57600439089477266,360851324919331202,29012118456324530,375463897969936945,379033630726321009,153068290236375744,353637433199776128,350025865921230768,682052873313209086,375279116368545991,349915052823551858,375279120443198206,349949514892727858,364414878842545248,3758868008990640,375426308079176446,349874353837463184,346423537455920641,57560893808693906,364417602525338114,57561284686367280,29012118755078978,15027401032201778,57562507398652658,14576519763998210,15027779886336190,379070844321461906,29159310166936318,15027401031750385,357089472172565136,678145374926130052,57601617047359687,678262739499279746,357091376281030855,375279116365896576,57599627754272305,364378512754888706,678262739672222352,678145750206861511,353819081971372231,360808469431612585,360807686673781684,14318238190293984,10862729508087174,364340488018097908,341319261948288,57599627626433278,15027388295159618,151380272894331646,364492903298098566,28857213735326644,32766644729074272,57562507441534706,360851330987334530,375461910694108084,15027812288962368,15027388251775538,364603946996538290]
def TR_item_e_2_3 : List ℕ := [tc_e_2_3_0,tc_e_2_3_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_3_chk : chkJobsTN 7347431 1052803 ones_lit_2_3 6294628 RL_lit_2_3 false EJ_2_3 (decR (unp9 TR_item_e_2_3)) = true := by decide +kernel
theorem item_e_2_3 : EJ_2_3.all (sJ 7347431 1052803 ones_lit_2_3 6294628 RL_lit_2_3) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_3_chk

set_option maxHeartbeats 0 in
theorem item_e_3_0 : EJ_3_0.all (sJ 15744495 9441411 ones_lit_3_0 6303084 RL_lit_3_0) = true := by decide +kernel

def tc_r0_ex0_p0_0 : List ℕ := [528606725631548762,206047128179165045,117001921568163721,346304571687568912,189552626995991040,61393393583110752,360733929166780421,23444200583926464,164362871739072,58317862913307838,403991144978505232,213411218998838790,678110135019601152,116645132549930711,347506887656231424,116662221593990304,353501288424901082,37660809232691834,376131432052320,36676173760139518,346272151081892357,151641135079690949,1966458964085404,116631123270322942,115917036969002502,119630569413795856,188785947726990008,528757585887822816,41564063571342526,58242701850992448,527860544422920677,172983227129118722,14277567999607318,57618935606329365,839207826929666,52471817871558194,1241455227642631,51035942849808440,3607339316282887,1960091438137399,1215239665583665,1075323075824408,1225472562490134,346279653874059125,346304704822790896,119555425628062384,189761239480707770,117414452614740576,145857506494298120,15632064440898240,678150040084222464,2185525579532375,14335055336249904,360717727711279125,51712567240071182,57563420681650970,1096101610659554,189140883950005014,15027979955273402,1095863394580992,58317862913602614,347506887624379024,1215231474848256,188776522010734135,191243517823411226,14277634795340560,3795201161938773,14277673481098994,59670543772939797,2223033525929488,15027410545110584,2124618423520224,57560893808922290,51720152425067522,4133352522710695,353501311321057776,1207147727832581,360707444762803928,683635740487341328,189556542392500423,490006805499755,51028804284551422,58124467103514629,37275753633786629,116630976495771664,3757372606665984,3606965563539458,117094287018296882,162834004599676,1241457931515070,51024981628532792,396801841027350727,188644804338434,119630570347635409,102968788071484184,145577436441331024,102959476319107694,527679084097311218,408224626866395902,115272174802904810,129757915160839507,57561106918127634,43882967637669906,1109283725555726,115578867889861822,392145389425344,102591350653844446,1103689858572170,1365113287674046,153068286218287154,57618916856543249,678114962789696838,678110289092298433,101382778911672113,1089600216517262,101112741901025328,61693952534406158,47041019834655552,1089600249988614,353491966698227761,202601208263936656,8873332222040080,115810570443912206,3757636935991312,50630458261765490,137212745235334663,15027384235106186,101451655303962432,151341929795929920,102589002412131845,129700007986398601,102207995691468290,360733145855165980,678118746203952192,346267915631345873,159305899142416948,4133102135786512,119405119796878078,534918671281521902,360712075223256766,159305304514908768,15778832898253838,678112482785339144,360707330094769361,400940285341483022,15480615186437280,403978959304750108,353520032952296560,1203547192353806,396776972626128244,382347443773865309,7302013131437568,11346989801473537,382347567308611392,360707330094771952,102653971265829905,16619970012056544,101081052115126466,104676776488461326,15778849359883598,357163100601458496,36202666087546229,683719360882882567,57560894657593553,346307701754623318,396801975351670464,15778849359205591,129699899995972624,101634837446375426,54179478015773280,14466929600563201,57561276369886080,105053152512964802,15779427948735552,104676749728266256,12861110029847520,534295578555252385,102048279639903934,117537475853426496,396777232911241728,683679505618667328,607437879312593,1091168605763326,54179481910377841,4057934781155329,58769878851257713,164362872623712,360701451099694130,58804679649926976,678270567074149632,3757250005106897,18185436658814978,7290671113691150,1094735704137325,129757387973350610,3757409296516610,105052472828560754,382358459989790976,678118769315009404,115798496692010992,36559485763043344,346279653905522704,119329917066810256,119555686547326480,115818807634864826,678112507514829792,360700697037028336,1206621137388000,389562946130083544,205596260698283574,203512561240617652,57562507463459520,3796376512020482,4208220201701378,840005192633086,39676468976128754,678110183864819728,14467337170652359,101188666180459200,15027384565942466,1211334002168929,678118745355278066,3607177147813063,360732363741444146,678112532138188816,4252339863191623,115578867902073598,51325245197697043,15027384137725440,364301745650289406,75988872659617,353481831471873169,526690332479393761,122485996943032423,54292863665267526,7290235058660476,14502993494718048,54104226663344642,36446776456656768,57792581920456801,14509207202670053,8420182750790306,51324645938144449,565151218841088,76155986884658,7778264242075154,10971190682106739,57560885662583915,39826724585481314,353481737697764453,79440531373532645,3757249791066151,76156240879198,349911519119778962,4176461305640448,115802036082054199,14579463471912096,36145414700541040,36220560716648455,346275669485823077,209582631936801809,159305304090230978,353495980319892496,61393325642897402,15027384733599752,104639062029060862,61507542322027104,407660323312115520,79732556469219080,360701459250421440,3607014060859200,618443713852946,191264134428897073,678107834822172554,364376973709228624,3796376512020533,3682206967025666,15027384132422398,360708532812842507,1053612539136050,14589056168736817,159981602659523618,357201345566195726,191737751841427968,44559271297032073,360732366367461128,683679505618575168,607437029966023,346273326573079294,3607127954625216,1283001255641137,353518467959568434,678128569932506128,131054070757736647,117081769087259136,403989241663748256,126318428272152592,678107834885933664,396777192142604359,678144560608937294,57863029575722705,115574195903366976,396777185430999744,1300165360243927,58956982431708720,117081769058942992,102069724124220576,375135118021511630,360707330094771952,14579460428774417,7816636273066096,400897286774636545,2109544558765159,14578865198245010,10971190427231344,11346914421089384,678112107568358401,203235632063578183,115574425511920224,3607162114742976,119029288785168577,75985989304993,50573605745654929,526690332479389441,396769764223918183,7741091315820208,79428055603263072,57560885572681735,527207755687970,50610770494263026,528042982786744348,7746578779447400,75936345099386,51099610802715793,83110148580483073,79429188886824961,113499965335303,526690332479389393,57560934834487399,81035985485858,50610770494207728,7219383843972097,563585694548162,7328179023455383,58313168551936608,14509207202670053,14509255599489698,353494413007008865,678262745803590266,346278136580997319]
def tc_r0_ex0_p0_1 : List ℕ := [56096740693117454,138264774703184353,36526593207011210,101376510567653184,41029073508419909,37645953578385216,101151076325197632,126393857242698720,119029513363448846,57618471316784688,159305300020279298,205671566179570368,58242807152055168,57575113060534472,678112470597207554,1056788076100807,537363229779312,51105098285250193,1659430213853191,382345486772208432,150701343925927,104676749043960050,203355762453559345,150297736075968,353491872780534005,375124744189255488,101183187045796034,7290623038394976,7332092428419265,678118785622463354,353486491235778631,7295127379923601,683671783188088142,678128171062986449,678117204300203719,129998849196130000,116787445925529616,102436364603519808,1063099407513626,101202379600823861,15494054286910478,353491982870317084,678149391054427132,535036931882073809,57560893808414398,102578826523779746,150689070844416,119179798514732734,357163044652454593,15027981691062961,57867701571034944,346283500885844744,115835629302452928,1245369008619175,58313954941370064,57560942734221120,353518470238224406,360708227435197451,101157375232198706,129700234266928142,1954558601590290,61393325642222065,15027384733599752,360701455376942699,612296651244338,58318985920984369,15027532340726227,18185045322369041,206208603223161040,116789011432561344,18560769031885921,206197302359168160,151871534530825,678150039872342066,346268571667384519,1287657543416834,15027987635601649,18110014854156290,4132981598976194,360708202458630910,129757387973346871,152091405414309714,14466933558853646,361306915640380048,205746549219385360,115578867889741705,3757628788088640,51028898284192368,3607083026399239,683679505623886327,122486004848074951,152767706960738310,346306139878639104,58242700099880454,57561007459652456,83561094272434198,37276534612178473,51027654175409664,396801841285693927,36486690217178885,139179270228222631,1206246739758773,605129276623350,396804972313314000,43665401908445191,50985711818814432,115803577007014374,119329991391709925,116665352606859316,116662221593990304,382349044009896410,37660809232688666,115798464069493440,115802035996428314,393608320051841765,209591682392015440,116639751697224960,383399619094207156,205761421847091676]
def TR_item_r0_ex0_p0 : List ℕ := [tc_r0_ex0_p0_0,tc_r0_ex0_p0_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_ex0_p0_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true ((J0L_ex0.drop 0).take 70) (decR (unp9 TR_item_r0_ex0_p0)) = true := by decide +kernel
theorem item_r0_ex0_p0 : ((J0L_ex0.drop 0).take 70).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (fun _ hj => (exN_len 1 J0L_g0 (all_len_of_decide (by decide))) _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) item_r0_ex0_p0_chk

def tc_r0_ex0_p1_0 : List ℕ := [828222803287945,54254721279693554,404000906338907911,187724124880135028,115578867889691328,18560769031942867,15027388293556811,15027386524906195,530410769307371531,79509388952881918,360715597817574448,212960347121590951,18560769060967680,16533475094366219,15027388293418469,3777996802692594,115578867902073598,346268380355186707,678262739511223969,54293646404579527,97853053526881,14540508787276944,43811010735400039,360695584480308865,137144703344698471,7797062999798785,122490773922023536,7311019122819766,115520186111229193,50647576459346017,8417222908140194,50610770494654465,526853196841057,50616249798730897,526804317093984,7365392043261844,36446115991495792,57792613989040129,7815877894248289,8417003097203810,7593542831858689,7815901851124322,375128076775597801,76718516254369,403978955571569809,534770464850016,83763413312402,14503736070439056,381610730862049,526693492073319166,10820854217558690,51031934959454209,7628758020672289,15027385576366187,19914182121922657,10971190342361287,360695581083813992,11422009912172647,129937801902405600,50653061880939179,15027384145684513,360695580577791073,7310999124403008,115519403353439497,7327395798515809,126243632931775973,209246034304318512,1206678223135496,7815852936675220,8417039697902689,7294578363934181,360707913510189312,116029818341402784,16535799247864992,38261592153851920,122825657196988613,1997600356717056,1320516638097456,115594580546245303,58107376296940224,116626279243531016,14582062520894981,189778844799738652,353487755511493651,678119577080759048,607632218634439,57867740391486194,61468469661892826,130457560782571976,16387866688757952,58351464443220576,2185615356439314,360703465080496952,15031114546619429,57561284519184872,830546955160322,58539389120318258,79955642650632677,58351463169197090,404000931057576402,156535427421146,360703580651773534,375311225933554706,187717825963210754,150437878258368,187717825791692017,15027386525793984,3757673829041675,57561284519185922,36897865171974146,191243548732557323,400940285340598321,683612581652695805,58317159291568327,115578906717680651,360715271831009282,116029769667379879,57867701571035018,58324938293753864,115954224732758032,148035552734545936,353493552957903456,211405091726942237,102062453415225600,117645605719900896,15027386280787008,346282783704594448,1240031029370644,146457561952932055,119598346830537312,396777813186577928,87685351328272,353481685294861054,7294972968631444,1207853795686368,50648351035115713,50873785271465664,209734609483446432,126243316320629774,364452157513996848,14578867910193616,526930868708464,50613901525418551,10896201109896881,14578929154704481,353481685222800391,50577906896742049,7741083177308256,50704710432988992,7741083162350690,1278300717858817,9319139178891938,36150510688777728,75988872659617,528042983318092949,7746578779530344,75936354803834,57712006833011861,19914234865450465,10971190342361287,360695581083813992,59070042124518055,1959308066792545,8417057789813905,534640555525844,50653061837655794,10820851937586913,54254565171578882,10971141433208449,353481733664243809,115574195808544417,7332092856631393,51778653313499810,55983662860935271,11346914167170817,79066777200391,189537970113720817,103175369321619338,191243548763334240,396777185346062833,57560893808924887,126619018630274786,58242684846150144,57563371693689032,678112470597207554,382342880007355591,58312381979147240,51119212368654056,18109900574099335,678148102340886772,18185241144047815,57618232627564322,384554030894531234,191243547638166542,129700284584068657,683679505618575171,15027384223512881,406196502295782151,191243599703073806,58313954941370066,2201963573550912,51061641146893685,115578900547045264,57561333446025986,189746028849901058,353494364338764384,57560942776615688,188164079498208290,58351462877684738,1358932924818458,15261053561359106,130457951958435851,1058358052455176,1968701773456181,360710461632901822,360696485683003584,360715602094130699,131290415535292610,116668107993094771,57563371758721728,105225754623318530,362687693047212096,115578874095280807,1996033602358013,679556883420085970,126255717432115399,209246164763951664,3682159280667664,346269011884620290,119179610968274402,8417591108287505,50578693823379458,50647959563817120,7590418727731397,51775555194077185,75984667969564,14515468620070040,7295310967800481,375144556814613511,360707913594971239,188786438343919120,346279588674812944,203204154926188049,123851203267462658,377267339836159488,115585558190902000,3627512967979037,51742638768597505,14508550763119177,8417385892391425,10895997195007872,353486504125376272,75943905076912,7741123930782865,10971362094328327,57792385685137057,80759183441089,7741123930782865,353486381756212225,527252602070113,678120302634614785,527179951475002567,10820852773669538,526691115152188519,10820854302493346,7741486770693223,14955433607311969,10895996696898049,14441155709008999,346267793070554311,14955965681172577,346268009103557291,526990907947548769,14955778022483048,57787159146144961,79508639454964519,7310967269787655,2109744329559648,51155724841952404,57806672372937408,57827797321394881,80636962415719,360700358956352168,526804827503881,7295310924521618,7816676598462144,7365033402237601,7294581165007976,54479950997096552,115503552046301281,534640555525825,7741531850706674,14540508787359851,9393933486318433,14504514073666672,7779047510375616,19914548614900225,202070113860455623,76335192844801,7741123930782865,353486381756212225,527252602070113,12742514654784001,7301572987272199,112717250888353,55983685790574292,7290614887364257,7590801820198663,375144556811913223,57792385685200999,15034441691888833,36445994025772033,360707317742960737,396777707190781456,1214982779979280,117414453434796724,115578868064834512,119555428997587984,115578867889741705,2141626782305008,1279092143916724,205994103127927441,115594605962939144,188633801645038272,57562507463327246,1072779956160386,119042196061126325,156541499887776,375144889683659518,15035269311203136,678150040089527824,364377012771208913,59670426051478272,209809672955430940,58312781638927121,209809676770053914,115573029868929809,57561337722766850,14617221174927170,191013369963388,386132853510163198,1955394020450112,209335412354402546,50653056232794625,51324776081925122,14955427582106304,211396281758047392,528591315192351485,191243547618233086,396777227138336113]
def tc_r0_ex0_p1_1 : List ℕ := [15027532340729008,57575113126134536,188168767833618434,528757585909037664,678107834820348670,360715207110893767,4133092190027440,37276626677024304,119643370340106919,57867707819119200,1960090912143368,1214897807131729,14466930871469624,403990754266792136,205746532863713088,57560894491336969,57561333446025986,51028783622499842,116630576364174338,119630679743849488,61393324214709712,57561016123459592,19920032165340194,58350679625834696,14616438422450880,170706604942184,1960094982021937,15869696835078385,1358884007337120,79509812939606786,57918666609630912,79511822996153378,130452917191810752,14509206714359977,18185086132199623,59070482298547879,137671509783343898,191263800839899880,360851326287134045,131201763675293239,362687693046958846,156541475948572,51738726605802238,396807324196470439,535036932391942656,678112532223511294,353496565843034704,403990730497834000,44529526513382992,116630976495771677,116668485551411904,83110304436461449,1966338872718889,3907568255598098,1208619480268855,54705613303232021,2223033495921415,15632121516987128,191808942003297984,375124744189205184,828222801464834,1998009812534354,15631738120194290,10820854303148755,7745404812576871,8417057789961331,10895996762376317,97070121483367,14955778022575248,7295899436744354,57792581453776903,36150168318115009,79449925167781729,353481693364094983,14621137427414018,353482671958780706,15030581031273224,15260646054667010,57900594393483275,57618818827886786,375311225870622530,360707403484477442,188665096592402,115578874090405111,15027384230628098,18109905286349576,115578867889691808,210277820991773298,1408772366]
def TR_item_r0_ex0_p1 : List ℕ := [tc_r0_ex0_p1_0,tc_r0_ex0_p1_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_ex0_p1_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true ((J0L_ex0.drop 70).take 76) (decR (unp9 TR_item_r0_ex0_p1)) = true := by decide +kernel
theorem item_r0_ex0_p1 : ((J0L_ex0.drop 70).take 76).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (fun _ hj => (exN_len 1 J0L_g0 (all_len_of_decide (by decide))) _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) item_r0_ex0_p1_chk

set_option maxHeartbeats 0 in
theorem item_r0_ex0_d2 : (J0L_ex0.drop 146).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by decide +kernel

theorem item_r0_ex0_d1 : (J0L_ex0.drop 70).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by
  rw [← List.take_append_drop 76 (J0L_ex0.drop 70), List.all_append, Bool.and_eq_true]
  refine ⟨item_r0_ex0_p1, ?_⟩
  rw [List.drop_drop]
  rw [show 76 + 70 = 146 from rfl]
  exact item_r0_ex0_d2

theorem item_r0_ex0_d0 : (J0L_ex0.drop 0).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by
  rw [← List.take_append_drop 70 (J0L_ex0.drop 0), List.all_append, Bool.and_eq_true]
  refine ⟨item_r0_ex0_p0, ?_⟩
  rw [List.drop_drop]
  rw [show 70 + 0 = 70 from rfl]
  exact item_r0_ex0_d1

theorem item_r0_ex0 : J0L_ex0.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := item_r0_ex0_d0

def tc_r0_ex1_p0_0 : List ℕ := [193142755510623578,346305355294705166,102063021643879104,346304574363158032,1240673328042144,119179961453740849,104601660349027370,203197725973776412,36608073814384704,14335882773691976,353501636797791765,382380312700850688,346279913430075856,353501461478445216,43813897416926234,51863949326698176,353524728737415653,116629752877945536,191468952638084352,103231014769525728,116645600283462720,346305355294705166,1239889712140992,188130359526211632,353493817382790170,346306135978660808,389556080861340679,144810337691492366,683830136931881664,54104336992632007,1091166847672999,116511933266056182,382374834243896848,1214906005161434,569068990414896,61393393583108592,3757254376389216,51863949365576400,2223032723951623,57620501121908792,51063987805619522,151641143698849543,353501636797794816,1089600628642768,396769808898737717,191544028122417626,116029810397088410,119180026651281424,116495167444181008,189553573654219248,116720554991856986,119405120814389642,102958598666300762,1224694591489838,678107779104764598,375132871202439663,530822613923759425,346306137173196112,346280118666561038,7330526799602801,353491861873361008,115586701752296465,115535832602890752,151341652678901857,602731822621446,3757368020945043,3607339286642741,126318436412636215,102048279707257440,353518470238233614,115272052486166208,101110389338013893,3607347440061024,353520031777346551,11121430916597568,119104435643070048,389561738990916192,3757255225735776,11196579994150039,15778836281044417,360737059645887168,37501748747408064,527822237534028295,101382830893349390,1244586249926117,375160157522511416,1974176893550608,41561348841899569,36524318730255943,360733932137807335,205596258830161936,360716921128454644,118200673242076,1465326829247230,211178887047788593,84877559146418688,36446784621092544,353495858016264000,360733928827133760,104601605581002432,353501361811981658,1245369067398163,191168646131489335,205821606944201584,131050875095599312,159305304090230978,58332810625304090,115578874187265512,36675504536965632,58178456413490716,346284357027121352,79485531150535109,50653812065845255,346268579821992096,54179375402198113,563585694661345,8642489993929874,7797062658756192,52163751847136368,14509206714355296,54179375402198114,7326612997636704,396801844891983456,123294927278062752,623674669851656,3682109120948023,346306136318392370,621738676380680,58820741800584240,101602079331657326,191243523413173256,3757636942783372,353518470238242865,3682500354528768,464159062739710,204131494263177266,84877562245211147,9319579304173248,188995286500854248,1316599966089227,3982789863150482,3607064268025200,117614654342479921,188769477198500544,120920558497938448,159305301293584896,203235632063596993,119125176530578960,119029411588349834,346267831374251527,102217612463014561,678573494384951904,58933850470687316,364452157514202912,346304965742071312,4133414304649745,116066543699756669,14579463726724608,7815853434553456,76718503010498,75993376850065,205671183045526224,101155920875785920,1203899159366978,115574425509006001,14578867910195904,11346918072394864,57792198082618369,7815899807769607,353481689285065922,346272566993150977,14579655685187425,353481766236698112,360700660176289825,7777483819941985,10971190936910707,75936345099386,10896046146551953,84843989373036265,14578929233723431,534632149748833,10895996713697426,191264134428965472,104714989428547468,400446575332462080,50535630338605064,353486780699609105,389555910660667399,3719665702748167,1974176448547538,54254647219111639,50949688230121152,389556251495566944,644210262097927,104612838953666256,102959476321126368,357201345566195726,347506890777879566,79509395273044128,79361863563188928,131201165102683591,1974124929005575,2142811764882576,15035305626900148,159305300020279298,1211155072156730,3682155926131441,106485644731097809,382342857152868864,346273651365913928,1283001340396128,102048540730790641,18410611508476512,205596046829675534,1058111358875328,115954665713050321,382347567161673097,346278169721568784,119104543594271328,51103924801731744,51031952132669545,353486587228784448,116030176682664967,3757303216742284,58294378588668624,51029758508884999,346278347913250568,58353810975406094,3682484034159952,123168128678028336,58994891345466048,58544116542411360,57561284519184577,58544420146746822,58820741800584209,58323349344265838,137703535542633230,54293646745018250,51344272467796128,139038144935933963,81497612460225120,15294117527783232,189220720786736162,57560968935606059,360696359298467426,530371863109565762,346268695078812688,400521645550053890,156541665282064,54404858568443959,104601609319293607,102207947497243984,1241457931772954,188168768295471800,116854602435802781,101427447483998695,3907568253810355,61693887304185559,389563337081641445,3907918311065104,119405218519057111,50953665293628384,37276100087381477,1241458101706781,404001320829862518,102443069386803004,535971709219353269,346287362440366108,211402757978726208,148035247634914972,530371842261516553,163262077516816,84851883627430128,14582035742695104,211383806167793690,191318935656928512,396777241035560640,2191937885374480,205821606944201624,131050874838169072,59677586556586000,1203946606117640,202371118621066800,58317191906347216,115802102027355746,132710077587485,527643875838096,7365359423047831,9318742104116736,526728675891184896,10820854302493346,51043774171004929,7797062998436641,543372415174768,7365033359779537,54179373704394240,14955965638083264,346267790183863399,353519248920044545,4133352558035041,63238220708954167,623671910797920,18185428503734071,202596731151630362,61468469642059805,353482671895879945,188920227450567360,550253680377376520,353520035753565790,404001255629099712,3682500354526874,204130709637286654,360703799386143389,122543883477345140,18185428505060374,131317014548077056,15027385025102953,346287366096593020,148035560887860989,2202346159870560,146425805660906545,119653570650903566,1225152626637888,117388681358231090,1259589151020192,1064781376553520,1974246987352853,50653812078943729,1074857514024976,126318461067558673,58178456939870257,115272109753583816,360707330096676675,2220292488316466,396807773246375568,61844262069918432,14560526116638736,57787933892651522,7364976289007809,75993372426342,126618908348547793,346280736954848935,1992902693311216,76058136880176,126618908348547796,526727894753093287,396769764223918183,7252251049820257,79888072608057044,7290214676121793]
def tc_r0_ex1_p0_1 : List ℕ := [526695408090362987,10820854302493346,360700407501373441,137144703390548065,187675573782685513,382337267865127681,55984019432537857,79888074027182593,7290622452713575,360700660176270443,9393933486318433,353481688690467952,211195098711843841,375145338300519578,54104288368364308,54254565590492215,51062423868002312,203982044771317248,55988764924578528,606695001883304,54630289373334001,353492089386831360,346305569202824189,57619254074577424,83035007698011170,3607160832360480,1074174461145790,530242083658039057,57560893307561042,346287391582485218,583219827827728,52456571078050609,51119212368654056,18109900574099335,353498252882872336,18034760029234178,535804900292102620,51103977462375751,1090382815937210,683709968663545781,51032489922985159,202520632367778251,346287781775139848,58238810196296456,530221553151234055,51029969826807559,104752017376617146,1508435498875488,1293181121848370,7823730337155121,101827464822623426,57918663084739013,191318927460969218,61468470475043424,683681853913592846,396770159678819527,346287439906606091,191792528549280413,50736778147772928,212960305158594313,678143778831563836,375124150834090183,530371846292834306,163262077516816,2192661035532528,57619995590546642,51029187068574722,360717727327324616,58243066567759886,116663787851095688,119555426449165824,1214975305849399,203211889005477904,50653812078915088,353494331653275664,678147923213683313,115578949953337940,613898874971152,360707733788445169,116668485515890226,4176465977046544,1315816572618269,50704717749698455,76719097552994,403978955783897232,51813091044818024,530822506780919836,117388861335078928,375135496589358240,346280712495190672,18185161907589148,115497871021968112,539137252850881,346267790183614615,7853408995627009,7816236069077737,126618912376759394,526695808260835975,11346914166349927,353481689115145824,75601357420128,14511604738295952,79465570896655872,530371691881178215,10820852773669538,7369687098998785,54104226704916605,50653634652988513,353481687077732450,7780614814183015,187650149858655091,382337324949907201,7797063253238887,7748577435322480,79465570896652034,50705109035725921,76058059908770,209283618862089360,353482067839658497,353519248920081409,360707317742960737,119029415663532192,683830128758838144,61318184114921671,353493550679630618,382347835018656784,1204110466229020,12640497742610]
def TR_item_r0_ex1_p0 : List ℕ := [tc_r0_ex1_p0_0,tc_r0_ex1_p0_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_ex1_p0_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true ((J0L_ex1.drop 0).take 85) (decR (unp9 TR_item_r0_ex1_p0)) = true := by decide +kernel
theorem item_r0_ex1_p0 : ((J0L_ex1.drop 0).take 85).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (fun _ hj => (exN_len 1 J0L_g1 (all_len_of_decide (by decide))) _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) item_r0_ex1_p0_chk

def TR_item_r0_ex1_p1 : List ℕ := [353501457997897611,3682541734724407,640296510751399,119329917238446584,54404866891644649,346272868601925696,404001272531980903,546577535085216,51066336080757460,187583422220623879,532338580012058,54254720555090642,55995785244177416,531900232197128,54630292811480790,353487216917855239,51043693228510951,54404858992787930,396769809493200576,52457353754444455,205971872086877204,400940285340598325,54293646745018250,346287407625248352,1959391041750055,210051911368362480,58577496438629405,346287366599934152,364377013044877372,59671591363593984,52456912815965959,375128468068903687,188107713149894407,124821745890953864,15631677307478024,353498309958961168,155006596998146,19935683097587952,15293522693970528,151920071166721,1666481356211760,346268971157520625,527981891071226498,50653055735574241,211405027006237346,58769277726500448,58294386703531802,382356894394755758,51104315508903943,527145951028460551,564370580939431,353496679935114962,57619249369150478,1959338645103266,54104431021526736,404001263746617216,58238810196296456,191769454090506247,59671249586542080,52456571038910215,375128468068903687,58257588932804359,51062424074553800,360733146026804752,191287220121208336,84852134890537728,187750718856143912,404000930125951488,188164079498594312,61393475205522434,353482671895879945,130452917107014336,202610739295715539,357689236733932512,360703416813440762,188095915089101522,348258335947329024,131201165121638428,366224431733022439,205596242221401131,404001100841859083,15027999867229394,58242720350671008,54630288911487943,389591076657512474,51029977980948487,58317865353722887,360715275731188992,116630976495716380,150701938583232,360715548925034743,883754268648316,152279005908050,360733927558330416,193342598055962,137226854011522615,14540508812001138,122726254327548103,14525645817026401,4132981598856391,170712643415287,58313906805934129,18110065047220435,202176944199111264,83110186972210178,14584351463055168,18109904776745472,396766282426505376,210494658930278608,4231264937777501]
set_option maxHeartbeats 0 in
theorem item_r0_ex1_p1_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true ((J0L_ex1.drop 85).take 28) (decR (unp9 TR_item_r0_ex1_p1)) = true := by decide +kernel
theorem item_r0_ex1_p1 : ((J0L_ex1.drop 85).take 28).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (fun _ hj => (exN_len 1 J0L_g1 (all_len_of_decide (by decide))) _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) item_r0_ex1_p1_chk

set_option maxHeartbeats 0 in
theorem item_r0_ex1_d2 : (J0L_ex1.drop 113).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by decide +kernel

theorem item_r0_ex1_d1 : (J0L_ex1.drop 85).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by
  rw [← List.take_append_drop 28 (J0L_ex1.drop 85), List.all_append, Bool.and_eq_true]
  refine ⟨item_r0_ex1_p1, ?_⟩
  rw [List.drop_drop]
  rw [show 28 + 85 = 113 from rfl]
  exact item_r0_ex1_d2

theorem item_r0_ex1_d0 : (J0L_ex1.drop 0).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by
  rw [← List.take_append_drop 85 (J0L_ex1.drop 0), List.all_append, Bool.and_eq_true]
  refine ⟨item_r0_ex1_p0, ?_⟩
  rw [List.drop_drop]
  rw [show 85 + 0 = 85 from rfl]
  exact item_r0_ex1_d1

theorem item_r0_ex1 : J0L_ex1.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := item_r0_ex1_d0

def tc_r0_g2_0 : List ℕ := [346287749195172288,106651156555883548,104676770372973917,119555425458197184,1438924976401754,2145543688178353,120947039538612720,1223059090638365,12713160656177719,18034755881154048,117376896591545666,1297944259126288,353486821468475953,119029411593825031,112717249118377,101146787449778686,102217608300331106,7821332820490848,151341542475324192,14598477623347398,683673194129601408,346269011889890503,16383138473687042,14584767133639688,3607339290200080,353494416658775095,543298966067450,54555148148669137,396769809068527104,1283780452368402,353501461478827057,1109575517704704,104676682791611760,3682484064978254,346278169730417330,396801844976945760,57560893307561067,353520031720735778,189520932822295273,346267797127073376,353520033467185153,187656903533463360,119330091990171674,85027069067687520,3757331328371906,396803407010974462,57560887440820393,678117395830081558,189553411320000305,583578572350483,59670816759125714,2143195075381265,2145541355866805,1243803343244978,346306137186491286,346280118666561050,117417583446850289,584854690574800,51780280192672471,205671291388084240,57867707897710192,346268589246185576,14600039743310594,683673194129601024,346269011889890503,14814492615199490,148035283818656256,4133409627050496,51083772272292336,531892078470158,51103965528982231,346305357460809408,1074957002150496,545175536789718961,15027384218297099,530296892988613658,54179787191123719,191243499733915322,3757404627030528,191318617789081681,601957725442752,382347666179177522,209768129689042970,360710512092481552,3757374094643904,404000999338035696,117539123184010825,58280231892863440,115962109370367770,382347835018301952,367909533950680970,187862041608194,116626280031757108,15027991584256608,14615653667734273,2185529395272192,404000994880587320,3607396398567936,54179420910596592,360700692796929038,531892084283260,54630292811480790,531558407799463,360701109267333847,3682306891287271,191769637118469168,346308485307533212,678107835680104608,10971227033413831,188093629152465600,52494870877922330,2202321681432602,2202305392117297,835818253378609,3757331328510194,396803407010974462,583578572341274,2185672384512722,360733932138012440,535256495291082432,3907698282722494,530296652452479482,360733931628632069,396801841244260147,137444057081759232,151641140345640192,346304571659403758,115813875250008576,403982208309736032,14277544210558470,54254907456906261,151640535716242183,3682104873338981,8417451122657335,353496561088477344,115499055216338408,375164068979148290,1068480586142400,147884994590296568,4057971732371040,37314847786567730,40202831462547461,116663790653817317,396801844892319760,639514477607815,115330098192824830,36558704353130501,346279653183127205,116962800610742784,115810564198150752,3682133840609162,43746898496782034,7253035342628656,10896147430254049,7290720354950208,88060252240128,61393422462428311,8417006828144737,353496561088477344,115499055216338408,151641134865729026,54104666896908304,122544030754455568,36451856172811602,346279653874059072,1067290260475392,119480304407152177,101233265880694633,678112857729369413,1214974626252769,58987062881501232,138498170786759251,1208186655916037,377279246546110,116628603796980528,3607404520587846,396775398447214130,346279653874059072,1066960020814868,140746268037613108,353493459037869120,4040726685447176,54104271423206590,39676558924653029,142562551040271379,346279693433242094,54104666896908304,1206386388062222,115888140109284145,346271068242984842,145486563301048327,535072091008066576,39827107725262901,138271082814186245,122543479800747264,36451864326538578,87848932147369,353481717317871409,12701468198191105,36147110413870286,346267789546586224,14503731910428784,396765843470268000,7365367577198593,683679847437140176,131126024170766305,137703537283037669,1206629299418126,346279653903238992,563589685951504,14335557135086782,489225403938821,1066956542457649,119480308017021457,101233265880694633,1058688107644229,396777183958943285,58987062152925696,138498170786759251,54254907459560453,3607396364207623,115799605627060944,353487555301459850,44498272503744192,393157488377246214,14335560911554608,119669577611986773,151641132448482643,403989294236370254,3907661422806544,1518611859947568,639514520029105,389565404537141758,102574130014130880,360735497143866528,151640536005465040,353497347753380448,141046757556457152,353495898215941648,116667076690752403,117001927764394000,396775398446535168,148411041714192400,117001921554119209,379679528191493,380233180985136,54104389820154384,639514477606384,3607009048038910,14277650209009202,1579588918788117,607827748423728,396776927102304816,1541251804365712,1068480520567109,418776780913016,36502389022308145,353497347753297504,353493475331950272,349874382456301076,386377207322904630,346283451982006080,360710073867244081,4039878868176979,36484344654787774,151641132154823335,683678033869529102,346279653860016097,145786738554966528,37270230121416197,388237855616256,3682137573356734,346279563492130514,116637613045539859,54630623079830016,382343138470573556,151640540133802566,36484344739588704,141046847927820967,353495898215941648,527859137051276179,375133671800931667,119630480491136905,3607339316282896,61393389863621335,535035757573029696,353497347753294334,58317864928994309,1440665726240275,396776927102304816,138605271726359440,386319215102321680,386377204693469203,357088283556251443,58317864973240368,54254598052069417,1214972177228551,396776927102304816,116937886254826384,116963583419146848,346308922522437600,382351761236759089,1214906005164115,39826810597369394,403990819501833893,1204012110514192,36597108237779000,116862742186603024,116639928703729536,145744022764961280,102479567308425235,14335557993414336,119669577611986773,151641132448482643,403989294236370254,3907661422806544,1518611859947568,639514520029105,389565404537141758,102574130014130880,360735497143866528,151640536005465040,353497347753380448,141046757556457152,353495898215941648,116667076690752403,117001927764394000,396775398446535168,148411041714192400,117001921554119209,379679528191493,380233180985136,54104389820154384,639514477606384,3607009048038910,14277650209009202,1579588918788117,607827748423728,396776927102304816,1541251804365712,1068480520567109,418776780913016,36502389022308145,353497347753297504,353493475331950272,349874382456301076,386377207322904630,346283451982006080,360710073867244081,4039878868176979]
def tc_r0_g2_1 : List ℕ := [36484344654787774,375137585295336103,346284350447322928,1218105742345744,138532474826764850,116887656593014752,140821414034236435,1440665726240310,396776927102304816,138605271726359440,386319215102321680,386377204689930259,360707722960897843,51065711851913008,90324143450736392,116029810357323552,367923692556142099,1214974626307600,140909342124332593,535043263329083977,360705919497532606,683607067239363128,102574129982406625,1239889712141568,144846984787181620,353493849992389652,138533860192794632,14277909814645824,375161720368694613,678110248389137088,151640536799086561,607477759677024,138281599763105621,391017262380793440,14334777939346960,102574130012358165,1518684648658080,14277544046873527,36456552690399765,41559016836612101,1579588917018629,353493459024593616,563587151542280,1365119577557040,14277563237201086,61468562877235221,116662221585432584,353496712544801952,151640536003752980,396776833771954190,527029254718940165,151640536034673125,115952300898587232,4024158490649184,535070154236078640,151640706963018773,140860803016226304,527221870421589696,360732363651201077,116862672886005221,141046823760299443,353495898215941648,116667076775687059,51737160241299474,52013138079011328,353493550028391956,360707750265693716,1215276804294195,140836537499103794,527221870421589792,39826810362545717,138278991242788517,116887656593014752,141121993025479699,116891570215242294,119329983460528142,1440665726240275,396776927102304816,138605271726359440,386319215102321680,386377204693469203,360710103849174835,51063339202269907,830662597003016,116029810397971634,538928752510483,541803521656368,116963584102123056,119446491811341320,119194850129610794,391019610681561888,119179701853692583,367918486071807896,1214906005159397,115585162609362488,14893566440358144,116668484666671591]
def TR_item_r0_g2 : List ℕ := [tc_r0_g2_0,tc_r0_g2_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_g2_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g2 (decR (unp9 TR_item_r0_g2)) = true := by decide +kernel
theorem item_r0_g2 : J0L_g2.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g2_chk

def TR_item_r0_g3 : List ℕ := [346279564466861856,142562551040271379,116637604879105552,346304574363161088,353496591257974944,16007380499358736,129757893504712706,115587653614092291,116630975986136080,396801844892319760,1240672813498369,346283451963455281,346281234215293632,57791831611249248,115616457930130952,3907983512199184,346305354785097266,116639656028951232,346305354785097232,375133698848328384,140746271647486944,346304571659408064,353496712575619584,353486811446830096,10821251389704000,360732362508141217,563589770875024,346309088136625878,116637329174893152,360732366027809280,1434078101735443,1466106996327989,1093513838774838,3607339288118836,119104581906349104,54179424814772832,54104626114690951,389556290572978195,140671367441612455,51062425730353171,3607339288118024,61393391162229463,360733145265732192,1433291175562752,51065553326323256,346305357800341255,51064771584397824,119179977728606984,1241458271576083,527855848169768784,119464625726227795,1540468703381011,140821375796822065,140671102863495182,1214974796152416,144846984787181616,387903849808978964,360711243543536647,568282750760448,3682531259910192,534434983453459152,138415064114184245,3682259794282000,58243066561529904,119029464246472712,375133698848346720,140746271647486944,346304571659408064,353495929817829888,353486811446830096,54104275585880937,388060409522917440,51029203375964169,119179726604993192,58317864928722624,119029464246472720,109468053383828064,116639656028951328,346305354785097232,375133698848328384,140746271647486944,346304571659408064,353496712575619584,353486811446830096,10821251389704000,360732362508141217,563589770875024,346309088136625878,116637329174893152,360732366027809280,109642514949310483,1465323988161408,346281219416164177,116931155395613184,54537935631045216,678677424606816,119179701129904848,54555148063674412,1215231476540071,51063206068815698,140671102863191816,102479567631072864,119329986246216672,3607339316282896,353493817376330455,144809807875280840,54104279576823278,389556290572978195,563586380136103,119179729195676496,1214906005163808,147884925439623216,54538265779430416,54104279576827488,549502232048930880,51103965534290645,140671029054888192,54480101415473856,360733928754586375,49547056]
set_option maxHeartbeats 0 in
theorem item_r0_g3_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g3 (decR (unp9 TR_item_r0_g3)) = true := by decide +kernel
theorem item_r0_g3 : J0L_g3.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g3_chk

set_option maxHeartbeats 0 in
theorem rf : RF mm TT true RR base.toFinset := by
  have rok_0_0 : rok (5243040, 3) = true := by decide +kernel
  have rfe_0_0 : RF mm TT true [(5243040, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 5243040 3 0 1048704 4194336 ones_lit_0_0 RL_lit_0_0 bz_lit_0_0
      (fun _ he => by simp at he) rok_0_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_0
  have rok_0_1 : rok (12583296, 3) = true := by decide +kernel
  have rfe_0_1 : RF mm TT true [(12583296, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 12583296 3 0 8388736 4194560 ones_lit_0_1 RL_lit_0_1 bz_lit_0_1
      (fun _ he => by simp at he) rok_0_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_1
  have rok_0_2 : rok (5248000, 3) = true := by decide +kernel
  have rfe_0_2 : RF mm TT true [(5248000, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 5248000 3 0 1052672 4195328 ones_lit_0_2 RL_lit_0_2 bz_lit_0_2
      (fun _ he => by simp at he) rok_0_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_2
  have rok_0_3 : rok (12595200, 3) = true := by decide +kernel
  have rfe_0_3 : RF mm TT true [(12595200, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 12595200 3 0 8392704 4202496 ones_lit_0_3 RL_lit_0_3 bz_lit_0_3
      (fun _ he => by simp at he) rok_0_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_3
  have rok_0_4 : rok (10813440, 3) = true := by decide +kernel
  have rfe_0_4 : RF mm TT true [(10813440, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 10813440 3 0 8454144 2359296 ones_lit_0_4 RL_lit_0_4 bz_lit_0_4
      (fun _ he => by simp at he) rok_0_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_4
  have rok_0_5 : rok (12976128, 3) = true := by decide +kernel
  have rfe_0_5 : RF mm TT true [(12976128, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 12976128 3 0 8519680 4456448 ones_lit_0_5 RL_lit_0_5 bz_lit_0_5
      (fun _ he => by simp at he) rok_0_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_5
  have rok_0_6 : rok (165, 3) = true := by decide +kernel
  have rfe_0_6 : RF mm TT true [(165, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 165 3 0 129 36 ones_lit_0_6 RL_lit_0_6 bz_lit_0_6
      (fun _ he => by simp at he) rok_0_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_6
  have rok_0_7 : rok (198, 3) = true := by decide +kernel
  have rfe_0_7 : RF mm TT true [(198, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 198 3 0 130 68 ones_lit_0_7 RL_lit_0_7 bz_lit_0_7
      (fun _ he => by simp at he) rok_0_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_7
  have rok_0_8 : rok (5125, 3) = true := by decide +kernel
  have rfe_0_8 : RF mm TT true [(5125, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 5125 3 0 4097 1028 ones_lit_0_8 RL_lit_0_8 bz_lit_0_8
      (fun _ he => by simp at he) rok_0_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_8
  have rok_0_9 : rok (6150, 3) = true := by decide +kernel
  have rfe_0_9 : RF mm TT true [(6150, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 6150 3 0 4098 2052 ones_lit_0_9 RL_lit_0_9 bz_lit_0_9
      (fun _ he => by simp at he) rok_0_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_9
  have rok_0_10 : rok (27034400, 4) = true := by decide +kernel
  have rfe_0_10 : RF mm TT true [(27034400, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 27034400 4 0 9469952 17564448 ones_lit_0_10 RL_lit_0_10 bz_lit_0_10
      (fun _ he => by simp at he) rok_0_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_10
  have rok_0_11 : rok (27059200, 4) = true := by decide +kernel
  have rfe_0_11 : RF mm TT true [(27059200, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 27059200 4 0 9469952 17589248 ones_lit_0_11 RL_lit_0_11 bz_lit_0_11
      (fun _ he => by simp at he) rok_0_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_11
  have rok_0_12 : rok (7347424, 4) = true := by decide +kernel
  have rfe_0_12 : RF mm TT true [(7347424, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 7347424 4 0 1052800 6294624 ones_lit_0_12 RL_lit_0_12 bz_lit_0_12
      (fun _ he => by simp at he) rok_0_12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_12
  have rf0 : RF mm TT true RL0 base.toFinset := rf_append rfe_0_0 (rf_append rfe_0_1 (rf_append rfe_0_2 (rf_append rfe_0_3 (rf_append rfe_0_4 (rf_append rfe_0_5 (rf_append rfe_0_6 (rf_append rfe_0_7 (rf_append rfe_0_8 (rf_append rfe_0_9 (rf_append rfe_0_10 (rf_append rfe_0_11 (rfe_0_12))))))))))))
  have rok_1_0 : rok (22708896, 5) = true := by decide +kernel
  have rfe_1_0 : RF mm TT true [(22708896, 5)] base.toFinset :=
    rf_entry_lit (RL0) [5243040] 22708896 5 0 1212544 21496352 ones_lit_1_0 RL_lit_1_0 bz_lit_1_0
      (rf0) rok_1_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_0
  have rok_1_1 : rok (22729728, 5) = true := by decide +kernel
  have rfe_1_1 : RF mm TT true [(22729728, 5)] base.toFinset :=
    rf_entry_lit (RL0) [5248000] 22729728 5 0 1216512 21513216 ones_lit_1_1 RL_lit_1_1 bz_lit_1_1
      (rf0) rok_1_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_1
  have rok_1_2 : rok (721622, 5) = true := by decide +kernel
  have rfe_1_2 : RF mm TT true [(721622, 5)] base.toFinset :=
    rf_entry_lit (RL0) [198] 721622 5 0 196738 524884 ones_lit_1_2 RL_lit_1_2 bz_lit_1_2
      (rf0) rok_1_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_2
  have rok_1_3 : rok (15139264, 6) = true := by decide +kernel
  have rfe_1_3 : RF mm TT true [(15139264, 6)] base.toFinset :=
    rf_entry_lit (RL0) [12583296, 10813440, 12976128] 15139264 6 0 8585344 6553920 ones_lit_1_3 RL_lit_1_3 bz_lit_1_3
      (rf0) rok_1_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_3
  have rok_1_4 : rok (14057888, 6) = true := by decide +kernel
  have rfe_1_4 : RF mm TT true [(14057888, 6)] base.toFinset :=
    rf_entry_lit (RL0) [5243040, 12583296, 12976128] 14057888 6 0 9601152 4456736 ones_lit_1_4 RL_lit_1_4 bz_lit_1_4
      (rf0) rok_1_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_4
  have rok_1_5 : rok (7347207, 6) = true := by decide +kernel
  have rfe_1_5 : RF mm TT true [(7347207, 6)] base.toFinset :=
    rf_entry_lit (RL0) [5248000, 5125, 6150] 7347207 6 0 1052675 6294532 ones_lit_1_5 RL_lit_1_5 bz_lit_1_5
      (rf0) rok_1_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_5
  have rok_1_6 : rok (13644813, 6) = true := by decide +kernel
  have rfe_1_6 : RF mm TT true [(13644813, 6)] base.toFinset :=
    rf_entry_lit (RL0) [5248000, 12595200, 5125] 13644813 6 0 9441281 4203532 ones_lit_1_6 RL_lit_1_6 bz_lit_1_6
      (rf0) rok_1_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_6
  have rok_1_7 : rok (14070784, 6) = true := by decide +kernel
  have rfe_1_7 : RF mm TT true [(14070784, 6)] base.toFinset :=
    rf_entry_lit (RL0) [5248000, 12595200, 12976128] 14070784 6 0 9605120 4465664 ones_lit_1_7 RL_lit_1_7 bz_lit_1_7
      (rf0) rok_1_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_7
  have rok_1_8 : rok (7340263, 6) = true := by decide +kernel
  have rfe_1_8 : RF mm TT true [(7340263, 6)] base.toFinset :=
    rf_entry_lit (RL0) [5243040, 165, 198] 7340263 6 0 1048707 6291556 ones_lit_1_8 RL_lit_1_8 bz_lit_1_8
      (rf0) rok_1_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_8
  have rok_1_9 : rok (13631917, 6) = true := by decide +kernel
  have rfe_1_9 : RF mm TT true [(13631917, 6)] base.toFinset :=
    rf_entry_lit (RL0) [5243040, 12583296, 165] 13631917 6 0 9437313 4194604 ones_lit_1_9 RL_lit_1_9 bz_lit_1_9
      (rf0) rok_1_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_9
  have rok_1_10 : rok (7399, 4) = true := by decide +kernel
  have rfe_1_10 : RF mm TT true [(7399, 4)] base.toFinset :=
    rf_entry_lit (RL0) [165] 7399 4 0 4227 3172 ones_lit_1_10 RL_lit_1_10 bz_lit_1_10
      (rf0) rok_1_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_10
  have rok_1_11 : rok (13645216, 4) = true := by decide +kernel
  have rfe_1_11 : RF mm TT true [(13645216, 4)] base.toFinset :=
    rf_entry_lit (RL0) [5243040] 13645216 4 0 9441408 4203808 ones_lit_1_11 RL_lit_1_11 bz_lit_1_11
      (rf0) rok_1_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_11
  have rf1 : RF mm TT true RL1 base.toFinset := rf_append rfe_1_0 (rf_append rfe_1_1 (rf_append rfe_1_2 (rf_append rfe_1_3 (rf_append rfe_1_4 (rf_append rfe_1_5 (rf_append rfe_1_6 (rf_append rfe_1_7 (rf_append rfe_1_8 (rf_append rfe_1_9 (rf_append rfe_1_10 (rfe_1_11)))))))))))
  have rok_2_0 : rok (31359904, 7) = true := by decide +kernel
  have rfe_2_0 : RF mm TT true [(31359904, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [22708896, 27034400, 14057888] 31359904 7 0 9601152 21758752 ones_lit_2_0 RL_lit_2_0 bz_lit_2_0
      (rf_append (rf0) rf1) rok_2_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_0
  have rok_2_1 : rok (31388672, 7) = true := by decide +kernel
  have rfe_2_1 : RF mm TT true [(31388672, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [22729728, 27059200, 14070784] 31388672 7 0 9605120 21783552 ones_lit_2_1 RL_lit_2_1 bz_lit_2_1
      (rf_append (rf0) rf1) rok_2_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_1
  have rok_2_2 : rok (13645229, 7) = true := by decide +kernel
  have rfe_2_2 : RF mm TT true [(13645229, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [12583296, 165, 13644813, 13631917, 13645216] 13645229 7 0 9441409 4203820 ones_lit_2_2 RL_lit_2_2 bz_lit_2_2
      (rf_append (rf0) rf1) rok_2_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_2
  have rok_2_3 : rok (7347431, 7) = true := by decide +kernel
  have rfe_2_3 : RF mm TT true [(7347431, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [7347207, 7340263, 7347424, 7399] 7347431 7 0 1052803 6294628 ones_lit_2_3 RL_lit_2_3 bz_lit_2_3
      (rf_append (rf0) rf1) rok_2_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_3
  have rf2 : RF mm TT true RL2 base.toFinset := rf_append rfe_2_0 (rf_append rfe_2_1 (rf_append rfe_2_2 (rfe_2_3)))
  have rok_3_0 : rok (15744495, 8) = true := by decide +kernel
  have rfe_3_0 : RF mm TT true [(15744495, 8)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [13645229, 7347431] 15744495 8 0 9441411 6303084 ones_lit_3_0 RL_lit_3_0 bz_lit_3_0
      (rf_append (rf_append (rf0) rf1) rf2) rok_3_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_3_0
  have rf3 : RF mm TT true RL3 base.toFinset := rfe_3_0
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
    exact ⟨(exN_ok 1 J0L_g0 (item_r0_ex0)), (exN_ok 1 J0L_g1 (item_r0_ex1)), item_r0_g2, item_r0_g3⟩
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
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9670787 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hM, _, hs, hR⟩
  exact PEqualNP.Outside.V_meta_123619__k10.Inf.lowR C.size (by omega) (PEqualNP.Outside.V_meta_123619__k10.Inf.bridge C hM hR)

end PEqualNP.Outside.V_meta_123619__k10

theorem PEqualNP.Outside.V_meta_123619__k10 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9670787 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9670787 (5 * i.val + j.val)) C →
  10 ≤ C.size) :=
  ⟨PEqualNP.Outside.V_meta_123619__k10.sup_main, fun C h1 h2 h3 => by
    by_contra h
    exact PEqualNP.Outside.V_meta_123619__k10.inf_main ⟨C, h1, h2, by omega, h3⟩⟩
