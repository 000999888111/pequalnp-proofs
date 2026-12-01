import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123663__k10

namespace Sup

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.and, [7, 12]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [15, 18]⟩], 19⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739395 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.V_meta_123663__k10.Sup.C0, PEqualNP.Outside.V_meta_123663__k10.Sup.m0, PEqualNP.Outside.V_meta_123663__k10.Sup.r0, by decide, ?_⟩
  intro u v
  rw [PEqualNP.Outside.V_meta_123663__k10.Sup.eval_eq_outM u v]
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

def TAB : ℕ := 9739395
def AF (i : Fin 5) (j : Fin 5) : Bool := Nat.testBit TAB (5 * i.val + j.val)
def mm : ℕ := 2 ^ 25 - 1
def TT : ℕ := TAB
def ones : List ℕ := (List.range 25).filter fun p => TAB.testBit p
def zers : ℕ := mm ^^^ TT
def xs : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]
def base : List ℕ := xs ++ [0, mm]

def RL0 : List (ℕ × ℕ) := [(327690, 3), (12583296, 3), (5243040, 3), (165, 3), (393600, 3), (10485770, 3), (164000, 3), (337920, 3), (198, 3), (12595200, 3), (10496000, 3), (405504, 3), (26240800, 4), (845600, 4), (15138830, 4)]
def RL1 : List (ℕ × ℕ) := [(710304, 5), (23254, 5), (22042272, 5), (13645216, 6), (473102, 6), (439712, 6), (14694414, 6), (7340263, 6), (13631917, 6), (371723, 5), (14070784, 5), (11545611, 5), (15153152, 4)]
def RL2 : List (ℕ × ℕ) := [(15729135, 7), (30439328, 7), (980896, 7), (15744015, 7), (506895, 7), (15153166, 7), (14071200, 7)]
def RL3 : List (ℕ × ℕ) := [(31389600, 8), (16235535, 8)]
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

def ones_lit_0_0 : List ℕ := [1, 18]
def RL_lit_0_0 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_0 : List ℕ := [10, 327680, 65538, 262152, 0, 327690]
def EJ_0_0 := exN 327690 262146 ones_lit_0_0 65544 RL_lit_0_0 0
  ((jobs0N ones_lit_0_0 65544 327690 RL_lit_0_0 bz_lit_0_0 3).filter
    fun j => !(skipJ 327690 262146 ones_lit_0_0 65544 RL_lit_0_0 j))
def ones_lit_0_1 : List ℕ := [7, 23]
def RL_lit_0_1 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_1 : List ℕ := [384, 12582912, 4194432, 8388864, 0, 12583296]
def EJ_0_1 := exN 12583296 8388736 ones_lit_0_1 4194560 RL_lit_0_1 0
  ((jobs0N ones_lit_0_1 4194560 12583296 RL_lit_0_1 bz_lit_0_1 3).filter
    fun j => !(skipJ 12583296 8388736 ones_lit_0_1 4194560 RL_lit_0_1 j))
def ones_lit_0_2 : List ℕ := [7, 20]
def RL_lit_0_2 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_2 : List ℕ := [160, 5242880, 1048608, 4194432, 0, 5243040]
def EJ_0_2 := exN 5243040 1048704 ones_lit_0_2 4194336 RL_lit_0_2 0
  ((jobs0N ones_lit_0_2 4194336 5243040 RL_lit_0_2 bz_lit_0_2 3).filter
    fun j => !(skipJ 5243040 1048704 ones_lit_0_2 4194336 RL_lit_0_2 j))
def ones_lit_0_3 : List ℕ := [0, 7]
def RL_lit_0_3 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_3 : List ℕ := [5, 160, 33, 132, 0, 165]
def EJ_0_3 := exN 165 129 ones_lit_0_3 36 RL_lit_0_3 0
  ((jobs0N ones_lit_0_3 36 165 RL_lit_0_3 bz_lit_0_3 3).filter
    fun j => !(skipJ 165 129 ones_lit_0_3 36 RL_lit_0_3 j))
def ones_lit_0_4 : List ℕ := [7, 18]
def RL_lit_0_4 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_4 : List ℕ := [384, 393216, 131200, 262400, 0, 393600]
def EJ_0_4 := exN 393600 262272 ones_lit_0_4 131328 RL_lit_0_4 0
  ((jobs0N ones_lit_0_4 131328 393600 RL_lit_0_4 bz_lit_0_4 3).filter
    fun j => !(skipJ 393600 262272 ones_lit_0_4 131328 RL_lit_0_4 j))
def ones_lit_0_5 : List ℕ := [1, 23]
def RL_lit_0_5 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_5 : List ℕ := [10, 10485760, 2097154, 8388616, 0, 10485770]
def EJ_0_5 := exN 10485770 8388610 ones_lit_0_5 2097160 RL_lit_0_5 0
  ((jobs0N ones_lit_0_5 2097160 10485770 RL_lit_0_5 bz_lit_0_5 3).filter
    fun j => !(skipJ 10485770 8388610 ones_lit_0_5 2097160 RL_lit_0_5 j))
def ones_lit_0_6 : List ℕ := [7, 15]
def RL_lit_0_6 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_6 : List ℕ := [160, 163840, 32800, 131200, 0, 164000]
def EJ_0_6 := exN 164000 32896 ones_lit_0_6 131104 RL_lit_0_6 0
  ((jobs0N ones_lit_0_6 131104 164000 RL_lit_0_6 bz_lit_0_6 3).filter
    fun j => !(skipJ 164000 32896 ones_lit_0_6 131104 RL_lit_0_6 j))
def ones_lit_0_7 : List ℕ := [11, 18]
def RL_lit_0_7 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_7 : List ℕ := [10240, 327680, 67584, 270336, 0, 337920]
def EJ_0_7 := exN 337920 264192 ones_lit_0_7 73728 RL_lit_0_7 0
  ((jobs0N ones_lit_0_7 73728 337920 RL_lit_0_7 bz_lit_0_7 3).filter
    fun j => !(skipJ 337920 264192 ones_lit_0_7 73728 RL_lit_0_7 j))
def ones_lit_0_8 : List ℕ := [1, 7]
def RL_lit_0_8 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_8 : List ℕ := [6, 192, 66, 132, 0, 198]
def EJ_0_8 := exN 198 130 ones_lit_0_8 68 RL_lit_0_8 0
  ((jobs0N ones_lit_0_8 68 198 RL_lit_0_8 bz_lit_0_8 3).filter
    fun j => !(skipJ 198 130 ones_lit_0_8 68 RL_lit_0_8 j))
def ones_lit_0_9 : List ℕ := [12, 23]
def RL_lit_0_9 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_9 : List ℕ := [12288, 12582912, 4198400, 8396800, 0, 12595200]
def EJ_0_9 := exN 12595200 8392704 ones_lit_0_9 4202496 RL_lit_0_9 0
  ((jobs0N ones_lit_0_9 4202496 12595200 RL_lit_0_9 bz_lit_0_9 3).filter
    fun j => !(skipJ 12595200 8392704 ones_lit_0_9 4202496 RL_lit_0_9 j))
def ones_lit_0_10 : List ℕ := [11, 23]
def RL_lit_0_10 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_10 : List ℕ := [10240, 10485760, 2099200, 8396800, 0, 10496000]
def EJ_0_10 := exN 10496000 8390656 ones_lit_0_10 2105344 RL_lit_0_10 0
  ((jobs0N ones_lit_0_10 2105344 10496000 RL_lit_0_10 bz_lit_0_10 3).filter
    fun j => !(skipJ 10496000 8390656 ones_lit_0_10 2105344 RL_lit_0_10 j))
def ones_lit_0_11 : List ℕ := [12, 18]
def RL_lit_0_11 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_11 : List ℕ := [12288, 393216, 135168, 270336, 0, 405504]
def EJ_0_11 := exN 405504 266240 ones_lit_0_11 139264 RL_lit_0_11 0
  ((jobs0N ones_lit_0_11 139264 405504 RL_lit_0_11 bz_lit_0_11 3).filter
    fun j => !(skipJ 405504 266240 ones_lit_0_11 139264 RL_lit_0_11 j))
def ones_lit_0_12 : List ℕ := [10, 20, 23]
def RL_lit_0_12 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_12 : List ℕ := [800, 25600, 26214400, 1049632, 8397056, 16794112, 0, 26240800]
def EJ_0_12 := exN 26240800 9438208 ones_lit_0_12 16802592 RL_lit_0_12 0
  ((jobs0N ones_lit_0_12 16802592 26240800 RL_lit_0_12 bz_lit_0_12 4).filter
    fun j => !(skipJ 26240800 9438208 ones_lit_0_12 16802592 RL_lit_0_12 j))
def ones_lit_0_13 : List ℕ := [10, 15, 18]
def RL_lit_0_13 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_13 : List ℕ := [800, 25600, 819200, 33824, 270592, 541184, 0, 845600]
def EJ_0_13 := exN 845600 295936 ones_lit_0_13 549664 RL_lit_0_13 0
  ((jobs0N ones_lit_0_13 549664 845600 RL_lit_0_13 bz_lit_0_13 4).filter
    fun j => !(skipJ 845600 295936 ones_lit_0_13 549664 RL_lit_0_13 j))
def ones_lit_0_14 : List ℕ := [1, 18, 23]
def RL_lit_0_14 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_14 : List ℕ := [14, 458752, 14680064, 2162690, 4325380, 8650760, 0, 15138830]
def EJ_0_14 := exN 15138830 8650754 ones_lit_0_14 6488076 RL_lit_0_14 0
  ((jobs0N ones_lit_0_14 6488076 15138830 RL_lit_0_14 bz_lit_0_14 4).filter
    fun j => !(skipJ 15138830 8650754 ones_lit_0_14 6488076 RL_lit_0_14 j))
def ones_lit_1_0 : List ℕ := [7, 10, 12, 15]
def RL_lit_1_0 : List (ℕ × ℕ) := [(164000, 3)]
def bz_lit_1_0 : List ℕ := [672, 21504, 688128, 33824, 135296, 541184, 0, 710304]
def EJ_1_0 := exN 710304 38016 ones_lit_1_0 672288 RL_lit_1_0 0
  ((jobs0N ones_lit_1_0 672288 710304 RL_lit_1_0 bz_lit_1_0 5).filter
    fun j => !(skipJ 710304 38016 ones_lit_1_0 672288 RL_lit_1_0 j))
def ones_lit_1_1 : List ℕ := [1, 7, 11, 12]
def RL_lit_1_1 : List (ℕ × ℕ) := [(198, 3)]
def bz_lit_1_1 : List ℕ := [22, 704, 22528, 2114, 4228, 16912, 0, 23254]
def EJ_1_1 := exN 23254 6274 ones_lit_1_1 16980 RL_lit_1_1 0
  ((jobs0N ones_lit_1_1 16980 23254 RL_lit_1_1 bz_lit_1_1 5).filter
    fun j => !(skipJ 23254 6274 ones_lit_1_1 16980 RL_lit_1_1 j))
def ones_lit_1_2 : List ℕ := [7, 10, 12, 20]
def RL_lit_1_2 : List (ℕ × ℕ) := [(5243040, 3)]
def bz_lit_1_2 : List ℕ := [672, 21504, 22020096, 1049632, 4198528, 16794112, 0, 22042272]
def EJ_1_2 := exN 22042272 1053824 ones_lit_1_2 20988448 RL_lit_1_2 0
  ((jobs0N ones_lit_1_2 20988448 22042272 RL_lit_1_2 bz_lit_1_2 5).filter
    fun j => !(skipJ 22042272 1053824 ones_lit_1_2 20988448 RL_lit_1_2 j))
def ones_lit_1_3 : List ℕ := [7, 10, 12, 20, 23]
def RL_lit_1_3 : List (ℕ × ℕ) := [(12583296, 3), (5243040, 3), (12595200, 3)]
def bz_lit_1_3 : List ℕ := [416, 13312, 13631488, 1049632, 4198528, 8397056, 0, 13645216]
def EJ_1_3 := exN 13645216 9442432 ones_lit_1_3 4202784 RL_lit_1_3 0
  ((jobs0N ones_lit_1_3 4202784 13645216 RL_lit_1_3 bz_lit_1_3 6).filter
    fun j => !(skipJ 13645216 9442432 ones_lit_1_3 4202784 RL_lit_1_3 j))
def ones_lit_1_4 : List ℕ := [1, 11, 12, 18]
def RL_lit_1_4 : List (ℕ × ℕ) := [(327690, 3), (337920, 3), (405504, 3)]
def bz_lit_1_4 : List ℕ := [14, 14336, 458752, 67586, 135172, 270344, 0, 473102]
def EJ_1_4 := exN 473102 268290 ones_lit_1_4 204812 RL_lit_1_4 0
  ((jobs0N ones_lit_1_4 204812 473102 RL_lit_1_4 bz_lit_1_4 6).filter
    fun j => !(skipJ 473102 268290 ones_lit_1_4 204812 RL_lit_1_4 j))
def ones_lit_1_5 : List ℕ := [7, 10, 12, 15, 18]
def RL_lit_1_5 : List (ℕ × ℕ) := [(393600, 3), (164000, 3), (405504, 3)]
def bz_lit_1_5 : List ℕ := [416, 13312, 425984, 33824, 135296, 270592, 0, 439712]
def EJ_1_5 := exN 439712 300160 ones_lit_1_5 139552 RL_lit_1_5 0
  ((jobs0N ones_lit_1_5 139552 439712 RL_lit_1_5 bz_lit_1_5 6).filter
    fun j => !(skipJ 439712 300160 ones_lit_1_5 139552 RL_lit_1_5 j))
def ones_lit_1_6 : List ℕ := [1, 11, 12, 23]
def RL_lit_1_6 : List (ℕ × ℕ) := [(10485770, 3), (12595200, 3), (10496000, 3)]
def bz_lit_1_6 : List ℕ := [14, 14336, 14680064, 2099202, 4198404, 8396808, 0, 14694414]
def EJ_1_6 := exN 14694414 8394754 ones_lit_1_6 6299660 RL_lit_1_6 0
  ((jobs0N ones_lit_1_6 6299660 14694414 RL_lit_1_6 bz_lit_1_6 6).filter
    fun j => !(skipJ 14694414 8394754 ones_lit_1_6 6299660 RL_lit_1_6 j))
def ones_lit_1_7 : List ℕ := [0, 1, 7, 20]
def RL_lit_1_7 : List (ℕ × ℕ) := [(5243040, 3), (165, 3), (198, 3)]
def bz_lit_1_7 : List ℕ := [7, 224, 7340032, 1048609, 2097218, 4194436, 0, 7340263]
def EJ_1_7 := exN 7340263 1048707 ones_lit_1_7 6291556 RL_lit_1_7 0
  ((jobs0N ones_lit_1_7 6291556 7340263 RL_lit_1_7 bz_lit_1_7 6).filter
    fun j => !(skipJ 7340263 1048707 ones_lit_1_7 6291556 RL_lit_1_7 j))
def ones_lit_1_8 : List ℕ := [0, 7, 20, 23]
def RL_lit_1_8 : List (ℕ × ℕ) := [(12583296, 3), (5243040, 3), (165, 3)]
def bz_lit_1_8 : List ℕ := [13, 416, 13631488, 1048609, 4194436, 8388872, 0, 13631917]
def EJ_1_8 := exN 13631917 9437313 ones_lit_1_8 4194604 RL_lit_1_8 0
  ((jobs0N ones_lit_1_8 4194604 13631917 RL_lit_1_8 bz_lit_1_8 6).filter
    fun j => !(skipJ 13631917 9437313 ones_lit_1_8 4194604 RL_lit_1_8 j))
def ones_lit_1_9 : List ℕ := [0, 1, 10, 11, 15, 18]
def RL_lit_1_9 : List (ℕ × ℕ) := [(327690, 3), (337920, 3)]
def bz_lit_1_9 : List ℕ := [11, 11264, 360448, 33793, 67586, 270344, 0, 371723]
def EJ_1_9 := exN 371723 297987 ones_lit_1_9 73736 RL_lit_1_9 0
  ((jobs0N ones_lit_1_9 73736 371723 RL_lit_1_9 bz_lit_1_9 5).filter
    fun j => !(skipJ 371723 297987 ones_lit_1_9 73736 RL_lit_1_9 j))
def ones_lit_1_10 : List ℕ := [10, 12, 15, 18, 20, 23]
def RL_lit_1_10 : List (ℕ × ℕ) := [(12595200, 3), (405504, 3)]
def bz_lit_1_10 : List ℕ := [13312, 425984, 13631488, 1082368, 4329472, 8658944, 0, 14070784]
def EJ_1_10 := exN 14070784 9737216 ones_lit_1_10 4333568 RL_lit_1_10 0
  ((jobs0N ones_lit_1_10 4333568 14070784 RL_lit_1_10 bz_lit_1_10 5).filter
    fun j => !(skipJ 14070784 9737216 ones_lit_1_10 4333568 RL_lit_1_10 j))
def ones_lit_1_11 : List ℕ := [0, 1, 10, 11, 20, 23]
def RL_lit_1_11 : List (ℕ × ℕ) := [(10485770, 3), (10496000, 3)]
def bz_lit_1_11 : List ℕ := [11, 11264, 11534336, 1049601, 2099202, 8396808, 0, 11545611]
def EJ_1_11 := exN 11545611 9440259 ones_lit_1_11 2105352 RL_lit_1_11 0
  ((jobs0N ones_lit_1_11 2105352 11545611 RL_lit_1_11 bz_lit_1_11 5).filter
    fun j => !(skipJ 11545611 9440259 ones_lit_1_11 2105352 RL_lit_1_11 j))
def ones_lit_1_12 : List ℕ := [11, 12, 18, 23]
def RL_lit_1_12 : List (ℕ × ℕ) := [(337920, 3)]
def bz_lit_1_12 : List ℕ := [14336, 458752, 14680064, 2164736, 4329472, 8658944, 0, 15153152]
def EJ_1_12 := exN 15153152 8656896 ones_lit_1_12 6496256 RL_lit_1_12 0
  ((jobs0N ones_lit_1_12 6496256 15153152 RL_lit_1_12 bz_lit_1_12 4).filter
    fun j => !(skipJ 15153152 8656896 ones_lit_1_12 6496256 RL_lit_1_12 j))
def ones_lit_2_0 : List ℕ := [0, 1, 7, 20, 23]
def RL_lit_2_0 : List (ℕ × ℕ) := [(7340263, 6), (13631917, 6)]
def bz_lit_2_0 : List ℕ := [15, 480, 15728640, 1048609, 2097218, 4194436, 8388872, 0, 15729135]
def EJ_2_0 := exN 15729135 9437315 ones_lit_2_0 6291820 RL_lit_2_0 0
  ((jobs0N ones_lit_2_0 6291820 15729135 RL_lit_2_0 bz_lit_2_0 7).filter
    fun j => !(skipJ 15729135 9437315 ones_lit_2_0 6291820 RL_lit_2_0 j))
def ones_lit_2_1 : List ℕ := [7, 10, 12, 20, 23]
def RL_lit_2_1 : List (ℕ × ℕ) := [(26240800, 4), (22042272, 5), (13645216, 6)]
def bz_lit_2_1 : List ℕ := [928, 29696, 30408704, 1049632, 4198528, 8397056, 16794112, 0, 30439328]
def EJ_2_1 := exN 30439328 9442432 ones_lit_2_1 20996896 RL_lit_2_1 0
  ((jobs0N ones_lit_2_1 20996896 30439328 RL_lit_2_1 bz_lit_2_1 7).filter
    fun j => !(skipJ 30439328 9442432 ones_lit_2_1 20996896 RL_lit_2_1 j))
def ones_lit_2_2 : List ℕ := [7, 10, 12, 15, 18]
def RL_lit_2_2 : List (ℕ × ℕ) := [(845600, 4), (710304, 5), (439712, 6)]
def bz_lit_2_2 : List ℕ := [928, 29696, 950272, 33824, 135296, 270592, 541184, 0, 980896]
def EJ_2_2 := exN 980896 300160 ones_lit_2_2 680736 RL_lit_2_2 0
  ((jobs0N ones_lit_2_2 680736 980896 RL_lit_2_2 bz_lit_2_2 7).filter
    fun j => !(skipJ 980896 300160 ones_lit_2_2 680736 RL_lit_2_2 j))
def ones_lit_2_3 : List ℕ := [0, 1, 10, 11, 12, 20, 23]
def RL_lit_2_3 : List (ℕ × ℕ) := [(14694414, 6), (11545611, 5)]
def bz_lit_2_3 : List ℕ := [15, 15360, 15728640, 1049601, 2099202, 4198404, 8396808, 0, 15744015]
def EJ_2_3 := exN 15744015 9444355 ones_lit_2_3 6299660 RL_lit_2_3 0
  ((jobs0N ones_lit_2_3 6299660 15744015 RL_lit_2_3 bz_lit_2_3 7).filter
    fun j => !(skipJ 15744015 9444355 ones_lit_2_3 6299660 RL_lit_2_3 j))
def ones_lit_2_4 : List ℕ := [0, 1, 10, 11, 12, 15, 18]
def RL_lit_2_4 : List (ℕ × ℕ) := [(473102, 6), (371723, 5)]
def bz_lit_2_4 : List ℕ := [15, 15360, 491520, 33793, 67586, 135172, 270344, 0, 506895]
def EJ_2_4 := exN 506895 302083 ones_lit_2_4 204812 RL_lit_2_4 0
  ((jobs0N ones_lit_2_4 204812 506895 RL_lit_2_4 bz_lit_2_4 7).filter
    fun j => !(skipJ 506895 302083 ones_lit_2_4 204812 RL_lit_2_4 j))
def ones_lit_2_5 : List ℕ := [1, 11, 12, 18, 23]
def RL_lit_2_5 : List (ℕ × ℕ) := [(15138830, 4), (473102, 6), (14694414, 6), (15153152, 4)]
def bz_lit_2_5 : List ℕ := [14, 14336, 458752, 14680064, 2164738, 4329476, 8658952, 0, 15153166]
def EJ_2_5 := exN 15153166 8656898 ones_lit_2_5 6496268 RL_lit_2_5 0
  ((jobs0N ones_lit_2_5 6496268 15153166 RL_lit_2_5 bz_lit_2_5 7).filter
    fun j => !(skipJ 15153166 8656898 ones_lit_2_5 6496268 RL_lit_2_5 j))
def ones_lit_2_6 : List ℕ := [7, 10, 12, 15, 18, 20, 23]
def RL_lit_2_6 : List (ℕ × ℕ) := [(12583296, 3), (5243040, 3), (13645216, 6), (439712, 6), (14070784, 5)]
def bz_lit_2_6 : List ℕ := [416, 13312, 425984, 13631488, 1082400, 4329600, 8659200, 0, 14071200]
def EJ_2_6 := exN 14071200 9737344 ones_lit_2_6 4333856 RL_lit_2_6 0
  ((jobs0N ones_lit_2_6 4333856 14071200 RL_lit_2_6 bz_lit_2_6 7).filter
    fun j => !(skipJ 14071200 9737344 ones_lit_2_6 4333856 RL_lit_2_6 j))
def ones_lit_3_0 : List ℕ := [7, 10, 12, 15, 18, 20, 23]
def RL_lit_3_0 : List (ℕ × ℕ) := [(30439328, 7), (980896, 7), (14071200, 7)]
def bz_lit_3_0 : List ℕ := [928, 29696, 950272, 30408704, 1082400, 4329600, 8659200, 17318400, 0, 31389600]
def JL_3_0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_3_0 21652256 31389600 RL_lit_3_0 bz_lit_3_0 8).filter
    fun j => !(skipJ 31389600 9737344 ones_lit_3_0 21652256 RL_lit_3_0 j)
def JL_3_0_g0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 1, [928, 29696, 1082400, 4329600, 8659200], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_0.map fun _ => 0))]
def JL_3_0_g1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 2, [928, 29696, 1082400, 4329600, 8659200], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_0.map fun _ => 0)), (7, 3, [928, 29696, 1082400, 4329600, 8659200], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_0.map fun _ => 0))]
def JL_3_0_lit : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (JL_3_0_g0 ++ JL_3_0_g1)
set_option maxHeartbeats 0 in
theorem JL_3_0_eq : JL_3_0 = JL_3_0_lit := eq_of_jobsEq (by decide +kernel)
def ones_lit_3_1 : List ℕ := [0, 1, 10, 11, 12, 15, 18, 20, 23]
def RL_lit_3_1 : List (ℕ × ℕ) := [(15744015, 7), (506895, 7), (15153166, 7)]
def bz_lit_3_1 : List ℕ := [15, 15360, 491520, 15728640, 1082369, 2164738, 4329476, 8658952, 0, 16235535]
def JL_3_1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_3_1 6496268 16235535 RL_lit_3_1 bz_lit_3_1 8).filter
    fun j => !(skipJ 16235535 9739267 ones_lit_3_1 6496268 RL_lit_3_1 j)
def JL_3_1_g0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 1, [15, 15360, 2164738, 4329476, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_1.map fun _ => 0))]
def JL_3_1_g1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 2, [15, 15360, 2164738, 4329476, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_1.map fun _ => 0)), (7, 3, [15, 15360, 2164738, 4329476, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_1.map fun _ => 0))]
def JL_3_1_lit : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (JL_3_1_g0 ++ JL_3_1_g1)
set_option maxHeartbeats 0 in
theorem JL_3_1_eq : JL_3_1 = JL_3_1_lit := eq_of_jobsEq (by decide +kernel)
def mm_lit : ℕ := 33554431
def zers_lit_r : ℕ := 23815036
def ones_lit_r : List ℕ := [0, 1, 7, 10, 11, 12, 15, 18, 20, 23]
def RR_lit_r : List (ℕ × ℕ) := [(327690, 3), (12583296, 3), (5243040, 3), (165, 3), (393600, 3), (10485770, 3), (164000, 3), (337920, 3), (198, 3), (12595200, 3), (10496000, 3), (405504, 3), (26240800, 4), (845600, 4), (15138830, 4), (710304, 5), (23254, 5), (22042272, 5), (13645216, 6), (473102, 6), (439712, 6), (14694414, 6), (7340263, 6), (13631917, 6), (371723, 5), (14070784, 5), (11545611, 5), (15153152, 4), (15729135, 7), (30439328, 7), (980896, 7), (15744015, 7), (506895, 7), (15153166, 7), (14071200, 7), (31389600, 8), (16235535, 8)]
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
theorem item_e_0_0 : EJ_0_0.all (sJ 327690 262146 ones_lit_0_0 65544 RL_lit_0_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_1 : EJ_0_1.all (sJ 12583296 8388736 ones_lit_0_1 4194560 RL_lit_0_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_2 : EJ_0_2.all (sJ 5243040 1048704 ones_lit_0_2 4194336 RL_lit_0_2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_3 : EJ_0_3.all (sJ 165 129 ones_lit_0_3 36 RL_lit_0_3) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_4 : EJ_0_4.all (sJ 393600 262272 ones_lit_0_4 131328 RL_lit_0_4) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_5 : EJ_0_5.all (sJ 10485770 8388610 ones_lit_0_5 2097160 RL_lit_0_5) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_6 : EJ_0_6.all (sJ 164000 32896 ones_lit_0_6 131104 RL_lit_0_6) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_7 : EJ_0_7.all (sJ 337920 264192 ones_lit_0_7 73728 RL_lit_0_7) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_8 : EJ_0_8.all (sJ 198 130 ones_lit_0_8 68 RL_lit_0_8) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_9 : EJ_0_9.all (sJ 12595200 8392704 ones_lit_0_9 4202496 RL_lit_0_9) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_10 : EJ_0_10.all (sJ 10496000 8390656 ones_lit_0_10 2105344 RL_lit_0_10) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_11 : EJ_0_11.all (sJ 405504 266240 ones_lit_0_11 139264 RL_lit_0_11) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_12 : EJ_0_12.all (sJ 26240800 9438208 ones_lit_0_12 16802592 RL_lit_0_12) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_13 : EJ_0_13.all (sJ 845600 295936 ones_lit_0_13 549664 RL_lit_0_13) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_14 : EJ_0_14.all (sJ 15138830 8650754 ones_lit_0_14 6488076 RL_lit_0_14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_0 : EJ_1_0.all (sJ 710304 38016 ones_lit_1_0 672288 RL_lit_1_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_1 : EJ_1_1.all (sJ 23254 6274 ones_lit_1_1 16980 RL_lit_1_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_2 : EJ_1_2.all (sJ 22042272 1053824 ones_lit_1_2 20988448 RL_lit_1_2) = true := by decide +kernel

def TR_item_e_1_3 : List ℕ := [7289831747349792,346530029248226643,7290222913907809,7364980445055073,21645772221477698,10898348939652241,346496517003036818,353556829618868929,346494805148132451,79203748358633475,353708717920473605,79240528073687376,21719188803750725,7293043852249920,79206567503570017,264201181263365,678182173451755486,263426577187306,25436538835130978,346651316113914050,353558391184562740,353573454641283409,7327018647092788,349911546846511201,346533528819677232,21717619164362782,349986663014695201,371555945204184624,115460893785600,151345606981271089,371532918912491350,7327403953574448,159305299970761825,151379486954994001,151381451063632997,7289831553785669,37646134301491347,371517591186782497,159305406944200802,21717260230906704,530259512269105248,10933956559508019,350137745225791536,347926428121181281,3644627370108051,21717623029741153,678220495333991522,21868296050885095,7289048777656465,14615695999724641,353708680677996286,14505676065580131,7364976369942722,10896779429913601,14578892372026466,7365375815427169,353706344424617569,7289056972528129,18111074753691793,7479258920119584,263023182277968,21869111293977794,21718422392684592,7443308886663025,264205513387107,25475655535369438,346454876520954096,25288564320723892,346454868367226928,21829565590299939,7440120991236290,7289835611858115,93640637453907649,368023758916396141,375274452561905809,360808305934570370,10822800675787584,353556462615787297,152650001793121,14540521017830497,357314066881132322,353716593318383810,25325741088174912,7477302111437040,349913895249070179,14580433767057648,7365759212676337,14542482116560994,94605778909219057,14581024742384737,14578892374243057,353633172919893603,10823298889093778,346493231222695156,18222609753556994,678146141370751491,353744699556328532,21830438927798832,79205307926252355,14692000891281221,14595472824726336,79206567504464066,21871124927548229,364490027329711395,36894522138651699,14579650880105763,21871124925272258,36894547361143299,350212138873501726,160282206284005106,79202992561445474,526877415757384517,364304477305506627,349951072083167425,151879728980881,21905868166456514,151341933856877762,159681027746419318,79206567545175696,353631211948555877,7364605289122082,346502697530720498,368061339529419267,57564855671998562,7329356683623949,57571117735191649,190226622007501,349966376286308496,678219338320459873,353632369821568234,679091681108441282,349914258947194090,14579662984165200,79219955922393890,18186594613650637,349913882848181833,14615673878642785,350116771780818579,11084030361801314,349913882943359857,368022201513855169,353632757038645488,7449595407876291,36669071588645712,14580042132464976,364527954474776064,79203758756097120,347252473875700229,14504518152308883,25475252053095939,14503719256510704,360770725279544929,75939822909313,368059370488823907,350175349257786241,353706356614053985,14655615542830369,357200567128608771,678182938972512771,21832708895862250,21871124967702627,18037095993925440,364605064397743393,353633539671263521,57561668032766977,14541691078517869,59513099382522004,7289843935896673,18260965072783922,3909100683340945,21717614960982046,36894514927122626,58536202298407011,59287656899589886,7290606227595075,7598213729695774,678191614366013182,381969581525495,94755970061973699,7598213729667073,7368270133737502,37645961298563905,21645666230012738,14503735563512929,76030]
set_option maxHeartbeats 0 in
theorem item_e_1_3_chk : chkJobsTN 13645216 9442432 ones_lit_1_3 4202784 RL_lit_1_3 false EJ_1_3 (decR (unp9 TR_item_e_1_3)) = true := by decide +kernel
theorem item_e_1_3 : EJ_1_3.all (sJ 13645216 9442432 ones_lit_1_3 4202784 RL_lit_1_3) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_3_chk

def TR_item_e_1_4 : List ℕ := [14579654958729408,14578089314872560,7365375815427169,14580454065988705,7289831620836866,360770733561111649,7289851836165217,7364197518280896,7326629517178561,14578093309004017,21829565718144097,15403124307207363,353708700937538782,7364984523674403,346418086518250178,10823324029752003,3758823333817682,346342933742340193,21906267828710401,21794333420077104,7328186711387233,124062545191718686,3647264040451587,360807535196061886,11047068925535331,3797549503423539,21680837492393758,350100171219576144,10971920270734896,7289831534114306,25250225369490674,21755990476966032,14653641749451555,349876401181360466,346494788667712658,21831905752418448,368174064806194512,3684449325544222,21754433115104353,7442098438136977,240290520643681,7289456675471043,357165346934596707,346419790432183634,7216635614630497,10823200367561950,346494401578022593,116322504352165155,371779051684775038,14655591506332894,353708700851718338,678108947976152067,371603399766885899,353707909941087454,21869487296171230,678266653287343395,18047361316580556,679317897167461201,3872722916239883,18149617631688195,25251395386397186,22853380163890370,678108169550928528,15403515685670411,14653234147595089,21719588207542369,115571060991599760,678108564751445281,21869495453399233,678182139989959971,679310070523804897,3872722745476609,681789104192351521,21869474260461803,14279862590696545,3796783096020496,347470863382757566,7291494642373491,94756068575138305,349911546721884382,21877403304416064,7329352691368126,349886486083553089,15403122185191250,10971928171423009,7291419514928976,21867129854295888,371516428207526448,349876401181364978,678333995212631090,678107382503915713,15854384086715628,150301898740560,14616049202675810,350137867253930641,360921399247779843,21718422391385330,227024392730208,678369235409160483,21869881949907467,116848533893410080,3871652099466384,346342933658732738,11048234994321506,7289835611858113,21719188674492001,360845095463110846,353594410016463361,10822435273507105,7214686788077617,11086618535313409,349911522555674112,371555945204203347,14576532035291326,371781383565625534,346418869402976354,14278677676111874,21793558856744450,14576532035733699,678108177617504354,93631146865146145,678333232839163394,371554379858884801,351828492094739283,346304967910841235,14277893675761200,25400510703747170,681715121266575168,7364976242540737,7289835611862530,18036321127773793,7448711193446590,364303694282660449,7289930311456894,94680923741945953,14576531953886305,371780600807835838,8200155412150273,364565155769173826,346418836913286145,14279083739901075,7254236651770370,94680820889187842,14560085927711233,346380106414634544,349884219333745392,7254207987632641,14579255424328850,10821650990441568,7327408197225598,14279075839190017,371517214832524802,14578093308119232,10972315599971427,353557237218522626,21718006384080578,7440895719622657,14579662729370114,189456220440914,7365768210888194,681865031784190563,14579259376453836,7364972418287954,678182523216030816,371516444643272929,371516807568623712,7327004378213234,678294074269408080,10858815677113650,681750744897955105,7290218796328242,10858432462672704,93630775690128720,7214695023200354,7365856630533313,678258947843381374,678107125784079553,7301580799887666,15406222596066526,14277526631959774,7365905552895074,76816093862014,7374345001059454,7440129266614561,678182922748625184,14278301317426369,21792767861597282,227889617651902,116848624940699422,26073190174]
set_option maxHeartbeats 0 in
theorem item_e_1_4_chk : chkJobsTN 473102 268290 ones_lit_1_4 204812 RL_lit_1_4 false EJ_1_4 (decR (unp9 TR_item_e_1_4)) = true := by decide +kernel
theorem item_e_1_4 : EJ_1_4.all (sJ 473102 268290 ones_lit_1_4 204812 RL_lit_1_4) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_4_chk

def TR_item_e_1_5 : List ℕ := [7289831747349792,346530029248226643,7290222913907809,7364980445055073,21645731452796738,10898348939652241,346496476234401938,353556829618868929,346494805148132451,79203747933960195,353708717920473605,79240528073687376,21719188803750725,7293043852249920,79206567503570017,264201181263365,678182173451708926,263426577187306,25436538835130978,346651316113914050,353558391184562740,353569500083700049,7327018647092788,349911546846511201,346533528395003952,21717619164362782,349986663014695201,371555945204184624,115460893785600,115276087263444529,371529005123542865,7327403953574448,123235821021570145,115310008005802321,115311972114441317,7289831549315909,37270369369129107,371517591186782497,123235927995009122,21717260230906704,530259512269105248,10933956559508019,350137744796694576,347550704382127201,3644627370108051,21717623029741153,678220495333991522,21868296050885095,7289048777656465,14615695575051361,353708680677996286,14505676065580131,7364976369942722,10896779429913601,14578892372026466,7365375815427169,353706344424617569,7289056972528129,18111074753691793,7479258920119584,263023182277968,21869111293977794,21718422392684592,7443308886663025,264205513387107,25475655535323358,346454876520954096,25288564320723892,346454868367226928,21829565590299939,7440120991236290,7289835611858115,93640637453907649,368023758916396141,375274452561905809,360808305934570370,10822800675787584,353556462615787297,152650001793121,14540521017830497,357314066881132322,353716593318383810,25325741083705152,7477302111437040,349913895249070179,14580433767057648,7365759212676337,14542482116560994,94605778909219057,14581024742384737,14578892374243057,353633172919893603,10823298889093778,346493231222695156,18222609753556994,678146141370751491,353744699556328047,21830438927798832,79205307926252355,14692000886857541,14591518262673216,79206567504464066,21871124927548229,364490027329711395,36894522138651699,14579650880105763,21871124925272258,36894547361143299,350212138873501726,123837003595759346,79202992561445474,526877415757384517,364304477305506627,349951072083167425,151879728980881,21905868166456514,115272454907686082,123611548797227633,79206567545175696,353631211948555877,7364605289122082,346502697530720498,368061339529419267,57564855671998562,7329356683623949,57571117735191649,190226622007501,349962462497360016,678219338320459873,353632369821568234,679091681108441282,349914258947194090,14579662984165200,79216001364810530,18186594613650637,349913882848181833,14615673878642785,350112817223235219,11083989593166434,349913882943359857,368022201513855169,353632757038645488,7449595407876291,36669071588645712,14580042132464976,364527954474776064,79203758756097120,347252473875700229,14504518152308883,25475252053095939,14503719256510704,360770725279544929,75939822909313,368059370488823907,350175349257786241,353706356614053985,14655615542830369,357200567128608771,678182938972512771,21832708895862250,21871124967702627,18037095993879360,364605064397743393,353633539671263521,57561668032766977,14541691078517869,59137375643467924,7289843935896673,18260965068360242,3909100683340945,21717614960982046,36894514927122626,58536202298407011,58911933160535806,7290606227595075,7598213729695774,678191614366013182,381969581525490,94755970061973699,7598213729667073,7368229365102622,37270237559509825,21645666230012738,14503735563512929,75550]
set_option maxHeartbeats 0 in
theorem item_e_1_5_chk : chkJobsTN 439712 300160 ones_lit_1_5 139552 RL_lit_1_5 false EJ_1_5 (decR (unp9 TR_item_e_1_5)) = true := by decide +kernel
theorem item_e_1_5 : EJ_1_5.all (sJ 439712 300160 ones_lit_1_5 139552 RL_lit_1_5) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_5_chk

def TR_item_e_1_6 : List ℕ := [14580437716519104,21867129852512496,7440520563237985,14579663069537377,7289831621712386,360770741629903969,7289843681544289,7439342266976448,7326629432243905,14578093308119377,14615669929190497,15403132460934338,353632765192391902,7440137509262114,346493231266070211,10822582465270466,3759614245325042,346342933742340193,14617227290167297,14579654872449072,7328186711387233,160507789073273086,3647264040442370,360807527042380990,11047068925535330,3797549503423539,14466941701717246,350100171133756656,10971920270734896,7289831534114307,18036321425925362,14542102840854672,14578497001640738,349875618423570674,346418861162112146,14618009962580112,368098911903762672,3683666482820350,14540529171539041,7366170932536465,244204314015841,7289456590536386,357164564176807010,346419831200818418,7215852855956065,10822417524837598,346419256830211777,152391983216412866,371779051684821118,14579664000732382,353632765277334722,678108165219247106,371607313555834859,353633556103908574,14579664000732382,678266653286458562,25265170895358156,679693620991459153,3872722916240363,18149617546753538,18036716838769155,16015208113096994,678108952222898832,15403515685670891,14578089399784273,14504909659914337,151640539940791440,678107781992761537,14579664004233409,678182139989959874,679685794262858977,3872722745477089,681789096038615233,14579650965022955,14279079832012897,3796783096020501,347846587036923070,7291494642373491,94756068575138305,349911538567272670,14588362766766912,7329352691414206,349890399876925249,15403122185191250,10971928170538177,7290628603403088,14578089315752784,371516428207526448,349875618423575282,678258067622086706,678107382503915713,16230107825769708,150301897855824,14616049202675810,350137908447238801,360846254929065986,14504518362876146,151871490307680,678294082507622594,14580058654469099,153293736496711872,3871693292774544,346342933659617475,11049017837055075,7289835611858209,14504510126863969,360920240210921662,353594418170199553,10822435698180289,7214686788086833,11086618535313409,349911522555674112,371555945204203347,14576532035291326,371781383565625534,346494022390333538,14278678100785155,14580445824695810,14576532035733794,678108960460237923,93631146865146145,678258079937616386,371554379858884801,351828492095624019,346304967910841235,14277893760695856,18187405825425506,681715121266575168,7440120990351553,7289835611862531,25250216917612129,7448711193446590,364304477040450145,7289930311456894,94680923741945953,14576540108498017,371780600807835838,8200155412150273,364565155769173827,346418836828342273,14279083739007123,7254236651770370,94680820889187843,21773981717549569,346380106415519280,349884219333745392,7254207987632641,21793151299101842,10821642836714592,7327408197225598,14279075839190017,371517214831630850,14578093309003968,10972315599971426,353557237218522626,14504110594242243,7365751056746497,21793558519208450,189448066713842,7365768210888194,681865806388253282,21793155165407436,7364972418287858,678182523216021600,371516436489545953,371516807483689056,7327004378259314,678294074269408080,10858815677113655,681750744897955009,7290218796328247,10858432462672704,93630775690119408,7214695023209570,7365856630524097,678258947843381374,678107166552705217,7305494588836151,22620118385904862,14277518478232798,7365946321520738,76816094746750,7374345001105534,7364984518803649,678182922748625088,14278301317417153,14578872071758946,151962112051390,153293828053618942,26497863934]
set_option maxHeartbeats 0 in
theorem item_e_1_6_chk : chkJobsTN 14694414 8394754 ones_lit_1_6 6299660 RL_lit_1_6 false EJ_1_6 (decR (unp9 TR_item_e_1_6)) = true := by decide +kernel
theorem item_e_1_6 : EJ_1_6.all (sJ 14694414 8394754 ones_lit_1_6 6299660 RL_lit_1_6) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_6_chk

def TR_item_e_1_7 : List ℕ := [7289839689606240,7216643683418256,10823208523485697,678182531369306258,360958187919882439,678220894654281554,7606041180171847,14502944567499409,22023656907250177,11009105173200387,367986569937546290,7290618369647617,10896779516622337,368060556857886913,7289831537224899,10896779430807553,14504530637703362,21830352382485600,353557604051762978,151640706963018530,25436521852609633,21793562978264258,25475663563278531,14616452602045634,18037112383512457,21755199565444944,18297762656412912,18035921935766115,21755982409933969,353556821293973282,76718462257249,25324974535044193,678106995285948195,21755211967669748,7289831535450816,346494805147713266,7255818391657008,364304114410595425,21867928917765121,353594830018756899,37645995688137361,371705460391692478,14576523799283902,678146153729181886,678334398611079361,364491584817638900,151342313090107582,14576529918292805,7289847886247715,7291419515808913,349874736976134241,349874736763355427,368136484274115217,357352817511112513,151344286460144690,357163785578152037,678144569405847602,357238926338467009,368134906362504483,349874736976134241,10823599900196353,360922588615669392,678182140162059459,360847451899017415,360772290923185490,25362942490322067,115473339348528,21829561726225150,360846628367284274,10896779431683168,14576519639264547,382601444707127811,357090601635790851,346494797036002032,382488348437987523,357129759909178709,14579663112903408,526841413014352898,678219316824960341,18147456894912481,346495192234753729,18073494355673328,18222617864372067,21867150237723650,364302536709547152,21719584215203811,21794337370008864,357089015736383230,7253832747253489,368290659152019696,36669071675400001,7289048862586513,7326621192702050,37645953265050721,11008725982886878,357088636712802816,350063373278099186,14503731530430288,392145788418241,151343100049946162,11010683130789989,7606041389839969,37645995688165155,360732374138898528,350040844277886049,10933956433887073,11009097062793218,7253429136427057,10821634767926881,14617231196267617,21793175548830817,16022254692022561,18110667194763458,265363131580560,14615665936386814,8808358902183986,151341921710327905,18222609795130486,349911538822001854,7214695027186418,11010682875985921,364489994712586752,386320343061086258,678333228637086913,368060558402600948,14654803574605632,10821634784916361,368096940332366161,7215481902523585,349931498954070601,349875684332863825,18111457936853232,14503743673869408,346382084202600961,25249426260894817,350025973828494529,153068314568795282,7289048862135074,349949889919263888,7252259076172946,346423537369207299,113508119517744,11083870688255809,7289835823323648,360851324998104865,7477701640519827,11011062111897698,10896771277956243,368059778090689776,18110683288544403,3758811317323923,349951047705326782,14505300910098674,14542865300160002,10822409372008035,151640551876773986,14428590813043393,7216252433888446,8808363047199840,14430149877086307,14504128573814881,75161315570497,21792784255727713,14507021176798174,57577379796809470,678258124321333061,57560886779001332,8808357543229634,14503735560840193,7215486023220190,7365010593936574,289]
set_option maxHeartbeats 0 in
theorem item_e_1_7_chk : chkJobsTN 7340263 1048707 ones_lit_1_7 6291556 RL_lit_1_7 false EJ_1_7 (decR (unp9 TR_item_e_1_7)) = true := by decide +kernel
theorem item_e_1_7 : EJ_1_7.all (sJ 7340263 1048707 ones_lit_1_7 6291556 RL_lit_1_7) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_7_chk

def TR_item_e_1_8 : List ℕ := [21719180518106208,357125422315714899,7326621194480833,151345606938338401,371517394213822277,3758028430800434,7289831577010418,37645953224352961,364339328104905694,172984791369812113,3758028388982594,346380905690452222,357202544322034654,37645969531806865,10860373038119902,10934343735473833,7328190700210320,18035530829346818,357277281341011198,357314101148713153,172983221946786865,7289052769133878,25361377060110531,7289835526928019,7440960652162657,21867134014301281,7403347808681473,364378512712015682,349989019401549411,7478492471530081,360921854310898369,7289827500621313,7289048777651760,172983625558051011,349874736823295830,346343106836500993,350138171875147875,678373528389309264,386093738840566871,25665853405897825,7289823552924963,21717639591128405,386321521529023779,21754836683915089,15027565465917219,14654016735952993,357200575703898672,7439733685665939,10821650988695331,21718214219202337,25286232354333795,357315805532455203,3834738611021136,349876697690903041,353862863324743777,371594756773393970,7403323260796417,346343716415651329,18035530471056481,371779463998154017,10821634597168273,57562458905539393,21719188629831269,7289831576577122,23443622299256979,14579658949764193,14579255297825425,3833556447568898,14616044913964798,187874187273363,346342941981453409,14579646676706401,7291413529242818,7289839730304097,7291413442981010,14540533291754593,227415770745026,368060540420381473,7291796624778339,15027388380043826,10858424298256126,25362151709299344,21719189230958883,25476442328245296,21867134101484592,353633556060103777,36669666896096546,14616044955509859,25326523742727411,353707122934803552,7254216267448659,368060540420381475,7290214760180929,353669546569402512,3833968082494561,346418086729706594,11047069540399106,190230654647858,357201736974729313,349874349460439041,349986663057618576,357201736975194865,364453612784138067,14580050329115184,346511202292205619,14578872117341377,351753351338880192,357125805393599569,349989418931507712,3834351305902273,151092765573266,346418086730148962,21793933930397282,25362159863054115,360846660982219873,346530025170469154,346381305187645443,14579263664769219,16097399524767794,25362538796335298,160282362728743107,368136484277668034,21905880481976883,151341546764505795,25361768482818262,21869890060741970,25401297707412530,10860788880811057,25401293419539745,349913892802745187,18186986036344515,18072328390442640,14616048907616546,160282181863964304,25436521892860419,368135689329999506,18147464962407938,350100970198124736,14542103012051233,7440133177165826,7364976198773856,11048247055922928,172984000456959073,7327416224448003,7458104245335554,10822421687957234,353593631463800929,346342954212467713,25326136525183681,10898348938758241,353557669025885377,16099745914123824,21831926092950817,21794337369123984,14655582337794339,228174108060961,7291413444736515,368096555350149123,10972725193829427,25625150191024416,14505349662572641,77688543004225,404054116369588034,151342712621899584,7382955420656837,11047863998850049,617579759370531,22241321282968318,18264258566277886,14429374080447742,37871399867378785,678181373558415170,172983992518232564,7365759044318019,276019393]
set_option maxHeartbeats 0 in
theorem item_e_1_8_chk : chkJobsTN 13631917 9437313 ones_lit_1_8 4194604 RL_lit_1_8 false EJ_1_8 (decR (unp9 TR_item_e_1_8)) = true := by decide +kernel
theorem item_e_1_8 : EJ_1_8.all (sJ 13631917 9437313 ones_lit_1_8 4194604 RL_lit_1_8) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_8_chk

set_option maxHeartbeats 0 in
theorem item_e_1_9 : EJ_1_9.all (sJ 371723 297987 ones_lit_1_9 73736 RL_lit_1_9) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_10 : EJ_1_10.all (sJ 14070784 9737216 ones_lit_1_10 4333568 RL_lit_1_10) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_11 : EJ_1_11.all (sJ 11545611 9440259 ones_lit_1_11 2105352 RL_lit_1_11) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_12 : EJ_1_12.all (sJ 15153152 8656896 ones_lit_1_12 6496256 RL_lit_1_12) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_2_0 : EJ_2_0.all (sJ 15729135 9437315 ones_lit_2_0 6291820 RL_lit_2_0) = true := by decide +kernel

def tc_e_2_1_0 : List ℕ := [3692464025296704,375310871141005342,37871387593864849,350213287788132382,37871782965192958,79241311403887153,357105127328340485,357317360733805107,57564961670453808,173021201878763734,349880403431978792,346659147461765374,95582558074369538,678108165429385777,349950673503369719,364340504368495870,361086938958249214,346659147676260913,18072703357033250,172987318769504450,173022742935392453,350028344654231144,371670007524258626,364308194969187986,678333987462302594,18073518812873495,346454901483370033,375274456681678992,59513498918875968,18072379115426451,21679327009974526,15047719884896259,364339721906606594,37645953225255938,357125829981808894,346492831901990449,37645969703035635,25440023878341121,57564961735035074,173023933462673110,347262653718001165,364565147955190320,172987294308323568,361086939041822312,364340504623274544,357126239279190914,3719681586192241,187878304396801,678143957103287518,357126596962007540,375274831582837726,57564880152698688,79241315077781110,375274831581467237,369568115532265346,57598840665317184,36669475153433110,368076260509176002,681977333065587454,681751116326910442,36894909567617095,375274831581067294,349987847099332657,93630376200420962,353632929198124246,36894547361125009,79206567547359793,357203706270128645,8873326039449746,681751687331119344,681750732755396074,349912702347098602,151875737049745,14579827075456222,36894547361162160,357426956204514526,681826832503607953,79206567547818060,364416415523274341,159681065283555985,349988620257741360,346531611746308659,16091139780039506,355144237702253424,681864615858304611,79206567545163852,57561272450049125,353865215547560566,678145753898832387,355144238132115946,159681027702178032,159681065284035458,361079111379875473,79206567504910896,364394208654185285,681750766214779537,371817798112494058,3719693767044144,14812113551432926,361079111381654018,21682407256427376,79202971964800657,346418136073640453,681826693720822417,360920627686361578,14580471049818772,681829029043011120,79204541474074090,678145753898827877,349911526769179114,225830041141442,346342534209746974,57561280603789872,36894897124692598,681826260938693374,14579663069998570,172987212835639540,347926428138525517,36669138683033425,357201765642392112,364339702255274640,357200982928410864,14582084449983025,346455255368514814,378843828085656384,93669893628770352,678490526091207286,357201753282637076,101969869495177777,349953093907531920,378843853304959728,364380885445202160,79240537974749233,14616048926389061,364320694636710772,3720068757080259,14812109474379265,3909112830743426,678145522194193150,357126589232953844,375274831581142270,93640727147645760,357352024226641942,349911559627483390,681826272999690434,14616065255326956,159305304220618996,357105127332842304,57598840874483760,678146924170105349,347926432238282218,7477306017117744,678146924131808112,14595366852644935,36669138683024208,350137132484645424,21871206505857312,346648967849396784,349987849637681712,8873326041219216,681751687331119344,681750732755414807,21680460216908276,10860805778406960,349876714039935216,357351272379825118,57560893302657218,378881400474574678,151343103921315700,678717521778281302,357354396961194055,350139720742654609,349911546726306624,681865048597741105,353746428652487143,346532748258714768,681865187211067536,346379723878644212,346380116442200112,346380123020306686,57560943155286576,678144172246553110,678726136569417799,93668348106945607,37645973564871181,678116469636854592,36669178092268615,37646060068722910,93636813356062750,79219955924140237,57564986143214413,93647771982913349,347926429994563597,346492827911831184,347926428164505936,349911534669990771,36669466876354417,7477302195081410,681750765959975425,346304965743683820,368528617263103824,3722812529734513,151380305591090691,94755981900672293,93630751270516225,94605852037948429,346419248421676034,346380131129283458,7327014319798321,25491355246485360,371553601048837920,14579663070931198,679765640697764738,371554389716613610,349911918148078224,357352837939611888,14595366871226928,360883055099263006,371628366795251520,57598850605234224,678715960504481398,349989406700913418,36669083647578675,349880313742313616,371628530358096432,349966376286769392,347252474775882385,357128158041557328,94755973705777248,375274831581499586,678110207559404352,57561660694741076,93634334640709453,79206649051548493,15414833545722061,679091681881700544,678488174184611050,987042380988503,36894686823505150,14429463771461662,679775810474486014,160282247897088778,37646019300014110,58310800486807294,151351787463451870,93640621149167429,79212805104706573,679093245684522829,37646020404137196,94605852037987294,79202744252422174,57571142202777421,79219955926987606,679775810399327053,678258077439080935,94605714529405162,36894687078235102,14431770431346910,159681204746461150,36894612590540830,159681131617721566,93631179976455934,14595407586874189,59287656821787458,94605853142211838,94605739244836894,94756002920407006,7595865453746398,93640621144717054,57567334416583501,172984000476487493,14595407586874189,1671954508357442,93631318589888542,94605672676276438,678266775421362142,58310940204290135,151343104085860606,94605673868015816,36669178347137278,93634440631225154,151343087780929357,37871430186387653,79204171154642974,172987212790231877,93640637456621389,678110183098195789,679769548674842708,58536210452134375,57571142195525374,95582562285238373,678262820869840706,37646133197341460,678107811206846686,679778159019376711,37645978714454506,57564961677729600,79204146458874725,57571142200095565,678335641817997125,36894685719233012,159681065283755230,14429464196134942,36894687078391006,58686549791222014,36894687078261982,36669113966666782,58686548432238622,679093245514773312,7595865715489268,57567203947240702,679093246210848968,36669112862451948,14578097554594558,172987318773642050,14431794891540694,94605853142211838,36669114221516830,94756068574896382,172993580835867456,151358913840337741,79206567522259798,57564855676504909,679093246621366373,679778159690006604,159305300957215978,37646060068649950,94756003175211262,679091679999193923,679091680440465911,679775810746006007,679775810734504423,94756068574701804,36669112862644990,679093245514653505,36669178516931820,94380245974555390,36669251900594398,36669178347108094,151341703254883294,679769548344926021,94755961919748599,678198634725908734,1669606489701607,678260603053568834,679775811428137450,679093245941889514,678500698977221866,679093245941889527,94755961905592807]
def tc_e_2_1_1 : List ℕ := [678185327842440958,14809761505328375,159681131617721566,159681204746461150,36894612590540830,93631179976455934,14595407586874189,679769548412110850,678258077453237015,678258059690392042,678715958142647063,678715956689911892,58686482956401140,58686548432238622,151358938301592384,79206567507200854,79209021781674824,151345606942946120,151345500944375638,678488173828153174,678717523651148551,57560943155291916,57564880137658181,7306367044801352,57564855679177537,79208932090678102,151345606942826312,8877240219875350,37646019300170494,678273909935873856,58536259361254476,678726132276862942,679101856015731959,678490522446479444,679091681881701607,678488174184611050,987042380988503,94605778909405150,36669112862489566,57560983924037854,8200937151746885,36669178347137278,79209021786098498,151345606942946125,151345500944375638,151343110125849430,151358938293657413,172987294319446853,678498351465609238,678488174181956842,679769548674842711,678490523137456618,37645978714455271,678335641817997120,79204953912312308,7606041224573773,678185327843400958,37645961377186279,7290003355186942,159681130683358462,94605713424627454,160282224115431166,172984840883620034,93631318589776918,678260578599373654,678185327842394903,16097398069378284,57578293016011006,678258075753013064,57561058241760023,347252473705812598,368293007213056656,37646352884814577,353862863238510334,14616045000198288,16099745913230067,357352813436930928,354466369897744944,350028214194618001,362354220130351152,361079111378976912,160507616022876819,79209021817871042,58686878279038760,93636723663622704,151379489921978902,681826289274915653,346346121509388775,18072328368739009,4994]
def TR_item_e_2_1 : List ℕ := [tc_e_2_1_0,tc_e_2_1_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_1_chk : chkJobsTN 30439328 9442432 ones_lit_2_1 20996896 RL_lit_2_1 false EJ_2_1 (decR (unp9 TR_item_e_2_1)) = true := by decide +kernel
theorem item_e_2_1 : EJ_2_1.all (sJ 30439328 9442432 ones_lit_2_1 20996896 RL_lit_2_1) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_1_chk

def tc_e_2_2_0 : List ℕ := [3692423256615744,375310871141005342,37495663854810769,350213287788132382,37496059226138398,79241311399463473,357101213539392005,357317319965170227,57564920901818928,136951722929572049,349880362663343912,346655233672816414,95206834335315458,678108165429385777,349950673498946034,364340504368495390,361083025169300254,346655233887312433,18072703357033250,136917799051677890,136953263986200773,350028303885596264,371669966755577666,364308154200553106,678333987457878914,18073518812873490,346454901483370033,375274456681678992,59137775179775808,18072378690753171,21679326585300766,15043806091524099,364339721906606594,37270229486201858,357125829981808414,346492831901990449,37270245963981555,25440023878341121,57564920966400194,136954454513481425,347258739929052685,364565147955190320,136917774590497008,361083025252873832,364340504623274544,357126238854517634,3719681586146161,187878304396801,678143916334606558,357126596957583855,375274831582837246,57564880148275008,79241315077781105,375274831581467237,369192391793211266,57598840665317184,36669475153433105,368072346720227522,681977333065541374,681751116326910442,36894909567616615,375274831581067294,349987846674659377,93630376200420962,353632888429489361,36894547361125009,79206567547359793,357203706270128645,8497602300395666,681751646562484464,681750732755396074,349912701922425322,151875737049745,14579786306775262,36894547361162160,357426915435833566,681826791734973073,79206567547817580,364416415523274341,123611586334364305,349988620257741360,346531611746308659,15715416040985426,354768513963199344,681864615858304611,79206567545163372,57561272450049125,353865215547560561,678145753898832387,354768514393061866,123611548752986352,123611586334843778,361079111379875473,79206567504910896,364390294860813125,681750766214779537,371817798112494058,3719693767044144,14812113551386846,361079111381654018,21682407256427376,79202971964800657,346418136073640453,681826693720822417,360920627686361578,14580471049818772,681829029043011120,79204541474074090,678145753898827877,349911526769179114,225830041141442,346342534209746974,57561280603789872,36894897124692593,681826260938647294,14579663069998570,136917733886447860,347550704395047757,36669138258360145,357201765642392112,364339702255274640,357200982928410864,14582084449983025,346455255368514334,378843828085656384,93669893628770352,678490526091207281,357201753282636591,101969869495177777,349953093907531920,378843853304959728,364380885445202160,79240537550075953,14616048921919301,364316740079127412,3720068757080259,14812109474379265,3909112830743426,678145481425512190,357126589228530159,375274831581141790,93640686379010880,357352023801968657,349911559627482910,681826272999690434,14616065255326956,123235825271427316,357101213543893824,57598840874483760,678146924170105349,347550708499228138,7477306017117744,678146924131762032,14591453063695975,36669138258350928,350137091716010544,21871165737222432,346648967844973104,349987849637681712,8497602302165136,681751646562484464,681750732755414802,21680459792234991,10860805778406960,349876714039935216,357351272379824638,57560893302657218,378881400470150993,115273624972077940,678717521778281297,357354396536520295,350139720742654609,349911546726306624,681865048597741105,353746387883852263,346532748258714768,681865146442432656,346379723878644207,346380116017526832,346380123020306206,57560943155286576,678144172246553105,678722222780468839,93668348106945127,37270249825817101,678116469632384832,36669178092268135,37270336329668830,93636772587427870,79216001366556877,57564945374579533,93643817420860229,347550705830836237,346492827911831184,347550704425451856,349911534669990771,36669466876354417,7477302195081410,681750765959975425,346304965743683820,368524703474155344,3722812529688433,115310826641899011,94755981900672293,93630751270516225,94605811269313549,346419248421676034,346380131129283458,7327013895125041,25487441457490800,371553601048837920,14579663070930718,679389916958710658,371554389291940330,349911918148078224,357352837939611888,14591453082278448,360883055099263006,371628366790827840,57598850180560944,678715960504481393,349989406700913418,36669083647578675,349880313742313616,371628489589461552,349962462497820912,347252474775882385,357128158041557328,94755973705777248,375274831581499586,678110207559404352,57561660694740591,93634334636285773,79206608282913613,15414833541298381,679091681452603584,678488174180187370,987042380988018,36894645630196510,14429463771461662,679396172946482974,123837045208843018,37270295560960030,58310800486807294,115282308514260190,93640621149167429,79212805104706573,679093245684522829,37270296240409836,94605811269351934,79202703483787294,57571142202731341,79216001369358161,679396172871324493,678258077014407655,94605714104731882,36894645884926462,14431770431346910,123611684603914750,36894612590540830,123611652243810526,93631179976455934,14591493797925709,58911933082733378,94605811948903198,94605738820163614,94756002920360446,7595865453746398,93640621144717054,57567293647948621,136914521522872133,14591493797925709,1292316980354882,93631277821253662,94605672671852753,678266775421315582,58310899010981490,115273625136622366,94605673438918856,36669178347136798,93634399862590274,115273608831737677,37495706022660293,79204171154642974,136917733836570437,93640637456621389,678110183098195789,679393824935788143,58536210452134375,57571142195525374,95206838546184293,678262820869840706,37270368689652495,678107811206846686,679398521486949991,37270254975400426,57564920909048640,79204146454451045,57571142200049485,678335641813527365,36894644950598127,123611586334517470,14429464196134942,36894645885036766,58686549366548254,36894645884953822,36669113541993502,58686548432238622,679093245514727232,7595865715489263,57567203947240222,679093246206425288,36669112862451948,14578097554548478,136917799055769410,14431794891540689,94605811948903198,36669113796843550,94756068574849822,136924061118040896,115285480329139021,79206567517836113,57564855676504909,679093246621366373,679398522162003564,123235822008024298,37270336329595390,94756003175164702,679091679999147843,679091680436042226,679396173213579762,679396173206501863,94756068574701804,36669112862598910,679093245514653505,36669178516931820,94380245974509310,36669211131959518,36669178347108094,115272183112382974,679393824601448261,94755961915324914,678194720936913694,1289968961699047,678260562284887874,679396173895711210,679093245941889514,678496785188273386,679093245941889522,94755961905592807]
def tc_e_2_2_1 : List ℕ := [678185327842440958,14809761505328370,123611652243810526,123611684603914750,36894612590540830,93631179976455934,14591493797925709,679393824673056770,678258077024140050,678258059690392042,678715957713550098,678715956689911407,58686482956401135,58686548432238622,115285504790347584,79206567507200849,79208981013039944,115276087225073480,115276021995183953,678488173828153169,678717523226475271,57560943155291916,57564880137658181,7302453255852872,57564855679177537,79208932090678097,115276087224999752,8501516480821265,37270295561070334,678269955378290496,58536259361253996,678722218487867902,679097942226783474,678490522446478959,679091681452604647,678488174180187370,987042380988018,94605778909358590,36669112862489086,57560983924037854,8200937151746885,36669178347136798,79208981017463618,115276087225073485,115276021995183953,115273631176657745,115285504786836293,136917774601620293,678494437251987473,678488174177533162,679393824935788146,678490523133032938,37270254975401191,678335641813527360,79204953912312303,7602127435579213,678185327843400478,37270237638132199,7289962586552062,123611651734166302,94605713424627454,123837021002512126,136915361934428354,93631277821142033,678260537830738769,678185327842394898,15717760541375724,57574338458381086,678258075748543304,57561017048451858,347252473705812593,368293007213056656,37270629145760497,353862863238510334,14616045000198288,15720108385227507,357352813436930928,354466369893321264,350028214194618001,361978496391297072,361079111378976912,124062413334631059,79208981049236162,58686878279038760,93636723663622704,115310010972787217,681826289274915653,346346121509388775,18072328368739009,4994]
def TR_item_e_2_2 : List ℕ := [tc_e_2_2_0,tc_e_2_2_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_2_chk : chkJobsTN 980896 300160 ones_lit_2_2 680736 RL_lit_2_2 false EJ_2_2 (decR (unp9 TR_item_e_2_2)) = true := by decide +kernel
theorem item_e_2_2 : EJ_2_2.all (sJ 980896 300160 ones_lit_2_2 680736 RL_lit_2_2) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_2_chk

def TR_item_e_2_3 : List ℕ := [3917792270158656,350136973023116254,349911535602382900,349911538609814494,357276098924518274,347861459267113201,360735904703987952,349890554822939234,360884641083618818,375311626345401072,94605676103370290,364339701352438274,364604293701130994,364378843107772657,379144802576355889,189040170240050,18147473118337587,364604277394100976,364341662282631411,357098107011881712,393347167890725617,681863449874462450,350062203303217463,360770333943568944,350025018146855472,153068285861337840,14617614463018226,364339705387254004,362289255113857729,390535852690704626,151382657815672465,357089802614807061,357354388045707312,364341287421757681,393271607473146098,375311629479173043,3795205392949056,678144732386819038,14616840117751018,94605676099804080,357205691849241458,151382657855932657,3949441587270165,379070992526876638,18072328328087088,160282185684706032,7366163116792372,375310867022111232,18336900460534514,93671456416750517,360855238663678466,364452471728165426,376792187175590448,364303698402853107,385982991058033392,349875915291620160,14617622703039216,14619960402430900,349915060977652226,393196862148866880,350191916528657138,346267797192092210,378845397549720820,378730315802958483,93669110608436446,378919368330725474,14618003609696308,15403499336291188,376792187174300688,375274847888916720,682054451060691700,3723999024662516,93630775775510017,350136960793689602,15403503667958640,371516420098524673,375273665768379217,393249000928039008,350062233557612596,18372890926471926,7440883660215169,93671452350461953,93668332056487106,375274452562366658,682051311660852194,15403503714315468,4099698298133185,530523888712340210,386261395488967538,375312024977831764,357501549491942260,15413271619117972,347936608432839362,349911538611881522,349875906967139136,349913088159271152,349911539032988210,371517610644108096,379144800075626544,379143232896780530,360735917062878867,678148086076218192,681863859277610996,382488735610903786,681863853417329524,371858124211698922,682054455092009617,379146392379705332,393475291286860608,3683674682979988,357126596389172787,18448206984041662,160282185770525232,14320172322704020,14318226214078659,14579663079720781,151640535783011572,10863513923406768,151640706963134686,14316644607349392,160282185983718925,189831037966998,151381055608059070,79241314909243606,681901450252240717,151640964063775978,18150768791327760,3724468494801458,14595472806409729,346352408077128337,379106835642469013,360846665354769598,364490031592534848,347252474775882480,385960033772140657,151341934070518274,682202548768882293,151341946349304106,682202547155105686,371818201764022561,382527877620561558,94605778909321246,160282186199259166,79243284086590272,393570789669734605,364619708107970590,14588346492375746,14619960410393524,357204865688751029,357164172712972949,94606075607380800,94606083785244770,18448044855151344,364340496255427633,7255398346086430,346306580191447872,393248919388981492,14316283096676404,7365775430822517,76034521977076,16097402181842110,15414837134686081,382528268999018741,153068722000330996,678191630717146225,385982173069131764,350061914608109622,681873707072803057,18148643520567380,347861463685913090,93929968932226608,379032065024334384,357430302249525214,347861459266196066,379031693901447408,364339713381746496,151341933898456080,678144180230410773,94606100516489185,385960816487494850,3949029570147990,350062203259967518,4021451873335349,350061828108900382,364490015311913906,364452422554580162,350061828402977328,353670749328213842,14588346494182032,350024628475022260,18260194444300945,678265091847756338,79241339454898378,357275720706494978,360734339357406768,393346768317866784,18148675794393840,349988232566039522,424207471344]
set_option maxHeartbeats 0 in
theorem item_e_2_3_chk : chkJobsTN 15744015 9444355 ones_lit_2_3 6299660 RL_lit_2_3 false EJ_2_3 (decR (unp9 TR_item_e_2_3)) = true := by decide +kernel
theorem item_e_2_3 : EJ_2_3.all (sJ 15744015 9444355 ones_lit_2_3 6299660 RL_lit_2_3) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_3_chk

def TR_item_e_2_4 : List ℕ := [3917792270158656,350136973023069694,349911535602382900,349911538609767934,357276098924518274,347481821739110641,360735904703987952,349886600265355874,360884641083618818,375311626345401072,94605676103370290,364339701352438274,364604293701130994,364378843107772657,379144802576355889,189040170240050,18147473118337587,364604277394100976,364341662282631411,357098107011881712,393347167890725617,681863449874462450,350062203303217458,360770333943568944,350025018146855472,116623083173092080,14617614463018226,364339705387254004,361909617585855169,390535852690704626,115313178866480785,357089802614807056,357354388045707312,364341287421757681,393271607473146098,375311629479173043,3795205392902976,678144691193464318,14616840117751018,94605676099804080,357205691844771698,115313178906740977,3949441587270160,379070951333521918,18072328328087088,123836982996460272,7366163116792372,375310867022111232,18336900460534514,93671455992077237,360855238663678466,364452471728165426,376412549647587888,364303698402853107,385982991058033392,349875915287150400,14617622703039216,14619959977757620,349915060977652226,393196862144397120,350187961971073778,346267797192092210,378845397549720820,378730315802958483,93669110608390366,378919368330725474,14618003180599348,15403499336291188,376412549646298128,375274847888916720,682054451060691700,3723999024662031,93630775775510017,350136960793689602,15403503667958640,371516420098524673,375273665768379217,393245087139090528,350062233128515636,18372890926471926,7440883660215169,93671451925788673,93668332056487106,375274452562366658,682051311660852194,15403503714315468,4099698298133185,530523888712340210,386257440931384178,375312024977831764,357501549487472500,15413271619117972,347556970904836802,349911538611881522,349875906962669376,349913088159271152,349911539032988210,371517610639638336,379144799650953264,379143232896780530,360735917062878867,678148086076218192,681863858848513551,382488735610903786,681863853412859764,371858123782601962,682054455092009617,379146392379704847,393471336724807488,3683674682979988,357126596389172787,18448166215406782,123836983082279472,14320171898030740,14318226214078659,14579663079720781,115571056833819892,10863513498733488,115571187245308126,14316644607349392,123836983295473165,189831037966998,115311576658821310,79241314909243601,681901450247817037,115571485114584298,18150727598019600,3724468494801458,14591518248826369,346352408077128337,379106835642469013,360846665354723518,364490031588065088,347252474775882480,385956079214557297,115272455121326594,682202507575574128,115272467400112426,682202506386470801,371818201764022561,382527877620561558,94605778909321246,123836983511013406,79243284086590272,393570748476426445,364615753550387230,14588346492375746,14619959985720244,357204865259654069,357164172712972949,94606075602911040,94606083785244770,18448044855151344,364340496255427633,7255398346086430,346306580191447872,393245005600033012,14316282667579444,7365775430822512,76034521977076,15717764653793470,15414837134686081,382528268999018741,116623519312085236,678191630717146225,385982172640034319,350061914608109622,681873707072803057,18148643520566895,347481826157910530,93929968932226608,379032065024334384,357430302249478654,347481821738193506,379031693901447408,364339713381746496,115272454949264400,678144180230410768,94606100516488705,385956861929911490,3949029570147990,350062203259967518,4021451873335349,350061828108900382,364490015311913906,364452422554580162,350061828402977328,353670749328213842,14588346494182032,350024628050348980,18260194444300945,678265091847756338,79241339454898378,357275720706494978,360734339357406768,393346768317866784,18148675794393840,349988232566039522,424207471344]
set_option maxHeartbeats 0 in
theorem item_e_2_4_chk : chkJobsTN 506895 302083 ones_lit_2_4 204812 RL_lit_2_4 false EJ_2_4 (decR (unp9 TR_item_e_2_4)) = true := by decide +kernel
theorem item_e_2_4 : EJ_2_4.all (sJ 506895 302083 ones_lit_2_4 204812 RL_lit_2_4) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_4_chk

def tc_e_2_5_0 : List ℕ := [136914138549070656,349913503797783376,29195712016989841,361005699085410820,350036914220846302,29158665219592754,93632027160715972,32577622522532354,368148975887333426,23067898135953840,371753746310015808,364490019216216627,136916233549949760,7289831577015074,681864242312577168,136951718811107538,136953263902118704,136952880802145379,23067876141148994,678346494623036979,23068263569108274,350112058926199582,95206830342972147,7327028837599006,10823992635810962,681714872450496097,349911555131630898,95206830312139584,136924061113557651,681716301090767245,681826273085472978,349988246364340434,346605175351024273,679097943177836548,364453209300280530,679097943432640562,360807898375204050,368073830911735393,681716301090785424,29020728932187378,136914126009569668,136914134387272525,353557758728088397,357239309520738913,29020728932190865,357323606443082116,679097943177836592,7379041647606066,679323376345015440,364339725787478322,7454186168509585,15853984522840946,357239309518545409,29020728932190865,136914126009975172,371555661434831235,678346494850381873,136914134163712242,364378602403998541,346569297213805297,10972307403942768,360771654506706577,23067872249006785,349987453926231838,10897170994580019,136916233536084722,360770849069142531,368073831139527169,678144567716891184,353556829633001778,346432143685077553,32615323577035584,15854083882947123,371554383894204190,23067876268832545,23067898135540510,368021797902167473,136916233536075409,678346498786153251,8431068189312306,353594797319817360,95206937571629810,678143809576936272,357316443567370482,115571093320903488,679097946261197232,29159326179312882,124062421455164306,364490514086220432,678145378830064272,23068263823893708,339341990639664,29020734988687922,116848912828623646,346343337223995216,10858433978110657,15853980352195441,349913903275390515,678271356073714224,349988632225137906,349988232649167410,136926409387779121,136914521509099120,7290235145530178,346380110493290881,357239309520738913,15853994191950481,349986770539436830,364415636926831152,357275811077407104,683629738668233138,7217063642382546,353646039416686366,678144955045921153,346570741670492370,29020734988264080,678271349873889936,136914517475169522,678219730197493360,364339701480711378,678271349874774769,357090344664220914,15853984511611396,7289835739270942,10897179148302384,10898491457327809,681751515553580158,7327795473561906,357201749290263649,136914142489076881,349911554874780482,136953272138577459,346507294449281859,371554408269565726,136971263480449777,371555182959874562,349911926039040913,360935079997519921,357125817580831104,678271349874774577,350024267921688882,136915450820338226,346507292450944707,357239851361086272,360809463694772880,350061808081467121,3646493556130225,353646039559850500,346567594823382578,7217626249548432,32463714805365170,346605161607244656,32475071316957841,346605256888284676,357087949207441924,361033344639996292,349877488667447857,346381280634917425,357125426286442128,357127374945793633,346605153482097097,7251504983364145,349874740894740288,3608130313646878,357126987769400542,15854575785113089,357125809554510480,360935083904707392,346507294489376496,364414491328190976,94755965680341744,15403239262720708,32652349999626290,357200954346230640,346570744925919891,350024269033322500,350036775607487710,29157833539441202,678271350017636356,364417202495897099,364491556491041618,15853994192401968,32500511157031300,86418131329428288,136951714947046000,93632027159347587,32576831101407746,15403111907185344,93667964882210014,679093245512045378,85426428129516,136953288360672769,364342053532783394,678106995242153810,346342933843163442,93929475414940560,349914262207472691,136954046657281584,23067872150104898,115571449111988929,15854388078647859,23067872191521889,350061833240277790,351753373333836626,3617229586387825,678145354410020638,10858416330258738,136951698405570048,987041268181826,678182523470043358,338188272353490,367984719888207646,15854367780578448,7454186124719620,32576063900036976,94756369247087472,346607534499277680,678109442376798768,115571057001007314,29020732826049310,349988640209611632,360935083914384241,346432147788953137,678271349876138500,353594401921972434,678144967190724338,15854375932996818,15853994192401924,360859935120593284,136916233536093745,350138155186989890,136951694606674801,678144571778285667,346342933843163442,240290605578289,7290218837021188,23067898135511185,371554000624808734,15854371771198899,7454186167202590,350137842283579538,364453209301176094,346507289361856563,94680816822604659,349950265096008478,3617229586387825,339742953918238,681752685655277956,360935080097495250,678271349873899057,357126604601702610,678144971268896496,678346494850382130,346570740892827954,371553601303614244,15854375932968964,10821651071857438,346570708319958673,678333191816139456,357126604671596850,678144967190696496,10824570209582315,136916233536075313,360734746834538499,681715655206967856,364415645224286418,23067889982240496,10821757070315977,7552154170888850,32475071320482960,93670688395998865,29159713110315853,29156292778332676,3721263529370256,347470863467666206,14290042390069636,360998532472951312,346427447038497673,350064556852234801,32463909416379121,357091376238968836,32500919141061362,346605548991363120,368148975658224862,678417064980941233,347470867205113068,34341944950707027,7552051232744592,7251863665098288,94755965721924385,3608529591449136,32727115462931230,530484383905141299,304113929178910,15853988602294081,3720076907286673,29159311101218590,7289460458583600,11009514385273630,360855238573827169,93630751398803041,7327527146436194,116322895603188096,7289835654464638,94681416154166785,7289839771439665,23067876184777872,10934739148317793,679093245555743473,350137347884238060,349884219333736033,14279083781474494,23068263627903842,681902216727796274,349876448896499922,364415632934879616,360935086069946930,360935079869698608,28894333790177470,349877676180395524,357125817581724721,32615323577035584,15854083882947123,371517353486996115,371555558030440225,93633894574762897,115571448378570349,3795996135702673,681825902258700478,678143813314461889,32501302369792242,678106991377175378,93668319611349515,136914122018502242,346380893418272451,371525914921573009,678144954875180592,371554788986044722,357350866134455857,86416863889660466,14279083737680269,349988253073740386,364339709474720260,29159713141618513,338184323795376,14576532035302174,23068267645957873,14315474333864452,15403112035043139,678346494621295153]
def tc_e_2_5_1 : List ℕ := [14576907321271500,86426733508577470,364377771908338189,3644911819344432,361681052118931582,371553601303627966,10972315556619361,678258042949887073,357127371130779841,681901805192366640,136914139312405739,23067876225470978,14315869488826558,151838705534786,678182539777404094,346605186014724289,681789104274604129,681716678715150539,681865806089659595,3644556964577473,29159400197773438,21790435979312688,136915450779773760,349911921802226509,678145745872074290,357125806470740178,136915312167299904,14317035603153421,86416871831912546,361681052162609677,3795604797081790,353594405898022078,14315107158808702,681977345210602178,94680816897669313,678108568698266116,346570741670492370,364341274980567696,32466053635951248,14279083737693744,350137372428158786,136914122232612721,349877109794908994,10897162655975281,7440879497951281,678346494622590049,10896779471929537,136915312166258496,32501281727997027,349884219333726768,681789091961760958,360846628367284417,681789479265552192,347253256462732523,94681216386966672,10822425339709298,14576519935190161,8200158671554750,349875527471935296,3759601804167026,346605167196851998,364415636926840368,14280005111196480,349911554874623810,94680820931212851,136914142317004990,681902216685766467,678410509660895425,678144959036531905,32538858181411105,353594018892368062,94680923742420625,678145375092515376,357091009323910657,14576552265664320,678258047152853424,29159326179311809,21790419674911634,357350864690354928,678143813314466448,15403499547199692,346605565389060146,347253256771153801,14576927535304800,353557216706351952,75251763712609,681751122094084656,350101883075365170,683629738668642817,346418840820289729,86418041636045233,23068275714331021,346605153482097097,86417246944940593,353707881234052717,678220099581404161,350062219441235137,357125813775120433,7289460497498544,10934368193572030,354692586497320033,86416855439095393,7327413079193200,353632732577450544,353593619063350417,346625118869509009,7289849369055841,23067876182123665,10860377158296673,678258042994128529,350136952767775009,353594002206703152,21790827571876228,136954054896367105,360697920865643330,678333191777210928,23068275715639585,678144967190696496,681751519506221291,23067898135962930,349875666076511113,346342534379140656,360921777024342576,136952481227074750,530374133116869122,349987058512056094,371518136266028592,681715655164491312,349911922088282322,353721184307656753,357314454096892708,34379924843303569,10898352847521888,346380514267761072,94680820930770436,347470867289641392,347258735768609284,349913120432210308,353641342742401584,681714338510536801,678145354451151371,10933960425366834,360921779187503760,349931119784514096,3719677332603264,678144954876056068,349912317414869298,349911534657296113,136914134163715825,357250752892569997,95206830346041073,350025816998453764,681865806089212464,15853976656515265,364414866485134462,23068267521658654,136951694445464260,115571056798812867,364312019067130419,15854371773503710,7454186124719952,349913972621426832,349911530457223680,360771654550607038,347470863266691073,7454190413468498,136952876826118704,136952894474408451,95206834082751266,681716674932023812,681976570564085953,32500119904192801,29847322092386352,364378602401630596,353593619249122084,360809464623740978,15854371773503710,23067876268389938,371553205677995571,29841845830041744,364378068588800882,364312067990989632,681976195449746206,346570740821145906,136915450778276400,678346494622599565,349877110574168370,678108707271060337,15853976656516338,353646043538643742,29020732950256274,350062616508088752,349877102911962769,368219594875227934,364312067989074718,364416411674626801,346570079973373586,371519155773393456,371592498192952128,346569297214699152,136954059187497840,136914134292007011,136913742743224419,10821652516168803,346380134993367600,86454452359122718,353594793300871885,360809080554534962,7328570921662512,360807902070723360,15854371773503710,15854371729266910,15853980647536274,681750732938955600,678346498954700082,136915312229499186,349986667009282755,136914134418538128,346507288432883715,349989406956606000,360807914342486473,136952481311539657,15854379924492290,364304240455841424,346570708206237745,136951714649756160,681827055631386434,136914134333589793,357125809428605763,346306161874924318,371517353443662483,526854683178846961,357276890017843012,681750761471880051,347470867336054002,23068471404216004,371528173481808528,10908610232947396,346568767619222212,350061819994100592,136916233536084625,14317035603153421,368148975658647938,136914517643687760,353721188155406019,357239314752588481,346507288291800817,14576541633354387,300605064417840,368246873383359026,93669897400447774,681827826342578701,350101883075365170,4755]
def TR_item_e_2_5 : List ℕ := [tc_e_2_5_0,tc_e_2_5_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_5_chk : chkJobsTN 15153166 8656898 ones_lit_2_5 6496268 RL_lit_2_5 false EJ_2_5 (decR (unp9 TR_item_e_2_5)) = true := by decide +kernel
theorem item_e_2_5 : EJ_2_5.all (sJ 15153166 8656898 ones_lit_2_5 6496268 RL_lit_2_5) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_5_chk

def TR_item_e_2_6 : List ℕ := [124063008810172896,113899413170974,526727505236148147,10858811814823777,123836982997308192,346307338731416062,37270271524409904,346267788952043617,37270229837402977,39901902296066880,14504518236791809,36449246771527488,39676468082591520,360695614375526928,37270271525087328,346271311362097249,678110248388113925,353482075993384431,537586716284043269,36446092801792510,10971141461955072,36457710944237618,361083021486962689,360695580447237121,36220559590799041,7364976368615522,79458070284770,346267822371223582,683631320657573761,346270953827009007,7829909864663137,360695588983607808,678494435802808513,151488095303151,7368115551750385,37270271524410048,7594137161662944,987041267592193,3832781672300592,351865703835878544,3645119568227376,115329983653085329,39751583822954501,346680294495045408,12700257453352105,353484897016679232,115272059535074449,7330151633633093,39752965964630017,10820888615199888,36484349157711552,360695584480343521,37270836937111081,353520422975342593,19914548614898737,537510389418805345,346271319388469278,530411175670593024,10971141483636193,39714394802519954,7598213991512065,59137351097803777,36220159824668446,115329983569920098,375124537970500805,115330366795972805,368321981823958853,3947072506246656,36110186601458693,530221385653470816,11028288896335969,93688296284459525,3606988749834257,3607347471777938,76522817044370,346681091264806898,36146256055073376,683854781699077632,360732365942732271,3757628811903458,679093251715261445,151467709180140,7327395840121392,10895996757510145,39906166259856578,57560922013188101,683668106239279205,76722493990663,36223771819958929,414123716298336,353481684615411742,76722578924737,360695580405212688,136970884145493889,39751579916412104,678107031933040224,10972307317967338,58310759001955008,115276087285539841,360695988556923365,59137417854015361,375124562894389730,377331381131138,14809761119600787,7594137161662944,375124167056894977,151463634518017,36258123705680017,375535877654398464,151084568945833,7291013741365393,7591018065149953,7401757833759552,357163002779664481,207830814032404,7215478039333008,346268180203987969,353482084147110914,14805089222943745,530561465164445184,353481688690468321,76752389210209,346270928447460433,360695963633485825,18034780335418251,375124537970514528,151463634121993,39751612362344690,76526804583936,114282850517233,36183574140141648,39751962972143618,14805472215651840,79072934957568,36182979063604272,36277309340319842,353484811738202114,1289969987998565,188257325760339,59137954558990993,123836978962540318,349873962543868414,7295457415514306,123836978973182784,18109900997886437,152254545606240,36220658133686302,375126539710906373,156706308933509,136971271364825328,10895996678482760,39676467784836098,7295457415956720,8199371582968512,75552436371461,79202606319092882,39826728655266925,123837118847875584,7327008367359457,679091680038827520,679091679995508970,18374073132387562,346277263296236352,360695586604594272,36894547360682689,7627587402364585,14502944609501281,7214690863171685,115272450829919713,41634503613186245,346304571400009733,346306922891200705,10825369175319554,14503763995370593,353482850598368787,3607054826568288,377297621581968,530526257331978768,616014769305602,18109900616588212,18034755869223938,375132846510793780,75935746473989,3759194289890353,7591018062947378,10820884878997008,683742884346740737,346271303569352938,94606279814439986,3836687310739486,94606271617370256,37270233817399301,3757653235049474,7251468602554420,12738600356004965,3739629567984145,19951713472361665,18109900659916997,346271311238234306,123612148243943429,187862295098976,353482467587260561,3757636965634848,346270920968787121,346304570754175488,37270229485967232,530221740130861253,36107838412573154,88516754818656,11121443060788275,75941860893698,18260182300972798,7327395840112128,7591324335538345,76318929621600,353482467457213681,39906190721000545,375539008682903040,360884216966528832,360696371407137674,353485235689980097,36894547360682597,7289057279490049,7290418645794914,346271311234713697,7328961313210465,11121431000491009,7290222829396994,7289448270018432,7326613380464737,360809076377281538,7329744113472384,678146915889437280,376123273455378,367912615424163987,678494435802402818,154333574342127,346271327546139653,18185037273944069,7290247290577922,7591018062952128,14578880226370753,683705271182529216,7402540843607530,3907543620068617,7591001925814322,537510397484500994,375123779673930238,360695588984276066]
set_option maxHeartbeats 0 in
theorem item_e_2_6_chk : chkJobsTN 14071200 9737344 ones_lit_2_6 4333856 RL_lit_2_6 true EJ_2_6 (decR (unp9 TR_item_e_2_6)) = true := by decide +kernel
theorem item_e_2_6 : EJ_2_6.all (sJ 14071200 9737344 ones_lit_2_6 4333856 RL_lit_2_6) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_6_chk

def tc_e_3_0_g0_0 : List ℕ := [3692423256615744,364566351220946974,364342482493051537,36894909276269428,36894510080658288,59137746598715952,364489995056384881,136917733821866740,350178528151402280,678112621058520724,357125480813150994,378767496842229502,136917799051245310,357091844952651368,681717220722565776,357091844950896402,681717155496251956,349959421157631466,37495667846739601,79240540304399134,136951731085506245,378843853305401957,79240178268136176,678144172204095077,350178593338747122,123236212707440977,682051707157307956,36894909312821010,136917799051655089,378883821776735045,357202544367564434,681754259328666432,678496788195075858,36894510119052778,678496788282659377,681901409848551186,357204089978764050,361085369762986033,349912329566432113,681753101502163776,354096907818062311,123837374421863235,353871473973152403,350178593338741489,79206632732934481,136951731085533893,350028303885596264,79206567509928768,350213292077741765,136916082989901598,349951467496011365,136951698433158000,227786600917832,360957862951106590,263418427003728,36894506093918499,349987062759728926,360920623566583443,79204912723883956,678108581184960197,346269738260773354,36894901243138704,357278859001378846,136917799055797056,136952481145213841,79204912763272808,681751116326909957,346273325077423594,79205308049576496,1283706472172357,57560983754205694,57571117738822481,115282308525806405,136917774601620293,678119665889792840,679091681452603887,678488174180187370,987042726035058,37270336329669406,94756068404980222,57564880137731904,93634334632774477,115285504786781005,357200978642905925,349911560306889555,115310465115775824,378770627870249765,357319692658289472,115313142346951536,115272463318105925,59137742829238277,57601189146530352,115313142300332849,368524699793602565,357126589558540849,59137743086701107,57563253931797552,115313142048210449,349987845658102277,353869125302997648,678371954850643776,371555693115458031,368524703814317616,350103424131984433,25288951625395248,678144987536670577,1283706906458607,123837020577950494,79208932083573790,115278394732489541,115276046467055429,679398521055335249,350213283586033266,136914150726858291,37270633305788936,349911938228135710,371856199657072414,346883012028200593,3647693426259459,346655229768476446,368296920960007968,357094258417511280,371555595949773360,123235863019983555,59137746765894576,3644587111076499,123235863020026366,681753476442935952,59137746596048658,59137417853803056,678494435803720752,378842641547084562,115274415879442992,354096908213925893,350102144206951203,3684844823330355,21644064312344067,21905896789031422,25255052082265920,115276087263416883,678144955089719813,369201002781358575,368524703559504720,21644431356570627,678369606363068926,37270825059465711,37270336329705694,36669178347219454,57564920913417024,57564855683656517,136920057638068037,357319692658261841,364339721528524608,346655233637526384,368524699796256820,3720089451907633,678144963029457694,679396174225718506,679091681452605039,124062413551812204,371630765158808062,95206872341353296,350103448633407123,357202519820155390,350028279424006654,37270229840050228,37495771252505086,94605811948829470,136913771957807614,378845022787218257,349989414901263216,136951706586884976,349989053328511685,79202606318425010,79208981021020997,79216001369358152,678112572150890309,357354404699979378,357319692697499188,59137746474543984,37270621216295568,678112621058511504,682053280827476754,349912704592135410,36894909531073396,346883011989801840,678144172118825758,682051699003576807,357125480813150994,346883016444393214,357127371297114768,37495664073755570,678146520730163998,681754259198067178,681977341743741426,354096911896658410,357279242625502033,350064547770419952,115310814809836464,115313158522861253,136914146790197765,349912712798677837,37270258033240896,357426817846212432,115313154672015409,115278459955084997,346530854129628869,95206834080530162,357165734592264243,349959421199694334,357167030467318321,37270657682920176,136917799051673523,378815004328209221,349912712833482385,37270258033240896,136952502941108787,3721650538687301,357203014602570526,371707021792521072,357242134403151506,349987846340233780,349912342640048926,678496788365843376,136914126182517234,136914126095384165,136951706591308613,136953263986205381,115278459955499717,357427195733486405,364641857969236848,349913150538914353,364566351645620734,364342482493051537,681827047571598196,378767143042007530,678147319797521138,349987862647683567,368299265552824371,357203014602988081,59137746726693744,37270271524889136,3835130383153200,95206872341396254,357167054927619409,115272455288541936,349913112324194117,3836426221633394,115272471256816414,360959403751137989,95206872341353296,371747484276300628,678145745833306992,37496059481328106,36894901243651870,357169403158534705,361686527745477168,353865215590037137,681752332410296880,376114319138931474,21908237081596561,375506898883164670,681825936103727856,678145383835877866,95207258244170514,681827055756572306,364489640957952490,361083025129586548,115272085267616594,136954845809220485,347258735769024109,349911913726328688,115310818197678960,361083025510350437,388235763230494,95207233613637406,115313166591662929,364340500643695301,37270229837401010,357200970866907934,59137746644413299,59137754835571634,681902687135273809,681902983347987951,368296921045362450,375510816879132532,368524703816087282,678144172079038321,364606384918451442,136927102454120785,681753897925858189,364490011405763058,678144962993236849,115285480317085938,37270624984847141,364490011363884912,678144626218787569,371519677258492146,37270633012641649,678116534847460272,681901417835071983,364565172118635762,349955507372801904,354472631558481694,378769842113628721,37270271524852465,37270641208269458,136951695385049138,681976562409460429,378769058921429487,682052478328097426,357279242880301551,136951703114107632,136917799051682504,378883887006624581,59137393392161714,378770274752647827,59137355217148754,357169403202753458,59137379641764672,349953069446788656,361079107303488286,349987512528917425,681751548972612382,364493125786208746,378811090534837106,682052911146275473,678496784077523439,25327848595950066,25405341573763633,364339717878827571,37270258028817216,136914131501959731,681753114912849517,357126613007580783,136917799095025296,37495667763602117,136914158585083636,378886235279966024,59137762818562994,361083021744420913,21679288373652337,357279238235503390,361310807684736291,361083021486967344,115272085267616499,371705452379490821,678144168693877682,371668662763370991,678110248366447440]
def tc_e_3_0_g0_1 : List ℕ := [357279242880301551,349912717475203824,364490019180555124,371668275029781364,347258735727017808,115313142047325745,136954837738649285,25363321513873928,678494439882473283,3720489900687855,378767168182298398,678147319797521138,25252638618305002,21648104190028660,136920147327249699,378767504996356616,59137392712684464,350213283923116368,678108576982040112,136916470859839978,136952481226646216,263418764990984,36894506093918499,349951830505465630,378917786422814494,59137375516098097,228186170971058,357244547910404931,228186170970770,346530071371429918,678144955045040739,357126625012175338,357242134407293760,681751907500313140,357094258453177842,681792300240123934,375348407128308202,36894530163631395,678490526132333904,378917457677844970,37270649320095552,37270233859866960,136953264242370334,25255052078151464,349911585022917118,346883016189989524,136916103253109616,678494435843953160,357200954177569554,346655233843062096,115272471254972926,681826261336602629,37270233519271407,357200950793882160,37270657813561200,115272085268086320,371703923463859013,682051698967882609,346655229511395090,357125480813154960,346655233931131390,349914270075595584,678143818745012787,59137746595135983,378844636487874096,346883016066711412,357094258414829425,115272455119157758,371555595949773701,59137393137357507,378769091546073844,678144979422684958,115276087223627538,115310019253031717,357319692696633029,349913908580281632,25480486325698368,681791040745422387,59137355304733167,115310019217369920,115311576616662725,678143883550146053,364308154243007250,350028279425309426,679091680037165278,378992939366302191,357101213539416574,59137746682729392,37270641205615538,357276877858088734,136951369727459619,21907437845179400,115272471219710832,3945527335305029,349989053582916382,136951706756754290,136920147371021189,37270233605989160,349951830646049616,678143805164006208,349876686155692527,678144188594305534,3610991976754962,368174107014314494,681751911140278128,349915041287387922,360960540097756992,346655229907286068,681751911142959988,678722222609253138,21869494602744594,136917774594588480,21905122064771912,349914261953134083,59137393137357746,37270233858097488,3947084695316254,346495172065470238,349911946466320944,228194494603824,678494436058524963,37270271524405743,357426842561816350,349911938397957411,681901080851059248,353483642204338666,115272442973016720,364341686834211653,368140536343019328,21871165692124080,357201736977411409,346530894897812020,25334110629642048,346657581863877406,346655233673197393,378918569179691518,357204109964130814,678331663204248914,364564768723292946,59137375477284724,350214090803703124,378731901744447220,59137393137357648,349988656689561456,378919767821893490,59137393137357746,37270257943882560,37270649358448272,227807235920208,346655229907286307,115278459955527217,349988632231062341,364564772634405746,21869498807908083,678494436239849475,25361744461314834,349911913935430947,79242094157248560,349949119100267333,678145745831809584,3645331652275695,21905880566511646,3684844568503299,59137393137400318,115274395704808131,21644064565378565,349913108455171870,3610991978200946,136914126268345635,364606384922569541,25330196869323504,346883012031767088,364304485889095730,25361394087344158,349962552188413726,22257701741154865,228178060600323,79242093759211294,678494435845722725,25480486364065554,37270258198686528,227811267638928,361083021486962979,678144172117381970,346883012029956882,36894547361143299,57560918524264080,678370389118603880,349876685462105578,346530071371383075,364491560232225650,368296917092822307,378919348426782768,681827047482239808,681825910963028458,57560918524674834,136952481481413233,346883012419668488,3613364711290368,25437671528560227,42125867518]
def TR_item_e_3_0_g0 : List ℕ := [tc_e_3_0_g0_0,tc_e_3_0_g0_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_3_0_g0_chk : chkJobsTN 31389600 9737344 ones_lit_3_0 21652256 RL_lit_3_0 false JL_3_0_g0 (decR (unp9 TR_item_e_3_0_g0)) = true := by decide +kernel
theorem item_e_3_0_g0 : JL_3_0_g0.all (sJ 31389600 9737344 ones_lit_3_0 21652256 RL_lit_3_0) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_0_g0_chk

def TR_item_e_3_0_g1 : List ℕ := [57571207429865353,357202544336215889,364490002880962368,346492835776834420,357125806800746832,357426017855065008,349911625791551518,364640284590106366,57561305110092530,95206896803013137,347258739844993683,136924061159969328,357323606443086349,347258739930441502,371631874159397424,371518376908460593,95207249892777792,378733507858317648,3945128010495742,349884276412470147,95207225420980032,357094258453168465,357426021630294526,37270633053634848,346492827614117810,59137754636132209,347258735727017618,681825897814597488,95207225460278023,364339705513892638,136951698386119728,681750748977929096,364308064553780839,349887317764644675,378890149079457600,123612144318374641,79243679407339248,368524699366468421,136951369727473201,349884276453167717,678144987543776112,115310801926767858,364490003050877765,136951714660100980,136914158626684717,361982410189982221,354472635803825908,350034565947914161,364340501660257008,59137352132479922,346883016191786643,95207233613609758,115272150752678640,530337600600611717,357176399098329118,681752681842494096,364342844617722346,136971275483248276,678144172205855237,93668320980449770,36894901244032625,378844215426086640,354541514634049584,357126263570953876,101969899644326449,79202959776225840,678722218361648741,682051699343288943,59137392713122578,79202967806610243,346651319799304901,530337600816196416,371529005163330046,681751117008161424,349914270110369383,361978496398374964,59137779125141136,349953134677480081,349989439362416496,357127046328964752,57567293636792977,371778779085543953,349911910250924593,115272438896153232,681753476485988165,678144180525908754,349912692756560658,357127804370096688,347327618671881073,357125805788608561,375738595187145214,683632087065884592,347258739929924079,349990194691459634,37496263238687377,115272454949715504,681827047487474501,357201737146811634,361982410189977648,357201745186083699,357127375116708720,37495667931674353,364339721568320734,123611586759037490,37270633135928977,364641496393830962,37270233859889713,37270641204730418,371779847241873456,349911938312584948,346657583988528048,136914142318355188,59137779267228485,361085373442193041,364340504666166000,378815721849077568,350030652159850417,93634424312615569,350063768692708046,678494436239849524,357202524463184658,350028238617381696,3647296787254128,93630751316071107,353743967161668209,37270624858914672,357165339079048754,115272438941859651,136951698468824069,368524703475039848,378882562280767344,79202968186088497,678369610693380389,3646110545953263,681976983641126499,115272067903341802,353744040035603045,681752685581521776,350065346833005039,36894505914782258,21905093562398258,25288622753960690,350037648056715552,37270257980987614,37270233689602558,123611549092357918,115312355606776465,3948658404825605,37270233859871379,59137779089451890,346883016107718291,350137802024538864,115310011145895793,3945523692681221,115312359374116894,357202544367555077,136951706584157065,378883821815124680,678490522058562288,349990205936035602,21645690682320670,25287015291697155,378767497178414641,79202967845469745,346651319799323141,349915061322427200,378920933844982704,371628778546178953,678494435847492146,681751911179529711,678144180525908754,364341267094027026,37270233858101808,678144196663982590,364340492747422482,101819959843244978,364308154200571536,123461255571983282,36894933773121073,136917733824112414,681902196734048552,678334011919055634,25326724706483530,264967632959998,378920130927118947,353865211512302883,3613364754651888,678108581184075363,682051699089360487,79205316075897618,346651316113918469,678338055345780766,115329209176867311,678144954877406501,349876319313181167,364640284210844304,678108576982473264,378767493016612335,349876319237985123,115272438640459824,349911542909537093,349987841187577489,364564768508739219,59137351266364756,364565147911387011,21873538490821969,678722218361639472,349987058472251722,37270233603297891,371553601218722302,37270657683823152,59137742709864958,378920130787828275,378769474117483006,22257701445206354,364339721736737524,375738595840899075,115282373744448436,136953263986187141,379071203180530184,136951727575283762,350174932923566600,371554095919495924,354472631560622642,349987584977779198,349913125143442993,378770641508878896,136914158796526226,681826718861480749,347550704677602546,123235825098880564,93669885472393968,136914126010016270,350064980834112397,530559887589462676,378919351936596478,79242102053517361,25287839996170861,357126600722311390,94756357114647360,350065346833009200,115311605721348144,364340504666166149,349986729771358130,678144963029792499,349911560306913042,59137351278824306,350065334507913027,349913475514356625,136914142317433394,364640313184598312,378920913684910992,412145902129]
set_option maxHeartbeats 0 in
theorem item_e_3_0_g1_chk : chkJobsTN 31389600 9737344 ones_lit_3_0 21652256 RL_lit_3_0 false JL_3_0_g1 (decR (unp9 TR_item_e_3_0_g1)) = true := by decide +kernel
theorem item_e_3_0_g1 : JL_3_0_g1.all (sJ 31389600 9737344 ones_lit_3_0 21652256 RL_lit_3_0) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_0_g1_chk

def tc_e_3_1_g0_0 : List ℕ := [3917792270158656,379144522412017150,350287675525675058,364566737888156210,357238551392211797,349914286500991540,679091680041076662,350212493100120298,361984758064796594,382339257553930802,116623214904070659,350287637758567442,378767509069718064,349911938145015838,347481821740875606,93643010187121155,678145753940000738,364343619218274538,371555183013543792,383321952655926096,116623486825910832,371554383891976852,386169274887243508,349886600268037777,678107785940891184,115313138197347855,136951698383884912,378992927260021346,349987058427250174,25286232354344158,364342836249547633,681876096050188852,364491560528982543,123836983296076656,266946479903474,23068275799671125,350262323963269685,21867525436571186,25251138290635584,25290517095830068,679321028072107296,364339705474400562,350176877236708370,364491189235809840,116623492231182388,23068267561013810,21905085667443029,25250306622897984,21682810989246002,93632704343364147,3796403865408194,393570748476114430,350287675525675056,364612581793387056,115272438641395249,79243374529073776,360733556515557901,681798562306389744,378919400772659434,357501533379826613,364339713373328160,364452430623330868,682016471054830128,350366693208866319,678144172206740116,364612508409850383,3721634185499184,14316252887840306,679084639803855469,25261289679312097,25287904970740273,349987070659926576,357127391294820913,349911910933056144,347481825984059953,376108060942029360,79242097750640690,364340488146840589,357551364541644336,94606067561845394,350024643032044276,349886600269807249,136952872690447920,349912432756154883,371629159129797168,357125809440964470,350099792027481840,349911649998346802,357200665650123408,360734339527267250,350063018604380018,360735518970597936,375385613762548274,682053260670945939,21867522259434730,346269737836104384,349911929987209777,985476007231826,353743926392735230,353747467617901104,378917794489762080,681826272871045150,21644064393708778,115311588764078642,136951698469704208,115272067903815171,681901409468109520,353706753053179114,349913108160944688,116623087377809136,350287675525675061,364340879400541107,385983749225904049,681752685921241920,364339705259457039,364642648834134964,350024671739976245,364493644862584369,376108061284422384,116623494895145522,350263106718865973,360853677305445938,357200575959127056,371629545031748638,360733932015211252,94606083786134258,681752685527880627,349912692575208682,367948248278911779,378767496807779188,364341295321127474,136952872692208369,681751152627208909,346507288290017586,23068283868467907,23068283870246640,21681220927541812,364491976280560131,350065358837586482,386329413879401280,25409190132896309,361686528677099571,364491576747938307,361984758064796690,678108984937302770,349876727686086159,678144172121805552,116623087461385450,364304481158552350,350062203179456542,364341287422222898,115272438640482866,350287675188595408,393199981117327925,349876448876155634,349886600235859776,379144802572812629,350287675525675058,383626449681067056,346425885555872496,349914278568987506,681901425817588467,364339705429326058,371783748319400500,349876703139969076,25663628709794544,678144971354264112,357126592397277418,371856561099536112,385982991015990000,364491576790428721,349915049858714352,682023996546283056,349912708882661580,357503486164683363,3644915736185713,349987058427250174,14576943928997907,364453608582102577,678107785942651633,349911918834630159,349911913736060736,93671454902206320,349911909857235554,346432147957510942,353646043579685618,116623111627680576,378992939238038064,3796770950355698,364379642384007459,94605778909205040,3872747206670065,354472632635111715,364565139842585234,136916079042166706,360920252486177389,378770636024535838,678147327695559363,94606083784370703,364415632733703028,364341662496281140,349959355972047601,349912693431618097,360734355921462001,678144963029783088,357125809639451151,3646510884113040,349911921835252275,364340488070826865,79240537212996336,364304478412191757,349914278261119774,386432277598444275,678370883308688016,116623087461385450,347258736023493406,21680454478993968,346507292493412419,349913895174024003,349912696915823474,115272459239326035,95206858501598032,94606083784364593,3684852892104240,346494809148631875,25258965910907954,361909613276757649,25286608291903824,79202976170384208,678332058449859277,25436892632648946,364341287422223186,368173364345639954,25409255376568128,357202536212058672,371666330402462354,354466373741517554,349988360261276308,371628745968702096,79242097580757552,360735518291130147,357125521581799058,360921777233122225,375349568812817042,95207258043067200,350863481943553584,364414866314688240,350063768694486576,3871149247830866,349987058513954302,364339729805529842,371705456232110930,115272487562863441,364494691814054608,361984758069238512,116623083388976882,364339701441489406,115274395539390097,360959757127930864,985475796272882,364491560443697182,349987838179429104,364304240455389936,357090344665993970,350064964781462161,3720554705852978,349911914020034590,364341270946650673,94606084126766738,385981409063803636,349913475373280305,376108057119108146,357501529260476976,23068267562797106,371741479226265936,116623087378223664,349913495502356018,364416415524592277,346530030603213504,3644924091093554,364490019216803326,364491568425226800,349988640252351264,681901429894009393,350063785424868586,681751639088239249,349987058429351137,3796787086170865,364717031434504946,3609450967463568,378767129922848254,383626445434366992,350062203175359504,350263106763084576,364303392466457138,79212829608811443,346530136346399629,350036889717625490,136953000217612803,349911913850961411,350099775676694258,367946669463556611,79242097750645488,364341270777666061,357127004202588190,393385498563433200,371553617665133425,347252473673616192,364341270946650769,360734322885056542,364491560440066846,136951706876932894,94606083786143331,349915049858709558,364491560440493616,681902200594644720,371741479396993258,116623087378223664,364489990932976178,364304240455845938,3759740459546352,364304477310700274,349990972301458992,350137353330210864,357125809596996338,350137353330215568,349884211224236786,79212829609686672,25288560120844813,368172107783852595,3683674338808560,364489627797236594,25251138333444144,23068283995888464,364339705261179216,681901425817588658,354695717528065258,349913088157930224,349961745013166736,79242097753838782,357200951211477901,25288560424848242,14576911061604382,364490003335671072,371553617401827890,346507288249051968,371555179024108177,390536635278629616,23068300135836480,349913495676179184]
def tc_e_3_1_g0_1 : List ℕ := [349988232649726174,22467117816770590,378817328129186544,3646481283076657,357200584112853650,364341287251898398,94606116654970610,393347189346421393,383321957241494208,347252477781809856,3617213311139715,375385983189075454,21869494602757874,23067898135976640,3796399999111728,349989798164421406,25251138333015601,349913479368307486,360735122118726193,3795205392757534,136913755269786962,350062594639243885,368148975873224017,393571036704840242,367948267592283696,350109645467664720,21869470144249584,679321028072549667,346507288517819919,349988628234567696,3947076836578416,349951464901658110,382564391195054832,393571036704826659,349876702880741424,361686528677099571,350063785168261635,364794503929403955,94606083744551712,21907058736222772,346507288501054752,3871915527859491,349951467369212739,3684861386500848,368900423138543907,357427201089484849,25248660658159344,347258735727017616,136952477293497027,678371962961336835,346530030602748210,364604819447075569,357125438731572049,21869890017845808,385982970589643043,350024639008877376,21906288253269649,95206830258451968,21790823326433616,681866209955271408,25436917180514593,346530416420782083,364491304742490674,267340536036914,346534058289219070,3798377233685040,25258900679742194,678108577236844372,349913492756086287,349912720858475861,678147327782244918,357201370441904655,346531979104598067,136914138452924976,357126984116762125,3684530481910513,3909964725351939,346507292705413918,350061833750321809,21680068574845778,136953280167114243,136953264072006147,21644064482195331,371703890504646194,349988628234539955,25588764206093424,385982970589643043,3797553541796401,94606067478382078,21644060405345616,3796404203432594]
def TR_item_e_3_1_g0 : List ℕ := [tc_e_3_1_g0_0,tc_e_3_1_g0_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_3_1_g0_chk : chkJobsTN 16235535 9739267 ones_lit_3_1 6496268 RL_lit_3_1 false JL_3_1_g0 (decR (unp9 TR_item_e_3_1_g0)) = true := by decide +kernel
theorem item_e_3_1_g0 : JL_3_1_g0.all (sJ 16235535 9739267 ones_lit_3_1 6496268 RL_lit_3_1) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_1_g0_chk

def TR_item_e_3_1_g1 : List ℕ := [116623214904089353,390840341225956370,14277897667671601,347556970731870736,115571468508526705,347252477953430256,350138910679681973,385956079171214160,347252477953430256,364314391845042289,79245245091893812,79203009091930957,364569050285881357,364566702271744752,682055609786583794,3723982544684559,115272446839322115,346530112140473873,346531965715469041,115571085288238130,346495184551259185,136953261140391986,346418840825593357,364304497595074418,350062994171391025,360697142309317970,21907433683800912,21790831365605233,347470863088025330,371515661729906547,350061832306423536,357098106980993909,15628946193290256,357275727974205168,385945773329208052,25436909280413182,349986794745841150,364389536614095986,94606083787018994,364312002803038228,94605676524458740,364491576579838998,364644198296179440,116623478755395312,94606083786134258,364339705516430016,386134837788529490,682055609786583697,681828034460370447,116623486826829423,364715165317096368,350081804737663730,115313158321671028,360732757368936977,349911954451622398,116623511539828222,3644915767516176,115310043630619870,385982588719010704,378994105219208208,678144963158982581,116623478755381452,350062240095811636,390840345524505481,379142956896745105,349911914104112638,116623190017774129,378917794488439347,349916630613456533,530559887590347505,378771435429516478,678144954960106034,357126622180523233,682054827288021648,357125809473996303,350216403446052912,346507288292378110,678145737802830864,94606100521806058,383321952655013571,350262324004852272,116623486994019888,382576767241569790,366218373301719600,379142932010918742,350062244113574398,679091680037491248,371555166992193135,350063768862614067,350287678314846770,136914155878206288,349988623944897219,371632678016832149,349988621196446358,349912734200253120,350024259778264947,349912704933651794,116623190017769810,21679679958087315,354695718598101554,349914294698080080,378770636025764497,94606079709270770,364642265861126257,360935079869707824,393195296743266864,364462292266453824,94606075716899764,350063801311182384,25290928690104147,681752307439047315,94606067691897138,360958188602018354,116322532936215600,681752421506290323,94606092238012722,360958188602018353,681828613163094672,3646893301107946,681828349012361091,86416484741334251,375385605099213616,371555949291328371,94606116611637075,350212492842628656,79243687558868020,681753097251279469,349884227535252684,350362798730648259,357126592568431584,361680269361141790,3644929323846576,349884211224236883,681828629425441822,678145753940429002,79240532235938026,678146528633854861,350062985934970090,530412769890999028,350290034702669854,349987066581293812,681752701804022665,79202975998723599,364791372811541293,3644923922108978,350063768690520862,347252473704927984,376337408977967669,364490011022404416,79260117572178768,116623519354160941,3644932076720688,371703890971875358,678144963030723218,378769078662119730,364452471475158576,378994508834011153,372006067923178224,393242730666877781,25514418441803806,360961740604311843,682091224451633712,353709088025020722,21680450487968598,349951463561122659,678334012834779888,360958216069113138,264967631608368,25251000013357347,349874341274520384,364529548485066289,526880151246445106,364339717704568606,23067896780113728,349912329523380337,21680071253807666,225459004101170,371629549193556766,136970896590641712,678146520392985891,3683812911934770,350214857255342640,386208001178915331,116623084200671285,25514385738748564,371779043446113790,678371970943425364,371854180125427215,94606067870272320,679321032372928369,357089561866848783,347252473665133104,357125809428578112,357125438477689680,378992939235823102,3871915698166515,681791057136894243,376337409231873231,21644447449015584,393273197239937856,136913759262134835,349916626663713603,389590705279849009,350184790236741745,94605676098900528,357579056182971124,385981414343428753,364489994896293748,115571060907121202,347252478124202544,357578240810269013,371553312481546897,385982955397827408,350062982934313012,357125809473133106,364341270946653072,79242111137986612,364454770912012909,15403111991263152,115310048777095730,136914158627541712,364341270946632387,357202723746028082,3947892041194032,136954046661700946,364454401228996899,350215044873361968,3870350436506160,364339721696506654,378844207103386516,44683826]
set_option maxHeartbeats 0 in
theorem item_e_3_1_g1_chk : chkJobsTN 16235535 9739267 ones_lit_3_1 6496268 RL_lit_3_1 false JL_3_1_g1 (decR (unp9 TR_item_e_3_1_g1)) = true := by decide +kernel
theorem item_e_3_1_g1 : JL_3_1_g1.all (sJ 16235535 9739267 ones_lit_3_1 6496268 RL_lit_3_1) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_1_g1_chk

def TR_item_r0 : List ℕ := [148035342466844544,147885003767089169,360710642079205265,14290042411906772,1220462893008496,1366042971426003,116638420262437054,115571058126437392,396776923193476624,1315034573047697,10896129088395315,123020546202510433,1203865177623434,3682223270463025,382337855613702578,115511191998236833,1542034588636224,36895110522570384,683680630171193952,119104555907875306,32613220096689984,131140125192177508,123958307792111424,162538232205174148,7296160827511296,1290910370522209,389587946938861200,353494208824061188,165996126328338441,10971540913624032,360710852335460353,115571057051849681,1515435218606688,14277543785885330,1203865187705872,346280337764812849,7897443616631825,375129699618530401,346280445407528567,1747307084333687,398080868417862866,115571187245188777,124405262524975120,346280444894381969,3607087868990321,1291207910768830,353494208824061232,1506190175778825,14277609015701138,1203865177079824,683755257563184,176815732254402198,535106964074112113,115571187245192213,169716386175579648,527297773210357440,7816244258930837,364491166485759844,1290910285616753,1658319446533777,678148128855857906,349986664289582593,384103945948764864,346272132814783876,123319608942095040,1290000989177664,126637311197247890,683605469111390609,115571060694477313,30519032984100881,985482050439190,14277538775974078,68682491281981456,7290020471244393,346284618131359585,65620348206909041,1290967446611041,117234415632966,65604504704550960,7666142810407009,47040620412469841,360695581168767371,78308479706881,65377153696924272,123927395555976297,1290001039750656,126844474278721584,7307969414985216,79202641738097761,683680630169311117,316364774769898,360713200625270974,115571057731326929,346279538174501376,7897443276639936,126243356476548193,7307861393479697,11196642272928785,11254634405038100,1515435232610112,126637311197551346,14290042346768426,364491168892600336,122940081585358871,346279538239206912,360732363226527748,9054943566695232,174453229361931361,11253847441721208,10971145581281281,346267813628224616,7296094283872320,75935667373444,76365939281522,7816244258930834,11272103551439233,65003370588325737,1295888156257169,167215458702322900,384106294198881888,116718220788422513,126543887237473056,124405262411431799,126243340855829184,126694233831114353,8510542237458840,386377211317027681,360710878792976567,11253782893994708,65604508270470935,145568875473471665,174449316259689984,169941414649040849,169677030093426641,65229181560227765,360699577688952681,375136076941673860,123952994350978679,1671330571380100,66747465442945680,123932874874659945,166036837544811072,7897276084322408,122716084081554433,32612870407431942,360695662026605668,46890331130963041,7897292395319808,346280444895264865,389563822224122033,353494208844437777,360712805576428152,1746345349704917,126409528678120658,384103945924905002,122940081327900692,174950720107771392,7331123367356265,10971145835652887,389587945113686401,29156953827493729,459487062098793,11196575710046354,29156957308856087,65608422399590401,124377937981378657,375136055275454321,1291158991956599,174424657933985430,382337334468338705,148035320810958433,65229206277982418,387865237990304361,65604504704550913,7253035171874401,7364989022119121,126769378551506314,123927387419208305,123129187918050912,169692903417153578,123319608979410816,492954558695441,123094215461146226,145598835889535136,384105511464067776,123951263386080881,174424657951619136,122724879908890473,7664904349498388,28937002369955882,396769413457880937,464184034182721,7517696057082487,118201097659497,43587093001052306,65377104779874816,411192851060588649,1666631407057942,319508378184336,124478058971687568,11254630245433449,169827321853052948,148035320810958485,29169903180056786,174424657951619136,398080868502316905,57825449042317169,346309267176198241,1278252389680993,123319608980963479,451656101431313,396765489632579186,29156953742936065,7897316851192896,7891014281234017,7289448239563777,44035621417746914,411207855234748517,3757653248312945,1541251829073554,44561805877851794,144353854174901856,375162503098632209,169601887421757312,535163298180134592,9619449191121557,126544163014103137,32913790935515156,12706515482150520,29083375529496676,32462930634487417,4040669437273056,122722437613151280,169677231936614401,360710518799246016,48932937255370772,195078138580556356,126393645712970116,382339999314842668,3607386335613316,230933126259357745,360713200649896033,45012925137208708,122712416938091638,29169611893329600,177191706736705553,123952045716514665,32913790939938833,12706906747806840,180650330266936900,12863466462127204,28933891893891188,44561628063403993,360710452914697824,3682531260794903,534507755211030960,101969861425938485,3606956161903201,1280625846978770,28931584834639920,126544179327649636,126619091758960128,126468745441996009,375135294240903184,346280696191416000,7327397134509120,7515290242269033,32897887075750672,346282726794896352,29195301783013559,126243343643656041,29160891888367200,29159684578447974,32897887245647428,346282726794896352,29195301783013559,360710868656766825,1690758273209969,122712230102538288,1690758284834400,1278253666768944,7515306802530193,165995567363839009,7515290305230528,167685506439451012,32897887245624000,346282726794896352,30172183504554167,65620591369520740,128135176051396705,3607112459358912,68607295445533110,346282685771431777,388061233052822884,307656770024452,1767468830295991,360708235760112052,346283101543528128,144731970622743569,43587117740007936,388061233050212740,307656770024452,1767468830295991,360708235760112052,375140992205260817,389587946897315441,10896127818527232,123956742735693713,176740484052860950,43585331803481105,7289858037694484,28933873477714945,32462694217295236,549574246143297433,29535049922347445,169677007708415136,346309267176322944,32612960608110456,360733928840415076,50431889]
set_option maxHeartbeats 0 in
theorem item_r0_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true EJ0 (decR (unp9 TR_item_r0)) = true := by decide +kernel
theorem item_r0 : EJ0.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_r0_chk

set_option maxHeartbeats 0 in
theorem rf : RF mm TT true RR base.toFinset := by
  have rok_0_0 : rok (327690, 3) = true := by decide +kernel
  have rfe_0_0 : RF mm TT true [(327690, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 327690 3 0 262146 65544 ones_lit_0_0 RL_lit_0_0 bz_lit_0_0
      (fun _ he => by simp at he) rok_0_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_0
  have rok_0_1 : rok (12583296, 3) = true := by decide +kernel
  have rfe_0_1 : RF mm TT true [(12583296, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 12583296 3 0 8388736 4194560 ones_lit_0_1 RL_lit_0_1 bz_lit_0_1
      (fun _ he => by simp at he) rok_0_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_1
  have rok_0_2 : rok (5243040, 3) = true := by decide +kernel
  have rfe_0_2 : RF mm TT true [(5243040, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 5243040 3 0 1048704 4194336 ones_lit_0_2 RL_lit_0_2 bz_lit_0_2
      (fun _ he => by simp at he) rok_0_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_2
  have rok_0_3 : rok (165, 3) = true := by decide +kernel
  have rfe_0_3 : RF mm TT true [(165, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 165 3 0 129 36 ones_lit_0_3 RL_lit_0_3 bz_lit_0_3
      (fun _ he => by simp at he) rok_0_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_3
  have rok_0_4 : rok (393600, 3) = true := by decide +kernel
  have rfe_0_4 : RF mm TT true [(393600, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 393600 3 0 262272 131328 ones_lit_0_4 RL_lit_0_4 bz_lit_0_4
      (fun _ he => by simp at he) rok_0_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_4
  have rok_0_5 : rok (10485770, 3) = true := by decide +kernel
  have rfe_0_5 : RF mm TT true [(10485770, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 10485770 3 0 8388610 2097160 ones_lit_0_5 RL_lit_0_5 bz_lit_0_5
      (fun _ he => by simp at he) rok_0_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_5
  have rok_0_6 : rok (164000, 3) = true := by decide +kernel
  have rfe_0_6 : RF mm TT true [(164000, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 164000 3 0 32896 131104 ones_lit_0_6 RL_lit_0_6 bz_lit_0_6
      (fun _ he => by simp at he) rok_0_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_6
  have rok_0_7 : rok (337920, 3) = true := by decide +kernel
  have rfe_0_7 : RF mm TT true [(337920, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 337920 3 0 264192 73728 ones_lit_0_7 RL_lit_0_7 bz_lit_0_7
      (fun _ he => by simp at he) rok_0_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_7
  have rok_0_8 : rok (198, 3) = true := by decide +kernel
  have rfe_0_8 : RF mm TT true [(198, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 198 3 0 130 68 ones_lit_0_8 RL_lit_0_8 bz_lit_0_8
      (fun _ he => by simp at he) rok_0_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_8
  have rok_0_9 : rok (12595200, 3) = true := by decide +kernel
  have rfe_0_9 : RF mm TT true [(12595200, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 12595200 3 0 8392704 4202496 ones_lit_0_9 RL_lit_0_9 bz_lit_0_9
      (fun _ he => by simp at he) rok_0_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_9
  have rok_0_10 : rok (10496000, 3) = true := by decide +kernel
  have rfe_0_10 : RF mm TT true [(10496000, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 10496000 3 0 8390656 2105344 ones_lit_0_10 RL_lit_0_10 bz_lit_0_10
      (fun _ he => by simp at he) rok_0_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_10
  have rok_0_11 : rok (405504, 3) = true := by decide +kernel
  have rfe_0_11 : RF mm TT true [(405504, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 405504 3 0 266240 139264 ones_lit_0_11 RL_lit_0_11 bz_lit_0_11
      (fun _ he => by simp at he) rok_0_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_11
  have rok_0_12 : rok (26240800, 4) = true := by decide +kernel
  have rfe_0_12 : RF mm TT true [(26240800, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 26240800 4 0 9438208 16802592 ones_lit_0_12 RL_lit_0_12 bz_lit_0_12
      (fun _ he => by simp at he) rok_0_12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_12
  have rok_0_13 : rok (845600, 4) = true := by decide +kernel
  have rfe_0_13 : RF mm TT true [(845600, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 845600 4 0 295936 549664 ones_lit_0_13 RL_lit_0_13 bz_lit_0_13
      (fun _ he => by simp at he) rok_0_13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_13
  have rok_0_14 : rok (15138830, 4) = true := by decide +kernel
  have rfe_0_14 : RF mm TT true [(15138830, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 15138830 4 0 8650754 6488076 ones_lit_0_14 RL_lit_0_14 bz_lit_0_14
      (fun _ he => by simp at he) rok_0_14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_14
  have rf0 : RF mm TT true RL0 base.toFinset := rf_append rfe_0_0 (rf_append rfe_0_1 (rf_append rfe_0_2 (rf_append rfe_0_3 (rf_append rfe_0_4 (rf_append rfe_0_5 (rf_append rfe_0_6 (rf_append rfe_0_7 (rf_append rfe_0_8 (rf_append rfe_0_9 (rf_append rfe_0_10 (rf_append rfe_0_11 (rf_append rfe_0_12 (rf_append rfe_0_13 (rfe_0_14))))))))))))))
  have rok_1_0 : rok (710304, 5) = true := by decide +kernel
  have rfe_1_0 : RF mm TT true [(710304, 5)] base.toFinset :=
    rf_entry_lit (RL0) [164000] 710304 5 0 38016 672288 ones_lit_1_0 RL_lit_1_0 bz_lit_1_0
      (rf0) rok_1_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_0
  have rok_1_1 : rok (23254, 5) = true := by decide +kernel
  have rfe_1_1 : RF mm TT true [(23254, 5)] base.toFinset :=
    rf_entry_lit (RL0) [198] 23254 5 0 6274 16980 ones_lit_1_1 RL_lit_1_1 bz_lit_1_1
      (rf0) rok_1_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_1
  have rok_1_2 : rok (22042272, 5) = true := by decide +kernel
  have rfe_1_2 : RF mm TT true [(22042272, 5)] base.toFinset :=
    rf_entry_lit (RL0) [5243040] 22042272 5 0 1053824 20988448 ones_lit_1_2 RL_lit_1_2 bz_lit_1_2
      (rf0) rok_1_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_2
  have rok_1_3 : rok (13645216, 6) = true := by decide +kernel
  have rfe_1_3 : RF mm TT true [(13645216, 6)] base.toFinset :=
    rf_entry_lit (RL0) [12583296, 5243040, 12595200] 13645216 6 0 9442432 4202784 ones_lit_1_3 RL_lit_1_3 bz_lit_1_3
      (rf0) rok_1_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_3
  have rok_1_4 : rok (473102, 6) = true := by decide +kernel
  have rfe_1_4 : RF mm TT true [(473102, 6)] base.toFinset :=
    rf_entry_lit (RL0) [327690, 337920, 405504] 473102 6 0 268290 204812 ones_lit_1_4 RL_lit_1_4 bz_lit_1_4
      (rf0) rok_1_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_4
  have rok_1_5 : rok (439712, 6) = true := by decide +kernel
  have rfe_1_5 : RF mm TT true [(439712, 6)] base.toFinset :=
    rf_entry_lit (RL0) [393600, 164000, 405504] 439712 6 0 300160 139552 ones_lit_1_5 RL_lit_1_5 bz_lit_1_5
      (rf0) rok_1_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_5
  have rok_1_6 : rok (14694414, 6) = true := by decide +kernel
  have rfe_1_6 : RF mm TT true [(14694414, 6)] base.toFinset :=
    rf_entry_lit (RL0) [10485770, 12595200, 10496000] 14694414 6 0 8394754 6299660 ones_lit_1_6 RL_lit_1_6 bz_lit_1_6
      (rf0) rok_1_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_6
  have rok_1_7 : rok (7340263, 6) = true := by decide +kernel
  have rfe_1_7 : RF mm TT true [(7340263, 6)] base.toFinset :=
    rf_entry_lit (RL0) [5243040, 165, 198] 7340263 6 0 1048707 6291556 ones_lit_1_7 RL_lit_1_7 bz_lit_1_7
      (rf0) rok_1_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_7
  have rok_1_8 : rok (13631917, 6) = true := by decide +kernel
  have rfe_1_8 : RF mm TT true [(13631917, 6)] base.toFinset :=
    rf_entry_lit (RL0) [12583296, 5243040, 165] 13631917 6 0 9437313 4194604 ones_lit_1_8 RL_lit_1_8 bz_lit_1_8
      (rf0) rok_1_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_8
  have rok_1_9 : rok (371723, 5) = true := by decide +kernel
  have rfe_1_9 : RF mm TT true [(371723, 5)] base.toFinset :=
    rf_entry_lit (RL0) [327690, 337920] 371723 5 0 297987 73736 ones_lit_1_9 RL_lit_1_9 bz_lit_1_9
      (rf0) rok_1_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_9
  have rok_1_10 : rok (14070784, 5) = true := by decide +kernel
  have rfe_1_10 : RF mm TT true [(14070784, 5)] base.toFinset :=
    rf_entry_lit (RL0) [12595200, 405504] 14070784 5 0 9737216 4333568 ones_lit_1_10 RL_lit_1_10 bz_lit_1_10
      (rf0) rok_1_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_10
  have rok_1_11 : rok (11545611, 5) = true := by decide +kernel
  have rfe_1_11 : RF mm TT true [(11545611, 5)] base.toFinset :=
    rf_entry_lit (RL0) [10485770, 10496000] 11545611 5 0 9440259 2105352 ones_lit_1_11 RL_lit_1_11 bz_lit_1_11
      (rf0) rok_1_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_11
  have rok_1_12 : rok (15153152, 4) = true := by decide +kernel
  have rfe_1_12 : RF mm TT true [(15153152, 4)] base.toFinset :=
    rf_entry_lit (RL0) [337920] 15153152 4 0 8656896 6496256 ones_lit_1_12 RL_lit_1_12 bz_lit_1_12
      (rf0) rok_1_12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_12
  have rf1 : RF mm TT true RL1 base.toFinset := rf_append rfe_1_0 (rf_append rfe_1_1 (rf_append rfe_1_2 (rf_append rfe_1_3 (rf_append rfe_1_4 (rf_append rfe_1_5 (rf_append rfe_1_6 (rf_append rfe_1_7 (rf_append rfe_1_8 (rf_append rfe_1_9 (rf_append rfe_1_10 (rf_append rfe_1_11 (rfe_1_12))))))))))))
  have rok_2_0 : rok (15729135, 7) = true := by decide +kernel
  have rfe_2_0 : RF mm TT true [(15729135, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [7340263, 13631917] 15729135 7 0 9437315 6291820 ones_lit_2_0 RL_lit_2_0 bz_lit_2_0
      (rf_append (rf0) rf1) rok_2_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_0
  have rok_2_1 : rok (30439328, 7) = true := by decide +kernel
  have rfe_2_1 : RF mm TT true [(30439328, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [22042272, 26240800, 13645216] 30439328 7 0 9442432 20996896 ones_lit_2_1 RL_lit_2_1 bz_lit_2_1
      (rf_append (rf0) rf1) rok_2_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_1
  have rok_2_2 : rok (980896, 7) = true := by decide +kernel
  have rfe_2_2 : RF mm TT true [(980896, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [710304, 439712, 845600] 980896 7 0 300160 680736 ones_lit_2_2 RL_lit_2_2 bz_lit_2_2
      (rf_append (rf0) rf1) rok_2_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_2
  have rok_2_3 : rok (15744015, 7) = true := by decide +kernel
  have rfe_2_3 : RF mm TT true [(15744015, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [14694414, 11545611] 15744015 7 0 9444355 6299660 ones_lit_2_3 RL_lit_2_3 bz_lit_2_3
      (rf_append (rf0) rf1) rok_2_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_3
  have rok_2_4 : rok (506895, 7) = true := by decide +kernel
  have rfe_2_4 : RF mm TT true [(506895, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [473102, 371723] 506895 7 0 302083 204812 ones_lit_2_4 RL_lit_2_4 bz_lit_2_4
      (rf_append (rf0) rf1) rok_2_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_4
  have rok_2_5 : rok (15153166, 7) = true := by decide +kernel
  have rfe_2_5 : RF mm TT true [(15153166, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [473102, 14694414, 15138830, 15153152] 15153166 7 0 8656898 6496268 ones_lit_2_5 RL_lit_2_5 bz_lit_2_5
      (rf_append (rf0) rf1) rok_2_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_5
  have rok_2_6 : rok (14071200, 7) = true := by decide +kernel
  have rfe_2_6 : RF mm TT true [(14071200, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [12583296, 5243040, 13645216, 439712, 14070784] 14071200 7 0 9737344 4333856 ones_lit_2_6 RL_lit_2_6 bz_lit_2_6
      (rf_append (rf0) rf1) rok_2_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_6
  have rf2 : RF mm TT true RL2 base.toFinset := rf_append rfe_2_0 (rf_append rfe_2_1 (rf_append rfe_2_2 (rf_append rfe_2_3 (rf_append rfe_2_4 (rf_append rfe_2_5 (rfe_2_6))))))
  have chk_e_3_0 : JL_3_0.all (sJ 31389600 9737344 ones_lit_3_0 21652256 RL_lit_3_0) = true := by
    rw [JL_3_0_eq, JL_3_0_lit]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨item_e_3_0_g0, item_e_3_0_g1⟩
  have rok_3_0 : rok (31389600, 8) = true := by decide +kernel
  have rfe_3_0 : RF mm TT true [(31389600, 8)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [14071200, 30439328, 980896] 31389600 8 0 9737344 21652256 ones_lit_3_0 RL_lit_3_0 bz_lit_3_0
      (rf_append (rf_append (rf0) rf1) rf2) rok_3_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      chk_e_3_0
  have chk_e_3_1 : JL_3_1.all (sJ 16235535 9739267 ones_lit_3_1 6496268 RL_lit_3_1) = true := by
    rw [JL_3_1_eq, JL_3_1_lit]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨item_e_3_1_g0, item_e_3_1_g1⟩
  have rok_3_1 : rok (16235535, 8) = true := by decide +kernel
  have rfe_3_1 : RF mm TT true [(16235535, 8)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [15153166, 15744015, 506895] 16235535 8 0 9739267 6496268 ones_lit_3_1 RL_lit_3_1 bz_lit_3_1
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
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739395 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hM, _, hs, hR⟩
  exact PEqualNP.Outside.V_meta_123663__k10.Inf.lowR C.size (by omega) (PEqualNP.Outside.V_meta_123663__k10.Inf.bridge C hM hR)

end PEqualNP.Outside.V_meta_123663__k10

theorem PEqualNP.Outside.V_meta_123663__k10 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739395 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739395 (5 * i.val + j.val)) C →
  10 ≤ C.size) :=
  ⟨PEqualNP.Outside.V_meta_123663__k10.sup_main, fun C h1 h2 h3 => by
    by_contra h
    exact PEqualNP.Outside.V_meta_123663__k10.inf_main ⟨C, h1, h2, by omega, h3⟩⟩
