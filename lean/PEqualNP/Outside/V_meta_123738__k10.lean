import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123738__k10

namespace Sup

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.and, [8, 10]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [17, 18]⟩], 19⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803813 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.V_meta_123738__k10.Sup.C0, PEqualNP.Outside.V_meta_123738__k10.Sup.m0, PEqualNP.Outside.V_meta_123738__k10.Sup.r0, by decide, ?_⟩
  intro u v
  rw [PEqualNP.Outside.V_meta_123738__k10.Sup.eval_eq_outM u v]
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

def TAB : ℕ := 11803813
def AF (i : Fin 5) (j : Fin 5) : Bool := Nat.testBit TAB (5 * i.val + j.val)
def mm : ℕ := 2 ^ 25 - 1
def TT : ℕ := TAB
def ones : List ℕ := (List.range 25).filter fun p => TAB.testBit p
def zers : ℕ := mm ^^^ TT
def xs : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]
def base : List ℕ := xs ++ [0, mm]

def RL0 : List (ℕ × ℕ) := [(393228, 3), (12583296, 3), (6291462, 3), (12582924, 3), (393600, 3), (295200, 3), (405504, 3), (12595200, 3), (337920, 3), (294921, 3), (22708245, 4), (22708896, 4)]
def RL1 : List (ℕ × ℕ) := [(27033625, 5), (27034400, 5), (473102, 6), (15138830, 6), (14057485, 6), (14694414, 6), (14057888, 6), (15153152, 6), (13631917, 5), (426413, 4)]
def RL2 : List (ℕ × ℕ) := [(31359904, 7), (31359005, 7), (15153166, 8), (14057901, 7)]
def RL3 : List (ℕ × ℕ) := [(31359933, 8)]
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
def ones_lit_0_2 : List ℕ := [2, 21]
def RL_lit_0_2 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_2 : List ℕ := [6, 6291456, 2097154, 4194308, 0, 6291462]
def EJ_0_2 := exN 6291462 2097156 ones_lit_0_2 4194306 RL_lit_0_2 0
  ((jobs0N ones_lit_0_2 4194306 6291462 RL_lit_0_2 bz_lit_0_2 3).filter
    fun j => !(skipJ 6291462 2097156 ones_lit_0_2 4194306 RL_lit_0_2 j))
def ones_lit_0_3 : List ℕ := [2, 23]
def RL_lit_0_3 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_3 : List ℕ := [12, 12582912, 4194308, 8388616, 0, 12582924]
def EJ_0_3 := exN 12582924 8388612 ones_lit_0_3 4194312 RL_lit_0_3 0
  ((jobs0N ones_lit_0_3 4194312 12582924 RL_lit_0_3 bz_lit_0_3 3).filter
    fun j => !(skipJ 12582924 8388612 ones_lit_0_3 4194312 RL_lit_0_3 j))
def ones_lit_0_4 : List ℕ := [7, 18]
def RL_lit_0_4 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_4 : List ℕ := [384, 393216, 131200, 262400, 0, 393600]
def EJ_0_4 := exN 393600 262272 ones_lit_0_4 131328 RL_lit_0_4 0
  ((jobs0N ones_lit_0_4 131328 393600 RL_lit_0_4 bz_lit_0_4 3).filter
    fun j => !(skipJ 393600 262272 ones_lit_0_4 131328 RL_lit_0_4 j))
def ones_lit_0_5 : List ℕ := [5, 18]
def RL_lit_0_5 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_5 : List ℕ := [288, 294912, 32800, 262400, 0, 295200]
def EJ_0_5 := exN 295200 262176 ones_lit_0_5 33024 RL_lit_0_5 0
  ((jobs0N ones_lit_0_5 33024 295200 RL_lit_0_5 bz_lit_0_5 3).filter
    fun j => !(skipJ 295200 262176 ones_lit_0_5 33024 RL_lit_0_5 j))
def ones_lit_0_6 : List ℕ := [12, 18]
def RL_lit_0_6 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_6 : List ℕ := [12288, 393216, 135168, 270336, 0, 405504]
def EJ_0_6 := exN 405504 266240 ones_lit_0_6 139264 RL_lit_0_6 0
  ((jobs0N ones_lit_0_6 139264 405504 RL_lit_0_6 bz_lit_0_6 3).filter
    fun j => !(skipJ 405504 266240 ones_lit_0_6 139264 RL_lit_0_6 j))
def ones_lit_0_7 : List ℕ := [12, 23]
def RL_lit_0_7 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_7 : List ℕ := [12288, 12582912, 4198400, 8396800, 0, 12595200]
def EJ_0_7 := exN 12595200 8392704 ones_lit_0_7 4202496 RL_lit_0_7 0
  ((jobs0N ones_lit_0_7 4202496 12595200 RL_lit_0_7 bz_lit_0_7 3).filter
    fun j => !(skipJ 12595200 8392704 ones_lit_0_7 4202496 RL_lit_0_7 j))
def ones_lit_0_8 : List ℕ := [11, 18]
def RL_lit_0_8 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_8 : List ℕ := [10240, 327680, 67584, 270336, 0, 337920]
def EJ_0_8 := exN 337920 264192 ones_lit_0_8 73728 RL_lit_0_8 0
  ((jobs0N ones_lit_0_8 73728 337920 RL_lit_0_8 bz_lit_0_8 3).filter
    fun j => !(skipJ 337920 264192 ones_lit_0_8 73728 RL_lit_0_8 j))
def ones_lit_0_9 : List ℕ := [0, 18]
def RL_lit_0_9 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_9 : List ℕ := [9, 294912, 32769, 262152, 0, 294921]
def EJ_0_9 := exN 294921 262145 ones_lit_0_9 32776 RL_lit_0_9 0
  ((jobs0N ones_lit_0_9 32776 294921 RL_lit_0_9 bz_lit_0_9 3).filter
    fun j => !(skipJ 294921 262145 ones_lit_0_9 32776 RL_lit_0_9 j))
def ones_lit_0_10 : List ℕ := [0, 2, 20]
def RL_lit_0_10 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_10 : List ℕ := [21, 688128, 22020096, 1081345, 4325380, 17301520, 0, 22708245]
def EJ_0_10 := exN 22708245 1048581 ones_lit_0_10 21659664 RL_lit_0_10 0
  ((jobs0N ones_lit_0_10 21659664 22708245 RL_lit_0_10 bz_lit_0_10 4).filter
    fun j => !(skipJ 22708245 1048581 ones_lit_0_10 21659664 RL_lit_0_10 j))
def ones_lit_0_11 : List ℕ := [5, 7, 20]
def RL_lit_0_11 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_11 : List ℕ := [672, 688128, 22020096, 1081376, 4325504, 17302016, 0, 22708896]
def EJ_0_11 := exN 22708896 1048736 ones_lit_0_11 21660160 RL_lit_0_11 0
  ((jobs0N ones_lit_0_11 21660160 22708896 RL_lit_0_11 bz_lit_0_11 4).filter
    fun j => !(skipJ 22708896 1048736 ones_lit_0_11 21660160 RL_lit_0_11 j))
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
def ones_lit_1_2 : List ℕ := [2, 11, 12, 18]
def RL_lit_1_2 : List (ℕ × ℕ) := [(393228, 3), (405504, 3), (337920, 3)]
def bz_lit_1_2 : List ℕ := [14, 14336, 458752, 67586, 135172, 270344, 0, 473102]
def EJ_1_2 := exN 473102 268292 ones_lit_1_2 204810 RL_lit_1_2 0
  ((jobs0N ones_lit_1_2 204810 473102 RL_lit_1_2 bz_lit_1_2 6).filter
    fun j => !(skipJ 473102 268292 ones_lit_1_2 204810 RL_lit_1_2 j))
def ones_lit_1_3 : List ℕ := [2, 18, 21, 23]
def RL_lit_1_3 : List (ℕ × ℕ) := [(393228, 3), (6291462, 3), (12582924, 3)]
def bz_lit_1_3 : List ℕ := [14, 458752, 14680064, 2162690, 4325380, 8650760, 0, 15138830]
def EJ_1_3 := exN 15138830 10747908 ones_lit_1_3 4390922 RL_lit_1_3 0
  ((jobs0N ones_lit_1_3 4390922 15138830 RL_lit_1_3 bz_lit_1_3 6).filter
    fun j => !(skipJ 15138830 10747908 ones_lit_1_3 4390922 RL_lit_1_3 j))
def ones_lit_1_4 : List ℕ := [0, 2, 18, 20, 23]
def RL_lit_1_4 : List (ℕ × ℕ) := [(393228, 3), (12582924, 3), (294921, 3)]
def bz_lit_1_4 : List ℕ := [13, 425984, 13631488, 1081345, 4325380, 8650760, 0, 14057485]
def EJ_1_4 := exN 14057485 9699333 ones_lit_1_4 4358152 RL_lit_1_4 0
  ((jobs0N ones_lit_1_4 4358152 14057485 RL_lit_1_4 bz_lit_1_4 6).filter
    fun j => !(skipJ 14057485 9699333 ones_lit_1_4 4358152 RL_lit_1_4 j))
def ones_lit_1_5 : List ℕ := [2, 11, 12, 21, 23]
def RL_lit_1_5 : List (ℕ × ℕ) := [(6291462, 3), (12582924, 3), (12595200, 3)]
def bz_lit_1_5 : List ℕ := [14, 14336, 14680064, 2099202, 4198404, 8396808, 0, 14694414]
def EJ_1_5 := exN 14694414 10491908 ones_lit_1_5 4202506 RL_lit_1_5 0
  ((jobs0N ones_lit_1_5 4202506 14694414 RL_lit_1_5 bz_lit_1_5 6).filter
    fun j => !(skipJ 14694414 10491908 ones_lit_1_5 4202506 RL_lit_1_5 j))
def ones_lit_1_6 : List ℕ := [5, 7, 18, 20, 23]
def RL_lit_1_6 : List (ℕ × ℕ) := [(12583296, 3), (393600, 3), (295200, 3)]
def bz_lit_1_6 : List ℕ := [416, 425984, 13631488, 1081376, 4325504, 8651008, 0, 14057888]
def EJ_1_6 := exN 14057888 9699488 ones_lit_1_6 4358400 RL_lit_1_6 0
  ((jobs0N ones_lit_1_6 4358400 14057888 RL_lit_1_6 bz_lit_1_6 6).filter
    fun j => !(skipJ 14057888 9699488 ones_lit_1_6 4358400 RL_lit_1_6 j))
def ones_lit_1_7 : List ℕ := [11, 12, 18, 21, 23]
def RL_lit_1_7 : List (ℕ × ℕ) := [(405504, 3), (12595200, 3), (337920, 3)]
def bz_lit_1_7 : List ℕ := [14336, 458752, 14680064, 2164736, 4329472, 8658944, 0, 15153152]
def EJ_1_7 := exN 15153152 10754048 ones_lit_1_7 4399104 RL_lit_1_7 0
  ((jobs0N ones_lit_1_7 4399104 15153152 RL_lit_1_7 bz_lit_1_7 6).filter
    fun j => !(skipJ 15153152 10754048 ones_lit_1_7 4399104 RL_lit_1_7 j))
def ones_lit_1_8 : List ℕ := [0, 2, 5, 7, 20, 23]
def RL_lit_1_8 : List (ℕ × ℕ) := [(12583296, 3), (12582924, 3)]
def bz_lit_1_8 : List ℕ := [13, 416, 13631488, 1048609, 4194436, 8388872, 0, 13631917]
def EJ_1_8 := exN 13631917 9437349 ones_lit_1_8 4194568 RL_lit_1_8 0
  ((jobs0N ones_lit_1_8 4194568 13631917 RL_lit_1_8 bz_lit_1_8 5).filter
    fun j => !(skipJ 13631917 9437349 ones_lit_1_8 4194568 RL_lit_1_8 j))
def ones_lit_1_9 : List ℕ := [0, 2, 5, 7, 18]
def RL_lit_1_9 : List (ℕ × ℕ) := [(393228, 3)]
def bz_lit_1_9 : List ℕ := [13, 416, 425984, 32801, 131204, 262408, 0, 426413]
def EJ_1_9 := exN 426413 262309 ones_lit_1_9 164104 RL_lit_1_9 0
  ((jobs0N ones_lit_1_9 164104 426413 RL_lit_1_9 bz_lit_1_9 4).filter
    fun j => !(skipJ 426413 262309 ones_lit_1_9 164104 RL_lit_1_9 j))
def ones_lit_2_0 : List ℕ := [5, 7, 18, 20, 23]
def RL_lit_2_0 : List (ℕ × ℕ) := [(22708896, 4), (27034400, 5), (14057888, 6)]
def bz_lit_2_0 : List ℕ := [928, 950272, 30408704, 1081376, 4325504, 8651008, 17302016, 0, 31359904]
def EJ_2_0 := exN 31359904 9699488 ones_lit_2_0 21660416 RL_lit_2_0 0
  ((jobs0N ones_lit_2_0 21660416 31359904 RL_lit_2_0 bz_lit_2_0 7).filter
    fun j => !(skipJ 31359904 9699488 ones_lit_2_0 21660416 RL_lit_2_0 j))
def ones_lit_2_1 : List ℕ := [0, 2, 18, 20, 23]
def RL_lit_2_1 : List (ℕ × ℕ) := [(22708245, 4), (27033625, 5), (14057485, 6)]
def bz_lit_2_1 : List ℕ := [29, 950272, 30408704, 1081345, 4325380, 8650760, 17301520, 0, 31359005]
def EJ_2_1 := exN 31359005 9699333 ones_lit_2_1 21659672 RL_lit_2_1 0
  ((jobs0N ones_lit_2_1 21659672 31359005 RL_lit_2_1 bz_lit_2_1 7).filter
    fun j => !(skipJ 31359005 9699333 ones_lit_2_1 21659672 RL_lit_2_1 j))
def ones_lit_2_2 : List ℕ := [2, 11, 12, 18, 21, 23]
def RL_lit_2_2 : List (ℕ × ℕ) := [(393228, 3), (473102, 6), (15138830, 6), (14694414, 6), (15153152, 6)]
def bz_lit_2_2 : List ℕ := [14, 14336, 458752, 14680064, 2164738, 4329476, 8658952, 0, 15153166]
def JL_2_2 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_2_2 4399114 15153166 RL_lit_2_2 bz_lit_2_2 8).filter
    fun j => !(skipJ 15153166 10754052 ones_lit_2_2 4399114 RL_lit_2_2 j)
def JL_2_2_g0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 1, [14, 14336, 458752, 2164738, 4329476], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 2, [14, 14336, 458752, 2164738, 4329476], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 3, [14, 14336, 458752, 2164738, 4329476], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 1, [14, 14336, 14680064, 2164738, 4329476], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 2, [14, 14336, 14680064, 2164738, 4329476], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 3, [14, 14336, 14680064, 2164738, 4329476], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 1, [14, 458752, 14680064, 2164738, 4329476], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 2, [14, 458752, 14680064, 2164738, 4329476], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 3, [14, 458752, 14680064, 2164738, 4329476], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 1, [14336, 458752, 14680064, 2164738, 4329476], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 2, [14336, 458752, 14680064, 2164738, 4329476], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 3, [14336, 458752, 14680064, 2164738, 4329476], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0))]
def JL_2_2_g1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 1, [14, 14336, 458752, 14680064, 2164738, 4329476], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 2, [14, 14336, 458752, 14680064, 2164738, 4329476], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 1, [14, 14336, 458752, 2164738, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 2, [14, 14336, 458752, 2164738, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 3, [14, 14336, 458752, 2164738, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 1, [14, 14336, 14680064, 2164738, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 2, [14, 14336, 14680064, 2164738, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 3, [14, 14336, 14680064, 2164738, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 1, [14, 458752, 14680064, 2164738, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 2, [14, 458752, 14680064, 2164738, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 3, [14, 458752, 14680064, 2164738, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 1, [14336, 458752, 14680064, 2164738, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0))]
def JL_2_2_g2 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 2, [14336, 458752, 14680064, 2164738, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 3, [14336, 458752, 14680064, 2164738, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 1, [14, 14336, 458752, 14680064, 2164738, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 2, [14, 14336, 458752, 14680064, 2164738, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 1, [14, 14336, 458752, 4329476, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 2, [14, 14336, 458752, 4329476, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 3, [14, 14336, 458752, 4329476, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 1, [14, 14336, 14680064, 4329476, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 2, [14, 14336, 14680064, 4329476, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 3, [14, 14336, 14680064, 4329476, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 1, [14, 458752, 14680064, 4329476, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0))]
def JL_2_2_g3 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 2, [14, 458752, 14680064, 4329476, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 3, [14, 458752, 14680064, 4329476, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 1, [14336, 458752, 14680064, 4329476, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 2, [14336, 458752, 14680064, 4329476, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 3, [14336, 458752, 14680064, 4329476, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 1, [14, 14336, 458752, 14680064, 4329476, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 2, [14, 14336, 458752, 14680064, 4329476, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0))]
def JL_2_2_g4 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 1, [14, 14336, 458752, 2164738, 4329476, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 2, [14, 14336, 458752, 2164738, 4329476, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 1, [14, 14336, 14680064, 2164738, 4329476, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 2, [14, 14336, 14680064, 2164738, 4329476, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 1, [14, 458752, 14680064, 2164738, 4329476, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 2, [14, 458752, 14680064, 2164738, 4329476, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 1, [14336, 458752, 14680064, 2164738, 4329476, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0))]
def JL_2_2_g5 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 2, [14336, 458752, 14680064, 2164738, 4329476, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 0, [14, 14336, 458752, 14680064, 2164738, 4329476, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0)), (7, 1, [14, 14336, 458752, 14680064, 2164738, 4329476, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_2_2.map fun _ => 0))]
def JL_2_2_lit : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (JL_2_2_g0 ++ (JL_2_2_g1 ++ (JL_2_2_g2 ++ (JL_2_2_g3 ++ (JL_2_2_g4 ++ JL_2_2_g5)))))
set_option maxHeartbeats 0 in
theorem JL_2_2_eq : JL_2_2 = JL_2_2_lit := eq_of_jobsEq (by decide +kernel)
def ones_lit_2_3 : List ℕ := [0, 2, 5, 7, 18, 20, 23]
def RL_lit_2_3 : List (ℕ × ℕ) := [(14057485, 6), (14057888, 6), (13631917, 5), (426413, 4)]
def bz_lit_2_3 : List ℕ := [13, 416, 425984, 13631488, 1081377, 4325508, 8651016, 0, 14057901]
def EJ_2_3 := exN 14057901 9699493 ones_lit_2_3 4358408 RL_lit_2_3 0
  ((jobs0N ones_lit_2_3 4358408 14057901 RL_lit_2_3 bz_lit_2_3 7).filter
    fun j => !(skipJ 14057901 9699493 ones_lit_2_3 4358408 RL_lit_2_3 j))
def ones_lit_3_0 : List ℕ := [0, 2, 5, 7, 18, 20, 23]
def RL_lit_3_0 : List (ℕ × ℕ) := [(31359904, 7), (31359005, 7), (14057901, 7)]
def bz_lit_3_0 : List ℕ := [29, 928, 950272, 30408704, 1081377, 4325508, 8651016, 17302032, 0, 31359933]
def JL_3_0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_3_0 21660440 31359933 RL_lit_3_0 bz_lit_3_0 8).filter
    fun j => !(skipJ 31359933 9699493 ones_lit_3_0 21660440 RL_lit_3_0 j)
def JL_3_0_g0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 1, [950272, 30408704, 1081377, 4325508, 8651016], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_0.map fun _ => 0))]
def JL_3_0_g1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 2, [950272, 30408704, 1081377, 4325508, 8651016], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_0.map fun _ => 0)), (7, 3, [950272, 30408704, 1081377, 4325508, 8651016], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_0.map fun _ => 0))]
def JL_3_0_lit : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (JL_3_0_g0 ++ JL_3_0_g1)
set_option maxHeartbeats 0 in
theorem JL_3_0_eq : JL_3_0 = JL_3_0_lit := eq_of_jobsEq (by decide +kernel)
def mm_lit : ℕ := 33554431
def zers_lit_r : ℕ := 21750618
def ones_lit_r : List ℕ := [0, 2, 5, 7, 10, 11, 12, 18, 20, 21, 23]
def RR_lit_r : List (ℕ × ℕ) := [(393228, 3), (12583296, 3), (6291462, 3), (12582924, 3), (393600, 3), (295200, 3), (405504, 3), (12595200, 3), (337920, 3), (294921, 3), (22708245, 4), (22708896, 4), (27033625, 5), (27034400, 5), (473102, 6), (15138830, 6), (14057485, 6), (14694414, 6), (14057888, 6), (15153152, 6), (13631917, 5), (426413, 4), (31359904, 7), (31359005, 7), (15153166, 8), (14057901, 7), (31359933, 8)]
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
theorem item_e_0_2 : EJ_0_2.all (sJ 6291462 2097156 ones_lit_0_2 4194306 RL_lit_0_2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_3 : EJ_0_3.all (sJ 12582924 8388612 ones_lit_0_3 4194312 RL_lit_0_3) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_4 : EJ_0_4.all (sJ 393600 262272 ones_lit_0_4 131328 RL_lit_0_4) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_5 : EJ_0_5.all (sJ 295200 262176 ones_lit_0_5 33024 RL_lit_0_5) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_6 : EJ_0_6.all (sJ 405504 266240 ones_lit_0_6 139264 RL_lit_0_6) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_7 : EJ_0_7.all (sJ 12595200 8392704 ones_lit_0_7 4202496 RL_lit_0_7) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_8 : EJ_0_8.all (sJ 337920 264192 ones_lit_0_8 73728 RL_lit_0_8) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_9 : EJ_0_9.all (sJ 294921 262145 ones_lit_0_9 32776 RL_lit_0_9) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_10 : EJ_0_10.all (sJ 22708245 1048581 ones_lit_0_10 21659664 RL_lit_0_10) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_11 : EJ_0_11.all (sJ 22708896 1048736 ones_lit_0_11 21660160 RL_lit_0_11) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_0 : EJ_1_0.all (sJ 27033625 9699329 ones_lit_1_0 17334296 RL_lit_1_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_1 : EJ_1_1.all (sJ 27034400 9699360 ones_lit_1_1 17335040 RL_lit_1_1) = true := by decide +kernel

def TR_item_e_1_2 : List ℕ := [7289831662405824,21829565718153408,7365367661700193,7366558276159585,14503743758813378,360770725237515361,21869482117801249,10822425509127360,14540525307901537,14578109614688401,14616444533253217,8114091921524930,353631982349658238,21869494604518178,353707127055908547,25324694841659906,3759614245325040,353557237218527329,21642861592028257,353556849748405443,367985420092592640,7289955367070494,678107382714510433,353593635582700130,349876685728557891,346380913802580816,10823591590013760,21719572024840993,76327123603971,18110679212565601,10822800836703937,367984625189151938,18111466090589520,14578884218299489,7290614337034754,368022976158606481,678183681214245985,346454872099061858,678108564919968961,14578480735340850,349873954045830241,350136952555028304,11086618535313459,678183685333138944,346344474713536610,18035542917103152,86416480368543938,681976167163835920,681789887120885858,7364984438274146,86418832547142242,346530013700760673,21492204925667667,14468132441617921,371573194477741057,350137347880702537,357088632761553410,7437764815866096,371516440268266128,7326629305721952,114290876851345,346344474838312222,10934351805698931,679093249714444800,678106995242150124,14503728354639084,346344474713536705,93630368303248944,7437780921701197,346492444516766352,21868324288588611,349911526587835678,10933577199337299,349911527450425394,14540900251714657,3720843231515136,21528982520977630,346343325035871745,14503719256929794,346351519573484833,7289048777656467,21904702393632865,353633535845213470,357125439546832899,349876318627528801,346494413597161057,681941350753201443,7252275470312754,353707502380360801,7291417647674977,21644190394886977,21717619209884497,357201366065980513,10822435273506915,678181377532455985,7326637460333675,25251004052619409,679393824504072483,681978902614918764,14580453905381483,25401297751197890,93630384352811616,681977081231036945,681865806387833963,21869494443030635,86417340415114947,353668887134060833,93643768485071091,21682028232341105,14616841942946448,14690826863350320,346505844867139874,93630376329150097,353565419399935601,7366533645542451,346493243537800705,8493688514101345,21491422462504227,21869494613830465,21492188871238755,21504729059158861,7254236651770385,86454823523558691,7441702813384813,122860121743715617,678144963072259920,371528964353508962,7289848774094974,679092463867120176,3644911945019627,678334093777623166,7290243213706754,357125552837453086,7298417473666899,346380506072902755,346342950198853971,346494780514889043,357350856495906864,357125439546832945,21493770696474912,86416472255970817,346357002913731181,14429357223570483,353633144214606337,25288956820076785,357165346863098688,226233566576930,21644052206939281,86419199890400451,227811185376881,347484170140296483,14468113135319137,7441287099383953,7290222957246049,360808305808955906,75935956612897,7440895762099298,18036321385199714,346417308089469265,353633547949387585,8114475190044912,10973498058925250,353556054842752610,136952505561268512,357350856495906915,21492188957942785,346344890593453165,23067892447543443,349875902702546017,681752298269196385,8200154298295602,346530012811149410,3869962793856099,14503719171106942,8114075658298654,22541868097026146,23067872161459011,122860097325886274,86418041901004897,678183706526496865,226233396246642,94755969723119810,86418041901004801,7291372504476769,14503727239889185,22627945962924867,7290606310696222,7291372591134818,679097942158620673,240291794663538]
set_option maxHeartbeats 0 in
theorem item_e_1_2_chk : chkJobsTN 473102 268292 ones_lit_1_2 204810 RL_lit_1_2 false EJ_1_2 (decR (unp9 TR_item_e_1_2)) = true := by decide +kernel
theorem item_e_1_2 : EJ_1_2.all (sJ 473102 268292 ones_lit_1_2 204810 RL_lit_1_2) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_2_chk

def TR_item_e_1_3 : List ℕ := [7301719427558208,124062417367723297,353707119154750705,349913487393729598,357162994583488848,3645303154463281,349949486053652113,8640090248394289,353707918180181090,354698065861982211,14578888465926433,683604449724902210,7327424293237266,21754797245872369,350006240030446226,353745078597997225,18072443920122051,23313643590629425,160507615894152291,7441686546391294,678182527249086097,367984621042808946,8885850122092128,136914908812890723,349912704634629217,360771116615967888,678257292806996065,136914533782594674,3833173135862593,526728683747388190,360958587106795774,25475247735745346,11047456144408417,349912309093913187,350062598716061473,10858815695904576,7291796669895457,346494022220473441,7291397050578435,116848533724406930,10858424298358558,7326641535879456,360783265413487299,14503723163039330,7291005756613633,8431067972796097,353744695478997651,353557612204158049,116848533808458814,117074083900101409,25286216049534049,14579667017681090,353632773431494754,14579675214769346,353745474159504265,21755203770157153,25326536144044272,7437772924453105,10858424298218690,7290226947414672,10896783591716353,77118037502784,21492576089229409,14578480693748929,7291378705139810,353633152495749217,7327008368220769,18111458062038768,7403339652719713,7289848011433057,14691597433906514,18260964716267617,14616452686980289,10971924347593825,7289839774545505,21642877983532275,25474868701420225,367985799327163537,10822800665945184,10897961720316050,7327424463095905,158555833808058051,10971920029390672,7290223040848994,14616048949664450,353632881039708962,9016199765526530,151871490312529,14579673088750846,349911930157517091,21794520658102466,18186990029174014,172985753255238242,173040367258266915,14504897298843843,10858548385543921,18262134902154434,353707918135057250,346511202078984432,14578097639786736,10971924220205617,678106995327959137,353632766908743765,353669933828067986,136915312523876160,357275715783109441,136916233536533278,23067876310424067,10971925555230961,7402558612617313,14580584100670272,7289831535888578,7214686873012225,160357921620609217,349911526587983134,14578101546338450,7252646420662369,8884284606498962,75951798243890,14428986102466657,7346581476074689,14578089315748034,346343106666627314,113516273240208,18036321468392642,21492983860517424,347546790678509681,14503731528646802,7289061092739266,346456441605699170,76722664739472,14541312014411038,3758819341423297,14578101503871074,10971153735469250,353558370587466480,21491418430315009,14579263452879361,357163785411826274,18149413578356977,151867454137630,678106999319906498,368096959087028757,353557620275153090,14430160324085953,7365771272079458,21491414268503234,14520336210994385,353481684742324465,349988236684010594,14466937623787152,353670329327192209,7364988513386593,14578863918916705,114298945648225,7327412148897890,25250616705922561,7327416226194577,7364972375811216,678258240504809568,678269197078080018,7214704620827138,679310852178548545,678333970541723714,21881977958312469,172984124289920062,14578864003869507,14517792517330753,9015830058645600,158555426133814082,14579043046097008,158556208878332738,7215487803270257,7454186210674750,116848527350787265,21881977977940801,87823625169982,8433416290380862,244204208759906]
set_option maxHeartbeats 0 in
theorem item_e_1_3_chk : chkJobsTN 15138830 10747908 ones_lit_1_3 4390922 RL_lit_1_3 false EJ_1_3 (decR (unp9 TR_item_e_1_3)) = true := by decide +kernel
theorem item_e_1_3 : EJ_1_3.all (sJ 15138830 10747908 ones_lit_1_3 4390922 RL_lit_1_3) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_3_chk

def TR_item_e_1_4 : List ℕ := [7300936668883776,364453987854698689,7401774180496995,189443864217842,14466945947397411,678108185687610050,136952888829373751,360771623673873711,353709096306587330,18222621858054337,21794724926401778,14595497285934912,21868299827389537,21717623116887651,21868320297102433,683592582471459939,371743024400411735,25249438747616547,375200494267180177,7289831664175296,21830348475933936,7214686872118369,21867924755948641,367984621238363233,25324571011378465,10897945457117185,346344882398134465,7364976240338259,360884229363754320,360771507993987169,678146916103990371,14503728531586484,349913479452328034,7289831535893424,10820864240732353,364341291172720368,109785318893135088,14619188218600034,14579663113331955,109784937109192946,346344120195434640,14691705042594818,683603683273700163,7328199067158818,14542475042175312,7402153327469737,357089802738665665,3608921312308465,454514593162818814,7289831620832542,346420043538803760,346381290593040528,7289835739706930,349911929944286304,350061811965886610,10860377200335408,367984638860555038,679778158831856737,136914138283484466,21548547601979907,454740810035733603,357125422338750192,351790534456344673,136913759347090320,3758032423627875,346342933658741954,10973106553964642,7326621151994977,375198522137570403,360882663848607892,353605352487929953,14503723502777858,7291796668130305,364528468202052385,18260964630899857,375209621938087011,136916494795519682,357090198279377007,14505292924471536,679249797069874418,346532744439329204,371553226118230848,357174898814730531,18262159533200018,14579663113792515,151343895083019554,14579662911796047,21793566843694418,368096671239073058,109785092199879410,368060556872005968,151353434518014147,21644216807212911,21906655170536643,346531962716633233,7366550036599440,14580460055222978,350025817128496322,678333232629453552,350026779095748020,160282362728747714,360845878309374001,25474461144247586,151344265862592243,346530396037644598,21867933121565234,7289848056554835,7441859470696414,364304240413977408,7289831578784304,7327787319834625,371779447270917987,346269757968479041,25286599315399826,7454186125180707,360771312475722483,160282181651157552,14541316135359266,14466171345108720,7366558020917859,25476434387753712,21719592368455920,7291417434914691,21884513362375489,21794347649327905,368136076590872450,357390797612442963,346455652580407297,227008168013089,367986202893306147,346381280861880048,21867150408897266,160282206113670387,375197750580073155,369052278234236976,109634621814862657,151341530374324465,349887276980914287,188661020608849,14504510209573009,7214678763959956,18260964757412355,368060548702390464,14579255381870787,14693162864565027,353743908698751169,7479666776323824,7328969511183361,7401765813986401,18035938242339939,7289056931383537,368134910564115600,3908317925975139,678333970754086081,151342321326982578,678258850169290863,75953853906356,109784919190774750,7289847946146626,14671995788585950,7440130391095392,22785280382333761,14668082103167809,77674185171934,151342428936554691,244204208759919]
set_option maxHeartbeats 0 in
theorem item_e_1_4_chk : chkJobsTN 14057485 9699333 ones_lit_1_4 4358152 RL_lit_1_4 false EJ_1_4 (decR (unp9 TR_item_e_1_4)) = true := by decide +kernel
theorem item_e_1_4 : EJ_1_4.all (sJ 14057485 9699333 ones_lit_1_4 4358152 RL_lit_1_4) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_4_chk

def TR_item_e_1_5 : List ℕ := [14579663196515616,346530029248235859,14580046294281314,7290626609645761,21642649340516161,18112252883217649,346493394125595890,353632765278196417,346494805148132547,86418426901837827,353708685390500353,86454423948460368,21794341701758785,14578961508937536,86417340416870594,264201181263361,678258068427382846,263426577186923,25436506305148513,346351519541606497,353633535932373556,353648599389094225,14616059184741940,349911546846511298,346533528819677232,21718401922115710,349986663014695202,371555945204184624,115460893785600,158556379893677617,371532878140271446,14616452644950576,158929576316651618,158593382740408657,158595354921379009,14579663087886145,8865695974883571,371516808428992802,158929683205137505,21792404978717520,530259512269105248,18147852349346355,350137753379518512,347922514331348162,3644627370108051,21718413942142562,678295648235538625,21869078808674402,14578097554852081,7326622932102337,353708680677958942,7366925109381219,7289831537197153,18110675220645889,7290634593061057,14504126857464001,353706336185080418,7364193566602754,10897961805693169,14693154709957920,263015028550992,21868328450368609,21717639634894896,14654032873122673,264205513387203,25474864623852766,346379723275253904,25288564320723892,346379731428980784,21754412688762147,7440120991236193,7365763117458531,93640637453022913,368098911903762637,375198516816749809,360883442528654209,18035913792770880,353556462529967906,77505253097665,7326633381719234,357314857792658209,353716601472110689,25324958330394432,14691197815455888,349913895248176323,7291393228514448,7289839860802705,7328586241778785,94680923741955217,7291984118916290,7290634594383601,353557245329358435,10823298974028434,346493223068092564,11008722117436417,678146133132974595,353744691316782165,21755294264922672,86419203712560963,7478105101396801,7306440440813376,86417340415976545,21868002046586689,364490027329711395,8114075487562803,7289827584666915,21868002046955617,8114076419627523,350212106343491710,160357351031815922,86416888351274593,526877407515193153,364304477305515843,349950289240433762,75952222486417,21905868166456417,158555829646716001,159681027745534582,86417340457582224,353556067200745057,7289460540417313,346502705684447378,367986186543831555,21492204923004001,7329356683623949,21501598017374401,115073634641005,349966335517664496,678294483069155521,353557225072863467,679092463867115617,349914258948078827,7289831535893328,86433859865949985,10971916150957165,349913874779389513,7326625187266753,350116779934545555,11084029937128033,349913874704707441,368022193360118882,353556829447225488,14663499350556771,7437764605294416,7290218837910864,364527954473900544,86417654545935456,347253256548555265,7289831450060019,25476034810894851,7289823381737616,360770733433281121,76722579814274,367984225741897827,350176099485602690,353706356614054082,7441686713420065,357200575282335747,678182156214723075,21757564148051051,21868002090270915,10823200284598080,364605064312808738,353558394923452706,21492971841364993,7327795372729453,23443620348395764,14503731572892769,11047851701881394,3908318010485905,21718397803669630,8114076516464737,22541876250753123,23293314629379358,7289823381285699,7298417411270782,678266767268435230,77476886258807,94755969723119715,7298417411269634,7290002509342846,8865531036324674,21642494430228289,7365759041498209,29950]
set_option maxHeartbeats 0 in
theorem item_e_1_5_chk : chkJobsTN 14694414 10491908 ones_lit_1_5 4202506 RL_lit_1_5 false EJ_1_5 (decR (unp9 TR_item_e_1_5)) = true := by decide +kernel
theorem item_e_1_5 : EJ_1_5.all (sJ 14694414 10491908 ones_lit_1_5 4202506 RL_lit_1_5) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_5_chk

def TR_item_e_1_6 : List ℕ := [14589977206532928,364453205096899681,7326621194024547,114290876851346,7253041919782179,678107402928935617,136952880675647255,360845985663894831,353709096306587329,11008717914488930,21719580178590866,7306456748285760,21869082585188545,21718414113338979,21869103140711617,683593365230143683,371742241642631255,25250213352564003,375275639015000305,7290622490748000,21755195488576656,14428582577022146,21868699360011362,368059774139910338,25325362007829793,18111058574091266,346420027146829921,7290614250326355,360809092769670480,360770725236188257,678146924257717443,7290623653264820,58160535027646561,7290251409019632,360770725322016865,108658151584284673,350030546117729854,151380668304963122,11160181546804335,7289835781732129,151347938904258241,7328594353052175,25335692440141968,527757986774071585,10972331949073150,18223508189707777,10858827823660897,346380122764551361,346381293080065681,3758423934984000,7289889203101246,7819734054085826,172985170432753345,357200970484156630,75927592323314,346268192476156656,3795205264883762,678722218445707826,14654811979589394,14584497908244291,14540575543202498,7290671961425091,364313527509298320,14616831664535234,530259512269096032,15043805655842354,7289448396083955,7326621152004243,7366158616568929,7440907780334689,14589871207962435,346457216211116930,678108943982910145,375274827589995941,7289823381276768,10972331949008210,368022597181185598,14505297087144962,10972340115286849,375284766688128097,7327016523712800,7328186753393760,22785281485387777,151341913770246435,22247529710630607,364415361354570243,367990140890829361,58160535027646753,21869478125872225,109785035123813667,7442086078817376,678333995171030304,678145754153633204,136916471456153684,7445640848974952,527757986774071393,21644216806810174,21906655170536547,346531962716633233,7291397050126992,7291419517564609,350025026216979553,678332449871663856,350030692884687284,160282362728747713,360770725406942257,43133476879789345,25286599231810856,349875919011946462,14692759211284995,14655990109547811,23311295314606274,59137417853337795,14580058397004528,357094258410277058,21873432492371138,347936604100738659,25324583366689106,190626240877104,21829961258903326,14616048949217545,43133501188076352,25436505416002664,10898344903044195,11008713795628033,346379743829468498,25551587163216626,151342313090121314,378956553461166934,357389227894816611,353746664688992353,678107390954503920,368136076547969108,7441678562347296,25436913146588306,364302927833785918,368136468098514482,23311293684083809,350176090571905586,11058190355662944,354622921012649950,109784911123192321,357125553261969506,353482076079203427,375198516817187330,21716840272421521,115073635078896,25474860591916129,21717635260317793,7291804736922771,25250210213050369,25514014788426289,18261747643908290,10822409371984994,346457216209766690,14428582705313377,21792771855300097,375273665642308947,678337949303940288,7290607344040711,7214678730961730,23311294720063587,7215585393180865,21734223848121310,678257416893450433,8357488783009559,678198740723288353,678198724416729524,160282305652664082,109784919277338819,678257284835275585,791]
set_option maxHeartbeats 0 in
theorem item_e_1_6_chk : chkJobsTN 14057888 9699488 ones_lit_1_6 4358400 RL_lit_1_6 false EJ_1_6 (decR (unp9 TR_item_e_1_6)) = true := by decide +kernel
theorem item_e_1_6 : EJ_1_6.all (sJ 14057888 9699488 ones_lit_1_6 4358400 RL_lit_1_6) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_6_chk

def TR_item_e_1_7 : List ℕ := [7301719427558208,364453987854698689,7401774180496995,189443864217842,14466945947397411,678108185687610050,136952888829374711,360771631827600688,353709096306587330,18222621858054337,21794724926401778,14595497285934912,21868299827389537,21717623116887651,21868320297102433,683592582471459939,371743024400411735,25249438747616547,375200494267180177,7289831664175296,21830348475933936,7214686872118369,21867924755948641,367984621238363233,25324571011378465,10897945457117185,346344882398134465,7364976240338259,360884229363754320,360771507993987169,678146916103990371,14503728617405973,94680923741945954,7366178914620144,360846660896400481,116322915860103170,350034508829049982,158594572163602994,18374077336642768,14579667230907170,158565748483054274,7403739186673168,25336483351658736,527833914365491490,10973114622859486,11009620638531073,18072723612614498,346455267512371297,346456445981612689,3759206697197376,7365857902019710,8200154339877985,172984387675848386,357200970483271798,75927591429266,346268192476156656,3795205264883762,679097942184761906,7440125277350130,7299371159543619,7401865269809857,7289930396943459,364314359189449968,7327791126010561,530259512269096032,8205633605058098,14578488847913715,7401765898921203,7290231195912386,7440125022545089,7301662351404867,346382079616148353,678108944067835586,375198900169320971,14503719171990624,10973114621863250,368022597180310654,7291409451033601,10973122789026625,375210404698107073,14616057061352736,7403339569996992,22861209076807682,158555809560084771,22627949996432080,364415369593231875,368069248349950513,94680923741946146,21869486365427906,117074083900124451,14655981954484416,678334003325651232,678145754154518037,136916471541973077,14663499351017677,527833914365491394,21644216891791486,21906655170536643,346531962802452625,7366550036599440,14580460055222978,350025817128496322,678333232629453552,350034606673645077,160357507561493186,360845878309374001,86416851618819362,25286599146876205,349875136254156862,7478863421446659,7442094234774819,23312078073280609,95206937571164259,7290235101565680,357098172199216225,21877395203681377,347937386858528355,25324575212962130,115481493066288,21754816510253854,7327008411559081,86416876012050240,25436513569729741,18112248846609603,18222609670401025,346454888577288530,25551587078281970,158556208879959649,378955770703386454,357390010737550179,353746664689877185,678107390954503920,368135293875104853,14655574353061152,25436913061653650,364302927833786494,368136468098514482,23312076440988770,350175307814115890,11058981266294976,354698065760460862,117073951659956738,357125553686642881,353482858921043139,375273669719609857,21716840273306257,190218382889712,25475651418498242,21793554613076162,7366949569677555,25249435699230722,25514014702606897,11047077249122401,18035522318214241,346382079615673633,7215469588339298,21717627106604545,375198520893613395,678341912015259744,14578865208835308,7215461404710721,23312077563672771,7214810874052705,21809376750553150,678182272230564961,15647311993523447,678273893624816929,678273869163655701,160357458639146226,117073968053649507,678182140003424065,1271]
set_option maxHeartbeats 0 in
theorem item_e_1_7_chk : chkJobsTN 15153152 10754048 ones_lit_1_7 4399104 RL_lit_1_7 false EJ_1_7 (decR (unp9 TR_item_e_1_7)) = true := by decide +kernel
theorem item_e_1_7 : EJ_1_7.all (sJ 15153152 10754048 ones_lit_1_7 4399104 RL_lit_1_7) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_7_chk

set_option maxHeartbeats 0 in
theorem item_e_1_8 : EJ_1_8.all (sJ 13631917 9437349 ones_lit_1_8 4194568 RL_lit_1_8) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_9 : EJ_1_9.all (sJ 426413 262309 ones_lit_1_9 164104 RL_lit_1_9) = true := by decide +kernel

def tc_e_2_0_0 : List ℕ := [3618860333626176,364565547191478046,59137762818120241,678118116713421363,681902196512450981,681901413754651415,108658139564290663,108657743938647889,21648144997873250,350212113662957379,349912368205775184,681825936527917296,59513502949117351,18222724328182320,357164568351037297,109784915453975138,190605769484542,15571388609964286,681752709953445745,378806259911953175,3644587535378686,681794713700869918,151379114850994962,346883012681545743,59137750756505424,369052282269061683,18072727865745216,59513478452305728,109785302627696834,109785310781437683,678726132108577011,678145741798303511,14580824846903058,172989667086202370,172983629675165192,371705910586080776,109784915126350704,678147307480721662,7476969673664279,678107111090803346,681790274549868311,15571388525396759,59137355302516659,364564810846421089,346348559473330419,172989667086663216,109784911293485864,364568274739669246,21679276351256212,7439354709042097,151341546767602225,349913100104248143,77493234419954,346342542363565630,7821299656373808,357202190142263858,136951694356294464,8357488912203272,371532918921458569,357164568854378498,350137091715703774,364566710333458992,14616073408767742,357127380311689873,109784915496428784,350105796863928574,371522050033310257,361314721559070960,15571390605442610,357276560286012002,172995121886183665,43171053201815048,360809080325881353,349885858232867617,353669147646769200,368589668507993662,10972323709904112,679765634464831296,58310775777837140,160131900308136190,58160593208090590,109784976773881822,167705688547294,679775810987538434,679775811595352837,678712042636463538,678713608668692564,14578099268107700,151347832912944962,678119665891636047,136914515158875767,172995105585539926,136925642956234582,59513198838354550,18073490324106048,14616073373395825,678145750521334417,355140324605050277,18111470167872048,378844204858329745,14580042089559889,678145354577238673,678722222778690647,14618421682440978,124438203700936945,136953288361106066,136920147331820360,136913797353116168,18036321993902696,679249797075348337,350026974997955346,354612745201900225,616018362688752,59137750756938435,371781380142549602,136913759347534899,228190291181576,678146149652746802,14584497933258836,350030652158965584,3608925346309918,136951706792434371,678722218319637704,3684078078356087,59137351097826819,25248655650083331,21798393721321008,346530008613694272,350061824088760176,59137351188654960,346267789121186782,14579667062346243,15043806348982274,371554383892866242,360808298990259027,25287382471292977,59137417853337844,357180402581328482,678144583839905714,360770745579356946,160507640965778064,59137355302516417,59137351226970721,136971296121484801,349887317762856776,188661147582288,346883012157054526,357276107176058739,357202536209980990,59137355301184752,136914142572698163,15043809772518920,346883012681545730,25362275539608817,350139696367814206,357126263571170498,7254211979593970,357164177485215890,136914921084625969,57578162554870472,123235944981926710,681826668539493936,678722218362530228,371553598380424613,43133105714453043,681976225598884047,43171852182121063,349987058599205391,350101341041467200,353637510319987536,349875529505819280,354614311955188272,353632871527488052,14616081618130801,357164617767916130,15035196609607729,349911657472587362,364416420849338931,350137091715702526,346458391626631728,679238059992680596,347550705830837669,349962462497788465,378816463877465282,349876697777607507,58160864760864576,108658135318413506,18373699338029617,57561272661961776,353633144211957041,14654914152878691,350100175081466929,43133109881591664,346418209457174031,18111515645965872,43133105714448578,681976558474665807,189072826722919,681826293341517411,10896894004129543,679238061947970482,349911919589309202,681826672490273331,349914294654715975,354612745203208802,108657744109397232,14591453061468816,349915050195794257,360770337935940147,3946004831614657,108657806660804158,159305367110032126,123236002058215390,108657805556589118,58310824693156034,87040879045442,59513254810297441,108657748058611966,109784977877967646,160131900308071390,58160650453918270,109634802704393182,678256510049853406,678712043151343703,160507796972176146,108657879110131678,59513140488315454,109785035123860030,160282198044188638,679765634537333952,678258077453237015,14579712498421349,679775816504929246,15571385087737266,151353312211410910,678273779472629967,172983349855735410,151347938917570390,108657863736754383,678181473080453374,14429497320624199,160507797226979522,57572683269562176,151353434518014152,679765634537333775,678712044356352791,1669606742735623,108808152298299358,108657862802677726,59513140488315454,109785035123860030,136931146702462942,108808038760790223,43150370975753182,136925626648752968,678268406172800847,679775811593584050,678712043745885618,678712043167267589,679775811595353524,57563349014349908,43150476986643272,678193261425155919,14579647277416519,15035195502111554,109785034953916610,58310899011101470,109784927515272958,57567187638035422,151353434523359048,109634621725504335,167575228031230,678181530156540478,59137359865953047,151341587828777950,151347832912926550,59513084791437519,136915361764615966,172983227230402769,8357488790150998,43139412367646494,136925626648752968,136925642943682383,151347832912926543,15035195506553679,678262820876135232,58160593377774343,7833823736898526,678187765806835966,616015365618450,43133934843207646,678268406172920648,172984059484777556,15035196766206152,679238055703178206,151343153514096402,59513084779935855,108808210478409502,59513140488380158,58160650453984222,109784978302575166,57567203947323358,59513197564330184,679249797245116225,679249798360677143,160282247302546868,160282305652728382,58160485599355678,160507681716051934,14429538089378782,678712043153111234,1292318095916468,678181530411429118,679248232248787026,679249798957875287,678712043151343698,59513140488241938,109785035123860030,160282198044188638,57572789255479104,679249797768788264,108657741109674068,43134718025605918,678712042571194184,679775810999041458,679389912163401812,678258076842769157,151347832905813620,679248233001695446,679778160038592599,109634687447944818,172989667055840065,678712042486259528,58160650453863860,14429481183159070,109634687448064990,679249797752862914,108657757417126661,160507683074941726,123236002058150686,136927192159908674,678722218325139279,151347849213267380,678722218579795791,679774246079774117,678726132803059799,109784976943547828,109784977877846211,43133152085417950,136920188106666831]
def tc_e_2_0_1 : List ℕ := [162079630073679,58310882873451262,151347979674788830,151354983739566927,14429373579878223,1143594115872962,57578268559988546,136925642956234568,678198765190717270,15043806943525639,678713609261463746,678713608666922407,58310760672738053,172985623641531358,136925626642559816,136925642949875528,172989520294966102,151353434523359048,136925626648752975,678193245117536079,678726133992144306,57572789250099287,172995121899187016,679238055884565334,678712044353698565,679248232843328948,160507797226998551,136925626636348225,43139542832437064,151353434529690440,678713608001811286,109784978302529972,108657756296323870,59513140658313982,160282305482925022,136931146715722560,43139542838768456,678713607989305167,59513099898305972,59137474929566686,160132016157171262,43134718025606110,14584391903554376,678726132278446082,678258077014407943,43134652051570100,151347832921027400,679402434850532175,678712043927256500,679249797752863495,7821300989640116,59513140658250526,58310775094996222,160282247302563842,109634745628238398,109785092454753022,160282247302749982,109634802959131390,57562508246393086,679248231650896712,1671955032029975,353669175616085566,136952095087540274,58160473412419688,108658155874374193,18036322590214753,18072377756025075,59513474381487987,371553609457410622,349913149434374398,57560897294130003,350101349360639816,43133480961223539,349987058641681928,136952501654856670,15035195319280335,679249801147184787,136951722847716101,679249801361300175,152250767328005,371555574295044862,109635025278332158,5042]
def TR_item_e_2_0 : List ℕ := [tc_e_2_0_0,tc_e_2_0_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_0_chk : chkJobsTN 31359904 9699488 ones_lit_2_0 21660416 RL_lit_2_0 false EJ_2_0 (decR (unp9 TR_item_e_2_0)) = true := by decide +kernel
theorem item_e_2_0 : EJ_2_0.all (sJ 31359904 9699488 ones_lit_2_0 21660416 RL_lit_2_0) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_0_chk

def tc_e_2_1_0 : List ℕ := [3618860333626176,364565547191431966,23068283868928561,454487347228432947,23444007692917297,122860508961692208,349989416129124915,173024316562332720,378731116143111171,349951634390416944,357090385389967920,173024316519423262,364313503087907331,18148255833779810,679249797114115825,678108189721568567,353643095666765111,173021193894917374,682052102785553091,678144168273623351,136952111716172082,109785302627272899,349876448834300736,368148979779747987,3844294606969392,188257581888766,14671999907788030,369052282184126978,369052282269061778,172985753253464258,136914142360822371,14579675171831907,23443622299694736,23443600178631312,350138934056171856,679249797110703070,172983637619205431,360772674168010851,172983218906810929,173021585192842851,368070887245561347,7454186168518804,371706234970065409,349874754638119106,23443622299699536,679249797070777395,378920167266797879,353706719497404049,353558386980297652,109784911293070896,364339717618002718,454476241981007042,10858807522944193,349913092107810962,136914134249991454,25251138331656291,151398672855939410,678108189696813903,109785314732230946,681751120266814750,122860509217810850,681826668539493936,353669159225780660,23443719889163185,18073490319682368,14616073368972145,371555179028531857,349950673670591330,346456046362300702,357090385403409216,3647264380605073,678145758103549633,23067876182115764,371818581208717872,10972323709904112,160282361199925152,1671954588776691,679775812188125281,151381623902581170,16099746100540239,681955978158047424,15569820774514100,21865737261690048,160132016157060382,368136451662759938,124062537207981022,7231311996051264,109634647613775646,109785092454883582,679249797111652126,357127788317442359,350136978498118896,364454570719208642,355136410391433120,18111470167872048,378844204853906065,14580042089559889,678145354577238673,678346499039636567,14618421682440498,124438162932302065,136953288361106066,136916233538448195,136913756584481283,18036321569229411,679249797070924657,350026974997954866,18073608334465729,360920249808984625,353633686265387568,3872722999866142,240290337111651,350024260063012176,160282185899245296,371517215271308018,136951710843161137,360920615328811299,14668086034349618,124438162932302019,346492831903727953,346494935179994259,349876685461635216,678108569097226801,681750753052115250,681751136278621271,151344025115314482,346530004615429649,151871490745584,14579672664077086,371781383650997905,3721242848783614,18338062322397982,353633686224841536,378918575016233808,23067876226793713,357126987728245392,360787350433362718,353558541474667201,346344645684386640,454715731340066353,350139696196248862,678258572943025346,357176317564109106,357277680801511152,136914142317894193,678145762138379043,23068267563663666,23067898135511234,357176464329005712,18075080083512195,364414854312776546,360770354200037570,357201353879792449,23067884464146528,158929755739329266,347546791883520051,151380276927386448,682842826381662831,18075080081720930,136915317685246562,349987584553532931,349913495672778386,18072491483533873,21865556312805939,14595326081782370,21503163574964784,353633266687763055,353632769144060881,3720847479597888,353632773427635166,350137347895323505,21530939586225118,349911938113071951,11159015817452830,679386002330589938,21491793373447778,358253767650562673,346531187075268436,18298138917353520,458121255591015938,378807026066809443,349912326846560304,19199882896460016,7327004545705155,351001141700940339,349911534588521329,14580046296050545,122860610842125506,357176317564113506,10934368027670449,454703241611727745,460002133209724513,349912480573911838,357164951565095760,350140487277680926,349998408585372912,349987176658368098,678370010112322417,18075055624088162,10972323709908578,454715730445165215,158929602602342686,122860278319161310,21865572577046355,136925626630892830,158929584343842927,7290004714124542,151344025128741759,136914521436287823,109785328763226934,160282305482989534,369580639782979586,679775810305600371,455755229325639767,109785327152122707,14579827754869726,678182140074205150,16099746187034690,14580453642347714,160282776972063554,678268406210929438,162201976613972,15720108572371777,682857739547995102,136913748111341874,1143593099317167,15720108572371777,679778158577928384,108432486994085975,109784927515143454,21492188870484958,681956002576981846,151341703255305506,151353287762438998,173023551312030550,679249798360681251,109634802959059028,679235707526280002,151381622373296564,681950482514389846,109634745458314676,371790505078955998,151353434561377534,678123595994231631,109784935750267314,151344065939873758,227768080545903,678269955375581378,109634621712058658,124062537038111710,14579785457298718,681938710471058398,109785035124256034,679248231554444254,367910430432373847,678350408452874206,109784937109202231,151381860465457203,23443605842245839,15720108598031134,679778158578068446,136914637356878114,160282597662406870,151381566656291614,109785331221211983,152662062276574,21492988103828254,109785328168679619,23443604231141472,678346494666550081,160282181836488116,678346498911367966,172984173382159796,21542293713696867,682840341126789315,151343112320787762,23443605826320495,108432486739309342,151344065929190686,23444015992795983,21493144553464798,173032523373800259,109784927600916579,109785035123815678,369578295671530462,109634802704393182,21508789648803842,136925642956234563,21865572576461014,136925642950013811,1671955796441105,136916233555258177,151358938301620047,23068292253723471,109785327152122656,14579827754869726,151343894655868894,678350408625220431,1142029194837428,368061518583769983,679248235885273342,679775812189894962,14627812102651490,151381442923361090,160507739726816470,124062594538892254,678193245113084738,678350408643755442,678268406210791511,109785034954388564,21865680185149442,109785327047877406,109635135408515955,109634802959086846,151343226473160670,172995105593502545,15571384674564099,21503310301817664,109785424992418083,23068053481201438,21491521961686270,136915312602608451,136931122254541635,23443719889738755,199742102905630,21865680185158942,151344065885840350,151354983739566927,14429373575454543,1143594115872962,678333972341279522,679774246079774807,21865566140872994,14579672664187678,681950352043993983,21491579038215458,678334011066381123,679248232845097271,160132016157613362,681941130221428702,679775811595353524,109635038671289778,173000584896260929,109784927363161923,109785034953944350,372644493827514622,136925642981875678,678259037546818383,23067882105847895,173023156181082910]
def tc_e_2_1_1 : List ℕ := [679249798360681251,21865557984493652,151344065886725086,682841905193364303,678350408625176642,1669607348780468,23068053481137118,21540738112627678,679249797325535235,109784937533893922,151390861905044254,172995121905380175,14618125640936643,678350408539392002,678258077009983778,681940153191316916,109634745628635764,136925642951810880,109785327133543217,21865696492725214,172985582038625089,21492963574603587,369578295673159875,21865680015401950,160132016157237502,172985582044836723,21508814078290774,8355923354990787,23443622299378462,350138131912270078,353567934568143458,367946677573514014,353605768246153777,18262130784281566,681940547357174592,350101923886901666,368152893779268243,18111470422676018,357251462269037376,350101883120472866,357125830026416928,681828234025595760,21865556313705906,109785302628595490,109635017293905459,350111292520555250,21865556269454163,124438556821215842,3946788693997201]
def TR_item_e_2_1 : List ℕ := [tc_e_2_1_0,tc_e_2_1_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_1_chk : chkJobsTN 31359005 9699333 ones_lit_2_1 21659672 RL_lit_2_1 false EJ_2_1 (decR (unp9 TR_item_e_2_1)) = true := by decide +kernel
theorem item_e_2_1 : EJ_2_1.all (sJ 31359005 9699333 ones_lit_2_1 21659672 RL_lit_2_1) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_1_chk

def tc_e_2_2_g0_0 : List ℕ := [346269371114815968,39981343622566277,353483286825811973,683594518643666307,3796782969039474,678350414653942558,21868044596085047,32537712498720773,36295704380167057,23444195185304064,22934004173844288,353484416116583715,353484061514818565,338970899685988,136913739683153331,353520815810033680,314040625072131,8114067337807921,360959361882302590,29196902502273411,158556379915363104,37286652380461057,360958579164366336,314040639826752,172985753319391155,28947932375463939,353483633821483492,303736520922819,25248676376357950,158555444379342528,378887489501185,124062413503168848,23444195100486430,25252940436731134,375463081094119104,678108748040626057,39676467717126261,367912224297419088,158555444379342724,339717177999841,1217173431269428,29268879531992069,39676472034250757,353483274888511824,78284360040387,530371654597539070,28935049383373921,8114687207258113,367912207696684035,10896014930411689,346270936418095205,304109559899140,683706836613169585,338151792503915,304118007791953,34419841372606899,29197648614261220,266138076746185,683705271011770901,303736520245365,353483633358796030,301541028867076,683705271016194576,32462557552117266,36373621122220037,8866122263723520,353483250596315617,678107023949210307,23444207606937911,360695963633038944,32612845100903428,683779632980539393,263007085363317,263007087133106,92355526951346,338934424633872,23443595905782771,32838283331421696,32537704340178816,116848649402546976,25398953642704901,376148117717429,36110182740885844,416427611263584,263789673283920,544874603322839474,353483665970577409,353483633359236097,346280459611548676,263007043098432,136973611527340466,339717177999856,360697529149046835,22055766665407492,683670845853941763,378729547163746391,683629738664703170,3606968618994930,90007125306142,227603306568478,353483266649850194,21718426340851299,136913747117833920,683633257168776001,683630126068414578,526704393498347634,346305353513297187,14617247672729140,8885852010959717,349911518607106560,10820851969425601,678146907737631625,678107141819016306,10821259525727538,36449297895854784,7327395796746341,10896017056883713,10971141420386305,8640090248380562,367909622855562241,10971145750722048,229739878416869,353744683332913490,153045754380577,18376022041862398,136916233600647169,375124159203508323,112761967260769,678346500780352657,678108198170806578,530521935953541234,14580584099621662,377696944078853,18112632031494672,190992988449673,136971662843197492,14503727510599681,346271319388864517,678196205084500993,8640680206289010,25252940436712222,530562623163563712,678107141753565982,18109912760497266,346269391116088322,173000625718736069,95206839727122646,683595729642415107,21795935669481714,95206830174862944,530597081028844318,353494396104203038,526764702708039168,154248299965538,189427682378260,18410479950322462,349911518607991296,25399324590833955,683668889083773218,378954979619127383,18112632031098338,7366346238984384,36484340875006560,20029989252621315,3682121266151425,534205985392115761,7590412307884133,10971141763253952,382337300824206144,151463637172225,263789461389364,683668106028288049,79103637072983,39676472114291857,353483258581942608,526803848751251043,353483250555405505,353483250554741857,136916233535628385,7454192370942051,10971145411015778,544649152902856897,39751987432891678,375123376229856768,353482067843665922,136971672783213601,353483633358775393,14616436506919393,375124327836646272,39977022230571840,375124167056457216,683668880634101765,378954979619127383,353483658282664418,526805385728776803,360697529148613826,353483657820426242,14578886472597698,346271311236934661,36071468460804099,160508252266173024,353483633359208450,263817918287042,683668880633706001,3832398912947810,353710639315363102,382338083572540419,228173900562434,683819178283468849,25248680534624370,22021740739386048,346271343850510944,360697537301022723,21720760262016866,533941788583282272,11046290158985470,226261846736738,7327395796746769,683854781868956640,25248680534624370,39901881471883968,382338062846295552,346270162025447904,39755884917934277,679323382505422853,678108165216161298,349873963490360850,338188056957314,302181538775472,679385996925724081,21548942887008866,15639484373139665,346268572598997504,86473992682192900,683668522334159041,151864182376034,36482779563836542,36457824488186884,683593727733448706,8114071324872290,36457824488177666,533980534842114050,86416598848988446,7252650468421456,10858448823100897,678190725822435913,86473996756863083,116322505542088705,338151709993445,678119535483577777,86416851408225803,36258123958714561,353484041214578692,32616359270982244,15720109843691522,389185387637642,353819828169631248,14512313209042948,1287626500643328,353484424270440670,39676467712895881,86416859898151345,386132852312321857,678190732021334210,152266944301163,14503816760140849,377688788582401,18113414790178320,163702221788041,86417340415105778,353484828089450689,526803074062262885,683668888786511998,151864182376044,32462571994556542,360696364178674272,678108169296995333,364452044565659154,304884163510466,39755884917934608,40052167380813312,346268604623348740,154248554760745,32462547574948272,32763501428391940,151169993759328,154245167953968,32462547457259568,18035139011664384,18035139008212876,3606994906251650,353484066948397105,151902022537824,346305353473060126,353484416114353156,32537708590878724,683668889168708017,36259314022425707,29156957138995369,32462563758133249,8114076419162256,301402645512193,678190725780415922,14429769028356203,76718566660800,7298417367023760,10896013147470528,346271319389320896,7292180148544516,548445507498749760,28969866137282686,7365000807724226,86416851743539588,7514483360476993,353894190240642146,123612152174797828,21865556269164766,32541980974378270,151871362048608,32537718026090546,12813374022769248,376547352192386,15715418164789680,32462572080347138,544649152687004256,39752003741231230,360696375646659072,353484416117007362,3907544648995874,346268703144241680,187862295195456,3757274082349490,360696375646654708,678144559561528202,414861840875627,39826732860408240,93688300318007904,18451949561533265,32537712583655429,360696787156795633,152254547813381,346304570710842098,375126103486522373,12851725081568260,353482067839663970,346304570372075328,151471787369473,29193734695929362,683668089723506689,14544422621283938]
def tc_e_2_2_g0_1 : List ℕ := [346267792985596416,1287626543990788,14512313160401136,18109920914228928,346267795365955586,678145342517379169,18185065661998187,28932301917767138,39754714918699012,8114691093078528,389136450502658,86474400580436400,527029254628687873,346271311574470800,551863419303748612,346271319389456158,382338433758136324,152254547804165,228593897598002,353744683332913490,116849112849580321,188253250340638,346268695499589406,32466053467902192,29009427722445312,367925930309067552,11121434906632704,3907547355866113,136914121891097374,21491414308749409,683705674408946801,349873963561139426,22858860800784386,346270149370183875,85344954997252,136914130045725840,346270520323187824,3606965648905057,136914121892120350,346270520324091184,302948034674882,526954892638243252,375123545248243966,14540928618369172,679093251796219776,678107382458360930,78310265077826,10897162570151860,3606957495178081,21491789253683998,11121431173042582,10897170723878496,76082257603392,346605149620680240,151212478759108,93687888470727604,10858416144509773,10820851924783106,683592945353884081,349873963561139810,15644965010946050,353744683334226432,21548559580839940,678146907862204529,32537688032684562,136926409386898944,21643273311879376,21794732828425824,534091295363563104,18260206463877315,153237067942179,367912207693587796,32462564051386562,526804603186844160,22921480090681537,8200154339868769,551938197217485312,28931934660683038,21549713331018528,7291372549570769,21831897894617281,14615653831409859,302181538374528,7552047244143027,7326612997548938,346345695777521860,29157099659343361,28945583999041537,341282523709540,7438388617562256,360695971786355713,7303902955831393,32537701875257856,32725552026894337,11121431173019137,683668097874114048,78312810490466,32462567746053265,7326613082981616,75960206779395,346267887686047870,191416896267408,3982679875277904,7328961568899217,32462543624624640,163620735727104,18260210494762132,163620735270914,346268572696295476,152270855267331,534016150700654928,375124285453722910,338962745945332,18335334775532979,18260210494766592,353483242188226562,32462559677284032,18034776421213056,32537704340146345,10820982551832673,353482067840546688,187861955816452,162968438882356,187862251733328,338934423748848,4076882163]
def TR_item_e_2_2_g0 : List ℕ := [tc_e_2_2_g0_0,tc_e_2_2_g0_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_2_g0_chk : chkJobsTN 15153166 10754052 ones_lit_2_2 4399114 RL_lit_2_2 true JL_2_2_g0 (decR (unp9 TR_item_e_2_2_g0)) = true := by decide +kernel
theorem item_e_2_2_g0 : JL_2_2_g0.all (sJ 15153166 10754052 ones_lit_2_2 4399114 RL_lit_2_2) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_2_2_g0_chk

def tc_e_2_2_g1_0 : List ℕ := [346267805599236576,136927192210191557,346270932467712209,3606965648905104,353483633356261150,353744683334682724,21794732828425824,162968435818176,3757255073740850,534242371650611422,136914121892091166,14506458739338544,338934466658306,7292192292873362,526952544364897152,136914154506890014,136913862583609552,263010779154625,36182980289378354,18109912760474112,15644965010946050,3682224715028448,36260472233853264,10820888530265184,353481688690937858,114286799545347,76522813498514,75935786729908,113500006908432,32763542193941278,87823623403296,116849113019449877,162968371642370,136971683210751312,22858859467505872,32462564051386563,678108185604476929,21549366795858530,22858859467505869,533980151995171011,346267959882310942,3607080221348352,3682508486372688,301394747031890,678108185604476976,163620734876258,25248652947634224,534016150488359520,353493597038994718,346268573448344064,353483657819513859,353483258581942659,360695979937833987,76726657336513,678144559503900817,8114675125331051,353482483765146625,76327042203653,3682104958264465,8114067378045364,683594526797853697,116848521576992274,304109559908354,367912240350953905,537510407007320066,136914130045819006,683671228906171696,116848521407122658,28933895630113059,18109917053194752,8865516181476290,14520140734763808,32688001989527136,340499980067712,14542857360506977,375123372236831616,346271335695913345,353481684699866113,32838263048779777,151227068982048,136971672270944308,377305663813648,94681420315951440,346270944656922432,18109908773397507,683706836585032512,29166435742207211,21491797409611781,346271335696798081,124063016667964419,3832781672060736,986264794508350,25248676376357950,18109912760501856,136971670995348288,266182494041201,7292179808354641,678146125275168869,32537688117617771,678198553402581792,94681416025000053,367912215848632325,360697529145074740,76106718203905,7291378746261749,10820888870018016,86473613786522304,346271018717767885,136914146355373059,122860701001580752,162968371642370,136971683210751312,21491789254585648,32462564051386573,32613220084764673,21832684347101284,136913751150469728,683633257182047056,32612849087986194,678116477836417920,32537704340173941,113500304202528,683667830412915216,36445997761571346,86416468222436353,346268995576280557,353519249091674117,75964367273664,116849120918372788,32537700692840450,346271343850511136,25323808720610307,32688002329256640,36201781472647968,21720754443092257,94680816811909728,14506081884730369,346271311236474337,158613757801325571,378096303753409,190210526871888,162968437112880,339717177999893,353484811992582387,36373233817120037,39676468083475968,21870281267113493,227806810794890,678107084742526609,39751608368673899,353484057816221184,683595317709808228,8114067343521899,136916233535629438,678109343515066371,113108926841963,530446803633202224,8114067653208190,346271331703108996,86417340415124261,226241716110625,85426428151538,36295704199680913,23444195185304064,21885891493441344,353484424270310691,353484061514818565,338970899685988,86416469154284979,353520031863158785,303082016025603,8114067519591409,227808589971844,79458074256434,227791687985278,32763143003305298,21548576139153844,678183680959441729,265399736251490,136916233536089425,23068471747019139,36161828062009152,683631695813967360,28947932274659445,683631691782193636,158555427901342002,367911424938480001,227766466787332,36161828165309329,382601049295209984,23444195444075524,158556379850765566,382339249595744737,683632511271609315,375126504881062005,21491821871723523,39751612361468737,39676467957350403,353483674590118420,36145504196914563,7590997849425408,7440210466910016,8114076419162212,28935041229619491,226241557936129,32541980974843537,32688002078401540,413300444664266,378096816925584,8114067343528944,21726208948474368,25324171433607651,23444203254105888,39676467870233854,21867521528660400,12777354937810949,8114067336472035,21718214343945315,678107019707320321,29194517750317163,537660707363136096,32462572080395518,29197677021396576,534168788472341376,32612849087985028,25248676376390500,537510409628862144,29157124120521790,263007043098432,158613757843341745,226261846766689,21720760264231249,678198553357432416,678198553357455477,10820983910796405,367912224000589829,678107023864261733,92355525181557,339717177999888,339717177999891,413296388985939,23444199560282448,376685709410308,244210451448144,25248676137449520,25248680364778080,23444203593835488,25252940436731134,375463081094119104,339717177999840,413300274803764,555733765489951248,112717250003041,7590997890957841,683667726883075753,8114067546145079,21869869422919685,353484061425059424,226314743786500,21907042642428433,360697537301889029,12889672908669316,7346210394355296,353481688690472544,76025180924932,526953327078408724,136972054123029985,112717547725827,678144559652525042,32612849087984757,36146962161308448,3832419000024576,339717177999889,227827447280691,527027689197619728,346267887770982622,14543252430566548,679778164862203776,678107415328072818,79100426337522,10897170723878832,3907535311491937,136914154506003742,10820852267628013,353594393667417696,7328178513404931,21491410360633345,683631691568114497,375123755250745442,39676468038764545,21718426340847123,25398949349555808,14505308892186963,683630126053876608,378954971465400407,346270919985856705,526727904853243685,375124172660372254,7437772924453108,77476801303490,36221360033592094,368172474956858880,14668081914571657,36258906631569890,353744683377182208,18335326891168610,683667706747360128,7289849368608866,414861755941346,7437764645978259,21548955034395934,368321981820300097,379030128599992323,22055766664956148,534241584987489792,7590410694125669,10971141763253952,367909509233765184,151463637172225,40052158838625460,367909480440018432,7627787210713994,7627193349322801,7593545633380128,75939821139456,360695979979407697,39977014260683713,39901869369557093,14692364012570112,25398953386140675,7329744114140403,75939821153381,367909649288536126,376522892061577,375124154870071440,7303903041650932,112717588861920,39977026474484882,136972449661072896,25248680449689699,136972078583339616,160357330729322595,353483633359245314,36145432528662722,23068479599967744,346270921466904673,25248676205159427,18109912760501856,152792522763146,25252940436724660]
def tc_e_2_2_g1_1 : List ℕ := [375124146800426592,263007042921314,263007088017650,14505109550549233,414079168020962,190993114792272,39676471690060805,25323808720190976,39977022292351680,23068475566424353,375124159157515872,76327039549445,21551287044538611,263007087132865,416427357339890,3832398659027280,39676459803623429,36483602665485506,86429081846564352,21491418725351632,18451949547285313,367912232535196036,353484041426440996,21493770438597220,93688675431875043,18448818530374481,36457824502001472,32537708634193922,382338182093423857,116322508597119461,18109920914196965,678144559561528201,116322508597119083,18109920914196965,678108576874521602,86416851403802123,36258123963138241,353484041214578692,32691512172520036,14655558046464002,376531211736672,3685623210501648,382338051548194942,93687896625339413,18451949561533265,93630364183450562,346270928193672017,7252287698281061,346267797077578560,353894190241932289,93687517564167172,18448818530374481,151169929260864,32541980974373908,123612140068545120,227772496770050,8114067419785438,3682129334547650,353485239640336510,678183680960750596,152291660286050,14841088037240837,39676471779409925,353484432421402154,36502735387604450,338151539902466,346270166059862257,18109921254386692,678145342305152906,678143776793049708,18185066086682220,376604239380485,14617219348758768,39676435251559008,163702207088642,154244266426801,32537692322759088,353819828166566784,86474404702006276,377701187733601,14506475048543760,163702221787968,526803820213197845,353482067839666273,683708401831587648,14544422617745004,10896025124390592,123611544719069285,14561259938804737,346270920280492132,14578961573864452,338151804982080,683780415679070449,413300359710827,18410479735210416,7590435028992171,678143776789573514,18185065662036588,414079252955618,8114678990733744,32462576069663232,86474783593290432,93630763460837377,338934590963921,32462576239528177,21492204988488288,346270932299612353,188681404064357,353485239640786946,18451949548594180,346271303122551264,353484448731021317,353482473743723524,10896000663172704,360698311906854914,188644884763586,39826732742719538,382338062846304768,7438388363191298,367912207696720898,346271319389758466,21683173704459268,14692363970969184,226616832000289,7437772925125970,7437764734912514,29047790967137566,32688002248270852,93688312637509683,21548930574209859,346270145485335841,14505268339409141,32726720004512736,375124326222878304,678146907822870794,368098112839412834,7437764734046210,192183346603294,382338050783782174,235599991032053,375123779673449520,8493694797054049,303735585969024,21491821869032496,151479940654177,3757245631838260,151504401835294,530334840688341214,21491821869622558,14505268340293825,530296505940091872,14654432575743262,7289831702205312,21548551677977280,14505268339409105,14655582503244768,375124167226335936,14581636103826676,15414833960670148,371590810711516032,18335336644498323,382338050783777664,353744683334231043,7437772924453059,683594918390854658,379030117227117804,151492470276481,21548551677944980,7291372549570673,29159400282592224,7327395800285284,7437764645992032,28972646218442014,678107806710967300,7405312686106860,122860236022175328,11121439114874881,367912215973822561,21504729112229668,21491418643955921,18451166789495617,32688002077516803,375123502696449267,75951797391362,115065778176149,382338050783782174,18677]
def TR_item_e_2_2_g1 : List ℕ := [tc_e_2_2_g1_0,tc_e_2_2_g1_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_2_g1_chk : chkJobsTN 15153166 10754052 ones_lit_2_2 4399114 RL_lit_2_2 true JL_2_2_g1 (decR (unp9 TR_item_e_2_2_g1)) = true := by decide +kernel
theorem item_e_2_2_g1 : JL_2_2_g1.all (sJ 15153166 10754052 ones_lit_2_2 4399114 RL_lit_2_2) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_2_2_g1_chk

def tc_e_2_2_g2_0 : List ℕ := [25398957673120032,360697537596064034,338151535937475,27166392021740784,32612837154619585,304142171724288,683820760148509105,158929580181178668,678145342349283840,191775831922754,375124546123785264,3832773519025513,14505884069677296,18185045536055808,151667647607810,75953413306416,32838264393578546,188648789142625,683820352802783668,349873963230248172,21865564504811810,21491414394126338,382338075351149398,152662124915957,18034756039489584,14731534576216896,21508642836601824,192207807811990,367912240308928514,14505675981555555,21491418343187040,678108201909719446,191775831922754,25514389691325364,94756565062909536,29043836409554206,14429756925149476,228602391058944,534130869603944689,86474392594808932,153428807909473,30511099578442801,158929576236122212,32763122700789124,11046701923776288,85426493142624,76318885417392,12701444120543669,14560102193577986,375123396784928256,115102341697636,382337398485771550,678106995496952981,386319158095658594,353482887628081249,346304570385410955,76318888476673,338934253879540,151179269999763,14503727492720976,375124285453570560,375162502101074308,537735831853990274,678143776789583998,32537704679886434,353483665971042816,679093251797560324,227395214788706,18038261888640336,266920618623168,386319165015196081,264576294743042,563025154387673425,353484448728930526,541305191027303427,526802254742758274,14731893193329075,353483396791884768,14517792460505284,14731521986428416,25323817043778528,151096611986016,14617219262939573,14615653707588096,14560098285298656,32462547511279104,533943354228867172,10820856170179870,76318888476674,987047551411637,10820860119613585,382337271849853440,7438388363218946,367912224002405378,346269737566725122,36110965284126724,14841087780275808,346267788828622853,683707619159064581,7593545888180754,11046314704909824,353519249131929697,7289835695912640,11046314959709353,10820888530265185,75951796926048,678107402846687285,39676472114291810,678143776789490569,353483270938183778,3757253785572291,32462547619194142,534169570933269508,346305357120827614,14505268339409089,14655582503244480,21877281158552064,678144559566034826,338151539489291,3907547270526193,227772497627185,16098186683695156,14807560584761952,353482479686951424,678143776802844480,353484061849700459,29046580391743588,534169575176048740,367911828543532318,151096545202178,25624375398512688,36297245160331872,375124253603756544,346268604635458368,3682110838199235,32462547790972030,29046576148964356,353483665971043104,683669280462668163,7289440072049954,76025180501092,158612962893917425,14512313156862166,18109920914229120,353484061514809349,367911833006117476,3907543289156452,84527820777598,353518466247633022,346269500936994821,39751592231075424,86417340415101121,84527780069569,375126103486522416,114282808049954,7365759104305298,3682104873334464,10896387966085246,353482075993388640,86416472467874688,526878965092810849,21491805562021150,29194517753856193,534169575176053344,338938199830750,14505268339409137,382338050783777472,21877281158547553,678144559566034826,32462576239528043,32763130514791008,21866159814714240,29047000055639326,152792584994400,21549338345355316,377305833682945,353483250597200208,18112632031061090,151096545635136,375160153533076373,302552196268037,14542857360506977,353481684743656320,32838263034624001,151096609350432,21549338345355316,377305649657857,7629540390273360,29095873495557123,678146907822566282,678107011359393890,263007043799346,367910650332620305,7441662001434626,25248643503575042,8865519142713024,136971271364834305,678107582441422960,263006704051317,112717591511185,94681412078174642,533979384993239042,14580608560801054,367912215848632325,16098186683695109,375124155758350944,338934466658309,23068475780124723,533979384993239042,14580584099620126,21721145441992709,678183680960322144,7438364241315938,375126119792197637,10896029203451906,25248680109983232,151684081980000,158555426123032084,353482883212354870,304101406172163,683668896942477361,378100975159403,25549230776353200,21550924497461952,683667706625261665,75939821134946,11196575921020030,382337292593534784,21718014411755522,151096610216544,353483633358803380,526804603187724482,12701819277803713,78284022506498,123536400015458740,158555426123510785,353521597323903094,417210072689546,14618002106548560,21871434938946528,39676467956073984,22058942541641232,25323804731801184,29122532188646738,29841842781672388,76106782785024,346270921721719870,683630937347484773,346270921721708661,39680732016838659,158555446591841283,94681412288943937,683632107326003326,346270921721708661,86426733509010435,678107166279773197,263007045587255,8865514830484369,36147787685683008,39676471859510784,158555825865326928,32687998253438785,678107166215804809,39676467717126261,136914146649538899,8866118444460867,36161828165302273,360958579122783744,36161828062009225,8866114109996544,36161828062009152,683631695644098048,28947932272005237,683630909021749732,158555427901341813,353483633358803329,986259622311940,346270919959303056,339745503734885,76106782320051,346270921721719870,526954138161933413,36161828165302273,526692676719182113,376685708979262,7290418901483856,158555817416107489,39751612361643841,39676467957350403,353483674594542096,264600755924355,94681436753065297,25553519428065406,678198553403457504,39901893706027125,8865519227666304,133488741224836,10897366709698705,678144559648101360,39826744877823093,39676471774576128,173041541521441104,346270944658710339,28894749671849477,534168005626036708,3982700511802756,530446807754746942,346271327544840580,367909647252129795,173041533072654341,353483633358803331,378893674294276,29213336468128080,414861925810660,240296662499664,8865515069385790,12853298749980677,353613208306595424,3682118716586497,360697529148615742,537661070122106885,346271018717206654,342094116847493,158556379851215284,346280459545624513,376543273577573,678146908036497748,10820858166116469,39901873403101056,537660707363126784,12702202033628161,76025180906497,11046314704905360,3682119141260160,360697529148615742,353483633359236100,353483396791877476,7628757545779681,172985753319367683,353483633821483491,36110219300872899,3907563747835392,39676471690060805,25323808635256800,29841848295400032,39751600130016768,23444203678760448,388402614673920,346270161941397840,158615307008557061]
def tc_e_2_2_g2_1 : List ℕ := [266920873427329,353483633358803377,346277271506070532,683670446149681157,25248680109970667,346270921721713248,173041557534766083,376685709410307,346306918942605648,266920832046988,346271303125205425,376139583120387,14582386245824017,367912643921068037,14580837037721381,353483270686467075,679092462754168611,94681416364739819,25252940436822142,679400869365776064,226257919397493,226257854801041,7592122553214002,7251468335834115,10896012983123810,136971303978378337,112717547292771,7327395925079186,76351501181953,367909649288536126,376522892061577,226257899028624,12701036050228369,7346194256784485,10820884539221090,7364982398105280,39826728570369121,160357326441873697,678196211370303550,22057376601388338,3606964502330976,367985012322641377,530371654599287904,346270937774387998,190238850842405,360697146344580148,22055766664956148,346680294451693056,25398953557797893,353483649959952674,86426733574052643,346270932471251149,188673250328357,683668489505154334,23067872149911650,39676467784413982,21548955330773331,377305833682945,375124146801279312,25248676119798626,7289833061159616,678108169296129029,14579018649520242,18109912760497249,377305649478528,263007085363539,678107786339439602,18109912760497266,188644883051689,21720760262009904,226262271407712,683707619158622353,14543639860838706,10896000663209856,10896012983577601,152792522763146,25252940436724660,375124146800426592,263007042921314,353483633358775442,23067898136211650,263051462882498,346270928178963793,25478374680585219,7251468378766944,7422529363799141,39751600130012354,18335339020058112,346271303123436000,353483649664920581,15414056544494595,353483633358780288,263007088017602,151098327263473,39977024030816308,683818791063289344,263007042905394,678106995427922929,18109912760497266,188644924588514,533995977894838324,353483633358777118,18109913015301217,263007088017601,376661316815089,7454186167173456,353483633358784705,346268962963537925,346270162025447904,683596076007278789,349873963229363435,151203731171810,14506458741103152,187862053662601,116323099529970096,163620669800450,8114067460325813,188253250201726,18034755877589904,14807536123580928,86473621685445120,15707584300843201,36449223493096416,29043445411086529,32462567750025220,32687998086500400,122860236021498099,683670870357626882,385943442951815253,32691487711334594,32612853336482688,86417340415101362,8425594783531489,349873962327392258,530222914604630402,360696762695763070,338151550178112,36221745893492978,167689398785929,158572817764342800,303730878283990,3835929013595568,18188567691282868,376604172693312,18034757151609744,382338181243408896,683629347287973892,151117268797547,154245508577330,8114662684164528,163702207088642,154245508577333,364452043404018096,29007475202101730,32687998296629952,86417340415101363,346268584026243265,364452043275841417,12703396767400130,8114067334250498,28968691660859518,375160190137307236,32612853254169700,151081425257665,93643768483306226,346270932557070545,526765501773287525,360696762695624830,527031602745135936,346267788951158977,301394750570593,301785787957680,160357507561488626,16524693506]
def TR_item_e_2_2_g2 : List ℕ := [tc_e_2_2_g2_0,tc_e_2_2_g2_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_2_g2_chk : chkJobsTN 15153166 10754052 ones_lit_2_2 4399114 RL_lit_2_2 true JL_2_2_g2 (decR (unp9 TR_item_e_2_2_g2)) = true := by decide +kernel
theorem item_e_2_2_g2 : JL_2_2_g2.all (sJ 15153166 10754052 ones_lit_2_2 4399114 RL_lit_2_2) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_2_2_g2_chk

def tc_e_2_2_g3_0 : List ℕ := [39676459926159840,154807127507426,86416480451727893,346268987423438320,346399304702771237,346268575743358561,382338089348087812,14560122491652581,11121561542398464,18109916923175904,190993071550272,338151708868656,683668896942477360,304537625710178,158614952658094320,18224167049238358,379658001245188,353484456882997250,29047750198539746,14769078311632900,93688300406900740,18448818530374481,36457824502001472,32537708634193922,683671261521051889,122860101231988235,18034776591063936,36457824488196098,377688791236610,346399304702771184,346268575743358561,18036696373051394,14808032910383808,14807449576972992,39826733076960768,152254547804162,3832418830160309,123612148223115700,36457824488186882,151169928708098,3606988876775861,14769074359959792,32688002163345412,123611684349634803,39676467829957634,678108169676095921,386244020150581355,530371650857748482,1287620300832961,7292180194099344,678108169296995333,364452047606532203,526802254678573058,10820851934017537,10896000748107264,360696762695628384,21549713331011429,151504402305041,32462539336286640,28971435389128804,188644777745088,14541291586584721,18109908937308864,360696364178674368,152254547804165,534017716215349781,360696536256487486,338979053417714,18185045279892913,18109920999163872,346270911918428162,158616517833967104,36257341200924886,18109921084070400,346270165635189221,86475970128683904,339717093065185,7438372055304434,93630763460445696,36258123959599313,36258123958714565,32763146907179520,86475970213618368,346271303124320449,414079042848772,8114670837006768,123611548879968768,353484424270734338,346306136017600706,534244715781691276,304101403271230,678108177450750000,32612840934257771,39826736724073248,375124167056466528,360697170678350112,678183687246366915,21793937836494050,10820860077593088,8493689915062273,7214687042471904,76318885822466,32462564009813429,302161200021936,122860097328983475,14619991233881374,15707585704907619,3720448031445504,32838263074455745,94680923741945953,7251468376522754,21491789254115330,7292562948597041,382337271849830496,32462539293828385,32466053467902049,29009427722445312,122860097370137376,21833887023719710,679776599263896579,678108206154666069,386319166690869333,340536415261058,302181538803123,678341015276470704,10820860141759787,8493689915062273,7214687042471904,76318885822466,346268571582440885,678144559476501312,75964622056034,7290214676112434,32612828791223808,678143776789463137,122860101656652386,14503755946927203,32763142917444096,29193771216310466,86416476674794272,18072312029982541,10820860077588482,353483254248505441,151072339267681,21504729047639184,12701823355551857,122860097241366530,28972646218589470,375162538665480292,75960206337124,7326613038956737,10820860141764576,32838263074455649,3832418830159972,160357326398558356,14619991233929278,25398957673120032,94004620247937314,32687998128967682,7437772924453107,14429793659406627,301373979646848,14655712962871539,227395214793600,683704488127468080,14540508831449378,382337271849853440,346605149620675684,368249185261822848,15707585365169090,346270153661600256,187862039419396,152246393662805,375124177336196116,122860097370096001,25248655988508963,7477685338166880,18109916923576322,190993085623104,338151708868656,683668896942477360,302955802676834,25323808890046704,346270520324072810,7496879040064802,339717053693954,353484061849700592,18034776506575876,678146907834805130,678145342306839650,18260210834491490,21549713331011427,151463633660931,32838263074455984,338151579254881,32466053467883956,122860700745933600,21833104265930014,368249185303395936,14505268380973058,18335334775555968,367912215848203776,18335336219817986,14503327708598784,32537704340141568,683704488127463521,14540508829680876,10820880376542720,346268577784919041,346268196512787338,7326613293760705,3832414841775072,94681420187701396,21829940619911230,346605149660511840,25624379387824130,375124166971531872,25399324295332085,7326613082336142,341282568388612,14503727492720883,375124285453570560,375124171305369604,304101404393474,683819186438098992,301374319382114,302955802675443,32537704679885040,18260210409841536,21754404672712588,7326613082336138,367912240349184388,32763127799494658,353483665971042816,8200160584805380,163620669800450,14615653832294740,683854781529217920,32537704679886933,263006788115232,3907543405953457,29268879531992069,527027689197651456,12703767549761662,7292571104526338,346304570467626816,7438368191643939,86416851364429826,346271303081880877,375160153827705220,15707584260615172,3607339288882058,3682508486787120,32462564052271442,190210528645632,1279798965789982,353483633356554289,679776599350619140,21869123352940629,29023272603090528,29197648502986560,683670470652887426,346305353257156715,29023272538951682,14619567427688256,39676850838908736,29119376951106048,526877399532142272,188648789272798,18034781357979698,346268703143563968,339717263819140,32462564011167792,86474416847671347,3946281562091341,86474025297105456,21905478123042829,160357507561488581,25248659942817794,353491167292821746,94680821142673920,986264794939397,346305353215694974,25249034812299072,346268744676610752,94680816898139139,14503327710926974,32537704340141568,86474025297100897,346305354507270157,526992105910634499,158555809261690942,25323804775121110,678145342323824522,29193734697055317,534169574921249376,353518470152876158,160357330729327104,21884521496905730,22541858999746562,375124537970933763,7438368192533088,187862166803040,3606965656860721,304142171859070,375162502101074353,3832418830160258,3907633902741940,678146907862204848,160357330389586005,152254546965506,18035130858035326,360697949146087296,86417267097038019,346269366698213581,86416859516838961,7292180194099313,15407011472228357,7437768595024900,14731892984070146,18260210749980676,122860700715838272,338155442053920,375160972980031923,86473638247698628,15714629124489430,16098180410584970,3606992825794562,263793452020510,14615653917229299,533991982516088640,371515772807637118,39676472073142320,23068467669270964,240290349133632,526844156573123088,414082947770494,93687521767981488,678144559675539665,414865875291371,3757274167284145,123611544848204212,353520815804732354,367912207696693250,16098186598769667,382338223625802432,338934466667525,234817318637619,375124554277512240,678145342323824448]
def tc_e_2_2_g3_1 : List ℕ := [18034784744788053,14560102372718594,382337399250031200,189427470962789,683670063307162036,530521936966565099,678110142754281598,302560390252053,678146907820626768,226262101535829,263051462882449,679776593062791505,23444195355152469,263007088022016,160563086364914,15414050132361652,15414050098851722,263007087133058,3832399909140530,188644924588563,1217178342662206,346271327543503921,683595317710218243,160357330729324629,160357326584304578,18185057508308162,18109912760502048,151667818048320,39901871129278516,190210271183137,94680923741946100,385997330239490,678146908033843536,226257919397493,14503327708161457,7552830168511657,32537700353111041,678146907820621921,526840654929603669,8500733331996865,301394449811424,678106995497422899,136971672783208533,375535877612083024,32688002332320771,36309769286003593,346269500936598819,3606968534063904,375201256385848801,263007044886409,190993116561842,413300190274565,683668588114981392,39901897864278251,36259689475178789,3682117401182405,304101404411953,15414056546291760,3606956301685632,349951251589890288,18035139009429744,351754237034593152,263010694653264,18034768012658929,3907544308372418,25248652001134366,678144559566034826,29193734698842635,29046580136944224,375124537970514720,86475978282820611,534166440283865293,14507274112129150,351754154734906176,21719164085453331,86416468389882051,32462576155017229,39676455467113248,32763509581718016,160563087235872,15407011556748625,14655706168103424,3606980598342144,683818791063294196,353484416157253941,3610087462487909,367912207696674864,683820760107377667,25248680449690859,414079060285322,14731510773252336,29156969199721248,346270552939441154,683668880634101765,29166435742207211,36373588507312133,367910271266618880,15414056374643716,158613370495354752,29193734992527574,190210528645728,683670470609545342,226262186478827,683668489505145073,36221360033562722,21491418343177728,158555426288265409,353483633358784707,537435660338998276,37055743743809662,39901897864281600,21904694168334218,683669671585878624,678143776791261714,346270165635189986,78308609753188,116848517542576564,367912215848632322,367911842641588418,7524829909988546,25324179547548866,29193767228330857,353483374047072768,367912215848632325,442370]
def TR_item_e_2_2_g3 : List ℕ := [tc_e_2_2_g3_0,tc_e_2_2_g3_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_2_g3_chk : chkJobsTN 15153166 10754052 ones_lit_2_2 4399114 RL_lit_2_2 true JL_2_2_g3 (decR (unp9 TR_item_e_2_2_g3)) = true := by decide +kernel
theorem item_e_2_2_g3 : JL_2_2_g3.all (sJ 15153166 10754052 ones_lit_2_2 4399114 RL_lit_2_2) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_2_2_g3_chk

def tc_e_2_2_g4_0 : List ℕ := [39676451773317600,346271336165671396,266965676508677,678350414655590737,21719184467586359,25323816704067168,353485243843707218,32541206369444453,526915852146713280,678107027815481185,244204168052843,353483649664902195,534129747872366597,136913739682490494,75552436988739,3608122460716946,25512824216430718,3606973968766464,376604172149808,678146169737627376,3606980781422898,32688788868382561,84521534828425,263793621889822,678143777085849939,678146129138848050,7251468259276907,678106987091076579,678107019706887275,173040375335860331,678147690706698531,21869496384842039,3682129334552544,32537708800082449,7515355279237728,25324195855195968,353484051231085536,30068058669074016,240290334977930,136914138200761394,303748880892291,353518466333471518,23067872152141829,678106996173766756,264600840858731,375463863811667285,28947932375471044,8865514811506176,346270948477922405,678145370757299717,378729561857440055,301540961194368,339717177999891,25549255367626801,28947932274627552,263007087133060,28947932375463986,7590997849577353,92349115720707,678144559673770515,8866122518532407,23067872211898756,414079126488672,158555817457680720,8865524747299201,25323808809959429,29095873764931635,29156553575096928,263007046029316,28947932274659378,39751597665091753,25248676416160033,23067898135515840,226257855234052,92355315969457,353483633358777406,367949389029387072,12702619484361216,353483250554935104,172985753253915652,678107166281515011,382339216518128951,360697529149083652,12700424415006724,21721145441771328,263007042937440,376123317682610,683632474626687316,32838283671155829,1292316804896640,78675314255376,3606957915450430,683592590454451301,7553612926301301,36070440920192832,416427611263584,548519869704536592,12702984794515582,7440121032385637,678107011721453376,263006874825324,32537708800082449,367911188373349056,683670083305784928,3682273127104619,21881977745965587,263793621869955,240296661615120,378096816892030,21726215230980529,678144559759589859,21885897820078187,263789757333987,32763143047053650,266138074257292,29157124120547765,353483633359208452,29099787283371914,360697529148614020,353518466416809792,346270944658710410,36309775742208003,29159330043428352,158613741492977669,378887489501185,29095873537573200,136972046009991553,378887489501187,683704488341569875,32612849087984757,7327395925079209,8865515002116097,36161834389443072,3907564002639744,23444203254066238,375126119792197637,39676451773317600,95206937571846626,349873986792112130,375124187399160336,36447167739580418,124438136960865218,360697529187537600,360733173246618963,264600840858819,678346494581026129,136916233601108274,346277279657143299,678143821465120105,263402073566322,136927232913770834,367911188370662499,124438141105896960,679778158577043553,23068471701031218,7328178724409856,346267888281142754,151488098353157,678146907799830580,413296202365170,7346190138310800,10971145411421185,10971532716106753,526690332649207488,10820855915817985,526690328403359424,11121434907033601,346680294450771648,25398953557797893,360697537596064034,190238935776963,18376022041686814,375124570581864960,75940075938985,36182978956100116,12700257453356544,112717592395873,23067876478961714,263007043375106,36145414842992881,7252255168298496,11046323113450368,7289837650294368,3757249621182336,533979515452870658,25248676204718878,265355316278880,76732772852977,25248676118899486,23067898135515840,36309769554777026,360959361922156032,124438141322182658,23068467370259230,375124554276618245,76718517313344,683668507171758334,39676467884341365,353482875356774739,376661247805492,7289831662387539,25248676304671585,151084823763648,136973264949273605,360697163839137987,189427644380645,136971671324416798,346304570557741069,7302371711846403,36462602571752933,346271303082332162,360733144881521669,683668880634120195,79103722005810,375123372236144785,346304570557748354,346306922721322081,7291543627892739,353481717654235968,77647837602913,151471786964500,265355357848084,264572431073618,7590997680178419,10971157731379203,376522890789985,7289831578337424,10820884540105897,346307701488072384,375123389903239776,678107386536569861,678107011359384674,112717547283762,7454192580642962,353482092304376930,346268971117264901,136913738752797578,7327395796746721,39977014260683713,683818782909543936,346270919941629234,360697529149056001,346270911787459586,353484824265621893,86429081847449189,346270932127973584,21491789254566960,29232098196553825,14769078056828932,32688002078401540,21865580811583731,21549342378442757,679317896998480707,382337264167650827,3683291583889249,349874345340676222,12700249257148945,11196575665116053,678144596153241700,386018585907148907,227766224415625,227772452929968,7627196404483198,151169928717316,382338083188998389,36221374986474434,39751604673974880,188645009522885,14512313160401093,151667904628608,115849599399984,338151535912373,7437772924453105,86473642286969858,151667942621392,8114067673556400,346270165635612674,32537712834035716,389054912813856,1279798966075441,413300614644862,3606964297906229,14512313156862384,15707584301732448,86429081847449568,303730873860304,302181538803120,18188567691716017,389136465220416,678147690581955217,18109921253936651,18185049354581477,86416599698855904,3682129334943760,14507257804564606,39826733076288000,346268608358275584,154244055426052,18034780338763826,353484416113952448,36154000578557954,112717292474880,360696746811958704,162911359743218,32838271196313648,32763525889572868,93630376326505056,3982694185009649,32462547790972030,346268577786223200,382337683628092224,683668888786510948,3607079371998828,32838271196313648,346268572598997600,75577044877157,78707927393566,526990996830339120,7291372546031809,18034780329092064,302181538374336,32616359271392689,123611544848245536,679393830788491486,338978968484460,86417340415534513,3607351716741313,28934654096581825,8501516048212993,678107019706873824,386018585907148907,353484947206766784,37357105407353860,8114071409828352,14512313114855426,360696359084383200,163702272549890,360696363256756273,377688791236613,3982688154649009,151169928726530,21491805562027922,28935049383797763,18109920999158881,382338046539297794,377307017466818,414861841760688,3757253911216561,151169928754178,526803037668606484]
def tc_e_2_2_g4_1 : List ℕ := [1287620300832961,7292180194099344,86417340415543298,3606968493342913,28935049383806978,93630763460395105,7292180194099313,151169929260864,346304570710842389,14505274753311749,379657997296608,18410479950349438,346270165635220992,18260210494776192,678143776789573514,7627192077138155,15707584260587524,86475969958823904,18034776166818817,353518466163561410,678144559718918976,382374832167467531,537510417782588928,122860097326753918,3682113027084773,39676443239142385,40052167102955909,339717051592588,346268604625597681,353484448769507716,14512319400904708,14807568823423680,86416480536666624,353485215179154913,123612152086361090,36457824488223746,377688791236610,341282780283120,534018498974908849,12703783857105022,32763118542962690,75939991036416,360698352671499408,3757253793527810,683819202743462110,14579667145101419,7364984439193445,7328961567129988,683705271096705505,36297245160328812,8114071409828448,683704492033591490,37357099207575659,3682113112023648,163702272549936,188645010407957,360696787156805758,360696364179356160,152254547813381,360697949146082357,534092106446171331,346268669679315070,32462564009813232,32537708590878768,10821259536362377,353481688945304448,346267793155903490,342065239925857,8193109479534003,346268587932794883,10820860079781889,382338067050529153,7252251137860610,7290247291490305,14653238308545024,375124285453570656,338151535912035,122860236021498097,21548563870970882,21491406155022545,346270161685709005,21549358982283268,18034776166837270,8114071409828736,94004514082013186,123536400056598530,678108185604486146,346269162811716194,346268588144716608,382338062761365601,122860101317382146,679386003211809794,29158164060458594,29009427725099616,346284242894416778,346569164946431881,190993113911809,353518857456657694,302572917250705,187862135821200,3907547355856944,3608921098626334,360696493874046238,21493851975862517,29043836409554033,10896379830954889,353481688690500480,346267788973756418,3606980869057344,10971141465047185,7289831578337377,187898561339904,357201341732349214,7251468380098562,188644754718817,10820880546407572,21491789254567200,153029149664353,22617003787813298,349873962200589598,360696493874562338,29197648498387776,534169575176053344,338938200004894,678143777004454129,122860101401857634,7449489579340802,18034776166385761,353519249103645504,22617007652818946,375126103483425889,21508642902085828,346270149713461462,375124183278963072,14730335622245380,25514389691749344,94755961687113312,7402149040186654,163620684426048,8869418411383829,11046314620003200,678143776768708610,341282484820034,3982679915987091,346267788952043667,32462568170726497,678108185985319344,191416896268898,530521939928687664,346267788954697825,76343349666817,3982679915102641,151096545165314,18034776251329680,375123367991669762,367912215846899714,3907543236083809,353483665971176734,3606964289547268,346268702294333662,21504729047639280,20855881937]
def TR_item_e_2_2_g4 : List ℕ := [tc_e_2_2_g4_0,tc_e_2_2_g4_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_2_g4_chk : chkJobsTN 15153166 10754052 ones_lit_2_2 4399114 RL_lit_2_2 true JL_2_2_g4 (decR (unp9 TR_item_e_2_2_g4)) = true := by decide +kernel
theorem item_e_2_2_g4 : JL_2_2_g4.all (sJ 15153166 10754052 ones_lit_2_2 4399114 RL_lit_2_2) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_2_2_g4_chk

def tc_e_2_2_g5_0 : List ℕ := [353483649705148704,32763119306036355,8114067503691552,10820864493757537,341286473208193,151667690471857,7326612997401744,266920492115044,21549721526305008,346270137224527981,122860717140050113,21718006257991681,353484061594896481,163620736639872,353518467947182128,29090394191038466,3607339275592804,683704488342454513,346305357120809570,683668888786510945,678109372307483234,7328178512962658,526802254909931713,75952094183617,75935745156530,346307701530526032,678146907749870474,339716966556770,338151535912083,346268702294913460,18034757228581827,346268596385230656,153455012886529,14731608617976053,29173407113295360,346270552939459586,683668880634110980,78312810490466,382337268025983121,8493694755028994,14541291547697664,18260210409841632,14560106184198313,341282484822528,346267788953813424,7289860411892833,191775744737281,122860704693141556,367912215846899713,18410471454947329,88475987031552,14540509084483728,7443252994070496,19917288692029248,36220730434218816,21492204942661440,116848624346137073,21726208906123390,29093639202285694,678108569100014400,678108692233941228,75952984255787,21491430662359102,30075103490015632,678107019789812929,678108683230840043,94680816811879020,678107900473049569,238113119059010,30523623703668958,14668082256227136,86426741673897866,678183681234548749,678342009859109474,526927520065427052,986258508568702,22858859429609758,683592561832345445,678108691384567019,7301743874446956,172985736946010210,8865514811077827,136913771367512069,21491407894413520,86416469511911425,86416469153612065,93630365806049296,1663343997207661,76025180604190,7449489581536510,8865514896961344,116322504436214592,678123620501234785,301540961166443,8877239786382622,8114067349714945,93630396645292033,30075109774304355,12700253390662464,22617003841763329,158555450583300097,158555432235672688,678109343682724225,8865514811925618,136913771367512069,683667707511767137,93630364179038306,172983217718605837,23443595887223917,115646201719363392,93688288274036740,21491406132000781,678109443311075425,172983217700055573,21495320069603811,678198553358976497,21726208906020983,29091348005005438,678108569092153152,678108561689373803,78415494738146,136913763299772478,93688312565348737,14513218027020109,14590784426415936,21792955161996096,30068058934471488,158556224930835264,115646332077933046,678200118874003582,8885856324962421,526765507058644994,678107127652614338,15715411838937618,158929576275271488,136913764581586947,136913773167949825,678110128224141520,15414051462986987,151251466641216,160357334719472926,93640637517613157,21491422434339661,158555451951102253,8433416120297872,158555427646538211,678110250360176849,158556224929943058,8431074060834625,158555451951101955,377299445022928,172983226043971586,19915715614408995,678107794479243072,7516977805431095,160357930042595136,7448706820352832,21491430593181698,14655600594321601,14506858356184896,7438368248469312,678107778180397057,21884448112922133,21491432359999490,678110249595765025,226396213366274,14662602613565566,7291372504651584,678107001358329313,158555450753197356,136913738918068432,86416485568985101,28933965189808417,30075103491074880,136913763222761354,678109345296482497,151251465554018,37061216763966718,534142353533847649,678107778254854366,167534458326549,29847320974128382,115646201790851904,8865514907578176,94680817840797701,7437764622071810,8200943342134373,310950362115169,77476715644990,159681023924946046,678332518920907971,678341920168111211,159681023816888940,8114067674461438,23443595974821893,678108707269152868,92544696817173,151169928470590,14505268296952894,7346208354140356,12853023386960065,158555434274205504,29099787284091088,1204647931800384,14512313116311838,1670388816844608,14512313116192894,526691869373011776,21491528586559969,172983225855522838,8866118272656483,15647311912117345,116322504436214592,30075103491074884,160507797057792386,86429872693649470,8865514898730817,7437764859210814,678107951009178910,7289839878914124,124287987843662017,86416641401767298,678109345296482401,151169928275042,75951796923454,533904224193387742,76106717753566,158555458735287358,160507624215767425,117073951744435486,159681023754192958,678109343856162046,23312076272842850,86417340429357888,8865524746617027,151253672740226,14635238787369022,376514750766912,14520140693333278,678109343873946432,678108733766961237,226396213366290,22541867998988062,14520140795787266,158556224930835264,376520852579446,313910169432286,7298423527589950,234811030385761,22861207700335678,7437764701891392,7289181017812030,158555451942254597,227009779531984,172983226043971586,678109344447136227,678108707269153074,678123604193809941,152735443882290,14505268296952894,23443595974139712,158555434274104417,7515265946315153,93630373458130946,28934668193956054,116397649099090752,8865514898730816,22541858923198467,7437764622071810,7289837651174497,158555450771748869,158555426287583440,158555440392063376,21491430659757889,317978875652929,23067881828178046,678345051199269985,158568903975389291,678350408369513681,158555426038106423,678109343682724225,678107166214735986,7289833061154914,7438367979417408,8865514812118848,172983217718605829,23443595887223917,158568121217606500,678108561097494736,678109466838004235,16098180483004514,151251466622784,94680948797818654,14671997587961858,7527178117859332,678110126529012578,163702206657122,21720754145831998,160357326667600704,8865514915632960,160131892253469504,23067904948844548,14520140795787266,158556224930835264,679323377415075862,8865515215375595,95582553969650501,117073951928570691,86416501006808068,158555435651610637,301958346848272,678116534847023902,21491414267176050,7302526633285441,678108691384566240,162992832419436,151088646695998,36071070962644222,86474428904388192,413296580100301,360733148785438033,10971149575410627,346306136917358593,304101406162946,93688316880233616,240290379989206,95206834207475856,187866116273664,163702206646512,375123372366201172,16099752200159236,10820951295202176,353483633359208450,151105139914754,683668489505145077,360697529191071842,7302542940094468,39977023518554113,7627192084288394,25399324336029987,78312640642752,10820868399655348,93630755308916738,353483250596315341,21549338345355266,21755974169051137,151096610235072,14542075337914420,136913750980591104,187862337552771]
def tc_e_2_2_g5_1 : List ℕ := [346270936415404277,117073951831118786,360697146386158560,151251466014724,533979384993211441,360697150165755166,683671228906622980,353483270513511954,160357929987543648,264572346143328,32462548731279408,341282485232644,14506859287609586,3607339274809226,360697932838749310,32763118542962691,360695596606530336,15632439556571329,86416480366788096,187862336668045,353484914506924277,7437768595043330,678107011359393893,32462555644626530,3682121180797824,360696536256964946,353485207026745347,360698344560230788,3907543289156548,188648874079006,678107778381250898,191775829266738,84527820777598,360698311906836528,678106995242250048,21549350828132459,353484815773925569,353484448770392452,3907545073669060,360696367238116126,303082015574117,188644839653713,353482850599327966,683668620814127712,338151790717548,116849121004191988,304109559908354,234817318637617,346270552939422770,7328178597998400,151080673425410,10820869249001908,162919449317378,29090394190587410,86474404528160256,346304570390525955,360695751461844480,86416480366806624,22542462416683299,39751979279357760,8865519142740480,678143776704970754,22617607122036012,346270919955010368,375126103483895812,32763127467725764,226229316788736,375124154993934577,136971670996924417,25248680195318785,7438368234124992,226257858809858,346270235959296241,8865515840852930,346270920237126144,151251465996291,162968371651633,375124328006511027,136913750980586597,346308484288315779,382338050873305920,86474401481078786,339717177999853,10820860096591924,346305353214891840,683668489505149536,32612849087984738,124438140936018816,533991256819246177,360697529148753694,76327040471044]
def TR_item_e_2_2_g5 : List ℕ := [tc_e_2_2_g5_0,tc_e_2_2_g5_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_2_g5_chk : chkJobsTN 15153166 10754052 ones_lit_2_2 4399114 RL_lit_2_2 true JL_2_2_g5 (decR (unp9 TR_item_e_2_2_g5)) = true := by decide +kernel
theorem item_e_2_2_g5 : JL_2_2_g5.all (sJ 15153166 10754052 ones_lit_2_2 4399114 RL_lit_2_2) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_2_2_g5_chk

def TR_item_e_2_3 : List ℕ := [160507616110046496,679778158919622910,32801077918976087,358215445348808068,173024732358079920,32500242294571414,160282614095960021,349885841938393924,4060980414051985,172985949370360606,21869494606329233,353708700937961808,136916985460391523,304113647102801,21869610111822622,29205989873450499,122860101275763076,124062417199752478,346530029248375582,4096571389421535,21945537617423134,29205993656107299,346495702053229540,353830790939185589,338962749613342,389900657020660510,32952273709008964,678143813438384785,25661960044307042,678109853040722211,353824134439386722,458084765430134833,21909011474263167,313910207479299,455755227482323071,394322092679425686,136925626685276497,4096571389880943,678109735067067166,3609332949115490,349951469492892963,339330852758160,389889702488780067,122860101703574064,346569949514211889,346530029248715185,29156561981402403,389893253521794481,3656775324045700,32541210445409284,21905501601305233,368222725949750883,34383822368647827,3609300249133344,136914134249120400,3685741438248881,28905300637019422,22921484128183344,357126601627413361,357165359390488420,21680446238544387,346530029248673329,357176317533612864,21493770481488433,353518494616710435,32465018194486704,21992179444236676,122860101235079281,353819069785853041,29194545924928393,29169493324775716,32464912199993860,350363689358128565,346530400114208643,21548575973284224,122860521447556625,371553344416977552,25366566697662001,678109727041523760,389889707753356898,681715892049477750,25366493395981746,357166561852468080,3684832596716598,124063008729703012,346534310079654960,21644822565582399,21491435078848945,346531184065378289,353743931108685459,530224092479356420,32462926638349828,683633648758980195,122860496986335666,32540810913262229,25626731781842353,29158534717958976,3719689730878750,378778879699873107,382640224043193220,349962421729149365,21865988627551108,382675021052000260,29158534889169471,357125933010599472,454516171123549108,382639428420452643,346530029248245028,25551986780335395,346494764379027903,678333970496655793,458085122564484386,4025385445921215,389900657020529950,21504729048077380,357130555409364593,678333970711590916,349987846665813602,3609687804673584,25737997749415198,122860130027452464,21869861562519940,122860097551024464,386431902436451614,454518136211527647,25627523004361540,32725566212336980,678145003854621504,33627675624487202,458085175447339344,393650490952154079,21683210566576032,349912325719457763,682092410575159729,32800821285851426,358215408698577460,378732841416816048,25251375174188932,353784608144216355,32541206709183076,29156681186316676,29122149261169152,300616240435588,357166558063411491,21529781631249749,354760687827302787,3610678782892465,357205292339876355,458084768896576320,393274090323252292,681791065080952383,357130511496788258,357201366333838852,122860500905267715,358272550061056515,393245796511121425,346567976694897552,3609687844910691,393272981546476132,3644659135669585,349887277024694931,28893184539028995,393282292723541425,25251008302020196,25738263002130384,4100525987232720,353781896984428515,349876318436467300,378787485714039120,32465666250340420,357200583432929713,681715899988217919,459998969227897442,25362531919757425,393235996245332016,32727886246702368,21907046380027684,32800863583314772,32877009715129632,25251012331140484,346494780783848307,339330853168564,340940323307811,347546795096471103,151344677836837300,379068075807077206,679385996927078836,368136492517225058,346494784594416051,346494919295439793,21869494734168867,21869494645685859,368222595449868628,4021426642070643,313910208359859,122860097538223551,3722824674764211,21680075456305119,33590105969849859,25738258803586659,30135380002956579,29159326136988576,379068075787461750,21683989244842324,21533287735190019,393611723773700945,21529781631249750,32540839503888771,393273564283551798,681791089639025521,347936605857332834,122860101788504497,375350388393010462,33590102147376003,21955597534987875,526881337780958644,678109730774630691,454816366928512610,346570732650668976,151341926129137200,30525193722843670,21945789090243504,25327306502258691,375350392214480163,32916922294473603,29159329962452356,357101172785802048,25251008301181444,382675807769928528,29169493328452662,357581378583166948,357476896553588640,371518006164710742,386056961885505087,28893589127320465,357201076483473744,21945397732107601,346494770325854641,389854088067055152,346494764165423690,25324171731463825,3684885394221936,160282181948023300,3720485018476510,21869861523759070,389553642549264720,347546794670959249,355150506008540593,353822200902885891,28896315190539552,357205677309748656,346530397355002467,357313312621127040,346530397355002512,151399067152320063,354760690800526870,346609095723744912,266945122764292,349962421732274974,339330895677412,682092032983133535,351039900270073442,23067896834064820,25251008297181700,21905505370303824,122860135166934915,21491434694108446,25251008268856145,349986695887647696,122860497031584817,30135376233534051,33639415802293110,679385996971721092,122860097537340002,389900669081808387,33627299461327680,346584968677094837,25251905162566660,349912741287454132,349989406673070912,393282170724630865,4734523287369792,357090214205035012,681715639279936849,350363173550811746,32465274883402560,393232869469274449,351001536944408127,353749000915381105,393658020668206366,32540062041699940,357542241002449781,346531178709651913,25362538756522441,4060986243148657,21530148503846832,454703205134117489,33590147163158175,382562311019733891,353781896985312771,28904897283236932,32541234947716608,393396086006742678,459999800959822705,3609740675142243,21869457699235102,454514181652654032,346605175185099414,25737997749391925,3720892706091984,4096689278253183]
set_option maxHeartbeats 0 in
theorem item_e_2_3_chk : chkJobsTN 14057901 9699493 ones_lit_2_3 4358408 RL_lit_2_3 false EJ_2_3 (decR (unp9 TR_item_e_2_3)) = true := by decide +kernel
theorem item_e_2_3 : EJ_2_3.all (sJ 14057901 9699493 ones_lit_2_3 4358408 RL_lit_2_3) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_3_chk

def tc_e_3_0_g0_0 : List ℕ := [3999916616149824,122860221243007966,454513402717037854,386360256827782815,678144168296211744,25335692480398946,151382658936162960,346492860314420847,678145000970336592,681829395790824884,124062808578933026,353748206779845557,682051731663131188,3720472536915380,371853908630032899,347410590738219024,681750753066740593,109785314776891682,3720851937010654,682126572340585438,21680470700616116,357204117864348576,21644464153439089,21532502258109073,681826676733448803,21493770485033378,151344265866149379,151341925798867791,379071239871624015,21491423947068342,21866074133492566,679249802419183870,369050714476593234,151353434561552350,21508814084530006,682889637355075587,349912693764275810,357137160689079312,349911954420525937,3945238126490398,349911657047941695,682051698963726384,681751128167046450,378779246444731698,349951443377260560,346316315772354577,25286236218883636,678148118481007390,25364129112835682,682842826428535344,3948658365127986,357137184343380483,682054838201259029,682126843711537442,679775811749298263,3648079752884834,385981392972206691,357200583490466590,25337111229781920,21644190441165361,3648048077099568,371553601009476159,371553234132418608,3645699756420435,25261966441271952,21493770485027376,681826285145323011,122860492613961314,349911546762903600,357201736988585812,158930089791777600,160507738367467486,108432741813119808,357502348924614289,386057328288396192,21503310299165470,1296234939183939,122860533851509392,454514218090620190,25251007875568272,378818004888506934,3948658745431968,346507292450944575,3945527685540725,23068010929190463,393496655648279568,379068854723606448,21508814113076880,454514193503650097,21494137783601808,678333974914589201,454513403919265058,158929602177471412,454703206365372382,379072022577505204,23068300179462048,21530149735823376,389813403983307281,369578293210927081,678118100365273983,456147390962351538,227766254609374,151381566656291614,136925626648752975,122860610842585937,3731802311250960,682126570811649310,454514234398370210,21493941722583697,1279797025434449,357176317565883409,350363683166713777,349916643184699348,122860098601629745,357200954642700574,350287634745543601,109785314773935070,357201366190724209,678144172202957086,681827051809291700,151379530732193378,347546795051377263,21503163574964789,393245796468238959,678144172457761054,21532502258104626,109635057807708689,347546794796545681,136925626676433456,109784915156694639,151379530731906334,378816586183374447,349887277027358353,358253771696598581,158929755739329078,357212813813273232,385982175814941649,385981025797045152,122860101785514964,682052531917902384,393199990445981282,349891190770328112,357391164617786943,158929700192064529,109785306539119152,530560398764275345,122860278319159582,21540713504428191,349915827893359126,108432330289648191,393271213081250352,350365945825949713,108432330289648177,21865560302965872,347396505214786846,3946278026193553,354610401089449246,158929600818544182,357125809554266398,21866069825082000,350290777878581809,347922514376446518,378732272997783504,108432428134842000,378843151405096222,357165358909992054,21865680185135761,349891190813652625,378816586182480912,349911952199797686,393244230965455728,458420937644436288,349911697816576662,679386001043280433,379068124758010466,393282215278635840,349915044710652190,21865560230555664,25291304994359952,459259271353101598,682840727095159455,21865560221566562,349911697816231198,357200681278100021,357577468925045622,346530408267835296,681827165719096180,678143805204982370,393244230995951906,349915040888417566,358264351269154078,21491793887538097,458196287473488502,25362540027901873,3648862686280671,21530148588776734,21866069825966710,378845782046691889,21491801526002974,681826264719878993,458420929518562370,108432428134851505,3695423862920305,349912480574039326,357201859281117744,678370393407840927,350216406464359490,358264755178570704,3645699035917969,347922519681079582,358256111717905973,350287634745543313,158929580734276894,347922518449771536,357212728203572784,158929580734706641,357128938252160113,681827055769834037,349915824809590386,681827056949187601,349911951775120994,21491802036495646,357201785952856899,385955190417189696,393275137952554270,357165358909973137,346494768751549726,679249798360676355,357205656074729762,678147311392520209,378816439416284450,679385997220801822,682840718856439394,378854391107478818,21491834565883445,390679876132065807,108432429663675409,378818004888507313,354622922302376880,349887276981352035,25288976210994142,151353434560034736,151353434516682351,678147352414216815,357201741266566580,681755033800959262,456130957424257460,172994975138313087,353708661188081686,347546794796582545,108432701498820149,379068907598996401,108432750057974592,378843428650241137,347546791867599505,385993133972351808,378993714179636787,21503163574965264,357101172785802063,346531191037531152,21491842393272240,390679876132065807,108432428134851601,21491793373451377,357201745173605201,682051696330297248,378854391107478818,122860101279361695,21504729048077425,349986786847216241,353744806995583491,347546790647161489,378732272997783504,349891190770291345,350212125755967039,108432428134842193,678145004312486545,151341950715108962,682055621427981135,347546795051346356,678369602496333360,357580588902268340,109785306874904501,682052531961264049,21491790699314786,378847456617484817,4096310380029214,385955190417609219,108432709231412886,122860492653832803,454524752625652849,21491793796995358,349887277037117974,349987849352382000,122860541674354224,3720852705268272,682126843751064862,357129755873429570,3720852714171039,347922518535599775,122860492658238001,383616270986660977,385960669719482928,385981392601082751,393282215387887167,458496074238520191,21491826330760849,21493900898708086,682052210350908022,682130015551145570,21865560302971316,354610397142600337,682882997207072308,349891190770288226,357391164617786943,678145077605749681,393244230995961122,458196306825342238,357101172785802111,681827056903314480,21529365750892130,4096310380328465,349911657047960223,351039081074863152,358256112991918037,347922514386178705,347546795050464821,505236103540167216,346542174014427696,358253771696598582,350363687316126678,357176317533612864,378742860195992113,458123490987112095,682840727095159455,393235218493794914,21530152839048241,678370018124906801,346494804768582242,393650886153237457,458121252917753909,25373489350007857,354760691732117617,354760690585489969,393500597846616721,357201785942240309,353745200882807712,4734522724248918,349876689847322175,504975449021050800]
def tc_e_3_0_g0_1 : List ℕ := [346542174010004496,350362415758077264,353745082879699776,122860101704869200,386432293815346462,346494809098484691,21541127498528310,385981392628514417,21491916952527409,679385996967357041,25362540070365794,458121141484088881,393235209038195520,458120358725746275,357201855204254353,349887277027349475,26425516231652308,21684401224349283,21909011428256259,454524753135399843,346530185694015508,263398307258928,378767497263346462,25740231915258207,379906018469771380,357088245221550912,682127634962797104,25289731494918434,350288420181885219,679386001131763253,681830969813141090,21530148503843426,349916611458161681,353744711658201600,357125805607698774,678144204731999518,378771043710322274,21504729094092927,21504729090599537,393650886152678705,21491797705169184,3649730798131505,21865694963793855,25287394048533840,25589579368666225,458121141908209296,21530177254652031,681825897927802755,350363199280731746,393650886152678688,21504729048076944,349911946380045617,346495176267462192,122860610883712656,349987062759810334,353719659119275299,678108956215693974,349911913979798114,122860615172014416,454514185390178641,347546794795361566,357577093881451107,21869499754566576,682840727095159395,393235214546517602,25337111242189872,21867525265347120,351050867541987984,346532866536015409,682840719195342384,385946165855140130,21491793457500816,371782950360076822,25514385739665744,3656775323151651,349986667557842206,682840727093804592,122860500767686946,21869865469633822,349911954957980304,21865580812040113,346531227887228832,1279796883411459,682202514625132191,21530148503843426,681938990121429603,385946165855141474,21866069824791838,357129719436174622,681826286548039728,350212125753263714,21491802036366385,349987059701572913,678369724550051427,349951831653759266,26413783018532496,354760690585955331,21865959710009955,678145003895877265,458574093413058146,378742860184057489,23067873508870800,357201738252735504,349887276995963761,346507288543936800,393460765955163696,4098658653688368,385993133995484446,160282577076844177,357205680705784948,122860236022084512,678333970497950352,385985303744626082,357577468923276144,349998918027858576,122860533932490399,454514218090620190,357541453940419870,393245796468239281,4099698383058591,682126851877235583,21680487012521570,3720586640823171,357137558949917470,25286599020335619,25298087871582864,393271248539285055,350362831174793329,122860236021954481,678144584092511523,21869453627090210,346533528386161296,357090585368592720,351003862030150464,682840727095104054,122860125736943906,393650861691626782,353708659955225232,353708660168865841,21865984266433393,354610401304859184,25251007831796598,21493770482373172,21491422337756451,23067876692620913,378742860184057407,25286211757827358,351014448198505392,393270433166716560,681826313739561841,3946286957130338,357200954557258815,351042996437268543,378746773984940692,347546795985630768,357201076947964464,458120093895037585,347546795942278704,458120472919073328,681827165747836565,122860541661964898,459209998807893648,21540715823780784,349986687643593329,3]
def TR_item_e_3_0_g0 : List ℕ := [tc_e_3_0_g0_0,tc_e_3_0_g0_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_3_0_g0_chk : chkJobsTN 31359933 9699493 ones_lit_3_0 21660440 RL_lit_3_0 false JL_3_0_g0 (decR (unp9 TR_item_e_3_0_g0)) = true := by decide +kernel
theorem item_e_3_0_g0 : JL_3_0_g0.all (sJ 31359933 9699493 ones_lit_3_0 21660440 RL_lit_3_0) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_0_g0_chk

def TR_item_e_3_0_g1 : List ℕ := [678346496449990633,355136411991030066,350287635170211889,23067898135667998,355136414325438100,349987058427603604,358252984992282672,357200962415962992,386360247909390622,349951842565706016,349912480573887024,349914677838031728,682842826394643313,21684360281877810,346507288543941172,349891190770301040,350177264722266772,678346496039471664,357426017694924386,357577460758909494,349951464901513776,346530405353015857,136925626672890193,21680446238125347,349891190812758577,227808590446608,21530148503843614,21529365746941462,681827055631543107,678144168269199666,679761724868158770,357426172597663026,357201785983366806,21493900901034816,355136414664291857,346492836147866257,136952489380345777,357090190127999825,393271213675793041,21493772220460318,379071206838070102,683634484689827478,158929968775772471,385981135996654128,357165358912318320,350287670090787697,681827088371936542,678144205075573826,349915827468692546,349876318374715263,357576462093252241,357200583432934038,678350409644395153,349911913769093186,379223070536669470,21491577508951294,122860492658201105,122860500892904734,21529406515106929,387109354843560963,357201745639151902,530639737378117918,357205650848752606,350138127853762614,151381846362811200,378818004931868271,122860125821576158,21491793797239729,682127255725189745,678144963117377972,379042020426849716,357125817721739185,357501574075028400,357137155609349045,174710112011436048,351039867867035280,357176317564122673,379067819198087088,678144213310689844,21865992449616482,357200987175573471,357126592284453769,21491801486060404,385984523660981777,458123490024090432,378768285095938704,173025123740605489,357125842427762614,151381846475732880,158929979842524696,350287637424109680,393169086269379600,346569909126842929,454514185475173014,357126590164585104,357576462093270672,678144172117381686,3946277601516962,350362831177129246,454516534173736222,21491826073348657,459247521745414769,357437738534598769,349916619654277686,393244231017199153,29079847430581104,530335244175276145,393270441319998430,21865951566424896,378845776994388529,347410590779340433,357201734912396113,349915050191374993,357550622509552656,378845780859954142,357126600861084480,348086897670675508,21530148590089873,350287686398241617,393273291258008112,357577187774953585,459209982328755312,357588027944400913,454703218723146673,458085126430315062,678144956106780625,682056395988222263,393282207148327223,390830169421900660,393499007105398417,3720069900588000,136963439750488030,393507641396187651,349887276995963761,379219197317999472,1279792721752992,678370389374293971,350363573166589538,678144954875217553,122860513038976610,681827052844436112,151354853311179188,393245796511544952,151354853279787889,357201785960985432,349987178060204832,357201522640811569,21504729050312022,460003715204839025,347546790862534704,458123477736407088,357201769603364496,351014448198514326,393281807701667377,454524777167339808,350212125752824368,353719659162171030,357137599843298358,357126596519247409,21494149897577758,459998969307572849,349990197702686256,21866000575490880,3720851937455665,357128683868911551,346531187075287062,357090218539939728,385992742616589598,378767492976808222,454513402716913299,394284887347005361,25587182650692241,21684356124042531,349887276980928048,26413770532115043,347546796835023985,3723313851952464,23461587467265310,346494768581113731,160507620013036035,151341917589702192,353747435002975222,459999018189623862,349951842481623600,3645331692092976,21905921166598815,350099775509009041,351039084896932177,349987066793611829,346494770324504214,349876322661487200,151380272933697087,21530148588776760,678144954874756625,357126592226918690,21504729048086160,21491842805429873,3645706763959217,21541148392200478,458125056501797379,393650886153237471,378807026197768800,681826313739561841,393282296839793954,122860696582781041,678147311303152278,351042224082722402,357401751762470449,357128683869040276,357203714254908049,357556126275270193,357165334915905174,357391172558711616,350363308292559505,357212300342999089,378731905820398224,349873970521531678,263410355566128,379219156582557663,389600204200137654,378843546654190225,350266914574871670,158929580563822128,4775226259788437,21530148504017182,357090344624139089,357426172597206673,678144212886016662,136963488758033474,350363597499951939,375362871449384593,23067995980691376,357125809899567024,347546795148892080,358253771696460816,683632877982700182,458120350951982690,347936604014006928,122860101615515760,371554391974095459,264193537796062,357137559289783582,349916615706954292,357126600479528501,3645747536717086,454516541818173087,379218891451922307,459999760224353232,357427172496168049,357205436684112436,4630280304]
set_option maxHeartbeats 0 in
theorem item_e_3_0_g1_chk : chkJobsTN 31359933 9699493 ones_lit_3_0 21660440 RL_lit_3_0 false JL_3_0_g1 (decR (unp9 TR_item_e_3_0_g1)) = true := by decide +kernel
theorem item_e_3_0_g1 : JL_3_0_g1.all (sJ 31359933 9699493 ones_lit_3_0 21660440 RL_lit_3_0) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_0_g1_chk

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
  have rok_0_2 : rok (6291462, 3) = true := by decide +kernel
  have rfe_0_2 : RF mm TT true [(6291462, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 6291462 3 0 2097156 4194306 ones_lit_0_2 RL_lit_0_2 bz_lit_0_2
      (fun _ he => by simp at he) rok_0_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_2
  have rok_0_3 : rok (12582924, 3) = true := by decide +kernel
  have rfe_0_3 : RF mm TT true [(12582924, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 12582924 3 0 8388612 4194312 ones_lit_0_3 RL_lit_0_3 bz_lit_0_3
      (fun _ he => by simp at he) rok_0_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_3
  have rok_0_4 : rok (393600, 3) = true := by decide +kernel
  have rfe_0_4 : RF mm TT true [(393600, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 393600 3 0 262272 131328 ones_lit_0_4 RL_lit_0_4 bz_lit_0_4
      (fun _ he => by simp at he) rok_0_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_4
  have rok_0_5 : rok (295200, 3) = true := by decide +kernel
  have rfe_0_5 : RF mm TT true [(295200, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 295200 3 0 262176 33024 ones_lit_0_5 RL_lit_0_5 bz_lit_0_5
      (fun _ he => by simp at he) rok_0_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_5
  have rok_0_6 : rok (405504, 3) = true := by decide +kernel
  have rfe_0_6 : RF mm TT true [(405504, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 405504 3 0 266240 139264 ones_lit_0_6 RL_lit_0_6 bz_lit_0_6
      (fun _ he => by simp at he) rok_0_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_6
  have rok_0_7 : rok (12595200, 3) = true := by decide +kernel
  have rfe_0_7 : RF mm TT true [(12595200, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 12595200 3 0 8392704 4202496 ones_lit_0_7 RL_lit_0_7 bz_lit_0_7
      (fun _ he => by simp at he) rok_0_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_7
  have rok_0_8 : rok (337920, 3) = true := by decide +kernel
  have rfe_0_8 : RF mm TT true [(337920, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 337920 3 0 264192 73728 ones_lit_0_8 RL_lit_0_8 bz_lit_0_8
      (fun _ he => by simp at he) rok_0_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_8
  have rok_0_9 : rok (294921, 3) = true := by decide +kernel
  have rfe_0_9 : RF mm TT true [(294921, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 294921 3 0 262145 32776 ones_lit_0_9 RL_lit_0_9 bz_lit_0_9
      (fun _ he => by simp at he) rok_0_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_9
  have rok_0_10 : rok (22708245, 4) = true := by decide +kernel
  have rfe_0_10 : RF mm TT true [(22708245, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 22708245 4 0 1048581 21659664 ones_lit_0_10 RL_lit_0_10 bz_lit_0_10
      (fun _ he => by simp at he) rok_0_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_10
  have rok_0_11 : rok (22708896, 4) = true := by decide +kernel
  have rfe_0_11 : RF mm TT true [(22708896, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 22708896 4 0 1048736 21660160 ones_lit_0_11 RL_lit_0_11 bz_lit_0_11
      (fun _ he => by simp at he) rok_0_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_11
  have rf0 : RF mm TT true RL0 base.toFinset := rf_append rfe_0_0 (rf_append rfe_0_1 (rf_append rfe_0_2 (rf_append rfe_0_3 (rf_append rfe_0_4 (rf_append rfe_0_5 (rf_append rfe_0_6 (rf_append rfe_0_7 (rf_append rfe_0_8 (rf_append rfe_0_9 (rf_append rfe_0_10 (rfe_0_11)))))))))))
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
  have rok_1_2 : rok (473102, 6) = true := by decide +kernel
  have rfe_1_2 : RF mm TT true [(473102, 6)] base.toFinset :=
    rf_entry_lit (RL0) [393228, 405504, 337920] 473102 6 0 268292 204810 ones_lit_1_2 RL_lit_1_2 bz_lit_1_2
      (rf0) rok_1_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_2
  have rok_1_3 : rok (15138830, 6) = true := by decide +kernel
  have rfe_1_3 : RF mm TT true [(15138830, 6)] base.toFinset :=
    rf_entry_lit (RL0) [393228, 6291462, 12582924] 15138830 6 0 10747908 4390922 ones_lit_1_3 RL_lit_1_3 bz_lit_1_3
      (rf0) rok_1_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_3
  have rok_1_4 : rok (14057485, 6) = true := by decide +kernel
  have rfe_1_4 : RF mm TT true [(14057485, 6)] base.toFinset :=
    rf_entry_lit (RL0) [393228, 12582924, 294921] 14057485 6 0 9699333 4358152 ones_lit_1_4 RL_lit_1_4 bz_lit_1_4
      (rf0) rok_1_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_4
  have rok_1_5 : rok (14694414, 6) = true := by decide +kernel
  have rfe_1_5 : RF mm TT true [(14694414, 6)] base.toFinset :=
    rf_entry_lit (RL0) [6291462, 12582924, 12595200] 14694414 6 0 10491908 4202506 ones_lit_1_5 RL_lit_1_5 bz_lit_1_5
      (rf0) rok_1_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_5
  have rok_1_6 : rok (14057888, 6) = true := by decide +kernel
  have rfe_1_6 : RF mm TT true [(14057888, 6)] base.toFinset :=
    rf_entry_lit (RL0) [12583296, 393600, 295200] 14057888 6 0 9699488 4358400 ones_lit_1_6 RL_lit_1_6 bz_lit_1_6
      (rf0) rok_1_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_6
  have rok_1_7 : rok (15153152, 6) = true := by decide +kernel
  have rfe_1_7 : RF mm TT true [(15153152, 6)] base.toFinset :=
    rf_entry_lit (RL0) [405504, 12595200, 337920] 15153152 6 0 10754048 4399104 ones_lit_1_7 RL_lit_1_7 bz_lit_1_7
      (rf0) rok_1_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_7
  have rok_1_8 : rok (13631917, 5) = true := by decide +kernel
  have rfe_1_8 : RF mm TT true [(13631917, 5)] base.toFinset :=
    rf_entry_lit (RL0) [12583296, 12582924] 13631917 5 0 9437349 4194568 ones_lit_1_8 RL_lit_1_8 bz_lit_1_8
      (rf0) rok_1_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_8
  have rok_1_9 : rok (426413, 4) = true := by decide +kernel
  have rfe_1_9 : RF mm TT true [(426413, 4)] base.toFinset :=
    rf_entry_lit (RL0) [393228] 426413 4 0 262309 164104 ones_lit_1_9 RL_lit_1_9 bz_lit_1_9
      (rf0) rok_1_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_9
  have rf1 : RF mm TT true RL1 base.toFinset := rf_append rfe_1_0 (rf_append rfe_1_1 (rf_append rfe_1_2 (rf_append rfe_1_3 (rf_append rfe_1_4 (rf_append rfe_1_5 (rf_append rfe_1_6 (rf_append rfe_1_7 (rf_append rfe_1_8 (rfe_1_9)))))))))
  have rok_2_0 : rok (31359904, 7) = true := by decide +kernel
  have rfe_2_0 : RF mm TT true [(31359904, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [27034400, 22708896, 14057888] 31359904 7 0 9699488 21660416 ones_lit_2_0 RL_lit_2_0 bz_lit_2_0
      (rf_append (rf0) rf1) rok_2_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_0
  have rok_2_1 : rok (31359005, 7) = true := by decide +kernel
  have rfe_2_1 : RF mm TT true [(31359005, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [27033625, 22708245, 14057485] 31359005 7 0 9699333 21659672 ones_lit_2_1 RL_lit_2_1 bz_lit_2_1
      (rf_append (rf0) rf1) rok_2_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_1
  have chk_e_2_2 : JL_2_2.all (sJ 15153166 10754052 ones_lit_2_2 4399114 RL_lit_2_2) = true := by
    rw [JL_2_2_eq, JL_2_2_lit]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨item_e_2_2_g0, item_e_2_2_g1, item_e_2_2_g2, item_e_2_2_g3, item_e_2_2_g4, item_e_2_2_g5⟩
  have rok_2_2 : rok (15153166, 8) = true := by decide +kernel
  have rfe_2_2 : RF mm TT true [(15153166, 8)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [393228, 473102, 15138830, 14694414, 15153152] 15153166 8 0 10754052 4399114 ones_lit_2_2 RL_lit_2_2 bz_lit_2_2
      (rf_append (rf0) rf1) rok_2_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      chk_e_2_2
  have rok_2_3 : rok (14057901, 7) = true := by decide +kernel
  have rfe_2_3 : RF mm TT true [(14057901, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [14057485, 14057888, 13631917, 426413] 14057901 7 0 9699493 4358408 ones_lit_2_3 RL_lit_2_3 bz_lit_2_3
      (rf_append (rf0) rf1) rok_2_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_3
  have rf2 : RF mm TT true RL2 base.toFinset := rf_append rfe_2_0 (rf_append rfe_2_1 (rf_append rfe_2_2 (rfe_2_3)))
  have chk_e_3_0 : JL_3_0.all (sJ 31359933 9699493 ones_lit_3_0 21660440 RL_lit_3_0) = true := by
    rw [JL_3_0_eq, JL_3_0_lit]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨item_e_3_0_g0, item_e_3_0_g1⟩
  have rok_3_0 : rok (31359933, 8) = true := by decide +kernel
  have rfe_3_0 : RF mm TT true [(31359933, 8)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [14057901, 31359904, 31359005] 31359933 8 0 9699493 21660440 ones_lit_3_0 RL_lit_3_0 bz_lit_3_0
      (rf_append (rf_append (rf0) rf1) rf2) rok_3_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      chk_e_3_0
  have rf3 : RF mm TT true RL3 base.toFinset := rfe_3_0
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
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803813 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hM, _, hs, hR⟩
  exact PEqualNP.Outside.V_meta_123738__k10.Inf.lowR C.size (by omega) (PEqualNP.Outside.V_meta_123738__k10.Inf.bridge C hM hR)

end PEqualNP.Outside.V_meta_123738__k10

theorem PEqualNP.Outside.V_meta_123738__k10 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803813 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803813 (5 * i.val + j.val)) C →
  10 ≤ C.size) :=
  ⟨PEqualNP.Outside.V_meta_123738__k10.sup_main, fun C h1 h2 h3 => by
    by_contra h
    exact PEqualNP.Outside.V_meta_123738__k10.inf_main ⟨C, h1, h2, by omega, h3⟩⟩
