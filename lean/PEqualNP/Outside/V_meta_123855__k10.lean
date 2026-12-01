import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123855__k10

namespace Sup

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.and, [7, 11]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.and, [6, 13]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.or, [12, 17]⟩, ⟨GateOp.or, [14, 18]⟩], 19⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16029826 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.V_meta_123855__k10.Sup.C0, PEqualNP.Outside.V_meta_123855__k10.Sup.m0, PEqualNP.Outside.V_meta_123855__k10.Sup.r0, by decide, ?_⟩
  intro u v
  rw [PEqualNP.Outside.V_meta_123855__k10.Sup.eval_eq_outM u v]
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

def TAB : ℕ := 16029826
def AF (i : Fin 5) (j : Fin 5) : Bool := Nat.testBit TAB (5 * i.val + j.val)
def mm : ℕ := 2 ^ 25 - 1
def TT : ℕ := TAB
def ones : List ℕ := (List.range 25).filter fun p => TAB.testBit p
def zers : ℕ := mm ^^^ TT
def xs : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]
def base : List ℕ := xs ++ [0, mm]

def RL0 : List (ℕ × ℕ) := [(327690, 3), (168960, 3), (101376, 3), (393600, 3), (164000, 3), (405504, 3), (98307, 3), (337920, 3), (198, 3), (439309, 4), (372064, 4)]
def RL1 : List (ℕ × ℕ) := [(28114970, 5), (23069398, 5), (22729728, 5), (473102, 6), (236768, 6), (473536, 6), (236551, 6), (15153152, 5), (14070784, 5), (7576576, 5), (371723, 4), (439712, 4)]
def RL2 : List (ℕ × ℕ) := [(31388672, 6), (32440350, 6), (31458270, 6), (507360, 7), (506895, 7), (236775, 7), (15153166, 7), (7576583, 7), (15153600, 7)]
def RL3 : List (ℕ × ℕ) := [(777975, 7), (32441310, 7), (31488990, 7), (507375, 8), (16235535, 8)]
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
def ones_lit_0_1 : List ℕ := [12, 15]
def RL_lit_0_1 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_1 : List ℕ := [5120, 163840, 33792, 135168, 0, 168960]
def EJ_0_1 := exN 168960 36864 ones_lit_0_1 132096 RL_lit_0_1 0
  ((jobs0N ones_lit_0_1 132096 168960 RL_lit_0_1 bz_lit_0_1 3).filter
    fun j => !(skipJ 168960 36864 ones_lit_0_1 132096 RL_lit_0_1 j))
def ones_lit_0_2 : List ℕ := [11, 15]
def RL_lit_0_2 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_2 : List ℕ := [3072, 98304, 33792, 67584, 0, 101376]
def EJ_0_2 := exN 101376 34816 ones_lit_0_2 66560 RL_lit_0_2 0
  ((jobs0N ones_lit_0_2 66560 101376 RL_lit_0_2 bz_lit_0_2 3).filter
    fun j => !(skipJ 101376 34816 ones_lit_0_2 66560 RL_lit_0_2 j))
def ones_lit_0_3 : List ℕ := [7, 18]
def RL_lit_0_3 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_3 : List ℕ := [384, 393216, 131200, 262400, 0, 393600]
def EJ_0_3 := exN 393600 262272 ones_lit_0_3 131328 RL_lit_0_3 0
  ((jobs0N ones_lit_0_3 131328 393600 RL_lit_0_3 bz_lit_0_3 3).filter
    fun j => !(skipJ 393600 262272 ones_lit_0_3 131328 RL_lit_0_3 j))
def ones_lit_0_4 : List ℕ := [7, 15]
def RL_lit_0_4 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_4 : List ℕ := [160, 163840, 32800, 131200, 0, 164000]
def EJ_0_4 := exN 164000 32896 ones_lit_0_4 131104 RL_lit_0_4 0
  ((jobs0N ones_lit_0_4 131104 164000 RL_lit_0_4 bz_lit_0_4 3).filter
    fun j => !(skipJ 164000 32896 ones_lit_0_4 131104 RL_lit_0_4 j))
def ones_lit_0_5 : List ℕ := [12, 18]
def RL_lit_0_5 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_5 : List ℕ := [12288, 393216, 135168, 270336, 0, 405504]
def EJ_0_5 := exN 405504 266240 ones_lit_0_5 139264 RL_lit_0_5 0
  ((jobs0N ones_lit_0_5 139264 405504 RL_lit_0_5 bz_lit_0_5 3).filter
    fun j => !(skipJ 405504 266240 ones_lit_0_5 139264 RL_lit_0_5 j))
def ones_lit_0_6 : List ℕ := [1, 15]
def RL_lit_0_6 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_6 : List ℕ := [3, 98304, 32769, 65538, 0, 98307]
def EJ_0_6 := exN 98307 32770 ones_lit_0_6 65537 RL_lit_0_6 0
  ((jobs0N ones_lit_0_6 65537 98307 RL_lit_0_6 bz_lit_0_6 3).filter
    fun j => !(skipJ 98307 32770 ones_lit_0_6 65537 RL_lit_0_6 j))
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
def ones_lit_0_9 : List ℕ := [12, 15, 18]
def RL_lit_0_9 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_9 : List ℕ := [13, 13312, 425984, 33793, 135172, 270344, 0, 439309]
def EJ_0_9 := exN 439309 299008 ones_lit_0_9 140301 RL_lit_0_9 0
  ((jobs0N ones_lit_0_9 140301 439309 RL_lit_0_9 bz_lit_0_9 4).filter
    fun j => !(skipJ 439309 299008 ones_lit_0_9 140301 RL_lit_0_9 j))
def ones_lit_0_10 : List ℕ := [11, 15, 18]
def RL_lit_0_10 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_10 : List ℕ := [352, 11264, 360448, 33824, 67648, 270592, 0, 372064]
def EJ_0_10 := exN 372064 296960 ones_lit_0_10 75104 RL_lit_0_10 0
  ((jobs0N ones_lit_0_10 75104 372064 RL_lit_0_10 bz_lit_0_10 4).filter
    fun j => !(skipJ 372064 296960 ones_lit_0_10 75104 RL_lit_0_10 j))
def ones_lit_1_0 : List ℕ := [1, 18, 21, 23]
def RL_lit_1_0 : List (ℕ × ℕ) := [(327690, 3)]
def bz_lit_1_0 : List ℕ := [26, 851968, 27262976, 2162690, 8650760, 17301520, 0, 28114970]
def EJ_1_0 := exN 28114970 10747906 ones_lit_1_0 17367064 RL_lit_1_0 0
  ((jobs0N ones_lit_1_0 17367064 28114970 RL_lit_1_0 bz_lit_1_0 5).filter
    fun j => !(skipJ 28114970 10747906 ones_lit_1_0 17367064 RL_lit_1_0 j))
def ones_lit_1_1 : List ℕ := [1, 7, 21, 22]
def RL_lit_1_1 : List (ℕ × ℕ) := [(198, 3)]
def bz_lit_1_1 : List ℕ := [22, 704, 23068672, 2097218, 4194436, 16777744, 0, 23069398]
def EJ_1_1 := exN 23069398 6291586 ones_lit_1_1 16777812 RL_lit_1_1 0
  ((jobs0N ones_lit_1_1 16777812 23069398 RL_lit_1_1 bz_lit_1_1 5).filter
    fun j => !(skipJ 23069398 6291586 ones_lit_1_1 16777812 RL_lit_1_1 j))
def ones_lit_1_2 : List ℕ := [12, 15, 20, 22]
def RL_lit_1_2 : List (ℕ × ℕ) := [(168960, 3)]
def bz_lit_1_2 : List ℕ := [21504, 688128, 22020096, 1082368, 4329472, 17317888, 0, 22729728]
def EJ_1_2 := exN 22729728 5279744 ones_lit_1_2 17449984 RL_lit_1_2 0
  ((jobs0N ones_lit_1_2 17449984 22729728 RL_lit_1_2 bz_lit_1_2 5).filter
    fun j => !(skipJ 22729728 5279744 ones_lit_1_2 17449984 RL_lit_1_2 j))
def ones_lit_1_3 : List ℕ := [1, 11, 12, 18]
def RL_lit_1_3 : List (ℕ × ℕ) := [(327690, 3), (405504, 3), (337920, 3)]
def bz_lit_1_3 : List ℕ := [14, 14336, 458752, 67586, 135172, 270344, 0, 473102]
def EJ_1_3 := exN 473102 268290 ones_lit_1_3 204812 RL_lit_1_3 0
  ((jobs0N ones_lit_1_3 204812 473102 RL_lit_1_3 bz_lit_1_3 6).filter
    fun j => !(skipJ 473102 268290 ones_lit_1_3 204812 RL_lit_1_3 j))
def ones_lit_1_4 : List ℕ := [7, 11, 12, 15]
def RL_lit_1_4 : List (ℕ × ℕ) := [(168960, 3), (101376, 3), (164000, 3)]
def bz_lit_1_4 : List ℕ := [224, 7168, 229376, 33824, 67648, 135296, 0, 236768]
def EJ_1_4 := exN 236768 39040 ones_lit_1_4 197728 RL_lit_1_4 0
  ((jobs0N ones_lit_1_4 197728 236768 RL_lit_1_4 bz_lit_1_4 6).filter
    fun j => !(skipJ 236768 39040 ones_lit_1_4 197728 RL_lit_1_4 j))
def ones_lit_1_5 : List ℕ := [7, 11, 12, 18]
def RL_lit_1_5 : List (ℕ × ℕ) := [(393600, 3), (405504, 3), (337920, 3)]
def bz_lit_1_5 : List ℕ := [448, 14336, 458752, 67648, 135296, 270592, 0, 473536]
def EJ_1_5 := exN 473536 268416 ones_lit_1_5 205120 RL_lit_1_5 0
  ((jobs0N ones_lit_1_5 205120 473536 RL_lit_1_5 bz_lit_1_5 6).filter
    fun j => !(skipJ 473536 268416 ones_lit_1_5 205120 RL_lit_1_5 j))
def ones_lit_1_6 : List ℕ := [1, 11, 12, 15]
def RL_lit_1_6 : List (ℕ × ℕ) := [(168960, 3), (101376, 3), (98307, 3)]
def bz_lit_1_6 : List ℕ := [7, 7168, 229376, 33793, 67586, 135172, 0, 236551]
def EJ_1_6 := exN 236551 38914 ones_lit_1_6 197637 RL_lit_1_6 0
  ((jobs0N ones_lit_1_6 197637 236551 RL_lit_1_6 bz_lit_1_6 6).filter
    fun j => !(skipJ 236551 38914 ones_lit_1_6 197637 RL_lit_1_6 j))
def ones_lit_1_7 : List ℕ := [11, 12, 18, 21, 22, 23]
def RL_lit_1_7 : List (ℕ × ℕ) := [(405504, 3), (337920, 3)]
def bz_lit_1_7 : List ℕ := [14336, 458752, 14680064, 2164736, 4329472, 8658944, 0, 15153152]
def EJ_1_7 := exN 15153152 14948352 ones_lit_1_7 204800 RL_lit_1_7 0
  ((jobs0N ones_lit_1_7 204800 15153152 RL_lit_1_7 bz_lit_1_7 5).filter
    fun j => !(skipJ 15153152 14948352 ones_lit_1_7 204800 RL_lit_1_7 j))
def ones_lit_1_8 : List ℕ := [12, 15, 18, 20, 22, 23]
def RL_lit_1_8 : List (ℕ × ℕ) := [(168960, 3), (405504, 3)]
def bz_lit_1_8 : List ℕ := [13312, 425984, 13631488, 1082368, 4329472, 8658944, 0, 14070784]
def EJ_1_8 := exN 14070784 13930496 ones_lit_1_8 140288 RL_lit_1_8 0
  ((jobs0N ones_lit_1_8 140288 14070784 RL_lit_1_8 bz_lit_1_8 5).filter
    fun j => !(skipJ 14070784 13930496 ones_lit_1_8 140288 RL_lit_1_8 j))
def ones_lit_1_9 : List ℕ := [11, 12, 15, 20, 21, 22]
def RL_lit_1_9 : List (ℕ × ℕ) := [(168960, 3), (101376, 3)]
def bz_lit_1_9 : List ℕ := [7168, 229376, 7340032, 1082368, 2164736, 4329472, 0, 7576576]
def EJ_1_9 := exN 7576576 7378944 ones_lit_1_9 197632 RL_lit_1_9 0
  ((jobs0N ones_lit_1_9 197632 7576576 RL_lit_1_9 bz_lit_1_9 5).filter
    fun j => !(skipJ 7576576 7378944 ones_lit_1_9 197632 RL_lit_1_9 j))
def ones_lit_1_10 : List ℕ := [1, 11, 15, 18]
def RL_lit_1_10 : List (ℕ × ℕ) := [(327690, 3)]
def bz_lit_1_10 : List ℕ := [11, 11264, 360448, 33793, 67586, 270344, 0, 371723]
def EJ_1_10 := exN 371723 296962 ones_lit_1_10 74761 RL_lit_1_10 0
  ((jobs0N ones_lit_1_10 74761 371723 RL_lit_1_10 bz_lit_1_10 4).filter
    fun j => !(skipJ 371723 296962 ones_lit_1_10 74761 RL_lit_1_10 j))
def ones_lit_1_11 : List ℕ := [7, 12, 15, 18]
def RL_lit_1_11 : List (ℕ × ℕ) := [(168960, 3)]
def bz_lit_1_11 : List ℕ := [416, 13312, 425984, 33824, 135296, 270592, 0, 439712]
def EJ_1_11 := exN 439712 299136 ones_lit_1_11 140576 RL_lit_1_11 0
  ((jobs0N ones_lit_1_11 140576 439712 RL_lit_1_11 bz_lit_1_11 4).filter
    fun j => !(skipJ 439712 299136 ones_lit_1_11 140576 RL_lit_1_11 j))
def ones_lit_2_0 : List ℕ := [12, 15, 18, 20, 22, 23]
def RL_lit_2_0 : List (ℕ × ℕ) := [(22729728, 5), (14070784, 5)]
def bz_lit_2_0 : List ℕ := [29696, 950272, 30408704, 1082368, 4329472, 8658944, 17317888, 0, 31388672]
def EJ_2_0 := exN 31388672 13930496 ones_lit_2_0 17458176 RL_lit_2_0 0
  ((jobs0N ones_lit_2_0 17458176 31388672 RL_lit_2_0 bz_lit_2_0 6).filter
    fun j => !(skipJ 31388672 13930496 ones_lit_2_0 17458176 RL_lit_2_0 j))
def ones_lit_2_1 : List ℕ := [1, 18, 21, 22, 23]
def RL_lit_2_1 : List (ℕ × ℕ) := [(28114970, 5)]
def bz_lit_2_1 : List ℕ := [30, 983040, 31457280, 2162690, 4325380, 8650760, 17301520, 0, 32440350]
def EJ_2_1 := exN 32440350 14942210 ones_lit_2_1 17498140 RL_lit_2_1 0
  ((jobs0N ones_lit_2_1 17498140 32440350 RL_lit_2_1 bz_lit_2_1 6).filter
    fun j => !(skipJ 32440350 14942210 ones_lit_2_1 17498140 RL_lit_2_1 j))
def ones_lit_2_2 : List ℕ := [1, 7, 21, 22, 23]
def RL_lit_2_2 : List (ℕ × ℕ) := [(23069398, 5)]
def bz_lit_2_2 : List ℕ := [30, 960, 31457280, 2097218, 4194436, 8388872, 16777744, 0, 31458270]
def EJ_2_2 := exN 31458270 14680194 ones_lit_2_2 16778076 RL_lit_2_2 0
  ((jobs0N ones_lit_2_2 16778076 31458270 RL_lit_2_2 bz_lit_2_2 6).filter
    fun j => !(skipJ 31458270 14680194 ones_lit_2_2 16778076 RL_lit_2_2 j))
def ones_lit_2_3 : List ℕ := [7, 11, 12, 15, 18]
def RL_lit_2_3 : List (ℕ × ℕ) := [(372064, 4), (236768, 6), (473536, 6), (439712, 4)]
def bz_lit_2_3 : List ℕ := [480, 15360, 491520, 33824, 67648, 135296, 270592, 0, 507360]
def EJ_2_3 := exN 507360 301184 ones_lit_2_3 206176 RL_lit_2_3 0
  ((jobs0N ones_lit_2_3 206176 507360 RL_lit_2_3 bz_lit_2_3 7).filter
    fun j => !(skipJ 507360 301184 ones_lit_2_3 206176 RL_lit_2_3 j))
def ones_lit_2_4 : List ℕ := [1, 11, 12, 15, 18]
def RL_lit_2_4 : List (ℕ × ℕ) := [(439309, 4), (473102, 6), (236551, 6), (371723, 4)]
def bz_lit_2_4 : List ℕ := [15, 15360, 491520, 33793, 67586, 135172, 270344, 0, 506895]
def EJ_2_4 := exN 506895 301058 ones_lit_2_4 205837 RL_lit_2_4 0
  ((jobs0N ones_lit_2_4 205837 506895 RL_lit_2_4 bz_lit_2_4 7).filter
    fun j => !(skipJ 506895 301058 ones_lit_2_4 205837 RL_lit_2_4 j))
def ones_lit_2_5 : List ℕ := [1, 7, 11, 12, 15]
def RL_lit_2_5 : List (ℕ × ℕ) := [(236768, 6), (236551, 6)]
def bz_lit_2_5 : List ℕ := [7, 224, 7168, 229376, 33825, 67650, 135300, 0, 236775]
def EJ_2_5 := exN 236775 39042 ones_lit_2_5 197733 RL_lit_2_5 0
  ((jobs0N ones_lit_2_5 197733 236775 RL_lit_2_5 bz_lit_2_5 7).filter
    fun j => !(skipJ 236775 39042 ones_lit_2_5 197733 RL_lit_2_5 j))
def ones_lit_2_6 : List ℕ := [1, 11, 12, 18, 21, 22, 23]
def RL_lit_2_6 : List (ℕ × ℕ) := [(473102, 6), (15153152, 5)]
def bz_lit_2_6 : List ℕ := [14, 14336, 458752, 14680064, 2164738, 4329476, 8658952, 0, 15153166]
def EJ_2_6 := exN 15153166 14948354 ones_lit_2_6 204812 RL_lit_2_6 0
  ((jobs0N ones_lit_2_6 204812 15153166 RL_lit_2_6 bz_lit_2_6 7).filter
    fun j => !(skipJ 15153166 14948354 ones_lit_2_6 204812 RL_lit_2_6 j))
def ones_lit_2_7 : List ℕ := [1, 11, 12, 15, 20, 21, 22]
def RL_lit_2_7 : List (ℕ × ℕ) := [(236551, 6), (7576576, 5)]
def bz_lit_2_7 : List ℕ := [7, 7168, 229376, 7340032, 1082369, 2164738, 4329476, 0, 7576583]
def EJ_2_7 := exN 7576583 7378946 ones_lit_2_7 197637 RL_lit_2_7 0
  ((jobs0N ones_lit_2_7 197637 7576583 RL_lit_2_7 bz_lit_2_7 7).filter
    fun j => !(skipJ 7576583 7378946 ones_lit_2_7 197637 RL_lit_2_7 j))
def ones_lit_2_8 : List ℕ := [7, 11, 12, 18, 21, 22, 23]
def RL_lit_2_8 : List (ℕ × ℕ) := [(473536, 6), (15153152, 5)]
def bz_lit_2_8 : List ℕ := [448, 14336, 458752, 14680064, 2164800, 4329600, 8659200, 0, 15153600]
def EJ_2_8 := exN 15153600 14948480 ones_lit_2_8 205120 RL_lit_2_8 0
  ((jobs0N ones_lit_2_8 205120 15153600 RL_lit_2_8 bz_lit_2_8 7).filter
    fun j => !(skipJ 15153600 14948480 ones_lit_2_8 205120 RL_lit_2_8 j))
def ones_lit_3_0 : List ℕ := [1, 7, 11, 12, 15]
def RL_lit_3_0 : List (ℕ × ℕ) := [(236775, 7)]
def bz_lit_3_0 : List ℕ := [23, 736, 23552, 753664, 33825, 67650, 135300, 541200, 0, 777975]
def EJ_3_0 := exN 777975 39042 ones_lit_3_0 738933 RL_lit_3_0 0
  ((jobs0N ones_lit_3_0 738933 777975 RL_lit_3_0 bz_lit_3_0 7).filter
    fun j => !(skipJ 777975 39042 ones_lit_3_0 738933 RL_lit_3_0 j))
def ones_lit_3_1 : List ℕ := [1, 7, 18, 21, 22, 23]
def RL_lit_3_1 : List (ℕ × ℕ) := [(32440350, 6), (31458270, 6)]
def bz_lit_3_1 : List ℕ := [30, 960, 983040, 31457280, 2162754, 4325508, 8651016, 17302032, 0, 32441310]
def EJ_3_1 := exN 32441310 14942338 ones_lit_3_1 17498972 RL_lit_3_1 0
  ((jobs0N ones_lit_3_1 17498972 32441310 RL_lit_3_1 bz_lit_3_1 7).filter
    fun j => !(skipJ 32441310 14942338 ones_lit_3_1 17498972 RL_lit_3_1 j))
def ones_lit_3_2 : List ℕ := [1, 7, 11, 12, 21, 22, 23]
def RL_lit_3_2 : List (ℕ × ℕ) := [(31458270, 6)]
def bz_lit_3_2 : List ℕ := [30, 960, 30720, 31457280, 2099266, 4198532, 8397064, 16794128, 0, 31488990]
def EJ_3_2 := exN 31488990 14686338 ones_lit_3_2 16802652 RL_lit_3_2 0
  ((jobs0N ones_lit_3_2 16802652 31488990 RL_lit_3_2 bz_lit_3_2 7).filter
    fun j => !(skipJ 31488990 14686338 ones_lit_3_2 16802652 RL_lit_3_2 j))
def ones_lit_3_3 : List ℕ := [1, 7, 11, 12, 15, 18]
def RL_lit_3_3 : List (ℕ × ℕ) := [(507360, 7), (506895, 7)]
def bz_lit_3_3 : List ℕ := [15, 480, 15360, 491520, 33825, 67650, 135300, 270600, 0, 507375]
def EJ_3_3 := exN 507375 301186 ones_lit_3_3 206189 RL_lit_3_3 0
  ((jobs0N ones_lit_3_3 206189 507375 RL_lit_3_3 bz_lit_3_3 8).filter
    fun j => !(skipJ 507375 301186 ones_lit_3_3 206189 RL_lit_3_3 j))
def ones_lit_3_4 : List ℕ := [1, 11, 12, 15, 18, 20, 21, 22, 23]
def RL_lit_3_4 : List (ℕ × ℕ) := [(506895, 7), (15153166, 7), (7576583, 7)]
def bz_lit_3_4 : List ℕ := [15, 15360, 491520, 15728640, 1082369, 2164738, 4329476, 8658952, 0, 16235535]
def JL_3_4 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_3_4 205837 16235535 RL_lit_3_4 bz_lit_3_4 8).filter
    fun j => !(skipJ 16235535 16029698 ones_lit_3_4 205837 RL_lit_3_4 j)
def JL_3_4_g0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 1, [15, 15360, 491520, 2164738, 4329476], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_4.map fun _ => 0))]
def JL_3_4_g1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 2, [15, 15360, 491520, 2164738, 4329476], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_4.map fun _ => 0)), (7, 3, [15, 15360, 491520, 2164738, 4329476], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_4.map fun _ => 0))]
def JL_3_4_lit : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (JL_3_4_g0 ++ JL_3_4_g1)
set_option maxHeartbeats 0 in
theorem JL_3_4_eq : JL_3_4 = JL_3_4_lit := eq_of_jobsEq (by decide +kernel)
def mm_lit : ℕ := 33554431
def zers_lit_r : ℕ := 17524605
def ones_lit_r : List ℕ := [1, 7, 11, 12, 15, 18, 20, 21, 22, 23]
def RR_lit_r : List (ℕ × ℕ) := [(327690, 3), (168960, 3), (101376, 3), (393600, 3), (164000, 3), (405504, 3), (98307, 3), (337920, 3), (198, 3), (439309, 4), (372064, 4), (28114970, 5), (23069398, 5), (22729728, 5), (473102, 6), (236768, 6), (473536, 6), (236551, 6), (15153152, 5), (14070784, 5), (7576576, 5), (371723, 4), (439712, 4), (31388672, 6), (32440350, 6), (31458270, 6), (507360, 7), (506895, 7), (236775, 7), (15153166, 7), (7576583, 7), (15153600, 7), (777975, 7), (32441310, 7), (31488990, 7), (507375, 8), (16235535, 8)]
def base_lit_r : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416, 0, 33554431]
def J0L : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_r zers_lit_r mm_lit RR_lit_r base_lit_r (10)).filter
    fun j => !(skipJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r j)
def J0L_g0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 1, [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 1, [31, 992, 31744, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [31, 992, 31744, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 1, [31, 992, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 2, [31, 992, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g2 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 1, [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g3 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 2, [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g4 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 1, [992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g5 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 2, [992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g6 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 0, [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g7 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 1, [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_lit : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (J0L_g0 ++ (J0L_g1 ++ (J0L_g2 ++ (J0L_g3 ++ (J0L_g4 ++ (J0L_g5 ++ (J0L_g6 ++ J0L_g7)))))))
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
theorem item_e_0_0 : EJ_0_0.all (sJ 327690 262146 ones_lit_0_0 65544 RL_lit_0_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_1 : EJ_0_1.all (sJ 168960 36864 ones_lit_0_1 132096 RL_lit_0_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_2 : EJ_0_2.all (sJ 101376 34816 ones_lit_0_2 66560 RL_lit_0_2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_3 : EJ_0_3.all (sJ 393600 262272 ones_lit_0_3 131328 RL_lit_0_3) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_4 : EJ_0_4.all (sJ 164000 32896 ones_lit_0_4 131104 RL_lit_0_4) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_5 : EJ_0_5.all (sJ 405504 266240 ones_lit_0_5 139264 RL_lit_0_5) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_6 : EJ_0_6.all (sJ 98307 32770 ones_lit_0_6 65537 RL_lit_0_6) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_7 : EJ_0_7.all (sJ 337920 264192 ones_lit_0_7 73728 RL_lit_0_7) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_8 : EJ_0_8.all (sJ 198 130 ones_lit_0_8 68 RL_lit_0_8) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_9 : EJ_0_9.all (sJ 439309 299008 ones_lit_0_9 140301 RL_lit_0_9) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_10 : EJ_0_10.all (sJ 372064 296960 ones_lit_0_10 75104 RL_lit_0_10) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_0 : EJ_1_0.all (sJ 28114970 10747906 ones_lit_1_0 17367064 RL_lit_1_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_1 : EJ_1_1.all (sJ 23069398 6291586 ones_lit_1_1 16777812 RL_lit_1_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_2 : EJ_1_2.all (sJ 22729728 5279744 ones_lit_1_2 17449984 RL_lit_1_2) = true := by decide +kernel

def TR_item_e_1_3 : List ℕ := [14580437716519104,21867129852512496,7440520563237985,14579663069537377,7289831621712386,360770741629903969,7289843681544289,7439342266976448,7326629432243905,14578093308119377,14615669929190497,15403132460934338,353632765192391902,7440137509262114,346493231266070211,10822541271962306,3759614245325042,346342933742340193,14617227290167297,14579654872449072,7328186711387233,124062545191718686,3647264040442370,360807527042334910,11047068925535330,3797549503423539,14466941701670686,350100171133756656,10971920270734896,7289831534114307,18036321425925362,14542102840854672,14578497001640738,349875618423570674,346418861162112146,14618009962580112,368098911903762672,3683666482819870,14540529171539041,7366170932536465,240290520643681,7289456590536386,357164564176807010,346419790432183538,7215852855956065,10822417524837598,346419256830211777,116322504267221186,371779051684775038,14579664000732382,353632765277334722,678108165219247106,371603399766885899,353633556103908574,14579664000732382,678266653286458562,25261257106409676,679317897252405073,3872722916239883,18149617546753538,18036716838769155,15639484374042914,678108952222898832,15403515685670411,14578089399784273,14504909659914337,115571060991599760,678107781992761537,14579664004233409,678182139989959874,679310070523804897,3872722745476609,681789096038615233,14579650965022955,14279079832012897,3796783096020496,347470863297822910,7291494642373491,94756068575138305,349911538567272670,14588362766766912,7329352691368126,349886486083553089,15403122185191250,10971928170538177,7290628603403088,14578089315752784,371516428207526448,349875618423575282,678258067622086706,678107382503915713,15854384086715628,150301897855824,14616049202675810,350137867253930641,360846254499969026,14504518362876146,151871490307680,678294082507622594,14580058654468619,116848533808466112,3871652099466384,346342933659617475,11049017837055075,7289835611858209,14504510126863969,360920240210921662,353594418170199553,10822435273507009,7214686788086833,11086618535313409,349911522555674112,371555945204203347,14576532035291326,371781383565625534,346494022390333538,14278677676111875,14580445824695810,14576532035733794,678108960460237923,93631146865146145,678258079937616386,371554379858884801,351828492095624019,346304967910841235,14277893760695856,18187405825425506,681715121266575168,7440120990351553,7289835611862531,25250216917612129,7448711193446590,364304477040450145,7289930311456894,94680923741945953,14576540108498017,371780600807835838,8200155412150273,364565155769173827,346418836828342273,14279083739007123,7254236651770370,94680820889187843,21773981717549569,346380106415519280,349884219333745392,7254207987632641,21793151299101842,10821642836714592,7327408197225598,14279075839190017,371517214831630850,14578093309003968,10972315599971426,353557237218522626,14504110594242243,7365751056746497,21793558519208450,189448066713842,7365768210888194,681865806388253282,21793155165407436,7364972418287858,678182523216021600,371516436489545953,371516807483689056,7327004378213234,678294074269408080,10858815677113650,681750744897955009,7290218796328242,10858432462672704,93630775690119408,7214695023209570,7365856630524097,678258947843381374,678107125784070337,7301580799887666,22620118385904862,14277518478232798,7365905552885858,76816094746750,7374345001059454,7364984518803649,678182922748625088,14278301317417153,14578872071758946,151962112051390,116848624940699422,26073190174]
set_option maxHeartbeats 0 in
theorem item_e_1_3_chk : chkJobsTN 473102 268290 ones_lit_1_3 204812 RL_lit_1_3 false EJ_1_3 (decR (unp9 TR_item_e_1_3)) = true := by decide +kernel
theorem item_e_1_3 : EJ_1_3.all (sJ 473102 268290 ones_lit_1_3 204812 RL_lit_1_3) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_3_chk

def TR_item_e_1_4 : List ℕ := [7289847884915808,7326621153340560,11049034145393955,678563318574572641,7214686788078151,10973509994889361,353743908911953969,21719188629365953,116322504222975073,371520394785138000,7252259164692290,11086618535313409,349911522555674112,371555945204203347,43883008652326654,371781383565662974,678488173824983137,346724112670636519,7290626737946161,57560889139504225,187886421061445,371573565449315617,349874341327978057,349953069404312400,10933602252820993,371553996552413040,7291413315560546,57560905533680929,346724116318434822,346269371082951315,21905485196097025,43883049845681374,371781383565662974,14693538061633585,678108560927616290,7289832309996492,25514393807536225,7296973953094464,357127004035256976,3608126117434176,57598477777595614,346343320873626918,349874742921592467,7477693362487393,114307184738640,44183558428664929,346724112284467395,7440120945681651,188652950936065,21904714498665598,7477293957710065,368098911818827875,37270245918394515,14618405460377187,7442069858062946,7293084620930882,371743032638195905,14578892458748976,37270233562609251,14429365462236673,22026788149418497,14654807776641361,679393824503178480,11086594159953516,678491304855708769,18186610964908523,347554618170619488,11084772775634064,14541699317217406,36969692193442032,357201481192401118,14579654830899027,678491304772110530,346417299680938475,350025809100832610,18036708684604560,354768514001598146,357176399056257265,357239713435863649,21718401881426067,371516440482349297,3608529848451362,25325362007959294,18048111417423505,678371951965354275,25286599452506603,15185485244381186,678863897649432770,22925395288112071,371553597186960675,86418041978000211,14578500994919722,22925394049517762,86424385280753955,349887317764644682,86418833017388881,678144172076679370,25250217947413451,346530812183820649,353668772135651475,14580453982164529,25286211757689024,678146516528449731,86416851574997963,678494439965938282,14430559812896271,14465755504143600,25261289678850385,18036317349070945,7214694983368898,10858836018097248,371603432340223585,14578101589681392,7452734592762049,11084764876725073,346343732808450242,7366545875248129,10821634682102785,7477693404540194,7365767407552706,21868699360011361,14579655042770017,14579255297821010,346342925631071234,25249438578631779,7215852813507169,10896779516618017,86418037729502305,7289831539519302,14579663026203793,14654012914796738,353568692864729233,360847040044709378,7479258920119584,263023182277969,21869078679069890,21718422391799857,7451984452239219,263422757366883,25250221207840510,346454877462313201,25363709068525104,346455652066375728,21829565589433635,14691589151441090,353557212674172000,346379731512625345,7290231195018337,10896775523818035,353558778187972851,7290614336150115,360883446607314433,21716844348810433,7290614504236033,14540908319890558,678333212158878962,7404497397458407,353560832714847745,14540908319843571,10823192213842994,21871165692570819,350026979074389504,346379731385214048,7329352653324147,678182938972485168,21832288978923463,346496476277767683,73039129614001395,25286599274250337,77542960992819,21717631270315774,14888036938439806,57565703660563198,678183705421480134,678332463032116711,151154893081067,8422457680476670,44183546452915966,44183554437630049,678181365816735745,115272125781461579,115276087235690310,7368229369552714,73039137597858817,14884906338072770,7595865370487904,5381953]
set_option maxHeartbeats 0 in
theorem item_e_1_4_chk : chkJobsTN 236768 39040 ones_lit_1_4 197728 RL_lit_1_4 false EJ_1_4 (decR (unp9 TR_item_e_1_4)) = true := by decide +kernel
theorem item_e_1_4 : EJ_1_4.all (sJ 236768 39040 ones_lit_1_4 197728 RL_lit_1_4) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_4_chk

def TR_item_e_1_5 : List ℕ := [7289831662405824,21829565718153408,7365367661700193,7366558276159585,14503743758813378,360770725237515361,21869482117801249,10822425509127360,14540525307901537,14578109614688401,14616444533253217,44183570870716610,353631982349704318,21869494604518178,353707127055908547,25324694841659906,3759614245325040,353557237218527329,21642861592028257,353556849748405443,367985420092592640,7289955367116574,678107382714510433,353593635582700135,349876685728557891,346380913802580816,10823591590013760,21719572024840993,76327123603971,18110679212565601,10822800836703937,367984625189151938,18111466090589520,14578884218299489,7290614337034754,368022976158606481,678563318742248545,346454872099062343,678108564919968961,14578480735341330,349873954045830241,350136952555028304,11086618535313459,678563322861141504,346724112670636615,18035542917103152,86416480368543938,681976208357144080,681789887120886343,7364984867371591,86422787104725602,346530054469395558,57565638432442707,14468132441617926,371573194477741057,350137347880702537,357088673954861570,43882967504111856,371520394825849488,7326629305721952,114290876851345,346724112366361342,10934351810122611,679093249714444800,678106995242150124,14503728354639084,346724112670636225,93630368303248944,43882983609946957,346492444516766352,21868324293058371,349911567781190398,10933577199337299,349911527450425394,14540900251714657,3720843231515136,57598461470169310,346343325035871750,14503719256929794,346727243312538913,7289048777656467,21904743586941025,353633535845260030,357125439546832899,349876318627528801,346494413597161057,681941350753201443,7252275470313234,353707502380360801,7291417647674977,21648104188259137,21717619209884497,357201366065980513,10822476042141795,678181377532455985,7326637460334155,25251004052619409,679393824504072483,681978902614918764,14580454330055243,25401297751197890,93630384352811616,681977081231036945,681865806387834443,21869494867704395,86421254204063427,353668887134060838,93643768485071091,21682028232341105,14616841942946448,14690826863350320,346505844867139874,93630376329150097,353941143138989681,7366533645542451,346493243537800705,8497602303049825,57560901411695907,21869494613876550,57561667820430435,57574248777031501,7254236651770385,86454823523558691,7441702813384813,123235845482769697,678144963072259920,371529005122143847,7289889542775934,679092463867120176,3644911945019627,678334093777623166,7290243213706759,357125553262126846,7674141212720979,346380506072902755,346342950198853971,346494780514889043,357350856495906864,357125439546832945,57563249645666592,86416472255970822,346732726652785261,14429357223570483,353633144214606337,25288956820076785,357165346863098688,226233566576930,21644052206939281,86419199890400451,227811185376881,347484170140296483,14468113135319137,7441287099383953,7290222957246049,360808305808955906,75935956612897,7440895762099298,18036321814296674,346417308089469265,353633547953811265,44183954139236592,10973498058925250,353556054842752610,136952505561268512,357350856495906920,57561667907134465,346344890593453165,59137371396735123,349875902702546017,681752298269196385,8200154298296082,346530012811149410,3869962793856099,14503719171153022,44183554607536894,58611347046217826,59137351110696771,123235821069410114,86418042325678177,678183706530920550,226233825344082,94755970147793090,86418042325678081,7671010032479334,14503727239889185,22627945967394627,7290606310742782,7671010548234338,679097942583293953,616015533718098]
set_option maxHeartbeats 0 in
theorem item_e_1_5_chk : chkJobsTN 473536 268416 ones_lit_1_5 205120 RL_lit_1_5 false EJ_1_5 (decR (unp9 TR_item_e_1_5)) = true := by decide +kernel
theorem item_e_1_5 : EJ_1_5.all (sJ 473536 268416 ones_lit_1_5 205120 RL_lit_1_5) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_5_chk

def TR_item_e_1_6 : List ℕ := [73114274233525344,114307395761904,7366550163996769,7329377155064929,25326129642808464,3682883684768497,115272842464936035,7289839772909376,21679679916509280,364379238648479331,25249419379413601,10821634597177489,346531594517821728,7326621320979699,347478692032788481,14503731616240369,7224055345133666,18109896538825825,14540901449840641,975336888583294,7326621194019937,116322505197946078,371781399959028862,353556829447234754,7224055345133569,366181530303748656,14540904242989201,357163781334538848,346381681451710512,681864628186754880,7404509628048588,114307184300641,346493634832198753,115571060695213299,364491193480750179,678333999006369600,678116364088985089,678107015583547404,7289832300263425,678859201782134881,21869495708204545,3872722745475363,21875046866592867,7289831534575107,346494806250928272,14285435499500403,371780600779523920,346350076069211475,678867811309638145,678388808345823180,7404497610697740,530260886256362785,7289048778992737,7291417391534640,347028604979724579,350032168709701778,347556966456347331,21754412648087088,7478476119392353,7364996595597120,75939737089778,21716840271946993,357163781376130608,7327032927731521,346342933656516339,11084649636409153,75948189107710,14429748559998049,18036313316448961,21868707514623315,14580062729137443,14576532035291473,18186594657444961,3684057948832080,7402568956085758,7366550121990146,25262047975463426,678221661190404193,75931754121217,346268200887341616,371779035250245171,14317818484359315,14279083737237312,14543277189419522,148724148160752,349986679404447934,14579654830899027,678107753455159490,21791989098399948,351792882814652930,371553596972391315,346455259316140080,681714338507016000,14543252602177729,21793558945632962,346418836619093283,364564760480179490,346454860039226494,86418836880588338,14279083746176842,3797578252472834,21717643710445057,73039129613135043,14579663070063742,678108972734599728,364303320069815243,678144954919864608,86416851574113227,21793530153226762,364564752370679811,14616045000410403,25250229489701616,14578101547214064,7440993225916609,11083866777672528,346343732808450242,7366545960182785,14428582577026561,14692380191714594,7289831747331169,21868695453450337,14579655042770017,14579255297821010,14428965930476546,25249430339094723,7215852813507169,10821634768807201,93631933689209953,7289831535989570,14579663026203793,14654012914796738,346354797074909328,360847040044709570,7441686546214176,10973489693294928,7291417391534593,25400519113633057,115284697556336451,350137347881582705,25249813662025536,368135709674499218,364564768552948515,3759194384252736,368136476039886337,360770350337708592,7440911857631427,346342937734264514,10973098314413569,7253832957373537,21716844350155922,7290222957264578,353595983855625314,112725362161346,14505676064695585,349949881647839329,7440120947017921,371517206930933616,15403515601176673,349949881553665633,21644044051876033,1200758859721872,10820868443656803,346493223322025520,11083866867099838,7253441536002339,346417417743188208,1201162255091955,349913891002793475,346343790815281443,7441001377878529,7290614475933504,72287690118976323,14576515646542658,7215445169749826,21716937947704512,7296965791286494,148732303785792,86416484543612737,93631146855441520,7215477780971618,678107875590827134,678118712245992975,14440299568479183,14278293251260513,14576532035291328,73114282430604290,171620449]
set_option maxHeartbeats 0 in
theorem item_e_1_6_chk : chkJobsTN 236551 38914 ones_lit_1_6 197637 RL_lit_1_6 false EJ_1_6 (decR (unp9 TR_item_e_1_6)) = true := by decide +kernel
theorem item_e_1_6 : EJ_1_6.all (sJ 236551 38914 ones_lit_1_6 197637 RL_lit_1_6) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_6_chk

set_option maxHeartbeats 0 in
theorem item_e_1_7 : EJ_1_7.all (sJ 15153152 14948352 ones_lit_1_7 204800 RL_lit_1_7) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_8 : EJ_1_8.all (sJ 14070784 13930496 ones_lit_1_8 140288 RL_lit_1_8) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_9 : EJ_1_9.all (sJ 7576576 7378944 ones_lit_1_9 197632 RL_lit_1_9) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_10 : EJ_1_10.all (sJ 371723 296962 ones_lit_1_10 74761 RL_lit_1_10) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_11 : EJ_1_11.all (sJ 439712 299136 ones_lit_1_11 140576 RL_lit_1_11) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_2_0 : EJ_2_0.all (sJ 31388672 13930496 ones_lit_2_0 17458176 RL_lit_2_0) = true := by decide +kernel

def TR_item_e_2_1 : List ℕ := [378842657865799488,346511203413571635,360938997821329968,173021965503220272,172983621353347587,349911544679354883,346511206241355838,1219524505048944,349987058514913438,23068291993454400,681751120012961950,349986667134470422,364320710942468976,158555819472210480,353721188155848208,678146532850027153,3645698525303062,679310073707131678,349911522300840214,357106815192725040,348088460342119057,115571452076089152,349911648809252400,14316277239069552,474928]
set_option maxHeartbeats 0 in
theorem item_e_2_1_chk : chkJobsTN 32440350 14942210 ones_lit_2_1 17498140 RL_lit_2_1 false EJ_2_1 (decR (unp9 TR_item_e_2_1)) = true := by decide +kernel
theorem item_e_2_1 : EJ_2_1.all (sJ 32440350 14942210 ones_lit_2_1 17498140 RL_lit_2_1) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_1_chk

def TR_item_e_2_2 : List ℕ := [371628762067113792,346435275058624563,360863070315729456,165808068864035376,165769725563509250,349911536440693250,346435278735663166,468077018093424,349987058514913534,15027803968849728,681751120012962046,349986667134470423,364320719095209840,158555819473095216,353637433072350726,678147315513150097,3645698525303063,678558626229013246,349911522300840215,357106823346452016,348089242250562193,43432494176811840,349911567271982640,14316277239078768,484134]
set_option maxHeartbeats 0 in
theorem item_e_2_2_chk : chkJobsTN 31458270 14680194 ones_lit_2_2 16778076 RL_lit_2_2 false EJ_2_2 (decR (unp9 TR_item_e_2_2)) = true := by decide +kernel
theorem item_e_2_2 : EJ_2_2.all (sJ 31458270 14680194 ones_lit_2_2 16778076 RL_lit_2_2) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_2_chk

def tc_e_2_3_0 : List ℕ := [3690050519383872,32727235004155390,364339322289944209,354244849040761489,357202256051557008,346381684248489840,116623092104017968,37270633050547297,3610121052344977,678144188427090430,86455218853684719,116623214903623782,123836983081837392,371745111541326387,115276087263416833,349912704637288229,678185393071790593,681826260726163983,350137368308395503,37270233479035390,7602127388987955,79188870348339,3720085063779838,369123513184218622,349952263712396113,37270625028783986,681717196263117459,115272076140233199,346343337274982218,357314141492679216,29159335307622910,369198653855528548,681751590166338096,364491173053514223,368672640666550080,678107029128855696,346381680945642447,364416811799132208,7977851128037522,115309623755337214,115310435136463973,357166150335184709,115311592965689905,73339791242231909,346571103432881906,73339716940314628,37270633305351265,678144592334731774,681716678669578863,678144592335136239,681901413924520431,37270624982668239,115311592965689860,364340958170775653,32540848959504816,11010313196149297,7977851128041985,357277281383496190,7977851128527358,37270271524852371,678144963074499410,678109747083854319,357125805788609007,350112817222820401,346605544821668350,10858458184530430,7602127390776001,678144975655389697,357351264493222383,678143809672432177,350138926065236463,3721634439418416,353556863333546494,678189306860720977,371779039455391215,7602127389882003,526693581528546867,116623165981309438,357201378467464702,73340120325109296,349911518520844804,73340108224708465,115276087220958768,73339712468439558,43883362661737008,10860847226491536,115310814552377857,530409597879730282,681751911093388798,357166713461520971,678144954841251696,678494439921292239,73340120154379791,357250785549949488,7217027684485872,349952617127278128,681751549397689778,44184145625727951,115310019225304944,357200962457836048,678445175147991601,10822034214273519,347556970608574345,357125806722894387,116623125212631603,353869129380754993,357351248185772593,678445175317860912,10822017906819567,115276087285129872,115311584769495562,3795205221531754,364309695299188274,115272438640031473,115285480318549829,364414858161855089,353560082571514369,349952225707676353,681751902827298674,357166150373542383,7253445613736497,349874736804960769,37270824706483297,357275786361435748,115276087220949744,353869129378985585,10971920227820976,353869131459870864,350062199919065476,123837021002469892,681751540268992900,349952621501408751,364453201146553394,678494435843953153,353819860878735855,361083021091094161,3646135384916400,681713947256437246,353560082571519471,349989015323792065,115310035522142066,357201378467762885,29156574127928880,32726353387627153,346568401787130244,364339701229952905,29243820959617586,357351247875700560,7289835738375264,683667706580153904,353819444642768847,354244849040300784,349987585657256446,349911919086783025,29156194810188434,678445180493603376,7251871816139727,349875120375576720,357126233464502833,349987054435186176,346605936324830665,360732765519106704,364340129253668353,530260490674520160,3721626117192190,678445220922499684,7251871901083119,349950265552484498,353819860484608658,10822018203657220,678107378508899376,115272435893779983,353785516776603461,115272438896162404,361151907814494917,7327795640776752,37270624943849328,678144188426172001,678566450890784271,353819861897951819,678146524807380625,29160989030486603,350137356076506238,32500499059224384,29194146330182064,57560926762949374,10821638716946033,115276837378498416,57561272450049136,10858819758501713,679321028072526384,371631099562408523,357351243854266224,679396172818158001,357352030848063087,354768514001584274,678110215752852625,679396173213579759,357126592314075759,7602131465846930,115272438810347665,681751910981025605,679321028069877231,346606333025827307,349911919086783025,116322508214908657,8501520294065857,678491308850724961,7598996750186987,678144979507986576,115272438810809967,32501701913591621,357126238854959716,678566453637943728,346343337310667339,8428720945084464,679321028069867617,7289831577904715,44183596136988816,349911530412688894,123235870834023550,57561280560898660,10821757920072305,86416851796609537,86454851809890822,7674145140511120,115272463187469744,86455606153513072,123611548810171206,346652102684948113,678566450037901969,357166517291718255,29315828952447027,350137372346855281,371520427403685696,32540839833466512,86421254218334016,364489636075983366,57598840929890112,43883367082292934,44183596137444912,371604190650651456,7289831579678353,44183596136988818,346381684202521822,349874868280693393,681864236752169182,357176399056266827,681792308395582608,44183546717387339,678145350416343699,346605181978126859,353941143222597220,10821758259420286,44183550573545616,8497602258427006,354764600689936897,115329604507882033,115280001023754064,29159293536681808,350136956760155524,346380114570591792,116322635912428030,340895136757249,681826264717649284,347478691526721035,353820231563254320,347478690706177681,57599268735481392,1287620261977926,7327799363778193,123611952447410761,10821758259457534,73339847638848048,10860385185064393,354244855243184880,349987585657256446,349911919086783025,357166151448901681,86424417854631792,115310027491711504,3685256303984458,678494440005318288,681751911010518539,683629755016791567,28894350098074095,115275574565517745,360770329824219749,530259707924370241,3644924176614910,681753476439983614,678445175147987439,353865994662427595,3647264126685744,678867811394139649,32576426432456267,678446321093432209,364341267090487787,364340131376592484,349987066580869728,349950264820830769,357202256051114545,10972323751928880,11009892133943422,346343064709584432,357089024291827198,116623087164569089,353781876345283681,10821663228211012,349912700906752513,361909614647162929,346382467045549491,28893575580259056,357166150374007396,86420471449817476,364302911612989253,371629532971934546,346382455206433680,364380416780709744,346605566490556464,3685643690922889,36970058182178352,678144963156752017,7289432045302287,11008713794273424,44183596136997985,683707248205641217,678144180356924943,86454436095444495,115275574088699910,349881871068868433,349931487001711344,346379719154623945,10821630563219088,347028605365893264,530260099422165552,357176423559519358,357202536011808624,678109735191711792,346342538204736111,86417634502250640,346342538244561413,10983787594790401,679321028071641746,115276087220955663,28859105918140234,29243818920301056,678144954841251697,349987054831516143,346270524408151872]
def tc_e_2_3_1 : List ℕ := [115272446756659056,37270620863746858,346379724051171987,115284697556654640,115284697565183824,353784636682666385,371553601303614244,37270620905333764,10821757919774206,353784604109787696,679317901200511488,364339702509190095,371629532972349073,357125806719350832,57565638473163364,10934345019635718,349931095408277088,73339848063977616,3644532500448766,353838696906581758,364489611531646465,678870160913184819,349874361990514287,115276087263896112,115310035561370128,29196503012547088,314016163886737,349911568460659198,86416492981768850,32650792811347786,86416855443652465,32500242719691274,678563322691244544,349911910933051887,679321028071637089,678144168083433999,3685224537374223,346342933657843201,679321029400049665,681976550263368207,30139291000093167,57561280561327539,349911938113118026,371753721848807283,10858811559985248,681751122135662689,72738551738382831,116623483001676336,346346186781238660,115276087220977252,678146516357239590,681713947340450319,678144976667523567,350112034507909067,371519677298299393,123837110693509630,115272459364999684,3685256633990981,357125805353384446,44484528840433150,3872698283865601,681791478198388222,678144196581213711,349914258349997004,37270229741904720,43883049845644798,29159713141609296,115272079961407537,349881879219019600,57561272322237264,349877924699858310,57598844741222788,57565638473587206,354764601620674566,7289835823747731,115284697556203009,10859594371374928,57561297037742665,681826289179263089,115309623797297767,115276087264310885,338568656173072,7289962586552830,678143784900764161,346605964735916647,353869129336076068,10821758259411454,123235825268736144,8497602258519550,527898099989334529,349912117607413348,679321034272765584,678566450037898767,371629532971931247,29315828477814192,44183579157282673,86416855735924272,338188099834566,43883000203516464,357176358287236222,57598461428479537,353568692869705553,86429831925256897,349911530454578790,354244849436185491,681751911008463358,349989406785848847,371604215101243250,349913215513908048,3645385921746576,3646497591009841,115275569632284676,349911601075561061,36669083647578673,347481827937534096,347481821737318033,28860377423869586,86429897158616497,3795205229162314,353839009532765572,357200950225015345,678218933597999665,364339702000466407,10858819796476755,346343064709584624,7326625270488190,346342934944659504,123235857674408592,86454040637482417,346605569259370282,371553597270107184,346343321128845456,347481823067486259,369198653855524275,11086240701727152,3647272406929968,353784640505177476,678867028852249011,346379724047629259,530485166624030256,32502484699602430,347028605061571633,43883566550438401,347028609223374672,346270165636728240,349912337673558529,530224867309141824,681826689008428798,357350856495917003,3608126377574208,346342937649758305,678867811352552592,371553597056886732,349912720955031434,350138130737282880,32541206705650174,36969692193516670,350137356161831473,73114286336262240,371628745797557374,681792341031277105,347481825816823407,32540810955683376,368249324890816945,32540819106309168,371553597789419664,678107378508899376,3644923879638543,367947172230415870,115276087220949841,37270625152946800,357126238854959761,350137875153277585,371630702945950846,678566449531993968,115310019254797839,73340103931865962,123837374376230448,350137084241761105,353869129547970336,678144184743873075,73339750473597423,349987849311338353,357351251866437118,371555954814601968,357125809610833776,123837118847189425,29243814758093188,11009908273297918,10859338107523632,115276087264329217,357166150344916816,73339750473601681,3644603163726436,123837061771249150,347481825815061892,3796387553548850,681864236709692926,371553205679338092,678494439881883792,8428720945084911,353869125301223568,30145551734891664,349962527727604371,37270641205191217,353794127150651954,116623125213092401,364305008388543312,115276087220539824,115310435009937809,353794127150633478,678494440090695268,349875140543596047,346343316895973184,115272055458359038,10821758259806320,349887317754101616,349875124318421040,57564920945622675,10859338107523697,349877989929696769,3694747071430515,10933561146306046,349952617127273904,73340103893041010,123837061771105008,346380889214030208,364314359229725182,364314391844157073,678144959294455536,353785015531083375,123837382491549504,44183941781266992,346727243705338468,115272455076205107,681789487417943152,678144976671947247,350112034508793803,10861159788246625,37270649405030256,32540946803934718,32465704211256145,3647288464588657,115272080130881278,32466057545686853,457118531375857,678106999531433086,346380115426523719,349962462497797729,10936048371351649,681826264718529312,115276087264325103,115272463060058224,530487099139571813,349989143019210238,28869020340535154,353819440565457700,357125545787767294,350061939493950289,354695723728261779,73039211911706259,3645694788162288,32576170904471038,116623124873335440,364340492433805873,3647272420785984,57562051088954881,116623087208354309,357351770942725246,371553614610025011,116623087376463697,353819860482866835,73039211911291684,10821630564988752,371519612026896530]
def TR_item_e_2_3 : List ℕ := [tc_e_2_3_0,tc_e_2_3_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_3_chk : chkJobsTN 507360 301184 ones_lit_2_3 206176 RL_lit_2_3 false EJ_2_3 (decR (unp9 TR_item_e_2_3)) = true := by decide +kernel
theorem item_e_2_3 : EJ_2_3.all (sJ 507360 301184 ones_lit_2_3 206176 RL_lit_2_3) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_3_chk

def tc_e_2_4_0 : List ℕ := [3765195267194688,11085547634640382,364491201762326064,73339712467121809,7301694994527986,364452157216903681,116623165981266628,349949196426484465,115272434607510386,1200754740819744,28868095097197348,371753721848807232,364455577873469953,367921193452977984,346279505743563312,367921193142730896,115310035477758098,115311576487928944,115311592968372000,350099510340796512,350102512438940403,115272075770841648,3795213589369648,371705975136480766,681826277287673712,357087971929678863,1201141842430707,678144172075366033,357321233708551119,7977851948611632,360995498815399009,1201141956589153,1201162340906593,678870159543673584,28868090990672847,115272455119147396,350099510349348688,357201349758079537,10974659922247488,7226404470508033,678144172075803793,678144976080059343,678118712925469647,350063781221928975,7226407812621456,368672640619963537,73339791242236465,28868090990672260,678419437650905476,29159704987905039,115311213660321842,357125415328549258,681827051679695280,349911917841982479,115309623683561520,115272079963628650,361034539001690506,681751124060392080,7327004304586767,364527301920487057,115272173431568113,346380118773945120,364455194903545342,678109367905007666,349913116325690895,115310011226406724,115272173432010240,115310019253031424,115272173431996512,73339712470227648,349950277177196353,115272446964973395,371629166010974016,357201761436357168,357351264394297152,678118718265755134,347481823067487183,361035692868658320,346379724051172082,368672640619968048,3722014647632016,346270165677731326,73340111959050096,28868091316314628,678145745786683442,116623682598518799,678266657574769392,763959415063503,678145737719222980,116623084444029903,349957048466428612,364415630018333232,73340103931031038,349987841315832192,364490777470800580,347556970520957833,350063774097984049,353556450425894641,28893156890457601,353493407723489714,116623478585190910,115272454947946320,364339729776918336,1201145948505598,346342554720981746,28893156890457601,349875132263369139,678118718266219056,349988632266720207,349988232649167361,678118712076122161,350062991340191247,353594401749453362,349911917842420368,361909617478797696,32501281726807920,353594006494120324,678870159625917073,346342933700297679,353594401821140112,360995498837955120,115272173432010289,357126198086343280,115272830104308144,349950264819070570,349877113700106121,30070406955644932,349949220889006468,357127016352109105,346568751903651936,678118712104899169,353594401749448719,360707297352012432,3646087142031505,681716319906006526,353781603026003137,371628354674760388,115310011056537458,357201353750036160,7289452515009361,10858424298223248,346345275048404065,364417194500702089,7365740737642034,357125813887062576,29159330087670144,683670079572190034,360995763982732239,361458744830129808,349912440909399550,364341276182039088,678218929564939920,364309695255822337,346570708274827824,364305276118481328,349988267387441810,357127018344534672,353518869727978176,349987066581726721,10820851882283716,530259707916735120,3796779016914430,678219003921249889,28893551118640143,364380421712984498,346379723232376464,32616359394840577,678109743346323504,115272435893779983,353556168739798848,115272438641349217,360707301387302592,29194134071261232,1201145991874416,678146536869438052,678266654657330703,353594403193338060,678266654644942896,10858836020301313,115571060739887664,681714326404274930,15403107966991873,338184362709553,14576548557289008,32616083397889246,3871556765194994,29018384722447582,679321028072526340,371553606541228236,357352833831026544,123836982995985553,3644528508529150,116623100496791038,3760780400349938,93667940421157054,10821634682107584,115273714487841600,115311592795816049,678107382756069904,93669526659317964,93667940380348817,14279173430104898,3871931964899728,86416871831628286,3794810867283664,8501520126985342,681789471110489185,15403503327224844,29195712016663678,30070408314599474,1200754825759108,116623214903625214,1201146117954193,10933964459325025,678118712104899121,349949220889422351,975448022782513,115309652421723646,93668331798581873,353556144278590272,357250752892555873,346380106424339041,30070406986219153,30070406955644978,349949220889006468,15403515815711281,681826264760569054,8503864501156044,678146528587825296,14277510419134668,678266657403577456,116322924057202177,116322508218005330,371629545118581886,15403107913933921,364341006753418462,116322508386975889,10935257799578113,86416867850144353,93668719185557200,160449220790976,350136969834351838,360998532472979089,678266654657329156,357091384434278604,681750758583908401,14316672971990209,93632027161121282,353594810791213058,28943349707114884,29194529514209377,678266657532859250,364455565983094287,29016032380139571,115284697621249586,115284697565183824,14277897541140593,28868123430567760,346380118856239154,1211692793937553,526728304470800018,679317901158928944,349911657896805327,14576923629195697,28858846007347390,115312000654283140,349914257847631680,29193746799334224,115285455897072000,364491568424337418,115329604591946161,354770862246185674,364389536591958576,116623087376463600,73339709450619268,357126592227961054,349986802899512830,360998500887415345,346380889170788210,346279511972584082,678219712322738833,364377012425737163,93633894829969969,116623682599002826,116623087379108401,12512106828625,678867028636349953,371555178754259148,32615955700830769,360704949896559026,530258925286374962,73340099812638910,350024643329015998,349874741010088082,349874736817913664,93633894873796658,683630945630820864,346277157839603724,3720073107769777,10896384016171442,3645698610226320,7251880140326398,360996551633516688,357125813515008145,361909614647162930,361035692867764371,7253453641388786,357088632635930113,93632027117331553,364455557785995074,371629524562491218,361035690032616336,93668719398769152,678145753983776448,93687888598577679,15403503242755586,678144180401644176,29156553912168975,32651991398025650,975317308379524,683707248207438436,678145753941296655,93669897315927567,14278676348150786,28863508421062464,349911930073462322,678445957990715953,360998500375150095,3645119612455296,530411163521850002,357101278811671774,357127391348932464,678107378508899378,346567988752968303,14281040928974258,360995764066785888,32625474964333252,679321028071650866,115272173432007183,349875120037773130,350107337918698128,678144975230716417,349873978804716495,29619542658926782,360995498776461744,115272455032852992,679321028071641600,679321028890443279,678144168125016687,1203866036583937]
def tc_e_2_4_1 : List ℕ := [10859610623906500,116322508218005136,10935534009743040,116322903756034633,349887358518259198,14316676753826448,313233407428418,681942125443977604,350136953797589007,32463709438164528,679393828751708164,364490777512379343,678146536869438098,347556967305690639,28868237616692785,346267128246280996,10858836190155312,115285480314435073,115272438598444145,28868237582745424,361035709260171314,10821634682107634,115284697570492224,115311600949543025,72287686253035024,371553601303756990,3872442756327934,7327008410254849,115310011036488193,72287681977663296,30145555939631664,678118716140175748,30059449705543695,367921193144519088,8503864365367440,346343337479674704,123837374426296128,1201145947633203,371778770421745150,115272455119147443,364339311117926800,116623165726458244,1201145949430468,73039133560957438,338544104753712,349875527504122416,123837110693463550,3870346018567681,678107118819557566,349912117480892929,360995499110985214,371678462979199680,14290042346722128,7329356685393616,115284697556203009,10860377214043984,14277922298712649,681826289179263088,115309623797297665,115272173476256448,346418837475932176,29159330171245107,678269001571743748,349914258004949963,349874345683100496,14576647376535986,353821788838915198,357166133851525680,28858750924751038,364414470984553009,14277518559627454,678109371969065776,346342934932273167,7515388166607460,368212786810467937,115272173475792382,678146161757700496,353784636523395087,346429795564928832,10860385226637360,116623087464043056,683632087111454206,678266654657330703,353594403193338060,678266654644942896,10858836020301313,115571060739887664,681714326404274930,15403107966991873,338184362709553,14576548557289008,32616083397889246,3871556765194994,29018384722447582,678118718307783172,357125553941908431,364416412776122928,115272173476265616,116623478585479793,73340307777213266,357127012144304786,148736211522097,349913475939022992,32500136382861360,683631300487349758,678145753941296655,93669897315927567,14278676348150786,28863508421062464,349911930073462322,678445957990715953,360998500375150095,3645119612455296,530334069948357266,15403499250499774,346382458977337534,350137551724328691,349877085077426692,10860768410227536,346342934944659457,678445957990716144,364455578130924492,369123510437001266,361035684629102739,1200784437393458,3797553748824627,346342937649758305,678867028594762896,361032974331919307,28968309294741555,371553597056890705,361035681870042000,371516811569058674,346380132247124018,357089044273514377,12702630145518718,349986675159503280,116623087206589872,32615984238469683,29159713272140210,346575510318928708,32614516420296388,537698638504973092,3797553537074686,681901409763313150,678218933597995023,360696338881395659,3644915768409650,678867811650740932,349912720900491276,115310399631349491,371528287633986065,346379723232367155,364302912981547009,360807515151778176,349911938106961732,115272080007432576,678146520392999728,350099789110033935,116623084443996915,353493405808907089,349988636144945712,681753464347249394,364565159889833487,115273714486101502,73340120238856720,360995451378061872,123837390937576128,350138649757340496,353493405811570176,678146532592568880,73339709704962063,349912696409800562,357127383308453374,349911919171717875,357351268315447152,8503864362713233,371554901693895408,681750732752437106,123836979005827585,346355579875152385,10861159788237313,371528173439041392,115571057975106385,116623083471248208,678143809577043454,116623503047135247,364491197730276862,29619538468780081,678144180270755326,30070407804993039,357126589565618884,678144959036969521,76327167865455,681789471152094768,115272173474059787,353569475636379456,350036775565447777,349874076141633025,115272173432001025,115272463144997584,350036889717648784,349949220888531652,349988262432459313,349962527727304561,32465793902252880,30070406955644932,30070411061290416,1201154102692274,681976554256329214,115272444047506959,28863541069936138,349987841315836612,115272454906344960,349987066553548618,115311213986072062,357275715824521920,115272446837543474,3682887846552689,369198658016963710,350137343847195792,115311189199145473,32728305961119552,32540938650063602,93632027160715972,357089504787887618,349987482421052926,678118716436139134,346379724645711375,353593618991659059,678144196834838014,14576515690236876,353593623098715358,7327021958608946,367909880071735152,1201154101788816,148723994184435,678118712065565520,357166509137510401,116623099562817072,1200754825339588,683632111442600452,364565919513951759,349986802899512830,368212396677253683,349911518195206852,364340488189745904,681902999625940873,115272434904220620,681716695118266192,349987063919523852,678144954961470000,346342538415321615,349877089162800961,3644915809535809,123836996286629374,361909617396503089,3797561691127539,7253453641532926,148736211969168,3647264296992958,93633903027528388,474826]
def TR_item_e_2_4 : List ℕ := [tc_e_2_4_0,tc_e_2_4_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_4_chk : chkJobsTN 506895 301058 ones_lit_2_4 205837 RL_lit_2_4 false EJ_2_4 (decR (unp9 TR_item_e_2_4)) = true := by decide +kernel
theorem item_e_2_4 : EJ_2_4.all (sJ 506895 301058 ones_lit_2_4 205837 RL_lit_2_4) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_4_chk

set_option maxHeartbeats 0 in
theorem item_e_2_5 : EJ_2_5.all (sJ 236775 39042 ones_lit_2_5 197733 RL_lit_2_5) = true := by decide +kernel

def TR_item_e_2_6 : List ℕ := [367984613001480384,165769445742746448,15644967928386050,347258740014863041,346381700509063966,136951443111034611,371703894663780880,7329356683169950,681901409466989376,681902192308636919,371628482370455154,15644967727278962,15720108385222850,361898658757094261,681750864738980402,16154987582934642,115571476577309232,349913884714081105,14579777219083824,116848649402348789,357127407684559921,136951410495665905,165808887911949325,124062425564345858,357205650735541104,124062825153309504,350101132934897472,16154963163772898,116322924141246098,116848521621711699,353641346990163742,346427451326274289,347486518517151793,678274485066842352,364642657409876182,679398525595271090,382489310150444658,678350408413321971,681976562409033237,350025802194107922,679323376347240962,124062833252450518,357352545801982513,679323376345038480,368152893524487382,117073955950050866,23444015762133506,364569457048565808,7215869163410258,1219524621194113,158594967915754750,93669897315493072,172983602217798157,350100179287036419,361914314195427841,94756381607116946,375197746218080112,349911625282371312,349876489600115859,349949890735852272,116322896590097233,86454424011257904,347253260539147885,681903492910825008,14579777219052780,682165693242999024,350063503820440812,94756356932493120,349884227529492674,371603318232273459,349911913903248242,18487189968537459,3694795993847670,364415632938459649,1219524417377089,18072338346349057,354692586467340097,357125434397692563,357098123321101534,86454139457189713,678350408415957520,18524358594478391,369204133118460098,93929764706574192,115571476577304723,385981104146274430,371628741953304625,357201742378678370,116322522354750291,346457603638326046,172983340937725054,86454052871164419,1219524704395789,354467939259315454,357502329269734082,678146542101711697,349876489600576823,347253260498584702,86416591459991185,116322895686813904,173021960346137854,357128162052917763,93673036668499198,3949408516395853,346457619860936926,86454424011257904,679317897082977901,3872731070879253,357089539439022238,93670704493046641,16154559352230733,165769733802180674,350362778231052098,14440494930794356,93630796285893170,681978152346181453,361914313940638007,346427560999015059,349914258023533584,23443702817296898,357164739269153333,368152889450264208,678145762180003056,681751157776792812,3871948143209686,385986089134671934,14671995745095838,360846648879487829,681753468753257474,349986679404429505,357126205067541361,346418840874332016,681976594982794801,187878345542891,346418840736650305,14579275598972736,353558007575401009,76347424521072,7402931838535870,349949890734967440,123611953434315313,86455206749583408,346426668314114125,371553605170361856,360921777147759742,382524355210070206,14576956073330882,350287250117216446,94680829084497457,678143784774223730,15327971405218081,371555163559807632,347554622427180865,21790435978843248,14580091097731632,15327980363179248,346493981407633968,353640560070901297,15327967415072304,349986689002065022,15327980363170035,18147860208469824,681976594993065840,681825893890719958,353641346990476523,346427451326274481,172983625576593456,681714735065602563,14576935521337548,346454876274250560,350136968900069566,346511206369511282,357202933490391603,349875527462111094,350061832305972244,346493981406707955,678183334427012977,378767533678147787,14576532035277651,385945927824471554,3759601804167027,371554383766046782,346419040303650624,14279083784557680,346454880210339842,385945006421126976,681901454567066448,86473996884698305,347486522700644546,15327967116916272,86455210615925950,678146520475685474,349987054520549687,375349564694771761,385981413141957360,349875529581925200,678145474461196854,3870358164228407,15723239416386242,357277285458100464,350100961747554960,136915312164918288,136952481100976749,14316664603286019,354700418619700418,349911909750159414,364415646067444418,346507288436422705,353721188115141168,390762069660610418,681865419183298368,678145745872512204,346456042343774412,93668323644437278,678107875631878658,116848521620795922,346427451200618736,136951443111025297,681902200378413904,165811714663368306,165769742212490210,346507292451815618,165808859518093872,158594688097178114,16]
set_option maxHeartbeats 0 in
theorem item_e_2_6_chk : chkJobsTN 15153166 14948354 ones_lit_2_6 204812 RL_lit_2_6 false EJ_2_6 (decR (unp9 TR_item_e_2_6)) = true := by decide +kernel
theorem item_e_2_6 : EJ_2_6.all (sJ 15153166 14948354 ones_lit_2_6 204812 RL_lit_2_6) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_6_chk

def TR_item_e_2_7 : List ℕ := [367984613001480384,151341523873289138,15647316453038784,347486522362698337,151341917760941278,346380130960754784,10858548385562165,681725855523820370,378994109255369676,10858835984569200,349913475094099969,349989410821663966,364535105079362686,354241717984770096,349911600736227841,115571452087388019,18336900467708784,93630376158382324,364464567153644362,15189398620158000,349914261919159106,357089802582509427,349911934881975027,681753873212951376,375198125370587156,678220099793782322,75227387905557,349874349714949246,350024341175161346,116322512419353408,357128162637728304,368670296394805057,151341937949620275,681715113125326656,116322924141233099,18036322667182128,353497319399337840,1576475970762291,364452197984654161,678122625897386548,678108161310935060,368661681986551414,369112554829435393,73039211911696944,14444213229660720,357201736946528065,357089594478903121,14440303771141246,349886567620915056,14444213229642291,681977377748201328,678122625893844501,357246064543353804,364539793475335830,364459960297902961,385945177638256469,681827043613263934,93630792549187599,678122625893843146,116322512464734155,682126841009982000,165769706427956757,678148086246064322,364567891361347798,761607882754898,678143797344981698,385983753108536268,1576869943396414,86473996972291636,346457604063412426,350324985361379136,357125809554968734,16154557045609297,3644924011043379,350064174209330398,385983757214706910,364492388001051456,117073955652516723,14578525499871746,350212513098203378,357087857734582462,349949891084438160,73039537214507569,393197632701092496,18042664771602622,149119818458208,14502952465519440,349949889663128162,7328569996233360,14465767563085632,353557686520641025,86455737588109968,678107753495852554,15328358579885003,349987058470471728,14576919171084147,18036321467516786,14319791390804212,357088628516603712,14278688495129712,357088625214737090,86417259049433136,350137034979669506,73039538498254994,678146126673941040,346456816857593876,14317818399444190,346418992639185698,149139991742978,151341538273252176,353497319597882880,148728439559089,353668772050698430,385981014455176318,86417259049433137,371779818051368450,15328366649192256,86454048677940048,378842641545867074,86454048665548849,346435278904207882,15188615845558321,350066125161943922,14317043584914291,371782949038737216,14576959939626816,346279509935014131,346417303545949200,346426664195635248,681825886586348787,678258047579701462,346429990745082049,679325724621919152,681976562409031700,350025800820111361,678867028551424514,14576959983403009,357128545170627121,346418950663328400,86416851574117392,15328358918276930,3870358165541425,18072444174927838,148728184763952,149135788394686,151341966514672181,158595734111699136,349875529581925072,189443862922804,116623495147760737,681905323255937856,681902192393571855,371553288445477839,123837399009018002,353556058848509808,349911536440721136,349875698688599187,349949890488126192,116623475923733233,681726589356621456,678108161310936591,681726589359705711,123836982998208001,389702245427956272,371553601048826014,16154967325262014,115571476577309235,116623523605727426,386056150075295230,73339720792045106,378842254250950512,11009891923540850,349886600264182270,364540608802911892,165769484729215486,360883838240543522,371629536794857630,3796803650765950,681865138967889406,681976570733946060,678122625894727884,681826260853114389,372004465606539478,682204361660177427,151341914927906415,678146536870779072,357125431656757268,1214825155251024,678148493551981250,371706234888666639,116623478586075646,678145762179086162,681751140543905295,3871939989482516,371554383766046782,14596068239476702,350025805194730324,346425286044179330,349987066752467134,678144172329289585,73340120153908417,393157450879750658,149135745042622,115272442692979778,347481821739087664,357089512985418242,116623475923733233,115311584768183518,678147333016766993,73039537255661588,349875698689046162,346455251174804209,347478694953321982,151341946944735984,364415254676637888,681751128209937216,349874076139407375,681752706050640529,3982842735280332,346456837103046814,1201141842430609,364314440771864598,171100866526]
set_option maxHeartbeats 0 in
theorem item_e_2_7_chk : chkJobsTN 7576583 7378946 ones_lit_2_7 197637 RL_lit_2_7 false EJ_2_7 (decR (unp9 TR_item_e_2_7)) = true := by decide +kernel
theorem item_e_2_7 : EJ_2_7.all (sJ 7576583 7378946 ones_lit_2_7 197637 RL_lit_2_7) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_7_chk

def TR_item_e_2_8 : List ℕ := [367984613000595648,158555549952889681,15644967754987494,347258739845002945,353594006409730846,136951443111034419,350064555567634960,7327008664641598,681751128128624448,681751910966742263,349989143274309234,15644967727278962,346418873649746114,679323377676072962,116848521450908263,346735070934812446,347550708754469424,44935397583409392,123236240854012467,116848649402307458,357277664569697329,136951410495665904,158594951357015053,124062425563461222,357205675451526000,124062824898505536,349887440062734144,44183945943470594,44183966157928082,116848521621711408,353948970716579614,369196309913836273,368376758833231921,678574281301217520,350214865831093845,679398525595271088,346423744990201458,678726132152357616,681977345425164885,349950657446297106,679323376342817666,124062833082590805,357127111558550353,679323376345010835,368376762253225751,44934998049898128,59513494796288066,364339327532415024,7215861009683280,457118364161089,158594951353522942,93668331799913680,364340484414098029,354467939342049793,350325597264206590,57561268718651954,349913100175308296,158593389874509312,43882967292231174,681901022376640560,681751902813015276,678143908096239852,11281985741538055,357088233496103473,44183966157038690,43883367425100528,14580070797035714,43883016806504688,357127375324455985,57599339055625968,346874401692066822,681901063949067505,93631558490801388,4095781504141933,349911584088662782,353668772051200657,385981047070121086,371554380373801009,357125814023731298,44183596136993619,346457603638372126,57560926762949758,86454052868519432,468077225402893,354467939256705790,357502328674306658,678144168517815120,357094299179364119,346727247263816830,86416509582982705,43883358797187280,57599627707865854,357128154323864360,57603557722007806,3949408510156614,346457603638371070,86455207179565104,678566449604869638,3872730899239509,357089456712702718,57601225548278641,124362996280270664,165769733632283138,350362778222204753,14432553191743348,93630747363531313,681976586833108813,361151907938409223,346422081694487184,357125806814022672,58310808725426690,349953884820361781,346886925819794064,678145737717891312,681826302095505991,3870382625861191,385986089134579774,15047719485172894,353632753087879728,681828613331198978,357501204976436854,357126205067541361,347562449835208561,14579259296145216,681976594982785825,371632655594973814,18048233765460094,94681236770869344,172983217744728624,15414054291952136,347253260795269729,346886925816850654,681750736840765296,123236240854009067,123236213387807379,94680816938404034,123236213387807810,349880403389502097,86454048835557502,57601192971686413,350109653620538993,14591453063238192,165782807966735426,349990230185316977,681723425667184273,59513078828336758,678118826045200944,18072316140808812,86454865054407216,94680829255260685,678148868636365680,349914258534021911,678108161310940273,349880403431993877,371553597059651326,94680923742103294,346886925818061360,354692586540252816,44934998052533905,349986729770838142,123536539516649715,18150200332738368,681977377750855536,681828284801287798,354467156373671147,369196309913836465,172983626001266739,681714857371488776,123611964679767276,346454876274250560,350137802448922846,354100825648226162,357200625985657395,349884219344891766,357125520986805268,346886925817135347,678183334521679728,378843462372834827,124363042900480851,385949841613420034,3617221432651635,371629553484554302,346430781661648704,165782807966274672,389738254948485137,385949882349858624,681751165515582289,86473996887353974,346735075222536397,94680820805128755,158593385756567806,678146528629421670,371629557262790423,376108840693905457,385982196257180208,349875651887829841,678143827408347702,3871141180361495,158555438607094370,357201391077015760,350104141701960432,136918492118438832,346883016189989581,357089473020543217,353948971141159678,357351241057450038,364415645472901730,361310804085159985,346883016064356913,390010622006439792,681790257864382272,678145745872513260,346455251856931413,93668323730302750,678119616999608845,116848521620795922,361155038843888880,136951443111025201,681901417794023248,158597818873529970,158555846422651878,354096911980708038,165807278119733809,158593041044338193,6]
set_option maxHeartbeats 0 in
theorem item_e_2_8_chk : chkJobsTN 15153600 14948480 ones_lit_2_8 205120 RL_lit_2_8 false EJ_2_8 (decR (unp9 TR_item_e_2_8)) = true := by decide +kernel
theorem item_e_2_8 : EJ_2_8.all (sJ 15153600 14948480 ones_lit_2_8 205120 RL_lit_2_8) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_8_chk

set_option maxHeartbeats 0 in
theorem item_e_3_0 : EJ_3_0.all (sJ 777975 39042 ones_lit_3_0 738933 RL_lit_3_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_3_1 : EJ_3_1.all (sJ 32441310 14942338 ones_lit_3_1 17498972 RL_lit_3_1) = true := by decide +kernel

def TR_item_e_3_2 : List ℕ := [357127415716294464,682128846465864531,357276099304931532,349913101106535550,371629533109013042,364416431833369822,681751152756052800,364339701320989259,681977345299623792,349913475256891979,44183950104878206,93630800665423680,346727247474774722,349988648451747648,350066114904176694,386173653221850961,364339737874098430,350043217014730609,357201539203060272,357167780571819840,350193506547847826,360855238576043762,174935457328255540,93632027116884528,346727247306674690,357257112842073840,348089242259409553,681901409636766528,346727247389835851,678144757103055408,681751128338556491,390010622129759436,349990968613386294,393274351506143281,357125842084259998,349955417682616177,353941139661502512,346727247304905264,3723978854877744,348088463526353662,43883370943271856,681751120012813054,174860698997745223,57599635693008436,58310762869628742,349878740072550961,681751119974805366,353938012577621575,349990970154596405,350176106494480944,350212113647866417,21790427825558070,93632720183677584,93668331883525634,378731110663484930,349915040762738736,349986687558174910,378772189437676177,678143801248008382,15403511438042401,357200576129051280,14320199077152625,483842]
set_option maxHeartbeats 0 in
theorem item_e_3_2_chk : chkJobsTN 31488990 14686338 ones_lit_3_2 16802652 RL_lit_3_2 false EJ_3_2 (decR (unp9 TR_item_e_3_2)) = true := by decide +kernel
theorem item_e_3_2 : EJ_3_2.all (sJ 31488990 14686338 ones_lit_3_2 16802652 RL_lit_3_2) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_3_2_chk

set_option maxHeartbeats 0 in
theorem item_e_3_3 : EJ_3_3.all (sJ 507375 301186 ones_lit_3_3 206189 RL_lit_3_3) = true := by decide +kernel

def tc_e_3_4_g0_0 : List ℕ := [3769891819241280,350290006119392353,93669910959863856,357089032222493186,364717798982798161,679321029400049714,681976570691478732,73715436206632140,393195304811687902,116623495149562610,7290260072941054,350137347923197779,1200882266215154,349988636259184606,1201145950293214,360707297351566846,158555548171031378,678118716184416880,364340175837659151,679321028071641747,124363387696712660,975711917864691,371555563350772273,12511894191986,346381692356194270,350100175465004787,116623475923733235,123836982996441745,364678635443931890,350363964629104181,3796507606925046,364452197941013662,347481823067491152,162801435253537,347562445789675056,350137368363865968,116623503049310305,371667101141998369,1576474369805136,116623087379108403,371667101141998369,11009105098394448,364494716023951873,93632027165572950,364491949311595010,158555588939693810,115312359288623920,7289831463468880,115272438644916001,165807026015574833,14317818229569314,115315506800672560,678274480876437328,393646939833286870,350137343812386624,364491605936687857,386431997434086910,357125826033165409,73340120325551953,763955337850366,678144979506222192,350137345181793231,165769396565208574,364565922435823106,681903757994214910,165769396565558223,371678577087140354,115311600993811968,382451954317014737,123837390937599073,357127374956543856,123837390909849408,350101132932215616,350289239713731123,364790622796946209,165769733856761715,371555211557615618,368021534220436990,678143916589699826,367996533409235158,372006813776039760,350100615596066302,346435278904180801,372079610250435314,682279506492922995,151341914927906415,678146536870746912,349911935399540756,1214825155251024,353556450510842977,368026230767501040,364565918227143216,349949220887201278,11011063354472498,678145757994699315,73340111958644758,350063772857746942,360808684870626814,681751509223620147,681906114166359567,11009883939085839,357095799507217918,115312375849563891,7289433289640465,393347192352394897,349911938226802515,115284697556636400,400409233302168688,346343369838939793,679321028071660560,364453210040778255,349987078780439089,3720884041294945,353498884945774750,10979131830939504,165769501079434897,678144172118284896,368021806312008207,349949277964615826,389625647703146304,678143788893163632,354248762800455183,368069138441870017,115272173432047152,360808372691016208,357125431381185168,349950843480195216,385981005369812112,681903363639808657,16154556620931087,73715827671332403,681753492832674962,678145754367767051,354248762800453647,115272438641367745,10903987069009744,350101051437676274,115272446753166192,357126592198809408,3607078184828784,364565156066428414,349961793891876672,115272173475353137,349915835665327104,123837398972494656,386132982769202928,16154573523439443,350062203430190640,116623084868670291,3644924180452321,73715563903649758,15403503371019413,165807289696522800,151341693149827586,7327791168901632,165771066552099937,3644923923878402,357125418261136894,364489738972117008,11209221838402368,357125418090253534,386101712897307504,349913487391958165,115311601161902737,1576478280499025,678122625894750771,116623478670411275,349875698688738814,382451179543082736,347556970818556513,357089594478577150,371706234888669941,681978119814311902,385981128947517039,681903502253167249,16154557045605999,73715827673101875,371523631813420178,14315465966184958,357127780503928528,386208910275264048,116623214903628530,349988636262723550,678122625893420254,364378097907875343,346304961846397489,678122625893847696,350032233983755791,349875617194239125,357089512984072848,349886486069572416,115285480356893233,364566311301616145,14277673142917968,115310793772159600,364340100686561104,8428719616676499,349874133215934290,165769326116255280,679321032146302464,681751919120911316,1727167336475244,371706234888669745,681905331408568417,11009883854141396,357100496054020606,116623475923733235,678118907582056081,158594975816004117,682278723734248144,357127764026132079,364565545021619862,353649170333767539,357127894061563635,678119641466098416,681828613118419988,115311601078725135,361990238704810000,353649174695760535,357200970738711408,364792922275795102,353497315323395959,369128209986123606,371592530850627217,678144169376009042,400786487108943471,400410766252569408,678143916589410814,364570632459270164,115571058399318578,3644956540267678,123611675260946398,349875617194234421,115571452116128496,678145778827739326,123837390939370095,349911530668440432,369198653825894259,15403519733907314,349913096098993008,385981127758462512,371529070364049216,14277673142917680,679396176894546928,349911914108849775,165777312307465778,16155007840277280,678144229193044126,123837390682767574,349886600270659730,371523631813416144,10984570398134832,350062200428677680,115571187245698899,371553601021525824,682277916401713010,681976554340663510,681903502253164033,16154557045605999,350067696131787315,682278712408263218,349914262547663062,16154559439718259,349988640250577043,682278386158803601,165769396565558223,346435274572052162,682276750163951472,357239884018776591,400534943048529552,371753721877129726,14290042346740469,681902991727874896,14277673142894796,349911914076656464,364340484078783120,165771066595004978,73715436212848418,364315174604591954,350437926885801793,349915827427752768,350439492826939251,16154950721485632,10984570397250096,347481823067491536,115571509449675504,3770674562875582,3797570016112606,682278443829119038,364527359039047702,349949277921268466,357127120051717246,357125817580600183,393721297554000529,117074344410598512,93669910959863861,357089032222493186,115272435890244433,357129467730842129,350099567425483584,357089594521351825,371603399769552529,364790623222250354,678148102355097459,357278192304981622,364491598383696528,15403239602901648,678107875634533202,3870350095859732,115312359543867358,116623087802896912,1576869943717008,93643010232242930,681751902770113538,350064555666685455,346283419520286577,124362996316033680,350062208587713072,165770492181949536,371516548261335569,14576647886590800,346418840822469264,165781968134192691,16154958917049122,678107957171802962,400634626605769748,165781968099360576,364493933217266496,93643010200977216,93670672089429600,389625921052365600,115310793942922753,7251868559849578,364377069544292501,123836988403468944,678144963453571633,3682280053287958,357127764196093918,1727175631417201,1727183729751698,400637015818963102,1727208362626608,678144180441417886,4170953635016660,16154687080711678,679321029400049717,681976570691478732,115272479409122508,681902991727017808,681976570733946060]
def tc_e_3_4_g0_1 : List ℕ := [357126592312295628,371559129875566750,116623478585938078,349874736762177022,73339712982480535,357126588201516864,347030953252222513,681750726295933537,73340112001952271,349917409466543614,364490802059835026,115280001010345106,115272126036251146,349989012559931904,73339713063876434,349987841269975102,7289123432197630,16154559469389360,1576475646479093,400485119871930526,115272476658874514,346342313718913648,3645706636292977,349988628109051390,346283423722637278,364690873852056433,383551300662147122,151341925702357825,357200954174665536,349875698690571120,371704689695964818,115285480314872978,364493514827174417,86416631041347313,115310019253040656,3719673184665424,1576478564500990,349989402599705232,357125545787724531,357126608761012080,679396176894101470,165808871604948591,123836991406751234,678148085877718896,364564762263356949,357200962512371571,116623478557753202,364528924526057280,364339328020388976,393420747252317047,158555810717747955,682278698765228752,115311601166304789,371706234888669713,364564762263504958,115272446850570099,364493933232242513,364690082925572928,1289969987996307,16154557045606366,349987099453214878,678874073378195089,357163173753596950,16154559469407888,368076961913227920,1576478395823664,357281594749276318,165781935470342976,357206441675651042,369198653856450578,93667945556482802,86456784366614210,115311598329378832,151341662061992753,16154950989560640,11048030852534835,115571476577309234,400786096223768734,364416452361861169,165769484729215486,11014588597031906,3725548059084286,371629569578750110,3721650581137918,346435278903799774,346381420520554032,357175640773508976,679317901712801426,371705983290115595,678122625866121074,357652613870595286,681903502253167635,115311601076061697,349875144595229201,396932546419149648,369128209987054230,165769331929846803,354695721858842690,347481825899125585,346435274572196350,357654179102791536,346435278649935934,678118858708336755,349987115760253558,681826273085935774,371555994315406863,371968254587457694,3796766849125200,116623214903772670,678145778830394878,353641344114605583,368069138695789249,15403125195938352,678122625894788113,357101278770559503,349874116865749824,364792155739190928,116623495274885952,371529070393563893,393423087243041424,350287259329973470,383548169630988337,678122625894741842,347486519619532820,350288428331193360,346426664236798608,349886649144065905,346283419562196624,364491576974186352,679325724592257074,3795205348935189,682280783354217982,681976611507935446,678122625894727894,349912704591250965,349875698690571123,1576475646474295,165769709425479838,349912302721159682,372081179758574449,349987054497970226,115312372848511632,357127902214820369,349911536440758000,361898658757066611,1203869465409074,364565922347051518,115312367525974174,116623214564350481,371667675554229075,1576475646479186,400561838286393502,371673921309083379,115312359287312542,349950282372205073,681750736929275712,349875698734154708,115311598232062800,681904946057384944,123837390768596182,350251422427837248,116623095536383633,115272487734167038,165807277613660176,678122625895644674,681827047517896911,151341925743389205,346429799430640128,347481821708697456,360863070229974768,681827047475180352,116623503046656207,357127415840196094,354695717526858238,360863070313978897,93669625479052850,400636964063660561,400759594489672512,353641342760073269,678222966972741170,678122625894729327,681751910923812884,678122625896498799,349912720898703380,3620385082294129,386132853923317726,678124192234420279,1726767805641237,165807286445099571,1727167422297600,364717802332869458,678122625869494322,357314947229316300,165769725647540882,16154556621433346,1576478820515472,117074083900098526,385981449705064081,1576475970310801,368069138614961278,678144172287260305,158555548219687126,151341966769485328,678148143378536256,116322895655811092,357201757497936629,364790196506792689,347486522319977335,1214825155251313]
def TR_item_e_3_4_g0 : List ℕ := [tc_e_3_4_g0_0,tc_e_3_4_g0_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_3_4_g0_chk : chkJobsTN 16235535 16029698 ones_lit_3_4 205837 RL_lit_3_4 false JL_3_4_g0 (decR (unp9 TR_item_e_3_4_g0)) = true := by decide +kernel
theorem item_e_3_4_g0 : JL_3_4_g0.all (sJ 16235535 16029698 ones_lit_3_4 205837 RL_lit_3_4) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_4_g0_chk

def TR_item_e_3_4_g1 : List ℕ := [115284697570492297,349874736817913680,386332585668048533,678144169455635187,350112874341778388,86455216016313360,357201745264898896,386209191849209715,681905059615019762,151343193479870991,93670672089871978,357095840233747985,14316252714125374,678874077533763074,364792947075367892,679396177491771506,14277905740875375,3645715228673872,14277897756667870,117074347463144258,347034867042065139,14576959952197489,115284697601757840,165781968085551088,73715436463201073,371554381065669264,350100595105897682,364564752339258099,115310010986643315,371705477774948368,382412033670173472,7289170872998449,349887383024058000,364340504296046448,678124195882352448,151380268731216502,354776345911181002,357088756172060208,371706235566377715,116623478670125566,371705481087565632,349987058469761856,371555562063076083,151342313016644498,364535170309476874,678266653328939569,681902975066417679,347481825814169199,678145737635182227,1201145948063253,350139708565567536,371706234828102193,349911913905985344,15403111862694771,367997324278307571,371555961638169746,367984617163261918,382424276024105808,364564756450202401,115310011071577971,7296998470359760,1576869687578782,115272455457526514,393194901173059402,115310019140370290,364414862322768496,681751910895261504,364453779764331471,371516827995394706,349913998780863314,678143778401041969,350138929917865174,349912721068581984,350062203302525833,364302915728246928,151354225428198913,349987841186222602,158555829942632545,115310793772159600,364566327778939392,371703894664223568,364340532919025472,151379490177432435,7329356683614720,16154563516710793,353518467858289201,678145737632961168,349874736732814863,681751899518225136,357126209173841876,349987838435113010,1287620299065310,357126608534819378,349912431566590707,678143778401023539,357278447411103958,354684765118321681,364685459811292181,123837109504382162,151384969353088753,123837109504381440,349962527776283669,349911913893608304,350063793293248371,682277133218236297,14277897585377300,349911913652010832,349913495468897143,396932546431531063,364344872384844336,350061809459056176,16154559638327856,364565922430523955,350407957692432192,681751173158816978,349911913936306196,364569065669670963,165826907990530610,3720085148155872,681977856089458846,1727183646590998,357126608789632561,364535170280865600,371703898700810398,73715564413260624,357351251866744369,116623214903629008,400408806969135262,400637015819463507,357502060438448638,361906483612465200,371666093731140147,371709383415482933,117074347114558272,371553605273406005,364716730832340478,530484746884429875,73340120664396769,115310011071577921,165808871604951664,354770866608422402,3722422349449776,364415632940201473,357126589485987841,165769705913043505,7255793845541858,8428719616722576,360863070403327542,357127379037669936,357100463396501233,3607118996240112,357238236921358558,349874740839781008,350289211259290846,347478696907274256,371666093779810325,123837110353728243,151384977421835088,349911910929519456,1576605665530705,357128214819079728,116623087378232983,165808871610699934,357313446899284130,400411155242632702,364490383796522640,16154559639221905,386209183473769203,386133652309759730,678266653327161458,364720142279127567,364752776946401088,360855242825861086,350099551109445168,393194894702102014,371555182958105232,357088012669753152,357127374985594846,349912704550219657,353497315488675891,349987058937156240,116623214903628432,372081585317826718,367925106930799728,372080916118099154,151379510323525682,349912432756118592,393382925848212337,371706234743213811,1576869689348254,364792947075371763,117073956290674802,123836983081945150,115284583453137746,16154967325570865,349874116911125328,371679359844930101,346435278790569842,386056926418189971,1576927020722736,681713323262707678,3871932094975509,682278723393306814,349911519962924655,357125544599081616,371553605273406195,354692586500112574,681901153980259154,116322924141232342,683629344991268981,371705480948074005,165826875120828626,3870358164666050,350363953965387934,349987058517791760,360863066299447347,115285537390561490,1576877841750832,371891528019694418,681826270167152691,350288939252515020,360711211279403570,1576475970780723,364452197986423634,396806957582621429,357126604596394037,364465439593612798,15403239602901744,681714823529452278,15403527747311820,361909619607523344,116623087802897040,371528287605374785,357125814961556306,11013039444344688,8428719616704144,349913949773582494,364717015723362865,347486518286719824,681976562366564209,678144180272920532,364539826089411190,364340488188888914,371628751204111255,165770228245271282,349912696651397954,371555965802153950,681751639597847378,1576894148306891,16154559383533394,371707817382333266,683631328769275730,3720085149008086,354770866354049182,371705845101884976,681903380541805104,350064568015425039,357101278834245363,357125817878115888,158593008513913680,530261673179088592,371705481117648382,40332625970928]
set_option maxHeartbeats 0 in
theorem item_e_3_4_g1_chk : chkJobsTN 16235535 16029698 ones_lit_3_4 205837 RL_lit_3_4 false JL_3_4_g1 (decR (unp9 TR_item_e_3_4_g1)) = true := by decide +kernel
theorem item_e_3_4_g1 : JL_3_4_g1.all (sJ 16235535 16029698 ones_lit_3_4 205837 RL_lit_3_4) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_4_g1_chk

def tc_r0_g0_0 : List ℕ := [104827022272365888,105052456401223692,403987672708156428,912031818569870,987159579440306,102056409086276790,94727000465588832,90624811586881548,367918976348652684,87553909736977548,102014475572602752,97763432085282828,90248957334652045,87555030121541484,94724652193104960,104601604220964890,94698136274190349,94870245143199758,1052133583021068,234902583578668080,90850110858183168,944007041880768,946355230311799,1016020678019954,97688271153366195,90549540020667552,389560660744573440,375143373086496780,1067783547174926,101005116452683824,913111433611776,116335452224758134,37270833806117376,86870586610484355,87507628514131980,87506842785956928,104612838953128812,115272051393858624,29168364712735013,367918193590862988,360706654231663404,87704981395846284,109150878247373091,530522042975843210,903318882584062,104601603190783444,115272166684558704,112458812666628389,102056087354148876,912794714403854,368850343932722353,87508408386470976,90399230661298188,90474374380697006,1137544540416303,903318810907540,678117953896318132,408036078629121519,367918503431603343,104601603202297740,102056084164216176,105127620429201422,102133103043999855,360704297973548652,375133663053546636,105052472845481100,115498359219291279,90324085745060352,90324110459639822,360704281494456684,375131998891811148,109204275879955884,93856574131361664,102123298514649984,913597079353441,90485626364671344,903401654174400,403987656368988344,109301950681290156,911232073858380,109345441470217397,101935416950899584,90549519987059737,22778675684685230,375134430493889474,942441483091849,108360300143445172,90474378638413838,8278088685061300,87656349608229902,101908121999487180,104601612496307534,29992604089430124,1052150011233614,119329961955241008,159699217826304,14654807817809329,32913501887435138,389589514617730180,346278076884771854,86719982555437070,14579663070892322,29198432137347460,389590294361998476,22555573407516687,8249908350044355,10971141505754221,346277964772823055,14662635543926798,14656381531324610,111965776669421762,87506842649593166,941658942804768,86718703653127346,14588266250829696,375134334838909153,151871584094569,21793567224987892,90248944552095938,104601603202297632,396775618441579680,90549564227059009,527556834273858240,7326613978547534,389589511571030032,360704598448048143,541233178160459919,85336992470125,101070587132255378,90173815602136128,90774953380818624,104977328037027852,112266355575734880,90399339706434432,14693930258149344,8191666449000747,375133963687737024,8278087630934028,903404411403278,86679471271312760,3982786979291148,253575952689512462,915640280714304,534881896998019734,389560598442400894,94457066227358166,68982952394078221,69058447240356899,21874244148352704,14585203525764387,256093590251455682,104751892858043860,21718422106914831,21924336486809280,903319052471139,25699528512405841,44183546496224553,21867537466312899,25474098555629762,346277289119952576,105052644052403822,353491967694865839,22097692715019278,14883471787362156,43547164412313890,227016238132806,389552751588732246,14580869660559555,101898642784847724,256168473910078658,3606972443716897,25323807490376017,360706196556854880,3606972614037507,389556659303940433,123774798566364015,126694143858327565,353492137863245103,396777864780952931,2641314409741763,1058354964314451,7439448262451570,527295441156636961,43736599745916195,389556663506463938,86416488690674882,21681609296173350,25474094140742211,346276677587775168,360705873428252291,1092236829061475,104751893802943828,360697162239295503,7892571574158625,25474098130956482,2637135626361414,678112906615483730,14653641676484171,265355193287810,1063035280152914,104601620698833270,106493831604634958,346277289202587661,105052644052403534,102159285766900047,14580455097636877,1154691282568430,1079814383413585,253566183335209303,101602076574187296,21653037370870464,65380655850089571,14578889061363049,21793958223501891,678108960235984904,3832504959200843,367911082989766851,346278862787807235,43508927296568654,527520875403609222,43736640943730979,25323804645516291,263789661394952,104902137845130577,526841408897220288,903319099343139,14656170339551574,353483258465268002,7441702884172803,25398953383477251,353518466333474880,346278246148500579,375134447765718371,2641314409741763,86474499498817875,112308523259572038,987130969178125,2637551302761598,360702282813014929,21869495120342025,14579663671166985,112143751666707465,1138537524981038,360697146091537776,65152875294738627,25323878028635234,253165443951951648,14658020044734144,14580453854971298,360697553608513548,22781040269065647,109299602402649410,226241717340672,21870065878161746,353490336230188329,389556659346877443,678107798468620131,3832504959200843,267704188655907,102058716582955251,109302735223120910,22781040266426222,679317903293368515,989067976235531,86416567093003632,68532296196096880,715441432859520,678675722389395,677884725053330,22705882215583059,104601612491883843,14692363968292128,7296110077069154,367911424944654531,360722259700678947,108360316840163331,903319054226208,109374746254147923,1154691277260014,1064057888188753,104854735589901650,360705863539883904,227783748355502,65152875294747794,367911424944654529,253165020130695747,643427585294016,21681609293519998,25474098300825794,102051386894679744,360706654367157312,86792302035598670,21924361036491840,263790399708492,43736991034558705,25323807488607366,1092730602558048,14579671353753938,389552751589201923,86719827558942915,15489235775352169,263789673284738,14695495001883985,527517711757542530,14589137785669923,9871758021583875,105127901723059203,346269354596826816,25549503882886752,263793621888099,263793621888338,106492313784315026,104601596238010381,396775516592538926,1064057633382851,112068631379739986,116322635573325135,104601596273399821,66136754871162720,375130017301649472,68757521877260448,68682373140114729,256318808337893577,101222439047069280,21653037370870464,65076945827687521,14654017501719913,21907042557494402,264575113625664,367920443128634494,25474167524257056,116486227026280224,58323299485921344,1089600130123790,43736999188276323,21717688516151145,18260202256183878,2637140041212194,43513603204073810,43736616005567910,21793958223916044,256619600355995328,360705873425597871,1092236829061475,112266384976414037,109190112856197423,44184150775835712,102164421508357246,987130969178125,2637551302761598]
def tc_r0_g0_1 : List ℕ := [360702282813014929,21869495120342025,14579663671166985,389577887488355337,1063103307588014,389559782224725361,101898656976881859,25323804645092546,253271070015072,105127513357123921,353518466333474496,346294684062084195,360705873428255651,102161922634608995,346278857678125347,25398949307968526,15106467363996866,263790396131617,2637140041166163,14580479288475986,86718629205715983,111965703030997056,97838568168346478,683677165594908685,44183550783773195,353491180138387305,97537993328738317,101222348303052576,14582875296978624,389588732114771138,987457118275599,360705413844176208,101222349238545421,14582875296978624,116323108705568162,94950525718611070,678116486859065856,346294472404978187,68682377554513929,65152869349381920,65076933605119680,3935322972716832,253566183335209303,101222439046184736,21653037370870464,65076945827687521,14654017501719913,21907042557494402,264575113625664,367920443128634494,25474167524257056,683602855996718880,389560659087579659,375150377138476905,112040929231235232,715441811549486,367920443127749758,101231060664176675,21653037370870464,27134315386306849,903319052535075,21907042558379184,360722259660898368,1128761714128899,367918094855236659,360697553608513548,109299602408013231,10971157896497664,86648963765290851,18260202341122560,65157566148237602,411198346717268003,367920451629987848,25699605927801120,43547947128544032,109305081712467366]
def TR_item_r0_g0 : List ℕ := [tc_r0_g0_0,tc_r0_g0_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_g0_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g0 (decR (unp9 TR_item_r0_g0)) = true := by decide +kernel
theorem item_r0_g0 : J0L_g0.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g0_chk

def TR_item_r0_g1 : List ℕ := [105052748860884288,14580458396432041,18485624789128334,14654811893202624,2667639699211490,3757351800307152,14579672073078672,14580718890933312,3607055127578018,353492243703797809,990628916859759,252638232419304624,105127893577294862,58323409548148416,86719986546444302,252638647962163394,89236737578096835,2669205300613632,360705863573177715,14587490795696640,452450596119554,389561445967234518,106493830383255568,353518467193018381,97387700500008000,987856810606656,3607066209036630,102161635939124599,27164830580472584,455581512715394,367920476082370902,1079822537441295,360706172108553264,86476065014393891,2669204280508614,389560564982532338,22705846616014861,14710758564889923,192558587922732,367920443127724369,101602075427739664,15331124772868800,256168466181052994,1091948396009667,389560677021554737,44184167071303971,360722601856899074,97838567819799746,21878206690033152,86719986546444302,253390095436695747,1016803644623043,1095082309724496,102162416914173266,14710436448897038,14580715750115532,102051679927670790,111890647889358912,256093411124304265,104902194921661454,549319974501809856,367910691100417150,93932524912379939,111890818947737664,530221748251880750,389551954646937795,1128753213042818,58323299520284211,86719986546444302,253390095440271554,2669988100036803,2669205297956311,389563020402722163,15406344997309635,105052479959534893,192558591553420,14580445870230866,353518467193018381,256168563516256320,256243708858908707,360705772829486880,14580527366592000,14681021880637442,86476068058438850,2669987038298310,389560564982532338,396802626576924685,22705871077214222,14710758564889923,86759308065982764,256318857260255555,3757351810051968,389551963649050512,14580718890929282,346306137003666447,159699917571944,112491736566823249,44618395544352]
set_option maxHeartbeats 0 in
theorem item_r0_g1_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g1 (decR (unp9 TR_item_r0_g1)) = true := by decide +kernel
theorem item_r0_g1 : J0L_g1.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g1_chk

def tc_r0_g2_0 : List ℕ := [119029387934860800,87901458881550349,347582032372201536,57574248831047141,367918996226901233,4057923831190381,109195934733297406,93688390519050253,104601888499000322,95064351743596704,389560687793607744,29159325808146448,678119127914013712,346279913464430796,28865742711634960,346277573310321028,115724542204334989,119598346847310336,115726141365368841,57560893808924256,353490727107465617,367918968250811241,97838568796522093,353491478386312432,86870899812446221,29841955996029900,94464392361588196,86946428214448516,123236425206923328,389559798710507533,16427901948300,29841956162529022,115507727427798148,65608418069323584,353490311523548176,15027988575191137,8233830386943273,534739451517666444,29841956591525950,123916853137389028,83410768343872993,678148474284748682,65603786624041159,389559798710516750,16427901948300,87475604998876222,389560655874134413,65081597373665296,987070398088041,116441484395924022,389559873232209137,36482917752522257,346276498152555853,683677223046514285,364301843562215623,94464127998002509,346280444778977293,912055770146321,93630486661154454,683630127329219715,36448367446508743,29007455156390128,104751811410974880,29198431414605984,39901897779365376,29159326138195008,1240781257041504,97575456055118590,93630430563941392,683630127329219715,905691874710727,912019941836689,534817804964227344,396775244035345150,97800890387974711,389560158609999473,123236425378576913,1245025198532350,357163003329989374,400897347842654257,683602362537920368,123235825480751719,353482565046736909,69058141467632655,29159294284137993,73114275506652676,57618417688547724,65604529935857666,346277281220499468,116332003017773773,36752843485435488,30061063922320517,683602078297818349,382846614147271,32838332848404916,389554677823979524,4057849401053378,338155526966014,1089599186618263,14581249053070231,303742809400324,353491509858177457,1212602231444077,119598346807954174,11271744871907337,7293019897078944,93630465932562817,15027983430599818,68607257182581221,987091550246121,119029412110419222,120918476013798960,367918968505079821,97838568796521997,116439136122554992,97387700532221965,116666918641382930,346277280910345645,683677223046514189,349874076443719879,94464127998002512,97613137663377421,115802101776975088,93630487605516301,683630127329219712,29168727476585671,346270928687024368,346270162331188228,377322217749518,14770639961358770,29159326184178052,1240781257041504,119066854268750590,93630430563941392,683630127329219712,904901983220935,346277280880347025,29757430293456589,534733190134826116,115726149688118014,65605323558334852,904110860207344,97688274670200529,116105705415253898,904901687674177,44935598073877686,30061063885271913,87811335482029540,86474474179015980,156535298262257,396775301200856209,29165995555983756,124287847382078412,29166436873848196,36449215728649360,90624673309250507,86870561931768196,30139289627194250,353490319761814660,15027385406543721,90699841839744099,65602995414401088,987506041956105,1290095507424528,678262745792076052,1064946049892551,389560679734695127,95022209197791760,57618911326519309,119522419059105617,353482524279447360,396775622548394641,527631196139211319,57561317136000766,160449087210737,396775618472412625,29156267979326313,93630490393854340,683630127329219722,65228911422013639,989513251357833,87328356504552726,15027983430599044,40127393519125353,377354379287045,303784219017648,389553537110410608,375163284819972290,57561317127924580,69058059930362882,69058141467218313,302161158024196,29159326014308881,95021426524939872,95064353186501581,527631196145822784,57561317136000766,988730238764273,160455336606772,396775618472412625,389560687793603433,1244586004881216,1205479954318558,15403109187945745,1239889740305568,29159294284137367,376137036314543620,346279554828711952,689279981474352,353493450792070366,30139289628843913,65639721037530244,1212932129146096,389554343858701584,68982907028401538,21870277577736579,678110517569950083,116662612369379527,73114274883424416,57618417688547724,944006917166594,94770182346126865,123849160556373696,989516431218985,94814799197277456,95022882998577216,57561008398829594,1212903579562370,86576909029987543,15027983430599044,353490686338830733,119254821890016105,396774554537697517,57562507464202765,94464127998002498,97387700277413376,115802101776975122,678118838954481961,364301843562215623,94464127998002509,975317576569632,57618417688547724,353490360947086562,119042196050139376,530296616779895616,905692303706878,987091550246161,29012124621718806,101335823886768288,36222936592504992,526916574366451392,93937180566159748,303784219017602,32687998725686642,346270528479578500,303746799145348,375135505876354326,115724542204331245,7251468942823584,29460320629364740,353484057433974241,353493515682920461,353490327990706057,115726149431092236,94770161699117284,97462848167774221,87471654684439680,29166436867645322,65305099180237836,97462836098667753,944792814072099,65157558157929748,911139373745481,44935598080954806,904901734675305,8419375752164881,905691958752400,57561317135970198,1059144935778530,29799590076519607,65228878147965900,353490319761814665,4057923834729421,65157553487629054,904901687674185,1577078587036854,87250129998354240,987189394969836,36449215727765049,389560660704368652,86877161874690444,87471651202200458,353490686338830733,990253729503081,29799590076519606,57560878605626500,86870566528782737,21868011481388640,57618911569830924,101677913835070466,389560688133346464,29165995555983756,678113322977514444,29166436869379701,65002572114888208,119330076192031593,116105753658138432,65608426644116640,119705690366622736,989516431218985,94796666079631923,94798231852673184,93937180695319501,119598346646493696,116635264766531433,346277281163530752,97838568817031053,93937180695312400,119598346646493696,1212626607658857,353493450791978206,65604529590902665,389560655619744780,29759774235081229,65081603602613764,36483558842733801,29007455156390128,104751811410974880,342848255252640,32763534042894768,15027388633092553,29163285025689805,367911894367996608,414079212294532,97462770868850934,99279626141394528,119254822145169421,678118835516279245,116438743637987527,975316985041056,57618417688547724,940093128217826,389560655619377041,21944615780746765,25398957716969477,50915263446112320,353484057605631268,346276423797553157,689279981470994,353493450792005854]
def tc_r0_g2_1 : List ℕ := [904901725790089,116105721424479409,1290095507396845,678262745792076052,65614342089996487,119029412143448077,94770459948811536,116441484429878784,1212932129124197,346277190748687102,65614342089997588,95064353186501581,678262739509947456,349874349544931527,94464127998002544,95064357947747341,389560687793607744,353493034603434816,1209438840162816,1205479954318558,97838870482650385,29165556391576816,683676341642041356,678109369005748423,57560950974617191,65081597406807281,396775239365773155,29165637883725328,678107834885366800,389559839896278631,389560660724341264,15027401031747085,400897344871710733,116412154335250288,1205480630375232,65228878306333585,1212599216997513,530296616111008990,87250129994631934,987192619024992,683630127336352990,940093132686535,94093781349971478,57618125511164941,382340464846995842,342065967170884,3907559844366576,304305462116884,32763216220895286,1092730222205088,4057849401054103,338155526966014,1089599186618263,93932916122751895,29194517669810880,29213340245987522,29016065491407936,104751811410974880,29159709025458336,302177504821634,303746799145393,382349401666192665,116441484395398381,18485648985024000,21943086319964329,32537708587754605,389552735287056387,7441335851001219,303718261995268,21869502760517137,40352762448110596,534817804879255849,389560687793759998,683602362537957942,123235825480751719,375132880344913933,353482565111834784,69058141467632655,4057923831183369,678119168682354430,353493450784935948,160449054041101,396777183959236663,29159325808146441,389560658748171280,1016129686460941,389559798710011153,86723291024363916,30139289630577900,57560951014392964,904110860207345,57618911569389841,101108041709645666,90624664047961248,65606240663286148,124287847706908812,389560688133341572,65608426644112912,346277284433510499,683677223046517645,357201341653432519,119598346677441024,123235960185226089,97387700568496141,29165637883725362,65602995479405584,389559798714507072,3682109628565744,303784219017648,389553537110410608,353484041214136514,57561011456467981,1240283794784642,87328356508095703,15027983430599044,389559798714507072,188550827614430220,989516431218985,94796667098847795,15027988540811424,102010952059177726,987131735429280,119042196050167062,1205480630375232,29839583261479825,57618125542491268,29539379168300258,29163655438534660,14731538293892160,119115000675984388,364301835573141312,678113384244610573,530296616103948300,353490319761722110,188548479341061132,15027385417164672,11271744871907332,7299241190761536,396776902726029505,29765253539646007,29834095521457168,944006956942468,57560983939925905,689279981470082,396765499657430064,12700253723332708,29574154899265540,29006663662955905,1015237196527200,683630127336352990,90624667866476743,29166412154291808,1212956590298512]
def TR_item_r0_g2 : List ℕ := [tc_r0_g2_0,tc_r0_g2_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_g2_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g2 (decR (unp9 TR_item_r0_g2)) = true := by decide +kernel
theorem item_r0_g2 : J0L_g2.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g2_chk

def TR_item_r0_g3 : List ℕ := [97838853073700352,39676561890326185,29835612897916133,30061066932315840,1016803520742628,30061145076288048,29159367762843652,119029415153799362,678115631037077664,342848255202636,353493450785010578,97838869381154029,94814802929640960,389560181596485696,360705854528962576,57620477085401100,997307619804002,22541859634546326,1015237621224297,987131769423216,90399241691884182,86877318148278336,32913432499369833,1015238215766405,29535131841612337,29159367004624900,119029382538891652,29240733690681504,29764406109340036,346276501166113156,677933373188256,715441426663062,32537749958000830,396775667363162985,346280447485007721,57620472843147276,338155442132354,683709185611174322,101894717102441671,718572457824768,15111139298182034,104601888528630626,527856630382647456,29167226588344716,32612853937674244,119029390692729220,29234512088175817,1244585229820608,353491509866223025,116481442756644880,303742985141093,396777232870576561,36379484733063177,304526422738948,389560654884079158,120918474626088976,360734711255341069,97613134573598784,94986919867443264,346277581463251008,677933373188256,68532141866288022,65601462513784896,104601623574168964,97387700273469600,94986920377050912,65610791631180864,32913432499369444,119104535440540036,30061071701001673,29159326144862212,396777183959245828,29235254325136233,29159391838667140,353491460944192528,375136336451470573,119480222579676301,360702274621685776,64926611362677609,346279921577496969,389560679735049230,97387700280016909,3607054234951564,980045751583152,4057889942262774,713879181196414,148724788691862,353519249599974249,984004596730368,93630453968030259,29539371014590862,97462868713579200,65610791631079488,360698360827908485,353491469100159364,94082854902028528,115726442204399620,97613137991292292,115733944025731584,29163321935069572,346279921573054660,904972058311696,32913432499453150,1205479961482944,34345454965163281,68982911459169609,303742980625262,527333748468352561,389553536641610124,115726076302362628,527934126538483296,36482776214078701,367919301445906288,29914693278566426,68532145049604489,90248874909143428,29814539506831872,86909597733262188,97462868713575561,97914014097237792,718572417195916,900172265031218,188244674862991209,94464441286170637,389560939893057024,537886211997155813,188245078395439870,678113640458459149,353487971484877835,94464441286115341,29541312681988896,29760525359972740,119029415153910148,29234512088175817,353493858131555724,119104535865186532,36756814076564352,303742985453584,396777232870576561,36379484733063177,389553544801503364,97838568756274192,94814802929641152,360705858431215680,57620476830316704,997307619804002,3907601076586038,679467148767358,65644417748829457,95020535013508333,389560660716699661,65643634525740938,713876510934266,679467148739710,65644417748829457,65830034173013005,86874451259462020,389560948049351044,29238426124929893,29159391413993860,123626033818002448,191393783259191593,65236673496863424,29569459670286724,940092446970244,86877317597922864,65830370418266505,1015238215766412,29914693268815926,68532145049604489,90248875079012740,29814539506831872,86909597733261804,97462868713575561,57620476830316704,713876510933858,148728396728210,188244674862991209,94464441286198285,119179680103420416,527032386464515309,65081603691971821,119480257233999936,115272120772154880,1015237619500896,683827455126308208,32462922444705991,537886211171590848,86416900291676926,68982955951177742,65601380976514752,346305357205816514,367918967904353294,119104535865507853,29917769183171785,360697994718806404,99286963107434884,677933371791373,1244586012854166,29538931727205264,1089599990760292,92065256044545943,68982911448598660,353493450785010057,389553578088844144,29195300390474601,65610791631479824,304529641870468,411202342253594169,94770483276211213,987653262021696,29835612897916182,30061066932315840,3832489288729828,353491460944238642,683827829427143917,101894717102441671,718572457824768,15111139298182034,104601888528630626,29012124703053984,32612857242107917,119029391117374852,93630429930886345,360698360827908494,353491469100159364,29168720087231344,14731534993872960,1239889741185410,93630453968029591,360698360827908494,191243513981473929,97613137991293225,57620477085419546,997307619804002,900172265031222,1015237621224297,987131769423216,86877318186272310,32913432499406697,1015238215766412,29535131841612337,29163598364252164,346276790541896068,65830034166856720,87252482503250308,375143332320940420,389553537494428528,29159367762788368,396777183987990914,389553578088844137,29165632874386564,1213348362347536,303742985141136,396777257331757489,86876755261931529,304526422738948,411202342253594169]
set_option maxHeartbeats 0 in
theorem item_r0_g3_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g3 (decR (unp9 TR_item_r0_g3)) = true := by decide +kernel
theorem item_r0_g3 : J0L_g3.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g3_chk

def tc_r0_g4_0 : List ℕ := [90248941028967552,87525735054022669,353491909995152448,14290042411857036,360704309525546224,4057923740947308,116409830523125950,90173808043315213,346279913421189002,115571061288976992,989421984258061,7897244357690838,678118337003824225,346278747518641163,90248944127423625,1167984782600448,346278747530226814,8417760968263561,65864372608107649,353490385417980105,94694226209653356,90324085776778476,90173796502837261,65643634953897865,452423992670305,7296159771187390,29539032631465639,51028861005702253,683674759685801095,43432103305665025,8273045049440353,14277503866596673,87473199136121968,65864372568376417,15341303647291593,978464698270850,14335528676659632,93630389539996806,101070908876999522,678107957191834473,14277535811159617,51024074853004422,51024948143957101,93688365972566695,452417742767344,15403112457154800,8308192370771041,16427903764321,44859849013446814,43432098931409769,94919574924667020,87480651825321997,1019151757878528,389560660711945393,87553431990154669,353491909995152448,87554214749722764,94918440802051680,43432703156676096,87583951391054014,97838568766076064,940194112058511,51634275151501490,65612348926526887,43432698018143329,93941184768067392,1136671589366881,346278747530162302,51024075784537993,108512221028990989,912014831629449,353490393908912312,346277297222222989,14282214833963533,353491196664251526,90258634757616917,683676366360298560,393608296392211969,452418206349327,940495800291888,683601571625578807,115571061204048385,346271792134330381,112341499984134160,65000997852917568,73039130673022377,530221463631406190,7301580799924414,18034813627877184,353490393826990092,65985013830790956,452423937689001,51026521565583550,93867539633215500,1362105838540813,101755365335259412,51027996512894991,65611149323212812,87469343868037348,94767319628924160,911229197948941,87478279091602608,87480379172313865,986682517406400,360704286643757238,51035127561696972,389560696299906061,94692965789981106,94918440807360096,43432703156676096,87958109618952382,90248940998522016,389559913575285939,133908048132407724,65612324465345967,43432698018143329,50808882282448704,1136671584004423,346278747530134654,7300056822663049,108513786544570381,915928620577929,90173796247675064,389561339504314249,14335540398619497,7298531987208198,54104324508187497,94839749689919623,39676533014325312,683676732681206788,678149256946121281,389561339500840140,165827351985178478,29914728343713794,7371328974833472,987898002123073,72670507694274006,678148474283873162,4133059186655809,1053665454312670,683677948340709750,76059916959764,187862641958878,15104886251378878,51028862234592399,4057923740947402,68982992728381630,1577078754224457,14277510336890688,984000011121798,29839526186371248,945572430957711,97988849335185654,97462845023961696,97688271284812818,683676701201794284,357163133623253569,991098472662162,112050611622781686,683676733732652172,393608296392211969,452418206349327,940495800291888,683601571625578807,115571061204048385,346271792134330381,112341499984134160,65000997852917568,73039130673022377,530221463631406190,7301580799924414,18034813627877184,389559913544816652,65985013830713772,14335034794878057,29914728343713798,108740369698661486,115571661023223949,87736629928771774,989422048461504,97838569008838710,1019937816697357,119029330472823984,678149256985809408,115571061204048385,64934438908336141,111815507134227561,108284372591947584,940093135345152,376137819078526129,108284479365298191,14277551175194112,346277614075389040,87475653749524332,109154009320211040,537857032828620,8273847512052913,101446964995425697,54104329008820321,87254826707765383,90774954740081676,986682512103567,389559869803110582,87506842693894572,87704536859373420,94796667098841792,108284478515951631,7299265480054272,65611149323157516,90248940992830660,94767043457582221,97537981618045632,97387700447296524,43432147810217136,386018676826684428,941759627637901,94814766753685686,678558621953189952,912332826990145,109195119359701303,65602156939554624,8195490260729871,15411792016226305,353490393826934796,65977186252893804,452423937689001,51026521565583550,93867539633160204,1362105838540813,101003917857151252,51027996512894991,65611149323157516,87469343868037348,94767319628924160,911229197948941,389561380351461552,14335541502650217,65610856288401414,54104328499212385,65001095960381575,978464691192961,683676732681206832,678109445945930305,7331310649230540,168282914965358,678109442046843070,86642694066254401,86642686247800320,87098299273950628,678148474281777216,678149256944342593,389561348333085900,1577078761374830,65606077523174509,8125074947506381,683676700065811297,43432103305665036,93630804237900288,105052471769539682,1577078761374817,151341530344012608,14277522468456294,109337247049790598,87735408097592557,99268217685606055,7293753222469645,534881212600227854,14277510334220254,908855263310982,65082470869501200,4057923740947404,68982992728381630,1577078754224457,14277510336890688,984000011121798,94764588294916272,90700101998069956,903693873530762,4057923750672439,1052817558719710,683677882438568310,683398254624982,76059916959984,7290680466659518,191769494429676975,90774953380818816,98064002999771148,987653824824096,94767327780020502,109228371363661838,97387700192464908,43432147810217136,408111224354989069,913588925618415,90248940998453425,109227588606085300,981594411190080,87738203597170513,900172743787200,530221463631406190,14277510334273726,111815482768672614,537857032828140,108284438513545342,14277551175194112,86642783163565926,87703421067431424,87704536859373420,94796667098841792,108284478515951631,7299265480054272,65611149323157516,90248940992830660,87553147667743885,87506842191414336,1127963320528704,86642783493477264,65832339539879424,353490385417998729,94694226209649900,97688271284812813,683676701201794284,408111223716624961,353490397338895599,87733943434068588,90624668132238348,109227588606084783,981594411190080,87738203597170609,989421997934474,14282214768521334,357201345596276742,360704281754188812,4057923740947308,86416900295344318,90249233514283014,7289138212647072,939310629700705,913580772241585,65001038705281200,65602156987221314,43432099230438350,14277519156816012,65606077523174512,989421983783424,86754611858946102,101755365335281824,683629344490964065,76058133332545,86754612120017086]
def tc_r0_g4_1 : List ℕ := [94814767267721280,678558621953189952,912332826990145,109195119359701303,65602156939554624,8195490260729871,15411792016226305,678118052643029004,346278813428054987,678106996265797513,346276408425367105,86416567013873676,683629344490965322,94464041908765249,51065553745872004,411202341968716909,94799014691854765,537857032828047,97838568816981169,115571187245870223,360704281752410125,4057923740947308,116409830523125950,90173808043315213,346279913421189002,115571061288976992,989421984258061,7897244357690838,678118337003824225,346278747518641163,90248944127423625,90624672921752832,43432695002825871,8273045049440353,14277551175200065,678113322534384774,65864372561226241,94984510448978121,97387699333032000,452423991278596,15403112457154800,66019358688519369,168282914890857,187862641957054,7290680466659518,93630364025305920,14587597796476144,94692174879744012,109228374676104205,14335528094023693,3644911653046086,1171454119442065,389560679130415294,1167193871070678,108284438513609854,14277551175194112,14277522468456294,87555812878328944,108284479365298191,14277551175194112,346277614075389040,87475653749524332,109154009320211040,97838568816981228,1964046356251791,988733758363922,678558628236018960,912332826990145,109227588605554999,86416586461209612,346278747525794112,65377479808862089,346276399255899369,101003917857141999,43432698018143329,346277565153027181,87475653751293804,109154009288360544,1137457483721964,530221462956436606,346276399255935166,65611149323212812,87553423836400034,86416567013491968,43432698018144586,346277614075822092,7299249776308903,109154009287370607,98064003007332960,15]
def TR_item_r0_g4 : List ℕ := [tc_r0_g4_0,tc_r0_g4_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_g4_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g4 (decR (unp9 TR_item_r0_g4)) = true := by decide +kernel
theorem item_r0_g4 : J0L_g4.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g4_chk

def TR_item_r0_g5 : List ℕ := [97838861226542208,1057567436551369,8191609360331953,7289835526154016,1016020678018287,86416574232611281,65978311637836910,11422075221550190,353490385447159201,360733928496685068,90248952196219968,360704285016709417,97462852664039436,97914005941192718,87247764960035328,346276831318715241,396774061078792041,90248941032506605,527747104842564288,65603810787194990,7289885042943171,7296158832441408,51550200122130447,101676335832769633,7332875741832289,90248940993134607,97914005940857088,87247764960035328,65608825507430412,396774101847583593,940093135709197,7666319950544598,11046290159222797,43432706681459809,3607063149479049,65641286298305424,90699812614619145,678117172261400256,678148473251277131,77101650331595,108891792637655191,8323190045655552,82263811405838,50583382634926807,10820966763534337,527782268857025773,101681811146373230,80661423670369,911139027813846,944007010477112,991567646393808,389589514787599542,389560173441829743,389560699431540391,396802624721192077,65377486269628429,68532158344495980,90248989660338240,360704582128747680,389560695870855180,900172648256367,50615467043651433,65602587898782823,8323189960744033,389551163653979246,403985241751791945,911207527750753,1014455164208305,944792814082321,43432719464006932,389557808866364553,65642069016751113,991419827807250,353490385957651638,346277182428599436,93856585258907136,908830884985920,713879181196510,346274116925424534,111965776754360928,8275299057609097,65685886420451425,101112737571127305,90173820451267681,678117172261326912,396765084416395211,8267145319130215,87731494344042345,85329264170124,108284372634305811,353491477250807821,101894713705993071,101681815137297505,7332875740062817,90248940993134607,530296546963604736,389551163654043758,65226432108710209,87280625857181952,360704639205172236,54555185839321152,987653857445095,527780704017384630,389551163655813230,14503728436503553,68532132395704329,1020717220332684,1019937646818578,65833892993545392,65608487119471392,97913708828810697,389560165288100448,537886211997119143,95741527941863614,94464070278825024,111965776754360928,75936436136329,15111212524222518,7290222829452289,111890631412031337,64934438906964361,7740725040414825,65643633850627680,133908047702802447,50583383293276032,677094839313409,346279179581291960,97463194530066537,367919252523030541,360704622898278252,375132422664291661,65377486269628429,944007021610860,984004341876624,90624673011106993,527554485793599072,65377486136476909,944007021610860,940093217621904,101081240954930359,86416900284589161,11346865251075936,1134289506645600,101081240278992048,7366607709548352,11271720411238560,1127962901067360,389560660711945680,106492256724584460,11271720411253057,65076142613091936,87280625857181952,389560222364525580,7750877041419271,101709199052439649,7332875741832289,90248940993134607,97688274670315776,87247764960035328,683763398885388,411202448641410964,353490686340185100,90248940998461452,537886211997077568,95741527941863614,68757521707418688,90699812614297449,3607053983631244,977672763113616,678115671233188854,389557808892740940,3607022051306505,90324085781202097,527779137316262496,7300096821688430,65609290092091393,8267153472870912,527553703287899233,65377486136476909,944007021610860,940093217621904,101081240954930359,86416900284589161,11346865251075936,1134289506645600,82303818090960,15111213373569078,8267104550992897,8323454970087265,82263811405838,8267104550523607,346278813477470311,112191260090030305,99304567632102540,7666319950977037,7326614060826733,911570380102753,97387695594473522,97914005941741152,87247764960035328,68532401394864960,683425265702976,14335874626544688,112721198699622,944006999418003,86416574232611281,396765071583299434,389551163660218176,1127962901064001,86416574232611280,65978311637836910,11422075221550190,353490385447159201,389560660712349708,396803408550856716,65377486269628429,944007021610860,940093217621904,111890631921621271,64934438906964361,7296533813644137,65602547130636289,8323189960744033,117413754283886,677876485553041,87475922664072344,112116180487094880,11271721102158217,14503834014266976,87280625857683465,101081244393128544,7300073720669185,112491696225116169,4208204742317568,4841396497]
set_option maxHeartbeats 0 in
theorem item_r0_g5_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g5 (decR (unp9 TR_item_r0_g5)) = true := by decide +kernel
theorem item_r0_g5 : J0L_g5.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g5_chk

def tc_r0_g6_0 : List ℕ := [8126608782459744,92061832656909120,14655697848253248,678274480874309858,93630454389513236,7440218970864770,15115950358050830,123772810827203714,87473280673466221,913576628533252,57560992175011006,151341634300392578,172983308077736259,903319054361187,93630454816758910,87562401081026690,94842146536096911,7518487445544768,988730465236993,115272142187159326,172983323698607330,678115630470897990,678115704369328340,73715432271851724,101904121747060140,527525620751480845,988729360201741,172983308424432862,903319054361187,7290623475506302,19923657445545792,44935134240376129,94022501129045871,122796677478197871,15568296177108109,158555516068860290,115272142187241617,158555532118930658,678115630301028678,76034536648916,1109275072120894,65613156995001502,16154556284003437,678116976424078769,86416582306904278,101077611079725898,66057109099821888,86727198528194409,151341620107365598,14581245840695426,94093064934045708,87629075211580224,678117261804650304,44934994875995439,16004266788309422,94022501129000364,100996090280129871,678122625862224014,678113347253050390,37645953488106059,87468551511857580,37645954334823276,1576475208559022,678115630306199710,975317237674475,73715432256820044,87472497915732396,29166436536662028,87704228872912993,678117261802880832,86718629216867634,1034146369935168,65977880774982718,14589937037555726,108226423987845132,1964037574342668,987156533183998,912794713106494,93630454731796222,151341538409921664,86576909035282570,87628218980697228,76034526040896,115272142272195742,95059655200421088,15414875225654606,22778253631882370,15565140599833897,1726765465928834,87553024970785935,678126662965121856,1059185538192399,65987363560349758,93867646063785998,94693464263605056,66063193716622633,310070449649673,65658613440653566,21878960845731852,109260634375443650,911228432136205,151341539598159070,87545180418482314,29766795441538286,109198021905884836,912802104981517,1052875487694622,86870534170468318,87478002872377152,678117278032348992,15403108815581383,109120545192168780,101897949375744879,22179539836975116,109260634375443653,14888151524947981,94918124662751335,679401652091693449,903352184184405,172983308504943838,151341628263866496,904900963213632,912802866031678,1052875487694622,86870534170468414,87478002872377152,678116495278982976,158555426639818956,93795501369204976,165769427920832748,984001204721489,14581246007773150,16154556432593196,678867028522207198,678117171867533588,65608532493909622,93639766275589257,86733460590446786,86585519368305807,124287848386302159,15853977304226220,16154556432594061,678115671499507678,21727025378537676,66063242723919169,109111910395392194,109110369340994892,44934994865332419,172983307648584110,44183547313856642,109114258668688524,109115049580284781,678116976339142947,87250219352930901,94240891565420352,101461831163126884,16154556284750703,678116454255637932,73715432267428427,101901072253171116,527525621426534413,913585037064205,172983308420045950,978463802171528,29157745090186462,678116503520483136,86719983500842575,94909569380849472,86726555484484416,678115704361365312,65001014343512855,102214844156814441,151341636329092335,678115630301028678,303817053450454,115272150425913406,158555521936522470,15332766859017040,21878961353570316,151346397849972588,174710055784220064,117073952594750686,678115671499526302,65001039554064971,87704930008499529,1059144845534317,678116389536352414,678117261816125204,44859850128185103,16154556283931054,94398224868054444,151341642454119567,66128169760203077,161346384672780,86416583573073886,86727198529107077,29841924221633676,913585717426180,57560975698527742,94020935614379248,86959677591678253,94173573383046351,101386686415316079,101371814016501903,188547607136896141,903409592057664,912011954376862,678116413995634846,678117278038644501,678116976348082375,678115671499635188,95582553882145355,44183547281121708,109114283129943372,37645954243605799,87620447291684270,95000165600376006,87629002333029615,679325724584351113,86416558004247766,86961243107359878,101386686414450351,1052818153251951,7298540916131998,43971533519173646,87703332047881348,94842114770535564,304591655706432,136913829641701438,94246369856926949,158555516078344334,151341629365435216,15331118616125765,151346397849972588,174710055784220064,117073952594750686,678115671499526302,65001039554064971,87704930008499529,22778294485451918,117149097511462761,678116976348092846,87250219352930901,94240891565420352,101461831163126884,16154556284750703,37871388412786092,678117171094319532,904917705062999,160564476268702,959001883013086,14805921952947454,109185489627639660,912027158525965,7290819164953726,29543741937727502,87703332047881346,94693358260520077,155084911718208,1109275072120894,65613156995001502,95582554720819309,678116976339171756,678117172125127700,94464115653262966,678115704527704896,678115613997085259,28941793547269749,29992287950144644,101983271267285005,165782017007537004,678115614328871330,99275630020670711,86727338235196224,94909569380849472,678115704527704896,101677896858415691,8200294114212672,165769428595250305,95357120561520976,94981396917115309,109265339075919085,109111926702846057,87704204326798564,94842114770535564,99275703817392960,678116503515165504,44183547228027084,95000165598579948,94692641242154127,679401652091692297,151341628861947477,22546588086771946,109185489627639660,158568912129226861,15403108897835430,94687176463332590,109123659915964612,109118196918891756,87861414565417346,903333161467119,988641347717182,29758112330215390,1576475357294796,117073952594778541,15403108903080094,94687176463332590,117149097518613601,73940867361093038,1052818153271724,527525630010411166,988729105397773,86416558943718622,1052817573861510,86720244674846782,87553147620178752,7366656893017920,66063242723919169,109111926702846340,87704228872914156,106490382448213824,66057109099821888,14581244818696425,109110344879812908,109185489627639650,158568912129226861,678116976430336422,86416582306904278,101077611079725898,66057109099821888,44183546540541801,102131147918869644,678115696204062528,151872421146828,86416567265619934,151341620107457681,115272142103191682,151341634300401798,165769427919413472,984001204721489,86416558943718622,158555515899074694,678115614760640657,678115704369329781,172983315812071029,958977337827555,29844224507070526,86726448633065569,99268683456770880,86727338235196224]
def tc_r0_g6_1 : List ℕ := [94909569380849472,99275712141016896,1127342281070400,73114471575743710,16154687590171778,87026994761647983,73715432259411070,101908907984795052,44859850124608609,678116976348968366,678115614763275284,678116502592175637,44183547228027084,678117237002709228,65602254627700246,94694239139936270,109273174807542633,94918018834171105,87553833124037964,526767153752503104,527603121763596301,108224858643904525,29766763166368617,678115720668017472,15027385248166369,679009612562805900,109118172457617612,987939026417676,678107094030896350,73039733849872917,1052891782080478,65613156995001502,108224858643904525,678115613817391492,678115712607991413,678117171273127119,903319574575701,527526420920029150,108224858982758413,679012735440237417,109118172457617995,987938695526412,678109442304338686,44484126305966613,151349455563044173,158555515904381784,158555525155273552,14654018008838982,117149097511462761,678117171103259054,903319574575700,527526404612575390,988729105397773,86416558943718622,117073951766665350,678117172176443821,94464115653262966,28941809926468416,87861414565398916,903414698736879,988641347717182,29758112330123230,117149097511462761,678117171103259054,903335882029653,1964038423728286,678117172123239934,678115614423546453,678117269884907734,678115606269819477,172983315812069590,139491]
def TR_item_r0_g6 : List ℕ := [tc_r0_g6_0,tc_r0_g6_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_g6_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g6 (decR (unp9 TR_item_r0_g6)) = true := by decide +kernel
theorem item_r0_g6 : J0L_g6.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g6_chk

def TR_item_r0_g7 : List ℕ := [90624578345322816,14580458396432041,68982985861878733,22705464508712073,86718703147058497,339717653218368,527554485995177142,908856669045998,360704280601783638,346276831309212684,75960557134861,102162416746071319,29315922794772577,190211173226508,527556051425821878,90399239106528493,360704199065403456,534848221933848781,69058137477050494,93869240098085097,29157748560216864,944006917166223,69058137476267476,7299656700825996,1052042672531616,86655339818174359,43432703200812096,360694805629999117,87250171225081153,389559782232829728,389559864865278340,104902170375215332,7933251400183680,389560654888502412,86948725268201488,360701933179544640,106489900286023684,678106999742921582,87471654684439009,112266273868595904,7517716057539264,382347859475414017,389559782224752783,101070587302107433,14805064574633289,1992902399558786,353490735262161364,1169440352797836,8230699222107315,346277597768432641,903319829738510,678148474281772374,944006915377639,102162417933386929,65988495654406465,97988858249296910,683449981720969,65611354306314674,94834253818238988,367918486073197632,353491460943353858,1019933491138957,101076063340954804,403987590289774656,911529612656652,911726611071219,101148769445807283,14889243616155661,900775986757735,44192234587945070,14845785303712898,29769094502352110,102163199505630340,29165633299150952,367919252523048972,97688274670200493,396775236392994698,14731941914966889,14335524270749090,1549255902438,65608487714027666,903319829720076,86870557562832054,534739545322800288,87250537341371902,101072149506123552,389559782232774816,101076062193063948,403987590289774752,92062932224772108,534731607502755852,87250537341371902,101070583993198272,403987573812451392,389552345864811369,99276004496148492,940875893544973,97613133576367446,375133205381419202,903327216784332,86726534498474263,7291417858785984,389561339507034447,87285322318981455,303820777304452,600196907926807,86726530263628812,15027988444282944,367908750342199309,360704256782009474,389561405409175887,101678004036136033,1094296505661504,86649379359751636,90624672966500364,7296187789081993,389552345863926640,360704598437431311,90474378880389517,21876641513998944,389560660703483916,94466781405324398,112116179977486848,403987659925598412,90248960944494820,87475609242032521,87525754662836928,14805925254775488,44300178174837998,90549531781927394,396773695338697610,389560173441731340,108284804666063143,112341512215250798,44192605000246382,1016020679787652,375132422623639825,101226227352302605,11271819407819908,534731689814575393,57561317135862526,65644417538731008,65602156953176076,65979877163636750,87480676286014569,65643634877939594,7300121804310540,903319824439310,7300015756739768,904917954935822,87525754662833336,99275621686415424,360704598437468173,396775235301350618,945572430976137,396765884027438355,69058137400923085,389559782572435689,4057923549081797,69058137486754942,87733059649045737,29157063732080836,987094859232399,396773662637649078,54555184932434317,678148474281773187,1019934421079052,65001105084581043,108518417219618121,94758758214682478,1063111801048128,94125059725207447,367919268830484493,367919301445906284,90699727096940556,7366631299278720,389560655273868302,86801675937288302,900176044742953,984004596725869,86720269167822003,29165576138114208,21877287453047820,11271819322885250,527517794024756353,93790804859487469,941658773816450,1059144758951378,7897357795001527,99275704118969665,360704598437468173,396775235301350618,945572430976137,396775235301230934,1020717180556425,149328505996471,8266811788311566,86801675935500676,4057923548994624,69058137486755326,389560597593681129,1053216913508160,303784181057431,911529612711986,111965784823056627,375132414476961996,86416900295323500,94464441285683424,14737890217149216,396773678875032588,411202342258902156,97913704673956812,87695511022347364,94814697355849932,86727216182137920,57618903160973472,6245802640610,87475609326956787,360704622888451776,389561405409175887,93630796085161836,367919309598641376,65602156953176076,101677897964731406,11346971844119712,87735408097592557,987652967897100,389560680320036118,90624602721568620,367918180381886976,367919252523030530,14335536830359789,65644417707706368,29198432180717376,389559782232825026,1052834891157516,90624663876318103,65643634877939594,944006108480652,396767506618221842,6252051124237,15027388718100723,102123302337976333,102163982385522537,14587552138917985,389560660712349708,16392138571459597,8190875251828896,389560655273868302,86720269127159918,15404779195384992,7331310574451724,101070542723816844,396775235301355680,1997598900327561,87286105076891092,69058138628949122,987094944167041,57]
set_option maxHeartbeats 0 in
theorem item_r0_g7_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g7 (decR (unp9 TR_item_r0_g7)) = true := by decide +kernel
theorem item_r0_g7 : J0L_g7.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g7_chk

set_option maxHeartbeats 0 in
theorem rf : RF mm TT true RR base.toFinset := by
  have rok_0_0 : rok (327690, 3) = true := by decide +kernel
  have rfe_0_0 : RF mm TT true [(327690, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 327690 3 0 262146 65544 ones_lit_0_0 RL_lit_0_0 bz_lit_0_0
      (fun _ he => by simp at he) rok_0_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_0
  have rok_0_1 : rok (168960, 3) = true := by decide +kernel
  have rfe_0_1 : RF mm TT true [(168960, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 168960 3 0 36864 132096 ones_lit_0_1 RL_lit_0_1 bz_lit_0_1
      (fun _ he => by simp at he) rok_0_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_1
  have rok_0_2 : rok (101376, 3) = true := by decide +kernel
  have rfe_0_2 : RF mm TT true [(101376, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 101376 3 0 34816 66560 ones_lit_0_2 RL_lit_0_2 bz_lit_0_2
      (fun _ he => by simp at he) rok_0_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_2
  have rok_0_3 : rok (393600, 3) = true := by decide +kernel
  have rfe_0_3 : RF mm TT true [(393600, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 393600 3 0 262272 131328 ones_lit_0_3 RL_lit_0_3 bz_lit_0_3
      (fun _ he => by simp at he) rok_0_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_3
  have rok_0_4 : rok (164000, 3) = true := by decide +kernel
  have rfe_0_4 : RF mm TT true [(164000, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 164000 3 0 32896 131104 ones_lit_0_4 RL_lit_0_4 bz_lit_0_4
      (fun _ he => by simp at he) rok_0_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_4
  have rok_0_5 : rok (405504, 3) = true := by decide +kernel
  have rfe_0_5 : RF mm TT true [(405504, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 405504 3 0 266240 139264 ones_lit_0_5 RL_lit_0_5 bz_lit_0_5
      (fun _ he => by simp at he) rok_0_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_5
  have rok_0_6 : rok (98307, 3) = true := by decide +kernel
  have rfe_0_6 : RF mm TT true [(98307, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 98307 3 0 32770 65537 ones_lit_0_6 RL_lit_0_6 bz_lit_0_6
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
  have rok_0_9 : rok (439309, 4) = true := by decide +kernel
  have rfe_0_9 : RF mm TT true [(439309, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 439309 4 0 299008 140301 ones_lit_0_9 RL_lit_0_9 bz_lit_0_9
      (fun _ he => by simp at he) rok_0_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_9
  have rok_0_10 : rok (372064, 4) = true := by decide +kernel
  have rfe_0_10 : RF mm TT true [(372064, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 372064 4 0 296960 75104 ones_lit_0_10 RL_lit_0_10 bz_lit_0_10
      (fun _ he => by simp at he) rok_0_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_10
  have rf0 : RF mm TT true RL0 base.toFinset := rf_append rfe_0_0 (rf_append rfe_0_1 (rf_append rfe_0_2 (rf_append rfe_0_3 (rf_append rfe_0_4 (rf_append rfe_0_5 (rf_append rfe_0_6 (rf_append rfe_0_7 (rf_append rfe_0_8 (rf_append rfe_0_9 (rfe_0_10))))))))))
  have rok_1_0 : rok (28114970, 5) = true := by decide +kernel
  have rfe_1_0 : RF mm TT true [(28114970, 5)] base.toFinset :=
    rf_entry_lit (RL0) [327690] 28114970 5 0 10747906 17367064 ones_lit_1_0 RL_lit_1_0 bz_lit_1_0
      (rf0) rok_1_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_0
  have rok_1_1 : rok (23069398, 5) = true := by decide +kernel
  have rfe_1_1 : RF mm TT true [(23069398, 5)] base.toFinset :=
    rf_entry_lit (RL0) [198] 23069398 5 0 6291586 16777812 ones_lit_1_1 RL_lit_1_1 bz_lit_1_1
      (rf0) rok_1_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_1
  have rok_1_2 : rok (22729728, 5) = true := by decide +kernel
  have rfe_1_2 : RF mm TT true [(22729728, 5)] base.toFinset :=
    rf_entry_lit (RL0) [168960] 22729728 5 0 5279744 17449984 ones_lit_1_2 RL_lit_1_2 bz_lit_1_2
      (rf0) rok_1_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_2
  have rok_1_3 : rok (473102, 6) = true := by decide +kernel
  have rfe_1_3 : RF mm TT true [(473102, 6)] base.toFinset :=
    rf_entry_lit (RL0) [327690, 405504, 337920] 473102 6 0 268290 204812 ones_lit_1_3 RL_lit_1_3 bz_lit_1_3
      (rf0) rok_1_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_3
  have rok_1_4 : rok (236768, 6) = true := by decide +kernel
  have rfe_1_4 : RF mm TT true [(236768, 6)] base.toFinset :=
    rf_entry_lit (RL0) [168960, 101376, 164000] 236768 6 0 39040 197728 ones_lit_1_4 RL_lit_1_4 bz_lit_1_4
      (rf0) rok_1_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_4
  have rok_1_5 : rok (473536, 6) = true := by decide +kernel
  have rfe_1_5 : RF mm TT true [(473536, 6)] base.toFinset :=
    rf_entry_lit (RL0) [393600, 405504, 337920] 473536 6 0 268416 205120 ones_lit_1_5 RL_lit_1_5 bz_lit_1_5
      (rf0) rok_1_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_5
  have rok_1_6 : rok (236551, 6) = true := by decide +kernel
  have rfe_1_6 : RF mm TT true [(236551, 6)] base.toFinset :=
    rf_entry_lit (RL0) [168960, 101376, 98307] 236551 6 0 38914 197637 ones_lit_1_6 RL_lit_1_6 bz_lit_1_6
      (rf0) rok_1_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_6
  have rok_1_7 : rok (15153152, 5) = true := by decide +kernel
  have rfe_1_7 : RF mm TT true [(15153152, 5)] base.toFinset :=
    rf_entry_lit (RL0) [405504, 337920] 15153152 5 0 14948352 204800 ones_lit_1_7 RL_lit_1_7 bz_lit_1_7
      (rf0) rok_1_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_7
  have rok_1_8 : rok (14070784, 5) = true := by decide +kernel
  have rfe_1_8 : RF mm TT true [(14070784, 5)] base.toFinset :=
    rf_entry_lit (RL0) [168960, 405504] 14070784 5 0 13930496 140288 ones_lit_1_8 RL_lit_1_8 bz_lit_1_8
      (rf0) rok_1_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_8
  have rok_1_9 : rok (7576576, 5) = true := by decide +kernel
  have rfe_1_9 : RF mm TT true [(7576576, 5)] base.toFinset :=
    rf_entry_lit (RL0) [168960, 101376] 7576576 5 0 7378944 197632 ones_lit_1_9 RL_lit_1_9 bz_lit_1_9
      (rf0) rok_1_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_9
  have rok_1_10 : rok (371723, 4) = true := by decide +kernel
  have rfe_1_10 : RF mm TT true [(371723, 4)] base.toFinset :=
    rf_entry_lit (RL0) [327690] 371723 4 0 296962 74761 ones_lit_1_10 RL_lit_1_10 bz_lit_1_10
      (rf0) rok_1_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_10
  have rok_1_11 : rok (439712, 4) = true := by decide +kernel
  have rfe_1_11 : RF mm TT true [(439712, 4)] base.toFinset :=
    rf_entry_lit (RL0) [168960] 439712 4 0 299136 140576 ones_lit_1_11 RL_lit_1_11 bz_lit_1_11
      (rf0) rok_1_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_11
  have rf1 : RF mm TT true RL1 base.toFinset := rf_append rfe_1_0 (rf_append rfe_1_1 (rf_append rfe_1_2 (rf_append rfe_1_3 (rf_append rfe_1_4 (rf_append rfe_1_5 (rf_append rfe_1_6 (rf_append rfe_1_7 (rf_append rfe_1_8 (rf_append rfe_1_9 (rf_append rfe_1_10 (rfe_1_11)))))))))))
  have rok_2_0 : rok (31388672, 6) = true := by decide +kernel
  have rfe_2_0 : RF mm TT true [(31388672, 6)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [22729728, 14070784] 31388672 6 0 13930496 17458176 ones_lit_2_0 RL_lit_2_0 bz_lit_2_0
      (rf_append (rf0) rf1) rok_2_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_0
  have rok_2_1 : rok (32440350, 6) = true := by decide +kernel
  have rfe_2_1 : RF mm TT true [(32440350, 6)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [28114970] 32440350 6 0 14942210 17498140 ones_lit_2_1 RL_lit_2_1 bz_lit_2_1
      (rf_append (rf0) rf1) rok_2_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_1
  have rok_2_2 : rok (31458270, 6) = true := by decide +kernel
  have rfe_2_2 : RF mm TT true [(31458270, 6)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [23069398] 31458270 6 0 14680194 16778076 ones_lit_2_2 RL_lit_2_2 bz_lit_2_2
      (rf_append (rf0) rf1) rok_2_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_2
  have rok_2_3 : rok (507360, 7) = true := by decide +kernel
  have rfe_2_3 : RF mm TT true [(507360, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [236768, 473536, 372064, 439712] 507360 7 0 301184 206176 ones_lit_2_3 RL_lit_2_3 bz_lit_2_3
      (rf_append (rf0) rf1) rok_2_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_3
  have rok_2_4 : rok (506895, 7) = true := by decide +kernel
  have rfe_2_4 : RF mm TT true [(506895, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [473102, 236551, 439309, 371723] 506895 7 0 301058 205837 ones_lit_2_4 RL_lit_2_4 bz_lit_2_4
      (rf_append (rf0) rf1) rok_2_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_4
  have rok_2_5 : rok (236775, 7) = true := by decide +kernel
  have rfe_2_5 : RF mm TT true [(236775, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [236768, 236551] 236775 7 0 39042 197733 ones_lit_2_5 RL_lit_2_5 bz_lit_2_5
      (rf_append (rf0) rf1) rok_2_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_5
  have rok_2_6 : rok (15153166, 7) = true := by decide +kernel
  have rfe_2_6 : RF mm TT true [(15153166, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [473102, 15153152] 15153166 7 0 14948354 204812 ones_lit_2_6 RL_lit_2_6 bz_lit_2_6
      (rf_append (rf0) rf1) rok_2_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_6
  have rok_2_7 : rok (7576583, 7) = true := by decide +kernel
  have rfe_2_7 : RF mm TT true [(7576583, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [236551, 7576576] 7576583 7 0 7378946 197637 ones_lit_2_7 RL_lit_2_7 bz_lit_2_7
      (rf_append (rf0) rf1) rok_2_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_7
  have rok_2_8 : rok (15153600, 7) = true := by decide +kernel
  have rfe_2_8 : RF mm TT true [(15153600, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [473536, 15153152] 15153600 7 0 14948480 205120 ones_lit_2_8 RL_lit_2_8 bz_lit_2_8
      (rf_append (rf0) rf1) rok_2_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_8
  have rf2 : RF mm TT true RL2 base.toFinset := rf_append rfe_2_0 (rf_append rfe_2_1 (rf_append rfe_2_2 (rf_append rfe_2_3 (rf_append rfe_2_4 (rf_append rfe_2_5 (rf_append rfe_2_6 (rf_append rfe_2_7 (rfe_2_8))))))))
  have rok_3_0 : rok (777975, 7) = true := by decide +kernel
  have rfe_3_0 : RF mm TT true [(777975, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [236775] 777975 7 0 39042 738933 ones_lit_3_0 RL_lit_3_0 bz_lit_3_0
      (rf_append (rf_append (rf0) rf1) rf2) rok_3_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_3_0
  have rok_3_1 : rok (32441310, 7) = true := by decide +kernel
  have rfe_3_1 : RF mm TT true [(32441310, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [32440350, 31458270] 32441310 7 0 14942338 17498972 ones_lit_3_1 RL_lit_3_1 bz_lit_3_1
      (rf_append (rf_append (rf0) rf1) rf2) rok_3_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_3_1
  have rok_3_2 : rok (31488990, 7) = true := by decide +kernel
  have rfe_3_2 : RF mm TT true [(31488990, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [31458270] 31488990 7 0 14686338 16802652 ones_lit_3_2 RL_lit_3_2 bz_lit_3_2
      (rf_append (rf_append (rf0) rf1) rf2) rok_3_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_3_2
  have rok_3_3 : rok (507375, 8) = true := by decide +kernel
  have rfe_3_3 : RF mm TT true [(507375, 8)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [507360, 506895] 507375 8 0 301186 206189 ones_lit_3_3 RL_lit_3_3 bz_lit_3_3
      (rf_append (rf_append (rf0) rf1) rf2) rok_3_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_3_3
  have chk_e_3_4 : JL_3_4.all (sJ 16235535 16029698 ones_lit_3_4 205837 RL_lit_3_4) = true := by
    rw [JL_3_4_eq, JL_3_4_lit]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨item_e_3_4_g0, item_e_3_4_g1⟩
  have rok_3_4 : rok (16235535, 8) = true := by decide +kernel
  have rfe_3_4 : RF mm TT true [(16235535, 8)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [506895, 15153166, 7576583] 16235535 8 0 16029698 205837 ones_lit_3_4 RL_lit_3_4 bz_lit_3_4
      (rf_append (rf_append (rf0) rf1) rf2) rok_3_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      chk_e_3_4
  have rf3 : RF mm TT true RL3 base.toFinset := rf_append rfe_3_0 (rf_append rfe_3_1 (rf_append rfe_3_2 (rf_append rfe_3_3 (rfe_3_4))))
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
    exact ⟨item_r0_g0, item_r0_g1, item_r0_g2, item_r0_g3, item_r0_g4, item_r0_g5, item_r0_g6, item_r0_g7⟩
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
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16029826 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hM, _, hs, hR⟩
  exact PEqualNP.Outside.V_meta_123855__k10.Inf.lowR C.size (by omega) (PEqualNP.Outside.V_meta_123855__k10.Inf.bridge C hM hR)

end PEqualNP.Outside.V_meta_123855__k10

theorem PEqualNP.Outside.V_meta_123855__k10 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16029826 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16029826 (5 * i.val + j.val)) C →
  10 ≤ C.size) :=
  ⟨PEqualNP.Outside.V_meta_123855__k10.sup_main, fun C h1 h2 h3 => by
    by_contra h
    exact PEqualNP.Outside.V_meta_123855__k10.inf_main ⟨C, h1, h2, by omega, h3⟩⟩
