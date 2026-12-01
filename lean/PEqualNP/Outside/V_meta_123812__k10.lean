import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123812__k10

namespace Sup

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.not, [9]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [3, 7]⟩, ⟨GateOp.and, [5, 11]⟩, ⟨GateOp.and, [4, 10]⟩, ⟨GateOp.and, [6, 12]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [13, 18]⟩], 19⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15862849 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.V_meta_123812__k10.Sup.C0, PEqualNP.Outside.V_meta_123812__k10.Sup.m0, PEqualNP.Outside.V_meta_123812__k10.Sup.r0, by decide, ?_⟩
  intro u v
  rw [PEqualNP.Outside.V_meta_123812__k10.Sup.eval_eq_outM u v]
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

def TAB : ℕ := 15862849
def AF (i : Fin 5) (j : Fin 5) : Bool := Nat.testBit TAB (5 * i.val + j.val)
def mm : ℕ := 2 ^ 25 - 1
def TT : ℕ := TAB
def ones : List ℕ := (List.range 25).filter fun p => TAB.testBit p
def zers : ℕ := mm ^^^ TT
def xs : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]
def base : List ℕ := xs ++ [0, mm]

def RL0 : List (ℕ × ℕ) := [(168960, 3), (202752, 3), (196800, 3), (99, 3), (163845, 3)]
def RL1 : List (ℕ × ℕ) := [(19923571, 5), (23812096, 5), (22729728, 5), (22708245, 5), (236768, 6), (236551, 6), (7576576, 5)]
def RL2 : List (ℕ × ℕ) := [(31359005, 6), (28312443, 6), (31388672, 6), (32471040, 6), (236775, 7), (7576583, 7), (7576800, 7)]
def RL3 : List (ℕ × ℕ) := [(28340091, 7)]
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

def ones_lit_0_0 : List ℕ := [10, 17]
def RL_lit_0_0 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_0 : List ℕ := [5120, 163840, 33792, 135168, 0, 168960]
def EJ_0_0 := exN 168960 132096 ones_lit_0_0 36864 RL_lit_0_0 0
  ((jobs0N ones_lit_0_0 36864 168960 RL_lit_0_0 bz_lit_0_0 3).filter
    fun j => !(skipJ 168960 132096 ones_lit_0_0 36864 RL_lit_0_0 j))
def ones_lit_0_1 : List ℕ := [11, 17]
def RL_lit_0_1 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_1 : List ℕ := [6144, 196608, 67584, 135168, 0, 202752]
def EJ_0_1 := exN 202752 133120 ones_lit_0_1 69632 RL_lit_0_1 0
  ((jobs0N ones_lit_0_1 69632 202752 RL_lit_0_1 bz_lit_0_1 3).filter
    fun j => !(skipJ 202752 133120 ones_lit_0_1 69632 RL_lit_0_1 j))
def ones_lit_0_2 : List ℕ := [6, 17]
def RL_lit_0_2 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_2 : List ℕ := [192, 196608, 65600, 131200, 0, 196800]
def EJ_0_2 := exN 196800 131136 ones_lit_0_2 65664 RL_lit_0_2 0
  ((jobs0N ones_lit_0_2 65664 196800 RL_lit_0_2 bz_lit_0_2 3).filter
    fun j => !(skipJ 196800 131136 ones_lit_0_2 65664 RL_lit_0_2 j))
def ones_lit_0_3 : List ℕ := [0, 6]
def RL_lit_0_3 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_3 : List ℕ := [3, 96, 33, 66, 0, 99]
def EJ_0_3 := exN 99 65 ones_lit_0_3 34 RL_lit_0_3 0
  ((jobs0N ones_lit_0_3 34 99 RL_lit_0_3 bz_lit_0_3 3).filter
    fun j => !(skipJ 99 65 ones_lit_0_3 34 RL_lit_0_3 j))
def ones_lit_0_4 : List ℕ := [0, 17]
def RL_lit_0_4 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_4 : List ℕ := [5, 163840, 32769, 131076, 0, 163845]
def EJ_0_4 := exN 163845 131073 ones_lit_0_4 32772 RL_lit_0_4 0
  ((jobs0N ones_lit_0_4 32772 163845 RL_lit_0_4 bz_lit_0_4 3).filter
    fun j => !(skipJ 163845 131073 ones_lit_0_4 32772 RL_lit_0_4 j))
def ones_lit_1_0 : List ℕ := [0, 6, 20, 21]
def RL_lit_1_0 : List (ℕ × ℕ) := [(99, 3)]
def bz_lit_1_0 : List ℕ := [19, 608, 19922944, 1048609, 2097218, 16777744, 0, 19923571]
def EJ_1_0 := exN 19923571 3145793 ones_lit_1_0 16777778 RL_lit_1_0 0
  ((jobs0N ones_lit_1_0 16777778 19923571 RL_lit_1_0 bz_lit_1_0 5).filter
    fun j => !(skipJ 19923571 3145793 ones_lit_1_0 16777778 RL_lit_1_0 j))
def ones_lit_1_1 : List ℕ := [11, 17, 21, 22]
def RL_lit_1_1 : List (ℕ × ℕ) := [(202752, 3)]
def bz_lit_1_1 : List ℕ := [22528, 720896, 23068672, 2164736, 4329472, 17317888, 0, 23812096]
def EJ_1_1 := exN 23812096 6424576 ones_lit_1_1 17387520 RL_lit_1_1 0
  ((jobs0N ones_lit_1_1 17387520 23812096 RL_lit_1_1 bz_lit_1_1 5).filter
    fun j => !(skipJ 23812096 6424576 ones_lit_1_1 17387520 RL_lit_1_1 j))
def ones_lit_1_2 : List ℕ := [10, 17, 20, 22]
def RL_lit_1_2 : List (ℕ × ℕ) := [(168960, 3)]
def bz_lit_1_2 : List ℕ := [21504, 688128, 22020096, 1082368, 4329472, 17317888, 0, 22729728]
def EJ_1_2 := exN 22729728 5374976 ones_lit_1_2 17354752 RL_lit_1_2 0
  ((jobs0N ones_lit_1_2 17354752 22729728 RL_lit_1_2 bz_lit_1_2 5).filter
    fun j => !(skipJ 22729728 5374976 ones_lit_1_2 17354752 RL_lit_1_2 j))
def ones_lit_1_3 : List ℕ := [0, 17, 20, 22]
def RL_lit_1_3 : List (ℕ × ℕ) := [(163845, 3)]
def bz_lit_1_3 : List ℕ := [21, 688128, 22020096, 1081345, 4325380, 17301520, 0, 22708245]
def EJ_1_3 := exN 22708245 5373953 ones_lit_1_3 17334292 RL_lit_1_3 0
  ((jobs0N ones_lit_1_3 17334292 22708245 RL_lit_1_3 bz_lit_1_3 5).filter
    fun j => !(skipJ 22708245 5373953 ones_lit_1_3 17334292 RL_lit_1_3 j))
def ones_lit_1_4 : List ℕ := [6, 10, 11, 17]
def RL_lit_1_4 : List (ℕ × ℕ) := [(168960, 3), (202752, 3), (196800, 3)]
def bz_lit_1_4 : List ℕ := [224, 7168, 229376, 33824, 67648, 135296, 0, 236768]
def EJ_1_4 := exN 236768 134208 ones_lit_1_4 102560 RL_lit_1_4 0
  ((jobs0N ones_lit_1_4 102560 236768 RL_lit_1_4 bz_lit_1_4 6).filter
    fun j => !(skipJ 236768 134208 ones_lit_1_4 102560 RL_lit_1_4 j))
def ones_lit_1_5 : List ℕ := [0, 10, 11, 17]
def RL_lit_1_5 : List (ℕ × ℕ) := [(168960, 3), (202752, 3), (163845, 3)]
def bz_lit_1_5 : List ℕ := [7, 7168, 229376, 33793, 67586, 135172, 0, 236551]
def EJ_1_5 := exN 236551 134145 ones_lit_1_5 102406 RL_lit_1_5 0
  ((jobs0N ones_lit_1_5 102406 236551 RL_lit_1_5 bz_lit_1_5 6).filter
    fun j => !(skipJ 236551 134145 ones_lit_1_5 102406 RL_lit_1_5 j))
def ones_lit_1_6 : List ℕ := [10, 11, 17, 20, 21, 22]
def RL_lit_1_6 : List (ℕ × ℕ) := [(168960, 3), (202752, 3)]
def bz_lit_1_6 : List ℕ := [7168, 229376, 7340032, 1082368, 2164736, 4329472, 0, 7576576]
def EJ_1_6 := exN 7576576 7474176 ones_lit_1_6 102400 RL_lit_1_6 0
  ((jobs0N ones_lit_1_6 102400 7576576 RL_lit_1_6 bz_lit_1_6 5).filter
    fun j => !(skipJ 7576576 7474176 ones_lit_1_6 102400 RL_lit_1_6 j))
def ones_lit_2_0 : List ℕ := [0, 17, 20, 22, 23]
def RL_lit_2_0 : List (ℕ × ℕ) := [(22708245, 5)]
def bz_lit_2_0 : List ℕ := [29, 950272, 30408704, 1081345, 4325380, 8650760, 17301520, 0, 31359005]
def EJ_2_0 := exN 31359005 13762561 ones_lit_2_0 17596444 RL_lit_2_0 0
  ((jobs0N ones_lit_2_0 17596444 31359005 RL_lit_2_0 bz_lit_2_0 6).filter
    fun j => !(skipJ 31359005 13762561 ones_lit_2_0 17596444 RL_lit_2_0 j))
def ones_lit_2_1 : List ℕ := [0, 6, 20, 21, 23]
def RL_lit_2_1 : List (ℕ × ℕ) := [(19923571, 5)]
def bz_lit_2_1 : List ℕ := [27, 864, 28311552, 1048609, 2097218, 8388872, 16777744, 0, 28312443]
def EJ_2_1 := exN 28312443 11534401 ones_lit_2_1 16778042 RL_lit_2_1 0
  ((jobs0N ones_lit_2_1 16778042 28312443 RL_lit_2_1 bz_lit_2_1 6).filter
    fun j => !(skipJ 28312443 11534401 ones_lit_2_1 16778042 RL_lit_2_1 j))
def ones_lit_2_2 : List ℕ := [10, 17, 20, 22, 23]
def RL_lit_2_2 : List (ℕ × ℕ) := [(22729728, 5)]
def bz_lit_2_2 : List ℕ := [29696, 950272, 30408704, 1082368, 4329472, 8658944, 17317888, 0, 31388672]
def EJ_2_2 := exN 31388672 13763584 ones_lit_2_2 17625088 RL_lit_2_2 0
  ((jobs0N ones_lit_2_2 17625088 31388672 RL_lit_2_2 bz_lit_2_2 6).filter
    fun j => !(skipJ 31388672 13763584 ones_lit_2_2 17625088 RL_lit_2_2 j))
def ones_lit_2_3 : List ℕ := [11, 17, 21, 22, 23]
def RL_lit_2_3 : List (ℕ × ℕ) := [(23812096, 5)]
def bz_lit_2_3 : List ℕ := [30720, 983040, 31457280, 2164736, 4329472, 8658944, 17317888, 0, 32471040]
def EJ_2_3 := exN 32471040 14813184 ones_lit_2_3 17657856 RL_lit_2_3 0
  ((jobs0N ones_lit_2_3 17657856 32471040 RL_lit_2_3 bz_lit_2_3 6).filter
    fun j => !(skipJ 32471040 14813184 ones_lit_2_3 17657856 RL_lit_2_3 j))
def ones_lit_2_4 : List ℕ := [0, 6, 10, 11, 17]
def RL_lit_2_4 : List (ℕ × ℕ) := [(236768, 6), (236551, 6)]
def bz_lit_2_4 : List ℕ := [7, 224, 7168, 229376, 33825, 67650, 135300, 0, 236775]
def EJ_2_4 := exN 236775 134209 ones_lit_2_4 102566 RL_lit_2_4 0
  ((jobs0N ones_lit_2_4 102566 236775 RL_lit_2_4 bz_lit_2_4 7).filter
    fun j => !(skipJ 236775 134209 ones_lit_2_4 102566 RL_lit_2_4 j))
def ones_lit_2_5 : List ℕ := [0, 10, 11, 17, 20, 21, 22]
def RL_lit_2_5 : List (ℕ × ℕ) := [(236551, 6), (7576576, 5)]
def bz_lit_2_5 : List ℕ := [7, 7168, 229376, 7340032, 1082369, 2164738, 4329476, 0, 7576583]
def EJ_2_5 := exN 7576583 7474177 ones_lit_2_5 102406 RL_lit_2_5 0
  ((jobs0N ones_lit_2_5 102406 7576583 RL_lit_2_5 bz_lit_2_5 7).filter
    fun j => !(skipJ 7576583 7474177 ones_lit_2_5 102406 RL_lit_2_5 j))
def ones_lit_2_6 : List ℕ := [6, 10, 11, 17, 20, 21, 22]
def RL_lit_2_6 : List (ℕ × ℕ) := [(236768, 6), (7576576, 5)]
def bz_lit_2_6 : List ℕ := [224, 7168, 229376, 7340032, 1082400, 2164800, 4329600, 0, 7576800]
def EJ_2_6 := exN 7576800 7474240 ones_lit_2_6 102560 RL_lit_2_6 0
  ((jobs0N ones_lit_2_6 102560 7576800 RL_lit_2_6 bz_lit_2_6 7).filter
    fun j => !(skipJ 7576800 7474240 ones_lit_2_6 102560 RL_lit_2_6 j))
def ones_lit_3_0 : List ℕ := [0, 6, 10, 11, 20, 21, 23]
def RL_lit_3_0 : List (ℕ × ℕ) := [(28312443, 6)]
def bz_lit_3_0 : List ℕ := [27, 864, 27648, 28311552, 1049633, 2099266, 8397064, 16794128, 0, 28340091]
def EJ_3_0 := exN 28340091 11537473 ones_lit_3_0 16802618 RL_lit_3_0 0
  ((jobs0N ones_lit_3_0 16802618 28340091 RL_lit_3_0 bz_lit_3_0 7).filter
    fun j => !(skipJ 28340091 11537473 ones_lit_3_0 16802618 RL_lit_3_0 j))
def mm_lit : ℕ := 33554431
def zers_lit_r : ℕ := 17691582
def ones_lit_r : List ℕ := [0, 6, 10, 11, 17, 20, 21, 22, 23]
def RR_lit_r : List (ℕ × ℕ) := [(168960, 3), (202752, 3), (196800, 3), (99, 3), (163845, 3), (19923571, 5), (23812096, 5), (22729728, 5), (22708245, 5), (236768, 6), (236551, 6), (7576576, 5), (31359005, 6), (28312443, 6), (31388672, 6), (32471040, 6), (236775, 7), (7576583, 7), (7576800, 7), (28340091, 7)]
def base_lit_r : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416, 0, 33554431]
def J0L : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_r zers_lit_r mm_lit RR_lit_r base_lit_r (10)).filter
    fun j => !(skipJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r j)
def J0L_g0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 1, [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 1, [31, 992, 31744, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [31, 992, 31744, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 1, [31, 992, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [31, 992, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 1, [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g2 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 1, [992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g3 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 0, [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 1, [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g4 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 1, [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 1, [31, 992, 31744, 32505856, 1082401, 2164802, 4329604, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [31, 992, 31744, 32505856, 1082401, 2164802, 4329604, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g5 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 1, [31, 992, 1015808, 32505856, 1082401, 2164802, 4329604, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g6 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 2, [31, 992, 1015808, 32505856, 1082401, 2164802, 4329604, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g7 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 1, [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g8 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 2, [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g9 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 1, [992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g10 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 2, [992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 1, [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_lit : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (J0L_g0 ++ (J0L_g1 ++ (J0L_g2 ++ (J0L_g3 ++ (J0L_g4 ++ (J0L_g5 ++ (J0L_g6 ++ (J0L_g7 ++ (J0L_g8 ++ (J0L_g9 ++ J0L_g10))))))))))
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
theorem item_e_0_0 : EJ_0_0.all (sJ 168960 132096 ones_lit_0_0 36864 RL_lit_0_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_1 : EJ_0_1.all (sJ 202752 133120 ones_lit_0_1 69632 RL_lit_0_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_2 : EJ_0_2.all (sJ 196800 131136 ones_lit_0_2 65664 RL_lit_0_2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_3 : EJ_0_3.all (sJ 99 65 ones_lit_0_3 34 RL_lit_0_3) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_4 : EJ_0_4.all (sJ 163845 131073 ones_lit_0_4 32772 RL_lit_0_4) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_0 : EJ_1_0.all (sJ 19923571 3145793 ones_lit_1_0 16777778 RL_lit_1_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_1 : EJ_1_1.all (sJ 23812096 6424576 ones_lit_1_1 17387520 RL_lit_1_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_2 : EJ_1_2.all (sJ 22729728 5374976 ones_lit_1_2 17354752 RL_lit_1_2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_3 : EJ_1_3.all (sJ 22708245 5373953 ones_lit_1_3 17334292 RL_lit_1_3) = true := by decide +kernel

def TR_item_e_1_4 : List ℕ := [7289847884915808,7401765898930368,7366933263108387,14503727327053921,14655582377616482,360770725324219586,7289843681544291,25249434331014240,14690814633653858,7289052770470033,14541299698756707,36894513940669538,353632765192419358,7289831536317218,353558394922120897,10897677781111298,3758032422291696,353633947396973859,7216635529719075,353708688450364513,368134910694609408,21794448971512510,678108948231859490,353743908600998406,349875120042215233,346531203215037264,25249817738151744,7440504255337251,77892639183361,10897566179650754,10822800665065153,368060552694752449,18110683332781200,7365771187135779,14579671352007170,368173282133330257,678487391066760386,346454888406516198,678107007559886019,7364585115362993,349873954045848771,350136952555028304,11086618535313459,678487395355540992,346648185079216614,18036317521165872,79202584578696386,681976200118500879,681789870642678246,14579663329180134,79208100403370594,346379756735130821,50350951729308819,14468132441617925,371573194477741059,350137347880702537,357089448473989634,36593926796593392,371519603914323600,14690814676135200,264596851584337,346648184860751518,25362159866228595,679017322208844288,678108569082228875,14579663928147083,346648185079216322,86416488820864560,36593943156338508,346342171328598672,7291808732445505,349911559542519454,25361368948883283,349911535518332978,14616045000410403,3720843233284608,50384581987775614,346495180132007429,7365750971816450,346651315891882083,14578097554852179,7326654272971971,353556825581860510,357125423153559553,349874736891199587,346343341514503779,681939785066849377,21680050740784817,353558778230467779,7364980572452451,7219521696171842,7291393144017745,357201349928414403,25249476625367233,678331650719720497,21829557648467434,10821638803636561,679317896996693089,681978902614918667,7289831883553258,10971924178609345,86416472255519328,681977072992375312,681864240871351786,7289831883553258,79206567502689985,353668878895399013,86429081783706867,7254236652664432,14541697193366160,7326625270436400,346354764460001378,86416480537523857,353865215632504432,21717614960944179,346342937736494594,22849466377126178,50346989484254305,7289831544781637,50349354025282849,50359562074782540,21682028231447056,79240943873092705,21717623074406700,115946788807517283,678144963074029392,371528214208857606,21869527894982686,679016536275700272,3644911775131786,678182230527751198,21869889806353830,357125545023455902,7598213876989779,346530811960894753,346494788732731539,346342925675308179,357350872973230128,357125423153559601,50347772200894560,79202592773586437,346656799148954220,7214678845793331,353557216709005827,10861165154580625,357163797654079296,76718503379041,7214686787183857,79203738416016481,75939866721904,347408242548010081,7254217259661506,21718006339829905,7365367874926178,360808305978816002,76718544533283,21717615088346401,18035530816960705,346342155187922065,353631974198676291,36894913432593552,18185820009587905,353631191606705761,129738609772314720,357350864734568647,50348571095854083,346493614743383340,51848322707128659,349875119946507555,681752306594562243,15338122584321713,346379739707916577,3869979186244897,7440895636486174,36894522052851358,51322322730203233,51848310657088321,115946780445932354,79204138296293667,678257285677332581,76718847965681,87466929524324545,79203355538503683,7595082527745221,7366541714325602,8124226966158145,7440112876926622,14808978746652865,679022014991874050,540087942298097]
set_option maxHeartbeats 0 in
theorem item_e_1_4_chk : chkJobsTN 236768 134208 ones_lit_1_4 102560 RL_lit_1_4 false EJ_1_4 (decR (unp9 TR_item_e_1_4)) = true := by decide +kernel
theorem item_e_1_4 : EJ_1_4.all (sJ 236768 134208 ones_lit_1_4 102560 RL_lit_1_4) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_4_chk

def TR_item_e_1_5 : List ℕ := [7289847885800544,7289048778098832,14505692373034275,7290622533657794,14655582336047617,360770725324219586,7289843681544291,21716852502988896,14690806563986113,7289052770470033,14540516940967011,8114075530896482,353632765192382590,7289831536317218,346344499132282561,10822533033300674,3758032422291698,346419660228240675,14617243512686595,14504526601961520,21906267956555043,116773496415398590,3647264040442370,21831143294882559,3835146507512931,129700246781979747,18036309238235343,349911934278617283,346344898705173795,10971924347593730,10822800665949794,368060552694752449,18185828080592016,25436888693452608,25286224116575234,18036317478233330,129739776009643202,21867521317226786,25325374068090145,7289839818349297,360845096822057662,21793566887041587,18223783807509793,353743908658919425,86418808468153536,360921398044575937,14615669885419011,79214395080591458,86456800591345167,7289839773757249,188661106418785,109033463770693777,86456781446072880,86454831507416257,14579663069196097,8114076419162353,371591953344907778,109033586796340321,346417707625192081,346343329261804081,7290997646681136,357089530350998114,109033463686220018,371591658401379986,7440129100293312,10822425721929552,14579676403416579,14580139976313168,21869494604974274,371779035306095292,21794349771353139,14468103871368049,14690814677019842,3796783265889855,15328383010527807,681750749232286846,15338906369244299,87466925055983856,346530518386127998,364339828799106387,14512313433374547,346531594633759010,346494796971393267,346418853180918003,364564768763068464,364339327098009650,349950672635019456,361605903254770227,3869964193499472,346493214998429378,10934351845839696,678108165514437310,14542482076288433,10896004825860336,7365750971811938,354616659159828579,14578097554856787,7326736744522947,360770721373561534,7290214760181025,7291417605193825,25326153002516065,3720464168592531,353558778229587649,7378258620003939,21719188629808464,371779035249779808,346307314312544403,371515645707664944,349911921919293264,7290214760628051,347478690664562785,14578876194181731,7289831577908929,21717712594206866,7404497523976318,371781383650997858,530484950631214176,349911522301073232,357089023929890355,357126196942808208,7441682681230849,21869869506969697,353594010359522595,364379255048784720,87392187952939011,226241550103582,7289922072785950,364339705344795745,79212046807236435,364565155810747500,25512041626748931,371779035293574338,3684844526496819,21905089443607582,346267792943097001,79202976168591696,3870358124843532,7326625144831681,346343732722639873,10898756623862593,353556845754679393,360770354200037616,7440903787534849,10821638846113010,25400107223460961,7214694941343891,10821651074482275,371516436489549409,86419199719651010,7327012614939745,353631975127124066,371591581237355664,21718422096749856,21831139523700048,10822413447959376,349874746399923024,346492460909150305,349949898030679873,346379715290557776,10858832155477872,346343024280011043,3869979145519440,7215860925638782,14503816761034851,353557701643088926,76856860621826,432984828814912863,353482467457314625,678257286179005633,678108561689356426,7365065718999466,150297820554242,10897953566607649,14503743631402129,129699851209518961,129711722696312641,1935169]
set_option maxHeartbeats 0 in
theorem item_e_1_5_chk : chkJobsTN 236551 134145 ones_lit_1_5 102406 RL_lit_1_5 false EJ_1_5 (decR (unp9 TR_item_e_1_5)) = true := by decide +kernel
theorem item_e_1_5 : EJ_1_5.all (sJ 236551 134145 ones_lit_1_5 102406 RL_lit_1_5) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_5_chk

set_option maxHeartbeats 0 in
theorem item_e_1_6 : EJ_1_6.all (sJ 7576576 7474176 ones_lit_1_6 102400 RL_lit_1_6) = true := by decide +kernel

def TR_item_e_2_0 : List ℕ := [371628762075067200,346435275822151731,360863070315729456,165808069627562544,165769725563509250,349911536440693250,346435278735746014,1143596998554480,349987058514913534,172984921618864032,174935802886673016,681751128123569808,349913477135186129,347410590779107582,357201359311458865,174935411848859326,129700230305075762,349892927569893890,349987058427543600,682879082225690878,349875698689034519,349911914954641983,379004680858560766]
set_option maxHeartbeats 0 in
theorem item_e_2_0_chk : chkJobsTN 31359005 13762561 ones_lit_2_0 17596444 RL_lit_2_0 false EJ_2_0 (decR (unp9 TR_item_e_2_0)) = true := by decide +kernel
theorem item_e_2_0 : EJ_2_0.all (sJ 31359005 13762561 ones_lit_2_0 17596444 RL_lit_2_0) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_0_chk

def TR_item_e_2_1 : List ℕ := [371628762066219840,346359347467204659,360787142810128944,158594172988377648,158555829773670913,349911528202031617,346359351230053342,392149511598960,349987058514913534,172984049170076640,174935802886673016,681751128123569808,349913477135186022,346659143300999422,357201350223450673,174935411848849054,50347376616854066,349892927561046529,349987058427543600,682127634747582718,349874907777517847,349911914105295413,378996853280663806]
set_option maxHeartbeats 0 in
theorem item_e_2_1_chk : chkJobsTN 28312443 11534401 ones_lit_2_1 16778042 RL_lit_2_1 false EJ_2_1 (decR (unp9 TR_item_e_2_1)) = true := by decide +kernel
theorem item_e_2_1 : EJ_2_1.all (sJ 28312443 11534401 ones_lit_2_1 16778042 RL_lit_2_1) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_1_chk

def TR_item_e_2_2 : List ℕ := [371628762075067200,347186723300259891,361614517793837616,165808069627562544,165769725563509260,349911617977963020,347186726213854174,1143596998554480,349987058514913534,87918209353386816,681751120012962046,349986667134470423,364320719104149360,151341923683256880,354396708128355855,678147316371344017,3645698525303063,679241973779510974,349911522300840215,357106823346452016,348089243022936721,109033859024501568,349911641419937328,79241339347623792,484143]
set_option maxHeartbeats 0 in
theorem item_e_2_2_chk : chkJobsTN 31388672 13763584 ones_lit_2_2 17625088 RL_lit_2_2 false EJ_2_2 (decR (unp9 TR_item_e_2_2)) = true := by decide +kernel
theorem item_e_2_2 : EJ_2_2.all (sJ 31388672 13763584 ones_lit_2_2 17625088 RL_lit_2_2) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_2_chk

def TR_item_e_2_3 : List ℕ := [371628762075961152,347186723386079283,361614517793837616,165808069713381936,165769725563509260,349911617977963020,347186726213863486,1219524505048944,349987058514913534,87918209354280768,681751120012962046,349986667134470423,364320719104149360,158555819473095216,354396708128355856,678147316371344017,3645698525303063,679317901285111486,349911522300840215,357106823346452016,348089243108756113,116322899562150720,349911649658598960,86455235137462128,484144]
set_option maxHeartbeats 0 in
theorem item_e_2_3_chk : chkJobsTN 32471040 14813184 ones_lit_2_3 17657856 RL_lit_2_3 false EJ_2_3 (decR (unp9 TR_item_e_2_3)) = true := by decide +kernel
theorem item_e_2_3 : EJ_2_3.all (sJ 32471040 14813184 ones_lit_2_3 17657856 RL_lit_2_3) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_3_chk

set_option maxHeartbeats 0 in
theorem item_e_2_4 : EJ_2_4.all (sJ 236775 134209 ones_lit_2_4 102566 RL_lit_2_4) = true := by decide +kernel

def TR_item_e_2_5 : List ℕ := [367984613001480384,158555541714246480,15569040422785537,347182812509262529,346381700509054654,129737539082534643,371703894663780879,7329356683160638,681901409466095424,681902192308636822,371628474131793425,15569040220784498,15644180879622338,350063890968250229,116773768052508480,349874907823982786,681903767211692592,458345784770767989,109559909156899010,378842254285447870,87917801867343410,386056150042576752,11009891922646898,349885833813837502,364539842352576150,158557170762401470,360883838155608865,371629536794848318,3796819958210590,681865130984022718,681976570733945963,678274480905928811,681826260853114292,371929320772909173,682129216827431859,165769706424417809,678146536870769858,357125431570938070,1141245839854416,678147710794191554,371706234802847153,109559872291849918,678145762179086162,681751140458085809,3871939989482710,371554383766037470,14520140733894814,360846648879487830,681903758079009794,364639907011167668,357126987823543154,347410594823122802,14579259290827584,681976586829058849,371707017585888692,18046651942417534,87467341065965664,165769321954890288,15338909629075970,347178116047458913,346435274572177438,681750736839871344,364576905330869386,346418874624357502,86458746240350210,165769709341109772,14579745453494786,349914261920919408,368819803333819347,14580164650258992,109785035124283638,357127407939363889,151379193327073009,346435274572047375,79202687431025904,346455251204488815,87467328718097040,347178111802504848,165769758091386910,357125833889823554,158555438266927350,436478285918753584,79252297893200019,3723974272060236,7404509584707742,371779826289713182,129711665610528576,79240157248550402,346435274542943055,347177332993292112,165769437758897812,360883532981869346,371629569409856638,16154559640674334,79240528135600179,357200657496391887,15563556838443891,165781144601123330,346435278734311010,165808064556290206,679017322635729410,86416888520688779,3644540952629772,354391228823392414,109785034274448627,158555838099036916,681827043581457217,679017322382672081,389701624117249163,678198553402120947,682051747925478836,350025802110942644,679017318052354562,16154975397003478,357352537818124854,385981014466646928,346455255534808126,350251422438361920,357126596365699632,18074678381056849,87466925228521109,8865910228857982,151341942224245491,158597300051951823,371892940690493953,189443862904562,353519644587300961,7376888666018448,357247613750146609,371557510847156880,7215856890459166,350024630886397494,346304965828626578,346359351144195313,357088237137699987,7373667943858274,681872924292871729,79241314950366731,346350740808513612,371553605170361856,18149434002515998,346418873734643906,385944211719747650,79203750603674256,350024626767066828,681825878347687153,79203766912009354,4095781504142028,18524366745555698,678189947184857282,350024639294914666,353564632565300785,8038926877423152,349986680763394078,8038931586859251,681715121308586688,8865934690370698,18194511628620480,350065342403260274,165769709127413619,681901032268436258,364302617861965931,14590702875244368,364342053618598128,364342049603210066,357205659005014174,350062215410410032,681826276990697715,8038930869338218,371782166327831614,129738593464874592,678145754112984578,3870358164229556,349875521343398878,350025805024003638,354391224746531330,357276148060083216,14511536598873649,349911642269311536,378880690741494001,349912310025549360,349875698689064497,364377285787931138,350287637674498612,393194909331929139,165769722649594800,14468107810554050,346429990744644146,349987066752923138,353518902343319185,357125434398684862,18149434087460542,4096295601740021,360883046859680830,3721634270983198,349911536015584318,681901814601990384,678148596404325514,8114475148915124,8114071538529937,129737427607998142,346351523565851138,109559476888128048,18046627439123091,357200567890348272,679247452885911410,116773784474370155,382428830573070192,14520140737906612,349911536016029328,346359351314960062,1143597083489136]
set_option maxHeartbeats 0 in
theorem item_e_2_5_chk : chkJobsTN 7576583 7474177 ones_lit_2_5 102406 RL_lit_2_5 false EJ_2_5 (decR (unp9 TR_item_e_2_5)) = true := by decide +kernel
theorem item_e_2_5 : EJ_2_5.all (sJ 7576583 7474177 ones_lit_2_5 102406 RL_lit_2_5) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_5_chk

def TR_item_e_2_6 : List ℕ := [367984613000595648,151341645924389713,15569040249386981,347182812339402433,353594006409721534,129737539082534451,350064555567634959,7327008664632286,681751128127730496,681751910966742166,349989135035647505,15569040220784498,346418873649746114,679247450084653058,109559480913259014,346659143429202622,347474781248868912,37646357045760240,115947200316363315,109559600625996674,357277664569697329,129737506467165936,151381055567176716,116773385025812069,357205675450632048,116773784359962432,349886649150323520,36894905405821442,36894925620278930,109559481084062256,353873043210969790,369120382408235761,368300831241812017,678498353795617008,350214865831093748,679322598089670576,346422954078684689,678650204646757104,681977345425164788,349950657360477617,679247448837217154,116773792544941556,357127103319888721,679247448839410323,368300834747625142,37645957512248976,52224454258638914,364339327446595632,7215861009683280,381190858560577,151381055563675294,86454436010075343,364340484328278636,354392011836449281,350325597264197278,50347372842994226,349913100175308295,151379494084670976,36593926754582021,681901022376640560,681751902813015179,678143899857578123,11281194830021286,357088233410284081,36894925619389538,36594326801631984,14580070797035714,36593968030193904,357127375324455985,50385435027126000,346798474186466309,681901055710405873,86417662700962955,4095781418322540,349911575849991838,353668772051200657,385981038831450142,371554380287981617,357125813937911906,36894547360682835,346457603638362814,50347022734440478,79240157078681095,392149719802380,354392011751095966,357502328588487266,678144168431995728,357093508267847350,346651319758207006,79202605554482737,36594318259538127,50385731918018206,357128154238044967,50389661932160158,3949408509262661,346457603638361758,79241311303907376,678490522099269125,3872730899239412,357089448474031774,50387329757546353,117073955741727559,158555837842444802,350362778221310800,14431762279332724,86416851573692977,681976586832214860,361075980432808614,346421290782970512,357125806728203280,51021759949115906,349953093908845109,346810998314193552,678145737717891312,681826302009686502,3870382625861094,385986089134570462,14971791979563070,353632753087879728,681828613331198978,357501196737775125,357126205066647409,347486522328714097,14579259295251264,681976594982785825,371632655594973717,18047442853934110,87392196233220192,165769321954890288,15338126786351623,347177333289669217,346810998311240830,681750736839871344,115947200316359818,115947172764338835,87391776400754882,115947172764339266,349879612477985425,79240153045709854,50387297181848076,350108862709022320,14590662151721520,158568121265380418,349990230185316976,681722634755667601,52224038290687509,678118035133684272,18072316140808715,79240961025907248,87391788717611532,678148868635471728,349914258448202422,678108161310940273,349879612520477108,371553597059642014,87391874965783198,346810998312460848,354616659034652304,37645957514884753,349986721532167198,116247490740338931,18150200331844416,681977377749961584,681828276562626069,354391228868070538,369120382408235953,165769730125609011,681714849132827143,116322924142118027,346454876273356608,350137794210251902,354024898141731698,357200617746995763,349883428432481142,357125512748143636,346810998311534835,678183334520785776,378843462287015338,117073994124170067,385949050701903362,3616430520241011,371629553484544990,346429990749238080,158568121264919664,389738254948485136,385949091437448000,681751165429762897,79260101097515541,346659147716935884,87391780267479603,151379489966720158,678146528629421669,371629557262790326,376032913102485553,385982196171360816,349875643649168209,678143819169686070,3871141180361398,151341542817256034,357201382838354127,350103350790443760,129703805417083824,346807088684389068,357089464781881585,353873043635549854,357351240971630646,364415645387082338,361234876493740081,346807088558756401,389934694499945328,681790257863488320,678145745872513163,346455251771111924,86454427940455102,678118826088092172,109559481083146673,361079111338288368,129737539082525233,681901417793129295,151383914845029905,151341950632813541,354020984475107525,158593382244076081,151379137015838224,5]
set_option maxHeartbeats 0 in
theorem item_e_2_6_chk : chkJobsTN 7576800 7474240 ones_lit_2_6 102560 RL_lit_2_6 false EJ_2_6 (decR (unp9 TR_item_e_2_6)) = true := by decide +kernel
theorem item_e_2_6 : EJ_2_6.all (sJ 7576800 7474240 ones_lit_2_6 102560 RL_lit_2_6) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_6_chk

def TR_item_e_3_0 : List ℕ := [357127415715400512,682128838227202899,357276099304931435,349913092867864606,371629533023193650,364416431833360510,681751152755158848,364339701235169770,681977345298729840,349913475171072490,36894909567219742,86416904874691392,346651319969174209,349988648450853696,350066114904176694,386172862310334289,364339737874098430,350043217013836657,357201539203060272,357166989659409216,350193506547847826,360779311070443250,174935449089593908,86417340415529520,346651319801074177,357257112842073840,348089242173590161,681901409635872576,346651319884235242,678144757103055408,681751128338556394,389934694624158827,349990968527566902,393274351420323889,357125842084259902,349955409527995249,353865212155017264,346651319799304752,3723978769058352,348087680768554654,36594330405622704,681751120012812958,174785554249934310,50385739903170100,58235618121808709,349877949161034289,681751119973911414,353862085072020966,349990970153711669,349987091127390768,357125858395476576,8114483130988083,8114462832480912,353518894190458512,349987082973664176,371631877337839249,86455210613713968,357088722077873665,378768328858990225]
set_option maxHeartbeats 0 in
theorem item_e_3_0_chk : chkJobsTN 28340091 11537473 ones_lit_3_0 16802618 RL_lit_3_0 false EJ_3_0 (decR (unp9 TR_item_e_3_0)) = true := by decide +kernel
theorem item_e_3_0 : EJ_3_0.all (sJ 28340091 11537473 ones_lit_3_0 16802618 RL_lit_3_0) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_3_0_chk

def tc_r0_g0_0 : List ℕ := [54329710380319392,54104284169846790,396769030859981479,530771613899335,605915767167698,43890411564924629,43853222924914848,47040661567309830,396771379045761607,43738993451400774,58204304242076640,50953259561642976,58274752527199488,58167905494371840,43740904826221152,346272477731744640,563586330530592,569848229167734,353486805161665586,360699942653180934,396771729107060742,492355165151239,54705437899453494,353487547185762816,526066573699680,389557478879198928,527145946350429127,50649207804592904,54104276100690528,72706458066978824,51104299201042280,346273268222136288,15185941428511399,533115852817058,608618649812882,54412249929542551,174860263495816896,7378264864457670,455989032732865,382341222376539125,7744654679397318,14504143084406977,531550508876642,54179420848515797,608260516578292,533918867596179,54412258083241874,346272535148484384,83033903398663,72608799938117328,43435247585417088,43735038554073984,455569450302528,50952853397662326,11121476015020226,367916129639811265,72707240654503018,527331460286316295,456429970981447,382343583004425936,531553692230599,68838492299305681,72858312910089223,68757510079660039,58245431935501160,72706457896717824,353486438328503808,158186889880232,54445501420169374,43811100151566346,11121476015025024,360700326475942081,55989181360079719,54104276355904519,58243050243892328,68682357345848832,68757510334528519,360700693598897000,72782385488161449,174860263242261506,7378264864457670,14618785035977281,43324079040332358,43447743858373638,491572402431654,68532059011664116,382342013838457536,58275535285878727,43866615252897799,51060856655974368,69058081122878121,353487213649134250,51289499212269321,54479999840108552,532284136833034,15185941428502321,379030165564898112,50661639603487687,375127701617922054,681839962048609,58244632066124695,375839587978532640,51256211288350567,65490213835280160,533119207800490,57792634281880277,61769048702247944,681196918210762,129757400042854324,47190954964212290,51181417315284864,346274887067827882,58317864758683399,51136783821845568,530522001612684096,375127701617462974,43735825135226886,455569450302720,50952853397662328,375127701617922054,491572403325025,51024858328204180,346272478072823815,527177978994037536,353486389531706120,61694245681496743,11196628576829161,18485673913221889,61468461592216226,565151937237792,7289872308717554,76121678540722466,54479999879484288,367915024889510496,54329730297565344,563586209413920,7665602199552149,451661099784290,531916579013622,456943823880918,382375618827836118,375128459915378696,346272925716873897,58245431133514760,57823887942028800,48770947153585159,11271753450759745,792151478784294,55989531373142740,57787485209883655,360700346256929280,54254585634698400,192559102917312,43359310908912529,792934151465859,567499998744628,456943908815569,3757295273509493,714658585707223,382342347551997940,639513715815936,43359351257908470,50588095404635139,54630309458705280,54404875130319552,54329714414780329,563586209413824,61393324872056885,21871826887629888,7665596090450029,51031535344570377,58349896802505696,43363815417470016,43359465579292225,51063991585307904,531883924296960,609047223128784,51104323662216912,454871801465738,79260129511341270,527108313381765701,304582301375044,3907563663053239,29194517666267573,29195300380714081,1542815945017538,43814883756451828,527145151701782016,7292571119180356,396767441173414082,32988577338250180,7555178531248519,338935825189057,367912224003290164,7289831792922631,14581603489351684,50836208983511234,54480105875281056,353486430719705866,54479991744424711,43667692940703754,396767448907780608,50649133782721556,353486536979650566,382377347418084020,606804608352212,54104284257068977,757334475187303,51136784244744912,51031180902998210,148261013165705108,367915006163092138,51254364802711316,346274886813023329,14584400850715399,51136784499944456,80861310129439399,43817277214218985,1508773799628288,51029154454137557,109034067535400544,43584345114615838,7552048902340998,76313405706651841,1518632291598919,542059776038833,58253226094358453,57787151757009696,72704109623348736,527595744333312,51255395916513073,382342123317429140,606804438482900,375138403548735411,51060856823213972,58274752783288327,606706678693633,148185501459573555,51028846352696263,58468525266636384,58275535285882560,44419141268165575,683632474843959264,47416389462449578,29991348410112457,375126103499383968,32688001989518304,32612853250630756,148110330721683652,43810969882655616,527145151701782016,7292562965453380,396767522710683842,32988578187596740,7555178531248519,338153067399361,367912224003290164,7289831792922631,14581603489351684,50836208983511234,3923581592462496,58253242401812405,52040869491958560,72704109617981098,58243050243952128,353488790841532610,51254645772746408,72706457812387796,353486536682323974,360700352079299252,360701218790646452,58245171950520212,72704109623348736,353486438328503808,144436102431842984,148410959076347911,51264805328060074,59253982608057024,52016244652565184,407960893455141770,65379845021369002,526993280517538278,65152877711819235,379666066111779,353487180652914098,36522744888830979,54254553190087683,36599451158103648,36148162419376134,36453803006536712,382817912440608,36521962302247441,43661079841324037,569065383790469,22134042531496657,360700293516010752,25398949316776899,25248664227207463,18260198441128323,54630256379766339,453282245780160,144508071263109457,531578747912064,360700277968291536,563586250015302,79260537534751730,28940104738308869,563586247361188,451700342250481,144357806228669239,54254569666964352,607428884643850,367914989045892913,565934524269126,1504509907342321,72780037256282740,792318374500226,531574688804791,81467963173586,72780037214764752,396772259695617026,531551359992788,346304570880781016,54329713820251200,145781756674771852,7290614292788928,568282713588399,382374836070046420,55991064236212232,144357063920612358,360710876800687201,46890371727074401,346283052607038528,75821120017731552,360700277077574407,57863420868801024,54480333559620384,76046546192380608,3607355587470439,353520815030618928,456943996404391,382374836070046422,683823083922210824,462618110076394,14503727368177590,456779944673286,3607009132992438,51288639376196309,3757298543566945,639513710512944]
def tc_r0_g0_1 : List ℕ := [567503474459571,76046892516016944,346306136438735623,18260243109707521,569065808462516,353486780700521521,144368724288492679,7364976283256852,54479995756675489,353496716009335680,54329722143838176,360700277041396608,602740527469056,527408892415927347,52037738415489607,640296513409632,606723241347121,51099602692276944,541689029669472,567501144884212,54405205146501938,72595355212054155,566718343815751,51287073775682261,10821251377741831,144468126662492936,51031559805751316,58349896802505408,396772263255366432,456614973312]
def TR_item_r0_g0 : List ℕ := [tc_r0_g0_0,tc_r0_g0_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_g0_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g0 (decR (unp9 TR_item_r0_g0)) = true := by decide +kernel
theorem item_r0_g0 : J0L_g0.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g0_chk

def tc_r0_g1_0 : List ℕ := [75745955610133440,75745988189263878,683672012554863600,400822135110385158,44491159947313738,50404958703512736,44491153749738064,3907576748174496,789803163648629,638734857939070,8114067634619376,489224470588707,43736620037383156,44491159907085318,463449583250592,25249067420913271,47416386156115971,678149256447064970,493920680271366,43736620037383156,683672044323078731,346305354021568619,3606997161047047,360699934499095198,534322209137163072,3682524795716254,455615321094192,8114068100018167,353519249685802275,789803166302790,3982680805147636,342066045911856,21869494443030576,396769018072458250,44039967224228544,489224172464640,70415773707562281,21879702644309000,58014957964695558,43960517198881059,455644622712102,21879702643811998,50347013988787491,353486014247955760,3682492180715908,375127717925044894,380819823731814,28933867685505653,492355245597700,493920847458192,37646557195595570,453241736414596,453242598930482,678144563538352752,75745959302192650,792151609541190,72214918362179230,76271968502420448,678114085416524425,530446825084042758,396769413448286878,21904698488482854,530796037866054,3912614817159794,683596875073481333,25249034798844006,25398973940802528,453253876747776,25699532544175447,353483258496123171,50347066738074630,606266292492577,29648948957139504,3682142247333696,7738947612869385,21879702643857993,678109372052724003,7331309970584070,353488746001305994,4133010562513801,47115806057349790,43738989547922016,44039950957472256,353481733367036810,382342351664190097,683629343722083317,3982733211663462,488445022716574,87466921829794422,489224470588804,389555200250561182,115947379655498743,3682541103510534,43736616854028912,87466921829853696,50404521893391656,21879702643839361,456013494337542,382342804196918261,29311214537528264,21869495712626692,115946780700238854,75896248797813027,527073142146914886,263010779145886,228206513295797,528957116744400,353485614801106997,21870289760583168,25398978268921344,21905477001234819,21868707852615744,43547168275983554,789855694023840,21722295123303028,386319234152448008,382341980669608330,263006875284487,21907825317053046,678111300326836420,530296567095731339,21879702643811998,353486038709587974,353489169740323204,86474453960172288,22849466336926477,353485989786774819,43511288308236676,61844193507175488,43960517198881059,21869495712626694,115946780700238854,43359355753519395,360699918190668384,7517638518257674,29645386325656513,44042703388858950,44043090101699430,43773381970504710,361183230871202976,353487229153698822,353488004009966600,58166804826969032,46965533293739616,453241734603360,7294177391026516,492355079267334,50347066987570224,789020535067009,396769388987013269,44039934609322868,76196824060783776,455618202882634,458749488753264,21796682159048304,21870289760583168,32838315946375872,43551860960821539,353483258540392512,75826146626233347,364301786564950848,382344390095930310,22244508542473205,353488807022396355,453241731971977,32537728886317875,46890372071283652,46890372411454474,263006873090953,754219750625717,43549512774157008,353483266693225536,25549238973883395,353519301917994144,678114081300677190,72928369138166886,7251468512823264,10820856340049379,43361308065904608,263789631710305,757808402596465,50404521893460625,47416388952859393,453241734603360,72630530305257460,455647426034694,458749658585714,64930158193674866,58444659547978760,29607825710855328,58355376491916868,21871867847408522,7738344023940966,22095719588717576,353485989788544291,43774946888472964,46965536773406304,534320647259609185,529176969225886,608594186806901,534436116184526167,22097326129986526,22130911711789635,263789890523139,4133010570458929,375160940704881268,7296517510656872,353485655736597512,353485639447204808,603530802911817,375133564401979825,43363982492808675,11196649304400384,794499712156998,382344337397524126,375165633265385473,456162003911238,43739363775375991,47040775719123744,50404954887189510,47078185014033217,454033029657607,54479999330046864,396769372679564256,29015249450287114,43739339314130212,43773381973634208,86416545605861386,683630126818717442,603531230220390,76121679007679282,534470933279937120,43587134200600702,29194517964451107,346274491192667430,44039950916770378,382338841952811913,360697166643096964,382341986831397895,21796722589989696,25398949479621600,21944643172269216,25774673258447138,14655602634555264,396768993611277315,47190987330020358,453225506735046,29648948956752624,567499994731008,76271947735919957,21944643511942656,15327963590787362,50404521893391656,641862069710401,455598031602289,396770595776594935,43739006117204936,489224300719395,396768989709177265,43592180846552073,72594605027525190,458749658585737,43773381715287027,527104399553063904,32838279426156190,54254557142581828,396768993865671648,25323804731326467,266137905977952,46965867467342455,50347063085912070,756555788114209,21717223499856917,114283108860193,7668707198248085,353483641508972641,353485655744034822,50404975010980704,489224303401825,57938973556838833,22095720352691808,530296567396467267,644210175846046,21871851157684849,375132806109351945,43742124397615686,50404954887189510,76163116290702145,455993104324996,54479999330046864,75896248288246752,353488754245349184,47416389207644739,47040665138085898,757808402596850,604321719669649,375124954364412529,3682118000149062,94681420828214024,46965532954909256,65228796849646176,43513591313263104,72632878578658464,47266095810341760,382338833881974346,50404933987522948,14615653750898977,21830332255211811,528809966161926,382341986873377205,382338874312915776,46890408587876740,18109909026012864,346269794643726339,188644884802754,43549517058960721,353519301917994240,48776818385093190,75745955570807814,678114081298907814,50404513736125542,266921047720225,228598146975984,396767040713616625,346270215029097414,266920662030432,25624367289041044,353481692853151013,58622280084218883,530296567391609862,639513629107870,21871851162993265,375133588867141646,43742124397615686,382344328991619082,226221078123509,7496903500812341,11196591972595680,11121451383965184,22020158917233025,353483258368730689,346272151073011296,76121691110047008,50404933817657856,32838312171110689,21868707512876928,453237229514116,228590039236948,47416364746435825,530296567528402752]
def tc_r0_g1_1 : List ℕ := [396769364527556254,227831782892550,353483328269113972,86474454045106944,489224303401741,21871851157684849,608798577623907,43960517198881591,29194517835252486,353487180483063078,47266445910942822,678114455859860160,11196649304395878,353486038709136678,43777295416646026,43774947486120966,751529574531654,75745991917486131,43509648713771616,22395511744028547,47416389547355427,367913435167517760,488441419043520,683709967776827377,47040636850891878,22395511744031904,50990408491106883,492358726642368,50800793908249202,22395931581349251,21870692948487171,353483258496123171,382344695825743878,43886906138278756,21869536133584032,43515108246191904,43772599209623136,7738963748688384,346277263285122052,32462568255693312,14581248968139456,44338569016697860,382342347588211680,7738950961650052,23147322020463171,382341630019562787,346272085843679238,678109368573082474,267703421563115,25624408183382352,455964609577923,527406544434070133,389552746237885827,21869503099785219,43547168275983554,32838340407538848,86416525474813440,375125369648901421,396768989710947075,43772602519480611,47341240957168800,493924412500998,456161997718128,47341240941183603,47266437757667348,29138244420561408,265355148202279,21984535635388759,263789631728931,789020743828081,21870318136477109,65153293083454467,72366765559879684,346271747543235168,3682145642015712,22170862306086961,21947782866703882,18109912845413667,794499457351971,63234305669432304,25699537133301507,25549239059325320,25323865711410336,493920720912966,353485997940980786,375130857109844852,382375616455388166,32838287499351174,360703065530566660,29014466687189002,32538075338272036,54104271847742788,43771816112989152,75745991577402528,21870285605859145,22320746062691331,353488746042851907,353486022401714784,22170862306086922,76046513917160740,21794349857186304,47416385089147488,530221377669659136,396766641434075432,21873417057718275,3682174437964806,43791470753274481,360700322050534560,3682145811885024,22170862306086961,32462617263004324,353483641510751523,47416364746435874,530221377669659136,396769030475194664,375124962221790051,353489120818412547,47416389207709251,301418722552800,339717262935029,353482858753855922,375165633305641348,382342388318927236,75745958792583556,22300072454711808,29087304693387656,382341202286459907,455964569330698,492355165114423,43791470498866225,75896256441936864,227815477678441,29083423134450677,1054395212004960,789020410282324,29459160887722421,57943674344992516,47416364746537347,1056751639165536,50800793913557620,21869503099748362,228182051644419,795282427072567,22300378092011957,29087312762225960,403982889655974915,455964569330698,43834951618615]
def TR_item_r0_g1 : List ℕ := [tc_r0_g1_0,tc_r0_g1_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_g1_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g1 (decR (unp9 TR_item_r0_g1)) = true := by decide +kernel
theorem item_r0_g1 : J0L_g1.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g1_chk

def tc_r0_g2_0 : List ℕ := [68607204482286432,68532084329739270,460040916835861584,375127372027626111,47416389462454249,500186899083242,382377180785007223,678115230426316806,346275649445704906,68607215989245796,50877002164530240,527104399549524576,500786161681023,353487979725318775,48075471521378208,396769014475560096,353486414210125830,47266470372207174,346271001287846400,47266115765059594,493920730649184,460041291105426483,454513793968871430,79732585578682950,36449149433711424,455956454966309,15252819270304662,338152303900133,68607215989245840,4133010604921920,459532416375410,396769788986508912,4133022772746628,79505140852307487,54555160465871241,43775733955821029,43776333277729253,14807470356730656,151887969424226,346272118458136095,43772598529266057,500186304520704,452450865513077,4040649134337648,3682146066702576,529967965677694,36448366973977207,29197648417838023,47266445910956544,3832431489829254,46965516733359166,109108612383031302,43743253100000262,14585220003074112,396769018072504329,43791475005711366,500695922207904,396769413448726418,46965541194502086,360700318702236678,382377233350711878,488493860052006,50731298810349171,54630293301116934,40803647540138858,29163598354953701,43663525953620356,14731575921695712,830547340886882,454518486953660304,68532063172614629,29683761370159492,353486422736732745,43742931531683433,47266470919766598,387902276677141067,357201345596276789,530296535205835784,454517704407712565,492355202683392,48066808105047123,459999357001551840,3607396355708934,43738198762881649,87391777167862368,530221430673248647,43471236952323125,353485631497867872,868861661985798,683672835194846256,29197648828432618,36494516641333636,29197652390369765,40804030215903744,44149888168723013,65606151633961542,87391777128049536,4040204341294567,396769388987004447,151887974252550,346270223305857649,79260550016597664,36449630167358125,29569458815631941,43663525953620356,54630293301619680,43775733785951717,346271735656762272,302161157591433,14583209774921247,492354910273542,677884896692307,14581286466749046,68607212597581833,68607245254460305,43968341398837830,44117443937984358,43773381885560838,527102834038369440,29199214466040533,387903058890882533,29193735124413408,346272085844131301,36522312490488201,456388945773125,21904694498249333,375160157607357408,18485685506867051,493920720912966,360699541169292913,43968341398838118,47040775723538400,47266120309506630,353485982179787339,36597147220676454,346275685750801253,54254557270928425,29163598355349511,43962902353345731,65639720910214752,43738989637736457,44115095667239520,65414286279240192,79808842720995840,349874019795962688,531930929431593,29569458821825136,43663061402616484,353489577849626496,353489582007863145,43964798015232585,360699535735221408,346271784708244038,36373637433266022,569065555225157,679467150526704,54630281009977590,29160912121728967,367913435317918181,29159366737379335,529968221411524,153453948568176,455989031876209,46890383786948016,534320647174674626,353485607112770357,396769764393824064,50801041959082469,43587516910049162,29311580383838786,346272893062198754,346271747797988838,455654986039301,346309267348279351,3982721130598272,36373637432789237,173041194689944229,43775733465668163,346272518413652162,36522312489603465,79580677359404357,43475933963059785,65610423635300366,396769018072030272,367913838442572672,47416385365264230,360699535516631915,455972737702473,46895410564992629,58202354991269930,387860399103159264,456005342435336,29720531330040435,65756799341550148,354195552333851424,36373246227265547,32838693183554597,36450298772933188,455956419161095,389555909074355286,455623223563207,36521962217312693,32838646178461157,36450331389610564,43743244948945926,683397412853766,50656154062510708,36562432897945061,488441501319845,46965483947594640,50534843252751366,51482752570506247,529968221411910,21945430813704816,719354922808898,14656431214559856,68607204443854857,68607245254460262,43742907155405382,44115111972041579,47040669720663744,46890372496389126,46890396572222064,79202654398992390,568098696518307,50953267755805399,29159370642221568,529968221411524,679467150526704,47416385220139254,396769018476773387,29163598355349511,680257799709702,68607204442510420,68607245254460262,455618372650566,47266095810383479,387902276677141067,353485684573176629,643243529263732,489224430748470,47190951060739155,46972911742512288,87391777167862464,4040204341285255,54179412269175221,379691121830400,346271005978712692,79260549931663008,29159725334649517,346272085844085316,58015308493108710,488441627012064,43777295418416211,43774947571055622,681089525416518,527295445274253936,353485680496312902,831341941816905,46927895523767326,346271747947905035,29163655431438343,1055981538763782,68607204442510420,68607245254460262,455618372696646,79202654398615159,568098696564396,29569458821825136,375126536182137028,346270945299923526,79260550101532320,488441460677293,14731535023866480,534316730077689318,3890363934081749,346272085844122229,36449915885752713,14916233039450597,367913814018490946,65228846494781952,396769006186486848,389557450860871686,65606509845919298,458312849414208,79846774368492433,47491530053774208,382374836239942667,388052573784588297,36482775589500485,396769071415496165,455989033202694,46890376228177970,537961299074293344,396769071415450133,44113921952071686,360700322220403392,46890376058299398,29161674729266976,36303507269517895,50839336066941317,302164976112100,346275649483702902,68607215989218148,47266445910993984,678113286248655360,382339999313954027,29159709025821700,3607388201613700,387935543887627057,37576679115719237,47341241151796709,83034999415172064,29765914167546601,342065496047620,304534662690865,43587142220612021,346275649444815936,375130066198325760,94605672576391019,32763147161997797,302161242553735,36488254880277558,533449437659147,455964614001553,43775729906992759,346272142958203584,360699541169660934,144770270964562950,492358811577024,50803925024342640,396768589919991172,29385159576376805,389553903221262629,32462624822216165,714658839626313,492358811572854,83260771996631664,310796042048233,529960236678581,375125744935305649,346275999635291141,389557817013814756,396769388987017824,46890376228177926,69058072734783264,360710497816865664,32897797384629216,69058076492206473,29159329873614624]
def tc_r0_g2_1 : List ℕ := [61393312470326596,396769018072067040,55991846995799049,29159310421721764,29194517668921730,415644859662821,36373629278196145,455956454966309,50803925026997142,375126943319995780,14657172825498629,396769001765050372,68532046695337445,46965907691430918,396769020120677382,382375615351228422,3607363740745734,50801037973964884,29385126962740230,29048141958709637,346272142918864901,353485664061014027,375129678976358409,346272126612323334,32462605206261894,375125745060979488,44338569271557126,46965520805737536,83110144163010144,29765914167546601,353484041427321220,378887983653893,29198431584866359,455956417363979,346309267348279351,47266095869646720,29438831650475616,417210332811655,32537708845268401,416428336766016,36407631291089527,353523163430486601,527484037118166342,29385126962298247,353482899522499975,454423560487396,68532051154306136,43772602519885833,4208155355387040]
def TR_item_r0_g2 : List ℕ := [tc_r0_g2_0,tc_r0_g2_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_g2_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g2 (decR (unp9 TR_item_r0_g2)) = true := by decide +kernel
theorem item_r0_g2 : J0L_g2.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g2_chk

def tc_r0_g3_0 : List ℕ := [36525835911758208,353487237897295680,16154556007874215,58235614549199816,50881588299759176,58468135651836198,51041270891483881,58167929955492970,43435311968959296,36894506174526720,58162915238271654,684180270102529,79202621783670814,678110159059901000,45104835817102772,527145151547750406,21874998811244550,72671428715019655,23443596485342305,678117171094309832,52073745232287953,52073745232288710,43739088066773958,43814949332382528,678110950310280000,8114067762969894,72599406844585734,681831391574022,86416517573463166,117073952002824771,678111737907567558,43447737572778262,43526013352363686,57955370448762346,451659655858378,172983266882575059,15778832714754735,72591571113007686,37645953735786054,455626441369543,131201165016780862,72592353870797382,8865515300346631,131201164680572062,678110910896996928,8114067761172598,29160875175552486,678108602039601984,51066336130367158,527071580374579207,29164047079716870,72232090043922438,456397148141574,76025185773694,47792109384817918,22247648489964103,72604111545087555,679016535249454950,678111692731990294,43587166741936631,43587166897861440,15180209184300864,14960173892567713,44041216520946434,58317168207790663,678111691794255648,86416517407178231,165769379072179981,86416509420694273,165769321919920705,43814573749463628,48774486374166336,678110982841285440,678110949809438417,678110982434076983,380428529827306,79202613969785086,44645356991020626,50573247596495432,454081654453056,602740322280094,36525093761592478,683671694189884224,8124228850564234,72531104621967367,678111687881054596,678110289092214260,21885891497766166,602740148806851,8865515241162718,43335037271616670,8940659984612160,454032228584256,14655623190645790,58929903896905921,455630949070858,456397568577502,129699892482353854,151341579252947523,14884555214776997,757719645881090,165769363109782174,508059243768387,678109368746421310,59513075010764266,531554371707847,29213353077286558,72307234706798598,458753331050502,454871802296350,165769322424248446,43814581903190604,36299675489467200,458746537162757,86474433581136574,36229259234589516,8865524916486917,678275263625269642,50589619645999318,601949237290090,158555475557767198,601949578881711,165769371347605534,678111700030286501,9015804907462854,8114067762970568,72600197756102310,86416509505213446,129699889852097089,43452434119523922,44040319780848202,36160328374225728,458746537162757,36446040574000770,72231307116263432,456396809287686,158555467657859326,7592783436049057,531549794875400,7595931369251902,531549794875400,50649941768354782,678112524064567104,379686968893559,48242977871728894,172983275120084551,452483775240001,7291446742658110,51033549136011652,43366405434292231,678110958378288960,165769379418986711,43735955338746456,531550729156616,526829462961118,172983275292009118,131201164673575681,72591587420461734,22098076862054983,55989181317804864,7520036223826752,43590265354617409,678107044592814912,8114067766500502,43739812051633926,21871867771238407,678110982851883840,45104835815333286,527145151547750406,21874998811244550,29389481748707335,678110909034673249,117224241754153734,43447737579817928,44039577621824070,15185511140623110,678110950400523072,44650053541288628,51253481565389382,43890020772545191,16154597814239881,451016781005386,29023859782013086,7444068281156164,678110933751515329,678107028703795690,36894506178043030,58171484805323430,72596275813479271,43667694051047430,72307235216406534,7293794256009222,44039667567624486,678110958393264960,43849309137723083,72669072287923297,14884987951448644,44041094299976450,72601738810519110,534284685602371590,87467118577497214,8865638813860610,601223805076042,92349118819390,59513075262187678,455597989144037,458714323991518,16154555773520542,87466921126410246,8575878041801090,7517614055372353,757050955334305,44653184568908499,43898606060544586,50890981395833958,57863070891934090,50347063251081024,43902519848590088,151341577218939562,79202613458332325,44279026341019205,43814126221591114,48776051900316480,678110958393329472,52224034731449015,43810268406406087,44654750081805428,528386060142154,29164032279035134,456397148141574,151341571868067070,527603642395301,151341587922485374,50347030555552528,79202629511848530,50891764153679527,51397442583358858,72741077850858152,44654750081805894,172983266794718794,7667928776733509,36603377281087494,51108702037539938,43441558419879944,678110958381827904,678110958386141879,45104835815333574,605903637362694,50891764153679571,58697424832472458,15185511140623111,456398258485254,79899225359614,79202613969729694,43367896278236741,44279026346051432,43739088066773674,678110950309441344,151341531948776938,526851120458319,29164032279136318,678111684663195654,7668849124113908,21871093603350534,116998807507135876,51253522588828230,22022939861093184,58929903896906019,455631378167818,527070790226776030,158567330306138214,57721439844883393,8865515406661440,36455574059145318,172983258896044327,44645356991933005,7592783436002790,678114090192254983,131501743668330730,95131685814590406,37645953733113414,43819653346137031,72741077850857667,678110950404992832,48774470074621174,678110982849248064,36894506174512235,44654750080017991,43814232220041802,165769379426119488,43735955338746456,151341579683343366,50347030044175013,57803515437570824,43748479463408842,43742120766584838,55987615726138176,29611115499165504,526429080069700,50889415880293342,604321715285285,678110909456795614,7366558450931926,158183680849928,165769363109782174,43748479463418434,50956017063376902,158567330306145126,58235614549236673,678112476327641856,28931535725147253,43451651361688132,50800988792651237,367909550184830784,72591579266734663,678110950239602496,165769379418988245,43735955338746456,72601738810553191,367913390069837285,72676908019547719,43890851690109028,101152724741240840,678110950225446720,678111732990204118,54329661169597940,15185511140623110,678110950400523072,44650053541288150,756170522690118,643427372925319,14620350683170512,25398957976151046,529202001130464,607811429016725,455956417825014,719354538787442,36447575976641234,48774844676215776,50803353547305990,605113220446176,1056804639197430,382341223226770036,353486022401715072,115065910453254,565934690599543,346272126610978419,456160896226464,14620350679889717,346271752385307939]
def tc_r0_g3_1 : List ℕ := [1056735671418247,50803386797851252,389555122197247968,683672052436167552,54404850923920817,642644444381572,456943566422736,454033422858293,11046331097340534,46965520381045920,359046733738826019,32838311998587171,29197652815043236,532356921464838,353486022403442929,526808223130282,57863420868796853,396765467044342848,48774836479574022,462756451433478,7703902723572339,47040665553516097,7326613427452704,18109933828273159,382340440130126594,382341968566878150,492358726637956,72215692920226422,46965899536386248,375128484375720966,342065749534378,353523163303988016,456943571731014,382339232824726230,683672011668799496,43850874649744817,367913789520211008,353485981633526785,492355078843974,18260190618937968,7738348010545637,389555130775689604,57787126785239137,7294605881052672,15032512747487240,43776512869368482,46890376227731232,47115806374024992,360699926345289888,492355078826886,36149337569323632,47115806356243205,72370311752978592,54104283742998919,346273268559248352,527603894940679,382340431976399665,36450671976235014,456364655346437,29161723078242006,43735458137849864,375165637421493120,32838315946353322,18485677353139969,569065468723782,532088487641426,61318163221844693,47416348269140548,47040673452480288,396802624129302819,54479991659466624,7292233146498339,353485656328873445,47191016289245192,192559102917600,43774951132551793,129757811882135520,29196866112160335,493920294470214,456160893567602,47040662341859383,43359355498720224,367913789520638979,526808223111850,57863420867912117,492354909891648,18260190618937972,50347380571665416,36483558376440385,50573230995400801,54555136385094624,382341964410911616,389556651198431236,55987982126148192,360699535304782854,353485997940980737,396769372679566185,144768705487405639,79260541692964129,32838312126883394,54630284827613764,14659569854051334,353486022403875847,563586288989866,61393316210123189,534320643355274304,43587516915182929,7368160652090017,18410532605329162,493920720912966,606723241393201,532283837350608,375127326758339377,493920256048134,456161065206386,490789689754327,683672044278141554,29197648908933322,569065428467718,14659569680201426,382341226492818440,601989843112902,54630281133785717,29389449032124192,46890754787681764,36603743762257926,22280418112537249,455964614001410,493920680888023,382337268326793843,4133376975439878,382342347550228468,389557034251591780,47416389207672386,32838316096744416,22023281797310020,18410529131799747,47191350085544544,58092359345796102,36483558331378656,50801038477600039,396769017987086304,4133401436220288,36486689366689492,346271752385307939,353485655567594503,47191016289245192,7555961544768672,353482899526070784,455989076066886,56]
def TR_item_r0_g3 : List ℕ := [tc_r0_g3_0,tc_r0_g3_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_g3_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g3 (decR (unp9 TR_item_r0_g3)) = true := by decide +kernel
theorem item_r0_g3 : J0L_g3.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g3_chk

def tc_r0_g4_0 : List ℕ := [112040926300865952,111815508251197453,396775334370411760,346277281440440655,97462845057468205,353493549432964334,80340804688795885,94843255291799328,94797448840078848,346275723601198093,989524075347758,375133658334484854,1440665719162190,51485245396081200,102057142927910496,991095294283783,987950490966290,94768102387631381,1141857196107936,130866144689130960,116438353365100224,97913713512047630,1066234423635278,988239874868597,58924559461645685,989797241147904,130865361676500528,104902126221583968,94843255286533362,94797448840079040,151399553366965261,527781485461533509,29836549728287710,151341646179429316,101374203314147717,375164071566239424,36407631715763056,101258331580368109,979678462786569,37164558244480562,36461624295933893,346268572092067105,18260182046942308,360706172107172161,116665356509457421,94761477470218752,1063013871315744,165769356221836183,375133988147264839,527630413121252837,29160246998082526,151341536453815598,14507641457059119,76759271613120,104902141424772337,375164071566239424,36409196383765360,101258330985825517,392151638817801,105127625608908958,762430807623552,36461624295261554,360696363671743781,18260182046942308,360706172102748481,382346771196664334,463507998770510,346277308300463664,3842957527669072,527707123309542673,1128924098640862,36485907331056919,104977328049018147,104977319927022832,151399561521549326,1164744529965893,36373230183462917,22397073356141929,265355189748203,36374000267575636,101222723118689763,119405049286801731,36903943938295392,43366387929855145,7368107316655297,36456170641021728,39977050935790272,94160319487728112,94160453919819840,29196083265896933,101408620365611333,1015237748589893,72367556231116803,79579176944256298,7292579256935713,101080652740863174,265355189748963,158613370920124756,263006874916129,101222349143445842,22621308746887496,1054489152807942,678106988150981620,7665629430943220,7368890074859522,375133549024369440,8866111349588560,1014455374082880,534282321729357077,29157124120558558,360705364887748623,102084923350712654,989797271078216,527629630032674352,1128133187124190,29196083945374998,97463161916883278,130942972660415822,102234430515363856,102009779031200256,130942855296640608,346306922636516370,396775667363364879,360732362981656431,97462872447247968,97538298508372128,105127612517583360,389560939894259723,3607014529700832,353519249440260144,353520032741720750,396774843839640589,762014721713005,353492260009445426,1090382463286285,119330291714458901,51511728701620232,97688230462591584,97613145805285056,130981380348962976,94842954707173165,73230123151688749,3832492383668928,346304570810388533,104677033238521344,1018369086345225,151401130252268598,102060764791180709,130981380347198797,79513328393968429,119179655727118848,44297832911781894,119329974908195424,353491460974711296,751598661929568,389560634371575792,527378449875168202,50649208399135599,82959892217409120,73007037401499663,73279044629846891,346273268222219232,15191420733988816,987140426564258,1137762920154386,76057068333755671,174935408246318784,7378264865342414,759699061328065,72303326973002741,14578876403514336,382350648897570829,375987529377746890,367918967991002122,360705048033265069,792261213411853,119029363437497619,346267863613146063,762603813274576,452450495681430,759283340674324,72303326973002742,828178465651776,130609408321291537,375130515506232384,76196864885202826,360702710837767210,346275690766370027,836861930082827,73155761128526932,116436787845982368,97688279268633615,72903320887247860,8203693023908352,389558282913940141,51568278704769997,37646557372113792,375914732812979902,97688282579324939,15779426918409364,1017585682219978,80112210453144724,80113343661153984,834554765078089,119029345848089136,987188924253130,1135109465064722,76057068333783315,389558307085936320,678114141982968781,129757408196624663,375133180921980002,375130840805959874,792934492243849,360705356730934420,72931893077108938,836861930082827,382344400339883092,73124535569837003,94542717062112960,94795883409434304,613768072974349,764403759223344,97462796091873840,678107852445156299,73006677529493783,80181158031553418,375914732850225024,14578876415397901,47190992252405641,14578876403541888,94542717063851050,94797448925013696,129757844763758605,378076683921698,264572604481878,39977030554666323,759291619180416,72406661489787891,40052175898144105,21924291724475904,14654037458728899,382338872106357029,21869910192034083,32612865395544576,25323808635344161,266138075847456,25549255452312916,14578872329687043,39751665529683936,413297474600832,227791054504464,21831897812336979,27129632897617923,14654037458728899,375126935166314787,21924287565309219,21870065366323203,36222125172720106,360702633548035968,527368620559905803,417993093246435,36448146481840466,21794333593043243,360699110969896228,353491094103459845,36296894551385091,36352079291875200,36222125172719915,25549243218423845,36448146440285283,79732521880321920,227024308260867,688908563850388,764379298401840,97462845014235696,678107852446925811,21682814776475927,375126918857033571,25774730292980835,21719209268529024,15778874075868098,360959361881573184,416427401581440,375130832815826260,7329838050418570,129699852556649666,47190954964617218,73123683676043136,346274960451399178,73123801734326512,73154194930460736,151399528915230528,375914732806047557,97688282579324939,375130490358408340,375127295453517706,14504143091060742,530522005838064578,375130865267068606,375133180926873610,76347211401087082,389590297375500298,389557545986801674,346275702100786370,914857301611200,346273268260111344,346272493741867887,396804190236771565,106488342921480205,8719155412707649,375164068130686657,789803590977226,1019937731762449,116213701657265426,346268212826849290,22694513001441673,389558640546358388,375130848966769536,760498124882795,82959895776135216,367916623274810976,97613153789143200,789020545743744,75821108722679856,7300008554126400,8719253304312302,7378265082580999,353481692853155328,867296489637891,79504716984091924,764567805989568,346273268255687765,396803407446687754,360703024768134159,530296506194947306,144514316888930414,3982757672945761,83035040523652084,76121712068590464,97914014092813824,76046594944937664,346308484966908688,18109969921540321,235618345757065,375128070231324821,10895996772078730,360697529145084001,1017586021958699,97913712567592084]
def tc_r0_g4_1 : List ℕ := [76046595114806976,21874990824843627,396772121587111405,66135613347081226,93893366636444160,106482089012880397,11346866179993921,549048231676311662,7290230984462014,27165609218801762,94013948709895872,792155129934053,72290821194253396,346268172095816656,106518462997267405,8719253268932929,15779452106835649,15779434987201633,360697537299234817,76718505600098,790585665749136,7329745092871252,76046908787288258,516114]
def TR_item_r0_g4 : List ℕ := [tc_r0_g4_0,tc_r0_g4_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_g4_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g4 (decR (unp9 TR_item_r0_g4)) = true := by decide +kernel
theorem item_r0_g4 : J0L_g4.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g4_chk

def TR_item_r0_g5 : List ℕ := [75745996376114112,75745988189263892,683674866361074640,400822168419811607,72523281911906986,72496772570774688,32988578963503118,32838678791119892,7292208345555648,75960524869729,32612853250668574,14731518081190276,375138635763566786,835284270523498,34346744059135056,14503755862168906,32988578963503106,72482588912323466,7292595566279620,375126111653105858,75971376898417632,28931518907196288,7571673261674953,678107790229819777,36895109375960554,28931544132784225,29195300381612928,29194517453949124,14579683282690560,1356136073036162,73007037996033079,83035037391077387,73007037146908623,544994962661184,148410910739238960,72967132033196640,147960091684819008,148261013165705099,353492767271486986,80592742720826804,79504023682050145,36894509916438539,3607005056874526,353496581558608996,111981737086553282,14579662912045066,7289831662388260,111890590728376706,109448326049974475,72290903917953711,1518632592551520,1210311119427504,73282200124835762,72215016721998720,36894505830395786,530221397715073054,678106995242186782,678106995560746091,353496581813413354,353484432423604228,1506058773940420,361558955034888436,346274952060930055,7289831620823055,18185192386707458,152262701540354,361483810202217937,119029404239659984,73309181645114794,76272066653400672,389559070734373834,760449201639370,834513996534865,80489034783573072,544994962661258,148410910739238960,72891987285385728,76196864829870048,792318119696266,1210311119040432,73282200124835760,72903320887108720,109348523577266688,534587689971809474,678190725779568670,28893156129589355,10821007100823746,61551775576517569,1239889233535776,28932301662299233,346283044455813217,147884946945445839,147884995018847242,148035277237028272,613765361258516,764362990579248,111890587841438256,72891229836110794,864948337113696,147960091174708321,115799238668215297,76351542759936,7326613039841424,641861474264257,7226811302687667,28968301133964385,7364976283238420,148185499930846080,148185501459574186,80112212028851146,80113343667347040,109073385153732288,73961203784995787,683632474843959264,76272005236747690,30677826998790601,375126103499383968,32688001989518304,32462563755009124,29213336255809732,29007447341727938,8006048375284512,789020710226113,145337808665476036,678107786153697792,79260525555390743,101749201492672911,29007446413234180,32838678791110676,32763195914494656,32988576989684836,526916553644155392,14581807924857220,86416468263569284,14512319402232001,302161162899842,29159709025379476,396778394858480644,148261013166589844,367920558851163658,116181775184653748,346274960621267041,14589905380836784,86416468570559434,353486389484924737,151871489519497,151893835233310,1506058773932158,340500024263088,144581634058724784,75821132928628608,346275243074028339,14503727324832784,10971296595993601,759690900062209,73304485110329329,73650545625564874,759369248631913,80894104643276784,116964366851105760,145819949934633999,346273391301419904,79504023682051120,75745991587479563,346275723336173760,108435827987371220,152279047475808,14616436419330289,566716810503265,1164744454148018,18109974254930114,7289831662389124,15266524711735298,116265004019131508,537764043866122,15191379966202321,396772187454702260,73683340725096404,148110421618133008,145821515874895887,72523276100064202,73123708899645408,678107084743070688,30021893211875818,144368878992557380,678110207620493184,29194518228166763,375138660238905236,94536007426769866,36895109464525632,346279954188875717,36453071469171653,37574102923780704,27131200708202516,22620942170256389,27131208814560771,29233700017717251,353492659958344995,29246988214969634,526878183310046497,29870820439962915,144519021676007715,229511379446981,353489911729026100,1056071147507717,414862058309136,413300189870110,534243934111961618,36824881328207902,15934999861937760,144353884245479521,1131093545584517,683670871073581587,29194517711481322,385981561156820,37574102923776529,353484854469218309,79260529133205517,29194517711481317,14806683126697172,144655629062945666,792151353853829,678147691259659345,72368395517390314,21726215191287075,22772022499077419,353492661229867298,1204689043279892,683669273028028754,144581732075179115,266921258388769,526842297824210256,228597985032195,14693146727943504,8719155599387522,21924348885495092,22026005181043200,94008517731495818,21904694837268868,7441295093887396,21720387160011649,21924291554703663,353481774134755008,14656385647148640,144505339567305602,116214483821397891,72223485647044622,360703506676395914,72523275666739588,75896289056881632,72523281963258255,72442677091963872,75821144309070912,76046566424465300,303719193580490,792937717835902,8718374311134291,1503842489487380,8114671519138804,384318201673730,8114666546944560,8719958638956778,151855903015922,101823090180019445,18109900786876427,346268979269688192,7289831621256206,111974692270362644,302160827990026,14730343775069233,375138244466943172,29239907140592654,389587945120708612,866513730566976,7329745643362225,376666181132462978,102122618740016080,534583739300949600,32537766606125086,752327910772612,29645386748560374,792152583821188,678107028704422900,10934343659796587,80337604689483360,791386135110240,7222905668349939,10895996677404673,10971141431523936,14503731316001376,119029366486388929,10821235067200608,7289855998834464,144429938299293889,145782459126047616,73682557155206016,8114671487380436,14579647482692546,353482487755805003,80413513010297858,93933301044828672,3607347441254402,18109904691677428,7329744114375168,111815402156052577,387899177751286560,21793562765053154,190210356118850,7290247306954992,18034760113735873,375123372068952672,864165491639234,111981737086913618,29007454491721738,7289843849810306,338934295056385,7304778548084978,75745988188955520,87020651245106,36895109898038832,353489920772309953,90914906022923,353520032993869969,75984477304704,7590410568695953,353482084147544078,14504514413580385,113500008677473,11121439070168208,367915346885993482,7289175074241332,7328180129375617,346267793240377441,148185459178417156,73306135461981130,396772259956614146,1360516320461780,93176]
set_option maxHeartbeats 0 in
theorem item_r0_g5_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g5 (decR (unp9 TR_item_r0_g5)) = true := by decide +kernel
theorem item_r0_g5 : J0L_g5.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g5_chk

def TR_item_r0_g6 : List ℕ := [76197165701530560,173042784921549312,10971297954680952,1364355067880545,80220149961524215,346276040438813184,382344400339854347,108284527534104458,7290230999970826,148335817792748737,119405395668427786,613767806332608,19914163614065808,346282670752146530,7364984436974593,346275698109697537,7290614296415114,14542075958132847,111965735391132769,152254550458378,753033463005648,1243806204876721,116214484415055314,15630898692483169,7289839837357249,144440892577401097,7364980358788608,112718822328194,19914157321823379,19914157321961569,346282670752146530,14578880226812929,112718838546433,353482467502325905,7364976631370689,108284380789802900,82959858745491457,346274952042843648,3607030324887746,396772112510042160,77633583295265376,353518466935560203,83035040098918368,108284527534104460,7290230999980043,76121715146554561,789804326688779,367920818042139696,789020532386314,353486389497643056,7346198250471466,18110047395336290,8341858005235200,7364977215105122,360710844182240353,72927978346727521,147884949560701536,111815519704104970,58921733899621152,108321158046251520,12701042428732423,3606964300763522,14503727410237488,151088647580065,61393352814324721,50649292691569440,792151495433088,360703832018486359,9036146082014219,7290230999666804,76272067069977793,147884949645627360,111965809199735828,7301650616253216,15592539248114698,14514686019506114,526765481305556161,1503785412053089,7289839730295025,360696754557823412,14560094039418049,7346198250465505,18110047393566818,7289831535883776,346268962978325088,10820851924783105,144353859695751050,15555753794635796,789803206138464,72927978644865841,76272066687767136,147884949730585705,111965809199735818,58921733899620960,7421334994156032,353519248920627076,7290622531450752,346267788910470352,563586500396075,18109945375452626,10821267684762740,144466561316782767,382352580481536007,3757653244348432,73499588663686132,145792716562262987,75745991832206208,541831205293226592,7289839690039298,7401757893834240,28931567571182690,375138252748062817,3607363739519882,145412997072234622,789023929356308,104601571808183376,375138244483766880,541831988050048512,14504510167999489,7364984478990505,77501516429280,10820860123152528,683705270930376577,79202963769458795,1518681429938117,83185321526092852,144429937959467616,792152599583616,7376732096644084,346267803178607714,7376872825283425,14504143122436704,76842422609090,14578876403877939,19914532307444834,19914149168096464,3682100980666753,7365767194791985,353519248936439905,346267837641734016,14616436292858978,188644798550036,54254601687361684,353482850605543104,346274911444018292,12857705836328448,12701036220106863,77525806858082,145781601835926672,7290214676113635,3606964298993762,14503727410237488,151196301361345,7290618624018482,14513126534489281,144580074659325121,375160157522380909,14503735478559937,7346194086896932,7365074128418400,8206440991670114,7290618283837748,112717294425985,752621615686804,375160157522382769,7440125107081153,11121585836802050,151496248541185,639514093585393,375124164635788275,73680208199517130,4208253539849376]
set_option maxHeartbeats 0 in
theorem item_r0_g6_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g6 (decR (unp9 TR_item_r0_g6)) = true := by decide +kernel
theorem item_r0_g6 : J0L_g6.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g6_chk

def tc_r0_g7_0 : List ℕ := [75746020839949248,75745988189263886,683675143586022384,400822135804903703,73346743106667466,50405023933328544,45105618614649808,3907641985141920,789803843126645,789024353560702,174935407771976688,1091947968654627,101748365347351540,45105624779074574,764028574530720,25249067420914039,76271970009987075,678149256786803594,1095078666334487,102048944338594804,683678306385397067,346305354021568619,3606997161047050,360703065530329342,534622788135640896,3682524799255198,458779661678640,174935408240029687,353522380716961059,789803845781290,21924272102769652,346269370966640654,375133947379826691,228206513710094,346274854113134832,25624383761945088,396766633194487680,75746337957674592,3606985011460608,753820470339838,360737842793407543,346278039296312654,22618687405165262,7738947443000067,21879702644309002,94084436913887238,58688887769819427,50347380571204906,353487579765304624,3682492184291716,375129283440624286,387081892242542,28933867685506421,492355500401668,493920847458576,37646557365465362,453242077959556,603532094552113,678144563538390000,75745975609646602,792151779411754,72214918362179230,76272074840609760,4133042922617738,360698043131560227,679928448081079299,530446803546933527,396769413451825822,21904698488482862,396772125066685728,453241648770532,1091165220666582,21719775700491553,114282853171489,115848408600723,10971149575431318,7367324854321249,1091947288278816,1059972701443440,152052737984882,21945829542543409,382344695821338630,367911062687803684,18109908941543427,354571276537332002,346271720979806218,789415307868914,95602889098492946,752287207154694,22849466374915063,29163998014931523,50404538200845651,396803406421702657,3606972625124160,73198844943631155,104977637917066574,174935605114793290,75783869589911136,346271727422965728,792934491257737,346305355103582261,678114439521933318,382344329158891799,45105620625635338,683629344067604544,4133014553587206,21875356890021937,678114440740603210,530597146087021847,115946780699797150,76271988334731555,50404521893852170,29194518178530241,389555093928213312,382351431655360525,353499875473325002,228602391068160,32838340407487828,174935411889629545,382339216557048771,389553112306216324,21793575253542926,375125369648906400,396766633194482882,353492300782960224,759393624881774,349911519033288958,3606981406553098,21908608672039875,25399043498737152,227016408891264,21877495190324215,678107043973905418,641862069711366,759308054004535,72219571886851063,115946784518405280,50405015694661923,753821365470145,453242586544177,37159861655284086,50347066817383392,360702625312051585,1435659672609806,123444957035391991,104827005931387968,73234037248100362,104676752112205838,25774717890817248,50404990808845539,21905477602911457,29194518005121994,123390448179637550,39751677676325952,3682484034499589,29159301928256500,58764366934032392,73248293432425344,73234036904495904,1513935999665770,762797475036530,683603120835423605,263006874042647,790585625088437,367911058402935792,21909391980641283,29138187344440515,367911050120073508,354571276535562531,346277200284334090,759670511857010,95602889098492944,534587967198554403,21878088968522878,353488803679448074,29194635596392042,753821402692489,32537745193790451,104601571691527108,104601603967054858,263006893596553,754219757703605,122902366462378992,353483266693225536,21870277448599395,21793571003727456,266137905978240,104677034465527159,172983292199718926,759670511855928,21717223499856912,112717253542181,8266734064678037,12702210188691553,21719971729557697,104676646016005728,357163069007683392,7738442371787722,353492252736455626,88293513253245806,8304278283584458,346277997757957345,28936190950249056,22694887984435588,353491493556022563,753821405323886,72891245105180020,32537745703383648,22433838934847812,396772178791367630,102085706614598606,361785955048819872,396770636514714638,752287207643427,29163998010508279,534590360241270062,43511239484090014,32537745193784928,759699052491076,8304278283583825,683678306382742753,382344337394896998,396770640578795630,683674853405940003,21875015528387060,21878479763039238,353483641517013888,375165633611852266,76046884364060458,8232264524528522,461069102777089,50346989780429809,7971715490964481,101298650620751137,72518624304298275,29193735035059008,375133653964653508,28936190913564682,104601501608012164,403993122583329802,72901812449514356,101785910041447296,104977328077211534,174935605114793290,386319231266439182,50404513736135050,102088054586180545,75745992002075328,72366773391286080,73234036907998176,75745988192765962,21877495190324208,29157001879680010,353488346216525102,683630126862926794,32537761840982118,794500008571204,72931893162044400,227115970843502,228206513295797,754391360177138,15487672147753013,360697162570232835,29083757064403971,29158535204564163,264572389518628,25549243388292433,27129618798018048,227024478563716,3682117402067283,104676752524225873,678114114595062769,73230513647645975,21679260092499936,228214673667082,263007515345234,27129618798898516,21794349942116643,75821160701394624,534582109786300224,21878088968522878,75821132940585994,72443068685845777,7738942902101002,353488362523979054,396772177900004360,752287207154698,753821445096439,29645387001594871,102054481313837002,396772120571302858,312349405778208,72933457354850642,25699536621108000,29985184529581930,32988573081828864,21878887590522339,14505292887294049,28931547526608384,7404106145955938,4132973699951726,353519249217749333,32462930589581184,21871072263578112,25474098300747360,72406661320590627,21871060122346656,72367188872857443,36297685472679940,360702735893425443,27128062455358478,360696795309647137,7592391799188481,360695979937834273,18260182045172836,375124938688682784,1059972701469697,21793740107499890,43549513580192736,25549251372219072,21869861268372490,227803155955296,354571276540870996,73202366983113312,364301786585456448,346270215026443250,417210157624416,25774656784662674,353481692853152069,95602889107713027,752287207154694,7327396562043895,396772120747413898,80613990237171,719358655473310,21878113220002609,375132871339167753,754244209142798,72406661320590679,3907551775597728,21905477128618325,32612857241702883,367911449397882147,72366781441757198,382347518205824160,173002191232629710,101298337165837272,683629343731376640,76121715571255398,172983295244634624]
def tc_r0_g7_1 : List ℕ := [102049347956871576,346274911698910080,790703766637066,683633257858918654,639513882169446,759699052491127,7738942892830709,72443067462743050,72375436534998528,73234036907998368,76121785311497088,382339022861584714,50404933987596676,14615653750898977,678109147998621987,353483274848735334,375133556161078275,25549243133589794,72421957458293770,22395680847107040,792152075838432,526842982693012848,353483274933660963,18335334946268163,346269794643726339,29159105903520962,25323808635252099,18109908984398018,25549662713347680,3693450797309971,534590813104110961,28897070175102622,526956458165398756,29159415838992772,76046603353454884,29835636689977354,29986709278305125,29239175649305088,101373420632445327,36201806722147200,28931616749261295,7292603717268673,7346202325558468,28931544384943300,7368131786655841,396804971935567982,375126894397163524,32462564137206148,353518466420188128,29239173295024996,29239175503319439,29159326179754381,34344704778974595,36427232225673221,29084181401899498,36372431018304096,1055973216079886,1091165254189588,72217828988035009,367909875727783009,7515266630897678,7292603717683202,7346202495427780,353482875058655428,1052923550082433,11121536925508852,43527790689090432,382338833881978368,21793933762753546,50347011697348995,25323804815856001,18335432789687904,28896286865229123,792934494336004,29159326180639152,29159330298237385,32537712493951968,375130800031952260,303742980631396,21980621875545077,29121722039402883,375130832656121860,3606981406553098,375125353341429313,36336399441785857,25323788336735331,28931559758963881,113500177662049,461242064242033,94535819342516881,754603313763748,29194517665383414,792152074948996,7738442371787764,375461515535219520,29985992259015264,354270697204608388,80613957952526,7289880201771166,678144560269202016,346271727417200742,375133564399317313,104902182353664388,7738343600051092,639513921950592,375133564409057719,76057867399919914,678114114558036864,29648948956722455,375164067490140672,11196575897416705,39676439499402339,14729165899071168,14578896535600995,10896000748121187,7300007559691872,151863314476225,353482075995181204,353519249089913857,21679260982052641,346275257647002634,21722301402679310,375126144259162080,29158535057227779,29157001814640483,25323808635252099,1054395466905794,526842982694781268,353483274848726307,14580828893242371,396767040710957952,683674851218798602,75821132169493643,7738939963442545,8304278251060032,353522381097370849,7289880267225984,80607788241504,7738343938144414,101072849795334150,678108577237291022,346267813628252262,72931109039041838,104676743860812384,104902092672307633,683630211665849290,61844196839998566,375124954998809184,530296510661002186,353489177897543326,72219571940385802,754195293071520,382374833098172785,792155045431310,360702650028009118,1095078999814465,76272000832476145,104902150718915534,7913871683530]
def TR_item_r0_g7 : List ℕ := [tc_r0_g7_0,tc_r0_g7_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_g7_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g7 (decR (unp9 TR_item_r0_g7)) = true := by decide +kernel
theorem item_r0_g7 : J0L_g7.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g7_chk

def TR_item_r0_g8 : List ℕ := [76197165704184768,173042784751680000,25323895865899320,141272150603001795,104902154067700896,1095082394987534,137818428180628848,101306103382900416,23463937530299331,105127587971362094,346269371498823264,360702735808523040,104751897102434318,29093574461815392,227864357536718,21869494735012179,490789390735968,526954110430741488,396772202275034413,367911058292563776,353485615818184707,346278075005233443,319560765148128,346304572345792565,360698311906007044,14581246781011972,138119214284633092,382344695861580768,174936014840715652,23147322020463939,382351805870828835,346278347909535750,678109368997801834,267703421564183,25624514181897552,1435977365816259,527406544434070901,389552746237968771,21869503864197123,137327814053489858,32838340407557280,172983315725932032,375125369648901432,396779165566637475,137853827288230179,105052496966973600,1095082394987530,763003051279728,105052496950887411,104977604079912980,29138244420635136,265355148202288,21984535635388759,526878182289927459,21943856595013923,116212135505144835,346275216880985092,29834925356924938,25774677291986211,21877334665630947,7738964084884419,25549250947476771,72930326875795780,73194152175724128,1089600079237632,29138244675757105,115765180903287088,526878182290812196,75821075259789603,14691581337895216,375124954022019362,346275216878386179,21877323094573060,22621822730699149,794499457351972,346269354932810737,227807320854532,97462856224697330,753821405323872,396772520021784916,104751897272322062,76272001819107936,360710563131652992,319560765148128,76272004812018101,172983246152366784,3982704506376600,1093514258387377,346271727460516848,790586265600974,29159399447185392,25398953892670755,72367172579552557,104977368505226208,29138244675402336,268486179361072,21869494729704436,21869502759355682,353483657818205570,353519249091683332,789021004826403,29834925395411381,25549243388292387,25774803677500813,29083374423356355,7738947143106432,304101403979044,29083797826350004,72366858644253795,32537785962429216,137853826778622916,29621984893992096,22696176616566058,762821936593930,353492260010357810,115725856019452512,346275273954097539,263789632613668,396767040710962419,346270536639037446,761648056889641,228590843581783,789803168072020,396772520024439123,30677833454220302,32612857241762784,382339640868691776,792151226901506,382351463755370551,46890437129892874,75896313518062080,22620950330601769,25549662713352495,353483674132313107,1436001828766670,76046884360521077,29614891696515531,792152075925902,527404978917606389,382338849939407235,302953088729098,29158543297004881,263789632627296,21832681461074257,346272118455914510,22676101792625674,94047565940527501,266138841149859,7738964084884084,227807320854532,32763148904890704,1055272510919620,104676719399986228,1054400396567136,375130832655808852,32462613954070378,21924287650262416,32537704425090340,21907825189682784,396766645337479776,382344761064882048,94016854661971972,21944720985616611,76347218997417120,29121721148537740,226273972940067,25549247254561104,29083789713314784,263006874824065,1015238085673970,76046509512954289,762805622891530,43836059308087]
set_option maxHeartbeats 0 in
theorem item_r0_g8_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g8 (decR (unp9 TR_item_r0_g8)) = true := by decide +kernel
theorem item_r0_g8 : J0L_g8.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g8_chk

def tc_r0_g9_0 : List ℕ := [83035053307921440,82959892218639374,683675632894575696,400746991057092887,396773398707831659,396773398758767622,102089619736584000,346278388714833226,37891722786352141,94761065716725221,104827017048989280,83035036451151744,174936003758458093,396773398755228678,3682199070379982,460043639378438398,80198427621178379,36454237030628358,375133622419842059,79260598344485856,68607546139459589,174935411549858784,172983625309043718,876510155539032,174935411550240822,79732585578683435,36449149453295424,1361607222952997,174935408368288854,343631608428005,83035040183867664,4133108874318912,985602727214354,50877105783654672,868682277758112,18410512565689399,828174392350754,678148294722206259,43587125964539159,375128101625172480,151887977791495,3606984586793041,15520522095526527,97763342594606402,47266119968887850,36223097202086496,30097820329869989,92355406673380,353485610633171381,36222989782966080,37213854572741189,3607038563549861,54479992369821744,868862685224544,4057906244540500,97462856734379089,4133051207904301,360698043300544900,679928448081964036,876505435557143,36453895798948471,32838287833359373,36449149350951947,762500496458307,526692791168632178,190993241355364,301394493997202,14506075644199060,7553612756399808,151867496604868,104977637917951347,367919253743469899,44504672410636526,869644886201856,18410512565689392,828174392350754,387861182279862003,40804046561383392,29870037893579621,94089851115504196,97462831945245702,101831399975191633,80446370749867022,173041243625078798,3644911669174104,44152668041541265,718572632790624,353518468135630902,29165188338349062,45105620625635339,459999357256355808,3607396355708939,94611193030804753,174935408367527520,530672299160113552,43471236952323125,353486414255657568,868862091082759,346276048559411088,678259628352480,97763366253911093,83410817781210912,80190828526852427,830548163911488,529973143637911,29870037898003156,396772972629608644,396773317167022475,454828395773963,37314847574453525,36494516811203621,346277973011493894,94647159292133678,1091948052695428,389558999467939920,865057517965547,130685436939047190,84848711225974944,360702724012766225,97913721698059309,174936003756688619,36373637433212937,4040689478355461,32462605378513150,563586552640996,101183186283173136,123466771473694181,25248749588384736,3607347439531011,353489903576701012,105127596294996290,687857677198944,80190852988014962,360710559744390161,382345205511187790,1014572324617262,117244576474225009,534663886465484261,680258523876382,347131163456180594,94084465378443278,80368091488249440,83110164891536425,29166729387393035,94760751873457347,80368091488249440,73202049921475595,101832524050106976,94871028015696384,80416262772951552,349874020571111232,80221030854913067,527628847900368384,346275698978469941,346277973011447819,375160157607417123,18109974256718221,104902141756585454,829757018737152,37132574187950353,83392757566931813,346272925678387211,37123470472974733,80333682793906853,80368091485595232,104902142529037920,94615938758247467,94617861812577984,544995005916672,83393498750128567,94608823393820832,36456181936524676,678148294732397579,43663045231478039,97387654315875840,379755841997188,346270948393062484,346277973011447819,104977290642384864,30677827029664322,367913423070462626,92355406664080,3682141747384757,36446801759430910,36456552686370822,346271303089921920,375165633696795947,83260772001056459,174935411889643562,36448371005783234,382378567376831056,52319514398298624,830547126798539,101183186198238480,21871072433535461,18485701814312171,94647941879170382,837950369863691,1095862444609591,396772999140825363,835321130469422,102085707127782482,347356597954448352,102816786944349133,83452157010132576,68982972747899910,396773294629391424,80413523458089995,80444801579125920,172983303323477003,389559024183842328,43444655845250089,83185309639346784,346276048559021568,3607042172493865,104977286257545653,82959895945645541,94841376350571563,172983300098641931,15253422604565016,80444018815940981,104601607191871499,102009779018700048,82959892218275424,375129667097890704,29166729387393035,83485905486446787,83485909075378180,83485904938043904,21952535980018176,353491176533853218,353489614622789965,94616296300515373,4133051207904302,360698043300544900,760506273672196,79694919186482258,312362064590281,21985318507217330,7443366554355171,151104954627073,14729161866412176,101071667163423745,382379528670806401,3607363738976260,360698311906431412,353491102596925444,29158926268032004,396772915893277225,526992505868390692,309222415172068,21871068402550133,1091165221075973,36148350038842849,114282854056033,28931535426945555,7553612799738049,367910666638313857,115848578562146,104601604051989559,104601596185314576,172983300353445902,868677687762456,14615654425953367,101184752138491115,360703812185460197,83486230704788521,43587194836815360,375129667097418336,368923922656146827,102009778857225227,378856005305198,29288485503471031,21945845856674784,32462568171196421,360697961719964448,302968376985604,29196866789867953,94618644567616805,346278047448270155,173002191232624142,353491946635494264,868677772696948,1015237835293590,83260495919223891,97471747788775584,174935408367527616,4040253263647120,83034995435606453,379756351655424,346271005978759252,3607042172493865,79514533948428725,79739630059120128,80447932782780576,83410817781238656,375133657909811531,382345124379136334,526926799055131008,29167940209315204,36373588551991684,375133979985924110,302928242246603,21870277509639605,108436309314389295,36372430941327747,25549332569690404,29092783380361156,14505292886409313,21719188693956096,29156953151029250,8266713257438306,21718430333669668,21943163357927426,25248672551227393,346269375063424800,79710598863650304,79582234678926627,21904694288548227,21909390791169412,526955675312001508,526843349354152227,29159415745219876,22621724880667013,21946204868797444,29091218143924238,21944643681812064,360703041066749966,34341966406001677,360696787155920929,7968898305764353,12700652825945473,114282810713473,367909484690285712,375133549024355426,18260182045172836,375133549024369728,117244576474583041,34344313438519302,36373222864502795,338152346321956,29213336427467184,83410703028233184,303746884084320,389553927686010289,83260495154815584,3992154314153856,3607372270928309,29159415869867044,1014547863412229]
def tc_r0_g9_1 : List ℕ := [919724143003920,864168676706549,353485623207040272,375133580878428482,28866158548586893,830163561910660,104676666700235185,102057142915441536,387862865425594853,346275999672832992,353485623215471623,29722879983892802,29156272310901989,353489944348795968,303742981057540,867296611272049,102057636296495382,80445584543058816,80574151359828014,82959895786392458,678148286776345872,101146514298081430,375160158032094720,346304570458279883,94008527581156320,101147994543154182,29836419868053518,36456560831730052,82959892254425573,29870155483974144,80368091742495748,80188174818653678,346276046638259712,29166729387457543,83260421780530178,530221381671739403,864165583651925,80598222313483536,15517391361679872,367919293323019586,79656670689366528,396772919982512928,389559016716189710,80338794210212162,1062601863096384,80447932782776593,83561107276860288,11]
def TR_item_r0_g9 : List ℕ := [tc_r0_g9_0,tc_r0_g9_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_g9_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g9 (decR (unp9 TR_item_r0_g9)) = true := by decide +kernel
theorem item_r0_g9 : J0L_g9.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g9_chk

def tc_r0_g10_0 : List ℕ := [83335924899054624,173042792905416192,39676542699534840,1362822514947557,94798231205806711,346277622262731456,95141900059370510,79663642253375524,37125616934288544,39676545667797221,490007150540261,3682211041734005,527480906678011253,396772985118671248,360697961737838400,304526758081540,346272110302611697,461081199873509,102086489151997009,549270535359140448,174935408495913214,342065536307712,29159326181523889,68607546177947342,174936014925655008,37576679115720005,47341338996520421,83035056491288544,30677827000505929,342065496047620,304535608473649,130153965082214837,389559024183845952,375131631724568064,174935408750648171,32763147161997797,302161242636688,36488255899493430,837159460125707,1361615376680017,73157327237073175,346277622262731456,360701954676384782,145371429883100171,1093516794100416,115736031952995600,396768589919991172,30061462306674149,353484424272070949,32897838153287141,29196865938751973,835610255963630,980046514226544,353491175934886993,762805629969419,353491460945114161,115736031955653120,30061462306674149,353484424272098704,69058068423414146,32537721139600896,360697961635029888,1089599989875755,353519249771631888,94159924039923182,104677033243272203,360705413808377865,97613145635416224,83260458629435785,104977620395887296,94100206033036800,719355388133764,29159326178870355,714659098855118,69058114161574517,30115134295875360,14731536276633616,36373588508242948,353485223336033285,36448370920950148,389564556059842571,30061166825558027,39977051275441636,29008262050914912,40202587228968000,375125753258718245,36448370901356932,29021951808152160,377314059143232,865730884286833,980046514226544,338152309613617,4057910234700048,79712233876261969,94091433159758898,360703065534576868,346278388713063374,527481692366515213,396772985118671248,304526758044677,375126527690441137,360703791212313605,367917695155492324,396773302778694240,683827772321461262,338152310970647,83260413532606899,1363597070308512,489224854537110,527480123921106001,29175143857275280,39751604380726276,396768215198900832,79657004027847552,396772997005887552,3607388212207488,79662190720749652,375133573403376011,360703016611771403,37124670427257707,36382618841827296,101297125869806596,82959854922155904,36373226003145772,358128000230405,29841165257085364,864168677167118,454033279550736,375133580886795313,389559382525007332,375131615413602912,32537717933366123,18485641004728720,32763558504964704,375126150715564050,417813621903748,32763143044399537,29160499975820352,338934552072578,1089599989875794,104677033236665616,32462621725557221,353523163568947205,83260829039233632,39901894552313874,66109460258585664,80217801642171456,120916941713934340,601953395632524,527599644264912,11046388173494544,104751864232405152,1109599939999011,8420296668106804,15592535853876096,72931112858488704,754677758956416,54555161610683189,382350648934273536,753159656471424,382344338076135989,18485681774238817,76046600134665314,375164068096277376,789803590977226,97913618883008785,104827009065150144,106517681257808357,162040883673984,119330283560731348,72927978099462145,688468136956800,76046908821701334,75746337949717456,129757844752275474,680258608792514,116174571284515062,3740098605465606,73303705566362590,54480032025523684,11121536914131648,116214484415939918,14736324682082698,567500374278818,375123373214663378,73228556869043146,76196921942611008,568282686381962,382339232824726612,84846647399104523,29175143857615882,1016020472371206,1089599996067987,104977254652113265,10971157917818762,382344394474091527,389555102174109504,14616436813129826,58921709406151690,80218405271877120,28931553215451648,29873951680758436,51477299802243748,94795882972273248,104601599622526752,755450853751584,367948607988676663,7300406842398726,1016020847002094,72215276788335603,14616436728144576,104977254662286346,527203700268938,172983600844738997,21904694629171800,382344320928245858,375133189086411360,534580528205942794,526804589426737,563586245592144,75821067022013717,14588648309440522,396778443780897802,29165212797371243,82959895775706816,29175143922703968,94799796853699590,97913618882984640,36305990115789312,683677482825839621,605112755063063,454034192578613,116174575613612021,789020532385156,75745971109086192,353486389495472640,8865514902148042,61393341351628994,73119007767605856,104601599622526752,75971422827800352,360703840138689696,1093513061313422,36155780032851216,75971422809981701,72373442788588704,75745971112513936,346273268567210496,527604319567882,14664201757748209,864948216278026,36456194298839857,173041243612384224,72300638157714936,116174571292071947,10820929298964868,8565540006003374,491572750146144,1109176075322645,375126576841053172,61318123772318592,566716821152256,389559068941307953,346273391329547136,75821108725334026,346273391329547328,353486479093973002,353488803248100298,382343154771354635,18335375713696132,109560081063740078,1018368440009674,79504716984092023,73398509374570176,346273268216864736,396765458896868746,360703024768134158,530296595800943918,8420296668106766,375160154128621440,75821474536810368,73381981685501962,375160154128621536,353523163483667328,683675167201396426,72366875376445649,7593541560147936,683675142698751937,3682102663250406,367915387653330001,102048557048875214,534589997731380096,61769056433551006,151973325255456,104676654169811956,382350652456006666,45105624861336587,94760695052177376,104751889118148288,755450853751392,47040687572760631,101070587047279584,367919268832244739,752242466545162,72291212447634866,1093512899529504,18260371444821268,172983608998917128,36483558461375064,72214918372878433,76196921939072064,396772104271920000,683674759649968132,50649135560589510,61393328353138272,3682175032927200,73022777651792881,10971215825380320,97462856309663904,83485900601903497,8728165204521994,174936011999772963,29197648910675054,73008602696319854,50650015150177248,75821160701459040,683675134546683376,83110164551792842,382342347554144267,32537733050732941,353489120818809133,173041252190678318,101298683233889592,7368185113308193,18109969921540330,37421123165356718,491572835956224,353491086079329558,79745005364577673,8456919576956931,160502038737792,83260804611539665,116214487937676298,51477715438387208,116214487682480736,835608388681736,565151761171440,101183186283173141,51474972039773281,536992313080416]
def tc_r0_g10_1 : List ℕ := [835326395247604,1095079299711604,396765157368997012,106490699352115213,367916936861924362,104977222556977163,382341965530226570,396772214248102276,94534465914537993,130639931328522435,8284904031315936,762805625582600,72373043715933079,4057898008449424,76046570908453872,101153430875612656,82959887367226469,21945507891973824,338152223794178,15328567264768272,367916145949919534,72443100075844619,396778443780842506,76272000999642058,76045904608032,106520029443589493,79202606743780224,119330283563384933,15408195717040129,375163288638516000,375165633603898176,789020375874432,367916912397702578,789020375874432,789803130922418,683675167162595571,3907545145345457,1093513189589620,104977327015535764,29197648929447818,21871121016084590,191776519415906,346271058363968881,1017585683989057,375163285334870263,174936011914839754,39751620697027592,29168767898349605,534591085915478026,375127298087594686,72215333870957574,389564548245835786,3907569437339017,341282495877172,72928764924808464,3907950925976448,764057557094452,4057899065672117,534620444002782193,22021757053914814,75745956083475555,3606990445417130,567500374279152,101183186198238482,44261076249999457,678110175005538912,389557817047351413,101298666927744011,1063005802592450,359049563972961268,360700700954148874,353482492184294407,346274911444018286,50404987793571940,639514096239461,14589072685892403,353482858759224192,389555193031650254,375133988147622918,3907609274566753,4756507636]
def TR_item_r0_g10 : List ℕ := [tc_r0_g10_0,tc_r0_g10_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_g10_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g10 (decR (unp9 TR_item_r0_g10)) = true := by decide +kernel
theorem item_r0_g10 : J0L_g10.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g10_chk

set_option maxHeartbeats 0 in
theorem rf : RF mm TT true RR base.toFinset := by
  have rok_0_0 : rok (168960, 3) = true := by decide +kernel
  have rfe_0_0 : RF mm TT true [(168960, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 168960 3 0 132096 36864 ones_lit_0_0 RL_lit_0_0 bz_lit_0_0
      (fun _ he => by simp at he) rok_0_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_0
  have rok_0_1 : rok (202752, 3) = true := by decide +kernel
  have rfe_0_1 : RF mm TT true [(202752, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 202752 3 0 133120 69632 ones_lit_0_1 RL_lit_0_1 bz_lit_0_1
      (fun _ he => by simp at he) rok_0_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_1
  have rok_0_2 : rok (196800, 3) = true := by decide +kernel
  have rfe_0_2 : RF mm TT true [(196800, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 196800 3 0 131136 65664 ones_lit_0_2 RL_lit_0_2 bz_lit_0_2
      (fun _ he => by simp at he) rok_0_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_2
  have rok_0_3 : rok (99, 3) = true := by decide +kernel
  have rfe_0_3 : RF mm TT true [(99, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 99 3 0 65 34 ones_lit_0_3 RL_lit_0_3 bz_lit_0_3
      (fun _ he => by simp at he) rok_0_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_3
  have rok_0_4 : rok (163845, 3) = true := by decide +kernel
  have rfe_0_4 : RF mm TT true [(163845, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 163845 3 0 131073 32772 ones_lit_0_4 RL_lit_0_4 bz_lit_0_4
      (fun _ he => by simp at he) rok_0_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_4
  have rf0 : RF mm TT true RL0 base.toFinset := rf_append rfe_0_0 (rf_append rfe_0_1 (rf_append rfe_0_2 (rf_append rfe_0_3 (rfe_0_4))))
  have rok_1_0 : rok (19923571, 5) = true := by decide +kernel
  have rfe_1_0 : RF mm TT true [(19923571, 5)] base.toFinset :=
    rf_entry_lit (RL0) [99] 19923571 5 0 3145793 16777778 ones_lit_1_0 RL_lit_1_0 bz_lit_1_0
      (rf0) rok_1_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_0
  have rok_1_1 : rok (23812096, 5) = true := by decide +kernel
  have rfe_1_1 : RF mm TT true [(23812096, 5)] base.toFinset :=
    rf_entry_lit (RL0) [202752] 23812096 5 0 6424576 17387520 ones_lit_1_1 RL_lit_1_1 bz_lit_1_1
      (rf0) rok_1_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_1
  have rok_1_2 : rok (22729728, 5) = true := by decide +kernel
  have rfe_1_2 : RF mm TT true [(22729728, 5)] base.toFinset :=
    rf_entry_lit (RL0) [168960] 22729728 5 0 5374976 17354752 ones_lit_1_2 RL_lit_1_2 bz_lit_1_2
      (rf0) rok_1_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_2
  have rok_1_3 : rok (22708245, 5) = true := by decide +kernel
  have rfe_1_3 : RF mm TT true [(22708245, 5)] base.toFinset :=
    rf_entry_lit (RL0) [163845] 22708245 5 0 5373953 17334292 ones_lit_1_3 RL_lit_1_3 bz_lit_1_3
      (rf0) rok_1_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_3
  have rok_1_4 : rok (236768, 6) = true := by decide +kernel
  have rfe_1_4 : RF mm TT true [(236768, 6)] base.toFinset :=
    rf_entry_lit (RL0) [168960, 202752, 196800] 236768 6 0 134208 102560 ones_lit_1_4 RL_lit_1_4 bz_lit_1_4
      (rf0) rok_1_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_4
  have rok_1_5 : rok (236551, 6) = true := by decide +kernel
  have rfe_1_5 : RF mm TT true [(236551, 6)] base.toFinset :=
    rf_entry_lit (RL0) [168960, 202752, 163845] 236551 6 0 134145 102406 ones_lit_1_5 RL_lit_1_5 bz_lit_1_5
      (rf0) rok_1_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_5
  have rok_1_6 : rok (7576576, 5) = true := by decide +kernel
  have rfe_1_6 : RF mm TT true [(7576576, 5)] base.toFinset :=
    rf_entry_lit (RL0) [168960, 202752] 7576576 5 0 7474176 102400 ones_lit_1_6 RL_lit_1_6 bz_lit_1_6
      (rf0) rok_1_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_6
  have rf1 : RF mm TT true RL1 base.toFinset := rf_append rfe_1_0 (rf_append rfe_1_1 (rf_append rfe_1_2 (rf_append rfe_1_3 (rf_append rfe_1_4 (rf_append rfe_1_5 (rfe_1_6))))))
  have rok_2_0 : rok (31359005, 6) = true := by decide +kernel
  have rfe_2_0 : RF mm TT true [(31359005, 6)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [22708245] 31359005 6 0 13762561 17596444 ones_lit_2_0 RL_lit_2_0 bz_lit_2_0
      (rf_append (rf0) rf1) rok_2_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_0
  have rok_2_1 : rok (28312443, 6) = true := by decide +kernel
  have rfe_2_1 : RF mm TT true [(28312443, 6)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [19923571] 28312443 6 0 11534401 16778042 ones_lit_2_1 RL_lit_2_1 bz_lit_2_1
      (rf_append (rf0) rf1) rok_2_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_1
  have rok_2_2 : rok (31388672, 6) = true := by decide +kernel
  have rfe_2_2 : RF mm TT true [(31388672, 6)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [22729728] 31388672 6 0 13763584 17625088 ones_lit_2_2 RL_lit_2_2 bz_lit_2_2
      (rf_append (rf0) rf1) rok_2_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_2
  have rok_2_3 : rok (32471040, 6) = true := by decide +kernel
  have rfe_2_3 : RF mm TT true [(32471040, 6)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [23812096] 32471040 6 0 14813184 17657856 ones_lit_2_3 RL_lit_2_3 bz_lit_2_3
      (rf_append (rf0) rf1) rok_2_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_3
  have rok_2_4 : rok (236775, 7) = true := by decide +kernel
  have rfe_2_4 : RF mm TT true [(236775, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [236768, 236551] 236775 7 0 134209 102566 ones_lit_2_4 RL_lit_2_4 bz_lit_2_4
      (rf_append (rf0) rf1) rok_2_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_4
  have rok_2_5 : rok (7576583, 7) = true := by decide +kernel
  have rfe_2_5 : RF mm TT true [(7576583, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [236551, 7576576] 7576583 7 0 7474177 102406 ones_lit_2_5 RL_lit_2_5 bz_lit_2_5
      (rf_append (rf0) rf1) rok_2_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_5
  have rok_2_6 : rok (7576800, 7) = true := by decide +kernel
  have rfe_2_6 : RF mm TT true [(7576800, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [236768, 7576576] 7576800 7 0 7474240 102560 ones_lit_2_6 RL_lit_2_6 bz_lit_2_6
      (rf_append (rf0) rf1) rok_2_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_6
  have rf2 : RF mm TT true RL2 base.toFinset := rf_append rfe_2_0 (rf_append rfe_2_1 (rf_append rfe_2_2 (rf_append rfe_2_3 (rf_append rfe_2_4 (rf_append rfe_2_5 (rfe_2_6))))))
  have rok_3_0 : rok (28340091, 7) = true := by decide +kernel
  have rfe_3_0 : RF mm TT true [(28340091, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [28312443] 28340091 7 0 11537473 16802618 ones_lit_3_0 RL_lit_3_0 bz_lit_3_0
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
    exact ⟨item_r0_g0, item_r0_g1, item_r0_g2, item_r0_g3, item_r0_g4, item_r0_g5, item_r0_g6, item_r0_g7, item_r0_g8, item_r0_g9, item_r0_g10⟩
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
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15862849 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hM, _, hs, hR⟩
  exact PEqualNP.Outside.V_meta_123812__k10.Inf.lowR C.size (by omega) (PEqualNP.Outside.V_meta_123812__k10.Inf.bridge C hM hR)

end PEqualNP.Outside.V_meta_123812__k10

theorem PEqualNP.Outside.V_meta_123812__k10 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15862849 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15862849 (5 * i.val + j.val)) C →
  10 ≤ C.size) :=
  ⟨PEqualNP.Outside.V_meta_123812__k10.sup_main, fun C h1 h2 h3 => by
    by_contra h
    exact PEqualNP.Outside.V_meta_123812__k10.inf_main ⟨C, h1, h2, by omega, h3⟩⟩
