import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124045__k10

namespace Sup

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [4, 9]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.and, [1, 8]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.not, [17]⟩, ⟨GateOp.and, [15, 18]⟩], 19⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26958383 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.V_meta_124045__k10.Sup.C0, PEqualNP.Outside.V_meta_124045__k10.Sup.m0, PEqualNP.Outside.V_meta_124045__k10.Sup.r0, by decide, ?_⟩
  intro u v
  rw [PEqualNP.Outside.V_meta_124045__k10.Sup.eval_eq_outM u v]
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

def TAB : ℕ := 26958383
def AF (i : Fin 5) (j : Fin 5) : Bool := Nat.testBit TAB (5 * i.val + j.val)
def mm : ℕ := 2 ^ 25 - 1
def TT : ℕ := TAB
def ones : List ℕ := (List.range 25).filter fun p => TAB.testBit p
def zers : ℕ := mm ^^^ TT
def xs : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]
def base : List ℕ := xs ++ [0, mm]

def RL0 : List (ℕ × ℕ) := [(5280, 3), (18874386, 3), (557073, 3), (3148800, 3), (5248000, 3), (20971540, 3), (24600, 3), (10496000, 3), (164000, 3), (12595200, 3), (3168, 3), (17425, 3), (3244032, 3), (5406720, 3), (792, 3), (660, 3), (98400, 3), (594, 3), (10813440, 3), (12976128, 3), (786456, 3), (15139264, 4), (14694848, 4)]
def RL1 : List (ℕ × ℕ) := [(22708245, 6), (623219, 6), (19942419, 6), (14057888, 6), (11895136, 6), (13645216, 6), (11545952, 6), (27482, 6), (918428, 6), (22708896, 5), (22042272, 5), (11545611, 5), (13644813, 5), (7347424, 4), (14070784, 4), (11906048, 4), (7569632, 4)]
def RL2 : List (ℕ × ℕ) := [(31359904, 7), (30439328, 7), (15744480, 7), (16220640, 7), (11545963, 7), (13645229, 7), (11906400, 7), (14071200, 7), (24894487, 7), (1014750, 7)]
def RL3 : List (ℕ × ℕ) := [(31389600, 8), (15744495, 8)]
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

def ones_lit_0_0 : List ℕ := [5, 12]
def RL_lit_0_0 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_0 : List ℕ := [160, 5120, 1056, 4224, 0, 5280]
def EJ_0_0 := exN 5280 4128 ones_lit_0_0 1152 RL_lit_0_0 0
  ((jobs0N ones_lit_0_0 1152 5280 RL_lit_0_0 bz_lit_0_0 3).filter
    fun j => !(skipJ 5280 4128 ones_lit_0_0 1152 RL_lit_0_0 j))
def ones_lit_0_1 : List ℕ := [1, 24]
def RL_lit_0_1 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_1 : List ℕ := [18, 18874368, 2097154, 16777232, 0, 18874386]
def EJ_0_1 := exN 18874386 16777218 ones_lit_0_1 2097168 RL_lit_0_1 0
  ((jobs0N ones_lit_0_1 2097168 18874386 RL_lit_0_1 bz_lit_0_1 3).filter
    fun j => !(skipJ 18874386 16777218 ones_lit_0_1 2097168 RL_lit_0_1 j))
def ones_lit_0_2 : List ℕ := [0, 19]
def RL_lit_0_2 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_2 : List ℕ := [17, 557056, 32769, 524304, 0, 557073]
def EJ_0_2 := exN 557073 524289 ones_lit_0_2 32784 RL_lit_0_2 0
  ((jobs0N ones_lit_0_2 32784 557073 RL_lit_0_2 bz_lit_0_2 3).filter
    fun j => !(skipJ 557073 524289 ones_lit_0_2 32784 RL_lit_0_2 j))
def ones_lit_0_3 : List ℕ := [11, 20]
def RL_lit_0_3 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_3 : List ℕ := [3072, 3145728, 1049600, 2099200, 0, 3148800]
def EJ_0_3 := exN 3148800 1050624 ones_lit_0_3 2098176 RL_lit_0_3 0
  ((jobs0N ones_lit_0_3 2098176 3148800 RL_lit_0_3 bz_lit_0_3 3).filter
    fun j => !(skipJ 3148800 1050624 ones_lit_0_3 2098176 RL_lit_0_3 j))
def ones_lit_0_4 : List ℕ := [12, 20]
def RL_lit_0_4 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_4 : List ℕ := [5120, 5242880, 1049600, 4198400, 0, 5248000]
def EJ_0_4 := exN 5248000 1052672 ones_lit_0_4 4195328 RL_lit_0_4 0
  ((jobs0N ones_lit_0_4 4195328 5248000 RL_lit_0_4 bz_lit_0_4 3).filter
    fun j => !(skipJ 5248000 1052672 ones_lit_0_4 4195328 RL_lit_0_4 j))
def ones_lit_0_5 : List ℕ := [2, 24]
def RL_lit_0_5 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_5 : List ℕ := [20, 20971520, 4194308, 16777232, 0, 20971540]
def EJ_0_5 := exN 20971540 16777220 ones_lit_0_5 4194320 RL_lit_0_5 0
  ((jobs0N ones_lit_0_5 4194320 20971540 RL_lit_0_5 bz_lit_0_5 3).filter
    fun j => !(skipJ 20971540 16777220 ones_lit_0_5 4194320 RL_lit_0_5 j))
def ones_lit_0_6 : List ℕ := [3, 14]
def RL_lit_0_6 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_6 : List ℕ := [24, 24576, 8200, 16400, 0, 24600]
def EJ_0_6 := exN 24600 16392 ones_lit_0_6 8208 RL_lit_0_6 0
  ((jobs0N ones_lit_0_6 8208 24600 RL_lit_0_6 bz_lit_0_6 3).filter
    fun j => !(skipJ 24600 16392 ones_lit_0_6 8208 RL_lit_0_6 j))
def ones_lit_0_7 : List ℕ := [11, 23]
def RL_lit_0_7 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_7 : List ℕ := [10240, 10485760, 2099200, 8396800, 0, 10496000]
def EJ_0_7 := exN 10496000 8390656 ones_lit_0_7 2105344 RL_lit_0_7 0
  ((jobs0N ones_lit_0_7 2105344 10496000 RL_lit_0_7 bz_lit_0_7 3).filter
    fun j => !(skipJ 10496000 8390656 ones_lit_0_7 2105344 RL_lit_0_7 j))
def ones_lit_0_8 : List ℕ := [5, 17]
def RL_lit_0_8 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_8 : List ℕ := [160, 163840, 32800, 131200, 0, 164000]
def EJ_0_8 := exN 164000 131104 ones_lit_0_8 32896 RL_lit_0_8 0
  ((jobs0N ones_lit_0_8 32896 164000 RL_lit_0_8 bz_lit_0_8 3).filter
    fun j => !(skipJ 164000 131104 ones_lit_0_8 32896 RL_lit_0_8 j))
def ones_lit_0_9 : List ℕ := [12, 23]
def RL_lit_0_9 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_9 : List ℕ := [12288, 12582912, 4198400, 8396800, 0, 12595200]
def EJ_0_9 := exN 12595200 8392704 ones_lit_0_9 4202496 RL_lit_0_9 0
  ((jobs0N ones_lit_0_9 4202496 12595200 RL_lit_0_9 bz_lit_0_9 3).filter
    fun j => !(skipJ 12595200 8392704 ones_lit_0_9 4202496 RL_lit_0_9 j))
def ones_lit_0_10 : List ℕ := [5, 11]
def RL_lit_0_10 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_10 : List ℕ := [96, 3072, 1056, 2112, 0, 3168]
def EJ_0_10 := exN 3168 2080 ones_lit_0_10 1088 RL_lit_0_10 0
  ((jobs0N ones_lit_0_10 1088 3168 RL_lit_0_10 bz_lit_0_10 3).filter
    fun j => !(skipJ 3168 2080 ones_lit_0_10 1088 RL_lit_0_10 j))
def ones_lit_0_11 : List ℕ := [0, 14]
def RL_lit_0_11 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_11 : List ℕ := [17, 17408, 1025, 16400, 0, 17425]
def EJ_0_11 := exN 17425 16385 ones_lit_0_11 1040 RL_lit_0_11 0
  ((jobs0N ones_lit_0_11 1040 17425 RL_lit_0_11 bz_lit_0_11 3).filter
    fun j => !(skipJ 17425 16385 ones_lit_0_11 1040 RL_lit_0_11 j))
def ones_lit_0_12 : List ℕ := [16, 20]
def RL_lit_0_12 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_12 : List ℕ := [98304, 3145728, 1081344, 2162688, 0, 3244032]
def EJ_0_12 := exN 3244032 1114112 ones_lit_0_12 2129920 RL_lit_0_12 0
  ((jobs0N ones_lit_0_12 2129920 3244032 RL_lit_0_12 bz_lit_0_12 3).filter
    fun j => !(skipJ 3244032 1114112 ones_lit_0_12 2129920 RL_lit_0_12 j))
def ones_lit_0_13 : List ℕ := [17, 20]
def RL_lit_0_13 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_13 : List ℕ := [163840, 5242880, 1081344, 4325376, 0, 5406720]
def EJ_0_13 := exN 5406720 1179648 ones_lit_0_13 4227072 RL_lit_0_13 0
  ((jobs0N ones_lit_0_13 4227072 5406720 RL_lit_0_13 bz_lit_0_13 3).filter
    fun j => !(skipJ 5406720 1179648 ones_lit_0_13 4227072 RL_lit_0_13 j))
def ones_lit_0_14 : List ℕ := [3, 9]
def RL_lit_0_14 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_14 : List ℕ := [24, 768, 264, 528, 0, 792]
def EJ_0_14 := exN 792 520 ones_lit_0_14 272 RL_lit_0_14 0
  ((jobs0N ones_lit_0_14 272 792 RL_lit_0_14 bz_lit_0_14 3).filter
    fun j => !(skipJ 792 520 ones_lit_0_14 272 RL_lit_0_14 j))
def ones_lit_0_15 : List ℕ := [2, 9]
def RL_lit_0_15 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_15 : List ℕ := [20, 640, 132, 528, 0, 660]
def EJ_0_15 := exN 660 516 ones_lit_0_15 144 RL_lit_0_15 0
  ((jobs0N ones_lit_0_15 144 660 RL_lit_0_15 bz_lit_0_15 3).filter
    fun j => !(skipJ 660 516 ones_lit_0_15 144 RL_lit_0_15 j))
def ones_lit_0_16 : List ℕ := [5, 16]
def RL_lit_0_16 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_16 : List ℕ := [96, 98304, 32800, 65600, 0, 98400]
def EJ_0_16 := exN 98400 65568 ones_lit_0_16 32832 RL_lit_0_16 0
  ((jobs0N ones_lit_0_16 32832 98400 RL_lit_0_16 bz_lit_0_16 3).filter
    fun j => !(skipJ 98400 65568 ones_lit_0_16 32832 RL_lit_0_16 j))
def ones_lit_0_17 : List ℕ := [1, 9]
def RL_lit_0_17 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_17 : List ℕ := [18, 576, 66, 528, 0, 594]
def EJ_0_17 := exN 594 514 ones_lit_0_17 80 RL_lit_0_17 0
  ((jobs0N ones_lit_0_17 80 594 RL_lit_0_17 bz_lit_0_17 3).filter
    fun j => !(skipJ 594 514 ones_lit_0_17 80 RL_lit_0_17 j))
def ones_lit_0_18 : List ℕ := [16, 23]
def RL_lit_0_18 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_18 : List ℕ := [327680, 10485760, 2162688, 8650752, 0, 10813440]
def EJ_0_18 := exN 10813440 8454144 ones_lit_0_18 2359296 RL_lit_0_18 0
  ((jobs0N ones_lit_0_18 2359296 10813440 RL_lit_0_18 bz_lit_0_18 3).filter
    fun j => !(skipJ 10813440 8454144 ones_lit_0_18 2359296 RL_lit_0_18 j))
def ones_lit_0_19 : List ℕ := [17, 23]
def RL_lit_0_19 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_19 : List ℕ := [393216, 12582912, 4325376, 8650752, 0, 12976128]
def EJ_0_19 := exN 12976128 8519680 ones_lit_0_19 4456448 RL_lit_0_19 0
  ((jobs0N ones_lit_0_19 4456448 12976128 RL_lit_0_19 bz_lit_0_19 3).filter
    fun j => !(skipJ 12976128 8519680 ones_lit_0_19 4456448 RL_lit_0_19 j))
def ones_lit_0_20 : List ℕ := [3, 19]
def RL_lit_0_20 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_20 : List ℕ := [24, 786432, 262152, 524304, 0, 786456]
def EJ_0_20 := exN 786456 524296 ones_lit_0_20 262160 RL_lit_0_20 0
  ((jobs0N ones_lit_0_20 262160 786456 RL_lit_0_20 bz_lit_0_20 3).filter
    fun j => !(skipJ 786456 524296 ones_lit_0_20 262160 RL_lit_0_20 j))
def ones_lit_0_21 : List ℕ := [16, 17, 23]
def RL_lit_0_21 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_21 : List ℕ := [448, 458752, 14680064, 2162752, 4325504, 8651008, 0, 15139264]
def EJ_0_21 := exN 15139264 8585216 ones_lit_0_21 6554048 RL_lit_0_21 0
  ((jobs0N ones_lit_0_21 6554048 15139264 RL_lit_0_21 bz_lit_0_21 4).filter
    fun j => !(skipJ 15139264 8585216 ones_lit_0_21 6554048 RL_lit_0_21 j))
def ones_lit_0_22 : List ℕ := [11, 12, 23]
def RL_lit_0_22 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_22 : List ℕ := [448, 14336, 14680064, 2099264, 4198528, 8397056, 0, 14694848]
def EJ_0_22 := exN 14694848 8394752 ones_lit_0_22 6300096 RL_lit_0_22 0
  ((jobs0N ones_lit_0_22 6300096 14694848 RL_lit_0_22 bz_lit_0_22 4).filter
    fun j => !(skipJ 14694848 8394752 ones_lit_0_22 6300096 RL_lit_0_22 j))
def ones_lit_1_0 : List ℕ := [0, 2, 17, 19, 20, 24]
def RL_lit_1_0 : List (ℕ × ℕ) := [(557073, 3), (20971540, 3), (5406720, 3)]
def bz_lit_1_0 : List ℕ := [21, 688128, 22020096, 1081345, 4325380, 17301520, 0, 22708245]
def EJ_1_0 := exN 22708245 18481157 ones_lit_1_0 4227088 RL_lit_1_0 0
  ((jobs0N ones_lit_1_0 4227088 22708245 RL_lit_1_0 bz_lit_1_0 6).filter
    fun j => !(skipJ 22708245 18481157 ones_lit_1_0 4227088 RL_lit_1_0 j))
def ones_lit_1_1 : List ℕ := [0, 1, 5, 9, 16, 19]
def RL_lit_1_1 : List (ℕ × ℕ) := [(557073, 3), (98400, 3), (594, 3)]
def bz_lit_1_1 : List ℕ := [19, 608, 622592, 32801, 65602, 524816, 0, 623219]
def EJ_1_1 := exN 623219 590371 ones_lit_1_1 32848 RL_lit_1_1 0
  ((jobs0N ones_lit_1_1 32848 623219 RL_lit_1_1 bz_lit_1_1 6).filter
    fun j => !(skipJ 623219 590371 ones_lit_1_1 32848 RL_lit_1_1 j))
def ones_lit_1_2 : List ℕ := [0, 1, 11, 14, 20, 24]
def RL_lit_1_2 : List (ℕ × ℕ) := [(18874386, 3), (3148800, 3), (17425, 3)]
def bz_lit_1_2 : List ℕ := [19, 19456, 19922944, 1049601, 2099202, 16793616, 0, 19942419]
def EJ_1_2 := exN 19942419 17844227 ones_lit_1_2 2098192 RL_lit_1_2 0
  ((jobs0N ones_lit_1_2 2098192 19942419 RL_lit_1_2 bz_lit_1_2 6).filter
    fun j => !(skipJ 19942419 17844227 ones_lit_1_2 2098192 RL_lit_1_2 j))
def ones_lit_1_3 : List ℕ := [5, 17, 20, 23]
def RL_lit_1_3 : List (ℕ × ℕ) := [(164000, 3), (5406720, 3), (12976128, 3)]
def bz_lit_1_3 : List ℕ := [416, 425984, 13631488, 1081376, 4325504, 8651008, 0, 14057888]
def EJ_1_3 := exN 14057888 9568288 ones_lit_1_3 4489600 RL_lit_1_3 0
  ((jobs0N ones_lit_1_3 4489600 14057888 RL_lit_1_3 bz_lit_1_3 6).filter
    fun j => !(skipJ 14057888 9568288 ones_lit_1_3 4489600 RL_lit_1_3 j))
def ones_lit_1_4 : List ℕ := [5, 16, 20, 23]
def RL_lit_1_4 : List (ℕ × ℕ) := [(3244032, 3), (98400, 3), (10813440, 3)]
def bz_lit_1_4 : List ℕ := [352, 360448, 11534336, 1081376, 2162752, 8651008, 0, 11895136]
def EJ_1_4 := exN 11895136 9502752 ones_lit_1_4 2392384 RL_lit_1_4 0
  ((jobs0N ones_lit_1_4 2392384 11895136 RL_lit_1_4 bz_lit_1_4 6).filter
    fun j => !(skipJ 11895136 9502752 ones_lit_1_4 2392384 RL_lit_1_4 j))
def ones_lit_1_5 : List ℕ := [5, 12, 20, 23]
def RL_lit_1_5 : List (ℕ × ℕ) := [(5280, 3), (5248000, 3), (12595200, 3)]
def bz_lit_1_5 : List ℕ := [416, 13312, 13631488, 1049632, 4198528, 8397056, 0, 13645216]
def EJ_1_5 := exN 13645216 9441312 ones_lit_1_5 4203904 RL_lit_1_5 0
  ((jobs0N ones_lit_1_5 4203904 13645216 RL_lit_1_5 bz_lit_1_5 6).filter
    fun j => !(skipJ 13645216 9441312 ones_lit_1_5 4203904 RL_lit_1_5 j))
def ones_lit_1_6 : List ℕ := [5, 11, 20, 23]
def RL_lit_1_6 : List (ℕ × ℕ) := [(3148800, 3), (10496000, 3), (3168, 3)]
def bz_lit_1_6 : List ℕ := [352, 11264, 11534336, 1049632, 2099264, 8397056, 0, 11545952]
def EJ_1_6 := exN 11545952 9439264 ones_lit_1_6 2106688 RL_lit_1_6 0
  ((jobs0N ones_lit_1_6 2106688 11545952 RL_lit_1_6 bz_lit_1_6 6).filter
    fun j => !(skipJ 11545952 9439264 ones_lit_1_6 2106688 RL_lit_1_6 j))
def ones_lit_1_7 : List ℕ := [1, 3, 9, 11, 14]
def RL_lit_1_7 : List (ℕ × ℕ) := [(24600, 3), (792, 3), (594, 3)]
def bz_lit_1_7 : List ℕ := [26, 832, 26624, 2114, 8456, 16912, 0, 27482]
def EJ_1_7 := exN 27482 18954 ones_lit_1_7 8528 RL_lit_1_7 0
  ((jobs0N ones_lit_1_7 8528 27482 RL_lit_1_7 bz_lit_1_7 6).filter
    fun j => !(skipJ 27482 18954 ones_lit_1_7 8528 RL_lit_1_7 j))
def ones_lit_1_8 : List ℕ := [2, 3, 9, 17, 19]
def RL_lit_1_8 : List (ℕ × ℕ) := [(792, 3), (660, 3), (786456, 3)]
def bz_lit_1_8 : List ℕ := [28, 896, 917504, 131204, 262408, 524816, 0, 918428]
def EJ_1_8 := exN 918428 655884 ones_lit_1_8 262544 RL_lit_1_8 0
  ((jobs0N ones_lit_1_8 262544 918428 RL_lit_1_8 bz_lit_1_8 6).filter
    fun j => !(skipJ 918428 655884 ones_lit_1_8 262544 RL_lit_1_8 j))
def ones_lit_1_9 : List ℕ := [5, 9, 17, 19, 20, 24]
def RL_lit_1_9 : List (ℕ × ℕ) := [(164000, 3), (5406720, 3)]
def bz_lit_1_9 : List ℕ := [672, 688128, 22020096, 1081376, 4325504, 17302016, 0, 22708896]
def EJ_1_9 := exN 22708896 18481696 ones_lit_1_9 4227200 RL_lit_1_9 0
  ((jobs0N ones_lit_1_9 4227200 22708896 RL_lit_1_9 bz_lit_1_9 5).filter
    fun j => !(skipJ 22708896 18481696 ones_lit_1_9 4227200 RL_lit_1_9 j))
def ones_lit_1_10 : List ℕ := [5, 9, 12, 14, 20, 24]
def RL_lit_1_10 : List (ℕ × ℕ) := [(5280, 3), (5248000, 3)]
def bz_lit_1_10 : List ℕ := [672, 21504, 22020096, 1049632, 4198528, 16794112, 0, 22042272]
def EJ_1_10 := exN 22042272 17846816 ones_lit_1_10 4195456 RL_lit_1_10 0
  ((jobs0N ones_lit_1_10 4195456 22042272 RL_lit_1_10 bz_lit_1_10 5).filter
    fun j => !(skipJ 22042272 17846816 ones_lit_1_10 4195456 RL_lit_1_10 j))
def ones_lit_1_11 : List ℕ := [0, 1, 3, 11, 20, 23]
def RL_lit_1_11 : List (ℕ × ℕ) := [(3148800, 3), (10496000, 3)]
def bz_lit_1_11 : List ℕ := [11, 11264, 11534336, 1049601, 2099202, 8396808, 0, 11545611]
def EJ_1_11 := exN 11545611 9439243 ones_lit_1_11 2106368 RL_lit_1_11 0
  ((jobs0N ones_lit_1_11 2106368 11545611 RL_lit_1_11 bz_lit_1_11 5).filter
    fun j => !(skipJ 11545611 9439243 ones_lit_1_11 2106368 RL_lit_1_11 j))
def ones_lit_1_12 : List ℕ := [0, 2, 3, 12, 20, 23]
def RL_lit_1_12 : List (ℕ × ℕ) := [(5248000, 3), (12595200, 3)]
def bz_lit_1_12 : List ℕ := [13, 13312, 13631488, 1049601, 4198404, 8396808, 0, 13644813]
def EJ_1_12 := exN 13644813 9441293 ones_lit_1_12 4203520 RL_lit_1_12 0
  ((jobs0N ones_lit_1_12 4203520 13644813 RL_lit_1_12 bz_lit_1_12 5).filter
    fun j => !(skipJ 13644813 9441293 ones_lit_1_12 4203520 RL_lit_1_12 j))
def ones_lit_1_13 : List ℕ := [5, 11, 12, 20]
def RL_lit_1_13 : List (ℕ × ℕ) := [(5280, 3)]
def bz_lit_1_13 : List ℕ := [224, 7168, 7340032, 1049632, 2099264, 4198528, 0, 7347424]
def EJ_1_13 := exN 7347424 1054752 ones_lit_1_13 6292672 RL_lit_1_13 0
  ((jobs0N ones_lit_1_13 6292672 7347424 RL_lit_1_13 bz_lit_1_13 4).filter
    fun j => !(skipJ 7347424 1054752 ones_lit_1_13 6292672 RL_lit_1_13 j))
def ones_lit_1_14 : List ℕ := [12, 17, 20, 23]
def RL_lit_1_14 : List (ℕ × ℕ) := [(5248000, 3)]
def bz_lit_1_14 : List ℕ := [13312, 425984, 13631488, 1082368, 4329472, 8658944, 0, 14070784]
def EJ_1_14 := exN 14070784 9572352 ones_lit_1_14 4498432 RL_lit_1_14 0
  ((jobs0N ones_lit_1_14 4498432 14070784 RL_lit_1_14 bz_lit_1_14 4).filter
    fun j => !(skipJ 14070784 9572352 ones_lit_1_14 4498432 RL_lit_1_14 j))
def ones_lit_1_15 : List ℕ := [11, 16, 20, 23]
def RL_lit_1_15 : List (ℕ × ℕ) := [(3148800, 3)]
def bz_lit_1_15 : List ℕ := [11264, 360448, 11534336, 1082368, 2164736, 8658944, 0, 11906048]
def EJ_1_15 := exN 11906048 9504768 ones_lit_1_15 2401280 RL_lit_1_15 0
  ((jobs0N ones_lit_1_15 2401280 11906048 RL_lit_1_15 bz_lit_1_15 4).filter
    fun j => !(skipJ 11906048 9504768 ones_lit_1_15 2401280 RL_lit_1_15 j))
def ones_lit_1_16 : List ℕ := [5, 16, 17, 20]
def RL_lit_1_16 : List (ℕ × ℕ) := [(164000, 3)]
def bz_lit_1_16 : List ℕ := [224, 229376, 7340032, 1081376, 2162752, 4325504, 0, 7569632]
def EJ_1_16 := exN 7569632 1245216 ones_lit_1_16 6324416 RL_lit_1_16 0
  ((jobs0N ones_lit_1_16 6324416 7569632 RL_lit_1_16 bz_lit_1_16 4).filter
    fun j => !(skipJ 7569632 1245216 ones_lit_1_16 6324416 RL_lit_1_16 j))
def ones_lit_2_0 : List ℕ := [5, 9, 17, 19, 20, 23, 24]
def RL_lit_2_0 : List (ℕ × ℕ) := [(14057888, 6), (22708896, 5)]
def bz_lit_2_0 : List ℕ := [928, 950272, 30408704, 1081376, 4325504, 8651008, 17302016, 0, 31359904]
def EJ_2_0 := exN 31359904 26870304 ones_lit_2_0 4489600 RL_lit_2_0 0
  ((jobs0N ones_lit_2_0 4489600 31359904 RL_lit_2_0 bz_lit_2_0 7).filter
    fun j => !(skipJ 31359904 26870304 ones_lit_2_0 4489600 RL_lit_2_0 j))
def ones_lit_2_1 : List ℕ := [5, 9, 12, 14, 20, 23, 24]
def RL_lit_2_1 : List (ℕ × ℕ) := [(13645216, 6), (22042272, 5)]
def bz_lit_2_1 : List ℕ := [928, 29696, 30408704, 1049632, 4198528, 8397056, 16794112, 0, 30439328]
def EJ_2_1 := exN 30439328 26235424 ones_lit_2_1 4203904 RL_lit_2_1 0
  ((jobs0N ones_lit_2_1 4203904 30439328 RL_lit_2_1 bz_lit_2_1 7).filter
    fun j => !(skipJ 30439328 26235424 ones_lit_2_1 4203904 RL_lit_2_1 j))
def ones_lit_2_2 : List ℕ := [5, 11, 12, 20, 23]
def RL_lit_2_2 : List (ℕ × ℕ) := [(14694848, 4), (13645216, 6), (11545952, 6), (7347424, 4)]
def bz_lit_2_2 : List ℕ := [480, 15360, 15728640, 1049632, 2099264, 4198528, 8397056, 0, 15744480]
def EJ_2_2 := exN 15744480 9443360 ones_lit_2_2 6301120 RL_lit_2_2 0
  ((jobs0N ones_lit_2_2 6301120 15744480 RL_lit_2_2 bz_lit_2_2 7).filter
    fun j => !(skipJ 15744480 9443360 ones_lit_2_2 6301120 RL_lit_2_2 j))
def ones_lit_2_3 : List ℕ := [5, 16, 17, 20, 23]
def RL_lit_2_3 : List (ℕ × ℕ) := [(15139264, 4), (14057888, 6), (11895136, 6), (7569632, 4)]
def bz_lit_2_3 : List ℕ := [480, 491520, 15728640, 1081376, 2162752, 4325504, 8651008, 0, 16220640]
def EJ_2_3 := exN 16220640 9633824 ones_lit_2_3 6586816 RL_lit_2_3 0
  ((jobs0N ones_lit_2_3 6586816 16220640 RL_lit_2_3 bz_lit_2_3 7).filter
    fun j => !(skipJ 16220640 9633824 ones_lit_2_3 6586816 RL_lit_2_3 j))
def ones_lit_2_4 : List ℕ := [0, 1, 3, 5, 11, 20, 23]
def RL_lit_2_4 : List (ℕ × ℕ) := [(11545952, 6), (11545611, 5)]
def bz_lit_2_4 : List ℕ := [11, 352, 11264, 11534336, 1049633, 2099266, 8397064, 0, 11545963]
def EJ_2_4 := exN 11545963 9439275 ones_lit_2_4 2106688 RL_lit_2_4 0
  ((jobs0N ones_lit_2_4 2106688 11545963 RL_lit_2_4 bz_lit_2_4 7).filter
    fun j => !(skipJ 11545963 9439275 ones_lit_2_4 2106688 RL_lit_2_4 j))
def ones_lit_2_5 : List ℕ := [0, 2, 3, 5, 12, 20, 23]
def RL_lit_2_5 : List (ℕ × ℕ) := [(13645216, 6), (13644813, 5)]
def bz_lit_2_5 : List ℕ := [13, 416, 13312, 13631488, 1049633, 4198532, 8397064, 0, 13645229]
def EJ_2_5 := exN 13645229 9441325 ones_lit_2_5 4203904 RL_lit_2_5 0
  ((jobs0N ones_lit_2_5 4203904 13645229 RL_lit_2_5 bz_lit_2_5 7).filter
    fun j => !(skipJ 13645229 9441325 ones_lit_2_5 4203904 RL_lit_2_5 j))
def ones_lit_2_6 : List ℕ := [5, 11, 16, 20, 23]
def RL_lit_2_6 : List (ℕ × ℕ) := [(10496000, 3), (3168, 3), (11895136, 6), (11545952, 6), (11906048, 4)]
def bz_lit_2_6 : List ℕ := [352, 11264, 360448, 11534336, 1082400, 2164800, 8659200, 0, 11906400]
def EJ_2_6 := exN 11906400 9504800 ones_lit_2_6 2401600 RL_lit_2_6 0
  ((jobs0N ones_lit_2_6 2401600 11906400 RL_lit_2_6 bz_lit_2_6 7).filter
    fun j => !(skipJ 11906400 9504800 ones_lit_2_6 2401600 RL_lit_2_6 j))
def ones_lit_2_7 : List ℕ := [5, 12, 17, 20, 23]
def RL_lit_2_7 : List (ℕ × ℕ) := [(5280, 3), (12595200, 3), (14057888, 6), (13645216, 6), (14070784, 4)]
def bz_lit_2_7 : List ℕ := [416, 13312, 425984, 13631488, 1082400, 4329600, 8659200, 0, 14071200]
def EJ_2_7 := exN 14071200 9572384 ones_lit_2_7 4498816 RL_lit_2_7 0
  ((jobs0N ones_lit_2_7 4498816 14071200 RL_lit_2_7 bz_lit_2_7 7).filter
    fun j => !(skipJ 14071200 9572384 ones_lit_2_7 4498816 RL_lit_2_7 j))
def ones_lit_2_8 : List ℕ := [0, 1, 2, 11, 12, 14, 16, 17, 19, 20, 24]
def RL_lit_2_8 : List (ℕ × ℕ) := [(18874386, 3), (557073, 3), (3148800, 3), (22708245, 6), (19942419, 6)]
def bz_lit_2_8 : List ℕ := [23, 23552, 753664, 24117248, 1082369, 2164738, 4329476, 17317904, 0, 24894487]
def EJ_2_8 := exN 24894487 18569223 ones_lit_2_8 6325264 RL_lit_2_8 0
  ((jobs0N ones_lit_2_8 6325264 24894487 RL_lit_2_8 bz_lit_2_8 7).filter
    fun j => !(skipJ 24894487 18569223 ones_lit_2_8 6325264 RL_lit_2_8 j))
def ones_lit_2_9 : List ℕ := [1, 2, 3, 9, 11, 12, 14, 16, 17, 19]
def RL_lit_2_9 : List (ℕ × ℕ) := [(24600, 3), (660, 3), (27482, 6), (918428, 6)]
def bz_lit_2_9 : List ℕ := [30, 960, 30720, 983040, 67650, 135300, 270600, 541200, 0, 1014750]
def EJ_2_9 := exN 1014750 743950 ones_lit_2_9 270800 RL_lit_2_9 0
  ((jobs0N ones_lit_2_9 270800 1014750 RL_lit_2_9 bz_lit_2_9 7).filter
    fun j => !(skipJ 1014750 743950 ones_lit_2_9 270800 RL_lit_2_9 j))
def ones_lit_3_0 : List ℕ := [5, 9, 12, 14, 17, 19, 20, 23, 24]
def RL_lit_3_0 : List (ℕ × ℕ) := [(31359904, 7), (30439328, 7), (14071200, 7)]
def bz_lit_3_0 : List ℕ := [928, 29696, 950272, 30408704, 1082400, 4329600, 8659200, 17318400, 0, 31389600]
def JL_3_0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_3_0 4498816 31389600 RL_lit_3_0 bz_lit_3_0 8).filter
    fun j => !(skipJ 31389600 26890784 ones_lit_3_0 4498816 RL_lit_3_0 j)
def JL_3_0_g0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 1, [928, 30408704, 1082400, 4329600, 8659200], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_0.map fun _ => 0))]
def JL_3_0_g1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 2, [928, 30408704, 1082400, 4329600, 8659200], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_0.map fun _ => 0)), (7, 3, [928, 30408704, 1082400, 4329600, 8659200], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_0.map fun _ => 0))]
def JL_3_0_lit : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (JL_3_0_g0 ++ JL_3_0_g1)
set_option maxHeartbeats 0 in
theorem JL_3_0_eq : JL_3_0 = JL_3_0_lit := eq_of_jobsEq (by decide +kernel)
def ones_lit_3_1 : List ℕ := [0, 1, 2, 3, 5, 11, 12, 20, 23]
def RL_lit_3_1 : List (ℕ × ℕ) := [(15744480, 7), (11545963, 7), (13645229, 7)]
def bz_lit_3_1 : List ℕ := [15, 480, 15360, 15728640, 1049633, 2099266, 4198532, 8397064, 0, 15744495]
def JL_3_1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_3_1 6301120 15744495 RL_lit_3_1 bz_lit_3_1 8).filter
    fun j => !(skipJ 15744495 9443375 ones_lit_3_1 6301120 RL_lit_3_1 j)
def JL_3_1_g0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 1, [480, 15360, 15728640, 1049633, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_1.map fun _ => 0))]
def JL_3_1_g1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 2, [480, 15360, 15728640, 1049633, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_1.map fun _ => 0)), (7, 3, [480, 15360, 15728640, 1049633, 8397064], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_1.map fun _ => 0))]
def JL_3_1_lit : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (JL_3_1_g0 ++ JL_3_1_g1)
set_option maxHeartbeats 0 in
theorem JL_3_1_eq : JL_3_1 = JL_3_1_lit := eq_of_jobsEq (by decide +kernel)
def mm_lit : ℕ := 33554431
def zers_lit_r : ℕ := 6596048
def ones_lit_r : List ℕ := [0, 1, 2, 3, 5, 9, 11, 12, 14, 16, 17, 19, 20, 23, 24]
def RR_lit_r : List (ℕ × ℕ) := [(5280, 3), (18874386, 3), (557073, 3), (3148800, 3), (5248000, 3), (20971540, 3), (24600, 3), (10496000, 3), (164000, 3), (12595200, 3), (3168, 3), (17425, 3), (3244032, 3), (5406720, 3), (792, 3), (660, 3), (98400, 3), (594, 3), (10813440, 3), (12976128, 3), (786456, 3), (15139264, 4), (14694848, 4), (22708245, 6), (623219, 6), (19942419, 6), (14057888, 6), (11895136, 6), (13645216, 6), (11545952, 6), (27482, 6), (918428, 6), (22708896, 5), (22042272, 5), (11545611, 5), (13644813, 5), (7347424, 4), (14070784, 4), (11906048, 4), (7569632, 4), (31359904, 7), (30439328, 7), (15744480, 7), (16220640, 7), (11545963, 7), (13645229, 7), (11906400, 7), (14071200, 7), (24894487, 7), (1014750, 7), (31389600, 8), (15744495, 8)]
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
theorem item_e_0_0 : EJ_0_0.all (sJ 5280 4128 ones_lit_0_0 1152 RL_lit_0_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_1 : EJ_0_1.all (sJ 18874386 16777218 ones_lit_0_1 2097168 RL_lit_0_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_2 : EJ_0_2.all (sJ 557073 524289 ones_lit_0_2 32784 RL_lit_0_2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_3 : EJ_0_3.all (sJ 3148800 1050624 ones_lit_0_3 2098176 RL_lit_0_3) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_4 : EJ_0_4.all (sJ 5248000 1052672 ones_lit_0_4 4195328 RL_lit_0_4) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_5 : EJ_0_5.all (sJ 20971540 16777220 ones_lit_0_5 4194320 RL_lit_0_5) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_6 : EJ_0_6.all (sJ 24600 16392 ones_lit_0_6 8208 RL_lit_0_6) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_7 : EJ_0_7.all (sJ 10496000 8390656 ones_lit_0_7 2105344 RL_lit_0_7) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_8 : EJ_0_8.all (sJ 164000 131104 ones_lit_0_8 32896 RL_lit_0_8) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_9 : EJ_0_9.all (sJ 12595200 8392704 ones_lit_0_9 4202496 RL_lit_0_9) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_10 : EJ_0_10.all (sJ 3168 2080 ones_lit_0_10 1088 RL_lit_0_10) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_11 : EJ_0_11.all (sJ 17425 16385 ones_lit_0_11 1040 RL_lit_0_11) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_12 : EJ_0_12.all (sJ 3244032 1114112 ones_lit_0_12 2129920 RL_lit_0_12) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_13 : EJ_0_13.all (sJ 5406720 1179648 ones_lit_0_13 4227072 RL_lit_0_13) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_14 : EJ_0_14.all (sJ 792 520 ones_lit_0_14 272 RL_lit_0_14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_15 : EJ_0_15.all (sJ 660 516 ones_lit_0_15 144 RL_lit_0_15) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_16 : EJ_0_16.all (sJ 98400 65568 ones_lit_0_16 32832 RL_lit_0_16) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_17 : EJ_0_17.all (sJ 594 514 ones_lit_0_17 80 RL_lit_0_17) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_18 : EJ_0_18.all (sJ 10813440 8454144 ones_lit_0_18 2359296 RL_lit_0_18) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_19 : EJ_0_19.all (sJ 12976128 8519680 ones_lit_0_19 4456448 RL_lit_0_19) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_20 : EJ_0_20.all (sJ 786456 524296 ones_lit_0_20 262160 RL_lit_0_20) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_21 : EJ_0_21.all (sJ 15139264 8585216 ones_lit_0_21 6554048 RL_lit_0_21) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_22 : EJ_0_22.all (sJ 14694848 8394752 ones_lit_0_22 6300096 RL_lit_0_22) = true := by decide +kernel

def TR_item_e_1_0 : List ℕ := [14503727507263296,353558819083567298,18261759619717777,14617239519873218,27128160720350403,21868707684072962,18151761934937185,21716856792636240,14670650167796929,10858807610551394,180197896290591841,21757959602021590,10971928254588003,375200090571016033,350101357416981603,14654799662298721,353558810846684257,18035542788360242,678106995243047426,353556830638061954,14579663069095057,349873954047157488,7290614419748401,458382969885542593,7290214886688962,18185832113651809,7327403951367265,382468775201409216,10822425636091394,368116124420952650,11008713835436641,10822425593614993,7289053065538705,77509499397219,14428590731643216,7441686547974338,14580820985025553,346494809352831170,18036321469286736,349913475077327088,353633556189731568,18186611051160867,678107786239498946,346494805245868433,18036321469291203,21869078679088370,25401085710068739,351829666316796245,526804227943327056,346419244603169379,14579671306894850,21905085663037731,21492213499653457,11162550162032836,25474876984323169,3720056652131381,14504501930665153,11160976493159619,21794341616299299,14579663110686963,14578987666517234,7290247501587650,386319959878967998,3759198619355189,10822425595389121,386019376895665440,14579646762525888,21643277432997987,375350380067501955,21643664990722709,14504518321302819,382564271950350580,7441686546214176,21904718746641744,25438470423073012,14579288127286562,357090198278925602,21793558774007856,7440117125847938,353708676475481186,11162126166893667,346494805018067041,7289848012318032,7479646179245568,7442069943435363,7328186710041697,75935916813457,21869504198186878,368022193401277776,375254879456231523,10823583421970211,7327008410453091,25400302827960050,160282185728016720,364377673132010786,7329381359344129,14504118704179297,7289849643743425,14503727473473556,25550013577517714,18149030396121697,375198533210907936,14503719171990624,10973506000757955,350101752999247971,360771133136643361,21794349600599284,21643261293643875,353631982433725731,14579671308198914,378881820330421442,14578888464161474,14505301079968033,112741755420866,21867912697006179,7401757745198593,7480041678355969,21716840358222721,368135685211530338,7365775348924560,14580845189655745,11048259369673825,21717639507050593,357464356503266402,375274444283421794,7225800064920385,129700621898523842,7451242459407567,7254623659649858,129700633873443939,678184683697981455,151342339160624561,14502969195439407,678182930903246113,408]
set_option maxHeartbeats 0 in
theorem item_e_1_0_chk : chkJobsTN 22708245 18481157 ones_lit_1_0 4227088 RL_lit_1_0 false EJ_1_0 (decR (unp9 TR_item_e_1_0)) = true := by decide +kernel
theorem item_e_1_0 : EJ_1_0.all (sJ 22708245 18481157 ones_lit_1_0 4227088 RL_lit_1_0) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_0_chk

def TR_item_e_1_1 : List ℕ := [382413994519062336,353556833481179426,10971924177724561,71989463646844562,19914149168105766,14580450031601761,10897167073462369,7440920055609025,15570601646082147,25286232272053345,21869873624098035,14580458059267587,375348822632386370,346419652245931348,21757543846880498,189819021915984,3909883399972129,75935915477089,7477294043562100,7291413400043617,349911921790559329,353557220996017297,21904718705519713,7289831748234576,43432131502080097,21869869547234401,10971916194309456,346492444472571241,357126009278823937,526690731969506641,3609695828344609,14541303692436769,21868695454804993,353556841592005729,75948357086355,14429381727200353,18036321470171426,14279088070679088,18224574802219108,21943815784344769,14654791510336609,7291397050136112,21681628616991937,14429365421516066,375124163067173378,14580824807107924,14579671309079042,371553601303609538,18111470209911074,360922979952553250,14579663071297827,14736182189930498,346494809224102082,526802270837857059,18037087962979203,357200956299626832,27128839904299299,678143805158974706,21719196869798320,371781004503154416,25251012248399139,21803856676365411,7440708315304226,14504510124656739,360922992053087476,14578880397115536,21643261295399811,14580453980620899,14579271521224946,18262147176553107,14578097553990339,353632748800886977,18376021956732002,7289831661945026,346267788951172609,14579659034251826,7366142352015458,7289835696797377,14733051155232769,7289835698110658,353556837644318305,526727908846946497,346343317013519041,360807898205313985,346458003045958802,14578101545886817,353668763896980577,375388735239899377,21908253431084737,382526703483439298,21679663354684608,14505292757256481,14694341247977569,368059773928444706,360770725237515361,7289848271522593,678332450125145185,386360659331795525,21680837619664992,263797616462113,4020260486105378,14503727239898401,14578089401558115,386245585656456532,14578093521782928,375200082332347586,3984253757826145,21793542508136738,25248647495937121,7290622447405153,116260086855696,7290614292802753,14428598884485219,14579655001178305,151883636853025,25512824344734865,25551578923670402,21719188716945602,14654008667612163,367909476448969921,357353221036502306,7291001934577441,21718422264867841,14505289105057059,458680098797716,43732686036575330,14468503308374206,678182964872684833,7364968384739909,455548896930915,29605473633024193,21792776016218164,22105846517188706,3723074]
set_option maxHeartbeats 0 in
theorem item_e_1_1_chk : chkJobsTN 623219 590371 ones_lit_1_1 32848 RL_lit_1_1 false EJ_1_1 (decR (unp9 TR_item_e_1_1)) = true := by decide +kernel
theorem item_e_1_1 : EJ_1_1.all (sJ 623219 590371 ones_lit_1_1 32848 RL_lit_1_1) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_1_chk

def TR_item_e_1_2 : List ℕ := [7291413451053888,353708325736464481,11047072917468817,7328190828487777,19915789252773986,14578876234907137,10937866061924642,14653242259748688,7380826872376419,25286599104408673,180199478283494690,14694353477692533,25401301659086018,375199299576324963,350100574658325698,7364992589397603,353708317754385697,10823204359480370,678106995242153473,353708701531158913,7289831536782673,349873954047157392,21867928959776305,422313490936341603,21869861392622689,10973493687435555,21905501504007459,382619064697030752,10821634894462465,368040979589976650,25436521892427363,25249426431644305,21867134140827793,76718502964514,7214686787183856,21793567098479713,7290997603767313,346418873693503585,10821634682103024,349913475076433040,353557620444575472,10971924263986370,678106995242153665,346418869581232523,10821634682107586,14579255297820818,18186407077496834,351828883473187061,526729083110581488,346343317012624994,7289839772785153,14616045040444610,14279883140450545,25590341910693988,18261755712719043,3720056566302773,7440113047661667,25588768156886114,14504510082198722,7289831576577171,7291471366204562,21719604511908961,386321517239889022,3758415860671541,25249426432552035,386020151413927104,7289823381285984,14428590900618530,375274444322373506,14428986442200725,7440121032394946,382488360751309972,14579671224600768,14615669970330864,18224574802219156,7291813020282049,357089431743645889,14503727494702128,21794329472408449,353632748884052257,25589917832399138,346418869528609059,14579663070883056,21832293011111424,21793933931692322,21906284262681891,151871490312529,14579680478074270,368172499375992048,375405177104695586,25250592413735714,21905089485751490,18187972637751026,153068289939947760,364379238818334913,21907462433748483,7442078097180963,21794343248148577,7440137401794580,18336892305913490,10935151083606627,375349597224791232,7441678477421760,18186611050727522,350100962002796738,360922205305138370,14504518152308884,14428598968526114,353558394964592834,7289839775867905,378881037572622433,7291405203420865,7440903788405955,187878263685217,14579671138772258,21754404662902275,21832704904379907,14653242301782914,368059757622783265,21717631438258320,7291021894207585,25475268361448739,14654024975941729,357464372727573601,375198533085293665,14435741297166146,86417247158627425,14586079712504938,7254615505913665,86418816665241698,678184683698856970,151342338735941579,7364218068495562,678257284823590081,408]
set_option maxHeartbeats 0 in
theorem item_e_1_2_chk : chkJobsTN 19942419 17844227 ones_lit_1_2 2098192 RL_lit_1_2 false EJ_1_2 (decR (unp9 TR_item_e_1_2)) = true := by decide +kernel
theorem item_e_1_2 : EJ_1_2.all (sJ 19942419 17844227 ones_lit_1_2 2098192 RL_lit_1_2) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_2_chk

def TR_item_e_1_3 : List ℕ := [7440113088350496,357125439047841939,21904718662149217,151353434516253891,371521308007194447,3759610423703090,14580454107562226,109784911292614850,364339368873632734,172984791456516433,3759610386308935,346531195186119934,357202544323896286,109784927515143505,25288164787758046,25362135316035241,14692392293124336,10823217711888386,357277297648511230,357314965443772611,172983238255143985,21867133846201462,10933569088045153,14655602637200019,21722458062454371,7289069246475555,7328186666694147,364382508042749761,349989035709003361,21755978416231011,360775560141485763,21794329343669762,14653234063111728,172983625386402913,349876318816198486,346494961847702019,43144875406541089,357200978678595183,23313641799112561,43138613300438352,43135458235444527,7289831547426639,8345747503770625,7289848012317697,679238055787083457,43133501213993381,173040766705073679,263031339681622,129701012935910691,349911547017721351,21642886054978609,7819734099640609,21867912782599731,75939778667616,353594014689173758,3608517743078451,360847039960217090,25288173976467697,10823611973437248,371517223282606370,21794716773108003,21719192623082784,21905896959877822,151343116147289091,371602665889440879,14579654830442688,14618010048851184,21869537152870654,18148247679499921,14428590817886499,109559481127354561,353746256874357027,368060540505325154,7441287099402338,367984621112721505,14579671307756642,7478476162320720,7289848012317794,14503727536285010,18261739319897185,14654424507678864,10859989984118928,109559535395738402,349986691509396674,678182144109290593,21679267982996177,678143789104997571,21717615005182373,10896779430351458,8355146540889889,367985008244441379,113512152587042,371591569133300835,7289460540854785,11047068841033971,346419647914494049,10897170979567297,14467728662268003,18036321468392546,58160493937188672,18147468833150787,349911518266884339,357126588108928657,113903616840192,43138613344227984,43171844112437767,14615661779933000,364339367344733758,678146133217900177,25255092847224485,21873432434890562,3608521734104258,346305750836730721,678144172074923568,7477302624565925,43133501297152513,152658281152711,346418869318069442,7290997517956706,7295351359592257,7289848012764769,368058983060284514,51848310601299458,10972706977110721,160282185813402961,349911526506635230,151341530330986129,14578872091407190,58160535027655777,7290227033657904,160282181652037682,357094152412711105,678712042552407745,43133493015586565,3683283172710920,7291784522493027,526690727936409697,349880256623058910,18186985950543553,10858432515651216,14540904158036066,160282181694076560,11008713835860481,367984617076569746,10933577241343490,43133876241638496,58160481691368968,346342925588627137,151088563528897,22172384922117314,14580449990014465,10827301269326016,18035538753084099,357277294143982371,152658154216226,14428974082448162,10972307487831841,360770729313955009,368059786159044097,357125813679753024,7290616096733185,7476910690973232,75935745169920,7291397050583329,18035522318647440,7214703264506977,7254232404618291,155817554487550,108657764372275009,15043022979886273,15033631675299937,52299187115436286,678120342640183393,151342362432719537,14972574781458543,7294568596448259,14653234063614526,129717201990225886,678186974901602127,59513091742809524,7290614207906494,8359836978566979,151342304936567038,678256502578919535,7289840895474455,67266496803]
set_option maxHeartbeats 0 in
theorem item_e_1_3_chk : chkJobsTN 14057888 9568288 ones_lit_1_3 4489600 RL_lit_1_3 false EJ_1_3 (decR (unp9 TR_item_e_1_3)) = true := by decide +kernel
theorem item_e_1_3 : EJ_1_3.all (sJ 14057888 9568288 ones_lit_1_3 4489600 RL_lit_1_3) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_3_chk

def TR_item_e_1_4 : List ℕ := [14654791635969312,357125438962907379,21904718577223778,151353434516253795,371520525248520015,3759610423703090,7291413569912978,109784911291720801,364339360719905758,172984000460065105,3759610385424198,346531195101176062,357202544323896286,109784919275597137,25288164787758046,25362135230215849,7478496503276688,10823217711888385,357277297648511230,357314182685982819,172983238254259249,21867141999937749,18147473031610466,7441706847352467,21796811898748515,14578109785009443,7328194821315075,364381717130339137,349989035709003362,21831131318653539,360849913977779907,21719184595868161,7439346512819760,172983625472222306,349876318815313749,346494953693975043,43144875406541090,357200978678595183,23238497136236401,43137830542657872,43135458235444527,14579663081527119,15559643293608962,14579671308650498,679238055872912066,43133501298928037,173040766790893071,263031338787669,122487117146081571,349911547017721350,21643668897712177,15033629974413602,21868703694116403,151875438004416,353669159437860094,3607734986173491,360771112455501313,25288173975582865,18037507763266368,371516440524816673,21719572025287971,21794337370008864,21905896959877726,151342333389499395,371602657735713999,7289839689606240,7328969426267280,21869537152870654,10934351803842193,7214686789386531,109484336379543650,353746256874357027,367984612914789985,14654400045622465,367984621026902113,7289848013211841,14692380191696208,14579671308650593,7289831746455890,11047060857203809,7441311474745584,10859998138730736,109484382409265953,349986691509396577,678258079768618178,21679276222542544,678143797259618403,21793542595726757,10896787669897825,15568259573832482,367985008245326115,188665054115617,371592360044817603,14503356331577858,11047068841918611,346344503166674113,10897170978682562,7253824718702787,10821634682987713,58160493852254016,10933581196154691,349911518266884243,357126588108928657,113903616840192,43137830586438288,43171844112437766,7326621157349192,364339359190997566,678146133132080785,25255092848109125,21873432434890561,3607747045106785,346305750836730721,678144172074923568,7477302624565829,43133501212217857,77505379614822,346342933742791777,14504110550014561,14584391897241410,7289848013649506,367983846466200673,44559270148594177,18185820094084802,153068290022679889,349911526420806622,151341530416805521,7289831552873301,58160535027665089,14580050329096752,153068285946249266,357094152413586529,678712042638236354,43133493101415173,3684066016310792,14580825061027011,526766655526944866,349880256623934430,10972307402915522,10858424361933456,7327008369082561,153068285989182096,18222617864360450,368059761824389778,10933569087625729,43133884394480736,58160481692253704,346342925503692482,76718419789921,22097240173421665,7291401297753602,18041197059155040,10821634724574915,357277294143982371,77505252669217,7215860965455649,10973090160696097,360845882216377441,367984641412118017,357125813593924416,14578873791657986,14690814634547760,151871405372928,14580437674042658,10822409372418192,7215486023190626,14468128194456627,79890048002302,108657764372275010,7828344432258146,7819735800527041,45085291326482686,678120342640174273,151343137036772944,7683534328734831,7293785837783043,7439346511553086,122502515288870878,678261328737887055,59513083589082548,14503727239945822,8359837063501635,151343087779282174,678181365984835695,7290615499537175,67266487587]
set_option maxHeartbeats 0 in
theorem item_e_1_4_chk : chkJobsTN 11895136 9502752 ones_lit_1_4 2392384 RL_lit_1_4 false EJ_1_4 (decR (unp9 TR_item_e_1_4)) = true := by decide +kernel
theorem item_e_1_4 : EJ_1_4.all (sJ 11895136 9502752 ones_lit_1_4 2392384 RL_lit_1_4) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_4_chk

def TR_item_e_1_5 : List ℕ := [7440113088350496,357125439047841939,21904718662149217,151349520727305411,371521308007194442,3759610423703090,14580454107562226,73715432343423170,364339368873586654,172984791456516433,3759610386308935,346531195186119934,357202544323850206,73715448565951825,25288164787711966,25362135316035241,14692392293124336,10823217287215106,357277297648511230,357314924675137731,172983238255143985,21867133846201462,10933569088045153,14655602637200019,21722417293819491,7289069246475555,7328186666694147,364382467274068801,349989035709003361,21755978416231011,360775519372850883,21794329343669762,14653234063111728,172983625386402913,349876318816198486,346494961847702019,43140961617592609,357200978678595178,23313641794688881,43138613300438352,43135458235444522,7289831543002954,7970023764716545,7289848012317697,678862332048029377,43133501213992901,173040766705073674,263031339635542,93631533986719011,349911547017721351,21642886054978609,7819734099640609,21867912782599731,75939778667616,353594014689173758,3608517743078451,360847039960217090,25288173547370737,10823611968967488,371517223282606370,21794716773108003,21719192623082784,21905896959831262,151343116147289091,371598711331857514,14579654830442688,14618010048851184,21869537152870654,18148247679499921,14428590817886499,73114278439108801,353746256874357027,368060540505325154,7441287099402338,367984621112721505,14579671307756642,7478476162320720,7289848012317794,14503727536285010,18261739319897185,14654424507678864,10859989984118928,73114332282819362,349986691509396674,678182144109290593,21679267982995692,678143789104997571,21717615005181893,10896779430351458,7975509012887329,367985008244441379,113512152587042,371591569133300835,7289460540854785,11047068841033971,346419647914494049,10897170979567297,14467728662268003,18036321468392546,58160493932764992,18147468833150787,349911518266884339,357126588108928657,113903616840192,43138613344227984,43171844112437767,14615661779933000,364339367344733758,678146133217900177,25255092847224485,21873432434890562,3608521734104258,346305750836730721,678144172074923568,7477302624565925,43133501297152513,152658281152711,346418869318069442,7290997517956706,7295351359592257,7289848012764769,368058983060284514,51472586862245378,10972706977110721,160282185813402961,349911526506635230,151341530330986129,14578872091407190,58160535027655777,7290227033657904,160282181652037682,357094152412711105,678712042552407745,43133493015586565,3683283172710920,7291784522493027,526690727936409697,349880256623058910,18186985950543553,10858432515651216,14540904158036066,160282181694076560,11008713835860481,367984617076569746,10933577241343490,43133876241638496,58160481691368968,346342925588627137,151088563528897,22172384922117314,14580449990014465,10827301269326016,18035538753084099,357277294143982371,152658154216226,14428974082448162,10972307487831841,360770729313955009,368059786159044097,357125813679706944,7290616096733185,7476910690973232,75935745169920,7291397050583329,18035522318647440,7214703264506977,7254232404618291,155817554487550,72588285423083329,15039109190937793,15033631675299937,52299187115436286,678116428851234913,151342362432719532,14972574781458538,7294568596448259,14653234063614526,93647682272353246,678186934132921162,59513091742809044,7290614207906014,7984113239512899,151342304936567038,678256502578919530,7289840470801175,67266496803]
set_option maxHeartbeats 0 in
theorem item_e_1_5_chk : chkJobsTN 13645216 9441312 ones_lit_1_5 4203904 RL_lit_1_5 false EJ_1_5 (decR (unp9 TR_item_e_1_5)) = true := by decide +kernel
theorem item_e_1_5 : EJ_1_5.all (sJ 13645216 9441312 ones_lit_1_5 4203904 RL_lit_1_5) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_5_chk

def TR_item_e_1_6 : List ℕ := [21794325350851776,357125430809180499,14615669885856866,151349520727296098,371520525248520010,3758819427251762,7290622573461650,73715432257594465,364339360719859678,172984000459180273,3758819388972870,346456050353365246,357202544322965470,73715440326396145,18074268912938974,18148239440377513,7403343601738896,10822426375698433,357277289494784254,357314141917347938,172983230100523057,14578101461403957,25361376975175779,7365771187140243,14658020088076898,21867142168922306,7328202975936002,364381676361658177,349989027555276387,14692388346303074,360925017956955842,14504506048249345,7364201765008944,172983625558041699,349875527818862421,346419026188374530,43140961617592515,357200978678595178,16024601426909041,43137830542666992,43134667238099146,21869494611203914,22397815258564611,21869486366321667,678862332219686595,43133501383862213,173040766876703242,187878352269141,86417638196899010,349911538863994374,14430555949722673,22247525763367107,14580453982164531,227811097341216,353744304186555646,3607734987049011,360771112456386049,18074277756647569,25250620790845248,371516432371089601,14504893392725186,14654803570182336,14616856422182014,151342325234878466,371598703178130730,7289847844217952,7328969425373328,14579713857431806,10934351803832977,7214686788501698,73039133690413155,353671112126546114,367984612914780769,14579255297811745,367984621026902113,7289839775444257,21831131233723632,14579663070882913,7289831661530354,11047060942138465,7366949484724464,10859998054680816,73039179296346913,349986683355669601,678334015427945763,14465388587306219,678143805414239330,14655574311497669,10896795908559457,22402517836562211,367985008245326018,263817955653409,371593142717663522,21717252122300931,11047068841918611,346343720407999777,10897170893747906,7253824718702786,10821634683872545,58160485694103360,10933589349881666,349911518266884243,357126588108928657,113903616840192,43137830586438288,43171844112437766,7326621157349192,364339359190997566,678146133132080785,18041197059155525,14584391897241409,3607755198833761,346305750836730721,678144172074923568,7402157876755013,43133501212217857,76722621825126,346342933827726433,21718006339862113,21873432434890563,7289839775872611,367983854619927649,44183546494483969,25399715968857795,153068290022679793,349911526420806622,151341530502624913,7289831552873301,58160535027674401,21869873624535600,153068286031183922,357094152414471265,678712042724064963,43133493187243781,3684848859919880,21793938093951266,526842583117480035,349880256624819166,10972307402906307,10858424361942672,7327008369967393,153068286074125968,25436521892860419,368134906572209810,10933569087634945,43133892548207712,58160481693129224,346342925503683267,77501176704097,14883344383583329,7290618539963907,25255092848108640,10821634724574914,357277285990255394,76722494879521,7215860965455649,10973090160705313,360845890370979937,367984633259275777,357125813593878336,21867914329307139,21829573830311472,227807065585152,21868695539721411,10823192216027280,7216260543212643,21682023984285747,79890048002302,72588277269356355,7824430643300451,7819735800527041,45085291326482686,678116428850341153,151343137036772939,7683534412784746,7293785837783042,7364210002403902,86432995570998238,678261287969206090,59513083589082068,21717623029783678,7984113324447554,151343087863332094,678181374138562666,7290615074863895,67266487490]
set_option maxHeartbeats 0 in
theorem item_e_1_6_chk : chkJobsTN 11545952 9439264 ones_lit_1_6 2106688 RL_lit_1_6 false EJ_1_6 (decR (unp9 TR_item_e_1_6)) = true := by decide +kernel
theorem item_e_1_6 : EJ_1_6.all (sJ 11545952 9439264 ones_lit_1_6 2106688 RL_lit_1_6) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_6_chk

def TR_item_e_1_7 : List ℕ := [14582858994837312,364453205096899681,7326621194024547,114290876851346,7253041919782179,678107402928935617,72027818567101838,360845911515940134,353709096306587329,11008717914488930,21719580178590866,7299338536590144,21869082585188545,21718414113338979,21869103140711617,683593365230143683,371742241642630382,25250213352564003,375275639015000305,7290622490748000,21755195488576656,14428582577022146,21868699360011362,368059774139910338,25325362007829793,18111058574091266,346420027146829921,7290614250326355,360809092769670480,360770725236188257,678146924257717443,7290622880889419,29004339922403425,7290251409019632,360770725322016865,43432510484496385,350027382471579838,86455606196418098,11160181546804326,7289835781732129,86419672381011649,7328594353052166,25328574236491920,527074638451292449,10972331949035902,18223434041753089,10858827823660897,346380122764551361,346381293080065681,3758423931362112,7289856248371390,7516024031683778,108060108324208321,357200970484156621,75927592323314,346268192476156656,3795205264883762,678414594634357298,14654811979589001,14581293485497155,14540542163882690,7290639006778563,364306450074283152,14616831664535234,530259512269096032,14736181844491826,7289448396083955,7326621152004243,7366158616568929,7440907780334689,14582793764947779,346457216211116930,678108943982910145,375274827589995073,7289823381276768,10972331949008210,368022597181102270,14505297087144962,10972340107241281,375277648484478049,7327016523712800,7328186753393760,22101933162608641,86416851661701411,21943819688228550,364415287206615555,367986977244762673,29004339922403617,21869478125872225,44183596137016611,7442086078817376,678333995171030304,678145754153632331,71991408575233259,7442477202908260,527074638451292257,21644142658818238,21906655170536547,346531961944258705,7291397050126992,7291419517564609,350025026216979553,678332449871663856,350027488469984843,94680923741950657,360770725406942257,14277893720436001,25286599231810852,349875919011862654,14692759211284995,14655990109547811,22627946991827138,29605498584367299,14580058397004528,357091053995575490,21870268846304450,347253256550334051,25324583366689106,190626240877104,21829961258865598,14616048949217545,14277918020677440,25436505416002660,10898344903044195,11008713795628033,346379743829468498,25551587163216626,86417250981576290,378956553453121357,357389227894816611,353746664688992353,678107390954503920,368136076547968235,7441678562347296,25436913146588306,364302927833702590,368136468098514482,22627946133679201,350176090571905586,11051072152012896,353939573462161534,44183546284349953,357125479538688098,353482076079203427,375198516817187330,21716840272421521,115073635078896,25474860591916129,21717635260317793,7291804736922771,25250209445099521,25514014788426289,18261747643908290,10822409371984994,346457216209766690,14428582705313377,21792771855300097,375273665642308947,678334785657873600,7290606571665795,7214678722916162,22627946397284451,7215511245226177,21727105644387454,678257342745495745,7674141232604558,678191622519638305,678191606213078603,94680866665866633,44183554438496451,678257284827230017,398]
set_option maxHeartbeats 0 in
theorem item_e_1_7_chk : chkJobsTN 27482 18954 ones_lit_1_7 8528 RL_lit_1_7 false EJ_1_7 (decR (unp9 TR_item_e_1_7)) = true := by decide +kernel
theorem item_e_1_7 : EJ_1_7.all (sJ 27482 18954 ones_lit_1_7 8528 RL_lit_1_7) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_7_chk

def TR_item_e_1_8 : List ℕ := [7294601215862592,364454770612497697,7476927166969442,264588697857362,21680849975888066,678108968446284483,72027834874546579,360772340437435591,353633168800986818,25436525801619745,14655191041650002,21881374173941568,14579259289740385,14503727326164578,14579279759453281,683592574317732962,371743024400411347,18035551111505090,375199711508505745,7289831749119264,14691597433906512,7214686872118369,14578892372026465,367984621153428577,18110675220646081,10897945457126401,346344099640344769,7440120988148979,360884229363754224,360772290751776865,678146916019055714,21717623639292593,29079484755148899,7442106420220656,360922596555727969,50721551021260803,350027390625316126,129738997157985842,25587973126481191,21869498680082211,129703047120060099,7478884020303367,18115510125920592,527154479836084419,10973897381450110,11009546915240449,25286619402452835,346530412260191329,346531598883159697,3759989446987584,7441711259581726,7516806789473377,144128804517370563,357200970483271794,75927591429266,346268192476156656,3795205264883762,678414594634357298,7364980529538441,7292252952317762,7476935869665985,7289856248988770,364307240984915280,7327791126019777,530259512269096032,7522286053768754,21867529385562867,7476910646732115,7290231280856355,7364980274734369,7294544139709250,346382087769875329,678108161394980547,375198900254254754,21717614962713696,10973897379652850,368022597180226846,7290634846970881,10973905538770753,375203286493572385,14616057060467904,7403347722839328,14967878757562371,129700226315796674,14730706656198343,364415295869950466,368137274894111281,29079484755148995,14579671309544739,51848369077045442,21793950324550944,678258083889736896,678145754155401905,71990625907687121,21795132190289188,527154479836084515,14429505389433118,14617614632887586,346456817286690961,7440912111555216,21868709681364675,350026608039119139,678258862484820720,350027529238638257,131201312456250051,360921031125986353,21491789424445635,18072703357037764,349875136253234878,7403718673635842,7366166728289474,15794471917762657,29605498584367202,7290235101565680,357091053995566177,14581236462372961,347633676836126306,18110679423123698,115481407246896,14540920720331710,7327008411559081,21491813984864064,18222625933609156,25325370032376002,25436505544280065,346530025170496754,18336900376042226,129700625719712353,378955762461149010,357390785340737378,353671519858016545,678107390953609968,368060149212228305,21793542553248960,18223017270921362,364302927832817950,368060540507970098,15794470543804515,350175307728296498,11051903831279904,354014718209134270,51848310560168451,357125479538688289,353483641763767586,375348822622032385,14502944484352657,265363130700528,18262546539291939,14655586329723171,7441311644642643,18035547290744835,18300110759041585,11047085317914721,25249418108052577,346382087769400513,7215469588348514,14503731316766209,375198520893613299,678259649063808096,21867904974109059,7215461396711233,15794470983481538,7214737150771297,14667462062375614,678182198507283553,22181774021904787,678270729978750145,678345809496754865,131201222765267337,51848327037911138,678182139995424577,403]
set_option maxHeartbeats 0 in
theorem item_e_1_8_chk : chkJobsTN 918428 655884 ones_lit_1_8 262544 RL_lit_1_8 false EJ_1_8 (decR (unp9 TR_item_e_1_8)) = true := by decide +kernel
theorem item_e_1_8 : EJ_1_8.all (sJ 918428 655884 ones_lit_1_8 262544 RL_lit_1_8) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_8_chk

set_option maxHeartbeats 0 in
theorem item_e_1_9 : EJ_1_9.all (sJ 22708896 18481696 ones_lit_1_9 4227200 RL_lit_1_9) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_10 : EJ_1_10.all (sJ 22042272 17846816 ones_lit_1_10 4195456 RL_lit_1_10) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_11 : EJ_1_11.all (sJ 11545611 9439243 ones_lit_1_11 2106368 RL_lit_1_11) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_12 : EJ_1_12.all (sJ 13644813 9441293 ones_lit_1_12 4203520 RL_lit_1_12) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_13 : EJ_1_13.all (sJ 7347424 1054752 ones_lit_1_13 6292672 RL_lit_1_13) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_14 : EJ_1_14.all (sJ 14070784 9572352 ones_lit_1_14 4498432 RL_lit_1_14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_15 : EJ_1_15.all (sJ 11906048 9504768 ones_lit_1_15 2401280 RL_lit_1_15) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_16 : EJ_1_16.all (sJ 7569632 1245216 ones_lit_1_16 6324416 RL_lit_1_16) = true := by decide +kernel

def TR_item_e_2_0 : List ℕ := [3618852179889984,353669958545580382,51247552237687345,678108178135042608,681790266143145048,681940563704875689,18196933284644563,144141878846523219,144128021802527250,7364251023123666,346418869443725040,361225483565709552,364339705262068469,681865415014274880,18186986077472465,678712042682035394,11058068047989509,131351453829389040,681715113663158834,681940563707529893,354849138013244165,681750782437745905,18222997012679337,386432668942423923,681789986405946001,14592366235976457,357125471894583025,368442514120785650,58160477629697856,346455296218506432,678295248576399600,144128034590866089,59513132334518994,59513466344030402,131351457991629362,50946965091832370,18191339830172400,378995291757814654,15036760877326993,347633680911206642,371742649457269296,3612508573132610,59513132674252897,357201753282644066,1143592909111442,346343775442248670,15796035934198320,364302536459212609,368098508169575998,357314062676433890,678715173668501329,364415653191813897,678640034951940289,681940563792466008,109710161789582035,530484763182636145,347635246510439998,346455255494122230,350041659660914496,349880256664459824,18222997012236530,349911959082154035,678144579889126082,349915057501945267,353633160607507390,151341938145621842,7822869336000303,357544270756237826,160582760770263985,679249014357401950,58461443783461545,144128026005871252,349966514905933647,354623704370952243,364339705223669616,72026636319572162,353633161029907976,180197500921542626,678143797047747286,349911927758077363,18222993407789570,50946965091832322,382488743848256062,14617622702172720,71994229076915810,364457587560671047,71994229075174323,357125480048743015,71988688788871924,357164568343996231,378730723573338674,58461476358260544,51848706059255906,3984245913733686,364308080817904417,58461460057902912,51848705974339682,350251243825973809,681751935388542048,71990645767382697,364490810176923464,350063785041302262,14579662989625201,678640028752180418,530410380679563945,160582884559028158,109710161790442034,18261759832487664,3684061810718741,353669958545580382,681901426033551168,14542474437900969,129700230223698914,15036764954181223,3984257748432866,678145523638083934,349914300148464297,368060952609268606,180209009528137536,144165594515231446,368060952269855247,678120456790154210,364341284849794771,18224559531182882,375290262297451394,681901421867442142,364640297730031027,144139530617805552,350064955229889039,71989080209773107,681865419086277224,3795202688073137,18072377926061758,14616045000202994,678296830399437557,679474449845435827,131351458036757203,350137364656787326,357350971028217406,14616087143233584,10832633804560897,14617611890183186,71988688788867266,113895436308295,354612749279793022,131351458161056502,347398853489925694,187878391571088,14579795055025726,11310075499977363,681750906017223216,681751168892653267,14514726489745829,383704721215497269,347398849454524656,144168722364414004,43172619057571026,3796768546043911,58160897405342402,375274493667215280,3648450456409968,8582140141733473,353598698877272258,18523971345143664,357502044470715262,3871912698427446,350291278522978174,3799938630362306,144167160115791457,382488348351744111,15570602936875010,109710365800813107,371554169812025278,349960994832770880,18222996842423230,58461443780368898,18111470340404880,3834359460076277,353669942240780638,681826305753962304,14545606327254739,357099631781396450,43133480912411280,18072460312957551,349875531919839746,349987846510983216,364791393324704638,385955329028355266,350066138852210739,350062215962872322,681865418921269056,681715154092512977,43173026616527537,14617647042582343,361228618161059956,43133497352607552,678636901797875911,50946969168710405,375274848058417726,18223450179310227,51848369077473842,71994294304971312,14619979173450248,354020980271307312,72028609477272818,51247156829349703,349885858277104659,58461443779479794,51247152663501937,3795988022254178]
set_option maxHeartbeats 0 in
theorem item_e_2_0_chk : chkJobsTN 31359904 26870304 ones_lit_2_0 4489600 RL_lit_2_0 false EJ_2_0 (decR (unp9 TR_item_e_2_0)) = true := by decide +kernel
theorem item_e_2_0 : EJ_2_0.all (sJ 31359904 26870304 ones_lit_2_0 4489600 RL_lit_2_0) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_0_chk

def TR_item_e_2_1 : List ℕ := [3614897617836864,353669958545580382,51247552237687345,678108178135042608,681790266143145048,681940563704875689,18192978727060718,108068445339748179,108058542853335565,7364251023123661,346418869443725040,361225483565709552,364339705262068469,681865415014274880,18186986077471980,678712042682035394,11054154259041029,94906251141143280,681715113663158834,681940563707529893,354469500485241605,681750782437745905,18222997012679337,386432668938000243,681789945212637841,14588452447027977,357125471894583025,368442514120785650,58160477625228096,346455296218506432,678295248576399600,108058555641674409,59513132334518989,59513466344030402,94906255303383602,50946965091832370,18191339830172400,378995291757768094,15036760877326993,347254043383204082,371742649457269296,3612508573132610,59513132674252897,357201753282644066,767869170057362,346343775442202590,15416398406195760,364302536459212609,368098508169575998,357314062676433890,678715173668501329,364415653191813897,678640034951940289,681940563792466008,73264959101335790,530484763182636145,347255608982437438,346455255494122230,350041659656444736,349880256664459824,18222997012236530,349911959082154035,678144579889126082,349915057501944782,353633160607507390,151341938145621842,7822869336000298,357544270756237826,160582760770263985,678869376829399390,58461443783461545,108058547056679572,349966514905933642,354244066842949683,364339705223669616,72026636319572162,353633161029907976,180197500921542626,678143797047747286,349911927758076878,18222993407789570,50946965091832322,382488743848256062,14617622702172720,71994229076915810,364457587560671047,71994229075174323,357125480048743015,71988688788871924,357164568343996231,378730723573338674,58461476358214464,51472982320201826,3984245909310006,364308080817904417,58461460053433152,51472982235285602,350251243821550129,681751935388542048,71990645767382697,364490810176923464,350063785041302262,14579662989579121,678640028752180418,530410380679563945,160582843365719998,73264959102196274,18261759832487664,3684061810718741,353669958545580382,681901426033551168,14542474437900969,93630751274507234,15036764954181223,3984257748432866,678145523638083934,349914299719367337,368060952609222046,180205054970554176,108096115566039766,368060952269855242,678116502232570850,364341284849794286,18224559106509602,375290262297451394,681901421867442142,364640297300933582,108066097111030512,350064955229889034,71989080209773107,681865419086277224,3795202258975692,18072377926015198,14616045000202994,678296830399437557,679094811888335822,94906255348510958,350137364656740766,357350930259536446,14616086714136624,10828720015612417,14617611461086226,71988688788867266,113895431838535,354237025540692382,94906255472810742,347023129750825534,187878391571088,14579753861671486,11310075499977363,681750906017223216,681751168892652782,14510812700796869,383325083687494709,347023125715470576,108099242990549044,43172619057571021,3796768546043911,58160897405342402,375274493667215280,3648450456409968,8202502613730913,353598698877272258,18523971340719984,357502003277360542,3871912269330486,350291237754296734,3799938630362306,108097681166599777,382488348351744106,15190964979775490,73265163112567347,371554169812025278,349957040275187520,18222996842423230,58461443780368898,18111470340404880,3834359460076277,353669942240780638,681826305749538624,14545605898157294,357095717992447970,43133480912411280,18072419119649386,349875531919839746,349987846081886256,364791393324658078,385951374470771906,350066138423113779,350062215962872322,681865418921269056,681715154092512492,43173026616527532,14617647042582343,361228618161059956,43133497352607552,678636901797875911,50946969168710405,375274848058417726,18223450179310227,51472644913746482,71994253536336432,14619979173450248,354017066482358832,72028609477272818,51247156829349703,349881944488156179,58461443779479794,51247152663501937,3795988022254178]
set_option maxHeartbeats 0 in
theorem item_e_2_1_chk : chkJobsTN 30439328 26235424 ones_lit_2_1 4203904 RL_lit_2_1 false EJ_2_1 (decR (unp9 TR_item_e_2_1)) = true := by decide +kernel
theorem item_e_2_1 : EJ_2_1.all (sJ 30439328 26235424 ones_lit_2_1 4203904 RL_lit_2_1) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_1_chk

def tc_e_2_2_0 : List ℕ := [3614873156628288,11084682999749758,378843065921355312,32575643674228369,86424385244147520,349912729099874118,173023525564890772,3644915810853990,357201391416405118,86416855528660848,375426324229110154,681751124746947121,353941139017442891,353786266915361425,678109385216217744,346382480007347147,346380922640185392,378843065923627582,10858483325217022,3720484848849552,29162521891383550,349880403431997028,8200158419833344,349987870535104560,349911934368177984,368669509549517950,86416863635732400,681753476745178954,45085678669173335,357427167799527985,357170911640148094,679092462795276385,43133509620754667,112725406831210,29166533525055742,172989667085308420,73039133434291304,73039520864162452,59513078828344464,94681220378015280,346350067959264769,29611715337151924,73715436260241216,172991208097248913,45085674635633773,681714350867658244,681827067989370647,678146940648318932,678575843471113163,350213279806034519,7683538531673232,354248762829235345,678414708489282097,681826293641024279,678726136226572055,371629141337752343,10936313036365632,350180982389338944,73039129487931028,357125422825327252,354241718826158593,86416888181428660,357098115169161610,349880403396353856,346352416229095056,357170984990143296,151379485937759040,368022585394575466,45085292192544820,357204093744232081,59513142017069905,29851234804196740,58160502589671984,349915044714029713,29623452289169041,346342958126723904,32538525826392577,526922896947771313,73039211911343230,371629145329331326,94681244925043633,72588264989013505,349987845623704126,357162994507576128,357170985024242833,368212790771638080,29616411627823678,32576063892001152,353518869729268224,29851235100168624,357427179372331057,357200962676895625,349911625197018238,3720068753615998,86421352052386942,354476549507835274,357200641273886256,86454435977441137,346342542578454538,375582832587634320,44183941950266494,349912704676198321,350177659948934089,346304973939430035,11047064806209313,375423551961938064,681796222204912228,354241722085983467,73039133564785492,681829396046568574,346727247304910615,10821630647259700,375423551956629648,530258925285942148,72588269150890558,3608158852113865,353556928223669374,346727247304467604,28894333748134036,530525454273958321,3720068969455870,682052168817470590,349952617169741399,353594476900721713,86416888096470529,353562496040742730,86416855483765345,354241722044431974,29194134577330228,44183941746831216,346308129771102820,349912368205789105,353594006662737022,3946281936680785,346342933700296801,29311131971331216,3685306993694209,357203322960003457,346348600306988692,3720060561323568,375426324092446084,86474417017098676,86416888180962826,354467152910338570,378812599009989168,357201737017676160,10825588985315424,349912700811309022,375883405721505840,357126013358346244,59513674433057424,10896775311029904,353941139102488702,678445171025564308,357200986878306251,28856757423449137,28893192568759440,678867028512952753,86424385235669963,349950272937615178,371595572146524723,678147308042439169,86454065353909835,32540856773497450,678867028555424689,678566450037898187,349911917841983051,7674141105635472,44183554444799856,86416855739454385,112729735844454,73039137638118961,349953884776619134,86456417325064752,346572371132208970,86424385235673700,379068499912610406,678566450377635892,86454452316202571,7327799662404198,367994103556133424,86456781956560945,8200155157346310,86454423821541985,29616407466435078,11047068936253300,7293834804377089,353941139495176755,73039129700267572,379033271947193470,353941139834910772,86421254209449840,349911530497926246,681939789161508672,10825637952394187,44183550574439568,32500968740740222,29616408283428916,86416888439329156,45085711335468874,678867028551857713,375464263860468299,349989406701411454,44183596137045118,152391987164984929,349878740073887569,73039133733797377,3948263249505406,32500936125869182,86416497017524612,375431085321006918,86421254246945668,349950272935735110,371595572146524720,7296965835535873,346379748169075588,375431085316063059,86421254250074548,44183966157034086,10821676382411902,44183550574439568,353941143052770430,678566449560642196,11161763368953419,678566449519045729,371628750351219275,86416855566939649,86456388914855541,460245793098246,349986712868740222,368212428262817619,678712042986780676,357091392588005963,678712046586352273,11084682999694085,44183941783916979,375461551974833278,44183596136993716,682016895636977668,349911918233893451,86421254269091376,86424385244147530,349987058385961069,86416855738596865,368021414932664949,86416542027603070,346270165932888597,678712046802255408,338184840002309,73039179296821636,86416863889641984,32576426396725062,347027828423091121,349912407954827518,28896686956988976,86416863635727412,86421254250074506,349911913733369674,357098115132075891,29156244705760080,681976554343796788,357200571246576203,357200625985869748,94680829042463281,349990194012862608,354241718349336624,349953884841632356,371595572146533936,346342225215223728,44183653213091329,349990197951782014,32541206706049584,357426042902047870,357125809428002452,347027822696584036,678867032969344564,3720060473721803,357095766895796884,86416888438886788,349912729099874118,375162897175985812,346379723273065296,152392155290477665,29159301421315728,44183596137472948,10858811557787233,353941145220792144,375461907433372081,349987845739493428,10912524022333536,349953884777894788,29194567222777680,29196902289992830,375426324229109812,152391995276235313,86457196388192400,86416879942292070,349875148572241734,367949792385262227,346379723273074608,7289835653440609,44183596137045118,346383274518913636,86473997057244673,44183949810660966,86416855568267089,58161068590265958,346727247304914433,43133480829260211,353784607805330024,29194917158232676,29315828952447364,86474812515739057,357391555739187082,357396345841466928,346342192600315536,94680866156262913,349915052949305470,346570708274828112,86421254208021936,349912729393067530,375161331702878666,34381889889292900,349987066582187572,357089015735009376,11046702263058576,86474021260949041,681753464686103430,3720843361576523,153068285902468609,32575280834700435,353941139358070273,353819860482866740,349952647384774660,73039179296347057,678867029368879153,678144168125016299,357166713452673989,75228066943537,73715829667296913,32500211463295633,86455207177800484,353784636682666378,349987066580828593,172986340835381856,357200954174924173,73039179296346772,94680899280858238,10859594314692097,152391987167215440]
def tc_e_2_2_1 : List ℕ := [681939760650352177,152391983899392587,349873978807374384,43139396103381840,28859105918103368,760824784341892,44183550404547120,353820231477044350,86424385235674036,350137356045594442,353822209053125758,357125809426754686,349986671210451889,73039129450426176,378805073586777214,86416468264899409,10933952279205709,43133513407911792,10861612827959914,86424336355779145,32801110583979850,86421254204487268,86416888141615496,29159688644702022,678867028512952708,375461549614283531,678716739703393104,357125805477209867,3613258728502080,44183966496772900,349987066580903038,349911522641056132,678112515066746739,682014905399044037,72588660742923851,58611341896201732,371819379934256254,29197289898159936,357098115132075892,73039524831064896,58160872944640560,678867029368883760,3608122159016171,7289930311456894,349931096139479088,353519281457639280,378808204626745200,43143358770003892,357426857765486698,72588342914781748,346342151668414513,75940122419859,72588367885686910,349986671126047294,349931478590535216,678862333076944897,357089019853466612,678862336082858644,58160642300117957,350139333997541424,368212428262817712,678712043321210884,346270548903249908,349987066581302832,43133150981136958,7292180577171466,43143358769543091,32463705534271882,86424336355751812,379070848143517066,308504252952384,58611762113993854,349911522300470398,73039728953212467,44183596137081982,349912313255320702,44183550316525104,86417251753904641,678144196918338150,10822054641067595,86417255014617696,353941138980384586,681942109136933424,29315829117008843,678867028555392432,378808208737625675,73039196623689652,349912696406224752,357163410678443134,678867032717194804,86454427855022315,86474005294146154,346342570858575370,73715444322785089,28893551032821120,28859139044260276,86474004953716324,357391555739187082,357396345841466928,346342192600315536,94680866156262913,349915052949305470,346570708274828112,86421254208021936,346380110873261578,683630525885502001,353941139318723339,86416884319970736,7251888169193864,353782648632195216,530258979174764932,346342538161373328,3685619172557188,86416855441777203,349875148745649994,681714338855638848,3946281936704453,10821634640110131,7290218752091280,151351795628715841,11162554240656789,347023131872772240,353781864200982625,371854604340025156,346608680695813008,34342360671836017,357200595410494608,72588264990326928,7819740254320276,349878691150189392,58160473409793412,32540839490658867,29159721595736497,353789397955030852,44184154036068964,44183550401892913,760828472382289,679092462879782401,378845769018489419,32540810953019953,346727244045072817,530334453174428308,349884219376725118,378769877778345840,678107378508899377,346567980854036468,43136640395781553,353781868192031334,32779743478719364,678867028555396659,3723191758799819,350137785122188414,681751124746947220,678144172205851211,681753468628538315,44183966157039179,3945931958113104,678110998510232115,357126621582441035,86454427823714161,86455210612815370,378812599010016781,59513478743605300,3945964573020721,86422917564427390,349987055422523914,353521629731008368,94681220719072177,354241722085986865,3644532628185748,43133489193638014,7970027627930218,8200155412150273,346380110533071408,44183941695498814,43171835958277633,32576459098281802,29164087412305728,86421254250521476,86416863595499914,86457196862355846,349912696654835526,73039211911254675,3645706647711556,73039211911306366,349911625197441412,3719677290140307,7327407943343230,682016944717311120,678867029368880075,678144176279628011,10859198947846085,10858498104218256,73715539102733136,73039133731567537,357166167316259716,354467153069591184,375431085316062768,32465712025719172,73039529234313024,86422819765658116,349989406701801992,349959364090048369,73039179296816688,681751899765061681,346308101193204683,678867028552728721,86454452317078763,460249693065226,371516053136537476,353594006663099905,357426784393869361,371607411358116961,349987457963336254,678867032586775678,357166545832830923,375426690971774784,346877533370829316,86456772523505713,43171061315719686,73039211911724552,3869966743853182,151379889794013310,153293724140954218,151351795617118129,3720460006347370,353481689073642046,10859248756703376,86455239962577552,29196474691663882,349880378936831808,681826264845525508,353819861299870469,353822209573238836,86424385300259664,678867032717194762,86454452317078763,86454852149219338,378843424344686602,73039728783325104,357095766893585329,73039211911254916,86421254250079153,346607893050315366,357396345841439281,153068298006532659,94680829002682513,678867028554502705,371553605603408459,357427203880955760,368669509589721744,10897162654644144,353936443542976656,353819860482866740,3945964572615556]
def TR_item_e_2_2 : List ℕ := [tc_e_2_2_0,tc_e_2_2_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_2_chk : chkJobsTN 15744480 9443360 ones_lit_2_2 6301120 RL_lit_2_2 false EJ_2_2 (decR (unp9 TR_item_e_2_2)) = true := by decide +kernel
theorem item_e_2_2 : EJ_2_2.all (sJ 15744480 9443360 ones_lit_2_2 6301120 RL_lit_2_2) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_2_chk

def tc_e_2_3_0 : List ℕ := [3618827718681408,11084683424423518,378843065921355312,32575643674228369,122497818755392320,349912729099920198,173023525564890772,3644915810853990,357201391841124958,122486334477852528,375426324233533839,681751124746947121,353945052806391376,353786307683996305,678109385640891024,346382480436444592,346380923064858672,378843065923673662,10858483325217022,3720484848849552,29162562660018430,349880403431997028,8579795947835904,349987870959777840,349911934368177984,369049147077567070,122486342584924080,681753476749648719,45085678669173335,357427167799527985,357174866197778014,679472100323278945,43133509620755152,112725406831215,29170447314004222,172989667085308420,109484336122537064,109484723552408212,59513078828344464,131126423066261040,346354022516848129,29987439076206004,109784915213902656,172995121886197393,45085674635633778,681714350867658244,681827067989370647,678146940648319412,678575843900210608,350213279806034519,7683538531673232,354624486568289425,678418663046865457,681826293641024279,678726136226572055,371629141337752343,10936313036365632,350180982393762624,109484332176176788,357125422825327252,354621356783258113,122486367130620340,357102069726744975,349880403396353856,346356370786678416,357174898783515456,151379485942182720,368022585394575471,45085292617218100,357204093744232081,59513142017069905,30226958543250820,58160502589671984,349915044714029713,29999176028223121,346342958131147584,32538525826392577,526926851505354673,109484455792943710,371629145329377886,131126447613289393,108657743938205185,349987845623750206,357162994511999808,357174898813191313,368212790776061760,29996049155826238,32576063892001152,353518869729268224,30226958839222704,357427179372331057,357200962681365385,349911666390326878,3720068753662558,122490831001625182,354852273246889359,357200682467194416,122523914931102577,346342542578454543,375586746376582800,44559665689321054,349912704676198321,350177659948934089,346304973939430035,11047064806209313,375423551966361744,681800176762495588,354621359613986512,109484336253031252,681829396046569054,346731161093859095,10821630647259700,375423551956629648,530258925285942148,108657748100128318,3608158852113865,353556969417024094,346731161093416084,28894333748134036,530525454273958321,3720068969455870,682052210010825310,349952617169741399,353594517669356593,122486367045662209,353562496045212495,122486334432957025,354621359572434534,29194134581753908,44559665490355056,346308129771102820,349912368205789105,353594006662783582,3946281936680785,346342933700296801,29311131971331216,3685347762329089,357203322960003457,346348600306988692,3720060561323568,375426324092446084,122543895966290356,122486367130154511,354846790438341135,378816553567572528,357201737017676160,10825588985315424,349912700811355102,376263043249508400,357126013358346244,59513674433057424,10896775311029904,353945052891483742,678445171025564308,357200986878306736,28856757423449137,28893192568759440,679246666040955313,122497818742445488,349950272937615183,371595612915159603,678147308471536129,122523544303101520,32540857198170735,679246666083427249,678570363831270832,349911917841983056,7678054894583952,44559278188323696,122486334688646065,112729735844454,109484340326364721,349953925545254494,122525896274256432,346572411900843855,122497818742448740,379068499912610406,678570364595681332,122523931265394256,7327799662404198,367998058113716784,122526260910176305,8579793114445830,122523902770733665,29996044994437638,11047068940723060,7293875573011969,353945053288548915,109484332388513332,379033271947240030,353945054052956212,122490773927322480,349911530497926246,681939789161554752,10825678721029552,44559274313493648,32501009934048862,29996046240528436,122486367388520836,45085711339938639,679246666079860273,375464264289565264,349989406701411934,44559320300772958,152767710904039009,349878780842522449,109484336422043137,3948263249551966,32500936550589022,122485975966716292,375435039878636358,122490773964772228,349950272935781190,371595612915159600,7300920393119233,346379748173499268,375435039873646419,122490773967901108,44559689896088166,10821676807085662,44559274313493648,353945056841719390,678570363349590676,11161763368953424,678570363307994209,371628750355642960,122486334516131329,122525867864047221,464159586470406,349986713293413982,368212428262817619,678712042991204356,357091392588005968,678712046586352273,11084683424367365,44559665522971059,375461551974833758,44559320300721076,682016896066074628,349911918238317136,122490773986917936,122497818755392335,349987058385961074,122486334687788545,368021414932664949,122486061745430110,346270165932888597,678712046802255408,338185269099269,109484382409740676,122486342838833664,32576426396771142,347407465951093681,349912449148135678,28896687386085936,122486342584919092,122490773967901071,349911913737839439,357102069694129011,29156285899068240,681976554343796788,357200571246576208,357200625985869748,131126031730709041,349990194017286288,354621355877339184,349953925610267236,371595612915168816,346342266408531888,44559418145453569,349990197951782494,32541206706049584,357426043326767710,357125809428002452,347407460229010276,679246670497347124,3720060473722288,357099721453380244,122486367388078468,349912729099920198,375162897175985812,346379723273065296,152767879454205025,29159301421315728,44559320301200308,10858811557787233,353945059009740624,375461907862469041,349987845743917108,10912564790968416,349953925546529668,29194567647450960,29196902290039390,375426324233533492,152767719015289393,122526675337384080,122486358891483750,349875148572287814,367949792385262227,346379723273074608,7289835653440609,44559320300772958,346383274518913636,122543476006436353,44559673549715046,122486334517458769,58161068590265958,346731161093862913,43133480829260211,353784607805330024,29194917158232676,29319742745819524,122544291464930737,357391555739187087,357400300399050288,346342193024988816,131126068844508673,349915052949305950,346570708274828112,122490773925848496,349912729393067535,375161331702878666,34381889889292900,349987066582187572,357089015735009376,11046702263058576,122543500210140721,681753464690527110,3720843361576528,153068285902468609,32575280834700435,353945053147018753,353819860482866740,349952647384774660,109484382409266097,679246667325978673,678144168125016784,357166713877347749,75268835578417,109785308616488593,32500252231930513,122524686126992164,353784636682666383,349987066580828593,172986340835381856,357200954174924178,109484382409265812,131126143162458718,10859594314692097,152767710906269520]
def tc_e_2_3_1 : List ℕ := [681939760650352177,152767708063119952,349873978807374384,43139396103381840,28859105922573128,1140462316768132,44559274143601200,353820231477044830,122497818742449076,350137356050064207,353822209053172318,357125809426801246,349986671210451889,109484332143141696,378805073586823774,122485947214091089,10933952283629394,43133513412335472,10861612827959919,122497729093919305,32801110588449615,122490773922313828,122486367090807176,29159688644748102,679246666040955268,375461549614283536,678720653496765264,357125805477209872,3613258728502080,44559690235826980,349987066580903518,349911522641056132,678112515066746739,682014905399044517,108658139692115536,58987065635255812,371819379934256734,29197289902629696,357102069694129012,109484727519310656,58160872944640560,679246667325983280,3608122159016656,7289971504811614,349931096568576048,353519281462109040,378808204631168880,43147313327587252,357426898534121583,108657862632608308,346342152093087793,75940122419859,108657888028233310,349986671126093374,349931478590535216,679238057245095937,357089019853466612,679238059821912724,58160642300118437,350139333997541424,368212428262817712,678712043745884164,346270548903249908,349987066581302832,43133150981136958,7292181001844751,43147313327126451,32463705534271887,122497729093891972,379070848143517071,312458815005504,58987485853048414,349911522300470878,109484931641458227,44559320300855902,349912313255321182,44559274055579184,122486731132193281,678144196918338150,10822054641067600,122486733963809376,353945052769379151,681942109136933424,29319742905957808,679246666083394992,378808208737625680,109484399311935412,349912696410694512,357163410678489694,679246670245197364,122523906804214480,122543484243337839,346342570858575375,109784923271976769,28893551032821120,28859139473357236,122543483902908004,357391555739187087,357400300399050288,346342193024988816,131126068844508673,349915052949305950,346570708274828112,122490773925848496,346380110873261583,683630525885502001,353945053107671824,122486363269162416,7251888169193864,353782648632195216,530258979599438212,346342538161373328,3685619172557188,122486334390968883,349875148750119759,681714338860062528,3946281936704933,10821634640110131,7290218752091280,151355750190768961,11162554240656789,347398855611826320,353781864200982625,371854604344448836,346608681120486288,34342360676259697,357200595410494608,108657743939518608,7819740254320276,349878691150189392,58160473409793412,32540839490658867,29159721595736497,353793352517083972,44559877775123044,44559274140946993,1140466000384849,679472100407784961,378845769022913104,32540810953019953,346731158263118257,530334453174428308,349888173934355038,378769877782815600,678107378508899377,346567980854036468,43136640395781553,353781868192031334,32779743478719364,679246666083399219,3723191758800304,350137785546908254,681751124746947220,678144172205851216,681753468628538800,44559689896093264,3945932382786384,678111039278866995,357126622011538000,122523906777375601,122524689562007055,378816553567600146,59513478743605300,3946005766328881,122492396513665630,349987055851620879,353521629735478128,131126423407317937,354621359613989425,3644532628185748,43133489193684574,8345751366984303,8579793369249793,346380110533071408,44559665434598974,43171835958277633,32576459102705487,29168041974358848,122490773968348036,122486342544691599,122526676240644486,349912696654881606,109484455792808595,3645706652181316,109484455792860766,349911666390749572,3719677290140307,7327407943343710,682016985910619280,679246667325980080,678144176279628496,10859198947846565,10858538872853136,109785059245232976,109484336419813297,357166167740932996,354846791026690704,375435039873646128,32465712450392452,109484731922604864,122492339483484676,349989406701801992,349963318652101489,109484382409735728,681751900194158641,346308101193205168,679246666080731281,122523931266270928,464163482013711,371516053136537476,353594006663099905,357426784398293041,371607411358116961,349987457963336254,679246670114824798,357166545832831408,375426690971820864,346881447164201476,122526251472697393,43171061315719686,109484455793278472,3869966743899742,151379889794059870,153293724140954223,151355750174701489,3720460006347375,353481689073688126,10859249181376656,122524719336442512,29196474691663887,349880378941301568,681826264845525508,353819861728967429,353822210002335796,122497818807034704,679246670245197327,122523931266270928,122524331098411023,378843424344686607,109484931471570864,357099721451168689,109484455792808836,122490773967905713,346607893050315366,357400300399022641,153068298006532659,131126031690928273,679246666082505265,371553605607832144,357427203881001840,369049147117724304,10897162654644144,353936443972073616,353819860482866740,3946005765923716]
def TR_item_e_2_3 : List ℕ := [tc_e_2_3_0,tc_e_2_3_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_3_chk : chkJobsTN 16220640 9633824 ones_lit_2_3 6586816 RL_lit_2_3 false EJ_2_3 (decR (unp9 TR_item_e_2_3)) = true := by decide +kernel
theorem item_e_2_3 : EJ_2_3.all (sJ 16220640 9633824 ones_lit_2_3 6586816 RL_lit_2_3) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_3_chk

def TR_item_e_2_4 : List ℕ := [346342925632850112,14277675349440144,357125422313299782,151381862751854449,678222472614999850,10825556369533943,681976575451777873,418481121496191941,7409634327724129,422276305821302014,681826264761005712,43432103093651447,357353673523218625,14620778195434321,393249098727184898,14277895267797602,349875527818862406,355077707405383152,379526780052361776,173021585063233777,678182136185806677,7368897970235639,418413954492486490,346455255534801840,153293733099311760,378842723383426608,153293724140060212,372267880231385137,422014897339154256,378842690509273018,357208789913210688,346719416118594146,28710006348510864,422014872967303688,357179619796770682,14880209786026035,679086200692261058,357125805478721089,350062985933148826,350144788331317056,349987091300007408,422051699313690432,346462736450130580,3874296672336432,353669151158378878,357319570348325425,14315469915944794,452417741536710,350104092786247930,371517247783162417,18075133549393972,14470464241193520,172983609205480563,350040868741269333,18074350791604273,371553601268256624,350213308552913278,371607411358103088,349951059986158226,357394715100923762,353669933998031761,353933311439983106,371553613413912432,18223433192379216,14578485076284530,364414845973266675,14283796591485310,86456001523885269,364384807432966669,347253256551219027,18525146243517264,678106996016265312,86417259907627779,73039549316387533,681901409679570672,86456800844367083,346418873863838314,360887748555552770,679092462794954878,422050883937455339,349912366507086384,18223861988971440,678710481199958210,94680824965190403,3795675077426736,361681048093372225,364309662685202256,349915044883438708,678867032802138678,347253257534553035,389710935673459537,678146561330231857,58010184000857665,349911538608789694,43432103688252098,43432571679128112,371517610499725872,86424385242304368,73039133649729130,14470456000762562,86416867881147507,349955385069440842,357200607809650224,86416871788583858,357358680252661354,14287775653974626,28705713623603814,86454436052989832,190226620684906,43733089602275425,7380794262804288,357323647255967378,367985399715984244,353936442473833297,7365763161695424,371856198382990994,682052502787504273,10900733732251205,371631102352017457,7669444600945777,15407788539820033,378844215220426561,357127383308499934,386207622502599408,18450795727844212,360846664974591170,375578130312645314,378844702396720224,14883340349272030,7669444601378593,682054854580445758,350137388948375540,349986728666534833,353669942030948210,678144608467015870,350026204556575297,3686837942426163,18524379019991614,378961257724415858,43732727140981395,678146190629806654,58010228884832833,28705705471203987,375728423541885133,681901417663912510,357202956083024453,18150991543079861,372267129745709617,349951067924023153,43137830549753713,678561753016530534,350026208676366917,7368930585156145,371781399960723838,360849824287234705,678561753014779632,3947859340905219,678145362605812514,346872836648909381,349878691152852819,346871271133329457,349987091130058992,371628743479474226,371517594153338688,682465004083795824,371703902945329729,18149870437471153,683630175397335600,18036700488844035,393384324512586290,346459957646505986,404016164719372802,350034427335430800,14282214810868849,357132120624170502,681865406900753524,28705689164206657,14315877727925768,678144955007452998,357125822340250177,43432518934707266,360883826009487409,353933316367962961,422051699313690432,422278678649922099,73039133612224320,349913500219722434,86456772190089074,422351920383644554,371630311441901617,4756]
set_option maxHeartbeats 0 in
theorem item_e_2_4_chk : chkJobsTN 11545963 9439275 ones_lit_2_4 2106688 RL_lit_2_4 false EJ_2_4 (decR (unp9 TR_item_e_2_4)) = true := by decide +kernel
theorem item_e_2_4 : EJ_2_4.all (sJ 11545963 9439275 ones_lit_2_4 2106688 RL_lit_2_4) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_4_chk

def TR_item_e_2_5 : List ℕ := [346342925632850112,21491579293005456,357125422314184519,151381862751854449,678222472614999850,10826347281050711,681976575451777873,418481121496191941,7409642566385761,422276305821311230,681826264761005712,50721143631300695,357353673523218625,14620778195434321,393249881484974594,21491791142570594,349875527819747143,355152852153193968,379526780052361776,173021585063233777,678182136186691414,7369688881752311,418413954492486490,346455255534801840,160507628889150096,378842723383426608,160507619929898548,372267880317204529,422014897339154256,378842690509273018,357208789913210688,346795343710014050,28710797260027536,422014872967303688,357180402555445114,14956137377445939,679086200692261058,357125805478730402,350062985933148826,350144788332211008,349987091300007408,422051699314584384,346462744688792212,3874296672336432,353669151158378878,357319570348325425,21529365705783130,528345247137223,350104883697764602,371517256021824049,18075133635213364,14470464241193520,172983609205480563,350041651499952982,18074350877423665,371553601268256624,350213308552913278,371608194115892784,349951059986158226,357394715101817714,353669933998031761,354009238945583618,371553613413912432,18223441431040848,14578485076284530,364414845973266675,21497692381323646,93669897313723606,364384815586693645,347254039309008723,18525146244402000,678106996017150048,93631155698350851,73114694064198349,681901409679570672,93670696634205420,346418873863838314,360887748556437506,679093245552744670,422050883937455340,349912366507086384,18223861988971440,678710481199958210,94755969713001219,3795675162361392,361681830851171137,364309670838929232,349915044883438708,678867815559928374,347254040293227468,389710943827186513,678146561330231857,58010184000857762,349911538608799006,50721144225901250,50721612216777264,371517610499725872,93638289185869680,73114278397539946,14470456000762562,93630763670985843,349955385069440842,357200616048311856,93630767578422194,357358680252661354,21501679597539938,28705713623603815,93668331842828168,190226620684906,50946985392113761,7381577021478720,357323647255967378,367985399715984244,354011587221644113,7365763161695424,371856198382990994,682052502787504273,10901516490040997,371631102352017457,7744589348756593,15407788624754689,378844215220426561,357127383308509150,386207622502599408,18450795728728948,360846664974591170,375653275145390786,378844702396720224,14958485097082846,7744589349189409,682054854580445758,350137388948375636,349986728666534833,353669942030948210,678144616705686814,350026204556575394,3687620700215859,18524379020000830,378961257724415858,50946631084546707,678146190629806654,58010237123494562,28705705471203987,375728423541885133,681901417663921726,357202964321686181,18150991543079861,372267137984371249,349951067924917105,43138613307543409,678636897764341351,350026208676367013,7369713342945841,371781399960723838,360850607045024401,678636897762590448,3947859340905219,678145362605812514,346872836733844133,349879473910642515,346871271218264113,349987091130058992,371628743564408882,371517594154232640,682465004083795824,371703902945329826,18149870437471153,683630183551062576,18036700488844035,393384324512586290,346459957732325378,404016164719382018,350034435489157776,21496901512223857,357132128777897479,681865406900753620,28705689164206754,21529773517764104,678144955008346951,357125822340250274,50721559472356418,360883826095306801,354009243873563473,422051699314584384,422278678649922099,73114278360044352,349913500219722434,93670667979936626,422351920468579210,371630311441901617,4756]
set_option maxHeartbeats 0 in
theorem item_e_2_5_chk : chkJobsTN 13645229 9441325 ones_lit_2_5 4203904 RL_lit_2_5 false EJ_2_5 (decR (unp9 TR_item_e_2_5)) = true := by decide +kernel
theorem item_e_2_5 : EJ_2_5.all (sJ 13645229 9441325 ones_lit_2_5 4203904 RL_lit_2_5) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_5_chk

def tc_e_2_6_0 : List ℕ := [683632474343792521,346267789354580948,375124146714579457,346305353744627714,172983225858250560,3722412829925192,172999842958729873,172983226288158741,526690320292085877,172983600882316802,44183546717386773,3907926462141024,683668493329420848,72588261389875787,357089411274569278,678566449560605184,3720056397318731,79939034436240,678106996010956848,3682484023413323,3682265652854978,346306918731172080,86421254204054112,378843033050726406,86474025297142368,45085287333150726,683632490760737280,75977445410807,151341572031473808,86416851362227306,190214304712902,353521601268997246,346268180670681984,112729352320560,460245793100689,683708022682744657,44183546728004564,353519668835703934,10822017822341041,153294315367970304,460245278306112,7329748104963121,678107781990987264,346267789343963723,86473613786494465,44183546717386758,115069556906592,3832432078837392,44183547065095153,619927905342240,112717207987249,367913479503790128,75977445413472,86416875823841328,8810705378783046,530486695571240448,86416509922303102,349874345468068038,14888037372770352,683631691697710082,14888036854352459,86474021303402498,3606956568852486,375160936374983806,152254545596928,7365383884228849,152246391865538,86421254204049649,7346202368901318,349987060551366144,678566449519474225,7366154495478347,353521597277030594,14541291631291393,460245793093634,346269158820214609,72588864417127008,14618784693588480,377305734182473,152454564956400,190210314553587,683632877934919729,3606997834728011,72588261020092657,36145797834664510,1594467511741441,678107069047701648,3832781672762309,346268563555221648,72588265031909377,151471787816448,349874027852360254,357163390252449889,7683540572307604,10821243262505760,44184153650282497,7974720099095136,173042315870704512,3607339316281461,375124562428158865,346268376746735618,166922928792769,188648704254526,12887328326870068,3719673319901377,357126213271044145,534016154394446064,187866031381630,3606965062318132,353894976989881393,3608122074518016,367947040933663825,376556436656640,530447953076905009,10896387969627696,173041524917157889,10820856000752661,683705686555901953,151076415229943,77101685637363,353521242675293424,152270852848226,188644799397937,7365359423702260,76318885393920,678712042468400254,357163007027282693,371741458926403732,346268579838981003,14618001809954304,14888043180200544,14888036897685698,3682109162525280,353519249004085299,150305974299649,155083783136304,353519252910646515,7346581390711296,11048442785865216,683668497619058928,18148239874308683,3683274979622688,367947042207683472,75977445413760,358968075747660339,3682492220478240,357351631492331568,173041148022290016,3832773518610453,367909512885052561,10896160678967808,72588260999729760,375160940365100544,544724668301972064,14618001894690818,367946261817910274,346268172050486880,367909883882067456,3682109470397378,3606956176048275,346305357205807678,460251770393376,678144563453813809,353520818511170123,353482858752726528,73039728740852738,86424385300254721,346304582516745322,346305353564148577,7974720096436418,353482509157470720,86474029757502050,44183546376007498,349911522344199169,79939034431490,14578872846759984,530221361277197184,187866031381630,353633344062750868,14586006328059024,18110308432085186,73039724750721026,3832394368951394,375160940619909360,349911518309402208,86474392383799297,14616827594846026,15188622090527616,14888036895036000,349873986666147648,367947042207683472,346274923165461505,10820893624570752,86474021517951074,3682175197446342,678867034755170544,379030128470361035,15188622045401140,375124163073453888,115065522487393,75944333260848,530447973395742864,375124229141982334,375124167056443636,36149417918613698,86473992722895360,112717251772614,151081267083315,526805018642958580,18335742461504638,346267789039637088,44183550528861696,10820852358690818,86474021517951074,375124166971499718,86473992725992032,189044165357382,683592969434227539,14582875296909899,346268172050279426,683593386290385409,371741084247767627,18260190237819074,349911522344199170,11046294755857250,115852314696480,353482509157466352,534019709759150737,346267797837428737,3833580737148001,10821015931143312,3606956220754946,158214748391571,3720847307941104,173042340289897396,18110283798380648,207822235631713,151154808127729,79939036237873,12701427430441008,94680816812766720,375160940619909314,346304570498486880,3907926464790722,346304965742355985,73039179297042625,3946281552732672,3608122033466494,353519253315417648,3607030449640320,379070811576483889,353482858963501321,10820858040502370,152392155290468450,18147456682587648,14888036899054464,10821239182983649,44184162103962626,73039129569759840,530522343581516257,75943900210178,7674147477946512,18035130855711746,526805389720705920,346283533500687553,375160936419164353,367910642218697186,353482467584606473,12701044416282818,7326612998272512,14888036853462528,357201341651791680,14540508832818048,86475558241156896,353481696929571846,11046677466230592,353483058516604704,14509247208671330,152246432567904,3682508525273331,152254546265328,14579658906421489,379070815568421890,151496249656490,7627191989068849,353688347066503968,14541295620990433,375163288638469632,378790192737686112,18392859359580677,3607339316281585,18109904691684244,346380310383427753,3606960125523505,346270932171802516,18109906775216640,10820858082071136,11046300478345728,3606970445959776,14578872158020657,3832773563257440,353519252995597200,151399087446786242,678561759217189365,58160535027647045,10859590239174240,188644802549568,3606964903065602,153068885120434228,678712042468539358,357088245248951045,605844467122416,346271865517827120,346268979269687904,14540508786779138,3907547355856897,346268579907108094,18260190237823490,43133102065767266,11046298312958984,207822235631810,18034756208568286,349873990657523713,353520814864257937,43133134674290785,678106999318588422,678107378426610437,346271303123436101,10896379818596160,455548731512640,151899857169456,153068458785855024,18034755998404610,43133101722980354,349986663360681800,679693620735756457,151084611405803,7290614208748468,14540508829679809,18148239525763968,375163284665299849,43133105967906818,678144559547262056,43139396058237509,357163002867695624,3606964887147411,3606964351912177,58160469524889648,346268962962662402,7365359423033952]
def tc_e_2_6_1 : List ℕ := [3946281552723552,678106999233193104,151088645818955,346268584151894257,7215469586546785,3682104958273634,43133105713102900,367910646380495046,18072312020158516,3606964287759362,43732678200477936,605838906537986,190601526265392,16022252891192977,349986663357995520,36223698711569184,43733293656487010,18335709888090624,3607347432959882,86416851362311294,346305357121250310,43133105967489889,683779636866336870,526803041362426868,683668897152123362,346268954850067019,346268579914100544,18035130898616832,3606964415599392,346304615132113968,349873962581758608,18109900620158859,190993113911808,14888043139977264,3682175197451040,375160153661374704,526691117318013410,10820852051724432,19951713473679362,14616436422007584,44184149744638464,367910654406876286,349874345468072787,86416476974659632,378955358793105606,155083717232832,359004032881164528,353482076037616416,86416525720097280,18297750424043526,75544326010464,3607347470893200,18260186203448208,375160936374061152,346269158862230016,526746695245332674,7365363626866224,44183546410415616,7402939951602814,3645694407297218,18034755953693619,3907549398956640,683671220793999603,367946257783064555,72588261554436097,346306922636391936,207443130236933,151471828500624,3907942768706064,19950934621077552,683854781614152480,346268180245119749,3606997834732032,353483058517042227,77309562774530,155083717665840,14618018072510355,3682484066750976,12737821588611985,19915315065672267,152254546034835,91680401304624,367909477061186452,10896404273971202,72588860508791809,19915315107692738,18035139016120128,14579255254450370,14540904306694656,526803041362401792,353518466930620418,11121439070177474,353482632483268802,678108365109858816,3719685444978629,346305397974847540,76722748793952,346267789338661872,3606960125519041,112721198589072,7669444558454928,3606956176937472,3682484149031476,683667710656588801,7327400001021908,10820860119613537,353482271812883040,353520814435186560,10820851928837952,7674141107847266,112721453393089,533979752124174385,357088013842905214,16024607409917954,678107378423960160,36149417918614091,151463675220480,153068285946696531,349912896373264992,7328961356581057,7674141582931970,3720447989885953,10821015930470594,353481676631986178,7674141108736896,7291021894631425,152392582429092865,18335718000709634,367910642218697186,3682109036012738,7674141064551550,14468128068810336,14579666975646722,367946257827313440,358968417188530441,151088732517936,11046290414043024,3832432078164480,3606968534059057,151092638180403,460245793093681,14578484769741651,7365767321719296,44183546328126048,683668497449640962,377309978709995,353481692982313200,18260190260388866,353482475737453152,14579651053491072,3682109138853770,10822429628679408,18335334900695234,43133099683207680,18260182339780714,3832394368955904,3682104873329809,346304574448422964,460251770393184,83021078651952,19954065651803280,18260194187303520,14540508787230889,353482467457227648,534018502668238853,86416875824340094,7291030048810090,18109906773447456,12740169946913568,14504901418156130,353521601268954720,44184153649863456,152246391450626,526727896869851185,151867327205378,479281]
def TR_item_e_2_6 : List ℕ := [tc_e_2_6_0,tc_e_2_6_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_6_chk : chkJobsTN 11906400 9504800 ones_lit_2_6 2401600 RL_lit_2_6 true EJ_2_6 (decR (unp9 TR_item_e_2_6)) = true := by decide +kernel
theorem item_e_2_6 : EJ_2_6.all (sJ 11906400 9504800 ones_lit_2_6 2401600 RL_lit_2_6) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_6_chk

def tc_e_2_7_0 : List ℕ := [683632474429611913,346268580351032276,375123364041724418,346305353744627713,172983217790342976,3722412829925192,173000625716519569,172983218220251158,526766247882621142,172983600882316801,51472587340855318,3907926462141024,683667718725358128,72588261475695276,357088628516788798,678642377066205696,3720056396424876,155874693763728,678107786922473520,3682484022519468,3682273806581857,346306918645343376,93635940905399904,378843033050726407,93687921086095968,52299183122989063,683632482522075648,151913189673047,151341580270135536,93630747152959690,115069556892775,353521601269006558,346268963428471680,187882253867568,536173384520593,683708022682744657,51472587350588372,353519668835713246,18036696370863025,160508211242752512,536172784800576,14618788642612273,678107007386933760,346268580341299884,93687517730068994,51472587340855303,190214304708192,3832440317499024,51472587602744305,619927905342240,187862041617457,367914270415306800,151913189675616,93630771614564400,16099745917326151,530486695656184320,93630413950812382,349874345553002599,7750069174351920,683631691612775425,7750068569220780,93687917093240833,3606964808398855,375160936289173726,76327039111680,14504917684036753,76318885380193,93635940905395345,14635234752823399,349987060551375360,678642377024199217,14504122779707052,353521597192086625,7402540503444481,536173384513537,346268375977490257,72588864331298400,7329744071004672,376514736846409,76527059346576,115065480914067,683632877934919729,3607006073389740,72588261105018001,36221725341149758,1669612260436994,678107851805491440,3832781671868357,346267780882366704,72588265031909377,77109796919808,349874027852360254,357163390252449986,14972581109956852,18035139052344096,51473194187931650,15189398646723168,173042315870704512,3607339316281558,375123779671244689,346269159504525313,92560938780770,113503956443710,20101224116708404,3719681558553698,357126205032382513,533941009646625936,112721283580126,3606956909475892,353894976989881393,3608904832307712,367947041019483217,377347433107968,530448735834694705,18110283759475248,173041524918042626,18034759944317974,683705686556786690,75931667410007,151463675658387,353521242675293328,76343347247713,113499965767729,14504893224404116,152246391888384,678712042467524830,357162998873555717,371741459011338484,346267789013283723,7328961356355072,7750074895962720,7750068613447777,3682100923863648,353519248919150643,75152988711937,80729946842160,353519252910655635,14635621927466496,18261555817913856,683667706622607504,10934344170289836,3684057737412384,367947042293502864,151913189675904,358967301228532275,3682492220478240,357351631578150960,173041156176016992,3832773519495190,367910295642851569,18110064707467776,72588261084664416,375160940365109760,544724668301972064,7328961271222273,367946261817910273,346268954809161312,367909883881182720,3682101402489793,3606964414710003,346305357205807678,536179275993888,678144563453813809,353520818511161004,353482075994052096,73114873488663553,93638289243820034,346304590670481610,346305353649967970,15189398644064353,353481734638342656,93687925547340385,51472586828731210,349911522345083906,155874693758977,7290623221512240,530221353123460992,112721283580126,353557416557150452,7296973944146160,10896412557312097,73114869412712449,3832394368960705,375160940619900048,349911518394336864,93688288089587714,7327787057206090,7975509058478976,7750068610798176,349873986751976256,367947042293502864,346274931319188482,18034797653070720,93687917307789409,3682175282380903,678867817512960144,379030120316634060,7975509014237236,375123372077011776,190210270298306,151863770953776,530448756154417392,375123446469127390,375123376144917652,36225353577931873,93687888512733696,112717336707175,76727431673907,526729873894253716,11121846670781662,346268579866219104,51472591066510848,18034756388075521,93687917307789409,375123376059992167,93687888515830368,113899418440519,683593752192901971,7294625670768300,346268954808953857,683592611771257346,371741076179860140,11046286209319009,349911522345083905,11046286687949665,190997062498080,353481734638338192,533944565011330705,346268572442376194,3834363495822530,18034919959643376,3606964288662529,83078154298611,3720847308834960,173042340290782132,10896388008542408,132677487820994,76792903041169,155874695565361,19914540461604912,94755961644636672,375160940619900001,346304570413552224,3907926464790625,346304965742355985,73114332283514978,3946281551847936,3608904790371550,353519253315417648,3607030534574976,379070811491549233,353482076120776873,18034761983173825,159681204066779329,10933560978568704,7750068614816640,18035134972821986,51473202641611777,73114274232636000,530522343581516258,151863336133633,14963970773385456,10821235064988673,526730244972885888,346284324412213346,375160936334229602,367909859460907489,353481692895609001,19914149209669729,14615653619980800,7750068570118656,357201341567750976,7401757875725184,93689454030995232,353482471533634567,18260573256962880,353482275758824224,7370496166634689,76318926967392,3682508525273235,76327039779984,7289843764700305,379070815568421889,77134258750730,14841087864726577,353613194164966176,7402544578962914,375163288638478848,378790192737686112,11178963569742341,3607339316281489,10896000748109716,346455455216173321,3606968279259697,346270924018075540,10896002831651328,18034762025636448,11046292324618752,3606962292232800,7290622447838257,3832773563257440,353519252995587984,151399087446786145,678636903965000182,58160535027647141,18073486029012576,113499970688832,3606956749338625,160282780910272564,678712042467663838,357088245248951045,605844467122320,346272648275616816,346268196511004256,7401757829686273,3907539202129922,346267788909781246,11046286209323521,43133093996974945,18260185949070344,132677487820897,10820852264118238,349873990657523714,353520814949192593,43133142828017858,678107790230105095,678108161184400133,346271303123436197,18110275608434496,530693480208192,75972351568944,160282362729420336,10820851969904641,43133093483433985,349986663360681800,679769548242232585,76730775111756,14578880141440948,7401757872586850,10934343650097024,375163284581249929,43133097814179841,678144559463221448,43139396058228389,357162994629033992,3606956733420435,3606956283110545,58160469439954992,346268180203987969,14504893223735904]
def tc_e_2_7_1 : List ℕ := [3946281551838816,678107790144719088,76718586996396,346267793240368273,14428590857257154,3682104958264513,43133097559375924,367909863622705255,10858416144491572,3606956218967041,50946573990306960,605838906537985,115456778454576,8883501850050193,349986663357986304,36148545725096736,50947189446325441,11121814098252288,3607347433853834,93630747153034462,346305357121250311,43133097813753698,683779636866327751,526727896614616148,683668114309399009,346268172092277420,346267788917658432,10821235108778496,3606956176937760,346304615132113968,349873954428031632,10895996762412939,115848281166336,7750074854854704,3682175282385696,375160153576439952,526765487461761505,18034755910345968,12737817598021633,7327395799414560,51473190196459008,367909871649095902,349874345553007443,93630364610770992,378955358793105511,80729880929376,359004032796229776,353482858795406112,93630421509935616,11083854634205191,150689073821280,3607347470893296,11046290413600656,375160936290002112,346268376019505664,526821831754481761,14504897426683440,51472586863139328,14541690992754910,3645694406403169,10820851924308915,3907541245229664,683671220793999507,367946257867999308,72588261554436098,346306922636401152,132306536153093,77109838479504,3907942768706064,12737038831239216,683854781614143264,346268963002909445,3607006073393664,353482275759252531,151671552795649,80729881371696,7328969381143443,3682484066750976,19951717378441105,12700636518928971,76327039549683,167616060632112,367910267972703124,18110300064694273,72588860508791810,12700636560064609,10821243226281792,7290997474590817,7402153264657920,526727896614581760,353518466930620417,18335326790329441,353481857879205985,678107582437003776,3719677291251653,346305397974847540,151092892551360,346268580335113200,3606968279255138,187865946409200,14958485096104176,3606964415599104,3682484233966132,683668501568105474,14616440538680276,18034747840659650,353483054655607392,353520814521015168,18034755958231872,14963964403286209,187866201213026,533905390134153265,357088022081576158,8885856367890433,678108161181749856,36225353577932460,77101685199360,160282181650715475,349912896288330336,14618001808401506,14963964964190209,3720447904951298,18034919958970465,353482459303956481,14963964404175744,14579279675375618,159681622966742018,11121822209986561,367909859460907489,3682100968114273,14963964359114974,7254232278096480,7289835526480897,367946257741503264,358967634429846697,76718502959664,18260194357608336,3832440316826112,3606960380322865,76722494432307,536173384513585,7289444232083283,14503727367295488,51472586950709856,683667706538124289,376519067184204,353482467501441168,11046286231888897,353481684741001824,7289827758052224,3682100901076874,18035534507000976,11121431042064481,43133107837810176,11046294703669450,3832402522692096,3682113027066097,346304574448422964,536179275993696,158165826462768,12740169861974256,11046290243728992,7401757831013641,353481692938975104,533943357920428037,93630771613303006,14579287827794122,10896002829882144,19954065736742688,7365367618339009,353521601268954720,51473194187503392,76318886734849,526803041617662001,75947975331841,479281]
def TR_item_e_2_7 : List ℕ := [tc_e_2_7_0,tc_e_2_7_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_7_chk : chkJobsTN 14071200 9572384 ones_lit_2_7 4498816 RL_lit_2_7 true EJ_2_7 (decR (unp9 TR_item_e_2_7)) = true := by decide +kernel
theorem item_e_2_7 : EJ_2_7.all (sJ 14071200 9572384 ones_lit_2_7 4498816 RL_lit_2_7) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_7_chk

def TR_item_e_2_8 : List ℕ := [7252251185295241,7333657817951233,7214703266280960,10895996759721792,10820851924746241,346269517581975801,418407549949191267,3832390377903610,21719205072175257,346269778631300544,367925220888883081,346269815839757139,679693620736410960,226229531740139,7216252474424880,14654016864682081,25249100029535523,25589917918642179,86473997609333763,346268180205315189,3832414921364064,21870268782133305,353483638323024864,14280649252831249,302128540858372,152450318679891,7366346109822101,7346581431386209,76522814392513,7327399746217104,14578880312190121,415475742795324384,29004307480892313,151937565917281,353482463295055921,411193642060579010,151871624773881,14622698441419778,73039211911932099,346269366826970114,14429373659316195,14622698489615136,21793563019856137,22402511635433761,683633257296035424,25323805333371851,415519932217273397,29981189720888218,678109156066096131,152391983904701387,11046302645548033,14465368845812787,21758322442000992,346269370819838977,382338849895907619,75931667431875,77521559749683,18109900617474913,346268172092276833,7440908034279266,4358794906976258,367950004293694801,418408332961789728,270055769601027,26002443311103888,21904694243011585,367949996139921409,382338853672877856,386056928764477488,11537067235755914,271250085763872,18260190197121265,683668954016849762,367910719891449217,3983063310144865,227790756817921,678107802543390869,382338071000019947,312304054311817,11554760737926195,76318886790145,367950175606601854,3607417549067091,4283271434658818,411231980837947642,187886544620739,526766276207471859,25474094142022659,73039129614434307,545025255702626594,25474485349750174,411231984829890048,83070066067450,12702210189143091,678108565003580928,265358967598465,4283666468434997,382339241017344336,3607339317170784,18711058683126865,3832798025318594,18711050510361651,3832797979754497,119762176767024,263789548324083,367948610260790398,3682126529892864,27164831175355445,19950934875471456,3682113281874912,53]
set_option maxHeartbeats 0 in
theorem item_e_2_8_chk : chkJobsTN 24894487 18569223 ones_lit_2_8 6325264 RL_lit_2_8 true EJ_2_8 (decR (unp9 TR_item_e_2_8)) = true := by decide +kernel
theorem item_e_2_8 : EJ_2_8.all (sJ 24894487 18569223 ones_lit_2_8 6325264 RL_lit_2_8) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_8_chk

def TR_item_e_2_9 : List ℕ := [3611742121930560,375274436254912706,678566449689353090,14618805206207051,44183550275832002,18337308188004915,349911938099829886,86417242954352883,678566449645107078,346419244473975371,678258079812421826,7253050073490817,18186986079691873,18300514283569345,28711588171981922,678222068751157256,364564793943982667,11047843615431218,346418869443255170,152250728859507,360769954965562466,346727243356789298,393495521851155699,14503719256916160,364303319381982722,86416509922716912,14580038182579398,18222601559556338,152271064088066,371520427400510978,678566449560214654,7251864004832843,349914257879391358,678566450037897264,29981584699380299,371556732037943856,29004339922878288,375313590450086836,44183596137007298,44183966115483840,350104174274433216,3872730898816126,44183596137109630,44183941698530356,368368930598935678,14316672756994800,346569126157633732,18074676604612466,44183966119538498,678110998466861906,350064943170049259,350138913401253744,3835594542329712,346727247477038206,28710087928257264,371703890717840260,349877092981321536,346569130401251380,371819359342079856,375162926054160436,86454428026655282,4095784469808966,29004357079260286,3909142341568564,44183653213082162,364304949828346420,3910674055390035,86456796989999856,86417247160387398,14280649297040262,7289048737866628,350025026344367905,367984629265572960,364303319296573537,7290239264695440,346569126453098497,349873954046710704,7289460625356338,11159044989770878,364301745625506913,4098911251576946,18222617864383490,346727247559285299,14580070800574656,44183966157034320,364301753738583166,681901034437827122,460245793094219,7289856078483646,7289823422850145,367985008286042113,678566450632439859,350063381431821710,349875152729068660,86455647812206082,678408332449591110,7254236736700801,3833980436952577,7289053024370881,18524745936779137,14579663069095058,678110998471814978,29004727057229185,378767151280244929,75935745146976,349875144491747425,364302570084434070,7215094473970224,367984621027348993,679092463867115571,350065330606946891,360735509724641472,379033320359946099,86421254204924980,7214686787658246,679092462837315073,7289827628433995,86417242870298497,112729703657286,682203208456001662,678408332530001294,11086206814587265,7328969466061921,44183596136997984,7329752182273968,44183596136997984,75935745161136,364489648346824801,7214686787188470,7254611681642689,678566449645102177,29004339923076683,18376128886921342,393611336205354816,350214074748845568,681977738672184240,678560187796863361,3875071020614211,371516428382736574,3870003772625086,14618393273143486,346871270959926098,86416880200634931,681977774212923085,360827500072384897,389705456413196115,153436709505026,371520427443835728,14540516899840754,75564668307314,361299062283056976,371667305072332659,350061857616551038,86416884146585715,14280649295736006,346869709477005508,678147014666212179,364342461473489281,371555945723050178,188277879528574,681904194980240208,3909096524169803,18373306914298754,71989076301894146,350101341276751876,14502956924584128,7290614421508660,7404501560145409,349874749292682048,375276017800991860,349914286376791924,375424709612451888,378769556629698388,349913888964366528,350137368617564211,393195304982813520,14729919867537216,10822417439883508,7328969424064659,94680923741955169,7329752139382707,14503727409758304,7215094473993314,10822425678554113,530563047073293409,364641487050608830,678418512924847158,371666318429334926,29981633409819696,7254228582978099,393495484186639872,19951322138560560,108061400519612979,378995279313424900,346399695784880979,14729926024014768,7289831802162290,7526199883387728,29004906483919969,349913900341610689,18185819968456755,108058163874454654,371854180043177476,378919747611710355,94680825228343348,678414594549404403,371670716940374409,10860401491190836,364641470916507699,681976179482904630,367984612918315595,360845503501547714,678566449692979010,75165302882891,14504135012075617,367984238236121281,29981188946345473,375235714163027088,113129182199904,393422709324092830,75927633467952,44183937924647472,367984242302870355,7326625184621569,364339326588408820,29004323967055920,678220931646001342,19954481534808299,364341319952159522,350061811797805248,18036309364784691,346727243401040062,346727243229830259,350137372346855282,7214692944517680,150310135646401,678295639869465794,678107415414353294,350137368350862734,4096970749493236,350062203430186081,371779035420540816,18036313378831920,379072784736396384,368368930643254080,361155041009745456,3870350224178736]
set_option maxHeartbeats 0 in
theorem item_e_2_9_chk : chkJobsTN 1014750 743950 ones_lit_2_9 270800 RL_lit_2_9 false EJ_2_9 (decR (unp9 TR_item_e_2_9)) = true := by decide +kernel
theorem item_e_2_9 : EJ_2_9.all (sJ 1014750 743950 ones_lit_2_9 270800 RL_lit_2_9) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_9_chk

def tc_e_3_0_g0_0 : List ℕ := [4150385493967680,51247235301010846,4100505433538494,58160552099633566,368439383045417522,25366856194773840,681752348207682098,73114670157752087,360958979260500530,58461077034298417,681752372838732338,73264975536145175,108058564054633008,346872836434383661,681752318864965680,360958188094176206,681752693811221041,3724386323181518,681752347953375939,108058172117069774,360957854288172106,681830961360491382,678148914155010825,349987528326823689,364416423762853822,73264975576870176,93669151460064915,25362242245283527,371705118485512126,108066097066342609,180202665928550218,349914278322275158,43141034968980288,349911913813825351,349911935908268790,51247156872200304,73264646409551806,58461444374469457,678144180525540286,93668328541403913,3644915852017159,73114726678733758,347924863206738481,678145737802830385,350439500543902670,349957040275215218,681750753060657984,51473039315798700,679764073056262366,678149651509495877,354244066842950313,357351239891833584,51247547956140864,51247156696109617,72026649325619762,160583172447269480,678640028793722065,72026641171888809,681902192776204808,51247156696107092,347030174569136062,3645698696041105,357658081335097347,400463785434802032,3644915897627280,72026636275843294,350513071704276584,93638289228747312,346498017297748807,3870354300194449,681751590081012670,71991420288713388,73264568229351944,25254978742374960,93638305535334961,346498017297767239,357126221232852625,22175511917548279,350032185059636785,73264967212626435,407699003641790398,160583213385704736,43141035005563440,349881895521119528,349951830813265008,346803171806366930,58461114359149201,401010795527606832,180234735548001502,357202528482129430,364308080817074839,71989088532131230,108101594493314888,346530062708494954,407698281870676849,364345192802184242,22177861010607314,51473039395406112,93640637501250768,347939736892029223,71996618117150544,678144963113833063,678114154002530985,349879506522007209,346875968027773584,357094185027171890,108096898152693982,51247157211919882,349986745738461118,71996618117159568,94906255307433799,349913149434363454,3644936708737782,349913973725199934,678640028795509296,58461501116133326,347936608260794928,608973372716880,681826322516190142,357652267887477417,357202964916215089,357321225560647488,364565938653024915,678640028756207424,357207224524574808,21681269826683761,21905876880640561,681902979745762032,354089863004122200,349987904175426290,349912359117780631,72031329308325942,93668331968036456,400451946223260487,160583213179201344,72027484857497233,51247564807131751,408149892384695230,364791801687307921,51247556234044704,71994229119378723,400451921800469096,362367528471705648,679094811074014034,393195301291211429,678144172348928882,349911935138544293,678144172379282160,58160498127548654,681901096818774768,681751136449835246,346803171296754348,180197500751691607,682201650584922838,678108960889289381,25416251304690638,364307322562860146,180205054973254464,349914278407209814,108058542853354039,346872836434383661,681752318864965680,371779031778933710,43139396107326003,682245476189655560,349879473907090380,347030170494423792,265437700692528,346803174810152350,50946602049819511,350437951375212094,393325034395474752,350331125151776306,108058542983829362,350116804401518410,58160865043487955,347939739296322096,3644916447029808,43171053285502366,364309687101233672,25513602895670686,371555734308389086,678642381144894192,349911938147107500,50947026051695424,349911935911808208,43138613343362162,364309687101215240,25292082441297118,678636902008029406,346872836818778789,108058559839345206,349876714212039178,364309687100834014,349876706482585822,50946631084146910,50946578220667632,364339705261686334,357731678077138992,160582843365659283,51247556399494706,357094185069630001,349987066544646002,681751169067902833,681902979745757865,678144237353395881,160582826633528073,357095791311377616,354014718895508112,400451921798681136,364758949347217969,681752734583620466,361303758793959096,349966417097894640,346875971369946672,354011587775875826,93673808863377463,347030170492663318,682277700736120369,349911918317058729,364383225607289040,346800823020735222,357095791311432434,354014718810573456,400451921798681136,364494361880950327,393346805855027134,364415689889408880,3722425571810112,371708274402553246,368134523651450737,357321225563347825,372005697476722418,678371954857712448,346304962349808590,346797695507332944,364416077948244528,353706739800827761,371705464435055474,678640029011039089,364537469618040489,678145734197950803,25484367539848142,43138670419432178,393345634953811783,350137405047564144,678640028756207424,349912704597444696,59513527471997809,51247548119684210,173021193600302641,368442509831576168,349966514942618352,51247235300921904,346800826537164337,357127383103100784,678712047180513214,73264567890512645,357105168141645553,73264646409491088,357093402313619088,349949486054156542,51472982318432592,346803171296758994,73265008154268480,58160864875364688,71996618117150834,3645370293548551,346494863239008867,681902188846631473,71994229123812009,43171061780671495,681755833036827944,678144963199666953,400410747495071832,354014719069796407,51247210415519280,51247157211920113,349986844432531390,678640033550062135,354014718810569385,362367526623957842,50947026051695478,361300628313525456,364309687101215235,93673032678513886,346803175405048342,349913528162357810,682277133393625974,3795996134403753,682276795672472259,58160921864760408,681901096818770211,159681468133491372,51473039309600304,393648521658103440,151347082769196864,678869376825217654,160282577063569065,71994229075146288,357200739883012615,357125480048798352,25256584978822710,678642377629322353,350437927000229964,350063772982862112,58461492665668416,73114685870727505,393162905728406066,682277549681241310,364529548529271468,73264567719371710,25326520352819952,400409181968878323,347930346197156062,71994253584983383,364421112033797960,364490826479889457,407602438645404536,400935213752514192,21872706752369527,364792139432193027,93673803034074334,51472998585631015,400409964726668498,364490826479927518,682282626629843000,71994229123802793,682203340019667751,43138613348647589,364309687100800712,349916622713396446,350364347851669726,364379234619433918,357206449921137886,51247564342264030,51247210415128510,678123628589956850,346803174982149897,357093426773076720,160582765270958302,407773367264955601,58461451897005936,678111764966742674,349987115503643736,681751185375356785,681902979745757865,364383225613477545,4100537938903922,51247210415128510]
def tc_e_3_0_g0_1 : List ℕ := [678144188680142782,361300628313521390,350104908152351280,368897292662519856,58461443949777456,678144180525540286,93668328284830473,678642377066675719,393270449434215177,368517654582917233,681901426033578866,93638305486661292,364790573830798855,678144587923528512,357090581855288270,93635940954512594,25256584978822663,400564965802462321,681825927439974622,349989404468265044,349955401376065344,51247210415063376,393235217220272062,678640029353293873,350138127164553897,678144963031553142,354014718810569678,357200624796553776,678145745872507446,357090581855288270,72031353766852662,678869376825273127,349954651269810245,357125866545292222,678640029353293878,678145745871618729,72026649066388137,160583173042696808,354014718810568753,678640028793306768,357201003229996713,364420333603164722,393196850072060210,51472644913304694,58461493217186544,21869873624163262,364490842914280656,51472644913746480,682203602985440064,93668331968917257,360962884640913415,350063772982797655,73114278910296286,350402389954859570,349949486187021123,678149647599910225,25330123491066828,393195293058747127,93633116406120670,393162905679800839,364830499115813425,400448767535743198,51472644913746576,678149708584707363,393160068958206636,364570639406240400,354017067168872498,678144587934200688,364304477727406764,678715173755223696,4097366082700041,350362469477543326,58461114359130866,364866913230110352,364339705429348082,108058205530489054,22250660917418602,678111789421712115,368177579189453774,51472982235295011,3644700753204049,71991412219552702,353745078533411336,347930341956993360,681901042639398775,50946985306276617,364308080819673699,681751136285779776,51472998586083081,678144229238210110,108058176189509870,678371954857712458,25512033303577349,349911910159796786,73264567889240638,364454792113310448,678636898324793904,678642381149258405,400935996553227948,25254220403856192,25442000943469680,58461492746949746,357280424773927249,364758949309731696,25330123486651680,536176982785778,678145737633602782,3644920418089737,346875971454402097,678149647918779122,349954675737184332,393345248493611568,357093426736419698,21905098149325878,390159342510230262,354017067086596850,350438339240741431,4100489125162272,357126254652424126,71989113333422595,393270437461616455,353750566713196082,678640032870585075,393234838286036649,364454399667018481,43138645915839603,678640029047640680,678149700346036905,371555578969897641,350064560281932342,43176581489525568,58160526874421767,681901096818770258,681751169064734796,678712046588117676,678108577236840197,364344398548974542,346803171296759090,393347155875135313,681901409515001046,73264564205992620,360960173138345712,108058205530870326,682278361442818666,93669106913603244,21685933782674023,400527066551819378,21644060707441202,393310358453832433,681901854945965571,3724761784302345,400451946217013470,93673811273491390,346875967208093191,681901854945956401,349986745738396332,678144625454347831,51472982234383113,51247210415528689,51247548502331953,350364793119773905,681906114208015294,400463752856528556,4247656168063198,371703553224745918,364308080823723840,51472982281835383,71994253536322896,93669106572099080,51472669544354407,51472590899729040,357127383309263806,357577089932007984,51472669544354546,364491609323033232,93669897399123511,21644060365181767,93674602185435747,400936779399582535,93669897399169591,21644060365181767,400527091009497846,51247177558608624,180197509073108926,160582761159511318,400451921804874384,349912358862585790,364414520586392690,682203340019667697,51247613304817752,364416412091337265,51472998590146368,357093426779223793,71994229075202256,371521193854887751,71996618117150352,349966506752206663,349954651227373104,678640029612526128,350363573078115081,400489816499233726,678640028792864400,25330123484882601,51247210415068369,346872840254300734,364415641429289475,357093426739092288,71994229075197264,160582843365659143,355153631394581713,349954651227373104,681750904403553694,681756599316824841,3876620822397705,682201774164410302,25254946122163973,4800195223]
def TR_item_e_3_0_g0 : List ℕ := [tc_e_3_0_g0_0,tc_e_3_0_g0_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_3_0_g0_chk : chkJobsTN 31389600 26890784 ones_lit_3_0 4498816 RL_lit_3_0 false JL_3_0_g0 (decR (unp9 TR_item_e_3_0_g0)) = true := by decide +kernel
theorem item_e_3_0_g0 : JL_3_0_g0.all (sJ 31389600 26890784 ones_lit_3_0 4498816 RL_lit_3_0) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_0_g0_chk

def TR_item_e_3_0_g1 : List ℕ := [108063708030166921,180214529604000586,393325034386954966,393197634463021106,73264646409551422,678636902008429106,364341267517815758,350437951352374130,678148917843073872,71996544776080622,350363564890380103,3720058282658546,347255609067399742,350062648358589168,25437675435102771,347930341956112944,346530894558571056,72588318793800240,371518063495217086,346797691388859601,681901425775143986,371559078114048677,364341267509852498,681901425781364544,364341266658313454,678636902010180336,22172381443308197,349951442954319696,51247596912432241,364416411660577342,72588705460586784,364340900340873264,682202004770921334,678108577664121605,159681435390297029,58160913880910160,108097689063381214,364490777478896458,3801483803699864,364491560441387523,21644118452469694,364319063931483888,22628729238244562,357125595474698590,361307673137166387,400935996596132400,73264983525890880,683631312376496062,160582818480243662,58461443782627442,362367530877777558,362367526626639505,50946969253649522,350512741901270590,400411528962034418,180205055008095896,3799914597365782,43171053625212478,681752685661968199,681902971588491941,349916626794922661,681902983857237406,683635275175783512,350138147076016809,94906662993782592,678370434609499347,3644964860627625,404741340974547166,364419554843630449,73264967471554368,362367532825090707,180197525211959858,71989072142814934,678869381071959559,346875971284952745,160582761418738321,71998966439198448,25888551995270983,349992545970495838,357127372739236755,349913263586480787,3645410297790002,72026652583297246,73264959149644616,364339705260298800,681753492808390464,349911918576286377,361230962313319056,58461131091211920,357131297012411806,350116804395736369,368671858422626353,357093402277911408,43190622233262289,108068445383957287,160583172532204045,371555215663256400,364339718046929808,681901071593182032,349918172739681518,364339729697375090,51472590857261616,108096177197173298,172983621266625034,349913949264401192,160582764675912240,93630751440846674,43171118352907783,364490051797195592,371555965593409344,407623137037866864,357200978680346256,108098479768725385,678149651591779018,350116804439959209,180197557873403767,357353608380535510,160583172580435776,400451921804874480,25361418463608766,3649628621698801,361457966404501726,682277603316125232,3795617027212041,357275732216971198,349987058563488626,350063008165214263,160582764846251858,346800822461800798,72026644515780432,393423083726621384,678145754026290483,51247556145562281,530786112706013040,51247547995135966,681902979745761841,678145020365106260,346800826707067991,72026685344341873,678640028793739880,678145754200551081,371555163048427604,400561484062855920,364489664994082366,51247564891684414,58461114358693822,21869930786453617,357276544148045758,51247210415068375,357130530564841726,21684368271020785,364307322523064979,4171341328501304,364307298106996515,364379255553968689,354089863558384368,364495478696884562,371683314467155059,160282185854547793,354014722417227890,393272786079922224,681752356106675134,73264567804675022,72028992787874014,393270433251512840,393272787361019954,349913924378165182,357276667388843664,357255522822837073,349913475678915219,364379234529572496,364307322585033219,393162905722208547,51473006658081600,58461443785212195,180197500835709265,678144237349851862,25363313571181656,678108964538848465,25439245242974892,350438339323021874,21909782518518674,678145734375787058,21872706795178668,349911970713359088,350063401737480050,364865765186451504,393350842884100657,21679712363312880,180197500839253105,21905896706275030,43133529794056945,678148885016713736,357125813546445912,51247597042497027,346800826538911011,371683347017421462,93687521850736178,108096127670140423,364458337697733130,364341266912739550,349916622711488734,357277664712360768,354017067086592050,350068482229943954,678715174186043953,400485899368545230,678715174360332343,349987115589461676,353706740266567728,357130518810020593,58461443909583070,364419555302763934,364491564559834418,393274915633304208,3795616986545906,364415266018558174,357131301567810098,364491568655926080,51247210415063379,160507620099750097,678146544854204350,51247235300919384,678369610998139443,681826264845927374,71994229119397545,364384831851735751,51247210415510160,160582765272243360,346800823110088753,349949486101948273,357094225838274051,361228618201748114,21647248047728503,21872682327799922,361307676658899697,357276544148427505,371630097233303767,362366743866195601,357093402312789846,398437011860092464,180197508903621169,681827838686895286,371628432343499433,108068445345539954,160582789307865613,350364347858253648,371628751711057968,73264646409561022,364490793826482000,681902192327426880,400486673972607657,683630521550295703,350364133687606953,180236654995138416,357276906440806006,357125858525177737,3795221788747632,357276906359103838,72028988843774784,678715177619299112,678108964415432364,368442514076987049,364866163677320018,364383225629397558,371628408477316658,364416086101529138,353712671375685363,681753492795183986,683631320621737934,51247556149995177,180197501005592304,400485136431970486]
set_option maxHeartbeats 0 in
theorem item_e_3_0_g1_chk : chkJobsTN 31389600 26890784 ones_lit_3_0 4498816 RL_lit_3_0 false JL_3_0_g1 (decR (unp9 TR_item_e_3_0_g1)) = true := by decide +kernel
theorem item_e_3_0_g1 : JL_3_0_g1.all (sJ 31389600 26890784 ones_lit_3_0 4498816 RL_lit_3_0) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_0_g1_chk

def tc_e_3_1_g0_0 : List ℕ := [3915452147871552,350142847654929505,3874288268137012,151640618121456766,7290218878792894,350513072001990867,59513142017540115,678147336103233168,350520931942622795,378850469127302976,678566453643335038,86416880367855179,86416920710493706,371553621494187850,44183974310390014,346343007972561745,44183966157057121,375582830810227637,379071248059298840,86424385235674132,73039133734663786,407585907836633232,400597441621517136,43582396496306739,379071248058833278,418859939064144528,73039134029281105,73039235692958545,371516809098742609,379143216989194803,28706472133443073,73039133476348902,349875120803788849,678566449561099390,10858428334827467,678219337337099088,7327008753547011,378842296028093566,378805856524941360,44183550662917786,86422754490251089,350516206855180902,349878740028766133,349878740080071322,11163304935613584,386056974575721598,3683267299620915,151640585506548862,58010575550496912,7289501266174512,3945503506572385,86456780290815166,151640642582549005,349919741260284049,371635016268889584,604273389194069,151640601134506366,7290227033404606,357727807625689296,94680923742421011,678147344256950928,58010607995545153,681750773604094801,678220099580520404,86424385278100227,14285427337262698,371553601006831206,385981009451108160,346358596718333760,378767208356789904,58010184169483390,371628741763556449,682057211265931390,386285168310277067,4024586593461268,353933311440476350,678144641931661825,10936309123824587,346382467214980656,678147332326668432,379034820684988993,10858428417097777,86426733509457456,94680820849374733,371598654301332625,357351680062591927,349953803246407488,11163328887186576,72588656330753856,346719416461867057,10933952228734608,86417671193547312,3874272004583242,14277901745056894,10912442492694342,349880240357430097,4246073749983744,678181785942998113,11240830526581729,346886930325800833,379145573745413040,404093630018598965,379034836996009107,10903913690664768,378995316133229758,379071247629802750,681751153014312769,10912442484622083,347253256552122293,386284324787440560,378767208356329496,7289501521472638,350140499381560417,681980492512940597,350288416757496599,371636190203424576,357351680062591924,14277898269324436,379106463670718982,354241718826158644,10828768937984017,73039137595716144,75935745240190,73039194924392830,7290226947484798,378994990873237630,379293550927382064,350212098966534196,681751120014964272,152391983172692739,371631094919778868,678219027703013758,678144168857549771,86421172716758987,349911913976575498,371782957324746529,10896780027082808,682051699346495614,350513541476058059,357501565823090837,678867029191931955,378769556629694411,371523558475878967,385983773774674229,86456817151898160,3648837678870349,371636190243248254,678147336446502197,350143614147282155,678147360480392218,378767562496239169,379109965397004096,418519068430579248,378767150430884408,28706529338685940,73039211911697288,678148151393650321,58010179924879107,371631090810599568,378769556629777534,422050541647237680,407998824209414068,7296965791290680,678182523989244000,86457591925780715,371553626194361866,682057211266816126,357501598870239179,385983410971416000,349915041451068240,3644627285196440,349911970755434686,371598703186194296,357501533889084864,14277897551425395,681756599323906566,357879605223749379,354460894522878003,382940754371301939,371778705362244148,371635004422605840,43432102838524030,28749524193169968,357885108991185704,86426733509042739,94680821526197869,94680821101602961,357730905795540634,371607231976128149,94681237535323441,86416855565719678,86426733520170829,385981392629823085,357126368125064016,349914262595014512,94680882293838387,349881871105474705,678144212886109680,678150434179704385,357352088695586027,419392214363765232,371628745797621886,3651218598541872,28705689417701566,94080054289581896,94080054244898353,678152000381843281,349953803239735873,354460894861736496,28743262216671888,357169280859279176,353594564977955379,3617221468378323,346380669188233342,86454427863863859,349911938191896394,678143842186498611,349881871061247747,86458342238516784,86456784962474605,4020664018710346,353594500597555582,58010183882846067,86456772137015422,371598703220150794,86424385242304320,86456784877106797,73039525449749005,386206892109301584,371930116558110195,43432102841514432,349911913733295994,354467152259661360,371636190203424576,350515425754921013,386583044886438970,7330139405770616,371636597836168755,383316477682231349,357125463231754899,28743262348087104,28743269944840813,682126868215217670,86416860629809731,678144172171013965,349878674841856993,682054056279995952,371557515093028611,678144995731405306,386206480464151779,371631873568393779,10825556378038080,371598703220178768,378767105459824894,681977024070013488,43432099409148683,58160864788701744,94079765079986736,86454428197419313,371557186606481002,678144168698300979,350212493520323137,422050904501391168,28706080883701296,11085110439105037,681977418805596961,43174991366139653,371598703178126120,59513470506713185,10858465149129264,28745614703577652,58010575552298504,349878658491556222,349880256664920624,354241718826154035,10828768937984017,73039137560326704,681753492704835409,678181777530864215,408001189519669827,73039178616864865,371892531912358032,379146376072812670,378959692244664144,28710022702008532,4023028803432966,86417255064710977,86417247204168205,11463500069646154,379148732499908734,43582784138067891,43582437475080574,355060482660730901,151640584826983059,422057133640438321,43582392338019892,372079623118044826,73039133527289664,354241722765459600,371598703186194240,58010575295697745,28743286424818512,349915077714677576,7255447520551294,86426733509452897,58010183917696525,678147344172951697,58010184001742401,382412799866198206,349878658491956885,678558621983240158,386244798863819329,354241718826158640,4024166810499121,678558622068173950,95582990311253569,346719415650144816,678146520395206800,7255777409787457,7296965799358273,371751340957839169,400938369587237428,14277674329772983,385984605197422086,371636190747873847,422580016159469376,346871270752510800,349881871068868464,86417703859433280,407661431870306314,94680899280820414,86416912896975408,349919358630548373,408230541241026387,94680825739720800,760828729877524,86458342323973246,14321736912844810,73039525199405574,678144172117055614,349919741597368897,86416880284759061,354085167523018765,347253260800642901,3870820589695920,404582441312213182,349914714780013395,422050896001714032,357125842388422517,346871270625546099]
def tc_e_3_1_g0_1 : List ℕ := [371561510164419504,378767208356790581,407623112666984256,379146372633709393,43174184115842931,73039549367310154,3648829811780734,354085166451695998,400791194522136385,86416860629814288,357501533257764685,14277922137764496,357432320592723558,349953803246407488,3727912639389840,28745613972108478,94681252999549448,355060483728980016,349911995217034753,681977024069659774,407625433165708235,73039130216478768,350218755157598590,95583014683602046,379036402465595952,3644944945629744,375726858151975102,382940753942204976,14277979120025242,678710481325604358,86458341643997955,378737454219738730,346871274738283345,681976578679326528,349911942857865987,681977024070013877,681751149622180811,371553630659132363,678144608466965333,86460689875756609,43432181273793130,357125834018355025,386254277282672499,43432494180157248,14282214768834484,349914290576970246,678867032628339070,347253257534553035,681977414482334641,58010575296615171,350625870323864401,347253260795343504,350140149023980464,28705713717394997,368894948163945992,682021656430170672,3647273046599627,357201448492521598,375742510048327736,371553597057837310,86426733509033626,353933311408680781,58010286131237904,350100563024005680,408001161016594992,678710476993937041,681751556361880811,678220124084159235,357208863335213003,357351680062591829,357849562601738544,349884219344891712,349875128780574192,372158697375678007,678147368810154480,371930112091404865,407623887264761664,28711588171571857,357167699034457928,378768287750644277,14283796602949440,354085170532471398,350138130680959489,349953803246407488,14283796591853712,678144180951498342,350216060052253443,371632667739738672,28749548120426304,151640584826983014,43582783713366577,408226668216242744,14320949225361216,678144624944758374,349953803282203395,422802359833748016,357092554286647104,357351680062591540,418447062961962192,357092554286647162,378993722081665588,43432103093663283,3833568548149438,350138130643371898,43432164287391795,350137372471967668,678147336021791381,346719420324201219,14317819036891632,58010608163639814,58010245362603024,43432102886197056,58010183999092561,357427252756371646,14322906249417368,371555957816999526,349913932022223697,422050900756253907,73039606401360721,28705730016504958,94079659426564904,371598703227238225,371556402149597566,378767166908650325,682126513820471856,73039549403972555,349915044934397812,379075903372431168,3870374472203089,357201424031313022,678867029368879155,681753492705264387,349987083228463875,354241718477568051,14277897551425345,350139349788774918,14277897923351376,4251553142110662,350137800750165118,511923]
def TR_item_e_3_1_g0 : List ℕ := [tc_e_3_1_g0_0,tc_e_3_1_g0_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_3_1_g0_chk : chkJobsTN 15744495 9443375 ones_lit_3_1 6301120 RL_lit_3_1 false JL_3_1_g0 (decR (unp9 TR_item_e_3_1_g0)) = true := by decide +kernel
theorem item_e_3_1_g0 : JL_3_1_g0.all (sJ 15744495 9443375 ones_lit_3_1 6301120 RL_lit_3_1) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_1_g0_chk

def TR_item_e_3_1_g1 : List ℕ := [14285427345764233,378955754224994133,386206892102223411,86424385244147571,4023778745069389,350289993931800058,357173259871376305,357352108009044529,357179440396461265,355060487371028305,94079662957122096,349987064246880913,678152000383603258,349919741260295137,347846590944258097,681976224495189648,86426668321690373,86416863685816138,681976265093955178,350288196074276067,357503890485110256,357170911598034961,349914258516331345,371553621518958488,379040381484817534,357504351296315952,7295498162906163,349884219378848307,3870819825247156,3869967041096830,4023811731055152,43582808260013182,681753085315052734,386209995660049635,349913876393544240,386254277282672499,86416542537638448,94080078706097770,378767496801503040,7289468906965488,7833829897622067,44183550742553185,355060483474176097,357104295694619184,3870350224151377,681825976277792698,678147303151199819,349957015851562775,43582987899864913,371631905451210388,418407134280334849,371631907108735636,113112964118160,678222480596203450,678147303151199819,11163304423388931,371628741763109713,349875120037736256,350216076529055569,371635036865874864,357426783967555465,678147311302267392,14282296306542539,151640963680292469,357125426332006033,28744073657137203,350137784273205416,378804781749441456,357201390567421488,43133097945162675,678223263360186250,678147303151199809,11165660850484995,350100171047564113,379031294801023824,349914266498419344,382450409589159988,353557225253375808,349878658534419600,86416468181743153,7290260245827178,349912309186473865,386019361275623473,418407130807257745,86422754533639824,357351020460062221,28705721777312595,678558626145391208,371779842470069195,400710587533180464,43432502340169537,379071206868617041,11463891531632448,408001160165125246,357208985978206224,151640642583019061,3871198086133393,407701850052884026,14287775655744337,349911997340401254,86454428661941811,349986834325716493,678144172372185744,349953803282249475,73039133476311601,371635016015508670,28705689164685694,151640931286167368,43432518678953521,678710481071657520,349912720984523329,357201814438237200,357469859843901072,386058894653191825,357204521768671057,371632688941091377,347846587684337720,43582437475499665,386206826875946545,357501969728082483,383916069981923380,28744044553354900,86416879942329318,28711588180045642,371597072438955848,3648054955921973,368669513667944830,350137784273269392,349953803239777489,58010183999110993,86454436009236670,354241722085987114,353933311404183411,357125463061811760,349878658496808768,371628742537234993,678710481070419070,357501529600211521,14277922469476659,357200641273904646,73039143760482867,379143217573116048,379372593122684788,58010245362649397,382788899015938997,678106995203686040,357505475621475284,3945495014037694,386023282188606718,349874740838490720,3871141011873937,386285890303014913,386282755184403605,152392387090526017,379296641366853456,11238449134473024,408001152096332926,350513072086925235,86424385235664915,357839717529374314,357727832055558005,73039194924323861,379255970655019390,86416888953771032,400485144584849677,357730592758240277,357094136148199923,43432205735444021,357128940589217617,679092463867120469,371930112091404865,371629561981519680,357507796142486352,379491249971197587,678146529393834289,357204167041536577,350625458853500211,349884219378858293,400409184171018048,350287658443197744,681976562665242099,357128162288254187,386058885998925364,28705689254426257,357201390567421928,357509564975660688,353933315601790612,357351276336993939,346719419730634801,349911913680631345,357502393426899793,371631914160083860,3644569359742513,43432502715261310,530342280751403568,349911914019987838,43432502675410752,350138130681844371,58010183917687347,678710476997457841,678114129498044163,14283796635215819,43432494472558470,407699048272725552,383316473350504465,10937580931851313,346736640401035873,350141261759465328,357125463061458046,73039525279908145,681944880955190398,681977047851271115,371779064470813643,350290768414150512,357471490589259408,350138155142168115,683632127835040894,357204093403199235,683711145520354129,3871132775830475,86422754490772606,350288420237199178,357201734640782256,678146520392972113,86458350137878475,43171868488771594,151640642583000582,378767537695323793,681830186926214976,357170911640479691,530485525434032977,378992931341377918,386059672533897024,371521927684123774,28744082057710228,357352034586937160,368512958034399792,681826734574401552,350141286259114561,682132792870393680,354241722425722091,94681416493490835,379518968778416688,153068289979774993,375726853825132080,349987849427630741,530559887672236222,371555957731683454,357201745556742526,378843446490937392,4945]
set_option maxHeartbeats 0 in
theorem item_e_3_1_g1_chk : chkJobsTN 15744495 9443375 ones_lit_3_1 6301120 RL_lit_3_1 false JL_3_1_g1 (decR (unp9 TR_item_e_3_1_g1)) = true := by decide +kernel
theorem item_e_3_1_g1 : JL_3_1_g1.all (sJ 15744495 9443375 ones_lit_3_1 6301120 RL_lit_3_1) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_1_g1_chk

def TR_item_r0 : List ℕ := [3270357587169312,313804821165534289,360653702900129567,687383021583028171,360659561484063793,689152107062629055,690824660901285937,367872675451176913,313467877186739903,367867606758810649,689152123453239071,182265930351839185,346291679203979904,314405979141349151,312040126892515103,689152053721886688,432853524509478962,367874246617100063,314029509766737599,360667397215586251,313467877186574111,3271140351152203,353514959926944811,688588900255116235,313954328368258130,360641133510235007,689076970466767584,360659561483980849,360676983919800192,689152107070591679,183612685133320273,689152054271712864,360659561654716370,1898603441164991,688927305026350044,688595162317364306,3250417988463698,367873456718186453,689828990914948992,689152123436903378,313468659689785297,689077052088970943,313462809350408594,310231593341706283,688589683568451168,3271140344074322,313880035558878289,367872675451176907,3832007027987135,360658780702672852,367942759666086624,360653702884204223,689228034567335711,1918535605880786,367871117239102428,689152054782205003,313954405781833681,184179418165440287,689228042721063552,688591240761378770,367872675451176913,404012177122586400,353519252486433739,3907143699480619,375161715988826065,440086777162422144,689152098970414123,432874455212427218,382370592093543936,4509108907568927,440086777162186804,456647155488]
set_option maxHeartbeats 0 in
theorem item_r0_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true EJ0 (decR (unp9 TR_item_r0)) = true := by decide +kernel
theorem item_r0 : EJ0.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_r0_chk

set_option maxHeartbeats 0 in
theorem rf : RF mm TT true RR base.toFinset := by
  have rok_0_0 : rok (5280, 3) = true := by decide +kernel
  have rfe_0_0 : RF mm TT true [(5280, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 5280 3 0 4128 1152 ones_lit_0_0 RL_lit_0_0 bz_lit_0_0
      (fun _ he => by simp at he) rok_0_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_0
  have rok_0_1 : rok (18874386, 3) = true := by decide +kernel
  have rfe_0_1 : RF mm TT true [(18874386, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 18874386 3 0 16777218 2097168 ones_lit_0_1 RL_lit_0_1 bz_lit_0_1
      (fun _ he => by simp at he) rok_0_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_1
  have rok_0_2 : rok (557073, 3) = true := by decide +kernel
  have rfe_0_2 : RF mm TT true [(557073, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 557073 3 0 524289 32784 ones_lit_0_2 RL_lit_0_2 bz_lit_0_2
      (fun _ he => by simp at he) rok_0_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_2
  have rok_0_3 : rok (3148800, 3) = true := by decide +kernel
  have rfe_0_3 : RF mm TT true [(3148800, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 3148800 3 0 1050624 2098176 ones_lit_0_3 RL_lit_0_3 bz_lit_0_3
      (fun _ he => by simp at he) rok_0_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_3
  have rok_0_4 : rok (5248000, 3) = true := by decide +kernel
  have rfe_0_4 : RF mm TT true [(5248000, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 5248000 3 0 1052672 4195328 ones_lit_0_4 RL_lit_0_4 bz_lit_0_4
      (fun _ he => by simp at he) rok_0_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_4
  have rok_0_5 : rok (20971540, 3) = true := by decide +kernel
  have rfe_0_5 : RF mm TT true [(20971540, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 20971540 3 0 16777220 4194320 ones_lit_0_5 RL_lit_0_5 bz_lit_0_5
      (fun _ he => by simp at he) rok_0_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_5
  have rok_0_6 : rok (24600, 3) = true := by decide +kernel
  have rfe_0_6 : RF mm TT true [(24600, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 24600 3 0 16392 8208 ones_lit_0_6 RL_lit_0_6 bz_lit_0_6
      (fun _ he => by simp at he) rok_0_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_6
  have rok_0_7 : rok (10496000, 3) = true := by decide +kernel
  have rfe_0_7 : RF mm TT true [(10496000, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 10496000 3 0 8390656 2105344 ones_lit_0_7 RL_lit_0_7 bz_lit_0_7
      (fun _ he => by simp at he) rok_0_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_7
  have rok_0_8 : rok (164000, 3) = true := by decide +kernel
  have rfe_0_8 : RF mm TT true [(164000, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 164000 3 0 131104 32896 ones_lit_0_8 RL_lit_0_8 bz_lit_0_8
      (fun _ he => by simp at he) rok_0_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_8
  have rok_0_9 : rok (12595200, 3) = true := by decide +kernel
  have rfe_0_9 : RF mm TT true [(12595200, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 12595200 3 0 8392704 4202496 ones_lit_0_9 RL_lit_0_9 bz_lit_0_9
      (fun _ he => by simp at he) rok_0_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_9
  have rok_0_10 : rok (3168, 3) = true := by decide +kernel
  have rfe_0_10 : RF mm TT true [(3168, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 3168 3 0 2080 1088 ones_lit_0_10 RL_lit_0_10 bz_lit_0_10
      (fun _ he => by simp at he) rok_0_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_10
  have rok_0_11 : rok (17425, 3) = true := by decide +kernel
  have rfe_0_11 : RF mm TT true [(17425, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 17425 3 0 16385 1040 ones_lit_0_11 RL_lit_0_11 bz_lit_0_11
      (fun _ he => by simp at he) rok_0_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_11
  have rok_0_12 : rok (3244032, 3) = true := by decide +kernel
  have rfe_0_12 : RF mm TT true [(3244032, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 3244032 3 0 1114112 2129920 ones_lit_0_12 RL_lit_0_12 bz_lit_0_12
      (fun _ he => by simp at he) rok_0_12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_12
  have rok_0_13 : rok (5406720, 3) = true := by decide +kernel
  have rfe_0_13 : RF mm TT true [(5406720, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 5406720 3 0 1179648 4227072 ones_lit_0_13 RL_lit_0_13 bz_lit_0_13
      (fun _ he => by simp at he) rok_0_13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_13
  have rok_0_14 : rok (792, 3) = true := by decide +kernel
  have rfe_0_14 : RF mm TT true [(792, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 792 3 0 520 272 ones_lit_0_14 RL_lit_0_14 bz_lit_0_14
      (fun _ he => by simp at he) rok_0_14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_14
  have rok_0_15 : rok (660, 3) = true := by decide +kernel
  have rfe_0_15 : RF mm TT true [(660, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 660 3 0 516 144 ones_lit_0_15 RL_lit_0_15 bz_lit_0_15
      (fun _ he => by simp at he) rok_0_15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_15
  have rok_0_16 : rok (98400, 3) = true := by decide +kernel
  have rfe_0_16 : RF mm TT true [(98400, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 98400 3 0 65568 32832 ones_lit_0_16 RL_lit_0_16 bz_lit_0_16
      (fun _ he => by simp at he) rok_0_16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_16
  have rok_0_17 : rok (594, 3) = true := by decide +kernel
  have rfe_0_17 : RF mm TT true [(594, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 594 3 0 514 80 ones_lit_0_17 RL_lit_0_17 bz_lit_0_17
      (fun _ he => by simp at he) rok_0_17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_17
  have rok_0_18 : rok (10813440, 3) = true := by decide +kernel
  have rfe_0_18 : RF mm TT true [(10813440, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 10813440 3 0 8454144 2359296 ones_lit_0_18 RL_lit_0_18 bz_lit_0_18
      (fun _ he => by simp at he) rok_0_18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_18
  have rok_0_19 : rok (12976128, 3) = true := by decide +kernel
  have rfe_0_19 : RF mm TT true [(12976128, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 12976128 3 0 8519680 4456448 ones_lit_0_19 RL_lit_0_19 bz_lit_0_19
      (fun _ he => by simp at he) rok_0_19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_19
  have rok_0_20 : rok (786456, 3) = true := by decide +kernel
  have rfe_0_20 : RF mm TT true [(786456, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 786456 3 0 524296 262160 ones_lit_0_20 RL_lit_0_20 bz_lit_0_20
      (fun _ he => by simp at he) rok_0_20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_20
  have rok_0_21 : rok (15139264, 4) = true := by decide +kernel
  have rfe_0_21 : RF mm TT true [(15139264, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 15139264 4 0 8585216 6554048 ones_lit_0_21 RL_lit_0_21 bz_lit_0_21
      (fun _ he => by simp at he) rok_0_21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_21
  have rok_0_22 : rok (14694848, 4) = true := by decide +kernel
  have rfe_0_22 : RF mm TT true [(14694848, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 14694848 4 0 8394752 6300096 ones_lit_0_22 RL_lit_0_22 bz_lit_0_22
      (fun _ he => by simp at he) rok_0_22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_22
  have rf0 : RF mm TT true RL0 base.toFinset := rf_append rfe_0_0 (rf_append rfe_0_1 (rf_append rfe_0_2 (rf_append rfe_0_3 (rf_append rfe_0_4 (rf_append rfe_0_5 (rf_append rfe_0_6 (rf_append rfe_0_7 (rf_append rfe_0_8 (rf_append rfe_0_9 (rf_append rfe_0_10 (rf_append rfe_0_11 (rf_append rfe_0_12 (rf_append rfe_0_13 (rf_append rfe_0_14 (rf_append rfe_0_15 (rf_append rfe_0_16 (rf_append rfe_0_17 (rf_append rfe_0_18 (rf_append rfe_0_19 (rf_append rfe_0_20 (rf_append rfe_0_21 (rfe_0_22))))))))))))))))))))))
  have rok_1_0 : rok (22708245, 6) = true := by decide +kernel
  have rfe_1_0 : RF mm TT true [(22708245, 6)] base.toFinset :=
    rf_entry_lit (RL0) [557073, 20971540, 5406720] 22708245 6 0 18481157 4227088 ones_lit_1_0 RL_lit_1_0 bz_lit_1_0
      (rf0) rok_1_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_0
  have rok_1_1 : rok (623219, 6) = true := by decide +kernel
  have rfe_1_1 : RF mm TT true [(623219, 6)] base.toFinset :=
    rf_entry_lit (RL0) [557073, 98400, 594] 623219 6 0 590371 32848 ones_lit_1_1 RL_lit_1_1 bz_lit_1_1
      (rf0) rok_1_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_1
  have rok_1_2 : rok (19942419, 6) = true := by decide +kernel
  have rfe_1_2 : RF mm TT true [(19942419, 6)] base.toFinset :=
    rf_entry_lit (RL0) [18874386, 3148800, 17425] 19942419 6 0 17844227 2098192 ones_lit_1_2 RL_lit_1_2 bz_lit_1_2
      (rf0) rok_1_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_2
  have rok_1_3 : rok (14057888, 6) = true := by decide +kernel
  have rfe_1_3 : RF mm TT true [(14057888, 6)] base.toFinset :=
    rf_entry_lit (RL0) [164000, 5406720, 12976128] 14057888 6 0 9568288 4489600 ones_lit_1_3 RL_lit_1_3 bz_lit_1_3
      (rf0) rok_1_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_3
  have rok_1_4 : rok (11895136, 6) = true := by decide +kernel
  have rfe_1_4 : RF mm TT true [(11895136, 6)] base.toFinset :=
    rf_entry_lit (RL0) [3244032, 98400, 10813440] 11895136 6 0 9502752 2392384 ones_lit_1_4 RL_lit_1_4 bz_lit_1_4
      (rf0) rok_1_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_4
  have rok_1_5 : rok (13645216, 6) = true := by decide +kernel
  have rfe_1_5 : RF mm TT true [(13645216, 6)] base.toFinset :=
    rf_entry_lit (RL0) [5280, 5248000, 12595200] 13645216 6 0 9441312 4203904 ones_lit_1_5 RL_lit_1_5 bz_lit_1_5
      (rf0) rok_1_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_5
  have rok_1_6 : rok (11545952, 6) = true := by decide +kernel
  have rfe_1_6 : RF mm TT true [(11545952, 6)] base.toFinset :=
    rf_entry_lit (RL0) [3148800, 10496000, 3168] 11545952 6 0 9439264 2106688 ones_lit_1_6 RL_lit_1_6 bz_lit_1_6
      (rf0) rok_1_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_6
  have rok_1_7 : rok (27482, 6) = true := by decide +kernel
  have rfe_1_7 : RF mm TT true [(27482, 6)] base.toFinset :=
    rf_entry_lit (RL0) [24600, 792, 594] 27482 6 0 18954 8528 ones_lit_1_7 RL_lit_1_7 bz_lit_1_7
      (rf0) rok_1_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_7
  have rok_1_8 : rok (918428, 6) = true := by decide +kernel
  have rfe_1_8 : RF mm TT true [(918428, 6)] base.toFinset :=
    rf_entry_lit (RL0) [792, 660, 786456] 918428 6 0 655884 262544 ones_lit_1_8 RL_lit_1_8 bz_lit_1_8
      (rf0) rok_1_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_8
  have rok_1_9 : rok (22708896, 5) = true := by decide +kernel
  have rfe_1_9 : RF mm TT true [(22708896, 5)] base.toFinset :=
    rf_entry_lit (RL0) [164000, 5406720] 22708896 5 0 18481696 4227200 ones_lit_1_9 RL_lit_1_9 bz_lit_1_9
      (rf0) rok_1_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_9
  have rok_1_10 : rok (22042272, 5) = true := by decide +kernel
  have rfe_1_10 : RF mm TT true [(22042272, 5)] base.toFinset :=
    rf_entry_lit (RL0) [5280, 5248000] 22042272 5 0 17846816 4195456 ones_lit_1_10 RL_lit_1_10 bz_lit_1_10
      (rf0) rok_1_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_10
  have rok_1_11 : rok (11545611, 5) = true := by decide +kernel
  have rfe_1_11 : RF mm TT true [(11545611, 5)] base.toFinset :=
    rf_entry_lit (RL0) [3148800, 10496000] 11545611 5 0 9439243 2106368 ones_lit_1_11 RL_lit_1_11 bz_lit_1_11
      (rf0) rok_1_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_11
  have rok_1_12 : rok (13644813, 5) = true := by decide +kernel
  have rfe_1_12 : RF mm TT true [(13644813, 5)] base.toFinset :=
    rf_entry_lit (RL0) [5248000, 12595200] 13644813 5 0 9441293 4203520 ones_lit_1_12 RL_lit_1_12 bz_lit_1_12
      (rf0) rok_1_12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_12
  have rok_1_13 : rok (7347424, 4) = true := by decide +kernel
  have rfe_1_13 : RF mm TT true [(7347424, 4)] base.toFinset :=
    rf_entry_lit (RL0) [5280] 7347424 4 0 1054752 6292672 ones_lit_1_13 RL_lit_1_13 bz_lit_1_13
      (rf0) rok_1_13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_13
  have rok_1_14 : rok (14070784, 4) = true := by decide +kernel
  have rfe_1_14 : RF mm TT true [(14070784, 4)] base.toFinset :=
    rf_entry_lit (RL0) [5248000] 14070784 4 0 9572352 4498432 ones_lit_1_14 RL_lit_1_14 bz_lit_1_14
      (rf0) rok_1_14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_14
  have rok_1_15 : rok (11906048, 4) = true := by decide +kernel
  have rfe_1_15 : RF mm TT true [(11906048, 4)] base.toFinset :=
    rf_entry_lit (RL0) [3148800] 11906048 4 0 9504768 2401280 ones_lit_1_15 RL_lit_1_15 bz_lit_1_15
      (rf0) rok_1_15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_15
  have rok_1_16 : rok (7569632, 4) = true := by decide +kernel
  have rfe_1_16 : RF mm TT true [(7569632, 4)] base.toFinset :=
    rf_entry_lit (RL0) [164000] 7569632 4 0 1245216 6324416 ones_lit_1_16 RL_lit_1_16 bz_lit_1_16
      (rf0) rok_1_16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_16
  have rf1 : RF mm TT true RL1 base.toFinset := rf_append rfe_1_0 (rf_append rfe_1_1 (rf_append rfe_1_2 (rf_append rfe_1_3 (rf_append rfe_1_4 (rf_append rfe_1_5 (rf_append rfe_1_6 (rf_append rfe_1_7 (rf_append rfe_1_8 (rf_append rfe_1_9 (rf_append rfe_1_10 (rf_append rfe_1_11 (rf_append rfe_1_12 (rf_append rfe_1_13 (rf_append rfe_1_14 (rf_append rfe_1_15 (rfe_1_16))))))))))))))))
  have rok_2_0 : rok (31359904, 7) = true := by decide +kernel
  have rfe_2_0 : RF mm TT true [(31359904, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [14057888, 22708896] 31359904 7 0 26870304 4489600 ones_lit_2_0 RL_lit_2_0 bz_lit_2_0
      (rf_append (rf0) rf1) rok_2_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_0
  have rok_2_1 : rok (30439328, 7) = true := by decide +kernel
  have rfe_2_1 : RF mm TT true [(30439328, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [13645216, 22042272] 30439328 7 0 26235424 4203904 ones_lit_2_1 RL_lit_2_1 bz_lit_2_1
      (rf_append (rf0) rf1) rok_2_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_1
  have rok_2_2 : rok (15744480, 7) = true := by decide +kernel
  have rfe_2_2 : RF mm TT true [(15744480, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [13645216, 11545952, 14694848, 7347424] 15744480 7 0 9443360 6301120 ones_lit_2_2 RL_lit_2_2 bz_lit_2_2
      (rf_append (rf0) rf1) rok_2_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_2
  have rok_2_3 : rok (16220640, 7) = true := by decide +kernel
  have rfe_2_3 : RF mm TT true [(16220640, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [14057888, 11895136, 15139264, 7569632] 16220640 7 0 9633824 6586816 ones_lit_2_3 RL_lit_2_3 bz_lit_2_3
      (rf_append (rf0) rf1) rok_2_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_3
  have rok_2_4 : rok (11545963, 7) = true := by decide +kernel
  have rfe_2_4 : RF mm TT true [(11545963, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [11545952, 11545611] 11545963 7 0 9439275 2106688 ones_lit_2_4 RL_lit_2_4 bz_lit_2_4
      (rf_append (rf0) rf1) rok_2_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_4
  have rok_2_5 : rok (13645229, 7) = true := by decide +kernel
  have rfe_2_5 : RF mm TT true [(13645229, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [13645216, 13644813] 13645229 7 0 9441325 4203904 ones_lit_2_5 RL_lit_2_5 bz_lit_2_5
      (rf_append (rf0) rf1) rok_2_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_5
  have rok_2_6 : rok (11906400, 7) = true := by decide +kernel
  have rfe_2_6 : RF mm TT true [(11906400, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [10496000, 3168, 11895136, 11545952, 11906048] 11906400 7 0 9504800 2401600 ones_lit_2_6 RL_lit_2_6 bz_lit_2_6
      (rf_append (rf0) rf1) rok_2_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_6
  have rok_2_7 : rok (14071200, 7) = true := by decide +kernel
  have rfe_2_7 : RF mm TT true [(14071200, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [5280, 12595200, 14057888, 13645216, 14070784] 14071200 7 0 9572384 4498816 ones_lit_2_7 RL_lit_2_7 bz_lit_2_7
      (rf_append (rf0) rf1) rok_2_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_7
  have rok_2_8 : rok (24894487, 7) = true := by decide +kernel
  have rfe_2_8 : RF mm TT true [(24894487, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [22708245, 19942419, 18874386, 557073, 3148800] 24894487 7 0 18569223 6325264 ones_lit_2_8 RL_lit_2_8 bz_lit_2_8
      (rf_append (rf0) rf1) rok_2_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_8
  have rok_2_9 : rok (1014750, 7) = true := by decide +kernel
  have rfe_2_9 : RF mm TT true [(1014750, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [27482, 918428, 24600, 660] 1014750 7 0 743950 270800 ones_lit_2_9 RL_lit_2_9 bz_lit_2_9
      (rf_append (rf0) rf1) rok_2_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_9
  have rf2 : RF mm TT true RL2 base.toFinset := rf_append rfe_2_0 (rf_append rfe_2_1 (rf_append rfe_2_2 (rf_append rfe_2_3 (rf_append rfe_2_4 (rf_append rfe_2_5 (rf_append rfe_2_6 (rf_append rfe_2_7 (rf_append rfe_2_8 (rfe_2_9)))))))))
  have chk_e_3_0 : JL_3_0.all (sJ 31389600 26890784 ones_lit_3_0 4498816 RL_lit_3_0) = true := by
    rw [JL_3_0_eq, JL_3_0_lit]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨item_e_3_0_g0, item_e_3_0_g1⟩
  have rok_3_0 : rok (31389600, 8) = true := by decide +kernel
  have rfe_3_0 : RF mm TT true [(31389600, 8)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [14071200, 31359904, 30439328] 31389600 8 0 26890784 4498816 ones_lit_3_0 RL_lit_3_0 bz_lit_3_0
      (rf_append (rf_append (rf0) rf1) rf2) rok_3_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      chk_e_3_0
  have chk_e_3_1 : JL_3_1.all (sJ 15744495 9443375 ones_lit_3_1 6301120 RL_lit_3_1) = true := by
    rw [JL_3_1_eq, JL_3_1_lit]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨item_e_3_1_g0, item_e_3_1_g1⟩
  have rok_3_1 : rok (15744495, 8) = true := by decide +kernel
  have rfe_3_1 : RF mm TT true [(15744495, 8)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [15744480, 11545963, 13645229] 15744495 8 0 9443375 6301120 ones_lit_3_1 RL_lit_3_1 bz_lit_3_1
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
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26958383 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hM, _, hs, hR⟩
  exact PEqualNP.Outside.V_meta_124045__k10.Inf.lowR C.size (by omega) (PEqualNP.Outside.V_meta_124045__k10.Inf.bridge C hM hR)

end PEqualNP.Outside.V_meta_124045__k10

theorem PEqualNP.Outside.V_meta_124045__k10 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26958383 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26958383 (5 * i.val + j.val)) C →
  10 ≤ C.size) :=
  ⟨PEqualNP.Outside.V_meta_124045__k10.sup_main, fun C h1 h2 h3 => by
    by_contra h
    exact PEqualNP.Outside.V_meta_124045__k10.inf_main ⟨C, h1, h2, by omega, h3⟩⟩
