import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123662__k10

namespace Sup

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [8, 10]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.and, [5, 12]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.and, [6, 14]⟩, ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.or, [11, 16]⟩, ⟨GateOp.or, [13, 17]⟩, ⟨GateOp.or, [15, 18]⟩], 19⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739362 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.V_meta_123662__k10.Sup.C0, PEqualNP.Outside.V_meta_123662__k10.Sup.m0, PEqualNP.Outside.V_meta_123662__k10.Sup.r0, by decide, ?_⟩
  intro u v
  rw [PEqualNP.Outside.V_meta_123662__k10.Sup.eval_eq_outM u v]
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

def TAB : ℕ := 9739362
def AF (i : Fin 5) (j : Fin 5) : Bool := Nat.testBit TAB (5 * i.val + j.val)
def mm : ℕ := 2 ^ 25 - 1
def TT : ℕ := TAB
def ones : List ℕ := (List.range 25).filter fun p => TAB.testBit p
def zers : ℕ := mm ^^^ TT
def xs : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]
def base : List ℕ := xs ++ [0, mm]

def RL0 : List (ℕ × ℕ) := [(327690, 3), (337920, 3), (10485770, 3), (3145731, 3), (10486080, 3), (328000, 3), (12595200, 3), (10496000, 3), (98307, 3), (26240025, 4), (844825, 4), (820025, 4), (426413, 4), (13631917, 4)]
def RL1 : List (ℕ × ℕ) := [(19942419, 5), (642067, 5), (623219, 5), (371723, 6), (14694414, 6), (11534699, 6), (11545611, 6), (229607, 5), (360811, 6), (7340263, 5), (11906048, 5), (11895136, 5)]
def RL2 : List (ℕ × ℕ) := [(28339227, 7), (885627, 7), (912411, 7), (15729135, 7), (492015, 7), (11906059, 7), (11895147, 7)]
def RL3 : List (ℕ × ℕ) := [(29223963, 8), (16220655, 8)]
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
def ones_lit_0_1 : List ℕ := [11, 18]
def RL_lit_0_1 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_1 : List ℕ := [10240, 327680, 67584, 270336, 0, 337920]
def EJ_0_1 := exN 337920 264192 ones_lit_0_1 73728 RL_lit_0_1 0
  ((jobs0N ones_lit_0_1 73728 337920 RL_lit_0_1 bz_lit_0_1 3).filter
    fun j => !(skipJ 337920 264192 ones_lit_0_1 73728 RL_lit_0_1 j))
def ones_lit_0_2 : List ℕ := [1, 23]
def RL_lit_0_2 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_2 : List ℕ := [10, 10485760, 2097154, 8388616, 0, 10485770]
def EJ_0_2 := exN 10485770 8388610 ones_lit_0_2 2097160 RL_lit_0_2 0
  ((jobs0N ones_lit_0_2 2097160 10485770 RL_lit_0_2 bz_lit_0_2 3).filter
    fun j => !(skipJ 10485770 8388610 ones_lit_0_2 2097160 RL_lit_0_2 j))
def ones_lit_0_3 : List ℕ := [1, 20]
def RL_lit_0_3 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_3 : List ℕ := [3, 3145728, 1048577, 2097154, 0, 3145731]
def EJ_0_3 := exN 3145731 1048578 ones_lit_0_3 2097153 RL_lit_0_3 0
  ((jobs0N ones_lit_0_3 2097153 3145731 RL_lit_0_3 bz_lit_0_3 3).filter
    fun j => !(skipJ 3145731 1048578 ones_lit_0_3 2097153 RL_lit_0_3 j))
def ones_lit_0_4 : List ℕ := [6, 23]
def RL_lit_0_4 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_4 : List ℕ := [320, 10485760, 2097216, 8388864, 0, 10486080]
def EJ_0_4 := exN 10486080 8388672 ones_lit_0_4 2097408 RL_lit_0_4 0
  ((jobs0N ones_lit_0_4 2097408 10486080 RL_lit_0_4 bz_lit_0_4 3).filter
    fun j => !(skipJ 10486080 8388672 ones_lit_0_4 2097408 RL_lit_0_4 j))
def ones_lit_0_5 : List ℕ := [6, 18]
def RL_lit_0_5 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_5 : List ℕ := [320, 327680, 65600, 262400, 0, 328000]
def EJ_0_5 := exN 328000 262208 ones_lit_0_5 65792 RL_lit_0_5 0
  ((jobs0N ones_lit_0_5 65792 328000 RL_lit_0_5 bz_lit_0_5 3).filter
    fun j => !(skipJ 328000 262208 ones_lit_0_5 65792 RL_lit_0_5 j))
def ones_lit_0_6 : List ℕ := [12, 23]
def RL_lit_0_6 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_6 : List ℕ := [12288, 12582912, 4198400, 8396800, 0, 12595200]
def EJ_0_6 := exN 12595200 8392704 ones_lit_0_6 4202496 RL_lit_0_6 0
  ((jobs0N ones_lit_0_6 4202496 12595200 RL_lit_0_6 bz_lit_0_6 3).filter
    fun j => !(skipJ 12595200 8392704 ones_lit_0_6 4202496 RL_lit_0_6 j))
def ones_lit_0_7 : List ℕ := [11, 23]
def RL_lit_0_7 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_7 : List ℕ := [10240, 10485760, 2099200, 8396800, 0, 10496000]
def EJ_0_7 := exN 10496000 8390656 ones_lit_0_7 2105344 RL_lit_0_7 0
  ((jobs0N ones_lit_0_7 2105344 10496000 RL_lit_0_7 bz_lit_0_7 3).filter
    fun j => !(skipJ 10496000 8390656 ones_lit_0_7 2105344 RL_lit_0_7 j))
def ones_lit_0_8 : List ℕ := [1, 15]
def RL_lit_0_8 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_8 : List ℕ := [3, 98304, 32769, 65538, 0, 98307]
def EJ_0_8 := exN 98307 32770 ones_lit_0_8 65537 RL_lit_0_8 0
  ((jobs0N ones_lit_0_8 65537 98307 RL_lit_0_8 bz_lit_0_8 3).filter
    fun j => !(skipJ 98307 32770 ones_lit_0_8 65537 RL_lit_0_8 j))
def ones_lit_0_9 : List ℕ := [10, 20, 23]
def RL_lit_0_9 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_9 : List ℕ := [25, 25600, 26214400, 1049601, 8396808, 16793616, 0, 26240025]
def EJ_0_9 := exN 26240025 9438208 ones_lit_0_9 16801817 RL_lit_0_9 0
  ((jobs0N ones_lit_0_9 16801817 26240025 RL_lit_0_9 bz_lit_0_9 4).filter
    fun j => !(skipJ 26240025 9438208 ones_lit_0_9 16801817 RL_lit_0_9 j))
def ones_lit_0_10 : List ℕ := [10, 15, 18]
def RL_lit_0_10 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_10 : List ℕ := [25, 25600, 819200, 33793, 270344, 540688, 0, 844825]
def EJ_0_10 := exN 844825 295936 ones_lit_0_10 548889 RL_lit_0_10 0
  ((jobs0N ones_lit_0_10 548889 844825 RL_lit_0_10 bz_lit_0_10 4).filter
    fun j => !(skipJ 844825 295936 ones_lit_0_10 548889 RL_lit_0_10 j))
def ones_lit_0_11 : List ℕ := [5, 15, 18]
def RL_lit_0_11 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_11 : List ℕ := [25, 800, 819200, 32801, 262408, 524816, 0, 820025]
def EJ_0_11 := exN 820025 294944 ones_lit_0_11 525081 RL_lit_0_11 0
  ((jobs0N ones_lit_0_11 525081 820025 RL_lit_0_11 bz_lit_0_11 4).filter
    fun j => !(skipJ 820025 294944 ones_lit_0_11 525081 RL_lit_0_11 j))
def ones_lit_0_12 : List ℕ := [5, 15, 18]
def RL_lit_0_12 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_12 : List ℕ := [13, 416, 425984, 32801, 131204, 262408, 0, 426413]
def EJ_0_12 := exN 426413 294944 ones_lit_0_12 131469 RL_lit_0_12 0
  ((jobs0N ones_lit_0_12 131469 426413 RL_lit_0_12 bz_lit_0_12 4).filter
    fun j => !(skipJ 426413 294944 ones_lit_0_12 131469 RL_lit_0_12 j))
def ones_lit_0_13 : List ℕ := [5, 20, 23]
def RL_lit_0_13 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_13 : List ℕ := [13, 416, 13631488, 1048609, 4194436, 8388872, 0, 13631917]
def EJ_0_13 := exN 13631917 9437216 ones_lit_0_13 4194701 RL_lit_0_13 0
  ((jobs0N ones_lit_0_13 4194701 13631917 RL_lit_0_13 bz_lit_0_13 4).filter
    fun j => !(skipJ 13631917 9437216 ones_lit_0_13 4194701 RL_lit_0_13 j))
def ones_lit_1_0 : List ℕ := [1, 10, 11, 20]
def RL_lit_1_0 : List (ℕ × ℕ) := [(3145731, 3)]
def bz_lit_1_0 : List ℕ := [19, 19456, 19922944, 1049601, 2099202, 16793616, 0, 19942419]
def EJ_1_0 := exN 19942419 1051650 ones_lit_1_0 18890769 RL_lit_1_0 0
  ((jobs0N ones_lit_1_0 18890769 19942419 RL_lit_1_0 bz_lit_1_0 5).filter
    fun j => !(skipJ 19942419 1051650 ones_lit_1_0 18890769 RL_lit_1_0 j))
def ones_lit_1_1 : List ℕ := [1, 10, 11, 15]
def RL_lit_1_1 : List (ℕ × ℕ) := [(98307, 3)]
def bz_lit_1_1 : List ℕ := [19, 19456, 622592, 33793, 67586, 540688, 0, 642067]
def EJ_1_1 := exN 642067 35842 ones_lit_1_1 606225 RL_lit_1_1 0
  ((jobs0N ones_lit_1_1 606225 642067 RL_lit_1_1 bz_lit_1_1 5).filter
    fun j => !(skipJ 642067 35842 ones_lit_1_1 606225 RL_lit_1_1 j))
def ones_lit_1_2 : List ℕ := [1, 5, 6, 15]
def RL_lit_1_2 : List (ℕ × ℕ) := [(98307, 3)]
def bz_lit_1_2 : List ℕ := [19, 608, 622592, 32801, 65602, 524816, 0, 623219]
def EJ_1_2 := exN 623219 32866 ones_lit_1_2 590353 RL_lit_1_2 0
  ((jobs0N ones_lit_1_2 590353 623219 RL_lit_1_2 bz_lit_1_2 5).filter
    fun j => !(skipJ 623219 32866 ones_lit_1_2 590353 RL_lit_1_2 j))
def ones_lit_1_3 : List ℕ := [1, 10, 11, 15, 18]
def RL_lit_1_3 : List (ℕ × ℕ) := [(327690, 3), (337920, 3), (98307, 3)]
def bz_lit_1_3 : List ℕ := [11, 11264, 360448, 33793, 67586, 270344, 0, 371723]
def EJ_1_3 := exN 371723 297986 ones_lit_1_3 73737 RL_lit_1_3 0
  ((jobs0N ones_lit_1_3 73737 371723 RL_lit_1_3 bz_lit_1_3 6).filter
    fun j => !(skipJ 371723 297986 ones_lit_1_3 73737 RL_lit_1_3 j))
def ones_lit_1_4 : List ℕ := [1, 11, 12, 23]
def RL_lit_1_4 : List (ℕ × ℕ) := [(10485770, 3), (12595200, 3), (10496000, 3)]
def bz_lit_1_4 : List ℕ := [14, 14336, 14680064, 2099202, 4198404, 8396808, 0, 14694414]
def EJ_1_4 := exN 14694414 8394754 ones_lit_1_4 6299660 RL_lit_1_4 0
  ((jobs0N ones_lit_1_4 6299660 14694414 RL_lit_1_4 bz_lit_1_4 6).filter
    fun j => !(skipJ 14694414 8394754 ones_lit_1_4 6299660 RL_lit_1_4 j))
def ones_lit_1_5 : List ℕ := [1, 5, 6, 20, 23]
def RL_lit_1_5 : List (ℕ × ℕ) := [(10485770, 3), (3145731, 3), (10486080, 3)]
def bz_lit_1_5 : List ℕ := [11, 352, 11534336, 1048609, 2097218, 8388872, 0, 11534699]
def EJ_1_5 := exN 11534699 9437282 ones_lit_1_5 2097417 RL_lit_1_5 0
  ((jobs0N ones_lit_1_5 2097417 11534699 RL_lit_1_5 bz_lit_1_5 6).filter
    fun j => !(skipJ 11534699 9437282 ones_lit_1_5 2097417 RL_lit_1_5 j))
def ones_lit_1_6 : List ℕ := [1, 10, 11, 20, 23]
def RL_lit_1_6 : List (ℕ × ℕ) := [(10485770, 3), (3145731, 3), (10496000, 3)]
def bz_lit_1_6 : List ℕ := [11, 11264, 11534336, 1049601, 2099202, 8396808, 0, 11545611]
def EJ_1_6 := exN 11545611 9440258 ones_lit_1_6 2105353 RL_lit_1_6 0
  ((jobs0N ones_lit_1_6 2105353 11545611 RL_lit_1_6 bz_lit_1_6 6).filter
    fun j => !(skipJ 11545611 9440258 ones_lit_1_6 2105353 RL_lit_1_6 j))
def ones_lit_1_7 : List ℕ := [1, 5, 6, 15]
def RL_lit_1_7 : List (ℕ × ℕ) := [(98307, 3)]
def bz_lit_1_7 : List ℕ := [7, 224, 229376, 32801, 65602, 131204, 0, 229607]
def EJ_1_7 := exN 229607 32866 ones_lit_1_7 196741 RL_lit_1_7 0
  ((jobs0N ones_lit_1_7 196741 229607 RL_lit_1_7 bz_lit_1_7 5).filter
    fun j => !(skipJ 229607 32866 ones_lit_1_7 196741 RL_lit_1_7 j))
def ones_lit_1_8 : List ℕ := [1, 5, 6, 15, 18]
def RL_lit_1_8 : List (ℕ × ℕ) := [(327690, 3), (328000, 3), (98307, 3)]
def bz_lit_1_8 : List ℕ := [11, 352, 360448, 32801, 65602, 262408, 0, 360811]
def EJ_1_8 := exN 360811 295010 ones_lit_1_8 65801 RL_lit_1_8 0
  ((jobs0N ones_lit_1_8 65801 360811 RL_lit_1_8 bz_lit_1_8 6).filter
    fun j => !(skipJ 360811 295010 ones_lit_1_8 65801 RL_lit_1_8 j))
def ones_lit_1_9 : List ℕ := [1, 5, 6, 20]
def RL_lit_1_9 : List (ℕ × ℕ) := [(3145731, 3)]
def bz_lit_1_9 : List ℕ := [7, 224, 7340032, 1048609, 2097218, 4194436, 0, 7340263]
def EJ_1_9 := exN 7340263 1048674 ones_lit_1_9 6291589 RL_lit_1_9 0
  ((jobs0N ones_lit_1_9 6291589 7340263 RL_lit_1_9 bz_lit_1_9 5).filter
    fun j => !(skipJ 7340263 1048674 ones_lit_1_9 6291589 RL_lit_1_9 j))
def ones_lit_1_10 : List ℕ := [10, 11, 15, 18, 20, 23]
def RL_lit_1_10 : List (ℕ × ℕ) := [(337920, 3), (10496000, 3)]
def bz_lit_1_10 : List ℕ := [11264, 360448, 11534336, 1082368, 2164736, 8658944, 0, 11906048]
def EJ_1_10 := exN 11906048 9735168 ones_lit_1_10 2170880 RL_lit_1_10 0
  ((jobs0N ones_lit_1_10 2170880 11906048 RL_lit_1_10 bz_lit_1_10 5).filter
    fun j => !(skipJ 11906048 9735168 ones_lit_1_10 2170880 RL_lit_1_10 j))
def ones_lit_1_11 : List ℕ := [5, 6, 15, 18, 20, 23]
def RL_lit_1_11 : List (ℕ × ℕ) := [(10486080, 3), (328000, 3)]
def bz_lit_1_11 : List ℕ := [352, 360448, 11534336, 1081376, 2162752, 8651008, 0, 11895136]
def EJ_1_11 := exN 11895136 9732192 ones_lit_1_11 2162944 RL_lit_1_11 0
  ((jobs0N ones_lit_1_11 2162944 11895136 RL_lit_1_11 bz_lit_1_11 5).filter
    fun j => !(skipJ 11895136 9732192 ones_lit_1_11 2162944 RL_lit_1_11 j))
def ones_lit_2_0 : List ℕ := [1, 10, 11, 20, 23]
def RL_lit_2_0 : List (ℕ × ℕ) := [(26240025, 4), (19942419, 5), (11545611, 6)]
def bz_lit_2_0 : List ℕ := [27, 27648, 28311552, 1049601, 2099202, 8396808, 16793616, 0, 28339227]
def EJ_2_0 := exN 28339227 9440258 ones_lit_2_0 18898969 RL_lit_2_0 0
  ((jobs0N ones_lit_2_0 18898969 28339227 RL_lit_2_0 bz_lit_2_0 7).filter
    fun j => !(skipJ 28339227 9440258 ones_lit_2_0 18898969 RL_lit_2_0 j))
def ones_lit_2_1 : List ℕ := [1, 5, 6, 15, 18]
def RL_lit_2_1 : List (ℕ × ℕ) := [(820025, 4), (623219, 5), (360811, 6)]
def bz_lit_2_1 : List ℕ := [27, 864, 884736, 32801, 65602, 262408, 524816, 0, 885627]
def EJ_2_1 := exN 885627 295010 ones_lit_2_1 590617 RL_lit_2_1 0
  ((jobs0N ones_lit_2_1 590617 885627 RL_lit_2_1 bz_lit_2_1 7).filter
    fun j => !(skipJ 885627 295010 ones_lit_2_1 590617 RL_lit_2_1 j))
def ones_lit_2_2 : List ℕ := [1, 10, 11, 15, 18]
def RL_lit_2_2 : List (ℕ × ℕ) := [(844825, 4), (642067, 5), (371723, 6)]
def bz_lit_2_2 : List ℕ := [27, 27648, 884736, 33793, 67586, 270344, 540688, 0, 912411]
def EJ_2_2 := exN 912411 297986 ones_lit_2_2 614425 RL_lit_2_2 0
  ((jobs0N ones_lit_2_2 614425 912411 RL_lit_2_2 bz_lit_2_2 7).filter
    fun j => !(skipJ 912411 297986 ones_lit_2_2 614425 RL_lit_2_2 j))
def ones_lit_2_3 : List ℕ := [1, 5, 6, 20, 23]
def RL_lit_2_3 : List (ℕ × ℕ) := [(13631917, 4), (11534699, 6), (7340263, 5)]
def bz_lit_2_3 : List ℕ := [15, 480, 15728640, 1048609, 2097218, 4194436, 8388872, 0, 15729135]
def EJ_2_3 := exN 15729135 9437282 ones_lit_2_3 6291853 RL_lit_2_3 0
  ((jobs0N ones_lit_2_3 6291853 15729135 RL_lit_2_3 bz_lit_2_3 7).filter
    fun j => !(skipJ 15729135 9437282 ones_lit_2_3 6291853 RL_lit_2_3 j))
def ones_lit_2_4 : List ℕ := [1, 5, 6, 15, 18]
def RL_lit_2_4 : List (ℕ × ℕ) := [(426413, 4), (229607, 5), (360811, 6)]
def bz_lit_2_4 : List ℕ := [15, 480, 491520, 32801, 65602, 131204, 262408, 0, 492015]
def EJ_2_4 := exN 492015 295010 ones_lit_2_4 197005 RL_lit_2_4 0
  ((jobs0N ones_lit_2_4 197005 492015 RL_lit_2_4 bz_lit_2_4 7).filter
    fun j => !(skipJ 492015 295010 ones_lit_2_4 197005 RL_lit_2_4 j))
def ones_lit_2_5 : List ℕ := [1, 10, 11, 15, 18, 20, 23]
def RL_lit_2_5 : List (ℕ × ℕ) := [(327690, 3), (3145731, 3), (371723, 6), (11545611, 6), (11906048, 5)]
def bz_lit_2_5 : List ℕ := [11, 11264, 360448, 11534336, 1082369, 2164738, 8658952, 0, 11906059]
def EJ_2_5 := exN 11906059 9735170 ones_lit_2_5 2170889 RL_lit_2_5 0
  ((jobs0N ones_lit_2_5 2170889 11906059 RL_lit_2_5 bz_lit_2_5 7).filter
    fun j => !(skipJ 11906059 9735170 ones_lit_2_5 2170889 RL_lit_2_5 j))
def ones_lit_2_6 : List ℕ := [1, 5, 6, 15, 18, 20, 23]
def RL_lit_2_6 : List (ℕ × ℕ) := [(327690, 3), (3145731, 3), (11534699, 6), (360811, 6), (11895136, 5)]
def bz_lit_2_6 : List ℕ := [11, 352, 360448, 11534336, 1081377, 2162754, 8651016, 0, 11895147]
def EJ_2_6 := exN 11895147 9732194 ones_lit_2_6 2162953 RL_lit_2_6 0
  ((jobs0N ones_lit_2_6 2162953 11895147 RL_lit_2_6 bz_lit_2_6 7).filter
    fun j => !(skipJ 11895147 9732194 ones_lit_2_6 2162953 RL_lit_2_6 j))
def ones_lit_3_0 : List ℕ := [1, 10, 11, 15, 18, 20, 23]
def RL_lit_3_0 : List (ℕ × ℕ) := [(28339227, 7), (912411, 7), (11906059, 7)]
def bz_lit_3_0 : List ℕ := [27, 27648, 884736, 28311552, 1082369, 2164738, 8658952, 17317904, 0, 29223963]
def JL_3_0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_3_0 19488793 29223963 RL_lit_3_0 bz_lit_3_0 8).filter
    fun j => !(skipJ 29223963 9735170 ones_lit_3_0 19488793 RL_lit_3_0 j)
def JL_3_0_g0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 1, [27, 27648, 1082369, 2164738, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_0.map fun _ => 0))]
def JL_3_0_g1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 2, [27, 27648, 1082369, 2164738, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_0.map fun _ => 0)), (7, 3, [27, 27648, 1082369, 2164738, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_0.map fun _ => 0))]
def JL_3_0_lit : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (JL_3_0_g0 ++ JL_3_0_g1)
set_option maxHeartbeats 0 in
theorem JL_3_0_eq : JL_3_0 = JL_3_0_lit := eq_of_jobsEq (by decide +kernel)
def ones_lit_3_1 : List ℕ := [1, 5, 6, 15, 18, 20, 23]
def RL_lit_3_1 : List (ℕ × ℕ) := [(15729135, 7), (492015, 7), (11895147, 7)]
def bz_lit_3_1 : List ℕ := [15, 480, 491520, 15728640, 1081377, 2162754, 4325508, 8651016, 0, 16220655]
def JL_3_1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_3_1 6488461 16220655 RL_lit_3_1 bz_lit_3_1 8).filter
    fun j => !(skipJ 16220655 9732194 ones_lit_3_1 6488461 RL_lit_3_1 j)
def JL_3_1_g0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 1, [15, 480, 1081377, 2162754, 8651016], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_1.map fun _ => 0))]
def JL_3_1_g1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 2, [15, 480, 1081377, 2162754, 8651016], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_1.map fun _ => 0)), (7, 3, [15, 480, 1081377, 2162754, 8651016], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_1.map fun _ => 0))]
def JL_3_1_lit : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (JL_3_1_g0 ++ JL_3_1_g1)
set_option maxHeartbeats 0 in
theorem JL_3_1_eq : JL_3_1 = JL_3_1_lit := eq_of_jobsEq (by decide +kernel)
def mm_lit : ℕ := 33554431
def zers_lit_r : ℕ := 23815069
def ones_lit_r : List ℕ := [1, 5, 6, 10, 11, 12, 15, 18, 20, 23]
def RR_lit_r : List (ℕ × ℕ) := [(327690, 3), (337920, 3), (10485770, 3), (3145731, 3), (10486080, 3), (328000, 3), (12595200, 3), (10496000, 3), (98307, 3), (26240025, 4), (844825, 4), (820025, 4), (426413, 4), (13631917, 4), (19942419, 5), (642067, 5), (623219, 5), (371723, 6), (14694414, 6), (11534699, 6), (11545611, 6), (229607, 5), (360811, 6), (7340263, 5), (11906048, 5), (11895136, 5), (28339227, 7), (885627, 7), (912411, 7), (15729135, 7), (492015, 7), (11906059, 7), (11895147, 7), (29223963, 8), (16220655, 8)]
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
theorem item_e_0_0 : EJ_0_0.all (sJ 327690 262146 ones_lit_0_0 65544 RL_lit_0_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_1 : EJ_0_1.all (sJ 337920 264192 ones_lit_0_1 73728 RL_lit_0_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_2 : EJ_0_2.all (sJ 10485770 8388610 ones_lit_0_2 2097160 RL_lit_0_2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_3 : EJ_0_3.all (sJ 3145731 1048578 ones_lit_0_3 2097153 RL_lit_0_3) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_4 : EJ_0_4.all (sJ 10486080 8388672 ones_lit_0_4 2097408 RL_lit_0_4) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_5 : EJ_0_5.all (sJ 328000 262208 ones_lit_0_5 65792 RL_lit_0_5) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_6 : EJ_0_6.all (sJ 12595200 8392704 ones_lit_0_6 4202496 RL_lit_0_6) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_7 : EJ_0_7.all (sJ 10496000 8390656 ones_lit_0_7 2105344 RL_lit_0_7) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_8 : EJ_0_8.all (sJ 98307 32770 ones_lit_0_8 65537 RL_lit_0_8) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_9 : EJ_0_9.all (sJ 26240025 9438208 ones_lit_0_9 16801817 RL_lit_0_9) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_10 : EJ_0_10.all (sJ 844825 295936 ones_lit_0_10 548889 RL_lit_0_10) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_11 : EJ_0_11.all (sJ 820025 294944 ones_lit_0_11 525081 RL_lit_0_11) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_12 : EJ_0_12.all (sJ 426413 294944 ones_lit_0_12 131469 RL_lit_0_12) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_13 : EJ_0_13.all (sJ 13631917 9437216 ones_lit_0_13 4194701 RL_lit_0_13) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_0 : EJ_1_0.all (sJ 19942419 1051650 ones_lit_1_0 18890769 RL_lit_1_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_1 : EJ_1_1.all (sJ 642067 35842 ones_lit_1_1 606225 RL_lit_1_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_2 : EJ_1_2.all (sJ 623219 32866 ones_lit_1_2 590353 RL_lit_1_2) = true := by decide +kernel

def TR_item_e_1_3 : List ℕ := [7289831662405824,346454876260869363,7290222913898593,7440125192865889,14427921869586243,10897566180977809,346417417697651858,353556829533049537,346418869402985570,79203747843717122,353632749646238208,79240528073687280,14504510166764352,7289130058877760,79202653714621537,189056433452544,678182132683064830,188281829376010,18222602276666979,346275591950186787,353557608426773044,353568717325910257,7327018646198836,349911538692784225,346458383561373744,14503723374478366,349986663014695105,371555945204184624,115460893785600,115272173474496049,371528173438912336,7327403953574448,115571056744866913,115310008000493809,115311972200260704,7289831548431168,1200882266210451,371518373943687361,115571163633380451,14503364441068368,530259512269105248,10933956559508019,350137744711759920,347470863088462945,3644627285173395,14503727239902817,678220495249056867,14579255428300801,7289048777656465,21904695344056417,353632753172349118,14504893307790434,7364976453992642,10896779429913601,21867924755948643,7440520563237985,353631207916353121,7289056972528129,25324970544414865,7404114172299456,187878348638448,14580853599937827,14505301121974320,7364201423062897,189060680632418,18262550656992382,346530028992510288,18074668445950900,346530012685056048,14690822701999298,7364976243425571,7289835611858210,86426733511227073,368023758916396141,375350388307061905,360808314003362691,10823583433568064,353556462701606689,151867244003425,21754416807659617,357314066881132323,353641448570573091,18112628050771776,7402157449445616,349913887096227938,21868691547801936,7441686632457553,21756377991343203,94605778909228369,21869282608063585,21792780009469681,353709100510428770,10822516131304082,346418086475769172,25436505458469890,678146149524478466,353669563048054287,14691687885771312,79204525164038978,21830751927945024,21879776041647936,79202653716409635,14578170596526912,364490027328817346,825051428997171,21869474175535298,14578170599559459,825027643316738,350212098104820766,116623099566374642,79202992561454691,526802279243811648,364303694462782274,349951854925016257,227798996813713,14616827628807459,115272454906792227,116322508260463216,79202653756218000,353706348542639712,7439750037826755,346427552782025042,368135709673167362,14277518221667427,7329356683623949,14287694073799777,265379609373997,349961630817217680,678219338320459873,353707514570273002,679091681108441379,349914258947194090,21869494433331024,79215218607030051,25401273161278765,349913891001908809,21904722570018913,350112034465445523,11083980929831523,349913891182021489,368022209667591457,353708684630065488,7374450660950306,148724236648272,21869865427903728,364527954475660800,79203758756087904,347252473960634880,21719204854557843,18261356178322946,21717615046349040,360770725279544929,75939823794049,368134515236634722,350175308489151361,353631203712516193,21793542548825281,357200567043674114,678183713575690754,14693949699213322,14578170641104994,25250209021504320,364604281724888257,353707901661284545,14278293208802305,21755586869240941,23067888625483924,7289852089623649,25474860433525298,3909883441130641,14503719171097630,825035977930947,22466723348330594,22842462365024446,7291388980905794,7222489989710878,678191614366012606,1549294857234,94680824889489602,7222489989737473,7439460323918878,1200758605885249,14427807728864067,21717639592003681,29470]
set_option maxHeartbeats 0 in
theorem item_e_1_3_chk : chkJobsTN 371723 297986 ones_lit_1_3 73737 RL_lit_1_3 false EJ_1_3 (decR (unp9 TR_item_e_1_3)) = true := by decide +kernel
theorem item_e_1_3 : EJ_1_3.all (sJ 371723 297986 ones_lit_1_3 73737 RL_lit_1_3) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_3_chk

def TR_item_e_1_4 : List ℕ := [14580437716519104,21867129852512496,7440520563237985,14579663069537377,7289831621712386,360770741629903969,7289843681544289,7439342266976448,7326629432243905,14578093308119377,14615669929190497,15403132460934338,353632765192391902,7440137509262114,346493231266070211,10822582465270466,3759614245325042,346342933742340193,14617227290167297,14579654872449072,7328186711387233,160507789073273086,3647264040442370,360807527042380990,11047068925535330,3797549503423539,14466941701717246,350100171133756656,10971920270734896,7289831534114307,18036321425925362,14542102840854672,14578497001640738,349875618423570674,346418861162112146,14618009962580112,368098911903762672,3683666482820350,14540529171539041,7366170932536465,244204314015841,7289456590536386,357164564176807010,346419831200818418,7215852855956065,10822417524837598,346419256830211777,152391983216412866,371779051684821118,14579664000732382,353632765277334722,678108165219247106,371607313555834859,353633556103908574,14579664000732382,678266653286458562,25265170895358156,679693620991459153,3872722916240363,18149617546753538,18036716838769155,16015208113096994,678108952222898832,15403515685670891,14578089399784273,14504909659914337,151640539940791440,678107781992761537,14579664004233409,678182139989959874,679685794262858977,3872722745477089,681789096038615233,14579650965022955,14279079832012897,3796783096020501,347846587036923070,7291494642373491,94756068575138305,349911538567272670,14588362766766912,7329352691414206,349890399876925249,15403122185191250,10971928170538177,7290628603403088,14578089315752784,371516428207526448,349875618423575282,678258067622086706,678107382503915713,16230107825769708,150301897855824,14616049202675810,350137908447238801,360846254929065986,14504518362876146,151871490307680,678294082507622594,14580058654469099,153293736496711872,3871693292774544,346342933659617475,11049017837055075,7289835611858209,14504510126863969,360920240210921662,353594418170199553,10822435698180289,7214686788086833,11086618535313409,349911522555674112,371555945204203347,14576532035291326,371781383565625534,346494022390333538,14278678100785155,14580445824695810,14576532035733794,678108960460237923,93631146865146145,678258079937616386,371554379858884801,351828492095624019,346304967910841235,14277893760695856,18187405825425506,681715121266575168,7440120990351553,7289835611862531,25250216917612129,7448711193446590,364304477040450145,7289930311456894,94680923741945953,14576540108498017,371780600807835838,8200155412150273,364565155769173827,346418836828342273,14279083739007123,7254236651770370,94680820889187843,21773981717549569,346380106415519280,349884219333745392,7254207987632641,21793151299101842,10821642836714592,7327408197225598,14279075839190017,371517214831630850,14578093309003968,10972315599971426,353557237218522626,14504110594242243,7365751056746497,21793558519208450,189448066713842,7365768210888194,681865806388253282,21793155165407436,7364972418287858,678182523216021600,371516436489545953,371516807483689056,7327004378259314,678294074269408080,10858815677113655,681750744897955009,7290218796328247,10858432462672704,93630775690119408,7214695023209570,7365856630524097,678258947843381374,678107166552705217,7305494588836151,22620118385904862,14277518478232798,7365946321520738,76816094746750,7374345001105534,7364984518803649,678182922748625088,14278301317417153,14578872071758946,151962112051390,153293828053618942,26497863934]
set_option maxHeartbeats 0 in
theorem item_e_1_4_chk : chkJobsTN 14694414 8394754 ones_lit_1_4 6299660 RL_lit_1_4 false EJ_1_4 (decR (unp9 TR_item_e_1_4)) = true := by decide +kernel
theorem item_e_1_4 : EJ_1_4.all (sJ 14694414 8394754 ones_lit_1_4 6299660 RL_lit_1_4) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_4_chk

def TR_item_e_1_5 : List ℕ := [7289831747349792,346530029248226643,7290222913907809,7364980445055073,21641858428105538,10898348939652241,346492603214088338,353556829618868929,346494805148132451,43134269319198723,353708676727165440,43171049124495696,21719188799280960,7289089290196800,43133133996794977,264201181263360,678182132258438110,263426577186821,25436497641822818,346271678156814530,353558391184562740,353572671883493713,7327018647092788,349911546846511201,346533528729434160,21717619164316222,349986663014695201,371555945204184624,115460893785600,151341693192322609,371532087227860821,7327403953574448,151640535694058593,151379486525012305,151381451063632992,7289831552900928,1576647198572691,371517590756800801,151640601389254754,21717260230906704,530259512269105248,10933956559508019,350137745140856880,347846586826632289,3644586091865235,21717623029741153,678220495333991522,21868296050884609,7289048777656465,14615655231089761,353708680677949630,14505676065580131,7364976369942722,10896779429913601,14578892372026466,7365375815427169,353706344424617569,7289056972528129,18111074753691793,7479258920119584,263023182277968,21869111293977794,21718422392684592,7439346170873713,264205513387107,25475655535359646,346454876090972400,25288564320723892,346454867937245232,21829565590299939,7440120991236290,7289835611858115,50353300003567297,368023758916396136,375274452561905809,360808305934570370,10822800671308608,353556462615787297,152650001793121,14540521017830497,357314066881132322,353712638760800450,25325741087290176,7477302111437040,349913895249070179,14580433767057648,7365759212676337,14542482116560994,58160535027665137,14581024742384737,14578892374243057,353633172919893603,10823257695785618,346493231222695156,18222609753556994,678146141370751491,353744699556328436,21830397734490672,43135828972590915,14692000890341184,14594690066051904,43133133997689026,21867170365495104,364490027329711395,449319450405939,14579650880105763,21867170367688898,449303479589379,350212097680147006,153068310494166770,43133513612253794,526877415752914752,364304477301036867,349951072083167425,151879728980881,21905868166456514,151341933856877762,152016263469716085,43133134038400656,353631211948555872,7364605289122082,346498742973137138,368061339529419267,14277518221658210,7329356683623944,14283780284851297,190226622007496,349965544606156944,678219337891362913,353632369821567749,678712043151341762,349914258518096645,14579662984165200,43149694215412514,18186594613650632,349913882848181833,14615673878642785,350115989023028883,11084021698466402,349913882938890097,368022201513855169,353632757038645488,7445640850292931,148724152589136,14580042132464976,364527954474776064,43134279806905440,346872836347697664,14504518152308883,25475252053095939,14503719256510704,360770725279544929,75939822909313,368059370488823907,350175308064478081,353706356614053985,14655574264587553,357200567128608771,678182938972512771,21832708895861765,21867170410119267,18037095989501760,364605064397743393,353633539671263521,14278293293736961,14541691078517864,23443620433330324,7289843935896673,18260964648110642,3909100683340945,21717614960935486,449311809779906,22090999180179555,23218177950351550,7290606223116099,7218576201646654,678187659808383166,1549295732759,58235622196820163,7218576201664513,7364356344742462,1576482344893249,21641703514232642,14503735563512929,29950]
set_option maxHeartbeats 0 in
theorem item_e_1_5_chk : chkJobsTN 11534699 9437282 ones_lit_1_5 2097417 RL_lit_1_5 false EJ_1_5 (decR (unp9 TR_item_e_1_5)) = true := by decide +kernel
theorem item_e_1_5 : EJ_1_5.all (sJ 11534699 9437282 ones_lit_1_5 2097417 RL_lit_1_5) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_5_chk

def TR_item_e_1_6 : List ℕ := [7289831747349792,346530029248226643,7290222913907809,7364980445055073,21641858428105538,10898348939652241,346492603214088338,353556829618868929,346494805148132451,79203748268390403,353708677151838720,79240528073687376,21719188799327040,7289130058877760,79202653714621537,264201181263360,678182132683111390,263426577186826,25436498066496098,346275591950186690,353558391184562740,353572671883493713,7327018647092788,349911546846511201,346533528733857840,21717619164316702,349986663014695201,371555945204184624,115460893785600,151341693192322609,371532087227860821,7327403953574448,151640535694058593,151379486949685585,151381451063632992,7289831552900928,1576647198572691,371517591185897761,151640642582562914,21717260230906704,530259512269105248,10933956559508019,350137745140856880,347846586826632289,3644627285173395,21717623029741153,678220495333991522,21868296050884609,7289048777656465,14615655231089761,353708680677949630,14505676065580131,7364976369942722,10896779429913601,14578892372026466,7365375815427169,353706344424617569,7289056972528129,18111074753691793,7479258920119584,263023182277968,21869111293977794,21718422392684592,7439346170873713,264205513387107,25475655535360126,346454876090972400,25288564320723892,346454867937245232,21829565590299939,7440120991236290,7289835611858115,86426733510342337,368023758916396141,375274452561905809,360808305934570370,10822800675778368,353556462615787297,152650001793121,14540521017830497,357314066881132322,353716593318383810,25325741087290176,7477302111437040,349913895249070179,14580433767057648,7365759212676337,14542482116560994,94605778909219057,14581024742384737,14578892374243057,353633172919893603,10823298889093778,346493231222695156,18222609753556994,678146141370751491,353744699556328436,21830438927798832,79205307921828675,14692000890341184,14594690066051904,79202653715515586,21867211134176064,364490027329711395,825043189460019,14579650880105763,21867211136323778,825027643316739,350212098104820766,153068310494166770,79202992561445474,526877415752960832,364304477305506627,349951072083167425,151879728980881,21905868166456514,151341933856877762,152391987208770165,79202653756227216,353631211948555872,7364605289122082,346502697530720498,368061339529419267,14277518221658210,7329356683623949,14287694073799777,190226622007501,349965544606156944,678219338320459873,353632369821568234,679091681108441282,349914258947194090,14579662984165200,79219173164604194,18186594613650637,349913882848181833,14615673878642785,350115989023028883,11084021698466402,349913882943359857,368022201513855169,353632757038645488,7449595407876291,148724152589136,14580042132464976,364527954474776064,79203758756097120,347252473875700224,14504518152308883,25475252053095939,14503719256510704,360770725279544929,75939822909313,368059370488823907,350175308489151361,353706356614053985,14655574264587553,357200567128608771,678182938972512771,21832708895861770,21867211178754147,18037095989501760,364605064397743393,353633539671263521,14278293293736961,14541691078517869,23443620433330324,7289843935896673,18260964648110642,3909100683340945,21717614960935966,825035977930946,22466723348330595,23218177950351550,7290606223116099,7222489990595614,678191614366012606,1549295732759,94680824889489603,7222489990612993,7364356344742942,1576482344939329,21641703518702402,14503735563512929,29950]
set_option maxHeartbeats 0 in
theorem item_e_1_6_chk : chkJobsTN 11545611 9440258 ones_lit_1_6 2105353 RL_lit_1_6 false EJ_1_6 (decR (unp9 TR_item_e_1_6)) = true := by decide +kernel
theorem item_e_1_6 : EJ_1_6.all (sJ 11545611 9440258 ones_lit_1_6 2105353 RL_lit_1_6) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_6_chk

set_option maxHeartbeats 0 in
theorem item_e_1_7 : EJ_1_7.all (sJ 229607 32866 ones_lit_1_7 196741 RL_lit_1_7) = true := by decide +kernel

def TR_item_e_1_8 : List ℕ := [7289831662405824,346454876260869363,7290222913898593,7440125192865889,14427921869586243,10897566180977809,346417417697651858,353556829533049537,346418869402985570,43134268894525442,353632749221564928,43171049124495600,14504510166718272,7289089290196800,43133133996794977,189056433452544,678182132258391550,188281829376005,18222601851993699,346271678156814627,353557608426773044,353568717325910257,7327018646198836,349911538692784225,346458383556950064,14503723374477886,349986663014695105,371555945204184624,115460893785600,115272173474496049,371528173438912336,7327403953574448,115571056744866913,115310007575820529,115311972200260704,7289831548431168,1200882266210451,371518373514590401,115571122440072291,14503364441068368,530259512269105248,10933956559508019,350137744711759920,347470863088462945,3644586091865235,14503727239902817,678220495249056867,14579255428300801,7289048777656465,21904695344056417,353632753172349118,14504893307790434,7364976453992642,10896779429913601,21867924755948643,7440520563237985,353631207916353121,7289056972528129,25324970544414865,7404114172299456,187878348638448,14580853599937827,14505301121974320,7364201423062897,189060680632418,18262550656991902,346530028992510288,18074668445950900,346530012685056048,14690822701999298,7364976243425571,7289835611858210,50353300004452033,368023758916396136,375350388307061905,360808314003362691,10823583429098304,353556462701606689,151867244003425,21754416807659617,357314066881132323,353637494012989731,18112628050771776,7402157449445616,349913887096227938,21868691547801936,7441686632457553,21756377991343203,58160535027674449,21869282608063585,21792780009469681,353709100510428770,10822474937995922,346418086475769172,25436505458469890,678146149524478466,353669563048054287,14691646692463152,43135046214801218,21830751927945024,21879776041647936,43133133998583075,14578129827845952,364490027328817346,449327689943091,21869474175535298,14578129830924579,449303479589378,350212097680147006,116623099566374642,43133513612263011,526802279243765568,364303694458312514,349951854925016257,227798996813713,14616827628807459,115272454906792227,115946784521409136,43133134038391440,353706348542639712,7439750037826755,346423598224441682,368135709673167362,14277518221667427,7329356683623944,14283780284851297,265379609373992,349961630817217680,678219337891362913,353707514570272517,678712043151341859,349914258518096645,21869494433331024,43145739657838371,25401273161278760,349913891001908809,21904722570018913,350112034465445523,11083980929831523,349913891177551729,368022209667591457,353708684630065488,7370496103366946,148724236648272,21869865427903728,364527954475660800,43134279806896224,346872836432632320,21719204854557843,18261356178322946,21717615046349040,360770725279544929,75939823794049,368134515236634722,350175308064478081,353631203712516193,21793542548825281,357200567043674114,678183713575690754,14693949699213317,14578129872470114,25250209021504320,364604281724888257,353707901661284545,14278293208802305,21755586869240936,23067888625483924,7289852089623649,25474860433525298,3909883441130641,14503719171097150,449311809779907,22090999180179554,22842462365024446,7291388980905794,7218576200761918,678187659808383166,1549294857234,58235622196820162,7218576200788993,7439460323918398,1200758605839169,14427807724394307,21717639592003681,29470]
set_option maxHeartbeats 0 in
theorem item_e_1_8_chk : chkJobsTN 360811 295010 ones_lit_1_8 65801 RL_lit_1_8 false EJ_1_8 (decR (unp9 TR_item_e_1_8)) = true := by decide +kernel
theorem item_e_1_8 : EJ_1_8.all (sJ 360811 295010 ones_lit_1_8 65801 RL_lit_1_8) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_8_chk

set_option maxHeartbeats 0 in
theorem item_e_1_9 : EJ_1_9.all (sJ 7340263 1048674 ones_lit_1_9 6291589 RL_lit_1_9) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_10 : EJ_1_10.all (sJ 11906048 9735168 ones_lit_1_10 2170880 RL_lit_1_10) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_11 : EJ_1_11.all (sJ 11895136 9732192 ones_lit_1_11 2162944 RL_lit_1_11) = true := by decide +kernel

def tc_e_2_0_0 : List ℕ := [3692464025296704,375310871140959262,1801908644673169,350213287788086302,1802304015955198,79241310979213873,357104295648188928,357313446944856627,14277673142475312,173021201878763733,349876489643030307,346283423722665214,95582558074369538,678108165429385777,349950673503369239,364340504368449790,360711215219149054,346283423937206833,18072703357033250,172983404980555970,173022742935392448,350024430865282659,371666093730886466,364304281180239506,678333987037629314,18073518812873015,346454860714735153,375274456681678992,23444019965260608,18072338346791571,21679286241293566,14671995721168899,364339721906606594,1576474276064258,357125829981762814,346492831901990449,1576490753843955,25440023878341121,14277673207056578,173023933462673109,347262653718001165,364565147955190320,172983380519375088,360711215302768227,364340504623274544,357126198510556034,3719681581768561,187878304396801,678143948864616574,357126596537333780,375274831582791646,14277591623780160,79241315077781109,375274831581467232,369488274237716354,14315465921808192,149127717376533,368075428829024450,681977333065577662,681751115902236682,825430618425313,375274831581021214,349987847013513265,86416480410582626,353632920959462613,825027643298449,79202653758411313,357203706270128640,8793484744900754,681751678667784432,681750732755395594,349912702256855050,151875737049745,14579818836785278,825027643335600,357426947965843582,681826824264946321,79202653758869483,364416415523274336,152391983977271953,349988619833068080,346531570977673779,16015212274438994,355068310192229232,681864615858304611,79202653756215275,14277897711019104,353489491808506485,678145753898832387,355068310201841674,152391987164528880,152391983977751426,360703387640821393,79202653715962416,364393417741774656,681750725446144657,371817798112493578,3719693767044144,14436389812369534,360703387642599938,21682407252003696,79202971964800657,346418094795397632,681826652952187537,360920627686361098,14580430281183892,681829029043011120,79204541474073610,678145753898827872,349911526344505354,225830041141442,346342534209700894,14277905864759856,825418175500917,681826260938683582,14579663069998090,172983299046691060,347846586843082573,148750478341969,357201765642392112,364339702254389904,357200982928410864,14578170661034545,346455255368468734,378843828081232704,86455997414258736,678114802352153205,357201753282637076,101894724747366961,349949180118583440,378843812536324848,364376971656253680,79240537884506161,14616048926389056,364320694632287092,3720068757080259,14436385735325185,3909112830743426,678145513530848446,357126589232953364,375274831581142270,86426831353383744,357352024136398869,349911518349194494,681826272999690434,14616065255326955,151640539943915764,357104295648267072,14315466135453744,678146924170105344,347846590943732746,7477306017117744,678146924127384432,14594535172493281,148750478332752,350137123821310512,21867292716908832,346268547138931248,349987849637681712,8793484746670224,681751678667784432,681750732755414327,21680460126664724,10860764500164144,349876714039935216,357351272379779038,14277518563627202,378881400473634645,151343103916892020,678341015277013845,357354396870950881,350139720742654609,349911546721873728,681865007319498289,353746419989151745,346532748258714768,681865178547732624,346379723453085716,346380116351957040,346380123020260606,14277527562687024,678144172246553109,678350412830363617,86454452317107169,1576494615679501,678116469635969856,148830146604001,1576581119531134,86419003777275934,79219173166350541,14277697615235917,86433093434400576,347846588609771533,346492827911831184,347846586869956944,349911534669990771,149119435818865,7477302195081410,681750724681732609,346304965743683819,368152893524049744,3722812525310833,151380305591090691,94680837152861472,86416855480677889,94605843374613517,346419248421676034,346380131129283458,7327014229555249,25490523561910128,371553601048837920,14579663070885118,679685799403215746,371554389626370058,349911917723404944,357352837939611888,14594535191075376,360883055099216926,371628366794311488,14315475775961136,678340236765427317,349989406700912938,148736211522099,349876391799638160,371628521694761520,349965544606617840,347252474775882385,357128158041557328,94680828957966432,375274831581499586,678106293766032192,14278285955710964,86416476138620749,79202735262600013,15414050363259085,679091681796765888,678107753474145514,986259622313975,825199720586494,14429463261807646,679700665726629118,153068311253680426,1576499582141470,21790412282069182,151351787463405694,86426725354850112,79212756182344717,679092462922254157,1576500686310635,94605843374606302,79202735589087262,14287767459323725,79219173164774229,679700665651507021,678258077348837377,94605673760770282,825199975270366,14427807720036478,152392156055075806,825133641303070,152392091080063102,86417242908328126,14594616675348301,23218177868172098,94605844988484862,94605698476202014,94680816894344158,7215445167954046,86426725354832062,14280045888605005,172984000475547456,14594616675348301,1596809756067650,86417414136715294,94605672251603157,678266767267625950,21790584614506487,151343104085851390,94605673783081155,148830911034622,86416631052438338,151343087776450381,1801910468561088,79204129876400158,172983299000398656,86426733508577101,678106220382406477,679693620744568820,22466731502057473,14287767456448702,95582561855256672,678258858154051394,1576645584814388,678107769928603774,679703013846892513,1576499764377610,14277673145327424,79204146034201440,14287767456641869,678331728028163904,825198106705940,152391983977461886,14429464111154206,825199975463038,22541885325538558,825199975297150,148725761929246,22541883456947230,679092462752559936,7215444999714836,14279866496900350,679092463028385987,148724148152555,14578097554584766,172983404980269890,14427881102592213,94605844988484862,148726016825374,94680923742141694,172993580831443776,151358131081654093,79202653732417365,14277518221740877,679092463858268256,679703014942195691,151640536680512746,1576581119412190,94680817658756350,679091679994770243,679091680015792151,679700665573521431,679700665556711425,94680923741956331,148724148335806,679092462752384833,148830995940587,93929377487680702,148896225876094,148830911004862,151341695101110238,679693620838385472,94680816747264023,678197803045747966,1594461311909089,678256689260196674,679700666680326154,679092462754117642,678124975238167786,679092462754117655,94680816727799809]
def tc_e_2_0_1 : List ℕ := [678181365131083966,14429340789554423,152392091080063102,152392156055075806,825133641303070,86417242908328126,14594616675348301,679693620906510338,678258077368301879,678258059265718282,678340234318657847,678340232526184436,22541858829416468,22541883456947230,151358155542917952,79202653713828693,79205107988302659,151341693149573955,151341538228586325,678107753537881941,678341017068484897,14277527562691883,14277591605200704,7305576128851779,14277518224404289,79205010143578965,151341693149398851,8801312289601557,1576499582334142,678273127173605184,22466739558493163,678350408537799646,679101856015731959,678114798282751988,679091681796766945,678107753474145514,986259622313975,94605778909395934,148724148144094,14277609100073086,8200154393947968,148830911034622,79205107997150018,151341693149573965,151341538228586325,151343110125849429,151358155535867712,172983380530498368,678122627636312085,678107753471491306,679693620744568823,678114799398402058,1576499764378849,678331728028163904,79204912634069012,7230317481096013,678181365132090622,1576482427994113,7289994691805374,152392090060774654,94605672146337982,153068287556911294,172984799605377218,86417414136603669,678256664810425173,678181365131084087,16022252891585771,14294135519182078,678258075752128323,14277675349002551,347252473705812597,367917283474002576,1576873935622897,353482442952671422,14616045000198288,16024601165419251,357352813432507248,354466369473071664,350024251483307665,362274378405820464,360703387639922832,153293720233038483,79205108028922562,22542254582036259,86418905931108912,151379489921978901,681826289274915648,346342158798077953,18072328368739009,4994]
def TR_item_e_2_0 : List ℕ := [tc_e_2_0_0,tc_e_2_0_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_0_chk : chkJobsTN 28339227 9440258 ones_lit_2_0 18898969 RL_lit_2_0 false EJ_2_0 (decR (unp9 TR_item_e_2_0)) = true := by decide +kernel
theorem item_e_2_0 : EJ_2_0.all (sJ 28339227 9440258 ones_lit_2_0 18898969 RL_lit_2_0) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_0_chk

def tc_e_2_1_0 : List ℕ := [3688509463243584,375310871140958782,1426184905619089,350213287788085822,1426580276900638,43171832025598513,357100381859240448,357313406176221747,14277632373840432,136951722929572048,349876448874395427,346279509933716254,59137355386123778,678108165429385777,349950673074272274,364340504368449310,360707301430200094,346279510148258353,18072703357033250,136913885262729410,136953263986200768,350024390096647779,371666052962205506,364304240411604626,678333987033205634,18073518812873010,346454860290061873,375274456681678992,23068296226160448,18072337922118291,21679285816619806,14668081927796739,364339721906606594,1200750537010178,357125829981762334,346492831901990449,1200767014789875,25440023878341121,14277632438421698,136954454513481424,346883016189998600,364565147955190320,136913860801548528,360707301513819747,364340504623274544,357126198085882754,3719681581722481,187878304396801,678143907671261854,357126596532910095,375274831582791166,14277550850721600,43171836128589424,375274831581467232,369112550498662274,14315465921808192,149127717376528,368071515040075970,681977333065531582,681751115897812997,449706879370753,375274831581020734,349987846584416305,50347001461390946,353632879766154448,449303479571089,43133134040584753,357203706270128640,8417761005846674,681751637899149552,681750732755395589,349912701832181765,151875737049745,14579777643430558,449303479608240,357426906772488862,681826783071638161,43133134041042438,364416415523274336,115946780864352913,349988619828644400,346531570553000499,15635574746436434,354688672664180592,681864615858304611,43133134038388230,14277897711019104,353485578019558000,678145753898832387,354688672669415429,115946784476283120,115946780864832386,360699473851872913,43133133998135856,364389463179721536,681750725021471377,371817798112493573,3719693767044144,14432476023374494,360699473853651458,21682407251957616,43133493015608977,346418094795397632,681826652527514257,360920627686361093,14580429856510612,681829029043011120,43135062524881925,678145753898827872,349911526340081669,225830041141442,346342534209700414,14277905864759856,449694436446832,681826260938637502,14579663069998085,136913779328864500,347470863099558728,148750053668689,357201765642392112,364339701825292944,357200982928410864,14578129892399665,346455255368468254,378843828081186624,50386518460643376,678110888563204720,357201753282636591,65449522059121201,349949139349948560,378843812111651568,364376930887618800,43171058510641201,14616048921919296,364316740074657652,3720068757080259,14432471946376705,3909112830743426,678145472762167486,357126588803856399,375274831581095710,50353397846562624,357352023711725584,349911518349194014,681826272999690434,14616065255326470,115571060994724084,357100381859272512,14315466135453744,678146924170105344,347470867204678661,7477306017117744,678146924127338352,14590621383544321,148750053659472,350137083052675632,21867251948273952,346268547134507568,349987849637681712,8417761007616144,681751637899149552,681750732755414322,21680459701991439,10860764500164144,349876714039935216,357351272379778558,14277518563627202,378881400469210960,115273624967654260,678337101488019280,357354396446277121,350139720742654609,349911546721827648,681865007319498289,353746379220516865,346532748258714768,681865137779097744,346379723448662031,346380115927283760,346380123020260126,14277527138013744,678144172246553104,678346499041414657,50384973367915009,1200770876625416,678112515073916736,148789377968641,1200816187122334,50349484059402814,43145739659575496,14277656842131272,50359659923155776,347470864446044168,346492827911831184,347470863130902864,349911534665521011,149119435818865,7477302195081410,681750724681732609,346304965743683334,368148979735101264,3722812525264753,115310826641899011,58235634464615712,50347376531486209,58160599917732872,346419248421676034,346380131129283458,7327013804881969,25486609772915568,371553601048837920,14579663070884638,679310075664161666,371554389201696773,349911917718981264,357352837939611888,14590621402126896,360883055099216446,371628366789887808,14315475351287856,678336322976478832,349989406700912933,148736211522099,349876351031003280,371628480926126640,349961630817669360,346872836818782865,357128158041557328,58235626269720672,375274831581499586,678106252997351232,14278285526613519,50346997185005384,43133215540303688,15034412830832840,678712043839666368,678107753469721349,606621665213970,449434788177694,14429422493172286,679321028198626078,116623108140761381,1200775418413630,21790411857395902,115278353956630174,50353291848075072,43139363444204552,678712825394251592,1200776522582790,58160599917725182,43133215871214142,14283812901694280,43145739657953104,679321028119034696,678258076924164097,58160470647850757,449435042907646,14427807719989918,115946912173475326,449368708940350,115946847198462622,50347763959136446,14590662113295176,22842454129071938,58160601106884382,58160495363236414,58235614206051838,7215445167907486,50353291848057022,14280005115500360,136914521521932096,14590662113295176,1217172228065090,50347894418842174,58160469558933712,678262812709996030,21790543421197842,115273625136613150,58160470665738435,148789717725982,50347111330142018,115273608827258696,1426186304833728,43134650927161918,136913779278102336,50353300001802056,678106220382406472,679313983212142095,22091007333906433,14283812898865342,59137359167010912,678258858154051394,1200881077125423,678107769928557214,679323376314465793,1200775596226565,14277632376646464,43134667080586080,14283812899012424,678331687255059264,449433599016975,115946780864496286,14429422917845566,449435043054238,22166161161810718,449435042934430,148725337255486,22166159717892670,678712825224511296,7215444999714831,14279866496853790,678712825495959747,148724148152070,14578097554538686,136913885262397250,14427840333957328,58160601106884382,148725592105534,58235679860541214,136920147324622656,115284697570409288,43133134010121040,14277518221694792,678712825905592416,679323376985095686,115571057302223621,1200816187049470,58235614545790750,678712042466721603,678712042483365906,679321028041095186,679321028028708865,58235679860401926,148724148289726,678712825224382273,148789802631942,57859898538442942,148855032521374,148789717696702,115272174958609918,679313983305959232,58235614054594578,678193889256752926,1214823783906049,678256648491515714,679321028723226629,678712825226115077,678121061020121861,678712825226115090,58235614039554049]
def tc_e_2_1_1 : List ℕ := [678181365131083966,14429340789553938,115946847198462622,115946912173475326,449368708940350,50347763959136446,14590662113295176,679313983378507778,678258076939204914,678258059261294597,678336320100612402,678336318732811791,22166135090362383,22166159717892670,115284722031673152,43133133995956048,43135588270430019,115272173431701315,115272059279394640,678107753537881936,678337102850439457,14277527138018598,14277550836565824,7301621571222339,14277518224358209,43135490425706320,115272173431572291,8421674757175312,1200775418560702,678269172616021824,22091015394765318,678346494748804606,678722218487728914,678110884489379343,678712043839666945,678107753469721349,606621665213970,58160535027795454,148724148143614,14277567906718366,7820516861475648,148789717725982,43135588274853698,115272173431701320,115272059279394640,115273631172187984,115284722024622912,136913860808202048,678118713422690320,678107753467067141,679313983212142098,678110885180356613,1200775596227329,678331687255059264,43135433684877327,7226403692101448,678181365132044062,1200758688940033,7289953923170494,115946846179174174,58160469458092222,116623084443992254,136915320656185538,50347894418777104,678256624037320528,678181365131084082,15642615363582726,14290180961552158,678258075747658563,14277634155694386,346872836177810032,367913369685054096,1201150196568817,353482442952671422,14616045000198288,15644963637416691,357352813432461168,354086731940645424,350024251483307665,361898654666766384,360699473850974352,116848517544792723,43135588311096002,22166530842982179,50349386213282352,115310010972787216,681826289270445888,346342158798077953,18072328368739009,4994]
def TR_item_e_2_1 : List ℕ := [tc_e_2_1_0,tc_e_2_1_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_1_chk : chkJobsTN 885627 295010 ones_lit_2_1 590617 RL_lit_2_1 false EJ_2_1 (decR (unp9 TR_item_e_2_1)) = true := by decide +kernel
theorem item_e_2_1 : EJ_2_1.all (sJ 885627 295010 ones_lit_2_1 590617 RL_lit_2_1) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_1_chk

def tc_e_2_2_0 : List ℕ := [3692423256615744,375310871140959262,1426184905619089,350213287788086302,1426580276900638,79241310974790193,357100381859240448,357313406176221747,14277632373840432,136951722929572048,349876448874395427,346279509933716254,95206834335315458,678108165429385777,349950673498945554,364340504368449310,360707301430200094,346279510148258353,18072703357033250,136913885262729410,136953263986200768,350024390096647779,371666052962205506,364304240411604626,678333987033205634,18073518812873010,346454860714735153,375274456681678992,23068296226160448,18072337922118291,21679285816619806,14668081927796739,364339721906606594,1200750537010178,357125829981762334,346492831901990449,1200767014789875,25440023878341121,14277632438421698,136954454513481424,347258739929052685,364565147955190320,136913860801548528,360707301513819747,364340504623274544,357126198085882754,3719681581722481,187878304396801,678143908095935614,357126596532910095,375274831582791166,14277591619356480,79241315077781104,375274831581467232,369112550498662274,14315465921808192,149127717376528,368071515040075970,681977333065531582,681751115902236682,825430618424833,375274831581021214,349987846588839985,86416480410582626,353632880190827728,825027643298449,79202653758411313,357203706270128640,8417761005846674,681751637899149552,681750732755395594,349912701832181770,151875737049745,14579778068104318,825027643335600,357426907197162622,681826783496311441,79202653758869003,364416415523274336,116322505028080273,349988619833068080,346531570977673779,15639488535384914,354692586453175152,681864615858304611,79202653756214795,14277897711019104,353489491808506480,678145753898832387,354692586462787594,116322508215337200,116322505028559746,360703387640821393,79202653715962416,364389503948402496,681750725446144657,371817798112493578,3719693767044144,14436389812323454,360703387642599938,21682407252003696,79202971964800657,346418094795397632,681826652952187537,360920627686361098,14580430281183892,681829029043011120,79204541474073610,678145753898827872,349911526344505354,225830041141442,346342534209700894,14277905864759856,825418175500912,681826260938637502,14579663069998090,136913820097499380,347470863099604813,148750053668689,357201765642392112,364339702254389904,357200982928410864,14578170661034545,346455255368468254,378843828081232704,86455997414258736,678114802352153200,357201753282636591,101894724747366961,349949180118583440,378843812536324848,364376971656253680,79240537459832881,14616048921919296,364316740074703732,3720068757080259,14436385735325185,3909112830743426,678145472762167486,357126589228529679,375274831581141790,86426790584748864,357352023711725584,349911518349194014,681826272999690434,14616065255326955,115571060994724084,357100381859318592,14315466135453744,678146924170105344,347470867204678666,7477306017117744,678146924127338352,14590621383544321,148750053659472,350137083052675632,21867251948273952,346268547134507568,349987849637681712,8417761007616144,681751637899149552,681750732755414322,21680459701991439,10860764500164144,349876714039935216,357351272379778558,14277518563627202,378881400469210960,115273624967654260,678341015277013840,357354396446277121,350139720742654609,349911546721873728,681865007319498289,353746379220516865,346532748258714768,681865137779097744,346379723453085711,346380115927283760,346380123020260126,14277527562687024,678144172246553104,678346499041414657,86454452317106689,1200770876625421,678116469631500096,148830146603521,1200857380477054,86418963008641054,79215218608767181,14277656846601037,86429138872347456,347470864446044173,346492827911831184,347470863130902864,349911534669990771,149119435818865,7477302195081410,681750724681732609,346304965743683819,368148979735101264,3722812525264753,115310826641899011,94680837152861472,86416855480677889,94605802605978637,346419248421676034,346380131129283458,7327013804881969,25486609772915568,371553601048837920,14579663070884638,679310075664161666,371554389201696778,349911917723404944,357352837939611888,14590621402126896,360883055099216926,371628366789887808,14315475351287856,678340236765427312,349989406700912938,148736211522099,349876391799638160,371628480926126640,349961630817669360,347252474775882385,357128158041557328,94680828957966432,375274831581499586,678106293766032192,14278285955710479,86416476134197069,79202694493965133,15414050358835405,679091681367668928,678107753469721834,986259622313490,825158527277854,14429463261807646,679321028198626078,116623108565434666,1200775843087390,21790412282069182,115282308514214014,86426725354850112,79212756182344717,679092462922254157,1200776522583275,94605802605970942,79202694820452382,14287767459277645,79215218607144784,679321028123504461,678258076924164097,94605673336097002,825158781961726,14427807720036478,116322635912529406,825133641303070,116322611706152062,86417242908328126,14590702886399821,22842454129118018,94605803795176222,94605698051528734,94680816894297598,7215445167954046,86426725354832062,14280005119970125,136914521521932096,14590702886399821,1217172228065090,86417373368080414,94605672247179472,678266767267579390,21790543421197842,115273625136613150,94605673353984195,148830911034142,86416590283803458,115273608827258701,1426186304833728,79204129876400158,136913820046737216,86426733508577101,678106220382406477,679317897005514255,22466731502057473,14287767456448702,95206838116202592,678258858154051394,1200881077125423,678107769928603774,679323376314465793,1200776025323530,14277632376646464,79204146029777760,14287767456595789,678331728023694144,825157338071055,116322505028224126,14429464111154206,825158782108798,22541884900864798,825158781988990,148725337255966,22541883456947230,679092462752513856,7215444999714831,14279866496899870,679092463023962307,148724148152555,14578097554538686,136913885262397250,14427881102592208,94605803795176222,148725592152094,94680923742095134,136924061113617216,115284697570455373,79202653727993680,14277518221740877,679092463858268256,679323377414192651,115571057731321066,1200857380357630,94680817658709790,679091679994724163,679091680011368466,679321028041095186,679321028028708865,94680923741956331,148724148289726,679092462752384833,148830995940587,93929377487634622,148855457241214,148830911004862,115272174958609918,679317897094907712,94680816742840338,678193889256752926,1214823783906529,678256648491515714,679321029147899914,679092462754117642,678121061449219306,679092462754117650,94680816727799809]
def tc_e_2_2_1 : List ℕ := [678181365131083966,14429340789554418,116322611706152062,116322635912529406,825133641303070,86417242908328126,14590702886399821,679317897167456258,678258076939204914,678258059265718282,678340233889560882,678340232526183951,22541858829416463,22541883456947230,115284722031673152,79202653713828688,79205067219667779,115272173431701315,115272059279394640,678107753537881936,678341016643811617,14277527562691883,14277591605200704,7301662339903299,14277518224404289,79205010143578960,115272173431572291,8425588550547472,1200775843233982,678269172616021824,22466739558492683,678346494748804606,679097942226783474,678114798282751503,679091681367669985,678107753469721834,986259622313490,94605778909349374,148724148143614,14277609100073086,8200154393947968,148830911034142,79205067228515138,115272173431701325,115272059279394640,115273631176657744,115284722029046592,136913860812671808,678118713422690320,678107753467067626,679317897005514258,678114799393978378,1200776025324769,678331728023694144,79204912634069007,7226403692101453,678181365132090142,1200758688940033,7289953923170494,116322611111582494,94605672146337982,116623084443992254,136915320656185538,86417373367968784,678256624041790288,678181365131084082,15642615363583211,14290180961552158,678258075747658563,14277634155694386,347252473705812592,367917283474002576,1201150196568817,353482442952671422,14616045000198288,15644963637416691,357352813432507248,354466369468647984,350024251483307665,361898654666766384,360703387639922832,116848517544792723,79205067260287682,22542254582036259,86418905931108912,115310010972787216,681826289274915648,346342158798077953,18072328368739009,4994]
def TR_item_e_2_2 : List ℕ := [tc_e_2_2_0,tc_e_2_2_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_2_chk : chkJobsTN 912411 297986 ones_lit_2_2 614425 RL_lit_2_2 false EJ_2_2 (decR (unp9 TR_item_e_2_2)) = true := by decide +kernel
theorem item_e_2_2 : EJ_2_2.all (sJ 912411 297986 ones_lit_2_2 614425 RL_lit_2_2) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_2_chk

def tc_e_2_3_0 : List ℕ := [3688550231924544,375386015888769598,1801908729607825,350213287873905214,1802304015945982,43171832030022193,357104295648198144,357313446944865843,14277673142484528,173021201878773045,349876489643030307,346283423722665214,59513079125177859,678108948187184689,349951463990212631,364340504369334526,360711215219149054,346283423938091569,25286599146871587,172983404980556067,173022742935392544,350024430865282658,371666093730886467,364304281180239506,678258059532028803,18073518897807671,346530005037872689,375350392341006480,23444020050195264,25286234136629907,14465390451455230,21885891511007234,364339721906606594,1576474275170306,357125829981762814,346417687154179633,1576498821751539,18226128087618049,14277673207065891,173023941616400085,346886929978947080,364565147956084272,172983380519375184,360711215302768227,364340504624168496,357126198510556035,3719689650560881,263031205934593,678143948439942814,357126596537333780,375350759088392158,14277550855145280,43171836128589429,375350759087067744,369488274237716355,14315465921808192,149127717376533,368150573576835363,681977333151397054,681751115897812997,449706879371233,375350759086621246,349987847009089585,50347009615117923,353708848040389941,449303479571089,43133134040584753,357203714508790272,8793484744900754,681751678667784528,681750732754510853,349912702256855045,227811397271185,21869641707550366,449303479608240,357426947541169822,681826823840273041,43133134041052134,364416415523265120,152016259813544593,349988619828644400,346456425805189683,23225194275328850,355064396403234672,681864615858304610,43133134038397926,14277897711019104,353485578019558005,678145753898832386,355064396408469509,152016263425474896,152016259814024067,360699473851872913,43133133999020592,364393376973093696,681750725021471377,371818589024010245,3719685613307952,21646371813258910,360699473853651458,14468519615846256,43133493015599761,346418094795397632,681826652527514257,360845482939435013,21868687636370068,681829020889274928,43135845281777669,678145753898827872,349911526340081669,150685294215459,346342534294635070,14277905864759856,449694436446837,681826260853748926,21869494604974085,172983258278056276,347846586843036488,148750478341969,357201765728211504,364339701740358288,357200983013354832,21867170430058033,346530400116279550,378843836319848256,50386518460643376,678110888564089461,357201753282636884,51021730479444529,349949139349957776,378843812111651568,364376930887618896,43171058935314481,21905089462268736,364319129116661620,3720068757089570,21646367736215041,3909903742260099,678145513530848446,357126588808280084,375350759086696702,50353438615197504,357352024136398869,349911518349194494,681826272999690531,21905105792975526,151640539943915860,357104295648220992,14315466050519088,678146932408766976,347846590943732741,7402161269306928,678146932366046064,21883575710151649,148750478332752,350137123821310512,14578252179259584,346268547138931248,349987849638575664,8793484746670224,681751678667784528,681750732754529591,14466564336826388,10860764500154928,349875931282145616,357351272464713694,14277526803173667,378882191470085973,151343894828408692,678337101488019285,357354396870950881,350139720742654609,349911538568100672,681865790077287985,353671275241340929,346457603510903952,681865961305522320,346379723448662036,346380116351957040,346380122935325950,14277527138013744,678144172247437845,678350412830372833,50384973367915489,1576502769406471,678111732320596800,148781224242145,1576531772449438,50349524828922430,43149694218043687,14277697609881415,50363614485208896,347846588609771527,346417683164020368,347846586869956848,349911534750455667,149119435818865,7402157362336034,681750724681732609,346304965743683334,368152893524040528,3722820679037809,151380305591090690,51021746828495040,50347376531486209,50946744896529415,346495175927276547,346380131044348803,7327014229555249,18276627772071792,371553601048828704,21869494604100862,679685799403224963,371554389626370053,349911917718981264,357352838024555856,21883575728733744,360958199847027262,371628375032973120,14315475775961136,678336322977363573,349989406700912933,148736211522099,349876351031012496,371628521694761520,349965544606617936,346797691986037393,357128158042451184,51021730479882336,375350759087100195,678106252997351232,14278285441679348,50346997189429063,43133256308053832,22173163877284136,678636899520952608,678107753474144933,531476832468983,449475981486334,21644092887073342,679700665812448510,153068310829007141,1576499157467710,21790411857395902,151347050148032158,50353291848075072,43138580686414855,678712825479186247,1576500686319366,50946744896522206,43133256639839806,14283030143950663,43149694215582549,679700665646152519,678334013008164865,58160471072524037,449476236216286,21641703508934302,152016432316021726,449360555213374,152016326572373662,50347763959136446,21883616439008071,23218186021852995,50946746510345470,50946599998062142,51021718416260062,7215445252832926,50352509090267326,14280045883250503,172984000475547456,21883616439008072,1596809841002307,50347935187467838,50946573773519157,678337174700063710,21790584614515703,151343895083187454,50946575304997155,148781563999486,50347152098776899,151343870619174727,1801910468570400,43135433684942398,172983258231763776,50352517244012360,678106220382406471,679689706951196660,22091015402698753,14283030141075646,59513082906064992,678334002901862211,1576645584814388,678108552686337694,679703013846892513,1576491096619013,14277673145327424,43135457996526432,14283812899058504,678256542511718208,449474367651860,152016259813734046,21644093311746622,449476236408478,22166161586484478,449476236242590,148725761928766,22166159717892670,678637680476746560,7215444999714836,14279866497739006,678637680752572707,148724148151974,21867146331780286,172983404980269891,21641736124689717,50946746510345470,148726016769598,51021775917022462,172989667042449216,151358131081608008,43133134014544725,14277518221694791,678637681157781600,679703014428164070,151640536251415205,1576539926104030,51021718755998974,678712042466767682,678636897739978775,679700665573521431,679700665556711425,58235671706674854,148724148335806,678637680476571457,148789802631846,57859898538489022,148895801147038,148781563969726,151341695101110238,679689707049436992,51021718269179927,678197803046632702,1594461311908609,678331834008007491,679700666255652869,678637680478304261,678124974809070245,678637680478304279,51021718249715713]
def tc_e_2_3_1 : List ℕ := [678181365131083966,21643236579392279,152016326572373662,152016432316021726,449360555213374,50347763959136446,21883616439008071,679689707203390467,678334013027629367,678333986766895109,678336320529709367,678336318732812276,22166135090362388,22166159717892670,151358155542917952,43133133995956053,43135629039064899,151341693149573955,151341538228586325,678107753537881941,678337103275112737,14277527138018598,14277550836565824,7305535360170819,14277518224358209,43135490425706325,151341693149398851,8797398496229397,1576499157660862,678348271921416000,22091015394765798,678350408622734302,678650987613810359,678110884489379828,678636899520952993,678107753474144933,531476832468983,50946631084276702,148724148144094,14277559752982174,7745372112780096,148781563999486,43135629042603843,151341693149573959,151341538228586325,151343901032896341,151358155530559296,172983380526028608,678122627636312085,678107753471490821,679689706951196663,678110885184780293,1576491096619777,678256542511718208,43134650927087636,7230317481096008,678181365132929278,1576482427994113,7289994691805374,152016316974639358,50946573668253886,153068287556911294,172985582363176227,50347935187411989,678331809552881493,678181365131084087,23236148681423526,14294135520066814,678334011496390467,14277675349011767,346797691429999221,367913369685938832,1576874020557553,353482442952671422,21905085623666832,23238496956142323,357352813517395824,354011587197258288,350024251483307665,362274378405820464,360699473850974352,153293720317973139,43135629079740099,22166530842982179,50349386213282352,151379489921978901,681826289269561152,346342158798077953,25286232397238977,4995]
def TR_item_e_2_3 : List ℕ := [tc_e_2_3_0,tc_e_2_3_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_3_chk : chkJobsTN 15729135 9437282 ones_lit_2_3 6291853 RL_lit_2_3 false EJ_2_3 (decR (unp9 TR_item_e_2_3)) = true := by decide +kernel
theorem item_e_2_3 : EJ_2_3.all (sJ 15729135 9437282 ones_lit_2_3 6291853 RL_lit_2_3) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_3_chk

def tc_e_2_4_0 : List ℕ := [3688509463243584,375310871140958782,1426184905619089,350213287788085822,1426580276891422,43171832025598513,357100381859240448,357313406176221747,14277632373840432,136951722929572048,349876448874395427,346279509933716254,59137355386123778,678108165429385777,349950673074272274,364340504368449310,360707301430200094,346279510148258353,18072703357033250,136913885262729410,136953263986200768,350024390096647778,371666052962205506,364304240411604626,678333987033205634,18073518812873010,346454860290061873,375274456681678992,23068296226160448,18072337922118291,21679285816619806,14668081927796739,364339721906606594,1200750537010178,357125829981762334,346492831901990449,1200767014789875,25440023878341121,14277632438421698,136954454513481424,346883016189998600,364565147955190320,136913860801548528,360707301513819747,364340504623274544,357126198085882754,3719681581722481,187878304396801,678143907671261854,357126596532910095,375274831582791166,14277550850721600,43171836128589424,375274831581467232,369112550498662274,14315465921808192,149127717376528,368071515040075970,681977333065531582,681751115897812997,449706879370753,375274831581020734,349987846584416305,50347001461390946,353632879766154448,449303479571089,43133134040584753,357203706270128640,8417761005846674,681751637899149552,681750732755395589,349912701832181765,151875737049745,14579777643430558,449303479608240,357426906772488862,681826783071638161,43133134041042438,364416415523274336,115946780864352913,349988619828644400,346531570553000499,15635574746436434,354688672664180592,681864615858304611,43133134038388230,14277897711019104,353485578019558000,678145753898832387,354688672669415429,115946784476283120,115946780864832386,360699473851872913,43133133998135856,364389463179721536,681750725021471377,371817798112493573,3719693767044144,14432476023374494,360699473853651458,21682407251957616,43133493015608977,346418094795397632,681826652527514257,360920627686361093,14580429856510612,681829029043011120,43135062524881925,678145753898827872,349911526340081669,225830041141442,346342534209700414,14277905864759856,449694436446832,681826260938637502,14579663069998085,136913779328864500,347470863099558728,148750053668689,357201765642392112,364339701740358288,357200982928410864,14578129892399665,346455255368468254,378843828081186624,50386518460643376,678110888563204720,357201753282636399,51021730479444529,349949139349948560,378843812111651568,364376930887618800,43171058510641201,14616048920149824,364315174559078260,3720068757080259,14432471946376705,3909112830743426,678145472762167486,357126588803856399,375274831581095710,50353397846562624,357352023711725584,349911518349194014,681826272999690434,14616065255326374,115571060994724084,357100381859272512,14315466135453744,678146924170105344,347470867204678661,7477306017117744,678146924127338352,14590621383544321,148750053659472,350137083052675632,21867251948273952,346268547134507568,349987849637681712,8417761007616144,681751637899149552,681750732755414322,21680459701991439,10860764500164144,349876714039935216,357351272379778558,14277518563627202,378881400469210960,115273624967654260,678337101488019280,357354396446277121,350139720742654609,349911546721827648,681865007319498289,353746379220516865,346532748258714768,681865137779097744,346379723448662031,346380115927283760,346380123020260126,14277527138013744,678144172246553104,678346499041414657,50384973367915009,1200770876625415,678111732316127040,148781224241665,1200808033395358,50349484059402814,43145739659575495,14277656841246535,50359659923155776,347470864446044167,346492827911831184,347470863130902864,349911534665521011,149119435818865,7477302195081410,681750724681732609,346304965743683334,368148979735101264,3722812525264753,115310826641899011,51021738674777376,50347376531486209,50946704127894535,346419248421676034,346380131129283458,7327013804881969,25486609772915568,371553601048837920,14579663070884638,679310075664161666,371554389201696773,349911917718981264,357352837939611888,14590621402126896,360883055099216446,371628366789887808,14315475351287856,678336322976478832,349989406700912933,148736211522099,349876351031003280,371628480926126640,349961630817669360,346797691986037393,357128158041557328,51021730479882336,375274831581499586,678106252997351232,14278285441678863,50346997185005383,43133215539418952,14959268083022024,678636899091855552,678107753469721253,531476832468498,449434788177694,14429414339445310,679321028198626078,116623108140761381,1200775418413630,21790411857395902,115277571198840478,50353291848075072,43138580686414855,678712825394251591,1200776522582790,50946704127886846,43133215871204926,14283030143904583,43145739657953104,679321028118149959,678258076924164097,58160470647850757,449435042907646,14427807719980702,115946912173475326,449360555213374,115946847198462622,50347763959136446,14590662112410439,22842454129071938,50946705317036830,50946599573388862,51021718416213502,7215445167898270,50352509090267326,14280005114615623,136914521521932096,14590662112410440,1217172228065090,50347894418832958,50946573769095376,678262029952206334,21790543421197842,115273625136613150,50946574875900099,148781563999006,50347111330142018,115273608827258695,1426186304833728,43134650927152702,136913779278102336,50352517244012360,678106220382406471,679313983212142095,22091007248971777,14283030141075646,59137359167010912,678258858154051394,1200881077125423,678107769928547998,679323376314465793,1200775511291909,14277632376646464,43134667080586080,14283812899012424,678331687255059264,449433599016975,115946780864496286,14429414764118590,449435043054238,22166161161810718,449435042934430,148725337255486,22166159717892670,678637680476700480,7215444999714831,14279866496853790,678637680748148931,148724148151974,14578097554538686,136913885262397250,14427840333957328,50946705317036830,148725592096318,51021775916975902,136920147324622656,115284697570409288,43133134010121040,14277518221694791,678637681157781600,679323376900161030,115571057302223525,1200816187049470,51021718755952414,678712042466721603,678636897735555090,679321028041095186,679321028028708865,58235671706674854,148724148289726,678637680476571457,148789802631846,57859898538442942,148855032512158,148781563969726,115272174958609918,679313983305959232,51021718264756242,678193889256752926,1214823783906049,678256648491515714,679321028723226629,678637680478304261,678121061020121765,678637680478304274,51021718249715713]
def tc_e_2_4_1 : List ℕ := [678181365131083966,14429340789553938,115946847198462622,115946912173475326,449360555213374,50347763959136446,14590662112410439,679313983378507778,678258076939204914,678258059261294597,678336320100612402,678336318732811791,22166135090362383,22166159717892670,115284722031673152,43133133995956048,43135588270430019,115272173431701315,115272059279394640,678107753537881936,678337102850439457,14277527138018598,14277550836565824,7301621571222339,14277518224358209,43135490425706320,115272173431572291,8421674757175312,1200775418560702,678269172616021824,22091015394765318,678346494748804606,678647073739918002,678110884489379343,678636899091856033,678107753469721253,531476832468498,50946631084230142,148724148143614,14277559752982174,7745372112780096,148781563999006,43135588273968962,115272173431701319,115272059279394640,115273631172187984,115284722023738176,136913860808202048,678118713422690320,678107753467067141,679313983212142098,678110885180356613,1200775511292673,678331687255059264,43135433684877327,7226403692101448,678181365132044062,1200758688940033,7289953923170494,115946838025447198,50946573668253886,116623084443992254,136915320656185538,50347894418777104,678256624036435792,678181365131084082,15642615363582630,14290180961552158,678258075747658563,14277634155694386,346797691429999216,367913369685054096,1201150196568817,353482442952671422,14616045000198288,15644963637416691,357352813432461168,354011587192834608,350024251483307665,361898654666766384,360699473850974352,116848517544792723,43135588311096002,22166530842982179,50349386213282352,115310010972787216,681826289269561152,346342158798077953,18072328368739009,4994]
def TR_item_e_2_4 : List ℕ := [tc_e_2_4_0,tc_e_2_4_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_4_chk : chkJobsTN 492015 295010 ones_lit_2_4 197005 RL_lit_2_4 false EJ_2_4 (decR (unp9 TR_item_e_2_4)) = true := by decide +kernel
theorem item_e_2_4 : EJ_2_4.all (sJ 492015 295010 ones_lit_2_4 197005 RL_lit_2_4) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_4_chk

def TR_item_e_2_5 : List ℕ := [116849113020334560,113899413161758,526727505236148147,10858811814823777,116623087207469856,346307338731406846,1200751806583344,346267788952043617,1200750463538017,39901902295182144,14504518236791809,36445332978155328,39676468082591520,360695573606892048,1200751807260768,346271311362097249,678106334599165445,353482075993383951,537586716284043269,36446092801792510,10971141461955072,36081986780510258,360707297323235329,360695580447237121,36220559590799041,7364976368615522,79458070284770,346267781602542622,683631320657573761,346270913058373647,7454186125609057,360695588983607808,678118712063754433,151488095302671,7368115551750385,1200751806583488,7594137161662944,986258509802497,3832781672300592,351865703835878544,3645119568227376,115329983653085329,39751583822954496,346680294495045408,12700257453352105,353480983223307072,115272059535074449,7330151629209408,39752965964630017,10820888615199888,36484349157711552,360695584480343521,1201357987919401,353520422975342593,19914548614898737,537510389418805345,346271319388423198,530411175670593024,10971141483636193,39714394802519954,7222489827784705,23067872148612097,36220159824622366,115329983569920098,375124537970500800,115330366795972805,368321981819535168,3947072506246656,36110186601458693,530221385653470816,11028288896335969,86474400494621189,3606988749834256,3607347471777938,76522817044370,346681091264806898,36146215286438496,683854781699077632,360732365942731791,3757628811903458,679092468957471749,151467709180139,7327395840121392,10895996757510145,39906166259856578,14277547274158085,683668106239279200,76722493990177,36219858031010449,414123716298336,353481684615365662,76722578924737,360695580405212688,136970884145493889,39751579916412099,678107031933040224,10972307317966858,21790411565898432,115272173496591361,360695988556923360,23067898136188801,375124562894389730,377290612496258,14429340833808531,7594137161662944,375124167056894977,151463634518017,36258123705680017,375535877654398464,151084568945833,7291013741365393,7591018065149953,7401757829335872,357163002779664481,207830814032404,7215478039333008,346268180203987969,353482084147110914,14805089222943745,530561465164445184,353481688690468321,76711620575329,346270928022787153,360695963633485825,18034780330994571,375124537970514528,151463634121993,39751612362344690,76526804583936,114282850517233,36183574140141648,39751962972143618,14805472215651840,79072934957568,36182979063604272,36277309340319842,353484811738202114,1214825155253093,188257325760339,23068475609799313,116623083172655902,349873962543859198,7291543626565826,116623083183344448,18109900997886437,152254545606240,36220658133686302,375126539710906373,152792519985029,136971271364825328,10895996674059075,39676467784836098,7291543627008240,8199371582968512,75552436371461,79202565550458002,39826728655266925,116623214904310272,7327008367359457,679091680038827520,679091679995508970,18374073132387562,346277263296236352,360695586604594272,825027642856129,7627587402364585,14502944609501281,7214690863171685,115272450829919713,41634503613186240,346304571400009733,346306922891200705,10825369175319554,14503763995370593,353482850598368787,3607054826568288,377297621581968,530526257331978768,240290605578242,18109900616588212,18034755869223938,375132846510793780,75935746473989,3759194289890353,7591018062947378,10820884878997008,683742884346740737,346271303569352938,94606279814439986,3836687310739486,94606271617370256,1200754868207621,3757653235049474,7251468177881140,12738600356004965,3739629567984145,19951713472361665,18109900659916997,346271311238234306,116323107706294277,187862295098976,353482467587260561,3757636965634848,346270920968787121,346304570754175488,1200750536775552,530221740130861253,36107838412573154,87685074667104,11121443060788275,75941860893698,18260182300972222,7327395840112128,7591315672203433,76318929621600,353482467457213681,39906190721000545,375539008682903040,360884216962105152,360696371402713994,353485235689980097,825027642856037,7289056854816769,7290418645794914,346271311234713697,7328961313210465,11121431000491009,7290222829396994,7289448270018432,7326613380464737,360809076377281538,7329744113472384,678146915889437280,376123273454898,367912615424163987,678118712063348738,150419785393167,346271327546139653,18185037273944069,7290247290577922,7591018062952128,14578880226370753,683705271182529216,7402540843607050,3907543620068617,7591001925814322,537510397484500994,375123779673884158,360695588984276066]
set_option maxHeartbeats 0 in
theorem item_e_2_5_chk : chkJobsTN 11906059 9735170 ones_lit_2_5 2170889 RL_lit_2_5 true EJ_2_5 (decR (unp9 TR_item_e_2_5)) = true := by decide +kernel
theorem item_e_2_5 : EJ_2_5.all (sJ 11906059 9735170 ones_lit_2_5 2170889 RL_lit_2_5) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_5_chk

def TR_item_e_2_6 : List ℕ := [116849113020334560,113899413161758,526727505236148147,10858811814823777,116623087207469856,346307338731406846,1200751806583344,346267788952043617,1200750463538017,39901902295182144,14504518236791809,36445332978155328,39676468082591520,360695573606892048,1200751807260768,346271311362097249,678106334599165445,353482075993383951,537586716284043269,36446052033111550,10971141461955072,36081986780510258,360707297323235329,360695580447237121,36220559590799041,7364976368615522,79458070284770,346267781177868862,683631320657573761,346270913058373647,7454186125609057,360695588983607808,678118712063754433,151488095302671,7368115551750385,1200751806583488,7594137161662944,606620981799937,3832781672300592,351865703835878544,3645119568227376,115329983653085329,39751583822954496,346680294495045408,12700257453352105,353480942454626112,115272059535074449,7330151629209408,39752965964630017,10820888615199888,36484349157711552,360695584480343521,1201357987919401,353520422975342593,19914548614898737,537510389418805345,346271319388422718,530411175670593024,10971141483636193,39714394802519954,7218576034412545,23067872148612097,36220159824622366,115329983569920098,375124537970500800,115330366795972805,368321981819535168,3947072506246656,36110186601458693,530221385653470816,11028288896335969,50404921545429509,3606988749834256,3607347471777938,76522817044370,346681091264806898,36146215286438496,683854781699077632,360732365942731791,3757628811903458,678712831429469189,151467709179654,7327395840121392,10895996757510145,39906166259856578,14277547274158085,683668106239279200,76722493990177,36219817262375569,414123716298336,353481684615365182,76722578924737,360695580405212688,136970884145493889,39751579916412099,678107031933040224,10972307317966853,21790411565898432,115272173496591361,360695988556923360,23067898136188801,375124562894389730,377290612496258,14429340833808531,7594137161662944,375124167056894977,151463634518017,36258123705680017,375535877654398464,151084568945833,7291013741365393,7591018065149953,7401757829289792,357163002779664481,207830814032404,7215478039333008,346268180203987969,353482084147110914,14805089222943745,530561465164445184,353481688690468321,76711620575329,346270928022787153,360695963633485825,18034780330994571,375124537970514528,151463634121993,39751612362344690,76526804583936,114282850517233,36183574140141648,39751962972143618,14805472215651840,79072934957568,36182979063604272,36277309340319842,353484811738202114,1214825155253093,188257325760339,23068475609799313,116623083172655902,349873962543859198,7291543626565826,116623083178874688,18109900997886437,152254545606240,36220616940331582,375126539710906373,152792519985029,136971271364825328,10895996674059075,39676467784836098,7291543627008240,7819734054965952,75552436371461,43133086601266322,39826728655266920,116623214904310272,7327008367359457,678712042510824960,678712042467505925,18374073132387077,346273308734183232,360695586604594272,449303479128769,7627587402364585,14502944609501281,7214690863171685,115272450829919713,41634503613186240,346304570970912773,346306922891200705,10825369175319554,14503763995370593,353482850598368787,3607013633260128,377297621581968,530526257331978768,240290605578242,18109900616588212,18034755869223938,375128891953210420,75935746473989,3759194289890353,7591018062947378,10820884878997008,683742884346740737,346271303569352453,58161077126194226,3836687310692926,58161068929124496,1200754868207621,3757653235049474,7251468177881140,12738600356004965,3739629567984145,19951713472361665,18109900659916997,346271311238234306,115947383967240197,187862295098976,353482467587260561,3757636965634848,346270920539690161,346304570754175488,1200750536775552,530221740130861253,36107838412573154,87685074667104,11121443060788275,75941860893698,18260182300926142,7327395840112128,7591315672203433,76318929621600,353482467457213681,39906190721000545,375539008682903040,360884216962105152,360696371402713994,353485235689980097,449303479128677,7289056850393089,7290418645794914,346271311234713697,7328961313210465,11121431000491009,7290222829396994,7289448270018432,7326613380464737,360809076377281538,7329744113472384,678146915889437280,376123273454898,367912615424163987,678118712063348738,150419785393167,346271327546139653,18185037273944069,7290247290577922,7591018062952128,14578880226370753,683705271182529216,7402540843607045,3907543620068617,7591001925814322,537510397484500994,375123779673884158,360695588984276066]
set_option maxHeartbeats 0 in
theorem item_e_2_6_chk : chkJobsTN 11895147 9732194 ones_lit_2_6 2162953 RL_lit_2_6 true EJ_2_6 (decR (unp9 TR_item_e_2_6)) = true := by decide +kernel
theorem item_e_2_6 : EJ_2_6.all (sJ 11895147 9732194 ones_lit_2_6 2162953 RL_lit_2_6) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_6_chk

def tc_e_3_0_g0_0 : List ℕ := [3692423256615744,364566310452266014,364342441724416657,825430322654068,825031127042928,23068267649524272,364489995051961201,136913820032918260,350174614362453795,678108707269572244,357125440044515634,378767496842182846,136913885262250174,357087931163702883,681713306933617296,357087931161947442,681713241707303476,349959421157630986,1426188897547921,79240540304399134,136951731085506240,378843812536767072,79240137499501296,678144172204095072,350174679549798642,115571448006064465,682051707157307956,825430363628850,136913885262706609,378879907983362880,357202544367564434,681754259324242752,678121064456021298,825031169860618,678121064543605297,681901409848550706,357204089554090290,360709645599258673,349912329562008433,681753101497740096,353721184079007745,116623478627601219,353495749809425043,350174679549793009,79202718943986001,136951731085533888,350024390096647779,79202653716556608,350213292077741760,136916082989855518,349951467496011360,136951698428734320,227786596494147,360957822182425630,263418427003728,825026720053539,349987062759682846,360920623566583443,79204912723883956,678108581184960192,346269737836099594,825422293947024,357278859001332766,136913885262424896,136952481145213840,79204912763272803,681751115902236672,346269362366112778,79205308049576496,1203865173199680,14277609015166462,14287694073006928,115282308525797184,136913860812671808,678118883131993923,679091681367668751,678107753469721834,986259883310610,1200857380477726,94680923657160190,14277591605329728,86416476131625805,115284722028982093,357200978638482240,349911519538254675,115310424347140944,378770627870249760,357315778864917312,115313142342527856,115272463313682240,23068263455373312,14317814407500336,115313142300332848,368148975629875200,357126589468297777,23068263712836147,14279879192767536,115313142048210448,349987845233428992,353493401563943568,678371954846220096,371555684452122639,368148980075263536,350099510343035953,25288951625395248,678144987532246897,1203865187235855,116623084019468062,79205010140852254,115274480939117376,115272132677222208,679323376303091536,350213283586033170,136914150726858291,1201154356597251,349911938228089630,371856158888391454,346507288289146513,3647652657624579,346279506029376286,367921197220953888,357090344624139120,371555555181138480,115571057974645443,23068267816702896,3644546342441619,115571057974642174,681753476442935952,23068267646856498,23067898135976496,678118712064666672,378842641547084082,115274415879442992,353721184050198528,350102144206951203,3684844823330355,21644064312344067,21905896788985342,25251138288893760,115272173474468403,678144955089719808,369125857608873999,368148979820450640,21644431356570627,678369606363022846,1201345685600271,1200857380504702,148830911153662,14277632385429312,14277518233316160,136916094922278720,357315778864889680,364339721524100928,346279509894048624,368148975632529460,3720089027234353,678144963029457694,679321029387664618,679091681367670287,116848517331992075,371630724390127102,95206831572718416,350099534844458643,357202519820109310,350024365635012094,1200750466185268,1426292303267326,94605803795056414,136913730679555582,378845022786333520,349989414896839536,136951706582461296,349989012559876800,79202565549790130,79205067231178560,79215218607144771,678108650207330112,357354404615044626,357315778908550708,23068267520928624,1201141842430608,678108707269563024,682053280827476274,349912704592135410,825430577458036,346507288246324080,678144172118825758,682051699003576321,357125440044515634,346507292705292478,357127370867133072,1426184694582194,678146520730163998,681754259198066698,681977341319067666,353721188157603850,357279242200828753,350064547345746672,115310814385163184,115313158522861248,136914146365524480,349912712798677837,1200779084049216,357426777077577552,115313154247342129,115274546166136512,346530813360993984,95206834080530162,357165734167590963,349959421199648254,357163116678369841,1201178733728496,136913885262725043,378815004328209216,349912712833482385,1200779084049216,136952502856174131,3721650534263616,357203014602524446,371707021788097392,357238220614203026,349987846340233780,349912301871367966,678121064626789296,136914126182516754,136914126095384160,136951706591308608,136953263986205376,115274546166551232,357427195733486400,364641857964813168,349913109770279473,364566310876939774,364342441724416657,681827047571598196,378767102273372170,678147319797521138,349987862647683087,367923541389097011,357203014602988081,23068267773078384,1200751807062576,3835129958479920,95206831572715294,357163141138670929,115272455288541936,349913112319770432,3832512428261234,115272471256816414,360959362982503104,95206831572718416,371743570487352148,678145745828883312,1426580532135946,825422294414110,357165489369586225,361686527320803888,353489491850983057,681752291641662000,376114319138930994,21908237081596561,375131175144064510,681825895335092976,678145343067242506,95207258244170034,681827055756572306,364489600189317130,360707301386108788,115272044498981714,136954845809220480,347258735769024109,349911913721905008,115310818193255280,360707301771296352,12512024130334,95207233613591326,115313166591662929,364340500219022016,1200750463536050,357200970866907934,23068267690797939,23068275886379954,681902687135273809,681902983347987471,367921197306307890,375135093135654772,368148980077033202,678144172074614641,364602471129502962,136926270773969233,681753857157223309,364490011405762578,678144962988813169,115284697559296242,1201146035655456,364490011359461232,678144585450152689,371515763469543666,1201154059026289,678116534847460272,681901417835071503,364565172118635762,349951593579429744,354472631558435614,378769842113628721,1200751807025905,1201162259077778,136951695385049138,681976562409460429,378769058491447311,682052477898115730,357279242455627791,136951702689434352,136913885262734019,378879973213252416,23067873674335154,378770233984012947,23067876267957074,357165489413804978,23067900688149312,349949106735478320,360703383564388126,349987471760282545,681751508203931422,364493125786208266,378807176741464946,682052870377640593,678121060338468879,25323934807001106,25401427784815153,364339717448845875,1200779075201856,136914131417025075,681753074144214637,357126612582907407,136913885306076816,1426188814410432,136914158585083636,378882321486593859,23068283869371314,360707297580693553,21679288369228657,357279238235457310,360935083945682211,360707297323239984,115272044498981619,371705451954817536,678144168269204402,371668662338697231,678106334577498960]
def tc_e_3_0_g0_1 : List ℕ := [357279242455627791,349912717050530544,364490019176131444,371668275025357684,347258735727017808,115313142047325745,136954837738649280,25363321513873923,678118716138995523,3720449132052495,378767127413617438,678147319797521138,25248724829356042,21644190396656500,136916233538301219,378767504996356611,23067872994857904,350213283923116368,678108576982040112,136916470435166218,136952481226646211,263418764990979,825026720053539,349951830505419550,378917786422768414,23067896566906417,228186170971058,357240634117032771,228186170970770,346530030602748958,678144955045040739,357126625012174858,357238220613921600,681751907075639860,357090344664228882,681788386451129374,375348406703634442,825051214439715,678114802393279824,378917416909209610,1201170366480192,1200754910675280,136953264242324254,25251138289202979,349911544254236158,346507292450935444,136916103248685936,678118712104899075,357200954177569074,346279510104008016,115272471254926846,681826260911929344,1200754570079247,357200950369208880,1201178859945840,115272044499451440,371703923459435328,682051698963458929,346279505772340530,357125440044520080,346279510192031230,349914270075595584,678143777976377907,23068267645943823,378844595719239216,346507292323233652,357090344621457265,115272455119111678,371555555181138816,23067873419530947,378769091121400564,678144979422638878,115272173434678578,115310019253031712,357315778907684544,349913867811646752,25476572532326208,681791040745422387,23067876355541007,115310019212946240,115311576616662720,678143883550146048,364304240454058290,350024365636360946,679091680037165182,378992939366301711,357100381859218942,23068267733537712,1201162256423858,357276877858042654,136951328958824739,21907437845179395,115272471215287152,3945527330881344,349989012814235422,136951706752330610,136916233582072704,1200754656797475,349951830221376336,678143805159582528,349876685731018767,678144188594259454,3607078187806002,368174066245633534,681751911135854448,349915040862714162,360960540093333312,346279505743558708,681751911138536308,678346498870198578,21869494602744114,136913860801216320,21905122060348227,349914261953134083,23067873419531186,1200754908905808,3947084695270174,346495172065424158,349911946466320944,228194494603824,678118712319470883,1200751806578703,357426801793135390,349911938397957411,681901040082424368,353483641779664906,115272442973016720,364341686829787968,368136622549647168,21867251903175600,357201736977411409,346530894897812020,25334110628757312,346281858124777246,346279509934143313,378918569179645438,357204109964084734,678331663204248914,364564768723292466,23067896523669364,350214090803703124,378731901744447220,23067873419531088,349988656685137776,378919767817469810,23067873419531186,1200778990267200,1201170409256592,227807235920208,346279505743558947,115274546166578737,349988632226638656,364564772629982066,21869498807908083,678118712076122115,25361744036641074,349911913935430947,79242093732575280,349949119095843648,678145745831809584,3645331652275215,21905880566465566,3684844568503299,23067873419527678,115274395704808131,21644064565378560,349913108455125790,3607078184828786,136914126268345635,364602471129197376,25326283080375024,346507288292713008,364304485464422450,25361353318663198,349961769430577950,21881978002100785,228178060600323,79242093759165214,678118712106668640,25476572575116594,1200779245071168,227811267638928,360707297323235619,678144172117381970,346507288290902322,825027643316739,14277503016599184,678370389118603875,349876685462105098,346530030602748195,364491560227801970,367921193353768227,378919348002109488,681827047477816128,681825870194393098,14277503017009458,136952481481413232,346507288255941123,3609450922341888,25437671528560227,1357186558]
def TR_item_e_3_0_g0 : List ℕ := [tc_e_3_0_g0_0,tc_e_3_0_g0_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_3_0_g0_chk : chkJobsTN 29223963 9735170 ones_lit_3_0 19488793 RL_lit_3_0 false JL_3_0_g0 (decR (unp9 TR_item_e_3_0_g0)) = true := by decide +kernel
theorem item_e_3_0_g0 : JL_3_0_g0.all (sJ 29223963 9735170 ones_lit_3_0 19488793 RL_lit_3_0) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_0_g0_chk

def TR_item_e_3_0_g1 : List ℕ := [14287832686411657,357202544335275856,364490002880022336,346492835776834420,357125806710503760,357426017425083312,349911625791505438,364640284590096574,14277930371062514,95206856034378256,347258739844993683,136924061159969328,357323606443086349,347258739930395422,371631874069154352,371518376908460593,95207249891837760,378729545147007312,3945128010449086,349884276412470147,95207225416501056,357090344664219985,357426021630248446,1201154104443168,346492827614117810,23068275686000497,347258735727017618,681825897813657456,95207225460277537,364339705513892638,136951698386119728,681750748977929091,364304101842470401,349886486083553091,378890149078517568,116323103780725489,79243679407339248,368148975627414336,136951328958838321,349884276453167712,678144987543776112,115310801926767858,364490003049983808,136951714660100980,136914158626684717,361906482259708429,354472635803825908,350034565947914161,364340501574437616,23067873183288242,346507292452732563,95207233613563678,115272150752678640,530337600600611712,357175608186766366,681752681417820816,364342844617721866,136971275483248276,678144172205855232,86454425104791562,825422294840944,378844215426086640,354541514209376304,357126222802318996,101894714127880753,79202959776225840,678346494622594656,682051699343288847,23067872995295538,79202967802186563,346275596060250816,530337600811772736,371528173483132414,681751117007276688,349914270110369281,361898654679152692,23068300175949456,349949220888531601,349989439357992816,357127005560329872,14280005108814481,371778770422209040,349911909825366577,115272438896153232,681753476481564480,678144180525908274,349912692331886898,357127763601461808,347327618667457393,357125805363935281,375362871448045054,683632087065884592,347258739929923599,349990194691459634,1426784289495697,115272454949715504,681827047487474496,357201737146811634,361906482259703856,357201745185189747,357127375112285040,1426188982482673,364339721568320638,116322505452753458,1201154186737297,364641455625196082,1200754910698033,1201162255538738,371779846817200176,349911938312584948,346281860249473968,136914142318355188,23068300317142848,360709649703138961,364340504666166000,378815721844653888,350026738370901937,86416614733828753,350063768692708046,678118712076122164,357202524038510898,350024324824009536,3647296782830448,86416855526232771,353743926393033328,1201145905299312,357165339079048754,115272438937435971,136951698468824064,368148979735985763,378882562276343664,79202968186088497,678369610693380384,3646110545952783,681976942872491619,115272067903341802,353744031796941408,681752685581512560,350065346408331279,825026965590578,21905093562398258,25288581985325810,350036857145198880,1200779031795838,1200754740364798,116322508554662686,115312355182103185,3948658404825600,1200754910679699,23068300135836530,346507292368664211,350137761255903984,115310011141472113,3945523268007936,115312359374116894,357202544367555072,136951706579733385,378879908026176195,678114798319508208,349990205936035122,21641776893326110,25287014867023875,378767497178414641,79202967845469745,346275596060269056,349915061318003520,378920933844982704,371628778541755273,678118712108438066,681751911179529231,678144180525908274,364341266669353266,1200754908910128,678144196663936510,364340492322748722,101819959418571698,364304240411623056,116247359357471666,825454823929393,136913820035117854,681902196309375267,678334011494381874,25326724706483530,264967632913918,378920130502445667,353489487773248803,3609450965703408,678108581184075363,682051699089360385,79205316075897138,346275591950191104,678334141556786206,115329209176866831,678144954877406496,349876318883198991,364640284210844304,678108576982473264,378767493016611855,349876318813311843,115272438640459824,349911542909537088,349987841187577489,364564768508739219,23067872317173076,364565147911387011,21869624701873489,678346494622585392,349987058472251722,1200754654106211,371553601218676222,1201178734631472,23068263760627198,378920130787828275,378769474117436926,21881977706152274,364339721736737524,375362871677171715,115282373744448436,136953263986187136,379071202755856899,136951727150610482,350174932498893315,371554095919495924,354472631560622642,349987576314398206,349913083865200177,378770641418635824,136914158796526226,681826678092845869,347470863383053554,115571060822177332,86455989252573936,136914126010016270,350064940065477517,530559887589462676,378919351936550398,79242101628844081,25287799227535981,357126600722302078,94681212365942592,350065346408335920,115311605296674864,364340504666166144,349986689002723250,678144963029792499,349911519538277682,23067872329632626,350065334503489347,349913475089683345,136914142317433394,364640312759925027,378920913260237712,412145902129]
set_option maxHeartbeats 0 in
theorem item_e_3_0_g1_chk : chkJobsTN 29223963 9735170 ones_lit_3_0 19488793 RL_lit_3_0 false JL_3_0_g1 (decR (unp9 TR_item_e_3_0_g1)) = true := by decide +kernel
theorem item_e_3_0_g1 : JL_3_0_g1.all (sJ 29223963 9735170 ones_lit_3_0 19488793 RL_lit_3_0) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_0_g1_chk

def tc_e_3_1_g0_0 : List ℕ := [3688509463243584,364566310027592254,364342441299743377,449706583599988,449307387942768,23068267649524272,364489995051915121,136913779264283380,350174573593818914,678108707269572244,357125440044515634,378767496842182846,136913885262250174,357087890395068003,681713306933617296,357087890393312562,681713200938668596,349955507368682501,1426188897547921,43171061355161374,136951731085506240,378843812112093792,43170658125636336,678144172204095072,350174679549798162,115571448001640785,682051707157307956,449706624574770,136913885262706609,378879867214681920,357202544367564434,681754259324196672,678121064456021202,449307430806533,678121064543605297,681901409848550610,357204089469155538,360709645599258673,349912329562008433,681753101496855360,353646039331196929,116623478627555139,353495749809425043,350174679549793009,43133239994794321,136951731085533888,350024390096647778,43133133998730048,350213292077741760,136916082989855518,349951467496011360,136951698428734320,227786596494147,360957822182425150,263418427003728,449302976575779,349987062759682846,360920623566583443,43135433774692276,678108581184960192,346269737836099589,449698554892944,357278859001332286,136913885262424896,136952481145213840,43135433814081122,681751115897812992,346269362366112773,43135829100384816,1203865173153600,14277559668131326,14282997526222672,115277571205954368,136913860808202048,678118883126639427,678636899091855375,678107753469721253,531477607497234,1200808033396510,51021783985767934,14277550836694848,50346997177079623,115284722024512327,357200978638482240,349911519538254675,115310424347140944,378770627870249760,357314996107127616,115313142342527856,115272463313682240,23068263455373312,14317814407500336,115313142300332848,368148975629875200,357126589468297777,23068263712836147,14279879192767536,115313142048210448,349987845233428992,353493401563943568,678371954846220096,371555684452122639,368148980075263536,350099510343035953,25288951625395248,678144987532246897,1203865187235855,116623083594794782,43135490423025214,115274440170482496,115272091908587328,679323376303045456,350213283586033170,136914150726858291,1201154356597251,349911938228089630,371856158888391454,346507288289146513,3647652657624579,346279506029376286,367921197220953888,357090344624139120,371555555181138480,115571057974645443,23068267816702896,3644546342441619,115571057974642174,681753476442935952,23068267646856498,23067898135976496,678118712064666672,378842641547084082,115274415879442992,353721184050198528,350102144206951203,3684844823330355,21644064312344067,21905896788985342,25251138288893760,115272173474468403,678144955089719808,369125857608873999,368148979820450640,21644431356570627,678369606363022846,1201345685600271,1200808033469086,148789717845502,14277632380074816,14277518228892480,136916094922278720,357315778864889680,364339721524100928,346279509894048624,368073830884718644,3720089027234353,678144963029411614,679321029387664037,678712043839667727,116848517331992070,371630724390127102,51923456833688400,350099534844458643,357202519820109310,350024365635012094,1200750466185268,1426251534632446,58160601106810654,136913730679555582,378845022786333520,349989414896839536,136951706581576560,349989012559876800,43133086600598450,43135588281940800,43145739657953091,678108609438695232,357354404615044626,357315778908550708,23068267520928624,1201141842430608,678108707269563024,682053280827476274,349912704592134930,449706838403956,346507288246278000,678144172118779678,682051699003576321,357125440044515634,346507292705292478,357127370867133072,1426184694582194,678146520730117918,681754259198066693,681977341319067666,353721188157603845,357279242200828753,350064547345746672,115310814385163184,115313158522861248,136914146365524480,349912712794254152,1200779079625536,357426777077577552,115313154247342129,115274546166136512,346530813360993984,59137355131338482,357165734167590963,349955507410699774,357163116678369841,1201178733728496,136913885262725043,378811090534837056,349912712833482385,1200779079625536,136952502856174131,3721650534263616,357202965680162590,371707021788097392,357238179845568146,349987845915560500,349912301446694686,678121064626789296,136914126182516754,136914126095384160,136951706586884928,136953263986205376,115274546166551232,357427195729062720,364641857964813168,349913109770279473,364566310876939774,364342441299743377,681827047567174516,378767101848698885,678147319797521138,349987862138075151,367923541389097011,357202965680626225,23068267773078384,1200751807062576,3835129958479920,59137352623523614,357163141138670929,115272455288541936,349913112319770432,3832512428261234,115272471256770334,360959362982503104,59137352623526736,371742787729562452,678145745828883312,1426580532135941,449698555350814,357164706611796529,361310803581749808,353485578062034577,681752291641662000,375738595399876914,21908237081596561,375127261355116030,681825895335092976,678145342642569221,59137779294978354,681827055756572306,364489599764643845,360707301386108788,115272044498981714,136954845809220480,346883012029970024,349911913721905008,115310818193255280,360707301771296352,12512024130334,59137754664399646,115313166591662929,364340500219022016,1200750463536050,357200970866861854,23068267690797939,23068275886379954,681902646366638929,681902983347987471,367921197306307890,375135093135654772,368148980077033202,678144172074614641,364602471129502482,136926270773969233,681753857157223304,364490011405762578,678144962987928433,115284697559295762,1201146035655456,364490011359461232,678144585450152689,371515763469543186,1201154059026289,678112621058511792,681901417835071503,364565172118635282,349951593579429744,354096907819381534,378769841688955441,1200751807025905,1201162259077778,136951694960375858,681976562409460424,378769058491447311,682052477898115730,357279242455627791,136951702689434352,136913885262734019,378879973213252416,15853977884496818,378770233984012947,15853980478118738,357164706656015282,15854004897426240,349949106735478320,360699469775439646,349987463606555569,681751507779258142,364493125786208261,378806393982790514,682052870377640593,678121060338468879,25323934807001106,25400645027025457,364339717448845875,1200779074317120,136914131417025075,681753074144214632,357126612582907407,136913885306076816,1426188814410432,136914158585083636,378882321486593859,23068283869371314,360707297580693553,21679288369228657,357279238235457310,360935083945682211,360707297323239984,115272044498981619,371705451954817536,678144168269204402,371668662338697231,678106334577498960]
def tc_e_3_1_g0_1 : List ℕ := [357279242455627791,349912717050530544,364490019176131444,371668275025357684,346883011987963728,115313142047325745,136954837738649280,25363321513873923,678118716138995523,3720449132052495,378767127413617438,678147319797521138,25248684060721157,21644190396656500,136916233538301219,378767504996356611,23067872570184624,350213283923116368,678108576982040112,136916470435166213,136952481226646211,263418764990979,449302976575779,349951830505419550,378917786422768414,23067896566906417,228186170971058,357240634116986691,228186170970770,346530030602748478,678144955045040739,357126625012174853,357238179845286720,681751906990705204,357090344664228882,681788345682494014,375348406699210757,449327475385635,678110888604331344,378917416909209605,1201170366480192,1200754910675280,136953264242324254,25251138289202979,349911544254236158,346507292450935444,136916103248685936,678118712104899075,357200954177569074,346279510104008016,115272471254926846,681826260911929344,1200754570079247,357200950369208880,1201178859945840,115272044499451440,371703923459435328,682051698963458929,346279505772340530,357125440044520080,346279510192031230,349914270071171904,678143777976377907,23068267645943823,378844595719239216,346507292323233652,357090344621457265,115272455119111678,371555555181138816,23067873419530947,378769091121400564,678144979422638878,115272173434678578,115310019253031712,357315778907684544,349913867811646752,25476572532326208,681791040745422387,23067876355541007,115310019212946240,115311576616662720,678143842356837888,364304240454058290,350024365636360946,678636897761305246,378992939366301711,357100381859218942,23068267733537712,1201162256423858,357276877858042654,136951328958824739,21907437845179395,115272471215287152,3945527330881344,349989012814235422,136951706751445874,136916233582072704,1200754656797475,349951830221376336,678143805159582528,349876685731018767,678144188594259454,3607078187806002,368174066245633534,681751911135854448,349915040862714162,360960540093333312,346279505743558708,681751911138536308,678346498870198578,21869494602744114,136913860801216320,21905122060348227,349914261953134083,23067873419531186,1200754908905808,3947084695270174,346495172065424158,349911946466320944,228194494603824,678118712319470883,1200751806578703,357426801793135390,349911938397957411,681901040082424368,353483641779664901,115272442973016720,364341686829787968,368136622549647168,21867251903175600,357201736977411409,346530854129177140,25330196839808832,346281858124777246,346279509934143313,378918569179645438,357204109964084734,678331663204248914,364564768723292466,23067896523669364,350214090803703124,378731901744447220,15853977629692752,349988656685137776,378919767817469810,23067873419531186,1200778990267200,1201170409256592,227807235920208,346279505743558947,115274546166578737,349988632226638656,364564772629982066,21869498807908083,678118712076122115,25361744036641074,349911913935430947,43172614783383600,349949119095843648,678145745831809584,3645331652275215,21905880566465086,3684844568503299,23067873419527678,115274395704808131,21644064565378560,349913108455125790,3607078184828786,136914126268345635,364602471129197376,25325500322585328,346507288292713008,364304485464422450,25361352893989438,349961769430577950,21881978002100785,228178060600323,43172614809973534,678118712106668640,25476572575116594,1200779245071168,227811267638928,360707297323235619,678144172117381970,346507288290902322,449303479589379,14277502591925904,678370389118603875,349876685462105093,346530030602748195,364491560227755890,367921193353768227,378919348002109488,681827047477816128,681825869769719813,14277502592336178,136952481481413232,346507288251517443,3609450922341888,25437671528560227,1357186558]
def TR_item_e_3_1_g0 : List ℕ := [tc_e_3_1_g0_0,tc_e_3_1_g0_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_3_1_g0_chk : chkJobsTN 16220655 9732194 ones_lit_3_1 6488461 RL_lit_3_1 false JL_3_1_g0 (decR (unp9 TR_item_e_3_1_g0)) = true := by decide +kernel
theorem item_e_3_1_g0 : JL_3_1_g0.all (sJ 16220655 9732194 ones_lit_3_1 6488461 RL_lit_3_1) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_1_g0_chk

def TR_item_e_3_1_g1 : List ℕ := [14283918897463177,357202544335275856,364490002880022336,346492835772410740,357125806710503760,357426017425083312,349911585022870078,364640284590096574,14277930371062514,51923481295348240,346807871358128787,136920147371020848,357319692654137864,346883016191341342,371631874069154352,371518376908460593,59137770942646080,378729545147007312,3945128010449086,349880362623521667,59137746467309376,357090344664219985,357426021630248446,1201154104443168,346492827614117810,23068275686000497,346883011987963538,681825897813657456,59137746511085857,364339705513846558,136951698386119728,681750748977929091,364304101842470401,349886486083553091,378886235289569088,115947380041671409,43174200458147568,368148975622990656,136951328958838321,349880362664219232,678144987538467696,115310801926767378,364490003049937728,136951714655677300,136914158626684711,361902568470759943,354096912064771828,350030652158965681,364340501570013936,23067872758614962,346507292452732563,59137754664371998,115272101830316784,530337600600611712,357175567418131006,681752681413397136,364342844617721861,136971275483248276,678144172205855232,50384946151176197,449698555786864,378844215426086640,354011587181328432,357126214648592020,51021719859958321,43133480827034160,678346494622594656,682051699343288847,23067872570622258,43133488852948803,346271682271302336,530337600811772736,371528173483132414,681751116493245072,349914270110369281,361898654679152692,23068300175949456,349949220888531601,349989439357992816,357127005560329872,14280005108814481,371778770422209040,349911909820942897,115272438896153232,681753476481564480,678144180525908274,349912692331886898,357127763601461808,346797691643833201,357125805363935281,375362871448045054,683632087065884592,346883016190869519,349990194092493362,1426784289495697,115272454949715504,681827047481235264,357201737146811154,361902568470755376,357201745185143667,357127375112285040,1426188982482673,364339721568255646,115946781713699378,1201154186737297,364641455625196082,1200754910698033,1201162255538738,371779846817200176,349911938312584948,346281860249473968,136914142318355188,15854404527258432,360709649703138961,364340504666166000,378810201771491136,350025955613112241,50347135784637073,350063768692708039,678118712076122164,357202524038510898,350024284055328576,3647296782784368,50347376577041091,353743926393033328,1201145905299312,357165339079048754,115272438937435971,136951698468824064,368148979735985763,378882562276343664,43133489236896817,678369610693380384,3646110545952783,681976942872491619,115272067903341317,353744031372268128,681752685577042800,350065346408331279,449303226536498,21905093562398258,25288581985325810,350036816376564000,1200779031749278,1200754740364798,115946784815608606,115312355182103185,3948658404825600,1200754910679699,23068300135836530,346507292368664211,350137761255903984,115310011141472113,3945523268007936,115312359374061118,357202544367555072,136951706579687305,378879867257541315,678110884530559728,349990205936035122,21641736124691230,25287014862600195,378767497178414641,43133488896278065,346271682271320576,349915061318003520,378920933844982704,371628778541755273,678118712108438066,681751911179529231,678144180525908274,364341266669353266,1200754908910128,678144196663936510,364340492322748722,50946965150649266,364304240411623056,115871635613993906,449731084875313,136913779266482974,681902196304951587,678334011494381874,25326724107516581,264967632913918,378920130502445667,353485573984300323,3609450965703408,678108581184075363,682051699089360385,43135837126705458,346271678156818944,678334141556785726,115329209176866831,678144954877406496,349876318713329679,364640284210844304,678108576982473264,378767493016611855,349876318813311843,115272438640459824,349911542903297856,349987841187577489,364564768508739219,23067872317173076,364565147911382356,21869624701873489,21881977747296816,349987058475816771,1200754654106211,371553601218676222,1201178734631472,23068263760627198,378920130787828275,378769474117436926,375362871408230738,364339721736737475,375362871677171715,115278459955499956,136953263986187136,379071202755856898,136951727150610482,350174932498893314,371554055150861044,354096907821568562,349987576314398206,349913083865200177,378770641418635824,136914158796526226,681826678092845864,347470863383053074,115571060822177332,50386510303382256,136914126010016263,350064940065477512,530559887589462676,378919351936550398,43172622679652401,25287799227535975,357126600722301598,51022113887812416,350065346408335920,115311605296674864,364340504666166144,349986689002723250,678144963029792499,349911519538277682,23067872323393394,350065334503489347,349913475089683345,136914142317433394,364640312759925027,378920913260237712,412145902129]
set_option maxHeartbeats 0 in
theorem item_e_3_1_g1_chk : chkJobsTN 16220655 9732194 ones_lit_3_1 6488461 RL_lit_3_1 false JL_3_1_g1 (decR (unp9 TR_item_e_3_1_g1)) = true := by decide +kernel
theorem item_e_3_1_g1 : JL_3_1_g1.all (sJ 16220655 9732194 ones_lit_3_1 6488461 RL_lit_3_1) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_1_g1_chk

set_option maxHeartbeats 0 in
theorem item_r0 : J0L.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rf : RF mm TT true RR base.toFinset := by
  have rok_0_0 : rok (327690, 3) = true := by decide +kernel
  have rfe_0_0 : RF mm TT true [(327690, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 327690 3 0 262146 65544 ones_lit_0_0 RL_lit_0_0 bz_lit_0_0
      (fun _ he => by simp at he) rok_0_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_0
  have rok_0_1 : rok (337920, 3) = true := by decide +kernel
  have rfe_0_1 : RF mm TT true [(337920, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 337920 3 0 264192 73728 ones_lit_0_1 RL_lit_0_1 bz_lit_0_1
      (fun _ he => by simp at he) rok_0_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_1
  have rok_0_2 : rok (10485770, 3) = true := by decide +kernel
  have rfe_0_2 : RF mm TT true [(10485770, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 10485770 3 0 8388610 2097160 ones_lit_0_2 RL_lit_0_2 bz_lit_0_2
      (fun _ he => by simp at he) rok_0_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_2
  have rok_0_3 : rok (3145731, 3) = true := by decide +kernel
  have rfe_0_3 : RF mm TT true [(3145731, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 3145731 3 0 1048578 2097153 ones_lit_0_3 RL_lit_0_3 bz_lit_0_3
      (fun _ he => by simp at he) rok_0_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_3
  have rok_0_4 : rok (10486080, 3) = true := by decide +kernel
  have rfe_0_4 : RF mm TT true [(10486080, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 10486080 3 0 8388672 2097408 ones_lit_0_4 RL_lit_0_4 bz_lit_0_4
      (fun _ he => by simp at he) rok_0_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_4
  have rok_0_5 : rok (328000, 3) = true := by decide +kernel
  have rfe_0_5 : RF mm TT true [(328000, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 328000 3 0 262208 65792 ones_lit_0_5 RL_lit_0_5 bz_lit_0_5
      (fun _ he => by simp at he) rok_0_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_5
  have rok_0_6 : rok (12595200, 3) = true := by decide +kernel
  have rfe_0_6 : RF mm TT true [(12595200, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 12595200 3 0 8392704 4202496 ones_lit_0_6 RL_lit_0_6 bz_lit_0_6
      (fun _ he => by simp at he) rok_0_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_6
  have rok_0_7 : rok (10496000, 3) = true := by decide +kernel
  have rfe_0_7 : RF mm TT true [(10496000, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 10496000 3 0 8390656 2105344 ones_lit_0_7 RL_lit_0_7 bz_lit_0_7
      (fun _ he => by simp at he) rok_0_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_7
  have rok_0_8 : rok (98307, 3) = true := by decide +kernel
  have rfe_0_8 : RF mm TT true [(98307, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 98307 3 0 32770 65537 ones_lit_0_8 RL_lit_0_8 bz_lit_0_8
      (fun _ he => by simp at he) rok_0_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_8
  have rok_0_9 : rok (26240025, 4) = true := by decide +kernel
  have rfe_0_9 : RF mm TT true [(26240025, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 26240025 4 0 9438208 16801817 ones_lit_0_9 RL_lit_0_9 bz_lit_0_9
      (fun _ he => by simp at he) rok_0_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_9
  have rok_0_10 : rok (844825, 4) = true := by decide +kernel
  have rfe_0_10 : RF mm TT true [(844825, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 844825 4 0 295936 548889 ones_lit_0_10 RL_lit_0_10 bz_lit_0_10
      (fun _ he => by simp at he) rok_0_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_10
  have rok_0_11 : rok (820025, 4) = true := by decide +kernel
  have rfe_0_11 : RF mm TT true [(820025, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 820025 4 0 294944 525081 ones_lit_0_11 RL_lit_0_11 bz_lit_0_11
      (fun _ he => by simp at he) rok_0_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_11
  have rok_0_12 : rok (426413, 4) = true := by decide +kernel
  have rfe_0_12 : RF mm TT true [(426413, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 426413 4 0 294944 131469 ones_lit_0_12 RL_lit_0_12 bz_lit_0_12
      (fun _ he => by simp at he) rok_0_12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_12
  have rok_0_13 : rok (13631917, 4) = true := by decide +kernel
  have rfe_0_13 : RF mm TT true [(13631917, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 13631917 4 0 9437216 4194701 ones_lit_0_13 RL_lit_0_13 bz_lit_0_13
      (fun _ he => by simp at he) rok_0_13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_13
  have rf0 : RF mm TT true RL0 base.toFinset := rf_append rfe_0_0 (rf_append rfe_0_1 (rf_append rfe_0_2 (rf_append rfe_0_3 (rf_append rfe_0_4 (rf_append rfe_0_5 (rf_append rfe_0_6 (rf_append rfe_0_7 (rf_append rfe_0_8 (rf_append rfe_0_9 (rf_append rfe_0_10 (rf_append rfe_0_11 (rf_append rfe_0_12 (rfe_0_13)))))))))))))
  have rok_1_0 : rok (19942419, 5) = true := by decide +kernel
  have rfe_1_0 : RF mm TT true [(19942419, 5)] base.toFinset :=
    rf_entry_lit (RL0) [3145731] 19942419 5 0 1051650 18890769 ones_lit_1_0 RL_lit_1_0 bz_lit_1_0
      (rf0) rok_1_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_0
  have rok_1_1 : rok (642067, 5) = true := by decide +kernel
  have rfe_1_1 : RF mm TT true [(642067, 5)] base.toFinset :=
    rf_entry_lit (RL0) [98307] 642067 5 0 35842 606225 ones_lit_1_1 RL_lit_1_1 bz_lit_1_1
      (rf0) rok_1_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_1
  have rok_1_2 : rok (623219, 5) = true := by decide +kernel
  have rfe_1_2 : RF mm TT true [(623219, 5)] base.toFinset :=
    rf_entry_lit (RL0) [98307] 623219 5 0 32866 590353 ones_lit_1_2 RL_lit_1_2 bz_lit_1_2
      (rf0) rok_1_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_2
  have rok_1_3 : rok (371723, 6) = true := by decide +kernel
  have rfe_1_3 : RF mm TT true [(371723, 6)] base.toFinset :=
    rf_entry_lit (RL0) [327690, 337920, 98307] 371723 6 0 297986 73737 ones_lit_1_3 RL_lit_1_3 bz_lit_1_3
      (rf0) rok_1_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_3
  have rok_1_4 : rok (14694414, 6) = true := by decide +kernel
  have rfe_1_4 : RF mm TT true [(14694414, 6)] base.toFinset :=
    rf_entry_lit (RL0) [10485770, 12595200, 10496000] 14694414 6 0 8394754 6299660 ones_lit_1_4 RL_lit_1_4 bz_lit_1_4
      (rf0) rok_1_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_4
  have rok_1_5 : rok (11534699, 6) = true := by decide +kernel
  have rfe_1_5 : RF mm TT true [(11534699, 6)] base.toFinset :=
    rf_entry_lit (RL0) [10485770, 3145731, 10486080] 11534699 6 0 9437282 2097417 ones_lit_1_5 RL_lit_1_5 bz_lit_1_5
      (rf0) rok_1_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_5
  have rok_1_6 : rok (11545611, 6) = true := by decide +kernel
  have rfe_1_6 : RF mm TT true [(11545611, 6)] base.toFinset :=
    rf_entry_lit (RL0) [10485770, 3145731, 10496000] 11545611 6 0 9440258 2105353 ones_lit_1_6 RL_lit_1_6 bz_lit_1_6
      (rf0) rok_1_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_6
  have rok_1_7 : rok (229607, 5) = true := by decide +kernel
  have rfe_1_7 : RF mm TT true [(229607, 5)] base.toFinset :=
    rf_entry_lit (RL0) [98307] 229607 5 0 32866 196741 ones_lit_1_7 RL_lit_1_7 bz_lit_1_7
      (rf0) rok_1_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_7
  have rok_1_8 : rok (360811, 6) = true := by decide +kernel
  have rfe_1_8 : RF mm TT true [(360811, 6)] base.toFinset :=
    rf_entry_lit (RL0) [327690, 328000, 98307] 360811 6 0 295010 65801 ones_lit_1_8 RL_lit_1_8 bz_lit_1_8
      (rf0) rok_1_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_8
  have rok_1_9 : rok (7340263, 5) = true := by decide +kernel
  have rfe_1_9 : RF mm TT true [(7340263, 5)] base.toFinset :=
    rf_entry_lit (RL0) [3145731] 7340263 5 0 1048674 6291589 ones_lit_1_9 RL_lit_1_9 bz_lit_1_9
      (rf0) rok_1_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_9
  have rok_1_10 : rok (11906048, 5) = true := by decide +kernel
  have rfe_1_10 : RF mm TT true [(11906048, 5)] base.toFinset :=
    rf_entry_lit (RL0) [337920, 10496000] 11906048 5 0 9735168 2170880 ones_lit_1_10 RL_lit_1_10 bz_lit_1_10
      (rf0) rok_1_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_10
  have rok_1_11 : rok (11895136, 5) = true := by decide +kernel
  have rfe_1_11 : RF mm TT true [(11895136, 5)] base.toFinset :=
    rf_entry_lit (RL0) [10486080, 328000] 11895136 5 0 9732192 2162944 ones_lit_1_11 RL_lit_1_11 bz_lit_1_11
      (rf0) rok_1_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_11
  have rf1 : RF mm TT true RL1 base.toFinset := rf_append rfe_1_0 (rf_append rfe_1_1 (rf_append rfe_1_2 (rf_append rfe_1_3 (rf_append rfe_1_4 (rf_append rfe_1_5 (rf_append rfe_1_6 (rf_append rfe_1_7 (rf_append rfe_1_8 (rf_append rfe_1_9 (rf_append rfe_1_10 (rfe_1_11)))))))))))
  have rok_2_0 : rok (28339227, 7) = true := by decide +kernel
  have rfe_2_0 : RF mm TT true [(28339227, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [19942419, 26240025, 11545611] 28339227 7 0 9440258 18898969 ones_lit_2_0 RL_lit_2_0 bz_lit_2_0
      (rf_append (rf0) rf1) rok_2_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_0
  have rok_2_1 : rok (885627, 7) = true := by decide +kernel
  have rfe_2_1 : RF mm TT true [(885627, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [623219, 360811, 820025] 885627 7 0 295010 590617 ones_lit_2_1 RL_lit_2_1 bz_lit_2_1
      (rf_append (rf0) rf1) rok_2_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_1
  have rok_2_2 : rok (912411, 7) = true := by decide +kernel
  have rfe_2_2 : RF mm TT true [(912411, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [642067, 371723, 844825] 912411 7 0 297986 614425 ones_lit_2_2 RL_lit_2_2 bz_lit_2_2
      (rf_append (rf0) rf1) rok_2_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_2
  have rok_2_3 : rok (15729135, 7) = true := by decide +kernel
  have rfe_2_3 : RF mm TT true [(15729135, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [11534699, 7340263, 13631917] 15729135 7 0 9437282 6291853 ones_lit_2_3 RL_lit_2_3 bz_lit_2_3
      (rf_append (rf0) rf1) rok_2_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_3
  have rok_2_4 : rok (492015, 7) = true := by decide +kernel
  have rfe_2_4 : RF mm TT true [(492015, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [229607, 360811, 426413] 492015 7 0 295010 197005 ones_lit_2_4 RL_lit_2_4 bz_lit_2_4
      (rf_append (rf0) rf1) rok_2_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_4
  have rok_2_5 : rok (11906059, 7) = true := by decide +kernel
  have rfe_2_5 : RF mm TT true [(11906059, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [327690, 3145731, 371723, 11545611, 11906048] 11906059 7 0 9735170 2170889 ones_lit_2_5 RL_lit_2_5 bz_lit_2_5
      (rf_append (rf0) rf1) rok_2_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_5
  have rok_2_6 : rok (11895147, 7) = true := by decide +kernel
  have rfe_2_6 : RF mm TT true [(11895147, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [327690, 3145731, 11534699, 360811, 11895136] 11895147 7 0 9732194 2162953 ones_lit_2_6 RL_lit_2_6 bz_lit_2_6
      (rf_append (rf0) rf1) rok_2_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_6
  have rf2 : RF mm TT true RL2 base.toFinset := rf_append rfe_2_0 (rf_append rfe_2_1 (rf_append rfe_2_2 (rf_append rfe_2_3 (rf_append rfe_2_4 (rf_append rfe_2_5 (rfe_2_6))))))
  have chk_e_3_0 : JL_3_0.all (sJ 29223963 9735170 ones_lit_3_0 19488793 RL_lit_3_0) = true := by
    rw [JL_3_0_eq, JL_3_0_lit]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨item_e_3_0_g0, item_e_3_0_g1⟩
  have rok_3_0 : rok (29223963, 8) = true := by decide +kernel
  have rfe_3_0 : RF mm TT true [(29223963, 8)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [11906059, 28339227, 912411] 29223963 8 0 9735170 19488793 ones_lit_3_0 RL_lit_3_0 bz_lit_3_0
      (rf_append (rf_append (rf0) rf1) rf2) rok_3_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      chk_e_3_0
  have chk_e_3_1 : JL_3_1.all (sJ 16220655 9732194 ones_lit_3_1 6488461 RL_lit_3_1) = true := by
    rw [JL_3_1_eq, JL_3_1_lit]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨item_e_3_1_g0, item_e_3_1_g1⟩
  have rok_3_1 : rok (16220655, 8) = true := by decide +kernel
  have rfe_3_1 : RF mm TT true [(16220655, 8)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [11895147, 15729135, 492015] 16220655 8 0 9732194 6488461 ones_lit_3_1 RL_lit_3_1 bz_lit_3_1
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
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739362 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hM, _, hs, hR⟩
  exact PEqualNP.Outside.V_meta_123662__k10.Inf.lowR C.size (by omega) (PEqualNP.Outside.V_meta_123662__k10.Inf.bridge C hM hR)

end PEqualNP.Outside.V_meta_123662__k10

theorem PEqualNP.Outside.V_meta_123662__k10 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739362 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739362 (5 * i.val + j.val)) C →
  10 ≤ C.size) :=
  ⟨PEqualNP.Outside.V_meta_123662__k10.sup_main, fun C h1 h2 h3 => by
    by_contra h
    exact PEqualNP.Outside.V_meta_123662__k10.inf_main ⟨C, h1, h2, by omega, h3⟩⟩
