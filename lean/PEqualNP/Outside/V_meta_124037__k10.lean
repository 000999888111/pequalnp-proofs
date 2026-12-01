import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124037__k10

namespace Sup

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [3, 9]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.and, [10, 13]⟩, ⟨GateOp.and, [2, 8]⟩, ⟨GateOp.or, [10, 13]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.not, [17]⟩, ⟨GateOp.and, [16, 18]⟩], 19⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26953199 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.V_meta_124037__k10.Sup.C0, PEqualNP.Outside.V_meta_124037__k10.Sup.m0, PEqualNP.Outside.V_meta_124037__k10.Sup.r0, by decide, ?_⟩
  intro u v
  rw [PEqualNP.Outside.V_meta_124037__k10.Sup.eval_eq_outM u v]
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

def TAB : ℕ := 26953199
def AF (i : Fin 5) (j : Fin 5) : Bool := Nat.testBit TAB (5 * i.val + j.val)
def mm : ℕ := 2 ^ 25 - 1
def TT : ℕ := TAB
def ones : List ℕ := (List.range 25).filter fun p => TAB.testBit p
def zers : ℕ := mm ^^^ TT
def xs : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]
def base : List ℕ := xs ++ [0, mm]

def RL0 : List (ℕ × ℕ) := [(24600, 3), (787200, 3), (18874386, 3), (20971540, 3), (786456, 3), (18874944, 3), (20972160, 3), (557073, 3), (101376, 3), (168960, 3), (20500, 3), (557600, 3), (18450, 3), (10813440, 3), (5406720, 3), (3244032, 3), (19008, 3), (12976128, 3), (21120, 3), (25344, 3), (15153152, 4)]
def RL1 : List (ℕ × ℕ) := [(20546144, 6), (22708245, 6), (845600, 6), (879424, 6), (844825, 6), (878618, 6), (29388828, 6), (11906048, 6), (14070784, 6), (29389696, 6), (14057888, 5), (11895136, 5), (14057485, 5), (852826, 5), (29361052, 5), (26425, 5), (11894795, 5), (27482, 4), (7576576, 4), (29596, 4), (820025, 4)]
def RL2 : List (ℕ × ℕ) := [(16235520, 7), (14070797, 7), (11906059, 7), (11906400, 7), (14071200, 7), (845625, 7), (29389724, 7), (879450, 7), (24871671, 7)]
def RL3 : List (ℕ × ℕ) := [(913275, 8), (16236000, 8), (16235535, 8)]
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

def ones_lit_0_0 : List ℕ := [3, 14]
def RL_lit_0_0 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_0 : List ℕ := [24, 24576, 8200, 16400, 0, 24600]
def EJ_0_0 := exN 24600 16392 ones_lit_0_0 8208 RL_lit_0_0 0
  ((jobs0N ones_lit_0_0 8208 24600 RL_lit_0_0 bz_lit_0_0 3).filter
    fun j => !(skipJ 24600 16392 ones_lit_0_0 8208 RL_lit_0_0 j))
def ones_lit_0_1 : List ℕ := [8, 19]
def RL_lit_0_1 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_1 : List ℕ := [768, 786432, 262400, 524800, 0, 787200]
def EJ_0_1 := exN 787200 524544 ones_lit_0_1 262656 RL_lit_0_1 0
  ((jobs0N ones_lit_0_1 262656 787200 RL_lit_0_1 bz_lit_0_1 3).filter
    fun j => !(skipJ 787200 524544 ones_lit_0_1 262656 RL_lit_0_1 j))
def ones_lit_0_2 : List ℕ := [1, 24]
def RL_lit_0_2 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_2 : List ℕ := [18, 18874368, 2097154, 16777232, 0, 18874386]
def EJ_0_2 := exN 18874386 16777218 ones_lit_0_2 2097168 RL_lit_0_2 0
  ((jobs0N ones_lit_0_2 2097168 18874386 RL_lit_0_2 bz_lit_0_2 3).filter
    fun j => !(skipJ 18874386 16777218 ones_lit_0_2 2097168 RL_lit_0_2 j))
def ones_lit_0_3 : List ℕ := [2, 24]
def RL_lit_0_3 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_3 : List ℕ := [20, 20971520, 4194308, 16777232, 0, 20971540]
def EJ_0_3 := exN 20971540 16777220 ones_lit_0_3 4194320 RL_lit_0_3 0
  ((jobs0N ones_lit_0_3 4194320 20971540 RL_lit_0_3 bz_lit_0_3 3).filter
    fun j => !(skipJ 20971540 16777220 ones_lit_0_3 4194320 RL_lit_0_3 j))
def ones_lit_0_4 : List ℕ := [3, 19]
def RL_lit_0_4 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_4 : List ℕ := [24, 786432, 262152, 524304, 0, 786456]
def EJ_0_4 := exN 786456 524296 ones_lit_0_4 262160 RL_lit_0_4 0
  ((jobs0N ones_lit_0_4 262160 786456 RL_lit_0_4 bz_lit_0_4 3).filter
    fun j => !(skipJ 786456 524296 ones_lit_0_4 262160 RL_lit_0_4 j))
def ones_lit_0_5 : List ℕ := [6, 24]
def RL_lit_0_5 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_5 : List ℕ := [576, 18874368, 2097216, 16777728, 0, 18874944]
def EJ_0_5 := exN 18874944 16777280 ones_lit_0_5 2097664 RL_lit_0_5 0
  ((jobs0N ones_lit_0_5 2097664 18874944 RL_lit_0_5 bz_lit_0_5 3).filter
    fun j => !(skipJ 18874944 16777280 ones_lit_0_5 2097664 RL_lit_0_5 j))
def ones_lit_0_6 : List ℕ := [7, 24]
def RL_lit_0_6 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_6 : List ℕ := [640, 20971520, 4194432, 16777728, 0, 20972160]
def EJ_0_6 := exN 20972160 16777344 ones_lit_0_6 4194816 RL_lit_0_6 0
  ((jobs0N ones_lit_0_6 4194816 20972160 RL_lit_0_6 bz_lit_0_6 3).filter
    fun j => !(skipJ 20972160 16777344 ones_lit_0_6 4194816 RL_lit_0_6 j))
def ones_lit_0_7 : List ℕ := [0, 19]
def RL_lit_0_7 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_7 : List ℕ := [17, 557056, 32769, 524304, 0, 557073]
def EJ_0_7 := exN 557073 524289 ones_lit_0_7 32784 RL_lit_0_7 0
  ((jobs0N ones_lit_0_7 32784 557073 RL_lit_0_7 bz_lit_0_7 3).filter
    fun j => !(skipJ 557073 524289 ones_lit_0_7 32784 RL_lit_0_7 j))
def ones_lit_0_8 : List ℕ := [10, 16]
def RL_lit_0_8 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_8 : List ℕ := [3072, 98304, 33792, 67584, 0, 101376]
def EJ_0_8 := exN 101376 66560 ones_lit_0_8 34816 RL_lit_0_8 0
  ((jobs0N ones_lit_0_8 34816 101376 RL_lit_0_8 bz_lit_0_8 3).filter
    fun j => !(skipJ 101376 66560 ones_lit_0_8 34816 RL_lit_0_8 j))
def ones_lit_0_9 : List ℕ := [10, 17]
def RL_lit_0_9 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_9 : List ℕ := [5120, 163840, 33792, 135168, 0, 168960]
def EJ_0_9 := exN 168960 132096 ones_lit_0_9 36864 RL_lit_0_9 0
  ((jobs0N ones_lit_0_9 36864 168960 RL_lit_0_9 bz_lit_0_9 3).filter
    fun j => !(skipJ 168960 132096 ones_lit_0_9 36864 RL_lit_0_9 j))
def ones_lit_0_10 : List ℕ := [2, 14]
def RL_lit_0_10 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_10 : List ℕ := [20, 20480, 4100, 16400, 0, 20500]
def EJ_0_10 := exN 20500 16388 ones_lit_0_10 4112 RL_lit_0_10 0
  ((jobs0N ones_lit_0_10 4112 20500 RL_lit_0_10 bz_lit_0_10 3).filter
    fun j => !(skipJ 20500 16388 ones_lit_0_10 4112 RL_lit_0_10 j))
def ones_lit_0_11 : List ℕ := [5, 19]
def RL_lit_0_11 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_11 : List ℕ := [544, 557056, 32800, 524800, 0, 557600]
def EJ_0_11 := exN 557600 524320 ones_lit_0_11 33280 RL_lit_0_11 0
  ((jobs0N ones_lit_0_11 33280 557600 RL_lit_0_11 bz_lit_0_11 3).filter
    fun j => !(skipJ 557600 524320 ones_lit_0_11 33280 RL_lit_0_11 j))
def ones_lit_0_12 : List ℕ := [1, 14]
def RL_lit_0_12 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_12 : List ℕ := [18, 18432, 2050, 16400, 0, 18450]
def EJ_0_12 := exN 18450 16386 ones_lit_0_12 2064 RL_lit_0_12 0
  ((jobs0N ones_lit_0_12 2064 18450 RL_lit_0_12 bz_lit_0_12 3).filter
    fun j => !(skipJ 18450 16386 ones_lit_0_12 2064 RL_lit_0_12 j))
def ones_lit_0_13 : List ℕ := [16, 23]
def RL_lit_0_13 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_13 : List ℕ := [327680, 10485760, 2162688, 8650752, 0, 10813440]
def EJ_0_13 := exN 10813440 8454144 ones_lit_0_13 2359296 RL_lit_0_13 0
  ((jobs0N ones_lit_0_13 2359296 10813440 RL_lit_0_13 bz_lit_0_13 3).filter
    fun j => !(skipJ 10813440 8454144 ones_lit_0_13 2359296 RL_lit_0_13 j))
def ones_lit_0_14 : List ℕ := [17, 20]
def RL_lit_0_14 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_14 : List ℕ := [163840, 5242880, 1081344, 4325376, 0, 5406720]
def EJ_0_14 := exN 5406720 1179648 ones_lit_0_14 4227072 RL_lit_0_14 0
  ((jobs0N ones_lit_0_14 4227072 5406720 RL_lit_0_14 bz_lit_0_14 3).filter
    fun j => !(skipJ 5406720 1179648 ones_lit_0_14 4227072 RL_lit_0_14 j))
def ones_lit_0_15 : List ℕ := [16, 20]
def RL_lit_0_15 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_15 : List ℕ := [98304, 3145728, 1081344, 2162688, 0, 3244032]
def EJ_0_15 := exN 3244032 1114112 ones_lit_0_15 2129920 RL_lit_0_15 0
  ((jobs0N ones_lit_0_15 2129920 3244032 RL_lit_0_15 bz_lit_0_15 3).filter
    fun j => !(skipJ 3244032 1114112 ones_lit_0_15 2129920 RL_lit_0_15 j))
def ones_lit_0_16 : List ℕ := [6, 14]
def RL_lit_0_16 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_16 : List ℕ := [576, 18432, 2112, 16896, 0, 19008]
def EJ_0_16 := exN 19008 16448 ones_lit_0_16 2560 RL_lit_0_16 0
  ((jobs0N ones_lit_0_16 2560 19008 RL_lit_0_16 bz_lit_0_16 3).filter
    fun j => !(skipJ 19008 16448 ones_lit_0_16 2560 RL_lit_0_16 j))
def ones_lit_0_17 : List ℕ := [17, 23]
def RL_lit_0_17 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_17 : List ℕ := [393216, 12582912, 4325376, 8650752, 0, 12976128]
def EJ_0_17 := exN 12976128 8519680 ones_lit_0_17 4456448 RL_lit_0_17 0
  ((jobs0N ones_lit_0_17 4456448 12976128 RL_lit_0_17 bz_lit_0_17 3).filter
    fun j => !(skipJ 12976128 8519680 ones_lit_0_17 4456448 RL_lit_0_17 j))
def ones_lit_0_18 : List ℕ := [7, 14]
def RL_lit_0_18 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_18 : List ℕ := [640, 20480, 4224, 16896, 0, 21120]
def EJ_0_18 := exN 21120 16512 ones_lit_0_18 4608 RL_lit_0_18 0
  ((jobs0N ones_lit_0_18 4608 21120 RL_lit_0_18 bz_lit_0_18 3).filter
    fun j => !(skipJ 21120 16512 ones_lit_0_18 4608 RL_lit_0_18 j))
def ones_lit_0_19 : List ℕ := [8, 14]
def RL_lit_0_19 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_19 : List ℕ := [768, 24576, 8448, 16896, 0, 25344]
def EJ_0_19 := exN 25344 16640 ones_lit_0_19 8704 RL_lit_0_19 0
  ((jobs0N ones_lit_0_19 8704 25344 RL_lit_0_19 bz_lit_0_19 3).filter
    fun j => !(skipJ 25344 16640 ones_lit_0_19 8704 RL_lit_0_19 j))
def ones_lit_0_20 : List ℕ := [16, 17, 23]
def RL_lit_0_20 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_20 : List ℕ := [14336, 458752, 14680064, 2164736, 4329472, 8658944, 0, 15153152]
def EJ_0_20 := exN 15153152 8585216 ones_lit_0_20 6567936 RL_lit_0_20 0
  ((jobs0N ones_lit_0_20 6567936 15153152 RL_lit_0_20 bz_lit_0_20 4).filter
    fun j => !(skipJ 15153152 8585216 ones_lit_0_20 6567936 RL_lit_0_20 j))
def ones_lit_1_0 : List ℕ := [5, 6, 16, 19, 20, 24]
def RL_lit_1_0 : List (ℕ × ℕ) := [(18874944, 3), (557600, 3), (3244032, 3)]
def bz_lit_1_0 : List ℕ := [608, 622592, 19922944, 1081376, 2162752, 17302016, 0, 20546144]
def EJ_1_0 := exN 20546144 18415712 ones_lit_1_0 2130432 RL_lit_1_0 0
  ((jobs0N ones_lit_1_0 2130432 20546144 RL_lit_1_0 bz_lit_1_0 6).filter
    fun j => !(skipJ 20546144 18415712 ones_lit_1_0 2130432 RL_lit_1_0 j))
def ones_lit_1_1 : List ℕ := [0, 2, 17, 19, 20, 24]
def RL_lit_1_1 : List (ℕ × ℕ) := [(20971540, 3), (557073, 3), (5406720, 3)]
def bz_lit_1_1 : List ℕ := [21, 688128, 22020096, 1081345, 4325380, 17301520, 0, 22708245]
def EJ_1_1 := exN 22708245 18481157 ones_lit_1_1 4227088 RL_lit_1_1 0
  ((jobs0N ones_lit_1_1 4227088 22708245 RL_lit_1_1 bz_lit_1_1 6).filter
    fun j => !(skipJ 22708245 18481157 ones_lit_1_1 4227088 RL_lit_1_1 j))
def ones_lit_1_2 : List ℕ := [5, 8, 10, 14, 19]
def RL_lit_1_2 : List (ℕ × ℕ) := [(787200, 3), (557600, 3), (25344, 3)]
def bz_lit_1_2 : List ℕ := [800, 25600, 819200, 33824, 270592, 541184, 0, 845600]
def EJ_1_2 := exN 845600 541984 ones_lit_1_2 303616 RL_lit_1_2 0
  ((jobs0N ones_lit_1_2 303616 845600 RL_lit_1_2 bz_lit_1_2 6).filter
    fun j => !(skipJ 845600 541984 ones_lit_1_2 303616 RL_lit_1_2 j))
def ones_lit_1_3 : List ℕ := [6, 8, 14, 16, 19]
def RL_lit_1_3 : List (ℕ × ℕ) := [(787200, 3), (19008, 3), (25344, 3)]
def bz_lit_1_3 : List ℕ := [832, 26624, 851968, 67648, 270592, 541184, 0, 879424]
def EJ_1_3 := exN 879424 606528 ones_lit_1_3 272896 RL_lit_1_3 0
  ((jobs0N ones_lit_1_3 272896 879424 RL_lit_1_3 bz_lit_1_3 6).filter
    fun j => !(skipJ 879424 606528 ones_lit_1_3 272896 RL_lit_1_3 j))
def ones_lit_1_4 : List ℕ := [0, 3, 10, 14, 19]
def RL_lit_1_4 : List (ℕ × ℕ) := [(24600, 3), (786456, 3), (557073, 3)]
def bz_lit_1_4 : List ℕ := [25, 25600, 819200, 33793, 270344, 540688, 0, 844825]
def EJ_1_4 := exN 844825 541705 ones_lit_1_4 303120 RL_lit_1_4 0
  ((jobs0N ones_lit_1_4 303120 844825 RL_lit_1_4 bz_lit_1_4 6).filter
    fun j => !(skipJ 844825 541705 ones_lit_1_4 303120 RL_lit_1_4 j))
def ones_lit_1_5 : List ℕ := [1, 3, 14, 16, 19]
def RL_lit_1_5 : List (ℕ × ℕ) := [(24600, 3), (786456, 3), (18450, 3)]
def bz_lit_1_5 : List ℕ := [26, 26624, 851968, 67586, 270344, 540688, 0, 878618]
def EJ_1_5 := exN 878618 606218 ones_lit_1_5 272400 RL_lit_1_5 0
  ((jobs0N ones_lit_1_5 272400 878618 RL_lit_1_5 bz_lit_1_5 6).filter
    fun j => !(skipJ 878618 606218 ones_lit_1_5 272400 RL_lit_1_5 j))
def ones_lit_1_6 : List ℕ := [2, 3, 14, 23, 24]
def RL_lit_1_6 : List (ℕ × ℕ) := [(24600, 3), (20971540, 3), (20500, 3)]
def bz_lit_1_6 : List ℕ := [28, 28672, 29360128, 4198404, 8396808, 16793616, 0, 29388828]
def EJ_1_6 := exN 29388828 25182220 ones_lit_1_6 4206608 RL_lit_1_6 0
  ((jobs0N ones_lit_1_6 4206608 29388828 RL_lit_1_6 bz_lit_1_6 6).filter
    fun j => !(skipJ 29388828 25182220 ones_lit_1_6 4206608 RL_lit_1_6 j))
def ones_lit_1_7 : List ℕ := [10, 16, 20, 23]
def RL_lit_1_7 : List (ℕ × ℕ) := [(101376, 3), (10813440, 3), (3244032, 3)]
def bz_lit_1_7 : List ℕ := [11264, 360448, 11534336, 1082368, 2164736, 8658944, 0, 11906048]
def EJ_1_7 := exN 11906048 9503744 ones_lit_1_7 2402304 RL_lit_1_7 0
  ((jobs0N ones_lit_1_7 2402304 11906048 RL_lit_1_7 bz_lit_1_7 6).filter
    fun j => !(skipJ 11906048 9503744 ones_lit_1_7 2402304 RL_lit_1_7 j))
def ones_lit_1_8 : List ℕ := [10, 17, 20, 23]
def RL_lit_1_8 : List (ℕ × ℕ) := [(168960, 3), (5406720, 3), (12976128, 3)]
def bz_lit_1_8 : List ℕ := [13312, 425984, 13631488, 1082368, 4329472, 8658944, 0, 14070784]
def EJ_1_8 := exN 14070784 9569280 ones_lit_1_8 4501504 RL_lit_1_8 0
  ((jobs0N ones_lit_1_8 4501504 14070784 RL_lit_1_8 bz_lit_1_8 6).filter
    fun j => !(skipJ 14070784 9569280 ones_lit_1_8 4501504 RL_lit_1_8 j))
def ones_lit_1_9 : List ℕ := [7, 8, 14, 23, 24]
def RL_lit_1_9 : List (ℕ × ℕ) := [(20972160, 3), (21120, 3), (25344, 3)]
def bz_lit_1_9 : List ℕ := [896, 28672, 29360128, 4198528, 8397056, 16794112, 0, 29389696]
def EJ_1_9 := exN 29389696 25182592 ones_lit_1_9 4207104 RL_lit_1_9 0
  ((jobs0N ones_lit_1_9 4207104 29389696 RL_lit_1_9 bz_lit_1_9 6).filter
    fun j => !(skipJ 29389696 25182592 ones_lit_1_9 4207104 RL_lit_1_9 j))
def ones_lit_1_10 : List ℕ := [5, 7, 8, 17, 20, 23]
def RL_lit_1_10 : List (ℕ × ℕ) := [(5406720, 3), (12976128, 3)]
def bz_lit_1_10 : List ℕ := [416, 425984, 13631488, 1081376, 4325504, 8651008, 0, 14057888]
def EJ_1_10 := exN 14057888 9568672 ones_lit_1_10 4489216 RL_lit_1_10 0
  ((jobs0N ones_lit_1_10 4489216 14057888 RL_lit_1_10 bz_lit_1_10 5).filter
    fun j => !(skipJ 14057888 9568672 ones_lit_1_10 4489216 RL_lit_1_10 j))
def ones_lit_1_11 : List ℕ := [5, 6, 8, 16, 20, 23]
def RL_lit_1_11 : List (ℕ × ℕ) := [(10813440, 3), (3244032, 3)]
def bz_lit_1_11 : List ℕ := [352, 360448, 11534336, 1081376, 2162752, 8651008, 0, 11895136]
def EJ_1_11 := exN 11895136 9503072 ones_lit_1_11 2392064 RL_lit_1_11 0
  ((jobs0N ones_lit_1_11 2392064 11895136 RL_lit_1_11 bz_lit_1_11 5).filter
    fun j => !(skipJ 11895136 9503072 ones_lit_1_11 2392064 RL_lit_1_11 j))
def ones_lit_1_12 : List ℕ := [0, 2, 3, 17, 20, 23]
def RL_lit_1_12 : List (ℕ × ℕ) := [(5406720, 3), (12976128, 3)]
def bz_lit_1_12 : List ℕ := [13, 425984, 13631488, 1081345, 4325380, 8650760, 0, 14057485]
def EJ_1_12 := exN 14057485 9568269 ones_lit_1_12 4489216 RL_lit_1_12 0
  ((jobs0N ones_lit_1_12 4489216 14057485 RL_lit_1_12 bz_lit_1_12 5).filter
    fun j => !(skipJ 14057485 9568269 ones_lit_1_12 4489216 RL_lit_1_12 j))
def ones_lit_1_13 : List ℕ := [1, 3, 6, 8, 16, 19]
def RL_lit_1_13 : List (ℕ × ℕ) := [(787200, 3), (786456, 3)]
def bz_lit_1_13 : List ℕ := [26, 832, 851968, 65602, 262408, 524816, 0, 852826]
def EJ_1_13 := exN 852826 590154 ones_lit_1_13 262672 RL_lit_1_13 0
  ((jobs0N ones_lit_1_13 262672 852826 RL_lit_1_13 bz_lit_1_13 5).filter
    fun j => !(skipJ 852826 590154 ones_lit_1_13 262672 RL_lit_1_13 j))
def ones_lit_1_14 : List ℕ := [2, 3, 7, 8, 23, 24]
def RL_lit_1_14 : List (ℕ × ℕ) := [(20971540, 3), (20972160, 3)]
def bz_lit_1_14 : List ℕ := [28, 896, 29360128, 4194436, 8388872, 16777744, 0, 29361052]
def EJ_1_14 := exN 29361052 25166220 ones_lit_1_14 4194832 RL_lit_1_14 0
  ((jobs0N ones_lit_1_14 4194832 29361052 RL_lit_1_14 bz_lit_1_14 5).filter
    fun j => !(skipJ 29361052 25166220 ones_lit_1_14 4194832 RL_lit_1_14 j))
def ones_lit_1_15 : List ℕ := [0, 3, 5, 8, 10, 14]
def RL_lit_1_15 : List (ℕ × ℕ) := [(24600, 3), (25344, 3)]
def bz_lit_1_15 : List ℕ := [25, 800, 25600, 1057, 8456, 16912, 0, 26425]
def EJ_1_15 := exN 26425 17705 ones_lit_1_15 8720 RL_lit_1_15 0
  ((jobs0N ones_lit_1_15 8720 26425 RL_lit_1_15 bz_lit_1_15 5).filter
    fun j => !(skipJ 26425 17705 ones_lit_1_15 8720 RL_lit_1_15 j))
def ones_lit_1_16 : List ℕ := [0, 1, 3, 16, 20, 23]
def RL_lit_1_16 : List (ℕ × ℕ) := [(10813440, 3), (3244032, 3)]
def bz_lit_1_16 : List ℕ := [11, 360448, 11534336, 1081345, 2162690, 8650760, 0, 11894795]
def EJ_1_16 := exN 11894795 9502731 ones_lit_1_16 2392064 RL_lit_1_16 0
  ((jobs0N ones_lit_1_16 2392064 11894795 RL_lit_1_16 bz_lit_1_16 5).filter
    fun j => !(skipJ 11894795 9502731 ones_lit_1_16 2392064 RL_lit_1_16 j))
def ones_lit_1_17 : List ℕ := [1, 3, 6, 8, 14]
def RL_lit_1_17 : List (ℕ × ℕ) := [(24600, 3)]
def bz_lit_1_17 : List ℕ := [26, 832, 26624, 2114, 8456, 16912, 0, 27482]
def EJ_1_17 := exN 27482 16714 ones_lit_1_17 10768 RL_lit_1_17 0
  ((jobs0N ones_lit_1_17 10768 27482 RL_lit_1_17 bz_lit_1_17 4).filter
    fun j => !(skipJ 27482 16714 ones_lit_1_17 10768 RL_lit_1_17 j))
def ones_lit_1_18 : List ℕ := [10, 16, 17, 20]
def RL_lit_1_18 : List (ℕ × ℕ) := [(101376, 3)]
def bz_lit_1_18 : List ℕ := [7168, 229376, 7340032, 1082368, 2164736, 4329472, 0, 7576576]
def EJ_1_18 := exN 7576576 1246208 ones_lit_1_18 6330368 RL_lit_1_18 0
  ((jobs0N ones_lit_1_18 6330368 7576576 RL_lit_1_18 bz_lit_1_18 4).filter
    fun j => !(skipJ 7576576 1246208 ones_lit_1_18 6330368 RL_lit_1_18 j))
def ones_lit_1_19 : List ℕ := [2, 3, 7, 8, 14]
def RL_lit_1_19 : List (ℕ × ℕ) := [(24600, 3)]
def bz_lit_1_19 : List ℕ := [28, 896, 28672, 4228, 8456, 16912, 0, 29596]
def EJ_1_19 := exN 29596 16780 ones_lit_1_19 12816 RL_lit_1_19 0
  ((jobs0N ones_lit_1_19 12816 29596 RL_lit_1_19 bz_lit_1_19 4).filter
    fun j => !(skipJ 29596 16780 ones_lit_1_19 12816 RL_lit_1_19 j))
def ones_lit_1_20 : List ℕ := [0, 3, 5, 8, 19]
def RL_lit_1_20 : List (ℕ × ℕ) := [(787200, 3)]
def bz_lit_1_20 : List ℕ := [25, 800, 819200, 32801, 262408, 524816, 0, 820025]
def EJ_1_20 := exN 820025 524585 ones_lit_1_20 295440 RL_lit_1_20 0
  ((jobs0N ones_lit_1_20 295440 820025 RL_lit_1_20 bz_lit_1_20 4).filter
    fun j => !(skipJ 820025 524585 ones_lit_1_20 295440 RL_lit_1_20 j))
def ones_lit_2_0 : List ℕ := [10, 16, 17, 20, 23]
def RL_lit_2_0 : List (ℕ × ℕ) := [(15153152, 4), (11906048, 6), (14070784, 6), (7576576, 4)]
def bz_lit_2_0 : List ℕ := [15360, 491520, 15728640, 1082368, 2164736, 4329472, 8658944, 0, 16235520]
def EJ_2_0 := exN 16235520 9634816 ones_lit_2_0 6600704 RL_lit_2_0 0
  ((jobs0N ones_lit_2_0 6600704 16235520 RL_lit_2_0 bz_lit_2_0 7).filter
    fun j => !(skipJ 16235520 9634816 ones_lit_2_0 6600704 RL_lit_2_0 j))
def ones_lit_2_1 : List ℕ := [0, 2, 3, 10, 17, 20, 23]
def RL_lit_2_1 : List (ℕ × ℕ) := [(14070784, 6), (14057485, 5)]
def bz_lit_2_1 : List ℕ := [13, 13312, 425984, 13631488, 1082369, 4329476, 8658952, 0, 14070797]
def EJ_2_1 := exN 14070797 9569293 ones_lit_2_1 4501504 RL_lit_2_1 0
  ((jobs0N ones_lit_2_1 4501504 14070797 RL_lit_2_1 bz_lit_2_1 7).filter
    fun j => !(skipJ 14070797 9569293 ones_lit_2_1 4501504 RL_lit_2_1 j))
def ones_lit_2_2 : List ℕ := [0, 1, 3, 10, 16, 20, 23]
def RL_lit_2_2 : List (ℕ × ℕ) := [(11906048, 6), (11894795, 5)]
def bz_lit_2_2 : List ℕ := [11, 11264, 360448, 11534336, 1082369, 2164738, 8658952, 0, 11906059]
def EJ_2_2 := exN 11906059 9503755 ones_lit_2_2 2402304 RL_lit_2_2 0
  ((jobs0N ones_lit_2_2 2402304 11906059 RL_lit_2_2 bz_lit_2_2 7).filter
    fun j => !(skipJ 11906059 9503755 ones_lit_2_2 2402304 RL_lit_2_2 j))
def ones_lit_2_3 : List ℕ := [5, 6, 8, 10, 16, 20, 23]
def RL_lit_2_3 : List (ℕ × ℕ) := [(11906048, 6), (11895136, 5)]
def bz_lit_2_3 : List ℕ := [352, 11264, 360448, 11534336, 1082400, 2164800, 8659200, 0, 11906400]
def EJ_2_3 := exN 11906400 9504096 ones_lit_2_3 2402304 RL_lit_2_3 0
  ((jobs0N ones_lit_2_3 2402304 11906400 RL_lit_2_3 bz_lit_2_3 7).filter
    fun j => !(skipJ 11906400 9504096 ones_lit_2_3 2402304 RL_lit_2_3 j))
def ones_lit_2_4 : List ℕ := [5, 7, 8, 10, 17, 20, 23]
def RL_lit_2_4 : List (ℕ × ℕ) := [(14070784, 6), (14057888, 5)]
def bz_lit_2_4 : List ℕ := [416, 13312, 425984, 13631488, 1082400, 4329600, 8659200, 0, 14071200]
def EJ_2_4 := exN 14071200 9569696 ones_lit_2_4 4501504 RL_lit_2_4 0
  ((jobs0N ones_lit_2_4 4501504 14071200 RL_lit_2_4 bz_lit_2_4 7).filter
    fun j => !(skipJ 14071200 9569696 ones_lit_2_4 4501504 RL_lit_2_4 j))
def ones_lit_2_5 : List ℕ := [0, 3, 5, 8, 10, 14, 19]
def RL_lit_2_5 : List (ℕ × ℕ) := [(845600, 6), (844825, 6), (26425, 5), (820025, 4)]
def bz_lit_2_5 : List ℕ := [25, 800, 25600, 819200, 33825, 270600, 541200, 0, 845625]
def EJ_2_5 := exN 845625 541993 ones_lit_2_5 303632 RL_lit_2_5 0
  ((jobs0N ones_lit_2_5 303632 845625 RL_lit_2_5 bz_lit_2_5 7).filter
    fun j => !(skipJ 845625 541993 ones_lit_2_5 303632 RL_lit_2_5 j))
def ones_lit_2_6 : List ℕ := [2, 3, 7, 8, 14, 23, 24]
def RL_lit_2_6 : List (ℕ × ℕ) := [(29388828, 6), (29389696, 6), (29361052, 5), (29596, 4)]
def bz_lit_2_6 : List ℕ := [28, 896, 28672, 29360128, 4198532, 8397064, 16794128, 0, 29389724]
def EJ_2_6 := exN 29389724 25182604 ones_lit_2_6 4207120 RL_lit_2_6 0
  ((jobs0N ones_lit_2_6 4207120 29389724 RL_lit_2_6 bz_lit_2_6 7).filter
    fun j => !(skipJ 29389724 25182604 ones_lit_2_6 4207120 RL_lit_2_6 j))
def ones_lit_2_7 : List ℕ := [1, 3, 6, 8, 14, 16, 19]
def RL_lit_2_7 : List (ℕ × ℕ) := [(879424, 6), (878618, 6), (852826, 5), (27482, 4)]
def bz_lit_2_7 : List ℕ := [26, 832, 26624, 851968, 67650, 270600, 541200, 0, 879450]
def EJ_2_7 := exN 879450 606538 ones_lit_2_7 272912 RL_lit_2_7 0
  ((jobs0N ones_lit_2_7 272912 879450 RL_lit_2_7 bz_lit_2_7 7).filter
    fun j => !(skipJ 879450 606538 ones_lit_2_7 272912 RL_lit_2_7 j))
def ones_lit_2_8 : List ℕ := [0, 1, 2, 5, 6, 7, 16, 17, 19, 20, 24]
def RL_lit_2_8 : List (ℕ × ℕ) := [(18874386, 3), (557073, 3), (5406720, 3), (20546144, 6), (22708245, 6)]
def bz_lit_2_8 : List ℕ := [23, 736, 753664, 24117248, 1081377, 2162754, 4325508, 17302032, 0, 24871671]
def EJ_2_8 := exN 24871671 18546919 ones_lit_2_8 6324752 RL_lit_2_8 0
  ((jobs0N ones_lit_2_8 6324752 24871671 RL_lit_2_8 bz_lit_2_8 7).filter
    fun j => !(skipJ 24871671 18546919 ones_lit_2_8 6324752 RL_lit_2_8 j))
def ones_lit_3_0 : List ℕ := [0, 1, 3, 5, 6, 8, 10, 14, 16, 19]
def RL_lit_3_0 : List (ℕ × ℕ) := [(845625, 7), (879450, 7)]
def bz_lit_3_0 : List ℕ := [27, 864, 27648, 884736, 33825, 67650, 270600, 541200, 0, 913275]
def EJ_3_0 := exN 913275 607595 ones_lit_3_0 305680 RL_lit_3_0 0
  ((jobs0N ones_lit_3_0 305680 913275 RL_lit_3_0 bz_lit_3_0 8).filter
    fun j => !(skipJ 913275 607595 ones_lit_3_0 305680 RL_lit_3_0 j))
def ones_lit_3_1 : List ℕ := [5, 6, 7, 8, 10, 16, 17, 20, 23]
def RL_lit_3_1 : List (ℕ × ℕ) := [(16235520, 7), (11906400, 7), (14071200, 7)]
def bz_lit_3_1 : List ℕ := [480, 15360, 491520, 15728640, 1082400, 2164800, 4329600, 8659200, 0, 16236000]
def JL_3_1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_3_1 6600704 16236000 RL_lit_3_1 bz_lit_3_1 8).filter
    fun j => !(skipJ 16236000 9635296 ones_lit_3_1 6600704 RL_lit_3_1 j)
def JL_3_1_g0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 1, [15360, 491520, 15728640, 1082400, 8659200], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_1.map fun _ => 0))]
def JL_3_1_g1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 2, [15360, 491520, 15728640, 1082400, 8659200], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_1.map fun _ => 0)), (7, 3, [15360, 491520, 15728640, 1082400, 8659200], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_1.map fun _ => 0))]
def JL_3_1_lit : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (JL_3_1_g0 ++ JL_3_1_g1)
set_option maxHeartbeats 0 in
theorem JL_3_1_eq : JL_3_1 = JL_3_1_lit := eq_of_jobsEq (by decide +kernel)
def ones_lit_3_2 : List ℕ := [0, 1, 2, 3, 10, 16, 17, 20, 23]
def RL_lit_3_2 : List (ℕ × ℕ) := [(16235520, 7), (14070797, 7), (11906059, 7)]
def bz_lit_3_2 : List ℕ := [15, 15360, 491520, 15728640, 1082369, 2164738, 4329476, 8658952, 0, 16235535]
def JL_3_2 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_3_2 6600704 16235535 RL_lit_3_2 bz_lit_3_2 8).filter
    fun j => !(skipJ 16235535 9634831 ones_lit_3_2 6600704 RL_lit_3_2 j)
def JL_3_2_g0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 1, [15360, 491520, 15728640, 1082369, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_2.map fun _ => 0))]
def JL_3_2_g1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 2, [15360, 491520, 15728640, 1082369, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_2.map fun _ => 0)), (7, 3, [15360, 491520, 15728640, 1082369, 8658952], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_2.map fun _ => 0))]
def JL_3_2_lit : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (JL_3_2_g0 ++ JL_3_2_g1)
set_option maxHeartbeats 0 in
theorem JL_3_2_eq : JL_3_2 = JL_3_2_lit := eq_of_jobsEq (by decide +kernel)
def mm_lit : ℕ := 33554431
def zers_lit_r : ℕ := 6601232
def ones_lit_r : List ℕ := [0, 1, 2, 3, 5, 6, 7, 8, 10, 14, 16, 17, 19, 20, 23, 24]
def RR_lit_r : List (ℕ × ℕ) := [(24600, 3), (787200, 3), (18874386, 3), (20971540, 3), (786456, 3), (18874944, 3), (20972160, 3), (557073, 3), (101376, 3), (168960, 3), (20500, 3), (557600, 3), (18450, 3), (10813440, 3), (5406720, 3), (3244032, 3), (19008, 3), (12976128, 3), (21120, 3), (25344, 3), (15153152, 4), (20546144, 6), (22708245, 6), (845600, 6), (879424, 6), (844825, 6), (878618, 6), (29388828, 6), (11906048, 6), (14070784, 6), (29389696, 6), (14057888, 5), (11895136, 5), (14057485, 5), (852826, 5), (29361052, 5), (26425, 5), (11894795, 5), (27482, 4), (7576576, 4), (29596, 4), (820025, 4), (16235520, 7), (14070797, 7), (11906059, 7), (11906400, 7), (14071200, 7), (845625, 7), (29389724, 7), (879450, 7), (24871671, 7), (913275, 8), (16236000, 8), (16235535, 8)]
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
theorem item_e_0_0 : EJ_0_0.all (sJ 24600 16392 ones_lit_0_0 8208 RL_lit_0_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_1 : EJ_0_1.all (sJ 787200 524544 ones_lit_0_1 262656 RL_lit_0_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_2 : EJ_0_2.all (sJ 18874386 16777218 ones_lit_0_2 2097168 RL_lit_0_2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_3 : EJ_0_3.all (sJ 20971540 16777220 ones_lit_0_3 4194320 RL_lit_0_3) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_4 : EJ_0_4.all (sJ 786456 524296 ones_lit_0_4 262160 RL_lit_0_4) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_5 : EJ_0_5.all (sJ 18874944 16777280 ones_lit_0_5 2097664 RL_lit_0_5) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_6 : EJ_0_6.all (sJ 20972160 16777344 ones_lit_0_6 4194816 RL_lit_0_6) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_7 : EJ_0_7.all (sJ 557073 524289 ones_lit_0_7 32784 RL_lit_0_7) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_8 : EJ_0_8.all (sJ 101376 66560 ones_lit_0_8 34816 RL_lit_0_8) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_9 : EJ_0_9.all (sJ 168960 132096 ones_lit_0_9 36864 RL_lit_0_9) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_10 : EJ_0_10.all (sJ 20500 16388 ones_lit_0_10 4112 RL_lit_0_10) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_11 : EJ_0_11.all (sJ 557600 524320 ones_lit_0_11 33280 RL_lit_0_11) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_12 : EJ_0_12.all (sJ 18450 16386 ones_lit_0_12 2064 RL_lit_0_12) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_13 : EJ_0_13.all (sJ 10813440 8454144 ones_lit_0_13 2359296 RL_lit_0_13) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_14 : EJ_0_14.all (sJ 5406720 1179648 ones_lit_0_14 4227072 RL_lit_0_14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_15 : EJ_0_15.all (sJ 3244032 1114112 ones_lit_0_15 2129920 RL_lit_0_15) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_16 : EJ_0_16.all (sJ 19008 16448 ones_lit_0_16 2560 RL_lit_0_16) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_17 : EJ_0_17.all (sJ 12976128 8519680 ones_lit_0_17 4456448 RL_lit_0_17) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_18 : EJ_0_18.all (sJ 21120 16512 ones_lit_0_18 4608 RL_lit_0_18) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_19 : EJ_0_19.all (sJ 25344 16640 ones_lit_0_19 8704 RL_lit_0_19) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_20 : EJ_0_20.all (sJ 15153152 8585216 ones_lit_0_20 6567936 RL_lit_0_20) = true := by decide +kernel

def TR_item_e_1_0 : List ℕ := [7290622628941632,353633963746443361,11047072917468817,7328190828487777,27128943478140003,21867916772556289,10937866061049026,21792001455503184,7455971620178018,18072703315455073,180198687287043266,21833104434776181,18186614956837059,375200082333239138,350100574659201219,7440129183472226,353633955679429825,10822421601690674,678106995242153473,353632766300928870,7289831535888625,349873954047157392,14578880268400177,43133093482964066,10821634694534985,346454876260878576,18111466216655041,349913091852163682,18111841248732001,7402155324751969,18035921980014433,14503340024142338,371517993767780449,7290622617274369,7289851833492769,14654016820445281,21867557924072738,43133093482964304,349876318804531017,346379723273512035,349911929944286305,25324587488701586,7328186668482147,122485947171185810,25251008261907273,360807514853188754,21869482117801249,382601063349633312,349931882115085827,27128448651916899,10821638676271249,21717623286301008,353709071677735011,65449526905682211,14619212892550849,382601848317078818,14466542169793824,21718405788429505,21833092290014305,368134926829982499,360770725237506145,7289840891939617,678257297223598177,386360651263898032,14466941744901216,187870109985985,4021043328838851,21717623029736641,21867130023257186,386246376567973108,21867134059441297,375199299574548771,3985044584408161,346419660314069283,678334378398414435,364491181210347365,65374393917828195,14653250539988066,7364976239900163,3835142515584097,226241633175842,151871491630371,14579720482342462,25286232357001776,346268579907824834,14654820174451251,14579671349357904,18111470293965506,144127642780265763,25251008261934921,14693166941423859,368174845440156960,14655183014873090,364453612825268809,25251391458625873,21733441089758448,346456825000741059,14579667275590945,7289839816132850,386245585743346654,357238930244583266,353633955635653729,21642873908452176,14468511464727842,7440129268402274,14655199282514114,21829965336590016,11160577087962818,14655582507663555,21869469973048321,113508203996355,7289831536782577,360811045463422563,21792767949186049,7289839858590817,14653246210090272,346419660314060065,346418865154050242,375274464962365683,14505300910098578,10860788878156994,7290614294562912,14578872286740579,7291022023379042,7291405206070464,7327827903605954,65374373320266722,14439695859219266,7220989365110881,109784919360643678,678331712464561347,14505293010273125,678257277787257025,144128532806969208,50348572302588009,14654033127917577,75505158241]
set_option maxHeartbeats 0 in
theorem item_e_1_0_chk : chkJobsTN 20546144 18415712 ones_lit_1_0 2130432 RL_lit_1_0 false EJ_1_0 (decR (unp9 TR_item_e_1_0)) = true := by decide +kernel
theorem item_e_1_0 : EJ_1_0.all (sJ 20546144 18415712 ones_lit_1_0 2130432 RL_lit_1_0) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_0_chk

def TR_item_e_1_1 : List ℕ := [7290622628941632,353633963746443361,11047072917468817,7328190828487777,27128943478140003,21867916772556289,10937866061049026,21792001455503184,7456754377967714,18072703315455073,180198687287043266,21833104434776182,18186614956837059,375200082333239138,350100574659201219,7440129183472226,353633955679429825,10822421601690674,678106995242153473,353632766297389442,7289831535888625,349873954047157392,14578880268400177,458382969885533282,14580038097183841,10972710928761026,14616452727687362,382543919949219936,10821634809518593,368040979589091914,18222617863927394,18035530556871313,14578093603187857,77501260744899,7214686787183952,14655590576464993,7291780447376401,346494809352831073,10821634682103120,349913475076433040,353558411441911536,10971924349805859,678106995242153665,346494805245868433,10821634682107587,21868295835479186,25400302867344387,351828883473187157,526729083110581584,346343317097559651,7289848011456001,21905085663028515,21492996257443153,18376446035920996,25475659742112962,3720056651246645,7364968215791714,18374872367932515,21719188629826851,7289831576577171,7290729886657682,14504925964280929,386320742636757694,3758415861556277,18035530558654562,386020159568529696,7289823381276768,21642494759249091,375350371827964803,21642882232923797,7364976283708707,382564280103183508,14655590575598880,21904718746641744,25438470507122836,7291030347427105,357090206432652577,21717623199605808,14654795673475969,353708676474596545,18376022042560707,346494805103001794,14579671308650832,14693541969083904,14655965733273795,14617235486361794,151871576141041,21869504198186878,368097346388634960,375330032357769411,18037479296752419,14616048948102339,25401085670684402,160282185728901456,364378455975619873,14618421896984066,7366150505760962,14579672939182177,7364984500247572,25550788180686482,10935142844944994,375274460631583008,7365750971812032,18187401876424803,350101752914313411,360847060642253090,21719204853673108,21642486689572035,353557612205927715,7289848013644801,378881037572631649,7290630599358145,7366541798384930,187886418296929,21868703523579075,14540508873054722,14693945707740674,21791993343810434,368134902369700033,14503743717212304,7291804652006497,18261372486666434,21792784170811489,357464364657887329,375198524931557473,14439695854758722,129700621898532961,14665138249255023,7254623659649857,129701408561556579,678184683698856975,151342339160615345,7364218153421103,678257284824474913,408]
set_option maxHeartbeats 0 in
theorem item_e_1_1_chk : chkJobsTN 22708245 18481157 ones_lit_1_1 4227088 RL_lit_1_1 false EJ_1_1 (decR (unp9 TR_item_e_1_1)) = true := by decide +kernel
theorem item_e_1_1 : EJ_1_1.all (sJ 22708245 18481157 ones_lit_1_1 4227088 RL_lit_1_1) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_1_chk

def TR_item_e_1_2 : List ℕ := [21877419611888448,14579259289740385,7290614294115938,14542865214317714,683593352829241441,7328973587163374,18035550857157360,18186227697272977,7300944822619968,371743811150146849,346344515693213282,678108960462440737,21867138134536046,15570601857976418,21718413986393283,7291512814519634,375311242220931220,364304114328748321,21793942085879858,7366545960182836,10821634682102785,21868699360011363,7441295253129410,21868699444946017,360921397957862497,18111466217097409,346342925631955971,25324962474327553,7252267443535969,18186211472974947,7440520606590048,375198521063952578,679238055747274994,346342933659185000,10858436620867392,346352440692483361,7214691161765427,11009101054722049,349911938098478592,108059325863233587,7328186673896265,66050667940193377,14578872284170654,679094811196508257,360921080639997811,108657760204076833,113895336181584,373432221867891553,144127642738669296,109033467805979433,7441686546325534,7296134118266688,349911938098898017,108657862632631635,226608425266467,368021810175723070,353746274337700176,7441707143296659,263031377587346,357315747352234274,22777453898643650,10828010641370403,7446448131669699,354616659161593345,346343520896068947,263398082522451,25362551281761795,22329715202136771,7289456635639634,7326621152898194,7442094276781153,7366545790313569,21878911745611586,346531578202022787,678108161225129761,375350763248447909,7289823381285984,10972323880215794,360808709630893630,7214686831425219,14665130138870881,79202988452846402,21794329311906637,21718793216084306,65374369158482114,189443905339538,346427552823165074,10971936705139252,678107778085771970,349913475849665386,7289831535893232,94605746634031297,7365759040608912,527599869521836129,346268975362754110,10897574419178642,349875915314550814,10860577010878704,76718504268289,14466941745843070,151875439313089,3834754958748770,14579753521960990,15563556867562224,65374760537390786,357427179626813470,43135507408633392,65374365336864969,14579663070053950,21869576817399838,79204146185530659,21793567096728877,79204937227988259,3835142186535757,530524292491368478,353632855644325438,11008713964603394,346457603723352094,25401289596129936,79204150179228864,14580460054785327,21905101930660034,350063398431111171,189435709177347,188661107377726,346493626677587138,14616452644973906,94606088032438370,188661106428099,375348822832171299,94605778909209697,360845507443981872,346494022176692883,94605672106543299,14468886661805571,10971932415510627,378917391050173634,378739753572050113,21716840315312692,371525898550399827,357275827469353202,14618800873654467,79241718476261378,378739794339800365,353668763993462592,7289052939892656,7291013825424577,10972706937716832,75935873442913,94455382738444318,21869490398478433,7440512326364305,75169509373587,360770729273671873,21718422096768242,21644060189912402,360769942650055824,14540520932877314,11048634483591267,18222609585908881,21682415322031297,65599816400418913,678332429654677918,7214785478610346,14504608774029410,8199371722853184,21792769060387008,15788991165041473,7901923680525123,678266759113712736,15413267501983978,8349661121071106,144129982815950878,9]
set_option maxHeartbeats 0 in
theorem item_e_1_2_chk : chkJobsTN 845600 541984 ones_lit_1_2 303616 RL_lit_1_2 false EJ_1_2 (decR (unp9 TR_item_e_1_2)) = true := by decide +kernel
theorem item_e_1_2 : EJ_1_2.all (sJ 845600 541984 ones_lit_1_2 303616 RL_lit_1_2) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_2_chk

def TR_item_e_1_3 : List ℕ := [14586813556890432,364453205096899681,7326621194024546,114290876851346,7253041919772866,678107402928935617,108097297516284787,360921097457059019,353633168800986817,11008717914488930,14504901546028178,7303293098643264,14580824805338401,14505301080405602,14580845361736897,683593357076416802,371742241642630867,18037100321400002,375350001004145905,7291405248537696,14541299698738320,21642478366860482,14580441580151907,368059782208702658,18111466302032065,18111058659025922,346419244389924961,7290614250335475,360809100923397360,360770725236188257,678146932326509762,7291414221503536,65449583803957345,7290251409019632,360770725406960737,79877713173626881,350031337029209758,122525085230544434,11160181546804331,7289835781732129,122493105887786689,7328594353061387,18118633003352208,527454276408391873,10972332034017118,25437371024890369,10858827824545633,346380122764551457,346381293080065681,3758423935831872,7289897441726110,7895661559686435,144130370031180481,357200970485041458,75927593208146,346268192476156656,3795205264883762,678794232162359858,14580458143295342,21874288585199426,14540583357190850,7291462957876514,364310404630981776,21905872203069123,530259512269096032,15115819371609650,7289448481018611,7326621152898195,7366941374358625,7366545790313569,21875788864650050,346532360959812482,678108161225129665,375349972337806374,7289823381276768,10972331949008114,368022597182033566,14504514329355267,10972340196645697,375356747788987489,7327016522827968,7328186752509024,15267675329869825,122486330525958338,15109561426392779,364415328399923714,367990931802346033,65449583803957441,14579654830433377,80628840018561218,7366158573216864,678258067580495040,678145754153632816,108060105195732688,7371287012680809,527454276408391777,14429505304544926,14617614632887394,346456817625544849,7290614292337296,7290628606047937,350025026216085601,678257296969241328,350031443027568688,131126167623504577,360770725322007601,50347372583798977,18072703526907081,349876701768814174,14617614463474178,21793958392900802,15793689159088418,66050742465921218,14580058397004528,357095008553168067,14585182866229538,347632894078336610,18110687576850674,265770902868528,14616065469073822,21829944739065097,50347396974338880,18222609626155113,10897562145245282,11008713794734081,346379735674856690,18336900460976882,122486729929874018,378956545218929490,357389219740204898,353671519856246881,678107390953609968,368060931800157904,7365750971812032,18223017355856018,364302927832864414,368060540507970098,15793687786899553,350176090486086194,11055026709596256,354319210989325918,80628748972595713,357125520731996258,353482076079203426,375198516817187330,14502944482583185,115073635078896,18260964801193057,14503739470479457,7291021979133075,18037096842147841,18300110844860977,18261747558973730,10822409371984994,346532360957577410,14428582705313377,14578876065461761,375273665643193587,678263595467646144,7290607000763240,7214678812320578,15793688564545634,7216335196324129,14517164412179038,678257383938813121,8053778760607603,678195577077221569,678195560770653232,131126110547421038,80628757125857570,678257284831699777,883]
set_option maxHeartbeats 0 in
theorem item_e_1_3_chk : chkJobsTN 879424 606528 ones_lit_1_3 272896 RL_lit_1_3 false EJ_1_3 (decR (unp9 TR_item_e_1_3)) = true := by decide +kernel
theorem item_e_1_3 : EJ_1_3.all (sJ 879424 606528 ones_lit_1_3 272896 RL_lit_1_3) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_3_chk

def TR_item_e_1_4 : List ℕ := [7299338536590144,21869082585188545,7366550039262819,21831913991522546,683594143826577506,7328981740014830,25250213098225392,25400906329844977,14589985360269120,371742245634548833,346342933700310627,678107394775222369,7289048990426510,22784497562880195,7366558066025569,7289947298940050,375236105711782132,364302532505714786,7291788599356466,7289843851413556,18035530472835073,7291409197123777,14505684219307299,7291409282058433,360771108462250081,25324571011378465,346343708304820225,10897953568372226,7252259374743745,10972315768071361,7290231195903072,375273665812648035,29155110365832530,375160161770873953,368059765901672786,357200978637543838,364301745625516276,3869954641875504,350024655262634832,29981222748108339,368060556772509794,346579302315866114,14654025145829569,683595064782461763,7328981740013955,349875523851181392,351790534456344817,21831918109542288,3759198620405568,7365874039595038,7290251705853025,371553601303618754,3833173191122017,350025813388698864,367995660918870818,7329364923170401,346343333190469729,8349661290949633,79214395081490067,29981193193497711,29155191986267376,79205320364663905,12700265778298479,349875523809492482,357314454351258625,108058543021827217,3833177257248868,346342933658732738,11048259455502434,7326621151994977,375198522137570403,368096559553511572,346391456698091617,14503723502777954,7291796668130305,371817508739701441,7328981740456081,144166772515120130,375208023809387631,3692358026726208,349986687519237409,3609320886936673,25401301613959924,22627167238642368,360847855374488496,227024478112034,350061841224143902,14579663156255280,79205817359822018,21868703608960525,94605778909219010,364301766139019209,678219728883674210,349911546850493674,14616067338902211,678107794393234992,14653633722274195,21642478408889859,678146133131633762,346494806004088042,21878952501363026,94606100091399314,371553609543612240,375123392540430484,79204937184636244,7289831545703245,8199371797097473,7289848012317697,679091680080410497,79202980162290922,682071296529268237,21867150238609642,347252473791627361,3645698485501490,21719180519875873,364528077626484049,7216268781855913,108058155591946945,3869966787545188,21718038872033475,364302528555810961,21832313482100833,368173282048404817,7441703023630366,7327420216344913,94605680218263649,379070823635998750,7253062347884832,113524596818019,346380518177069086,21867146244910132,264580544116418,350853192365695728,14429361345090484,347252473874824993,364313641658384115,25551570855324817,681865806473625891,347252473747843306,349951830378568756,7365751015173364,151883720902755,14617243597616642,678107778087094465,8193892235988394,353556829660008962,367984633256617057,7214678633922193,364452817921850883,360771524301431907,346342150899606625,10972698781805666,7441287140091072,353671112084972641,7478859472418594,14503360407123553,94906283922390913,8349661121955936,152645924608030,79202572434036766,678181366413932655,79203355359825322,108058956109461709,14502952987932882,8199371636149057,21642495702350113,94605681415698626,3293936723041]
set_option maxHeartbeats 0 in
theorem item_e_1_4_chk : chkJobsTN 844825 541705 ones_lit_1_4 303120 RL_lit_1_4 false EJ_1_4 (decR (unp9 TR_item_e_1_4)) = true := by decide +kernel
theorem item_e_1_4 : EJ_1_4.all (sJ 844825 541705 ones_lit_1_4 303120 RL_lit_1_4) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_4_chk

def TR_item_e_1_5 : List ℕ := [7297773019241280,364453987854698689,7401774180496995,189443864217842,14466945947397411,678108185687610050,108097305670020499,360771590719227179,353709096306587330,18222621858054337,21794724926401778,14592333636292416,21868299827389537,21717623116887651,21868320297102433,683592582471459939,371743024400411347,25249438747616547,375200494267180177,7289831664175296,21830348475933936,7214686872118369,21867924755948641,367984621238363233,25324571011378465,10897945457117185,346344882398134465,7364976240338259,360884229363754320,360771507993987169,678146916103990371,14503728188308528,29004339922403426,7366178914620144,360846660896400481,79501989432803330,350027382471625918,122525093214411314,18374077336642763,14579667230907170,122489192098847426,7403739186673163,25332528794075376,527454276408391970,10973114622775678,11009579445222913,18072723612614498,346455267512371297,346456445981612689,3759206689197888,7365783754017982,7516024031683681,144128804516495042,357200970483271794,75927591429266,346268192476156656,3795205264883762,678418508423305778,7440125277349262,7292293720952643,7401791546528449,7289856248988771,364310363863231728,7327791126010561,530259512269096032,7526199843601970,14578488847913715,7401765898921203,7290231195912386,7440125022545089,7297667020670787,346382079616148353,678108944067835586,375198900169320481,14503719171990624,10973114621863250,368022597180263614,7291409451033601,10973122784566081,375206458294250689,14616057061352736,7403339569996992,22481571119708162,122486330610893091,21943819688237771,364415328399923715,368062121992573489,29004339922403618,21869486365427906,80628840018570531,14655981954484416,678334003325651232,678145754154517552,108060887953522384,14656372993640644,527454276408391874,21644183852126398,21906655170536643,346531962373355665,7366550036599440,14580460055222978,350025817128496322,678333232629453552,350027529238629424,131126167623504578,360845878309374001,14277893720436002,25286599146876196,349875136254119518,7478863421446659,7442094234774819,23007584948926561,29981222748094563,7290235101565680,357091094764201057,21870268846304353,347632894078336611,25324575212962130,115481493066288,21754816510170526,7327008411559081,14277918110081856,25436513569729732,18112248846609603,18222609670401025,346454888577288530,25551587078281970,122486729930767969,378955770699801426,357390010737550179,353746664689877185,678107390954503920,368135293875104464,14655574353061152,25436913061653650,364302927833748670,368136468098514482,23007583660797026,350175307814115890,11055026708711616,354319210990210654,80628748971710978,357125520307323073,353482858921043139,375273669719609857,21716840273306257,190218382889712,25475651418498242,21793554613076162,7366949569677555,25249435265710082,25514014702606897,11047077249122401,18035522318214241,346382079615673633,7215469588339298,21717627106604545,375198520893613395,678334785657882720,14578864780622211,7215461400240961,23007584354384067,7214769680744545,21806204950712926,678182239190983777,15267674465520019,678270721825023265,678270705517588528,131126110547429774,80628765365403747,678182139998954305,403]
set_option maxHeartbeats 0 in
theorem item_e_1_5_chk : chkJobsTN 878618 606218 ones_lit_1_5 272400 RL_lit_1_5 false EJ_1_5 (decR (unp9 TR_item_e_1_5)) = true := by decide +kernel
theorem item_e_1_5 : EJ_1_5.all (sJ 878618 606218 ones_lit_1_5 272400 RL_lit_1_5) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_5_chk

def TR_item_e_1_6 : List ℕ := [7298555777915712,14616048906312385,7365767280588386,14428982194569458,14616452600713922,3833272166861042,14617239393376606,25399724857774946,10972719377556626,364416036544830002,18261747558531168,14595505439671104,21868299827389537,21717623116887650,21868320297111649,683592582386525282,371818951906012248,25249438662681794,367986598562276497,7289831664175296,14616452686980336,10821634851972193,7289839774545697,21830348475952416,76734851982433,21718014705022754,10897578410236752,353668763896095792,21718022860519201,14579662899239764,349874736804080786,14503735562609809,679026711099820178,346382462925777047,681750745079537472,88369069674046850,28746400806148656,29154596722191556,14579663070007678,88368666149495905,360846660980553982,14504518235474017,364529137718900833,347187506655246386,28706875660311361,679026711269689444,160507648761874583,357275719944741889,347187504977814674,7364588937864338,12739403583277249,14428582662850753,10821630733079234,180197122683156578,160507620057273028,14503735435403518,346342933658732738,346531985973734208,360695753668376112,357200970483257859,367985028713260178,679778158831856737,29981188946766935,364414850176685470,108058171900732513,28762443392242180,678296834305533028,11008705683900503,367985016439322114,364527988275216723,349913108307354768,368076390968355984,14615661691440960,14465372193142512,14578871988607489,11047077122628336,7290235273199856,7364980274739073,7306456748285762,7289845804491553,367985787096126338,350175319999561875,346454869825271810,76718502521953,367984621155207265,360695670347478768,115077755312642,678182140076239969,76339397995607,172984400074953601,678107168421272364,151484103771278,14655682131713278,21494553196382402,14619179979053572,14579671224600770,21530927439544562,360997700460604237,681865031784190704,378767497008532727,14580062603062466,678418508297668802,18224966097913079,347262649598237282,95582661734900929,360885024269429641,364312108759016642,349913475332785347,18073881612610754,18187014659756592,360883059409631281,14581236409306944,29079455965867298,678369602412251330,349913475374609496,7289057100824304,114678135986688,364339705428841200,29981201136210624,7442094233458078,21953993310812257,18037992642250851,14656381210192993,347246994487564898,25286599274269010,349931482646160387,29981188991439625,14466954058210081,18111466302921506,7478488478730434,7441295168194754,22621684922431585,25475635324735587,113516359944433,21754424876553598,14578097553524788,360885007960192706,18074293470489410,14504917854781779,360885807886252225,22555149532711106,18075452158752820,7365763042274112,353632760943892994,18372907359986928,7290626694137858,346343708345518178,14429773106993810,7366166812772496,21491414268074786,11009105384187084,367984629180629281,367984633428255841,14504893306905697,353743912806580321,7404497567332034,7326625228858369,7364972460745825,108061310829957406,95582562025153548,678108568910588929,679101855931682903,15423443265661175,678182140075974910,242777051736311,7290614387662657,7373773901373694,228687412435294,172984100253410497,7381601478190188,320131714473214]
set_option maxHeartbeats 0 in
theorem item_e_1_6_chk : chkJobsTN 29388828 25182220 ones_lit_1_6 4206608 RL_lit_1_6 false EJ_1_6 (decR (unp9 TR_item_e_1_6)) = true := by decide +kernel
theorem item_e_1_6 : EJ_1_6.all (sJ 29388828 25182220 ones_lit_1_6 4206608 RL_lit_1_6) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_6_chk

def TR_item_e_1_7 : List ℕ := [7364968255604928,357125431233853587,14615669970773089,151353434516244674,371524439041892175,3758819427251762,14579663111110994,109784911208565026,364339401488540638,172985582367148273,3758819393396555,346456050523280638,357202544323011550,109784935669745905,18074268912985054,18148239611131561,14617239391595760,10822426800371715,357277289494830334,357314965443772706,172983230101407793,14578093307667573,10933569088045153,14579666976987795,14511685150038626,7289061092739266,7328186666694146,364385630923711297,349989027555276385,14542082541458018,360778683018917570,14579650796041730,14578089315300912,172983625386402913,349875527818862421,346419026188374530,79214395124367553,357200978678595183,16024601261509489,79211264049423600,79204146187290831,7289831547472719,8349661206890497,7289839773656065,679241969576031937,79202980163185066,173040766705064463,187878356738901,122487117146072258,349911538863994379,14428990264255537,8199371626758337,14578872159131187,75939778667616,353594014689164542,3608517743069235,360847039960217090,18074278185744625,10822829215638336,371517215128879298,14580038140545218,14504514075445440,14616856422228574,151343107992668162,371602657735713903,14580437588232384,21831905837795568,14579754626112766,25362143555148433,14428599055663298,109484336378659105,353671112126546114,368060540590250595,7366142351600738,367984621198540897,14579663069095011,7403331414519024,7289839773656162,21717623241188594,25475635109735521,14579279760752784,10859989899184272,109484423177900835,349986683355669698,678182144109290593,14465372193148624,678143789104997570,14503719215344042,10896779430351458,8354363783100193,367985008244441282,113512152587043,371591569048356962,7289460540854785,11047068841034067,346418865155819617,10897170894632641,21681632605833314,25251000100955234,94605688471707456,25361364626574146,349911518266884435,357126588108928657,113903616840192,79211264093213328,79241323061629451,21904702322051917,364339400384352286,678146133303719569,18045110846335018,14588346459294531,3609304576828706,346305750836730721,678144172074923568,7402158305852458,79202980331278849,227028424900811,346494022220491971,7291780275746403,7299305921645377,7289839774103137,368134127808095331,80628749012841987,10973489734900417,153068290024449265,349911526592445406,151341530330986129,21867912628171605,94605778909209697,7290227033657904,153068285863084082,357098106970303777,679091680080410305,79202971964778730,3683283172720141,7291001764694114,526690727936409697,349884211180633054,25401664498162369,10858440669378192,21754799947874403,153068285904238224,11008713835860481,367984617076569746,10933577241343491,79203355190830176,94605684379605517,346342925673552577,226233310454977,15262981912470722,14579667233109505,10831215057389760,18035538753093314,357277286414928674,151875396426531,14428974082457378,10972307487831841,360770729313945793,368134922753127937,357125813683282752,7290616011798529,7401765943162416,75935745169920,7290614292793537,18035522318647440,7214695025845345,7254232404609075,158989355212030,109033479962025793,15417963961141441,22627164912629857,81154770274835710,678120383407933537,151342395472301104,15273153771817071,7297740396241922,21791985105688606,122502515288870878,678190097783448399,95582579274825140,7290614207943262,8359836983036738,151342304935673086,678256503008016495,7289840895474935,108035140802]
set_option maxHeartbeats 0 in
theorem item_e_1_7_chk : chkJobsTN 11906048 9503744 ones_lit_1_7 2402304 RL_lit_1_7 false EJ_1_7 (decR (unp9 TR_item_e_1_7)) = true := by decide +kernel
theorem item_e_1_7 : EJ_1_7.all (sJ 11906048 9503744 ones_lit_1_7 2402304 RL_lit_1_7) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_7_chk

def TR_item_e_1_8 : List ℕ := [7440113088350496,357125439472515219,21904718662149217,151353434516253891,371525221800566607,3759610423703090,14580454107562226,109784911292614850,364339409642267614,172984791456516433,3759610390732620,346531195186166014,357202544323896286,109784927515143505,25288164787758046,25362135316035241,14692392293124336,10823217711888386,357277297648557310,357314965443772611,172983238255143985,21867133846201462,10933569088045153,14655602637200019,21726371851402851,7289069246475555,7328186666694147,364386421836121921,349989035709003361,21755978416231011,360779473930434243,21794329343669762,14653234063111728,172983625386402913,349876318816198486,346494961847702019,79214395124367649,357200978678595183,23313641799158641,79212046807213392,79204937184636207,7289831547472719,8349661292719105,7289848012317697,679241969576031937,79202980163185066,173040766705073679,263031344105302,129701012935910691,349911547017721356,21642886054978609,8199371627643169,21867912782599731,75939778667616,353594014689173758,3608517743078451,360847039960217090,25288173976467697,10823611973437248,371517223282606370,21794716773108003,21719192623082784,21905896959877822,151343116147289091,371602665889440879,14579654830442688,14618010048851184,21869577921551614,18148247679499921,14428590817886499,109559481127354561,353746256874357027,368060540505325154,7441287099402338,367984621112721505,14579671307756642,7478476162320720,7289848012317794,14503727536285010,18261739319897185,14654424507678864,10859989984118928,109559576164373282,349986691509396674,678182144109290593,21679267982996177,678143789104997571,21717615005182378,10896779430351458,8355146540889889,367985008244441379,113512152587042,371591569133300835,7289460540854785,11047068841033971,346419647914494049,10897170979567297,14467728662268003,18036321468392546,94605696625434432,18147468837620547,349911518266884339,357126588108928657,113903616840192,79212046851003024,79241323061629452,14615661784402765,364339408538088478,678146133217900177,25259006636173450,21877386996943682,3608521734104258,346305750836730721,678144172074923568,7477303053663370,79202980246344193,152658281152716,346418869318069442,7290997517956706,7299305921645377,7289848012764769,368058983060284514,87917789550491138,10972706977110721,160282185813402961,349911526506635230,151341530330986129,14578872091407190,94605778909209697,7290227033657904,160282181652037682,357098106970294465,679091680080410305,79202971964778730,3683283172710925,7291784522493027,526690727936409697,349884211180642270,18186985950543553,10858432515651216,14540904158036066,160282181694076560,11008713835860481,367984617076569746,10933577241343490,79203355190830176,94605684379614733,346342925588627137,151088563528897,22552022450119874,14580449990014465,10831215058274496,18035538753084099,357277294568655651,152658154216226,14428974082448162,10972307487831841,360770729313955009,368059786159044097,357125813684176704,7290616096733185,7476910690973232,75935745169920,7291397050583329,18035522318647440,7214703264506977,7254232404618291,159772112116990,109033488115752769,15418746718940353,15413269207726177,88368666064674046,678120383408818273,151342403626028177,15348298520512623,7298523154031619,14653234063661086,129717201990225886,678190888694974287,95582571121098164,7290614207952574,8359836983036739,151342304936567038,678256503008016495,7289840895474935,108035131683]
set_option maxHeartbeats 0 in
theorem item_e_1_8_chk : chkJobsTN 14070784 9569280 ones_lit_1_8 4501504 RL_lit_1_8 false EJ_1_8 (decR (unp9 TR_item_e_1_8)) = true := by decide +kernel
theorem item_e_1_8 : EJ_1_8.all (sJ 14070784 9569280 ones_lit_1_8 4501504 RL_lit_1_8) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_8_chk

def TR_item_e_1_9 : List ℕ := [14587596315564864,7327008370432705,7289831535441505,7216651837145234,7327403996041921,3834837682431122,7328190702046558,18185820914209633,18185824255896914,364416028306159154,11047085235192096,7306464902021952,14580824807107873,14655590576027233,14580845361746114,683593356991472929,371818169319870552,18037100234695777,368136105299242225,7289839732958304,7327403909803152,25250217260018882,7289831535017762,14541299698747584,151088858155202,14655191083661089,18110683288549200,353593635371689008,14654416481367841,7289831450064724,349876310643256562,7366541797500049,679026711098926226,346532752593055895,681750736925810496,88369069675835239,64815879755340336,65599799579421801,7289831535069022,88368682628607267,360770725236291838,7440121199600931,364528354961111331,347187506655246386,64775563617475395,679026711183861033,160507689955182743,357275711707868163,347187504892898642,7289444190053714,27167187008332899,7216268610217059,25250987828335297,180197114529429793,160507620056388297,7440120987459838,346494805146372193,346456841400262464,360697319183973936,357200970485027330,368061739148298578,679778158747797795,66050667982681175,364414850176731550,108058163831064770,64831938564837897,678221689559510313,18222601643608151,368136871450541569,364528811801641203,349913100238580976,368001246220536048,7326637465715520,7251492712546032,7291413273097731,25476426234017520,21794737116266640,7291417350864771,21884537823584065,21719194747790114,368135293748138881,350176901822595411,346379733231187969,226233563950370,368061347641107747,360697236287749872,265383558388225,678333228551286051,228194409215063,172985182747808642,678108733936842540,77122112865422,7365858836274430,57567986703148129,7330139441404425,7289839689606241,57600406303801490,361377337988652877,681864240786854640,378767497008523511,7290239221804129,678794232035838049,11011062068528375,347262649768097377,95582661734919267,360809871287426953,364312108760786017,349913475246965858,10859985821878369,10972336111243824,360807915086493745,7296150429287232,65524658653219009,678294457581275233,349913475289665624,7289048863038192,114678135986688,364339705428841200,66050680085402304,21793958391630238,15115821260028194,10828010641361090,7371295230118178,347250908446373473,18072703398611186,349931482646160386,66050668110500617,7253050199579426,10896779515737889,14617231366136929,21793159241376865,15411702925965601,18260956692172994,263797616019601,14615665681684318,7289048778089524,360809871280307905,10860397595762497,7440528716955891,360810654984714338,15341253912732769,10861564522641460,14503747634011968,353556841592010241,11159003331486864,14654021067187201,346493214998406433,7215094473537170,21718030801020144,57560885232514849,18223001089109100,368060548703256770,368135697527064771,7365359592032451,353668768057884962,7329352734595777,14540529171548161,21718402051286307,108065265386702590,95582570093070348,678107778168932353,679101855933443159,8209547560757495,678182939055399166,167632304828663,7364992600203073,14512524942516478,157456452734302,172984100253410403,7306456729504044,695855540231422]
set_option maxHeartbeats 0 in
theorem item_e_1_9_chk : chkJobsTN 29389696 25182592 ones_lit_1_9 4207104 RL_lit_1_9 false EJ_1_9 (decR (unp9 TR_item_e_1_9)) = true := by decide +kernel
theorem item_e_1_9 : EJ_1_9.all (sJ 29389696 25182592 ones_lit_1_9 4207104 RL_lit_1_9) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_9_chk

set_option maxHeartbeats 0 in
theorem item_e_1_10 : EJ_1_10.all (sJ 14057888 9568672 ones_lit_1_10 4489216 RL_lit_1_10) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_11 : EJ_1_11.all (sJ 11895136 9503072 ones_lit_1_11 2392064 RL_lit_1_11) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_12 : EJ_1_12.all (sJ 14057485 9568269 ones_lit_1_12 4489216 RL_lit_1_12) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_13 : EJ_1_13.all (sJ 852826 590154 ones_lit_1_13 262672 RL_lit_1_13) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_14 : EJ_1_14.all (sJ 29361052 25166220 ones_lit_1_14 4194832 RL_lit_1_14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_15 : EJ_1_15.all (sJ 26425 17705 ones_lit_1_15 8720 RL_lit_1_15) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_16 : EJ_1_16.all (sJ 11894795 9502731 ones_lit_1_16 2392064 RL_lit_1_16) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_17 : EJ_1_17.all (sJ 27482 16714 ones_lit_1_17 10768 RL_lit_1_17) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_18 : EJ_1_18.all (sJ 7576576 1246208 ones_lit_1_18 6330368 RL_lit_1_18) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_19 : EJ_1_19.all (sJ 29596 16780 ones_lit_1_19 12816 RL_lit_1_19) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_20 : EJ_1_20.all (sJ 820025 524585 ones_lit_1_20 295440 RL_lit_1_20) = true := by decide +kernel

def tc_e_2_0_0 : List ℕ := [3618827718681408,11084724193104478,378843065921355312,32575643674228369,122497818755392320,349912729104343883,173023525564890772,3644915810853995,357201432609759838,122486334482276208,375426324658207119,681751125171620401,354320776545445936,353790221472944785,678109426409525904,346382480436444592,346380923069282352,378843065923674142,10858524093897982,3720484848849552,29166476449012990,349884317220945508,8579795947835904,349987870964201520,349911934372601664,369049147077567070,122486342584924080,681753476749648719,81155157618365495,357427168224201265,357174866197778014,679472100323278945,79202988569946832,112725406831215,29170447314050302,172993580874256900,109484336122537069,109484723552408212,95582557777536144,131126423066261040,346354022516848129,29991352865154484,109784915213902656,172995121886197393,81155153584825458,681714350867658244,681827067989371127,678146940648319412,678951567639264688,350213279806034999,8059262270727312,354624486568289425,678418663046865457,681826293641024759,679101859965626615,371629141337752823,10936313040789312,350184896182711104,109484332176176788,357125423250000532,354621356783258113,122486367130620340,357102069726744975,349884317189726016,346356370786678416,357174898783515456,151379485942182720,368022585819248751,81154771566409780,357204093744232081,95582661734896465,30226958543250820,94605705707014704,349915044714029713,29999176028223121,346342958131147584,32538566595027457,526926851505354673,109484455792943710,371629145329377886,131126447613289393,109033467677259265,349987845623750686,357162994511999808,357174898813191313,368212790776061760,29996049155872798,32576063892001152,353518869729268224,30226958839222704,357427179372331057,357200962681365385,349911666390372958,3720068753662558,122494744790573662,354852273246889359,357200682467194416,122523914931102577,346342542578454543,375962470115636880,80629144638558814,349912704676198321,350177659948934089,346304973939430035,11047064806209313,375423552391035024,681800176762495588,354621359613986512,109484336253031252,681829396046615134,347106884832913655,10821630647259700,375423552385726608,530258925285942148,109033471839182878,3608158852113865,353556969417024094,347106884832470164,28894333748134036,530525454273958321,3720068969501950,682052210010825310,349952617169741879,353594517669356593,122486367045662209,353566409834160975,122486334432957025,354621359572434539,29194135006427188,80629144439546736,346308129771102820,349912408974423985,353594006662783582,3946281936680785,346342933700296801,29690769499333776,3685347762329089,357203322960003457,346352514095937172,3720060561323568,375426324092446084,122543895966290356,122486367130154511,354846790863014415,378816553567572528,357201737017676160,10829543542898784,349912700811355102,376263043249508400,357126013358346244,95583153382249104,10896775311029904,354320776630537822,678445171025564308,357200986878306736,28856757423449137,28893192568759440,679246666040955313,122497818742445488,349950272942038863,371599526704108083,678147308471536129,122523544303102000,32540897966805615,679246666083427249,678946087994998192,349911917841983536,8053778633638032,80628757137515376,122486334688646065,112729735844459,109484340326364721,349957839334249054,122525896274256432,346576325694262095,122497818742448740,379068499912610411,678946088334735412,122523931265394736,7327799662404203,367998058113716784,122526260910176305,8579793114445835,122523902770733665,29996044994437643,11047068940723060,7297789361960449,354320777452276275,109484332388513332,379033271947240030,354320777792010292,122494687720694640,349911530497926251,681939789161554752,10829592509978032,80628753262685328,32501009934094942,29996046240528436,122486367388520836,81155190289130319,679246666079860273,375464264289565744,349989406701458014,80628840018645598,152767710904039009,349882694631470929,109484336422043137,3948263249551966,32500977319223902,122485975966716292,375435039883060043,122494687753720708,349950272940204875,371599526704108080,7300920393119233,346379748598172548,375435039873646419,122494687756849588,80629168845279851,10821717575766622,80628753262685328,354320780580819550,678946087088644756,11161763368953904,678946087047048289,371628750780316720,122486334516131329,122525867864047221,839883750197771,349986754062094942,368212428262817619,679091680943880196,357091392588006448,679091684114354833,11084724193002730,80629144472162739,375461551974879838,80628840018547636,682016896066074628,349911918662990896,122494687775866416,122497818755392335,349987058385961074,122486334687788545,368021414932664949,122486062170149470,346270165932888597,679091684330257968,338185269099754,109484423178375556,122486342838833664,32576426401194827,347407465951093681,349912449148181758,28896687386085936,122486342584919092,122494687756849551,349911913737839439,357102069694129011,29156285899068240,681976554343796788,357200571246576688,357200666754504628,131126031730709041,349990194441959568,354621355877339184,349957839399215716,371599526704117296,346342266408531888,80628897094645249,349990197951828574,32541206706049584,357426084095402590,357125809428002452,347407460653683556,679246670497347124,3720060473722288,357099721453380244,122486367388078468,349912729104343883,375162897175985812,346379723273065296,152767879454205025,29159301421315728,80628840019026868,10858811557787233,354320782748794704,375461907862469041,349987846168590388,10912564790968416,349957839335478148,29194608416085840,29196902290039390,375426324658206772,152767719015289393,122526675337384080,122486358891483755,349875148576711499,367949792385262227,346379723273074608,7289835653440609,80628840018645598,346383274518913636,122543476006436353,80629152498906731,122486334517458769,94606271278511723,347106884832916993,79202959778451891,353784607805330029,29194917158232676,29695466909546884,122544291464930737,357391555739187087,357400300399050288,346342233793623696,131126110037816833,349915052949305950,346570708274828112,122494687714796976,349912729393067535,375161331702878666,34381889889292900,349987066582187572,357089015735009376,11046702263058576,122543500210140721,681753465115200395,3720843361577008,153068285902468609,32575280834700435,354320776886072833,353819860482866740,349952647384774660,109484423177900977,679246667325978673,678144168125016784,357166713881771434,75268835578417,109785308616488593,32500252231930513,122524686556089124,353784636682666383,349987066580828593,172986340835381856,357200954174924178,109484423177900692,131126143162458718,10859594314692097,152767710906269520]
def tc_e_2_0_1 : List ℕ := [681939760650352177,152767708067544112,349873978807374384,79212829610156880,28859105922573133,1140462741441412,80628753092792880,353820231477090910,122497818742449076,350137356050064207,353822209053172318,357125809426801246,349986671210451889,109484332143141696,378805073586823774,122485947214091089,10933952283675474,79202992361573232,10861654021268079,122497769862554185,32801110588449615,122494687711262308,122486367090807181,29159688649171787,679246666040955268,375461549614284016,679096377660492624,357125805477210352,3617213286085440,80629169185018660,349987066580949598,349911522641056132,678116469628799859,682014905399044522,109033863431170096,95056544584447492,371819379934302814,29197289902629696,357102069694129012,109484727519310656,94606075632886320,679246667325983280,3608122159016656,7289971504811614,349931096568576048,353519281462109040,378808204631214960,79216792276778932,357426898958794863,109033586796335668,346342152097511473,75940122419859,109033611767287390,349986671126093854,349931478590535216,679241971034044417,357089019853466612,679241973610861204,94605844988364202,350139334426638384,368212428262817712,679091681278310404,346270548903249908,349987066581302832,79202671123683358,7292181006268431,79216792276318131,32463705534271887,122497769862526852,379070848143517071,312458815005504,95056964802286174,349911522300516958,109484931641458227,80628840018682462,349912313255367262,80628753004770864,122486731132193281,678144196918338155,10822054641068080,122486733963809376,354320776512856911,681942109136933424,29695467074108848,679246666083394992,378808208737626160,109484440080570292,349912696410694512,357163410678489694,679246670245197364,122523906804214480,122543484243337839,346342570858575375,109784923276446529,28893551032821120,28859139473357236,122543483902908004,357391555739187087,357400300399050288,346342233793623696,131126110037816833,349915052949305950,346570708274828112,122494687714796976,346380110873261583,683630525885502001,354320776846726384,122486363269162416,7251888169193869,353782648632195216,530259020368073092,346342538161373328,3685619172557188,122486334390968883,349875148750119759,681714338860108608,3946281936704938,10821634640110131,7290218752091280,151355750190768961,11162554240656789,347402769400774800,353781864200982625,371854604344494916,346608681124909968,34342360676305777,357200595410494608,109033467678572688,8199377782322836,349882645707772752,94605676098039172,32540839490658867,29159721595736497,353793352517083972,80629356724314724,80628753090138673,1140466000384849,679472100407784961,378845769447586864,32540810953019953,347106882002172337,530334453174428308,349888173934355038,378769877782815600,678107378508899377,346567980854036468,79206119344973233,353781868192031339,32779743478719364,679246666083399219,3723191758800304,350137826315543134,681751125171620500,678144172205851696,681753468628538800,80629168845285424,3945973151421264,678114953067815475,357126622011538480,122523906777375601,122524689562007055,378816553567600146,95582957692796980,3946005766328881,122496310302614110,349987055851620879,353521629735478128,131126423407317937,354621359613989425,3644532628185748,79202968142876254,8349665155932783,8579793369249793,346380110533071408,80629144383791134,79241314907469313,32576459102751567,29168041974358848,122494687757296516,122486342544691599,122526676240644491,349912696659305291,109484455792808595,3645706652181316,109484455792906846,349911666390749572,3719677290140307,7327407943389790,682016985910619280,679246667325980080,678144176279628496,10859198947846570,10858539297526416,109785059245232976,109484336419813297,357166208509567876,354846791026690704,375435039873646128,32465753219027332,109484731927028544,122496253272433156,349989406701801997,349963318652101489,109484423178370608,681751900194158641,346308101193205168,679246666080731281,122523931266270928,839887221067791,371516053136537476,353594006663099905,357426784822966321,371607411358116961,349987457963382814,679246670114824798,357166545832831408,375426690976244544,347257171327928836,122526251901794353,79240540264911371,109484455793278477,3869966743899742,151379889794059870,153293724140954223,151355750174701489,3720460006347375,353481689073688606,10859289950011536,122524719340866192,29196475120760847,349884292730250048,681826264845525508,353819861728967914,353822210002335796,122497818807034704,679246670245197327,122523931266270928,122524331098411023,378843424344686607,109484931471570864,357099721451168689,109484455792808836,122494687756854193,346607893050315371,357400300399022641,153068298006532659,131126031690928273,679246666082505265,371553606032505904,357427203885425520,369049147117724304,10897162654644144,354316081500076176,353819860482866740,3946005765923716]
def TR_item_e_2_0 : List ℕ := [tc_e_2_0_0,tc_e_2_0_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_0_chk : chkJobsTN 16235520 9634816 ones_lit_2_0 6600704 RL_lit_2_0 false EJ_2_0 (decR (unp9 TR_item_e_2_0)) = true := by decide +kernel
theorem item_e_2_0 : EJ_2_0.all (sJ 16235520 9634816 ones_lit_2_0 6600704 RL_lit_2_0) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_0_chk

def TR_item_e_2_1 : List ℕ := [346342925632850112,21491579293005456,357125422314184524,151381862756278129,678222472614999855,10830261069999191,681976575880874833,454550600445384106,7413597123969121,458345784770502910,681826264761005712,86790622580492375,357353714291853505,14620778195480401,393249881484974594,21491791142570594,349875527819747148,355152852153194448,379906417580364336,173021585063233777,678182136186691414,7373602670701271,454487347230626655,346455255534801840,160507629313823376,378842764152061488,160507619929898548,372643604480931889,458084376288345936,378842690509273023,357212703706582848,347171067873741410,28714711048976016,458084351920919053,357180402555445119,15331861541173299,679461924431315138,357125805478730882,350062985933148831,350148702125583168,349987091300053968,458121178268199744,346466699246375572,3874296672382512,353669151158424958,357323484137319985,21529365705783135,904068986237868,350108797491136767,371517296790458929,18075174828521524,14470464241193520,172983609205480563,350041651504376662,18074392070731825,371553601272680304,350213308552959358,371608194115892784,349951059990581906,357398628895189874,353669933998077841,354384962684637698,371553613418336112,18223482199675728,14578485080708210,364414845973266675,21501606170318206,129739376262915286,364388770144277010,347633676837011283,18525146673498960,678106996446247008,129700635076639971,109559896752444114,681901409679570672,129740175583397585,346418873863838319,360887748985534466,679472883080793790,458120362886647505,349912407275721264,18223903182279600,679086204939012290,131201172401247459,3795716355669552,362061468383643457,364313625396512592,349915044883438708,679247453087930934,347633678250327473,389714898384769873,678146561330277937,94079662950049922,349911538608845086,86790623599766210,86791131934649904,371517610499725872,129711722697068400,109559481085785711,14470456000762562,129700242620177523,349959298862813007,357200656816946736,129700246527613874,357362594041609839,21505634155123298,28705713623603820,129737810792019853,190226620684911,87392188080359521,7381577025948480,357327561044915858,367985399720407924,354391224749646673,7365763161695424,371856239151625874,682052503216601233,10905471047624842,371631102352017457,8124226876759153,15783512792905729,378844215224896321,357127383308509150,386207622931696368,18450795728728948,360846664974591170,376032913102490306,378844743165355104,15338122625131486,8124226877191969,682054854580492318,350137388948375636,349986769859842993,353669942035417970,678144657474367774,350026204556575874,3691575257799219,18524379020047390,378965171517788018,87391874966100627,678146231823161374,94079756841321602,28705705471203987,376108061069887698,681901417663968286,357203005090321546,18150991547503541,372642902492060209,349951067929340785,79212046818742129,679016535292343916,350026208676367498,7373667900529201,371781399960769918,360854561602607761,679016535290593008,3947859340905699,678145362605812514,347252474690944138,349883428468225875,347246995386415153,349987091130058992,371628743564408882,371517594158656320,682840728251992944,371703902945330306,18149911206106033,683630224744370736,18036700488844515,393384324512586290,346459957732325378,440085643668619778,350038349278106256,21500815301172337,357136083335480844,681865406900754100,28705689164207234,21529773517764109,678144955012770636,357125822764924034,86791038421594178,360883826519980081,354384968037290833,458121178268199744,458348157603537459,109559481052759872,349913500644395714,129740146933598066,458421440611079055,371630311441947697,4756]
set_option maxHeartbeats 0 in
theorem item_e_2_1_chk : chkJobsTN 14070797 9569293 ones_lit_2_1 4501504 RL_lit_2_1 false EJ_2_1 (decR (unp9 TR_item_e_2_1)) = true := by decide +kernel
theorem item_e_2_1 : EJ_2_1.all (sJ 14070797 9569293 ones_lit_2_1 4501504 RL_lit_2_1) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_1_chk

def TR_item_e_2_2 : List ℕ := [346342925632850112,14277675349440144,357125422313299787,151381862756278129,678222472614999855,10829470158482423,681976575880874833,454550600445384106,7413588885307489,458345784770493694,681826264761005712,79501582042843127,357353714291853505,14620778195480401,393249098727184898,14277895267797602,349875527818862411,355077707405383632,379906417580364336,173021585063233777,678182136185806677,7372811759184599,454487347230626655,346455255534801840,153293733523985040,378842764152061488,153293724140060212,372643604395112497,458084376288345936,378842690509273023,357212703706582848,347095140282321506,28713920137459344,458084351920919053,357179619796770687,15255933949753395,679461924431315138,357125805478721569,350062985933148831,350148702124689216,349987091300053968,458121178267305792,346466691007713940,3874296672382512,353669151158424958,357323484137319985,14315469915944799,828141480637355,350108006579620095,371517288551797297,18075174742702132,14470464241193520,172983609205480563,350040868745693013,18074391984912433,371553601272680304,350213308552959358,371607411358103088,349951059990581906,357398628894295922,353669933998077841,354309035179037186,371553613418336112,18223473961014096,14578485080708210,364414845973266675,14287710380479870,122525480473076949,364388761990550034,347632894079221587,18525146672614224,678106996445362272,122486739285916899,109484752004633298,681901409679570672,122526279793559248,346418873863838319,360887748984649730,679472100323003998,458120362886647504,349912407275721264,18223903182279600,679086204939012290,131126027653436643,3795716270734896,362060685625844545,364313617242785616,349915044883438708,679246670330141238,347632895491653040,389714890231042897,678146561330277937,94079662950049825,349911538608835774,79501583062117058,79502091397000752,371517610499725872,122497818753503088,109484336337974895,14470456000762562,122486346830339187,349959298862813007,357200648578285104,122486350737775538,357362594041609839,14291730211557986,28705713623603819,122523915002181517,190226620684911,80178292290521185,7380794267274048,357327561044915858,367985399720407924,354316080001835857,7365763161695424,371856239151625874,682052503216601233,10904688289835050,371631102352017457,8049082128948337,15783512707971073,378844215224896321,357127383308499934,386207622931696368,18450795727844212,360846664974591170,375957768269744834,378844743165355104,15262977877320670,8049082129381153,682054854580492318,350137388948375540,349986769859842993,353669942035417970,678144649235696830,350026204556575777,3690792500009523,18524379020038174,378965171517788018,80177971022535315,678146231823161374,94079748602659873,28705705471203987,376108061069887698,681901417663959070,357202996851659818,18150991547503541,372642894253398577,349951067928446833,79211264060952433,678941390544533099,350026208676367402,7372885142739505,371781399960769918,360853778844818065,678941390542782192,3947859340905699,678145362605812514,347252474606009386,349882645710436179,347246995301480497,349987091130058992,371628743479474226,371517594157762368,682840728251992944,371703902945330209,18149911206106033,683630216590643760,18036700488844515,393384324512586290,346459957646505986,440085643668610562,350038341124379280,14286128599817329,357136075181753867,681865406900754004,28705689164207137,14315877727925773,678144955011876683,357125822764923937,79501997883945026,360883826434160689,354309040531690321,458121178267305792,458348157603537459,109484336304939840,349913500644395714,122526251143750514,458421440526144399,371630311441947697,4756]
set_option maxHeartbeats 0 in
theorem item_e_2_2_chk : chkJobsTN 11906059 9503755 ones_lit_2_2 2402304 RL_lit_2_2 false EJ_2_2 (decR (unp9 TR_item_e_2_2)) = true := by decide +kernel
theorem item_e_2_2 : EJ_2_2.all (sJ 11906059 9503755 ones_lit_2_2 2402304 RL_lit_2_2) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_2_chk

def TR_item_e_2_3 : List ℕ := [346342925632850112,50347154298631824,357125422313299787,151381862756278129,678222472614999855,10829510927117303,681976575880874833,678181369930372522,678938259468691877,349890579241225637,357200681532931632,347863811700478513,14578954116862800,357203324111473200,18526715074271091,355077703287816386,678143949884089590,346418871035739174,681751117171837488,357128940500741111,18150710441352766,679703017992348866,131652040888113143,43133885249108017,678118116715615023,349914257879778725,108657748016386562,371931673037561665,371556764779945534,678144732641432114,350111170170833958,43170678384330579,393195296882644815,357098090662421136,50385356677684798,3720843239979851,681750831274823326,108658131411429797,153293893283552830,50355648275627665,64774792999028939,10912475108440914,349960880718107184,50347376702673456,349913989268186315,378995006671101502,389709329389245072,678144984649615921,349911535767829542,3874296671936062,353669151158425438,94455383761930801,346456059658947219,679238056641710640,678114871487190437,50358771154374053,79877696906875691,678938259514277378,378767492932120997,346459972338952849,79877474672251490,50347384687164670,681715113294255947,64815088758894824,349911946383174157,357278453077358641,349951059948164928,357398669662976882,357127372144694161,50347376531495522,350025907579900523,354312948970640208,376254436653140210,7289061178558513,678116453354436144,349874746662206696,681976551679806193,11161763539708336,109484752004353630,109484340200778481,109484438805872737,349911927411259490,364490793790792563,371553353760250416,393497438248586067,131126019626649794,3621176022883441,14579794800250462,349911640995254834,350212492671539038,364388672267310962,94455790383089858,122486729889273694,364388761990550034,131126028857063520,347407464083406386,350212509235063730,109484744192414832,131126167623639646,15793687658184336,386132192197857942,3721631005292595,18073184890181470,43171102167519792,43171049936664591,79877424221065839,371517610499725872,122497818753549168,109484336337974895,14470456000762562,122486346830339187,349959339631493967,357200649002958384,122486350737775538,108657744279289455,131126423067155091,3870350181338782,349987466202044254,368060544583180894,681902200547288066,153068376398562346,131652444540930146,14466270799618707,79202984494855969,14541707385967211,368892595644696674,357323541214164820,80177884570192756,371629924138017937,79203347168491345,64783472469746795,364414561439524050,364416413205220273,357248396509696656,371704450814600211,14616456678033653,79211264093674178,369280060707672971,79202965017807793,79203351157318859,378993710834399339,350290001975473012,347252473708475955,357201448407931441,354312949865532002,18148642973383488,80177884688236082,357314075849668657,94455489244170486,678941394789515187,368894162145393706,678938259477592896,3795217664487656,79241718561344350,349987079712951181,368740744931183474,369040536784701073,50386514465650609,50385753284327435,64813523287546475,357171686211455821,15262978777823283,364340488146389186,94455390816045888,364415657483672211,371703902912252736,15411702757865521,393384324767390258,678941390543215202,357353588980464682,678144954842090356,360883043852434474,678145737717932691,50347401078032372,79240556485661195,108657743993984845,364340895703207582,357323524905853587,530305185200656898,346455255280113502,368059378686350018,18524134914195702,378767974297485552,357126589217028144,346459959982394014,350287332203990686,357098066210543474,18111885972166516,3644932381571954,353669933912676190,357127069770354334,350034484377516864,371602568091622032,79877305578912627,681901434055383696,50347381506325925,369040540858915019,371781388879317936,3769117201014334,368892599764591198,346431515536249394,109484727853704051,43133486055345073,357428745057798351]
set_option maxHeartbeats 0 in
theorem item_e_2_3_chk : chkJobsTN 11906400 9504096 ones_lit_2_3 2402304 RL_lit_2_3 false EJ_2_3 (decR (unp9 TR_item_e_2_3)) = true := by decide +kernel
theorem item_e_2_3 : EJ_2_3.all (sJ 11906400 9504096 ones_lit_2_3 2402304 RL_lit_2_3) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_3_chk

def TR_item_e_2_4 : List ℕ := [346342925632850112,57561058242197136,357125422314184524,151381862756278129,678222472614999855,10830301838634071,681976575880874833,678181369930372522,679014186974292389,349891361999015333,357200681532931632,347938956448289329,14578962355524432,357203324111473200,18526715074271091,355152848035627202,678143958037816566,346418871120673927,681751117171837488,357128940500741207,18150710441352766,679778162740159682,131652040888113239,43133885334927409,678118116715615023,349914257879778725,108657748016386562,371931673038446401,371556764779945534,678144740795159090,350111170170834055,43170678384330579,393195296882644815,357098090662421136,57599252467523134,3720843240873804,681750831274832638,108658131411429797,160507797227118142,57570334976982673,64774792999028940,10913257867124562,349960880718107184,57561272492511792,349913989268186316,378995006671101502,389710120300761744,678144984649615921,349911535767829639,3874296671936062,353669151158425438,94455383761930801,346456059658947219,679238056727530032,678115662398707109,57572666944212389,87166737444524844,679014187019877890,378767492932120997,346459972338952849,87166523363627618,57561280477012222,681715113294255948,64815088758894824,349911946383174157,357278453162293297,349951059948164928,357398669663870834,357127372144694161,57561272321333858,350025907579900524,354388876476240720,376254436653140210,7289061178558513,678116453354436144,349874746748026088,681976551680690929,11161763539708337,109559896752164542,109559484948589297,109559583553683553,349911927412144226,364490793790801779,371553353845185072,393497438249470803,131201164374460610,3621184176610417,14579794885185214,349911640995254834,350212492671539038,364388672267310962,94455790383089858,129700625679112030,364388770144277010,131201173605759072,347408246841196082,350212509235063730,109559888940225648,131201312456385214,15794470415974032,386132192197857942,3721631091111987,18073193128843102,43171102167519792,43171050022483983,87166464758714991,371517610499725872,129711722697114480,109559481085785711,14470456000762562,129700242620177523,349959339631493967,357200657241620016,129700246527613874,108657744279289455,131201567814965907,3870350181348094,349987466202044254,368060544583180990,681902200547288066,160282280342127754,131652444540930146,14466270799618707,79202984494855969,14541707385967212,368892595644696674,357323541214164820,87391780360915828,371629924138017937,79203347168491345,64784255227536492,364414561439524050,364416413290154929,357248396509696656,371704458968327187,14616456678033653,79212046851463874,369280060707672972,79202965017807793,79203351157318860,378993710834399340,350290001976357748,347252473708475955,357201448407931441,354388877456951906,18148642974277440,87391780478074418,357314075934603313,94455489244170486,679016539537326003,368894162145393802,679014186984087360,3795217664487656,79241718561344350,349987079797885837,368816672437668722,369040536784701073,57600410255488945,57599649074165772,64813523287546476,357172468970130253,15338123610568755,364340488146389186,94455390816930624,364415657483672211,371703902913137472,15411702842800177,393384324767390258,679016535291026018,357353588980464778,678144954842975092,360883043852434570,678145737717932691,57561296867870804,79240556485661196,108657743993984845,364340895703216894,357323524905853587,530305967958446594,346455255280113502,368059378686350018,18524143152857334,378767982451212528,357126589217028144,346459959982394110,350287340442661630,357098066211428210,18111885973051252,3644932382465906,353669933912676190,357127078009025278,350034484378410816,371602568091622032,87166346117455731,681901434055383696,57561277381983653,369040540858915020,371781388879317936,3769125354741310,368892599764591294,346431523689976370,109559872601524083,43133486055345073,357428745057798351]
set_option maxHeartbeats 0 in
theorem item_e_2_4_chk : chkJobsTN 14071200 9569696 ones_lit_2_4 4501504 RL_lit_2_4 false EJ_2_4 (decR (unp9 TR_item_e_2_4)) = true := by decide +kernel
theorem item_e_2_4 : EJ_2_4.all (sJ 14071200 9569696 ones_lit_2_4 4501504 RL_lit_2_4) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_4_chk

def tc_e_2_5_0 : List ℕ := [108058571698949952,108068445350894413,3950191305487885,29844194060063391,351039081884792884,109710190633356145,386057328287949694,144127663081832739,346494805161135954,349877109796531536,26413407396762673,21869988924681553,131351453915641443,25286232357146494,94079663206207876,21982998392040963,353755642072043908,32540953938748767,26425144941429073,131351453956334883,25286232357146494,94906655047029124,25286232357099934,28742894578916400,28705322204886642,130149537536360749,21869861562524309,264189165241311,32804632902963070,454741964053650293,357501957588186723,108058547152834368,109709791017652045,375461124933040464,108060895426203508,458084837859066253,678334378441342563,21869495464901870,26425124641635888,346494805187936547,25365670213248336,22621684922431491,21916949336211747,3723615500465763,353756069759703070,25251497225289315,144130378652058576,353708700948320079,678334019780865361,29194918361415379,375385979325312388,357090226990488384,29981189119721764,353709855748943284,383479288218630436,353708701023375797,349951469535793489,341686061535888,349912696778146083,28743266677930036,353819073733153156,25362159863147305,357200954220957987,21644439339986257,357137183879774545,29118981413076579,678108581184061828,346494805997894883,25286603222836560,25287390226050051,79259734177606947,21945821684327725,25552773701222737,29159684826992448,32540544003861840,32465279158913955,30223831633321009,25326642268611075,346502640452009520,357467100064317457,21916949041184405,300615686125155,353756041602416931,353755645891444611,353747060016049440,353708705142697297,678143805244342609,357165852382937475,346605173742109009,32575252255511139,346492823801011057,454739623978139140,375385979325316707,21909011433096169,28762463649153360,346495208543557933,25364875062546240,25361752176677424,21877329920790336,386357540406907395,357165726251904341,526878581823434069,29194541799211300,382648781170861348,3945124104791332,21979863579101566,346550752070987189,21979839032851972,346530815953266000,25252166147636740,25362534934467216,3648042945321865,353709076048814595,25559422552014480,353709112571593680,353718232282096131,25663105814920849,28705718053016163,28708457143504708,21908269736326660,678144204732335677,29154992133695715,458120061365064580,349923777653335152,353819069830605841,28708457140412932,29158905882406180,28708457187313636,678108947976613156,346494805997894883,353784587760286032,346494809010000529,22621683817442640,25662747088503120,458084837264523600,346605549153274851,21916949295988227,21945381087620163,29155029168780720,681715606749516291,25252157932867971,382675447808885667,28705734275535893,28708038669566884,32500107848765956,28708082548927780,346502640452456836,21907862222082495,29154629587922256,346495175887482147,21877329920790336,349876318799614467,21909044468261475,21877329920790336,21869988925100547,386281976036360310,25251089874223395,459212338502403024,526842620065410339,28708457142611332,21870285602748004,130149141772718595,32464916146843057,346495964251797507,459211939349340831,21869502844543633,353709275861123190,28744045525661232,350287348257018244,94906646565917232,349952613267166084,28707678717048724,382674657277343346,21945429880341408,389786015194150320,346530041309615619,349986687772714272,357090703557852675,386357540451609937,21869988922027349,349873978761838225,29159318030059536,21915367473411509,21644818743569475,25326646475982339,25364887539176830,21877329920790339,346530811751705667,26413407744823104,21679292361475729,29155029169623600,25366078748054019,346494809479468414,357426805597028688,25663105811377489,21905913057081289,94080050421092400,349916239487586819,349876318852832259,21905913100903011,21905913481740576,229160799738147,28707678716502591,346495967308620402,346495995687352368,349915089772274980,346495595696488465,534129267229807152,32464879629378576,29154596933671248,25362534987546960,389825719976886339,25362526820139025,3910805022381123,386244399249843124,357576389388758356,357126593458927537,454514181527863732,28747172313156240,94605778909680004,382564704314184240,25549618248295396,375125329188127153,350176897536519508,343240404650979,25327339626498430,25551962359866289,350327269498388497,679461924475150948,268143722820291,22997409086163892,349915073463512355,32801864967318816,378842270804665732,29159721594842404,375386399072934961,678147719074016547,130149561734361795,350177265564530979,389786072314466737,21905505753408387,25362159862611892,353708706086687331,346531187077475665,346494784594415620,353744711998374865,357090214374933408,454477811659269460,28708045634202975,393610562033946445,32841418782707715,32880177223483445,25741797391149795,21683206487052579,94080058587219459,228186509410371,22621687979664735,346308520855375926,681791049157464721,79205312301199587,389778179895659341,375350396607655254,21870285602784820,21691005275174499,21984152314614193,353709855706475953,21984560125839742,32576178038999422,25741797390619012,349911909818095492,375464258935197504,79202967929989695,350177762760970765,349990197998220630,346502697593135716,25306217142718801,21870289338536496,357090214675272192,346502640452009572,29121758011920831,28705318427059537,349876318808051533,21909035889861123,268143722824671,681791158889086467,353745078536099043,353708705269767509,25559422617019729,353743928861004336,526878577577125155,25286599314542974,346530037482459747,4060193321936223,346492868446025092,678108952353406468,346494806004088042,79202968230740304,357165848604229933,357505862797394211,34343942913322275,346495964251797507,32504824819768612,32766363213166179,379182782506148355,353747626873901717,25286599275149329,22621687894734720,357165775177348656,25587227197246345,4060193321042257,28708587600040383,357201076526830189,678144596156361279,346494806422568643,32575639898198352,346506554241368452,25662738991873539,25362159863165859,21980650118667313,389786015234392992,393535417329128740,375460758430267395,26375843517129220,32465271062237044,454739252762041684,4060271586571875,382675447678962046,346492827614205310,353819073648789886,458195912349410595,26376210519787587,26379100417877425,32500992522839427,382678934502099508,349876718425608003,353820231946884478,29981193450642485,32500993456696671,678370030439690160,33630797352703214,94079683506890065,25286232357098878,28705685339925556,349911546850492717,346492872714844131,28743678607943007,21679292400827908,350327191237295760,21909011388383520,386060868279364657]
def tc_e_2_5_1 : List ℕ := [376102581681871875,459247933763375619,21680071167569187,346305385999033681,25251375321465169,108060895426203505,357090581631495181,389786015234386947,346534309744349568,29154625685909040,21916949337096528,28707680755395651,387108596420780658,389779342853170468,108060895467394708,130149541390284292,32466053766053905,357090296206786896,3720476740377936,386321525439086941,3684954604045969,353823354440663044,28744048628891620,681791069453359405,3648042981486819,454742758778361214,346541750101606467,4589158037]
def TR_item_e_2_5 : List ℕ := [tc_e_2_5_0,tc_e_2_5_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_5_chk : chkJobsTN 845625 541993 ones_lit_2_5 303632 RL_lit_2_5 false EJ_2_5 (decR (unp9 TR_item_e_2_5)) = true := by decide +kernel
theorem item_e_2_5 : EJ_2_5.all (sJ 845625 541993 ones_lit_2_5 303632 RL_lit_2_5) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_5_chk

def TR_item_e_2_6 : List ℕ := [160582760857857312,679094811369218398,32801077918975214,21877419600746884,29759653140314449,86790622711445045,682092402412626481,349884154103502935,382675803385121764,180214529598759262,29197269293879830,21869494606333924,353708700937961808,108061377500118627,346571152324401997,346495670457537648,29759652102648094,28714711048561155,4021055307694477,32951852770701598,346495744605491760,21869906153219190,678109433374163280,346610238310694115,347171067873741936,28714711048971696,21869906198745613,678109441612824912,86791014214245506,390530370118367280,21528998873874864,349883461047425868,87692454296617348,29119401160142115,21491801525883268,108058538996296524,25326153012353868,678148868624781745,21870286291483790,3985835663162979,678148082045006110,21683993069556878,349912325719457763,32575346273747377,346569909212703604,4024977289344433,21867158348191102,25627893647708542,353708704760021283,32916971216835171,29159329877508484,349883363202591552,25326153049877572,678409115553340273,29079452269855106,86790716303708446,21869873624535600,21494553196815697,29079456052161036,25326944008694596,28705689677316145,357097259024709124,108096528052505091,86790622293420877,32951371744977552,347171073099508272,349958507985796661,353822991513583158,25366441419461476,28705689131028340,29079843308605453,347171070931849777,32466102726869329,3692300950572864,32466057543871492,346495669523255856,87692746855836963,3610478713547620,349911550838887011,21952474667817792,347180464025321905,94079765080655280,357201370057043235,25287382030275120,346570744714454307,346495669523928720,173040742541164086,353709491973815830,353743929284793316,108115325366409600,86791009886949901,346605181935681648,681751940526618628,29079843569124482,346567968541170576,385981396961481219,32540028163070857,349990683054695760,29193758989226499,346530818076222532,32540419658644996,28705322629131312,29154629593239364,29079456091509118,172986373360079139,21869494351520278,678147723366336048,29154625260678531,378731901704712478,32500992522392068,28747599318641952,32500209764598148,682017290243435381,160507797227016578,29159721638622768,21876539008379712,28708457142611235,346494784509481348,346494878526804912,21870685134950211,21869861562510627,86790647086829859,393611352512827204,29154601179464068,678109433374163236,21491434568357091,25252158017802060,94079765079986740,346494784509481009,29835579647508912,25737467892060675,29759656178958627,28865791467196224,346270573834703236,28858743114785328,346608671944905796,347171067873741840,346494809524967856,28705326621018627,346309303528230925,21529414672372272,679010277264468492,29194127793176663,86790716303676533,32765882570173828,21952474657505668,375351244443948048,27130034638066660,21491434693513827,29159281379833356,21867158687044990,350253196076925316,682092402470313792,346549610548336727,349951830209916292,25251375174188548,353784608144216355,32466053807645764,21500815258718596,21909052242842124,678409946755628643,382675020713147619,86790651928492086,393157744841724292,349990683054248502,21528999338029342,94079691696891172,350287633687030800,25251770383100809,349959298894659601,29156194808004144,29080047496831491,980000610154033,678144204755343748,980000565028226,86791009882083844,346605964692586608,355152849923192836,30527537533600182,681715892049477123,25737472090608770,393536570782804848,29193763082231689,25626711357739300,32466061958271312,346530400498519945,28893966956605726,346570691631169968,346531179688118833,530259357772404094,21532130284347646,382637447529297420,382564263922279012,29158494458886147,349877101133196100,21532125998508864,375464255868647812,32879773914859153,375461907595278385,303734360646288,28746816645869854,29158534889169421,94079691701734032,379071206861165950,22621683860803972,32841418692460035,25326528075722019,678372370773765411,29079484755186915,29079456052585008,353744707795882270,29159399518295422,29158494163905654,389893254285740643,347171067873736753,338547378788784,86790651073892638,357201736974840094,21491797704699171,3684885304863556,29165579538960670,25326153044983396,86790618557190001,386432685109260574,32500209764717950,21494635241477237,21907853984305548,303742510825059,21491793881837854,94080062363691844,393167528885878372,679086201797724771,393650490951255267,382677784070197056,346495375952833824,347246994361471536,21494561773483440,382675806783889932,382675020713146417,25552773361246558,375350392214480163,32466053807608707,29159329877508484,28865791467196224,25590345774317572,28859159081816452,346609882898132256,681715892049477648,86790716303708546,353839058947514928,350328373439653152,29835579946973232,678148506888030819,357473773680575618,681715533366420816,349916607128549762,346495669523928676,347246994400869936,386397815918717808,25286640893547409,351790581265099632,349876685799604516,32465666250335569,350362419621479856,678144951777249795,347171070972543363,25662037714256209,678109727037100081,346610238310694115,681715892049477744,25737472090608867,393611715531509616,3910274993876022,29080047491523076,980000610154128,346530445217029060,21491434569655680,28865791498572388,347171070931845168,347247000601523766,349912407275753814,346605186482311683,108058176317353014,338552005441924,678418508553016702,21530156662002818,21529406854840716,86791022244066828,21876538997777328,21905513439991198,25326153044098563,21532130159422801,390530370204187020,29835579647508918,382678575652293123,386397816003652465,94079662868649024,353783808736543104,346501849582960176,681755425689415966,347171066895680642,353744303932477297,347246998437123454,349874337530009142,349951830547424544,3616365322206768,346570814271172894,378729969611724387,347171070972556899,21491430742278486,349990683054746124,21491789596052067,29835579955875652,86790716304123222,21500815258722864,29194545907952940,28715502003835396,21491842340524429,678109735074032460,94080050505576578,353709557074433092,338968627629028,25327009141282174,3649608238252468,346605960700735774,682201594108168803,29154996469777635,32500201526047006,375351244443948150,346533942823100932,346609878485073507,393166737931018756,346569909977074275,357097258985352000,28743682518010467,678144212891380237,349911909563499747,681715896382439860,530264001874508930,393195296532354430,390530369139024483,357166509020310384,681715896389102400,48219266]
set_option maxHeartbeats 0 in
theorem item_e_2_6_chk : chkJobsTN 29389724 25182604 ones_lit_2_6 4207120 RL_lit_2_6 false EJ_2_6 (decR (unp9 TR_item_e_2_6)) = true := by decide +kernel
theorem item_e_2_6 : EJ_2_6.all (sJ 29389724 25182604 ones_lit_2_6 4207120 RL_lit_2_6) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_6_chk

def TR_item_e_2_7 : List ℕ := [131351453959449888,679474448897183614,32801077918975699,14277934618703236,382675024110998123,347246994361192318,32575338035574192,678944521885934453,32801868914541614,21875854085167492,21983786260347216,21904722527579427,108060895456128291,347255605810575755,108068445339292081,25251375174184237,29159383040953534,679086200732972548,679094811068231907,681715892049473774,353784637275421729,94906358240187505,681715892049472900,382640220434775073,32875851979689792,353790099167081860,338962749576574,79501969305622942,79501582217618500,393270857670528190,679086200732557968,21908999453304865,309205507014147,32951078251582846,346495711396041361,32955758320979134,346530029248710289,390378514088973694,79501684004688529,346530038080522902,14315103128816830,393241197775592267,80478464020080004,679086200694039844,21679284587729953,349912325719457763,32575338035085745,14280665898249504,382675024195941892,375461133077035061,25703038395519358,353708704760021283,32541206709146211,29159330387171716,3615574377940800,32541210445409284,353709548835771025,94906650800287011,393235612466300740,346492471019042404,32575252255511044,14287800071812753,353790099209088395,14316260828811072,681715899988217867,14287800114737379,14334680222332523,357165359343912779,21680446238544387,346530029248673329,357173194652651328,28708457182843441,353518494616710436,32464985664513456,79502177010991492,678143805289915684,346495595680098531,353744831287088740,94079662823117188,21945429879460228,14335080055797168,79502001959840363,389851343319126673,385953633117282916,3719771353534801,353783026020898174,357547336599633552,338188485136899,32576137270318462,346530029248719990,357581378540769694,353824142094125571,353743929284793457,108115325875971456,25661968071823885,3684844535334768,32916563570322436,14320175050395456,353783025981421067,346605960576563761,346625109899629155,353709850398488163,80479059155919363,357473773675740817,32541206706045270,678108984923165329,28708457653057923,14277905697115972,678409930450824484,385981421510247457,678143813782081924,32500527804639459,94079659086876533,378738155486716464,681750757470956548,79501667527397761,29159721638622768,25251008935016500,21869507006337406,21869498427457827,29683724894240643,32575281128903038,29154629587898884,79501969344458019,393650490911984830,681715533371258933,678144217307517985,389889707414502627,29154597018555510,94079765080019326,21869865384998545,28708457140371792,29154600715037293,25251799261777732,14315102998687056,94079765079982475,79502014444774032,4099339363912894,29166370450541758,25251008299827172,94079659086858096,28708457140385905,25251856155136621,681715944885897072,354309036072156193,14277947019596209,21867554146250123,357125813761656149,382675803299297284,378739737266393470,678144209148892036,131351886187915297,346494809310847492,3910299410824707,353784640505177476,14277535042282084,346270161568057163,29159322106028592,21867154231897156,25663114055361456,29159281039205667,32576137270318462,346492823939394678,678144963499614768,681715533964032387,383316473354490913,346531179602300017,678409902124241086,530224875241990371,25362534935006398,28744049264080944,683629779946881325,28743677801949217,353709856598764141,346530408227094912,526953363561386499,681791049323385022,353783021944358115,346530397016148624,28893184538545342,678934345682838961,25738258803583009,29683728673358115,14315103549421632,21684401181881963,32540811252941141,349911551134614961,351830841217436163,346567976734759348,357091005073236580,353518498700642161,349916615368100355,375390684704330640,3609699905277118,21684356205913156,14280649252831203,29004339922440580,375350396371407408,378743757053792446,386056949354523652,21943815615811972,94079691526602243,3685651747236868,21867158432222398,303726207804048,28746816645860542,29159281294926349,349911666390437470,28705326622401460,21869494613839693,29159309322897219,3946273654215268,14280241993897342,21869494606329220,375350388307486033,14280739451666307,353785048615765828,353709491759682577,29683724597056894,14287710380401251,3722824674764164,28893245392456894,353820219461374564,357165368169117745,353708705310336438,14277535806638691,29159325806413643,378767492723354692,4060980031422388,682127630929281315,389889707414502627,681791044951015542,28864209632661891,349987837113377380,393242673634159252,679472101388044899,4099335543080656,21945503728457086,353784640759124259,4021051576338240,3986226917397886,349876324745082147,349884154103505456,79501610624666596,346570732650668976,122486342969783856,30221483700441618,21945789090243504,25327306502258691,375350392214480163,32916922294473603,29159329962452356,357098049904840512,25251008301181444,678934346022143856,678148905696511009,29159399518213153,3724806026907989,383316477511044286,346495595675254897,393570706518282430,28762839060342198,25251375256884205,25362538763175792,32540057030135857,349911551134614966,389854083609709059,346570691671024202,3610079862114961,25737965219856721,678109735190827057,353824134536707792,25251017696557105,29835583684559139,28742895129098304,122543525057066509,375351179343330930,375386399412097636,14334680183390592,94080058574796868,353819860482424368,681826269135550468,79501969344873699,131126618842016784,349959298897313808,32466094573142353,678108984923165712,32500992522424718,32575338035532821,29981213586671424,378767917820791780,678109763356378993,346570830073360417,25251375174188644,375350392214480163,94079692294507395,28705330483910014,25251008265326413,29164788633618288,79501581872985604,3684547252970884,389861159942458558,678934349843337598,678148864887657505,338176934001891,29683728673035646,678148506716392081,29683728672953571,346581805031028149,29835580540631044,357539146397208912,681750830850052656,14315103123858817,4096261373018411,678145000613792406,28743652875830305,94080058574796292,3649617455860227,349959298851722353,79501969345356291,347095143976112790,14277534867505493,393274057793730059,14316297860270691,357166562273445707,382675435795040064,530338791001937278,530224092436424068,353745086814125572,346309299852236158,94080062395957588,14280665603637361,393611723768383307,346608305119217472,353743929284792932,353823778394215299,346270129879431172,357542241033835153,389852501958314595,683630570441281393,25738262535860257,28743266677930032,32465751944970532,681830655667278480,3648825818902755,14315103549085054,357205699738257227,681715904541935424,48228385]
set_option maxHeartbeats 0 in
theorem item_e_2_7_chk : chkJobsTN 879450 606538 ones_lit_2_7 272912 RL_lit_2_7 false EJ_2_7 (decR (unp9 TR_item_e_2_7)) = true := by decide +kernel
theorem item_e_2_7 : EJ_2_7.all (sJ 879450 606538 ones_lit_2_7 272912 RL_lit_2_7) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_7_chk

def TR_item_e_2_8 : List ℕ := [21683956378650505,227794747419745,21644065030303057,152767706967106368,11271736889008129,346269367385293826,403980537268076835,7440121202251203,26000482277842272,346268242169566656,112729352320566,1579590697538454,27173131754337937,353497347771844416,346267805217058129,353483266691446849,411192867325603107,109484455792804033,346268221098688609,21883575729223009,418444312231360515,4057824633873216,679246666079404184,346267813453039024,29004906438342721,3608122032525502,422764754921428959,11948047685605786,3682109175796224,14616436377305146,29004910601919936,18111849272414398,14504514074984449,346268583812155394,422689223053836482,14429373573989378,152450369524320,14580437674051825,109484332216433088,14466550405931614,27128835955289353,27129259779213602,346310832520120515,346268585977970882,21868709637998786,422809755212832770,22782149175075721,29004307289819331,76327039144126,4284424762795152,346268180204421264,11497162810129920,25248661510993922,422764751014428769,21717639384072346,21687091483147776,21794346032440585,14654025015754921,4208126771773443,227464569225560,415400622510053424,346379719159038008,3682216391450688,411192966526599505,25305807295812192,7440121242948961,3682216391440896,10820851971195025,162169371947520,150310389561745,26038438045885681,418407992340208224,76723003604834,678106999318127760,14293956135242113,422809751349126165,460148867807330305,10896388014735458,3682492231776768,415550854968901791,11572690697261568,18109905287109195,150305974272001,14654799812247600,14580820770034176,122543879535826272,25323801289261359,21679264501097530,346267789081247328,26057241657686019,353483271193503747,533961835165979281,353523162710347966,10821243218277984,11271742875505152,1140461793050208,4058289341300880,20105920663437368,151875395537091,353519253420696634,353518466208694441,534016933202755849,10896387966996670,4734510491875392,346304574363543601,25699533138718059,346305357206184962,188644848501001,534577]
set_option maxHeartbeats 0 in
theorem item_e_2_8_chk : chkJobsTN 24871671 18546919 ones_lit_2_8 6324752 RL_lit_2_8 true EJ_2_8 (decR (unp9 TR_item_e_2_8)) = true := by decide +kernel
theorem item_e_2_8 : EJ_2_8.all (sJ 24871671 18546919 ones_lit_2_8 6324752 RL_lit_2_8) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_8_chk

set_option maxHeartbeats 0 in
theorem item_e_3_0 : EJ_3_0.all (sJ 913275 607595 ones_lit_3_0 305680 RL_lit_3_0) = true := by decide +kernel

def tc_e_3_1_g0_0 : List ℕ := [3919406709924672,350142847654929505,3874288268137012,152016383053865566,7290218878793374,350513072001990867,95582661735366675,678147336103233168,108658168020035632,681750815646749240,350414121942182309,386057015769076318,349875121232885811,8797399779981368,349884317223572019,122486358943392628,349913874735572079,379296674111480691,386363419881607774,678147344260490165,371854968121277872,407622696743789376,11087401300181089,10861942849514593,386327832054580033,3648054955959221,357351753785970526,3870861018076321,681977065263041374,681753492705265638,371516844472714295,379113936256258849,678144683124527664,80629144342513072,354621356443514929,350136964697568819,383320387223497875,80628757167002548,678144204816880222,108658167975798832,354320776549486417,80628855646524051,385987687349506609,681750815646744724,122497729051421093,350441062107369995,80628840018556853,347106880758744721,80628872633455201,350139692204357278,407623112613025630,357651435445134432,353594565402629040,131126023507239795,349914257961809566,108658135317225022,371635016268488254,983911346293589,152016366066915166,7290227033405086,357727807625689296,131126167623974931,678147344256950928,94455810683791398,681750814797402961,678220099580520884,122497818784875752,50358860844037743,371553601006831211,385981009455577920,346358637491438400,378767249550098064,94455386857775710,371628741763556449,682057211265977950,386285168310277552,4024586593461268,354312948968525470,678144683124969985,10936309552922032,346382467214980656,678147332755765392,379038775242572838,10858428417097777,122500167016232496,131126023537620498,371602608858915985,357351721255900087,349957757808460608,11163328887186576,109033859023469376,347099054418966577,10933952228734608,122487150142738992,3874272009053007,50347380694295134,10912483265798987,349884194915013457,4246073749983744,678181785942998113,11240830526581734,347262654064854913,379145574174510000,404093630447695925,379038791553592467,10907868252717888,378995316133230238,379071247629848830,681751153018782529,10912483253257448,347632894080124853,386284325216537520,378767249549637656,7289501521519198,350140499381560417,681980492512940597,350288417182170359,108657752150467392,354312948971561809,3651243442758291,354612749277957790,109484727886771348,678146561244897886,7258125683148208,7300920361411393,64785021677872225,349885825630921549,122500167016227985,357129723262091058,152767711246929461,350138130680996352,108657846580400688,349914821882609808,681977361445115760,122487114605083880,122486334400815951,109484422329070191,10858811560427664,407850903369746259,678219712374555456,122527037838939856,385987660014237711,371632659925745665,122497818753549120,400709785085098095,386206555122197040,350287662222392984,131126439801476400,678144212970671710,43134268813131472,379371819151572591,353594003746535476,357730608556528472,371599445166875859,94455386942133557,346380110876446366,350486893910315568,682054830001584960,64776008287873445,109484455793251213,678148151393650321,94455382613125352,371631091239696528,378769597823132254,681750831274725936,350100582856742309,109484340248573237,10832723495977057,379071989847253825,350143651008619102,400712932423715664,350517051076174708,64774895426671253,109484752009057069,122526263910781872,349882613049512466,122496163578303031,43133505258709839,385981457914091343,678144169541454673,349884170453828646,349914299714062903,43133505258608499,350137882712489583,350216117722870800,385983765332149104,122526263910455134,349882613049512466,64784997259660848,108658159783138093,678147303403920958,407699013081841360,108657752150467392,108657888028070737,408001157324126353,355064396448757777,369040540865131155,349986811138248286,122500167031415616,349912704649356114,152016263680329264,350483787381929521,94455386605048371,122526251086253662,43144875405660687,79877305531519503,131126024213549617,681751927323004510,679472100325943717,349911919257533861,349885735969411921,371599445166839093,354312950037166128,350138130738987888,408225045257929584,347099053148559216,681751120064117568,349963253457962405,94455777988376113,371629239817394014,371591962004699184,678143924828407351,371516817256890064,681751117171837488,349914267276098992,3617196960306000,347407459832780638,682126900828328496,681977402328279760,385983746225290672,10910216527856448,64775165535669073,681976171088667469,354621359613986224,679246667149031475,681977394132970192,122523963880294096,371559863795498511,679238056980564821,371930112859356581,678144196633909056,354840528954637350,4248422023352880,354846789781163614,678148110422857537,108658135999671270,408005071377610848,367985040900611326,354612749533107024,681977064328598547,80028051719060168,43141768793224752,349912448469029391,371778730248098451,122494622528328528,131126167623504498,349965585375220273,349987058427203422,94455810851577406,43173401814056499,357502340482946895,347099053151241024,378741408819789843,79877425155347281,109484727800905872,346304962790411089,354621359613989808,678116518551217011,681751120352035878,679465838260962538,349915069264095944,383332132837630558,349884317220945744,108658135284415296,376482215087792688,357125536785093172,349888108661937075,7329361996860340,371602568089391667,682129192027052062,354621355579617514,173021202048623763,349882613049512461,681977065263321985,64812765374006504,347099053146817357,347252477785330224,109484455792808784,347407459749987985,122486726495752705,350139692163055215,7255035461866750,386210468910763870,122494622480999576,382449317731186191,386284320121512819,368742310142787124,678939829447380916,386210765129565224,678182532572067936,678181777530865360,407962011290647984,386510537122734913,64812781256827732,64783456172098379,152016263769688043,50355664583063377,350513071662223989,3648054955613758,357351753785970526,109484336425554584,349875121232885809,109484336220005240,371555957731730014,371555946314943024,94455489244156757,679090118598812597,7289831534590184,378842394297601630,43134268645914672,79877305871285871,50357230098642769,357505059780481643,151379486784239667,79877391691092591,349915856050091568,3720571522589278,122486375581721182,79877391691101807,349888231014327313,10858506342437424,79877305781900308,678182136294850705,678182141193174448,350214862829600464,379299046798582800,347099053153968960,385984250975605303,108657752690446903,378770405041967953,11387980254762871,679246670156388190,383476938696476080,109484333333821592,122494606223533200,378770627843416911,400709793493628983,386209175116142401,678181810407704597,379146104319846832]
def tc_e_3_1_g0_1 : List ℕ := [109484333333826487,678118084102477105,378738196258417072,131126143162766261,347099053178147376,385981119944446896,131126023792443701,386028818585183040,349888173936496851,678146525717286196,372127040269674534,349911943286962227,43171053370445470,349915074318126063,94455383594715985,108658135317570096,681982857341181502,131126023873808080,64815097592075185,131126439718347565,109033586796814896,354621356783258449,354464803979232819,109484344371888960,122527821192196945,94455530691826290,682353060841935409,354312948970645925,678144988138226547,10858816531741928,3693882807645752,64815092921300638,131126455687795213,355064397947025456,347398853488492033,354621356783258160,371602657748247411,678118084055586096,407626990779710896,682354631591152180,94455386942129879,350184773906256820,64815085579548720,64815088758870925,349914267266370541,371524300418719294,376106492417887056,371602657782157872,407849329585087296,50347373524240944,679090118853606923,350216406459962600,679246670412096094,679246670156748496,3874288261093072,354312948968525470,3693972503056897,357351721256034910,122526263231331987,50347417613460303,357429214277521931,349882613058861888,94455777983975569,679246667325983280,3946274940600016,371602568043961918,64812740828452702,108658135572364909,357727750180263744,43174184120312691,350287662188381007,64775192628123507,369274585691948557,682025610987754032,371602568089397680,354846791281489968,172997437544723089,349875129222941581,678146525704014672,1365897579413200,64812781254676126,94455777949958994,681976554255756433,371629594212002213,1365897147660336,347250912266751646,354621355622972976,354612746437839411,371599445166866449,679472100329550385,122500167015786917,64786562775175698,681976611331389037,681753533942819237,678147368810150309,371930112520502310,407623887269231424,64785021678346897,357171653596511053,378768287750644277,50357230114194240,354464808060473963,350138130680959489,349957757808460608,50357230098628752,678144180951498347,383168533363735784,386056537376739892,407849073322038097,678939825026830174,681751120012307430,43174966905005096,347250908196500271,64815093733280976,681750831274725997,43174184147150886,43144875405706767,347099054075688975,371599445166838705,108657862633115185,43144875363230353,357096508848700239,378993722081665588,79877305781909043,3833568548195998,357125504254811710,64786562732736051,357353624907905869,371854188618923571,400634329714463668,354612749277957790,79877721337583424,347250912608613936,983911346293301,354312948968525470,679090114522796691,378816463876581414,3693882804992305,357351721256033854,678146528799309460,64818244251234536,371602568086737805,679238059791439732,4021427587333552,678116453354985310,109484792860863176,376106492417887057,347250912268912464,347250908189348784,681977361445217141,378769597823473072,681750831274725936,108658159867221413,109484336419388976,678146528629989982,347250909435477424,347250912268893697,678146520475713456,122487122511084582,349882613049512466,350137348180283038,43141752485761969,678150491256700527,371555954468666800,5332]
def TR_item_e_3_1_g0 : List ℕ := [tc_e_3_1_g0_0,tc_e_3_1_g0_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_3_1_g0_chk : chkJobsTN 16236000 9635296 ones_lit_3_1 6600704 RL_lit_3_1 false JL_3_1_g0 (decR (unp9 TR_item_e_3_1_g0)) = true := by decide +kernel
theorem item_e_3_1_g0 : JL_3_1_g0.all (sJ 16236000 9635296 ones_lit_3_1 6600704 RL_lit_3_1) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_1_g0_chk

def TR_item_e_3_1_g1 : List ℕ := [50358860857009033,378955754225040213,386206892102223411,122497818755392371,4023778749539154,108657862632742462,350213275856107153,681751910981919552,371602568086743461,355064396449697425,679087766249455249,108658135317539814,50385737234331697,347398853489349237,108658135967422320,681751144534145856,108657744023569829,371628743467092528,376108061195622430,122497818757972848,371602657735276143,1359638347549534,43171053541291678,386207336945669007,354621355539826321,350137059186065041,349913878771521840,376488477201982323,386255883604382260,8209551553565521,347632898322387745,371602657781310384,371516835949765440,386285926181294592,64815096968045376,350100582743964491,371857845860666206,350100334629868085,376488478396205904,678118084101591605,64815089016334768,349911910500415506,378993751768484404,683632086983156832,4021454922164471,679246666122859102,50388079936990182,350100558562752021,681829123106345808,371599526747457232,357473936707379760,379145577005818462,349987870622700436,11083862831326081,357400210707592755,357128166239696542,43133097516950497,678222480596203407,678147303151200304,11163304423389416,371628741763109713,349875120042206016,350216117722363729,371635037294971824,357426783972025225,678147311302267392,50355729813318064,152016687419346549,357125426332006033,64813553031002163,350137825466513581,378804822518076336,357201431760729648,79202576894354355,678223263360186255,678147303151200294,11165660850485480,350100171047564113,10937597409170256,371599445210190772,357473936707379760,10937622125155297,79877697119212129,75564792608304,11240830568735326,353556944956376161,7300920348440112,10832723538901009,681830186673198912,122487114612161768,349911938396634645,357200959363430452,346379838782082718,678146520393432723,122487174604847525,386207304415704594,64775201069781560,109484345002194541,357501598865782321,386057047450277808,355064397947030352,678146529224867473,357477793463551397,679472104654978712,108658339163367462,43133521513370160,681976306966712847,349912696438409190,350259918611599923,349911921834004126,369492189271898160,368892599891489424,109484438805877296,350137353746926131,357125806290258768,357096508850488176,371557514838210385,357126600436438848,357201774736128053,386058890963372593,357204562961979217,371632689370188337,347850501902383160,80027681357053585,386206826875946545,357502010921390643,50385761438054452,357128198767305717,3870350354747230,94455506230780510,94455489243830110,378842674201855825,122523928257706032,354312953725211439,79877305873036851,678144955132638769,349987063401954536,122523906806555230,50347087794814575,347099057255010923,79877391691092624,349885825660417584,64812737654770513,349882613058861901,3874272045645461,347407464078610078,678238951039778449,349888173892191664,386207337879987125,679090119030572984,50388079940565224,7289477060719595,386245190468072256,349914266927516309,79877302957357108,7327008750408721,357201778381714992,386030449314505779,108657739905173524,383702373029307024,372158697257689969,354464803982790576,357174866156521488,385983773779134288,678146561414263344,378848126214421936,122527825906415668,386062804752321426,679246667149031477,407928747258603752,376254433807349813,378993755261592384,131126023963233937,357475355500968245,681976595108976478,378844994834677456,122526295931183665,50355648291234642,79877305786332779,371555957564513854,357507792430486424,43147313327568531,108658135409555343,371631571613324113,350515428177485374,385955214875809630,3644668478504600,350437926914068126,385983452164838974,354612746437839696,50361209162519187,683629771407441515,357204876414899621,383320387138550065,357126600432909169,357475355520459987,354312953129793172,350212219986728595,350186314918196883,349987841269927582,3651202375930416,683632878317706814,357126616777062632,94455386602049182,349911608465291189,683630248780878384,3644915771042024,368740744712673118,371555957476357681,354464803979223600,64785021678346900,122486062679659501,79877408168867439,347099057257665172,357727758788252688,357477728190396245,7327829353642080,349882751705366065,681753509054844574,357200951038066096,679246670161138520,122525966340671920,122526260648294415,350139696504947535,349915860083267422,371632387835368081,681753476694201168,64832334316988848,357201769675028461,122544323736583731,678146528544551823,109484438805883312,349915835623044766,357201745104632692,122486358891506835,109484768400565359,681829395761682240,50361209160746026,349915835878110837,357502337844590644,354621359614567006,371628746480107153,371553625903776649,357426784985757748,347250908159861621,681829931260049331,371629525375532264,94455386942132785,357174866198988339,371931681299992222,386556462614232624,109484760158080606,122543516606068561,681753468289208850,3720069094626725,678148094059805662,376254436737209576,354312953045743249,354621361740894771,376106495680396947,172983605044999829,40324640306997]
set_option maxHeartbeats 0 in
theorem item_e_3_1_g1_chk : chkJobsTN 16236000 9635296 ones_lit_3_1 6600704 RL_lit_3_1 false JL_3_1_g1 (decR (unp9 TR_item_e_3_1_g1)) = true := by decide +kernel
theorem item_e_3_1_g1 : JL_3_1_g1.all (sJ 16236000 9635296 ones_lit_3_1 6600704 RL_lit_3_1) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_1_g1_chk

def tc_e_3_2_g0_0 : List ℕ := [3919406709924672,350142847654929505,3874288268137012,151640659314811486,7290218878792894,350513072001990867,95582661735366675,678147336103233168,350524845731571760,378854382920721216,678946091171383678,122486359317047344,122486399659685391,371553621494187855,80629176998681854,346343049165869905,80629168845302881,375962468338230197,379071248059298840,122497818742449172,109484336422909551,407585907836633232,400597441621517136,79651875445498419,379071248058879358,455305141752390288,109484336717526865,109484479149839185,371516809098742609,379143217413868083,28706472133443073,109484336164594667,349875121232885809,678946087089148510,10858428334827952,678219337337099088,7327008753547491,378842337221448286,378805856954038320,80628753351163551,122496147228391249,350516206855180907,349882694586349493,349882694642078367,11163304935613584,386057015769076318,3683267728717875,151640626699903582,94080054499688592,7289501266174512,3945503506572385,122526259240006846,151640683775857170,349923655049232529,371635016268936144,979997552921429,151640641903187326,7290227033404606,357727807625689296,131126167623974931,678147344256950928,94080086944737313,681750814372729681,678220099580520884,122497818784875747,14289381894846063,371553601006831211,385981009455531840,346358596722757440,378767249550098064,94079663118721630,371628741763556449,682057211265977950,386285168310277552,4024586593461268,354309035179576510,678144683124969985,10936309548498352,346382467214980656,678147332751341712,379038734473937953,10858428417097777,122500167016232496,131126023537620498,371602608858915985,357351720831226807,349957717039779648,11163328887186576,109033859023423296,347095140630018097,10933952228734608,122487150142738992,3874272009053007,14277901745103454,10912442497164107,349884154146378577,4246073749983744,678181785942998113,11240830526581729,347262654064854913,379145574174510000,404093630447695925,379038750784957587,10907868252671808,378995316133229758,379071247629848830,681751153018736449,10912442484622563,347632894080124853,386284325216537520,378767249549637656,7289501521519198,350140499381560417,681980492512940597,350288417182170359,371640103996842816,357351720831226804,14277898269324436,379106463675142667,354621356783258164,10832723495567377,109484340283961904,75935745286750,109484438381319550,7290226947531358,378995032066592350,379293550927382064,350212098970957876,681751120014964272,152767706911793379,371631095344452148,678219068471694718,678144169286647216,122494565454899632,349911913976575503,371782957324746529,10896780451756088,682051699346542174,350513582669366704,357501565823090837,679246667144607795,378769597823003056,371527513033462327,385983773774674229,122526296101089840,3648837683340114,371640104036666974,678147336446502197,350143614147282640,678147360480392223,378767562496239649,379113879190376256,454588547379770928,378767191199519288,28706529338686420,109484455793251213,678148151393650321,94079658874071267,371631091239696528,378769597823132254,458120061365064240,407998824209414068,7300920348874040,678182524418340960,122527070874972880,371553626194361871,682057211266862686,357501598870239664,385983451740051360,349915041880165200,3644668478504600,349911970755480766,371602657748247421,357501533889131424,14277897555895155,681756599328330251,358255328962803939,354836618261978163,383316478110356019,371778746130879028,371635004847279120,79501581787762270,28753437982118448,358264746519188269,122500167015817779,131126024214443634,131126023789894801,357730905799964319,371607231976128149,131126440648242481,122486334514957918,122500167031415634,385981392629823090,357126368125064016,349914262599438192,131126125750719027,349885825663058065,678144212886156240,678150434179704865,357352089124683472,455841330840959952,371628745797668446,3651218598587952,28705689417747646,130149533243197261,130149533194090033,678155914170791761,349957717028684833,354836618600836656,28743262216671888,357173194652651341,353594564977955379,3621176025961683,346380669188279902,122523906817479219,349911938196366159,678143882955133491,349885825618831587,122527821187708464,122526263911666290,4020664023180111,353594541790909822,94079662836507507,122526251086253662,371602657777734159,122497818753503040,122526263826298482,109484728137994770,386206892109301584,371930116987253715,79501581790706592,349911913737719679,354846789787663920,371640103996842816,350515425754921013,386583086079747135,7330139410194296,371640511625117235,383692201421331509,357125504000389779,28743262777184064,28743269944840818,682126868215217675,122486340008098851,678144172175483730,349882588630805473,682054056704669232,371557515093029091,678144995731405791,386206521232787139,371631873997490739,10829470171456320,371602657777762128,378767105459870974,681977065263321648,79501578787437808,94606067476947504,130149284797813296,122523907146610993,371557227375115887,678144169122974259,350212493944996897,458120383455006528,28706080883701296,11085151207739922,681977459574231841,79244470315331818,371602657735709485,95582949455904865,10858505917764144,28745615132674612,94080054501490189,349882572280550782,349884211222503984,354621356783253555,10832723495567377,109484340248572464,681753492704835409,678181777530864695,408001189948767267,109484422073745505,371892532341454992,379146376072859230,378963606033612624,28713936490957012,4023028803432971,122486734018372417,122486726153359890,11463500074115919,379148732499955294,79652263087259571,79651957192953214,355060482660730901,151640625595617939,458126612589630001,79651871287211572,372079623118044831,109484336220005184,354621360293462160,371602657748247360,94080054244889425,28743286424818512,349915077719101261,7255488289232254,122500167016227937,94079662866888210,678147344172997777,94079662950934561,382412799866244286,349882572280905365,678934345722340318,386244798863819809,354621356783258160,4024167239596081,678934345807274590,131652469260445729,347095139389198896,678146520395206800,7255777409787937,7300920361411393,371755295519892289,400938369587237428,14277674754446263,385984645966056971,371640104536822327,458649495108707136,347246994491564880,349885825630921584,122487182813094720,407661432299403279,131126143162420414,122486391846167088,349923272419496853,408230541241026387,131126028857063520,1140466257880084,122527821273211486,14321737341941775,109484727887651339,678144172117102174,349923655386317857,122486359233950741,354460891691169810,347632898328645461,3870861358330800,404958165051313342,349914755548648275,458120374955329392,357125842392846197,347246994369023859]
def tc_e_3_2_g0_1 : List ℕ := [371565464722002864,378767249550098741,407623112671454016,379146373058382673,79243663069504371,109484752060025679,3648829811827294,354460890190796158,400791194526606145,122486340008102928,357501533262188370,14277922142188176,357432361361358443,349957717039779648,3731826428338320,28745613972108478,131126455687795213,355060484158076976,349912035985669633,681977065263014494,407625433594805680,109484333333821488,350218755157644670,131652493632840286,379040316254544432,3644945370303024,376102581891075262,383316477681259056,14278019888660127,679086205064658443,122527820593190115,378741408777322095,347246998477337425,681976578683750208,349911943282539747,681977065263322037,681751150051278256,371553631088229808,678144649235600213,122530168824948769,79501701416292975,357125834018355025,386258231844725619,79501973133772608,14286128557782964,349914290576970251,679246670156387710,347632895491653040,681977455255393201,94080054245807331,351001634831553361,347632898323346064,350140189792661424,28705713721818677,369274585691948557,682025610987754032,3647273471273392,357201489685876318,376118234216478776,371553597057883390,122500167015808671,354309035152204626,94079805849064464,350100563448678960,408001161441268272,679086200732991121,681751597130516176,678220124084159715,357212817892796848,357351720831226709,358229240898375984,349888173906944832,349875129205247952,372158697380101687,678147368810154960,371930112516078625,407623887269185344,28715501960520337,357171612827830093,378768287750644277,14287710396321600,354460894271525483,350138130680959489,349957717039779648,14287710380802192,678144180951498347,350216100820934883,371632667739738672,28749548120426304,151640625595617899,79652262662558257,408226708984877624,14320949229784896,678144665713393259,349957717071152355,459247562526417456,357096468080019264,357351720831226420,454516541915623632,357096468080019327,378993722081665588,79501582042854963,3833568548195518,350138130647795583,79501684005264435,350137372471967668,678147336021791381,347095144063255779,14317819461565392,94080087112831499,94079765080429584,79501581839812416,94079662948284241,357427293525052606,14326820042789528,371555957816999531,349913972790858577,458120380130118867,109484849862665041,28705730016551518,130149138800429869,371602657784821585,371556442918278526,378767207677285205,682126554589106736,109484752092218800,349915044938867572,379079817165803328,3870374472249169,357201465224667742,679246667325978675,681753492705264867,349987083228464355,354621356430243891,14277897555895105,350139390557409803,14277897923351376,4251553142111147,350137841518846558,511923]
def TR_item_e_3_2_g0 : List ℕ := [tc_e_3_2_g0_0,tc_e_3_2_g0_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_3_2_g0_chk : chkJobsTN 16235535 9634831 ones_lit_3_2 6600704 RL_lit_3_2 false JL_3_2_g0 (decR (unp9 TR_item_e_3_2_g0)) = true := by decide +kernel
theorem item_e_3_2_g0 : JL_3_2_g0.all (sJ 16235535 9634831 ones_lit_3_2 6600704 RL_lit_3_2) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_2_g0_chk

def TR_item_e_3_2_g1 : List ℕ := [14289381907817353,378955754224994133,386206892102223411,122497818755392371,4023778749539154,350289993931846623,357177214428959665,357352148777725489,357179440396461265,355060487795701585,130149141910737456,349987064246880913,678155914176975423,349923655049243617,347846590944304177,681976265688497808,122500061059831018,122486342639477583,681976305862590063,350288196074276547,357503890909784016,357174866155618321,349914258941004625,371553621518958488,379044336042447454,357504392489624112,7299411951854643,349888173936431667,3870861018555316,3869967041143390,4023811731055152,79652287209251422,681753085315052734,386209996084723395,349913876393544240,386258231844725619,122486062680138288,130149557655289455,378767496805926720,7289468906965968,8209553636676147,80628753430798945,355060483903273057,357104295694619184,3870350224151377,681826017471100863,678147303151200304,349960970409146615,79652466849056593,371631905451210388,454476613229526529,371631907108735636,113112964118160,678222480596203455,678147303151200304,11163304423389411,371628741763109713,349875120042206016,350216117297690449,371635037290548144,357426783972025225,678147311302267392,14286250864126384,151640963680292469,357125426332006033,28744074081810483,350137825041840301,378804822518076336,357201431336056368,79202576894354355,678223263360186255,678147303151200289,11165660850485475,350100171047564113,379031294805447504,349914266923092624,382450410013833268,353557225257799488,349882572323368080,122485947130934833,7290260245827183,349912309190943625,386019361704720433,454476610185546385,122496147271779984,357351020884735506,28705721777312595,678934349884445293,371779842470069680,400710587957853744,79501981293830977,379071206868617041,11463891536056128,408001160165171806,357212899767154704,151640683776327221,3871198086133393,407701891246192191,14291730213327697,349912038109036139,122523908035806771,349986834325716498,678144172372185744,349957717071198435,109484336164557361,371635016015508670,28705689164731774,151640931290637133,79501997628145201,679086204810711600,349912720984523809,357201855206872080,357473773632849552,386058895077865105,357204562537305937,371632689370188337,347846588113434680,79651957193326225,386206826875946545,357502010496717363,383916069981969460,28744044553354900,122486358891521003,28715501973463887,371600986232328013,3648054955921973,369049151195993470,350137825041904272,349957717028725969,94079662948302673,122523914958474430,354621359613989679,354309035147661171,357125503830446640,349882572290180928,371628742966331953,679086204809519710,357501530024885281,14277922469476659,357200682467212811,109484346448728627,379143218002213008,379372593127154548,94079765080475957,383164622754993077,678106995203686040,357505475621475764,3945495014083774,386027195977601278,349874740838490720,3871141011873937,386285890732111873,386282755609076885,152768110834049857,379296641366853456,11238449138896704,408001152096379486,350513072086925235,122497818742439955,358215441268428399,357727872828662645,109484438381204501,379255970655065470,122486368332059672,400485144584849682,357730633951548437,357098049937148883,79501725877943861,357128940589217617,679472101824219989,371930112516078625,371629562410616640,357507796567159632,379870928267835027,678146529818507569,357204207810171937,351001223361189171,349888173936441653,400409184175441728,350287658867871504,681976562665288659,357128162712927952,386058886003349044,28705689254426257,357201431336056813,357513478764609168,354309039340844692,357351276341417619,347095143469734961,349911913680631345,357502434195534673,371631914584757140,3644610128377393,79501981664499070,530346194540352048,349911914020033918,79501981629026112,350138130681844371,94079662866879027,679086200736511921,678118084055628003,14287710424164784,79501973421750155,407699048272725552,383692197089558545,10937621700486193,347112364140089953,350141261763889008,357125503830139486,109484727968153905,681948794744185438,681977088619906480,371779064895487408,350290768418574192,357475445146842768,350138155142168115,683632127835087454,357204093403199715,683711145520354129,3871132775830960,122496147228959326,350288420237199183,357201734640782256,678146520392972113,122527829087070640,79241347438009359,151640683776308747,378767537695323793,681830186930638656,357174866198063536,530485525434032977,378992931341423998,386059672538320704,371525841473118814,28744082486807188,357352034591360845,368888681773453872,681826775767709712,350141286259115041,682132834063701840,354621359953725136,131126619181736595,379894692517470768,153068289979774993,376102577564186160,349987849427676821,530559887672282302,371555957731730014,357201745556788606,378843446490937392,4945]
set_option maxHeartbeats 0 in
theorem item_e_3_2_g1_chk : chkJobsTN 16235535 9634831 ones_lit_3_2 6600704 RL_lit_3_2 false JL_3_2_g1 (decR (unp9 TR_item_e_3_2_g1)) = true := by decide +kernel
theorem item_e_3_2_g1 : JL_3_2_g1.all (sJ 16235535 9634831 ones_lit_3_2 6600704 RL_lit_3_2) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_2_g1_chk

def TR_item_r0 : List ℕ := [360660344752263072,687990083117856804,2669200325296177,375087358885620049,375092057933720447,689678903055085631,346306914652105681,367947817439915711,3756862280167103,367872674855749594,689076946090520255,689227251813976466,360661909757313073,689227260048207743,389515927486933970,690054634949635967,3906748459625429,689979372179410904,688927455562410963,375075232410470355,687013984154004502,375089701506942003,689152107067937471,360658778557197265,375086570391668668,689077027627790015,360658778811107285,403998148975062528,688927455576977087,367874240031627217,3832015181704992,389515927740862419,689152139687269151,689227300817722418,360659561653942321,256168852934487552,689227268117009279,360661909927265331,3832015179936192,367947819263821776,689678903055085247,360658778811144145,689528621711420928,389514361716559825,689227260048207743,389517493086563378,3832039652627231,3756960213373823,411232759604241456,688927463736021695,367878944732064817,4208497300532927,367948610260291536,513729916991]
set_option maxHeartbeats 0 in
theorem item_r0_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true EJ0 (decR (unp9 TR_item_r0)) = true := by decide +kernel
theorem item_r0 : EJ0.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_r0_chk

set_option maxHeartbeats 0 in
theorem rf : RF mm TT true RR base.toFinset := by
  have rok_0_0 : rok (24600, 3) = true := by decide +kernel
  have rfe_0_0 : RF mm TT true [(24600, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 24600 3 0 16392 8208 ones_lit_0_0 RL_lit_0_0 bz_lit_0_0
      (fun _ he => by simp at he) rok_0_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_0
  have rok_0_1 : rok (787200, 3) = true := by decide +kernel
  have rfe_0_1 : RF mm TT true [(787200, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 787200 3 0 524544 262656 ones_lit_0_1 RL_lit_0_1 bz_lit_0_1
      (fun _ he => by simp at he) rok_0_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_1
  have rok_0_2 : rok (18874386, 3) = true := by decide +kernel
  have rfe_0_2 : RF mm TT true [(18874386, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 18874386 3 0 16777218 2097168 ones_lit_0_2 RL_lit_0_2 bz_lit_0_2
      (fun _ he => by simp at he) rok_0_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_2
  have rok_0_3 : rok (20971540, 3) = true := by decide +kernel
  have rfe_0_3 : RF mm TT true [(20971540, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 20971540 3 0 16777220 4194320 ones_lit_0_3 RL_lit_0_3 bz_lit_0_3
      (fun _ he => by simp at he) rok_0_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_3
  have rok_0_4 : rok (786456, 3) = true := by decide +kernel
  have rfe_0_4 : RF mm TT true [(786456, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 786456 3 0 524296 262160 ones_lit_0_4 RL_lit_0_4 bz_lit_0_4
      (fun _ he => by simp at he) rok_0_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_4
  have rok_0_5 : rok (18874944, 3) = true := by decide +kernel
  have rfe_0_5 : RF mm TT true [(18874944, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 18874944 3 0 16777280 2097664 ones_lit_0_5 RL_lit_0_5 bz_lit_0_5
      (fun _ he => by simp at he) rok_0_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_5
  have rok_0_6 : rok (20972160, 3) = true := by decide +kernel
  have rfe_0_6 : RF mm TT true [(20972160, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 20972160 3 0 16777344 4194816 ones_lit_0_6 RL_lit_0_6 bz_lit_0_6
      (fun _ he => by simp at he) rok_0_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_6
  have rok_0_7 : rok (557073, 3) = true := by decide +kernel
  have rfe_0_7 : RF mm TT true [(557073, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 557073 3 0 524289 32784 ones_lit_0_7 RL_lit_0_7 bz_lit_0_7
      (fun _ he => by simp at he) rok_0_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_7
  have rok_0_8 : rok (101376, 3) = true := by decide +kernel
  have rfe_0_8 : RF mm TT true [(101376, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 101376 3 0 66560 34816 ones_lit_0_8 RL_lit_0_8 bz_lit_0_8
      (fun _ he => by simp at he) rok_0_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_8
  have rok_0_9 : rok (168960, 3) = true := by decide +kernel
  have rfe_0_9 : RF mm TT true [(168960, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 168960 3 0 132096 36864 ones_lit_0_9 RL_lit_0_9 bz_lit_0_9
      (fun _ he => by simp at he) rok_0_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_9
  have rok_0_10 : rok (20500, 3) = true := by decide +kernel
  have rfe_0_10 : RF mm TT true [(20500, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 20500 3 0 16388 4112 ones_lit_0_10 RL_lit_0_10 bz_lit_0_10
      (fun _ he => by simp at he) rok_0_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_10
  have rok_0_11 : rok (557600, 3) = true := by decide +kernel
  have rfe_0_11 : RF mm TT true [(557600, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 557600 3 0 524320 33280 ones_lit_0_11 RL_lit_0_11 bz_lit_0_11
      (fun _ he => by simp at he) rok_0_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_11
  have rok_0_12 : rok (18450, 3) = true := by decide +kernel
  have rfe_0_12 : RF mm TT true [(18450, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 18450 3 0 16386 2064 ones_lit_0_12 RL_lit_0_12 bz_lit_0_12
      (fun _ he => by simp at he) rok_0_12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_12
  have rok_0_13 : rok (10813440, 3) = true := by decide +kernel
  have rfe_0_13 : RF mm TT true [(10813440, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 10813440 3 0 8454144 2359296 ones_lit_0_13 RL_lit_0_13 bz_lit_0_13
      (fun _ he => by simp at he) rok_0_13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_13
  have rok_0_14 : rok (5406720, 3) = true := by decide +kernel
  have rfe_0_14 : RF mm TT true [(5406720, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 5406720 3 0 1179648 4227072 ones_lit_0_14 RL_lit_0_14 bz_lit_0_14
      (fun _ he => by simp at he) rok_0_14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_14
  have rok_0_15 : rok (3244032, 3) = true := by decide +kernel
  have rfe_0_15 : RF mm TT true [(3244032, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 3244032 3 0 1114112 2129920 ones_lit_0_15 RL_lit_0_15 bz_lit_0_15
      (fun _ he => by simp at he) rok_0_15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_15
  have rok_0_16 : rok (19008, 3) = true := by decide +kernel
  have rfe_0_16 : RF mm TT true [(19008, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 19008 3 0 16448 2560 ones_lit_0_16 RL_lit_0_16 bz_lit_0_16
      (fun _ he => by simp at he) rok_0_16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_16
  have rok_0_17 : rok (12976128, 3) = true := by decide +kernel
  have rfe_0_17 : RF mm TT true [(12976128, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 12976128 3 0 8519680 4456448 ones_lit_0_17 RL_lit_0_17 bz_lit_0_17
      (fun _ he => by simp at he) rok_0_17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_17
  have rok_0_18 : rok (21120, 3) = true := by decide +kernel
  have rfe_0_18 : RF mm TT true [(21120, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 21120 3 0 16512 4608 ones_lit_0_18 RL_lit_0_18 bz_lit_0_18
      (fun _ he => by simp at he) rok_0_18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_18
  have rok_0_19 : rok (25344, 3) = true := by decide +kernel
  have rfe_0_19 : RF mm TT true [(25344, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 25344 3 0 16640 8704 ones_lit_0_19 RL_lit_0_19 bz_lit_0_19
      (fun _ he => by simp at he) rok_0_19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_19
  have rok_0_20 : rok (15153152, 4) = true := by decide +kernel
  have rfe_0_20 : RF mm TT true [(15153152, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 15153152 4 0 8585216 6567936 ones_lit_0_20 RL_lit_0_20 bz_lit_0_20
      (fun _ he => by simp at he) rok_0_20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_20
  have rf0 : RF mm TT true RL0 base.toFinset := rf_append rfe_0_0 (rf_append rfe_0_1 (rf_append rfe_0_2 (rf_append rfe_0_3 (rf_append rfe_0_4 (rf_append rfe_0_5 (rf_append rfe_0_6 (rf_append rfe_0_7 (rf_append rfe_0_8 (rf_append rfe_0_9 (rf_append rfe_0_10 (rf_append rfe_0_11 (rf_append rfe_0_12 (rf_append rfe_0_13 (rf_append rfe_0_14 (rf_append rfe_0_15 (rf_append rfe_0_16 (rf_append rfe_0_17 (rf_append rfe_0_18 (rf_append rfe_0_19 (rfe_0_20))))))))))))))))))))
  have rok_1_0 : rok (20546144, 6) = true := by decide +kernel
  have rfe_1_0 : RF mm TT true [(20546144, 6)] base.toFinset :=
    rf_entry_lit (RL0) [18874944, 557600, 3244032] 20546144 6 0 18415712 2130432 ones_lit_1_0 RL_lit_1_0 bz_lit_1_0
      (rf0) rok_1_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_0
  have rok_1_1 : rok (22708245, 6) = true := by decide +kernel
  have rfe_1_1 : RF mm TT true [(22708245, 6)] base.toFinset :=
    rf_entry_lit (RL0) [20971540, 557073, 5406720] 22708245 6 0 18481157 4227088 ones_lit_1_1 RL_lit_1_1 bz_lit_1_1
      (rf0) rok_1_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_1
  have rok_1_2 : rok (845600, 6) = true := by decide +kernel
  have rfe_1_2 : RF mm TT true [(845600, 6)] base.toFinset :=
    rf_entry_lit (RL0) [787200, 557600, 25344] 845600 6 0 541984 303616 ones_lit_1_2 RL_lit_1_2 bz_lit_1_2
      (rf0) rok_1_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_2
  have rok_1_3 : rok (879424, 6) = true := by decide +kernel
  have rfe_1_3 : RF mm TT true [(879424, 6)] base.toFinset :=
    rf_entry_lit (RL0) [787200, 19008, 25344] 879424 6 0 606528 272896 ones_lit_1_3 RL_lit_1_3 bz_lit_1_3
      (rf0) rok_1_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_3
  have rok_1_4 : rok (844825, 6) = true := by decide +kernel
  have rfe_1_4 : RF mm TT true [(844825, 6)] base.toFinset :=
    rf_entry_lit (RL0) [24600, 786456, 557073] 844825 6 0 541705 303120 ones_lit_1_4 RL_lit_1_4 bz_lit_1_4
      (rf0) rok_1_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_4
  have rok_1_5 : rok (878618, 6) = true := by decide +kernel
  have rfe_1_5 : RF mm TT true [(878618, 6)] base.toFinset :=
    rf_entry_lit (RL0) [24600, 786456, 18450] 878618 6 0 606218 272400 ones_lit_1_5 RL_lit_1_5 bz_lit_1_5
      (rf0) rok_1_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_5
  have rok_1_6 : rok (29388828, 6) = true := by decide +kernel
  have rfe_1_6 : RF mm TT true [(29388828, 6)] base.toFinset :=
    rf_entry_lit (RL0) [24600, 20971540, 20500] 29388828 6 0 25182220 4206608 ones_lit_1_6 RL_lit_1_6 bz_lit_1_6
      (rf0) rok_1_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_6
  have rok_1_7 : rok (11906048, 6) = true := by decide +kernel
  have rfe_1_7 : RF mm TT true [(11906048, 6)] base.toFinset :=
    rf_entry_lit (RL0) [101376, 10813440, 3244032] 11906048 6 0 9503744 2402304 ones_lit_1_7 RL_lit_1_7 bz_lit_1_7
      (rf0) rok_1_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_7
  have rok_1_8 : rok (14070784, 6) = true := by decide +kernel
  have rfe_1_8 : RF mm TT true [(14070784, 6)] base.toFinset :=
    rf_entry_lit (RL0) [168960, 5406720, 12976128] 14070784 6 0 9569280 4501504 ones_lit_1_8 RL_lit_1_8 bz_lit_1_8
      (rf0) rok_1_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_8
  have rok_1_9 : rok (29389696, 6) = true := by decide +kernel
  have rfe_1_9 : RF mm TT true [(29389696, 6)] base.toFinset :=
    rf_entry_lit (RL0) [20972160, 21120, 25344] 29389696 6 0 25182592 4207104 ones_lit_1_9 RL_lit_1_9 bz_lit_1_9
      (rf0) rok_1_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_9
  have rok_1_10 : rok (14057888, 5) = true := by decide +kernel
  have rfe_1_10 : RF mm TT true [(14057888, 5)] base.toFinset :=
    rf_entry_lit (RL0) [5406720, 12976128] 14057888 5 0 9568672 4489216 ones_lit_1_10 RL_lit_1_10 bz_lit_1_10
      (rf0) rok_1_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_10
  have rok_1_11 : rok (11895136, 5) = true := by decide +kernel
  have rfe_1_11 : RF mm TT true [(11895136, 5)] base.toFinset :=
    rf_entry_lit (RL0) [10813440, 3244032] 11895136 5 0 9503072 2392064 ones_lit_1_11 RL_lit_1_11 bz_lit_1_11
      (rf0) rok_1_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_11
  have rok_1_12 : rok (14057485, 5) = true := by decide +kernel
  have rfe_1_12 : RF mm TT true [(14057485, 5)] base.toFinset :=
    rf_entry_lit (RL0) [5406720, 12976128] 14057485 5 0 9568269 4489216 ones_lit_1_12 RL_lit_1_12 bz_lit_1_12
      (rf0) rok_1_12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_12
  have rok_1_13 : rok (852826, 5) = true := by decide +kernel
  have rfe_1_13 : RF mm TT true [(852826, 5)] base.toFinset :=
    rf_entry_lit (RL0) [787200, 786456] 852826 5 0 590154 262672 ones_lit_1_13 RL_lit_1_13 bz_lit_1_13
      (rf0) rok_1_13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_13
  have rok_1_14 : rok (29361052, 5) = true := by decide +kernel
  have rfe_1_14 : RF mm TT true [(29361052, 5)] base.toFinset :=
    rf_entry_lit (RL0) [20971540, 20972160] 29361052 5 0 25166220 4194832 ones_lit_1_14 RL_lit_1_14 bz_lit_1_14
      (rf0) rok_1_14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_14
  have rok_1_15 : rok (26425, 5) = true := by decide +kernel
  have rfe_1_15 : RF mm TT true [(26425, 5)] base.toFinset :=
    rf_entry_lit (RL0) [24600, 25344] 26425 5 0 17705 8720 ones_lit_1_15 RL_lit_1_15 bz_lit_1_15
      (rf0) rok_1_15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_15
  have rok_1_16 : rok (11894795, 5) = true := by decide +kernel
  have rfe_1_16 : RF mm TT true [(11894795, 5)] base.toFinset :=
    rf_entry_lit (RL0) [10813440, 3244032] 11894795 5 0 9502731 2392064 ones_lit_1_16 RL_lit_1_16 bz_lit_1_16
      (rf0) rok_1_16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_16
  have rok_1_17 : rok (27482, 4) = true := by decide +kernel
  have rfe_1_17 : RF mm TT true [(27482, 4)] base.toFinset :=
    rf_entry_lit (RL0) [24600] 27482 4 0 16714 10768 ones_lit_1_17 RL_lit_1_17 bz_lit_1_17
      (rf0) rok_1_17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_17
  have rok_1_18 : rok (7576576, 4) = true := by decide +kernel
  have rfe_1_18 : RF mm TT true [(7576576, 4)] base.toFinset :=
    rf_entry_lit (RL0) [101376] 7576576 4 0 1246208 6330368 ones_lit_1_18 RL_lit_1_18 bz_lit_1_18
      (rf0) rok_1_18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_18
  have rok_1_19 : rok (29596, 4) = true := by decide +kernel
  have rfe_1_19 : RF mm TT true [(29596, 4)] base.toFinset :=
    rf_entry_lit (RL0) [24600] 29596 4 0 16780 12816 ones_lit_1_19 RL_lit_1_19 bz_lit_1_19
      (rf0) rok_1_19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_19
  have rok_1_20 : rok (820025, 4) = true := by decide +kernel
  have rfe_1_20 : RF mm TT true [(820025, 4)] base.toFinset :=
    rf_entry_lit (RL0) [787200] 820025 4 0 524585 295440 ones_lit_1_20 RL_lit_1_20 bz_lit_1_20
      (rf0) rok_1_20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_20
  have rf1 : RF mm TT true RL1 base.toFinset := rf_append rfe_1_0 (rf_append rfe_1_1 (rf_append rfe_1_2 (rf_append rfe_1_3 (rf_append rfe_1_4 (rf_append rfe_1_5 (rf_append rfe_1_6 (rf_append rfe_1_7 (rf_append rfe_1_8 (rf_append rfe_1_9 (rf_append rfe_1_10 (rf_append rfe_1_11 (rf_append rfe_1_12 (rf_append rfe_1_13 (rf_append rfe_1_14 (rf_append rfe_1_15 (rf_append rfe_1_16 (rf_append rfe_1_17 (rf_append rfe_1_18 (rf_append rfe_1_19 (rfe_1_20))))))))))))))))))))
  have rok_2_0 : rok (16235520, 7) = true := by decide +kernel
  have rfe_2_0 : RF mm TT true [(16235520, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [11906048, 14070784, 15153152, 7576576] 16235520 7 0 9634816 6600704 ones_lit_2_0 RL_lit_2_0 bz_lit_2_0
      (rf_append (rf0) rf1) rok_2_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_0
  have rok_2_1 : rok (14070797, 7) = true := by decide +kernel
  have rfe_2_1 : RF mm TT true [(14070797, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [14070784, 14057485] 14070797 7 0 9569293 4501504 ones_lit_2_1 RL_lit_2_1 bz_lit_2_1
      (rf_append (rf0) rf1) rok_2_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_1
  have rok_2_2 : rok (11906059, 7) = true := by decide +kernel
  have rfe_2_2 : RF mm TT true [(11906059, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [11906048, 11894795] 11906059 7 0 9503755 2402304 ones_lit_2_2 RL_lit_2_2 bz_lit_2_2
      (rf_append (rf0) rf1) rok_2_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_2
  have rok_2_3 : rok (11906400, 7) = true := by decide +kernel
  have rfe_2_3 : RF mm TT true [(11906400, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [11906048, 11895136] 11906400 7 0 9504096 2402304 ones_lit_2_3 RL_lit_2_3 bz_lit_2_3
      (rf_append (rf0) rf1) rok_2_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_3
  have rok_2_4 : rok (14071200, 7) = true := by decide +kernel
  have rfe_2_4 : RF mm TT true [(14071200, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [14070784, 14057888] 14071200 7 0 9569696 4501504 ones_lit_2_4 RL_lit_2_4 bz_lit_2_4
      (rf_append (rf0) rf1) rok_2_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_4
  have rok_2_5 : rok (845625, 7) = true := by decide +kernel
  have rfe_2_5 : RF mm TT true [(845625, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [845600, 844825, 26425, 820025] 845625 7 0 541993 303632 ones_lit_2_5 RL_lit_2_5 bz_lit_2_5
      (rf_append (rf0) rf1) rok_2_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_5
  have rok_2_6 : rok (29389724, 7) = true := by decide +kernel
  have rfe_2_6 : RF mm TT true [(29389724, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [29388828, 29389696, 29361052, 29596] 29389724 7 0 25182604 4207120 ones_lit_2_6 RL_lit_2_6 bz_lit_2_6
      (rf_append (rf0) rf1) rok_2_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_6
  have rok_2_7 : rok (879450, 7) = true := by decide +kernel
  have rfe_2_7 : RF mm TT true [(879450, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [879424, 878618, 852826, 27482] 879450 7 0 606538 272912 ones_lit_2_7 RL_lit_2_7 bz_lit_2_7
      (rf_append (rf0) rf1) rok_2_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_7
  have rok_2_8 : rok (24871671, 7) = true := by decide +kernel
  have rfe_2_8 : RF mm TT true [(24871671, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [20546144, 22708245, 18874386, 557073, 5406720] 24871671 7 0 18546919 6324752 ones_lit_2_8 RL_lit_2_8 bz_lit_2_8
      (rf_append (rf0) rf1) rok_2_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_8
  have rf2 : RF mm TT true RL2 base.toFinset := rf_append rfe_2_0 (rf_append rfe_2_1 (rf_append rfe_2_2 (rf_append rfe_2_3 (rf_append rfe_2_4 (rf_append rfe_2_5 (rf_append rfe_2_6 (rf_append rfe_2_7 (rfe_2_8))))))))
  have rok_3_0 : rok (913275, 8) = true := by decide +kernel
  have rfe_3_0 : RF mm TT true [(913275, 8)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [845625, 879450] 913275 8 0 607595 305680 ones_lit_3_0 RL_lit_3_0 bz_lit_3_0
      (rf_append (rf_append (rf0) rf1) rf2) rok_3_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_3_0
  have chk_e_3_1 : JL_3_1.all (sJ 16236000 9635296 ones_lit_3_1 6600704 RL_lit_3_1) = true := by
    rw [JL_3_1_eq, JL_3_1_lit]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨item_e_3_1_g0, item_e_3_1_g1⟩
  have rok_3_1 : rok (16236000, 8) = true := by decide +kernel
  have rfe_3_1 : RF mm TT true [(16236000, 8)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [16235520, 11906400, 14071200] 16236000 8 0 9635296 6600704 ones_lit_3_1 RL_lit_3_1 bz_lit_3_1
      (rf_append (rf_append (rf0) rf1) rf2) rok_3_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      chk_e_3_1
  have chk_e_3_2 : JL_3_2.all (sJ 16235535 9634831 ones_lit_3_2 6600704 RL_lit_3_2) = true := by
    rw [JL_3_2_eq, JL_3_2_lit]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨item_e_3_2_g0, item_e_3_2_g1⟩
  have rok_3_2 : rok (16235535, 8) = true := by decide +kernel
  have rfe_3_2 : RF mm TT true [(16235535, 8)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [16235520, 14070797, 11906059] 16235535 8 0 9634831 6600704 ones_lit_3_2 RL_lit_3_2 bz_lit_3_2
      (rf_append (rf_append (rf0) rf1) rf2) rok_3_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      chk_e_3_2
  have rf3 : RF mm TT true RL3 base.toFinset := rf_append rfe_3_0 (rf_append rfe_3_1 (rfe_3_2))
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
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26953199 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hM, _, hs, hR⟩
  exact PEqualNP.Outside.V_meta_124037__k10.Inf.lowR C.size (by omega) (PEqualNP.Outside.V_meta_124037__k10.Inf.bridge C hM hR)

end PEqualNP.Outside.V_meta_124037__k10

theorem PEqualNP.Outside.V_meta_124037__k10 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26953199 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26953199 (5 * i.val + j.val)) C →
  10 ≤ C.size) :=
  ⟨PEqualNP.Outside.V_meta_124037__k10.sup_main, fun C h1 h2 h3 => by
    by_contra h
    exact PEqualNP.Outside.V_meta_124037__k10.inf_main ⟨C, h1, h2, by omega, h3⟩⟩
