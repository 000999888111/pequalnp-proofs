import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124541__k12

namespace Sup

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.or, [2, 11]⟩, ⟨GateOp.or, [5, 15]⟩, ⟨GateOp.or, [8, 16]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.and, [14, 17]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.and, [15, 20]⟩, ⟨GateOp.or, [19, 21]⟩, ⟨GateOp.or, [18, 22]⟩], 23⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  decide

def fullM : ℕ := 2 ^ 36 - 1

def evalOpN (m : ℕ) : GateOp → List ℕ → ℕ
  | GateOp.and, l => l.foldr (· &&& ·) m
  | GateOp.or, l => l.foldr (· ||| ·) 0
  | GateOp.not, l => m ^^^ l.headD 0
  | _, _ => 0

def evW (m : ℕ) (gs : List Gate) (w : List ℕ) : List ℕ :=
  gs.foldl (fun ws g => ws ++ [evalOpN m g.op (g.inputs.map fun i => ws.getD i 0)]) w

def initW : List ℕ :=
  (List.range 6).map (fun r => (List.range 6).foldl (fun acc c => acc ||| (1 <<< (6 * r + c))) 0) ++
  (List.range 6).map (fun c => (List.range 6).foldl (fun acc r => acc ||| (1 <<< (6 * r + c))) 0)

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
theorem h_init : ∀ (u : Fin 6) (v : Fin 6), initW.map (fun x => x.testBit (6 * u.val + v.val)) = PEqualNP.Represents.oneEach u v := by
  decide +kernel

theorem eval_eq_outM (u : Fin 6) (v : Fin 6) : C0.eval (PEqualNP.Represents.oneEach u v) = outM.testBit (6 * u.val + v.val) := by
  have hp : 6 * u.val + v.val < 36 := by have := u.isLt; have := v.isLt; omega
  have hm : fullM.testBit (6 * u.val + v.val) = true := by simp only [fullM, Nat.testBit_two_pow_sub_one, decide_eq_true hp]
  have h1 := evW_map hm C0.gates initW h_ops
  have h2 := congrArg (fun l => l.getD C0.output false) h1
  rw [h_init u v, getD_map_tb] at h2
  simpa [Circuit.eval, Circuit.wires, outM] using h2.symm

end Sup

set_option maxHeartbeats 0 in
theorem sup_main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17743190016 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.V_meta_124541__k12.Sup.C0, PEqualNP.Outside.V_meta_124541__k12.Sup.m0, PEqualNP.Outside.V_meta_124541__k12.Sup.r0, by decide, ?_⟩
  intro u v
  rw [PEqualNP.Outside.V_meta_124541__k12.Sup.eval_eq_outM u v]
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

def sepS (ones : List ℕ) (zers m : ℕ) (l : List ℕ) : Bool :=
  let lp := l.map fun w => (w, w ^^^ m)
  ones.all fun p => decide (accSep p lp zers = 0)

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
  rw [decide_eq_true_eq]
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

def chkKBT (m : ℕ) (R : List (ℕ × ℕ))
    (Rec : List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → List ℕ → Option (List ℕ))
    (k a b : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) (d : Bool) (tr : List ℕ) : Option (List ℕ) :=
  let d' := if d then 1 else 0
  if alw pr d' a b && nw m (bop d a b) l then
    let v := bop d a b
    let rem := rmv a b l
    let vrem := v :: rem
    match tr with
    | [] => none
    | tag :: tr1 =>
      if Nat.beq tag 0 then
        let pr2 := (v, d', a, b)
        let nz2 := upd R v l nz
        let s := rem.length
        match (if Nat.ble s k then Rec vrem pr2 nz2 tr1 else some tr1) with
        | none => none
        | some tr2 =>
          match (if Nat.ble (s + 1) k then Rec (v :: a :: rem) pr2 nz2 tr2 else some tr2) with
          | none => none
          | some tr3 =>
            match (if Nat.ble (s + 1) k then Rec (v :: b :: rem) pr2 nz2 tr3 else some tr3) with
            | none => none
            | some tr4 =>
              if Nat.ble (s + 2) k then Rec (v :: a :: b :: rem) pr2 nz2 tr4 else some tr4
      else
        if Nat.ble 3 k && chkMvBok1 R nz (tag - 1) k v l vrem then some tr1 else none
  else some tr

def chkKidsT (m : ℕ) (R : List (ℕ × ℕ))
    (Rec : List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → List ℕ → Option (List ℕ))
    (k : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) (tr : List ℕ) : Option (List ℕ) :=
  chkList (fun a trA =>
    chkList (fun b trB =>
      if Nat.blt a b then
        match chkKBT m R Rec k a b l pr nz false trB with
        | none => none
        | some tr1 => chkKBT m R Rec k a b l pr nz true tr1
      else some trB) l trA) l tr

def chkT (m T zers : ℕ) (R : List (ℕ × ℕ)) (k : ℕ) :
    List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → List ℕ → Option (List ℕ) :=
  Nat.rec (motive := fun _ => List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → List ℕ → Option (List ℕ))
    (fun l _ _ tr => if !(isT T l) then some tr else none)
    (fun k Rec l pr nz tr =>
      if Nat.beq k 0 then (if srch1 T l then some tr else none)
      else if Nat.beq k 1 then (if srch2 T l then some tr else none)
      else if Nat.blt (k + 2) l.length then some tr
      else match tr with
        | [] => none
        | tag :: tr1 =>
          if Nat.beq tag 0 then chkKidsT m R Rec k l pr nz tr1
          else if Nat.blt tag 64 then (if chkBok1 R nz (tag - 1) (k + 1) l then some tr1 else none)
          else (if chkCov1 T zers (tag - 64) l then some tr1 else none)) k

def unp5 : List ℕ → List ℕ
  | [] => []
  | w :: ws =>
    (w % 4160) :: ((w / 4160) % 4160) :: ((w / 17305600) % 4160) :: ((w / 71991296000) % 4160) :: (w / 299483791360000) :: unp5 ws

def chkJobsT (m T zers : ℕ) (R : List (ℕ × ℕ)) :
    List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) → List ℕ → Bool
  | [], _ => true
  | (k, _, l, pr, nz) :: js, tr =>
    match chkT m T zers R k l pr nz tr with
    | none => false
    | some tr1 => chkJobsT m T zers R js tr1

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
  (subsSep ones zers m b).flatMap fun l => (List.range L).flatMap fun k =>
    (List.range (k + 1)).map fun t => (k, t, l, ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), R.map fun _ => 0)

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
  · simp only [jobs0N, List.mem_flatMap, List.mem_map] at hj
    rcases hj with ⟨l, hl, k, _, t, _, rfl⟩
    refine sJ_of_skip (fun h => hTb ?_) hs
    have hl' : l ∈ subs (bnc m b) := (List.mem_filter.1 hl).1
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

theorem chkKB_of_chkKBT {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)}
    {Rec : List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → List ℕ → Option (List ℕ)}
    {k a b : ℕ} {l : List ℕ} {pr : ℕ × ℕ × ℕ × ℕ} {nz : List ℕ} {d : Bool} {tr tr' : List ℕ}
    (ih : ∀ l1 pr1 nz1 t0 t1, nz1.length = R.length →
      Rec l1 pr1 nz1 t0 = some t1 → srch m T ones zers R k 0 l1 pr1 nz1 = true)
    (hlen : nz.length = R.length)
    (ht : chkKBT m R Rec k a b l pr nz d tr = some tr') :
    chkKB m R (srch m T ones zers R k) k 0 a b l pr nz d = true := by
  unfold chkKBT at ht
  unfold chkKB
  dsimp only at ht ⊢
  by_cases hg : (alw pr (if d then 1 else 0) a b && nw m (bop d a b) l) = true
  · simp only [hg, ite_true, Nat.add_zero] at ht ⊢
    cases tr with
    | nil => simp at ht
    | cons tag tr1 =>
      dsimp only at ht
      by_cases htag : tag = 0
      · have hb : Nat.beq tag 0 = true := by rw [Nat.beq_eq]; exact htag
        simp only [hb, ite_true] at ht
        have hlen2 : (upd R (bop d a b) l nz).length = R.length := len_upd _ _ _ _ hlen
        cases h1 : (if Nat.ble (rmv a b l).length k = true then
            Rec (bop d a b :: rmv a b l) (bop d a b, if d then 1 else 0, a, b) (upd R (bop d a b) l nz) tr1
            else some tr1) with
        | none => rw [h1] at ht; simp at ht
        | some tr2 =>
          rw [h1] at ht; dsimp only at ht
          cases h2 : (if Nat.ble ((rmv a b l).length + 1) k = true then
              Rec (bop d a b :: a :: rmv a b l) (bop d a b, if d then 1 else 0, a, b) (upd R (bop d a b) l nz) tr2
              else some tr2) with
          | none => rw [h2] at ht; simp at ht
          | some tr3 =>
            rw [h2] at ht; dsimp only at ht
            cases h3 : (if Nat.ble ((rmv a b l).length + 1) k = true then
                Rec (bop d a b :: b :: rmv a b l) (bop d a b, if d then 1 else 0, a, b) (upd R (bop d a b) l nz) tr3
                else some tr3) with
            | none => rw [h3] at ht; simp at ht
            | some tr4 =>
              rw [h3] at ht; dsimp only at ht
              simp only [Bool.and_eq_true]
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · by_cases hs1 : Nat.ble (rmv a b l).length k = true
                · simp only [hs1, ite_true] at h1 ⊢; exact ih _ _ _ _ _ hlen2 h1
                · simp [hs1]
              · by_cases hs2 : Nat.ble ((rmv a b l).length + 1) k = true
                · simp only [hs2, ite_true] at h2 h3 ⊢
                  exact Bool.and_eq_true_iff.2 ⟨ih _ _ _ _ _ hlen2 h2, ih _ _ _ _ _ hlen2 h3⟩
                · simp [hs2]
              · by_cases hs3 : Nat.ble ((rmv a b l).length + 2) k = true
                · simp only [hs3, ite_true] at ht ⊢; exact ih _ _ _ _ _ hlen2 ht
                · simp [hs3]
      · have hbf : Nat.beq tag 0 = false := nat_beq_false.2 htag
        simp only [hbf, Bool.false_eq_true, ite_false] at ht
        by_cases hm : (Nat.ble 3 k && chkMvBok1 R nz (tag - 1) k (bop d a b) l (bop d a b :: rmv a b l)) = true
        · simp only [Bool.and_eq_true, Nat.ble_eq] at hm
          obtain ⟨hk3, hmv⟩ := hm
          obtain ⟨hb1, hb2, hb3, hb4⟩ := bok_false_of_chkMvBok1 hlen hmv
          simp only [Bool.and_eq_true]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · by_cases hs1 : Nat.ble (rmv a b l).length k = true
            · simp only [hs1, ite_true]; exact srch_mvBok hk3 hb1
            · simp [hs1]
          · by_cases hs2 : Nat.ble ((rmv a b l).length + 1) k = true
            · simp only [hs2, ite_true]
              exact Bool.and_eq_true_iff.2 ⟨srch_mvBok hk3 hb2, srch_mvBok hk3 hb3⟩
            · simp [hs2]
          · by_cases hs3 : Nat.ble ((rmv a b l).length + 2) k = true
            · simp only [hs3, ite_true]; exact srch_mvBok hk3 hb4
            · simp [hs3]
        · simp [hm] at ht
  · simp [hg]

theorem srch_of_chkT {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)} :
    ∀ (k : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz tr tr' : List ℕ),
      nz.length = R.length → chkT m T zers R k l pr nz tr = some tr' →
      srch m T ones zers R k 0 l pr nz = true
  | 0, l, pr, nz, tr, tr', _, ht => by
    have ht' : (if !(isT T l) = true then some tr else none) = some tr' := ht
    show !(Nat.beq 0 0 && isT T l) = true
    cases h : isT T l with
    | true => simp [h] at ht'
    | false => rfl
  | k + 1, l, pr, nz, tr, tr', hlen, ht => by
    have hchk : chkT m T zers R (k + 1) l pr nz tr =
        (if Nat.beq k 0 then (if srch1 T l then some tr else none)
         else if Nat.beq k 1 then (if srch2 T l then some tr else none)
         else if Nat.blt (k + 2) l.length then some tr
         else match tr with
           | [] => none
           | tag :: tr1 =>
             if Nat.beq tag 0 then chkKidsT m R (chkT m T zers R k) k l pr nz tr1
             else if Nat.blt tag 64 then (if chkBok1 R nz (tag - 1) (k + 1) l then some tr1 else none)
             else (if chkCov1 T zers (tag - 64) l then some tr1 else none)) := by
      cases tr <;> simp only [chkT]
    have hsrch : srch m T ones zers R (k + 1) 0 l pr nz =
        (if Nat.beq k 0 && Nat.beq 0 0 then srch1 T l
         else if Nat.beq k 0 && Nat.beq 0 1 then srch1N m T l
         else if Nat.beq k 1 && Nat.beq 0 0 then srch2 T l
         else prn m T ones zers R k 0 l nz || chkKids m R (srch m T ones zers R k) k 0 l pr nz) := by
      simp only [srch]
    rw [hchk] at ht
    rw [hsrch]
    have h00 : Nat.beq 0 0 = true := rfl
    have h11 : Nat.beq 1 1 = true := rfl
    by_cases hk0 : k = 0
    · subst hk0; simp only [h00, Bool.and_self, ite_true] at ht ⊢
      by_cases h : srch1 T l = true
      · exact h
      · simp [h] at ht
    · have hk0f : Nat.beq k 0 = false := nat_beq_false.2 hk0
      simp only [hk0f, Bool.false_and, Bool.false_eq_true, ite_false] at ht ⊢
      by_cases hk1 : k = 1
      · subst hk1; simp only [h11, h00, Bool.and_self, ite_true] at ht ⊢
        by_cases h : srch2 T l = true
        · exact h
        · simp [h] at ht
      · have hk1f : Nat.beq k 1 = false := nat_beq_false.2 hk1
        simp only [hk1f, Bool.false_and, Bool.false_eq_true, ite_false] at ht ⊢
        by_cases hlenl : Nat.blt (k + 2) l.length = true
        · simp only [prn, hlenl, Nat.add_zero, Bool.true_or]
        · have hlenlf : Nat.blt (k + 2) l.length = false := Bool.eq_false_iff.2 hlenl
          simp only [hlenlf, Bool.false_eq_true, ite_false] at ht
          cases tr with
          | nil => simp at ht
          | cons tag tr1 =>
            dsimp only at ht
            by_cases htag : tag = 0
            · have htb : Nat.beq tag 0 = true := by rw [Nat.beq_eq]; exact htag
              simp only [htb, ite_true] at ht
              unfold chkKidsT at ht
              have ih := fun l1 pr1 nz1 t0 t1 hl1 h => @srch_of_chkT m T zers ones R k l1 pr1 nz1 t0 t1 hl1 h
              apply Bool.or_eq_true_iff.2; right
              simp only [chkKids, List.all_eq_true, Bool.true_and]
              intro a ha b hb
              by_cases hab : Nat.blt a b = true
              · simp only [hab, ite_true, Bool.and_eq_true]
                obtain ⟨tA, tA', htA⟩ := chkList_ok l tr1 tr' ht a ha
                obtain ⟨tB, tB', htB⟩ := chkList_ok l tA tA' htA b hb
                simp only [hab, ite_true] at htB
                cases hf : chkKBT m R (chkT m T zers R k) k a b l pr nz false tB with
                | none => rw [hf] at htB; simp at htB
                | some t1 =>
                  rw [hf] at htB; dsimp only at htB
                  exact ⟨chkKB_of_chkKBT ih hlen hf, chkKB_of_chkKBT ih hlen htB⟩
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
                by_cases hc1 : chkCov1 T zers (tag - 64) l = true
                · simp only [prn, h00, ite_true, covM_false_of_chkCov1 hc1, Bool.not_false, Bool.or_true]
                · simp [hc1] at ht

theorem all_sJ_of_chkJobsT {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)} :
    ∀ (J : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)) (tr : List ℕ),
      (∀ j ∈ J, j.2.1 = 0 ∧ j.2.2.2.2.length = R.length) →
      chkJobsT m T zers R J tr = true →
      J.all (sJ m T ones zers R) = true
  | [], _, _, _ => rfl
  | (k, t, l, pr, nz) :: js, tr, hinv, hchk => by
    simp only [chkJobsT] at hchk
    cases h0 : chkT m T zers R k l pr nz tr with
    | none => simp [h0] at hchk
    | some tr1 =>
      simp only [h0] at hchk
      have hhead := hinv (k, t, l, pr, nz) List.mem_cons_self
      have ht0 : t = 0 := hhead.1
      subst ht0
      have hs := @srch_of_chkT m T zers ones R k l pr nz tr tr1 hhead.2 h0
      have htail : js.all (sJ m T ones zers R) = true :=
        all_sJ_of_chkJobsT js tr1 (fun j hj => hinv j (List.mem_cons_of_mem _ hj)) hchk
      simp [sJ, hs, htail]

theorem jobs0R_t0_len (ones : List ℕ) (zers m : ℕ) (R : List (ℕ × ℕ)) (b : List ℕ) (L : ℕ) :
    ∀ j ∈ jobs0R ones zers m R b L, j.2.1 = 0 ∧ j.2.2.2.2.length = R.length := by
  intro j hj
  simp only [jobs0R, List.mem_flatMap, List.mem_map] at hj
  rcases hj with ⟨_, _, _, _, rfl⟩
  simp

theorem exN_t0_len {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)} :
    ∀ (d : ℕ) (J : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)),
      (∀ j ∈ J, j.2.1 = 0 ∧ j.2.2.2.2.length = R.length) →
      ∀ j ∈ exN m T ones zers R d J, j.2.1 = 0 ∧ j.2.2.2.2.length = R.length
  | 0, _, hJ, j, hj => hJ j hj
  | d + 1, J, hJ, j, hj => by
    refine exN_t0_len d _ ?_ j hj
    intro x hx
    simp only [List.mem_flatMap] at hx
    rcases hx with ⟨⟨k, t, l, pr, nz⟩, hy, hxy⟩
    obtain ⟨ht0, hlen⟩ := hJ _ hy
    subst ht0
    cases k with
    | zero =>
      simp only [ex1, List.mem_singleton] at hxy
      subst hxy; exact ⟨rfl, hlen⟩
    | succ k =>
      simp only [ex1, Nat.zero_ne_one, and_false, ite_false] at hxy
      split_ifs at hxy with hk0 hk2 hp
      · simp only [List.mem_singleton] at hxy; subst hxy; exact ⟨rfl, hlen⟩
      · simp only [List.mem_singleton] at hxy; subst hxy; exact ⟨rfl, hlen⟩
      · simp at hxy
      · simp only [List.mem_map] at hxy
        rcases hxy with ⟨e, he, rfl⟩
        simp only [kids, List.mem_flatMap, List.mem_append, kN, List.not_mem_nil, false_or] at he
        rcases he with ⟨a, _, b, _, he⟩
        by_cases hab : Nat.blt a b = true
        · simp only [hab, ite_true] at he
          rcases List.mem_append.1 he with h | h
          · simp only [kB, Bool.false_eq_true, ite_false] at h
            by_cases hal : (alw pr 0 a b && nw m (bop false a b) l) = true
            · simp only [hal, ite_true, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h.1 with rfl | rfl | rfl | rfl <;> exact ⟨rfl, len_upd _ _ _ _ hlen⟩
            · simp only [hal, ite_false] at h; simp at h
          · simp only [kB, ite_true] at h
            by_cases hal : (alw pr 1 a b && nw m (bop true a b) l) = true
            · simp only [hal, ite_true, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h.1 with rfl | rfl | rfl | rfl <;> exact ⟨rfl, len_upd _ _ _ _ hlen⟩
            · simp only [hal, ite_false] at h; simp at h
        · simp only [hab, ite_false] at he; simp at he

theorem exN_filter_jobs0R_t0_len {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)}
    {b : List ℕ} {d L : ℕ} {p : (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) → Bool} :
    ∀ j ∈ exN m T ones zers R d ((jobs0R ones zers m R b L).filter p),
      j.2.1 = 0 ∧ j.2.2.2.2.length = R.length :=
  fun j hj => exN_t0_len d _ (fun x hx => jobs0R_t0_len ones zers m R b L x (List.mem_filter.1 hx).1) j hj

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
  have hl_mem : l ∈ subsSep ones zers m b := List.mem_filter.2 ⟨filter_subs _ _, hsep⟩
  have ht' : t ∈ List.range (k + 1) := List.mem_range.2 (by have := fr_t hF; omega)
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

def TAB : ℕ := 17743190016
def AF (i : Fin 6) (j : Fin 6) : Bool := Nat.testBit TAB (6 * i.val + j.val)
def mm : ℕ := 2 ^ 36 - 1
def TT : ℕ := TAB
def ones : List ℕ := (List.range 36).filter fun p => TAB.testBit p
def zers : ℕ := mm ^^^ TT
def xs : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def base : List ℕ := xs ++ [0, mm]

def RL0 : List (ℕ × ℕ) := [(54774411264, 7), (62292467712, 7), (29444124672, 7), (46903767040, 7)]
def RL1 : List (ℕ × ℕ) := [(64356331520, 10)]
def RR : List (ℕ × ℕ) := RL0 ++ RL1

def onesZ (z : ℕ) : List ℕ := ones.filter fun p => z.testBit p
def bz (z : ℕ) : List ℕ := (base.map fun w => w &&& z).dedup
def rok (e : ℕ × ℕ) : Bool :=
  decide (1 ≤ e.2) && decide (e.1 &&& mm = e.1) && !decide (TT &&& e.1 ∈ bz e.1) &&
    !decide (TT &&& e.1 = 0) && !decide (TT &&& e.1 = e.1)

def subJ (Rp Rc : List (ℕ × ℕ)) :
    List ((ℕ × ℕ) × List (ℕ × ℕ) × (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)) :=
  Rc.flatMap fun e =>
    let Rf := Rp.filter fun r => decide (r.1 &&& e.1 = r.1)
    ((jobs0R (onesZ e.1) (zers &&& e.1) e.1 Rf (bz e.1) e.2).filter
      fun j => !(skipJ e.1 (TT &&& e.1) (onesZ e.1) (zers &&& e.1) Rf j)).map fun j => (e, Rf, j)

def sR (x : (ℕ × ℕ) × List (ℕ × ℕ) × (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)) : Bool :=
  sJ x.1.1 (TT &&& x.1.1) (onesZ x.1.1) (zers &&& x.1.1) x.2.1 x.2.2

def J0all : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  jobs0R ones zers mm RR base (12)

def J0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  J0all.filter fun j => !(skipJ mm TT ones zers RR j)

def ones_lit_0_0 : List ℕ := [12, 16, 17, 23, 34]
def RL_lit_0_0 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_0 : List ℕ := [208896, 13369344, 54760833024, 1074008064, 2148016128, 17184129024, 34368258048, 0, 54774411264]
def EJ_0_0 := exN 54774411264 17188458496 ones_lit_0_0 37585952768 RL_lit_0_0 0
  ((jobs0R ones_lit_0_0 37585952768 54774411264 RL_lit_0_0 bz_lit_0_0 7).filter
    fun j => !(skipJ 54774411264 17188458496 ones_lit_0_0 37585952768 RL_lit_0_0 j))
def ones_lit_0_1 : List ℕ := [15, 16, 17, 23, 34]
def RL_lit_0_1 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_1 : List ℕ := [237568, 15204352, 62277025792, 2148016128, 8592064512, 17184129024, 34368258048, 0, 62292467712]
def EJ_0_1 := exN 62292467712 17188487168 ones_lit_0_1 45103980544 RL_lit_0_1 0
  ((jobs0R ones_lit_0_1 45103980544 62292467712 RL_lit_0_1 bz_lit_0_1 7).filter
    fun j => !(skipJ 62292467712 17188487168 ones_lit_0_1 45103980544 RL_lit_0_1 j))
def ones_lit_0_2 : List ℕ := [12, 15, 16, 24, 34]
def RL_lit_0_2 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_2 : List ℕ := [110592, 452984832, 28991029248, 1090523136, 2181046272, 8724185088, 17448370176, 0, 29444124672]
def EJ_0_2 := exN 29444124672 17196748800 ones_lit_0_2 12247375872 RL_lit_0_2 0
  ((jobs0R ones_lit_0_2 12247375872 29444124672 RL_lit_0_2 bz_lit_0_2 7).filter
    fun j => !(skipJ 29444124672 17196748800 ones_lit_0_2 12247375872 RL_lit_0_2 j))
def ones_lit_0_3 : List ℕ := [12, 15, 17, 23, 24, 29]
def RL_lit_0_3 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_3 : List ℕ := [176128, 11272192, 721420288, 46170898432, 1090785280, 2181570560, 8726282240, 34905128960, 0, 46903767040]
def EJ_0_3 := exN 46903767040 562204672 ones_lit_0_3 46341562368 RL_lit_0_3 0
  ((jobs0R ones_lit_0_3 46341562368 46903767040 RL_lit_0_3 bz_lit_0_3 7).filter
    fun j => !(skipJ 46903767040 562204672 ones_lit_0_3 46341562368 RL_lit_0_3 j))
def ones_lit_1_0 : List ℕ := [12, 15, 16, 17, 23, 24, 29, 34]
def RL_lit_1_0 : List (ℕ × ℕ) := [(54774411264, 7), (62292467712, 7), (29444124672, 7), (46903767040, 7)]
def bz_lit_1_0 : List ℕ := [241664, 15466496, 989855744, 63350767616, 1090785280, 2181570560, 8726282240, 17452564480, 34905128960, 0, 64356331520]
def EJ_1_0 := exN 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0 1
  ((jobs0R ones_lit_1_0 46614192128 64356331520 RL_lit_1_0 bz_lit_1_0 10).filter
    fun j => !(skipJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0 j))
def mm_lit : ℕ := 68719476735
def zers_lit_r : ℕ := 50976286719
def ones_lit_r : List ℕ := [11, 12, 15, 16, 17, 20, 23, 24, 29, 34]
def RR_lit_r : List (ℕ × ℕ) := [(54774411264, 7), (62292467712, 7), (29444124672, 7), (46903767040, 7), (64356331520, 10)]
def base_lit_r : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040, 0, 68719476735]
def J0L : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0R ones_lit_r zers_lit_r mm_lit RR_lit_r base_lit_r (12)).filter
    fun j => !(skipJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r j)

set_option maxHeartbeats 0 in
theorem xs_eq : xs = List.ofFn (fun i : Fin 6 => enc (fun p => decide (p / 6 = i.val)) (List.range 36)) ++
    List.ofFn (fun i : Fin 6 => enc (fun p => decide (p % 6 = i.val)) (List.range 36)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem tt_lt : TT < 2 ^ 36 := by decide +kernel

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
  by_cases hqn : q < 36
  · have hmm : mm.testBit q = true := by
      simp only [mm, Nat.testBit_two_pow_sub_one, hqn, decide_true]
    simp only [zers, Nat.testBit_xor, hmm] at hq
    cases hb : TT.testBit q <;> simp_all
  · have hlt : TT < 2 ^ q := lt_of_lt_of_le tt_lt (Nat.pow_le_pow_right (by omega) (by omega))
    exact Nat.testBit_eq_false_of_lt hlt

theorem bz_eq (z : ℕ) : (bz z).toFinset = Im z base.toFinset := by
  ext x
  simp [bz, Im]

theorem rf_step (Rp Rc : List (ℕ × ℕ))
    (hRF : RF mm TT false Rp base.toFinset)
    (hok : Rc.all rok = true)
    (hchk : (subJ Rp Rc).all sR = true) :
    RF mm TT false Rc base.toFinset := by
  intro e he
  have h1 := List.all_eq_true.1 hok e he
  simp only [rok, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at h1
  rcases h1 with ⟨⟨⟨⟨hL, hz⟩, hTb⟩, hne0⟩, hnem⟩
  refine ⟨hL, hz, ?_⟩
  have hsub : ((jobs0R (onesZ e.1) (zers &&& e.1) e.1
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
  have hrf_sub : RF e.1 (TT &&& e.1) false (Rp.filter fun r => decide (r.1 &&& e.1 = r.1)) (bz e.1).toFinset :=
    rf_sub hRF (bz e.1).toFinset (bz_eq e.1)
  have hchk_e : (jobs0R (onesZ e.1) (zers &&& e.1) e.1
      (Rp.filter fun r => decide (r.1 &&& e.1 = r.1)) (bz e.1) e.2).all
      (sJ e.1 (TT &&& e.1) (onesZ e.1) (zers &&& e.1)
        (Rp.filter fun r => decide (r.1 &&& e.1 = r.1))) = true :=
    chk_of_liveR (m := e.1) (T := TT &&& e.1) (zers := zers &&& e.1) (L := e.2)
      (ones := onesZ e.1) (R := Rp.filter fun r => decide (r.1 &&& e.1 = r.1)) (b := bz e.1)
      hTb rfl hsub
  rw [← bz_eq e.1]
  exact imp_of_chkR (m := e.1) (T := TT &&& e.1) (zers := zers &&& e.1) (L := e.2)
    (ones := onesZ e.1) (R := Rp.filter fun r => decide (r.1 &&& e.1 = r.1)) (b := bz e.1)
    (fun p hp => by
      simp only [onesZ, List.mem_filter] at hp
      simp only [Nat.testBit_and, hT1_root p hp.1, hp.2, Bool.and_self])
    (fun q hq => by
      simp only [Nat.testBit_and, Bool.and_eq_true] at hq ⊢
      simp [hT0_root q hq.1])
    hne0 hnem hbm hnd h0e hme hrf_sub hchk_e

theorem rf_entry (Rp : List (ℕ × ℕ)) (z L d : ℕ)
    (hRF : RF mm TT false Rp base.toFinset)
    (hok : rok (z, L) = true)
    (hchk : (exN z (TT &&& z) (onesZ z) (zers &&& z) (Rp.filter fun r => decide (r.1 &&& z = r.1)) d
      ((jobs0R (onesZ z) (zers &&& z) z (Rp.filter fun r => decide (r.1 &&& z = r.1)) (bz z) L).filter
        fun j => !(skipJ z (TT &&& z) (onesZ z) (zers &&& z) (Rp.filter fun r => decide (r.1 &&& z = r.1)) j))).all
      (sJ z (TT &&& z) (onesZ z) (zers &&& z) (Rp.filter fun r => decide (r.1 &&& z = r.1))) = true) :
    RF mm TT false [(z, L)] base.toFinset := by
  refine rf_step Rp [(z, L)] hRF (by simp [hok]) ?_
  have h1 := exN_ok d _ hchk
  simpa [subJ, sR] using h1

theorem rf_entry_sel (Rp : List (ℕ × ℕ)) (keep : List ℕ) (z L d : ℕ)
    (hRF : RF mm TT false Rp base.toFinset)
    (hok : rok (z, L) = true)
    (hchk : (exN z (TT &&& z) (onesZ z) (zers &&& z)
      ((Rp.filter fun r => decide (r.1 ∈ keep)).filter fun r => decide (r.1 &&& z = r.1)) d
      ((jobs0R (onesZ z) (zers &&& z) z
        ((Rp.filter fun r => decide (r.1 ∈ keep)).filter fun r => decide (r.1 &&& z = r.1)) (bz z) L).filter
        fun j => !(skipJ z (TT &&& z) (onesZ z) (zers &&& z)
          ((Rp.filter fun r => decide (r.1 ∈ keep)).filter fun r => decide (r.1 &&& z = r.1)) j))).all
      (sJ z (TT &&& z) (onesZ z) (zers &&& z)
        ((Rp.filter fun r => decide (r.1 ∈ keep)).filter fun r => decide (r.1 &&& z = r.1))) = true) :
    RF mm TT false [(z, L)] base.toFinset := by
  refine rf_entry (Rp.filter fun r => decide (r.1 ∈ keep)) z L d ?_ hok hchk
  exact rf_filter (fun r => decide (r.1 ∈ keep)) hRF

theorem rf_entry_lit (Rp : List (ℕ × ℕ)) (keep : List ℕ) (z L d T_lit zers_lit : ℕ)
    (ones_lit : List ℕ) (R_lit : List (ℕ × ℕ)) (bz_lit : List ℕ)
    (hRF : RF mm TT false Rp base.toFinset)
    (hok : rok (z, L) = true)
    (hT : TT &&& z = T_lit) (hz : zers &&& z = zers_lit)
    (ho : onesZ z = ones_lit)
    (hR : ((Rp.filter fun r => decide (r.1 ∈ keep)).filter fun r => decide (r.1 &&& z = r.1)) = R_lit)
    (hbz : bz z = bz_lit)
    (hchk : (exN z T_lit ones_lit zers_lit R_lit d
      ((jobs0R ones_lit zers_lit z R_lit bz_lit L).filter
        fun j => !(skipJ z T_lit ones_lit zers_lit R_lit j))).all
      (sJ z T_lit ones_lit zers_lit R_lit) = true) :
    RF mm TT false [(z, L)] base.toFinset := by
  refine rf_entry_sel Rp keep z L d hRF hok ?_
  rw [hT, hz, ho, hR, hbz]
  exact hchk

theorem chk_rlit (d_r m_lit z_lit : ℕ) (o_lit : List ℕ) (R_lit : List (ℕ × ℕ)) (b_lit : List ℕ)
    (hm : mm = m_lit) (hz : zers = z_lit) (ho : ones = o_lit) (hR : RR = R_lit) (hb : base = b_lit)
    (h : (exN m_lit TT o_lit z_lit R_lit d_r
      ((jobs0R o_lit z_lit m_lit R_lit b_lit (12)).filter
        fun j => !(skipJ m_lit TT o_lit z_lit R_lit j))).all
      (sJ m_lit TT o_lit z_lit R_lit) = true) :
    J0.all (sJ mm TT ones zers RR) = true := by
  have h1 := exN_ok d_r _ h
  unfold J0 J0all
  rw [hm, hz, ho, hR, hb]
  exact h1

def TR_h_0_0_p0 : List ℕ := [850]
def tc_h_0_0_p1_0 : List ℕ := [415993708748800,253124636344328321,310639346614276162,1361394691072001,1197954223485760,1281805025292481,411646239937920,24036480,111136563204,299771773855318,321572659203,715449499653261,41358720,462040141243200,416253680273600,581597522873040961,86614528002,417045577733787,1038618431705920,117129845056640,5714,111119258637,299771773855317,254561256246169603,484564774442099520,105789132803,5197,111119258637,299582969755158,439290888204481,487260128581645120,583094975471923203,329731654287360003,439290894673280,164143616003,140167053317714,715449499654428,310564691657625600,310564691640320001,466296263174231360,898523434602561,61192609674560,1014933291013197,679229238829910080,299798701363201,321555353603,105702607062,715449499653276,716169419351360,1010325854857280,468392649712470080,487559626957312002,486661160960000002,1281805025292481,711130031281280,679229238825300800,100147507201,253063803699201037,411574248625280,898551486976001,61192606446400,1016013160453197,1010541828416640,117129845056640,74654973957714,677132870210867200,1198007180518720,83869859852481,89937204050,677132870210867200,299582727475201,581298039081680964,374138768848000,485463225835902080,465397840033484802,487260162340556803,310564691640320003,439506868557120,92152320003,411358265354588,412582117376000,308126208003,98953423061,762243842053197,466296263206205120,58393920,287990580800,383353651214038,465397811817486080,242918707201,56764365,253124636344328323,310639346614276162,1361370117120001,978380770685760,299719931118400,253063803733815361,310564691657634765,679903869239301197,334303192628121604,982341394944003,898595356672002,487260128560029762,978361712640001,310564691662268160,117129847985280,255344130258,111874473998427,253063803699206433,1338102228161920,140239054017920,470489055435776850,465397811829999360,215999293120,487559631387563085,583558205777075542,1010325848076483,898595356681874,487260128560029762,299555782656001,72008614081,253063842982913037,1062231581923200,465397811833456320,140167062767680,329731693571072845,1062231581923200,58381440,898667399893122,140167053316161,487260167826433101,716169412612162,898622249576028,898523365376001,487260128577335361,1272590146160322,677295735704474701,898701068740800,439650904688320,299555834576960,310564719796531202,79262426339200,255344130270,299483791374427,299699817177281,329731681180262402,463120016611200,677432354002227200,677432336133641920,61192609703680,334223938344858710,58685120,1360779481305920,898667409294720,111874473992321,329731654339282907,677595180372452164,1038724129999070,898667347968003,465397811808055363,973682278400002,72012973760,299483791365787,230683648001,111874473989276,679828240081205470,60832654575680,679828233280104670,105685299201,334223911213212800,117129838600321,583094981061633037,1277197591779200,679991084410061901,898667399884803,411358265352321,79262424995520,144034511070,74654973957005,235027355870,299555782657165,86614528002,329731693276877837,299575943680003,253063803733815361,674736999879987201,348898616990896960,487260143165952002,411358274787200,163636220121920,681325625344001947,307018649604,677132891341005901,1062231577060160,253063803738657600,679828224333107201,348898616990896960,253063803733815361,679828224333107201,348898616990896960,898595356672002,299642397184002,680726685917491201,60832653219520,255344129628,487559640490292754,23770240,310564691657638081,487260128577335361,162772324569920,140167053326755,329731687981365473,1038690428097920,898667399884800,599039630779200,583094941801690240,439722840548160,72043212800,144006630098,72029423245,258155028173940557,329810916704274893,898550552473600,329731654361428800,484564774444266880,898739339264001,299582744780801,215997728960,715449499654102,253063803740558720,411358272112320,959643975680000,299582727475201,215997728960,1014933291014101,310564691665750080,583094959723827201,299719926272003,41342080,89937203201,299714475008000,72015078720,581298039081682531,243974348801,72043218913,898550552475157,315056948588016960,484564774445889280,487559640386457602,465397840033484802,105789132803,60832645129884,60832645129948,98884200027,254561222656001037,411574243545920,898550552473601,22152000,72046748800,470489036243871317,439218896908481,485463225835902080,465397840033484802,487260162340556803,92152320003,242918708237,348982486794253645,484564774437798083,34619521,680726657778598081,959643975680001,314910003201,258155061759796246,484564774442099520,105789132803,72043218517,72012916557,143999907538,487559626957321953,710842063476482,306049536003,1361571390712000,1061871620580160,332506270834620480,1038724129997901,348898866706124803,17309761,681325625361318084,329731654356596822,1011549700097101,299699842549120,485762709627012480,171983052801,465397839929652045,89937203201,299714475008000,72015078720,439218896910051,348898616993047680,583094961073664001,92152320003,172052285790,487260143165961165,710842056708162,463120007172163,299714475008000,299699842549120,62056505230720,1015221256197197,678929755035272000,439650848985921,982321233932483,898739339269325,314927308801,321572660310,116481916933778,60832645129942,98884200027,299714475008000,313260045838259520,62056505230720,1014933291013197,8124480,581597542030336850,299699834474561,62056503633280,244043572237,74654973957325,383353651214427,599183582004800,60832683246400,679828206404515547,710842063476482,374138765316163,111326925837,79910342096000,75302895634197,310564706557748758,254561222656000001,1310025613316163,139807101183360,89937204062,172052276818,242866792033,244130101153,898550310196365,72758400,79262416914915,72008605760,378746208274915]
def tc_h_0_0_p1_1 : List ℕ := [253063803743254400,411358272112320,678929755039881280,348898616994416320,1062087599331200,332506270831342400,1010653183489101,348898853069312003,715449499652160,310564691661140800,977713800348480,72048059200,299483791369938,463120007172163,310564691664102720,89937203201,117561786377938,26892904028,1360707495160000,329731654361162560,79262426289280,440082792462428,299699834470400,329731654366046400,91044761604,60832645130590,98884200027,163204268038433,383353651214427,253063803741902400,163420248688320,74654973957714,26944821473,329731654366046400,678330806483865604,162772329649280,255344129101,299555834573965,253063803740542080,679828224333107201,348898616990896960,100199424003,299483791369938,416829603844163,466296263174281280,89937203201,716529369097938,117201836681280,679828224471553554,163420246500160,1039050375182428,25430080,679828206456434884,327335424001,762387824645261,38126400,1361355410875200,762747781124163,72008609922,463120007173787,1038618431705920,348898616992781440,411358272112320,310564691667081280,310564691640320001,299699843913600,299555809425600,1015581212680321,348898616994416320,348898616994416320,329731654287360003,898667409328000,411358265352321,582495974220605120,158605824002,299627808571520,105823744001,74654973957787,253063830644021473,61192611043200,255344130270,83869859854034,465397851057153627,89937203201,299555799965760,172190720001,679828224333108827,163420246267200,1010541821966755,163636220654400,679828221096961557,163420246500160,982321233934755,898667399884800,716313395204161,466296263171290240,762387829220160,299642400699200,89941517120,329731654366026450,348898616990935501,416829603853645,415965708293790,299483791368322,416829627926400,26761280,111136564237,162844311570197,310564719640782742,379394133456000,584891844584727680,898550310195201,374156711219201,374156711219201,299655774412801,489057203533516802,117201871271680,329731654339286674,677595180372452164,1038724129999070,584892094297804803,17309761,679991078906880004,1038285433036801,79281470361604,1337742262284484,466595746965595520,100060979202,9938,139807096846051,99991757645,360316436489878,310564691664393920,253063803699200001,466296263171556480,1011549700100161,61192609674560,111874473997517,111874473998427,98884200027,5197,111119258637,898739356575317,61192609674560,1014933291013197,74654973952000,1557,215973888000,411358265353485,1038618436822720,898451374080000,83869859852483,329731687981364754,348898616992798080,98884198402,329810916704274587,762387824645270,9942,585490831165781645,489655998897638102,599039608641622,360691019707200,24073920,329731682287821837,489655998897636480,332427008433440960,583094941833372800,98884198403,253063803699205793,581597522845173120,416253676987200,113098334094720,332427023119361037,583094968670822403,465397811825369281,41075843,327248896845,762747781125790,360316436488321,24073920,116481916932161,678929769636353630,299595152896001,233919795201,411358265358427,1038618436847680,58381440,116481916936322,215991207710,140167053317325,465397811790755547,680726657778598082,74654973952001,1337742262278422,581597522847835520,74654980487360,91200512850,14102,348898650541876237,898523425371520,465397811812897600,111223091201,1361355411673920,681325625370736320,310564691657629761,244130099202,299483791374427,678929774066585601,348898616986320963,583094968670822402,51929281,79282582500160,299733519248278,83890020864003,329731654342812800,898523425404800,678229999632641,354888292783822720,158605824002,253063803733819520,959643983792000,72012998720,374138765317787,583993393177430080,310564691664393920,299555782656001,140383031513920,361540288525525,100147507202,710842056714273,583993407775232000,117345818944640,79910338565782,416613629957005,72008601600,466296291355649554,8099520,0,61192601604160,440082792453197,25405120,466296296893441037,299483799459520,1,0,466296290248089600,599183615305600,0,71991296000,79910338566110,1015581212681357,679828225440665600,348898616986320963,98884198402,287965190107,1310097604614422,1337742271681920,332427008485553280,485762737586380801,253063803699200002,489655998900315520,581597550890803204,253063803733815362,100147507201,485762709585921633,439290894939520,677432350679552001,470489064521216001,61192605913920,111874473997590,111874473998427,98884200027,677432354002227200,314910003201,484564808027957462,61192605913920,1014933291013270,8124480,581597561966388237,677432336125546561,470489063188684801,61192605913920,244043572310,581597556428595200,1061295690478400,682837442572481,23770240,462328107225920,677432336132023680,299555808040320,487260128581645120,583094975471923203,348898616934400003,581597522899752320,348898616986320963,98884198402,439506862086107,598967582728323,253124636344328321,462760050693010,416613629957778,99178393600,86701057110,676234418836788818,162556353136320,1010325848078755,463120013632640,677432350679552000,677432336132019520,113098332497280,332427023119361037,244233932801,898550310196754,79262489633600,681325664429456348,465397811825370838,598967623795843,360316436488321,487260128568158400,299555782656001,310564691657629761,310564719848448001,60832654563200,255344130270,111874473998037,253063830644021473,79262426339200,255344130270,598967582734034,215991206082,416829603845325,79262423373120,299655930165470,117201871271680,72043222674,72008605760,90079962957,172190725790,310564719796541147,677595108381156164,1010653183490261,466296506066227203,299555799961601,488158579938419520,310564719796531202,79262426339200,255344130270,299483791374037,215991206081,716313395205325]
def tc_h_0_0_p1_2 : List ℕ := [79262423360640,111326927070,162844315865920,162844311570197,310564718827419158,379394133456000,74654973952000,1310025613318422,139807106241920,254561240601908818,484564774442403200,489057031332238720,584891844584461440,58685120,1360779481305920,898523426702720,679229238826632000,466296290040422402,1277197582348481,679991089844020301,898694316574080,898523417292800,898471539950400,484564774437798081,92446515202,329731674742580385,583993393169318081,177728512001,6113,79262416909330,378746208274590,253063803741923200,253063803699200002,959643983792000,416253673480322,100147507201,74654973958113,440082792453787,21619520,140383031513920,72008615125,487260128577336222,158605824002,316554367502139520,439866818564161,310564691664393920,60832654575680,679828221096962270,462904040048320,21619520,361540288516161,177728512001,679828224333108827,163420246267200,679828221096962273,462904037860160,739350634006400,41075840,75230904325785,439866818565005,24073920,299483791364161,1,0,0,0,72043225280,6428,0,100164814357,89937204050,679828233280104030,163420248397120,679828221010434273,462904039744640,23782720,17309760,468991617287069761,1,0,334223938258329600,2,0,468392676631860828,6514560,468991650981069837,21619520,0,71991296000,140383027205724,9886,0,488158579934118083,105737216001,488158606861619200,0,0,91044761604,10270,0,299555782656002,360316440827200,112090457306880,466296302431233628,254561222681409280,583993393173619520,310564719796531202,112090457315200,329731961306011870,1061910767748480,215991206080,716313395205325,466296263171290240,163420246500160]
def TR_h_0_0_p1 : List ℕ := [tc_h_0_0_p1_0,tc_h_0_0_p1_1,tc_h_0_0_p1_2].flatten
def TR_h_0_0_p2 : List ℕ := [18188198083]
def tc_h_0_0_p3_0 : List ℕ := [253063803733823680,310564691657634765,679991626629125197,79281470361604,348898616986329284,581597561966387204,171983052803,172052276045,898701180416000,485762709661944000,253063803741889920,111136563202,117561786373787,485762724209152000,72016680320,489655998925531235,0,0,0,18101657600,0,0,983905042432000,158986547203,61192601613334,236290663565,51922514,1015221259707200,116481925006720,898701180417618,113098332497280,1010325848077517,1038618433856640,117129845056640,74654973957714,677432354002227200,1198007182120320,83869859852483,18101657600,216029340800,234075546659,61480566793170,164299367565,0,598967582720000,1010325852448640,0,0,34619522,0,465397811773440000,466595746990809284,230752870402,348898656079668050,56800640,0,215973888000,0,1198151191244800,973754269708483,712065912272000,710842060256640,44054400,0,898739339264000,242936012803,183127860050,351593991217664854,183266304002,0,0,0,216030742720,959931940873187,1010325854528640,0,0,0,898694240870400,465397811812935040,12481,255119156237,310564719640782742,466595746990809284,673622563207360,253063803740558720,253063803699200002,581597522879784320,484564774480529600,489655998932247680,230597120002,242866791954,244043572769,581597540767027200,216032269440,761811894285645,23770240,216032535680,162844311569805,374138765318102,487260128586741120,583094975471923203,465397811773440003,1038258470928643,677432336113083200,98884198402,348982486794254427,299555782656003,659814851072002,374156711219201,326958286720,484564774425061261,1281805025292483,1038258475492160,253063803740542080,253063803740558720,411358272112320,4313920,0,299555782656000,4351360,0,581597540767027200,1014933291012161,236134912003,898550552473600,62056505230720,898695348429837,485762709627012480,158605824002,242866791245,244043572769,74654973957325,982321233934427,299719931118400,299483850007680,86614528002,329731693276877837,299575943680003,86614528002,329731682287821837,164143616003,487559640490292045,310564691664090240,140167062767680,583394444622746651,164143616003,72008609920,379826077697627,255257600003,215991203474,111874473998750,314757479636788387,1010613817828160,215997708160,244156850270,144040974994,299570703599245,374166817689601,326958286720,244048152982,72048060365,680726675707192397,1,0,72008601600,334223950303029462,1310025617954560,1010613817624320,62056503920320,112738369550101,314757464771282517,163780198400004,79262416914910,112738369550753,466595765996989261,468991617321690838,299627830715203,898523382681600,39345084480,583094941829842531,466595765144371204,673622560257920,469890068702525120,1010359542067203,316629040387379201,253063803733815361,674813076733961165,79281470361604,216032535680,75302895634198,310564706557749142,470489036226560003,139807096844481,484564792366388062,711130021900483,469890068702504320,581597522873040961,485762724209152002,172052275202,242866791245,349011139330061645,716097421320323,659800227849947,487559795600384845,216014963840,681325625344017691,329731654366038080,469890068705200000,79281734525760,216032287638,299719926286049,299771756544003,1010365218304003,484644055890841604,253063803733815361,310564691657634765,468392649738961997,679828206421824845,676234400932263682,716097424827202,898622249574401,111326924801,0,299483791360000,334223950233804801,216000586880,215991211794,310564706557748754,244130099202,462256111621325,898550310196237,348898853069312003,898523434598403,334223911235086080,484564774496183680,484564774420480004,1010613813260483,215991210243,659800227850262,253063803740558720,411358272112320,21619520,215997728960,310564706557749142,216032535680,1015221256201878,310564691664152640,348898616994416320,253063803733815361,233919795201,117201829897884,60832645129948,98884200027,898550552473600,315056948588041920,62056503633280,1015581212681357,6527040,0,299555782656000,80342295729280,466296282460571858,898523434602561,62056505255680,244130100237,74654973957325,83869859854037,465397811825370445,253063803733823683,716097424827202,487559795600384001,299699806323840,74654995571520,6433,315056948579942400,978793669825920,411358274753920,334223950303027201,9409920,61912514578194,334223950303028380,334223950303027202,315056948588041920,62056505255680,13517,583094941829842531,466595765144371204,1272590142977920,62056497152000,898695348429837,412582123857280,177590067203,715737464841165,1010325851579200,599039596168000,468093165951112000,487559640490291202,465397826396672002,487260155695206403,583094961938944003,1273598017548481,327335424000,299699765249101,327335424003,143999902861,973106348037005,679828206426657600,487260167618764802,680726657785050240,466296302275481601,679828226548224003,348898616995772480,79281734525760,216033910755,299503952397645,86614528002,329731693276877837,92152320003,598967582729938,1015581212676161,465397811834800000,158605824002,485463225811870605,1015221262922880,310564691662472000,112090457327680,676234440261120000,307018649604,329731693415322701,468991617328158080,299555782656001,255309516803,374138765318107,144004211520,329731693276877645,171031244803,60832645129947,26892904670,1360491521272000,329731654361162560,79262426289280,1011405717518038,898523434598400,329731654366046400,599058627481604,310564691661140800,171048550403,162556346378590,98884200027]
def tc_h_0_0_p3_1 : List ℕ := [162772320262433,83869859854037,170875495565,679828234543412045,310564691664090240,140167062767680,327335424000,79262416913741,677132891341007058,1062231577060160,299555787502400,360316436488321,163420246233920,383353651213581,715449506183360,599039608627200,487260128566560960,255257600003,360316436489874,485463225811869761,1015221259777920,310564691662472000,253063803699200001,299555806729920,679828224333107201,163420246292160,1010541821966755,163636222322560,679828224575387157,163420246500160,1011189743630038,23820160,470489036243869761,255309516803,374138765318107,253063803733815361,977713795373120,487260128583833280,158605824002,487260143165952000,680726657813200961,599145259315203,60832645128322,679828224575387870,465397811834820800,679828233539686403,75662858560640,679828225440667870,469890068702238080,243126374403,287982506240,1361715363854750,299555804541760,86614528002,711561969677517,253063803743254400,253063803699200002,898523444041600,599111609387200,416613629956162,310564691667081280,465397811831833920,487260148703744003,680726657785050240,89937203201,679828224333107200,681325625395920964,599039591325761,466296263206205120,466296283308544003,236134912003,679828225440665600,599183608537283,466296263171290240,710842061550400,38126400,599111599931522,487260128566560960,680726675707187201,60832653219520,679828224575387870,465397811834820800,487260148703744003,411358274787200,21619520,299555799965761,487260128583866560,163420246233920,681325664627713051,249667891203,583094981113549965,163420246292160,681325664627713101,236134912003,898667399897280,170875494403,140167053317714,183266305101,72029423245,314757464740980557,329810916704274910,348982486794253596,243974348803,86614528002,329731693571073037,599203717632003,310564691661140800,977713797706880,39457600,144034517122,117129838597005,253063837393205473,1062231579252480,117129845056640,98884200028,299699782557760,487260128581645120,162772324569920,140167053326755,329731687981365473,1038690428097920,898667399884800,164143616003,140167053317714,677432369767629901,41146563,470651919683379202,28156211201,255119156237,710842056718750,679828206448526720,585490839001702403,80342293066880,677432355109786637,468991617328158080,679945408217100481,465509686247438108,253124636344328323,485463225811879698,679944688304133197,485842000072499204,982341394944003,60847268352002,310564691657629762,977713795348160,677432336097395840,253063803699200001,679828206448526720,299582675558403,61840523268162,111874473997581,79262416901270,242936015062,1061871616014046,599039597786240,255459674047398081,959931944400000,22152000,253063803721148160,216000603520,681325664471962637,680726684706099203,79262423373120,242936015062,5726,487260143170266765,299699789324182,75680802317120,677132871318443277,466759527146688022,1010541821964483,253063803699205717,299699789321920,74654978265920,679828225440667870,466296263208900800,680726684861849603,74654973952001,314910005462,242936015062,485463253795022427,72008601600,660880097296640,465397811834766720,466595786084147204,1277845508937920,216029357440,112738369549645,75734843408640,1061295685642595,465397811834800000,288026510720,974330200073174,468991617326082240,468991617321676800,314927308804,1010325848078742,470489036264748800,255759157890674883,1198165762560002,1010613822657920,677432336094508800,98884198403,959284019209174,236134912003,235286939166,898550310196766,79262490698560,466595786232004182,468991617321690838,299627832383363,677432336073625600,680726657819734422,74654973954273,1338102218766742,112162448577920,470489054172468818,487260128581973760,243126374403,72049679387,599211561383757,158609339200,329731654366027870,898667417191501,677432336132023680,116481925006720,13517,255119156237,310564719640782742,466595746990809284,673622563207360,469890068702504320,255119155201,60832645130262,715737464841942,1039194357760000,316259840003,677432369663796822,116481926337920,14098,244043572045,484564802420942742,216033937600,310564718827419158,242866790403,959284019210262,1010325854528640,468093165954123840,310564691657639245,487260128581704397,41379522,74669600699200,243167755547,253063803708595538,583094941839246720,466595786014924804,116481923658880,235286939171,465537978826766034,144034517123,334223911161276045,470489050849792001,255049932803,299627791263707,254561237365760001,259652447165616960,162556350740160,681325664420045645,242866790403,329731956875777554,162595498407680,216032288355,170875508434,416613633467200,680726657819732160,898629050675203,253063818322432002,79262426339200,255344130270,112954343438034,465397839946966748,1277197582348482,679991089844020301,898694316574080,1011405775947840,1197935165452481,1061910698580160,1198178040334080,1014952349053760,659814851072002,374156711219201,982348299878403,334303192628121604,487559784490188802,183058636802,1361355410875200,681325625405310080,253063803733823682,100147507201,310564691657629760,60832654513280,463263989774741,973106348036163,465397811831833920,466296302483148801,242866790403,329731654321979520,898667409278080,466296263169672000,72032675520,72043222674,310564691640326433,465397811834750080,255049932804,310564719640782354,72008601600,974186217488640,1061007729912000,158692352004,675206365197534,679828206431204480,58381440,0,253063803699200000,676234400929068800,470489036302247040,599131985920003,898682057728004,58423040,0,215973888000,0,74654973952000,1011549700113692,959643975696643,465397826396672002,158865408002,1011549700114898,254561222678214400,959284019208323,257556060610717440,465397850849484802,3,0,0,83869859840000,144034522460,163295643154,14107,348898643827303437]
def tc_h_0_0_p3_2 : List ℕ := [898667406349440,465397811812897600,111119257601,1361355411673920,681325625405322560,310564691657638081,244130099202,299483791374037,677132871318425601,348898616986329283,466296290040422402,51929281,79282582500160,898694455004188,83890020864003,329731654309037760,898523389196160,678229999632641,354888292783822720,158605824002,253063803733819520,375146649970560,72030304320,374138765317787,468991617310898240,310564691664393920,299555782656001,112738373849920,361540288517211,100147507202,710842056713889,468991631892992000,111874478564160,484564774455099520,79262425020480,72008607314,1011405717509717,360316441122560,24073920,74654973956161,466296296841524754,465397811831821440,469890068665459520,98936115201,112738373849920,484564801365301147,310564710953369603,244130099202,1061871620580160,682837442572483,466296263171290240,677432336125542403,321676492803,314927311062,1197935165458258,1010613813260483,1061295685648643,253063803741889920,172052275202,898701180416000,60832651921600,216025818902,360316436490262,489057031314953920,253063803699200001,581597522879784320,116481923658880,466595746990811235,973106354567360,1038618433856640,117129845056640,374138765317714,74654973952000,139807096846742,898757285172818,470489063188684803,485762709624845120,99143782403,898695348428800,74654980433280,216025819542,673622556678102,583094941836605120,60016320,329731654345741440,348898616994395520,98884198402,253063803733825627,233919795201,679309869074204,716169419380480,60832645120000,1338174210062742,711130031281280,360316436488323,24073920,1061295689147200,676234400968201920,116481923409280,334223938344859218,26892902403,162556349883200,253063803716511317,583394425630602560,117561795761280,235286939858,242918708754,465397839929652754,310564691640320001,583094941839246720,466595786084147204,74654980682880,163295643171,112954343438107,677132870210867200,1198007180518720,583394425630602560,74654980682880,17309760,234179379204,1198190215375075,315655916131587200,162309222403,163420241930578,14034,0,60832645120000,162556346377180,1011549700114194,1198079187552000,216029340800,14044,0,51916800,0,315056966456627200,898694535065604,599198266368004,710842060219200,676234400929068800,243160985604,959643975685340,230597120002,660880097289884,1010325857457280,0,0,0,353390893965824000,465397811808063683,1015581217314560,111874473984000,677132872425985557,348898616986329283,98884198402,677432354002227200,321676492803,898550327503061,161928499201,112090447886107,14037,327110452365,216025818838,411358265353485,982321240397120,898694240870403,898595356672002,60847268352002,299555817271361,61192605198400,661384036365581,113098326024321,5010,60832645125276,1061007720462051,254561222681405120,72025911361,235027354642,676234419079067163,162556349883200,1010325848078038,676234400949261440,411358270190400,21619520,384937459716161,253063830886297603,61840532657280,255344130258,83869859854427,314757498413365473,60832654513280,255344130258,710842056717645,412582178702720,24073920,80342286350435,113098326029517,487260167618765837,1062231581873280,465397811833456320,26761280,583094980923188045,583394464714547204,117561793098880,17309760,681325640226816004,288026510720,0,898451374080000,677432336094537920,254561261732044803,1010325852910400,1197935171904640,677432336100324480,465397811825369283,466595761821696004,898613458329604,230977843203,215973889554,1361715363858194,1198151194822400,0,0,465397811825369282,183058636803,302674945571,111361536860,898687889715200,254561222711523520,898622249574403,230977843203,162844311562578,465397831934464850,334223938050662403,253063803699200003,583094941839246720,466595786014924804,1314417089098880,116481916928000,898701180417618,60832651601280,1038258470926102,898667389043840,113098332518080,1010325848077596,439650851136640,329731956875776003,162595498407680,216033910755,170875508434,253063803733823682,99178393602,299483791365787,72043216961,113098326021197,253063842982913037,1062231581923200,465397811833456320,140167062767680,329731693571072845,1062231581923200,58381440,898667399893122,465397811830203200,329731687981363201,716097430755200,487559784490188801,299699806323840,299699782553600,375164593677120,712065970062720,117129879971520,677132871318443277,583558205777088022,1038618427404483,898523365382107,89937203201,117129838601891,329731693571073037,1062231581923200,60016320,898667399888961,465397811830203200,329731681180262402,463120016611200,677432354002227200,677432336133641920,116481925031680,299555782657037,315056948579942400,761811894284483,257556060638822400,255119155202,162844311570194,332427028951348758,898682126950404,468991617326523200,314858086403,314927311062,312062110631744726,257556080730624003,143982592002,61912514578902,216025815395,242866791954,1360779477004480,599183615006080,1197935171904640,163780202776320,69237142,216029340800,660160184333539,38995840,0,465397811773440000,3,598967582720000,317153335106541440,61326720,234179379204,61192601618915,315655916128065938,171048550403,162556346378590,14034,0,38147200,255119155202,1309809639438750,711130026264320,959643980064640,230752870404,112738369549539,170875495565,61912514576640,599222701877475,465397811834766720,1010325857507200,315056948579942400,216035214720,111874473994582,660880097296640,257556060638822400,1061295695096000,255119155202,314858087954,599131985922262,898739339264004,599138527436803,2]
def tc_h_0_0_p3_3 : List ℕ := [0,242866790400,13330,0,682837442572483,257556060638822400,255119155202,162844311570194,332427028951348758,898682126950404,468991617326523200,287965184003,84949729294051,158865408845,314858088658,898667382588370,58423040,0,677432350766080000,1010325852910400,465397811808051200,898687768576004,39145267203,287965184003,898706493236252,465397811817461120,306170675204,288017115542,898739391193280,3,898451374080000,679828206425347200,41075840,0,599183556608000,465397811828872000,310564691640320003,470489036300158720,3,1197935165440000,898667403420800,158605824002,170875495260,470489050936322258,215973888002,660880097294034,468991617328212160,314927308804,959284019210582,959931940880643,660880103744640,465397811825356800,302848000004,144034519395,162844311570211,1197935165445340,1010613813260483,679828206425347200,355487260344320002,62416453644483,0,0,143982592000,111874473997334,14034,14034,0,0,683485364236480,144040973440,982321233933325,470489036295782400,299576203264003,599198266368001,468392649742472000,158865408002,242866792658,353390893965824000,0,0,898451374080000,111874473992323,183127860050,660880097292480,465397811834766720,257556060638822400,255119155202,162844311570194,332427028951348758,898682126950404,468991617326523200,466595786084147204,86614528002,348898616986330134,348898644034969603,660880103744640,1197935165440000,163780201977600,69237142,0,215973888000,1061295685641187,61192610993280,242866791565,61912514578194,144034519395,111874473998742,14034,75734843408640,69237142,0,143982592000,1061295685645534,0,0,0,711705952265170,1361355413824640,898667404793600,465397811817461120,56559360,1061295689945920,677432336133641920,116481923409280,17677,898757285172818,310564718602444803,581597522882446720,158605824002,9942,116481916942435,117705768974098,244043572045,959284019210262,1010325854528640,144041035840,112522395661325,163295643171,172156110427,677432350679552000,321659187203,898622318799058,230597120002,242866791954,244130100769,677432354002227200,898706493235204,236134912003,111874473994582,329731654339282907,677595180372452164,1038724129999070,898667347968003,83890020864003,599039625936961,354888292783822720,977713795893120,112738369548481,412222160905938,58443840,329731654309037760,329731654363096960,599039625936961,354888292783822720,171083161602,9165,314757491819930445,316554367502139521,416613629956162,310564691664152640,469890068667913920,89937203201,468991635215667200,299555804333760,144003483520,659800227849947,144017203200,468991617321686177,100147507201,253063843034829837,111874483427200,679828234543413470,89937203201,258155028169629760,711705952268481,74654980720320,679828224575387870,75662861551680,679828225440667870,468991872388915203,170875494402,144017203200,299583852341153,466296263171556480,79262426351680,75662852110038,412222160909325,24073920,1010325848068161,973106354496640,111874480448640,679828240081205470,60832654575680,679828233280104670,105685299201,334223911216407680,468991617325990720,310564719796531202,140167062755200,329731961306011870,1061910769370880,216025817280,710842056717645,583094941801690240,163420246500160]
def TR_h_0_0_p3 : List ℕ := [tc_h_0_0_p3_0,tc_h_0_0_p3_1,tc_h_0_0_p3_2,tc_h_0_0_p3_3].flatten
def tc_h_0_0_p4_0 : List ℕ := [299498708791361,599039632663680,299555817267200,677432336063088320,1061871616012481,898523406451840,465397811834800000,361540293449920,6730880,676234439966927075,678330806483865604,1010613817828160,215997708160,244156850270,144040974994,86912239245,599211557074578,299555806704960,416253697525120,299699790644800,74654995571520,6433,466595747008102400,677432375201587203,679229238826099520,162844311556161,679229256750389462,1310025622721920,1010613822657920,62056503920320,1015149264901197,411574245746560,681325625344000003,676396957237260484,329810916704272644,1198046353920004,1198223157335360,679828245757440000,19053465604,681325625361309761,299667057664001,244130099201,378746208274194,678929755039881280,468991617329776320,468991617331132480,79301566743360,216032287638,599203717646046,299555782656001,163675551436803,215997728960,162844311570587,310564706557748758,171983052801,1011405717518107,299726666249920,375596541453120,1014933315044480,599067574476801,898739339264001,1038285433036801,74674031731520,470489036236017953,898772946739203,258155055114444801,485762709624845120,299582935142403,1010359455539203,79281470361604,313260045831782400,92152320003,973466304521430,898772946739203,258155061759795201,74654978265920,243160985600,310564706557749142,216032535680,1015221256201878,898523389208640,485762709628609920,172052275201,60832645129942,383353651214034,715737508886400,715737506190720,60832683246400,216025814674,92152334049,466595746956198084,581597561966387204,1014933295321920,412582117376000,299589390131203,466595746956198084,673622560257920,469890068702504320,581597522873040961,484564774420480004,1310097604620483,139807101183360,233919796062,898550552473600,62056505230720,898695348429837,485762709627012480,299582935142403,177590067203,172052276045,60832645129942,383353651214034,715737471562880,253063803740558720,469890068702221440,898550414028801,487260300681523202,253063962305024002,117201873942400,51926674,216052574400,288043801938,678330787504203661,761523929104641,681325625344016644,329731654366038080,299555799961600,680726657788049600,583094941829840961,91044761604,659800227850590,1010325854832320,1061871622527040,677511598479743040,1010640775373901,348898860060774403,51920963,681325625395920964,329731654356596434,1197935165441101,348898616989852800,331229073283413760,898542557286401,898523441063040,484564774444250240,299727765708801,41342080,89937203201,72043218578,287965185557,383353651213525,331229073283384640,1337670270988481,439218896908481,485463225835902080,172034969602,242866792033,711561969670113,487559612372206400,487260147682713602,310564691664090240,254561222656000001,411358265356481,254561222656000001,348898616989852800,314757498413363203,898541397811202,484564774444250240,244130099202,79838347269325,383353651214037,1014933315044480,599067574476801,71991296002,898551365843233,898550310195201,581298039081680964,310564691657639634,484564774437790797,485463225829175362,489057031332234562,710842060219202,1039050375180483,72008606925,144034514524,172156119390,487260143165962578,710842056708162,463120007172163,0,140239048921920,89937204754,299582675559964,74654983345280,898562441423068,898523441063040,62056503616640,715449499653197,348898616993085120,310564802759577601,898667371750720,982321290683200,215991210240,162844311570588,18198,348898616986322531,466595765992345604,99991756801,72043229440,470489036243871318,439290888204481,485762709627262080,487260143165952002,23770240,72046748800,470489036243871317,439218896908481,584891844584727680,89937203201,249667892237,484564774437799245,71991296002,5197,466296263164838930,412582117380161,105581465603,440082792462098,112090447876163,581298039081682531,583394443774771204,171983052801,172156110421,242866792033,711561969670113,716169416123200,117129842107200,74654973957714,310564706350080000,72015078720,348898616986322531,254561222656000001,411574239236163,898550552473601,484564774445860160,172034969602,242866792033,244130101153,74654973957325,383353651214037,24036480,466595746956198084,898523434602561,77301120,216032535680,299771808474838,177590067203,715737464841165,117129842107200,374138765317714,412582117376000,258155061759795203,1014933295321920,170944716803,412438134798102,1038618431705920,484564774442632000,172052275202,465397839929652045,484564774420480001,411574239236163,215991210241,310564706557749141,243974348801,6113,581597522873042531,299699834474561,62056503633280,1015221256201357,310564691664152640,348898616994416320,715449499652163,484564774437785600,484564774420480001,411574239236163,215991210241,310564706557749141,243974348801,72043218913,215991211797,162844311570581,374138765318108,485463225835902080,489057031332263680,584891844584461440,171048550401,172156110428,465397839929652045,470489036226560001,1338102218764481,112162448577920,89937204062,1015581212681938,6527040,310564691640320000,111874482087680,112594386949197,676234400908191314,163276263641920,466296302275483858,898523434602561,62056505255680,5197,466296263164839698,898523434602561,62056505226560,715449499653197,489057031332234560,584891844584461440,348898616993085120,466296281093427201,348898637095424003,1010325848076483,484564774437798083,34619521,680726657778598081,1014933291008001,314910003201,258155061759797462,484564774476710720,243974348801,411574239238113,310639346614276163,1014933291012161,715449499652161,716529369096321,487559784490189645,216014963840,898778709504000,1198223157335360,307023229760,676234400960117138,69239042,327300815075,299699765249101,111361536003,72043219233,678229999634197,676234400934934400,465397839773900801,679828240185036803]
def tc_h_0_0_p4_1 : List ℕ := [329731688085196803,583534664618470422,1039050375180483,72008606925,72043229440,288025181795,4581261,234162073604,163191809165,978721669125005,898772946739203,249581363201,243160985600,72043231382,416253673481878,253063803740542080,411358272112320,21619520,72046748800,470489036243871317,105581465603,383353651214098,1038618432030400,56763200,1038258470924484,898695348428803,485762709627012480,171983052802,465397839929652045,470489036226560001,258155061759795203,1014933295321920,170944716803,412438134798102,333924427388019520,348898616994416320,416253673480321,62056497152000,17945908237,581597522879572160,74654977537920,466595746990810898,244043571202,215991199329,287965185942,383353651213526,312062110636348800,1310097604620483,711130021892163,485762709627278720,172052275201,242866791245,581597556428596769,100060979202,60832645129942,98884200027,5197,0,299555782656000,4351360,0,581597522838438080,4161,233919796050,112090447877325,959284019209365,249581363203,243160985600,310564706557749142,216032535680,715737464841878,253063803740542080,469890068702221440,244043571201,80270295045325,982321233934427,1197935224087680,898772946739203,314927308801,243160985600,72043231382,416253673481878,253063803740542080,411358272112320,21619520,72046748800,470489036243871317,105581465603,383353651214098,1038618432030400,485762709625377600,171983052801,465397839929652045,470489036226560001,898772946739203,258155055114444801,485762709624845120,99143782403,299727765708800,1198007180518720,484564808010649603,484564774442099520,92152320003,249667893467,762387824645325,659800227849942,299655930164045,299699806323840,26761280,310564691640320000,139807103313280,139807096845517,677432336073631314,162844315865920,253063830592102400,466595746962916480,659800234587520,72049960320,72043231382,310564706557749142,470489036226560003,898772946739203,258155055114444801,485762709624845120,171983052801,242866791245,1015221256197729,678929755035272000,439650848985921,982321233932483,898739339269325,314927308801,321572661462,898695348428800,329731654361428800,484564774480475520,898667347968003,581597522873040964,216032535680,715737464841878,253063803737326400,411358272112320,412582117376000,258155061759795203,1014933295321920,170944716803,412438134798102,310564691661939520,348898616992793920,416253673480321,62056497152000,13517,581597522873042531,74654977537920,466595746990810898,244043571202,215991199329,898695348430742,313260045838263680,485762709627012480,485762724209152002,465397826396672002,348898644086886403,253063803741889920,253063803740558720,411358272112320,4313920,0,299555782656000,4351360,0,581597540767027200,1014933291012161,236134912003,898550552473600,62056505230720,898695348429837,485762709627012480,158605824002,242866791245,244043572769,74654973957325,982321233934427,484564774444516480,253063803740558720,411358272112320,1014933291008000,314910003201,258155061759797462,484564774476710720,243974348801,1953,74654973952000,310564725247796758,465397845380915203,162844311556161,39145268237,60832651584640,112162439173778,158605825622,581597561966388822,299699834474561,62056503633280,13517,581597522873042531,299699834474561,62056503633280,416253673481357,253063803740542080,469890068702221440,348898616993064320,583094959723827201,92152320003,144034514905,487260143165961165,762387824644162,898622249576028,310564781577523201,26761280,287965184000,310564730785588758,111136563203,299582675560668,74654983361920,39249103062,487559612409767040,162844318033280,462328102921165,162844320986880,162844311570197,310564706557748758,470489036226560003,1338102218764481,112162448577920,89937204062,299483791365778,72043229441,898550552475158,77301120,74654977537920,466595746990810898,215997728960,659800227850262,253063803740558720,348898616992781440,171983052801,60832645129942,1011405717518034,99991756801,117129838601883,60832645129948,412438134798034,1014933291008000,314910003201,258155061759797462,484564774476710720,485762737586380801,465397840033484802,487260162340556803,466296283308544003,12481,288017119715,676234400964683661,462544076816643,1198118224076804,1198223157335360,327335424000,299699765249101,327335424003,299727765709901,41342080,898562701004801,299726710067201,105581465603,715449499653197,489057031332234560,584891844584461440,177641984001,162556346378590,98884200027,162772320262433,83869859854037,72008605760,79262416914915,762387824645778,117129842107200,463120007173714,1038618436822720,163420246766400,83869859854753,681325644406876621,348898616986330838,14922273603]
def TR_h_0_0_p4 : List ℕ := [tc_h_0_0_p4_0,tc_h_0_0_p4_1].flatten
def TR_h_0_0_p5 : List ℕ := [113098326020160,598967582729938,412582117384321,679828206445885120,170875494403,1014933291013005,485463225835952000,100060979201,374138765318105,60832645120000,299555799967387,310564719692697601,1197935174883200,163780207805760,79262416914901,112090447886747,255344130270,112738369550037,26944821473,681325664627712004,329731654366025600,488158579986022400,111361536001,412582117386590,465397811832125120,90179481604,163204268037781,112738369550427,112738369550753,679828225440666701,468991617328158080,99091865603,72008605760,1062087589902051,310564691665725120,243974348801,415965708293790,1198151208550400,466595746965628800,463120011481920,1011549700100161,329731654364661120,183266304001,659800227849942,60832645120000,72043231710,485762737655605475,463120016611200,738774679564481,216008507522,112954343438034,1011405717518034,468093165919512640,172138803202,9165,299583938868045,255309516803,599111599933467,253063837531648001,1197935174883200,163780207793280,79262416914898,585490826732032000,100285952001,487260156664321618,321659187203,1010325848077531,163420248384640,1010325848078755,163420248447040,287965185554,680726697131522270,19053465604,100199424004,463120007173723,583094941839267520,90179481604,716097421322590,60832645120000,117705768966115,100147508825,739134636046098,465397811829691520,469890068702221440,469890068705200000,79262421476160,242936015070,1011405717518049,1198007225958400,681325625405360000,91044761604,416829603854098,41342080,898562701004801,100199424001,287982507797,439218896910750,484564774442099520,172034969602,117561786377953,1039050375182034,468392649712470080,183266304002,9165,299811040256845,599150935552003,585490812126113922,100147507201,74654973958433,1010325848078037,117129843438400,463120007173714,21619520,1361355411673920,463263989772481,72008605761,1015581212681950,348898616992793920,348898616992793920,329731654287360003,898667409328000,711561969668163,466296263171290240,1010325852910400,484564774444566400,898523365376002,100199424001,411574239238433,484564774442099520,171983052801,117561786377953,26892904028,681325664627712004,329731654366038080,470489036295782400,105581465603,462256111622433,312960562046899520,100043673602,162556346377938,140599001102034,140599001102750,679828225440666701,584891844586100480,105789132803,288017117440,1361715363846430,484564774476976960,183266304001,9165,898778622976845,599150935552001,485762709620539522,100147507201,74654973958433,1010325848078427,117129843438400,463120007173714,21619520,1361355411673920,463263989764163,72008605761,1015581212681891,348898616994416320,348898616994416320,329731654287360003,898667409328000,738774679564483,583094941801690240,177641984001,598967582729165,144017211522,440226775045731,310564691664393920,112090457327680,39283712845,681325664420044804,676234419944345604,60832645120000,1315640934406115,415965712660160,487260128566818880,465397811833456320,465397811834812480,1062231581923200,348898616992781440,163420248688320,374138765317714,299555799961600,412582117380161,487260128584112000,163420246233920,162772320272640,79262416914915,679828245618997461,679828233332019203,466296263208900800,680726677922304003,1197935171917120,1361715373283200,1197935170020160,681325625402452160,484564789130240004,484564774444566400,71991296002,462256111622433,470489036302259520,105581465603,715449499653269,489057031332234560,584891844584461440,177641984001,162556346378590,98884200027,162772320262433,14037,242866791501,716313395205022,466296263171290240,488158579986022400,327335424001,99991757851,10590,105823744845,675062382601955,487260128566560960,583094970037964801,487260155435622403,680726657785050240,583094981009715201,329731654287360003,258155028211017600,170875494403,140167053317714,255309519070,1061871616016640,465397811828942720,172190720001,112090447877714,679828225440666701,348898616995780800,898667347968003,465397811825369283,172190720001,112090447877714,599150849025101,659814851080322,299555799965762,679828278400116557,329810916773497310,1110]
def tc_h_0_0_p6_0 : List ℕ := [1061295685648640,1197935170286400,1281805025292484,411646235108160,470489036226560003,1281805025292481,411646235108160,72049943680,72043229440,470489036243871318,439290888204481,485762709627262080,487260143165952002,23770240,72046748800,470489036243871317,439218896908481,584891844584727680,89937203201,249667892237,715449499653325,310564691657625600,17318081,72046748800,470489036243871317,439218896908481,584891844584727680,470489063171379201,1337670270988481,439722840344320,485463225835902080,487559640594124802,584891844584461440,171048550401,60832645129165,465397839929652828,89937203201,254561222656001037,411574243545920,898550552473601,22152000,72046748800,470489036243871317,439218896908481,485463225835902080,465397840033484802,487260162340556803,466296283308544003,236134912003,215991210240,1198223182555228,98953420803,17319698,216032535680,299771808474838,177590067203,715737464841165,117129842107200,374138765317714,412582117376000,258155061759795203,1014933295321920,170944716803,412438134798102,1038618431705920,484564774442632000,71991296002,72043218578,1310025613317197,1038186479628481,216043127043,715449499654108,489057031332234560,465397839946956802,105789132803,716169412617884,253063803737326400,411358272112320,412582117376000,258155061846323203,898739412800320,484564774444266880,244130099202,374138765317729,1010541826265920,715449504494400,72025907200,230597121057,1015581212677788,898739414951040,255759157897143680,484564774444266880,416253673476163,485463225835918720,105650688001,74654973957197,255759172600422400,487260128601113920,898739408490561,485463225818346880,466296290248089603,99091865603,258155028169629760,56230720,215997728960,310564706557749147,466595746990813444,171983052801,1011405717518107,898739416585920,313260045838263680,484564774444266880,4163,466595746990810898,374138768897920,12481,581597522873042531,74654977537920,466595746990810898,244043571202,1337742262286049,738774683903360,485762709624046400,485762724209152002,348898616992781440,898739339264001,310564718602444801,72015332480,233919796062,1198223147935702,105598771203,715737464841938,485762709624046400,469890068702221440,99991756801,716097421321883,253063803737326400,1010325854836480,83869866367040,17319634,216032535680,79262416913805,715449499662422,253063803737326400,117129845339520,374138765317714,4313920,0,299555782656000,4351360,0,581597540767027200,1014933291012161,236134912003,898550552473600,62056505230720,898695348429837,485762709627012480,158605824002,242866791245,244043572769,249667892365,1197935165445325,411646230532163,216043127041,415965708302422,253063803740542080,487260156612403202,23770240,72049943680,1198223147935317,249581363203,1014933291013778,310564691665750080,583094959723827201,92152320003,299483791369938,374138765316163,1014933291008000,299582727475201,581597522873053444,99991756803,440082792462098,898739414963520,315056948588046080,484564774445889280,171983052801,117201829897953,242866792028,738990653446113,253063803737326400,117129845364480,374138765317714,4313920,465397811773440000,313260045820958080,465397829978931201,75302895620161,465397811773441052,1015653210728000,255759157862532480,310564706523136001,1198007180518720,982321233932484,412582117376000,258155061846323203,898739412800320,484564774444266880,4163,484564792366388062,112162439180483,581597522873042531,158605824002,60832645129942,383353651214034,468093165919716480,172138803202,60832645129165,412438134798034,1014933291008000,299582727475201,581597522873053444,99991756803,716529369097938,1010325854811520,1015581220796480,1010541826798400,348898616991163200,466595786084147204,299771756544003,308126208003,98953423062,1197935165445778,466595746965595520,898523434602561,329731654364661120,171983052801,9942,111067341645,299583852340835,738774679564481,487260128563540800,100251340801,249667892237,465397839929652754,310564691640320001,466296263174231360,898523434602561,61192609674560,1014933291013197,310564691665750080,310564691640320001,466595746965591360,299555806496960,105598771203,1015581212681357,1038618435491520,79262416896000,898556972852758,465397811812897600,679229272498483201,171983052801,374138765316160,74654973952000,411574239238421,215991210241,310564706350081941,243974348801,462760050694113,898523441075520,334223911183140160,583394464714547204,171983052801,172156110421,242866792033,711561969670113,716169416123200,416469647360000,164143616003,162556346385485,462760050693718,310564691664393920,60832645120000,299582727477458,215997953600,310564706350081165,244233932801,242918708754,465397839929652754,17945907201,162772324569920,299771773855317,254561242817024003,21619520,462256115929920,1198007180518720,139735105548481,89937204050,715665473545938,1010325854857280,1015581220796480,74654973952000,898557024769557,679229238826632000,98884198402,898550552473600,310564691662472000,466595786066841604,183231692801,112090447886107,14037,348898616986322905,98953420804,411358265354588,58393920,255119155204,288017115228,1310097604622742,415965708292163,898667417190400,1198151197726080,581597522882446720,158605824002,9942,489655998925531235,1015221259707200,738774679564483,487260128563540800,100251340801,485762724209152000,484564808027955203,1039194364490880,470489063188684803,465397811829670720,465397811833456320,411358272112320,21619520,1061295689945920,116481925006720,216025822477,310564718827419158,244043571202,5729,466595746990810898,1061295689945920,439290888204483,487260128581645120,583094975471923203,465397811773440003,581597541874585603]
def tc_h_0_0_p6_1 : List ℕ := [164143616003,140167053317714,715449499654428,484564774437785600,89937203201,1310025613318428,581298039091086720,677432336125554883,105702604803,715449499653276,487559612375434560,465397840033484802,105789132803,716169412617884,38126400,1061295689147200,116985864103680,216025819538,360316436489878,487260128569460480,253063803699200001,583094941839246720,162556352903360,255049934425,310564718827419158,243974348801,74654973957714,111874473998037,98884200027,677432354002227200,470489069920563203,677432336129856320,470489063188684803,484564774442099520,244130099202,374138765317729,74654973952000,140239044622742,17309760,140239048921920,89937204306,242866791964,679229238873708508,1061223703729280,411646230540483,679229238826099520,244130099202,242918708757,677432355109785600,1010613819712640,679229238826632000,98884198402,677432364056782357,486661160960000002,487559612389512000,111136563202,1309809639438107,466595747000206720,307174400002,98953423062,416253673477778,716313401947520,582495974219248960,17945907201,162844315865920,416613629966037,1061295685648641,360964364625280,244026265601,5726,39145268045,898451374084161,61192611009920,411646230545677,462328112346880,310564730889420804,98953420803,162844311569677,1015149264901718,1010541828429120,23820160,973106354567360,74654973952000,140167053326742,305911092771,112162439182742,89937204771,1015581212681938,677432336080152640,321659187203,411646230542742,677432336130160000,484564774444266880,898739339264001,484564801382604803,56230720,1061295689945920,116481925006720,216025822477,310564718827419158,244043571202,1061295685637729,677432336133621120,253063803741889920,485762737655603202,585490812108800002,117705768972483,484564813565748045,58647680,1015221259707200,116481925006720,898701180417618,113098332497280,1010325848077517,253063803741889920,581597550890803204,465397838666342403,99143782403,462328102928640,74654980433280,310564718827419218,255119155201,287982495702,1337742262286742,715449499652161,485762709627278720,253063803699200002,489655998900315520,162844320961920,470489064227022418,581597522877350720,416253680219520,738774679564481,465397811828872000,469890068702221440,484564774447220480,171031244801,60832645129947,9948,470489075371828045,56230720,1061295689147200,113098334115520,676234429012482258,470489063188684803,484564774442099520,242866790403,253063831820801947,170944716803,162844311569485,1061727633413718,1010325854528640,83869866367040,1197935165445714,1281805025292483,1038258480321920,253063803740542080,41358720,216033937600,1258767810569955,738774686299520,487260128569435520,28260044801,116769885627200,585490812126111702,117705768972483,0,0,0,4351360,0,0,898687889715200,255759157859657920,348898631644160003,465397811830240640,12481,244043572045,484564802420942742,216033937600,310564718827419158,242866790403,249667892754,465397839929652754,17945907201,162844315865920,898739356575702,20161024003,4351360,317153335102170130,254561222712268160,348898631713382402,39495040,0,143982592000,242866791454,0,598967582720000,8322,0,1309809639424000,711130021900483,254561222711469440,83869869249920,13654,0,51916800,0,898739391193280,234075545603,171169690450,170875495254,10590,0,898667417190400,254561222714398080,255759157865461120,683485369070400,44054400,0,0,0,259652447161050467,230752870402,242866791954,0,0,0,216032269440,411358265353494,310564691640320003,581597522882446720,1272590146122880,112162439180483,161928500771,659800227849942,60832645120000,139807096846102,116481916942435,716673351694098,465397811828872000,469890068702221440,58664320,139807101145920,348898616986330834,183127859203,5714,348898616986330898,305911091201,105598773462,1015581212682582,1038618435491520,1010325848064000,308126208003,761811894286422,583094941801690240,287965184001,411646230534422,1061295685648641,898523442677120,484564774444516480,172052275202,677432350679552000,485762737880576001,898523389429120,253063803741889920,111136563202,417045577733787,1038618431705920,117129845056640,5714,111136564237,287982495317,139807096846742,484564774472402578,243974348801,374138765318113,74654973952000,112162439174422,17309760,112162443481920,233919796310,98884200342,677432336125548118,111874473984000,99991757645,253063822908417558,677432364126003202,581597522873040961,89937203201,1015581212682582,1038618435491520,79262416896000,581597556428597462,236134912003,411358265354582,462760058787520,41342080,89937203201,677432354002227200,299582727475201,255119155204,898551365838742,484564774444516480,105789132803,1310025613318428,583394425630606720,307278233601,105702607062,715449499653778,716169419380480,1010325854857280,582495974220630080,487559626957312002,486661160960000002,348898616989832000,302588416002,170944719062,462760050694422,310564691664393920,60832645120000,299582727477462,1061295692392000,4846400,487559640455680000,158986547203,61192601613334,351593991217665618,86874112001,0,299483791360000,465397811832158400,75734847743360,1010325848076480,317153353376870403,162084249603,61192601614051,417189560325778,25438400,0,486661160960000000,259652447167809280,230752870402,348898644934861650,257556060591789440,355487260344320001,960867827724483,465397811828892800,244268544001,51922514]
def tc_h_0_0_p6_2 : List ℕ := [1061295689147200,113098334115520,676234429012482258,470489063188684803,484564774442099520,111240396801,484564802420940800,216033937600,485762724209153558,249581363203,1010973769733714,489057031314650240,466296290040422403,487260155435622403,310564691664090240,74654973952000,299582727477462,255119155204,313260045762561165,4376320,230891316050,234075546659,171983053650,351593991217664854,21681920,216029340800,660160184333539,38995840,0,465397811773440000,3,299483791360000,353390873825683200,486661160960000002,259652447167809280,86770278402,710842056717340,1010325852448640,111874473984000,374786686990038,465397811812427520,599111599923200,116985856000000,661384036366108,257556060590458240,465397838666342403,230891315204,959931940873878,116481920464000,351593991217666262,86874112001,216025821440,144017213078,0,0,959643975694034,0,488158579916800000,236394496001,111874473992320,230891316050,117345812485334,12480,242936014354,674702426117206,1198151197709440,313260045818882240,484564789130240003,255759157862586560,90196787201,898739391193280,3,898451374080000,679828206425347200,41075840,0,585490812108800000,465397826656256001,172156108802,111874473996480,898685674599459,99178393602,960507871250595,254561222714398080,761811901002880,83869863392640,1197935165445334,1010613813260483,679828206425347200,355487260344320002,62416453644483,0,0,143982592000,111874473997334,14034,14034,0,0,683485364236480,462760057152640,353390873825683200,172156108802,486661160960000000,259652447167809280,230752870402,348898644934861650,257556060591789440,1,0,1016157143044160,116985862464640,661384036366108,257556060590458240,465397838666342403,3,1010613819712640,254561222712268160,468991617311102080,90196787201,0,299483791360000,465397811816163200,465397830013542402,351593971115038080,164403200001,51922514,1061295689945920,113098334115520,1061295685649677,113098332497280,415965708293197,116481916928000,216025822477,677432354002228758,177590067203,715737464841165,1039194357760000,1014933297738880,60832651921600,738774679566102,465397811828872000,469890068702221440,484564774447220480,171031244801,659800227849947,60832645120000,140167053326742,470489075302606425,466595747000190080,86614528002,111874473998748,412438134798034,74654973952000,411574239238422,1061295685648641,415965716366720,99991756803,715737464841938,1010325854857280,1015581220796480,74654973952000,677432362949224662,236134912003,762243842054422,23770240,72008601600,310564710849536000,242936012804,163276259334422,677432336125548114,9434880,253063822908417554,466595775112396804,111136563202,233919797468,1272590139397325,411646239937920,679229238831195520,244130099202,242918708757,348898643827302400,308126208003,462328102926742,465397811817486080,26944819201]
def TR_h_0_0_p6 : List ℕ := [tc_h_0_0_p6_0,tc_h_0_0_p6_1,tc_h_0_0_p6_2].flatten
def TR_h_0_0_p7 : List ℕ := [348898832960217283,1014933342938445,470489291345719361,599111599931523,677595180367880320,299555817268771,24036480,72013219200,679828224333108818,162844316132160,1010325848078038,23820160,462328102916161,86752972801,677132870210868821,162772324836160,1010541821966755,163636222272640,679828225440667157,162844316132160,1010325848078038,487260128566540160,310727553897779200,39154677120,484564774437790870,163420246233920,681325664489268301,242866790403,679991626629134046,677432354002227200,314858086403,355487287306447062,484564774442403200,243074457603,144040974994,299555792068182,216000603520,710842056718750,116481916932161,329731693571073627,1062231581889920,468991617328141440,163459525632003,1061295692400320,677432336132007040,898523389162880,677432375201587201,487260155435622403,484564774442403200,243074457603,332427008467982994,17309760,416829603844161,582495974219253120,332427008426909761,75518874441920,682837442573532,487559612395406720,329731681180262403,1038690428097920,6514560,158900020310,258155047465370462,317153335106736960,255119155202,111874473998750,415965708293790,582495974219253120,162844315865920,112738369550755,162844311568640,255759197105153558,315056963289702402,348898616991254720,716169416921920,465397811834766720,100060979201,111240398418,112738369550425,1011189743628480,79910338568323,317153353376871516,74654978532160,1011549700105874,582495974219278080,585490840109260801,466595775008563201,162844316132160,329731693571073187,164143616003,1015653203982742,484564774444250240,485762709610006400,329731687946752001,1010613822657920,254561241871730560,484564774441322637,1277197589066881,679991089844020301,898694316574080,412222219327360,679945408217100481,1628,599111634544286,117345816065920,677432363001139200,677132852343592320,255459674053866880,677432364108697601,170875494403,1309809639438742,112162448577920,86701057045,5778,255119156237,162844311570194,254561243197748758,243974348801,310564691640321566,411574248637760,599111565312001,711058037106560,678929769930547204,465397811834762560,61192601604163,1015149264901013,23820160,1061295689945920,162844318016640,162772320274902,360892366853718,466296263206180160,468991617328153920,1010352740966403,253139034603528323,299555817268050,163420246233920,83869859853581,61408575493022,230752871250,462328102921485,60832645120000,1061871616014742,599039597786240,329731682443571201,332427035302502403,116481916932161,466595786084148301,243074457603,411358265358750,484564774444516480,485463225835952000,100060979201,6105,255459674047392022,462328106427200,74654980695360,255344130261,466296302483150357,162844316132160,412222160910038,415965732324480,416829627926400,299583835033602,416253673476161,582495974212511382,72008614081,253138473296384000,466296302275481600,61408582256320,677132870210868821,466296263205918080,117168990627520,72013219200,677132871318427218,162772324836160,1010325848078038,255459674053862720,486661160964348237,487260143165952001,255101849603,72043218514,415965708293781,582495974221936320,677132852334182400,329731654366046400,1061655651517760,79262423373120,681325664471962637,236134912003,416181682181717,1272590139397781,677595108376593741,60832645122261,332427023119361627,244026265601,112090447886037,898667406368355,1010541880345920,310625524285440001,28156212045,484564774437790870,163420246233920,466595786084148301,242866790403,255459674054155486,485463225816213837,1272590146135361,39283713101,254561250812212045,485463225816483200,242918707203,1277197591780766,1197974449153101,253063803716509761,332427008485594880,244043571201,679940296835086038,898694319556800,1010541880345920,412222219327360,26761280,898451374081037,1061295685648643,316554367528846720,299595031756801,76094809281920,677595180372188188,487260143165952000,379394133456000,466296263206180160,466296290248089603,677432336125556437,1310097614063684,117129838604483,1061295689945920,677432336097395840,314858086403,355487287306447062,484564774441321600,117156939161603,72008602450,716169412624640,465397811834766720,1277845510760000,3552640,307174401187,348898616986330134,158865408004,1309809639438742,983401112769920,960507877746560,677432336130388800,484564774444266880,488158607986483201,249633280001,299555782657566,679229266804940801,299589442048001,162188083201,230891316045,162844311569805,716169412622428,465397811834766720,27100569603,1259991672001920,315655916131603840,1061295685632000,158761574404,1274173947917534,683917316376320,257556060630926720,242866790403,1274173947918046,762747790529920,679828206448526720,679229265697382403,100060979201,1038474444805778,898451380594560,1198151197759360,253063803737363840,1198151191244800,253063803737363840,1310673534988483,677432336129918720,242866790403,113098326025180,1310097604625699,465397811834766720,172156108803,439506862085731,484564774444533120,960507879364800,677432336130388800,487559612392478080,255119155202,416253673477714,462760057418880,468991617329768000,332501682592768850,485463325838233601,468991860344217603,898550310195201,329731961306009601,679991089844019204,487559626957312000,91200512004,1197935165445782,253063843069440001,61192608368320,1015149264901270,468991617328153920,242936012803,1010640775374366,1011189743628483,599111617242846,72008605761]
def tc_h_0_0_p8_0 : List ℕ := [677595180367876160,299555799963171,487260128584062080,163420246500160,466595786084148301,242866790403,680890293977102049,17945907200,316554367484831329,9434880,216008509074,162556346386587,374498721801878,677432354011662080,583094941836374422,677432336125556434,1310097614063684,254674335691776003,379412080444800,715449523684480,1015581254051520,112954401867840,412438134784000,316554367484829764,9434880,677432375201588754,255049932803,117201829906587,374498721801878,1061295695066880,677432336080090240,314858086403,254561249618127062,484564774442120320,244130099202,465537978826766049,254561222673318083,299555786991757,977713800419200,76094804718400,234075546642,1061295685637325,465397811834812480,99991756801,100199425618,1197935165445778,466595746962966400,378746217699200,1337742262284481,74654978303360,1061295685638433,679828206412584320,172052275202,9942,105823744845,100060980835,243974350418,75014930442262,484564802490164822,581597522879767680,465397838666342403,99143782403,659800227849883,41379520,676234400914945600,348898616995710080,253063821731635202,676234400949565120,98884198403,487559626957314268,465397811834820800,111874480756480,466595786084148301,99143782403,99991762578,299583990789790,299627797988480,287965184001,39293123550,898766526362637,244043571202,412438134798422,898700961924480,74674031731520,116769891521920,111326926358,1337742262286742,466595746962966400,469890068700108160,39345084480,412438134785037,18292019201,898595397747840,60832653198720,711130021893778,677432354006561920,581597522879574422,677432336125556822,466595746965643542,470550228828174422,332501682592768850,485762881638195202,469890311770214403,469890068643840000,299594927923201,4397120,485762737655604754,1014933297738880,60832653198720,711130021893778,1061295689966720,677432336080090240,321572659203,112162439174422,162015028050,412438134798102,113137480693120,1361355411940160,466595746965595520,485762709620535361,242866790403,465537618870286049,313260045831794883,898739343882701,20161024003,313260045831782400,92152320003,973466304521430,898759500288003,299589390131201,74654977537920,470489036226561037,258155061759795203,1014933295321920,170944716803,1011405717518102,253063803741889920,86614528002,116769882121942,982321233934034,677432336130388800,470489069834035201,74654978265920,677432354002227200,470489069834035203,898667421504320,113098332497280,1015221256201357,677432336080152640,177590067203,715737464837005,41358720,144017203200,0,253063803733811200,216032552320,60832645129485,100060980045,485762724209153942,74654980487360,253063803699201037,581597522879784320,116481923463360,0,898667347968000,113098332497280,1010325848077517,465397811833435520,469890068702221440,485762892852224001,715737464840322,34621142,79277043643200,898667399884800,1016157143052483,259652447169115520,8132800,244043572045,484564792366389142,415965711803200,332427008433386880,26892902403,75302899152000,234006324310,585490826732032867,98953420801,17945908310,0,0,60832645120000,1038258470926051,465397811831821440,116509994744000,113098330329920,581597522873050322,98884198403,216033885155,17952656342,485762736478824018,440226778555200,973466310993280,485879479474496640,79262416897571,484564793473947218,332427035371724801,1010325848076481,484681256343872640,116769882113037,485762737586382358,581597522879784320,440226778555200,973754276177280,484681256343872640,310625538908672000,1011577776526720,249589441920,3516045,0,253063803699200000,465397811831892160,0,0,898451374080000,485879191509312640,581709685260293778,254674335691776003,978379663164800,111874532365440,1015221259707200,116769888576640,139807096846102,99991757645,312062125306881558,242866790403,599183614991382,61207229166720,253063803759249600,489655998897636480,253063803723040960,74654980487360,1038258470926098,465397811830203200,465398054640230403,253063803699208323,485926129832421005,117345812498910,599111608056000,1311033495769920,1038258470924483,111281472640,485762709645917795,485879479472347542,113098326021731,599111609333120,116481923658880,111067341645,215991199318,470600910700558034,74694267107200,253063803708657953,74654980699520,139807096846051,327300813645,112162439173793,235183104850,1011405717518034,599210457589120,959658603246720,1010325906445440,711921984587840,599183597683840,469890311770214403,287965188163,100208836182,288025181078,299555782674902,681325625361309764,1311033495769920,485762709625148800,249581363203,898772946740769,74682978726720,310564691647052498,581597522882446720,111136563204,162844311570198,332427023119361942,244043571202,14049,412438134785037,18292019201,898595397747840,60832653198720,72008608018,310639706570761878,1011588854773120,299726666229120,677595180367888641,581709685260294433,254674335691776003,678895871804800,1015221297550720,112954401867840,412438134784000,316554367484829764,111874473984000,484564802490164822,581597522879767680,415965711803200,312062110638212480,465397811834766720,72018057280,411358265358742,462328102928641,61192608081280,1015221256201362,72067045440,243170397782,288023567382,898667417191510,4846400,348898616986330898,581597540922777604,62056497156161,13517,581597522873042531,74654977537920,466595746990810898,244043571202,738774679566049,253063803737326400,485762709627278720,348898616992781440,308126208003,484564808027957462,56230720,1061295689945920,116481925006720,216025822477,310564718827419158,244043571202,1061295685637729,253063803741889920,485762709627278720,585490812108800002,716673351692483,485762709658657600,60832653198720,484564802420943062,253063803699200003]
def tc_h_0_0_p8_1 : List ℕ := [581597522879784320,116481923658880,466595746990811235,973106354567360,581597522879501440,465397838666342403,379421282406403,116769923454080,144051824342,172052285142,585551659377152000,416004862965120,1198184753604800,299483867329920,299589615104001,74654980753600,254561240688436771,249581363203,898772946740754,74694128629120,484564801616989782,484681256341723538,677432350679552000,253063837306675203,466595746965595520,581597550890803204,978361716176000,58381440,74683050382720,243170397142,299555841039382,140757610427200,111076752978,254561222715997078,310625884245457571,1010325848077590,116769882113554,111874473998102,676234440036149462,411358265356481,676234415514112001,254561249618124801,465397811829691520,465537618870284484,253138818629640323,1010325848077330,253063803699209874,488158579994155200,316259840001,598967582738262,253063803716509762,163780198404162,315152282637,1038258470925342,139807103296640,100060980822,484564802420942371,485762709585920003,74654980699520,439290888206051,680726672384512001,111326924804,254561237365761558,242866790403,738774679566049,465397811829691520,465397838925926403,469890068695769282,72015128643,599039625938523,716097462691520,253063803699200002,676234400895194765,117129845056640,253063831699661842,1010613820020480,487377258387776640,379394129921571,329731682287820801,117129847985280,242936015058,1010325848078034,39085438080,677432354005743245,583094941836374422,676234400960116434,1310097614001284,254674335691776003,379412080444800,1014933315044480,111874532365440,1061295689147200,162844318016640,1309809639438742,112162448561280,90023732050,1010325848078098,898694248969920,254622073333555202,99178393600,243160986445,439650844686738,415965708292163,24036480,253063803759249600,489655998897636480,310564710693785604,412582124106880,1011549703611200,348898616994395520,98884198403,287965185635,327335426258,39076045901,440226778555200,314757464795384000,486661188960460801,583094941836605120,242866790403,253063822752667154,1062231581873280,465397811830203200,484564885660876801,329731956875776001,676397273375948804,470489054172467200,379394134254720,465397811832087680,681325652236902403,216025818838,599210449524434,310625538908672000,412610280355520,677432336062855360,299555817275522,329731682287820801,60832654513280,242936015058,470600910700558034,163675551436803,117129842107200,243160986637,1361571381266587,112162448623680,91200512850,1010325848078098,583094941836363840,312062110631745234,585490812129642445,1258767817290881,679945447500801101,79262490698560,599111634536670,470489054172467202,91200512004,1010613813262110,681325664634176640,465397811825370838,469890068702221443,487559612375218243,465397811814823682,329731654321983682,677432336130122564,310564691649765462,332427008485357760,172190720001,1010613813262108,466707909384575040,469890068695769283,299699823691843,898667399897281]
def TR_h_0_0_p8 : List ℕ := [tc_h_0_0_p8_0,tc_h_0_0_p8_1].flatten
def tc_h_0_0_p9_0 : List ℕ := [676347499216912640,299555851880670,487559612375422080,299771756544001,254561262026240003,715449499652161,465397811832125120,898667347968003,1010325852910400,468392649708730240,242866790402,898451374094034,898687508992003,468392649707931520,98884198402,465538050818062037,254561222725234883,299771761146061,20161024003,254561222725222400,334223931318784003,91131289602,348898616986322069,465397811825360964,415965708292163,484564774444516480,898523365376002,89937203201,112090447877778,973682278416640,332127524640392000,898542505369602,898523442672960,484564774445860160,172242636802,116697890825941,440082792462034,331229073285277440,158605824002,465397839929652828,91183206401,5197,465397811825361810,4161,230683648850,140167053325645,374498721801371,98884198403,1015581212681938,1010541826798400,348898616991163200,255049932804,415965708293714,462760057418880,41342080,89937203201,462256111621778,898523441075520,332127524643620160,255049932804,715449499654101,485463225835914560,465397840033484802,105789132803,659800227849884,676234400932263680,411358272112320,21619520,1061007724761920,1198007180506240,111874473996481,484564774437790610,244130099202,465397829719347200,215999284800,711561969669325,677132852288730240,58393920,215999284800,465397830826906765,171048550401,411574239237714,415965732324480,416829630580480,599067574476801,299483791368321,415965735049280,488158691036057601,411574239236161,470489036295786563,72000741458,143999915858,1010325848078101,581298039089801280,72043226834,299555804276629,299555823998080,485463397829529602,716529369096322,710842056713953,584891844578005123,299555842697283,412078178308161,487559612368695363,144023975682,253063803699210578,487723032580581005,676396957237266910,465561591971854750,253143426072584323,440226775045010,416613629957778,679828224333107200,1361355414128320,681325625405310080,360676397560960,465397811832087680,242866790403,599111617237120,1061007725028160,488158579937691520,299555782656001,79280367117120,253063842992307538,677295624589797005,465561591971854750,310626748137476163,416829603845205,1010541821966110,1010325848078037,71991301714,327248897037,679828221010434270,111361536003,1015797186565022,58393920,299627791261761,679828225440665601,90231398403,411358265358110,26761280,310564719796532045,465397811834750080,1361571384763200,465397811834750080,379106168272000,465397811832087680,310564691640320003,83869869233280,216008509778,112594386949217,216025810517,242866804434,329731654321979520,676396957241829325,348960673431566750,416829603845342,411574239238110,599111599931520,163420246233920,468991656553473947,61192608114560,1038834401285342,79262416904320,361540288526750,466296263171606400,299655930163202,898622249574401,463120007172162,17945907200,348898616986329280,316554367525901440,465397838839398401,76094799876161,74694049999068,254561222665395538,715449499652161,465397811832125120,898667347968003,1010325852910400,468392649708730240,242866790402,288023566994,255318912338,254561222714382994,17309760,462760050692161,468392649711076480,315056948528029761,253063803737397120,308126208003,739206627342051,676234400932263680,58381440,243039846401,583394459228672862,26892902402,1259991671985280,3536000,254561222725237138,234213990402,974186217489699,676234400930400000,465397826656256002,3,598967582720000,317153335106541440,243160985604,111240399075,415965708293778,676234400931997440,465397851057152002,465397811773440003,74654977537920,711561969670108,6464640,172156109645,599138458216658,14709760004,254561222725230722,112594386956483,158865408845,314858088658,983401103374051,0,258155028152320000,308126208003,439722835982051,484564774444516480,468392649711126400,143982592003,62056497166034,105702605965,215973889630,258155055045222400,439722840281920,465397811814557440,254561222725234883,1198151191244800,144038044800,13325,0,1273670013145920,710842063239360,676234400929068800,253063803738216640,1338174214361920,468392649710880960,585490840109260801,465397839773900801,172156108802,230891317458,1011549700113805,484564774445889280,484564774447220480,171048550401,162556346377948,14034,258155055045222400,14709760004,0,0,315655916128051200,439722840281920,484564774444291840,177728512001,1011189743625874,83869863425920,711561969670108,331229087960384640,484564774442387597,487260128584062081,58685122,74675139289920,254561222662466194,739350609924161,348982486801008320,140167053316160,316554385499955200,85309690677120,314757498413364237,100199424001,739350609926113,39528320,0,143982592000,299555782657627,468093165912989761,583993393173677760,2,0,117129838600320,599111599931520,710842061017920,583993393174222720,1011432616871040,384597668653120,739350633731840,41075840,310564719796532045,60832651584640,253063803699201569,6768320,0,0,0,0,353989860527515154,249719808001,111874478297920,255309517965,711561969669217,72015066240,310564691640326421,163420246501197,72012137600,1015581212681938,58381440,83869859852483,375362617358034,465397811814557440,677295624585234910,465561591971854750,310644529987588163,416829603845205,716097421321950,1010541821966107,299483791374037,329815543200665601,1061910753367360,384597668640640,739350633731840,299483832435840,253063803716509761,79262426339200,468991644370331870,384577507579200,299483851388800,1061871620580160,468392649708730240,98884198402,898523417298517,348977879351296000,140239044609101,254561243111219200,62056501752960,334223944869069901,99991756801,739350609925790,331229073286895680]
def tc_h_0_0_p9_1 : List ℕ := [172156108802,331229092384153600,61192605136000,100164813645,416613629957778,20904000,0,487260128542720000,91183206401,583094959723827200,85309690677120,90283316242,416613629962273,299483799459520,72008605761,91304347164,716169412618270,599039591321600,72015107840,91131291164,417045577733787,0,0,584891844550153920,71991296001,299555799967323,684277273397120,583094941801993920,599111599923200,710842056712322,583993393173906560,24073920,710842061017920,468991617304379522,484564774441321600,33694003201,299555799965761,332127524642022720,487260162340556801,112765270542080,72012137600,416685621258270,439650844672000,72012137600,1015581212682270,85113876481920,79262416896000,79262416914206,488158598970265600,90179481604,9886,0,416613629952000,468093165919512640,412438141298560,412222165476160,439866818564163,583993393176036480,177780428802,598967582729165,162274611202,27100570445,1309809642939200,4580160,0,412438134784000,105737216001,374138765317787,468991617310898240,310564691664393920,299555782656001,310564691661211520,439650851186560,177728512001,412438134789787,439866842371840,170875494402,79277043643200,329731681394703646,117201829896320,254561237365760000,79622377976960,334223939331277645,99991756801,417045577737938,21919040,0,71991296000,299555782657627,468392649721655361,489057031312828160,1,0,117129838596160,299555799965760,411574242747200,489057031312799040,469103518636647501,79650499576960,92450031582,105737222110,310564691640325787,117129845106560,465397830826907166,384577507832960,25417600,310639346614276161,469103518636647501,79296118998720,465397838880488277,310626748141009554,416829603845342,71991302110,329731681387930637,60832651634560,353989856097281566,105737216001,253063803699205729,74654980720320,469890083267073554,60832645120000,1627,0,0,0,465397811773440000,379106169653120,72034031680,310564691640325717,112738374117197,72012137600,469108747108362270,79296118998720,331229100351208277,17309760,140239048921920,230683649566,162188084062,415965708293202,583993393175811840,171083161602,299555782657554,99991756801,72008607710,674702426129502,140023075320960,710842056714268,6772480,170875495245,216008509086,61192601617502,583394444622746716,105737216001,116481916933790,105702605901,415965708293724,465397811816163200,79649473945602,92450830302,177728518110,898551521597147,329815543200665600,1061898518345600,384597667841920,739350633731840,41075840,329731693571072845,468991617348425600,384577507832960,487260128568137600,299555782656001,163420246233920,327248897947,258155055045223966,100199424001,299555799965760,112738376050560,329731693571072845,353989841414268800,105737216001,411574239238433,679828224333107200,1361355415459520,79622379890560,739350609925342,216032573120]
def TR_h_0_0_p9 : List ℕ := [tc_h_0_0_p9_0,tc_h_0_0_p9_1].flatten
def tc_h_0_0_p10_0 : List ℕ := [677595180367888640,465538050818062051,1360779477008643,898739391193280,327335424003,716313395205270,24078080,677132852334194883,254561262026240003,488158579938719040,244130099202,898451374094037,677132872425984003,90231398403,1010325848074588,58398080,982321233932483,86908723203,411358265354588,1310097611085120,79910338576643,348898616986320964,412582117376000,308126208003,299726727373901,24036480,466595746956198084,412582117380161,105598771203,659800227849938,117129845339520,5714,466296263164838930,412582117380161,105581465603,440082792462098,310564691661939520,348898616994416320,171983052801,72043216960,5197,466296263164838930,412582117380161,105581465603,440082792462098,412582123853120,321555353603,105702605852,716529369097938,117201836631360,440082792462034,253063803740317440,487559626957312002,411358272112320,310564691661939520,61192601600000,299582727476237,215997728960,5325,466296263164838930,412582117380161,105581465603,716529369097938,1010325854807360,1015581220796480,1010541826798400,348898616991163200,466595786084147204,99991756801,462328102928640,1198007180522880,1337742262284481,484564774442365760,172052275202,676234415514112000,485762737880576001,215991197761,360316436490262,489057031314953920,583094959723827201,487260155435622403,23770240,462256115929920,1198007180518720,139735105548481,89937204050,440082792462098,21619520,462256115929920,412582123857280,581597522873040961,161928499201,140167053326107,14427,581597549783245901,682837442572481,583094941801690240,484564774447220480,71991296002,5197,111119258637,299771773855317,254561256246169603,484564774442099520,105789132803,1310025613318428,439218896908481,677432336130184960,484564774445889280,487559640386457602,465397840033484802,105789132803,60832645129884,9948,348898616986322585,302588416002,98953423058,416613629958428,4313920,466296302223565645,416469647364161,254561242817024003,489057031312499520,466296290040422403,487260155435622403,310564691664090240,74654973952000,299582727477461,348898616986320964,374138768848000,74654973952000,411574239238421,215991210241,310564706350081941,171983052801,117561786377941,140599001102034,14107,582496001140020237,383353651212481,465397811817486080,470489036226560001,383353651212481,677132852338496320,679229238828266880,244130099202,242918708757,898557024768000,466595747012948800,183231692801,332539098857477714,484564874412236801,287965184001,100208836182,299555842653078,470651919683379204,1010359455539203,1197954374656004,83869859852483,898695348428800,898523439444800,738774679564483,253063803737326400,487260156612403202,310564691664090240,89937203201,898550552473600,62056505230720,898695348429837,485762709627012480,583094968930406403,236134912003,288017114445,738774679566742,485762709624046400,585490812108800002,716673351692483,60832648635200,216025818902,416613629958102,24098880,1015221259707200,116481925006720,898701180417618,113098332497280,111874473997517,111874473998427,98884200027,5197,255119156237,310564719640782742,466595746990809284,673622563207360,469890068702504320,484564774420480001,383353651212483,74654978265920,216025819542,1015581212682262,1038618435491520,1010325848064000,329731674448384003,465397811816129920,379427823923201,715737506174080,715737506190720,253124636344320000,676397284278478755,1038286765568001,113126402446720,299582979165142,1010359455539203,254622073593139202,100147507201,162556350681920,111067342755,470489054172468835,412582124144320,139807096844481,230683649110,411358265358427,24098880,111136564045,677432350679553942,299589390131201,116769882116161,139807096846102,235183104850,5714,485762727538576342,581597522879574422,72008615634,676234434726844045,466595746965581142,470550228828174422,332501678093312850,465398054640230403,116769882112001,111874473998742,299594927924822,299582675558403,462040141243200,61192608081280,111874473997590,216025810907,170875508434,1338678152635200,489655998897686400,1314705054299520,898523389216960,316554367510209920,100147507201,484564774437789760,60832651900800,117705768966115,485762736773018637,898523389429120,258155028177704320,249667891203,417045577733714,116769882112000,470489054172468822,299589390131203,1361571384763200,466595746965641280,959643979216000,469890068702221440,465397811833456320,599111565312003,117345819210880,249581365142,140167053317022,465397811790755547,17318082,584891844530393920,76094799876161,677295624589531553,581410129477637790,287982493763,255318924821,254561222714383381,310644529991121618,715449499653269,1039050375182101,310564691640326113,581597522847835520,111136563204,299555799967702,255119155204,332427023119361942,244043571201,677432362949222400,162844318016640,249581365142,411358265353377,74654973952000,72015128640,465397811773441057,581597522873045122,462040141243200,711130021892161,677432354006561920,581597522879574422,1198007174055634,463159161845120,249587844480,332427023125896210,485762709625149837,469890068702504322,23832643,255119156237,287982495314,411358265358742,462328102928641,61192608081280,1015221256201430,139807096832000,677432369663797462,1010613819712640,465397811812448320,310564691640320001,677595108383307917,581709685260294421,470563709146419203,462727214069120,465537618870284481,310626748137476163,716097421321365,1038618427406107,310564691640326107,488158579992803200,310564718602444801,470489036302317760,581597522873040961,158900019201,1038618427406107,72008601600,581597549783246354,315655916153435520,583094968670822402,51929281,116508816295040,581597556576451478,898667399886742,6780800,302882612310,488158598970266651,164437811202,0,0]
def tc_h_0_0_p10_1 : List ℕ := [71991296000,100147509150,439650844677345,112738377660480,469154495188788769,354073726164787203,170875494402,140383030715200,485762737794049554,898451380594560,484564789043712003,0,0,0,299582675559969,384577507849600,24073920,111874473988161,583094968722740830,111874478297920,299582727477147,361540294976640,469890068669270080,105685299201,140383031513920,310564725334324757,140167059826560,332427008426911317,487260128582248320,111874473984003,581597556428596758,158900019203,439650844677714,488158691157196804,599067574476801,71991296002,99991762578,17945907200,316554367484831713,677132870217660480,466296263171608661,1198007174056021,1062126727255360,242874864960,332127539334731730,484564774442400077,584891844584740162,299771781974083,416829630580480,1198151163110720,1011588854773120,1198178040304960,299483869992320,1198151198025600,1361715363852483,487559612373067520,249685196803,898773050574753,374158078361601,299655774412801,485463397829529602,599255589287680,117561827772480,216025814674,299589580507233,898550431334401,487559784490188802,599255589287680,253124636344320000,470651919683380771,1010359559372803,676234727932108804,599183632311680,360691020589120,415965735028480,24073920,487260155729818637,583394425627732160,327041228804,332427035371727058,484564774441321600,242866790403,5714,677432354005743245,583094941836374422,676234400960116434,1310097614001284,254674335691776003,379412079363200,1014933315044480,411358323725440,677432350679552000,253063830592102403,465397811834766720,466595786014924804,379394133456000,465397811832087680,253124636344320000,676397212287181837,299726716544320,470549883494912001,1062126727255360,242874894080,259053494245555538,489057031312800077,465397811832150081,287988954243,216025810517,170875508434,1315136998843200,583394425627732160,316138700804,898667382587520,1061295689147200,258155028231006400,100199424001,898667382587520,1061223697851200,162556355832000,1015797186565022,465397811831833920,242936012803,170944718354,440226775045217,24073920,74654973956161,487559626957313571,321676492803,898667382587520,1061223697851200,162556355832000,1015797186565022,465397811831833920,466595775112396804,86908723201,1010541821966110,23770240,117129842107200,243160986637,1361571381266587,112162448623680,86701056850,1010325848078098,6527040,310564719796532045,898595391283200,258155067228364803,244182016001,111874473998037,253063803716511317,680726657839958080,254561256367308803,489057031311784000,242866790403,466296290040422400,83869859848322,375578591246753,1010541828732800,58381440,83869859848322,1010613813266588,488158579937691520,487260155487539201,710842056708162,4163,412438134785037,679229257096499201,710842056704000,1338102218764482,711130031281280,679229238826120320,470651919683380237,1010359542067203,680726984871731204,216049591680,332427023125896210,484564774442404237,487260128584062081,469890068702525122,23832643,255119156237,1061295685650194,677432336132007040,61192608081280,715449499653270,58685120,162844315865920,327110452365,375578591246038,465397811817486080,74654973952000,216025804800,255101850765,163276259333217,316554367484831314,9434880,466296263182141074,462256115131200,739206627340481,679229238826182720,162811448218637,61192601612483,716313395205269,466296263206205120,898667347968003,1061223699182400,679229238826170240,466296290040422402,1198007174055637,1062126727255360,242874894080,72008602450,679229238821789760,99991756801,72008607324,158900020252,1281805025293325,583394425627732160,172156108802,242866792658,1011045761028160,140023074305920,111874473994268,258155067228364800,14709760004,288026494080,974330200073170,315056948584347840,164403200003,61912514570578,14034,0,234213990402,1011549700113699,462760060152000,484564774444516480,171048550401,163420241930578,14034,310564706557748754,468392649712449280,26892902402,716169416123200,710842066097280,61192601616642,287999803520,468392649738970130,660880100795200,1309809648817280,353390873863252160,3,0,1281805025293342,583394425627732160,99991756801,100199425618,598967582734044,258155028210701440,439722840814400,898451380860800,111874473984000,583394443515188062,171048550401,288017114834,898667347968850,599198266368004,55432000,0,315056966456627200,465397838960537604,158865408002,162309224658,583394443515188045,99178393604,116481916933724,116481916934115,716169412617874,960507880625280,470489036300628800,105702604803,111240398418,711561969669778,676234400932263680,58381440,111874473984000,61192601617502,0,0,143982592000,583394443515188254,99057254401,739350609925778,468991617310835840,348898631851827203,468392649712449280,61219494502402,91187521429,17945907200,316554367484831713,677132870217660480,466296263171608661,1198007174056021,1062126727255360,242874864960,332127539334731730,484564774442400077,485463225835914562,489057031332234562,710842063497282,1039050375180483,484564774420486113,466296263174231360,440082792448000,72015078720,677132880525005857,299555808036160,1061223694352641,61192609674560,116481916933269,715665473545941,1010325854857280,716097429436480,14107,466296281099893394,216025807061,92446516050,117129838602270,898667352815565,140167057625920,316554385551872000,85309690677120,314757498413364237,100199424001,739350609926113,39528320,0,487260128542720000,72008601600,467494225465447966,375146649958080,41125760,0,487260128542720000,677295624591730560,348974711734286753,462760050693342,710842056714270,487260143165952000,598967589184640,465397811825369282]
def tc_h_0_0_p10_2 : List ℕ := [488158579937691520,163636219323200,253063803751129280,6768320,0,0,0,0,332127524635552033,583993393174222720,111874473984003,680726677922305557,90283315203,411358265353884,4164,677432363247732557,583394425627734422,677132852334196434,1310097614013764,310626748137476163,462760050693205,716097421321950,1010541821966107,310564691640325717,470489036302317760,321676492803,288017113280,163780198414741,91183207250,1015581212681950,58393920,83869859852483,375362617358741,465397811817486080,299555782656004,74654973964483,1361715363854742,488158579938490240,244147404802,112090447886038,361540288517718,487260128584112000,242918707203,348898616951709760,466595747016206080,90231398403,111874473993884,216025810517,83890020864000,12483,302882612310,140239044625741,416829603845276,79262416896000,75662852114270,86908724310,684061294602270,0,0,0,440082792453787,583094941799864000,177728512001,684061294602273,79910338560000,1277197582353697,484564774444558080,100147507201,865,0,487260156716236800,92498432001,310564691640321947,85093719971520,316554385551873185,487260162340556801,1198007174041600,79262416896000,375146643474270,469890068667660160,334223938223718404,171083161601,287982493760,18204,0,375578600666880,469890068667647680,0,0,416613636724480,468093165919512640,112378413056000,469890095744411163,85093711876161,468991645425972385,677595180374399040,1310097604626206,583394425621209280,353989856097280003,177728512001,898451374085788,583394459263283203,384577506768000,487260128585443200,354073726164787203,583993504392396801,170875494402,112738373051200,51929280,1274029969929600,487559612407882560,484564774442428160,1,0,0,100251340802,117129838597025,0,0,287982493760,0,468392649756262400,469890068665788160,27048652801,0,469890068643840000,487559612409767040,599111565312004,140239044620483,258155055045224348,100199424001,898667382587520,140239052707520,86908724754,353989860596737630,105737216001,299483791365787,465397829719347201,1310025621411520,898595391283200,583394459263283203,361540294976640,487559612410083200,361540294976640,469890068667926400,60832645120000,26892904027,216025813122,86908724754,253063803716511390,898451383535680,487260143165952003,0,0,0,0,163636215808000,92498433182,411574239238113,468991635215667200,1310025621411520,216025804800,254561256367310747,583993393174222720,316121395202,898667365277760,140239052711680,90231399957,117201829898267,92446516310,1015581212682270,583394445730304000,242936012804,711561969669022,466296263171290240]
def TR_h_0_0_p10 : List ℕ := [tc_h_0_0_p10_0,tc_h_0_0_p10_1,tc_h_0_0_p10_2].flatten
def TR_h_0_0_p11 : List ℕ := [898667404731203,488158795942618834,299555806742401,599067574480961,299555799969921,416829603844160,680726657778591390,74654973952001,72016726080,489057070436148257,488321463373620237,1038213424435201,680726984871731204,216051189120,332427023126091730,484564774477015437,113098326016003,139735105550742,111136564818,162844311570197,332427023119361942,100043673602,172052276818,242866792033,715449499654113,1039050375182101,466296263164831713,72008614081,299555804276636,299555841303680,299655774412801,716529369096321,716169412617953,710842056713948,1277197582344323,677595180367889741,488158579934107870,235183104004,1015653203977891,584891844586100480,898701067380480,584892094297804803,299555799965763,17309761]
def tc_h_0_0_p12_0 : List ℕ := [677549681868816640,898667417192670,485762709627066560,299771756544001,254561262026240001,712065908748483,581597522879784320,898667347968003,1015797193340800,581597522877421440,242866790402,898451374094422,898695556096003,581597522876622720,98884198402,581709685260294107,314757464788594883,898739343882701,20161024003,314757464788582400,332427028570624003,86614528002,348898616986330395,581597522838438084,12481,1281805025294051,711130021892163,253063803737326400,487260156543180801,310564691664090240,91287040001,299714475008000,72015078720,439218896910051,348898616993047680,348898616994416320,898739339264003,216033883520,466595746990810898,172052275202,116481916937165,98884200027,243160985600,310564706557749142,216032535680,1015221256201878,333924427390232640,583094959723827201,164143616003,299483791365782,310564706557747201,4313920,139807096846051,484564792366388062,711130021900483,469890068702504320,33607475203,234075545604,678877921285325,216030139520,72043230998,715737464841878,253063803737326400,465397839843123201,348898644086886403,253063803741889920,86614528002,465397839929652822,91287040001,5197,0,299555782656000,4351360,0,581597522838438080,4161,233919796050,112090447877325,959284019209365,249581363203,243160985600,310564706557749142,216032535680,715737464841878,484564774458606400,469890068702221440,244043571201,249667892365,1281805025293645,581597522847835520,898739339264003,677432336130388800,170944716801,715449499653005,1011549700096000,253063803738657600,415965711803200,487260128566506880,89937203201,484564789043712000,299582727475201,581298039088212160,973106351568000,1038618433856640,117129845056640,374138765317714,74654973952000,411574239238421,581298039081693441,374138768848000,58647680,112090452185920,0,682837442572480,678929755036890240,60016320,898667399884800,111874478830400,83869859854427,170944717901,1038618427397714,677432336125542400,898700955443203,466595746990809284,485762709620543684,171983052802,485762724209152000,33607475203,8322,898451374080000,253063803740275840,898667406628160,170944716803,416613629957005,60832645120000,139807096846102,28000462371,0,216025804800,310564718827419158,98884198403,249667892237,465397839929652754,310564691640320001,581597522882446720,1272590145927360,112162439180483,161928500771,412438134798102,678929755034739520,60016320,139807101412160,348898616986330898,98884198402,183127861147,5782,310564709586228771,74654973952000,139807096846742,898757285172771,470489063188684803,485762709624845120,99143782403,1337742262286742,411646230540483,677432336130160000,170944716801,360316436489942,41358720,116769885627200,310564709586228771,60832645120000,139807096846102,28000462371,0,216025804800,310564718827419158,242866790403,599111565313942,0,485762709585920000,898681971200002,253063803740292480,416253676987200,465397811831838080,469890068702221440,738774684398400,485762709606740800,2,8322,253063818322433110,485762709644318080,253063803740579520,1015581219419520,164143616003,485762724209152845,177590067201,416613629957782,21619520,416253676987200,72016680320,34619520,0,711058030596160,1015149268411200,33607475203,0,0,0,1046,0,0,216030742720,959931940873187,83869863376000,411358265357654,253063803699200003,581597522879784320,116481923463360,0,898667347968000,113098332497280,1010325848077517,1038618433856640,117129845056640,374138765317714,74654973952000,439290888198422,216025821441,313260045762561942,959643975680000,313260064089190403,158692352003,351593991217664854,2,0,75878825992320,14034,0,599111599923200,0,0,898667423655040,255759157862532480,677432350766080003,982969160430400,0,0,3,898451374080000,216025821443,61192601613526,61480566793891,762387824649874,0,0,466595746990809284,677432350766080003,348898631713382402,679828206426695040,2,0,0,983905042432000,158986547203,111874473997334,14034,0,0,465397811773440000,683485364236483,215997658240,677432354002227200,470489069834035203,898667421504320,113098332497280,715737464841357,41342080,1015221259707200,8078720,0,113098326028480,711130021902098,465397811828872000,469890068702221440,244043571201,581597540767027200,216032269440,738774679565645,678929755036890240,60016320,216032269440,581597541874586765,177590067203,1038618427397714,1197935224087680,1011588854773120,1198184754881920,898490528757120,216025821443,144034527715,898451374085778,1015797186576643,1014933300472000,243974348802,898451374094037,488158608124928003,162222694403,1010613813262034,216025804800,258155028204250910,98884198402,581709685260294107,79910338576643,83869859852484,243160985600,72043230605,659800227849878,484564774441300800,411358272112320,310564691662264000,254561222656000001,411574239236163,243160985601,1014933291014101,1038618432238400,348898616991163200,111136563204,360316436489878,41342080,348898616992852160,253063818322432002,466595746962916480,100147507201,5197,99991757645,470489036243871317,254561256246169603,465397811829670720,465397811833456320,411358272112320,21619520,462256115929920,1198007180518720,254561256246169603,484564774442099520,310564691640320003,6477120,898451374080000,465397811812897600]
def tc_h_0_0_p12_1 : List ℕ := [583094981009715201,3,348898616986329283,1038618433856640,79262421742400,411358265353878,163199907520,100060989142,172052285138,470549883494912000,1011577776526720,249589441920,3516045,898667399897283,259652447167572160,470489036267648320,26892902403,79622377976960,230683648850,470489050849792867,98884198403,5025,0,0,4160,0,0,242918707200,299555782657554,72015078720,244026266445,960723845125714,465397811831821440,415993784702080,599217170564480,360691020589120,24073920,470489063413658637,581597522879805120,116481921241920,0,0,470489050849792000,26892902403,0,0,465397811825356800,466595746962916480,959643980297600,465397811833456320,253063803699200001,485879479472346765,581737329917966051,60847268352003,0,0,1011549703611200,6464640,0,0,111874473996480,99998505938,254561222715997078,310625884245457571,1010325848077590,253063803699205714,581597522879784320,1015221259707200,60832653198720,112162439173778,235183104850,5714,484564792369903245,466296263171558101,72008616021,485463252985173645,581298039088471701,484681256337422421,332202194561536850,465398054640230403,60832645120001,139807096837782,100060980045,253063803716511702,581597522879784320,978361716176000,439650851136640,1010325848076483,253063803699209874,470489036302529920,253063837306675203,75953280,216025813122,249806337955,72043231075,898667382587520,1039194365892800,1014933297809600,242918707203,1010613813262034,466595746962650240,90283315202,299483791365787,470489054172467201,1061655645627200,116481925006720,898667382587520,1039194365892800,1014933297809600,242918707203,678929769636353554,98953420801,1038618427405342,23770240,116769885627200,243160986637,680726672384513942,100251340804,254561237365761558,242866790403,5729,484564802420941645,898595391283200,898695348428803,465397811831833920,299582727475201,1361571384763200,581298039088470080,960723851850880,58381440,711058037322880,489057059550924802,583094960069939203,242866790403,348898616969019520,116481925006720,361540288526038,716097429411520,898622249574401,310564691640320001,299582935142400,4397120,216008509074,484564789043713942,170944716801,677595180372186962,581737329917966051,677595180367888643,581709685260294433,254674335691776003,678895871804800,1015221297550720,412438193227840,677432354002227200,321572659203,1337742262286742,466595746965595520,678877924816000,58664320,139807101145920,484564808027956365,316554367525918080,98884198402,28000460800,348898616986329280,316554367527511360,72015066240,465397811773441057,466296263164833922,416181685691200,738702688268481,677132880269817920,216025807061,484564774455105298,242918707203,488158579968729280,315655916152137600,98884198402,299555842648917,680889469209497604,1038220069785603,61220608791680,91187521429,244026275538,484676676894924800,898484970726720,599211557068803,348982486800970880,310564691692249280,6780800,0,0,581298066130329600,316554367527563221,465397811812969485,60832645120002,26892904018,0,584891859149312000,417045584521280,353989860579430401,116481916928003,680726677922305557,162274611203,310564691640325714,581597522847835520,111136563204,287982495702,139807096846742,91200512850,14102,465397845380916754,83869867918720,675062382606422,678929755036890240,74654973952001,1061655642130211,116481925006720,288017113280,163780198414110,484564774455105298,242918707203,488158579968729280,315655916152137600,314858086402,411646230534427,487260128581969600,249667891203,348898616951709760,116481926358720,674846408718747,439650851136640,12483,898667352815565,79910338560000,314757485174580062,716313399780160,39528320,0,0,484564774437785600,354888292785673920,1,0,4160,0,112738369536000,469131457974068769,116508816561280,898667356048278,484564774479177600,415965708296323,216025804800,484564802628609630,1014933291016323,684081459201920,41075840,27100570445,12483,0,0,465397838925926400,116481920443200,599111565313554,60832645132483,299726658151958,0,0,384577507849600,24073920,74654973956161,583094956401153554,6464640,0,112090447872000,258155055045223963,99143782401,484564789043712000,6464640,0,60832645124161,489057059550926753,384793482037120,25405120,27100570637,12483,0,0,583094968878489600,898451380810880,488158608124928003,144041239680,468093192840500818,684061299209600,58685120,484564808027956365,258155028210718080,98884198402,679828206404520027,144023950722,329792501555712000,898667347968000,489655998925529283,230977843203,585490845802805142,61192601600000,316554386676737051,253063818703155203,466595746964318400,56534400,1011549703611200,61192608064640,331229092384154450,86995251203,0,0,71991296000,5269,0,0,242918707200,412582117385874,332427008426905600,4313920,0,0,470489050849792000,312062144204595203,75014934783360,62416453645522,105823744845,111874473998038,105598772365,5275,105823744845,259053494236161557,974546178299200,55523520,0,0,584891844577996800,332427008409600001,61192606238400,62416453645339,105823744845,1011549700110038,1038618435491520,898451380544640,216025817283,415965708302422]
def tc_h_0_0_p12_2 : List ℕ := [379394136401280,60832645120000,139807096846102,253063831699661837,466595746962916480,235183104001,5714,99991757645,898667399898837,484564808010649603,584891844581595200,898667347968001,581597522873049283,415965711803200,116769888593280,111874473997595,111874473998037,583094941795229760,487260128560029761,98953420801,5275,244043572045,484564792366389142,415965711803200,332427008433386880,242866790403,111874473998034,28007210275,470489036278490325,585490812108800001,117705768964161,470489036278490467,249581363203,1038258470926034,489655998897370240,144034523222,14713276257,60832645134435,716673351685778,1011549700104321,24036480,253063803723040960,74654980487360,439290888206098,1039194361296000,415965711803200,465397811831838080,348898643827302403,310564691665704320,299555782656001,253063803721443520,1039194364490880,244268544001,1038618427406051,489057031313032000,348898616994416320,170875494403,299726952359702,24073920,484564793478260557,898687889715200,581597522879572160,116508809830403,898451374081101,585490812160729283,259652447167838400,105598771203,254561222656001955,79910342133440,62416453645595,105823744845,235183105558,0,0,215973888000,581597542982145571,33694003203,898667399897283,60832653198720,112162439173778,1010325848077590,484564793482045120,489655998897638107,79910338574422,4161,105823745037,310564719640782435,313260066304307202,236134912003,116769882121938,249581365142,143982593554,1014933291022102,599183616603520,313260045835318400,329731674448384003,466595746964318400,26892902403,1010325852377920,1260351619080323,379394134500160,140742990481600,738774679566435,484564774478932160,440226779620160,485762709627332800,348898644934860803,465397811833435520,254635892339713110,470489279387545603,583095191445811203,465398054640230403,417045577732161,310625538908672000,28076430720,470489036278490467,249581363203,581737329917957714,60847268352003,898667399884800,489656032706048003,230977843203,440226775046101,6477120,254561240948020245,259652447164635200,440226778555200,660160190797120,58452160,0,0,83869859840000,140599001102421,898667399897280,253063837289369603,466296263171556480,465397811828892800,485762743383756803,581597522845220502,61192601614422,4161,308506932822,0,0,254561222656000000,253063818703155203,489655998899038400,244043571202,581597542982145618,26892902403,171983052804,1038258470926102,674270478352643,259652447165371520,440226778555200,465397811831838080,465397811825356800,69234883,0,0,317153335084851200,74654977488000,585490845941249635,249581363203,712065908745938,259652447165974720,440226778555200,484564774479198400,348898645004083202,465397811833435520,332501682592768850,253063803699200003,485879479472346765,581737329917966051,60847268352003,0,0,1011549703611200,6464640,0,0,111874473996480,99998505938,254561222715997078,310644601982417571,1010325848077590,253063803699214034,581597522879784320,416253676987200,60832653198720,139807096837782,235183104850,1010325848078034,439650844677714,465397811825360963,144040973443,79277043643200,327255645790,739710566401630,898667417198722,23840960,440226783172800,144024004800,470489036278490130,249581363203,1038258470926034,111281472640,144042589795,158695868257,99178407702,310564691640325787,79262426339200,416829603858910,79910348024000,1011549700109330,465397811833456320,898595356672003,116481916936322,960507871246110,25384320,310681173557252161,598995790849618,898682057728002,581597522879572160,163447134822403,678929774070101645,681325625370751067,258155028169640022,470489036248213837,583094941836372163,465397811833456323,299483815130243,1361355414090880,60832654563200,463263989766430,470489036247451520,249667891203,599039591325760,116481916932161,974330200078750,465397811833435520,111326924801,116769885627200,599111565313037,216029340800,1038258470926051,581597522844890240,1361571384763200,581597522845218880,978361716176000,60832645120000,470489054172468822,253063837306675203,489057031369558080,254561249618124801,465397811829974400,243126374403,14034,489057064898356237,898595398076480,581597522877433920,898667373373120,1010325906445440,144017203200,488158607922108818,258155028213681942,581597522877955085,583094941801740163,599111599923201,679828234387660802,163420248397120,254561256401921950,468991617326593920,484564774455091203,258155028213680000,105598771203,716097421322267,710842056708161,680726657778593923,74654973952001,216025804800,249581364365,139807096845537,316554367484831314,9409920,72025917074,485762724209153942,177590067201,310681461522441377,39154677120,470489036278490130,244043571202,898451374094422,488158608124928003,234213990403,411358265354262,1198184754881920,463159161845120,249589441920,72008602450,116481916944640,1015221256202582,1198151199323520,661024084223360,348898616990651520,100199424004,762387824645718,485762709620531200,253063821731635202,489655998899038400,465397838666342403,215973888003,62056497166422,170944718354,677432336056321554,72808320,216029340800,61192601613539,61480566793366,164299367565,9374,0,1010325848064000,0,254561222656000000,234213990402,416829603857699,1061295695096000,485762709627262080,738774684398400,116769882112000,585490826732033187,172277248001,411358265358102,1010325857507200,139807096832000,466595764884788062,177590067203,253063803699201554,44054400,85453675099520,105823744845,1015221256201955,710842063168640,1197935165456642,711130021900483,8322,0,1010325848064000,255759157859587200]
def tc_h_0_0_p12_3 : List ℕ := [83869869249920,13654,0,960507874768000,488158579990868800,170944716801,116481916942102,581597542982146262,143982592003,62056497166034,244182017618,215973889942,258155061759795200,1010613817561920,465397811816129920,69234883,898667417202883,0,215973888000,75302895629330,660448149514582,710842066147200,0,0,675206368720000,74654977467200,1039194357778198,484564774480475520,485762709627066560,679828206410970240,215973888002,76238782473874,484564808252929955,470489036267972800,348898616989902720,100199424004,116481916942038,116769882122582,105598772365,10590,355487288414003200,4,0,0,259652447164572800,440226778555200,485762709627332800,348898644934860803,465397811833435520,253063824240947202,489655998899038400,244043571202,242866791954,581597522821120000,72808320,0,0,660160184320000,74654978336640,1038258470926038,468991617311102080,98884198402,62056497166430,242936013965,254673097129994262,978379663164800,74654973952000,72015128640,465397811773441057,581597522873045122,415965711803200,312062110638212480,470651919683380237,1038292078387203,680889541218099204,1038285433036801,61219792233600,163196123030,100060989142,172052285138,310625538908672000,1011577776526720,249589441920,3516045,0,253063803699200000,465397811831892160,0,0,898451374080000,485879191509312640,581709685260293778,253138818629640323,1010325848077330,253063803699209874,74654980699520,139807096846051,327300813645,711130021893793,465397811829691520,465397838925926403,469890068695769282,58443843,255119156771,469890068643841942,299589390131203,4397120,216008509074,484564789043713942,170944716801,111136564242,462328102930582,61192609678720,416253673481430,485762709609973120,253063803699200002,581597522879784320,416253676987200,60832653198720,738774679557782,465397811829753920,469890068702221440,485762881638195201,310564691640320003,581737329922267085,898682057728000,485762709627045760,299503957230400,6477120,353989859679540245,74654978881600,234058241557,711921926158034,353989841428645760,100251340802,898667347969618,111874473996483,162066945557,411358265353886,598967589450880,484564774455099522,353989841428912000,581597549921689602,316554367527563222,581597522877955085,465397811814565763,60832645120002,26892904022,1010325848072322,253063830592102403,117561794492480,353989860596737633,243074457603,139807101145920,255309517965,738774679565537,72015066240,310564691640326427,163420246501197,216029340800,1015221256201891,59995520,117345812492483,974330200078110,465397811816129920,679092959281170910,581761303019526430,310644961935364163,1011549700101205,716097421321891,1038618427406107,299483791374427,329815543200665601,1061910857225920,983565251360640,711706012251520,299483832435840,253063803716509761,111874483427200,583993426897922270,983545090299200,299483849791360,1061871620580160,581597522877421440,98884198402,898523417298907,348977879351296000,112162439169101,314757485174579200,62056501769600,332427035371725901,243974348803,416253673481874,353989841428658240,171983052801,100147508754,5275,353989868332340237,75230909249600,412438134797537,466296263171556480,898667399884800,112162439180483,416253673481430,465397811814782080,469890068667913920,465397811773440001,898667406361920,354888313216819203,99991756801,599111565313557,488158579951419522,164437811202,100147508822,488158607917260800,144017211522,236481025950,112090447877778,299555799965760,105685299201,112954343429275,584133227210958427,898682057728000,485762709627045760,466296263147520001,898682057728001,485762709627045760,354073726164787203,243974348800,299733511169101,243074457603,412222160905938,253063803740338240,599111565312002,253063803738208320,1010325856176000,99091865603,374138765317787,583993393177430080,310564691664393920,299555782656001,310564691661211520,1010541830064000,171083161603,1039050375173787,1011189803611520,170875494402,79277043643200,465397845526109470,117345819212434,599111606404480,216032269440,5714,599138527438357,216032269440,485842619932593554,354050694487860310,468991860344217603,100147507201,140383031513920,465397845519361101,79910345340800,412222160909662,72008601600,488158607923726994,465397811808059520,584105267625996483,79289368192320,465397845527461467,310626748141009554,1010325848077662,71991301726,484564808166401618,60832653232000,353989856097281950,99091865603,253063803699206113,111874480731520,465397811808059520,111874473996483,489057065088717645,85093718665280,711921926157590,105685299201,79280367117120,959643975681950,171083161603,466408353603505622,584133593899316301,299555787273600,74654973952000,310564725386241558,313260060679987203,230597120002,738774679566098,583993393176053120,26892902402,249581363203,1011189743625938,1259991662604483,312062110636082560,711130028352640,583993393175770240,60832645120000,739350609925714,1259991662604482,61192606180160,172190721618,1038258470926046,79262423626880,1038258470926038,468991617311102080,98884198402,310649785356811550,1011189743629662,716097421321886,51922587,679828225445513101,258155028213681942,581597522877955085,465397811814565763,60832645120002,679828233280104670,332427042155520004,468991617326593920,100147507201,465397811790749760,112090457315200,140383027218910,230891316754,299483791365714,583993393169309761,60832653232000,679828233280104670,92446515201,463120007173726,25405120,466296302431233037,583993393230665600,983545090569600,487260128583845760,3]
def TR_h_0_0_p12 : List ℕ := [tc_h_0_0_p12_0,tc_h_0_0_p12_1,tc_h_0_0_p12_2,tc_h_0_0_p12_3].flatten
def TR_h_0_0_p13 : List ℕ := [1]
def tc_h_0_0_p14_0 : List ℕ := [677595180367888640,581709685260293790,1360779477008643,299771773853760,327335424001,712065908749590,24053120,299555851882561,61192611064000,712065908749590,581597522879784320,898667347968003,1061295690478400,677432336112621440,242866790402,898451374094422,677432356217344003,230891315203,411358265354582,1337742270371520,79910338576643,348898616986329284,1014933291008000,308126208003,898556972852301,58647680,898667399888964,1014933299086720,170944716803,659800227849942,117129842107200,5714,581597522873042531,74654977537920,466595746990810898,244043571202,374138765317729,1010541826265920,485762709625377600,299555782656001,973106351617920,412582117376000,258155061759795203,1014933295321920,170944716803,1011405717518102,1014933299086720,314927308803,170944717846,659800227849942,116769885627200,112954343438034,177590068365,60832645129165,465397839929652822,89937203201,1037,0,72008601600,1046,0,439290892505920,898695348428801,56763200,215997728960,310564706557749142,216032535680,715737464841878,253063803737326400,469890068702221440,348898616993064320,348898616994416320,308126208003,249581365462,898451374094098,1061295685648643,898667425269120,329731654363063680,172052275202,9165,898695417652045,585490845716275203,716673351692483,487260128563540800,253063803699200001,581597522879784320,116481923658880,466595746990811235,973106354567360,489057031314650240,465397811831833920,411358272112320,74654973952000,139807096846742,898757285172818,470489063188684803,485762709624845120,99143782403,5197,898706493236237,484564808027955203,411646230540483,487260128581645120,466296290092339203,329731654287360003,1010325856142720,164143616003,112090447877714,416253673482582,116481916928000,13517,255119156237,310564719640782742,466595746990809284,673622563207360,469890068702504320,255119155201,216025823382,1277845504005718,711130031297920,253063803740558720,41358720,162844315067200,243974350418,485762724209152000,484564808027955203,1039194364490880,470489063188684803,465397811829670720,585490845716275203,716673351692483,485762709658657600,465397811831838080,469890068702221440,738774684398400,715737468347200,1039194357760000,172277248003,116769882129485,462328102922262,489057031314953920,60832645120000,299589390132822,216033937600,1635,0,0,75302895616000,0,0,355487260344320000,661384036364483,254561222711469440,982969160430400,215997658240,485762724209152000,484564808027955203,1039194364490880,470489063188684803,465397811829670720,583094968670822403,487260155435622403,310564691664090240,74654973952000,299589390133462,348898616986329284,75302895616000,898682057728000,973754274101440,255759157859587200,683485369070400,0,0,465397830013542402,3,0,144017211520,0,0,216025822994,959931940873878,162844315088000,236290663565,0,898451374080000,0,898667347968000,313260045814489284,470489050936320003,465397826552422402,183266304002,0,1197935165440000,1010613813260483,761811897808000,83869863392640,762387824649494,0,0,0,898687889715200,255759157859657920,465397838666342403,3,0,0,1010325848064000,164299366403,51922514,1061295689945920,116481925006720,216025822477,310564718827419158,172052275202,9165,244043572045,249806337942,243974350418,959284019209955,1010325854528640,1015221262719040,74654973952000,898694240872342,677432336113083200,98884198402,898695348428800,310564691662472000,581597561966387204,183127859201,140167053326107,14427,348898616986330834,249581363204,411358265354582,235191203520,287965198098,1337742262286742,466595746965595520,581597561966387204,163191808004,116481916933782,9942,255119156045,677432350679553942,314927308801,177590068822,416613629957217,60832645120000,139807096846742,111136564045,116769882130198,254561237365761942,98884198403,677432350679552000,299582727475201,1061295689147200,485762709663216960,116481925006720,111874473997345,485762737655603200,72016680320,255119156045,253063803716511702,466595746965595520,960723848656000,1038618433856640,117129845056640,5714,255119156237,462328102930582,677432336132023680,61192609678720,1015221256201430,23832640,462328109642880,1198007180518720,581298039091086720,581597561966387204,379394136650880,58647680,162844318282880,327110452365,675062382606422,6464640,581597561966388237,677432336125546561,299589390131203,111136563204,332427023119361558,58664320,139807104910720,484564813565748365,316554367528846720,98884198402,677432354002227200,484564808027955203,466595746965595520,581597561966387204,158900019201,140167053326107,14427,484564813565748365,581597522899752320,158900019203,439650844677714,116769923454080,144051824342,585551659377152000,416004862965120,1198184753604800,299483867329920,299589615104001,75230911121600,412582117389330,72008601600,489655998890911715,959643980617920,581597522879572160,242866790403,111874473998422,144034527382,158695868257,99178408342,310564691640325787,140742990410880,1315640934405778,72008601600,489655998890911715,959643980617920,581597522879572160,314858086403,299555799965760,72012915520,254561250812212835,243160985603,140167053326422,254561241865217942,243160985603,411358265358427,24098880,111136564045,677432350679553942,321572659201,254561256263476822,56534400,1061295689147200,60832653198720,1310097604614422,139807103579520,235183104850]
def tc_h_0_0_p14_1 : List ℕ := [111874473998034,310681489592115200,299522943374720,254561243197747201,243160985603,111874473998422,299555842653462,140757610427200,111336336982,254561222715997155,485762709585920000,74160320,0,0,959643975680000,60832648726720,716673351686115,484564774479144320,1038258475758400,72015066240,1314705047560320,581597522879767680,312062110631743683,234075545604,585490826732032867,242936012801,215973889554,144034522834,17699,0,0,310564706350080000,140742990481600,738774679566435,484564774478932160,236515635202,585490826732032867,172277248001,116481916942102,249581364365,310626964114897554,13590,485762727538576342,581597522879574422,72008615634,676234434726844045,466595746965581142,470550228828174422,332501678093312850,465398054640230403,116769882112003,139807096846742,466296302292788822,72008605761,111136564045,332427023119361558,242866790403,1198034049652434,898667373373120,710842115085440,585490826732032000,100199424004,1314705047570275,299627808563200,299642397184001,258155028231006400,99178393603,299555817275520,462328106427200,61192611064000,1011549700109342,465397811833435520,249581363203,177590068754,416253673481377,24073920,116481916932161,585490826732033630,316259840001,299555817275520,462328106427200,61192611064000,1011549700109342,465397811833435520,581597550890803204,86908723201,1038618427406051,489057031314650240,116769882112000,17945908822,72008609922,230891316050,1038258470926051,439290894656640,680726672384512001,111326924804,259053494236161635,485762709585920003,74654980699520,439290888206051,680726672384512001,111326924804,254561237365761558,242866790403,1010325848078049,139807096832000,484564774455101462,316554367528892480,583094975385395203,242866790403,484564774455099520,581597522897123200,230891315203,140167053318102,465397811790755547,17318082,584891844530393920,76094799876161,74683233999062,100208836182,288025176917,581597562156767702,484625967022092484,332501682592768850,243974348803,1061295692167360,116481925002560,1310025613318422,139807106241920,163191808850,116481916933781,117561786377942,440082792462034,1015149306238080,440082852489280,677432354002227200,321572659201,1337742262278422,139807106241920,235183104850,677432354002227200,321572659203,1310097604614422,139807106241920,163191808850,116481916933782,9942,255119156045,677432350679553942,314927308801,177590068822,111874473997522,412438134798034,58664320,162844315865920,327110452365,974546173966422,465397811817461120,74654973952000,216025804800,255119156365,162844311565537,316554367484831314,9409920,581597522855741074,462328106427200,711130021892161,677432336095328320,162883456820237,61192601604161,712065908749590,581597522879784320,898667347968003,1061295690478400,677432336112621440,581597549714022402,1198007174056022,463159161845120,249587844480,72008602450,116481916944640,1015221256202582,1198151199323520,661024084223360,348898616990651520,100199424004,762387824645718,485762709620531200,253063821731635202,489655998899038400,465397838666342403,215973888003,62056497166422,170944718354,677432336056321554,72808320,216029340800,61192601613539,61480566793366,164299367565,9374,0,1010325848064000,0,254561222656000000,234213990402,416829603857699,1061295695096000,485762709627262080,738774684398400,116769882112000,585490826732033187,172277248001,411358265358102,1010325857507200,139807096832000,466595764884788062,177590067203,253063803699201554,44054400,85453675099520,105823744845,1015221256201955,710842063168640,1197935165456642,711130021900483,8322,0,1010325848064000,255759157859587200,83869869249920,13654,0,960507874768000,488158579990868800,170944716801,116481916942102,581597542982146262,143982592003,62056497166034,244182017618,215973889942,258155061759795200,1010613817561920,465397811816129920,69234883,898667417202883,0,215973888000,75302895629330,660448149514582,710842066147200,0,0,675206368720000,74654977467200,1039194357778198,484564774480475520,485762709627066560,679828206410970240,215973888002,76238782473874,484564808252929955,470489036267972800,348898616989902720,100199424004,116481916942038,116769882122582,105598772365,10590,355487288414003200,4,0,0,259652447164572800,440226778555200,485762709627332800,348898644934860803,465397811833435520,253063824240947202,489655998899038400,244043571202,242866791954,581597522821120000,72808320,0,0,660160184320000,74654978336640,1038258470926038,468991617311102080,98884198402,62056497166430,242936013965,254673097129994262,978379663164800,74654973952000,72015128640,465397811773441057,581597522873045122,462040141243200,711130021892161,677432354006561920,581597522879574422,1198007174055634,463159161845120,249587844480,332427023125896210,485762709625149837,484564774444533122,41358722,74683050382720,243170397142,253063803757583382,677594892410821645,72008608018,144042589155,230687164242,170875508434,116769888859520,243160986637,680726672384513942,299595118284804,172277248001,1010325848077522,710842063231040,1011405717516483,470489036226574049,581597522882446720,1011405717504000,72016680320,465397811773441057,581597522873045122,462040141243200,711130021892161,162844315886720,299555799967317,111136563204,332427023119361558,485762737655603202,171983052801,677432364126003200,485762743193395203,112090457281920,299594927924045,489655998890909761,234265907202,242866791954,485762881638196769,581597522821120003]
def tc_h_0_0_p14_2 : List ℕ := [677572143157467862,254561222673309760,468991617326593920,348898645004083202,677595180374604045,348974711734286753,1061295685645662,710842056713886,485762737655603200,598967589184640,465397811790749762,465397811828942720,163636219323200,299595118286354,983545090569600,58431360,348898650541877142,316554367528892480,177590067203,72060524114,484639447340339200,416868758517120,1198184753284480,163204346664320,72043231382,90079962782,171169704342,244130109147,105685313627,1315280982233920,466595746962966400,299555782656004,681325625361309764,978361716176000,485762709627066560,249581363203,348898616986329280,315655916154766720,183127859203,299483791378194,310564691657629761,1361715363844161,470489036282861440,244043571202,140167053326422,361540288518102,487260128583866560,249667891203,348898616951709760,581597522896823680,234213990403,111874473994262,216025810907,484648664441344000,1338357347317120,299483868661120,98953420801,236429108050,416253673481886,72008601600,61192601605717,711705952269662,258155028210984320,677432336113155085,465397811814565763,60832645120002,488158606809704350,316034867204,299555817275520,465397811814532480,465397811828942720,599111565312001,112090447876161,258155055045223958,332427035302502403,468991617326593920,100147507201,465397811790749760,112090454652800,598967582738587,466296263164829762,111874480465280,1309809639437342,111874480731520,411358265357342,8124480,465397839843124822,299627808563200,258155055045222401,299582675558403,163636219323200,353989880723150354,469890068700686400,105685299201,140383031513920,321659188757,466296263164829760,353989856097280001,171083161603,299483791378262,466595746956189761,315655949787443201,170927411203,353989860596737622,171083161603,348898616934414107,581597522896823680,230891315203,411358265354262,8099520]
def TR_h_0_0_p14 : List ℕ := [tc_h_0_0_p14_0,tc_h_0_0_p14_1,tc_h_0_0_p14_2].flatten
def tc_h_0_0_p15_0 : List ℕ := [299555799965761,599039625938905,598967617339522,61207229229120,470489036261175362,24036480,253063803723040960,676234400949332160,105685299203,415965708293010,415965708292163,1039194357760000,415965711803200,74654980433280,99178395218,243160986445,977713790994582,465397811831821440,27048652801,681325664420044804,329731654365975680,60832645120000,412006187014115,116985862730880,1338102218766107,465397811829728960,329731681180262403,162556349883200,1010325848078038,676234400949261440,411358270190400,715449499652163,24098880,253063803759249600,489655998897636480,235027353604,417045577733778,21619520,116481920443200,489655998890920035,384937459716161,243160985603,83869859854427,982321233934427,489655998897370240,89937203201,355487260361629760,412582117388481,60832651850880,676234429047093458,465397811834820800,680726677922304003,1197935171917120,1361715373233280,162556350948160,585490826732032000,316259840001,99991757851,117129838597793,111874473998427,111874473998753,676234415514113101,348898616995780800,170875494403,299726952360342,415965735028480,100147507201,299555787273600,677432336090931200,676234400949527680,898694240870403,334223925867520002,973754273232000,679229238826632000,329731654287360001,466595746964318400,315965644803,411358265357526,79262423697600,242936014428,299555782657554,310564691640320001,489655998899038400,973106354762880,465397811832087680,299584077312001,332427028951347201,974186221835840,715449504494400,676234400952206720,111874482075200,583394453742798425,26892902403,117201834201920,310564730716367075,313260066304307202,348898616990693120,183058636803,348898644934863062,23770240,440226779353920,116481923729600,1014933291021517,679229238828250240,244268544001,310564691640321554,599183614989440,79910342166720,329731669291316316,170875494403,243974350371,417189560326418,25438400,585490840403456001,116769890244800,977713790994194,163780205130880,172156109901,243974351062,465397831934466258,111240396801,585490831162265600,28294656001,440226779353920,116481923729600,85453668361357,982321233933526,485762709627262080,1038258478990720,329731654363047040,243974348803,117705768965714,681325653517517901,79937231462403,230687962770,99178407651,310564719640786578,162556350948164,978361717577920,484564774444320960,242866790403,1315065013426834,1197974241485901,487260128560029761,470489036283094400,243974348801,676346275364878034,898694319556800,1010325906445440,411358323725440,26761280,677432354005743245,85453668354262,412582117389330,465397811832087680,466296290040422403,677432336125556437,1310097614063684,299498501120003,677432336056320001,74160320,1015653210728000,254561222711523520,484564789199462402,384001577710400,0,0,86874112001,111874473997660,677432336056320850,16643,0,259652447161036800,353390888687616004,677432336094467200,348898656010444803,465397811831821440,302969139203,183352833628,162556346382742,465397831934465618,111240396801,585490826732032000,316259840001,0,0,215973888000,411358265358098,465397811832158400,676234400960102400,484564813565747202,898694240870403,162084249604,287965185042,216025814166,288017114147,1061295685641372,257556060645287040,465397811830265600,302969139203,98953422428,585490826732032000,314927308801,973754269714258,679229238828250240,244268544001,299555782657554,111240396801,72008607395,85453668361372,1260351619085330,140239051380480,761523929102098,140023080129920,111874473998034,1010325848076480,898451374096643,317153353376870403,242866790403,674270478349330,415965711840640,0,0,90196787201,76238782473180,898667347968850,4,0,216025813120,1273670008850194,959643979257600,676234400949261440,315152281602,1015653203986915,676234400949261440,484564801607577602,100285952001,489656016819507200,1039194365892800,75687040,0,0,484564774472396800,177815040001,1260351619085667,1062231579252480,677432336100324480,83869866570880,5714,105823744845,72008607395,898687889715200,254561222711523520,348898631713382402,465397811830240640,243974348803,462760050693714,465397811832158400,332501682592768850,253063803699200003,677595180372186765,465537978826766051,1360491511824643,898766301391058,61219792233600,91204827030,99991762578,253063803716509760,677594892410821645,581709685260294418,310681489592115203,1011588852110720,1198178040309120,484564774424831360,1039194362073920,470489056387584003,253063803738125120,253063823860224003,581597522879784320,978388605542403,411358323725440,462760050692164,412006187013778,1010325848076483,253063803699214034,583094941839246720,162844315067200,162844311570197,332427023119361558,99991756801,299483791365793,253063803716509761,466595746965595520,1061295692379520,116769890190720,321572661462,411358265357526,468093165922420480,98884198403,244233938593,98884212434,72043218517,307018667085,39085456348,235183105045,415965708293731,72060518400,332427028951349475,99178393603,1010325848078098,465397811831821440,681325652236902403,216025818838,599210449524434,253139898499080320,1011549700105170,440226775045731,416613629957778,254561241865216000,99178393603,679828224333108818,163420248688320,681325664627713101,242866790403,598967582734034,216008507523,411358265357342,79262423676800,299483791366430,310626748137476161,1011549700101205,416829603845731,329731960198452830,599111574755200,978361716176000,488158579940640960,242918707203,1258767820004754,679945447500801101,898694319556800,1010541880345920,411358323725440,258155028169629760,99178393601,679828224333108830,163420246500160,681325664627712845,242918707203,599039591325760,315655916145360961]
def tc_h_0_0_p15_1 : List ℕ := [98884198403,679828225440667230,680726684654182403,60832645120001,17945908827,61192601608322,412582117389590,466296263206217600,466296290040422403,327300812804,254561249618127073,56534400,117129842107200,243160986637,1361571381266587,112162448623680,91200512850,299483791365778,680726672384512001,111326924804,485762737655604758,1011549704409920,313260045839861120,242866790403,140742983685729,1010973769733790,469890068702221440,244233932801,14034,314910004237,216008509793,411358265357537,411574246012800,329731956875776003,163448424880000,679828225440683341,599111599939840,235183104004,416829603845731,677432336125542400,144026667200,235183104850,1015797186565731,465397811831833920,242936012803,466759527146724754,1010325848076483,598967582734034,348960673431564482,1010325848077662,416829603845726,411574239238110,599111599931520,983545089488000,583993393175820160,163420246233920,253063842982913557,1277197591779200,679940408110081101,216008499203,411358265357342,466296263171606400,762387829220160,487559684342691547,710842098087682,299555799969923,258155028169625601,299555787004237,484564801607577601,486661160960000002,487260143165952001,255101849603,374714695689874,299699789284480,485762709609968960,33659392001,681325664471961604,329731654365988160,466296263208867520,74654978532160,242936015061,1010541821966037,83869869245760,72043218514,415965708293790,582495974221936320,158605824002,465397851057153627,677132852334182400,329731654366046400,163204277437760,112090447886750,677132870210868301,348898616995780800,98936115203,299726952360342,416829627926400,487260300681523202,329731960198451202,677295735704473604,332427023119360000,99178393603,1015581212681950,466296263205913920,898694319556800,466296506066227203,71991300163,90079962782,99178407651,172190725790,310564719796541147,163420246500164,978361716176000,488158579940640960,244130099202,898451374094037,1061295685648643,677432336112621440,183231692801,1277197591780754,1197974449153101,287982493761,412582117389590,487559612375472000,242936012803,466759527146724757,1010541821964483,299483791374037,348974495760396481,1010325848077662,416829603845726,710842056714270,299555799965760,983545090299200,583993393175820160,163420245435200,310564730924033554,1277197591779200,679940408110081101,215991193603,411358265357534,465397811814832000,462904037860160,6433]
def TR_h_0_0_p15 : List ℕ := [tc_h_0_0_p15_0,tc_h_0_0_p15_1].flatten
def tc_h_0_0_p16_0 : List ℕ := [17945907200,288017113280,974546173966742,679229238831195520,72015066240,679229277949748257,710842056704000,314910003202,170944719062,462328102921377,677432354011662080,61192601602262,412582117389590,487260128584112000,242918707203,288017113280,974330200078742,679229238831195520,466296290040422402,677432336125556437,1310097614063684,299498501120003,287965184001,1011549700112640,163420250023680,116481916933010,415965708294428,487559612375197440,465397850849484802,310564691640320003,258155028212340480,171048550401,677432364056782354,287965184002,1061295685641948,116985862464640,162844311569750,415965708293718,416829610587520,468991617329768000,898694240870403,18101657604,599201658265604,348898616990651520,315056948579954883,44021120,158865408004,111874473998742,307174401187,348898616986330134,466595786084147204,243074457603,162844311570194,158865409180,144034517120,61912514578902,111874473998755,898451374094034,1360779477004483,465397811812960000,312062110635317120,308126208003,98953423062,416829603856640,484564774496183680,90092953604,10590,105823744845,715737464841955,465397811829691520,58381440,1010613819712640,258155028212315520,679229265697382402,99991756801,172156110745,761811894280320,487559612407637120,679229238831249600,465397838666342403,215973888003,1259991662606742,679229238828266880,26892902402,462760050692161,582495974219236480,315056948528029761,661024083408000,348898616989832000,583394464714547204,58647680,243160985604,679229238821791708,99991756801,674702426117724,676234400932263680,58381440,439722844059200,258155028210743040,677432362949222402,215973888002,1061295685641948,484564774444250240,416829603844161,253063803741902400,466595786084147204,582496001295769603,716169419072640,679229238821785600,308506931202,183352833628,111874473998742,299483791374034,258155028213671680,249685196804,111874473994582,258155067297587200,254561222656000004,317153335105742720,313260060472320003,255759157862782080,384001577710400,959643975680000,234300518403,674846408713170,0,0,58381440,0,90196787200,683917312005020,38995840,1015653210728000,255759157859657920,230856704001,242866791954,466595773831782400,90092953603,111874473993372,677432336056320850,16643,317153335102170130,158692352003,9374,0,1010325848064000,0,143982592000,1274173947917534,84949733656320,255119156050,974186217488640,254561222730131200,144043902080,711561969677534,676234400929068800,58381440,0,598967582728320,257556060630926720,170875494403,1198165849089054,317153335105709440,466595765144371204,348898644034969603,41075840,288026510720,183352832860,111874473998742,242866791260,1198190284595200,677432336112613120,170875494402,1274173947917534,163780207809920,1197935165454742,681325625402452160,86701056004,111240398418,711561969669778,676234400934934400,58381440,140239048921920,86908724754,111874473993884,598967582729938,679828206448526720,170875494403,162844311569694,116481916933718,416253673477790,468991617329768000,111874478830400,1197935165446428,681325625368086400,254561222656000004,974690156556483,674270481872000,83869863392640,674846408713494,0,0,58381440,0,415965708300480,44054400,440226778555200,116769888913600,1015221256201507,1010325854528640,74654973952000,258155061759796758,177590067203,415965708293714,42702400,1283388843201920,762747787892480,679229238831195520,679828233280102403,58381440,1259991672001920,677432336114718080,183231692801,287965185554,9948,308506933462,183352833628,1061727633414422,710842063168640,1197935165456642,466595746994382720,34619522,1015653210728000,255759157859657920,230856704001,242866791954,61480566793170,348898656079668818,22189440,466595746990809284,34619522,0,465397811773440000,230683648003,0,257556060586905600,353390873831540480,254561222656000003,465397811811637120,92308070403,14709761180,69230722,466595746990809284,34619522,0,465397811773440000,230683648003,0,216025804800,660880097297805,1061295685632000,681325640226816004,255119155202,314858087954,254561243076610262,287965184002,1061295685641180,85453674816640,959931940881750,308126208003,242936015062,1197935165454046,353390873863252160,599126275072004,112594386956483,158865408845,242866792658,0,162844311552000,242866791565,144034521280,983401103378194,960507880641920,677432336130388800,41092480,172156108804,111874473998742,307174401625,98953423062,116769882117778,1038474444805790,58431360,243160985604,487559626957313948,465397850849484802,86701056004,116481916933778,1011045761030428,83869859840000,1010325848074268,468392649707931520,162844318282880,98884199565,1197935165445778,466595746962966400,762387828155200,60832645120000,117705768966115,164524340822,111874473998102,1197935165458194,711130021900483,8322,0,1010325848064000,255759157859587200,83869869249920,13654,0,243974348803,488158607917260800,242866790402,139807096845342,1038474444805790,465397811808051200,302882611203,462328102926038,898451380860800,162844311552000,1010613813265502,679229238831195520,898694240870402,898667347968004,234300518404,466595773831782400,90092953603,1010325848073372,313260045818012800,761811901002880,20858240,898667417202883,0,215973888000,163420241929170,9874,0,315056948528025600,257556060596340480,465397839946956802,317153335050240002]
def tc_h_0_0_p16_1 : List ℕ := [898667404290240,255759157862515840,254561237538816001,1198151191244800,1198151191244800,12483,0,158692352003,170875496670,0,898451374080000,230597120002,1198190284595200,677432336112613120,314858086402,162844311569692,1010325848077330,74654973952000,1311033491473692,898667403420800,230597120002,0,257556060604211200,676234400931955840,41146560,242866790403,712065908745180,1198151194760000,216029357440,1310097604626206,111874483393920,598967582729180,1309809639436483,681325625416800000,317153362237337602,302588416002,1061295685650198,58381440,1338174214361920,58452160,140239048921920,86908724754,1309809639433884,484564774441321600,679229265870438401,171983052801,170875496028,470489064227023058,215973888002,716169412622034,468991617328212160,302588416002,462328102930198,582495974219236480,488158607986483201,105650688001,466595764884787200,249806336004,466595764884787200,960507879310720,465397811816129920,898667347968004,51929284,0,959643975692480,761811898623360,679828206425363840,41075840,0,215973888000,163420241925778,9874,484564808252929955,465397811832158400,162309222402,105823745622,487559639226984018,215973888002,1274173947913874,681325625419994880,99178393602,230891317155,162844311569805,1197935165454038,583394425627732160,254561222673309761,679229266804940801,99991756801,716169412617884,1010325857457280,83869859840000,310564691640321948,111874482087680,61192601617502,0,0,143982592000,412078178309214,583993393176036480,170875494402,361540288526046,465397811814557440,761811901002880,487559612385996800,255119155202,287965185554,1061295685641948,116985862464640,61480566801750,332427028951347200,898682126950404,257556060643668800,255119155202,162844311570194,112738369549660,1281805025293342,411646239937920,485762709609956480,582495974219286400,171083161603,162844311569485,415965708293718,416829610587520,468991617329768000,411358270190400,488158579986022400,299582744780801,898739339264001,242936012803,183127860050,351593991217664854,183266304002,898687889715200,3606720,0,0,959931940872320,1010325854528640,1010325848064000,0,0,898451374080000,465397811812935040,99991756803,10590,105823744845,253063803699201635,489655998899038400,1283388840539520,0,0,0,661384036365330,484564774479144320,1038258478990720,355487260385395840,244043571202,242866791954,466595767099904000,74654973952000,258155061759796758,4,0,0,315655916131587200,249581363203,711705952265938,583993393175770240,230891315203,111874473994262,415965708294428,716169420699200,0,308506933462,487559640455680000,230977843203,61480566793170,351593991217665618,1,0,361396305924160,465397811830265600,3536000,69237142,0,215973888000,61912514577507,158692353180,162556346382742,242866791565,1260351619086034,762747787892480,676234400952206720,83869866570880,462760050693714,60832645120000,1315640934406115,0,0,898451374080000,465397811832087680,244268544001,1283388833801874,762747787892480,679229238831195520,465397838666342403,3,1259991672001920,111874473984000,959643975694038,715449503999360,20858240,0,71991296000,660880097285212,465397811812435840,3536000,69237142,0,143982592000,75734843409694,1061295685645330,0,0,598967582720000,465397811814565760,315655916131628800,242936012804,14742,321676493837,415965708293010,583993393175811840,171083161602,171983054354,462760050693726,74654973952000,18198,0,0,415965708300480,465397811816163200,177728512001,255257601554,1010613813265502,679229238831195520,61219494502402,235187419030,17945907200,316554367484831329,9434880,216008509074,162556346386587,374498721801878,677432354011662080,583094941836374422,677432336125556434,1310097614063684,254674335691776003,379412080444800,415965732324480,1198007174041600,463159161845120,249587844480,412438134785037,18292019201,898595397747840,60832653198720,72008608018,310639706570761878,1011588854773120,1198178040309120,484564774424831360,898667421504320,113098330862400,484564774420481037,310564706557747203,470489056387584003,738774679564481,253063803737326400,465397839843123202,236134912003,677432354002228365,177590067203,715737464841165,1039194357760000,1014933297738880,253063803740612800,1015221259707200,465397811833435520,469890068702221440,715449499653270,715737464841942,9942,676234434726844045,299555809357142,249588164800,485762727538576342,581597522879574422,312062110631745234,465397811828893645,41075843,327300813645,72008608033,485762737655604835,1011549704409920,312062110639809920,242866790403,898622249575969,469890311770214403,462760050704641,415965708293790,412006187012162,716097421320323,1198107321550427,253063803699200002,677595180372186765,465537978826766051,1360491511824643,898766301391058,254622073333555202,484564885660876801,465398054640230403,60832645120002,470489054172468827,321659187203,163636215826913,374498721801878,465397811833489600,465397838925926403,469890068695769282,58443843,255119156771,469890068643841947,299589476659203,163276263725120,599138458214400,321659187203,170944719058,163276259333202,314910005462,254561249618127062,484564774442403200,484564774420480001,466296263174235520,113098326020161,1337670270990742,139807106241920,91200512850,116697890825938,117561786377942]
def tc_h_0_0_p16_2 : List ℕ := [440082792462034,299555799961600,462328102928641,113098332497280,139807096846742,299582935142400,316554401074995203,111874473984000,299594858701645,599138527436801,177590067203,581597561966388242,90092953604,116769882121938,9942,299594927924045,489655998890909761,1061295692379520,116769890190720,177590069462,111874473997537,112954343438034,415965708294428,487260128583833280,716169419376320,60832645120000,140167053326742,466296302292788045,466595786084147204,90283315202,111874473998748,412438134798034,74654973952000,72016726080,489057070436148257,488321463373620237,1038213424435201,680726984871731204,216051189120,332427023126091730,484564774477015437,113098326016003,139735105550742,111136564818,162844311570197,332427023119361942,100043673602,172052276818,242866792033,715449499654113,1198107217716821,489057203533516802,898667389043840,440082852489280,677432364056780800,26944819201,466296263172950080,76094799876161,677432364316367062,677432336133616960,61192609678720,415965708301590,116697897546880,117561786377942,140599001102034,244130109147,310648579446067200,39154677120,236429108050,739350609925726,677432336132310720,316554367528892484,677432336113155085,679229238828300163,465397811816163201,60832645120002,26892904027,111874473992322,411358265357342,680726657837283200,332427047745228804,468991617326593920,249719808001,1310025617625920,316554367528892480,98884198403,111874473993950]
def TR_h_0_0_p16 : List ℕ := [tc_h_0_0_p16_0,tc_h_0_0_p16_1,tc_h_0_0_p16_2].flatten
def tc_h_0_0_p17_0 : List ℕ := [299699789030721,677432643074987341,287974629462,412582117389590,487559612375472000,299771756544001,61192611064000,412582117389590,487260128584112000,242918707203,288017113280,974330200078742,679229238831195520,242866790402,898451374094038,216025821443,462328102925342,465397811817486080,466707936322867201,898667399897283,258155028204236803,299699770166285,484564801521049603,99091865602,14049,468991636323225600,19053465604,1315280982500160,468991617291437760,2,0,100147507200,112522395653729,99143783966,315065754701,415965708293261,439866818564163,584891844568803200,171083161602,9165,27100570445,1309809642939200,4580160,0,412438134784000,675062382600322,105737216001,412438134789787,416613634265920,310564691664152640,310564691640320001,439650851186560,361540288516161,177728512001,72043218587,739350609926110,25430080,329731654346007680,329731654364694400,99991756803,659800227850270,60832645120000,599210449512350,898623426355202,487260128566773120,105789132801,100147508237,374138765318113,74654973952000,299726710069150,898538282803201,487260128583845760,158605824002,316554367502139520,412222160908482,487260128568137600,680726675707187201,163420245435200,487260167826433554,310564691667068800,299555782656001,215994779520,739350609925726,74654980720320,679828233332021470,1197935174895680,329731654366025600,79262416896000,61192601618194,416829603845778,584891844568803200,171083161602,100147508754,112090447877729,488158598970265600,484564792608665604,177728512001,100147508754,140167053318113,329731693622991070,1061871620580160,1011189804942720,583993493351424001,710842056712321,313077575948800000,983559714101120,412222219327360,439866843977600,24073920,236429108310,140383027205726,487260167826433037,111874483427200,299483791366430,254673124022886401,983563035445120,412222219277440,140383051286400,679828225440683794,465397811808059520,465397811829974400,163448450048001,679828225440683797,299483818110428,983545089488000,583993393175820160,163420246233920,253063842982913101,463120016611200,487260143165952000,598967589184640,332427035302502402,98884198403,1361571381266270,85093721327680,412438134797590,1258767818684480,679945447500801101,79262492583040,599111634536670,332427035302502402,98884198403,1197935165445790,144023684480,235183105554,679945552199685714,411574239236162,299498501120000,215973888001,171983055062,14046,468991650981069837,484564774441321600,99057254401,711705952266270,898667406349440,679309872641920,75014934766720,416829603845206,25417600,1010613819712640,313260045838513280,177728512001,111874473993874,466595773831784670,299555799961600,25417600,112162443481920,233919797150,739350609925778,299555806426240,660160187905920,75518873019200,243974349852,1011189743626582,140023070720000,415965708294108,1338318192644161,487559612373067520,170875494402,582496002368718354,8103680,679828233280103245,258155028204245122,80342289872000,163036058782,162844311566046,14098,177693901901,465397838666343966,86701056004,439866818565778,583993393175811840,100199424001,488158607917260800,485762743331840001,329731654363047040,329731682287820803,6481280,679828233349325837,258155028208550720,674702430463360,55432000,140239048921920,86701057566,412078178309778,468991617312483200,242866790402,171983055062,5726,583993420114125837,484564774476710720,177728512001,462760050693714,762387832752000,677432336114701440,468991617311102080,329731654287360003,8103680,468991650981069837,258155028207772800,312062110636107520,99991756801,739350609925724,465397811814565760,86701056004,412078178309778,468991617312483200,98884198402,439866818565790,79262416896000,310564691640321558,140383033681280,62056497165517,959284019209366,581597522879767680,100060979202,1309809639434270,484564774476976960,177728512001,111874473993874,466595765992347870,354064516816692050,468991860344217603,583993498889216001,487260300681523202,79262490432320,61192601602270,412222160909590,487260128585443200,329731969197365470,299771765987200,112090447876161,411574239245590,487559612376790720,1277197582342430,677544498495505741,61192601602270,412222160909590,487559612376803200,299771756544001,978361716176000,583993393175820160,244130099202,354073726164787203,468991860136550403,583993493351424001,170875494402,983545092712000,583993393175820160,100147507201,465397811790749760,465397811828942720,465397839981568001,112090457315200,679828225440667870,299555782656001,353989841404829761,99091865601,679828224333109150,163420245435200,680726697044993554,163420245435200,329731693571073554,466296263174268800,61192601600001,412222160909662,487260128585443200,163420246233920,329731693571073557,1277197591779200,679940408110081101,484564774424016003,360316436488321,163420246233920,83869859853581,677432336056321571,74654973956161,235027355870,116481916933325,715449499653790,488158579934105600,111326924801,74654973957717,163420241926422,439218896909581,484564774442099520,172034969602,465397839946958433,162844316132160,440082792462428,488158579986022400,679828233349324801,462328107492160,233919795201,378746208274582,485762709629974400,253063803699200002,489655998899038400,484564774444533120,310564691664356480,177590067203,416613629957005,1038618434185280,117129845056640,463120007173714,1038618436822720,467494198336784320,158605824002,299583904256000,162556350681920,682837442574738,679229238825300800,680726685917491201,60832651597120,255344129628,487559640490292754,23770240,72018011520,716313395205197,74654980720320,255344130261,466296302483150357,162844316132160,112810360846038,253063803733823680,254561240601907201,348898616990896960,3536000,310564691657638930]
def tc_h_0_0_p17_1 : List ℕ := [977713794512000,599183613371200,488458063746286400,117201836656320,5714,599039591334930,74654980720320,255344130261,583094981113550747,162844316132160,439938809870428,253063803733815361,314757482665267201,348898616990896960,4372160,310564691657630811,977713795348160,898523387528000,86614528002,329731668997121037,164143616003,9165,310564691657630811,1061007729841280,299699804705600,163636222576320,487559626957313557,465397811834820800,117201836656320,5714,599183573918876,74654980720320,255344130261,466296302483150357,162844316132160,711777943566038,599183591219200,117129838596161,253063837393205473,1062231579252480,60832651584640,680127708124468045,117129843438400,253063830592104028,898523365376001,487260128577335361,162772324569920,140167053326755,680726675707188237,79262424995520,249685199062,299699817177280,98884198402,583394444622747547,83869864686400,254561222656002262,599057762201603,310564691661140800,140167062767680,681325644397466701,310564711801344003,83869864420160,484564774437798080,86614528002,329731669204788237,258155048313344003,462328102912000,258155046098227201,348898616990896960,299727765708801,41342080,680726657778598081,98936115201,111136564237,235027354657,715449499654101,489057031332234560,111874480756480,583394444622746645,105789132803,72043229440,329731669204788758,72018011520,439290888205517,485762709629974400,487260143165952002,680726657785050240,583094981009715201,92152320003,659800227849881,117129842107200,98884200670,466296302483149837,79262420432000,982321233934038,171983052801,72043216960,411574239238433,484564774442099520,487559640594124802,116985862464640,583394444622746645,105789132803,18084353037,678330787447718081,299726710067201,312960590092800002,1062231577060160,79262424987200,1197935165446105,1361715363844163,679828206409085760,487260143165952002,416469653824640,678929755039881280,348898616994416320,332427027463065601,74654983374400,439506862086105,959643975680000,89937203201,83869859845261,99991757662,116121960457165,465397839946958427,680726675707187201,61192609699520,249685197901,60832645130253,465397851057153627,310564691661140800,112090457327680,681325644397466450,254561242817024003,299555834572800,360316436488323,163636220121920,329731668997121557,348898616995780800,79262421209920,360316436489485,61192605913920,83869859853581,254561222656000850,299555834572800,360316436488323,163636220121920,329731668997121557,348898616995780800,254561240601907201,348898616990896960,415965708300483,86614528002,329731693571073037,92152320003,299714475008000,61192605913920,982321233933581,659800227848323,117129845376960,98884200028,299714475008000,117129838600321,681325664471962637,680726691455283203,79262424995520,249685199062,100199425951,299483791369938,680726657785366400,98936115201,18084353037,678330787447718081,299726710067201,312960590092800002,1062231577060160,75230912411200,439506862093581,484564774442099520,172104192002,465397839946958433,162844316132160,440082792462428,488158579986022400,254561249618124801,79910343140160,973106348038425,329731654364673600,183266304001,9945,105823744845,486661180169217635,416901598672000,582495974251430720,487260128560029762,583094970037964801,487260155435622403,680726657785050240,583094981009715201,329731654287360003,79910345041280,143999912025,439650844677714,253063803741902400,312960561971200002,310564691661140800,1061943610832000,299555822113600,487260128569460480,112090457327680,681325653517517645,487260155435622403,411358272116480,61192601600000,72008606797,117129838601950,681325664471962637,680726684706099203,79262423373120,242936015062,348898631644160000,488158579934109763,98884198402,466595765992347157,484564774444566400,71991296002,463120007173790,310564691664102720,89937203201,117561786377938,486661187852904028,162844316132160,440082792462428,162844315865920,374138765316160,466296263174248000,312960561997915520,299699782553600,466296263174248000,310564691657629763,314158511759872002,348898616990896960,100112896002,465397851057153618,79262421243200,738990653454755,79262423656000,255344129101,582495993248667545,287965184001,1310097604613790,329731654361162560,183266304001,585490826732032000,299656068608001,86614528002,117561786373787,111874473998427,100112897622,582495992141108831,111874480752320,463120007173785,1038618436822720,79262416896000,215991207638,411358265353485,139807104931520,79262416902105,310564730837506262,582495974220596800,484564774420480001,310564691664406400,91044761601,484564802420941965,3536000,310564691657638930,977713794512000,299699822011200,86614528002,329731672475546637,164143616003,117417803785165,465397839946958427,254561222656000001,143999901763,677132870210868827,583094941839300800,140167062767680,583394464714548301,105754521603,117417803785165,465397839946958427,310564691640320001,299555804275520,487260128581645120,162772324569920,140167053326755,329731687981365473,1038690428097920,42727360,253063803733815362,111240396801,466296302483150427,117201833403200,111874473998755,310564706263552845,83869869287360,465397839946958427,20820800,310564691657629761,172190720001,677132870210868827,466296263208900800,74654978265920,329731681232181473,1010613822657920,898523417292800,488158579938952000,98884198402,466595765992347157,83869864686400,677432336056322262,14709760001,715449499652163,310564691661140800,977713794561920,299699787400000,41342080,678330787447718081,98936115201,715449499653197,117201836648000,329731672371713554,582495974255220480,111188480001,60832645130265,465397851057153627,680726675707187201,61192608077120,255344129101,716313395205325,310564691661140800,112090457327680,681325644397466701,310564711801344003,982321238500160,1051]
def TR_h_0_0_p17 : List ℕ := [tc_h_0_0_p17_0,tc_h_0_0_p17_1].flatten
def tc_h_0_0_p18_0 : List ℕ := [253063803733823680,679828224333107201,348898616990896960,6730880,310564691657639698,977713800419200,484564774477243200,158605824002,487559640490292831,23770240,72049943680,761811894277197,74654980720320,255344130261,583094981113550747,162844316132160,140455018510428,143999901760,74654973957005,235027354462,14917428365,72049943680,329731669204788237,236134912003,659800227849938,117129842107200,98884200028,583094981113549837,79262421268160,383353651214428,41342080,487260128560029762,255257600003,659800227854034,299555803476800,62056503895360,83869859854102,100009063262,466296302483149837,79262421268160,112738369550038,314757464719361051,72008605761,466296302483149837,79262421268160,111946465294755,465697314618266637,299555782656001,255309516803,374138765318107,60832645128321,235027354657,18292020763,74654977537920,76094799886098,411430256653581,1062087589900481,253063803741877440,172000358402,465397839946957645,79262421234880,682837442574428,253063803740579520,111874483427200,329731672475546445,469890068702238080,314757482665267203,379826077696000,255067238403,143999903707,329731672475546445,465697295626180800,1010397843940160,898523434598400,329731654366046400,253063803733815361,233919795201,14917428764,79262420481920,310564691657640338,299798666752003,177538150403,715521490953165,117129842107200,463120007173714,1038618431705920,679828206426657600,487260167618764802,360316442944640,677132852291721280,348898616992793920,334223930211225603,74654983349440,465397831934465555,314757464719360003,973106348036161,348898616990896960,415965711873920,360316436488321,62056501465920,710482100237581,253063803737326400,163420248688320,74654973957714,314757491664181473,1010613817828160,253063803740255040,163420248688320,86614529554,583094981113549837,79262421268160,83869859854755,299555782657051,253063803733815363,680726675707187201,75662860195520,255344129101,329731672233268365,253063803738657600,314757482665267201,348898616990896960,4372160,299555782657051,253063803733815363,680726675707187201,75662860195520,255344129101,74654973957325,235027354651,599183573918925,310564691661140800,977713800419200,56763200,72012973760,329731672475546637,299575943680003,360316436488323,61192605913920,682837442573581,38126400,72012973760,676234439966925837,898615517696003,680726685917491201,60832651597120,255344129628,487559640490292754,23770240,898523387324160,310564719796531202,1062231581885760,163636222285120,677432355109787157,469291101119518080,761811901002880,75662852096000,462328102921165,487559612392765120,314757491612262403,375146643456000,310564691657629761,112090457327680,681325644397466651,98901504003,329731672475546637,170892800003,299699782558605,61264599639360,383353651214102,60832645120000,310564710953371227,74654973964481,255344130261,466296302483150357,162844316132160,412222160910038,677432336073625600,255309516803,310564710953371547,4372160,676533884734162076,299589476659203,314757479342592002,1062231577060160,75662858564800,411430256653581,898523386995520,312361609011712002,468093165952176960,172138803202,9165,244130100045,140167053326738,334223925780993051,162556350681920,710914048014751,487559626957312003,465397811834820800,111874480756480,466595786084148301,243126374403,1011549700112640,75662860199680,676533903995290701,233919795201,378746208274195,253063803733823681,233919795201,716169412617884,676234400929006400,411358272112320,677132852291721280,58393920,140239049188160,898694258177116,98884198402,465397831934465557,158605824002,253063821887385600,676234418836787201,348898616995764160,677432336090943682,680726685917491201,60832653219520,255344129628,487559640490292754,23770240,374138769954560,761811894276163,74654980720320,255344130261,583094981113550747,162844316132160,14428,898687508993051,183127859203,140167053317714,484564808131789901,44021120,111136563202,1015653203982107,253063803757581440,299714388480002,116481923671360,83869859854102,172000360018,5005,898551521588045,310564709586227201,1062231581885760,74654980429120,466296302483149837,162844316132160,112738369550038,253063803699202262,1014933294523200,4372160,487260128560030811,255067238403,143999903314,74654973957005,235027354451,74654973957325,314757491664181473,1062231577060160,310564691664094400,112090457327680,681325644397466701,310564718550528003,411430261220160,677432336073625600,255309516803,973106348038107,679828221010432002,468093165952176960,6730880,484564792366388818,329731693571072003,98901504003,1062087589902742,253063803741877440,172000358402,465397839946958431,162844316132160,439938809870428,487260128581645120,253063803699200002,676234400949565120,898629050675203,253063818322432002,1062231579252480,60832651584640,74654973965325,487559639244290271,60832651584640,466595786084148301,243126374403,39145268237,973106352345920,583094941839234240,314757464778007680,379826077696000,255067238403,72008607707,60832645129357,235027354643,659800227849485,163420248688320,329731672475547154,465697295626180800,329731668910592002,1062231577060160,79262423364800,1197935165454035,583394425627732160,599202610073604,310564691661140800,484564801486438403,163420241920000,299738841293901,465697295621030720,243160985604,659800227850259,488458063749506240,411358272112320,677132852291721280,584292877003376320,163036057604,162556346377948,253063830592104027,111326924801,242918709461,583394444622745600,348898616986329283,98884198402,465697322457703957,676234419944345603,74654983349440,465397831934465555,677432336056320003,310564691667035520,235027353603,484564802420941965,360316436488323,163420246233920,111514517517581,314757464719361051,74654973956161,235027354651,599183573918925]
def tc_h_0_0_p18_1 : List ℕ := [310564691661140800,977713794512000,253063803738657600,314757464719360002,74654973956161,255049935058,72043222285,466296302483150427,117201833403200,111874473998755,465397839946958427,334223911157760001,144034512961,677132870210868827,466296263208900800,112090457327680,466595786084148301,171100467203,9165,86614528845,1061007720461517,599183596065600,487260128563540800,112090457327680,681325653517517645,487260155435622403,411358272116480,74654973952000,72043217997,117129838601357,681325664471962637,680726684706099203,79262423373120,242936015062,598967582729887,659800227848323,487260128569435520,140167062767680,681325653517517645,253063830592102403,74654977467200,487260148703746271,111874480756480,299483791365005,374138765316163,487260128586741120,162772324569920,140167053326755,680726675707188237,79262424995520,249685199062,216025817280,761811894285645,583094941801690240,140239049188160,677432356217345165,1014933291008000,299483795732160,360316436488321,62056501465920,982321233933581,171983052801,299573970841600,676533884740925120,170875494403,72008606605,485762724312987221,92152320003,466296302483149837,79262421268160,411430256654038,379826077696000,255067238403,374138765318107,60832645128321,235027354643,716097421321883,163420245435200,329731672475547154,465697295623198080,348898656027750403,253063803740275840,163420248688320,74654973957714,314757498413365473,1062231577060160,677432336113083200,86614528002,583094981113549837,79262421476160,83869859854755,348898635987866637,3585921]
def TR_h_0_0_p18 : List ℕ := [tc_h_0_0_p18_0,tc_h_0_0_p18_1].flatten
def tc_h_0_0_p19_0 : List ℕ := [715449499652160,299555817267200,679828206445885120,242866790403,360316436489165,144041239680,416253673477781,484864258237236800,680726675707187201,6477120,327041231075,677132891462145101,79262421476160,112738369550038,486661160960002262,72043216961,466296302483149837,163780198400000,79262416914898,329731693415323865,465697295626180800,79262421209920,299483791365715,1062087589900481,310564691665725120,299727765708801,24036480,466595746956198084,463120011481920,1337742262284481,679828206409085760,172052275202,486661187852903245,99143782403,74654973965581,582496013392386262,99039948801,310564709586227200,72049943680,411430256645261,1062087589900481,76094807938240,310564706557747200,316554367526167680,465697295621296960,680726657813200961,177538150403,715521490953165,117201833403200,329731672337102354,348898616994420480,158605824001,116121960457939,26892904028,79262426360000,79262416914898,583394444622747858,177434316803,60832645129947,253063830592104670,163780198400000,79262416914898,329731693363407065,1010613817828160,310564691698763840,9409920,676533884734163222,898557059379203,14623232002,1360491521272000,163060290020160,681325644397467858,329731681197568003,58385600,681325625395920964,91044761604,484564774437799698,71991296002,72043219233,215991211797,374138765318101,485463225835902080,465397840033484802,584891844584756800,233919795201,676533923758285901,468392649712436800,329731654287360001,1061007725028160,89937203201,215991211795,14917429139,79262420481920,310564691657640338,299798666752003,177538150403,715521490953165,117129842107200,463120007173714,1038618431705920,253063803721352000,172000358402,465397839929652813,111326924801,249667893461,762387824650253,117129847985280,86614529554,162772320262433,982321233934037,162556350948160,465697313510709459,1010325852910400,462328102912000,233919795201,83869859853581,677432336056320862,74654973956161,235027354462,1014933291013325,171983052801,72043216960,411574239238433,462328107225920,977713795373120,484564774445860160,172034969602,465397839946958433,79262421243200,440082792462428,299699834470400,62056503633280,299594927924301,581597522877350720,183266304001,60832645129942,98884200027,163204268038433,383353651214427,253063803740304960,487260143165952002,411358274787200,163636220121920,329731668997121557,348898616992798080,299727765708801,41342080,680726657778598081,98936115201,898562510644237,581298039086256960,89937203201,715665473545938,117201836681280,681325625344001554,1277197591741760,162556350948160,249685197901,1197935165446113,112162439172163,677432355109786701,973106348036161,329731654364661120,183266304001,60832645129942,98884200027,163204268038433,410998308878427,253063803740304960,487260143165952002,411358274787200,163636220121920,681325625344001557,329731654361162560,162556355790400,466595765992347861,299726571622403,41342080,680726657778598081,98936115201,415965708293197,489057031332222080,111874480756480,681325625344001625,329731654365988160,162556355761280,583394444622746701,105789132803,39145268237,678330787447718081,299726710067201,28121600002,1360707495160000,162556350948160,681325644397467858,329731687946752003,25396800,681325625361318084,235027353604,762387824645778,117129842107200,100112897554,163204268038433,383353651214427,162844316132160,582495992141109465,105650688001,299727765708800,329731654308979520,258155048313344001,1014933291008000,258155046098227201,348898616990896960,599067574476803,24040640,680726657813200961,258155061707878403,1014933295321920,977713795373120,484864258252920000,158605824002,465397839946957645,79262421234880,1011405717518038,898523434598400,62056505218240,299738841293901,465697295621030720,172000358402,162556346377165,98884200027,162772320262433,83869859854037,177538151565,60832645129165,465397839946958427,680726675707187201,75662860195520,249685197901,415965708301645,483067355501806400,117201836656320,74654973957714,33694005473,1277197591800000,162556350948160,329731693415323858,578902168758900480,487260143165952002,111874483427200,74654973957005,26944821473,329731654366046400,163060294833280,329731693415323858,1062231577060160,162844316398400,898523382694080,86614528002,466296302483149837,1361715363840000,162556350948160,677132891341007065,1062231577060160,74654978798400,661044240897101,659814851080322,310639346631581761,329731981545699201,898667404503501,61192658364365,116481916928000,360316436490582,329731654343590720,898687508992003,661024084244160,310564691661140800,977713800419200,416829610283840,41342080,100199424001,411574239238433,334223911179379520,171983052801,465397839946958433,162844316132160,440082792462428,488158579986022400,242936012801,375146643473741,44054400,440226778555200,485762709627332800,90283315202,117561786373787,111874473998427,98884200027,163204268038433,14427,242936014349,710482100238422,583094941801690240,177641984001,659800227848320,679229238826182720,680726685917491201,60832651597120,255344129628,487559640490292754,23770240,89937203201,716313395205022,74654980720320,255344130261,466296302483150357,162844316132160,898451374094038,463900392873403200,172190720001,112090447877714,26962126349,253063803723286400,89937203201,383353651205261,258155042862080001,99905228802,329731693571073037,484564807872204803,44021120,111136563202,1015653203982107,253063803722970240,485463225818646400,100060979201,415605751817485,116121960448000,416181682181787,74654977500480,255344130261,466296302483150357,162844316132160,412222160910038,677432336073625600,255309516803,74654973958107,360316436485790,468093165917565760,158692352001,9947,244130100813]
def tc_h_0_0_p19_1 : List ℕ := [439650844686738,312062110635246400,117201836598080,111874473998755,329731681180264028,1010613822657920,58443840,243160985604,79262416902108,360316436486428,468392649708659520,158692352004,162556346377948,98884200027,162772320262433,14037,105702606733,738126757902044,466296263171290240,710842064745280,253063803716505600,171896524802,117129838598422,483067389157685473,1062231579252480,117129845056640,98884200028,374138765316160,677432336077211520,310564719796531202,1062231581885760,163636223907520,677432355109787547,60020480,236134912001,761811894286413,583094941801690240,140239052649280,258155042862080000,674630438352000,310564691661140800,1060647773340480,162844316398400,598967582729938,487260128563540800,255257600003,374714695689874,716313401930880,485762709609968960,105650688001,466296302483149837,79262421476160,412222160910038,310564691657625600,255309516803,360676392966107,416829610570880,24036480,91044761604,680726696750798358,255119155201,374786686994582,485762709629974400,465397826396672002,99143782403,716097421321883,163420245435200,329731673340827154,469890068702238080,287965184003,1361715363853581,484564774447158080,484564774447220480,71991296002,462256111622433,329731654363059520,105581465603,715449499653269,489057031332234560,584891844584461440,171048550401,162556346378590,98884200027,162772320262433,83869859854037,488158606809703565,171983052801,374138765316160,466296263174281280,91304345601,715449499653778,117201836681280,329731673340827154,584891844586100480,287965184001,1361715363845261,484564774481769280,183266304001,465397839929652045,111326924801,249667893467,738990653445325,117129842107200,98884200670,466296302483149837,79262421476160,83869859854755,329731672233268045,361540293358400,163420246233920,83869859853581,183127860818,462328102920320,487559612392765120,253063830592102403,90075648002,172190721618,416253673477781,25396800,117129842107200,360892366853197,74654980695360,255344130261,466296302483150357,162844316132160,412222160910038,677432336073625600,255309516803,89937205147,116481916933010,415965708293790,488158579986022400,310564718602444801,677432336083081280,329731687894835203,90092953604,715737464842590,60832645120000,117705768966115,484564802490164822,581597522879767680,312062110635246400,465397838666342403,99143782403,716097421321883,60832645120000,1061007720462107,659800235939520,679229238826120320,117201833403200,111874473998755,329731681180264028,1010613822657920,58443840,243160985604,307018651548,116481916933010,715449499654428,680726657778585600,111119257601,1011549700114197,374138773386560,484564774442399040,172034969602,242866792033,711561969670113,676234400932263680,411358272112320,677132852291721280,58393920,140239049188160,361540288525645,465397811814557440,348898643879219201,416829610304640,41342080,100199424001,112090447878433,379826077701197,484564774444516480,487559640594124802,79262423360640,249685199062,1197935165446113,466595746962966400,314757464793162560,99991756803,10590,105823744845,158605825635,416253673481377,489057031314953920,465397811833456320,411358272112320,678929755039881280,60016320,112162443748160,960507871245645,465397811816129920,105685299201,10265,675062382601165,679229238831195520,680726685917491201,60832651597120,255344129628,487559640490292754,23770240,258155028173939520,111136563201,117129838601950,681325664471962637,680726684706099203,79262423373120,242936015062,236134912000,462328102925342,465397811814832000,329731681232179201,14716241280]
def TR_h_0_0_p19 : List ℕ := [tc_h_0_0_p19_0,tc_h_0_0_p19_1].flatten
def tc_h_0_0_p20_0 : List ℕ := [254724081677312000,299699768833920,253063803733823681,680726675707187201,6477120,79262416914915,676234420152013907,79262426301760,258238898012174755,374156711219201,327258339200,235187686431,216030652755,677432336056333330,74654973956161,235027355870,14709761165,310564691657629763,977713794561920,599183578760000,310564691661140800,112090457327680,681325644397466450,92152320003,329731668997121037,92152320003,5778,310564691657638930,977713794512000,72013448000,310564691657630811,977713795348160,253063803738657600,158605824002,487559640490292063,315955399908570240,140167062767680,583394444934247501,488158600389324803,158813491201,379610103813209,253063803738707520,158605824002,487559640490292063,315955399908570240,112090457327680,466595766303847501,484564794893004803,1061295685636163,959715966985891,973538295812162,978145738764481,1061295685648640,677432336130413760,61192608081280,79694364689750,86908724310,411430256653517,24036480,111136563204,287982495318,139807096846742,254561241813300050,79910343177600,973106348037022,256657609220916800,172052275202,62128488457945,98884200027,374570713093209,1038618431780800,334223911179986880,256657609222260480,90144870402,61264592905884,715953438729948,117129842182080,75086921733714,677132871422259200,1198007180518720,350695519743882560,379178159568000,1015581217035840,315955399907026880,354289325237273920,216030651200,72043226451,484564774420485211,74654973956163,235027355870,18188186765,310564691657629761,977713794561920,599039630779200,310564691661140800,140167062767680,681325644397466651,92152320003,329731672475546637,236134912003,659800227849938,258454511981806400,117201836656320,75950817285714,329731687981365473,1038690423343040,416829608761280,361180332037790,375002660872322,379610103812161,462328102928640,677432336130438720,61192609678720,79910338577750,86908724310,1038474444813517,256657609219556480,486661161001358720,487260143477452802,314158497160410240,80126312448000,299589390133462,111136563204,332427023119361177,485762727635660803,92463820803,249667892255,384217546757343,715953438728323,661096071177165,299655930164063,117201871271680,72043222674,680726676018693215,74654973952001,314910005462,254561249618127062,312361594445014400,487260146696294401,466296283620044803,1277197582348481,679991070063719501,898694316574080,85165760006080,898451383489920,144034512961,74654973957005,26944821473,329731654366046400,163060294833280,329731693415323858,348898616995780800,679828224333107201,348898616990896960,162844311552000,74654973957022,235027354462,51922125,72018011520,329731669204788237,92152320003,484564774437799698,898523365376002,111326924801,74654973957717,76094799878422,439218896909581,485463225835902080,487559640594124802,75230910784640,249685197901,1197935165446113,112162439172163,677432355109786462,973106348036161,679828206412584320,172052275202,465397839929652045,111326924801,249667893467,711345995781325,253063803737326400,163420248688320,74654973957714,254561249600821473,1010613817828160,715449504494400,72025907200,86614529057,1061871616014107,162844318016640,74654973957011,235027354462,1014933291013715,172000358401,416253673477781,310564691665716800,112090457327680,466595765992346451,99091865603,215991197760,140167053326753,677432354002228062,76094804210880,411430256653581,72049943680,310564706557747200,316554367526167680,465697295621296960,680726657813200961,177538150403,715521490953165,117201833403200,329731672337102354,348898616994420480,99991756801,72043229440,680726675707188758,581597522873040961,79262421293120,677432354002228062,582495974251746880,183266304001,659800227849942,1010325854824000,468093165919512640,172138803202,60832645129165,312361621281384670,1010613817828160,58443840,681325625395920964,79262420481920,91148597458,411430256653517,72049943680,329731669204787200,72052606080,1309881630733517,738558705676481,484864258249966400,487260143165952002,680726657785050240,583094959723827201,92152320003,299483791369938,299699792009280,898523441075520,310564691665700160,79262421293120,234127464658,715449499654105,489057031332234560,465397839895040002,105789132803,762387824649884,253063803743204480,411358272112320,677132852291721280,348898616992793920,1010325852910400,484564774420480001,74654973956163,235027354462,715449499661645,253063803737326400,117201836656320,74654973957714,314757498413365473,1038690423268160,484564774442632000,898523365376002,111326924801,74654973957717,316554385621096662,582495974251696960,99991756801,716529369097938,117201836648000,329731672440935954,584891844586100480,898739339264001,258155067522560001,162844316132160,973106348037273,484564774480488000,183266304001,116985856009165,98884200027,163204268038433,383353651214427,253063803741902400,487260143165952002,411358274787200,163636220121920,681325625344001557,331528576088985604,162556350998080,681325644397467861,92152320003,329731693571073037,236134912003,299594927923200,163420246233920,383353651213581,416829610570880,41342080,100199424001,411574239238433,462328107225920,977713800419200,310564691665700160,171983052801,117561786377941,329731681180264028,1038690428097920,25430080,100199424004,329731693571073558,72018011520,1337742262285517,679828206409085760,172052275202,585490826732032000,485762737880576001,484564802420940801,233919795201,360316436490262,489057031314953920,465397811833456320,411358272112320,678929755039881280,469291101121136320,170996633601,9165,310564691657631385,1061007729841280,253063803738657600,111240396801,466296302483150427,117201833403200,111874473998755,465397839946958427,677432336056320001,374138765316161,487260128584112000,162772324569920,112090447886755,329731681232181473,1010613822657920]
def tc_h_0_0_p20_1 : List ℕ := [116481923446720,10582,158605825625,1015581212678422,465397811832129280,9409920,299699782559385,163636220121920,681325625344001557,329731654365975680,162772329678400,255344129101,74654973957715,235027355870,360316436489875,484864258235876480,485463225835952000,100060979201,6105,677432364212532045,310564691661939520,310564719692697601,1062231581885760,163636222285120,677432355109787157,468991617328158080,71991296001,1062087589902742,113098334115520,39145268237,216000603520,439650844686739,60832645128323,676234440261120000,678330806483865604,79262426289280,111946465294755,235027355870,374138765317715,24036480,74654980682880,163420241934098,411430256653581,680726657822606720,177538150403,715521490953165,117201836672960,677432355109787154,584292877003380480,484564774444566400,287965184001,112162439173790,111326925837,139807096846742,470489055280027870,162844315865920,1337958236174745,679828206409085760,172052275202,9945,105823744845,485762737655604835,1014933297738880,116769890190720,488458091708622425,973106354567360,253063803741902400,465397838666342403,99143782403,716097421321883,38126400,1015581216187200,583094941839230080,60832651880000,676234418836788771,465697295626164160,86614528002,487559626957314268,465397811834820800,111874480756480,466595786084148301,243126374403,1011549700112640,163420250023680,676533923758285901,233919795201,378746208274195,24036480,79262426339200,310564691657640338,314875392003,738558705678051,484864258249966400,487260156768153602,680726657785050240,583094980905881601,679229272567705603,171983052801,463120007172160,466296263174231360,243160985604,74654973958101,676234419944347870,582495974256514240,89937203201,715665473545938,489057031332251200,584891844584461440,171048550401,659800227849948,117129847985280,463120007173714,1010541831357760,79262416896000,465697322457704348,92152320003,411358265353884,83869866317120,5714,310564691657639698,977713800419200,484564774477243200,158605824002,487559640490292831,23770240,72049943680,761811894277197,74654980720320,255344130261,583094981113550747,162844316132160,140455018510428,715449499653790,488158579934105600,111326924801,74654973957717,898523365378262,111188480001,143999911637,681325625344001625,329731654365988160,162556355761280,255344129101,329731693571073945,105650688003,415965708293197,486661161001342080,487559640594124802,79262423360640,249685199062,1197935165446113,466595746962966400,79262426339200,111188482262,1337958236173517,484564774476976960,183266304001,9945,105823744845,486661189029684835,416901601866880,582495974251430720,158605824002,416613629957782,1038618434185280,117129845056640,463120007173714,1038618436822720,79262416896000,582496007802676758,236134912003,411358265354262,582495974220605120,158605824002,253063831820800000,676234418836787201,348898616995764160,158605824002,462760050694422,163636222576320,487559626957313557,465397811834820800,117201836656320,5714,89937205462,462328102917197,487260128584112000,162772324569920,112090447886755,329731681232181473,1010613822657920,111874473984000,982321233933645,488158579943515520,98884198402,466595765992347157,258155042862080000,679828224333107201,465697295626164160,9409920,86908724050,674737020923597837,242884096003,716313395206422,310564691661140800,112090457327680,681325644397466701,310564711801344003,982321238500160,55452800,462328112321920,329731654343590720,898687508992003,361540292048000,163420246233920,410998308878751,314757464743396480,256657609219606400,90144870402,711345995781273,486661160998126400,487260143477452802,411358272116480,163636220196800,335122381585307157,469291101119518080,761811901002880,312361594409325760,348898636091699203,314757464741536960,484564774420480001,310564691664406400,91044761601,254561222673310925,310564691661211520,1061943616739200,484564774480438080,158605824001,117417803785933,465397839946958427,680726676018688001,79262424995520,249685197919,100199425951,375002660873177,352492422452655680,253063831820800002,487260143477452802,411358272116480,163636220196800,335122381585307157,354289325237278080,1061295702951698,144017213091]
def TR_h_0_0_p20 : List ℕ := [tc_h_0_0_p20_0,tc_h_0_0_p20_1].flatten
def TR_h_0_0_p21 : List ℕ := [677595180367880320,117129838597731,1061295689945920,465397811834800000,255119155202,111874473998750,86701057110,677432355109787218,468991617328158080,677432354002227203,74654973952000,1061079711757517,117129845056640,254860721157122262,329731682305126401,1062231577060160,79262423364800,487559612386002515,465397811832131550,253063803751130834,677432375201587200,233919795201,710842056717581,26715520,1061295689147200,465397811834800000,117129838596161,977713790990742,116985862464640,116481916933005,466595786084148301,243074457603,111874473998750,86701057045,5778,253063821645108237,255459674056795520,310564719692697601,1062231581885760,163636222285120,677432355109787157,468991617328158080,253139034603529165,415965708293010,488158680116225618,299583835033602,485762809646899201,898557024768001,484864358220902401,253063803699200001,677549465898428237,310626100215813787,416181682181205,329731960198452821,162811474928960,216032288355,310564718585153237,163492233217037,216025817280,375434608654034,163492241307200,39127962637,1015581216187200,465397811834762560,90075648002,677132870210868818,466296263205918080,299483795748800,462688059396161,484564774445876800,1015581219432000,465397811832129280,74654978324160,249685199061,677132870210869147,466296263208900800,17950221120,254561237279232845,484864258233492800,162772324836160,681325664471962637,242884096003,253063803699205717,255459674054153920,310564719692697601,79262426339200,255344130270,112738369550037,680726675707188237,74654973952001,314910005462,242936015062,332427023119361627,244026265601,466296281093428766,1277197582348481,679991089844020301,898694316574080,112738427967360,9412182,163492233220161,416613629957717,485463225815414080,162844316132160,112738369550755,898667347970271,242866790403,140023070725325,898451374085717,469291128178995203,92463820801,677132870210869151,163636225255360,677432355109787871,60832645120000,1015581212678422,465397811834800000,90075648002,5778,100147508045,116697890821013,681325664471962637,680726684706099203,79262423373120,242936015062,254561222656001566,255459674050971520,1061943616739200,312960562010657600,86926028802,1061871616014107,75662858560640,715449499653790,485762709609968960,105650688001,466296302483149855,80558264804160,85165703182755,72008605760,462976024581781,484564774445876800,100216729602,1015653203982107,375146649920640,72008601600,100147508825,677132870210868053,583094941839300800,140167062767680,583394464714548301,105754521603,487260143165952000,86752972801,677132870210868821,466296263208900800,112090457327680,681325664489268301,27100569603,60871793902400,254561237288642765,61264596434262,72015361600,1061079711758107,299699789018240,485463225835902080,111188480001,74654973958105,26944821473,329731654366046400,163060294833280,681325644397467861,360768545280003,416037723624640,74654995571520,310564691640326433,1310025622721920,1010613822657920,61192608368320,1015149264901270,411574245700800,329731961306009603,162235539735360,216032288355,26910222035,254561237279232845,484864258232685760,680726675707187201,79262423373120,255344129101,60832645121555,254860721157120845,100009062401,299483791365197,487260143165952001,86752972801,679828224333108821,163420246500160,1010541821966755,163636222276800,679828225440667157,163420246500160,1010397839374755,310639346620786560,79281470361601,1197935165440000,677432336114718080,92152320003,314910005468,39145269462,308126208003,170944717654,416685621261590,465397811832125120,485762709607868160,171983052801,439506862085781,3548480,255459688739841557,236134912003,116697890821787,39249102357,677132852340659520,677432336080106880,86752972801,465697334710069468,466595786084147204,254561237279232003,484864258233763200,4313920,466296302292788301,1197935165444161,1197935174845760,677132852323353920,92152320003,677132879209781467,61192601600000,83869859853333,973682278409877,465397811832125120,485463225816237760,99991756801,677432375288117145,487260128601105600,378746217703360,468991617328420160,310564691640320001,1309881640129920,112162448577920,111136565462,1061727633413013,1010541828429120,465809242036594560,299555817279683,1]
def tc_h_0_0_p22_0 : List ℕ := [677595180367876160,680890293977102051,677432354002227200,321659187203,254561249618127062,484564774442403200,244130099202,973106348046049,299726666249920,374516671235200,116481940964480,100199429790,72025912978,677549681868816640,581709685260294430,310643972003123203,39345084480,255119156237,462328102930582,61192608081280,1015221256201430,74654980479040,677595180367877197,465537618870286051,329806957182992643,762387824645270,715737464841942,9942,585490831165781645,489655998897638102,485879479468046422,470605834178356237,74682981143680,253063803705932498,581597522879784320,415965711803200,61192608081280,111874473997590,233919796237,144040975382,230687164242,485762736478836434,117417803777622,485762737655603200,1014933297738880,60832653198720,411646230534115,465397811828892800,299699817164800,140455025280960,139807096846431,469291128178996767,258454512002327680,440226778555200,116769888913600,484564802420942422,258454545551155203,486661187852902403,79262416897625,484564789043713618,310564719934976001,116985860313920,484564802420942371,332427042017075203,582495974250652800,98884198403,253063803705986591,581597522845173120,416253678052160,74654982030720,28225434637,1015005286884160,74654982018240,484564789043713618,488458090618368001,465397811829936960,1015221262939520,61192609678720,1010325848077590,17950221120,484564802490164822,465397811832087680,116769886425920,243974349837,585490826732033554,254561249618124801,465397811829691520,599217224091200,679828221010432000,100199424004,485762737655605475,679828233574297601,581597522882492480,234006323202,112954343438034,28121601622,6784960,484564802490164822,581597522879767680,440226778555200,254561222679786880,26892902403,488458063725478083,1038906400692160,112810368910720,484564801538356767,253063818633932803,489655998899038400,116769888859520,243974350418,230908622742,599111565313554,117345819210880,111188480845,310564709586229475,116769891534400,255309519070,258155042862081942,249633280003,1061943607301714,140023075033920,486661161011926674,469890068702516802,329731654311192643,1101,466595773831782400,249581363203,314858087565,39145269462,308126208003,411646230533206,74654978569600,738774679566098,484564774442120320,465397839843123202,111874473984000,99991757645,116769882121878,243974350418,75014930442262,1337742262278422,581597522847835520,74654978265920,329731654287361101,580699071508354240,74654978265920,111084648018,329731693588379155,243991654402,1061295685637729,75014938510720,1015221256197270,310564691698763840,79262416897037,677432375201588301,310564718533222403,677432336083081280,314858086403,112162439173790,162015028310,112954343438102,680127690187972182,162844311552000,680127729462274262,321572659203,411646230533790,485762709625148800,27117875203,680127690195878083,249737113604,112810360838102,255309518367,314858087565,463263989765790,163420251329920,139807096846753,316554386676736000,111292313604,1281805025293590,681325625365960640,310564709897728001,581597522882492480,162015027202,762387824645023,1010325854811520,598967587641280,762387824644162,1309809646171520,681325625368086400,484564813565747201,581597522879767680,234006323202,112954343438049,329731654296784665,678330787509065600,310564731010560001,470489036248179520,1062087599331200,79910346638720,1015437230089433,469890068703848000,299733432731200,462328102928640,677432336132023680,74654982030720,14098,255119156237,287982495702,112162439174422,163191808850,1011405717518102,677432336077939520,321572659203,116481916933270,715737464841942,60832645120000,1315640934406422,139807103579520,484564813565749462,58647680,1015221262939520,72016680320,111067341645,254561237365761558,242866790403,738774679565517,465397811829691520,416469656769920,6784960,581597550890804822,79262416900161,1016157143046422,162844315865920,484564813721499862,254561256263475203,465397811828946880,582495992141107203,1015437236544640,23832640,462328109642880,677432336132011200,74654982030720,13517,255067239501,310564709586229139,462112135754880,163492239684800,1015005282313421,677432336080152640,312062144152678403,253063803721123200,33763225603,0,242936014354,83869859854422,162844311570194,215973890262,374786686993805,332427008433386880,1014933295321920,312062110639809920,171983052801,26892904022,60832651584640,711130021893778,116481923675520,738774679566098,162844315886720,287982495702,1010613813254422,79262421209920,1061295685637778,75014938510720,244043572310,74654973966049,484564774420482262,466595746965595520,581597561966387204,162844320961920,243974349837,677432354002227200,299589390131203,462112135754880,163060291921280,1015221256201430,581597522879505600,674054509065600,582495974253876800,468093165921076800,17318081,116499867149120,484564802425255757,679346584623693142,329810916704261790,677432364056780800,314875392001,310564725247797462,56230720,1061079716324160,74654982018240,676533912682701837,680127717088768001,484864258251031360,99143782403,139591122958742,91200513042,439938809869325,299733223441600,1011588854773120,39345084480,255119156237,162844311570579,310564709586228758,678877924816000,469890068702491840,1010359403622403,75042935227520,116481916929043,243974349837,235027355870,74654973957325,243974348800,316554385413428062,348898616990896960,680726657813200961,177538150403,659800227849165,163420248655040,329731672337102354,348898616995780800,977713795314880,677432336078472000,255309516803,659800227850259,488458063749506240,111874480756480,583394464714548301,374604476313603,715089581294400,715521532290240,117417845172160,465397839946966748,1277197582348482,679991089844020301,898701067380480,439938869888960,310564709586227200,416829610570880,465697295586685760,677432354002227203]
def tc_h_0_0_p22_1 : List ℕ := [72008601600,89937204237,111946465286413,233919796237,139591122958739,162032333842,329731673340827213,578902168760260800,438642971108160,680726657822606720,312062144152678403,253063803720844480,484864258253161280,487559640559513602,79262423360640,249685199062,716097421322271,9947,487260146492143245,676234400949333787,60832645122258,1338102218766742,112162448561280,91200512850,1010325848078098,583094941834150720,312062110631745234,679229238825322445,1258767817290881,676397273375949901,898694319556800,111874532365440,3516045,1015581216187200,583094941839230080,86701056001,487559626957313618,465397811831838080,898451383527360,140167053324483,243091764767,361612279822738,163492240000960,253063831872717645,676234400949565120,258454545637683203,60832651904960,255344129628,60847268353554,74654978265920,243160986445,140167053326738,86701057042,676234419944347218,162556349883200,1010325848078755,310564691698701440,60832645121037,1061007720461325,74654980416640,1061007720462107,61192608064640,116481916933202,466595775112397645,680127717071462403,60832645122271,314875394262,242936015062,13517,255067239501,676234418836789147,162556349883200,329731693588379155,243974348801,677432375201588754,254561256350003203,488458063730083200,465697322457702403,34625235,100147508045,1062087589902051,312062110639830720,253063837531648001,79262426339200,255344130270,112954343438034,14623232845,60832645120000,1061007720462107,254561222681405120,253063831699660801,1010613820020480,163492239680640,216025817280,469291128178997147,255049932803,117417803781023,487559626957314271,1015581216187200,583094941839230080,117417807366080,681325653517517645,26892902403,74654973960322,487260143165953037,255309516803,258155042862081947,329731682495488001,60832654563200,255344130270,1010325848078035,163492237529920,487559784490190355,216014963840,329731668910601165,677595180372452164,1010640775375070,469890311770214403,74672919859203,1061295695041920,465397811829936960,255119155201,111874473998753,90023732050,60832645129938,466595786084148301,677432363208806403,2262,255119156237,439650844686751,484564774441321600,329731682443571202,1010613822657920,163492239734720,216025817280,1011261734918107,348898616995772480,465397838822092801,79262426343360,1061295685638422,583094941839292480,75014930432000,61192601605217,255274907870,974402191365325,583094941839292480,416829608212160,484564774444516480,287965184001,1361715363845279,79910348007360,978361712645217,74654978798400,1061295685638433,679828206412584320,162015027202,116769882121183,384649494542034,312062110638233280,158917324802,465397851057153627,80558264804160,85165703182755,72008605760,462976024581778,677432336080127680,255309516803,90179483547,716385386505938,117201836656320,677432355109787154,584292877003380480,599111599923200,163420248688320,1061295685637714,583094941839292480,90023731202,677432355109787218,469890068705220800,162844316132160,112954343438755,310727553897779200,973145497613120,39102747840,255119156237,162628337682587,332427023119361558,171983052801,1010397839374107,242874889920,312361612430326162,898562510643200,583094941839234240,484564774437798081,99991756801,711489978374425,487260128580846400,111874483427200,327335424000,678330826506445901,79262426289280,312445464248334755,488158680116224001,253063962305024002,79262490698560,681325664342927821,465697295616730838,310564691646788803,676533884738470720,312062144291123203,488158579938444480,329731668910592002,1062231577060160,310564691646788800,470489036248179520,255309516803,312361612420917147,172190720001,679828225440666445,163420246500160,1010397839374755,329810916710783040,0,242936012804,383353651214742,1309809648858880,162844320961920,1281805025292480,411646234879360,56534400,254561256350003203,348898616989852800,171983052801,140167053326107,1197935165445276,466595746960536960,310564711801344003,332427008433636480,105598771203,673982513161938,411358272091520,484564774444516480,171031244801,172156109842,679229265697384027,1309809639424000,711130028660480,676234400952206720,177676595203,163276259333202,314875394262,242936015062,13517,255067239501,310564709586229147,676234400960102400,74654973952000,383353651214427,1010325854566080,8099520,230683648850,140167053325645,415965708293211,468093165919716480,162015027202,678929781906024027,162628347057280,329731693588379155,171983052801,412438134798107,583094941839246720,379394134254720,116481916928000,1309881630726422,139807106241920,233919796237,676533903735705600,310564725195878403,116481921241920,111946465286419,163036059871,412438134798099,580699071508366720,379394134254720,715737468347200,488458063749506240,584292877001741440,469890068699272000,898694264644800,216025817281]
def TR_h_0_0_p22 : List ℕ := [tc_h_0_0_p22_0,tc_h_0_0_p22_1].flatten
def tc_h_0_0_p23_0 : List ℕ := [676347499216912640,465538050818062750,329792846888976643,415965708293266,488158691157198418,599067574476801,71991296002,99991763233,100199430421,288017106517,255266994851,72049679381,72012916629,143999907538,172034979541,465397840033494753,715953438732482,1039050375182105,310639346614278113,329810916704268481,0,439218904970560,348898616992793920,676234400966567040,898451383485760,312960562045268800,105581465603,415965708293269,331229073285248320,100043673602,676234427783784018,465397811834750080,255049932804,374138765317714,677132852288996480,312960588916019201,485463225833772160,676234434688716803,299483791362258,462976024580161,470489036302259520,105581465603,1014933291013269,163492241332160,72043225280,439938809861717,680127690239932480,243091763204,98884199565,463120007174421,470489036302259520,39370240003,375578595579200,680127690252395840,92152320003,463120007173215,335122362607539520,183352832003,361612279817426,679828206428542080,354289325237261440,299627808563200,679828206428542080,488158579940570240,99991756801,1011549700114197,331229073288235200,249771724803,162667431016353,89937203201,463120007173790,79262423373120,1061079711762910,75230913784000,1015437230089369,584891844586088000,299733432731200,412078178308161,4163,329731682292402061,676396957243979981,488321247347816018,374156711219201,1037637459456001,679990789920665604,1010359403622403,79650378437760,163420241921107,299738841293901,348898616990630720,19053465604,258155028213630080,310564691662205760,299791917568003,183352832003,659800227849165,117129848035200,374138765317714,1038618436847680,310564691662472000,308126208003,738558705678051,484864258249966400,487260156768153602,680726657785050240,583094980905881601,379211919257603,715089581294400,715521532290240,117417845172160,465397811790755547,680726657778598082,74654973952001,1309809639438738,465397811834750080,74654978265920,163122586450,439938809870099,26711360,310564709586228237,677132852343625600,111361536003,1015581212681429,584292877003376320,898667373373120,439938869888960,329731673340825600,462112138417280,465697295586419520,676234419944345603,74654983349440,1011549700114573,79622381442240,60832645125267,715521490953933,117129845376960,463120007173714,1038618436797760,487559612376807360,676234400932263682,60832645120002,1061007720466910,331229073288235200,105823744001,299483791365787,676234418836787201,1061223697851200,258155028179089600,244182016001,111874473998037,89937205458,242918709473,598967582734034,676234419944345602,86908723203,112090447877790,253063830609410258,162556349883200,329731654321979520,60832654513280,163780198414739,86908725458,374138765317790,680726657785353920,465697295623193920,242866790403,465697313510709471,72032675520,253063803751126674,680726657782100802,74654973952001,1309809639438738,465397811834750080,379106168272000,487260128584062080,310564691640320003,83869866304640,375578591246034,465397811814557440,1010397845824640,677132852286579520,74654973952001,1061223694354910,332127524645009600,172190720001,1010541821966107,72008601600,255101850701,711561969669214,162772326720640,310564709586228755,898667371750720,348977879351296000,469103525455053901,354073726164787203,583993492209254401,170875494402,112738373051200,331229100137063501,583993393174222720,100147507201,310564691657629760,140167059776640,258155055045223957,465397839981568001,469890068665459520,60832648635200,599111565313554,111874478564160,465397838683649165,488158579937691520,89937203201,1011405717509787,374138771830720,23782720,583094968878490637,79622379853120,739350609925342,74654980720320,111901366887437,299483797878720,112810360836161,105702605901,140455018501343,583394444622747227,140455023417280,144017211520,329731682443572766,353989841430234880,105737216001,412438134789717,469890068667622720,26916676800,348898644034970701,79622379844800,739350609925342,310564691661140800,299555782656001,111946470126400,465697322509621147,582495974217352000,100147507202,329731654287374049,258155028213680000,171048550401,112090447877714,242884097554,4581261,79262416896000,383353651214428,111874480490240,162556346386197,1281805025292480,583394425624732800,484564774442428160,171983052801,379322138628160,466296263171556480,308126208003,439218896909525,331229073285502080,465397839825817602,171048550401,117201829897426,98884200027,898451374085269,61192609699520,383353651213330,487260128584062080,163276265805120,676234440018843858,314858086403,111874473998738,91131290450,360316436489938,21619520,1061007725028160,72015066240,162556346384640,583094959723827200,92152320003,242866791963,254561222656001947,348898616989852800,314757498413363203,99991756801,711489978373778,487260128581665920,163204274496640,255049935058,329731693588379154,171983052801,14107,348898643827303501,316554367525901440,171048550401,162772320261714,14037,329731681180263565,258155028210701440,171048550401,112090447877714,680127690187955538,299555799961600,1310025622759360,681325625402452160,91183206401,72008605760,1310025613318431,581298039088212160,91183206401,716385386505938,1010325854807360,1015581220788160,72008601600,249685197901,711561969669215,898451380544640,1361427398668483,348898616992835520,465397838839398401,677132852288742720,327300812801,163780198414051,258155047292313600,111292313604,1281805025293589,681325625400571840,462760055330560,484564774444516480,71991296002,463120007173215,332127524642022720,1274029969659200,348898616990664000,235338854404,715449499654101,489057031330092160,465397839825817602,105789132803,678589956105884,679828206425401280,411358272112320,680726657782974400,354289325237273920,299555799961600,26752960,680127690195869761,314910003201,439218896910051]
def tc_h_0_0_p23_1 : List ℕ := [484564774442399040,105754521603,1011549700114204,379826085799680,488458063749502080,487260156716236802,677132852288730240,583094981113548801,33763225603,679828206421819522,1309809646192320,681325625402452160,91131289602,462256111621778,1010541831407680,144017203200,249685197901,416829603845022,677132852288742720,466296302483148801,329731654287360003,258155028212340480,171048550401,112090447877714,329731654296759699,676533884760905600,331229112614400003,488158579938710720,86614528002,299483791365197,676533902628147201,1061223698916160,332127524645009600,172190720001,1010541821966107,680726657785054400,465697295623193920,898667347968003,1061079716324160,468392649707931520,98884198402,374156711220757,898694264644800]
def TR_h_0_0_p23 : List ℕ := [tc_h_0_0_p23_0,tc_h_0_0_p23_1].flatten
def tc_h_0_0_p24_0 : List ℕ := [1061295685648640,677432336133646080,332427008485303680,99991756801,462328102928640,1198007180522880,581597522882446720,91200512004,715737464841938,60832645120000,117705768966418,299583852340822,177590067203,416613629957217,24098880,1015221262939520,72016680320,111067341645,254561237365761558,242866790403,249667892237,486661200105268754,244199321601,485762737655603200,299589390131203,462040142308160,61192608081280,374138765317010,489057031314953920,465397811831833920,140023075033920,486661187852904027,310564691640320001,466296263174231360,677132852334186561,254561256246169603,484564774442399040,105789132803,5197,255119156237,287982495702,112162439174422,163191808850,1011405717518102,21619520,462256115929920,74654980433280,215991200022,661024079878102,583094941836605120,74654983361920,14427,581597549783246354,258155028212315520,98884198402,582496013340469147,484564774420480001,465697295591503040,676533884751474883,254561256211558403,253063803721110720,89937203201,676533903735705600,310564725195878403,116481921241920,111946465286419,163036059871,412438134798099,74654973952000,111946465286419,898706441319501,105546854403,1015581212681182,1038618435491520,60032960,1061295692167360,1198007182120320,466595746965595520,678877924816000,310564691664373120,329731654287360001,466296263174231360,113098326020161,139735105550741,91044763871,440082792462098,74654973952000,139807096846742,299594910618701,98953420801,1015581212681182,1010541828429120,162844318070720,676533912682700800,470489063188684801,898523392091520,79910346638720,416469647369182,21619520,462112133337920,72015078720,255101851171,332127563711592341,243974348801,6105,255119156237,484564774437791702,466595746965583040,678877930702400,465697295623464320,582495974255216320,140023075033920,715449499654428,484564774437785600,310564691640320001,466296263174231360,677132852334186561,254561256246169603,484564774442399040,105789132803,462760050693197,677432336132019520,321555353603,105702607062,715449499653276,716169419351360,111874480777280,440082792462105,56230720,1061295692167360,310564691665700160,329731654287360001,466296263174231360,113098326020161,139735105550741,91044763871,440082792462098,466296263174260480,466595786084147204,674198491387200,469291101119780160,0,112090447876160,249564059541,677132879157863565,39076044804,92152320003,415965708293269,312960562046899520,177572761603,715449499653266,111874480727360,582496013288552658,89937203201,462760050693778,1198151197721920,581298039091074240,75518873851200,140599001102105,71991298262,415965708294428,74654973952000,411574239238419,677132879452057601,676533918272409603,484564774442399040,105650688003,677432363243419157,321555353603,312960595682511059,486661160998975040,582496007854592003,99057254401,484564802420940800,484564774420480001,465697295591503040,676533884751474883,254561256211558403,253063803721110720,89937203201,676533903735705600,310564725195878403,116481921241920,111946465286419,163036059871,412438134798099,74654973952000,111946465286419,898706441319501,105546854403,1015581212681182,1038618435491520,162844319668160,374138765318428,677432336132011200,321520742403,332427042120911062,253063803721148160,487559640351846402,487260156768153602,23770240,1061295689945920,74654982018240,162844311569677,332427023119361558,243991654402,310564691640321569,439650854077760,1198007178355520,580699071508362560,79838350800000,439938809870107,162844311552000,677432354002229468,321520742403,105702607061,1015581212681182,1038618435491520,487559612376807360,41383680,1061295689147200,676234400968206080,316554367508612480,111240396801,5787,255119156045,162556346386587,254561237365761558,243974348801,74654973966034,676234415514112000,72015078720,255101850445,259053518602446748,244233932801,466296281093428754,677432362949222403,55432000,1061295689147200,676234400964948800,61192608081280,415965708293010,487260128564339520,79262416896000,299582727477458,1061223697851200,162556351214400,1016013160453261,1010541828416640,6464640,465697334640845645,79262416908483,140239044622739,86926031058,89937204831,5787,255067239501,676234418836789147,162556349883200,329731693588379155,243974348801,242918708754,465697313510708754,111874480752320,5005,255119156237,162844311570587,332427023119361558,171983052801,1011405717518107,4313920,466296302275482637,677132852334186561,254561256367308803,21919040,462256115929920,1198007180518720,581298039091082560,379322142160000,485463225835902080,465397840033484802,584891844584756800,233919795201,470489036243869760,581298039091082560,462256116196160,163636222285120,1015149264905365,162772326774720,676533902628147200,470489063171379201,898523392087360,79838355338560,1015437230089369,140023078811200,14107,348898643879220754,316554367528842560,183231692801,465697334692763154,21619520,1061295689945920,677132852342286080,258155028176106880,183231692801,112090447886107,466296281093429462,348898616934400003,466595747017512320,86908723203,411358265354588,162844318029120,14035,255119156771,162844311569805,332427023119361558,171983052801,74654973957005,677132871318425600,72015078720,255101851171,329731693588378765,329731654287360001,466296263174231360,113098326020161,139735105550741,91044763871,715665473545938,1010325854857280,1015581220796480,23824320,1061295689945920,677132852339028800,258155028176106880,183231692801,112090447886107,112810360846037,0,1038690423268160,468392649709192000,1310025619776640,898451383473280,254561222730068800,334223944869068803,99991756801,299483791369938,484564774442399040,242918707201,973682278417805,484564774445860160]
def tc_h_0_0_p24_1 : List ℕ := [163122585602,98884200021,678589956105884,117129845364480,379322138629714,583094941829836800,959643979216000,484564774442632000,466296291303731202,162556355802880,465697334658152661,676533884751474883,254561256367308803,21910720,462112135754880,1198151197713600,580699071508354240,379178159568000,484864258249966400,487260156768153602,310564691664090240,329731654287360001,580699071508354240,74654978265920,111084648018,329731693588379155,243991654402,5729,111084647437,676533903735707155,580699071498969283,158900019201,140167053326107,140455018510427,89937204045,676533903735705600,310564725334323203,1197935169753920,9393280,249667892237,112522395653325,140167053326034,254561237365760000,236134912003,90179483547,415965708293778,312062110638233280,465397839929651202,162556355798720,680127717088770259,484564774442365760,244130099202,5729,465697334658151437,1061079716324160,439722835980483,679229238825371520,244130099202,242918708757,465697322457702400,1061079716324160,679229238825371520,98884198402,39145268757,1061295692167360,676533884759566080,79910345041280,762243842053022,310564691661140800,310564691640320001,583094941839246720,466595786032230404,379394133456000,487260128584062080,26910208003,162628341977920,470489036243871317,583394425630602560,379322148021440,74654973952000,411574239238419,677132879452057601,676533918272409603,484564774442399040,172104192002,242866792021,244130101145,242918708755,465697313510708755,1010325899994445,216025817283]
def TR_h_0_0_p24 : List ℕ := [tc_h_0_0_p24_0,tc_h_0_0_p24_1].flatten
def tc_h_0_0_p25_0 : List ℕ := [470651919683379200,412621272053120,898541315597120,19058045760,255119156771,162844311569805,332427023119361558,171983052801,74654973957005,677132871318425600,72015078720,255101851171,329731693588378765,329731654287360001,466296263174231360,113098326020161,139735105550741,91044763871,715665473545938,1010325854857280,1015581220796480,23824320,1061295689945920,677132852339028800,258155028176106880,183231692801,112090447886107,1011261734926037,242785108800,254561237372296210,299594927923200,163420246233920,83869859853581,299594927923200,62056501465920,982321233933581,99991756801,299483791369938,463120007172163,310564691664102720,316554367494235520,581298039086256960,171983052801,116697890825953,312960588864104028,1038690423268160,25430080,681325625361318084,79262420481920,310564691657632022,105598771203,659800227850590,117129845339520,463120007173714,1038618436822720,467494198335112000,158605824002,679828234543412045,310564691664090240,112090457327680,681325644397466450,92152320003,329731668997121037,92152320003,100199425618,299483791369938,680726657785366400,98936115201,111136564237,235027355870,374138765318101,485463225835902080,487559640594124802,79262423360640,249685199062,1197935165446113,466595746962966400,79262426339200,310564691657632022,321572659203,762387824645261,41358720,440226778555200,416253680273600,415965715018880,581597522877350720,86614528002,117561786373787,111874473998427,98884200027,163204268038433,412294152206427,253063803740304960,486661160960000002,74654973956161,255049935058,360316436489485,487260128569460480,112090457327680,681325653517517645,487260155435622403,411358272116480,462328102912000,89937203201,117129838601950,681325664471962637,680726684706099203,79262423373120,242936015062,484564774441323167,416829610570881,415965708293790,299483791368322,416829627926400,26761280,111136564237,162844311570197,310564709586229142,379394133456000,584891844584727680,898550310195201,374156711219201,113137480693120,243170397782,470489036231141261,581298039091086720,466595786084147204,89937203201,677132871318425600,299582727475201,1061223700871360,163492241290560,1014933291013261,679229238829910080,312960588916019201,485463225833788800,243091763203,72049658581,72012916636,143999907538,172034979541,487559640594134753,710842063476482,329731961306009603,163459396597120,216033910428,299589580507233,287965184001,111284419550,329731654347357078,329810916710792461,677432363243417600,321572659203,112162439174422,163191808850,374138765317782,79262416896000,411574239238421,677132879452057601,680127723768729603,484564774442365760,99109171203,249667893467,470651919683380767,412621272053120,898541315597120,1198177953781120,379413187757760,715737508886400,715737506190720,253124636344320000,484681578135041101,1038286765568001,113126402446720,484564801614326742,484681256343944978,485762724209152000,329731687894835203,466595746962916480,379394133456000,21619520,415965712868160,72015078720,244026266445,329731682287822741,98884198403,249667892827,310639346614277714,464040199913484481,253139898499080323,416613629957010,484564792366387200,415965712868160,74654980753600,254561241865217037,249667891203,417045577733714,485762724209152000,253063837306675201,581597522845173120,74654978265920,235183104850,898557059380754,465398054640230403,60832645120002,416829603858910,116769891576000,470489063413659222,462976034019200,581597522877350720,90283315202,299483791365787,488158607917260801,462688062907200,74654983416000,960507871237197,465397811833456320,583094981113548801,242866790403,299655930164767,299699806323840,26761280,111136564237,462328102930582,74654982030720,332427023119361037,244043571201,462688059397727,679828224333107200,111223091204,310564709586229475,163278336001,1038618427406107,439650851190720,1011261734924483,287965189727,1310097604614422,139807106241920,243974350418,677432363243417600,299589390131203,111136563204,332427023119361558,100060979202,5197,111119258701,470489036243871317,581298039091082560,378746217703360,584891844584727680,310564691640320001,581597522882446720,462256116196160,411646230532161,487260128580917120,466296290092339203,677432363174195203,310564691667035520,321572659203,116481916933270,715737464841942,60832645120000,1315640934406422,139807103579520,484564813565749462,58647680,1015221262939520,72016680320,111067341901,254561237365761558,89937203201,117561786373787,411358265358037,581597522877350720,90283315202,117561786373787,485762737655603200,72016680320,111136564045,74654973966115,230943232850,249667892754,465397839929652754,310564691640320001,466296263174235520,581597561966387204,74654978265920,91200512850,140599001102098,677432354002227200,1198007182120320,466595746965595520,254561240601907203,1015221260809600,23824320,462328107225920,677432336132023680,162844319630720,661024079878422,583094941836605120,469291101121136320,898550379417601,253063962305024002,253063803699200002,253124636350856205,310639346614277731,676396957237260481,677432350679552000,308126208003,254561249618127058,484564774442403200,17945907201,162556350948160,253063803716511317,348898616995722560,378746217649280,465397811832150080,466296291303731201,242866790403,144040953805,86704572257,99991763228,310564691640325787,79910342873920,116481916933010,487260167618765837,1062231581873280,465397811831821440,26761280,466296302292788045,466595786084147204,254561240601907203,489057031312803200,466296290040422403,1258767810572481,676397273375949901,898694319556800,710842115085440,253063818322432000,412582123911360,680127690234790720,164143616003,440226775045217,24073920,74654973956161,361540288517197,74654980732800,679828221010434270,466296263208900800,680726684654182403]
def tc_h_0_0_p25_1 : List ℕ := [60832651597120,679828225440667870,465397811834820800,487260155660595203,716169412612162,898622249576028,310564691640320001,310639346620808397,310626748137477731,416829603845205,716097421321950,329731960198452827,162811474928960,216032288355,98936129237,374138769625920,488158579937691520,310564719796531202,79262426339200,255344130270,112810360846037,310564691640326433,1310025622721920,1010613822657920,61192605913920,5270,111136564237,162844311570197,310564709586229142,299555782656003,1061223700871360,79262424970560,112090447878421,162066946273,112810360846101,255119157462,332427023119361941,485762737586380801,172034969602,242866792033,244130101153,898550310196767,79262490698560,466595786232004182,469291101113050838,58435523,111136565462,977713790989517,162844316398400,72043225280,1060647763981517,61192606446400,716313395205022,310564691661140800,112090457327680,681325644397466701,310564718446694403,111514522084160,86701056850,5778,100199425618,378746208261197,72015045440,111136565462,977713790989517,61192609641280,659800227845211,488458063749481280,117201836656320,5714,310564709586228237,258155028173939520,310564719796531202,1062231581885760,163636223907520,677432355109787547,584292877003380480,484564774444566400,71991296002,463120007173790,310564691664102720,1061295695041920,581298039086256960,677432354002227201,310564691657625600,111188480001,72043226837,1060647763981517,75230912394560,116985856009369,681325644397466701,329731687946752003,334223911183156800,171983052801,172104193621,465397839946958433,162844316132160,440082792462428,488158579986022400,329731681249484801,162844316132160,973106348038422,329731654312744320,163060294849920,321624577037,762387824645211,715953445467520,60832645120000,117705768966115,484564802490164822,310564691664356480,485762743193395203,488458063732225600,738990657753920,487260128564422720,583094970037964801,487260155435622403,680726657785050240,583094981009715201,99109171203,60832645129881,9165,86614528845,1061007720461517,60832649966400,680127708124468045,316554367508575040,111240396801,466296302483150427,117201833403200,111874473998755,465397839946958427,310564691640320001,74654978265920,361540288517197,487260128584112000,162772324569920,112090447886755,329731681232181473,1010613822657920,488158680122742720,415965725597761,72008609922,488158680116224001,111326924801,462328107225920,677432336132019520,61192609678720,415965708301590,584891844584727680,89937203201,72043218517,72012916636,72008615698,143999907538,487559640594134753,710842063476482,486661333064192003,79262490698560,583394464862404182,584891844578011228,310564691665750083,677595180367877197,299555782656000,111292313601,379826077701717,484564774444516480,162844316132160,140455018510428,898667347970271,98936115201,1062087589894111,581298039086523200,163492239680640,111136564301,463120007173790,6477120,90283316245,680127729462273116,92152320003,463120007173215,75230910797120,715449499654422,58660160,235338854404,163492233234915,90283316306,383353651213589,677132852291721280,170927411201,678589956106590,484564774447178880,354289325237261440,738702693102400,258454511981806400,679828234387660801,79262423360640,255344129119,898667347969183,243974348801,439218896910751,680726657785366400,312960588916019201,172034969602,116481916933793,329731681180264670,1010613822657920,598967589238720,116481916932162,98884200670,463120007173790,253063803740288320,329731682339737602,1062231581889920,79262425020480,255344130262,71991297953,89937208397,310564691640326425,466296263174235520,581597561966387204,978361716176000,484564774444516480,105650688003,312960562023122517,75518873853462,678330787447718081,299726710067201,171983052801,162628337678101,177572762765,116481916933005,26892904670,329731654366046400,162556355773760,681325644397467858,973990404608003,712065970062720,116985897371200,329731673340843341,583558205777054742,1038474444812483,310564691657627545,111188480001,314158515220993557,183127859203,329731673340827225,582495974256580800,374138765316160,680726657785366400,312960588916019201,470489036282840640,329731682408960002,79262426339200,255344130270,140599001102425,4581261,583394425638502400,255222988801,162844311565645,162844311570194,215973890268,75734843409805,379826077702108,466296263164825600,973106351568000,484564774477243200,99991756801,235183105557,973682278416640,348898616994391360,99991756801,711058030597269,331229073285514560,465397839773900801,171983052801,581298059190785621,487559626957312002,465397839773900801,9409920,117201829906194,462760050694108,466296263164825600,116481920443200,310564706350081554,99991756803,659800227849877,162844320961920,162844311570585,374138765318108,79262416896000,411574239238422,287965184001,310564691640322261,348898616992793920,465397845363609603,26944819201,973106351568000,466296263169672000,484564774476744000,348898644986777602,253063803741885760,465397839773900801,9405760,465397839773901645,170927411201,116697890825165,680127723786037462,484564774476976960,243974348801,462760050694113,75230910797120,13590,255119156771,162844311570581,374138765317718,79262416896000,411574239238421,677132879452057601,680127723768729603,484564774442365760,105789132803,112090447878428,163191809045,100164814421,117561786377938,112810360846034,140599001102105,299555842665945,17309761]
def TR_h_0_0_p25 : List ℕ := [tc_h_0_0_p25_0,tc_h_0_0_p25_1].flatten
def tc_h_0_0_p26_0 : List ℕ := [677549681868816640,581709685260294430,329807317139472643,1014933291021590,1061295685648640,677432336133621120,314927308801,416253673481430,41342080,1015221259707200,60832653198720,711130021893778,487260128564422720,253063803699200001,581597522879784320,415965711803200,61192608081280,111874473997330,89937204237,484564789043712000,299582727475201,1015149268411200,116481925002560,411358265357345,1038618431705920,116769888576640,27187099225,1015221259707200,79262424974720,112162439173778,86701056850,416613629957197,79262416896000,411574239237778,485463240417792001,484564808010649603,465397811829936960,465397811833456320,253063803699200001,465697295588836480,79262416908483,139591122958099,86926030418,416613629957197,79262416896000,139591122958099,253063831699661837,465697295588836480,977713797760960,1038618433856640,74654980416640,465397839929653145,24065600,1061295689945920,677432336133621120,254561249618124801,485762709625148800,310564718792806403,21619520,462256118346880,1198007180518720,581298039091082560,379322145354880,58647680,112090454602880,249564058765,111874473993377,105650689941,163204268037197,14427,484564808027956365,258155028210718080,98884198402,582496007802677147,6535360,255119156771,462328102930582,61192608081280,416253673481430,21619520,462256116196160,72015078720,255101851171,329731693588379541,243974348801,163204268037727,412294152206427,116481916928000,1010397839366419,1061079711760643,116481924994240,415965708293267,21619520,1061079716324160,74654982018240,676533912682701837,680127717088768001,484864258251031360,99143782403,249667893467,465697323565260800,1038042501604160,465397811811637120,677432369750323201,74654983374400,762387824646105,9942,585490831165781645,489655998897638102,316554367502145622,485762709624068045,487260128566560963,74654973952001,484564793473947218,332427036704256001,470489036282012800,249667891203,310564709586228754,100251340801,416253676987200,60832653198720,139807096837782,235183104850,485762724209152000,253063837306675203,466595746962916480,978361716176000,74654980416640,5197,253063831699661837,465697295588836480,1015005286884160,116481924994240,111874473997523,582496002316801622,98884198403,898557059380237,465398054640230403,28076430720,299555782657631,583094970003353601,440226778555200,258454511967787200,485762709585920001,116481923675520,139807096846098,105823744845,959643975685718,465397811831821440,299699817164800,140455025280960,960579862542431,439650852750720,489057031314953920,440226778555200,62128495249600,216025817280,5778,484564802490164822,581597522879767680,440226778555200,254561222679786880,242866790403,585490826732033942,254561249618124801,100147507201,242918708833,416613629957714,1038618434185280,486778146822464640,484564793473945600,415965711803200,79910345361600,412582117389330,21619520,60832645124161,484564793473947218,486661189254656001,470489036281992000,249667891203,117561786374105,1038474444814427,488458063731930240,60832645121631,139807096837782,100060980301,332427023119361942,253063803699200003,581597522879784320,415965712868160,61192608081280,374138765317270,79262416896000,411574239237778,485463240417792001,484564808010649603,465397811829936960,583094969934131201,98884198403,5197,100060980301,253063803716511702,581597522845173120,977713797760960,79262416896000,139591122958099,253063831699661837,465697295588836480,977713797760960,465397811831821440,583094969934131201,310564718533222403,582635997265925197,253063803699208323,488158579995465600,183352832001,416253673481377,24073920,116481916932161,678929769636353630,111361536001,1011549700101022,465397811833456320,374138769625920,1038618436847680,58381440,116481916936322,960507871246110,583094941803304320,140023078798720,28121601622,299483798144960,117417803780161,585490826732033947,100285952001,5023,484564802490164822,581597522879767680,440226778555200,254561222679786880,242866790403,898667347969554,584292905168793601,258454512003712960,583094975385395203,100147507201,585490826732033633,258454540238336001,898667399884800,24036480,116769888859520,243974350418,585490826732033942,98953420801,1010325848077330,60832653198720,112162439174115,416613629957010,1010541828745280,487260128566490240,583094970037964801,26892902403,116481916936322,678330802053633630,254561262026240001,470489036282062720,89937203201,163636215813787,1038474444814427,680127690202330240,140023075033920,465397811790755547,715953438732482,463120007173785,677432354002227200,321572659201,139807096838422,235183104850,677432354002227200,321572659203,112162439174422,163191808850,715449499653782,60832645120000,139807096846102,99991757645,973466304521878,116769888576640,310564709586228825,253063803699200001,74654980682880,111946465285778,243991655501,258454539944142739,582496001088102403,1015437236544640,74654980479040,5197,484564792366388237,465697295591503040,1061079716324160,163636223874240,1014933291013203,162844318079040,105650690265,14102,348898650541876237,316554367527515520,177590067203,582496007802676754,89937203201,310564691640326427,678929755091785600,111361536001,712065908741275,583094941836605120,299555782656003,1061655646692160,581597522877421440,678929781906022402,74654982043200,898557059380237,329731654287360003,581709685264869325,348960673431566430,1038258470925662,710842056713886,583993407775232000,117345818944640,236429108310,416613629957726,72008601600,466296291355649554,111874482083520,111874473997342,89937204754,486661189029685153,598967589184640,488158606809702402,140023075566400,230891316754,374138765317714,584891844550153920,310564725403545601,105685299201,140383031513920,332427042103604757,468991617326593920,310564719796531202,581737329922265920]
def tc_h_0_0_p26_1 : List ℕ := [33763225600,584292876960669761,411646235108160,469291101083346880,79262423664320,469291121533646358,299627808563200,117129846704000,172190721618,412222160905502,584891844551485120,105685299201,140056730113953,140383031780160,332427042068993165,468991617326593920,100112896002,299483791365197,582495994356224001,140167059789120,236134913945,416613629961875,60041280,255257601101,738774679565342,583094941801690240,439506870158720,19058045760,329731654287360000,348898616992798080,465397845380915203,677432336133641920,348898616986316800,90179481604,235183105558,416253673481938,332427008426905600,1014933295321920,348898616994395520,90092953604,715737464841878,484564774442120320,83869866304640,360316436490262,117129845322880,379754086405714,466296263164825600,973106351568000,484564774477243200,583094969778380801,9409920,484564789043713554,170944716801,116769882121165,299483791365787,60832651597120,254561249548904018,484564774476710720,163204276131520,1337742262278422,581597522847835520,978361716176000,113098326016000,1337742262286742,466595746965595520,678877924816000,484564774444533120,253063803699200002,581597522879784320,415965712868160,316554367508612480,100147507201,5197,99991757901,253063803716511317,581298039088420160,960723851850880,1038618433856640,117129845056640,374138765317714,79262416896000,411574239238421,677132879452057601,680127723768729603,484564774442365760,99109171203,249667893467,416253673477727,21619520,462328107492160,72016680320,162772320272640,466296281093427200,236134912003,98884200341,254561222656001557,348898616990630720,312960588916019201,171983052803,581298059190785621,86614528002,677132879157864018,60832645120000,98884200018,659800227849877,462328109655360,163492241294720,13581,255067239501,310564709586229139,462112135754880,163492239684800,416037699593421,41342080,1015005286884160,60832653186240,484564792366388818,170892800001,111874473997522,412438134798034,58664320,139807101412160,249581364365,738774679565537,678929755036890240,60016320,139807101678400,249581364301,738774679565342,583094941801690240,39154677120,299555782658271,583094981078937601,100199424004,379754086406435,162844311552000,680127729462274262,321572659203,411646230533790,485762709625148800,485762709585920002,116481923675520,139807096846098,105823744845,973466304521955,679828206410970240,469291101119501440,58685120,79262416900161,974402191374038,465397811816129920,299699817164800,584292877022029760,236134912003,583094968670824342,111223091201,416829603858913,9464000,302882612310,978721669126431,335122362605908800,332427047779840001,484564774481806720,100060979202,75950817284160,255309517837,79910338566102,306257204242,1281805025293526,466595746960840640,172052275202,361612279817362,1010325857507200,83869866367040,659800227850262,679828206408095680,411358272112320,680726657782974400,354289325238896320,898667399884800,26752960,162844320961920,255274907870,416829603858582,332427008433386880,244043571202,1337742262286047,466595746962966400,485762709625148800,898667347968002,99991756803,485762737655603200,1014933297738880,60832653198720,411646230534115,465397811828892800,253063837306675203,489655998899038400,90283315202,117561786373787,411358265358037,117129848035200,462688059397714,1010541831407680,598967589238720,163420241924162,314858088027,762747781125790,485762709624046400,111223091201,249667893473,484564774455099520,258155028211017600,105598771203,462688059398107,1038618436847680,79262416896000,960507871246038,465397811816129920,678330821124403201,79262416898265,462544076818910,79910348024000,712065908749593,310564691664385600,299555782656001,163060289753920,111223092301,379754086406435,487260128583866560,249667891203,163636215814105,1038474444814427,216025804800,255171073101,738774679565342,583094941801690240,89941517120,72051305945]
def TR_h_0_0_p26 : List ℕ := [tc_h_0_0_p26_0,tc_h_0_0_p26_1].flatten
def tc_h_0_0_p27_0 : List ℕ := [462328102928640,677432336132023680,332427008486901120,99991756803,172052276818,677432350679552000,316259840001,177590068822,462328102921377,489057031314953920,116769882112000,299589390132822,462328106427200,61192608401600,13345,244043572822,253063803716511702,466595746965578880,959643979216000,310564691698701440,416469656769920,1010397846144960,74654980416640,111874473998427,100112898262,485762709585921631,439290894939520,677432355109785601,254561250950656001,55506880,1015221262939520,72016680320,111067341901,254561237365761558,89937203201,117561786373787,111874473998037,416613629957197,1038618434185280,74654980416640,465397839929653145,24065600,462328107225920,677432336132019520,61192609678720,415965708301590,584891844584727680,17945907201,162844315865920,287982495702,112162439174422,235183104850,677432354002227200,299589390131203,111136563204,332427023119361558,100060979202,9938,244043572822,676234415514113942,489655998890909761,234006323202,486661200105268754,89937203203,465397838683649631,469890068702516800,89937203203,310564709586227200,462112135754880,79262423364800,139591122958739,90041039073,140455018509325,310564691640322262,581597522882446720,462112135754880,112162439172161,162032333910,111946465294105,244043572755,581597556428595200,1061295690478400,677432336112633920,677432362949222402,374138773403200,74654973952000,1310097604614422,439290897601920,677432336077211520,244130099202,310564730785589147,60016320,1360779481838400,258155028212315520,183127859203,140167053317714,105650690262,677432364056780800,308126208001,254561256263477462,484564774477014400,86614528001,329731654287361037,439290897601920,677432364056780801,680127710339584001,56496960,1061079716324160,74654982018240,676533912682701837,680127717088768001,484864258251031360,158605824001,242866792031,244043572769,6111,111136564237,162844311569805,361540288518102,487260128586741120,583094975471923203,33763225603,0,242936013901,139807096845645,321659188754,215973890262,375146643473805,978361719121280,485762709627262080,71991296001,484564792366388310,249581363203,374786686993805,485762709627012480,90023731202,348898643827304018,253063803741889920,487260156543180801,333924427390170240,71991296001,310564706350081557,236134912003,116481916933778,39145269147,60832651584640,711130021893778,485762709624046400,24073920,253063830644019201,111874480714880,233919796050,678929788707124818,439290897601920,462328102928641,61192608081280,13590,255119156771,287982495702,112162439174422,163191808850,715449499653782,116769882112000,139807096846102,299594858701901,172277248001,416613629957217,489057031312499520,465397811831833920,411358272112320,21619520,462256116196160,72015078720,255101851171,329731693588379541,243974348801,6113,255119156237,677132871318427542,466595746956189761,158900019201,112090447886107,112810360846037,89937204822,677432355109785600,299582727475201,677132852334182400,74654973952000,982321233934037,411358273418560,6477120,233919796050,112090447877325,715449499661525,83869866583360,360316436490261,111874480714880,253063803699202261,411358272074880,253063803740288320,677432364108697602,163492241294720,415965708301581,584891844584727680,310564691640320001,139807106241920,299594927924301,98953420801,761811894277022,583094941836605120,60016320,139807104910720,255119156301,761811894285342,583094941801690240,9409920,111136564818,162844311570198,258155047361537942,183127859203,374138765317785,74654973952000,1310025613318422,139807106241920,235183104850,1014933291013778,8091200,581597561966388237,116481916932161,112162439174422,235183106265,677432354002227200,299589390131203,462112135754880,163060291921280,715737464841430,484564774444545600,465697295623181440,582495974253864320,582495974255216320,439506866393920,898557024772161,17309761,488158607926672338,310564691664408668,329731654304670797,116481916929101,1281805025286422,139807106241920,235183104850,360316436485778,4313920,581597561966388301,116481916932161,83869859846422,235027355871,676533903735705600,310564725195878403,116481921241920,111946465286419,163036059871,659800227845779,1010325854848960,1015221262719040,25421760,462328107225920,677432336130388800,258155028177704320,183127859201,140167053326107,439938809870427,249430459200,314757479435851730,299727765708800,163420246233920,83869859853581,299727765708800,62056501465920,383353651213581,171983052803,299483791365779,1062087589900481,62056505218240,243974349837,235027354657,715521490953875,253063803737326400,111874483427200,466595765992346643,243126374403,215991210240,329731669204789475,72052606080,710914048013517,676234400934934400,487260143165952002,680726657785050240,466296302275481601,348898637095424003,253063803741877440,487260143165952002,411358274787200,163636220121920,329731672475547547,348898616995780800,314757482665267201,348898616990896960,677432364056780803,100009062402,1061295685636160,580699071508412480,74654980682880,163420241934098,411430256653581,484864258250765120,158605824002,465397839946958431,162844316132160,1011405717518038,470489036295782400,679828239942758403,1061007725028160,233919795201,678229999634195,253063803740546240,487260167618764802,680726657785050240,466296302275481601,348898650697625603,253063803741877440,487260156768153602,411358272116480,1014933291008000,89937203201,117129838602582,681325664471962637,680726691455283203,79262424995520,249685199062,484564774476770911,162844311552003,74654973958422,235027354701,679229266804942733,89937203201,111514517509261,158692352850,715089543173773,117129845376960,98884200028]
def tc_h_0_0_p27_1 : List ℕ := [310564709586227200,374138772042880,487260128580917120,162772324569920,140167053326755,329731687981365473,1038690428097920,253063803724621760,488458063749481282,716097428096962,487559784490188801,299699806323840,310639346614272000,488233252836660818,313035231862579201,470489291345715201,487260300681523202,79262490432320,681325664481373781,583094941829851228,25405123,89937204237,712065908741022,74654980720320,679828225440667870,583094941839300800,680726691524505603,74654973952001,321659189462,105702607062,332427023119361037,310564691640320003,580699071508366720,466595786084147204,374138769625920,74654973952000,676533912682701837,329731681197568001,580699071508354240,374570722543680,584292876998792000,462760060097920,61192608068800,116553908233430,659800227845788,1010325854848960,1015581219199040,439650852788160,329731961306009603,163459396597120,216033910428,105754536031,416829610570880,329731654308979520,677432356217344001,299555799961600,674736981955699520,254561242817024001,677432336111822720,99905228802,583094981113549837,79262421476160,139159175182755,578902187752346637,974114229712000,253063803723236480,488458063749481280,117201836656320,5714,310564709586228237,258155028173939520,183127859201,677132870210868827,583094941839300800,140167062767680,583394464714548301,599145328537603,316554367502131202,677432336094468045,679229238828320963,487260128566756481,79910338560001,412582117389330,74654980682880,676234429047093458,465397811834820800,310564718533222403,463120011481920,677432350679552000,677432336132019520,61192608081280,13590,255119156045,162556346386587,332427023119361558,99991756801,253063803716509760,466595746965578880,1015221262939520,313260045839861120,98884198403,74654973966111,582496002316802262,111240396801,1015869177861723,310564691698701440,74654973952000,676234415514114258,79262423364800,140167053326739,90041039058,111874473998111,465697310188034262,244233932801,466296281093428754,1258767810572481,676397273375949901,898694319556800,111874532365440,3516045,163492233220161,361612279813717,60832645120000,1061007720462107,254561222681405120,99991756801,6428,105823744845,484564802420942358,1015221262939520,313260045839861120,98884198403,487559626957313563,465397811831838080,253063831924633601,1062231579252480,163492239680640,216025817280,411358265357343,411574246016960,163636222576320,487559626957314271,898451377670080,4163,244130100045,439650844686738,484564774441321600,117201833403200,1010325848078038,465397811834750080,415965711824000,489057031334926080,253063803699200001,466595746964318400,898695348428803,484564774420480001,116769888842880,139807096846102,105823744845,978361712645718,581597522879501440,90179481604,117129838597793,411358265358427,487260128566827200,112090457327680,466595775112397645,488458090601062403,680726685917491201,60832651597120,255344129628,60847268353554,959643980027200,484564774444320960,89937203201,486661160977309760,470489036281992000,253063831699660801,117129847985280,255344130258,83869859854034,329731681232181473,60832654513280,255344130258,111874473997645,680127690200180557,60832645122271,308126210262,254561249618127062,56534400,1061295689147200,676234400964948800,61192608081280,415965708293270,72008601600,111067341901,485762737655604758,321572659203,417045577733261,487260128564339520,465397811833456320,183231692801,411862204421793,4313920,466296302223565901,60832645124161,83869859854741,91044763858,411358265358113,1010541828720320,488458063731930240,4313920,466296302292788301,60832645124161,680127710339586262,56496960,1061079716324160,74654982051520,676234415514114258,163492239684800,415965708293261,679229238828570560,243022540801,1016013160453714,487260128566490240,465397811831833920,599203722478400,675062382600320,585490812132640960,100147507201,72008605760,412582117381022,74654980732800,679828221010434270,466296263208900800,310564718533222403,163636220121920,679828221010433557,163420246500160,1010325848078755,898595391283200,465397811828942720,100199424001,679828225440667157,83869864686400,14623232845,72008601600,98936117471,5023,244130100045,439650844686738,484564774441321600,111240396801,585490826732032000,484564801382604801,116769888842880,1337742262286102,465397811829708160,253063830747852801,1010613820020480,488458063731930240,117201833403200,111874473998755,898667347970271,230908620803,117417803781714,117129838597717,253063843000219873,62128495220480,72043225280,487260143165952000,255049932803,360676392966107,60832651850880,242936014428,1061007720462034,61192608064640,762243842053778,24098880,440226778555200,484564774478878080,17318083,116481923658880,244043572822,585490826732033942,98953420801,1010325848077590,314757464796661120,100251340801,249667892827,417189560325714,163636222576320,487559626957313557,465397811831838080,487260128566810560,112090457327680,681325653517517645,26892902403,61192601608322,412582117389342,310564691664406400,680726685917491201,79262423373120,679828221010434270,348898616995780800,310564718533222403,487343998412007360,487559784490192962,659800279766674,72008606605]
def TR_h_0_0_p27 : List ℕ := [tc_h_0_0_p27_0,tc_h_0_0_p27_1].flatten
def tc_h_0_0_p28_0 : List ℕ := [310626748137476160,1061295685637205,416829603845731,716097421321950,329731960198452827,162811474928960,216032288355,310564718585153237,163492233217037,216025817280,411358265357535,111874482075200,677132870210869471,898451378468800,1061223694348483,75230910784640,416829603845778,678929755037156480,177641984001,487260143165952000,255101849603,374714695689874,74654980682880,242936015061,117129838601877,310564718533224670,1010613822653760,299483797837120,462688059396161,75662860187200,715449499653778,117201836656320,677132870210868754,583094941837940480,144017203200,170875496670,9374,244130100045,710842056718741,484564774442132800,100043673601,140023070725782,466595786066842637,98936115203,677132870210868818,466296263208900800,162772324569920,112090447886755,254561222660314957,470489036282824000,172190720001,677132871318426445,162772324569920,982321233934755,299483815142720,470489036247451520,172190720001,679828224333108827,163420246500160,1010541821966755,898523382681600,465397811829741440,172190720001,679828225440667154,83869864686400,463137953076237,677432354002227200,677432336132019520,61192608081280,13590,255119156237,162844311570587,332427023119361558,99991756801,287982493760,112162439174422,255119156237,374786686994582,485762709627262080,253063803699200002,299555809354880,116769888913600,738774679566102,465397811829691520,416469656769920,310564691699021760,111874482075200,412438134798105,74654973952000,676533912682701837,329731681197568001,580699071508354240,374570722543680,584292876998792000,677432354002227203,116481916928000,72008608019,677432354002228758,332427042017075203,486661160998950080,582496007854592003,484564774447220480,99039948801,310564709586227200,310564691640320001,116481921241920,111946465286419,255067239501,312361633724110739,230597120001,679229277949749151,310564718550528001,580699071508366720,583394464714547204,379826082313600,484864258249966400,488458063749543680,584292877001741440,487559640490291202,253063803699200002,583094941839246720,466595786014924804,90023731202,111874473998748,230597122262,253063803699201037,74654983345280,329731681197570258,583094941839234240,361612289201280,465397811832141760,111874480452800,1011405717517325,4313920,17945908237,39076044804,1038618431705920,468093165917832000,583094941836301440,61192601600000,982321233933330,375146651555520,484564774444516480,171031244801,117129838601362,676234440122676754,111946474677440,255067239501,312361633724110747,310564691640320001,116481921241920,111946465286419,255067239501,312361633724110739,158605824001,117417803785939,140455018510034,112954343437325,310564691640322262,583094941839246720,466595786032230404,374570717705600,253063803743246080,465697322475008003,310564691640320001,466296263174235520,581597561966387204,978361716176000,484564774444516480,489057031332238720,1015437236544640,310564691665750080,72008601600,162772320272640,466296281093427200,236134912003,98884200341,254561222656001557,348898616990630720,312960588916019201,171983052803,581298059190785621,86614528002,677132879157864018,60832645120000,98884200018,659800227849877,162844318295360,677432355109787542,680726684706099201,56268160,113098326020161,139735105550741,111119258701,312960601306830357,100043673602,117561786377938,112810360846034,140599001102102,310564691640322262,466296263174235520,581597561966387204,973970248201600,486661161004021120,582496007854592003,58685120,1360779481305920,316554367528846720,111136563203,111874473994588,310564711801346262,1277197634258517,466759206335478221,898667399898838,348960673431564480,1061295685645662,416829603845726,710842056714270,353989869509120000,99091865603,416613629958110,72008601600,230891316754,117345812485714,466296302431233554,111874483427200,253063843034829837,111874483427200,253063818322434270,598967589184640,258155055045222402,98884198403,374138765317790,163636222576320,348898656218113554,74654983395200,411574239238431,353989856097280000,99091865603,117129838602270,466296302431233037,74654983395200,329731961306010637,163459393668480,4847565,462976024580161,469291101083346880,487260162305945601,112162443748160,469291121533647071,598967590836160,679828234543411202,164437811202,439866818565726,163636222285120,98953421901,329731693622990357,348982486800721280,353989856097280000,99091865603,360316436490270,21619520,111946465284161,411430256653645,487260128585422400,163420246766400,680726697044993557,163420246500160,255257601165,230891315203,716313395205714,466296263171290240,163420246500160,677595200528897165,299555782656000,411574248679360,21619520,1061295689945920,583094941839284160,86701056001,100199425618,1197935165445778,466595746962966400,163492242659200,255119157462,374786686994582,485762709629974400,253063803699200002,489655998899038400,116769888859520,243974350418,973466304522262,1010325854528640,468093165919504320,172138803202,487260143165952000,255049932803,374498721802267,60832654554880,255344129628,465397851057153554,162844316132160,412294152206038,299555799961600,466296263174272960,91304345601,715449499653778,117201836672960,677432355109787154,584292877003380480,79262423664320,255344130262,215991197760,462328102925535,465397811814832000,112162443748160,898667347970271,236134912003,140023070725714,98936116754,72043225280,412294152197343,487260128585447360,162772324569920,680127729514191071,162844316132160,258155042862080000,679828224333107201,348898616995764160,162844315088000,598967582729938,258454511982638400,244130099201,111874473998750,86908724050,255759172531200853,92152320003,488158598104987218,100043673602,439506862085782,163636220196800,335122381585307157,468991617328158080,71991296001,1062087589901535,254561222681405120,76094804206720,234075546642,116481916933325,100199425051]
def tc_h_0_0_p28_1 : List ℕ := [1197935165445778,466595746960840640,463120011481920,581597522882446720,90092953604,316554386676737110,92152320003,715737464842590,258454511982625920,469890068702221440,171031244801,673982513161947,163420245510080,335122381585307154,469890068702238080,287965184003,1361715363853599,79622382823360,978289721349022,484564774442632000,462760055330560,41342080,111326924801,1310025613318421,581298039086331840,307157094401,316554385551873045,92152320003,715665473545938,489057031330092160,584891844584461440,171048550401,678589956106590,117129847985280,463120007173714,1010541831357760,83869864761280,488158598104987154,171983052801,375434608644160,466296263174281280,312960581284249601,75230908717120,383353651213532,484564774444516480,158605824002,465397839946958433,80558264804160,440082792462428,335122362601062400,327335424001,258155047361538271,235269632001,415965708301645,253063803743254400,487260143477452802,680726657785050240,583094981009715201,92463820803,659800227850265,117129842182080,98884200670,466296302483149855,80558264804160,85165703182755,72043225280,677432354002227200,255274905603,360676392966107,487260128584062080,162844316132160,1011261734926038,465397811834804160,116481920464000,715449499653790,488158579934105600,111326924801,1014933291013717,1061943607308483,334223911183140160,171983052801,117561786377941,329731681180264028,1038690428097920,25430080,100199424004,1061943607310038,4163,677432375357339870,581597522882446720,100199424004,678877921285718,469291101119784320,321572659203,762387824645211,41358720,440226778555200,898667406686400,24036480,116769888859520,243974350418,585490826732033942,98953420801,1010325848077330,316554367510209920,100147507201,249667892833,465397839929652754,111326924801,249667893467,738990653445727,60832645120000,1015581212678422,465397811834800000,90075648002,5778,100147508045,116697890821013,681325664471962637,680726684706099203,79262423373120,242936015062,898451374089886,4163,244130100045,439650844686738,484564774441321600,117201833403200,1010325848078038,465397811834750080,90283315202,117129838598428,253063830644021473,1062231579252480,117129845056640,98884200670,72043225280,716313395205022,74654980720320,255344130261,466296302483150357,162844316132160,112810360846038,72008605760,72008605760,411574239238431,484564774442428160,329731682287820801,1038690428097920,680127690203981760,314757498378752001,484564774444516480,487260156768153602,411358272116480,299555799961600,677432336077211520,310564719796531202,1062231581885760,163636223907520,677432355109787547,584292877003380480,144017203200,465397851057153627,158605824002,677432350679552000,244130099201,710842056718750,484564774442132800,485463225835952000,100060979201,6105,100147508045,116697890821013,681325664471962637,680726684706099203,79262423373120,242936015062,415965708293726,299627808563200,677432336077211520,310564719848448001,1062231581885760,163636222285120,677432355109787157,61380800,258155028204245122,111136563203,112090447877790,98953421901,361540288516160,488158579943515520,310564719796531202,1062231581885760,163636222285120,677432355109787157,61380800,230891315203,716313395206422,466296263171290240,112162443748160,61231750403200,72043213662,9938,487260128560031385,255067238403,360316436489874,599183580644480,485762709609968960,105650688001,466296302483149837,163780198400000,79262416914898,329731693415323865,465697295623198080,677432336056320001,1061079711756481,310564691665725120,898551365836801,99991756801,711489978374425,253063803740579520,111874483427200,676234440261120000,678330806483865604,79262426289280,1010397839374038,83869869237440,72043218514,299483791369938,462544076804163,310564691664102720,99991756801,116985856009938,26892904028,1360707495160000,162556350948160,583394444622747858,105650688003,738990653446425,117129842107200,98884200670,466296302483149837,1361715363840000,162556350948160,677132891341007065,1062231577060160,230896161600,99178408342,172190725790,86614537165,680726675707192397,74654973952001,314910005462,254561249618127062,56534400,1061295689945920,676533884759561920,61192608081280,415965708293270,72008601600,111084648018,677432354002228758,321572659203,715449499653206,486661161001358720,582495974253581440,111240396801,711489978373778,716169419376320,1010325851579200,23774400,462328107225920,677432336132019520,61192609678720,415965708301590,715737471562880,1010325854824000,1015581220763200,411574244078400,329731961306009603,162235539735360,216032288355,20161037645,230891316050,716313395206422,310564691661140800,112090457327680,681325644397466701,20161024003,230891316050,716313395205731,310564691661140800,299555782656001,86908723201,716313395205731,74654980720320,679828225440667870,466296263208900800,680726677922304003,79262423373120,679828225440667870,348898616995780800,898667347968003,230891315203,716313395205714,466296263171290240,310728111886820160,79281470366797]
def TR_h_0_0_p28 : List ℕ := [tc_h_0_0_p28_0,tc_h_0_0_p28_1].flatten
def TR_h_0_0_p29 : List ℕ := [0,242936012804,462328102925645,111874483418880,162844311570197,1281805025292480,112162443748160,1197935165453590,583394425624732800,92152320003,91304347218,299483791369938,332127524642276480,314910003201,1038186479629525,484564774442632000,172034969602,98884199506,716169412617884,117129843192960,898451374085714,61192609699520,383353651213330,487260128584062080,466296282339430401,41342080,235183104002,1015581212677788,348898616992781440,466595761717862404,334223939158220801,172052275201,439506862085781,3548480,117129838606037,230735565650,116697890821325,299483791365717,56534400,254561256350003203,348898616989852800,171983052801,1038618427406107,313260045836628800,484564774444266880,21677760,90092953604,484564792366388758,235183104001,383353651214422,485762709627262080,465397829805875202,99991756801,716097421321883,117201834222720,465397831934465554,21948160,90179481604,982321233934038,484564774444516480,487260143165952002,23770240,254561249600819201,348898616990630720,99991756803,80270295045778,715449499654107,334223911175065600,71991296001,310564706350081557,236134912003,415965708293778,348898616992793920,583394443774771204,99991756801,60832645129938,98884200028,60832645130265,465397839929652828,17945907201,61192608077120,982321233933517,583094941829836800,959643979216000,484564774442632000,484564774442157760,171031244801,75014930441947,299483791365714,61192608077120,982321233933517,484564774444516480,465397826396672002,112090454640320,39249103062,487559612409767040,253063803740292480,111136563202,28156213468,487260128618419520,61192608064640,462040137741517,466296263164825600,116481920443200,310564706350081554,466296291147980803,1310025613312000,411646239933760,677432336077939520,487260167791820801,1281805034689920,112162448577920,235183104850,677432363243417600,308126208003,254561249618127062,484564774442403200,299555782656001,111136563204,677432363243419158,321572659203,715449499653261,41358720,462040142308160,117705768964161,244043572822,375578591242262,489057031314953920,583094959723827201,487260155435622403,23770240,462256116196160,72015078720,255101851171,329731693588379541,243974348801,374138765318113,79262416896000,72008608021,677432354002228758,105598771203,1015581212681182,1038618435491520,462760057206720,41342080,89937203201,677132871318425600,299582727475201,1061223700871360,163492241290560,1014933291013261,679229238829910080,470489063171379201,581298039091086720,583394464714547204,91304345601,116697890825938,117561786377948,440082792462034,253063803740304960,41383680,1061295689147200,676234400964948800,316554367508612480,111240396801,74654973957787,676234419944345600,72015078720,255101850445,259053518602445965,244233932801,242918708754,465397839929652754,17945907201,162772324836160,470489036243871317,348898616995722560,378746217703360,79262416896000,411574239238421,677132879452057601,680127723768729603,484564774442365760,172034969602,242866792033,244130101153,5727,255119156237,162772320273805,361540288517718,487260128586766080,466296290092339203,99109171203,677432364056780800,308126208001,254561256263477462,484564774477014400,485762724209152001,487260156768153602,310564691664090240,79262416896000,299589390133462,462328109642880,163492238062400,13581,255067239501,310564709586229139,462112135754880,163492239684800,416037699593421,488458063746286400,469890068702221440,584292877002024320,310564691640320001,348898616961115520,581597561966387204,86908723201,1015581212682582,1038618435491520,60832653236160,329731654287361037,411574248641920,287965184001,287965186261,982321233934037,678929755039831360,112090454336640,310564706350080000,466296283308544003,56264000,254561256350003203,348898616989852800,314757492719820801,99991756801,716097421321883,111874478318720,598967582729938,487260128598984000,254561249548902403,348898616989865280,484564774444262720,485463225816237760,348898650593792001,375146649920640,466296263164825600,973106351568000,484564774477243200,171983052801,98884199245,738990653445778,117129842107200,678929794141083154,487260128611942400,711058037056640,677132852303086400,677432375288115201,163492238062400,13581,255067239501,310564709586229147,676234400960102400,74654973952000,383353651214427,1010325854566080,8099520,230683648850,140167053325645,415965708293211,468093165919716480,162015027202,678929781906024027,162628347057280,329731693588379155,99991756801,310564709586227200,462112135754880,79262423364800,139591122958739,90041039073,715521490953165,1010325854848960,462760058804160,468093165919716480,253063831855411202,329731654287360002,583094941839234240,162556349883200,465697334640845837,90023731202,111874473998748,412438134798034,79262416896000,411574239238422,287965184001,310564691640322261,348898616992793920,465397845363609603,26944819201,973106351568000,466296263169672000,484564774476744000,348898644986777602,253063803741885760,465397839773900801,9405760,465397839773901645,170927411201,116697890825165,680127723786037462,484564774476976960,485762737586380801,465397840033484802,487260162340556803,329731654287360003,83869869249920,974546173966742,679229238831195520,98884198402,677432354002227200,677432336130388800,258155028176106880,111136563201,1015581212682588,1010541828429120,83869859840000,1061295685650902,677432336111822720,183231692801,349010707382277714,13645]

set_option maxHeartbeats 0 in
theorem work_0 : (EJ_1_0.all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true) ∧ (EJ_0_3.all (sJ 46903767040 562204672 ones_lit_0_3 46341562368 RL_lit_0_3) = true) ∧ (EJ_0_0.all (sJ 54774411264 17188458496 ones_lit_0_0 37585952768 RL_lit_0_0) = true) ∧ (EJ_0_1.all (sJ 62292467712 17188487168 ones_lit_0_1 45103980544 RL_lit_0_1) = true) ∧ (EJ_0_2.all (sJ 29444124672 17196748800 ones_lit_0_2 12247375872 RL_lit_0_2) = true) ∧ (J0L.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true) := by
  have h_0_0_p0_chk : chkJobsT 64356331520 17742139392 46614192128 RL_lit_1_0 ((EJ_1_0.drop 0).take 1) (unp5 TR_h_0_0_p0) = true := by decide +kernel
  have h_0_0_p0 : ((EJ_1_0.drop 0).take 1).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true :=
    all_sJ_of_chkJobsT _ _ (fun _ hj => exN_filter_jobs0R_t0_len _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) h_0_0_p0_chk
  have h_0_0_p1_chk : chkJobsT 64356331520 17742139392 46614192128 RL_lit_1_0 ((EJ_1_0.drop 1).take 1) (unp5 TR_h_0_0_p1) = true := by decide +kernel
  have h_0_0_p1 : ((EJ_1_0.drop 1).take 1).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true :=
    all_sJ_of_chkJobsT _ _ (fun _ hj => exN_filter_jobs0R_t0_len _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) h_0_0_p1_chk
  have h_0_0_p2_chk : chkJobsT 64356331520 17742139392 46614192128 RL_lit_1_0 ((EJ_1_0.drop 2).take 3) (unp5 TR_h_0_0_p2) = true := by decide +kernel
  have h_0_0_p2 : ((EJ_1_0.drop 2).take 3).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true :=
    all_sJ_of_chkJobsT _ _ (fun _ hj => exN_filter_jobs0R_t0_len _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) h_0_0_p2_chk
  have h_0_0_p3_chk : chkJobsT 64356331520 17742139392 46614192128 RL_lit_1_0 ((EJ_1_0.drop 5).take 1) (unp5 TR_h_0_0_p3) = true := by decide +kernel
  have h_0_0_p3 : ((EJ_1_0.drop 5).take 1).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true :=
    all_sJ_of_chkJobsT _ _ (fun _ hj => exN_filter_jobs0R_t0_len _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) h_0_0_p3_chk
  have h_0_0_p4_chk : chkJobsT 64356331520 17742139392 46614192128 RL_lit_1_0 ((EJ_1_0.drop 6).take 5) (unp5 TR_h_0_0_p4) = true := by decide +kernel
  have h_0_0_p4 : ((EJ_1_0.drop 6).take 5).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true :=
    all_sJ_of_chkJobsT _ _ (fun _ hj => exN_filter_jobs0R_t0_len _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) h_0_0_p4_chk
  have h_0_0_p5_chk : chkJobsT 64356331520 17742139392 46614192128 RL_lit_1_0 ((EJ_1_0.drop 11).take 24) (unp5 TR_h_0_0_p5) = true := by decide +kernel
  have h_0_0_p5 : ((EJ_1_0.drop 11).take 24).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true :=
    all_sJ_of_chkJobsT _ _ (fun _ hj => exN_filter_jobs0R_t0_len _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) h_0_0_p5_chk
  have h_0_0_p6_chk : chkJobsT 64356331520 17742139392 46614192128 RL_lit_1_0 ((EJ_1_0.drop 35).take 1) (unp5 TR_h_0_0_p6) = true := by decide +kernel
  have h_0_0_p6 : ((EJ_1_0.drop 35).take 1).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true :=
    all_sJ_of_chkJobsT _ _ (fun _ hj => exN_filter_jobs0R_t0_len _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) h_0_0_p6_chk
  have h_0_0_p7_chk : chkJobsT 64356331520 17742139392 46614192128 RL_lit_1_0 ((EJ_1_0.drop 36).take 28) (unp5 TR_h_0_0_p7) = true := by decide +kernel
  have h_0_0_p7 : ((EJ_1_0.drop 36).take 28).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true :=
    all_sJ_of_chkJobsT _ _ (fun _ hj => exN_filter_jobs0R_t0_len _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) h_0_0_p7_chk
  have h_0_0_p8_chk : chkJobsT 64356331520 17742139392 46614192128 RL_lit_1_0 ((EJ_1_0.drop 64).take 8) (unp5 TR_h_0_0_p8) = true := by decide +kernel
  have h_0_0_p8 : ((EJ_1_0.drop 64).take 8).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true :=
    all_sJ_of_chkJobsT _ _ (fun _ hj => exN_filter_jobs0R_t0_len _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) h_0_0_p8_chk
  have h_0_0_p9_chk : chkJobsT 64356331520 17742139392 46614192128 RL_lit_1_0 ((EJ_1_0.drop 72).take 2) (unp5 TR_h_0_0_p9) = true := by decide +kernel
  have h_0_0_p9 : ((EJ_1_0.drop 72).take 2).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true :=
    all_sJ_of_chkJobsT _ _ (fun _ hj => exN_filter_jobs0R_t0_len _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) h_0_0_p9_chk
  have h_0_0_p10_chk : chkJobsT 64356331520 17742139392 46614192128 RL_lit_1_0 ((EJ_1_0.drop 74).take 1) (unp5 TR_h_0_0_p10) = true := by decide +kernel
  have h_0_0_p10 : ((EJ_1_0.drop 74).take 1).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true :=
    all_sJ_of_chkJobsT _ _ (fun _ hj => exN_filter_jobs0R_t0_len _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) h_0_0_p10_chk
  have h_0_0_p11_chk : chkJobsT 64356331520 17742139392 46614192128 RL_lit_1_0 ((EJ_1_0.drop 75).take 33) (unp5 TR_h_0_0_p11) = true := by decide +kernel
  have h_0_0_p11 : ((EJ_1_0.drop 75).take 33).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true :=
    all_sJ_of_chkJobsT _ _ (fun _ hj => exN_filter_jobs0R_t0_len _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) h_0_0_p11_chk
  have h_0_0_p12_chk : chkJobsT 64356331520 17742139392 46614192128 RL_lit_1_0 ((EJ_1_0.drop 108).take 1) (unp5 TR_h_0_0_p12) = true := by decide +kernel
  have h_0_0_p12 : ((EJ_1_0.drop 108).take 1).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true :=
    all_sJ_of_chkJobsT _ _ (fun _ hj => exN_filter_jobs0R_t0_len _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) h_0_0_p12_chk
  have h_0_0_p13_chk : chkJobsT 64356331520 17742139392 46614192128 RL_lit_1_0 ((EJ_1_0.drop 109).take 1) (unp5 TR_h_0_0_p13) = true := by decide +kernel
  have h_0_0_p13 : ((EJ_1_0.drop 109).take 1).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true :=
    all_sJ_of_chkJobsT _ _ (fun _ hj => exN_filter_jobs0R_t0_len _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) h_0_0_p13_chk
  have h_0_0_p14_chk : chkJobsT 64356331520 17742139392 46614192128 RL_lit_1_0 ((EJ_1_0.drop 110).take 1) (unp5 TR_h_0_0_p14) = true := by decide +kernel
  have h_0_0_p14 : ((EJ_1_0.drop 110).take 1).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true :=
    all_sJ_of_chkJobsT _ _ (fun _ hj => exN_filter_jobs0R_t0_len _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) h_0_0_p14_chk
  have h_0_0_p15_chk : chkJobsT 64356331520 17742139392 46614192128 RL_lit_1_0 ((EJ_1_0.drop 111).take 39) (unp5 TR_h_0_0_p15) = true := by decide +kernel
  have h_0_0_p15 : ((EJ_1_0.drop 111).take 39).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true :=
    all_sJ_of_chkJobsT _ _ (fun _ hj => exN_filter_jobs0R_t0_len _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) h_0_0_p15_chk
  have h_0_0_p16_chk : chkJobsT 64356331520 17742139392 46614192128 RL_lit_1_0 ((EJ_1_0.drop 150).take 1) (unp5 TR_h_0_0_p16) = true := by decide +kernel
  have h_0_0_p16 : ((EJ_1_0.drop 150).take 1).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true :=
    all_sJ_of_chkJobsT _ _ (fun _ hj => exN_filter_jobs0R_t0_len _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) h_0_0_p16_chk
  have h_0_0_p17_chk : chkJobsT 64356331520 17742139392 46614192128 RL_lit_1_0 ((EJ_1_0.drop 151).take 29) (unp5 TR_h_0_0_p17) = true := by decide +kernel
  have h_0_0_p17 : ((EJ_1_0.drop 151).take 29).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true :=
    all_sJ_of_chkJobsT _ _ (fun _ hj => exN_filter_jobs0R_t0_len _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) h_0_0_p17_chk
  have h_0_0_p18_chk : chkJobsT 64356331520 17742139392 46614192128 RL_lit_1_0 ((EJ_1_0.drop 180).take 3) (unp5 TR_h_0_0_p18) = true := by decide +kernel
  have h_0_0_p18 : ((EJ_1_0.drop 180).take 3).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true :=
    all_sJ_of_chkJobsT _ _ (fun _ hj => exN_filter_jobs0R_t0_len _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) h_0_0_p18_chk
  have h_0_0_p19_chk : chkJobsT 64356331520 17742139392 46614192128 RL_lit_1_0 ((EJ_1_0.drop 183).take 29) (unp5 TR_h_0_0_p19) = true := by decide +kernel
  have h_0_0_p19 : ((EJ_1_0.drop 183).take 29).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true :=
    all_sJ_of_chkJobsT _ _ (fun _ hj => exN_filter_jobs0R_t0_len _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) h_0_0_p19_chk
  have h_0_0_p20_chk : chkJobsT 64356331520 17742139392 46614192128 RL_lit_1_0 ((EJ_1_0.drop 212).take 12) (unp5 TR_h_0_0_p20) = true := by decide +kernel
  have h_0_0_p20 : ((EJ_1_0.drop 212).take 12).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true :=
    all_sJ_of_chkJobsT _ _ (fun _ hj => exN_filter_jobs0R_t0_len _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) h_0_0_p20_chk
  have h_0_0_p21_chk : chkJobsT 64356331520 17742139392 46614192128 RL_lit_1_0 ((EJ_1_0.drop 224).take 6) (unp5 TR_h_0_0_p21) = true := by decide +kernel
  have h_0_0_p21 : ((EJ_1_0.drop 224).take 6).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true :=
    all_sJ_of_chkJobsT _ _ (fun _ hj => exN_filter_jobs0R_t0_len _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) h_0_0_p21_chk
  have h_0_0_p22_chk : chkJobsT 64356331520 17742139392 46614192128 RL_lit_1_0 ((EJ_1_0.drop 230).take 6) (unp5 TR_h_0_0_p22) = true := by decide +kernel
  have h_0_0_p22 : ((EJ_1_0.drop 230).take 6).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true :=
    all_sJ_of_chkJobsT _ _ (fun _ hj => exN_filter_jobs0R_t0_len _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) h_0_0_p22_chk
  have h_0_0_p23_chk : chkJobsT 64356331520 17742139392 46614192128 RL_lit_1_0 ((EJ_1_0.drop 236).take 2) (unp5 TR_h_0_0_p23) = true := by decide +kernel
  have h_0_0_p23 : ((EJ_1_0.drop 236).take 2).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true :=
    all_sJ_of_chkJobsT _ _ (fun _ hj => exN_filter_jobs0R_t0_len _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) h_0_0_p23_chk
  have h_0_0_p24_chk : chkJobsT 64356331520 17742139392 46614192128 RL_lit_1_0 ((EJ_1_0.drop 238).take 10) (unp5 TR_h_0_0_p24) = true := by decide +kernel
  have h_0_0_p24 : ((EJ_1_0.drop 238).take 10).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true :=
    all_sJ_of_chkJobsT _ _ (fun _ hj => exN_filter_jobs0R_t0_len _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) h_0_0_p24_chk
  have h_0_0_p25_chk : chkJobsT 64356331520 17742139392 46614192128 RL_lit_1_0 ((EJ_1_0.drop 248).take 21) (unp5 TR_h_0_0_p25) = true := by decide +kernel
  have h_0_0_p25 : ((EJ_1_0.drop 248).take 21).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true :=
    all_sJ_of_chkJobsT _ _ (fun _ hj => exN_filter_jobs0R_t0_len _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) h_0_0_p25_chk
  have h_0_0_p26_chk : chkJobsT 64356331520 17742139392 46614192128 RL_lit_1_0 ((EJ_1_0.drop 269).take 2) (unp5 TR_h_0_0_p26) = true := by decide +kernel
  have h_0_0_p26 : ((EJ_1_0.drop 269).take 2).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true :=
    all_sJ_of_chkJobsT _ _ (fun _ hj => exN_filter_jobs0R_t0_len _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) h_0_0_p26_chk
  have h_0_0_p27_chk : chkJobsT 64356331520 17742139392 46614192128 RL_lit_1_0 ((EJ_1_0.drop 271).take 34) (unp5 TR_h_0_0_p27) = true := by decide +kernel
  have h_0_0_p27 : ((EJ_1_0.drop 271).take 34).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true :=
    all_sJ_of_chkJobsT _ _ (fun _ hj => exN_filter_jobs0R_t0_len _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) h_0_0_p27_chk
  have h_0_0_p28_chk : chkJobsT 64356331520 17742139392 46614192128 RL_lit_1_0 ((EJ_1_0.drop 305).take 35) (unp5 TR_h_0_0_p28) = true := by decide +kernel
  have h_0_0_p28 : ((EJ_1_0.drop 305).take 35).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true :=
    all_sJ_of_chkJobsT _ _ (fun _ hj => exN_filter_jobs0R_t0_len _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) h_0_0_p28_chk
  have h_0_0_p29_chk : chkJobsT 64356331520 17742139392 46614192128 RL_lit_1_0 ((EJ_1_0.drop 340).take 4) (unp5 TR_h_0_0_p29) = true := by decide +kernel
  have h_0_0_p29 : ((EJ_1_0.drop 340).take 4).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true :=
    all_sJ_of_chkJobsT _ _ (fun _ hj => exN_filter_jobs0R_t0_len _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) h_0_0_p29_chk
  have h_0_0_d30 : (EJ_1_0.drop 344).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true := by decide +kernel
  have h_0_0_d29 : (EJ_1_0.drop 340).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true := by
    rw [← List.take_append_drop 4 (EJ_1_0.drop 340), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_0_p29, ?_⟩
    rw [List.drop_drop]
    rw [show 4 + 340 = 344 from rfl]
    exact h_0_0_d30
  have h_0_0_d28 : (EJ_1_0.drop 305).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true := by
    rw [← List.take_append_drop 35 (EJ_1_0.drop 305), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_0_p28, ?_⟩
    rw [List.drop_drop]
    rw [show 35 + 305 = 340 from rfl]
    exact h_0_0_d29
  have h_0_0_d27 : (EJ_1_0.drop 271).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true := by
    rw [← List.take_append_drop 34 (EJ_1_0.drop 271), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_0_p27, ?_⟩
    rw [List.drop_drop]
    rw [show 34 + 271 = 305 from rfl]
    exact h_0_0_d28
  have h_0_0_d26 : (EJ_1_0.drop 269).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true := by
    rw [← List.take_append_drop 2 (EJ_1_0.drop 269), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_0_p26, ?_⟩
    rw [List.drop_drop]
    rw [show 2 + 269 = 271 from rfl]
    exact h_0_0_d27
  have h_0_0_d25 : (EJ_1_0.drop 248).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true := by
    rw [← List.take_append_drop 21 (EJ_1_0.drop 248), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_0_p25, ?_⟩
    rw [List.drop_drop]
    rw [show 21 + 248 = 269 from rfl]
    exact h_0_0_d26
  have h_0_0_d24 : (EJ_1_0.drop 238).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true := by
    rw [← List.take_append_drop 10 (EJ_1_0.drop 238), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_0_p24, ?_⟩
    rw [List.drop_drop]
    rw [show 10 + 238 = 248 from rfl]
    exact h_0_0_d25
  have h_0_0_d23 : (EJ_1_0.drop 236).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true := by
    rw [← List.take_append_drop 2 (EJ_1_0.drop 236), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_0_p23, ?_⟩
    rw [List.drop_drop]
    rw [show 2 + 236 = 238 from rfl]
    exact h_0_0_d24
  have h_0_0_d22 : (EJ_1_0.drop 230).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true := by
    rw [← List.take_append_drop 6 (EJ_1_0.drop 230), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_0_p22, ?_⟩
    rw [List.drop_drop]
    rw [show 6 + 230 = 236 from rfl]
    exact h_0_0_d23
  have h_0_0_d21 : (EJ_1_0.drop 224).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true := by
    rw [← List.take_append_drop 6 (EJ_1_0.drop 224), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_0_p21, ?_⟩
    rw [List.drop_drop]
    rw [show 6 + 224 = 230 from rfl]
    exact h_0_0_d22
  have h_0_0_d20 : (EJ_1_0.drop 212).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true := by
    rw [← List.take_append_drop 12 (EJ_1_0.drop 212), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_0_p20, ?_⟩
    rw [List.drop_drop]
    rw [show 12 + 212 = 224 from rfl]
    exact h_0_0_d21
  have h_0_0_d19 : (EJ_1_0.drop 183).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true := by
    rw [← List.take_append_drop 29 (EJ_1_0.drop 183), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_0_p19, ?_⟩
    rw [List.drop_drop]
    rw [show 29 + 183 = 212 from rfl]
    exact h_0_0_d20
  have h_0_0_d18 : (EJ_1_0.drop 180).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true := by
    rw [← List.take_append_drop 3 (EJ_1_0.drop 180), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_0_p18, ?_⟩
    rw [List.drop_drop]
    rw [show 3 + 180 = 183 from rfl]
    exact h_0_0_d19
  have h_0_0_d17 : (EJ_1_0.drop 151).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true := by
    rw [← List.take_append_drop 29 (EJ_1_0.drop 151), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_0_p17, ?_⟩
    rw [List.drop_drop]
    rw [show 29 + 151 = 180 from rfl]
    exact h_0_0_d18
  have h_0_0_d16 : (EJ_1_0.drop 150).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true := by
    rw [← List.take_append_drop 1 (EJ_1_0.drop 150), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_0_p16, ?_⟩
    rw [List.drop_drop]
    rw [show 1 + 150 = 151 from rfl]
    exact h_0_0_d17
  have h_0_0_d15 : (EJ_1_0.drop 111).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true := by
    rw [← List.take_append_drop 39 (EJ_1_0.drop 111), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_0_p15, ?_⟩
    rw [List.drop_drop]
    rw [show 39 + 111 = 150 from rfl]
    exact h_0_0_d16
  have h_0_0_d14 : (EJ_1_0.drop 110).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true := by
    rw [← List.take_append_drop 1 (EJ_1_0.drop 110), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_0_p14, ?_⟩
    rw [List.drop_drop]
    rw [show 1 + 110 = 111 from rfl]
    exact h_0_0_d15
  have h_0_0_d13 : (EJ_1_0.drop 109).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true := by
    rw [← List.take_append_drop 1 (EJ_1_0.drop 109), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_0_p13, ?_⟩
    rw [List.drop_drop]
    rw [show 1 + 109 = 110 from rfl]
    exact h_0_0_d14
  have h_0_0_d12 : (EJ_1_0.drop 108).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true := by
    rw [← List.take_append_drop 1 (EJ_1_0.drop 108), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_0_p12, ?_⟩
    rw [List.drop_drop]
    rw [show 1 + 108 = 109 from rfl]
    exact h_0_0_d13
  have h_0_0_d11 : (EJ_1_0.drop 75).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true := by
    rw [← List.take_append_drop 33 (EJ_1_0.drop 75), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_0_p11, ?_⟩
    rw [List.drop_drop]
    rw [show 33 + 75 = 108 from rfl]
    exact h_0_0_d12
  have h_0_0_d10 : (EJ_1_0.drop 74).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true := by
    rw [← List.take_append_drop 1 (EJ_1_0.drop 74), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_0_p10, ?_⟩
    rw [List.drop_drop]
    rw [show 1 + 74 = 75 from rfl]
    exact h_0_0_d11
  have h_0_0_d9 : (EJ_1_0.drop 72).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true := by
    rw [← List.take_append_drop 2 (EJ_1_0.drop 72), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_0_p9, ?_⟩
    rw [List.drop_drop]
    rw [show 2 + 72 = 74 from rfl]
    exact h_0_0_d10
  have h_0_0_d8 : (EJ_1_0.drop 64).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true := by
    rw [← List.take_append_drop 8 (EJ_1_0.drop 64), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_0_p8, ?_⟩
    rw [List.drop_drop]
    rw [show 8 + 64 = 72 from rfl]
    exact h_0_0_d9
  have h_0_0_d7 : (EJ_1_0.drop 36).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true := by
    rw [← List.take_append_drop 28 (EJ_1_0.drop 36), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_0_p7, ?_⟩
    rw [List.drop_drop]
    rw [show 28 + 36 = 64 from rfl]
    exact h_0_0_d8
  have h_0_0_d6 : (EJ_1_0.drop 35).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true := by
    rw [← List.take_append_drop 1 (EJ_1_0.drop 35), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_0_p6, ?_⟩
    rw [List.drop_drop]
    rw [show 1 + 35 = 36 from rfl]
    exact h_0_0_d7
  have h_0_0_d5 : (EJ_1_0.drop 11).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true := by
    rw [← List.take_append_drop 24 (EJ_1_0.drop 11), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_0_p5, ?_⟩
    rw [List.drop_drop]
    rw [show 24 + 11 = 35 from rfl]
    exact h_0_0_d6
  have h_0_0_d4 : (EJ_1_0.drop 6).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true := by
    rw [← List.take_append_drop 5 (EJ_1_0.drop 6), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_0_p4, ?_⟩
    rw [List.drop_drop]
    rw [show 5 + 6 = 11 from rfl]
    exact h_0_0_d5
  have h_0_0_d3 : (EJ_1_0.drop 5).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true := by
    rw [← List.take_append_drop 1 (EJ_1_0.drop 5), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_0_p3, ?_⟩
    rw [List.drop_drop]
    rw [show 1 + 5 = 6 from rfl]
    exact h_0_0_d4
  have h_0_0_d2 : (EJ_1_0.drop 2).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true := by
    rw [← List.take_append_drop 3 (EJ_1_0.drop 2), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_0_p2, ?_⟩
    rw [List.drop_drop]
    rw [show 3 + 2 = 5 from rfl]
    exact h_0_0_d3
  have h_0_0_d1 : (EJ_1_0.drop 1).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true := by
    rw [← List.take_append_drop 1 (EJ_1_0.drop 1), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_0_p1, ?_⟩
    rw [List.drop_drop]
    rw [show 1 + 1 = 2 from rfl]
    exact h_0_0_d2
  have h_0_0_d0 : (EJ_1_0.drop 0).all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true := by
    rw [← List.take_append_drop 1 (EJ_1_0.drop 0), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_0_p0, ?_⟩
    rw [List.drop_drop]
    rw [show 1 + 0 = 1 from rfl]
    exact h_0_0_d1
  have h_0_0 : EJ_1_0.all (sJ 64356331520 17742139392 ones_lit_1_0 46614192128 RL_lit_1_0) = true := h_0_0_d0
  have h_0_1_p0 : ((EJ_0_3.drop 0).take 2).all (sJ 46903767040 562204672 ones_lit_0_3 46341562368 RL_lit_0_3) = true := by decide +kernel
  have h_0_1_p1 : ((EJ_0_3.drop 2).take 2).all (sJ 46903767040 562204672 ones_lit_0_3 46341562368 RL_lit_0_3) = true := by decide +kernel
  have h_0_1_d2 : (EJ_0_3.drop 4).all (sJ 46903767040 562204672 ones_lit_0_3 46341562368 RL_lit_0_3) = true := by decide +kernel
  have h_0_1_d1 : (EJ_0_3.drop 2).all (sJ 46903767040 562204672 ones_lit_0_3 46341562368 RL_lit_0_3) = true := by
    rw [← List.take_append_drop 2 (EJ_0_3.drop 2), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_1_p1, ?_⟩
    rw [List.drop_drop]
    rw [show 2 + 2 = 4 from rfl]
    exact h_0_1_d2
  have h_0_1_d0 : (EJ_0_3.drop 0).all (sJ 46903767040 562204672 ones_lit_0_3 46341562368 RL_lit_0_3) = true := by
    rw [← List.take_append_drop 2 (EJ_0_3.drop 0), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_1_p0, ?_⟩
    rw [List.drop_drop]
    rw [show 2 + 0 = 2 from rfl]
    exact h_0_1_d1
  have h_0_1 : EJ_0_3.all (sJ 46903767040 562204672 ones_lit_0_3 46341562368 RL_lit_0_3) = true := h_0_1_d0
  have h_0_2_p0 : ((EJ_0_0.drop 0).take 2).all (sJ 54774411264 17188458496 ones_lit_0_0 37585952768 RL_lit_0_0) = true := by decide +kernel
  have h_0_2_p1 : ((EJ_0_0.drop 2).take 2).all (sJ 54774411264 17188458496 ones_lit_0_0 37585952768 RL_lit_0_0) = true := by decide +kernel
  have h_0_2_d2 : (EJ_0_0.drop 4).all (sJ 54774411264 17188458496 ones_lit_0_0 37585952768 RL_lit_0_0) = true := by decide +kernel
  have h_0_2_d1 : (EJ_0_0.drop 2).all (sJ 54774411264 17188458496 ones_lit_0_0 37585952768 RL_lit_0_0) = true := by
    rw [← List.take_append_drop 2 (EJ_0_0.drop 2), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_2_p1, ?_⟩
    rw [List.drop_drop]
    rw [show 2 + 2 = 4 from rfl]
    exact h_0_2_d2
  have h_0_2_d0 : (EJ_0_0.drop 0).all (sJ 54774411264 17188458496 ones_lit_0_0 37585952768 RL_lit_0_0) = true := by
    rw [← List.take_append_drop 2 (EJ_0_0.drop 0), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_2_p0, ?_⟩
    rw [List.drop_drop]
    rw [show 2 + 0 = 2 from rfl]
    exact h_0_2_d1
  have h_0_2 : EJ_0_0.all (sJ 54774411264 17188458496 ones_lit_0_0 37585952768 RL_lit_0_0) = true := h_0_2_d0
  have h_0_3_p0 : ((EJ_0_1.drop 0).take 2).all (sJ 62292467712 17188487168 ones_lit_0_1 45103980544 RL_lit_0_1) = true := by decide +kernel
  have h_0_3_p1 : ((EJ_0_1.drop 2).take 2).all (sJ 62292467712 17188487168 ones_lit_0_1 45103980544 RL_lit_0_1) = true := by decide +kernel
  have h_0_3_d2 : (EJ_0_1.drop 4).all (sJ 62292467712 17188487168 ones_lit_0_1 45103980544 RL_lit_0_1) = true := by decide +kernel
  have h_0_3_d1 : (EJ_0_1.drop 2).all (sJ 62292467712 17188487168 ones_lit_0_1 45103980544 RL_lit_0_1) = true := by
    rw [← List.take_append_drop 2 (EJ_0_1.drop 2), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_3_p1, ?_⟩
    rw [List.drop_drop]
    rw [show 2 + 2 = 4 from rfl]
    exact h_0_3_d2
  have h_0_3_d0 : (EJ_0_1.drop 0).all (sJ 62292467712 17188487168 ones_lit_0_1 45103980544 RL_lit_0_1) = true := by
    rw [← List.take_append_drop 2 (EJ_0_1.drop 0), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_3_p0, ?_⟩
    rw [List.drop_drop]
    rw [show 2 + 0 = 2 from rfl]
    exact h_0_3_d1
  have h_0_3 : EJ_0_1.all (sJ 62292467712 17188487168 ones_lit_0_1 45103980544 RL_lit_0_1) = true := h_0_3_d0
  have h_0_4_p0 : ((EJ_0_2.drop 0).take 2).all (sJ 29444124672 17196748800 ones_lit_0_2 12247375872 RL_lit_0_2) = true := by decide +kernel
  have h_0_4_p1 : ((EJ_0_2.drop 2).take 2).all (sJ 29444124672 17196748800 ones_lit_0_2 12247375872 RL_lit_0_2) = true := by decide +kernel
  have h_0_4_d2 : (EJ_0_2.drop 4).all (sJ 29444124672 17196748800 ones_lit_0_2 12247375872 RL_lit_0_2) = true := by decide +kernel
  have h_0_4_d1 : (EJ_0_2.drop 2).all (sJ 29444124672 17196748800 ones_lit_0_2 12247375872 RL_lit_0_2) = true := by
    rw [← List.take_append_drop 2 (EJ_0_2.drop 2), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_4_p1, ?_⟩
    rw [List.drop_drop]
    rw [show 2 + 2 = 4 from rfl]
    exact h_0_4_d2
  have h_0_4_d0 : (EJ_0_2.drop 0).all (sJ 29444124672 17196748800 ones_lit_0_2 12247375872 RL_lit_0_2) = true := by
    rw [← List.take_append_drop 2 (EJ_0_2.drop 0), List.all_append, Bool.and_eq_true]
    refine ⟨h_0_4_p0, ?_⟩
    rw [List.drop_drop]
    rw [show 2 + 0 = 2 from rfl]
    exact h_0_4_d1
  have h_0_4 : EJ_0_2.all (sJ 29444124672 17196748800 ones_lit_0_2 12247375872 RL_lit_0_2) = true := h_0_4_d0
  have h_0_5 : J0L.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by decide +kernel
  exact ⟨h_0_0, h_0_1, h_0_2, h_0_3, h_0_4, h_0_5⟩

set_option maxHeartbeats 0 in
theorem rf : RF mm TT false RR base.toFinset := by
  have rok_0_0 : rok (54774411264, 7) = true := by decide +kernel
  have rfe_0_0 : RF mm TT false [(54774411264, 7)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 54774411264 7 0 17188458496 37585952768 ones_lit_0_0 RL_lit_0_0 bz_lit_0_0
      (fun _ he => by simp at he) rok_0_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      work_0.2.2.1
  have rok_0_1 : rok (62292467712, 7) = true := by decide +kernel
  have rfe_0_1 : RF mm TT false [(62292467712, 7)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 62292467712 7 0 17188487168 45103980544 ones_lit_0_1 RL_lit_0_1 bz_lit_0_1
      (fun _ he => by simp at he) rok_0_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      work_0.2.2.2.1
  have rok_0_2 : rok (29444124672, 7) = true := by decide +kernel
  have rfe_0_2 : RF mm TT false [(29444124672, 7)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 29444124672 7 0 17196748800 12247375872 ones_lit_0_2 RL_lit_0_2 bz_lit_0_2
      (fun _ he => by simp at he) rok_0_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      work_0.2.2.2.2.1
  have rok_0_3 : rok (46903767040, 7) = true := by decide +kernel
  have rfe_0_3 : RF mm TT false [(46903767040, 7)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 46903767040 7 0 562204672 46341562368 ones_lit_0_3 RL_lit_0_3 bz_lit_0_3
      (fun _ he => by simp at he) rok_0_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      work_0.2.1
  have rf0 : RF mm TT false RL0 base.toFinset := rf_append rfe_0_0 (rf_append rfe_0_1 (rf_append rfe_0_2 (rfe_0_3)))
  have rok_1_0 : rok (64356331520, 10) = true := by decide +kernel
  have rfe_1_0 : RF mm TT false [(64356331520, 10)] base.toFinset :=
    rf_entry_lit (RL0) [54774411264, 62292467712, 29444124672, 46903767040] 64356331520 10 1 17742139392 46614192128 ones_lit_1_0 RL_lit_1_0 bz_lit_1_0
      (rf0) rok_1_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      work_0.1
  have rf1 : RF mm TT false RL1 base.toFinset := rfe_1_0
  exact rf_append (rf0) rf1

theorem r_hmm : mm = mm_lit := by decide +kernel
theorem r_hz : zers = zers_lit_r := by decide +kernel
theorem r_ho : ones = ones_lit_r := by decide +kernel
theorem r_hR : RR = RR_lit_r := by decide +kernel
theorem r_hb : base = base_lit_r := by decide +kernel

theorem chk : J0.all (sJ mm TT ones zers RR) = true :=
  chk_rlit 0 mm_lit zers_lit_r ones_lit_r RR_lit_r base_lit_r r_hmm r_hz r_ho r_hR r_hb
    work_0.2.2.2.2.2

theorem range_getD (n j : ℕ) (h : j < n) : (List.range n).getD j 0 = j := by
  rw [List.getD_eq_getElem _ _ (by simp [h]), List.getElem_range]

theorem bits_xs (j : ℕ) (hj : j < 36) :
    xs.map (fun x => x.testBit j) = PEqualNP.Represents.oneEach
      (⟨j / 6, by omega⟩ : Fin 6) (⟨j % 6, by omega⟩ : Fin 6) := by
  rw [xs_eq]
  simp only [PEqualNP.Represents.oneEach, List.map_append, List.map_ofFn, Function.comp_def,
    enc_bit, List.length_range, hj, decide_true, Bool.true_and, range_getD _ _ hj]
  congr 1
  · congr 1; funext i; apply decide_eq_decide.2; rw [Fin.ext_iff]; exact eq_comm
  · congr 1; funext i; apply decide_eq_decide.2; rw [Fin.ext_iff]; exact eq_comm

theorem bridge (C : Circuit) (hC : Monotone2 C) (hR : PEqualNP.Represents.Represents AF C) :
    Rch mm TT false C.size (Cl mm xs.toFinset) := by
  have hwl : ∀ x ∈ xs, x < 2 ^ 36 := by
    intro x hx
    rw [xs_eq] at hx
    simp only [List.mem_append, List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have := enc_lt (fun p => decide (p / 6 = i.val)) (List.range 36)
      rwa [List.length_range] at this
    · have := enc_lt (fun p => decide (p % 6 = i.val)) (List.range 36)
      rwa [List.length_range] at this
  have hok : ∀ g ∈ C.gates, Ok false g := by
    intro g hg
    obtain ⟨ho, hl⟩ := hC g hg
    refine ⟨?_, hl, fun h => ?_⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ho ⊢
      rcases ho with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rw [h] at ho; simp at ho
  refine sim_rch (m := mm) (L := 36) rfl C.gates xs _ hok ?_ hwl (Or.inr (Or.inl rfl))
    (Or.inr (Or.inr rfl)) ⟨C.output, ?_⟩
  · intro x hx; exact Or.inl (List.mem_toFinset.2 hx)
  · apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 36
    · have hmj : mm.testBit j = true := by
        simp only [mm, Nat.testBit_two_pow_sub_one, hj, decide_true]
      rw [← getD_bit, sim_bit hmj C.gates xs hok, bits_xs j hj]
      have h1 := hR (⟨j / 6, by omega⟩ : Fin 6) (⟨j % 6, by omega⟩ : Fin 6)
      simp only [Circuit.eval, Circuit.wires] at h1
      rw [h1]
      simp only [AF, TT]
      rw [Nat.div_add_mod]
    · have hlt : (sim mm C.gates xs).getD C.output 0 < 2 ^ 36 :=
        getD_P (sim_lt (by simp only [mm]; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos) C.gates xs hwl)
          (Nat.two_pow_pos _) _
      have hlt2 : (sim mm C.gates xs).getD C.output 0 < 2 ^ j :=
        lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_eq_false_of_lt hlt2]
      have hlt3 : TT < 2 ^ j := lt_of_lt_of_le tt_lt (Nat.pow_le_pow_right (by omega) (by omega))
      exact (Nat.testBit_eq_false_of_lt hlt3).symm

theorem lowR : ∀ q < 11 + 1, ¬ Rch mm TT false q (Cl mm xs.toFinset) := by
  intro q hq hr
  refine imp_of_chkR hT1_root hT0_root tt_ne0 tt_nem
    (fun w hw => of_decide_eq_true (List.all_eq_true.1 base_and_mm w hw))
    base_nd (by simp only [base, List.mem_append, List.mem_cons, true_or, or_true])
    (by simp only [base, List.mem_append, List.mem_cons, true_or, or_true])
    rf (chk_of_liveR tb0 (by dsimp only [J0, J0all]) chk) q hq (hr.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx | hx
  · exact Or.inl (List.mem_toFinset.2 (List.mem_append_left _ (List.mem_toFinset.1 hx)))
  · exact Or.inr (Or.inl hx)
  · exact Or.inr (Or.inr hx)

end Inf

theorem inf_main : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17743190016 (6 * i.val + j.val)) C) := by
  rintro ⟨C, hM, _, hs, hR⟩
  exact PEqualNP.Outside.V_meta_124541__k12.Inf.lowR C.size (by omega) (PEqualNP.Outside.V_meta_124541__k12.Inf.bridge C hM hR)

end PEqualNP.Outside.V_meta_124541__k12

theorem PEqualNP.Outside.V_meta_124541__k12 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17743190016 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17743190016 (6 * i.val + j.val)) C →
  12 ≤ C.size) :=
  ⟨PEqualNP.Outside.V_meta_124541__k12.sup_main, fun C h1 h2 h3 => by
    by_contra h
    exact PEqualNP.Outside.V_meta_124541__k12.inf_main ⟨C, h1, h2, by omega, h3⟩⟩
