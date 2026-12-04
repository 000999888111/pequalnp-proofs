import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_138705_aux

open PEqualNP.AndCount PEqualNP.AndCount.AndCountCircuit

lemma gateValFuel_eq {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) :
    ∀ (m : ℕ) (i : Fin C.size), i.val = m →
    ∀ (d1 d2 : ℕ), i.val < d1 → i.val < d2 →
    C.gateValFuel U d1 i = C.gateValFuel U d2 i := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro i him d1 d2 hd1 hd2
    cases d1 with
    | zero => omega
    | succ d1' =>
      cases d2 with
      | zero => omega
      | succ d2' =>
        simp only [gateValFuel]
        have hside : ∀ (B : Finset (Fin n)) (F : Finset (Fin C.size)),
            sideTrue U B F i (C.gateValFuel U d1') = sideTrue U B F i (C.gateValFuel U d2') := by
          intro B F
          simp only [sideTrue]
          congr 1
          apply propext
          constructor <;> rintro (h | ⟨j, hjF, hji, hval⟩)
          · exact Or.inl h
          · refine Or.inr ⟨j, hjF, hji, ?_⟩
            have hji' : j.val < i.val := hji
            have hlt : j.val < m := by omega
            rwa [← ih j.val hlt j rfl d1' d2' (by omega) (by omega)]
          · exact Or.inl h
          · refine Or.inr ⟨j, hjF, hji, ?_⟩
            have hji' : j.val < i.val := hji
            have hlt : j.val < m := by omega
            rwa [ih j.val hlt j rfl d1' d2' (by omega) (by omega)]
        rw [hside, hside]

lemma gateVal_unfold {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :
    C.gateVal U i =
      (sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) &&
       sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)) := by
  unfold gateVal
  obtain ⟨d, hd⟩ : ∃ d, C.size = d + 1 := ⟨C.size - 1, by have := i.isLt; omega⟩
  conv_lhs => rw [hd]
  simp only [gateValFuel]
  have hside : ∀ (B : Finset (Fin n)) (F : Finset (Fin C.size)),
      sideTrue U B F i (C.gateValFuel U d) = sideTrue U B F i (C.gateValFuel U C.size) := by
    intro B F
    simp only [sideTrue]
    congr 1
    apply propext
    constructor <;> rintro (h | ⟨j, hjF, hji, hval⟩)
    · exact Or.inl h
    · refine Or.inr ⟨j, hjF, hji, ?_⟩
      have hji' : j.val < i.val := hji
      have hi' : i.val < C.size := i.isLt
      rwa [← gateValFuel_eq C U j.val j rfl d C.size (by omega) j.isLt]
    · exact Or.inl h
    · refine Or.inr ⟨j, hjF, hji, ?_⟩
      have hji' : j.val < i.val := hji
      have hi' : i.val < C.size := i.isLt
      rwa [gateValFuel_eq C U j.val j rfl d C.size (by omega) j.isLt]
  rw [hside, hside]

def sideOf {n : ℕ} (C : AndCountCircuit n) (f : Fin C.size → Bool) (i : Fin C.size) :
    Finset (Fin n) × Finset (Fin C.size) :=
  if f i then (C.rightVars i, C.rightGates i) else (C.leftVars i, C.leftGates i)

inductive Active {n : ℕ} (C : AndCountCircuit n) (f : Fin C.size → Bool) : Fin C.size → Prop
  | out {i : Fin C.size} : i ∈ C.outGates → Active C f i
  | step {i j : Fin C.size} : Active C f i → j ∈ (sideOf C f i).2 → j < i → Active C f j

lemma mis_char {n : ℕ} (C : AndCountCircuit n)
    (M : Finset (Finset (Fin n)))
    (hcov : ∀ v : Fin n, ∃ I ∈ M, v ∈ I)
    (heval : ∀ I ∈ M, C.eval I = false ∧ ∀ u, u ∉ I → C.eval (insert u I) = true) :
    ∀ I ∈ M, ∀ v : Fin n,
      v ∉ I ↔ ∃ i : Fin C.size, Active C (fun j => sideTrue I (C.leftVars j) (C.leftGates j) j (C.gateVal I)) i ∧
        v ∈ (sideOf C (fun j => sideTrue I (C.leftVars j) (C.leftGates j) j (C.gateVal I)) i).1 := by
  have houtVars : ∀ v : Fin n, v ∉ C.outVars := by
    intro v hv
    obtain ⟨I, hIM, hvI⟩ := hcov v
    have hfalse := (heval I hIM).1
    simp only [AndCountCircuit.eval, decide_eq_false_iff_not, not_or] at hfalse
    exact hfalse.1 ⟨v, hv, hvI⟩
  let sig : Finset (Fin n) → (Fin C.size → Bool) := fun I i =>
    sideTrue I (C.leftVars i) (C.leftGates i) i (C.gateVal I)
  intro I hIM
  have hIfalse := (heval I hIM).1
  have hItrue := (heval I hIM).2
  have hact_false : ∀ i, Active C (sig I) i →
      C.gateVal I i = false ∧
      sideTrue I (sideOf C (sig I) i).1 (sideOf C (sig I) i).2 i (C.gateVal I) = false := by
    have hgate_side : ∀ i, C.gateVal I i = false →
        sideTrue I (sideOf C (sig I) i).1 (sideOf C (sig I) i).2 i (C.gateVal I) = false := by
      intro i hgi
      have hunf := gateVal_unfold C I i
      rw [hgi] at hunf
      by_cases hl : sideTrue I (C.leftVars i) (C.leftGates i) i (C.gateVal I) = true
      · simp only [sideOf, sig, hl, ite_true]
        rw [hl, Bool.true_and] at hunf
        exact hunf.symm
      · have hlf : sideTrue I (C.leftVars i) (C.leftGates i) i (C.gateVal I) = false :=
          Bool.eq_false_iff.mpr hl
        simp only [sideOf, sig, hlf, Bool.false_eq_true, ite_false]
    intro i hact
    induction hact with
    | @out i' hi =>
      have hgi : C.gateVal I i' = false := by
        simp only [AndCountCircuit.eval, decide_eq_false_iff_not, not_or, not_exists] at hIfalse
        cases hv : C.gateVal I i' with
        | false => rfl
        | true => exact absurd ⟨hi, hv⟩ (hIfalse.2 i')
      exact ⟨hgi, hgate_side i' hgi⟩
    | @step i' j' hact hj hji ih =>
      have hgj : C.gateVal I j' = false := by
        have hs := ih.2
        simp only [sideTrue, decide_eq_false_iff_not, not_or, not_exists] at hs
        cases hv : C.gateVal I j' with
        | false => rfl
        | true => exact absurd ⟨hj, hji, hv⟩ (hs.2 j')
      exact ⟨hgj, hgate_side j' hgj⟩
  intro v
  constructor
  · intro hvI
    by_contra hno
    push Not at hno
    have hzero : ∀ (m : ℕ) (i : Fin C.size), i.val = m → Active C (sig I) i →
        C.gateVal (insert v I) i = false := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro i him hact
        have hside0 : sideTrue (insert v I) (sideOf C (sig I) i).1 (sideOf C (sig I) i).2 i
            (C.gateVal (insert v I)) = false := by
          simp only [sideTrue, decide_eq_false_iff_not, not_or]
          refine ⟨?_, ?_⟩
          · rintro ⟨w, hwB, hwU⟩
            rcases Finset.mem_insert.mp hwU with rfl | hwI
            · exact hno i hact hwB
            · have hs := (hact_false i hact).2
              simp only [sideTrue, decide_eq_false_iff_not, not_or] at hs
              exact hs.1 ⟨w, hwB, hwI⟩
          · rintro ⟨j, hjF, hji, hval⟩
            have hji' : j.val < i.val := hji
            have hlt : j.val < m := by omega
            have hj0 := ih j.val hlt j rfl (Active.step hact hjF hji)
            rw [hj0] at hval
            exact Bool.false_ne_true hval
        rw [gateVal_unfold]
        by_cases hfi : sig I i = true
        · simp only [sideOf, hfi, ite_true] at hside0
          rw [hside0, Bool.and_false]
        · have hfif : sig I i = false := Bool.eq_false_iff.mpr hfi
          simp only [sideOf, hfif, Bool.false_eq_true, ite_false] at hside0
          rw [hside0, Bool.false_and]
    have hev := hItrue v hvI
    simp only [AndCountCircuit.eval, decide_eq_true_eq] at hev
    rcases hev with ⟨w, hw, _⟩ | ⟨j, hj, hval⟩
    · exact houtVars w hw
    · have hj0 := hzero j.val j rfl (Active.out hj)
      rw [hj0] at hval
      exact Bool.false_ne_true hval
  · rintro ⟨i, hact, hvi⟩ hvI
    have hs := (hact_false i hact).2
    simp only [sideTrue, decide_eq_false_iff_not, not_or] at hs
    exact hs.1 ⟨v, hvi, hvI⟩

lemma card_mis_le_two_pow_size {n : ℕ} (C : AndCountCircuit n)
    (M : Finset (Finset (Fin n)))
    (hcov : ∀ v : Fin n, ∃ I ∈ M, v ∈ I)
    (heval : ∀ I ∈ M, C.eval I = false ∧ ∀ u, u ∉ I → C.eval (insert u I) = true) :
    M.card ≤ 2 ^ C.size := by
  let sig : Finset (Fin n) → (Fin C.size → Bool) := fun I i =>
    sideTrue I (C.leftVars i) (C.leftGates i) i (C.gateVal I)
  have hchar := mis_char C M hcov heval
  have hinj : Set.InjOn sig (M : Set (Finset (Fin n))) := by
    intro I hIM J hJM hsig
    ext v
    have hI : v ∉ I ↔ ∃ i, Active C (sig I) i ∧ v ∈ (sideOf C (sig I) i).1 := hchar I hIM v
    have hJ : v ∉ J ↔ ∃ i, Active C (sig J) i ∧ v ∈ (sideOf C (sig J) i).1 := hchar J hJM v
    rw [hsig] at hI
    exact not_iff_not.mp (hI.trans hJ.symm)
  calc M.card
      ≤ (Finset.univ : Finset (Fin C.size → Bool)).card :=
        Finset.card_le_card_of_injOn sig (fun _ _ => Finset.mem_univ _) hinj
    _ = Fintype.card (Fin C.size → Bool) := Finset.card_univ
    _ = 2 ^ C.size := by simp [Fintype.card_bool, Fintype.card_fin]

def actGates3 (og lg1 rg1 lg2 rg2 s : ℕ) : ℕ :=
  let a1 := if og.testBit 2 then og ||| (if s.testBit 2 then rg2 else lg2) else og
  if a1.testBit 1 then a1 ||| (if s.testBit 1 then rg1 else lg1) else a1

def actSlots3 (og lg1 rg1 lg2 rg2 s : ℕ) : ℕ :=
  let a := actGates3 og lg1 rg1 lg2 rg2 s
  (if a.testBit 0 then (if s.testBit 0 then 2 else 1) else 0) |||
  (if a.testBit 1 then (if s.testBit 1 then 8 else 4) else 0) |||
  (if a.testBit 2 then (if s.testBit 2 then 32 else 16) else 0)

def masksOf3 (og lg1 rg1 lg2 rg2 : ℕ) : List ℕ :=
  ([0, 1, 2, 3, 4, 5, 6, 7].map (actSlots3 og lg1 rg1 lg2 rg2)).eraseDups

def slotOr6 (m b0 b1 b2 b3 b4 b5 : ℕ) : ℕ :=
  (if m.testBit 0 then b0 else 0) |||
  (if m.testBit 1 then b1 else 0) |||
  (if m.testBit 2 then b2 else 0) |||
  (if m.testBit 3 then b3 else 0) |||
  (if m.testBit 4 then b4 else 0) |||
  (if m.testBit 5 then b5 else 0)

def checkAssigned6 (b0 b1 b2 b3 b4 b5 : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (pvc, pm) :: rest =>
    (slotOr6 pm b0 b1 b2 b3 b4 b5 == pvc) && checkAssigned6 b0 b1 b2 b3 b4 b5 rest

def tryOneMask (vc used b0 b1 b2 b3 b4 b5 : ℕ)
    (assigned : List (ℕ × ℕ)) (cont : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool)
    (idx m : ℕ) : Bool :=
  if used.testBit idx then false
  else
    let nb0 := if m.testBit 0 then b0 &&& vc else b0
    let nb1 := if m.testBit 1 then b1 &&& vc else b1
    let nb2 := if m.testBit 2 then b2 &&& vc else b2
    let nb3 := if m.testBit 3 then b3 &&& vc else b3
    let nb4 := if m.testBit 4 then b4 &&& vc else b4
    let nb5 := if m.testBit 5 then b5 &&& vc else b5
    if slotOr6 m nb0 nb1 nb2 nb3 nb4 nb5 == vc then
      if checkAssigned6 nb0 nb1 nb2 nb3 nb4 nb5 assigned then
        cont (used ||| (1 <<< idx)) nb0 nb1 nb2 nb3 nb4 nb5 ((vc, m) :: assigned)
      else false
    else false

def dfsTryMasks (vc used b0 b1 b2 b3 b4 b5 : ℕ)
    (assigned : List (ℕ × ℕ)) (cont : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool)
    (idx : ℕ) : List ℕ → Bool
  | [] => false
  | m :: ms =>
    if tryOneMask vc used b0 b1 b2 b3 b4 b5 assigned cont idx m then true
    else dfsTryMasks vc used b0 b1 b2 b3 b4 b5 assigned cont (idx + 1) ms

def dfsCover6 (masks : List ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | [], _, _, _, _, _, _, _, _ => true
  | vc :: rest, used, b0, b1, b2, b3, b4, b5, assigned =>
    dfsTryMasks vc used b0 b1 b2 b3 b4 b5 assigned (dfsCover6 masks rest) 0 masks

def sub8 (x y : ℕ) : Prop := ∀ k : ℕ, k < 8 → x.testBit k = true → y.testBit k = true

lemma sub8_and (x y vc : ℕ) (hxy : sub8 x y) (hxvc : sub8 x vc) : sub8 x (y &&& vc) := by
  intro k hk hxk
  rw [Nat.testBit_and, hxy k hk hxk, hxvc k hk hxk]
  rfl

lemma slotOr6_testBit (m b0 b1 b2 b3 b4 b5 k : ℕ) :
    (slotOr6 m b0 b1 b2 b3 b4 b5).testBit k =
      ((m.testBit 0 && b0.testBit k) || (m.testBit 1 && b1.testBit k) ||
       (m.testBit 2 && b2.testBit k) || (m.testBit 3 && b3.testBit k) ||
       (m.testBit 4 && b4.testBit k) || (m.testBit 5 && b5.testBit k)) := by
  unfold slotOr6
  simp only [Nat.testBit_or]
  cases m.testBit 0 <;> cases m.testBit 1 <;> cases m.testBit 2 <;>
  cases m.testBit 3 <;> cases m.testBit 4 <;> cases m.testBit 5 <;> simp

lemma slotOr6_eq_of_bounds (m vc t0 t1 t2 t3 t4 t5 b0 b1 b2 b3 b4 b5 : ℕ)
    (hvc : vc < 256)
    (hb0 : b0 < 256) (hb1 : b1 < 256) (hb2 : b2 < 256)
    (hb3 : b3 < 256) (hb4 : b4 < 256) (hb5 : b5 < 256)
    (h0 : sub8 t0 b0) (h1 : sub8 t1 b1) (h2 : sub8 t2 b2)
    (h3 : sub8 t3 b3) (h4 : sub8 t4 b4) (h5 : sub8 t5 b5)
    (hcov : ∀ k < 8, vc.testBit k = true → (slotOr6 m t0 t1 t2 t3 t4 t5).testBit k = true)
    (hub0 : m.testBit 0 = true → sub8 b0 vc) (hub1 : m.testBit 1 = true → sub8 b1 vc)
    (hub2 : m.testBit 2 = true → sub8 b2 vc) (hub3 : m.testBit 3 = true → sub8 b3 vc)
    (hub4 : m.testBit 4 = true → sub8 b4 vc) (hub5 : m.testBit 5 = true → sub8 b5 vc) :
    slotOr6 m b0 b1 b2 b3 b4 b5 = vc := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 8
  · rw [slotOr6_testBit]
    cases hv : vc.testBit k with
    | false =>
      have hfalse : ∀ (bit : Bool) (b : ℕ), (bit = true → sub8 b vc) → (bit && b.testBit k) = false := by
        intro bit b hub
        cases bit with
        | false => rfl
        | true =>
          cases hbk : b.testBit k with
          | false => rfl
          | true => have := hub rfl k hk hbk; rw [hv] at this; exact absurd this Bool.false_ne_true
      rw [hfalse _ _ hub0, hfalse _ _ hub1, hfalse _ _ hub2,
          hfalse _ _ hub3, hfalse _ _ hub4, hfalse _ _ hub5]
      rfl
    | true =>
      have ht := hcov k hk hv
      rw [slotOr6_testBit] at ht
      have hmono : ∀ (bit : Bool) (t b : ℕ), sub8 t b → (bit && t.testBit k) = true → (bit && b.testBit k) = true := by
        intro bit t b htb hbt
        rw [Bool.and_eq_true] at hbt ⊢
        exact ⟨hbt.1, htb k hk hbt.2⟩
      simp only [Bool.or_eq_true] at ht ⊢
      rcases ht with (((((ht0 | ht1) | ht2) | ht3) | ht4) | ht5)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hmono _ _ _ h0 ht0)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hmono _ _ _ h1 ht1)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (hmono _ _ _ h2 ht2))))
      · exact Or.inl (Or.inl (Or.inr (hmono _ _ _ h3 ht3)))
      · exact Or.inl (Or.inr (hmono _ _ _ h4 ht4))
      · exact Or.inr (hmono _ _ _ h5 ht5)
  · have hge : 8 ≤ k := by omega
    have hlt256 : ∀ x : ℕ, x < 256 → x.testBit k = false := by
      intro x hx
      apply Nat.testBit_eq_false_of_lt
      calc x < 256 := hx
        _ = 2 ^ 8 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hge
    rw [slotOr6_testBit, hlt256 vc hvc, hlt256 b0 hb0, hlt256 b1 hb1, hlt256 b2 hb2,
        hlt256 b3 hb3, hlt256 b4 hb4, hlt256 b5 hb5]
    simp

lemma lt256_and (a b : ℕ) (ha : a < 256) : (a &&& b) < 256 :=
  Nat.lt_of_le_of_lt Nat.and_le_left ha

lemma checkAssigned6_sound (t0 t1 t2 t3 t4 t5 b0 b1 b2 b3 b4 b5 : ℕ)
    (hb0 : b0 < 256) (hb1 : b1 < 256) (hb2 : b2 < 256)
    (hb3 : b3 < 256) (hb4 : b4 < 256) (hb5 : b5 < 256)
    (h0 : sub8 t0 b0) (h1 : sub8 t1 b1) (h2 : sub8 t2 b2)
    (h3 : sub8 t3 b3) (h4 : sub8 t4 b4) (h5 : sub8 t5 b5)
    (assigned : List (ℕ × ℕ))
    (hass : ∀ p ∈ assigned, p.1 < 256 ∧
      (∀ k < 8, p.1.testBit k = true → (slotOr6 p.2 t0 t1 t2 t3 t4 t5).testBit k = true) ∧
      (p.2.testBit 0 = true → sub8 b0 p.1) ∧ (p.2.testBit 1 = true → sub8 b1 p.1) ∧
      (p.2.testBit 2 = true → sub8 b2 p.1) ∧ (p.2.testBit 3 = true → sub8 b3 p.1) ∧
      (p.2.testBit 4 = true → sub8 b4 p.1) ∧ (p.2.testBit 5 = true → sub8 b5 p.1)) :
    checkAssigned6 b0 b1 b2 b3 b4 b5 assigned = true := by
  induction assigned with
  | nil => rfl
  | cons p rest ih =>
    unfold checkAssigned6
    obtain ⟨hp1, hpcov, hu0, hu1, hu2, hu3, hu4, hu5⟩ := hass p (List.mem_cons_self ..)
    have heq := slotOr6_eq_of_bounds p.2 p.1 t0 t1 t2 t3 t4 t5 b0 b1 b2 b3 b4 b5
      hp1 hb0 hb1 hb2 hb3 hb4 hb5 h0 h1 h2 h3 h4 h5 hpcov hu0 hu1 hu2 hu3 hu4 hu5
    rw [heq, beq_self_eq_true, Bool.true_and]
    exact ih (fun q hq => hass q (List.mem_cons_of_mem _ hq))

lemma dfsTryMasks_sound (vc used b0 b1 b2 b3 b4 b5 : ℕ)
    (assigned : List (ℕ × ℕ)) (cont : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool)
    (idx : ℕ) (ms : List ℕ) (j : ℕ) (hj : j < ms.length)
    (hunused : used.testBit (idx + j) = false)
    (heq : let m := ms[j]
      let nb0 := if m.testBit 0 then b0 &&& vc else b0
      let nb1 := if m.testBit 1 then b1 &&& vc else b1
      let nb2 := if m.testBit 2 then b2 &&& vc else b2
      let nb3 := if m.testBit 3 then b3 &&& vc else b3
      let nb4 := if m.testBit 4 then b4 &&& vc else b4
      let nb5 := if m.testBit 5 then b5 &&& vc else b5
      slotOr6 m nb0 nb1 nb2 nb3 nb4 nb5 = vc ∧
      checkAssigned6 nb0 nb1 nb2 nb3 nb4 nb5 assigned = true ∧
      cont (used ||| (1 <<< (idx + j))) nb0 nb1 nb2 nb3 nb4 nb5 ((vc, m) :: assigned) = true) :
    dfsTryMasks vc used b0 b1 b2 b3 b4 b5 assigned cont idx ms = true := by
  induction ms generalizing idx j with
  | nil => simp at hj
  | cons m rest ih =>
    unfold dfsTryMasks
    cases j with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero] at hunused heq
      rcases heq with ⟨h1, h2, h3⟩
      have htry : tryOneMask vc used b0 b1 b2 b3 b4 b5 assigned cont idx m = true := by
        unfold tryOneMask
        dsimp only
        rw [hunused]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [h1, beq_self_eq_true]
        simp only [↓reduceIte]
        rw [h2]
        simp only [↓reduceIte]
        exact h3
      rw [htry]
      rfl
    | succ j' =>
      cases hth : tryOneMask vc used b0 b1 b2 b3 b4 b5 assigned cont idx m with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hj' : j' < rest.length := by simpa using hj
        have hidx : idx + 1 + j' = idx + (j' + 1) := by omega
        apply ih (idx + 1) j' hj' (by rwa [hidx])
        simpa [hidx] using heq

lemma dfsCover6_sound (masks : List ℕ) (t0 t1 t2 t3 t4 t5 : ℕ)
    (vcs : List ℕ) (used b0 b1 b2 b3 b4 b5 : ℕ) (assigned : List (ℕ × ℕ))
    (hb0 : b0 < 256) (hb1 : b1 < 256) (hb2 : b2 < 256)
    (hb3 : b3 < 256) (hb4 : b4 < 256) (hb5 : b5 < 256)
    (h0 : sub8 t0 b0) (h1 : sub8 t1 b1) (h2 : sub8 t2 b2)
    (h3 : sub8 t3 b3) (h4 : sub8 t4 b4) (h5 : sub8 t5 b5)
    (hass : ∀ p ∈ assigned, p.1 < 256 ∧
      (∀ k < 8, p.1.testBit k = true → (slotOr6 p.2 t0 t1 t2 t3 t4 t5).testBit k = true) ∧
      (p.2.testBit 0 = true → sub8 b0 p.1) ∧ (p.2.testBit 1 = true → sub8 b1 p.1) ∧
      (p.2.testBit 2 = true → sub8 b2 p.1) ∧ (p.2.testBit 3 = true → sub8 b3 p.1) ∧
      (p.2.testBit 4 = true → sub8 b4 p.1) ∧ (p.2.testBit 5 = true → sub8 b5 p.1))
    (f : Fin vcs.length → Fin masks.length)
    (hinj : Function.Injective f)
    (hfree : ∀ i : Fin vcs.length, used.testBit (f i).val = false)
    (hgood : ∀ i : Fin vcs.length,
      let vc := vcs[i.val]
      let m := masks[(f i).val]
      vc < 256 ∧
      (∀ k < 8, vc.testBit k = true → (slotOr6 m t0 t1 t2 t3 t4 t5).testBit k = true) ∧
      (m.testBit 0 = true → sub8 t0 vc) ∧ (m.testBit 1 = true → sub8 t1 vc) ∧
      (m.testBit 2 = true → sub8 t2 vc) ∧ (m.testBit 3 = true → sub8 t3 vc) ∧
      (m.testBit 4 = true → sub8 t4 vc) ∧ (m.testBit 5 = true → sub8 t5 vc)) :
    dfsCover6 masks vcs used b0 b1 b2 b3 b4 b5 assigned = true := by
  induction vcs generalizing used b0 b1 b2 b3 b4 b5 assigned with
  | nil => rfl
  | cons vc rest ih =>
    unfold dfsCover6
    let j0 := f ⟨0, Nat.zero_lt_succ _⟩
    have hj0_lt : j0.val < masks.length := j0.isLt
    have hj0_free : used.testBit (0 + j0.val) = false := by
      rw [Nat.zero_add]
      exact hfree ⟨0, Nat.zero_lt_succ _⟩
    obtain ⟨hvc, hvc_cov, ht0, ht1, ht2, ht3, ht4, ht5⟩ := hgood ⟨0, Nat.zero_lt_succ _⟩
    let m := masks[j0.val]
    let nb0 := if m.testBit 0 then b0 &&& vc else b0
    let nb1 := if m.testBit 1 then b1 &&& vc else b1
    let nb2 := if m.testBit 2 then b2 &&& vc else b2
    let nb3 := if m.testBit 3 then b3 &&& vc else b3
    let nb4 := if m.testBit 4 then b4 &&& vc else b4
    let nb5 := if m.testBit 5 then b5 &&& vc else b5
    have hnb_lt : ∀ (bit : Bool) (b : ℕ), b < 256 → (if bit then b &&& vc else b) < 256 := by
      intro bit b hb; cases bit <;> simp [hb, lt256_and b vc hb]
    have hnb_sub : ∀ (bit : Bool) (t b : ℕ), sub8 t b → (bit = true → sub8 t vc) →
        sub8 t (if bit then b &&& vc else b) := by
      intro bit t b htb htv; cases bit with
      | false => simpa using htb
      | true => simpa using sub8_and t b vc htb (htv rfl)
    have hnb_le : ∀ (bit : Bool) (b : ℕ), sub8 (if bit then b &&& vc else b) b := by
      intro bit b k hk h; cases bit with
      | false => exact h
      | true => simp only [↓reduceIte, Nat.testBit_and, Bool.and_eq_true] at h; exact h.1
    have hnb_vc : ∀ (bit : Bool) (b : ℕ), bit = true → sub8 (if bit then b &&& vc else b) vc := by
      intro bit b hbit k hk h
      rw [hbit] at h
      simp only [↓reduceIte, Nat.testBit_and, Bool.and_eq_true] at h
      exact h.2
    have hnb0_lt : nb0 < 256 := hnb_lt (m.testBit 0) b0 hb0
    have hnb1_lt : nb1 < 256 := hnb_lt (m.testBit 1) b1 hb1
    have hnb2_lt : nb2 < 256 := hnb_lt (m.testBit 2) b2 hb2
    have hnb3_lt : nb3 < 256 := hnb_lt (m.testBit 3) b3 hb3
    have hnb4_lt : nb4 < 256 := hnb_lt (m.testBit 4) b4 hb4
    have hnb5_lt : nb5 < 256 := hnb_lt (m.testBit 5) b5 hb5
    have hnb0_s : sub8 t0 nb0 := hnb_sub (m.testBit 0) t0 b0 h0 ht0
    have hnb1_s : sub8 t1 nb1 := hnb_sub (m.testBit 1) t1 b1 h1 ht1
    have hnb2_s : sub8 t2 nb2 := hnb_sub (m.testBit 2) t2 b2 h2 ht2
    have hnb3_s : sub8 t3 nb3 := hnb_sub (m.testBit 3) t3 b3 h3 ht3
    have hnb4_s : sub8 t4 nb4 := hnb_sub (m.testBit 4) t4 b4 h4 ht4
    have hnb5_s : sub8 t5 nb5 := hnb_sub (m.testBit 5) t5 b5 h5 ht5
    have htrans : ∀ x y z, sub8 x y → sub8 y z → sub8 x z := fun x y z h1 h2 k hk hx => h2 k hk (h1 k hk hx)
    have hass' : ∀ p ∈ assigned, p.1 < 256 ∧
        (∀ k < 8, p.1.testBit k = true → (slotOr6 p.2 t0 t1 t2 t3 t4 t5).testBit k = true) ∧
        (p.2.testBit 0 = true → sub8 nb0 p.1) ∧ (p.2.testBit 1 = true → sub8 nb1 p.1) ∧
        (p.2.testBit 2 = true → sub8 nb2 p.1) ∧ (p.2.testBit 3 = true → sub8 nb3 p.1) ∧
        (p.2.testBit 4 = true → sub8 nb4 p.1) ∧ (p.2.testBit 5 = true → sub8 nb5 p.1) := by
      intro p hp
      obtain ⟨hp1, hpc, hu0, hu1, hu2, hu3, hu4, hu5⟩ := hass p hp
      exact ⟨hp1, hpc,
        fun h => htrans _ _ _ (hnb_le (m.testBit 0) b0) (hu0 h),
        fun h => htrans _ _ _ (hnb_le (m.testBit 1) b1) (hu1 h),
        fun h => htrans _ _ _ (hnb_le (m.testBit 2) b2) (hu2 h),
        fun h => htrans _ _ _ (hnb_le (m.testBit 3) b3) (hu3 h),
        fun h => htrans _ _ _ (hnb_le (m.testBit 4) b4) (hu4 h),
        fun h => htrans _ _ _ (hnb_le (m.testBit 5) b5) (hu5 h)⟩
    apply dfsTryMasks_sound vc used b0 b1 b2 b3 b4 b5 assigned (dfsCover6 masks rest) 0 masks j0.val hj0_lt hj0_free
    refine ⟨?_, ?_, ?_⟩
    · exact slotOr6_eq_of_bounds m vc t0 t1 t2 t3 t4 t5 nb0 nb1 nb2 nb3 nb4 nb5
        hvc hnb0_lt hnb1_lt hnb2_lt hnb3_lt hnb4_lt hnb5_lt
        hnb0_s hnb1_s hnb2_s hnb3_s hnb4_s hnb5_s
        hvc_cov (hnb_vc (m.testBit 0) b0) (hnb_vc (m.testBit 1) b1) (hnb_vc (m.testBit 2) b2)
        (hnb_vc (m.testBit 3) b3) (hnb_vc (m.testBit 4) b4) (hnb_vc (m.testBit 5) b5)
    · exact checkAssigned6_sound t0 t1 t2 t3 t4 t5 nb0 nb1 nb2 nb3 nb4 nb5
        hnb0_lt hnb1_lt hnb2_lt hnb3_lt hnb4_lt hnb5_lt
        hnb0_s hnb1_s hnb2_s hnb3_s hnb4_s hnb5_s assigned hass'
    · simp only [Nat.zero_add]
      let f' : Fin rest.length → Fin masks.length := fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      apply ih (used ||| (1 <<< j0.val)) nb0 nb1 nb2 nb3 nb4 nb5 ((vc, m) :: assigned)
        hnb0_lt hnb1_lt hnb2_lt hnb3_lt hnb4_lt hnb5_lt
        hnb0_s hnb1_s hnb2_s hnb3_s hnb4_s hnb5_s
        (by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨hvc, hvc_cov, hnb_vc (m.testBit 0) b0, hnb_vc (m.testBit 1) b1,
              hnb_vc (m.testBit 2) b2, hnb_vc (m.testBit 3) b3, hnb_vc (m.testBit 4) b4, hnb_vc (m.testBit 5) b5⟩
          · exact hass' p hp')
        f'
        (by
          intro a b hab
          have h := hinj hab
          exact Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
        (by
          intro i
          rw [Nat.testBit_or, hfree ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, Bool.false_or]
          have hne : (f' i).val ≠ j0.val := by
            intro heq
            have h := hinj (Fin.ext heq)
            exact Nat.succ_ne_zero i.val (congrArg Fin.val h)
          rw [Nat.testBit_shiftLeft]
          by_cases hlt : (f' i).val < j0.val
          · simp [Nat.not_le.mpr hlt]
          · have hgt : 0 < (f' i).val - j0.val := by omega
            have h1 : (1 : ℕ).testBit ((f' i).val - j0.val) = false := by
              apply Nat.testBit_eq_false_of_lt
              calc 1 < 2 := by omega
                _ = 2 ^ 1 := by decide
                _ ≤ 2 ^ ((f' i).val - j0.val) := Nat.pow_le_pow_right (by omega) hgt
            simp [h1])
        (by
          intro i
          simpa [f'] using hgood ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

def finsetMask8 (S : Finset (Fin 8)) : ℕ :=
  (if (0 : Fin 8) ∈ S then 1 else 0) |||
  (if (1 : Fin 8) ∈ S then 2 else 0) |||
  (if (2 : Fin 8) ∈ S then 4 else 0) |||
  (if (3 : Fin 8) ∈ S then 8 else 0) |||
  (if (4 : Fin 8) ∈ S then 16 else 0) |||
  (if (5 : Fin 8) ∈ S then 32 else 0) |||
  (if (6 : Fin 8) ∈ S then 64 else 0) |||
  (if (7 : Fin 8) ∈ S then 128 else 0)

lemma finsetMask8_lt (S : Finset (Fin 8)) : finsetMask8 S < 256 := by
  have hor : ∀ a b : ℕ, a < 2 ^ 8 → b < 2 ^ 8 → (a ||| b) < 2 ^ 8 := fun a b ha hb => Nat.or_lt_two_pow ha hb
  have hbit : ∀ (P : Prop) [Decidable P] (v : ℕ), v < 2 ^ 8 → (if P then v else 0) < 2 ^ 8 := by
    intro P _ v hv; split_ifs <;> omega
  unfold finsetMask8
  change _ < 2 ^ 8
  exact hor _ _ (hor _ _ (hor _ _ (hor _ _ (hor _ _ (hor _ _ (hor _ _
    (hbit _ 1 (by omega)) (hbit _ 2 (by omega))) (hbit _ 4 (by omega)))
    (hbit _ 8 (by omega))) (hbit _ 16 (by omega))) (hbit _ 32 (by omega)))
    (hbit _ 64 (by omega))) (hbit _ 128 (by omega))

lemma finsetMask8_testBit (S : Finset (Fin 8)) (v : Fin 8) :
    (finsetMask8 S).testBit v.val = true ↔ v ∈ S := by
  have hite : ∀ (P : Prop) [Decidable P] (a k : ℕ),
      (if P then a else 0).testBit k = (decide P && a.testBit k) := by
    intro P _ a k; by_cases h : P <;> simp [h]
  have hpow : ∀ i j : Fin 8, (1 <<< i.val).testBit j.val = decide (i = j) := by decide
  unfold finsetMask8
  change (((if (0 : Fin 8) ∈ S then 1 <<< 0 else 0) |||
    (if (1 : Fin 8) ∈ S then 1 <<< 1 else 0) |||
    (if (2 : Fin 8) ∈ S then 1 <<< 2 else 0) |||
    (if (3 : Fin 8) ∈ S then 1 <<< 3 else 0) |||
    (if (4 : Fin 8) ∈ S then 1 <<< 4 else 0) |||
    (if (5 : Fin 8) ∈ S then 1 <<< 5 else 0) |||
    (if (6 : Fin 8) ∈ S then 1 <<< 6 else 0) |||
    (if (7 : Fin 8) ∈ S then 1 <<< 7 else 0)).testBit v.val = true) ↔ v ∈ S
  simp only [Nat.testBit_or, hite]
  have h0 := hpow 0 v; have h1 := hpow 1 v; have h2 := hpow 2 v; have h3 := hpow 3 v
  have h4 := hpow 4 v; have h5 := hpow 5 v; have h6 := hpow 6 v; have h7 := hpow 7 v
  fin_cases v <;> simp_all [Bool.or_eq_true]

def activeOf3 (C : AndCountCircuit 8) (hsz : C.size = 3) (s : Fin C.size → Bool) : ℕ :=
  let g0 : Fin C.size := ⟨0, by omega⟩
  let g1 : Fin C.size := ⟨1, by omega⟩
  let g2 : Fin C.size := ⟨2, by omega⟩
  let og := (if g0 ∈ C.outGates then 1 else 0) + (if g1 ∈ C.outGates then 2 else 0) + (if g2 ∈ C.outGates then 4 else 0)
  let lg1 := if g0 ∈ C.leftGates g1 then 1 else 0
  let rg1 := if g0 ∈ C.rightGates g1 then 1 else 0
  let lg2 := (if g0 ∈ C.leftGates g2 then 1 else 0) + (if g1 ∈ C.leftGates g2 then 2 else 0)
  let rg2 := (if g0 ∈ C.rightGates g2 then 1 else 0) + (if g1 ∈ C.rightGates g2 then 2 else 0)
  let sc := (if s g0 then 1 else 0) + (if s g1 then 2 else 0) + (if s g2 then 4 else 0)
  actSlots3 og lg1 rg1 lg2 rg2 sc

lemma actGates3_bits (og lg1 rg1 lg2 rg2 sc : ℕ)
    (hlg1_1 : lg1.testBit 1 = false) (hlg1_2 : lg1.testBit 2 = false)
    (hrg1_1 : rg1.testBit 1 = false) (hrg1_2 : rg1.testBit 2 = false)
    (hlg2_2 : lg2.testBit 2 = false) (hrg2_2 : rg2.testBit 2 = false) :
    (actGates3 og lg1 rg1 lg2 rg2 sc).testBit 2 = og.testBit 2 ∧
    (actGates3 og lg1 rg1 lg2 rg2 sc).testBit 1 =
      (og.testBit 1 || (og.testBit 2 && (if sc.testBit 2 then rg2 else lg2).testBit 1)) ∧
    (actGates3 og lg1 rg1 lg2 rg2 sc).testBit 0 =
      (og.testBit 0 || (og.testBit 2 && (if sc.testBit 2 then rg2 else lg2).testBit 0) ||
        ((og.testBit 1 || (og.testBit 2 && (if sc.testBit 2 then rg2 else lg2).testBit 1)) &&
          (if sc.testBit 1 then rg1 else lg1).testBit 0)) := by
  unfold actGates3
  cases hsc1 : sc.testBit 1 <;> cases hsc2 : sc.testBit 2 <;>
  cases hog2 : og.testBit 2 <;> cases hog1 : og.testBit 1 <;>
  cases hlg2_1 : lg2.testBit 1 <;> cases hrg2_1 : rg2.testBit 1 <;>
  simp [Nat.testBit_or, hlg1_1, hlg1_2, hrg1_1, hrg1_2, hlg2_2, hrg2_2,
    hsc1, hsc2, hog2, hog1, hlg2_1, hrg2_1]

lemma active_iff_actGates3 (C : AndCountCircuit 8) (hsz : C.size = 3) (s : Fin C.size → Bool) :
    let g0 : Fin C.size := ⟨0, by omega⟩
    let g1 : Fin C.size := ⟨1, by omega⟩
    let g2 : Fin C.size := ⟨2, by omega⟩
    let og := (if g0 ∈ C.outGates then 1 else 0) + (if g1 ∈ C.outGates then 2 else 0) + (if g2 ∈ C.outGates then 4 else 0)
    let lg1 := if g0 ∈ C.leftGates g1 then 1 else 0
    let rg1 := if g0 ∈ C.rightGates g1 then 1 else 0
    let lg2 := (if g0 ∈ C.leftGates g2 then 1 else 0) + (if g1 ∈ C.leftGates g2 then 2 else 0)
    let rg2 := (if g0 ∈ C.rightGates g2 then 1 else 0) + (if g1 ∈ C.rightGates g2 then 2 else 0)
    let sc := (if s g0 then 1 else 0) + (if s g1 then 2 else 0) + (if s g2 then 4 else 0)
    ∀ i : Fin C.size, Active C s i ↔ (actGates3 og lg1 rg1 lg2 rg2 sc).testBit i.val = true := by
  intro g0 g1 g2 og lg1 rg1 lg2 rg2 sc
  have hlg1_1 : lg1.testBit 1 = false := by by_cases a : g0 ∈ C.leftGates g1 <;> (simp only [lg1, a, ↓reduceIte]; decide)
  have hlg1_2 : lg1.testBit 2 = false := by by_cases a : g0 ∈ C.leftGates g1 <;> (simp only [lg1, a, ↓reduceIte]; decide)
  have hrg1_1 : rg1.testBit 1 = false := by by_cases a : g0 ∈ C.rightGates g1 <;> (simp only [rg1, a, ↓reduceIte]; decide)
  have hrg1_2 : rg1.testBit 2 = false := by by_cases a : g0 ∈ C.rightGates g1 <;> (simp only [rg1, a, ↓reduceIte]; decide)
  have hlg2_2 : lg2.testBit 2 = false := by by_cases a : g0 ∈ C.leftGates g2 <;> by_cases b : g1 ∈ C.leftGates g2 <;> (simp only [lg2, a, b, ↓reduceIte]; decide)
  have hrg2_2 : rg2.testBit 2 = false := by by_cases a : g0 ∈ C.rightGates g2 <;> by_cases b : g1 ∈ C.rightGates g2 <;> (simp only [rg2, a, b, ↓reduceIte]; decide)
  have hbits := actGates3_bits og lg1 rg1 lg2 rg2 sc hlg1_1 hlg1_2 hrg1_1 hrg1_2 hlg2_2 hrg2_2
  have hsc1 : sc.testBit 1 = s g1 := by cases h0 : s g0 <;> cases h1 : s g1 <;> cases h2 : s g2 <;> (simp only [sc, h0, h1, h2]; decide)
  have hsc2 : sc.testBit 2 = s g2 := by cases h0 : s g0 <;> cases h1 : s g1 <;> cases h2 : s g2 <;> (simp only [sc, h0, h1, h2]; decide)
  have hog0 : og.testBit 0 = true ↔ g0 ∈ C.outGates := by
    by_cases a : g0 ∈ C.outGates <;> by_cases b : g1 ∈ C.outGates <;> by_cases c : g2 ∈ C.outGates <;> simp [og, a, b, c] <;> decide
  have hog1 : og.testBit 1 = true ↔ g1 ∈ C.outGates := by
    by_cases a : g0 ∈ C.outGates <;> by_cases b : g1 ∈ C.outGates <;> by_cases c : g2 ∈ C.outGates <;> simp [og, a, b, c] <;> decide
  have hog2 : og.testBit 2 = true ↔ g2 ∈ C.outGates := by
    by_cases a : g0 ∈ C.outGates <;> by_cases b : g1 ∈ C.outGates <;> by_cases c : g2 ∈ C.outGates <;> simp [og, a, b, c] <;> decide
  have hside10 : (if s g1 then rg1 else lg1).testBit 0 = true ↔ g0 ∈ (sideOf C s g1).2 := by
    cases hs : s g1 <;> (simp only [sideOf, hs, lg1, rg1, ↓reduceIte, Bool.false_eq_true]; by_cases a : g0 ∈ C.leftGates g1 <;> by_cases b : g0 ∈ C.rightGates g1 <;> simp [a, b])
  have hside20 : (if s g2 then rg2 else lg2).testBit 0 = true ↔ g0 ∈ (sideOf C s g2).2 := by
    cases hs : s g2 <;> simp only [sideOf, hs, lg2, rg2, ↓reduceIte, Bool.false_eq_true]
    · by_cases a : g0 ∈ C.leftGates g2 <;> by_cases b : g1 ∈ C.leftGates g2 <;> simp [a, b] <;> decide
    · by_cases a : g0 ∈ C.rightGates g2 <;> by_cases b : g1 ∈ C.rightGates g2 <;> simp [a, b] <;> decide
  have hside21 : (if s g2 then rg2 else lg2).testBit 1 = true ↔ g1 ∈ (sideOf C s g2).2 := by
    cases hs : s g2 <;> simp only [sideOf, hs, lg2, rg2, ↓reduceIte, Bool.false_eq_true]
    · by_cases a : g0 ∈ C.leftGates g2 <;> by_cases b : g1 ∈ C.leftGates g2 <;> simp [a, b] <;> decide
    · by_cases a : g0 ∈ C.rightGates g2 <;> by_cases b : g1 ∈ C.rightGates g2 <;> simp [a, b] <;> decide
  have h2 : (actGates3 og lg1 rg1 lg2 rg2 sc).testBit 2 = true ↔ g2 ∈ C.outGates := by
    rw [hbits.1, hog2]
  have h1 : (actGates3 og lg1 rg1 lg2 rg2 sc).testBit 1 = true ↔
      g1 ∈ C.outGates ∨ (g2 ∈ C.outGates ∧ g1 ∈ (sideOf C s g2).2) := by
    rw [hbits.2.1, hsc2, Bool.or_eq_true, Bool.and_eq_true, hog1, hog2, hside21]
  have h0 : (actGates3 og lg1 rg1 lg2 rg2 sc).testBit 0 = true ↔
      g0 ∈ C.outGates ∨ (g2 ∈ C.outGates ∧ g0 ∈ (sideOf C s g2).2) ∨
      ((g1 ∈ C.outGates ∨ (g2 ∈ C.outGates ∧ g1 ∈ (sideOf C s g2).2)) ∧ g0 ∈ (sideOf C s g1).2) := by
    rw [hbits.2.2, hsc1, hsc2]
    simp only [Bool.or_eq_true, Bool.and_eq_true, hog0, hog1, hog2, hside20, hside21, hside10]
    exact or_assoc
  have hi_cases : ∀ i : Fin C.size, i = g0 ∨ i = g1 ∨ i = g2 := by
    intro i; have hilt : i.val < 3 := hsz ▸ i.isLt
    by_cases h0' : i.val = 0
    · exact Or.inl (Fin.ext h0')
    · by_cases h1' : i.val = 1
      · exact Or.inr (Or.inl (Fin.ext h1'))
      · exact Or.inr (Or.inr (Fin.ext (show i.val = 2 by omega)))
  intro i
  constructor
  · intro hact
    induction hact with
    | @out i' hi' =>
      rcases hi_cases i' with rfl | rfl | rfl
      · exact h0.mpr (Or.inl hi')
      · exact h1.mpr (Or.inl hi')
      · exact h2.mpr hi'
    | @step i' j' hact hj hlt ih =>
      rcases hi_cases i' with rfl | rfl | rfl
      · exact absurd hlt (Nat.not_lt_zero _)
      · have hj0 : j' = g0 := Fin.ext (show j'.val = 0 by have : j'.val < 1 := hlt; omega)
        subst hj0
        exact h0.mpr (Or.inr (Or.inr ⟨h1.mp ih, hj⟩))
      · rcases hi_cases j' with rfl | rfl | rfl
        · exact h0.mpr (Or.inr (Or.inl ⟨h2.mp ih, hj⟩))
        · exact h1.mpr (Or.inr ⟨h2.mp ih, hj⟩)
        · exact absurd hlt (Nat.lt_irrefl _)
  · intro hbit
    rcases hi_cases i with rfl | rfl | rfl
    · rcases h0.mp hbit with hg0 | ⟨hg2, h20⟩ | ⟨hg1, h10⟩
      · exact Active.out hg0
      · exact Active.step (Active.out hg2) h20 (by show (0 : ℕ) < 2; omega)
      · have ha1 : Active C s g1 := by
          rcases hg1 with ho1 | ⟨ho2, h21⟩
          · exact Active.out ho1
          · exact Active.step (Active.out ho2) h21 (by show (1 : ℕ) < 2; omega)
        exact Active.step ha1 h10 (by show (0 : ℕ) < 1; omega)
    · rcases h1.mp hbit with hg1 | ⟨hg2, h21⟩
      · exact Active.out hg1
      · exact Active.step (Active.out hg2) h21 (by show (1 : ℕ) < 2; omega)
    · exact Active.out (h2.mp hbit)

set_option maxHeartbeats 800000 in
lemma refute_n3_of_dfs (C : AndCountCircuit 8) (hsz : C.size = 3)
    (M : Finset (Finset (Fin 8))) (Mlist : List (Finset (Fin 8)))
    (hMsub : ∀ I ∈ Mlist, I ∈ M) (hMnd : Mlist.Nodup)
    (hcov : ∀ v : Fin 8, ∃ I ∈ M, v ∈ I)
    (heval : ∀ I ∈ M, C.eval I = false ∧ ∀ u, u ∉ I → C.eval (insert u I) = true)
    (hunsat : ∀ (og : Fin 8) (lg1 : Fin 2) (rg1 : Fin 2) (lg2 : Fin 4) (rg2 : Fin 4),
      let masks := masksOf3 og.val lg1.val rg1.val lg2.val rg2.val
      masks.length < Mlist.length ∨
      dfsCover6 masks (Mlist.map (fun I => finsetMask8 (Finset.univ \ I))) 0 255 255 255 255 255 255 [] = false) :
    False := by
  let g0 : Fin C.size := ⟨0, by omega⟩
  let g1 : Fin C.size := ⟨1, by omega⟩
  let g2 : Fin C.size := ⟨2, by omega⟩
  let og := (if g0 ∈ C.outGates then 1 else 0) + (if g1 ∈ C.outGates then 2 else 0) + (if g2 ∈ C.outGates then 4 else 0)
  let lg1 := if g0 ∈ C.leftGates g1 then 1 else 0
  let rg1 := if g0 ∈ C.rightGates g1 then 1 else 0
  let lg2 := (if g0 ∈ C.leftGates g2 then 1 else 0) + (if g1 ∈ C.leftGates g2 then 2 else 0)
  let rg2 := (if g0 ∈ C.rightGates g2 then 1 else 0) + (if g1 ∈ C.rightGates g2 then 2 else 0)
  have hog_lt : og < 8 := by simp only [og]; split_ifs <;> omega
  have hlg1_lt : lg1 < 2 := by simp only [lg1]; split_ifs <;> omega
  have hrg1_lt : rg1 < 2 := by simp only [rg1]; split_ifs <;> omega
  have hlg2_lt : lg2 < 4 := by simp only [lg2]; split_ifs <;> omega
  have hrg2_lt : rg2 < 4 := by simp only [rg2]; split_ifs <;> omega
  let masks := masksOf3 og lg1 rg1 lg2 rg2
  let t0 := finsetMask8 (C.leftVars g0)
  let t1 := finsetMask8 (C.rightVars g0)
  let t2 := finsetMask8 (C.leftVars g1)
  let t3 := finsetMask8 (C.rightVars g1)
  let t4 := finsetMask8 (C.leftVars g2)
  let t5 := finsetMask8 (C.rightVars g2)
  let sig : Finset (Fin 8) → (Fin C.size → Bool) := fun I i =>
    sideTrue I (C.leftVars i) (C.leftGates i) i (C.gateVal I)
  let scOf : Finset (Fin 8) → ℕ := fun I =>
    (if sig I g0 then 1 else 0) + (if sig I g1 then 2 else 0) + (if sig I g2 then 4 else 0)
  let slotOf : Finset (Fin 8) → ℕ := fun I => actSlots3 og lg1 rg1 lg2 rg2 (scOf I)
  have hchar := mis_char C M hcov heval
  have hslot_mem : ∀ I, slotOf I ∈ masks := by
    intro I
    have hsc_mem : scOf I ∈ [0, 1, 2, 3, 4, 5, 6, 7] := by
      cases h0 : sig I g0 <;> cases h1 : sig I g1 <;> cases h2 : sig I g2 <;> simp [scOf, h0, h1, h2]
    exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨scOf I, hsc_mem, rfl⟩)
  have hslot_spec : ∀ I ∈ M, ∀ v : Fin 8,
      v ∉ I ↔ (slotOr6 (slotOf I) t0 t1 t2 t3 t4 t5).testBit v.val = true := by
    intro I hIM v
    have hact := active_iff_actGates3 C hsz (sig I)
    have hsc0 : (scOf I).testBit 0 = sig I g0 := by cases h0 : sig I g0 <;> cases h1 : sig I g1 <;> cases h2 : sig I g2 <;> (simp only [scOf, h0, h1, h2]; decide)
    have hsc1 : (scOf I).testBit 1 = sig I g1 := by cases h0 : sig I g0 <;> cases h1 : sig I g1 <;> cases h2 : sig I g2 <;> (simp only [scOf, h0, h1, h2]; decide)
    have hsc2 : (scOf I).testBit 2 = sig I g2 := by cases h0 : sig I g0 <;> cases h1 : sig I g1 <;> cases h2 : sig I g2 <;> (simp only [scOf, h0, h1, h2]; decide)
    have hactSlot_tb : ∀ (a0 a1 a2 b0 b1 b2 : Bool),
        let sl := (if a0 then (if b0 then 2 else 1) else 0) |||
                  (if a1 then (if b1 then 8 else 4) else 0) |||
                  (if a2 then (if b2 then 32 else 16) else 0)
        (sl.testBit 0 = (a0 && !b0)) ∧ (sl.testBit 1 = (a0 && b0)) ∧
        (sl.testBit 2 = (a1 && !b1)) ∧ (sl.testBit 3 = (a1 && b1)) ∧
        (sl.testBit 4 = (a2 && !b2)) ∧ (sl.testBit 5 = (a2 && b2)) := by decide
    have htb := hactSlot_tb
      ((actGates3 og lg1 rg1 lg2 rg2 (scOf I)).testBit 0)
      ((actGates3 og lg1 rg1 lg2 rg2 (scOf I)).testBit 1)
      ((actGates3 og lg1 rg1 lg2 rg2 (scOf I)).testBit 2)
      (sig I g0) (sig I g1) (sig I g2)
    have hact0 : Active C (sig I) g0 ↔ (actGates3 og lg1 rg1 lg2 rg2 (scOf I)).testBit 0 = true := hact g0
    have hact1 : Active C (sig I) g1 ↔ (actGates3 og lg1 rg1 lg2 rg2 (scOf I)).testBit 1 = true := hact g1
    have hact2 : Active C (sig I) g2 ↔ (actGates3 og lg1 rg1 lg2 rg2 (scOf I)).testBit 2 = true := hact g2
    have hsl0 : (slotOf I).testBit 0 = true ↔ Active C (sig I) g0 ∧ sig I g0 = false := by
      rw [hact0]; simp only [slotOf, actSlots3, hsc0, hsc1, hsc2, htb.1, Bool.and_eq_true, Bool.not_eq_true']
    have hsl1 : (slotOf I).testBit 1 = true ↔ Active C (sig I) g0 ∧ sig I g0 = true := by
      rw [hact0]; simp only [slotOf, actSlots3, hsc0, hsc1, hsc2, htb.2.1, Bool.and_eq_true]
    have hsl2 : (slotOf I).testBit 2 = true ↔ Active C (sig I) g1 ∧ sig I g1 = false := by
      rw [hact1]; simp only [slotOf, actSlots3, hsc0, hsc1, hsc2, htb.2.2.1, Bool.and_eq_true, Bool.not_eq_true']
    have hsl3 : (slotOf I).testBit 3 = true ↔ Active C (sig I) g1 ∧ sig I g1 = true := by
      rw [hact1]; simp only [slotOf, actSlots3, hsc0, hsc1, hsc2, htb.2.2.2.1, Bool.and_eq_true]
    have hsl4 : (slotOf I).testBit 4 = true ↔ Active C (sig I) g2 ∧ sig I g2 = false := by
      rw [hact2]; simp only [slotOf, actSlots3, hsc0, hsc1, hsc2, htb.2.2.2.2.1, Bool.and_eq_true, Bool.not_eq_true']
    have hsl5 : (slotOf I).testBit 5 = true ↔ Active C (sig I) g2 ∧ sig I g2 = true := by
      rw [hact2]; simp only [slotOf, actSlots3, hsc0, hsc1, hsc2, htb.2.2.2.2.2, Bool.and_eq_true]
    have hch : v ∉ I ↔ ∃ i, Active C (sig I) i ∧ v ∈ (sideOf C (sig I) i).1 := hchar I hIM v
    rw [hch, slotOr6_testBit]
    simp only [Bool.or_eq_true, Bool.and_eq_true, hsl0, hsl1, hsl2, hsl3, hsl4, hsl5,
      t0, t1, t2, t3, t4, t5, finsetMask8_testBit]
    constructor
    · rintro ⟨i, hai, hvi⟩
      have hi : i = g0 ∨ i = g1 ∨ i = g2 := by
        have hilt : i.val < 3 := hsz ▸ i.isLt
        by_cases a : i.val = 0
        · exact Or.inl (Fin.ext a)
        · by_cases b : i.val = 1
          · exact Or.inr (Or.inl (Fin.ext b))
          · exact Or.inr (Or.inr (Fin.ext (show i.val = 2 by omega)))
      rcases hi with rfl | rfl | rfl
      · cases hs : sig I g0
        · simp only [sideOf, hs, Bool.false_eq_true, ↓reduceIte] at hvi
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨hai, rfl⟩, hvi⟩))))
        · simp only [sideOf, hs, ↓reduceIte] at hvi
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨hai, rfl⟩, hvi⟩))))
      · cases hs : sig I g1
        · simp only [sideOf, hs, Bool.false_eq_true, ↓reduceIte] at hvi
          exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨hai, rfl⟩, hvi⟩)))
        · simp only [sideOf, hs, ↓reduceIte] at hvi
          exact Or.inl (Or.inl (Or.inr ⟨⟨hai, rfl⟩, hvi⟩))
      · cases hs : sig I g2
        · simp only [sideOf, hs, Bool.false_eq_true, ↓reduceIte] at hvi
          exact Or.inl (Or.inr ⟨⟨hai, rfl⟩, hvi⟩)
        · simp only [sideOf, hs, ↓reduceIte] at hvi
          exact Or.inr ⟨⟨hai, rfl⟩, hvi⟩
    · rintro (((((⟨⟨hai, hs⟩, hvi⟩ | ⟨⟨hai, hs⟩, hvi⟩) | ⟨⟨hai, hs⟩, hvi⟩) | ⟨⟨hai, hs⟩, hvi⟩) | ⟨⟨hai, hs⟩, hvi⟩) | ⟨⟨hai, hs⟩, hvi⟩)
      · exact ⟨g0, hai, by simp only [sideOf, hs, Bool.false_eq_true, ↓reduceIte]; exact hvi⟩
      · exact ⟨g0, hai, by simp only [sideOf, hs, ↓reduceIte]; exact hvi⟩
      · exact ⟨g1, hai, by simp only [sideOf, hs, Bool.false_eq_true, ↓reduceIte]; exact hvi⟩
      · exact ⟨g1, hai, by simp only [sideOf, hs, ↓reduceIte]; exact hvi⟩
      · exact ⟨g2, hai, by simp only [sideOf, hs, Bool.false_eq_true, ↓reduceIte]; exact hvi⟩
      · exact ⟨g2, hai, by simp only [sideOf, hs, ↓reduceIte]; exact hvi⟩
  have hslot_inj : ∀ I ∈ M, ∀ J ∈ M, slotOf I = slotOf J → I = J := by
    intro I hIM J hJM hsq
    ext v
    have h1 := hslot_spec I hIM v
    have h2 := hslot_spec J hJM v
    rw [hsq] at h1
    exact not_iff_not.mp (h1.trans h2.symm)
  let vcs := Mlist.map (fun I => finsetMask8 (Finset.univ \ I))
  have hvcs_len : vcs.length = Mlist.length := List.length_map ..
  have hchoose : ∀ i : Fin vcs.length, ∃ j : Fin masks.length, masks[j.val] = slotOf (Mlist[i.val]'(by omega)) := by
    intro i
    have hm := hslot_mem (Mlist[i.val]'(by omega))
    obtain ⟨j, hjlt, hjeq⟩ := List.getElem_of_mem hm
    exact ⟨⟨j, hjlt⟩, hjeq⟩
  choose f hf using hchoose
  have hfinj : Function.Injective f := by
    intro a b hab
    have h1 : slotOf (Mlist[a.val]'(by omega)) = slotOf (Mlist[b.val]'(by omega)) := by
      rw [← hf a, ← hf b, hab]
    have h2 := hslot_inj _ (hMsub _ (List.getElem_mem _)) _ (hMsub _ (List.getElem_mem _)) h1
    have h3 := (List.Nodup.getElem_inj_iff hMnd).mp h2
    exact Fin.ext h3
  have hlen_le : Mlist.length ≤ masks.length := by
    have := Fintype.card_le_of_injective f hfinj
    simp only [Fintype.card_fin, hvcs_len] at this
    exact this
  have h255 : ∀ t, sub8 t 255 := by
    intro t k hk _
    have : ∀ k < 8, (255 : ℕ).testBit k = true := by decide
    exact this k hk
  have hdfs_true : dfsCover6 masks vcs 0 255 255 255 255 255 255 [] = true := by
    apply dfsCover6_sound masks t0 t1 t2 t3 t4 t5 vcs 0 255 255 255 255 255 255 []
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (h255 t0) (h255 t1) (h255 t2) (h255 t3) (h255 t4) (h255 t5)
      (by intro p hp; simp at hp) f hfinj (by intro i; simp)
    intro i
    let I := Mlist[i.val]'(by omega)
    have hIM : I ∈ M := hMsub I (List.getElem_mem _)
    have hvci : vcs[i.val] = finsetMask8 (Finset.univ \ I) := by simp [vcs, I]
    have hmi : masks[(f i).val] = slotOf I := hf i
    rw [hvci, hmi]
    have hsub_slot : ∀ (idx : ℕ) (t : ℕ),
        (∀ v : Fin 8, (slotOf I).testBit idx = true → t.testBit v.val = true → (slotOr6 (slotOf I) t0 t1 t2 t3 t4 t5).testBit v.val = true) →
        (slotOf I).testBit idx = true → sub8 t (finsetMask8 (Finset.univ \ I)) := by
      intro idx t himp hbit k hk htk
      let v : Fin 8 := ⟨k, hk⟩
      have hv1 := himp v hbit htk
      have hv2 : v ∉ I := (hslot_spec I hIM v).mpr hv1
      exact (finsetMask8_testBit (Finset.univ \ I) v).mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv2⟩)
    refine ⟨finsetMask8_lt _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk hvk
      let v : Fin 8 := ⟨k, hk⟩
      have hv2 := (Finset.mem_sdiff.mp ((finsetMask8_testBit (Finset.univ \ I) v).mp hvk)).2
      exact (hslot_spec I hIM v).mp hv2
    · exact hsub_slot 0 t0 (fun v hb ht => by rw [slotOr6_testBit]; simp [hb, ht])
    · exact hsub_slot 1 t1 (fun v hb ht => by rw [slotOr6_testBit]; simp [hb, ht])
    · exact hsub_slot 2 t2 (fun v hb ht => by rw [slotOr6_testBit]; simp [hb, ht])
    · exact hsub_slot 3 t3 (fun v hb ht => by rw [slotOr6_testBit]; simp [hb, ht])
    · exact hsub_slot 4 t4 (fun v hb ht => by rw [slotOr6_testBit]; simp [hb, ht])
    · exact hsub_slot 5 t5 (fun v hb ht => by rw [slotOr6_testBit]; simp [hb, ht])
  rcases hunsat ⟨og, hog_lt⟩ ⟨lg1, hlg1_lt⟩ ⟨rg1, hrg1_lt⟩ ⟨lg2, hlg2_lt⟩ ⟨rg2, hrg2_lt⟩ with hlt | hfalse
  · exact absurd hlt (Nat.not_lt.mpr hlen_le)
  · rw [hdfs_true] at hfalse
    exact Bool.false_ne_true hfalse.symm

end PEqualNP.Outside.L_meta_138705_aux

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_meta_138705 : (¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true)) := by
  intro h
  dsimp only at h
  obtain ⟨C, _, hsz, hC⟩ := h
  let adjB : Fin 8 → Fin 8 → Bool := fun a b => (([192, 104, 88, 150, 172, 210, 167, 121] : List ℕ).getD a.val 0).testBit b.val
  have hadj : ∀ a b : Fin 8, (fun a b => (a.val = 0 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)) a b ↔ adjB a b = true := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  let M : Finset (Finset (Fin 8)) := {{(0 : Fin 8), (1 : Fin 8), (2 : Fin 8)}, {(0 : Fin 8), (1 : Fin 8), (4 : Fin 8)}, {(0 : Fin 8), (2 : Fin 8), (5 : Fin 8)}, {(0 : Fin 8), (3 : Fin 8), (5 : Fin 8)}, {(3 : Fin 8), (6 : Fin 8)}, {(4 : Fin 8), (6 : Fin 8)}, {(1 : Fin 8), (2 : Fin 8), (7 : Fin 8)}}
  let Mlist : List (Finset (Fin 8)) := [{(0 : Fin 8), (1 : Fin 8), (2 : Fin 8)}, {(0 : Fin 8), (1 : Fin 8), (4 : Fin 8)}, {(0 : Fin 8), (2 : Fin 8), (5 : Fin 8)}, {(0 : Fin 8), (3 : Fin 8), (5 : Fin 8)}, {(3 : Fin 8), (6 : Fin 8)}, {(4 : Fin 8), (6 : Fin 8)}, {(1 : Fin 8), (2 : Fin 8), (7 : Fin 8)}]
  have hcov : ∀ v : Fin 8, ∃ I ∈ M, v ∈ I := by decide +kernel
  have hmisB : ∀ I ∈ M, (∀ a ∈ I, ∀ b ∈ I, adjB a b = false) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adjB u a = true) := by decide +kernel
  have heval : ∀ I ∈ M, C.eval I = false ∧ ∀ u, u ∉ I → C.eval (insert u I) = true := by
    intro I hI
    obtain ⟨h1, h2⟩ := hmisB I hI
    refine hC I ⟨fun a ha b hb h => ?_, fun u hu => ?_⟩
    · have := (hadj a b).mp h; rw [h1 a ha b hb] at this; exact Bool.false_ne_true this
    · obtain ⟨a, ha, hab⟩ := h2 u hu; exact ⟨a, ha, (hadj u a).mpr hab⟩
  by_cases hle2 : C.size ≤ 2
  · have hcard : 2 ^ 2 < M.card := by decide +kernel
    have hle := PEqualNP.Outside.L_meta_138705_aux.card_mis_le_two_pow_size C M hcov heval
    have hpow : 2 ^ C.size ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hle2
    omega
  · have hsz3 : C.size = 3 := by omega
    have hMsub : ∀ I ∈ Mlist, I ∈ M := by decide +kernel
    have hMnd : Mlist.Nodup := by decide +kernel
    have hvcs : Mlist.map (fun I => PEqualNP.Outside.L_meta_138705_aux.finsetMask8 (Finset.univ \ I)) = [248, 236, 218, 214, 183, 175, 121] := by decide +kernel
    have hcands : ∀ (og : Fin 8) (lg1 : Fin 2) (rg1 : Fin 2) (lg2 : Fin 4) (rg2 : Fin 4),
        let masks := PEqualNP.Outside.L_meta_138705_aux.masksOf3 og.val lg1.val rg1.val lg2.val rg2.val
        masks.length < Mlist.length ∨ masks ∈ ([[21, 22, 25, 26, 37, 38, 41, 42], [20, 25, 26, 37, 38, 41, 42], [21, 22, 25, 26, 36, 41, 42], [21, 22, 24, 37, 38, 41, 42], [21, 22, 25, 26, 37, 38, 40]] : List (List ℕ)) := by decide +kernel
    have hkill : ∀ masks ∈ ([[21, 22, 25, 26, 37, 38, 41, 42], [20, 25, 26, 37, 38, 41, 42], [21, 22, 25, 26, 36, 41, 42], [21, 22, 24, 37, 38, 41, 42], [21, 22, 25, 26, 37, 38, 40]] : List (List ℕ)),
        PEqualNP.Outside.L_meta_138705_aux.dfsCover6 masks [248, 236, 218, 214, 183, 175, 121] 0 255 255 255 255 255 255 [] = false := by decide +kernel
    refine PEqualNP.Outside.L_meta_138705_aux.refute_n3_of_dfs C hsz3 M Mlist hMsub hMnd hcov heval ?_
    intro og lg1 rg1 lg2 rg2
    rcases hcands og lg1 rg1 lg2 rg2 with hlt | hmem
    · exact Or.inl hlt
    · exact Or.inr (by rw [hvcs]; exact hkill _ hmem)
