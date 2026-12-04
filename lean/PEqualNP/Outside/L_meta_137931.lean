import PEqualNP.Defs

/- The false-side signature description is adapted from Caliko06's checked
   L_meta_138997 (open-goat/pequalnp-proofs PR #163586, Apache-2.0).
   This proof uses the equality case of that signature bound. -/
namespace PEqualNP.Outside.L_meta_137931.Local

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

def signature {n : ℕ} (C : AndCountCircuit n) (I : Finset (Fin n)) (i : Fin C.size) : Bool :=
  sideTrue I (C.leftVars i) (C.leftGates i) i (C.gateVal I)

lemma signature_description {n : ℕ} (C : AndCountCircuit n)
    (M : Finset (Finset (Fin n)))
    (hcov : ∀ v : Fin n, ∃ I ∈ M, v ∈ I)
    (heval : ∀ I ∈ M, C.eval I = false ∧ ∀ u, u ∉ I → C.eval (insert u I) = true) :
    ∀ I ∈ M, ∀ v : Fin n,
      v ∉ I ↔ ∃ i : Fin C.size, Active C (signature C I) i ∧ v ∈ (sideOf C (signature C I) i).1 := by
  have houtVars : ∀ v : Fin n, v ∉ C.outVars := by
    intro v hv
    obtain ⟨I, hIM, hvI⟩ := hcov v
    have hfalse := (heval I hIM).1
    simp only [AndCountCircuit.eval, decide_eq_false_iff_not, not_or] at hfalse
    exact hfalse.1 ⟨v, hv, hvI⟩
  let sig : Finset (Fin n) → (Fin C.size → Bool) := fun I i =>
    sideTrue I (C.leftVars i) (C.leftGates i) i (C.gateVal I)
  have hchar : ∀ I ∈ M, ∀ v : Fin n,
      v ∉ I ↔ ∃ i : Fin C.size, Active C (sig I) i ∧ v ∈ (sideOf C (sig I) i).1 := by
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
  exact hchar

private theorem active_agree {n : ℕ} (C : AndCountCircuit n) (f g : Fin C.size → Bool)
    (agree : ∀ i, Active C f i → f i = g i) (i : Fin C.size) :
    Active C f i ↔ Active C g i := by
  constructor
  · intro h
    induction h with
    | out hi => exact Active.out hi
    | @step p q hp hq hlt ih =>
      exact Active.step ih (by simpa only [sideOf, agree p hp] using hq) hlt
  · intro h
    induction h with
    | out hi => exact Active.out hi
    | @step p q hp hq hlt ih =>
      exact Active.step ih (by simpa only [sideOf, ← agree p ih] using hq) hlt

private theorem xor_cancel₁ {a b c : Bool} (h : Bool.xor a (Bool.xor b c) = a) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem xor_cancel₂ {a b c : Bool} (h : Bool.xor a (Bool.xor b c) = b) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem xor_cancel₃ {a b c : Bool} (h : Bool.xor a (Bool.xor b c) = c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- At the equality case of the signature bound, the signatures containing a
vertex are a Boolean subcube. In particular there cannot be exactly three. -/
theorem saturated_no_three {n N : ℕ} (adj : Fin n → Fin n → Prop)
    (M : Finset (Finset (Fin n))) (v : Fin n) (A B D : Finset (Fin n))
    (hmis : ∀ I ∈ M, (∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin n, u ∉ I → ∃ a ∈ I, adj u a))
    (hcov : ∀ w : Fin n, ∃ I ∈ M, w ∈ I)
    (hcard : M.card = 2 ^ N)
    (hmem : A ∈ M ∧ B ∈ M ∧ D ∈ M)
    (hdiff : A ≠ B ∧ A ≠ D ∧ B ≠ D)
    (hthree : ∀ I ∈ M, v ∈ I ↔ I = A ∨ I = B ∨ I = D) :
    ¬ ∃ C : AndCountCircuit n, C.WellFormed ∧ C.size ≤ N ∧ ∀ I : Finset (Fin n),
      ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin n, u ∉ I → ∃ a ∈ I, adj u a)) →
      C.eval I = false ∧ ∀ u : Fin n, u ∉ I → C.eval (insert u I) = true := by
  classical
  rintro ⟨C, _, hsize, hC⟩
  let sig := signature C
  have descr : ∀ I ∈ M, ∀ w : Fin n,
      w ∉ I ↔ ∃ i : Fin C.size, Active C (sig I) i ∧ w ∈ (sideOf C (sig I) i).1 :=
    signature_description C M hcov (fun I hI => hC I (hmis I hI))
  have inj : Set.InjOn sig (M : Set (Finset (Fin n))) := by
    intro I hI J hJ e
    ext w
    apply not_iff_not.mp
    rw [descr I hI w, descr J hJ w, e]
  have full : M.image sig = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injOn inj, hcard, Finset.card_univ]
    simpa [Fintype.card_bool, Fintype.card_fin] using (Nat.pow_le_pow_right (by omega : 0 < (2 : ℕ)) hsize)
  have onto (f : Fin C.size → Bool) : ∃ I ∈ M, sig I = f := by
    apply Finset.mem_image.mp
    rw [full]
    exact Finset.mem_univ _
  have all_active (f : Fin C.size → Bool) (i : Fin C.size) : Active C f i := by
    by_contra hi
    let g (j : Fin C.size) := if j = i then !(f j) else f j
    have agree (j) (hj : Active C f j) : f j = g j := by
      by_cases e : j = i
      · exact (hi (e ▸ hj)).elim
      · simp [g, e]
    obtain ⟨I, hI, eI⟩ := onto f
    obtain ⟨J, hJ, eJ⟩ := onto g
    have eq : I = J := by
      ext w
      apply not_iff_not.mp
      rw [descr I hI w, descr J hJ w, eI, eJ]
      constructor
      · rintro ⟨j, hj, hw⟩
        exact ⟨j, (active_agree C f g agree j).mp hj, by simpa only [sideOf, agree j hj] using hw⟩
      · rintro ⟨j, hj, hw⟩
        have hfj := (active_agree C f g agree j).mpr hj
        exact ⟨j, hfj, by simpa only [sideOf, ← agree j hfj] using hw⟩
    have fg : f = g := eI.symm.trans ((congrArg sig eq).trans eJ)
    have bad : f i = !(f i) := by simpa [g] using congrFun fg i
    cases e : f i <;> simp [e] at bad
  have member_iff (I : Finset (Fin n)) (hI : I ∈ M) :
      v ∈ I ↔ ∀ i : Fin C.size, v ∉ (sideOf C (sig I) i).1 := by
    constructor
    · intro hv i hvside
      exact (descr I hI v).mpr ⟨i, all_active _ i, hvside⟩ hv
    · intro h
      by_contra hv
      obtain ⟨i, _, hs⟩ := (descr I hI v).mp hv
      exact h i hs
  obtain ⟨hA,hB,hD⟩ := hmem
  have a := (member_iff A hA).mp ((hthree A hA).mpr (Or.inl rfl))
  have b := (member_iff B hB).mp ((hthree B hB).mpr (Or.inr (Or.inl rfl)))
  have d := (member_iff D hD).mp ((hthree D hD).mpr (Or.inr (Or.inr rfl)))
  let p : Fin C.size → Bool := fun i => Bool.xor (sig A i) (Bool.xor (sig B i) (sig D i))
  obtain ⟨J, hJ, eJ⟩ := onto p
  have vJ : v ∈ J := by
    apply (member_iff J hJ).mpr
    rw [eJ]
    intro i
    have choice : p i = sig A i ∨ p i = sig B i ∨ p i = sig D i := by
      cases ha : sig A i <;> cases hb : sig B i <;> cases hd : sig D i <;> simp [p, ha, hb, hd]
    rcases choice with e | e | e
    · simpa only [sideOf, e] using a i
    · simpa only [sideOf, e] using b i
    · simpa only [sideOf, e] using d i
  rcases (hthree J hJ).mp vJ with e | e | e
  · have eq : p = sig A := eJ.symm.trans (congrArg sig e)
    exact hdiff.2.2 (inj hB hD (funext fun i => xor_cancel₁ (congrFun eq i)))
  · have eq : p = sig B := eJ.symm.trans (congrArg sig e)
    exact hdiff.2.1 (inj hA hD (funext fun i => xor_cancel₂ (congrFun eq i)))
  · have eq : p = sig D := eJ.symm.trans (congrArg sig e)
    exact hdiff.1 (inj hA hB (funext fun i => xor_cancel₃ (congrFun eq i)))

end PEqualNP.Outside.L_meta_137931.Local

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_meta_137931 :
  ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  exact PEqualNP.Outside.L_meta_137931.Local.saturated_no_three (n := 8) (N := 3) (fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6))
    ({{0, 2, 3}, {1, 2, 3}, {0, 2, 4}, {1, 3, 5}, {4, 5}, {0, 6}, {1, 6}, {7}} : Finset (Finset (Fin 8))) 0 ({0, 2, 3}) ({0, 2, 4}) ({0, 6})
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
