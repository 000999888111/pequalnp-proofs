import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_137819_aux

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

lemma card_mis_le_two_pow_size {n : ℕ} (C : AndCountCircuit n)
    (M : Finset (Finset (Fin n)))
    (hcov : ∀ v : Fin n, ∃ I ∈ M, v ∈ I)
    (heval : ∀ I ∈ M, C.eval I = false ∧ ∀ u, u ∉ I → C.eval (insert u I) = true) :
    M.card ≤ 2 ^ C.size := by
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
  have hinj : Set.InjOn sig (M : Set (Finset (Fin n))) := by
    intro I hIM J hJM hsig
    ext v
    have hI := hchar I hIM v
    have hJ := hchar J hJM v
    rw [hsig] at hI
    exact not_iff_not.mp (hI.trans hJ.symm)
  calc M.card
      ≤ (Finset.univ : Finset (Fin C.size → Bool)).card :=
        Finset.card_le_card_of_injOn sig (fun _ _ => Finset.mem_univ _) hinj
    _ = Fintype.card (Fin C.size → Bool) := Finset.card_univ
    _ = 2 ^ C.size := by simp [Fintype.card_bool, Fintype.card_fin]

theorem size_ge_of_mis_finset {n k : ℕ}
    (E : Finset (Sym2 (Fin n)))
    (G : SimpleGraph (Fin n))
    (hG : ∀ v w : Fin n, G.Adj v w ↔ s(v, w) ∈ E)
    (C : AndCountCircuit n)
    (hC : ∀ I : Finset (Fin n),
      (∀ v ∈ I, ∀ w ∈ I, ¬ G.Adj v w) →
      (∀ u, u ∉ I → ∃ v ∈ I, G.Adj u v) →
      C.eval I = false ∧ ∀ u, u ∉ I → C.eval (insert u I) = true)
    (M : Finset (Finset (Fin n)))
    (hmis : ∀ I ∈ M, (∀ v ∈ I, ∀ w ∈ I, s(v, w) ∉ E) ∧ (∀ u : Fin n, u ∉ I → ∃ v ∈ I, s(u, v) ∈ E))
    (hcov : ∀ v : Fin n, ∃ I ∈ M, v ∈ I)
    (hcard : 2 ^ (k - 1) < M.card) :
    k ≤ C.size := by
  have heval : ∀ I ∈ M, C.eval I = false ∧ ∀ u, u ∉ I → C.eval (insert u I) = true := by
    intro I hIM
    obtain ⟨hind, hmax⟩ := hmis I hIM
    exact hC I
      (fun v hv w hw hadj => hind v hv w hw ((hG v w).mp hadj))
      (fun u hu => let ⟨v, hv, he⟩ := hmax u hu; ⟨v, hv, (hG u v).mpr he⟩)
  have hle := card_mis_le_two_pow_size C M hcov heval
  by_contra hlt
  have hle' : C.size ≤ k - 1 := by omega
  have hpow : 2 ^ C.size ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) hle'
  omega

end PEqualNP.Outside.L_meta_137819_aux

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_137819 :
    ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  intro h
  dsimp only at h
  obtain ⟨C, _, hsz, hC⟩ := h
  let adjB : Fin 8 → Fin 8 → Bool := fun a b => (([10, 41, 208, 195, 228, 210, 188, 124] : List ℕ).getD a.val 0).testBit b.val
  have hadj : ∀ a b : Fin 8, (fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)) a b ↔ adjB a b = true := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  let M : Finset (Finset (Fin 8)) := {{(1 : Fin 8), (2 : Fin 8)}, {(0 : Fin 8), (4 : Fin 8)}, {(1 : Fin 8), (4 : Fin 8)}, {(3 : Fin 8), (4 : Fin 8)}, {(0 : Fin 8), (2 : Fin 8), (5 : Fin 8)}, {(2 : Fin 8), (3 : Fin 8), (5 : Fin 8)}, {(0 : Fin 8), (6 : Fin 8)}, {(1 : Fin 8), (6 : Fin 8)}, {(0 : Fin 8), (7 : Fin 8)}, {(1 : Fin 8), (7 : Fin 8)}}
  have hcov : ∀ v : Fin 8, ∃ I ∈ M, v ∈ I := by decide +kernel
  have hmisB : ∀ I ∈ M, (∀ a ∈ I, ∀ b ∈ I, adjB a b = false) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adjB u a = true) := by decide +kernel
  have hcard : 2 ^ 3 < M.card := by decide +kernel
  have heval : ∀ I ∈ M, C.eval I = false ∧ ∀ u, u ∉ I → C.eval (insert u I) = true := by
    intro I hI
    obtain ⟨h1, h2⟩ := hmisB I hI
    refine hC I ⟨fun a ha b hb h => ?_, fun u hu => ?_⟩
    · have := (hadj a b).mp h; rw [h1 a ha b hb] at this; exact Bool.false_ne_true this
    · obtain ⟨a, ha, hab⟩ := h2 u hu; exact ⟨a, ha, (hadj u a).mpr hab⟩
  have hle := PEqualNP.Outside.L_meta_137819_aux.card_mis_le_two_pow_size C M hcov heval
  have hpow : 2 ^ C.size ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) hsz
  omega
