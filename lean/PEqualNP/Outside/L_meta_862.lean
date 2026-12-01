import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_862

open PEqualNP.AndCount

private def hood : Fin 7 → ℕ := ![32, 32, 64, 64, 96, 83, 60]

private def adjB (u v : Fin 7) : Bool := (hood u).testBit v.val

private lemma adj_iff (G : SimpleGraph (Fin 7)) (hG : G.edgeSet = {s(0, 5), s(1, 5), s(2, 6), s(3, 6), s(4, 5), s(4, 6), s(5, 6)})
    (u v : Fin 7) : G.Adj u v ↔ adjB u v = true := by
  rw [← SimpleGraph.mem_edgeSet, hG]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
  revert u v
  decide +kernel

private def mcs : List ℕ := [96, 83, 60]

private def misOfMask (m : ℕ) : Finset (Fin 7) :=
  Finset.univ.filter (fun v => !m.testBit v.val)

private lemma mcs_valid : ∀ m ∈ mcs,
    (∀ v ∈ misOfMask m, ∀ w ∈ misOfMask m, adjB v w = false) ∧
    (∀ u : Fin 7, u ∉ misOfMask m → ∃ v ∈ misOfMask m, adjB u v = true) := by
  decide +kernel

private lemma cover_all_verts : ∀ v : Fin 7, ∃ m ∈ mcs, v ∈ misOfMask m := by
  decide +kernel

private lemma outVars_empty (G : SimpleGraph (Fin 7)) (hG : G.edgeSet = {s(0, 5), s(1, 5), s(2, 6), s(3, 6), s(4, 5), s(4, 6), s(5, 6)})
    (C : AndCountCircuit 7)
    (hC : ∀ I : Finset (Fin 7), (∀ v ∈ I, ∀ w ∈ I, ¬ G.Adj v w) →
      (∀ u, u ∉ I → ∃ v ∈ I, G.Adj u v) →
      C.eval I = false ∧ ∀ u, u ∉ I → C.eval (insert u I) = true) :
    C.outVars = ∅ := by
  ext v
  simp only [Finset.notMem_empty, iff_false]
  intro hv
  obtain ⟨m, hm, hvm⟩ := cover_all_verts v
  obtain ⟨hind, hmax⟩ := mcs_valid m hm
  have hI := (hC (misOfMask m)
    (fun a ha b hb hadj => by
      rw [adj_iff G hG] at hadj
      have := hind a ha b hb
      simp_all)
    (fun u hu => by
      obtain ⟨w, hw, hbw⟩ := hmax u hu
      exact ⟨w, hw, (adj_iff G hG u w).mpr hbw⟩)).1
  have ht : C.eval (misOfMask m) = true := decide_eq_true (Or.inl ⟨v, hv, hvm⟩)
  rw [hI] at ht
  cases ht

private lemma rowCover (E : AndCountCircuit 7)
    (I : Finset (Fin 7)) (hout : E.outVars = ∅) (hfl : E.eval I = false) :
    ∃ f : Fin E.size → Option Bool,
      (∀ v ∈ I, ∀ g : Fin E.size,
        (f g = some false → v ∉ E.leftVars g) ∧
        (f g = some true → v ∉ E.rightVars g)) ∧
      ∀ w ∉ I, E.eval (insert w I) = true →
        ∃ g : Fin E.size,
          (f g = some false ∧ w ∈ E.leftVars g) ∨
          (f g = some true ∧ w ∈ E.rightVars g) := by
  classical
  have sideTrue_def : ∀ {k : ℕ} (U B : Finset (Fin 7)) (F : Finset (Fin k)) (i : Fin k) (val : Fin k → Bool),
      AndCountCircuit.sideTrue U B F i val =
        decide ((∃ x ∈ B, x ∈ U) ∨ ∃ j ∈ F, j < i ∧ val j = true) := fun _ _ _ _ _ => rfl
  have eval_def : ∀ (E : AndCountCircuit 7) (U : Finset (Fin 7)),
      E.eval U = decide ((∃ v ∈ E.outVars, v ∈ U) ∨ ∃ j ∈ E.outGates, E.gateVal U j = true) := fun _ _ => rfl
  have sideTrue_congr : ∀ {k : ℕ} (U B : Finset (Fin 7)) (F : Finset (Fin k)) (i : Fin k)
      (val val' : Fin k → Bool), (∀ j : Fin k, j < i → val j = val' j) →
      AndCountCircuit.sideTrue U B F i val =
        AndCountCircuit.sideTrue U B F i val' := by
    intro k U B F i val val' h
    rw [sideTrue_def, sideTrue_def, decide_eq_decide]
    constructor
    · rintro (h1 | ⟨j, hj, hlt, hv⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨j, hj, hlt, by rw [← h j hlt]; exact hv⟩
    · rintro (h1 | ⟨j, hj, hlt, hv⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨j, hj, hlt, by rw [h j hlt]; exact hv⟩
  have fuel_indep : ∀ (E : AndCountCircuit 7) (U : Finset (Fin 7))
      (d d' : ℕ) (i : Fin E.size), i.val < d → i.val < d' →
      E.gateValFuel U d i = E.gateValFuel U d' i := by
    intro E U d
    induction d with
    | zero => intro d' i h; exact absurd h (Nat.not_lt_zero _)
    | succ e ih =>
      intro d' i h h'
      cases d' with
      | zero => exact absurd h' (Nat.not_lt_zero _)
      | succ e' =>
        have key : ∀ j : Fin E.size, j < i → E.gateValFuel U e j = E.gateValFuel U e' j := by
          intro j hj; exact ih e' j (by omega) (by omega)
        show (AndCountCircuit.sideTrue U (E.leftVars i) (E.leftGates i) i (E.gateValFuel U e) &&
              AndCountCircuit.sideTrue U (E.rightVars i) (E.rightGates i) i (E.gateValFuel U e)) =
             (AndCountCircuit.sideTrue U (E.leftVars i) (E.leftGates i) i (E.gateValFuel U e') &&
              AndCountCircuit.sideTrue U (E.rightVars i) (E.rightGates i) i (E.gateValFuel U e'))
        rw [sideTrue_congr U (E.leftVars i) (E.leftGates i) i _ _ key,
            sideTrue_congr U (E.rightVars i) (E.rightGates i) i _ _ key]
  have gateVal_eq : ∀ (E : AndCountCircuit 7) (U : Finset (Fin 7)) (i : Fin E.size),
      E.gateVal U i =
        (AndCountCircuit.sideTrue U (E.leftVars i) (E.leftGates i) i (E.gateVal U) &&
         AndCountCircuit.sideTrue U (E.rightVars i) (E.rightGates i) i (E.gateVal U)) := by
    intro E U i
    have hi : i.val < E.size := i.2
    obtain ⟨e, he⟩ : ∃ e, E.size = e + 1 := ⟨E.size - 1, by omega⟩
    have key : ∀ j : Fin E.size, j < i → E.gateValFuel U e j = E.gateVal U j := by
      intro j hj; exact fuel_indep E U e E.size j (by omega) j.2
    have h1 : E.gateVal U i = E.gateValFuel U (e + 1) i :=
      fuel_indep E U E.size (e + 1) i i.2 (by omega)
    rw [h1]
    show (AndCountCircuit.sideTrue U (E.leftVars i) (E.leftGates i) i (E.gateValFuel U e) &&
          AndCountCircuit.sideTrue U (E.rightVars i) (E.rightGates i) i (E.gateValFuel U e)) = _
    rw [sideTrue_congr U (E.leftVars i) (E.leftGates i) i _ _ key,
        sideTrue_congr U (E.rightVars i) (E.rightGates i) i _ _ key]
  let sideL (i : Fin E.size) : Bool :=
    AndCountCircuit.sideTrue I (E.leftVars i) (E.leftGates i) i (E.gateVal I)
  let sideR (i : Fin E.size) : Bool :=
    AndCountCircuit.sideTrue I (E.rightVars i) (E.rightGates i) i (E.gateVal I)
  let f : Fin E.size → Option Bool := fun i =>
    if sideL i = false then some false
    else if sideR i = false then some true
    else none
  refine ⟨f, ?_, ?_⟩
  · intro v hv g
    constructor
    · intro hf hvl
      have hsL : sideL g = true := decide_eq_true (Or.inl ⟨v, hvl, hv⟩)
      simp only [f, hsL, Bool.true_eq_false, ↓reduceIte] at hf
      split_ifs at hf; cases hf
    · intro hf hvr
      have hsR : sideR g = true := decide_eq_true (Or.inl ⟨v, hvr, hv⟩)
      simp only [f, hsR, Bool.true_eq_false, ↓reduceIte] at hf
      split_ifs at hf; cases hf
  · intro w hwI hev
    let S : Finset (Fin E.size) :=
      Finset.univ.filter (fun i => E.gateVal I i = false ∧ E.gateVal (insert w I) i = true)
    have hSne : S.Nonempty := by
      rw [eval_def, decide_eq_true_eq] at hev
      rcases hev with ⟨u, huO, _⟩ | ⟨i, hiO, hit⟩
      · rw [hout] at huO; exact (Finset.notMem_empty _ huO).elim
      · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hit⟩⟩
        rw [Bool.eq_false_iff]
        intro hti
        have het : E.eval I = true := decide_eq_true (Or.inr ⟨i, hiO, hti⟩)
        rw [hfl] at het; cases het
    let g := S.min' hSne
    have hgS : g ∈ S := S.min'_mem hSne
    have hgF : E.gateVal I g = false := (Finset.mem_filter.mp hgS).2.1
    have hgT : E.gateVal (insert w I) g = true := (Finset.mem_filter.mp hgS).2.2
    have hmin : ∀ j : Fin E.size, j < g → E.gateVal (insert w I) j = true → E.gateVal I j = true := by
      intro j hj hjt
      by_contra hnf
      have hjf : E.gateVal I j = false := Bool.eq_false_iff.mpr hnf
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjf, hjt⟩
      exact (not_le_of_gt hj) (S.min'_le j hjS)
    rw [gateVal_eq E (insert w I) g, Bool.and_eq_true] at hgT
    rw [gateVal_eq E I g] at hgF
    change (sideL g && sideR g) = false at hgF
    by_cases hL : sideL g = false
    · refine ⟨g, Or.inl ⟨by simp only [f, hL, ↓reduceIte], ?_⟩⟩
      have hLT := hgT.1
      rw [sideTrue_def, decide_eq_true_eq] at hLT
      rcases hLT with ⟨v, hv, hvI⟩ | ⟨j, hj, hji, hjt⟩
      · rcases Finset.mem_insert.mp hvI with rfl | hvi
        · exact hv
        · have ht : sideL g = true := decide_eq_true (Or.inl ⟨v, hv, hvi⟩)
          rw [hL] at ht; cases ht
      · have ht : sideL g = true := decide_eq_true (Or.inr ⟨j, hj, hji, hmin j hji hjt⟩)
        rw [hL] at ht; cases ht
    · have hLt : sideL g = true := by
        cases h' : sideL g
        · exact (hL h').elim
        · rfl
      have hR : sideR g = false := by rw [hLt, Bool.true_and] at hgF; exact hgF
      refine ⟨g, Or.inr ⟨by simp only [f, hLt, hR, Bool.true_eq_false, ↓reduceIte], ?_⟩⟩
      have hRT := hgT.2
      rw [sideTrue_def, decide_eq_true_eq] at hRT
      rcases hRT with ⟨v, hv, hvI⟩ | ⟨j, hj, hji, hjt⟩
      · rcases Finset.mem_insert.mp hvI with rfl | hvi
        · exact hv
        · have ht : sideR g = true := decide_eq_true (Or.inl ⟨v, hv, hvi⟩)
          rw [hR] at ht; cases ht
      · have ht : sideR g = true := decide_eq_true (Or.inr ⟨j, hj, hji, hmin j hji hjt⟩)
        rw [hR] at ht; cases ht

private lemma mcs_cover (G : SimpleGraph (Fin 7)) (hG : G.edgeSet = {s(0, 5), s(1, 5), s(2, 6), s(3, 6), s(4, 5), s(4, 6), s(5, 6)})
    (C : AndCountCircuit 7)
    (hC : ∀ I : Finset (Fin 7), (∀ v ∈ I, ∀ w ∈ I, ¬ G.Adj v w) →
      (∀ u, u ∉ I → ∃ v ∈ I, G.Adj u v) →
      C.eval I = false ∧ ∀ u, u ∉ I → C.eval (insert u I) = true)
    (m : ℕ) (hm : m ∈ mcs) :
    ∃ f : Fin C.size → Option Bool,
      (∀ v : Fin 7, m.testBit v.val = false → ∀ g : Fin C.size,
        (f g = some false → v ∉ C.leftVars g) ∧
        (f g = some true → v ∉ C.rightVars g)) ∧
      ∀ w : Fin 7, m.testBit w.val = true →
        ∃ g : Fin C.size,
          (f g = some false ∧ w ∈ C.leftVars g) ∨
          (f g = some true ∧ w ∈ C.rightVars g) := by
  have hout := outVars_empty G hG C hC
  obtain ⟨hind, hmax⟩ := mcs_valid m hm
  have hI := hC (misOfMask m)
    (fun a ha b hb hadj => by
      rw [adj_iff G hG] at hadj
      have := hind a ha b hb
      simp_all)
    (fun u hu => by
      obtain ⟨w, hw, hbw⟩ := hmax u hu
      exact ⟨w, hw, (adj_iff G hG u w).mpr hbw⟩)
  obtain ⟨f, hf1, hf2⟩ := rowCover C (misOfMask m) hout hI.1
  refine ⟨f, ?_, ?_⟩
  · intro v hv
    exact hf1 v (by simp [misOfMask, hv])
  · intro w hw
    have hwI : w ∉ misOfMask m := by simp [misOfMask, hw]
    exact hf2 w hwI (hI.2 w hwI)

private lemma main_proof : ∀ G : SimpleGraph (Fin 7), G.edgeSet = {s(0, 5), s(1, 5), s(2, 6), s(3, 6), s(4, 5), s(4, 6), s(5, 6)} → ∀ C : PEqualNP.AndCount.AndCountCircuit 7, C.WellFormed → (∀ I : Finset (Fin 7), (∀ v ∈ I, ∀ w ∈ I, ¬ G.Adj v w) → (∀ u, u ∉ I → ∃ v ∈ I, G.Adj u v) → C.eval I = false ∧ ∀ u, u ∉ I → C.eval (insert u I) = true) → 2 ≤ C.size := by
  intro G hG C _ hC
  by_contra hlt
  have hle : C.size = 0 ∨ C.size = 1 := by omega
  rcases hle with hsz | hsz
  · obtain ⟨f, _, hf2⟩ := mcs_cover G hG C hC 96 (by decide)
    obtain ⟨g, _⟩ := hf2 ⟨5, by decide⟩ (by decide)
    have := g.isLt; omega
  · have hside : ∀ m ∈ mcs, m ≠ 0 →
        (∀ v : Fin 7, m.testBit v.val = true ↔ v ∈ C.leftVars ⟨0, by omega⟩) ∨
        (∀ v : Fin 7, m.testBit v.val = true ↔ v ∈ C.rightVars ⟨0, by omega⟩) := by
      intro m hm hne
      obtain ⟨f, hf1, hf2⟩ := mcs_cover G hG C hC m hm
      have hex : ∃ w : Fin 7, m.testBit w.val = true := by
        have : ∀ x ∈ mcs, x ≠ 0 → ∃ w : Fin 7, x.testBit w.val = true := by decide +kernel
        exact this m hm hne
      cases hf0 : f ⟨0, by omega⟩ with
      | none =>
        obtain ⟨w, hw⟩ := hex
        obtain ⟨g, hg⟩ := hf2 w hw
        have hg0 : g = ⟨0, by omega⟩ := Fin.ext (by have := g.isLt; omega)
        subst hg0
        rcases hg with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [hf0] at h <;> cases h
      | some b =>
        cases b
        · left
          intro v
          constructor
          · intro hv
            obtain ⟨g, hg⟩ := hf2 v hv
            have hg0 : g = ⟨0, by omega⟩ := Fin.ext (by have := g.isLt; omega)
            subst hg0
            rcases hg with ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · rw [hf0] at h; cases h
          · intro hv
            by_contra hnf
            have hvf : m.testBit v.val = false := Bool.eq_false_iff.mpr hnf
            exact (hf1 v hvf ⟨0, by omega⟩).1 hf0 hv
        · right
          intro v
          constructor
          · intro hv
            obtain ⟨g, hg⟩ := hf2 v hv
            have hg0 : g = ⟨0, by omega⟩ := Fin.ext (by have := g.isLt; omega)
            subst hg0
            rcases hg with ⟨h, _⟩ | ⟨_, h⟩
            · rw [hf0] at h; cases h
            · exact h
          · intro hv
            by_contra hnf
            have hvf : m.testBit v.val = false := Bool.eq_false_iff.mpr hnf
            exact (hf1 v hvf ⟨0, by omega⟩).2 hf0 hv
    have h0 := hside 96 (by decide) (by decide)
    have h1 := hside 83 (by decide) (by decide)
    have h2 := hside 60 (by decide) (by decide)
    have eq_of_iff : ∀ a b : ℕ, a < 2 ^ 7 → b < 2 ^ 7 →
        (∀ v : Fin 7, a.testBit v.val = true ↔ b.testBit v.val = true) → a = b := by
      intro a b ha hb hiff
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases hk : k < 7
      · exact Bool.eq_iff_iff.mpr (hiff ⟨k, hk⟩)
      · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega))),
            Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (eq_of_iff 96 83 (by decide) (by decide) (fun v => (h0 v).trans (h1 v).symm)) (by decide)
    · exact absurd (eq_of_iff 96 83 (by decide) (by decide) (fun v => (h0 v).trans (h1 v).symm)) (by decide)
    · exact absurd (eq_of_iff 96 60 (by decide) (by decide) (fun v => (h0 v).trans (h2 v).symm)) (by decide)
    · exact absurd (eq_of_iff 83 60 (by decide) (by decide) (fun v => (h1 v).trans (h2 v).symm)) (by decide)
    · exact absurd (eq_of_iff 83 60 (by decide) (by decide) (fun v => (h1 v).trans (h2 v).symm)) (by decide)
    · exact absurd (eq_of_iff 96 60 (by decide) (by decide) (fun v => (h0 v).trans (h2 v).symm)) (by decide)
    · exact absurd (eq_of_iff 96 83 (by decide) (by decide) (fun v => (h0 v).trans (h1 v).symm)) (by decide)
    · exact absurd (eq_of_iff 96 83 (by decide) (by decide) (fun v => (h0 v).trans (h1 v).symm)) (by decide)

end PEqualNP.Outside.L_meta_862

theorem PEqualNP.Outside.L_meta_862 : ∀ G : SimpleGraph (Fin 7), G.edgeSet = {s(0, 5), s(1, 5), s(2, 6), s(3, 6), s(4, 5), s(4, 6), s(5, 6)} → ∀ C : PEqualNP.AndCount.AndCountCircuit 7, C.WellFormed → (∀ I : Finset (Fin 7), (∀ v ∈ I, ∀ w ∈ I, ¬ G.Adj v w) → (∀ u, u ∉ I → ∃ v ∈ I, G.Adj u v) → C.eval I = false ∧ ∀ u, u ∉ I → C.eval (insert u I) = true) → 2 ≤ C.size :=
  PEqualNP.Outside.L_meta_862.main_proof
