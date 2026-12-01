import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_879

open PEqualNP.AndCount

private def hood : Fin 7 → ℕ := ![16, 48, 80, 96, 7, 74, 44]

private def adjB (u v : Fin 7) : Bool := (hood u).testBit v.val

private lemma adj_iff (G : SimpleGraph (Fin 7)) (hG : G.edgeSet = {s(0, 4), s(1, 4), s(1, 5), s(2, 4), s(2, 6), s(3, 5), s(3, 6), s(5, 6)})
    (u v : Fin 7) : G.Adj u v ↔ adjB u v = true := by
  rw [← SimpleGraph.mem_edgeSet, hG]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
  revert u v
  decide +kernel

private def mcs : List ℕ := [112, 103, 90, 79, 60, 47]

private def misOfMask (m : ℕ) : Finset (Fin 7) :=
  Finset.univ.filter (fun v => !m.testBit v.val)

private lemma mcs_valid : ∀ m ∈ mcs,
    (∀ v ∈ misOfMask m, ∀ w ∈ misOfMask m, adjB v w = false) ∧
    (∀ u : Fin 7, u ∉ misOfMask m → ∃ v ∈ misOfMask m, adjB u v = true) := by
  decide +kernel

private lemma cover_all_verts : ∀ v : Fin 7, ∃ m ∈ mcs, v ∈ misOfMask m := by
  decide +kernel

private lemma outVars_empty (G : SimpleGraph (Fin 7)) (hG : G.edgeSet = {s(0, 4), s(1, 4), s(1, 5), s(2, 4), s(2, 6), s(3, 5), s(3, 6), s(5, 6)})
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

private lemma mcs_cover (G : SimpleGraph (Fin 7)) (hG : G.edgeSet = {s(0, 4), s(1, 4), s(1, 5), s(2, 4), s(2, 6), s(3, 5), s(3, 6), s(5, 6)})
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

private def maskOf (S : Finset (Fin 7)) : ℕ :=
  (List.finRange 7).foldr (fun v acc => if v ∈ S then acc ||| (1 <<< v.val) else acc) 0

private lemma testBit_foldr (S : Finset (Fin 7)) (l : List (Fin 7)) (k : ℕ) :
    (l.foldr (fun v acc => if v ∈ S then acc ||| (1 <<< v.val) else acc) 0).testBit k =
      decide (∃ v ∈ l, v ∈ S ∧ v.val = k) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons]
    split_ifs with ha
    · rw [Nat.testBit_or, ih, Nat.testBit_shiftLeft]
      by_cases hk : a.val ≤ k
      · have h1 : (1 : ℕ).testBit (k - a.val) = decide (k = a.val) := by
          by_cases hka : k = a.val
          · subst hka; simp
          · simp only [hka, decide_false]
            cases hd : k - a.val with
            | zero => omega
            | succ d => simp [Nat.testBit_succ]
        simp only [hk, decide_true, Bool.true_and, h1]
        by_cases hka : k = a.val
        · subst hka; simp [ha]
        · simp only [hka, decide_false, Bool.or_false, decide_eq_decide]
          constructor
          · rintro ⟨v, hv, hvs, hvk⟩; exact ⟨v, List.mem_cons_of_mem _ hv, hvs, hvk⟩
          · rintro ⟨v, hv, hvs, hvk⟩
            rcases List.mem_cons.mp hv with rfl | hv'
            · exact (hka hvk.symm).elim
            · exact ⟨v, hv', hvs, hvk⟩
      · simp only [hk, decide_false, Bool.false_and, Bool.or_false, decide_eq_decide]
        constructor
        · rintro ⟨v, hv, hvs, hvk⟩; exact ⟨v, List.mem_cons_of_mem _ hv, hvs, hvk⟩
        · rintro ⟨v, hv, hvs, hvk⟩
          rcases List.mem_cons.mp hv with rfl | hv'
          · omega
          · exact ⟨v, hv', hvs, hvk⟩
    · rw [ih, decide_eq_decide]
      constructor
      · rintro ⟨v, hv, hvs, hvk⟩; exact ⟨v, List.mem_cons_of_mem _ hv, hvs, hvk⟩
      · rintro ⟨v, hv, hvs, hvk⟩
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact (ha hvs).elim
        · exact ⟨v, hv', hvs, hvk⟩

private lemma testBit_maskOf (S : Finset (Fin 7)) (v : Fin 7) :
    (maskOf S).testBit v.val = decide (v ∈ S) := by
  unfold maskOf
  rw [testBit_foldr, decide_eq_decide]
  constructor
  · rintro ⟨u, _, huS, huv⟩; exact (Fin.ext huv) ▸ huS
  · intro hv; exact ⟨v, List.mem_finRange v, hv, rfl⟩

private lemma maskOf_lt (S : Finset (Fin 7)) : maskOf S < 128 := by
  unfold maskOf
  have aux : ∀ l : List (Fin 7),
      l.foldr (fun v acc => if v ∈ S then acc ||| (1 <<< v.val) else acc) 0 < 2 ^ 7 := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.foldr_cons]
      split_ifs
      · apply Nat.or_lt_two_pow ih
        rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.pow_lt_pow_right (by norm_num) a.isLt
      · exact ih
  exact aux (List.finRange 7)

private def sub (a b : ℕ) : Bool := (a &&& b) == a

private lemma sub_iff (a b : ℕ) : sub a b = true ↔ ∀ k, a.testBit k = true → b.testBit k = true := by
  simp only [sub, beq_iff_eq]
  constructor
  · intro h k hk
    have := congrArg (fun x => x.testBit k) h
    rw [Nat.testBit_and, hk, Bool.true_and] at this
    exact this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    cases ha : a.testBit k
    · simp
    · simp [h k ha]

private def cands : List ℕ := [0, 2, 4, 7, 8, 10, 12, 15, 16, 24, 32, 36, 39, 44, 47, 48, 60, 64, 66, 71, 74, 79, 80, 90, 96, 103, 112]

private def cl (x : ℕ) : ℕ :=
  match mcs.filter (fun m => sub x m) with
  | [] => 0
  | m :: ms => ms.foldl (· &&& ·) m

private lemma cl_mem : ∀ x : Fin 128, cl x.val ∈ cands := by decide +kernel

private lemma cl_prop : ∀ x : Fin 128, ∀ m ∈ mcs,
    sub x.val m = true → sub x.val (cl x.val) = true ∧ sub (cl x.val) m = true := by decide +kernel

private lemma mcs_lt : ∀ m ∈ mcs, m < 128 := by decide +kernel

private lemma cands_lt : ∀ c ∈ cands, c < 128 := by decide +kernel

private def canCover2 (a0 b0 a1 b1 m : ℕ) : Bool :=
  let s0a := sub a0 m
  let s0b := sub b0 m
  let s1a := sub a1 m
  let s1b := sub b1 m
  m == 0 ||
  (s0a && a0 == m) || (s0b && b0 == m) || (s1a && a1 == m) || (s1b && b1 == m) ||
  (s0a && s1a && (a0 ||| a1) == m) || (s0a && s1b && (a0 ||| b1) == m) ||
  (s0b && s1a && (b0 ||| a1) == m) || (s0b && s1b && (b0 ||| b1) == m)

private def pick (a b m x : ℕ) : Prop :=
  x = 0 ∨ (x = a ∧ sub a m = true) ∨ (x = b ∧ sub b m = true)

private lemma canCover2_iff (a0 b0 a1 b1 m : ℕ) :
    canCover2 a0 b0 a1 b1 m = true ↔
      ∃ x y, pick a0 b0 m x ∧ pick a1 b1 m y ∧ (x ||| y) = m := by
  unfold canCover2 pick
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h
    rcases h with (((((((h | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩
    · exact ⟨0, 0, Or.inl rfl, Or.inl rfl, by simpa using h.symm⟩
    · exact ⟨a0, 0, Or.inr (Or.inl ⟨rfl, h1⟩), Or.inl rfl, by simpa using h2⟩
    · exact ⟨b0, 0, Or.inr (Or.inr ⟨rfl, h1⟩), Or.inl rfl, by simpa using h2⟩
    · exact ⟨0, a1, Or.inl rfl, Or.inr (Or.inl ⟨rfl, h1⟩), by simpa using h2⟩
    · exact ⟨0, b1, Or.inl rfl, Or.inr (Or.inr ⟨rfl, h1⟩), by simpa using h2⟩
    · exact ⟨a0, a1, Or.inr (Or.inl ⟨rfl, h1⟩), Or.inr (Or.inl ⟨rfl, h2⟩), h3⟩
    · exact ⟨a0, b1, Or.inr (Or.inl ⟨rfl, h1⟩), Or.inr (Or.inr ⟨rfl, h2⟩), h3⟩
    · exact ⟨b0, a1, Or.inr (Or.inr ⟨rfl, h1⟩), Or.inr (Or.inl ⟨rfl, h2⟩), h3⟩
    · exact ⟨b0, b1, Or.inr (Or.inr ⟨rfl, h1⟩), Or.inr (Or.inr ⟨rfl, h2⟩), h3⟩
  · rintro ⟨x, y, hx, hy, hxy⟩
    rcases hx with rfl | ⟨rfl, hxs⟩ | ⟨rfl, hxs⟩ <;> rcases hy with rfl | ⟨rfl, hys⟩ | ⟨rfl, hys⟩
    · left; left; left; left; left; left; left; left; simpa using hxy.symm
    · left; left; left; left; left; right; exact ⟨hys, by simpa using hxy⟩
    · left; left; left; left; right; exact ⟨hys, by simpa using hxy⟩
    · left; left; left; left; left; left; left; right; exact ⟨hxs, by simpa using hxy⟩
    · left; left; left; right; exact ⟨⟨hxs, hys⟩, hxy⟩
    · left; left; right; exact ⟨⟨hxs, hys⟩, hxy⟩
    · left; left; left; left; left; left; right; exact ⟨hxs, by simpa using hxy⟩
    · left; right; exact ⟨⟨hxs, hys⟩, hxy⟩
    · right; exact ⟨⟨hxs, hys⟩, hxy⟩

private lemma pick_cases (a b m x : ℕ) (h : pick a b m x) :
    pick a 0 m x ∨ (x = b ∧ b ≠ 0 ∧ sub b m = true) := by
  rcases h with h0 | ⟨ha1, ha2⟩ | ⟨hb1, hb2⟩
  · exact Or.inl (Or.inl h0)
  · exact Or.inl (Or.inr (Or.inl ⟨ha1, ha2⟩))
  · by_cases hbz : b = 0
    · exact Or.inl (Or.inl (hb1.trans hbz))
    · exact Or.inr ⟨hb1, hbz, hb2⟩

private def checkAll (a0 b0 a1 b1 : ℕ) : Bool :=
  mcs.all (canCover2 a0 b0 a1 b1)

private lemma checkAll_swap0 (a0 b0 a1 b1 : ℕ) :
    checkAll a0 b0 a1 b1 = true → checkAll b0 a0 a1 b1 = true := by
  simp only [checkAll, List.all_eq_true, canCover2_iff]
  intro h m hm
  obtain ⟨x, y, hx, hy, hxy⟩ := h m hm
  exact ⟨x, y, by unfold pick at hx ⊢; tauto, hy, hxy⟩

private lemma checkAll_swap1 (a0 b0 a1 b1 : ℕ) :
    checkAll a0 b0 a1 b1 = true → checkAll a0 b0 b1 a1 = true := by
  simp only [checkAll, List.all_eq_true, canCover2_iff]
  intro h m hm
  obtain ⟨x, y, hx, hy, hxy⟩ := h m hm
  exact ⟨x, y, hx, by unfold pick at hy ⊢; tauto, hxy⟩

private lemma checkAll_swapG (a0 b0 a1 b1 : ℕ) :
    checkAll a0 b0 a1 b1 = true → checkAll a1 b1 a0 b0 = true := by
  simp only [checkAll, List.all_eq_true, canCover2_iff]
  intro h m hm
  obtain ⟨x, y, hx, hy, hxy⟩ := h m hm
  exact ⟨y, x, hy, hx, by rw [Nat.lor_comm]; exact hxy⟩

private def subc (m : ℕ) : List ℕ :=
  match m with
  | 112 => [16, 32, 48, 64, 80, 96, 112]
  | 103 => [2, 4, 7, 32, 36, 39, 64, 66, 71, 96, 103]
  | 90 => [2, 8, 10, 16, 24, 64, 66, 74, 80, 90]
  | 79 => [2, 4, 7, 8, 10, 12, 15, 64, 66, 71, 74, 79]
  | 60 => [4, 8, 12, 16, 24, 32, 36, 44, 48, 60]
  | 47 => [2, 4, 7, 8, 10, 12, 15, 32, 36, 39, 44, 47]
  | _ => []

private lemma mem_subc (m c : ℕ) (hm : m ∈ mcs) (hc : c ∈ cands) (hne : c ≠ 0) (hs : sub c m = true) :
    c ∈ subc m := by
  have key : ∀ m ∈ mcs, ∀ c ∈ cands, c ≠ 0 → sub c m = true → c ∈ subc m := by decide +kernel
  exact key m hm c hc hne hs

private def finishB1 (a0 b0 a1 : ℕ) : Bool :=
  match mcs.filter (fun m => !canCover2 a0 b0 a1 0 m) with
  | [] => true
  | m2 :: rest =>
    (subc m2).any (fun b1 => canCover2 a0 b0 a1 b1 m2 && rest.all (canCover2 a0 b0 a1 b1))

private lemma finishB1_complete (a0 b0 a1 b1 : ℕ) (hb1 : b1 ∈ cands)
    (hall : checkAll a0 b0 a1 b1 = true) : finishB1 a0 b0 a1 = true := by
  unfold finishB1
  cases hf : mcs.filter (fun m => !canCover2 a0 b0 a1 0 m) with
  | nil => rfl
  | cons m2 rest =>
    have hm2_in : m2 ∈ mcs.filter (fun m => !canCover2 a0 b0 a1 0 m) := by rw [hf]; simp
    have hm2_mem : m2 ∈ mcs := (List.mem_filter.mp hm2_in).1
    have hm2_not : canCover2 a0 b0 a1 0 m2 = false := by
      have h := (List.mem_filter.mp hm2_in).2; simpa using h
    have hm2_cov : canCover2 a0 b0 a1 b1 m2 = true :=
      List.all_eq_true.mp hall m2 hm2_mem
    obtain ⟨x, y, hx, hy, hxy⟩ := (canCover2_iff ..).mp hm2_cov
    rcases pick_cases a1 b1 m2 y hy with hy0 | ⟨hyb, hb1_ne, hb1s⟩
    · have : canCover2 a0 b0 a1 0 m2 = true := (canCover2_iff ..).mpr ⟨x, y, hx, hy0, hxy⟩
      rw [hm2_not] at this; cases this
    · apply List.any_eq_true.mpr
      refine ⟨b1, mem_subc m2 b1 hm2_mem hb1 hb1_ne hb1s, ?_⟩
      simp only [Bool.and_eq_true, hm2_cov, true_and, List.all_eq_true]
      intro m hm
      have hmin : m ∈ mcs.filter (fun m => !canCover2 a0 b0 a1 0 m) := by rw [hf]; simp [hm]
      exact List.all_eq_true.mp hall m (List.mem_filter.mp hmin).1

private def finishB0B1 (a0 a1 : ℕ) : Bool :=
  match mcs.find? (fun m => !canCover2 a0 0 a1 0 m) with
  | none => true
  | some m1 =>
    let sc := subc m1
    sc.any (fun b0 => (b0 == m1 || (sub a1 m1 && (b0 ||| a1) == m1)) && finishB1 a0 b0 a1) ||
    sc.any (fun b1 => (b1 == m1 || (sub a0 m1 && (a0 ||| b1) == m1)) && finishB1 a1 b1 a0) ||
    sc.any (fun b0 => sc.any (fun b1 => (b0 ||| b1) == m1 && checkAll a0 b0 a1 b1))

private lemma finishB0B1_complete (a0 b0 a1 b1 : ℕ) (hb0 : b0 ∈ cands) (hb1 : b1 ∈ cands)
    (hall : checkAll a0 b0 a1 b1 = true) : finishB0B1 a0 a1 = true := by
  unfold finishB0B1
  cases hf : mcs.find? (fun m => !canCover2 a0 0 a1 0 m) with
  | none => rfl
  | some m1 =>
    have hm1_mem : m1 ∈ mcs := List.mem_of_find?_eq_some hf
    have hm1_not : canCover2 a0 0 a1 0 m1 = false := by
      have h := List.find?_some hf; simpa using h
    have hm1_cov : canCover2 a0 b0 a1 b1 m1 = true :=
      List.all_eq_true.mp hall m1 hm1_mem
    obtain ⟨x, y, hx, hy, hxy⟩ := (canCover2_iff ..).mp hm1_cov
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    rcases pick_cases a0 b0 m1 x hx with hx0 | ⟨hxb, hb0_ne, hb0s⟩ <;>
      rcases pick_cases a1 b1 m1 y hy with hy0 | ⟨hyb, hb1_ne, hb1s⟩
    · have : canCover2 a0 0 a1 0 m1 = true := (canCover2_iff ..).mpr ⟨x, y, hx0, hy0, hxy⟩
      rw [hm1_not] at this; cases this
    · rw [hyb] at hxy
      left; right
      refine ⟨b1, mem_subc m1 b1 hm1_mem hb1 hb1_ne hb1s, ?_,
        finishB1_complete a1 b1 a0 b0 hb0 (checkAll_swapG _ _ _ _ hall)⟩
      rcases hx0 with hx' | ⟨hx', ha0⟩ | ⟨hx', _⟩
      · rw [hx'] at hxy; exact Or.inl (by simpa using hxy)
      · rw [hx'] at hxy; exact Or.inr ⟨ha0, hxy⟩
      · rw [hx'] at hxy; exact Or.inl (by simpa using hxy)
    · rw [hxb] at hxy
      left; left
      refine ⟨b0, mem_subc m1 b0 hm1_mem hb0 hb0_ne hb0s, ?_,
        finishB1_complete a0 b0 a1 b1 hb1 hall⟩
      rcases hy0 with hy' | ⟨hy', ha1⟩ | ⟨hy', _⟩
      · rw [hy'] at hxy; exact Or.inl (by simpa using hxy)
      · rw [hy'] at hxy; exact Or.inr ⟨ha1, hxy⟩
      · rw [hy'] at hxy; exact Or.inl (by simpa using hxy)
    · rw [hxb, hyb] at hxy
      right
      exact ⟨b0, mem_subc m1 b0 hm1_mem hb0 hb0_ne hb0s,
        b1, mem_subc m1 b1 hm1_mem hb1 hb1_ne hb1s, hxy, hall⟩

private def checkCase1 : Bool :=
  let sc1 := subc 90
  sc1.any (fun a1 => (a1 == 90 || (sub 112 90 && (112 ||| a1) == 90)) && finishB0B1 112 a1) ||
  sc1.any (fun b0 => sc1.any (fun a1 => (b0 ||| a1) == 90 && finishB1 112 b0 a1)) ||
  (match mcs.find? (fun m => !canCover2 112 90 0 0 m) with
   | none => true
   | some m2 => (subc m2).any (fun a1 => finishB1 112 90 a1))

private lemma case1_complete (b0 a1 b1 : ℕ) (hb0 : b0 ∈ cands) (ha1 : a1 ∈ cands) (hb1 : b1 ∈ cands)
    (hall : checkAll 112 b0 a1 b1 = true) : checkCase1 = true := by
  have hm1_cov : canCover2 112 b0 a1 b1 90 = true :=
    List.all_eq_true.mp hall 90 (by decide)
  obtain ⟨x, y, hx, hy, hxy⟩ := (canCover2_iff ..).mp hm1_cov
  have handle_y : ∀ (a1' b1' : ℕ), a1' ∈ cands → b1' ∈ cands →
      checkAll 112 b0 a1' b1' = true →
      a1' ≠ 0 → sub a1' 90 = true → (x ||| a1') = 90 →
      ((∃ a1 ∈ subc 90,
          (a1 = 90 ∨ sub 112 90 = true ∧ (112 ||| a1) = 90) ∧
          finishB0B1 112 a1 = true) ∨
        ∃ b0' ∈ subc 90, ∃ a1 ∈ subc 90,
          (b0' ||| a1) = 90 ∧ finishB1 112 b0' a1 = true) := by
    intro a1' b1' ha1' hb1' hall' hne hsub hxy'
    rcases pick_cases 112 b0 90 x hx with hx0 | ⟨hxb, hb0_ne, hb0s⟩
    · left
      refine ⟨a1', mem_subc 90 a1' (by decide) ha1' hne hsub, ?_,
        finishB0B1_complete 112 b0 a1' b1' hb0 hb1' hall'⟩
      rcases hx0 with hx' | ⟨hx', hm0s⟩ | ⟨hx', _⟩
      · rw [hx'] at hxy'; exact Or.inl (by simpa using hxy')
      · rw [hx'] at hxy'; exact Or.inr ⟨hm0s, hxy'⟩
      · rw [hx'] at hxy'; exact Or.inl (by simpa using hxy')
    · rw [hxb] at hxy'
      right
      exact ⟨b0, mem_subc 90 b0 (by decide) hb0 hb0_ne hb0s, a1', mem_subc 90 a1' (by decide) ha1' hne hsub,
        hxy', finishB1_complete 112 b0 a1' b1' hb1' hall'⟩
  have handle_y0 : (x ||| 0) = 90 → checkCase1 = true := by
    intro hxy0
    have hxm : x = 90 := by simpa using hxy0
    have hbm : b0 = 90 := by
      rcases hx with hx0 | ⟨hx1, _⟩ | ⟨hx2, _⟩
      · rw [hx0] at hxm; exact absurd hxm (by decide)
      · rw [hx1] at hxm; exact absurd hxm (by decide)
      · exact hx2.symm.trans hxm
    subst hbm
    unfold checkCase1
    simp only [Bool.or_eq_true]
    right
    cases hf : mcs.find? (fun m => !canCover2 112 90 0 0 m) with
    | none => rfl
    | some m2 =>
      have hm2_mem : m2 ∈ mcs := List.mem_of_find?_eq_some hf
      have hm2_not : canCover2 112 90 0 0 m2 = false := by
        have h := List.find?_some hf; simpa using h
      have hm2_cov : canCover2 112 90 a1 b1 m2 = true :=
        List.all_eq_true.mp hall m2 hm2_mem
      obtain ⟨x2, y2, hx2, hy2, hxy2⟩ := (canCover2_iff ..).mp hm2_cov
      simp only [List.any_eq_true]
      rcases hy2 with hy20 | ⟨hy2a, ha1s2⟩ | ⟨hy2b, hb1s2⟩
      · have : canCover2 112 90 0 0 m2 = true :=
          (canCover2_iff ..).mpr ⟨x2, 0, hx2, Or.inl rfl, hy20 ▸ hxy2⟩
        rw [hm2_not] at this; cases this
      · have hne : a1 ≠ 0 := by
          intro h0
          have : canCover2 112 90 0 0 m2 = true :=
            (canCover2_iff ..).mpr ⟨x2, 0, hx2, Or.inl rfl, h0 ▸ hy2a ▸ hxy2⟩
          rw [hm2_not] at this; cases this
        exact ⟨a1, mem_subc m2 a1 hm2_mem ha1 hne ha1s2, finishB1_complete 112 90 a1 b1 hb1 hall⟩
      · have hne : b1 ≠ 0 := by
          intro h0
          have : canCover2 112 90 0 0 m2 = true :=
            (canCover2_iff ..).mpr ⟨x2, 0, hx2, Or.inl rfl, h0 ▸ hy2b ▸ hxy2⟩
          rw [hm2_not] at this; cases this
        exact ⟨b1, mem_subc m2 b1 hm2_mem hb1 hne hb1s2,
          finishB1_complete 112 90 b1 a1 ha1 (checkAll_swap1 _ _ _ _ hall)⟩
  rcases hy with hy0 | ⟨hya, ha1s⟩ | ⟨hyb, hb1s⟩
  · exact handle_y0 (hy0 ▸ hxy)
  · by_cases ha10 : a1 = 0
    · exact handle_y0 (ha10 ▸ hya ▸ hxy)
    · unfold checkCase1
      simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact Or.inl (handle_y a1 b1 ha1 hb1 hall ha10 ha1s (hya ▸ hxy))
  · by_cases hb10 : b1 = 0
    · exact handle_y0 (hb10 ▸ hyb ▸ hxy)
    · unfold checkCase1
      simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact Or.inl (handle_y b1 a1 hb1 ha1 (checkAll_swap1 _ _ _ _ hall) hb10 hb1s (hyb ▸ hxy))

private def checkNonRec : Bool :=
  let sc0 := subc 112
  checkCase1 ||
  sc0.any (fun a0 => sc0.any (fun a1 => decide (a0 ≤ a1) && (a0 ||| a1) == 112 && finishB0B1 a0 a1))

private lemma checkNonRec_complete (a0 b0 a1 b1 : ℕ)
    (ha0 : a0 ∈ cands) (hb0 : b0 ∈ cands) (ha1 : a1 ∈ cands) (hb1 : b1 ∈ cands)
    (hall : checkAll a0 b0 a1 b1 = true) : checkNonRec = true := by
  have hm0_cov : canCover2 a0 b0 a1 b1 112 = true :=
    List.all_eq_true.mp hall 112 (by decide)
  obtain ⟨x, y, hx, hy, hxy⟩ := (canCover2_iff ..).mp hm0_cov
  have norm_pair : ∀ (u0 v0 u1 v1 : ℕ), u0 ∈ cands → v0 ∈ cands → u1 ∈ cands → v1 ∈ cands →
      checkAll u0 v0 u1 v1 = true →
      u0 ≠ 0 → sub u0 112 = true → u1 ≠ 0 → sub u1 112 = true →
      (u0 ||| u1) = 112 → checkNonRec = true := by
    intro u0 v0 u1 v1 hu0 hv0 hu1 hv1 huall hne0 hs0 hne1 hs1 hor
    unfold checkNonRec
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    right
    by_cases hle : u0 ≤ u1
    · exact ⟨u0, mem_subc 112 u0 (by decide) hu0 hne0 hs0, u1, mem_subc 112 u1 (by decide) hu1 hne1 hs1,
        ⟨hle, hor⟩, finishB0B1_complete u0 v0 u1 v1 hv0 hv1 huall⟩
    · exact ⟨u1, mem_subc 112 u1 (by decide) hu1 hne1 hs1, u0, mem_subc 112 u0 (by decide) hu0 hne0 hs0,
        ⟨by omega, by rw [Nat.lor_comm]; exact hor⟩,
        finishB0B1_complete u1 v1 u0 v0 hv1 hv0 (checkAll_swapG _ _ _ _ huall)⟩
  have go_c1 : ∀ (u0 v0 u1 v1 : ℕ), v0 ∈ cands → u1 ∈ cands → v1 ∈ cands →
      checkAll u0 v0 u1 v1 = true → u0 = 112 → checkNonRec = true := by
    intro u0 v0 u1 v1 hv0 hu1 hv1 huall heq
    subst heq
    unfold checkNonRec
    rw [case1_complete v0 u1 v1 hv0 hu1 hv1 huall]
    rfl
  by_cases hx0 : x = 0
  · subst hx0
    have hym : y = 112 := by simpa using hxy
    rcases hy with hy' | ⟨hy', _⟩ | ⟨hy', _⟩
    · rw [hy'] at hym; exact absurd hym (by decide)
    · exact go_c1 a1 b1 a0 b0 hb1 ha0 hb0 (checkAll_swapG _ _ _ _ hall) (hy'.symm.trans hym)
    · exact go_c1 b1 a1 a0 b0 ha1 ha0 hb0 (checkAll_swap0 _ _ _ _ (checkAll_swapG _ _ _ _ hall)) (hy'.symm.trans hym)
  · by_cases hy0 : y = 0
    · subst hy0
      have hxm : x = 112 := by simpa using hxy
      rcases hx with hx' | ⟨hx', _⟩ | ⟨hx', _⟩
      · rw [hx'] at hxm; exact absurd hxm (by decide)
      · exact go_c1 a0 b0 a1 b1 hb0 ha1 hb1 hall (hx'.symm.trans hxm)
      · exact go_c1 b0 a0 a1 b1 ha0 ha1 hb1 (checkAll_swap0 _ _ _ _ hall) (hx'.symm.trans hxm)
    · rcases hx with hx' | ⟨hx', hxs⟩ | ⟨hx', hxs⟩
      · exact (hx0 hx').elim
      · rcases hy with hy' | ⟨hy', hys⟩ | ⟨hy', hys⟩
        · exact (hy0 hy').elim
        · exact norm_pair a0 b0 a1 b1 ha0 hb0 ha1 hb1 hall (hx' ▸ hx0) hxs (hy' ▸ hy0) hys (hx' ▸ hy' ▸ hxy)
        · exact norm_pair a0 b0 b1 a1 ha0 hb0 hb1 ha1 (checkAll_swap1 _ _ _ _ hall) (hx' ▸ hx0) hxs (hy' ▸ hy0) hys (hx' ▸ hy' ▸ hxy)
      · rcases hy with hy' | ⟨hy', hys⟩ | ⟨hy', hys⟩
        · exact (hy0 hy').elim
        · exact norm_pair b0 a0 a1 b1 hb0 ha0 ha1 hb1 (checkAll_swap0 _ _ _ _ hall) (hx' ▸ hx0) hxs (hy' ▸ hy0) hys (hx' ▸ hy' ▸ hxy)
        · exact norm_pair b0 a0 b1 a1 hb0 ha0 hb1 ha1 (checkAll_swap1 _ _ _ _ (checkAll_swap0 _ _ _ _ hall)) (hx' ▸ hx0) hxs (hy' ▸ hy0) hys (hx' ▸ hy' ▸ hxy)

set_option maxHeartbeats 4000000 in
private lemma no_cover2 : checkNonRec = false := by decide +kernel

private lemma main_proof : ∀ G : SimpleGraph (Fin 7), G.edgeSet = {s(0, 4), s(1, 4), s(1, 5), s(2, 4), s(2, 6), s(3, 5), s(3, 6), s(5, 6)} → ∀ C : PEqualNP.AndCount.AndCountCircuit 7, C.WellFormed → (∀ I : Finset (Fin 7), (∀ v ∈ I, ∀ w ∈ I, ¬ G.Adj v w) → (∀ u, u ∉ I → ∃ v ∈ I, G.Adj u v) → C.eval I = false ∧ ∀ u, u ∉ I → C.eval (insert u I) = true) → 3 ≤ C.size := by
  intro G hG C _ hC
  by_contra hlt
  have hle : C.size ≤ 2 := by omega
  let L0 : ℕ := if h : 0 < C.size then maskOf (C.leftVars ⟨0, h⟩) else 0
  let R0 : ℕ := if h : 0 < C.size then maskOf (C.rightVars ⟨0, h⟩) else 0
  let L1 : ℕ := if h : 1 < C.size then maskOf (C.leftVars ⟨1, h⟩) else 0
  let R1 : ℕ := if h : 1 < C.size then maskOf (C.rightVars ⟨1, h⟩) else 0
  have hL0lt : L0 < 128 := by dsimp [L0]; split_ifs; exact maskOf_lt _; omega
  have hR0lt : R0 < 128 := by dsimp [R0]; split_ifs; exact maskOf_lt _; omega
  have hL1lt : L1 < 128 := by dsimp [L1]; split_ifs; exact maskOf_lt _; omega
  have hR1lt : R1 < 128 := by dsimp [R1]; split_ifs; exact maskOf_lt _; omega
  let a0 := cl L0
  let b0 := cl R0
  let a1 := cl L1
  let b1 := cl R1
  have ha0 : a0 ∈ cands := cl_mem ⟨L0, hL0lt⟩
  have hb0 : b0 ∈ cands := cl_mem ⟨R0, hR0lt⟩
  have ha1 : a1 ∈ cands := cl_mem ⟨L1, hL1lt⟩
  have hb1 : b1 ∈ cands := cl_mem ⟨R1, hR1lt⟩
  have hall : checkAll a0 b0 a1 b1 = true := by
    apply List.all_eq_true.mpr
    intro m hm
    obtain ⟨f, hf1, hf2⟩ := mcs_cover G hG C hC m hm
    have hmlt : m < 128 := mcs_lt m hm
    let x0 : ℕ := if h : 0 < C.size then
      match f ⟨0, h⟩ with | none => 0 | some false => a0 | some true => b0 else 0
    let y0 : ℕ := if h : 1 < C.size then
      match f ⟨1, h⟩ with | none => 0 | some false => a1 | some true => b1 else 0
    have sub_mask : ∀ (S : Finset (Fin 7)), (∀ v : Fin 7, m.testBit v.val = false → v ∉ S) →
        sub (maskOf S) m = true := by
      intro S hS
      rw [sub_iff]
      intro k hk
      by_cases hkn : k < 7
      · have hmem : (⟨k, hkn⟩ : Fin 7) ∈ S := by
          have := testBit_maskOf S ⟨k, hkn⟩
          rw [hk] at this
          exact of_decide_eq_true this.symm
        by_contra hnf
        exact hS ⟨k, hkn⟩ (Bool.eq_false_iff.mpr hnf) hmem
      · have hltS : maskOf S < 2 ^ 7 := maskOf_lt S
        have hf0 := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hltS (Nat.pow_le_pow_right (by norm_num) (by omega : 7 ≤ k)))
        rw [hf0] at hk; cases hk
    have hx_pick : pick a0 b0 m x0 ∧ (∀ (h : 0 < C.size) (v : Fin 7),
        ((f ⟨0, h⟩ = some false ∧ v ∈ C.leftVars ⟨0, h⟩) ∨
         (f ⟨0, h⟩ = some true ∧ v ∈ C.rightVars ⟨0, h⟩)) → x0.testBit v.val = true) := by
      dsimp only [x0]
      split_ifs with h0
      · cases hf0 : f ⟨0, h0⟩ with
        | none =>
          refine ⟨Or.inl rfl, ?_⟩
          intro _ v hv; rcases hv with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [hf0] at h <;> cases h
        | some b =>
          cases b
          · have hsL : sub L0 m = true := by
              simp only [L0, h0, ↓reduceDIte]
              exact sub_mask _ (fun v hv => (hf1 v hv ⟨0, h0⟩).1 hf0)
            have hcl := cl_prop ⟨L0, hL0lt⟩ m hm hsL
            refine ⟨Or.inr (Or.inl ⟨rfl, hcl.2⟩), ?_⟩
            intro _ v hv
            rw [hf0]
            rcases hv with ⟨_, hvl⟩ | ⟨h, _⟩
            · have htb : L0.testBit v.val = true := by
                simp only [L0, h0, ↓reduceDIte, testBit_maskOf]; exact decide_eq_true hvl
              exact (sub_iff L0 a0).mp hcl.1 v.val htb
            · rw [hf0] at h; cases h
          · have hsR : sub R0 m = true := by
              simp only [R0, h0, ↓reduceDIte]
              exact sub_mask _ (fun v hv => (hf1 v hv ⟨0, h0⟩).2 hf0)
            have hcl := cl_prop ⟨R0, hR0lt⟩ m hm hsR
            refine ⟨Or.inr (Or.inr ⟨rfl, hcl.2⟩), ?_⟩
            intro _ v hv
            rw [hf0]
            rcases hv with ⟨h, _⟩ | ⟨_, hvr⟩
            · rw [hf0] at h; cases h
            · have htb : R0.testBit v.val = true := by
                simp only [R0, h0, ↓reduceDIte, testBit_maskOf]; exact decide_eq_true hvr
              exact (sub_iff R0 b0).mp hcl.1 v.val htb
      · refine ⟨Or.inl rfl, fun h _ _ => (h0 h).elim⟩
    have hy_pick : pick a1 b1 m y0 ∧ (∀ (h : 1 < C.size) (v : Fin 7),
        ((f ⟨1, h⟩ = some false ∧ v ∈ C.leftVars ⟨1, h⟩) ∨
         (f ⟨1, h⟩ = some true ∧ v ∈ C.rightVars ⟨1, h⟩)) → y0.testBit v.val = true) := by
      dsimp only [y0]
      split_ifs with h1
      · cases hf1' : f ⟨1, h1⟩ with
        | none =>
          refine ⟨Or.inl rfl, ?_⟩
          intro _ v hv; rcases hv with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [hf1'] at h <;> cases h
        | some b =>
          cases b
          · have hsL : sub L1 m = true := by
              simp only [L1, h1, ↓reduceDIte]
              exact sub_mask _ (fun v hv => (hf1 v hv ⟨1, h1⟩).1 hf1')
            have hcl := cl_prop ⟨L1, hL1lt⟩ m hm hsL
            refine ⟨Or.inr (Or.inl ⟨rfl, hcl.2⟩), ?_⟩
            intro _ v hv
            rw [hf1']
            rcases hv with ⟨_, hvl⟩ | ⟨h, _⟩
            · have htb : L1.testBit v.val = true := by
                simp only [L1, h1, ↓reduceDIte, testBit_maskOf]; exact decide_eq_true hvl
              exact (sub_iff L1 a1).mp hcl.1 v.val htb
            · rw [hf1'] at h; cases h
          · have hsR : sub R1 m = true := by
              simp only [R1, h1, ↓reduceDIte]
              exact sub_mask _ (fun v hv => (hf1 v hv ⟨1, h1⟩).2 hf1')
            have hcl := cl_prop ⟨R1, hR1lt⟩ m hm hsR
            refine ⟨Or.inr (Or.inr ⟨rfl, hcl.2⟩), ?_⟩
            intro _ v hv
            rw [hf1']
            rcases hv with ⟨h, _⟩ | ⟨_, hvr⟩
            · rw [hf1'] at h; cases h
            · have htb : R1.testBit v.val = true := by
                simp only [R1, h1, ↓reduceDIte, testBit_maskOf]; exact decide_eq_true hvr
              exact (sub_iff R1 b1).mp hcl.1 v.val htb
      · refine ⟨Or.inl rfl, fun h _ _ => (h1 h).elim⟩
    have hx_sub : sub x0 m = true := by
      rcases hx_pick.1 with h0 | ⟨h0, h⟩ | ⟨h0, h⟩
      · rw [h0]; simp [sub]
      · rw [h0]; exact h
      · rw [h0]; exact h
    have hy_sub : sub y0 m = true := by
      rcases hy_pick.1 with h0 | ⟨h0, h⟩ | ⟨h0, h⟩
      · rw [h0]; simp [sub]
      · rw [h0]; exact h
      · rw [h0]; exact h
    have hor_eq : (x0 ||| y0) = m := by
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_or]
      cases hmk : m.testBit k
      · have hxk : x0.testBit k = false := by
          cases h : x0.testBit k
          · rfl
          · have := (sub_iff x0 m).mp hx_sub k h; rw [hmk] at this; cases this
        have hyk : y0.testBit k = false := by
          cases h : y0.testBit k
          · rfl
          · have := (sub_iff y0 m).mp hy_sub k h; rw [hmk] at this; cases this
        simp [hxk, hyk]
      · have hkn : k < 7 := by
          by_contra hge
          have hmlt2 : m < 2 ^ 7 := by
            calc m < 128 := hmlt
              _ = 2 ^ 7 := by norm_num
          have := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hmlt2 (Nat.pow_le_pow_right (by norm_num) (by omega : 7 ≤ k)))
          rw [this] at hmk; cases hmk
        obtain ⟨g, hg⟩ := hf2 ⟨k, hkn⟩ hmk
        have hg01 : g.val = 0 ∨ g.val = 1 := by have := g.isLt; omega
        rcases hg01 with hg0 | hg1
        · have h0 : 0 < C.size := by have := g.isLt; omega
          have heq : g = ⟨0, h0⟩ := Fin.ext hg0
          rw [heq] at hg
          rw [hx_pick.2 h0 ⟨k, hkn⟩ hg]; simp
        · have h1 : 1 < C.size := by have := g.isLt; omega
          have heq : g = ⟨1, h1⟩ := Fin.ext hg1
          rw [heq] at hg
          rw [hy_pick.2 h1 ⟨k, hkn⟩ hg]; simp
    exact (canCover2_iff ..).mpr ⟨x0, y0, hx_pick.1, hy_pick.1, hor_eq⟩
  have htrue := checkNonRec_complete a0 b0 a1 b1 ha0 hb0 ha1 hb1 hall
  rw [no_cover2] at htrue
  cases htrue

end PEqualNP.Outside.L_meta_879

theorem PEqualNP.Outside.L_meta_879 : ∀ G : SimpleGraph (Fin 7), G.edgeSet = {s(0, 4), s(1, 4), s(1, 5), s(2, 4), s(2, 6), s(3, 5), s(3, 6), s(5, 6)} → ∀ C : PEqualNP.AndCount.AndCountCircuit 7, C.WellFormed → (∀ I : Finset (Fin 7), (∀ v ∈ I, ∀ w ∈ I, ¬ G.Adj v w) → (∀ u, u ∉ I → ∃ v ∈ I, G.Adj u v) → C.eval I = false ∧ ∀ u, u ∉ I → C.eval (insert u I) = true) → 3 ≤ C.size :=
  PEqualNP.Outside.L_meta_879.main_proof
