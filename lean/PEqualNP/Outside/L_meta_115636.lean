import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115636

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def inpVec {n : ℕ} (x : Fin n → Bool) : List Bool :=
  List.ofFn x ++ List.ofFn fun k => !x k

def wireVal {n : ℕ} (C : Circuit) (x : Fin n → Bool) (w : ℕ) : Bool :=
  (C.wires (inpVec x)).getD w false

def gateStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def prefixWires {n : ℕ} (C : Circuit) (x : Fin n → Bool) (k : ℕ) : List Bool :=
  (C.gates.take k).foldl gateStep (inpVec x)

def Computes (n : ℕ) (C : Circuit) (i j : ℕ) : Prop :=
  (∀ x : Fin n → Bool, wireVal C x i = decide (2 ≤ (List.ofFn x).count true)) ∧
  (∀ x : Fin n → Bool, wireVal C x j = !decide (2 ≤ (List.ofFn x).count true))

def unitVec {n : ℕ} (k : Fin n) : Fin n → Bool :=
  fun t => decide (t = k)

def pairVec {n : ℕ} (k m : Fin n) : Fin n → Bool :=
  fun t => decide (t = k ∨ t = m)

def inBoundUses (n : ℕ) (C : Circuit) (g : ℕ) : List ℕ :=
  (C.gates.getD g ⟨GateOp.or, []⟩).inputs.filter fun u => decide (u < 2 * n + g)

def outdeg (n : ℕ) (C : Circuit) (u : ℕ) : ℕ :=
  (Finset.range C.size).sum fun g => (inBoundUses n C g).count u

def firstUser (n : ℕ) (C : Circuit) (u : ℕ) : ℕ :=
  match (List.range C.size).find? fun g => decide (u ∈ inBoundUses n C g) with
  | some g => 2 * n + g
  | none => 2 * n + C.size

lemma inpVec_length {n : ℕ} (x : Fin n → Bool) : (inpVec x).length = 2 * n := by
  simp [inpVec]
  omega

lemma foldl_gateStep_length (gs : List Gate) (w : List Bool) :
    (gs.foldl gateStep w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    simp [List.foldl, gateStep, ih]
    omega

lemma foldl_gateStep_getD_prefix (gs : List Gate) (w : List Bool) (u : ℕ) (hu : u < w.length) :
    (gs.foldl gateStep w).getD u false = w.getD u false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have hu' : u < (gateStep w g).length := by
      simp [gateStep]
      omega
    rw [List.foldl_cons, ih (gateStep w g) hu']
    simp only [gateStep, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left hu]

lemma wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl gateStep x := rfl

lemma prefixWires_length {n : ℕ} (C : Circuit) (x : Fin n → Bool) (k : ℕ) (hk : k ≤ C.size) :
    (prefixWires C x k).length = 2 * n + k := by
  unfold prefixWires Circuit.size at *
  rw [foldl_gateStep_length, inpVec_length, List.length_take, Nat.min_eq_left hk]

lemma wireVal_eq_prefixWires {n : ℕ} (C : Circuit) (x : Fin n → Bool) (k w : ℕ)
    (hk : k ≤ C.size) (hw : w < 2 * n + k) :
    wireVal C x w = (prefixWires C x k).getD w false := by
  unfold wireVal prefixWires
  rw [wires_eq_foldl]
  have hsp : C.gates = C.gates.take k ++ C.gates.drop k := (List.take_append_drop k C.gates).symm
  conv_lhs => rw [hsp, List.foldl_append]
  have hlen : w < ((C.gates.take k).foldl gateStep (inpVec x)).length := by
    have hpl := prefixWires_length C x k hk
    unfold prefixWires at hpl
    omega
  exact foldl_gateStep_getD_prefix (C.gates.drop k) _ w hlen

lemma wireVal_pos_lit {n : ℕ} (C : Circuit) (x : Fin n → Bool) (k : Fin n) :
    wireVal C x k.val = x k := by
  have hk : k.val < 2 * n + 0 := by omega
  rw [wireVal_eq_prefixWires C x 0 k.val (Nat.zero_le _) hk]
  simp [prefixWires, inpVec, List.getD_eq_getElem?_getD, List.getElem?_append_left, k.isLt]

lemma wireVal_neg_lit {n : ℕ} (C : Circuit) (x : Fin n → Bool) (k : Fin n) :
    wireVal C x (n + k.val) = !x k := by
  have hk : n + k.val < 2 * n + 0 := by omega
  rw [wireVal_eq_prefixWires C x 0 (n + k.val) (Nat.zero_le _) hk]
  simp only [prefixWires, List.take_zero, List.foldl_nil, inpVec, List.getD_eq_getElem?_getD]
  have hge : (List.ofFn x).length ≤ n + k.val := by simp
  rw [List.getElem?_append_right hge]
  simp [k.isLt]

lemma wireVal_oob {n : ℕ} (C : Circuit) (x : Fin n → Bool) (w : ℕ) (hw : 2 * n + C.size ≤ w) :
    wireVal C x w = false := by
  unfold wireVal
  rw [wires_eq_foldl]
  have hlen : (C.gates.foldl gateStep (inpVec x)).length ≤ w := by
    rw [foldl_gateStep_length, inpVec_length]
    exact hw
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]

lemma wireVal_gate {n : ℕ} (C : Circuit) (x : Fin n → Bool) (g : ℕ) (hg : g < C.size) :
    wireVal C x (2 * n + g) =
      (C.gates.getD g ⟨GateOp.or, []⟩).op.eval
        ((C.gates.getD g ⟨GateOp.or, []⟩).inputs.map fun u =>
          if u < 2 * n + g then wireVal C x u else false) := by
  have h1 : g + 1 ≤ C.size := hg
  have h2 : 2 * n + g < 2 * n + (g + 1) := by omega
  rw [wireVal_eq_prefixWires C x (g + 1) (2 * n + g) h1 h2]
  have htk : C.gates.take (g + 1) = C.gates.take g ++ [C.gates[g]'hg] := by
    rw [List.take_succ_eq_append_getElem hg]
  have hpw : prefixWires C x (g + 1) = gateStep (prefixWires C x g) (C.gates[g]'hg) := by
    unfold prefixWires
    rw [htk, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [hpw]
  have hlen : (prefixWires C x g).length = 2 * n + g :=
    prefixWires_length C x g (Nat.le_of_lt hg)
  have hget : C.gates.getD g ⟨GateOp.or, []⟩ = C.gates[g]'hg := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg]
  rw [hget]
  dsimp only [gateStep]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp only [hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  congr 1
  apply List.map_congr_left
  intro u _
  by_cases hu : u < 2 * n + g
  · simp only [hu, ↓reduceIte]
    exact (wireVal_eq_prefixWires C x g u (Nat.le_of_lt hg) hu).symm
  · simp only [hu, ↓reduceIte]
    have hge : (prefixWires C x g).length ≤ u := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    rfl

lemma gateOp_eval_mono (op : GateOp) (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (l1 l2 : List Bool) (hlen : l1.length = l2.length)
    (hle : ∀ t : ℕ, (ht1 : t < l1.length) → l1[t]'ht1 = true → l2[t]'(hlen ▸ ht1) = true) :
    op.eval l1 = true → op.eval l2 = true := by
  rcases hop with rfl | rfl
  · intro h1
    simp only [GateOp.eval, List.all_eq_true, id_eq] at h1 ⊢
    intro b hb
    rcases List.mem_iff_getElem.mp hb with ⟨t, ht, rfl⟩
    have ht1 : t < l1.length := hlen ▸ ht
    exact hle t ht1 (h1 (l1[t]'ht1) (List.getElem_mem ht1))
  · intro h1
    simp only [GateOp.eval, List.any_eq_true, id_eq] at h1 ⊢
    rcases h1 with ⟨b, hb, rfl⟩
    rcases List.mem_iff_getElem.mp hb with ⟨t, ht1, hval⟩
    exact ⟨l2[t]'(hlen ▸ ht1), List.getElem_mem (hlen ▸ ht1), hle t ht1 hval⟩

lemma count_true_ofFn_unitVec {n : ℕ} (k : Fin n) :
    (List.ofFn (unitVec k)).count true = 1 := by
  rw [List.count_ofFn]
  convert Finset.card_singleton k
  ext t
  simp [unitVec]

lemma count_true_ofFn_pairVec {n : ℕ} (k m : Fin n) (hkm : k ≠ m) :
    (List.ofFn (pairVec k m)).count true = 2 := by
  rw [List.count_ofFn]
  convert Finset.card_pair hkm
  ext t
  simp [pairVec]

lemma exists_ne_fin {n : ℕ} (hn : 2 ≤ n) (k : Fin n) : ∃ m : Fin n, k ≠ m := by
  by_cases hk0 : k.val = 0
  · refine ⟨⟨1, by omega⟩, ?_⟩
    intro heq
    have hv := congrArg Fin.val heq
    dsimp only at hv
    omega
  · refine ⟨⟨0, by omega⟩, ?_⟩
    intro heq
    have hv := congrArg Fin.val heq
    dsimp only at hv
    omega

lemma exists_third_fin {n : ℕ} (hn : 3 ≤ n) (k1 k2 : Fin n) : ∃ m : Fin n, m ≠ k1 ∧ m ≠ k2 := by
  have hsub : ({k1, k2} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
  have huniv : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
  have hlt : ({k1, k2} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by omega
  obtain ⟨m, _, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  exact ⟨m, hm.1, hm.2⟩

lemma monotone_of_barrier {n : ℕ} (C : Circuit) (hMon : Monotone2 C)
    (a b : Fin n → Bool) (S : ℕ → Prop)
    (hlit : ∀ u : ℕ, u < 2 * n → S u → wireVal C a u = true → wireVal C b u = true)
    (hgate : ∀ g : ℕ, g < C.size → S (2 * n + g) →
      (wireVal C a (2 * n + g) = true → wireVal C b (2 * n + g) = true) ∨
      (∀ u ∈ inBoundUses n C g, S u)) :
    ∀ w : ℕ, S w → wireVal C a w = true → wireVal C b w = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hSw hwa
    by_cases hlt : w < 2 * n
    · exact hlit w hlt hSw hwa
    · by_cases hlt2 : w < 2 * n + C.size
      · set g := w - 2 * n
        have hg : g < C.size := by omega
        have hw_eq : w = 2 * n + g := by omega
        rw [hw_eq] at hSw hwa ⊢
        rcases hgate g hg hSw with hdirect | hall
        · exact hdirect hwa
        · rw [wireVal_gate C a g hg] at hwa
          rw [wireVal_gate C b g hg]
          have hmem : C.gates.getD g ⟨GateOp.or, []⟩ ∈ C.gates := by
            have : C.gates.getD g ⟨GateOp.or, []⟩ = C.gates[g]'hg := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg]
            rw [this]
            exact List.getElem_mem hg
          have hop := (hMon _ hmem).1
          refine gateOp_eval_mono _ hop _ _ (by simp) ?_ hwa
          intro t ht1 h1
          simp only [List.getElem_map] at h1 ⊢
          set u := (C.gates.getD g ⟨GateOp.or, []⟩).inputs[t]'(by simpa using ht1)
          by_cases hu : u < 2 * n + g
          · simp only [hu, ↓reduceIte] at h1 ⊢
            have hu_mem : u ∈ inBoundUses n C g := by
              unfold inBoundUses
              rw [List.mem_filter]
              exact ⟨List.getElem_mem _, by simp [hu]⟩
            exact ih u (by omega) (hall u hu_mem) h1
          · simp only [hu, ↓reduceIte] at h1
            exact Bool.false_ne_true h1 |>.elim
      · rw [wireVal_oob C a w (by omega)] at hwa
        exact Bool.false_ne_true hwa |>.elim

lemma outdeg_pos_of_computes {n : ℕ} (hn : 3 ≤ n) (C : Circuit) (hMon : Monotone2 C)
    (i j : ℕ) (hComp : Computes n C i j) (k : Fin n) :
    1 ≤ outdeg n C k.val := by
  by_contra h0
  have hz : outdeg n C k.val = 0 := by omega
  obtain ⟨m, hkm⟩ := exists_ne_fin (by omega) k
  have hbar : ∀ w : ℕ, w ≠ k.val → wireVal C (pairVec k m) w = true → wireVal C (unitVec m) w = true := by
    apply monotone_of_barrier C hMon (pairVec k m) (unitVec m) (fun w => w ≠ k.val)
    · intro u hu hne hwa
      by_cases hlt : u < n
      · rw [wireVal_pos_lit C (pairVec k m) ⟨u, hlt⟩] at hwa
        rw [wireVal_pos_lit C (unitVec m) ⟨u, hlt⟩]
        simp only [pairVec, unitVec, decide_eq_true_eq] at hwa ⊢
        rcases hwa with heq | heq
        · exfalso; exact hne (congrArg Fin.val heq)
        · exact heq
      · set r := u - n
        have hr : r < n := by omega
        have hu_eq : u = n + r := by omega
        rw [hu_eq] at hwa ⊢
        rw [wireVal_neg_lit C (pairVec k m) ⟨r, hr⟩] at hwa
        rw [wireVal_neg_lit C (unitVec m) ⟨r, hr⟩]
        simp only [pairVec, unitVec, Bool.not_eq_true', decide_eq_false_iff_not, not_or] at hwa ⊢
        exact hwa.2
    · intro g hg _
      right
      intro u hu hEq
      rw [hEq] at hu
      have hpos : 0 < (inBoundUses n C g).count k.val := List.count_pos_iff.mpr hu
      have hle : (inBoundUses n C g).count k.val ≤ outdeg n C k.val := by
        unfold outdeg
        exact Finset.single_le_sum (f := fun g' => (inBoundUses n C g').count k.val)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hg)
      omega
  have hi_ne : i ≠ k.val := by
    intro heq
    have := hComp.1 (unitVec k)
    rw [heq, wireVal_pos_lit, count_true_ofFn_unitVec] at this
    simp [unitVec] at this
  have hpa : wireVal C (pairVec k m) i = true := by
    rw [hComp.1, count_true_ofFn_pairVec k m hkm]
    decide
  have hum : wireVal C (unitVec m) i = false := by
    rw [hComp.1, count_true_ofFn_unitVec]
    decide
  have hcontra := hbar i hi_ne hpa
  rw [hum] at hcontra
  exact Bool.false_ne_true hcontra

lemma outdeg_neg_of_computes {n : ℕ} (hn : 3 ≤ n) (C : Circuit) (hMon : Monotone2 C)
    (i j : ℕ) (hComp : Computes n C i j) (k : Fin n) :
    1 ≤ outdeg n C (n + k.val) := by
  by_contra h0
  have hz : outdeg n C (n + k.val) = 0 := by omega
  obtain ⟨m, hkm⟩ := exists_ne_fin (by omega) k
  have hbar : ∀ w : ℕ, w ≠ n + k.val → wireVal C (unitVec m) w = true → wireVal C (pairVec k m) w = true := by
    apply monotone_of_barrier C hMon (unitVec m) (pairVec k m) (fun w => w ≠ n + k.val)
    · intro u hu hne hwa
      by_cases hlt : u < n
      · rw [wireVal_pos_lit C (unitVec m) ⟨u, hlt⟩] at hwa
        rw [wireVal_pos_lit C (pairVec k m) ⟨u, hlt⟩]
        simp only [unitVec, pairVec, decide_eq_true_eq] at hwa ⊢
        exact Or.inr hwa
      · set r := u - n
        have hr : r < n := by omega
        have hu_eq : u = n + r := by omega
        rw [hu_eq] at hne hwa ⊢
        rw [wireVal_neg_lit C (unitVec m) ⟨r, hr⟩] at hwa
        rw [wireVal_neg_lit C (pairVec k m) ⟨r, hr⟩]
        simp only [unitVec, pairVec, Bool.not_eq_true', decide_eq_false_iff_not, not_or] at hwa ⊢
        refine ⟨?_, hwa⟩
        intro heq
        have hv := congrArg Fin.val heq
        dsimp only at hv
        omega
    · intro g hg _
      right
      intro u hu hEq
      rw [hEq] at hu
      have hpos : 0 < (inBoundUses n C g).count (n + k.val) := List.count_pos_iff.mpr hu
      have hle : (inBoundUses n C g).count (n + k.val) ≤ outdeg n C (n + k.val) := by
        unfold outdeg
        exact Finset.single_le_sum (f := fun g' => (inBoundUses n C g').count (n + k.val))
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hg)
      omega
  have hj_ne : j ≠ n + k.val := by
    intro heq
    have := hComp.2 (unitVec k)
    rw [heq, wireVal_neg_lit, count_true_ofFn_unitVec] at this
    simp [unitVec] at this
  have hum : wireVal C (unitVec m) j = true := by
    rw [hComp.2, count_true_ofFn_unitVec]
    decide
  have hpa : wireVal C (pairVec k m) j = false := by
    rw [hComp.2, count_true_ofFn_pairVec k m hkm]
    decide
  have hcontra := hbar j hj_ne hum
  rw [hpa] at hcontra
  exact Bool.false_ne_true hcontra

def shiftIdx (n g0 u : ℕ) : ℕ :=
  if u < 2 * n + g0 then u else u - 1

def remapInput (n size g0 h u : ℕ) : ℕ :=
  if u < 2 * n + g0 then u
  else if u < 2 * n + h then u - 1
  else 2 * n + size

def deleteGate (n : ℕ) (C : Circuit) (g0 : ℕ) : Circuit :=
  let newGates := (List.range C.size).filterMap fun h =>
    if h = g0 then none
    else
      let gt := C.gates.getD h ⟨GateOp.or, []⟩
      some ⟨gt.op, gt.inputs.map (remapInput n C.size g0 h)⟩
  ⟨newGates, 0⟩

lemma filterMap_eq_map_of_some {α β : Type} (L : List α) (f : α → Option β) (g : α → β)
    (h : ∀ a ∈ L, f a = some (g a)) : L.filterMap f = L.map g := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp [h a (List.mem_cons_self ..),
      ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

lemma deleteGate_monotone (n : ℕ) (C : Circuit) (hMon : Monotone2 C) (g0 : ℕ) :
    Monotone2 (deleteGate n C g0) := by
  intro g hg
  unfold deleteGate at hg
  simp only [List.mem_filterMap, List.mem_range] at hg
  rcases hg with ⟨h, hh, hsome⟩
  by_cases heq : h = g0
  · simp [heq] at hsome
  · simp only [heq, ↓reduceIte, Option.some.injEq] at hsome
    rw [← hsome]
    have hmem : C.gates.getD h ⟨GateOp.or, []⟩ ∈ C.gates := by
      have : C.gates.getD h ⟨GateOp.or, []⟩ = C.gates[h]'hh := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh]
      rw [this]
      exact List.getElem_mem hh
    have hm := hMon _ hmem
    exact ⟨hm.1, by rw [List.length_map]; exact hm.2⟩

lemma deleteGate_gates_eq (n : ℕ) (C : Circuit) (g0 : ℕ) (hg0 : g0 < C.size) :
    (deleteGate n C g0).gates =
      ((List.range g0).map fun h =>
        let gt := C.gates.getD h ⟨GateOp.or, []⟩
        Gate.mk gt.op (gt.inputs.map (remapInput n C.size g0 h))) ++
      ((List.range (C.size - g0 - 1)).map fun t =>
        let h := g0 + 1 + t
        let gt := C.gates.getD h ⟨GateOp.or, []⟩
        Gate.mk gt.op (gt.inputs.map (remapInput n C.size g0 h))) := by
  unfold deleteGate
  have hsp : List.range C.size = List.range g0 ++ g0 :: (List.range (C.size - g0 - 1)).map (fun t => g0 + 1 + t) := by
    apply List.ext_getElem
    · simp [Circuit.size] at hg0 ⊢; omega
    · intro k hk1 hk2
      simp only [List.getElem_range]
      by_cases hlt : k < g0
      · rw [List.getElem_append_left (by simp; exact hlt)]
        simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_range]
        rw [List.getElem_cons]
        split_ifs with h0
        · omega
        · simp only [List.getElem_map, List.getElem_range]
          omega
  rw [hsp, List.filterMap_append, List.filterMap_cons]
  simp only [↓reduceIte]
  congr 1
  · apply filterMap_eq_map_of_some
    intro h hh
    rw [List.mem_range] at hh
    have hne : h ≠ g0 := by omega
    simp [hne]
  · rw [List.filterMap_map]
    apply filterMap_eq_map_of_some
    intro t _
    have hne : g0 + 1 + t ≠ g0 := by omega
    simp [hne]

lemma deleteGate_size (n : ℕ) (C : Circuit) (g0 : ℕ) (hg0 : g0 < C.size) :
    (deleteGate n C g0).size = C.size - 1 := by
  unfold Circuit.size
  rw [deleteGate_gates_eq n C g0 hg0]
  simp only [List.length_append, List.length_map, List.length_range]
  unfold Circuit.size at hg0 ⊢
  omega

lemma deleteGate_getD (n : ℕ) (C : Circuit) (g0 g' : ℕ) (hg0 : g0 < C.size) (hg' : g' < C.size - 1) :
    (deleteGate n C g0).gates.getD g' ⟨GateOp.or, []⟩ =
      let h := if g' < g0 then g' else g' + 1
      let gt := C.gates.getD h ⟨GateOp.or, []⟩
      Gate.mk gt.op (gt.inputs.map (remapInput n C.size g0 h)) := by
  have hlen : g' < (deleteGate n C g0).gates.length := by
    have := deleteGate_size n C g0 hg0
    unfold Circuit.size at this
    rw [this]
    exact hg'
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  have hge := deleteGate_gates_eq n C g0 hg0
  by_cases hlt : g' < g0
  · simp only [hlt, ↓reduceIte]
    have hl : g' < ((List.range g0).map fun h =>
        let gt := C.gates.getD h ⟨GateOp.or, []⟩
        Gate.mk gt.op (gt.inputs.map (remapInput n C.size g0 h))).length := by simp [hlt]
    calc
      (deleteGate n C g0).gates[g']'hlen
          = (((List.range g0).map fun h =>
              let gt := C.gates.getD h ⟨GateOp.or, []⟩
              Gate.mk gt.op (gt.inputs.map (remapInput n C.size g0 h))) ++
            ((List.range (C.size - g0 - 1)).map fun t =>
              let h := g0 + 1 + t
              let gt := C.gates.getD h ⟨GateOp.or, []⟩
              Gate.mk gt.op (gt.inputs.map (remapInput n C.size g0 h))))[g']'(hge ▸ hlen) := by
              congr 1
      _ = _ := by
        rw [List.getElem_append_left hl, List.getElem_map, List.getElem_range]
  · simp only [hlt, ↓reduceIte]
    have hge2 : ((List.range g0).map fun h =>
        let gt := C.gates.getD h ⟨GateOp.or, []⟩
        Gate.mk gt.op (gt.inputs.map (remapInput n C.size g0 h))).length ≤ g' := by simp; omega
    calc
      (deleteGate n C g0).gates[g']'hlen
          = (((List.range g0).map fun h =>
              let gt := C.gates.getD h ⟨GateOp.or, []⟩
              Gate.mk gt.op (gt.inputs.map (remapInput n C.size g0 h))) ++
            ((List.range (C.size - g0 - 1)).map fun t =>
              let h := g0 + 1 + t
              let gt := C.gates.getD h ⟨GateOp.or, []⟩
              Gate.mk gt.op (gt.inputs.map (remapInput n C.size g0 h))))[g']'(hge ▸ hlen) := by
              congr 1
      _ = _ := by
        rw [List.getElem_append_right hge2, List.getElem_map, List.getElem_range]
        simp only [List.length_map, List.length_range]
        have heq : g0 + 1 + (g' - g0) = g' + 1 := by omega
        rw [heq]

lemma deleteGate_wireVal {n : ℕ} (C : Circuit) (g0 : ℕ) (hg0 : g0 < C.size)
    (hdead : outdeg n C (2 * n + g0) = 0) (x : Fin n → Bool) :
    ∀ w : ℕ, w < 2 * n + C.size → w ≠ 2 * n + g0 →
      wireVal (deleteGate n C g0) x (shiftIdx n g0 w) = wireVal C x w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hne
    by_cases hlt : w < 2 * n
    · have hs : shiftIdx n g0 w = w := by simp [shiftIdx, show w < 2 * n + g0 by omega]
      rw [hs]
      by_cases hln : w < n
      · rw [wireVal_pos_lit _ x ⟨w, hln⟩, wireVal_pos_lit _ x ⟨w, hln⟩]
      · set r := w - n
        have hr : r < n := by omega
        have hweq : w = n + r := by omega
        rw [hweq, wireVal_neg_lit _ x ⟨r, hr⟩, wireVal_neg_lit _ x ⟨r, hr⟩]
    · set h := w - 2 * n
      have hh : h < C.size := by omega
      have hweq : w = 2 * n + h := by omega
      have hne_g0 : h ≠ g0 := by omega
      set g' := if h < g0 then h else h - 1
      have hg' : g' < (deleteGate n C g0).size := by
        rw [deleteGate_size n C g0 hg0]
        by_cases hltg : h < g0 <;> simp only [g', hltg, ↓reduceIte] <;> omega
      have hs_eq : shiftIdx n g0 w = 2 * n + g' := by
        unfold shiftIdx
        by_cases hltg : h < g0
        · simp only [g', hltg, show w < 2 * n + g0 by omega, ↓reduceIte]; omega
        · simp only [g', hltg, show ¬ w < 2 * n + g0 by omega, ↓reduceIte]; omega
      rw [hs_eq, wireVal_gate (deleteGate n C g0) x g' hg', hweq, wireVal_gate C x h hh]
      have hg'2 : g' < C.size - 1 := by
        have := deleteGate_size n C g0 hg0; omega
      rw [deleteGate_getD n C g0 g' hg0 hg'2]
      have hback : (if g' < g0 then g' else g' + 1) = h := by
        by_cases hltg : h < g0
        · simp only [g', hltg, ↓reduceIte]
        · simp only [g', hltg, show ¬ h - 1 < g0 by omega, ↓reduceIte]; omega
      simp only [hback, List.map_map]
      congr 1
      apply List.map_congr_left
      intro u hu_mem
      dsimp only [Function.comp_apply, remapInput]
      by_cases hu_lt : u < 2 * n + h
      · have hu_ne : u ≠ 2 * n + g0 := by
          intro hu_eq
          have hmem_ib : 2 * n + g0 ∈ inBoundUses n C h := by
            unfold inBoundUses
            rw [List.mem_filter]
            exact ⟨hu_eq ▸ hu_mem, by simp [hu_eq ▸ hu_lt]⟩
          have hpos : 0 < (inBoundUses n C h).count (2 * n + g0) := List.count_pos_iff.mpr hmem_ib
          have hle : (inBoundUses n C h).count (2 * n + g0) ≤ outdeg n C (2 * n + g0) := by
            unfold outdeg
            exact Finset.single_le_sum (f := fun g'' => (inBoundUses n C g'').count (2 * n + g0))
              (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hh)
          omega
        by_cases hu_g0 : u < 2 * n + g0
        · have hlt' : u < 2 * n + g' := by by_cases hltg : h < g0 <;> simp only [g', hltg, ↓reduceIte] <;> omega
          simp only [hu_lt, hu_g0, hlt', ↓reduceIte]
          have hsh : shiftIdx n g0 u = u := by simp [shiftIdx, hu_g0]
          conv_lhs => rw [← hsh]
          exact ih u (by omega) (by omega) hu_ne
        · have hlt' : u - 1 < 2 * n + g' := by by_cases hltg : h < g0 <;> simp only [g', hltg, ↓reduceIte] <;> omega
          simp only [hu_lt, hu_g0, hlt', ↓reduceIte]
          have hsh : shiftIdx n g0 u = u - 1 := by simp [shiftIdx, hu_g0]
          conv_lhs => rw [← hsh]
          exact ih u (by omega) (by omega) hu_ne
      · by_cases hu_g0 : u < 2 * n + g0
        · have hge' : ¬ u < 2 * n + g' := by by_cases hltg : h < g0 <;> simp only [g', hltg, ↓reduceIte] <;> omega
          simp only [hu_lt, hu_g0, hge', ↓reduceIte]
        · have hge' : ¬ 2 * n + C.size < 2 * n + g' := by omega
          simp only [hu_lt, hu_g0, hge', ↓reduceIte]

def outShift (n size g0 w : ℕ) : ℕ :=
  if w < 2 * n + size then shiftIdx n g0 w else 2 * n + size

lemma deleteGate_outShift_wireVal {n : ℕ} (C : Circuit) (g0 : ℕ) (hg0 : g0 < C.size)
    (hdead : outdeg n C (2 * n + g0) = 0) (x : Fin n → Bool) (w : ℕ) (hne : w ≠ 2 * n + g0) :
    wireVal (deleteGate n C g0) x (outShift n C.size g0 w) = wireVal C x w := by
  unfold outShift
  by_cases hw : w < 2 * n + C.size
  · simp only [hw, ↓reduceIte]
    exact deleteGate_wireVal C g0 hg0 hdead x w hw hne
  · simp only [hw, ↓reduceIte]
    have hsz := deleteGate_size n C g0 hg0
    rw [wireVal_oob (deleteGate n C g0) x (2 * n + C.size) (by omega)]
    rw [wireVal_oob C x w (by omega)]

lemma outdeg_ge_one_of_min {n : ℕ} (C : Circuit) (hMon : Monotone2 C) (i j : ℕ)
    (hComp : Computes n C i j)
    (hMin : ∀ C' : Circuit, Monotone2 C' → (∃ i' j', Computes n C' i' j') → C.size ≤ C'.size)
    (g : ℕ) (hg : g < C.size) (hni : 2 * n + g ≠ i) (hnj : 2 * n + g ≠ j) :
    1 ≤ outdeg n C (2 * n + g) := by
  by_contra h0
  have hdead : outdeg n C (2 * n + g) = 0 := by omega
  have hMon' : Monotone2 (deleteGate n C g) := deleteGate_monotone n C hMon g
  have hComp' : Computes n (deleteGate n C g) (outShift n C.size g i) (outShift n C.size g j) := by
    refine ⟨fun x => ?_, fun x => ?_⟩
    · rw [deleteGate_outShift_wireVal C g hg hdead x i (Ne.symm hni)]
      exact hComp.1 x
    · rw [deleteGate_outShift_wireVal C g hg hdead x j (Ne.symm hnj)]
      exact hComp.2 x
  have hle := hMin (deleteGate n C g) hMon' ⟨_, _, hComp'⟩
  have hsz := deleteGate_size n C g hg
  omega

lemma sum_count_eq_length (L : List ℕ) (S : Finset ℕ) (hS : ∀ u ∈ L, u ∈ S) :
    S.sum (fun u => L.count u) = L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ha : a ∈ S := hS a (List.mem_cons_self ..)
    have ht : ∀ u ∈ t, u ∈ S := fun u hu => hS u (List.mem_cons_of_mem a hu)
    simp only [List.count_cons, Finset.sum_add_distrib, List.length_cons]
    rw [ih ht]
    have h1 : S.sum (fun u => if a == u then 1 else 0) = 1 := by
      have hconv : S.sum (fun u => if a == u then 1 else 0) = S.sum (fun u => if a = u then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro u _
        by_cases h : a = u <;> simp [h]
      rw [hconv, Finset.sum_ite_eq]
      simp only [ha, ↓reduceIte]
    rw [h1]

lemma dag_sum_bound (n : ℕ) (C : Circuit) (hMon : Monotone2 C) :
    (Finset.range (2 * n + C.size)).sum (outdeg n C) ≤ 2 * C.size := by
  unfold outdeg
  rw [Finset.sum_comm]
  have hle : ∀ g ∈ Finset.range C.size,
      (Finset.range (2 * n + C.size)).sum (fun u => (inBoundUses n C g).count u) ≤ 2 := by
    intro g hg
    rw [Finset.mem_range] at hg
    have hsub : ∀ u ∈ inBoundUses n C g, u ∈ Finset.range (2 * n + C.size) := by
      intro u hu
      unfold inBoundUses at hu
      rw [List.mem_filter] at hu
      have hlt : u < 2 * n + g := of_decide_eq_true hu.2
      exact Finset.mem_range.mpr (by omega)
    rw [sum_count_eq_length (inBoundUses n C g) (Finset.range (2 * n + C.size)) hsub]
    have hflt : (inBoundUses n C g).length ≤ (C.gates.getD g ⟨GateOp.or, []⟩).inputs.length :=
      List.length_filter_le _ _
    have hmem : C.gates.getD g ⟨GateOp.or, []⟩ ∈ C.gates := by
      have : C.gates.getD g ⟨GateOp.or, []⟩ = C.gates[g]'hg := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg]
      rw [this]
      exact List.getElem_mem hg
    have hm := (hMon _ hmem).2
    omega
  calc
    (Finset.range C.size).sum (fun g => (Finset.range (2 * n + C.size)).sum (fun u => (inBoundUses n C g).count u))
        ≤ (Finset.range C.size).sum (fun _ => 2) := Finset.sum_le_sum hle
    _ = 2 * C.size := by simp [Nat.mul_comm]

lemma firstUser_spec (n : ℕ) (C : Circuit) (u : ℕ) (h1 : outdeg n C u = 1) :
    ∃ g : ℕ, g < C.size ∧ firstUser n C u = 2 * n + g ∧ u < 2 * n + g ∧
      u ∈ inBoundUses n C g ∧ (inBoundUses n C g).count u = 1 ∧
      ∀ g' : ℕ, g' < C.size → u ∈ inBoundUses n C g' → g' = g := by
  have hne0 : (Finset.range C.size).sum (fun g => (inBoundUses n C g).count u) ≠ 0 := by
    unfold outdeg at h1
    omega
  obtain ⟨g, hg_mem, hcnt_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
  rw [Finset.mem_range] at hg_mem
  have hpos : 0 < (inBoundUses n C g).count u := Nat.pos_of_ne_zero hcnt_ne
  have hu_mem : u ∈ inBoundUses n C g := List.count_pos_iff.mp hpos
  have hu_lt : u < 2 * n + g := by
    unfold inBoundUses at hu_mem
    rw [List.mem_filter] at hu_mem
    exact of_decide_eq_true hu_mem.2
  have hcnt_le : (inBoundUses n C g).count u ≤ 1 := by
    rw [← h1]
    unfold outdeg
    exact Finset.single_le_sum (f := fun g' => (inBoundUses n C g').count u)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hg_mem)
  have hcnt_eq : (inBoundUses n C g).count u = 1 := by omega
  have huniq : ∀ g' : ℕ, g' < C.size → u ∈ inBoundUses n C g' → g' = g := by
    intro g' hg' hu'
    by_contra hne
    have hpos' : 0 < (inBoundUses n C g').count u := List.count_pos_iff.mpr hu'
    have hsub : ({g, g'} : Finset ℕ) ⊆ Finset.range C.size := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_range]
      rcases hx with rfl | rfl <;> assumption
    have hsum : ({g, g'} : Finset ℕ).sum (fun x => (inBoundUses n C x).count u) ≤ outdeg n C u := by
      unfold outdeg
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair (Ne.symm hne)] at hsum
    omega
  have hfu : firstUser n C u = 2 * n + g := by
    unfold firstUser
    cases hfind : (List.range C.size).find? (fun g' => decide (u ∈ inBoundUses n C g')) with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hfind g (List.mem_range.mpr hg_mem)
      simp [hu_mem] at hnone
    | some g0 =>
      have hg0_mem : g0 ∈ List.range C.size := List.mem_of_find?_eq_some hfind
      have hg0_pred : decide (u ∈ inBoundUses n C g0) = true :=
        List.find?_some (p := fun g' => decide (u ∈ inBoundUses n C g')) hfind
      have hg0_eq : g0 = g := huniq g0 (List.mem_range.mp hg0_mem) (of_decide_eq_true hg0_pred)
      rw [hg0_eq]
  exact ⟨g, hg_mem, hfu, hu_lt, hu_mem, hcnt_eq, huniq⟩

lemma gate_and_other_of_drop {n : ℕ} (C : Circuit) (hMon : Monotone2 C) (g u : ℕ)
    (hg : g < C.size) (hu_mem : u ∈ inBoundUses n C g) (hu_cnt : (inBoundUses n C g).count u = 1)
    (a b : Fin n → Bool)
    (hau : wireVal C a u = true) (hag : wireVal C a (2 * n + g) = false)
    (hbg : wireVal C b (2 * n + g) = true) :
    ∃ w : ℕ, w < 2 * n + g ∧ w ≠ u ∧ w ∈ inBoundUses n C g ∧
      wireVal C a w = false ∧
      ∀ x : Fin n → Bool, wireVal C x (2 * n + g) = true → wireVal C x w = true := by
  set gt := C.gates.getD g ⟨GateOp.or, []⟩
  have hgt_mem : gt ∈ C.gates := by
    have : gt = C.gates[g]'hg := by
      simp [gt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg]
    rw [this]
    exact List.getElem_mem hg
  have hgt_mon := hMon gt hgt_mem
  have hu_lt : u < 2 * n + g := by
    unfold inBoundUses at hu_mem
    rw [List.mem_filter] at hu_mem
    exact of_decide_eq_true hu_mem.2
  cases hinp : gt.inputs with
  | nil =>
    unfold inBoundUses at hu_mem
    change u ∈ gt.inputs.filter (fun z => decide (z < 2 * n + g)) at hu_mem
    rw [hinp] at hu_mem
    simp at hu_mem
  | cons v1 rest =>
    cases rest with
    | nil =>
      unfold inBoundUses at hu_mem
      change u ∈ gt.inputs.filter (fun z => decide (z < 2 * n + g)) at hu_mem
      rw [hinp] at hu_mem
      simp only [List.filter_cons, List.filter_nil] at hu_mem
      by_cases hv1 : v1 < 2 * n + g
      · simp only [hv1, decide_true, ↓reduceIte, List.mem_singleton] at hu_mem
        subst hu_mem
        rw [wireVal_gate C a g hg] at hag
        change gt.op.eval (gt.inputs.map fun z => if z < 2 * n + g then wireVal C a z else false) = false at hag
        rw [hinp] at hag
        rcases hgt_mon.1 with hop | hop
        · rw [hop] at hag; simp [GateOp.eval, hv1, hau] at hag
        · rw [hop] at hag; simp [GateOp.eval, hv1, hau] at hag
      · simp [hv1] at hu_mem
    | cons v2 rest2 =>
      cases rest2 with
      | cons v3 rest3 =>
        have hlen := hgt_mon.2
        rw [hinp] at hlen
        simp at hlen
      | nil =>
        have hop : gt.op = GateOp.and := by
          rcases hgt_mon.1 with h | h
          · exact h
          · exfalso
            rw [wireVal_gate C a g hg] at hag
            change gt.op.eval (gt.inputs.map fun z => if z < 2 * n + g then wireVal C a z else false) = false at hag
            rw [h, hinp] at hag
            unfold inBoundUses at hu_mem
            change u ∈ gt.inputs.filter (fun z => decide (z < 2 * n + g)) at hu_mem
            rw [hinp, List.mem_filter] at hu_mem
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_mem
            rcases hu_mem.1 with rfl | rfl <;> simp [GateOp.eval, hu_lt, hau] at hag
        have heq_cases : (v1 = u ∧ v2 ≠ u) ∨ (v2 = u ∧ v1 ≠ u) := by
          unfold inBoundUses at hu_mem hu_cnt
          change u ∈ gt.inputs.filter (fun z => decide (z < 2 * n + g)) at hu_mem
          change (gt.inputs.filter (fun z => decide (z < 2 * n + g))).count u = 1 at hu_cnt
          rw [hinp] at hu_mem hu_cnt
          rw [List.mem_filter] at hu_mem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_mem
          rcases hu_mem.1 with rfl | rfl
          · left
            refine ⟨rfl, ?_⟩
            intro heq
            subst heq
            simp [hu_lt] at hu_cnt
          · right
            refine ⟨rfl, ?_⟩
            intro heq
            subst heq
            simp [hu_lt] at hu_cnt
        rcases heq_cases with ⟨rfl, hne⟩ | ⟨rfl, hne⟩
        · have hv2_lt : v2 < 2 * n + g := by
            by_contra hge
            rw [wireVal_gate C b g hg] at hbg
            change gt.op.eval (gt.inputs.map fun z => if z < 2 * n + g then wireVal C b z else false) = true at hbg
            rw [hop, hinp] at hbg
            simp [GateOp.eval, hge] at hbg
          have hv2_mem : v2 ∈ inBoundUses n C g := by
            unfold inBoundUses
            change v2 ∈ gt.inputs.filter (fun z => decide (z < 2 * n + g))
            rw [hinp, List.mem_filter]
            exact ⟨by simp, by simp [hv2_lt]⟩
          have haw : wireVal C a v2 = false := by
            rw [wireVal_gate C a g hg] at hag
            change gt.op.eval (gt.inputs.map fun z => if z < 2 * n + g then wireVal C a z else false) = false at hag
            rw [hop, hinp] at hag
            simp [GateOp.eval, hu_lt, hv2_lt, hau] at hag
            exact hag
          refine ⟨v2, hv2_lt, hne, hv2_mem, haw, ?_⟩
          intro x hx
          rw [wireVal_gate C x g hg] at hx
          change gt.op.eval (gt.inputs.map fun z => if z < 2 * n + g then wireVal C x z else false) = true at hx
          rw [hop, hinp] at hx
          simp [GateOp.eval, hu_lt, hv2_lt] at hx
          exact hx.2
        · have hv1_lt : v1 < 2 * n + g := by
            by_contra hge
            rw [wireVal_gate C b g hg] at hbg
            change gt.op.eval (gt.inputs.map fun z => if z < 2 * n + g then wireVal C b z else false) = true at hbg
            rw [hop, hinp] at hbg
            simp [GateOp.eval, hge] at hbg
          have hv1_mem : v1 ∈ inBoundUses n C g := by
            unfold inBoundUses
            change v1 ∈ gt.inputs.filter (fun z => decide (z < 2 * n + g))
            rw [hinp, List.mem_filter]
            exact ⟨by simp, by simp [hv1_lt]⟩
          have haw : wireVal C a v1 = false := by
            rw [wireVal_gate C a g hg] at hag
            change gt.op.eval (gt.inputs.map fun z => if z < 2 * n + g then wireVal C a z else false) = false at hag
            rw [hop, hinp] at hag
            simp [GateOp.eval, hu_lt, hv1_lt, hau] at hag
            exact hag
          refine ⟨v1, hv1_lt, hne, hv1_mem, haw, ?_⟩
          intro x hx
          rw [wireVal_gate C x g hg] at hx
          change gt.op.eval (gt.inputs.map fun z => if z < 2 * n + g then wireVal C x z else false) = true at hx
          rw [hop, hinp] at hx
          simp [GateOp.eval, hu_lt, hv1_lt] at hx
          exact hx.1

lemma gate_or_other_of_rise {n : ℕ} (C : Circuit) (hMon : Monotone2 C) (g u : ℕ)
    (hg : g < C.size) (hu_mem : u ∈ inBoundUses n C g) (hu_cnt : (inBoundUses n C g).count u = 1)
    (a : Fin n → Bool)
    (hau : wireVal C a u = false) (hag : wireVal C a (2 * n + g) = true) :
    ∃ w : ℕ, w < 2 * n + g ∧ w ≠ u ∧ w ∈ inBoundUses n C g ∧
      wireVal C a w = true ∧
      ∀ x : Fin n → Bool, wireVal C x w = true → wireVal C x (2 * n + g) = true := by
  set gt := C.gates.getD g ⟨GateOp.or, []⟩
  have hgt_mem : gt ∈ C.gates := by
    have : gt = C.gates[g]'hg := by
      simp [gt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg]
    rw [this]
    exact List.getElem_mem hg
  have hgt_mon := hMon gt hgt_mem
  have hu_lt : u < 2 * n + g := by
    unfold inBoundUses at hu_mem
    rw [List.mem_filter] at hu_mem
    exact of_decide_eq_true hu_mem.2
  cases hinp : gt.inputs with
  | nil =>
    unfold inBoundUses at hu_mem
    change u ∈ gt.inputs.filter (fun z => decide (z < 2 * n + g)) at hu_mem
    rw [hinp] at hu_mem
    simp at hu_mem
  | cons v1 rest =>
    cases rest with
    | nil =>
      unfold inBoundUses at hu_mem
      change u ∈ gt.inputs.filter (fun z => decide (z < 2 * n + g)) at hu_mem
      rw [hinp] at hu_mem
      simp only [List.filter_cons, List.filter_nil] at hu_mem
      by_cases hv1 : v1 < 2 * n + g
      · simp only [hv1, decide_true, ↓reduceIte, List.mem_singleton] at hu_mem
        subst hu_mem
        rw [wireVal_gate C a g hg] at hag
        change gt.op.eval (gt.inputs.map fun z => if z < 2 * n + g then wireVal C a z else false) = true at hag
        rw [hinp] at hag
        rcases hgt_mon.1 with hop | hop
        · rw [hop] at hag; simp [GateOp.eval, hv1, hau] at hag
        · rw [hop] at hag; simp [GateOp.eval, hv1, hau] at hag
      · simp [hv1] at hu_mem
    | cons v2 rest2 =>
      cases rest2 with
      | cons v3 rest3 =>
        have hlen := hgt_mon.2
        rw [hinp] at hlen
        simp at hlen
      | nil =>
        have hop : gt.op = GateOp.or := by
          rcases hgt_mon.1 with h | h
          · exfalso
            rw [wireVal_gate C a g hg] at hag
            change gt.op.eval (gt.inputs.map fun z => if z < 2 * n + g then wireVal C a z else false) = true at hag
            rw [h, hinp] at hag
            unfold inBoundUses at hu_mem
            change u ∈ gt.inputs.filter (fun z => decide (z < 2 * n + g)) at hu_mem
            rw [hinp, List.mem_filter] at hu_mem
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_mem
            rcases hu_mem.1 with rfl | rfl <;> simp [GateOp.eval, hu_lt, hau] at hag
          · exact h
        have heq_cases : (v1 = u ∧ v2 ≠ u) ∨ (v2 = u ∧ v1 ≠ u) := by
          unfold inBoundUses at hu_mem hu_cnt
          change u ∈ gt.inputs.filter (fun z => decide (z < 2 * n + g)) at hu_mem
          change (gt.inputs.filter (fun z => decide (z < 2 * n + g))).count u = 1 at hu_cnt
          rw [hinp] at hu_mem hu_cnt
          rw [List.mem_filter] at hu_mem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_mem
          rcases hu_mem.1 with rfl | rfl
          · left
            refine ⟨rfl, ?_⟩
            intro heq
            subst heq
            simp [hu_lt] at hu_cnt
          · right
            refine ⟨rfl, ?_⟩
            intro heq
            subst heq
            simp [hu_lt] at hu_cnt
        rcases heq_cases with ⟨rfl, hne⟩ | ⟨rfl, hne⟩
        · have hv2_lt : v2 < 2 * n + g := by
            by_contra hge
            rw [wireVal_gate C a g hg] at hag
            change gt.op.eval (gt.inputs.map fun z => if z < 2 * n + g then wireVal C a z else false) = true at hag
            rw [hop, hinp] at hag
            simp [GateOp.eval, hu_lt, hau, hge] at hag
          have hv2_mem : v2 ∈ inBoundUses n C g := by
            unfold inBoundUses
            change v2 ∈ gt.inputs.filter (fun z => decide (z < 2 * n + g))
            rw [hinp, List.mem_filter]
            exact ⟨by simp, by simp [hv2_lt]⟩
          have haw : wireVal C a v2 = true := by
            rw [wireVal_gate C a g hg] at hag
            change gt.op.eval (gt.inputs.map fun z => if z < 2 * n + g then wireVal C a z else false) = true at hag
            rw [hop, hinp] at hag
            simp [GateOp.eval, hu_lt, hv2_lt, hau] at hag
            exact hag
          refine ⟨v2, hv2_lt, hne, hv2_mem, haw, ?_⟩
          intro x hx
          rw [wireVal_gate C x g hg]
          change gt.op.eval (gt.inputs.map fun z => if z < 2 * n + g then wireVal C x z else false) = true
          rw [hop, hinp]
          simp [GateOp.eval, hu_lt, hv2_lt, hx]
        · have hv1_lt : v1 < 2 * n + g := by
            by_contra hge
            rw [wireVal_gate C a g hg] at hag
            change gt.op.eval (gt.inputs.map fun z => if z < 2 * n + g then wireVal C a z else false) = true at hag
            rw [hop, hinp] at hag
            simp [GateOp.eval, hu_lt, hau, hge] at hag
          have hv1_mem : v1 ∈ inBoundUses n C g := by
            unfold inBoundUses
            change v1 ∈ gt.inputs.filter (fun z => decide (z < 2 * n + g))
            rw [hinp, List.mem_filter]
            exact ⟨by simp, by simp [hv1_lt]⟩
          have haw : wireVal C a v1 = true := by
            rw [wireVal_gate C a g hg] at hag
            change gt.op.eval (gt.inputs.map fun z => if z < 2 * n + g then wireVal C a z else false) = true at hag
            rw [hop, hinp] at hag
            simp [GateOp.eval, hu_lt, hv1_lt, hau] at hag
            exact hag
          refine ⟨v1, hv1_lt, hne, hv1_mem, haw, ?_⟩
          intro x hx
          rw [wireVal_gate C x g hg]
          change gt.op.eval (gt.inputs.map fun z => if z < 2 * n + g then wireVal C x z else false) = true
          rw [hop, hinp]
          simp [GateOp.eval, hu_lt, hv1_lt, hx]

def PosInv (n : ℕ) (C : Circuit) (k : Fin n) (cur : ℕ) (pref : List ℕ) : Prop :=
  cur < 2 * n + C.size ∧
  (∀ v ∈ pref, v < cur ∧ outdeg n C v = 1 ∧ (firstUser n C v ∈ pref ∨ firstUser n C v = cur) ∧
    wireVal C (unitVec k) v = true ∧ (∀ m : Fin n, m ≠ k → wireVal C (unitVec m) v = false)) ∧
  (k.val ∈ pref ∨ k.val = cur) ∧
  wireVal C (unitVec k) cur = true ∧
  (∀ m : Fin n, m ≠ k → wireVal C (unitVec m) cur = false)

def PosTypeF (n : ℕ) (C : Circuit) (i j : ℕ) (k : Fin n) (e : ℕ) : Prop :=
  2 * n ≤ e ∧ e < 2 * n + C.size ∧ e ≠ i ∧ e ≠ j ∧ 2 ≤ outdeg n C e ∧
  wireVal C (unitVec k) e = true ∧ (∀ m : Fin n, m ≠ k → wireVal C (unitVec m) e = false)

def PosTypeA (n : ℕ) (C : Circuit) (k : Fin n) : Prop :=
  ∃ (a w : ℕ) (pref : List ℕ),
    w < a ∧
    (∀ v ∈ pref, ∀ m : Fin n, m ≠ k → wireVal C (unitVec m) v = false) ∧
    wireVal C (unitVec k) w = false ∧
    (∀ m : Fin n, m ≠ k → wireVal C (unitVec m) w = true) ∧
    (∀ m : Fin n, m ≠ k → wireVal C (pairVec k m) a = true) ∧
    (∀ x : Fin n → Bool, wireVal C x a = true → wireVal C x w = true) ∧
    (∀ m : Fin n, m ≠ k → ∀ u : ℕ, u < a → u ∉ pref →
      wireVal C (pairVec k m) u = true → wireVal C (unitVec m) u = true)

lemma lit_anti_mono {n : ℕ} (C : Circuit) (k m : Fin n) (u : ℕ) (hu : u < 2 * n) (hne : u ≠ k.val) :
    wireVal C (pairVec k m) u = true → wireVal C (unitVec m) u = true := by
  intro hwa
  by_cases hlt : u < n
  · rw [wireVal_pos_lit C (pairVec k m) ⟨u, hlt⟩] at hwa
    rw [wireVal_pos_lit C (unitVec m) ⟨u, hlt⟩]
    simp only [pairVec, unitVec, decide_eq_true_eq] at hwa ⊢
    rcases hwa with heq | heq
    · exfalso; exact hne (congrArg Fin.val heq)
    · exact heq
  · set r := u - n
    have hr : r < n := by omega
    have hu_eq : u = n + r := by omega
    rw [hu_eq] at hwa ⊢
    rw [wireVal_neg_lit C (pairVec k m) ⟨r, hr⟩] at hwa
    rw [wireVal_neg_lit C (unitVec m) ⟨r, hr⟩]
    simp only [pairVec, unitVec, Bool.not_eq_true', decide_eq_false_iff_not, not_or] at hwa ⊢
    exact hwa.2

lemma lit_mono {n : ℕ} (C : Circuit) (k m : Fin n) (u : ℕ) (hu : u < 2 * n) (hne : u ≠ n + k.val) :
    wireVal C (unitVec m) u = true → wireVal C (pairVec k m) u = true := by
  intro hwa
  by_cases hlt : u < n
  · rw [wireVal_pos_lit C (unitVec m) ⟨u, hlt⟩] at hwa
    rw [wireVal_pos_lit C (pairVec k m) ⟨u, hlt⟩]
    simp only [unitVec, pairVec, decide_eq_true_eq] at hwa ⊢
    exact Or.inr hwa
  · set r := u - n
    have hr : r < n := by omega
    have hu_eq : u = n + r := by omega
    rw [hu_eq] at hne hwa ⊢
    rw [wireVal_neg_lit C (unitVec m) ⟨r, hr⟩] at hwa
    rw [wireVal_neg_lit C (pairVec k m) ⟨r, hr⟩]
    simp only [unitVec, pairVec, Bool.not_eq_true', decide_eq_false_iff_not, not_or] at hwa ⊢
    refine ⟨?_, hwa⟩
    intro heq
    have hv := congrArg Fin.val heq
    dsimp only at hv
    omega

lemma posInv_sep {n : ℕ} (C : Circuit) (hMon : Monotone2 C) (i j : ℕ) (hComp : Computes n C i j)
    (k : Fin n) (cur : ℕ) (pref : List ℕ) (hinv : PosInv n C k cur pref)
    (h1 : outdeg n C cur = 1) (m : Fin n) (hmk : m ≠ k) :
    wireVal C (pairVec k m) (firstUser n C cur) = true ∧
    wireVal C (unitVec m) (firstUser n C cur) = false := by
  obtain ⟨g0, hg0, hfu, _, _, _, huniq0⟩ := firstUser_spec n C cur h1
  by_contra hnot
  have hdir : wireVal C (pairVec k m) (firstUser n C cur) = true →
      wireVal C (unitVec m) (firstUser n C cur) = true := by
    cases hpa : wireVal C (pairVec k m) (firstUser n C cur) <;>
    cases hum : wireVal C (unitVec m) (firstUser n C cur)
    · intro h; exact Bool.false_ne_true h |>.elim
    · intro _; rfl
    · exfalso; exact hnot ⟨hpa, hum⟩
    · intro _; rfl
  have hbar : ∀ w : ℕ, w ∉ cur :: pref →
      wireVal C (pairVec k m) w = true → wireVal C (unitVec m) w = true := by
    apply monotone_of_barrier C hMon (pairVec k m) (unitVec m) (fun w => w ∉ cur :: pref)
    · intro u hu hnotmem hwa
      have hne : u ≠ k.val := by
        intro heq
        apply hnotmem
        rcases hinv.2.2.1 with hmem | hcur
        · exact List.mem_cons_of_mem cur (heq ▸ hmem)
        · exact heq ▸ hcur ▸ List.mem_cons_self ..
      exact lit_anti_mono C k m u hu hne hwa
    · intro g hg hnotmem
      by_cases heq : 2 * n + g = firstUser n C cur
      · left; rw [heq]; exact hdir
      · right
        intro u hu_mem hu_in
        rw [List.mem_cons] at hu_in
        rcases hu_in with hu_cur | hu_pref
        · rw [hu_cur] at hu_mem
          have hg_eq := huniq0 g hg hu_mem
          exact heq (by rw [hfu, hg_eq])
        · obtain ⟨_, hv1, hv_fu, _, _⟩ := hinv.2.1 u hu_pref
          obtain ⟨gv, _, hgv_fu, _, _, _, hgv_uniq⟩ := firstUser_spec n C u hv1
          have hg_eq := hgv_uniq g hg hu_mem
          have h2 : 2 * n + g = firstUser n C u := by rw [hgv_fu, hg_eq]
          apply hnotmem
          rw [h2]
          rcases hv_fu with h1' | h2'
          · exact List.mem_cons_of_mem cur h1'
          · rw [h2']; exact List.mem_cons_self ..
  have hi_not : i ∉ cur :: pref := by
    intro hi_in
    have hi_true : wireVal C (unitVec k) i = true := by
      rw [List.mem_cons] at hi_in
      rcases hi_in with rfl | hi_pref
      · exact hinv.2.2.2.1
      · exact (hinv.2.1 i hi_pref).2.2.2.1
    have hi_false : wireVal C (unitVec k) i = false := by
      rw [hComp.1, count_true_ofFn_unitVec]
      decide
    rw [hi_false] at hi_true
    exact Bool.false_ne_true hi_true
  have hpa : wireVal C (pairVec k m) i = true := by
    rw [hComp.1, count_true_ofFn_pairVec k m (Ne.symm hmk)]
    decide
  have hum : wireVal C (unitVec m) i = false := by
    rw [hComp.1, count_true_ofFn_unitVec]
    decide
  have hcontra := hbar i hi_not hpa
  rw [hum] at hcontra
  exact Bool.false_ne_true hcontra

lemma posInv_anti_mono_lt {n : ℕ} (C : Circuit) (hMon : Monotone2 C)
    (k : Fin n) (cur : ℕ) (pref : List ℕ) (hinv : PosInv n C k cur pref)
    (h1 : outdeg n C cur = 1) (m : Fin n) :
    ∀ u : ℕ, u < firstUser n C cur → u ∉ cur :: pref →
      wireVal C (pairVec k m) u = true → wireVal C (unitVec m) u = true := by
  obtain ⟨g0, _, hfu, _, _, _, huniq0⟩ := firstUser_spec n C cur h1
  intro u hu_lt hu_not
  have hbar : ∀ w : ℕ, (w < firstUser n C cur ∧ w ∉ cur :: pref) →
      wireVal C (pairVec k m) w = true → wireVal C (unitVec m) w = true := by
    apply monotone_of_barrier C hMon (pairVec k m) (unitVec m)
      (fun w => w < firstUser n C cur ∧ w ∉ cur :: pref)
    · intro z hz hS hwa
      have hne : z ≠ k.val := by
        intro heq
        apply hS.2
        rcases hinv.2.2.1 with hmem | hcur
        · exact List.mem_cons_of_mem cur (heq ▸ hmem)
        · exact heq ▸ hcur ▸ List.mem_cons_self ..
      exact lit_anti_mono C k m z hz hne hwa
    · intro g hg hS
      right
      intro z hz_mem
      have hz_lt_g : z < 2 * n + g := by
        unfold inBoundUses at hz_mem
        rw [List.mem_filter] at hz_mem
        exact of_decide_eq_true hz_mem.2
      refine ⟨by omega, ?_⟩
      intro hz_in
      rw [List.mem_cons] at hz_in
      rcases hz_in with hz_cur | hz_pref
      · rw [hz_cur] at hz_mem
        have hg_eq := huniq0 g hg hz_mem
        have : 2 * n + g = firstUser n C cur := by rw [hfu, hg_eq]
        omega
      · obtain ⟨_, hv1, hv_fu, _, _⟩ := hinv.2.1 z hz_pref
        obtain ⟨gv, _, hgv_fu, _, _, _, hgv_uniq⟩ := firstUser_spec n C z hv1
        have hg_eq := hgv_uniq g hg hz_mem
        have h2 : 2 * n + g = firstUser n C z := by rw [hgv_fu, hg_eq]
        apply hS.2
        rw [h2]
        rcases hv_fu with h1' | h2'
        · exact List.mem_cons_of_mem cur h1'
        · rw [h2']; exact List.mem_cons_self ..
  exact hbar u ⟨hu_lt, hu_not⟩

lemma posChain_exists {n : ℕ} (hn : 3 ≤ n) (C : Circuit) (hMon : Monotone2 C) (i j : ℕ)
    (hComp : Computes n C i j)
    (hMin : ∀ C' : Circuit, Monotone2 C' → (∃ i' j', Computes n C' i' j') → C.size ≤ C'.size)
    (k : Fin n) :
    ∀ d cur : ℕ, ∀ pref : List ℕ, 2 * n + C.size - cur = d →
      PosInv n C k cur pref → 1 ≤ outdeg n C cur → (2 * n ≤ cur ∨ outdeg n C cur = 1) →
      (∃ e : ℕ, PosTypeF n C i j k e) ∨ PosTypeA n C k := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro cur pref hd hinv hpos hstart
    by_cases h1 : outdeg n C cur = 1
    · obtain ⟨g0, hg0, hfu, hcur_lt, hu_mem, hu_cnt, _⟩ := firstUser_spec n C cur h1
      set nxt := firstUser n C cur
      have hsep : ∀ m : Fin n, m ≠ k →
          wireVal C (pairVec k m) nxt = true ∧ wireVal C (unitVec m) nxt = false :=
        posInv_sep C hMon i j hComp k cur pref hinv h1
      by_cases hnxt_val : wireVal C (unitVec k) nxt = true
      · have hinv' : PosInv n C k nxt (cur :: pref) := by
          refine ⟨by omega, ?_, ?_, hnxt_val, fun m hmk => (hsep m hmk).2⟩
          · intro v hv
            rw [List.mem_cons] at hv
            rcases hv with rfl | hv_pref
            · exact ⟨by omega, h1, Or.inr rfl, hinv.2.2.2.1, hinv.2.2.2.2⟩
            · obtain ⟨hv_lt, hv1, hv_fu, hv_tk, hv_fm⟩ := hinv.2.1 v hv_pref
              refine ⟨by omega, hv1, ?_, hv_tk, hv_fm⟩
              rcases hv_fu with h1' | h2'
              · exact Or.inl (List.mem_cons_of_mem cur h1')
              · exact Or.inl (h2' ▸ List.mem_cons_self ..)
          · rcases hinv.2.2.1 with hmem | hcur
            · exact Or.inl (List.mem_cons_of_mem cur hmem)
            · exact Or.inl (hcur ▸ List.mem_cons_self ..)
        have hnxt_ni : nxt ≠ i := by
          intro heq
          have hi_f : wireVal C (unitVec k) i = false := by
            rw [hComp.1, count_true_ofFn_unitVec]; decide
          rw [heq, hi_f] at hnxt_val
          exact Bool.false_ne_true hnxt_val
        have hnxt_nj : nxt ≠ j := by
          intro heq
          obtain ⟨m0, hkm0⟩ := exists_ne_fin (by omega) k
          have hj_t : wireVal C (unitVec m0) j = true := by
            rw [hComp.2, count_true_ofFn_unitVec]; decide
          have hnm := (hsep m0 (Ne.symm hkm0)).2
          rw [heq, hj_t] at hnm
          exact Bool.false_ne_true hnm.symm
        have hpos' : 1 ≤ outdeg n C nxt := by
          rw [show nxt = 2 * n + g0 from hfu]
          exact outdeg_ge_one_of_min C hMon i j hComp hMin g0 hg0 (hfu ▸ hnxt_ni) (hfu ▸ hnxt_nj)
        have hd' : 2 * n + C.size - nxt < d := by
          have := hinv.1
          omega
        exact ih (2 * n + C.size - nxt) hd' nxt (cur :: pref) rfl hinv' hpos' (Or.inl (by omega))
      · right
        have hnxt_f : wireVal C (unitVec k) nxt = false := Bool.eq_false_iff.mpr hnxt_val
        obtain ⟨m0, hkm0⟩ := exists_ne_fin (by omega) k
        have hm0_t : wireVal C (pairVec k m0) (2 * n + g0) = true := hfu ▸ (hsep m0 (Ne.symm hkm0)).1
        obtain ⟨w, hw_lt, hw_ne, hw_mem, hw_k, hw_imp⟩ :=
          gate_and_other_of_drop C hMon g0 cur hg0 hu_mem hu_cnt (unitVec k) (pairVec k m0)
            hinv.2.2.2.1 (hfu ▸ hnxt_f) hm0_t
        have hanti := posInv_anti_mono_lt C hMon k cur pref hinv h1
        have hw_not : w ∉ cur :: pref := by
          intro hw_in
          rw [List.mem_cons] at hw_in
          rcases hw_in with rfl | hw_pref
          · exact hw_ne rfl
          · obtain ⟨hw_lt_cur, hw1, hw_fu, _, _⟩ := hinv.2.1 w hw_pref
            obtain ⟨gw, _, hgw_fu, _, _, _, hgw_uniq⟩ := firstUser_spec n C w hw1
            have hg_eq := hgw_uniq g0 hg0 hw_mem
            have hfu_eq : firstUser n C w = nxt := by rw [hgw_fu, ← hg_eq, hfu]
            rw [hfu_eq] at hw_fu
            rcases hw_fu with h1' | h2'
            · have := (hinv.2.1 nxt h1').1
              omega
            · omega
        have hw_lt_nxt : w < firstUser n C cur := by omega
        refine ⟨nxt, w, cur :: pref, hw_lt_nxt, ?_, hw_k, ?_, fun m hmk => (hsep m hmk).1,
          fun x hx => hw_imp x (hfu ▸ hx), fun m _ => hanti m⟩
        · intro v hv m hmk
          rw [List.mem_cons] at hv
          rcases hv with rfl | hv_pref
          · exact hinv.2.2.2.2 m hmk
          · exact (hinv.2.1 v hv_pref).2.2.2.2 m hmk
        · intro m hmk
          have hp_nxt : wireVal C (pairVec k m) nxt = true := (hsep m hmk).1
          have hp_w : wireVal C (pairVec k m) w = true := hw_imp (pairVec k m) (hfu ▸ hp_nxt)
          exact hanti m w hw_lt_nxt hw_not hp_w
    · left
      have hge2 : 2 ≤ outdeg n C cur := by omega
      have hge2n : 2 * n ≤ cur := by
        rcases hstart with h | h
        · exact h
        · omega
      have hni : cur ≠ i := by
        intro heq
        have hi_f : wireVal C (unitVec k) i = false := by
          rw [hComp.1, count_true_ofFn_unitVec]; decide
        have hk_t := hinv.2.2.2.1
        rw [heq, hi_f] at hk_t
        exact Bool.false_ne_true hk_t
      have hnj : cur ≠ j := by
        intro heq
        obtain ⟨m0, hkm0⟩ := exists_ne_fin (by omega) k
        have hj_t : wireVal C (unitVec m0) j = true := by
          rw [hComp.2, count_true_ofFn_unitVec]; decide
        have hm_f := hinv.2.2.2.2 m0 (Ne.symm hkm0)
        rw [heq, hj_t] at hm_f
        exact Bool.false_ne_true hm_f.symm
      exact ⟨cur, hge2n, hinv.1, hni, hnj, hge2, hinv.2.2.2.1, hinv.2.2.2.2⟩

lemma pairVec_comm {n : ℕ} (k1 k2 : Fin n) : pairVec k1 k2 = pairVec k2 k1 := by
  funext t
  simp [pairVec, or_comm]

lemma pos_typeA_unique {n : ℕ} (hn : 3 ≤ n) (C : Circuit) (k1 k2 : Fin n)
    (h1 : PosTypeA n C k1) (h2 : PosTypeA n C k2) : k1 = k2 := by
  by_contra hne
  rcases h1 with ⟨a1, w1, pref1, hw1_lt, hpref1, hw1_k, hw1_m, ha1_p, ha1_imp, hanti1⟩
  rcases h2 with ⟨a2, w2, pref2, hw2_lt, hpref2, hw2_k, hw2_m, ha2_p, ha2_imp, hanti2⟩
  rcases le_total a1 a2 with hle | hle
  · by_cases hmem : w1 ∈ pref2
    · obtain ⟨m, hm1, hm2⟩ := exists_third_fin hn k1 k2
      have hf := hpref2 w1 hmem m hm2
      have ht := hw1_m m hm1
      rw [hf] at ht
      exact Bool.false_ne_true ht
    · have hp_a1 : wireVal C (pairVec k1 k2) a1 = true := ha1_p k2 (Ne.symm hne)
      have hp_w1 : wireVal C (pairVec k2 k1) w1 = true := by
        rw [pairVec_comm]
        exact ha1_imp (pairVec k1 k2) hp_a1
      have ht : wireVal C (unitVec k1) w1 = true := hanti2 k1 hne w1 (by omega) hmem hp_w1
      rw [hw1_k] at ht
      exact Bool.false_ne_true ht
  · by_cases hmem : w2 ∈ pref1
    · obtain ⟨m, hm1, hm2⟩ := exists_third_fin hn k1 k2
      have hf := hpref1 w2 hmem m hm1
      have ht := hw2_m m hm2
      rw [hf] at ht
      exact Bool.false_ne_true ht
    · have hp_a2 : wireVal C (pairVec k2 k1) a2 = true := ha2_p k1 hne
      have hp_w2 : wireVal C (pairVec k1 k2) w2 = true := by
        rw [pairVec_comm]
        exact ha2_imp (pairVec k2 k1) hp_a2
      have ht : wireVal C (unitVec k2) w2 = true := hanti1 k2 (Ne.symm hne) w2 (by omega) hmem hp_w2
      rw [hw2_k] at ht
      exact Bool.false_ne_true ht

def NegInv (n : ℕ) (C : Circuit) (k : Fin n) (cur : ℕ) (pref : List ℕ) : Prop :=
  cur < 2 * n + C.size ∧
  (∀ v ∈ pref, v < cur ∧ outdeg n C v = 1 ∧ (firstUser n C v ∈ pref ∨ firstUser n C v = cur) ∧
    wireVal C (unitVec k) v = false ∧ (∀ m : Fin n, m ≠ k → wireVal C (unitVec m) v = true)) ∧
  (n + k.val ∈ pref ∨ n + k.val = cur) ∧
  wireVal C (unitVec k) cur = false ∧
  (∀ m : Fin n, m ≠ k → wireVal C (unitVec m) cur = true)

def NegTypeF (n : ℕ) (C : Circuit) (i j : ℕ) (k : Fin n) (e : ℕ) : Prop :=
  2 * n ≤ e ∧ e < 2 * n + C.size ∧ e ≠ i ∧ e ≠ j ∧ 2 ≤ outdeg n C e ∧
  wireVal C (unitVec k) e = false ∧ (∀ m : Fin n, m ≠ k → wireVal C (unitVec m) e = true)

def NegTypeO (n : ℕ) (C : Circuit) (k : Fin n) : Prop :=
  ∃ (a w : ℕ) (pref : List ℕ),
    w < a ∧
    (∀ v ∈ pref, ∀ m : Fin n, m ≠ k → wireVal C (unitVec m) v = true) ∧
    wireVal C (unitVec k) w = true ∧
    (∀ m : Fin n, m ≠ k → wireVal C (unitVec m) w = false) ∧
    (∀ m : Fin n, m ≠ k → wireVal C (pairVec k m) a = false) ∧
    (∀ x : Fin n → Bool, wireVal C x w = true → wireVal C x a = true) ∧
    (∀ m : Fin n, m ≠ k → ∀ u : ℕ, u < a → u ∉ pref →
      wireVal C (unitVec m) u = true → wireVal C (pairVec k m) u = true)

lemma negInv_sep {n : ℕ} (C : Circuit) (hMon : Monotone2 C) (i j : ℕ) (hComp : Computes n C i j)
    (k : Fin n) (cur : ℕ) (pref : List ℕ) (hinv : NegInv n C k cur pref)
    (h1 : outdeg n C cur = 1) (m : Fin n) (hmk : m ≠ k) :
    wireVal C (unitVec m) (firstUser n C cur) = true ∧
    wireVal C (pairVec k m) (firstUser n C cur) = false := by
  obtain ⟨g0, hg0, hfu, _, _, _, huniq0⟩ := firstUser_spec n C cur h1
  by_contra hnot
  have hdir : wireVal C (unitVec m) (firstUser n C cur) = true →
      wireVal C (pairVec k m) (firstUser n C cur) = true := by
    cases hum : wireVal C (unitVec m) (firstUser n C cur) <;>
    cases hpa : wireVal C (pairVec k m) (firstUser n C cur)
    · intro h; exact Bool.false_ne_true h |>.elim
    · intro _; rfl
    · exfalso; exact hnot ⟨hum, hpa⟩
    · intro _; rfl
  have hbar : ∀ w : ℕ, w ∉ cur :: pref →
      wireVal C (unitVec m) w = true → wireVal C (pairVec k m) w = true := by
    apply monotone_of_barrier C hMon (unitVec m) (pairVec k m) (fun w => w ∉ cur :: pref)
    · intro u hu hnotmem hwa
      have hne : u ≠ n + k.val := by
        intro heq
        apply hnotmem
        rcases hinv.2.2.1 with hmem | hcur
        · exact List.mem_cons_of_mem cur (heq ▸ hmem)
        · exact heq ▸ hcur ▸ List.mem_cons_self ..
      exact lit_mono C k m u hu hne hwa
    · intro g hg hnotmem
      by_cases heq : 2 * n + g = firstUser n C cur
      · left; rw [heq]; exact hdir
      · right
        intro u hu_mem hu_in
        rw [List.mem_cons] at hu_in
        rcases hu_in with hu_cur | hu_pref
        · rw [hu_cur] at hu_mem
          have hg_eq := huniq0 g hg hu_mem
          exact heq (by rw [hfu, hg_eq])
        · obtain ⟨_, hv1, hv_fu, _, _⟩ := hinv.2.1 u hu_pref
          obtain ⟨gv, _, hgv_fu, _, _, _, hgv_uniq⟩ := firstUser_spec n C u hv1
          have hg_eq := hgv_uniq g hg hu_mem
          have h2 : 2 * n + g = firstUser n C u := by rw [hgv_fu, hg_eq]
          apply hnotmem
          rw [h2]
          rcases hv_fu with h1' | h2'
          · exact List.mem_cons_of_mem cur h1'
          · rw [h2']; exact List.mem_cons_self ..
  have hj_not : j ∉ cur :: pref := by
    intro hj_in
    have hj_false : wireVal C (unitVec k) j = false := by
      rw [List.mem_cons] at hj_in
      rcases hj_in with rfl | hj_pref
      · exact hinv.2.2.2.1
      · exact (hinv.2.1 j hj_pref).2.2.2.1
    have hj_true : wireVal C (unitVec k) j = true := by
      rw [hComp.2, count_true_ofFn_unitVec]
      decide
    rw [hj_true] at hj_false
    exact Bool.false_ne_true hj_false.symm
  have hum : wireVal C (unitVec m) j = true := by
    rw [hComp.2, count_true_ofFn_unitVec]
    decide
  have hpa : wireVal C (pairVec k m) j = false := by
    rw [hComp.2, count_true_ofFn_pairVec k m (Ne.symm hmk)]
    decide
  have hcontra := hbar j hj_not hum
  rw [hpa] at hcontra
  exact Bool.false_ne_true hcontra

lemma negInv_mono_lt {n : ℕ} (C : Circuit) (hMon : Monotone2 C)
    (k : Fin n) (cur : ℕ) (pref : List ℕ) (hinv : NegInv n C k cur pref)
    (h1 : outdeg n C cur = 1) (m : Fin n) :
    ∀ u : ℕ, u < firstUser n C cur → u ∉ cur :: pref →
      wireVal C (unitVec m) u = true → wireVal C (pairVec k m) u = true := by
  obtain ⟨g0, _, hfu, _, _, _, huniq0⟩ := firstUser_spec n C cur h1
  intro u hu_lt hu_not
  have hbar : ∀ w : ℕ, (w < firstUser n C cur ∧ w ∉ cur :: pref) →
      wireVal C (unitVec m) w = true → wireVal C (pairVec k m) w = true := by
    apply monotone_of_barrier C hMon (unitVec m) (pairVec k m)
      (fun w => w < firstUser n C cur ∧ w ∉ cur :: pref)
    · intro z hz hS hwa
      have hne : z ≠ n + k.val := by
        intro heq
        apply hS.2
        rcases hinv.2.2.1 with hmem | hcur
        · exact List.mem_cons_of_mem cur (heq ▸ hmem)
        · exact heq ▸ hcur ▸ List.mem_cons_self ..
      exact lit_mono C k m z hz hne hwa
    · intro g hg hS
      right
      intro z hz_mem
      have hz_lt_g : z < 2 * n + g := by
        unfold inBoundUses at hz_mem
        rw [List.mem_filter] at hz_mem
        exact of_decide_eq_true hz_mem.2
      refine ⟨by omega, ?_⟩
      intro hz_in
      rw [List.mem_cons] at hz_in
      rcases hz_in with hz_cur | hz_pref
      · rw [hz_cur] at hz_mem
        have hg_eq := huniq0 g hg hz_mem
        have : 2 * n + g = firstUser n C cur := by rw [hfu, hg_eq]
        omega
      · obtain ⟨_, hv1, hv_fu, _, _⟩ := hinv.2.1 z hz_pref
        obtain ⟨gv, _, hgv_fu, _, _, _, hgv_uniq⟩ := firstUser_spec n C z hv1
        have hg_eq := hgv_uniq g hg hz_mem
        have h2 : 2 * n + g = firstUser n C z := by rw [hgv_fu, hg_eq]
        apply hS.2
        rw [h2]
        rcases hv_fu with h1' | h2'
        · exact List.mem_cons_of_mem cur h1'
        · rw [h2']; exact List.mem_cons_self ..
  exact hbar u ⟨hu_lt, hu_not⟩

lemma negChain_exists {n : ℕ} (hn : 3 ≤ n) (C : Circuit) (hMon : Monotone2 C) (i j : ℕ)
    (hComp : Computes n C i j)
    (hMin : ∀ C' : Circuit, Monotone2 C' → (∃ i' j', Computes n C' i' j') → C.size ≤ C'.size)
    (k : Fin n) :
    ∀ d cur : ℕ, ∀ pref : List ℕ, 2 * n + C.size - cur = d →
      NegInv n C k cur pref → 1 ≤ outdeg n C cur → (2 * n ≤ cur ∨ outdeg n C cur = 1) →
      (∃ e : ℕ, NegTypeF n C i j k e) ∨ NegTypeO n C k := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro cur pref hd hinv hpos hstart
    by_cases h1 : outdeg n C cur = 1
    · obtain ⟨g0, hg0, hfu, hcur_lt, hu_mem, hu_cnt, _⟩ := firstUser_spec n C cur h1
      set nxt := firstUser n C cur
      have hsep : ∀ m : Fin n, m ≠ k →
          wireVal C (unitVec m) nxt = true ∧ wireVal C (pairVec k m) nxt = false :=
        negInv_sep C hMon i j hComp k cur pref hinv h1
      by_cases hnxt_val : wireVal C (unitVec k) nxt = false
      · have hinv' : NegInv n C k nxt (cur :: pref) := by
          refine ⟨by omega, ?_, ?_, hnxt_val, fun m hmk => (hsep m hmk).1⟩
          · intro v hv
            rw [List.mem_cons] at hv
            rcases hv with rfl | hv_pref
            · exact ⟨by omega, h1, Or.inr rfl, hinv.2.2.2.1, hinv.2.2.2.2⟩
            · obtain ⟨hv_lt, hv1, hv_fu, hv_fk, hv_tm⟩ := hinv.2.1 v hv_pref
              refine ⟨by omega, hv1, ?_, hv_fk, hv_tm⟩
              rcases hv_fu with h1' | h2'
              · exact Or.inl (List.mem_cons_of_mem cur h1')
              · exact Or.inl (h2' ▸ List.mem_cons_self ..)
          · rcases hinv.2.2.1 with hmem | hcur
            · exact Or.inl (List.mem_cons_of_mem cur hmem)
            · exact Or.inl (hcur ▸ List.mem_cons_self ..)
        have hnxt_ni : nxt ≠ i := by
          intro heq
          obtain ⟨m0, hkm0⟩ := exists_ne_fin (by omega) k
          have hi_f : wireVal C (unitVec m0) i = false := by
            rw [hComp.1, count_true_ofFn_unitVec]; decide
          have hnm := (hsep m0 (Ne.symm hkm0)).1
          rw [heq, hi_f] at hnm
          exact Bool.false_ne_true hnm
        have hnxt_nj : nxt ≠ j := by
          intro heq
          have hj_t : wireVal C (unitVec k) j = true := by
            rw [hComp.2, count_true_ofFn_unitVec]; decide
          rw [heq, hj_t] at hnxt_val
          exact Bool.false_ne_true hnxt_val.symm
        have hpos' : 1 ≤ outdeg n C nxt := by
          rw [show nxt = 2 * n + g0 from hfu]
          exact outdeg_ge_one_of_min C hMon i j hComp hMin g0 hg0 (hfu ▸ hnxt_ni) (hfu ▸ hnxt_nj)
        have hd' : 2 * n + C.size - nxt < d := by
          have := hinv.1
          omega
        exact ih (2 * n + C.size - nxt) hd' nxt (cur :: pref) rfl hinv' hpos' (Or.inl (by omega))
      · right
        have hnxt_t : wireVal C (unitVec k) nxt = true := Bool.eq_true_of_not_eq_false hnxt_val
        obtain ⟨w, hw_lt, hw_ne, hw_mem, hw_k, hw_imp⟩ :=
          gate_or_other_of_rise C hMon g0 cur hg0 hu_mem hu_cnt (unitVec k)
            hinv.2.2.2.1 (hfu ▸ hnxt_t)
        have hmono := negInv_mono_lt C hMon k cur pref hinv h1
        have hw_not : w ∉ cur :: pref := by
          intro hw_in
          rw [List.mem_cons] at hw_in
          rcases hw_in with rfl | hw_pref
          · exact hw_ne rfl
          · obtain ⟨hw_lt_cur, hw1, hw_fu, _, _⟩ := hinv.2.1 w hw_pref
            obtain ⟨gw, _, hgw_fu, _, _, _, hgw_uniq⟩ := firstUser_spec n C w hw1
            have hg_eq := hgw_uniq g0 hg0 hw_mem
            have hfu_eq : firstUser n C w = nxt := by rw [hgw_fu, ← hg_eq, hfu]
            rw [hfu_eq] at hw_fu
            rcases hw_fu with h1' | h2'
            · have := (hinv.2.1 nxt h1').1
              omega
            · omega
        have hw_lt_nxt : w < firstUser n C cur := by omega
        refine ⟨nxt, w, cur :: pref, hw_lt_nxt, ?_, hw_k, ?_, fun m hmk => (hsep m hmk).2,
          fun x hx => hfu.symm ▸ hw_imp x hx, fun m _ => hmono m⟩
        · intro v hv m hmk
          rw [List.mem_cons] at hv
          rcases hv with rfl | hv_pref
          · exact hinv.2.2.2.2 m hmk
          · exact (hinv.2.1 v hv_pref).2.2.2.2 m hmk
        · intro m hmk
          cases hwm : wireVal C (unitVec m) w
          · rfl
          · exfalso
            have hp_w : wireVal C (pairVec k m) w = true := hmono m w hw_lt_nxt hw_not hwm
            have hp_nxt : wireVal C (pairVec k m) nxt = true := hfu.symm ▸ hw_imp (pairVec k m) hp_w
            have hp_f := (hsep m hmk).2
            rw [hp_f] at hp_nxt
            exact Bool.false_ne_true hp_nxt
    · left
      have hge2 : 2 ≤ outdeg n C cur := by omega
      have hge2n : 2 * n ≤ cur := by
        rcases hstart with h | h
        · exact h
        · omega
      have hni : cur ≠ i := by
        intro heq
        obtain ⟨m0, hkm0⟩ := exists_ne_fin (by omega) k
        have hi_f : wireVal C (unitVec m0) i = false := by
          rw [hComp.1, count_true_ofFn_unitVec]; decide
        have hm_t := hinv.2.2.2.2 m0 (Ne.symm hkm0)
        rw [heq, hi_f] at hm_t
        exact Bool.false_ne_true hm_t
      have hnj : cur ≠ j := by
        intro heq
        have hj_t : wireVal C (unitVec k) j = true := by
          rw [hComp.2, count_true_ofFn_unitVec]; decide
        have hk_f := hinv.2.2.2.1
        rw [heq, hj_t] at hk_f
        exact Bool.false_ne_true hk_f.symm
      exact ⟨cur, hge2n, hinv.1, hni, hnj, hge2, hinv.2.2.2.1, hinv.2.2.2.2⟩

lemma neg_typeO_unique {n : ℕ} (hn : 3 ≤ n) (C : Circuit) (k1 k2 : Fin n)
    (h1 : NegTypeO n C k1) (h2 : NegTypeO n C k2) : k1 = k2 := by
  by_contra hne
  rcases h1 with ⟨a1, w1, pref1, hw1_lt, hpref1, hw1_k, hw1_m, ha1_p, ha1_imp, hmono1⟩
  rcases h2 with ⟨a2, w2, pref2, hw2_lt, hpref2, hw2_k, hw2_m, ha2_p, ha2_imp, hmono2⟩
  rcases le_total a1 a2 with hle | hle
  · by_cases hmem : w1 ∈ pref2
    · obtain ⟨m, hm1, hm2⟩ := exists_third_fin hn k1 k2
      have ht := hpref2 w1 hmem m hm2
      have hf := hw1_m m hm1
      rw [hf] at ht
      exact Bool.false_ne_true ht
    · have hp_w1 : wireVal C (pairVec k2 k1) w1 = true := hmono2 k1 hne w1 (by omega) hmem hw1_k
      have hp_a1 : wireVal C (pairVec k1 k2) a1 = true := by
        apply ha1_imp
        rw [pairVec_comm]
        exact hp_w1
      have hf := ha1_p k2 (Ne.symm hne)
      rw [hf] at hp_a1
      exact Bool.false_ne_true hp_a1
  · by_cases hmem : w2 ∈ pref1
    · obtain ⟨m, hm1, hm2⟩ := exists_third_fin hn k1 k2
      have ht := hpref1 w2 hmem m hm1
      have hf := hw2_m m hm2
      rw [hf] at ht
      exact Bool.false_ne_true ht
    · have hp_w2 : wireVal C (pairVec k1 k2) w2 = true := hmono1 k2 (Ne.symm hne) w2 (by omega) hmem hw2_k
      have hp_a2 : wireVal C (pairVec k2 k1) a2 = true := by
        apply ha2_imp
        rw [pairVec_comm]
        exact hp_w2
      have hf := ha2_p k1 hne
      rw [hf] at hp_a2
      exact Bool.false_ne_true hp_a2

lemma sum_range_split (n m : ℕ) (f : ℕ → ℕ) :
    (Finset.range (2 * n + m)).sum f =
      (Finset.univ : Finset (Fin n)).sum (fun k => f k.val) +
      (Finset.univ : Finset (Fin n)).sum (fun k => f (n + k.val)) +
      (Finset.range m).sum (fun g => f (2 * n + g)) := by
  rw [Finset.sum_range_add]
  have h2n : 2 * n = n + n := by omega
  rw [h2n, Finset.sum_range_add]
  have h1 : (Finset.range n).sum f = (Finset.univ : Finset (Fin n)).sum (fun k => f k.val) := by
    rw [Fin.sum_univ_eq_sum_range]
  have h2 : (Finset.range n).sum (fun x => f (n + x)) =
      (Finset.univ : Finset (Fin n)).sum (fun k => f (n + k.val)) := by
    rw [Fin.sum_univ_eq_sum_range (fun x => f (n + x))]
  rw [h1, h2]

lemma size_lower_bound {n : ℕ} (hn : 3 ≤ n) (C : Circuit) (hMon : Monotone2 C) (i j : ℕ)
    (hComp : Computes n C i j)
    (hMin : ∀ C' : Circuit, Monotone2 C' → (∃ i' j', Computes n C' i' j') → C.size ≤ C'.size) :
    4 * n ≤ C.size + 4 := by
  classical
  set P : Finset (Fin n) := Finset.univ.filter fun k => outdeg n C k.val = 1
  set N : Finset (Fin n) := Finset.univ.filter fun k => outdeg n C (n + k.val) = 1
  set PF : Finset (Fin n) := P.filter fun k => ∃ e : ℕ, PosTypeF n C i j k e
  set NF : Finset (Fin n) := N.filter fun k => ∃ e : ℕ, NegTypeF n C i j k e
  have hP_rem : (P \ PF).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro k1 hk1 k2 hk2
    rw [Finset.mem_sdiff] at hk1 hk2
    have h1P : outdeg n C k1.val = 1 := (Finset.mem_filter.mp hk1.1).2
    have h2P : outdeg n C k2.val = 1 := (Finset.mem_filter.mp hk2.1).2
    have h1notF : ¬ ∃ e, PosTypeF n C i j k1 e := fun h => hk1.2 (Finset.mem_filter.mpr ⟨hk1.1, h⟩)
    have h2notF : ¬ ∃ e, PosTypeF n C i j k2 e := fun h => hk2.2 (Finset.mem_filter.mpr ⟨hk2.1, h⟩)
    have hinv1 : PosInv n C k1 k1.val [] := by
      refine ⟨by omega, by simp, Or.inr rfl, ?_, ?_⟩
      · rw [wireVal_pos_lit]; simp [unitVec]
      · intro m hmk; rw [wireVal_pos_lit]; simp [unitVec, Ne.symm hmk]
    have hinv2 : PosInv n C k2 k2.val [] := by
      refine ⟨by omega, by simp, Or.inr rfl, ?_, ?_⟩
      · rw [wireVal_pos_lit]; simp [unitVec]
      · intro m hmk; rw [wireVal_pos_lit]; simp [unitVec, Ne.symm hmk]
    have hc1 := posChain_exists hn C hMon i j hComp hMin k1 (2 * n + C.size - k1.val) k1.val [] rfl hinv1
      (by omega) (Or.inr h1P)
    have hc2 := posChain_exists hn C hMon i j hComp hMin k2 (2 * n + C.size - k2.val) k2.val [] rfl hinv2
      (by omega) (Or.inr h2P)
    exact pos_typeA_unique hn C k1 k2 (hc1.resolve_left h1notF) (hc2.resolve_left h2notF)
  have hN_rem : (N \ NF).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro k1 hk1 k2 hk2
    rw [Finset.mem_sdiff] at hk1 hk2
    have h1N : outdeg n C (n + k1.val) = 1 := (Finset.mem_filter.mp hk1.1).2
    have h2N : outdeg n C (n + k2.val) = 1 := (Finset.mem_filter.mp hk2.1).2
    have h1notF : ¬ ∃ e, NegTypeF n C i j k1 e := fun h => hk1.2 (Finset.mem_filter.mpr ⟨hk1.1, h⟩)
    have h2notF : ¬ ∃ e, NegTypeF n C i j k2 e := fun h => hk2.2 (Finset.mem_filter.mpr ⟨hk2.1, h⟩)
    have hinv1 : NegInv n C k1 (n + k1.val) [] := by
      refine ⟨by omega, by simp, Or.inr rfl, ?_, ?_⟩
      · rw [wireVal_neg_lit]; simp [unitVec]
      · intro m hmk; rw [wireVal_neg_lit]; simp [unitVec, Ne.symm hmk]
    have hinv2 : NegInv n C k2 (n + k2.val) [] := by
      refine ⟨by omega, by simp, Or.inr rfl, ?_, ?_⟩
      · rw [wireVal_neg_lit]; simp [unitVec]
      · intro m hmk; rw [wireVal_neg_lit]; simp [unitVec, Ne.symm hmk]
    have hc1 := negChain_exists hn C hMon i j hComp hMin k1 (2 * n + C.size - (n + k1.val)) (n + k1.val) [] rfl hinv1
      (by omega) (Or.inr h1N)
    have hc2 := negChain_exists hn C hMon i j hComp hMin k2 (2 * n + C.size - (n + k2.val)) (n + k2.val) [] rfl hinv2
      (by omega) (Or.inr h2N)
    exact neg_typeO_unique hn C k1 k2 (hc1.resolve_left h1notF) (hc2.resolve_left h2notF)
  have hP_le : P.card ≤ PF.card + 1 := by
    have hsub : PF ⊆ P := Finset.filter_subset _ _
    have hsd := Finset.card_sdiff_add_card_eq_card hsub
    omega
  have hN_le : N.card ≤ NF.card + 1 := by
    have hsub : NF ⊆ N := Finset.filter_subset _ _
    have hsd := Finset.card_sdiff_add_card_eq_card hsub
    omega
  let fPos : Fin n → ℕ := fun k =>
    if h : ∃ e : ℕ, PosTypeF n C i j k e then Classical.choose h else 0
  let fNeg : Fin n → ℕ := fun k =>
    if h : ∃ e : ℕ, NegTypeF n C i j k e then Classical.choose h else 0
  have hfPos_spec : ∀ k ∈ PF, PosTypeF n C i j k (fPos k) := by
    intro k hk
    have hex : ∃ e : ℕ, PosTypeF n C i j k e := (Finset.mem_filter.mp hk).2
    dsimp only [fPos]
    simp only [hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  have hfNeg_spec : ∀ k ∈ NF, NegTypeF n C i j k (fNeg k) := by
    intro k hk
    have hex : ∃ e : ℕ, NegTypeF n C i j k e := (Finset.mem_filter.mp hk).2
    dsimp only [fNeg]
    simp only [hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  have hfPos_inj : Set.InjOn fPos PF := by
    intro k1 hk1 k2 hk2 heq
    by_contra hne
    have h1 := (hfPos_spec k1 hk1).2.2.2.2.2.1
    have h2 := (hfPos_spec k2 hk2).2.2.2.2.2.2 k1 hne
    rw [← heq, h1] at h2
    exact Bool.false_ne_true h2.symm
  have hfNeg_inj : Set.InjOn fNeg NF := by
    intro k1 hk1 k2 hk2 heq
    by_contra hne
    have h1 := (hfNeg_spec k1 hk1).2.2.2.2.2.1
    have h2 := (hfNeg_spec k2 hk2).2.2.2.2.2.2 k1 hne
    rw [← heq, h1] at h2
    exact Bool.false_ne_true h2
  have hdisj : Disjoint (PF.image fPos) (NF.image fNeg) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨k1, hk1, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨k2, hk2, heq⟩
    obtain ⟨m, hm1, hm2⟩ := exists_third_fin hn k1 k2
    have hf := (hfPos_spec k1 hk1).2.2.2.2.2.2 m hm1
    have ht := (hfNeg_spec k2 hk2).2.2.2.2.2.2 m hm2
    rw [heq, hf] at ht
    exact Bool.false_ne_true ht
  set S : Finset ℕ := PF.image fPos ∪ NF.image fNeg
  have hS_card : S.card = PF.card + NF.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hfPos_inj,
      Finset.card_image_of_injOn hfNeg_inj]
  have hS_props : ∀ e ∈ S, 2 * n ≤ e ∧ e < 2 * n + C.size ∧ e ≠ i ∧ e ≠ j ∧ 2 ≤ outdeg n C e := by
    intro e he
    rcases Finset.mem_union.mp he with he1 | he2
    · rcases Finset.mem_image.mp he1 with ⟨k, hk, rfl⟩
      have hs := hfPos_spec k hk
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1⟩
    · rcases Finset.mem_image.mp he2 with ⟨k, hk, rfl⟩
      have hs := hfNeg_spec k hk
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1⟩
  have hsum_pos : 2 * n ≤ (Finset.univ : Finset (Fin n)).sum (fun k => outdeg n C k.val) + P.card := by
    have hpt : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        2 ≤ outdeg n C k.val + if k ∈ P then 1 else 0 := by
      intro k _
      have hge1 := outdeg_pos_of_computes hn C hMon i j hComp k
      by_cases hkP : k ∈ P
      · simp only [hkP, ↓reduceIte]; omega
      · simp only [hkP, ↓reduceIte]
        have hne1 : outdeg n C k.val ≠ 1 := fun h => hkP (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
        omega
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib] at hsum
    have hcard : (Finset.univ : Finset (Fin n)).sum (fun k => if k ∈ P then 1 else 0) = P.card := by
      simp
    have h2n : (Finset.univ : Finset (Fin n)).sum (fun _ => 2) = 2 * n := by
      simp [Nat.mul_comm]
    omega
  have hsum_neg : 2 * n ≤ (Finset.univ : Finset (Fin n)).sum (fun k => outdeg n C (n + k.val)) + N.card := by
    have hpt : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        2 ≤ outdeg n C (n + k.val) + if k ∈ N then 1 else 0 := by
      intro k _
      have hge1 := outdeg_neg_of_computes hn C hMon i j hComp k
      by_cases hkN : k ∈ N
      · simp only [hkN, ↓reduceIte]; omega
      · simp only [hkN, ↓reduceIte]
        have hne1 : outdeg n C (n + k.val) ≠ 1 := fun h => hkN (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
        omega
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib] at hsum
    have hcard : (Finset.univ : Finset (Fin n)).sum (fun k => if k ∈ N then 1 else 0) = N.card := by
      simp
    have h2n : (Finset.univ : Finset (Fin n)).sum (fun _ => 2) = 2 * n := by
      simp [Nat.mul_comm]
    omega
  have hsum_gates : C.size + S.card ≤ (Finset.range C.size).sum (fun g => outdeg n C (2 * n + g)) + 2 := by
    have hpt : ∀ g ∈ Finset.range C.size,
        1 + (if 2 * n + g ∈ S then 1 else 0) ≤
          outdeg n C (2 * n + g) + (if 2 * n + g = i then 1 else 0) + (if 2 * n + g = j then 1 else 0) := by
      intro g hg
      rw [Finset.mem_range] at hg
      by_cases hS : 2 * n + g ∈ S
      · obtain ⟨_, _, hni, hnj, hge2⟩ := hS_props _ hS
        simp only [hS, hni, hnj, ↓reduceIte]
        omega
      · simp only [hS, ↓reduceIte]
        by_cases hi : 2 * n + g = i
        · simp only [hi, ↓reduceIte]; omega
        · by_cases hj : 2 * n + g = j
          · simp only [hj, ↓reduceIte]; omega
          · simp only [hi, hj, ↓reduceIte]
            have hge1 := outdeg_ge_one_of_min C hMon i j hComp hMin g hg hi hj
            omega
    have hsum := Finset.sum_le_sum hpt
    simp only [Finset.sum_add_distrib] at hsum
    have h1s : (Finset.range C.size).sum (fun _ => 1) = C.size := by simp
    have hi_le : (Finset.range C.size).sum (fun g => if 2 * n + g = i then 1 else 0) ≤ 1 := by
      by_cases hri : 2 * n ≤ i ∧ i - 2 * n < C.size
      · have hconv : (Finset.range C.size).sum (fun g => if 2 * n + g = i then 1 else 0) =
            (Finset.range C.size).sum (fun g => if g = i - 2 * n then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro g _
          by_cases h : g = i - 2 * n
          · have h' : 2 * n + g = i := by omega
            simp only [h', ↓reduceIte]
            simp only [h, ↓reduceIte]
          · have h' : 2 * n + g ≠ i := by omega
            simp only [h', ↓reduceIte]
            simp only [h, ↓reduceIte]
        rw [hconv, Finset.sum_ite_eq']
        split_ifs <;> omega
      · have hz : (Finset.range C.size).sum (fun g => if 2 * n + g = i then 1 else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro g hg
          rw [Finset.mem_range] at hg
          have hne : 2 * n + g ≠ i := by omega
          simp [hne]
        omega
    have hj_le : (Finset.range C.size).sum (fun g => if 2 * n + g = j then 1 else 0) ≤ 1 := by
      by_cases hrj : 2 * n ≤ j ∧ j - 2 * n < C.size
      · have hconv : (Finset.range C.size).sum (fun g => if 2 * n + g = j then 1 else 0) =
            (Finset.range C.size).sum (fun g => if g = j - 2 * n then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro g _
          by_cases h : g = j - 2 * n
          · have h' : 2 * n + g = j := by omega
            simp only [h', ↓reduceIte]
            simp only [h, ↓reduceIte]
          · have h' : 2 * n + g ≠ j := by omega
            simp only [h', ↓reduceIte]
            simp only [h, ↓reduceIte]
        rw [hconv, Finset.sum_ite_eq']
        split_ifs <;> omega
      · have hz : (Finset.range C.size).sum (fun g => if 2 * n + g = j then 1 else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro g hg
          rw [Finset.mem_range] at hg
          have hne : 2 * n + g ≠ j := by omega
          simp [hne]
        omega
    have hS_sum : (Finset.range C.size).sum (fun g => if 2 * n + g ∈ S then 1 else 0) = S.card := by
      have hinj : ∀ a b : ℕ, 2 * n + a = 2 * n + b → a = b := fun a b h => by omega
      have hsub : S ⊆ (Finset.range C.size).image (fun g => 2 * n + g) := by
        intro e he
        obtain ⟨hge, hlt, _, _, _⟩ := hS_props e he
        exact Finset.mem_image.mpr ⟨e - 2 * n, Finset.mem_range.mpr (by omega), by omega⟩
      have hsum_img : ((Finset.range C.size).image (fun g => 2 * n + g)).sum (fun e => if e ∈ S then 1 else 0) =
          (Finset.range C.size).sum (fun g => if 2 * n + g ∈ S then 1 else 0) :=
        Finset.sum_image (fun a _ b _ h => hinj a b h)
      rw [← hsum_img]
      simp only [Finset.sum_boole]
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
      simp
    omega
  have hdag := dag_sum_bound n C hMon
  rw [sum_range_split n C.size (outdeg n C)] at hdag
  omega

end PEqualNP.Outside.L_meta_115636

theorem PEqualNP.Outside.L_meta_115636 : ∀ n : ℕ, 3 ≤ n → ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 3 * n - 2 ∧ ∃ i j : ℕ, (∀ x : Fin n → Bool, (C.wires (List.ofFn x ++ List.ofFn fun k => !x k)).getD i false = decide (2 ≤ (List.ofFn x).count true)) ∧ (∀ x : Fin n → Bool, (C.wires (List.ofFn x ++ List.ofFn fun k => !x k)).getD j false = !decide (2 ≤ (List.ofFn x).count true)) := by
  classical
  intro n hn hex
  rcases hex with ⟨C0, hMon0, hsz0, i0, j0, hi0, hj0⟩
  have hP : ∃ m : ℕ, ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      C.size = m ∧ PEqualNP.MetaComplexity.Monotone2 C ∧
      ∃ i j : ℕ, PEqualNP.Outside.L_meta_115636.Computes n C i j :=
    ⟨C0.size, C0, rfl, hMon0, i0, j0, hi0, hj0⟩
  set m := Nat.find hP
  obtain ⟨C, hCsz, hMon, i, j, hComp⟩ := Nat.find_spec hP
  have hm_le : m ≤ C0.size := Nat.find_min' hP ⟨C0, rfl, hMon0, i0, j0, hi0, hj0⟩
  have hMin : ∀ C' : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C' →
      (∃ i' j' : ℕ, PEqualNP.Outside.L_meta_115636.Computes n C' i' j') → C.size ≤ C'.size := by
    intro C' hMon' hComp'
    rw [hCsz]
    exact Nat.find_min' hP ⟨C', rfl, hMon', hComp'⟩
  have hlb := PEqualNP.Outside.L_meta_115636.size_lower_bound hn C hMon i j hComp hMin
  omega
