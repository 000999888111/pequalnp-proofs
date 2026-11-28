import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1669

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

private def layerSpec (m n k : Nat) (P Z : Finset (Fin m × Fin n)) : Prop :=
  ∃ (C : Circuit) (p q : Nat),
    0 < q ∧ q ≤ k ∧ p + q ≤ C.size ∧
    m + n + p ≤ C.output ∧ C.output < m + n + C.size ∧
    ReadsBack (m + n) C ∧
    (∀ j < C.size,
      let g := gateAt C j
      g.inputs.length = 2 ∧
      (if j < p then g.op = GateOp.or
       else if j < p + q then g.op = GateOp.and ∧
         ∀ w ∈ g.inputs, w < m + n + p
       else g.op = GateOp.or ∧
         ∀ w ∈ g.inputs, m + n + p ≤ w)) ∧
    (∀ e ∈ P, C.eval (oneEach e.1 e.2) = true) ∧
    ∀ e ∈ Z, C.eval (oneEach e.1 e.2) = false

private theorem list_any_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

private theorem card_filter_split {α : Type} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hp : p x <;> simp [hp]
  · rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact h2.2 h1.2

private def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def wiresAux (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl stepWire x

private theorem wiresAux_length (gs : List Gate) (x : List Bool) :
    (wiresAux gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [wiresAux]
  | cons g gs ih =>
    change (wiresAux gs (stepWire x g)).length = x.length + (gs.length + 1)
    rw [ih (stepWire x g), stepWire, List.length_append, List.length_singleton]
    omega

private theorem wiresAux_append (gs1 gs2 : List Gate) (x : List Bool) :
    wiresAux (gs1 ++ gs2) x = wiresAux gs2 (wiresAux gs1 x) := by
  simp [wiresAux, List.foldl_append]

private theorem getD_append_left_lt {α : Type} (l1 l2 : List α) (i : Nat) (d : α)
    (hi : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_eq {α : Type} (l : List α) (a d : α) :
    (l ++ [a]).getD l.length d = a := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp

private theorem wiresAux_getD_prefix (gs : List Gate) (x : List Bool) (w : Nat)
    (hw : w < x.length) :
    (wiresAux gs x).getD w false = x.getD w false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    change (wiresAux gs (stepWire x g)).getD w false = x.getD w false
    have hw' : w < (stepWire x g).length := by
      rw [stepWire, List.length_append, List.length_singleton]
      omega
    rw [ih (stepWire x g) hw', stepWire, getD_append_left_lt _ _ _ _ hw]

private theorem wires_eq_wiresAux (C : Circuit) (x : List Bool) :
    C.wires x = wiresAux C.gates x := rfl

private theorem wires_getD_input (C : Circuit) (x : List Bool) (w : Nat) (hw : w < x.length) :
    (C.wires x).getD w false = x.getD w false :=
  wiresAux_getD_prefix C.gates x w hw

private theorem wires_getD_gate (C : Circuit) (x : List Bool) (j : Nat)
    (hj : j < C.gates.length) (hrb : ReadsBack x.length C) :
    (C.wires x).getD (x.length + j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map fun i => (C.wires x).getD i false) := by
  have hsplit : C.gates = C.gates.take j ++ C.gates[j] :: C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    have h2 : C.gates.drop j = C.gates[j] :: C.gates.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [← h2, h1]
  have hgate : gateAt C j = C.gates[j] := by
    simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rw [hgate]
  let pref := wiresAux (C.gates.take j) x
  have hplen : pref.length = x.length + j := by
    rw [wiresAux_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
  have hwires : C.wires x = wiresAux (C.gates.drop (j + 1)) (stepWire pref C.gates[j]) := by
    rw [wires_eq_wiresAux]
    conv_lhs => rw [hsplit]
    rw [wiresAux_append]
    rfl
  have hlt : x.length + j < (stepWire pref C.gates[j]).length := by
    rw [stepWire, List.length_append, List.length_singleton, hplen]
    omega
  rw [hwires, wiresAux_getD_prefix _ _ _ hlt]
  have hstep : (stepWire pref C.gates[j]).getD (x.length + j) false =
      C.gates[j].op.eval (C.gates[j].inputs.map fun i => pref.getD i false) := by
    rw [← hplen, stepWire, getD_append_eq]
  rw [hstep]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi_lt : i < x.length + j := by
    have := hrb j hj i
    rw [hgate] at this
    exact this hi
  have hi_pref : i < pref.length := by omega
  have hi_step : i < (stepWire pref C.gates[j]).length := by
    rw [stepWire, List.length_append, List.length_singleton]
    omega
  rw [wiresAux_getD_prefix _ _ _ hi_step, stepWire, getD_append_left_lt _ _ _ _ hi_pref]

private theorem oneEach_length {m n : Nat} (u : Fin m) (v : Fin n) :
    (oneEach u v).length = m + n := by
  simp [oneEach]

private theorem oneEach_getD_left {m n : Nat} (u : Fin m) (v : Fin n) (a : Nat) (ha : a < m) :
    (oneEach u v).getD a false = decide (a = u.val) := by
  unfold oneEach
  rw [getD_append_left_lt _ _ _ _ (by simp [ha])]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simp [ha])]
  simp [Fin.ext_iff]

private theorem oneEach_getD_right {m n : Nat} (u : Fin m) (v : Fin n) (b : Nat) (hb : b < n) :
    (oneEach u v).getD (m + b) false = decide (b = v.val) := by
  unfold oneEach
  simp only [List.getD_eq_getElem?_getD]
  have hlen : (List.ofFn (fun i : Fin m => decide (i = u))).length = m := by simp
  rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]
  rw [List.getElem?_eq_getElem (by simp [hb])]
  simp [Fin.ext_iff]

private theorem bottom_linear {n p q : Nat} (C : Circuit)
    (hrb : ReadsBack (n + n) C) (hpq : p + q ≤ C.size)
    (hbot : ∀ j < p, (gateAt C j).op = GateOp.or ∧ (gateAt C j).inputs.length = 2) :
    ∀ w < n + n + p, ∃ (A B : Fin n → Bool),
      ∀ (u v : Fin n), (C.wires (oneEach u v)).getD w false = (A u || B v) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases h1 : w < n
    · refine ⟨fun u => decide (w = u.val), fun _ => false, ?_⟩
      intro u v
      rw [wires_getD_input _ _ _ (by rw [oneEach_length]; omega), oneEach_getD_left u v w h1]
      simp
    · by_cases h2 : w < n + n
      · refine ⟨fun _ => false, fun v => decide (w - n = v.val), ?_⟩
        intro u v
        have hwn : n + (w - n) = w := by omega
        rw [wires_getD_input _ _ _ (by rw [oneEach_length]; omega), ← hwn,
          oneEach_getD_right u v (w - n) (by omega)]
        simp
      · let j := w - (n + n)
        have hj_p : j < p := by omega
        have hj_sz : j < C.gates.length := by
          have : p + q ≤ C.gates.length := hpq
          omega
        obtain ⟨hop, hlen2⟩ := hbot j hj_p
        cases hins : (gateAt C j).inputs with
        | nil => simp [hins] at hlen2
        | cons w1 rest =>
          cases rest with
          | nil => simp [hins] at hlen2
          | cons w2 rest2 =>
            cases rest2 with
            | cons _ _ => simp [hins] at hlen2
            | nil =>
              have hw1 : w1 < w := by
                have := hrb j hj_sz w1 (by simp [hins])
                omega
              have hw2 : w2 < w := by
                have := hrb j hj_sz w2 (by simp [hins])
                omega
              obtain ⟨A1, B1, hA1⟩ := ih w1 hw1 (by omega)
              obtain ⟨A2, B2, hA2⟩ := ih w2 hw2 (by omega)
              refine ⟨fun u => A1 u || A2 u, fun v => B1 v || B2 v, ?_⟩
              intro u v
              have hw_eq : (oneEach u v).length + j = w := by rw [oneEach_length]; omega
              have hrb' : ReadsBack (oneEach u v).length C := by rw [oneEach_length]; exact hrb
              rw [← hw_eq, wires_getD_gate C (oneEach u v) j hj_sz hrb', hop, hins]
              simp only [List.map, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false]
              rw [hA1 u v, hA2 u v]
              cases A1 u <;> cases B1 v <;> cases A2 u <;> cases B2 v <;> rfl

private theorem top_extract {n p q : Nat} (C : Circuit) (Z : Finset (Fin n × Fin n))
    (hrb : ReadsBack (n + n) C) (hpq : p + q ≤ C.size)
    (htop : ∀ j, p + q ≤ j → j < C.size →
      (gateAt C j).op = GateOp.or ∧ (gateAt C j).inputs.length = 2 ∧
      ∀ w ∈ (gateAt C j).inputs, n + n + p ≤ w) :
    ∀ w, n + n + p ≤ w → w < n + n + C.size →
      (∀ e ∈ Z, (C.wires (oneEach e.1 e.2)).getD w false = false) →
      ∀ (u v : Fin n), (C.wires (oneEach u v)).getD w false = true →
      ∃ r < q,
        (C.wires (oneEach u v)).getD (n + n + p + r) false = true ∧
        ∀ e ∈ Z, (C.wires (oneEach e.1 e.2)).getD (n + n + p + r) false = false := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw_lo hw_hi hZ u v huv
    by_cases hmid : w < n + n + p + q
    · refine ⟨w - (n + n + p), by omega, ?_, ?_⟩
      · have heq : n + n + p + (w - (n + n + p)) = w := by omega
        rw [heq]; exact huv
      · intro e he
        have heq : n + n + p + (w - (n + n + p)) = w := by omega
        rw [heq]; exact hZ e he
    · let j := w - (n + n)
      have hj_lo : p + q ≤ j := by omega
      have hj_sz : j < C.gates.length := by
        have : C.size = C.gates.length := rfl
        omega
      obtain ⟨hop, hlen2, hge⟩ := htop j hj_lo hj_sz
      cases hins : (gateAt C j).inputs with
      | nil => simp [hins] at hlen2
      | cons w1 rest =>
        cases rest with
        | nil => simp [hins] at hlen2
        | cons w2 rest2 =>
          cases rest2 with
          | cons _ _ => simp [hins] at hlen2
          | nil =>
            have hw1_lt : w1 < w := by
              have := hrb j hj_sz w1 (by simp [hins])
              omega
            have hw2_lt : w2 < w := by
              have := hrb j hj_sz w2 (by simp [hins])
              omega
            have hw1_lo : n + n + p ≤ w1 := hge w1 (by simp [hins])
            have hw2_lo : n + n + p ≤ w2 := hge w2 (by simp [hins])
            have heval : ∀ (a b : Fin n), (C.wires (oneEach a b)).getD w false =
                ((C.wires (oneEach a b)).getD w1 false || (C.wires (oneEach a b)).getD w2 false) := by
              intro a b
              have hw_eq : (oneEach a b).length + j = w := by rw [oneEach_length]; omega
              have hrb' : ReadsBack (oneEach a b).length C := by rw [oneEach_length]; exact hrb
              rw [← hw_eq, wires_getD_gate C (oneEach a b) j hj_sz hrb', hop, hins]
              simp [GateOp.eval]
            have hZ1 : ∀ e ∈ Z, (C.wires (oneEach e.1 e.2)).getD w1 false = false := by
              intro e he
              have h := hZ e he
              rw [heval] at h
              exact (Bool.or_eq_false_iff.mp h).1
            have hZ2 : ∀ e ∈ Z, (C.wires (oneEach e.1 e.2)).getD w2 false = false := by
              intro e he
              have h := hZ e he
              rw [heval] at h
              exact (Bool.or_eq_false_iff.mp h).2
            rw [heval] at huv
            rcases Bool.or_eq_true_iff.mp huv with h1 | h2
            · exact ih w1 hw1_lt hw1_lo (by omega) hZ1 u v h1
            · exact ih w2 hw2_lt hw2_lo (by omega) hZ2 u v h2

private def guarded {n : Nat} (D : Finset (Fin n × Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i =>
    (i, i) ∈ D ∧ (∃ j : Fin n, j ≠ i ∧ (i, j) ∈ D) ∧ (∃ j : Fin n, j ≠ i ∧ (j, i) ∈ D)

private def adjOf {n : Nat} (D : Finset (Fin n × Fin n)) (i j : Fin n) : Prop :=
  i ≠ j ∧ ((i, j) ∈ D ∨ (j, i) ∈ D)

private instance {n : Nat} (D : Finset (Fin n × Fin n)) (i j : Fin n) :
    Decidable (adjOf D i j) := by
  unfold adjOf; infer_instance

private def Colorable {n : Nat} (D : Finset (Fin n × Fin n)) (S : Finset (Fin n)) (m : Nat) : Prop :=
  ∃ f : Fin n → Fin m, ∀ i ∈ S, ∀ j ∈ S, adjOf D i j → f i ≠ f j

private theorem layer_imp_colorable {n k : Nat} (D : Finset (Fin n × Fin n))
    (hl : layerSpec n n k (D.filter (fun e => e.1 = e.2)) (D.filter (fun e => e.1 ≠ e.2))) :
    Colorable D (guarded D) (2 * k) := by
  classical
  obtain ⟨C, p, q, hq0, hqk, hpq, hout_lo, hout_hi, hrb, hgates, hP, hZ⟩ := hl
  have hbot : ∀ j < p, (gateAt C j).op = GateOp.or ∧ (gateAt C j).inputs.length = 2 := by
    intro j hj
    have h := hgates j (by omega)
    simp only [hj, ↓reduceIte] at h
    exact ⟨h.2, h.1⟩
  have hlin := bottom_linear C hrb hpq hbot
  have htop : ∀ j, p + q ≤ j → j < C.size →
      (gateAt C j).op = GateOp.or ∧ (gateAt C j).inputs.length = 2 ∧
      ∀ w ∈ (gateAt C j).inputs, n + n + p ≤ w := by
    intro j hj1 hj2
    have h := hgates j hj2
    have hnp : ¬ j < p := by omega
    have hnpq : ¬ j < p + q := by omega
    simp only [hnp, hnpq, ↓reduceIte] at h
    exact ⟨h.2.1, h.1, h.2.2⟩
  have hmid : ∀ r < q, ∃ (A1 B1 A2 B2 : Fin n → Bool),
      ∀ u v, (C.wires (oneEach u v)).getD (n + n + p + r) false =
        ((A1 u || B1 v) && (A2 u || B2 v)) := by
    intro r hr
    have hj_sz : p + r < C.size := by omega
    have h := hgates (p + r) hj_sz
    have hnp : ¬ p + r < p := by omega
    have hlt : p + r < p + q := by omega
    simp only [hnp, hlt, ↓reduceIte] at h
    obtain ⟨hlen2, hop, hltw⟩ := h
    cases hins : (gateAt C (p + r)).inputs with
    | nil => simp [hins] at hlen2
    | cons w1 rest =>
      cases rest with
      | nil => simp [hins] at hlen2
      | cons w2 rest2 =>
        cases rest2 with
        | cons _ _ => simp [hins] at hlen2
        | nil =>
          have hw1 : w1 < n + n + p := hltw w1 (by simp [hins])
          have hw2 : w2 < n + n + p := hltw w2 (by simp [hins])
          obtain ⟨A1, B1, hA1⟩ := hlin w1 hw1
          obtain ⟨A2, B2, hA2⟩ := hlin w2 hw2
          refine ⟨A1, B1, A2, B2, ?_⟩
          intro u v
          have hrb' : ReadsBack (oneEach u v).length C := by rw [oneEach_length]; exact hrb
          have heq : (oneEach u v).length + (p + r) = n + n + p + r := by
            rw [oneEach_length]; omega
          rw [← heq, wires_getD_gate C (oneEach u v) (p + r) hj_sz hrb', hop, hins]
          simp only [List.map, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true]
          rw [hA1 u v, hA2 u v]
  choose A1 B1 A2 B2 hAB using hmid
  have hZ' : ∀ e ∈ D.filter (fun e => e.1 ≠ e.2),
      (C.wires (oneEach e.1 e.2)).getD C.output false = false := hZ
  have hcol_ex : ∀ i : Fin n, i ∈ guarded D →
      ∃ c : Fin (2 * k), ∃ r : Nat, ∃ hr : r < q,
        (∀ e ∈ D.filter (fun e => e.1 ≠ e.2),
          (C.wires (oneEach e.1 e.2)).getD (n + n + p + r) false = false) ∧
        ((c.val = 2 * r ∧ A1 r hr i = true ∧ B2 r hr i = true) ∨
         (c.val = 2 * r + 1 ∧ B1 r hr i = true ∧ A2 r hr i = true)) := by
    intro i hi
    simp only [guarded, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨hii, ⟨jo, hjo_ne, hjo_mem⟩, ⟨ji, hji_ne, hji_mem⟩⟩ := hi
    have hPii : (C.wires (oneEach i i)).getD C.output false = true :=
      hP (i, i) (by simp [hii])
    obtain ⟨r, hr, hrt, hrZ⟩ := top_extract C (D.filter (fun e => e.1 ≠ e.2))
      hrb hpq htop C.output hout_lo hout_hi hZ' i i hPii
    rw [hAB r hr i i] at hrt
    have h1 := (Bool.and_eq_true_iff.mp hrt).1
    have h2 := (Bool.and_eq_true_iff.mp hrt).2
    have hnotAA : ¬ (A1 r hr i = true ∧ A2 r hr i = true) := by
      intro ⟨ha1, ha2⟩
      have hbad := hrZ (i, jo) (by simp [hjo_mem, Ne.symm hjo_ne])
      rw [hAB r hr i jo, ha1, ha2] at hbad
      simp at hbad
    have hnotBB : ¬ (B1 r hr i = true ∧ B2 r hr i = true) := by
      intro ⟨hb1, hb2⟩
      have hbad := hrZ (ji, i) (by simp [hji_mem, hji_ne])
      rw [hAB r hr ji i, hb1, hb2] at hbad
      simp at hbad
    rcases Bool.or_eq_true_iff.mp h1 with ha1 | hb1
    · rcases Bool.or_eq_true_iff.mp h2 with ha2 | hb2
      · exact absurd ⟨ha1, ha2⟩ hnotAA
      · exact ⟨⟨2 * r, by omega⟩, r, hr, hrZ, Or.inl ⟨rfl, ha1, hb2⟩⟩
    · rcases Bool.or_eq_true_iff.mp h2 with ha2 | hb2
      · exact ⟨⟨2 * r + 1, by omega⟩, r, hr, hrZ, Or.inr ⟨rfl, hb1, ha2⟩⟩
      · exact absurd ⟨hb1, hb2⟩ hnotBB
  let f : Fin n → Fin (2 * k) := fun i =>
    if hi : i ∈ guarded D then (hcol_ex i hi).choose else ⟨0, by omega⟩
  refine ⟨f, ?_⟩
  intro i hi j hj hadj hfeq
  have hci := (hcol_ex i hi).choose_spec
  have hcj := (hcol_ex j hj).choose_spec
  have hval : (hcol_ex i hi).choose.val = (hcol_ex j hj).choose.val := by
    have : f i = f j := hfeq
    simp only [f, hi, hj, ↓reduceDIte] at this
    exact congrArg Fin.val this
  obtain ⟨ri, hri, hriZ, hci_cases⟩ := hci
  obtain ⟨rj, hrj, hrjZ, hcj_cases⟩ := hcj
  obtain ⟨hne, hij⟩ := hadj
  rcases hci_cases with ⟨hvi, ha1i, hb2i⟩ | ⟨hvi, hb1i, ha2i⟩
  · rcases hcj_cases with ⟨hvj, ha1j, hb2j⟩ | ⟨hvj, hb1j, ha2j⟩
    · have hreq : ri = rj := by omega
      subst hreq
      rcases hij with h1 | h2
      · have hz := hriZ (i, j) (by simp [h1, hne])
        rw [hAB ri hri i j, ha1i, hb2j] at hz
        simp at hz
      · have hz := hriZ (j, i) (by simp [h2, Ne.symm hne])
        rw [hAB ri hri j i, ha1j, hb2i] at hz
        simp at hz
    · omega
  · rcases hcj_cases with ⟨hvj, ha1j, hb2j⟩ | ⟨hvj, hb1j, ha2j⟩
    · omega
    · have hreq : ri = rj := by omega
      subst hreq
      rcases hij with h1 | h2
      · have hz := hriZ (i, j) (by simp [h1, hne])
        rw [hAB ri hri i j, hb1j, ha2i] at hz
        simp at hz
      · have hz := hriZ (j, i) (by simp [h2, Ne.symm hne])
        rw [hAB ri hri j i, hb1i, ha2j] at hz
        simp at hz

private def chainOrAux (base : Nat) (acc : Nat) : List Nat → List Gate × Nat
  | [] => ([], acc)
  | w :: ws =>
    let res := chainOrAux (base + 1) base ws
    (⟨GateOp.or, [acc, w]⟩ :: res.1, res.2)

private theorem chainOrAux_len (base acc : Nat) (ws : List Nat) :
    (chainOrAux base acc ws).1.length = ws.length := by
  induction ws generalizing base acc with
  | nil => rfl
  | cons w ws ih => simp [chainOrAux, ih]

private theorem chainOrAux_out_bounds (base acc : Nat) (ws : List Nat) (hacc : acc < base) :
    (ws = [] ∧ (chainOrAux base acc ws).2 = acc) ∨
    (ws ≠ [] ∧ base ≤ (chainOrAux base acc ws).2 ∧ (chainOrAux base acc ws).2 < base + ws.length) := by
  induction ws generalizing base acc with
  | nil => left; exact ⟨rfl, rfl⟩
  | cons w ws ih =>
    right
    refine ⟨List.cons_ne_nil _ _, ?_⟩
    rcases ih (base + 1) base (by omega) with ⟨hnil, hout⟩ | ⟨_, hlo, hhi⟩
    · simp only [chainOrAux, hout, List.length_cons]
      omega
    · simp only [chainOrAux, List.length_cons]
      omega

private theorem chainOrAux_gates (base acc lo : Nat) (ws : List Nat)
    (hacc_lt : acc < base) (hacc_lo : lo ≤ acc)
    (hws_lt : ∀ w ∈ ws, w < base) (hws_lo : ∀ w ∈ ws, lo ≤ w) (hlo_base : lo ≤ base) :
    ∀ j < (chainOrAux base acc ws).1.length,
      let g := (chainOrAux base acc ws).1.getD j ⟨GateOp.or, []⟩
      g.op = GateOp.or ∧ g.inputs.length = 2 ∧
      (∀ u ∈ g.inputs, u < base + j) ∧
      (∀ u ∈ g.inputs, lo ≤ u) := by
  induction ws generalizing base acc with
  | nil => intro j hj; simp [chainOrAux] at hj
  | cons w0 ws ih =>
    intro j hj
    cases j with
    | zero =>
      dsimp only [chainOrAux]
      rw [List.getD_cons_zero]
      refine ⟨rfl, rfl, ?_, ?_⟩
      · intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · omega
        · have := hws_lt u (by simp); omega
      · intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact hacc_lo
        · exact hws_lo u (by simp)
    | succ j' =>
      dsimp only [chainOrAux] at hj ⊢
      rw [List.getD_cons_succ]
      have hj' : j' < (chainOrAux (base + 1) base ws).1.length := by
        simp only [List.length_cons] at hj; omega
      have hsub := ih (base + 1) base (by omega) hlo_base
        (fun x hx => by have := hws_lt x (by simp [hx]); omega)
        (fun x hx => hws_lo x (by simp [hx]))
        (by omega) j' hj'
      refine ⟨hsub.1, hsub.2.1, ?_, hsub.2.2.2⟩
      intro u hu
      have := hsub.2.2.1 u hu
      omega

private theorem chainOrAux_eval (x : List Bool) (acc : Nat) (ws : List Nat)
    (hacc : acc < x.length) (hws : ∀ w ∈ ws, w < x.length) :
    (wiresAux (chainOrAux x.length acc ws).1 x).getD (chainOrAux x.length acc ws).2 false =
      (x.getD acc false || ws.any fun w => x.getD w false) := by
  induction ws generalizing x acc with
  | nil => simp [chainOrAux, wiresAux]
  | cons w ws ih =>
    simp only [chainOrAux, List.any_cons]
    let g : Gate := ⟨GateOp.or, [acc, w]⟩
    let x' := stepWire x g
    have hx'len : x'.length = x.length + 1 := by
      simp [x', stepWire]
    have hacc' : x.length < x'.length := by omega
    have hws' : ∀ u ∈ ws, u < x'.length := by
      intro u hu
      have := hws u (by simp [hu])
      omega
    have hih := ih x' x.length hacc' hws'
    rw [hx'len] at hih
    change (wiresAux (chainOrAux (x.length + 1) x.length ws).1 x').getD
      (chainOrAux (x.length + 1) x.length ws).2 false = _
    rw [hih]
    have hgx : x'.getD x.length false = (x.getD acc false || x.getD w false) := by
      simp [x', stepWire, getD_append_eq, g, GateOp.eval]
    rw [hgx]
    have hany : (ws.any fun u => x'.getD u false) = (ws.any fun u => x.getD u false) := by
      apply list_any_congr
      intro u hu
      have hu_lt : u < x.length := hws u (by simp [hu])
      exact getD_append_left_lt x _ u false hu_lt
    rw [hany, Bool.or_assoc]

private def buildOr (base : Nat) (ws : List Nat) : List Gate × Nat :=
  match ws with
  | [] => ([], 0)
  | w :: rest => chainOrAux base w rest

private theorem buildOr_len (base : Nat) (w : Nat) (rest : List Nat) :
    (buildOr base (w :: rest)).1.length = rest.length :=
  chainOrAux_len base w rest

private theorem buildOr_out_lt (base : Nat) (w : Nat) (rest : List Nat) (hw : w < base) :
    (buildOr base (w :: rest)).2 < base + rest.length := by
  rcases chainOrAux_out_bounds base w rest hw with ⟨_, hout⟩ | ⟨_, _, hhi⟩
  · simp [buildOr, hout]; omega
  · simp [buildOr]; exact hhi

private theorem buildOr_out_ge (base : Nat) (w : Nat) (rest : List Nat) (lo : Nat)
    (hw : w < base) (hwlo : lo ≤ w) (hlo : lo ≤ base) :
    lo ≤ (buildOr base (w :: rest)).2 := by
  rcases chainOrAux_out_bounds base w rest hw with ⟨_, hout⟩ | ⟨_, hge, _⟩
  · simp [buildOr, hout]; exact hwlo
  · simp [buildOr]; omega

private theorem buildOr_eval (x : List Bool) (w : Nat) (rest : List Nat)
    (hw : w < x.length) (hrest : ∀ u ∈ rest, u < x.length) :
    (wiresAux (buildOr x.length (w :: rest)).1 x).getD (buildOr x.length (w :: rest)).2 false =
      ((w :: rest).any fun u => x.getD u false) := by
  simp only [buildOr, List.any_cons]
  exact chainOrAux_eval x w rest hw hrest

private def buildBottom (base : Nat) : List (List Nat × List Nat) → List Gate × List (Nat × Nat)
  | [] => ([], [])
  | (l1, l2) :: ps =>
    let r1 := buildOr base l1
    let b1 := base + r1.1.length
    let r2 := buildOr b1 l2
    let b2 := b1 + r2.1.length
    let res := buildBottom b2 ps
    (r1.1 ++ r2.1 ++ res.1, (r1.2, r2.2) :: res.2)

private theorem buildBottom_len (base : Nat) (ps : List (List Nat × List Nat)) :
    (buildBottom base ps).2.length = ps.length := by
  induction ps generalizing base with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨l1, l2⟩
    simp [buildBottom, ih]

private theorem buildBottom_props (base : Nat) (ps : List (List Nat × List Nat))
    (hne : ∀ p ∈ ps, p.1 ≠ [] ∧ p.2 ≠ [])
    (hlt : ∀ p ∈ ps, (∀ w ∈ p.1, w < base) ∧ (∀ w ∈ p.2, w < base)) :
    (∀ j < (buildBottom base ps).1.length,
      let g := (buildBottom base ps).1.getD j ⟨GateOp.or, []⟩
      g.op = GateOp.or ∧ g.inputs.length = 2 ∧ ∀ w ∈ g.inputs, w < base + j) ∧
    (∀ idx (hidx : idx < ps.length),
      let pr := (buildBottom base ps).2[idx]'(by rw [buildBottom_len]; exact hidx)
      pr.1 < base + (buildBottom base ps).1.length ∧
      pr.2 < base + (buildBottom base ps).1.length) ∧
    (∀ x : List Bool, x.length = base →
      ∀ idx (hidx : idx < ps.length),
        let pr := (buildBottom base ps).2[idx]'(by rw [buildBottom_len]; exact hidx)
        (wiresAux (buildBottom base ps).1 x).getD pr.1 false = (ps[idx].1.any fun w => x.getD w false) ∧
        (wiresAux (buildBottom base ps).1 x).getD pr.2 false = (ps[idx].2.any fun w => x.getD w false)) := by
  induction ps generalizing base with
  | nil =>
    refine ⟨?_, ?_, ?_⟩
    · intro j hj; simp [buildBottom] at hj
    · intro idx hidx; simp at hidx
    · intro _ _ idx hidx; simp at hidx
  | cons p ps ih =>
    rcases p with ⟨l1, l2⟩
    obtain ⟨hl1ne, hl2ne⟩ := hne (l1, l2) (by simp)
    obtain ⟨hl1lt, hl2lt⟩ := hlt (l1, l2) (by simp)
    cases l1 with
    | nil => exact absurd rfl hl1ne
    | cons w1 r1s =>
      cases l2 with
      | nil => exact absurd rfl hl2ne
      | cons w2 r2s =>
        dsimp only [buildBottom]
        let r1 := buildOr base (w1 :: r1s)
        let b1 := base + r1.1.length
        let r2 := buildOr b1 (w2 :: r2s)
        let b2 := b1 + r2.1.length
        let res := buildBottom b2 ps
        have hr1l : r1.1.length = r1s.length := buildOr_len base w1 r1s
        have hr2l : r2.1.length = r2s.length := buildOr_len b1 w2 r2s
        have hih := ih b2
          (fun q hq => hne q (by simp [hq]))
          (fun q hq => by
            obtain ⟨h1, h2⟩ := hlt q (by simp [hq])
            exact ⟨fun w hw => by have := h1 w hw; omega, fun w hw => by have := h2 w hw; omega⟩)
        have hg1 := chainOrAux_gates base w1 0 r1s (hl1lt w1 (by simp)) (Nat.zero_le _)
          (fun w hw => hl1lt w (by simp [hw])) (fun _ _ => Nat.zero_le _) (Nat.zero_le _)
        have hg2 := chainOrAux_gates b1 w2 0 r2s (by have := hl2lt w2 (by simp); omega) (Nat.zero_le _)
          (fun w hw => by have := hl2lt w (by simp [hw]); omega) (fun _ _ => Nat.zero_le _) (Nat.zero_le _)
        have ho1 : r1.2 < b1 := by
          have := buildOr_out_lt base w1 r1s (hl1lt w1 (by simp))
          have h1 : b1 = base + r1.1.length := rfl
          have h2 : r1.2 < base + r1s.length := this
          omega
        have ho2 : r2.2 < b2 := by
          have := buildOr_out_lt b1 w2 r2s (by have := hl2lt w2 (by simp); omega)
          have h1 : b2 = b1 + r2.1.length := rfl
          have h2 : r2.2 < b1 + r2s.length := this
          omega
        refine ⟨?_, ?_, ?_⟩
        · intro j hj
          by_cases hj1 : j < r1.1.length
          · have hget : (r1.1 ++ r2.1 ++ res.1).getD j ⟨GateOp.or, []⟩ = r1.1.getD j ⟨GateOp.or, []⟩ := by
              rw [List.append_assoc, getD_append_left_lt _ _ _ _ hj1]
            change let g := (r1.1 ++ r2.1 ++ res.1).getD j ⟨GateOp.or, []⟩;
              g.op = GateOp.or ∧ g.inputs.length = 2 ∧ ∀ w ∈ g.inputs, w < base + j
            dsimp only
            rw [hget]
            have := hg1 j hj1
            exact ⟨this.1, this.2.1, this.2.2.1⟩
          · by_cases hj2 : j < r1.1.length + r2.1.length
            · have hget : (r1.1 ++ r2.1 ++ res.1).getD j ⟨GateOp.or, []⟩ =
                  r2.1.getD (j - r1.1.length) ⟨GateOp.or, []⟩ := by
                rw [getD_append_left_lt _ _ _ _ (by simp; omega)]
                simp only [List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_right (by omega)]
              change let g := (r1.1 ++ r2.1 ++ res.1).getD j ⟨GateOp.or, []⟩;
                g.op = GateOp.or ∧ g.inputs.length = 2 ∧ ∀ w ∈ g.inputs, w < base + j
              dsimp only
              rw [hget]
              have h2l : (chainOrAux b1 w2 r2s).1.length = r2.1.length := rfl
              have := hg2 (j - r1.1.length) (by rw [h2l]; omega)
              refine ⟨this.1, this.2.1, ?_⟩
              intro w hw
              have := this.2.2.1 w hw
              dsimp only [b1] at this
              omega
            · have hget : (r1.1 ++ r2.1 ++ res.1).getD j ⟨GateOp.or, []⟩ =
                  res.1.getD (j - (r1.1.length + r2.1.length)) ⟨GateOp.or, []⟩ := by
                simp only [List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_right (by simp; omega)]
                simp [List.length_append]
              change let g := (r1.1 ++ r2.1 ++ res.1).getD j ⟨GateOp.or, []⟩;
                g.op = GateOp.or ∧ g.inputs.length = 2 ∧ ∀ w ∈ g.inputs, w < base + j
              dsimp only
              rw [hget]
              have hj3 : j - (r1.1.length + r2.1.length) < res.1.length := by
                change j < (r1.1 ++ r2.1 ++ res.1).length at hj
                simp only [List.length_append] at hj
                omega
              have := hih.1 (j - (r1.1.length + r2.1.length)) hj3
              refine ⟨this.1, this.2.1, ?_⟩
              intro w hw
              have := this.2.2 w hw
              dsimp only [b2, b1] at this
              omega
        · intro idx hidx
          cases idx with
          | zero =>
            change r1.2 < base + (r1.1 ++ r2.1 ++ res.1).length ∧
                   r2.2 < base + (r1.1 ++ r2.1 ++ res.1).length
            simp only [List.length_append]
            dsimp only [b2, b1] at ho1 ho2
            omega
          | succ idx' =>
            have hsub := hih.2.1 idx' (by simp at hidx; exact hidx)
            have hb2 : b2 = base + r1.1.length + r2.1.length := rfl
            change (res.2[idx']'(by rw [buildBottom_len]; simp at hidx; exact hidx)).1 <
                     base + (r1.1 ++ r2.1 ++ res.1).length ∧
                   (res.2[idx']'(by rw [buildBottom_len]; simp at hidx; exact hidx)).2 <
                     base + (r1.1 ++ r2.1 ++ res.1).length
            simp only [List.length_append]
            have h1 : (res.2[idx']'(by rw [buildBottom_len]; simp at hidx; exact hidx)).1 < b2 + res.1.length := hsub.1
            have h2 : (res.2[idx']'(by rw [buildBottom_len]; simp at hidx; exact hidx)).2 < b2 + res.1.length := hsub.2
            omega
        · intro x hx idx hidx
          let x1 := wiresAux r1.1 x
          let x2 := wiresAux r2.1 x1
          have hx1len : x1.length = b1 := by rw [wiresAux_length, hx]
          have hx2len : x2.length = b2 := by rw [wiresAux_length, hx1len]
          have htot : wiresAux (r1.1 ++ r2.1 ++ res.1) x = wiresAux res.1 x2 := by
            rw [wiresAux_append, wiresAux_append]
          cases idx with
          | zero =>
            change (wiresAux (r1.1 ++ r2.1 ++ res.1) x).getD r1.2 false = _ ∧
                   (wiresAux (r1.1 ++ r2.1 ++ res.1) x).getD r2.2 false = _
            rw [htot]
            constructor
            · rw [wiresAux_getD_prefix res.1 x2 r1.2 (by dsimp only [b2, b1] at ho1 hx2len ⊢; omega),
                  wiresAux_getD_prefix r2.1 x1 r1.2 (by omega)]
              have hev := buildOr_eval x w1 r1s (by rw [hx]; exact hl1lt w1 (by simp))
                (fun u hu => by rw [hx]; exact hl1lt u (by simp [hu]))
              rw [hx] at hev
              exact hev
            · rw [wiresAux_getD_prefix res.1 x2 r2.2 (by omega)]
              have hev := buildOr_eval x1 w2 r2s (by rw [hx1len]; have := hl2lt w2 (by simp); dsimp only [b1]; omega)
                (fun u hu => by rw [hx1len]; have := hl2lt u (by simp [hu]); dsimp only [b1]; omega)
              rw [hx1len] at hev
              rw [hev]
              apply list_any_congr
              intro u hu
              exact wiresAux_getD_prefix r1.1 x u (by rw [hx]; exact hl2lt u hu)
          | succ idx' =>
            have hsub := hih.2.2 x2 hx2len idx' (by simp at hidx; exact hidx)
            change (wiresAux (r1.1 ++ r2.1 ++ res.1) x).getD
              (res.2[idx']'(by rw [buildBottom_len]; simp at hidx; exact hidx)).1 false = _ ∧
              (wiresAux (r1.1 ++ r2.1 ++ res.1) x).getD
              (res.2[idx']'(by rw [buildBottom_len]; simp at hidx; exact hidx)).2 false = _
            rw [htot]
            constructor
            · rw [hsub.1]
              apply list_any_congr
              intro u hu
              have hidx' : idx' < ps.length := by simp at hidx; exact hidx
              have hu_lt : u < base := (hlt (ps[idx']'hidx') (List.mem_cons_of_mem _ (List.getElem_mem hidx'))).1 u hu
              rw [wiresAux_getD_prefix r2.1 x1 u (by dsimp only [b1] at hx1len; omega),
                  wiresAux_getD_prefix r1.1 x u (by omega)]
            · rw [hsub.2]
              apply list_any_congr
              intro u hu
              have hidx' : idx' < ps.length := by simp at hidx; exact hidx
              have hu_lt : u < base := (hlt (ps[idx']'hidx') (List.mem_cons_of_mem _ (List.getElem_mem hidx'))).2 u hu
              rw [wiresAux_getD_prefix r2.1 x1 u (by dsimp only [b1] at hx1len; omega),
                  wiresAux_getD_prefix r1.1 x u (by omega)]

private theorem colorable_imp_layer {n k : Nat} (hk : 0 < k) (hn : 2 * k + 1 ≤ n)
    (D : Finset (Fin n × Fin n)) (hcol : Colorable D (guarded D) (2 * k)) :
    layerSpec n n k (D.filter (fun e => e.1 = e.2)) (D.filter (fun e => e.1 ≠ e.2)) := by
  classical
  obtain ⟨col, hproper⟩ := hcol
  let P := D.filter (fun e => e.1 = e.2)
  let Z := D.filter (fun e => e.1 ≠ e.2)
  let rowSafe : Finset (Fin n) := Finset.univ.filter fun i =>
    (i, i) ∈ D ∧ ∀ j : Fin n, j ≠ i → (i, j) ∉ D
  let colSafe : Finset (Fin n) := Finset.univ.filter fun i =>
    (i, i) ∈ D ∧ (∃ j : Fin n, j ≠ i ∧ (i, j) ∈ D) ∧ ∀ j : Fin n, j ≠ i → (j, i) ∉ D
  let U : Fin k → Finset (Fin n) := fun r =>
    (guarded D).filter fun i => (col i).val = 2 * r.val
  let V : Fin k → Finset (Fin n) := fun r =>
    (guarded D).filter fun i => (col i).val = 2 * r.val + 1
  let A1 : Fin k → Finset (Fin n) := fun r =>
    if r.val = 0 then U r ∪ rowSafe else U r
  let B1 : Fin k → Finset (Fin n) := fun r =>
    if r.val = 0 then V r ∪ colSafe else V r
  let A2 : Fin k → Finset (Fin n) := fun r =>
    if r.val = 0 then V r ∪ rowSafe else V r
  let B2 : Fin k → Finset (Fin n) := fun r =>
    if r.val = 0 then U r ∪ colSafe else U r
  let L1 : Fin k → List Nat := fun r =>
    (A1 r).toList.map Fin.val ++ (B1 r).toList.map (fun j => n + j.val)
  let L2 : Fin k → List Nat := fun r =>
    (A2 r).toList.map Fin.val ++ (B2 r).toList.map (fun j => n + j.val)
  have hL1_eval : ∀ (r : Fin k) (u v : Fin n),
      ((L1 r).any fun w => (oneEach u v).getD w false) = decide (u ∈ A1 r ∨ v ∈ B1 r) := by
    intro r u v
    apply Bool.eq_iff_iff.mpr
    simp only [L1, List.any_append, Bool.or_eq_true, List.any_eq_true, List.mem_map,
      Finset.mem_toList, decide_eq_true_eq]
    constructor
    · rintro (⟨_, ⟨a, ha, rfl⟩, hget⟩ | ⟨_, ⟨b, hb, rfl⟩, hget⟩)
      · rw [oneEach_getD_left u v a.val a.isLt] at hget
        left
        have : a = u := Fin.ext (of_decide_eq_true hget)
        rwa [← this]
      · rw [oneEach_getD_right u v b.val b.isLt] at hget
        right
        have : b = v := Fin.ext (of_decide_eq_true hget)
        rwa [← this]
    · rintro (hu | hv)
      · left; exact ⟨u.val, ⟨u, hu, rfl⟩, by rw [oneEach_getD_left u v u.val u.isLt]; simp⟩
      · right; exact ⟨n + v.val, ⟨v, hv, rfl⟩, by rw [oneEach_getD_right u v v.val v.isLt]; simp⟩
  have hL2_eval : ∀ (r : Fin k) (u v : Fin n),
      ((L2 r).any fun w => (oneEach u v).getD w false) = decide (u ∈ A2 r ∨ v ∈ B2 r) := by
    intro r u v
    apply Bool.eq_iff_iff.mpr
    simp only [L2, List.any_append, Bool.or_eq_true, List.any_eq_true, List.mem_map,
      Finset.mem_toList, decide_eq_true_eq]
    constructor
    · rintro (⟨_, ⟨a, ha, rfl⟩, hget⟩ | ⟨_, ⟨b, hb, rfl⟩, hget⟩)
      · rw [oneEach_getD_left u v a.val a.isLt] at hget
        left
        have : a = u := Fin.ext (of_decide_eq_true hget)
        rwa [← this]
      · rw [oneEach_getD_right u v b.val b.isLt] at hget
        right
        have : b = v := Fin.ext (of_decide_eq_true hget)
        rwa [← this]
    · rintro (hu | hv)
      · left; exact ⟨u.val, ⟨u, hu, rfl⟩, by rw [oneEach_getD_left u v u.val u.isLt]; simp⟩
      · right; exact ⟨n + v.val, ⟨v, hv, rfl⟩, by rw [oneEach_getD_right u v v.val v.isLt]; simp⟩
  have hterm_Z : ∀ (r : Fin k) (e : Fin n × Fin n), e ∈ Z →
      (decide (e.1 ∈ A1 r ∨ e.2 ∈ B1 r) && decide (e.1 ∈ A2 r ∨ e.2 ∈ B2 r)) = false := by
    intro r e he
    simp only [Z, Finset.mem_filter] at he
    obtain ⟨heD, hne⟩ := he
    have hnotRow : e.1 ∉ rowSafe := by
      simp only [rowSafe, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_forall,
        not_not]
      intro _
      exact ⟨e.2, Ne.symm hne, heD⟩
    have hnotCol : e.2 ∉ colSafe := by
      simp only [colSafe, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_forall,
        not_not]
      intro _ _
      exact ⟨e.1, hne, heD⟩
    have hA1 : e.1 ∈ A1 r ↔ e.1 ∈ U r := by
      dsimp only [A1]; split_ifs <;> simp [hnotRow]
    have hB1 : e.2 ∈ B1 r ↔ e.2 ∈ V r := by
      dsimp only [B1]; split_ifs <;> simp [hnotCol]
    have hA2 : e.1 ∈ A2 r ↔ e.1 ∈ V r := by
      dsimp only [A2]; split_ifs <;> simp [hnotRow]
    have hB2 : e.2 ∈ B2 r ↔ e.2 ∈ U r := by
      dsimp only [B2]; split_ifs <;> simp [hnotCol]
    rw [Bool.and_eq_false_iff]
    by_contra h
    push Not at h
    have h1 := of_decide_eq_true (Bool.eq_true_of_not_eq_false h.1)
    have h2 := of_decide_eq_true (Bool.eq_true_of_not_eq_false h.2)
    rw [hA1, hB1] at h1
    rw [hA2, hB2] at h2
    rcases h1 with h1U | h1V
    · rcases h2 with h2V | h2U
      · simp only [U, V, Finset.mem_filter] at h1U h2V
        omega
      · simp only [U, Finset.mem_filter] at h1U h2U
        have hce : col e.1 = col e.2 := Fin.ext (by omega)
        exact hproper e.1 h1U.1 e.2 h2U.1 ⟨hne, Or.inl heD⟩ hce
    · rcases h2 with h2V | h2U
      · simp only [V, Finset.mem_filter] at h1V h2V
        have hce : col e.1 = col e.2 := Fin.ext (by omega)
        exact hproper e.1 h2V.1 e.2 h1V.1 ⟨hne, Or.inl heD⟩ hce
      · simp only [U, V, Finset.mem_filter] at h1V h2U
        omega
  have hP_cov : ∀ e ∈ P, ∃ r : Fin k,
      decide (e.1 ∈ A1 r ∨ e.2 ∈ B1 r) = true ∧ decide (e.1 ∈ A2 r ∨ e.2 ∈ B2 r) = true := by
    intro e he
    simp only [P, Finset.mem_filter] at he
    obtain ⟨heD, heq⟩ := he
    rcases e with ⟨i, j⟩
    dsimp only at heq
    subst heq
    by_cases hr : ∀ y : Fin n, y ≠ i → (i, y) ∉ D
    · have hiR : i ∈ rowSafe := by
        simp only [rowSafe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨heD, hr⟩
      refine ⟨⟨0, hk⟩, ?_, ?_⟩
      · simp only [decide_eq_true_eq, A1, ↓reduceIte, Finset.mem_union]
        exact Or.inl (Or.inr hiR)
      · simp only [decide_eq_true_eq, A2, ↓reduceIte, Finset.mem_union]
        exact Or.inl (Or.inr hiR)
    · push Not at hr
      by_cases hc : ∀ y : Fin n, y ≠ i → (y, i) ∉ D
      · have hiC : i ∈ colSafe := by
          simp only [colSafe, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨heD, hr, hc⟩
        refine ⟨⟨0, hk⟩, ?_, ?_⟩
        · simp only [decide_eq_true_eq, B1, ↓reduceIte, Finset.mem_union]
          exact Or.inr (Or.inr hiC)
        · simp only [decide_eq_true_eq, B2, ↓reduceIte, Finset.mem_union]
          exact Or.inr (Or.inr hiC)
      · push Not at hc
        have hig : i ∈ guarded D := by
          simp [guarded, heD, hr, hc]
        let r : Fin k := ⟨(col i).val / 2, by have := (col i).isLt; omega⟩
        refine ⟨r, ?_, ?_⟩
        · by_cases hpar : (col i).val % 2 = 0
          · have hiU : i ∈ U r := by simp only [U, Finset.mem_filter, r]; exact ⟨hig, by omega⟩
            have : i ∈ A1 r := by dsimp only [A1]; split_ifs <;> simp [hiU]
            simp [this]
          · have hiV : i ∈ V r := by simp only [V, Finset.mem_filter, r]; exact ⟨hig, by omega⟩
            have : i ∈ B1 r := by dsimp only [B1]; split_ifs <;> simp [hiV]
            simp [this]
        · by_cases hpar : (col i).val % 2 = 0
          · have hiU : i ∈ U r := by simp only [U, Finset.mem_filter, r]; exact ⟨hig, by omega⟩
            have : i ∈ B2 r := by dsimp only [B2]; split_ifs <;> simp [hiU]
            simp [this]
          · have hiV : i ∈ V r := by simp only [V, Finset.mem_filter, r]; exact ⟨hig, by omega⟩
            have : i ∈ A2 r := by dsimp only [A2]; split_ifs <;> simp [hiV]
            simp [this]
  let act : Finset (Fin k) := Finset.univ.filter fun r => L1 r ≠ []
  by_cases hact : act = ∅
  · let C : Circuit := ⟨[⟨GateOp.and, [0, 1]⟩], n + n⟩
    have hn3 : 3 ≤ n := by omega
    refine ⟨C, 0, 1, Nat.zero_lt_one, hk, by simp [C, Circuit.size], by simp [C],
      by simp [C, Circuit.size], ?_, ?_, ?_, ?_⟩
    · intro j hj i hi
      simp [C] at hj
      subst hj
      simp [C, gateAt] at hi
      rcases hi with rfl | rfl <;> omega
    · intro j hj
      simp [C, Circuit.size] at hj
      subst hj
      simp only [C, gateAt, List.getD_cons_zero, Nat.not_lt_zero, ↓reduceIte,
        Nat.zero_add, Nat.zero_lt_one, List.length_cons, List.length_nil, true_and]
      intro w hw
      simp at hw
      rcases hw with rfl | rfl <;> omega
    · intro e he
      obtain ⟨r, hr1, _⟩ := hP_cov e he
      have hne1 : L1 r ≠ [] := by
        intro hnil
        have := hL1_eval r e.1 e.2
        rw [hnil] at this
        simp [hr1] at this
      have : r ∈ act := by simp [act, hne1]
      rw [hact] at this
      exact absurd this (Finset.notMem_empty _)
    · intro e _
      have heval : C.eval (oneEach e.1 e.2) =
          ((oneEach e.1 e.2).getD 0 false && (oneEach e.1 e.2).getD 1 false) := by
        simp only [Circuit.eval, Circuit.wires, C, List.foldl_cons, List.foldl_nil]
        rw [← oneEach_length e.1 e.2, getD_append_eq]
        simp [GateOp.eval]
      rw [heval, oneEach_getD_left e.1 e.2 0 (by omega), oneEach_getD_left e.1 e.2 1 (by omega)]
      cases h0 : decide (0 = e.1.val) with
      | false => rfl
      | true =>
        have h0' : e.1.val = 0 := (of_decide_eq_true h0).symm
        simp [h0']
  · have hact_ne : act.Nonempty := Finset.nonempty_iff_ne_empty.mpr hact
    let actList : List (Fin k) := act.toList
    have hq_eq : actList.length = act.card := Finset.length_toList act
    have hq0 : 0 < actList.length := by rw [hq_eq]; exact hact_ne.card_pos
    have hqk : actList.length ≤ k := by
      rw [hq_eq]
      calc act.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
        _ = k := by rw [Finset.card_univ, Fintype.card_fin]
    let ps : List (List Nat × List Nat) := actList.map fun r => (L1 r, L2 r)
    have hps_len : ps.length = actList.length := by simp [ps]
    have hps_ne : ∀ pr ∈ ps, pr.1 ≠ [] ∧ pr.2 ≠ [] := by
      intro pr hpr
      simp only [ps, List.mem_map] at hpr
      obtain ⟨r, hr, rfl⟩ := hpr
      have hr' : r ∈ act := (Finset.mem_toList.mp hr)
      simp only [act, Finset.mem_filter, Finset.mem_univ, true_and] at hr'
      refine ⟨hr', ?_⟩
      intro hnil
      change L2 r = [] at hnil
      have hne1 : (A1 r).Nonempty ∨ (B1 r).Nonempty := by
        by_contra h0
        push Not at h0
        apply hr'
        simp [L1, h0.1, h0.2]
      have hne2 : (A2 r).Nonempty ∨ (B2 r).Nonempty := by
        by_cases hr0 : r.val = 0
        · simp only [A1, B1, A2, B2, hr0, ↓reduceIte, Finset.union_nonempty] at hne1 ⊢
          rcases hne1 with (hU | hR) | (hV | hC)
          · exact Or.inr (Or.inl hU)
          · exact Or.inl (Or.inr hR)
          · exact Or.inl (Or.inl hV)
          · exact Or.inr (Or.inr hC)
        · simp only [A1, B1, A2, B2, hr0, ↓reduceIte] at hne1 ⊢
          rcases hne1 with hU | hV
          · exact Or.inr hU
          · exact Or.inl hV
      rcases hne2 with ⟨a, ha⟩ | ⟨b, hb⟩
      · have : a.val ∈ L2 r := by
          simp only [L2, List.mem_append, List.mem_map, Finset.mem_toList]
          left; exact ⟨a, ha, rfl⟩
        rw [hnil] at this; exact absurd this (List.not_mem_nil)
      · have : n + b.val ∈ L2 r := by
          simp only [L2, List.mem_append, List.mem_map, Finset.mem_toList]
          right; exact ⟨b, hb, rfl⟩
        rw [hnil] at this; exact absurd this (List.not_mem_nil)
    have hps_lt : ∀ pr ∈ ps, (∀ w ∈ pr.1, w < n + n) ∧ (∀ w ∈ pr.2, w < n + n) := by
      intro pr hpr
      simp only [ps, List.mem_map] at hpr
      obtain ⟨r, _, rfl⟩ := hpr
      constructor
      · intro w hw
        simp only [L1, List.mem_append, List.mem_map] at hw
        rcases hw with ⟨a, _, rfl⟩ | ⟨b, _, rfl⟩ <;> omega
      · intro w hw
        simp only [L2, List.mem_append, List.mem_map] at hw
        rcases hw with ⟨a, _, rfl⟩ | ⟨b, _, rfl⟩ <;> omega
    let bot := buildBottom (n + n) ps
    let p := bot.1.length
    let q := actList.length
    let mid : List Gate := bot.2.map fun pr => ⟨GateOp.and, [pr.1, pr.2]⟩
    have hmid_len : mid.length = q := by
      simp [mid, bot, buildBottom_len, hps_len, q]
    let midWires : List Nat := List.ofFn fun i : Fin q => n + n + p + i.val
    cases hmw : midWires with
    | nil =>
      have : midWires.length = q := by simp [midWires]
      rw [hmw] at this
      simp at this
      omega
    | cons w0 ws =>
      let top := buildOr (n + n + p + q) (w0 :: ws)
      let C : Circuit := ⟨bot.1 ++ mid ++ top.1, top.2⟩
      have hbot_props := buildBottom_props (n + n) ps hps_ne hps_lt
      have hws_len : ws.length = q - 1 := by
        have h1 : (w0 :: ws).length = q := by rw [← hmw]; simp [midWires]
        simp at h1; omega
      have htop_len : top.1.length = q - 1 := by
        dsimp only [top]
        rw [buildOr_len, hws_len]
      have hCsize : C.size = p + q + (q - 1) := by
        simp only [C, Circuit.size, List.length_append, p, hmid_len, htop_len]
      have hmw_mem : ∀ w ∈ (w0 :: ws), n + n + p ≤ w ∧ w < n + n + p + q := by
        intro w hw
        rw [← hmw] at hw
        simp only [midWires, List.mem_ofFn] at hw
        obtain ⟨i, rfl⟩ := hw
        omega
      have hw0_bounds := hmw_mem w0 (by simp)
      have htop_gates := chainOrAux_gates (n + n + p + q) w0 (n + n + p) ws
        hw0_bounds.2 hw0_bounds.1
        (fun w hw => (hmw_mem w (by simp [hw])).2)
        (fun w hw => (hmw_mem w (by simp [hw])).1)
        (by omega)
      have hout_lo : n + n + p ≤ C.output :=
        buildOr_out_ge (n + n + p + q) w0 ws (n + n + p) hw0_bounds.2 hw0_bounds.1 (by omega)
      have hout_hi : C.output < n + n + C.size := by
        have hlt := buildOr_out_lt (n + n + p + q) w0 ws hw0_bounds.2
        change top.2 < n + n + C.size
        dsimp only [top]
        rw [hCsize]
        omega
      have hgates_all : ∀ j < C.size,
          let g := gateAt C j
          g.inputs.length = 2 ∧
          (if j < p then g.op = GateOp.or
           else if j < p + q then g.op = GateOp.and ∧ ∀ w ∈ g.inputs, w < n + n + p
           else g.op = GateOp.or ∧ ∀ w ∈ g.inputs, n + n + p ≤ w) := by
        intro j hj
        by_cases hj1 : j < p
        · have hget : gateAt C j = bot.1.getD j ⟨GateOp.or, []⟩ := by
            simp only [gateAt, C]
            rw [List.append_assoc, getD_append_left_lt _ _ _ _ hj1]
          dsimp only
          rw [hget]
          simp only [hj1, ↓reduceIte]
          have hb := hbot_props.1 j hj1
          exact ⟨hb.2.1, hb.1⟩
        · by_cases hj2 : j < p + q
          · have hidx : j - p < ps.length := by rw [hps_len]; omega
            have hget : gateAt C j = ⟨GateOp.and, [(bot.2[j - p]'(by rw [buildBottom_len]; exact hidx)).1,
                (bot.2[j - p]'(by rw [buildBottom_len]; exact hidx)).2]⟩ := by
              simp only [gateAt, C]
              rw [getD_append_left_lt _ _ _ _ (by simp [hmid_len]; omega)]
              simp only [List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_right (by omega)]
              have hlenm : j - p < mid.length := by rw [hmid_len]; omega
              rw [List.getElem?_eq_getElem hlenm]
              simp [mid]
            dsimp only
            rw [hget]
            simp only [hj1, hj2, ↓reduceIte, List.length_cons, List.length_nil, true_and]
            have hpr := hbot_props.2.1 (j - p) hidx
            intro w hw
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            · exact hpr.1
            · exact hpr.2
          · have hj3 : j - (p + q) < top.1.length := by rw [hCsize] at hj; omega
            have hget : gateAt C j = top.1.getD (j - (p + q)) ⟨GateOp.or, []⟩ := by
              simp only [gateAt, C, List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_right (by simp [hmid_len]; omega)]
              simp [hmid_len]
              rfl
            dsimp only
            rw [hget]
            simp only [hj1, hj2, ↓reduceIte]
            have ht := htop_gates (j - (p + q)) hj3
            exact ⟨ht.2.1, ht.1, ht.2.2.2⟩
      have hrb : ReadsBack (n + n) C := by
        intro j hj i hi
        by_cases hj1 : j < p
        · have hget : gateAt C j = bot.1.getD j ⟨GateOp.or, []⟩ := by
            simp only [gateAt, C]
            rw [List.append_assoc, getD_append_left_lt _ _ _ _ hj1]
          rw [hget] at hi
          exact (hbot_props.1 j hj1).2.2 i hi
        · by_cases hj2 : j < p + q
          · have hg := hgates_all j hj
            simp only [hj1, hj2, ↓reduceIte] at hg
            have := hg.2.2 i hi
            omega
          · have hj3 : j - (p + q) < top.1.length := by
              change j < C.size at hj
              rw [hCsize] at hj
              omega
            have hget : gateAt C j = top.1.getD (j - (p + q)) ⟨GateOp.or, []⟩ := by
              simp only [gateAt, C, List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_right (by simp [hmid_len]; omega)]
              simp [hmid_len]
              rfl
            rw [hget] at hi
            have := (htop_gates (j - (p + q)) hj3).2.2.1 i hi
            omega
      have hmid_eval : ∀ (u v : Fin n) (idx : Nat) (hidx : idx < q),
          (wiresAux (bot.1 ++ mid) (oneEach u v)).getD (n + n + p + idx) false =
            (decide (u ∈ A1 actList[idx] ∨ v ∈ B1 actList[idx]) &&
             decide (u ∈ A2 actList[idx] ∨ v ∈ B2 actList[idx])) := by
        intro u v idx hidx
        let x := oneEach u v
        have hxlen : x.length = n + n := oneEach_length u v
        let Cbm : Circuit := ⟨bot.1 ++ mid, 0⟩
        have hrb_bm : ReadsBack x.length Cbm := by
          intro j hj i hi
          rw [hxlen]
          by_cases hj1 : j < p
          · have hget : gateAt Cbm j = bot.1.getD j ⟨GateOp.or, []⟩ := by
              simp only [gateAt, Cbm]
              rw [getD_append_left_lt _ _ _ _ hj1]
            rw [hget] at hi
            exact (hbot_props.1 j hj1).2.2 i hi
          · have hidx' : j - p < ps.length := by
              simp only [Cbm, List.length_append, p, hmid_len, hps_len] at hj ⊢
              omega
            have hget : gateAt Cbm j = ⟨GateOp.and, [(bot.2[j - p]'(by rw [buildBottom_len]; exact hidx')).1,
                (bot.2[j - p]'(by rw [buildBottom_len]; exact hidx')).2]⟩ := by
              simp only [gateAt, Cbm, List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_right (by omega)]
              have hlenm : j - p < mid.length := by rw [hmid_len]; rw [hps_len] at hidx'; exact hidx'
              rw [List.getElem?_eq_getElem hlenm]
              simp [mid]
            rw [hget] at hi
            have hpr := hbot_props.2.1 (j - p) hidx'
            have hpr1 : (bot.2[j - p]'(by rw [buildBottom_len]; exact hidx')).1 < n + n + p := hpr.1
            have hpr2 : (bot.2[j - p]'(by rw [buildBottom_len]; exact hidx')).2 < n + n + p := hpr.2
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl <;> omega
        have hj_bm : p + idx < Cbm.gates.length := by
          simp [Cbm, List.length_append, p, hmid_len]; omega
        have heq_w : x.length + (p + idx) = n + n + p + idx := by rw [hxlen]; omega
        have hgate_bm : gateAt Cbm (p + idx) =
            ⟨GateOp.and, [(bot.2[idx]'(by rw [buildBottom_len, hps_len]; exact hidx)).1,
                          (bot.2[idx]'(by rw [buildBottom_len, hps_len]; exact hidx)).2]⟩ := by
          simp only [gateAt, Cbm, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
          rw [List.getElem?_eq_getElem (by rw [hmid_len]; exact hidx)]
          simp [mid]
        have hwg := wires_getD_gate Cbm x (p + idx) hj_bm hrb_bm
        rw [heq_w, hgate_bm] at hwg
        change (Cbm.wires x).getD (n + n + p + idx) false = _
        rw [hwg]
        simp only [List.map, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true]
        have hidx_ps : idx < ps.length := by rw [hps_len]; exact hidx
        have hpr := hbot_props.2.1 idx hidx_ps
        have hbev := hbot_props.2.2 x hxlen idx hidx_ps
        have hCbm_eq : Cbm.wires x = wiresAux mid (wiresAux bot.1 x) := by
          simp [Cbm, wires_eq_wiresAux, wiresAux_append]
        have hbot_len : (wiresAux bot.1 x).length = n + n + p := by
          rw [wiresAux_length, hxlen]
        have hpr1 : (bot.2[idx]'(by rw [buildBottom_len]; exact hidx_ps)).1 < (wiresAux bot.1 x).length := by
          rw [hbot_len]; exact hpr.1
        have hpr2 : (bot.2[idx]'(by rw [buildBottom_len]; exact hidx_ps)).2 < (wiresAux bot.1 x).length := by
          rw [hbot_len]; exact hpr.2
        rw [hCbm_eq, wiresAux_getD_prefix mid _ _ hpr1,
            wiresAux_getD_prefix mid _ _ hpr2, hbev.1, hbev.2]
        have hps_idx : ps[idx] = (L1 actList[idx], L2 actList[idx]) := by simp [ps]
        rw [hps_idx, hL1_eval, hL2_eval]
      have hCeval : ∀ u v : Fin n,
          C.eval (oneEach u v) =
            decide (∃ i : Fin q,
              (decide (u ∈ A1 actList[i.val] ∨ v ∈ B1 actList[i.val]) &&
               decide (u ∈ A2 actList[i.val] ∨ v ∈ B2 actList[i.val])) = true) := by
        intro u v
        let xb := wiresAux (bot.1 ++ mid) (oneEach u v)
        have hxblen : xb.length = n + n + p + q := by
          rw [wiresAux_length, oneEach_length, List.length_append, hmid_len]
          omega
        have hCe : C.eval (oneEach u v) = (wiresAux top.1 xb).getD top.2 false := by
          simp only [Circuit.eval, C, wires_eq_wiresAux, wiresAux_append, xb]
        rw [hCe]
        have hev := buildOr_eval xb w0 ws (by rw [hxblen]; exact hw0_bounds.2)
          (fun w hw => by rw [hxblen]; exact (hmw_mem w (by simp [hw])).2)
        rw [hxblen] at hev
        rw [hev, ← hmw]
        apply Bool.eq_iff_iff.mpr
        simp only [midWires, List.any_eq_true, List.mem_ofFn, decide_eq_true_eq]
        constructor
        · rintro ⟨_, ⟨i, rfl⟩, hi⟩
          refine ⟨i, ?_⟩
          rwa [hmid_eval u v i.val i.isLt] at hi
        · rintro ⟨i, hi⟩
          refine ⟨n + n + p + i.val, ⟨i, rfl⟩, ?_⟩
          rwa [hmid_eval u v i.val i.isLt]
      refine ⟨C, p, q, hq0, hqk, by rw [hCsize]; omega, hout_lo, hout_hi, hrb, hgates_all, ?_, ?_⟩
      · intro e he
        rw [hCeval]
        simp only [decide_eq_true_eq]
        obtain ⟨r, hr1, hr2⟩ := hP_cov e he
        have hne1 : L1 r ≠ [] := by
          intro hnil
          have := hL1_eval r e.1 e.2
          rw [hnil] at this
          simp [hr1] at this
        have hmem : r ∈ actList := Finset.mem_toList.mpr (by simp [act, hne1])
        obtain ⟨idx, hidx, hreq⟩ := List.getElem_of_mem hmem
        refine ⟨⟨idx, hidx⟩, ?_⟩
        rw [hreq, hr1, hr2]
        rfl
      · intro e he
        rw [hCeval]
        simp only [decide_eq_false_iff_not, not_exists]
        intro i hi
        have hz := hterm_Z actList[i.val] e he
        rw [hi] at hz
        exact Bool.noConfusion hz

private theorem exists_minimal_noncolorable {n m : Nat} (D : Finset (Fin n × Fin n))
    (S0 : Finset (Fin n)) (hnc : ¬ Colorable D S0 m) :
    ∃ S ⊆ S0, ¬ Colorable D S m ∧ ∀ v ∈ S, Colorable D (S.erase v) m := by
  induction hn : S0.card using Nat.strong_induction_on generalizing S0 with
  | ind c ih =>
    by_cases hmin : ∀ v ∈ S0, Colorable D (S0.erase v) m
    · exact ⟨S0, Finset.Subset.rfl, hnc, hmin⟩
    · push Not at hmin
      obtain ⟨v, hv, hnc'⟩ := hmin
      have hcard : (S0.erase v).card < c := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hv
      obtain ⟨S, hSsub, hSnc, hSmin⟩ := ih (S0.erase v).card hcard (S0.erase v) hnc' rfl
      exact ⟨S, Finset.Subset.trans hSsub (Finset.erase_subset v S0), hSnc, hSmin⟩

private theorem min_noncolorable_deg {n m : Nat} (D : Finset (Fin n × Fin n))
    (S : Finset (Fin n)) (hnc : ¬ Colorable D S m)
    (hmin : ∀ v ∈ S, Colorable D (S.erase v) m) :
    ∀ v ∈ S, m ≤ (S.filter (adjOf D v)).card := by
  intro v hv
  by_contra hlt
  push Not at hlt
  obtain ⟨f, hf⟩ := hmin v hv
  let used : Finset (Fin m) := (S.filter (adjOf D v)).image f
  have hused : used.card < (Finset.univ : Finset (Fin m)).card := by
    calc used.card ≤ (S.filter (adjOf D v)).card := Finset.card_image_le
      _ < m := hlt
      _ = (Finset.univ : Finset (Fin m)).card := by rw [Finset.card_univ, Fintype.card_fin]
  obtain ⟨c, _, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused
  apply hnc
  refine ⟨fun x => if x = v then c else f x, ?_⟩
  intro i hi j hj hadj
  by_cases hiv : i = v
  · subst hiv
    have hjv : j ≠ i := Ne.symm hadj.1
    simp only [↓reduceIte, hjv]
    intro heq
    apply hc_not
    simp only [used, Finset.mem_image, Finset.mem_filter]
    exact ⟨j, ⟨hj, hadj⟩, heq.symm⟩
  · by_cases hjv : j = v
    · subst hjv
      simp only [hiv, ↓reduceIte]
      intro heq
      apply hc_not
      simp only [used, Finset.mem_image, Finset.mem_filter]
      refine ⟨i, ⟨hi, ?_⟩, heq⟩
      exact ⟨Ne.symm hadj.1, hadj.2.symm⟩
    · simp only [hiv, hjv, ↓reduceIte]
      exact hf i (Finset.mem_erase.mpr ⟨hiv, hi⟩) j (Finset.mem_erase.mpr ⟨hjv, hj⟩) hadj

private theorem card_ge_and_eq {n k : Nat} (hk : 0 < k) (hn : 2 * k + 1 ≤ n)
    (D : Finset (Fin n × Fin n))
    (hbad : ¬ layerSpec n n k (D.filter (fun e => e.1 = e.2)) (D.filter (fun e => e.1 ≠ e.2))) :
    (2 * k + 1) * (k + 1) ≤ D.card ∧
    (D.card = (2 * k + 1) * (k + 1) →
      ∃ S : Finset (Fin n), S.card = 2 * k + 1 ∧
        (∀ i, (i, i) ∈ D ↔ i ∈ S) ∧
        (∀ e ∈ D, e.1 ∈ S ∧ e.2 ∈ S) ∧
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ((i, j) ∈ D ↔ (j, i) ∉ D)) ∧
        ∀ i ∈ S, (∃ j ∈ S, i ≠ j ∧ (i, j) ∈ D) ∧ (∃ j ∈ S, i ≠ j ∧ (j, i) ∈ D)) := by
  have hnc : ¬ Colorable D (guarded D) (2 * k) := fun hc => hbad (colorable_imp_layer hk hn D hc)
  obtain ⟨S, hSsub, hSnc, hSmin⟩ := exists_minimal_noncolorable D (guarded D) hnc
  have hdeg := min_noncolorable_deg D S hSnc hSmin
  have hSne : S.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    apply hSnc
    refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
    intro i hi
    rw [h0] at hi
    exact absurd hi (Finset.notMem_empty _)
  have hScard : 2 * k + 1 ≤ S.card := by
    obtain ⟨v, hv⟩ := hSne
    have hsub : S.filter (adjOf D v) ⊆ S.erase v := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_erase] at hw ⊢
      exact ⟨Ne.symm hw.2.1, hw.1⟩
    have h1 := hdeg v hv
    have h2 : (S.filter (adjOf D v)).card ≤ (S.erase v).card := Finset.card_le_card hsub
    have h3 : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hv
    have h4 : 1 ≤ S.card := Finset.card_pos.mpr ⟨v, hv⟩
    omega
  let diagD := D.filter (fun e => e.1 = e.2)
  let offD := D.filter (fun e => e.1 ≠ e.2)
  have hDsplit : D.card = diagD.card + offD.card :=
    (card_filter_split D (fun e => e.1 = e.2)).symm
  let Sdiag : Finset (Fin n × Fin n) := S.image (fun i => (i, i))
  have hSdiag_sub : Sdiag ⊆ diagD := by
    intro e he
    simp only [Sdiag, Finset.mem_image] at he
    obtain ⟨i, hi, rfl⟩ := he
    have hig := hSsub hi
    simp only [guarded, Finset.mem_filter, Finset.mem_univ, true_and] at hig
    simp [diagD, hig.1]
  have hSdiag_card : Sdiag.card = S.card := by
    apply Finset.card_image_of_injective
    intro a b hab
    exact (Prod.mk.inj hab).1
  have hdiag_ge : S.card ≤ diagD.card := by
    rw [← hSdiag_card]
    exact Finset.card_le_card hSdiag_sub
  let symOff : Finset (Fin n × Fin n) := offD ∪ offD.image Prod.swap
  have hsym_le : symOff.card ≤ 2 * offD.card := by
    have h1 : symOff.card ≤ offD.card + (offD.image Prod.swap).card :=
      Finset.card_union_le offD (offD.image Prod.swap)
    have h2 : (offD.image Prod.swap).card = offD.card :=
      Finset.card_image_of_injective offD Prod.swap_injective
    omega
  let ES : Finset (Fin n × Fin n) :=
    S.biUnion fun i => (S.filter (adjOf D i)).image fun j => (i, j)
  have hES_sub : ES ⊆ symOff := by
    intro e he
    simp only [ES, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at he
    obtain ⟨i, _, j, ⟨_, hne, hij⟩, rfl⟩ := he
    simp only [symOff, Finset.mem_union, Finset.mem_image, offD, Finset.mem_filter]
    rcases hij with h1 | h2
    · left; exact ⟨h1, hne⟩
    · right; exact ⟨(j, i), ⟨h2, Ne.symm hne⟩, rfl⟩
  have hES_card : ES.card = ∑ i ∈ S, (S.filter (adjOf D i)).card := by
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.card_image_of_injective
      intro a b hab
      exact (Prod.mk.inj hab).2
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_image] at he1 he2
      obtain ⟨_, _, rfl⟩ := he1
      obtain ⟨_, _, h2⟩ := he2
      exact hij (Prod.mk.inj h2).1.symm
  have hES_ge : S.card * (2 * k) ≤ ES.card := by
    rw [hES_card]
    calc S.card * (2 * k) = ∑ _i ∈ S, 2 * k := by simp
      _ ≤ ∑ i ∈ S, (S.filter (adjOf D i)).card := Finset.sum_le_sum fun i hi => hdeg i hi
  have hoff_ge : S.card * k ≤ offD.card := by
    have h1 : ES.card ≤ symOff.card := Finset.card_le_card hES_sub
    have h2 : S.card * (2 * k) = 2 * (S.card * k) := by ring
    omega
  have hD_ge_S : S.card * (k + 1) ≤ D.card := by
    have : S.card * (k + 1) = S.card + S.card * k := by ring
    omega
  have hD_ge : (2 * k + 1) * (k + 1) ≤ D.card := by
    have hmul : (2 * k + 1) * (k + 1) ≤ S.card * (k + 1) := Nat.mul_le_mul_right (k + 1) hScard
    omega
  refine ⟨hD_ge, ?_⟩
  intro hDeq
  have hScard_eq : S.card = 2 * k + 1 := by
    by_contra hne
    have hgt : 2 * k + 2 ≤ S.card := by omega
    have hmul : (2 * k + 2) * (k + 1) ≤ S.card * (k + 1) := Nat.mul_le_mul_right (k + 1) hgt
    have : (2 * k + 2) * (k + 1) = (2 * k + 1) * (k + 1) + (k + 1) := by ring
    omega
  have hdiag_eq : diagD.card = S.card := by
    have h1 : S.card * (k + 1) = S.card + S.card * k := by ring
    have h2 : S.card * (k + 1) = (2 * k + 1) * (k + 1) := by rw [hScard_eq]
    omega
  have hoff_eq : offD.card = S.card * k := by
    have h1 : S.card * (k + 1) = S.card + S.card * k := by ring
    have h2 : S.card * (k + 1) = (2 * k + 1) * (k + 1) := by rw [hScard_eq]
    omega
  have hSdiag_eq : Sdiag = diagD :=
    Finset.eq_of_subset_of_card_le hSdiag_sub (by rw [hSdiag_card, hdiag_eq])
  have hES_le_sym : ES.card ≤ symOff.card := Finset.card_le_card hES_sub
  have h2k_eq : S.card * (2 * k) = 2 * (S.card * k) := by ring
  have hsym_eq : symOff.card = 2 * offD.card := by omega
  have hES_eq_sym : ES.card = symOff.card := by omega
  have hES_eq : ES = symOff := Finset.eq_of_subset_of_card_le hES_sub (by omega)
  have hdisj : Disjoint offD (offD.image Prod.swap) := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    have hun := Finset.card_union_add_card_inter offD (offD.image Prod.swap)
    have h2 : (offD.image Prod.swap).card = offD.card :=
      Finset.card_image_of_injective offD Prod.swap_injective
    have hint : (offD ∩ offD.image Prod.swap).card = 0 := by
      change symOff.card + (offD ∩ offD.image Prod.swap).card = _ at hun
      omega
    exact Finset.card_eq_zero.mp hint
  have hdeg_eq : ∀ i ∈ S, (S.filter (adjOf D i)).card = 2 * k := by
    intro i hi
    have hle_er : ∀ x ∈ S, (S.filter (adjOf D x)).card ≤ 2 * k := by
      intro x hx
      have hsub : S.filter (adjOf D x) ⊆ S.erase x := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_erase] at hw ⊢
        exact ⟨Ne.symm hw.2.1, hw.1⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hx, hScard_eq] at hle
      omega
    have hge_i := hdeg i hi
    have hle_i := hle_er i hi
    omega
  have hdiag_iff : ∀ i, (i, i) ∈ D ↔ i ∈ S := by
    intro i
    have hmem : (i, i) ∈ diagD ↔ (i, i) ∈ Sdiag := by rw [hSdiag_eq]
    simp only [diagD, Sdiag, Finset.mem_filter, Finset.mem_image, Prod.mk.injEq, and_true] at hmem
    constructor
    · intro h
      obtain ⟨j, hj, hji, _⟩ := hmem.mp h
      rwa [← hji]
    · intro h
      exact hmem.mpr ⟨i, h, rfl, rfl⟩
  have hmemS : ∀ e ∈ D, e.1 ∈ S ∧ e.2 ∈ S := by
    intro e he
    by_cases heq : e.1 = e.2
    · rcases e with ⟨a, b⟩
      dsimp only at heq
      subst heq
      have ha : a ∈ S := (hdiag_iff a).mp he
      exact ⟨ha, ha⟩
    · have hoff : e ∈ offD := by simp [offD, he, heq]
      have hsym : e ∈ symOff := Finset.mem_union_left _ hoff
      rw [← hES_eq] at hsym
      simp only [ES, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hsym
      obtain ⟨i, hi, j, ⟨hj, _⟩, hij⟩ := hsym
      rw [← hij]
      exact ⟨hi, hj⟩
  refine ⟨S, hScard_eq, hdiag_iff, hmemS, ?_, ?_⟩
  · intro i hi j hj hne
    have hsub : S.filter (adjOf D i) ⊆ S.erase i := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_erase] at hw ⊢
      exact ⟨Ne.symm hw.2.1, hw.1⟩
    have hfeq : S.filter (adjOf D i) = S.erase i :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hi, hScard_eq, hdeg_eq i hi]; omega)
    have hj_adj : adjOf D i j := by
      have : j ∈ S.filter (adjOf D i) := by rw [hfeq]; exact Finset.mem_erase.mpr ⟨Ne.symm hne, hj⟩
      exact (Finset.mem_filter.mp this).2
    constructor
    · intro hij hji
      have h1 : (i, j) ∈ offD := by simp [offD, hij, hne]
      have h2 : (i, j) ∈ offD.image Prod.swap := by
        simp only [Finset.mem_image, offD, Finset.mem_filter]
        exact ⟨(j, i), ⟨hji, Ne.symm hne⟩, rfl⟩
      exact Finset.disjoint_left.mp hdisj h1 h2
    · intro hnotji
      rcases hj_adj.2 with h1 | h2
      · exact h1
      · exact absurd h2 hnotji
  · intro i hi
    have hig := hSsub hi
    simp only [guarded, Finset.mem_filter, Finset.mem_univ, true_and] at hig
    obtain ⟨_, ⟨jo, hjo_ne, hjoD⟩, ⟨ji, hji_ne, hjiD⟩⟩ := hig
    exact ⟨⟨jo, (hmemS (i, jo) hjoD).2, Ne.symm hjo_ne, hjoD⟩,
           ⟨ji, (hmemS (ji, i) hjiD).1, Ne.symm hji_ne, hjiD⟩⟩

private theorem struct_imp_bad_eq {n k : Nat} (D : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (hScard : S.card = 2 * k + 1)
    (hdiag : ∀ i, (i, i) ∈ D ↔ i ∈ S)
    (hmemS : ∀ e ∈ D, e.1 ∈ S ∧ e.2 ∈ S)
    (htourn : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ((i, j) ∈ D ↔ (j, i) ∉ D))
    (hguard : ∀ i ∈ S, (∃ j ∈ S, i ≠ j ∧ (i, j) ∈ D) ∧ (∃ j ∈ S, i ≠ j ∧ (j, i) ∈ D)) :
    ¬ layerSpec n n k (D.filter (fun e => e.1 = e.2)) (D.filter (fun e => e.1 ≠ e.2)) ∧
    D.card = (2 * k + 1) * (k + 1) := by
  constructor
  · intro hl
    obtain ⟨f, hf⟩ := layer_imp_colorable D hl
    have hSsub : S ⊆ guarded D := by
      intro i hi
      obtain ⟨⟨jo, _, hjo_ne, hjoD⟩, ⟨ji, _, hji_ne, hjiD⟩⟩ := hguard i hi
      simp only [guarded, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(hdiag i).mpr hi, ⟨jo, Ne.symm hjo_ne, hjoD⟩, ⟨ji, Ne.symm hji_ne, hjiD⟩⟩
    have hinj : Set.InjOn f (S : Set (Fin n)) := by
      intro i hi j hj hfeq
      by_contra hne
      have hadj : adjOf D i j := by
        refine ⟨hne, ?_⟩
        by_cases hij : (i, j) ∈ D
        · exact Or.inl hij
        · exact Or.inr (by_contra fun hji => hij ((htourn i hi j hj hne).mpr hji))
      exact hf i (hSsub hi) j (hSsub hj) hadj hfeq
    have hle : S.card ≤ (Finset.univ : Finset (Fin (2 * k))).card := by
      calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin (2 * k))).card := Finset.card_le_univ _
    rw [Finset.card_univ, Fintype.card_fin, hScard] at hle
    omega
  · let diagD := D.filter (fun e => e.1 = e.2)
    let offD := D.filter (fun e => e.1 ≠ e.2)
    have hDsplit : D.card = diagD.card + offD.card :=
      (card_filter_split D (fun e => e.1 = e.2)).symm
    have hdiag_eq : diagD = S.image (fun i => (i, i)) := by
      ext e
      rcases e with ⟨a, b⟩
      simp only [diagD, Finset.mem_filter, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨hD, rfl⟩
        exact ⟨a, (hdiag a).mp hD, rfl, rfl⟩
      · rintro ⟨i, hi, rfl, rfl⟩
        exact ⟨(hdiag i).mpr hi, rfl⟩
    have hdiag_card : diagD.card = 2 * k + 1 := by
      rw [hdiag_eq, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), hScard]
    let offS : Finset (Fin n × Fin n) := (S ×ˢ S).filter (fun e => e.1 ≠ e.2)
    have hoffS_card : offS.card = (2 * k + 1) * (2 * k) := by
      have h1 : (S ×ˢ S).card = ((S ×ˢ S).filter (fun e => e.1 = e.2)).card + offS.card :=
        (card_filter_split (S ×ˢ S) (fun e => e.1 = e.2)).symm
      have h2 : (S ×ˢ S).filter (fun e => e.1 = e.2) = S.image (fun i => (i, i)) := by
        ext e
        rcases e with ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
        · rintro ⟨i, hi, rfl, rfl⟩; exact ⟨⟨hi, hi⟩, rfl⟩
      have h3 : ((S ×ˢ S).filter (fun e => e.1 = e.2)).card = 2 * k + 1 := by
        rw [h2, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), hScard]
      rw [Finset.card_product, hScard] at h1
      have : (2 * k + 1) * (2 * k + 1) = (2 * k + 1) + (2 * k + 1) * (2 * k) := by ring
      omega
    have hunion : offD ∪ offD.image Prod.swap = offS := by
      ext e
      rcases e with ⟨a, b⟩
      simp only [Finset.mem_union, Finset.mem_image, offD, offS, Finset.mem_filter,
        Finset.mem_product]
      constructor
      · rintro (⟨hD, hne⟩ | ⟨⟨c, d⟩, ⟨hD, hne⟩, hsw⟩)
        · exact ⟨hmemS (a, b) hD, hne⟩
        · rcases Prod.mk.inj hsw with ⟨rfl, rfl⟩
          exact ⟨⟨(hmemS (c, d) hD).2, (hmemS (c, d) hD).1⟩, Ne.symm hne⟩
      · rintro ⟨⟨ha, hb⟩, hne⟩
        by_cases h1 : (a, b) ∈ D
        · left; exact ⟨h1, hne⟩
        · right
          have h2 : (b, a) ∈ D := by_contra fun hn2 => h1 ((htourn a ha b hb hne).mpr hn2)
          exact ⟨(b, a), ⟨h2, Ne.symm hne⟩, rfl⟩
    have hdisj : Disjoint offD (offD.image Prod.swap) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [offD, Finset.mem_filter, Finset.mem_image] at he1 he2
      obtain ⟨⟨c, d⟩, ⟨hcd, _⟩, hsw⟩ := he2
      rcases e with ⟨a, b⟩
      rcases Prod.mk.inj hsw with ⟨rfl, rfl⟩
      have hba := hmemS (d, c) he1.1
      exact (htourn d hba.1 c hba.2 he1.2).mp he1.1 hcd
    have hoff_card : offD.card = (2 * k + 1) * k := by
      have h1 := Finset.card_union_of_disjoint hdisj
      rw [hunion, hoffS_card, Finset.card_image_of_injective offD Prod.swap_injective] at h1
      have : (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) := by ring
      omega
    rw [hDsplit, hdiag_card, hoff_card]
    ring

private theorem exists_cyclic {n k : Nat} (hk : 0 < k) (hn : 2 * k + 1 ≤ n) :
    ∃ D : Finset (Fin n × Fin n),
      ¬ layerSpec n n k (D.filter (fun e => e.1 = e.2)) (D.filter (fun e => e.1 ≠ e.2)) ∧
      D.card = (2 * k + 1) * (k + 1) := by
  let m := 2 * k + 1
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < m
  have hScard : S.card = m := by
    have hbij : S = (Finset.univ : Finset (Fin m)).image (fun x : Fin m => ⟨x.val, by omega⟩) := by
      ext i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      · rintro ⟨x, rfl⟩; exact x.isLt
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))]
    simp
  let D : Finset (Fin n × Fin n) := (S ×ˢ S).filter fun e =>
    e.1 = e.2 ∨ (e.2.val + m - e.1.val) % m ≤ k
  refine ⟨D, struct_imp_bad_eq D S hScard ?_ ?_ ?_ ?_⟩
  · intro i
    simp only [D, Finset.mem_filter, Finset.mem_product, true_or, and_true, and_self]
  · intro e he
    simp only [D, Finset.mem_filter, Finset.mem_product] at he
    exact he.1
  · intro i hi j hj hne
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hval_ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
    have h1_pos : 0 < (j.val + m - i.val) % m := by
      by_cases hle : i.val < j.val
      · have heq : (j.val + m - i.val) % m = j.val - i.val := by
          have : j.val + m - i.val = (j.val - i.val) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have heq : (j.val + m - i.val) % m = j.val + m - i.val :=
          Nat.mod_eq_of_lt (by omega)
        omega
    have hsum : (j.val + m - i.val) % m + (i.val + m - j.val) % m = m := by
      by_cases hle : i.val < j.val
      · have h1 : (j.val + m - i.val) % m = j.val - i.val := by
          have : j.val + m - i.val = (j.val - i.val) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (i.val + m - j.val) % m = i.val + m - j.val :=
          Nat.mod_eq_of_lt (by omega)
        omega
      · have h1 : (j.val + m - i.val) % m = j.val + m - i.val :=
          Nat.mod_eq_of_lt (by omega)
        have h2 : (i.val + m - j.val) % m = i.val - j.val := by
          have : i.val + m - j.val = (i.val - j.val) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    simp only [D, Finset.mem_filter, Finset.mem_product, hne, Ne.symm hne, false_or,
      S, Finset.mem_univ, true_and, hi, hj, true_and]
    omega
  · intro i hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    let jo : Fin n := ⟨(i.val + 1) % m, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m); omega⟩
    let ji : Fin n := ⟨(i.val + 2 * k) % m, by have := Nat.mod_lt (i.val + 2 * k) (by omega : 0 < m); omega⟩
    have hjoS : jo ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, jo]
      exact Nat.mod_lt _ (by omega)
    have hjiS : ji ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ji]
      exact Nat.mod_lt _ (by omega)
    have hjo_d : (jo.val + m - i.val) % m = 1 := by
      dsimp only [jo]
      by_cases htop : i.val + 1 < m
      · rw [Nat.mod_eq_of_lt htop]
        have : i.val + 1 + m - i.val = 1 + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have heq : i.val + 1 = m := by omega
        rw [heq, Nat.mod_self]
        have : 0 + m - i.val = 1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
    have hji_d : (i.val + m - ji.val) % m = 1 := by
      dsimp only [ji]
      by_cases h0 : i.val = 0
      · rw [h0, Nat.zero_add, Nat.zero_add]
        have hlt2k : 2 * k < m := by dsimp only [m]; omega
        rw [Nat.mod_eq_of_lt hlt2k]
        have hm1 : m - 2 * k = 1 := by dsimp only [m]; omega
        rw [hm1, Nat.mod_eq_of_lt (by dsimp only [m]; omega)]
      · have hmod : (i.val + 2 * k) % m = i.val - 1 := by
          have : i.val + 2 * k = (i.val - 1) + m := by dsimp only [m]; omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have : i.val + m - (i.val - 1) = 1 + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by dsimp only [m]; omega)]
    have hjo_ne : i ≠ jo := by
      intro h
      rw [h] at hjo_d
      simp at hjo_d
    have hji_ne : i ≠ ji := by
      intro h
      rw [h] at hji_d
      simp at hji_d
    refine ⟨⟨jo, hjoS, hjo_ne, ?_⟩, ⟨ji, hjiS, hji_ne, ?_⟩⟩
    · simp only [D, Finset.mem_filter, Finset.mem_product, hjoS, S, Finset.mem_univ, true_and, hi,
        and_self]
      right; omega
    · simp only [D, Finset.mem_filter, Finset.mem_product, hjiS, S, Finset.mem_univ, true_and, hi,
        and_self]
      right; omega

end PEqualNP.Outside.L_lib_1669

theorem PEqualNP.Outside.L_lib_1669 :
(
let layer := fun (m n k : Nat) (P Z : Finset (Fin m × Fin n)) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (p q : Nat),
    0 < q ∧ q ≤ k ∧ p+q ≤ C.size ∧
    m+n+p ≤ C.output ∧ C.output < m+n+C.size ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (m+n) C ∧
    (∀ j < C.size,
      let g := PEqualNP.MetaComplexity.NestedCover.gateAt C j
      g.inputs.length = 2 ∧
      (if j < p then g.op = PEqualNP.CircuitLowerBounds.GateOp.or
       else if j < p+q then g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∧
         ∀ w ∈ g.inputs, w < m+n+p
       else g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧
         ∀ w ∈ g.inputs, m+n+p ≤ w)) ∧
    (∀ e ∈ P, C.eval (PEqualNP.Represents.oneEach e.1 e.2) = true) ∧
    ∀ e ∈ Z, C.eval (PEqualNP.Represents.oneEach e.1 e.2) = false
∀ (n k : Nat), 0 < k → 2*k+1 ≤ n →
  let bad := fun D : Finset (Fin n × Fin n) =>
    ¬ layer n n k (D.filter (fun e => e.1 = e.2)) (D.filter (fun e => e.1 ≠ e.2))
  let b := (2*k+1)*(k+1)
  (∃ D, bad D ∧ D.card = b) ∧ (∀ D, bad D → b ≤ D.card) ∧
  ∀ D, (bad D ∧ D.card = b) ↔
    ∃ S : Finset (Fin n), S.card = 2*k+1 ∧
      (∀ i, (i,i) ∈ D ↔ i ∈ S) ∧
      (∀ e ∈ D, e.1 ∈ S ∧ e.2 ∈ S) ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ((i,j) ∈ D ↔ (j,i) ∉ D)) ∧
      ∀ i ∈ S, (∃ j ∈ S, i ≠ j ∧ (i,j) ∈ D) ∧ (∃ j ∈ S, i ≠ j ∧ (j,i) ∈ D)) := by
  dsimp only
  intro n k hk hn
  refine ⟨PEqualNP.Outside.L_lib_1669.exists_cyclic hk hn,
    fun D hD => (PEqualNP.Outside.L_lib_1669.card_ge_and_eq hk hn D hD).1,
    fun D => ⟨fun ⟨hD, hcard⟩ => (PEqualNP.Outside.L_lib_1669.card_ge_and_eq hk hn D hD).2 hcard,
      fun ⟨S, hSc, hd, hm, ht, hg⟩ => PEqualNP.Outside.L_lib_1669.struct_imp_bad_eq D S hSc hd hm ht hg⟩⟩
