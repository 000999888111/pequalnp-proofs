import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1915

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open Classical

private lemma wires_foldl_len (gs : List Gate) (w : List Bool) :
    (gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w).length =
      w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, List.length_append, List.length_singleton]
    omega

private lemma wires_foldl_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun k => acc.getD k false)]) w).getD i false =
      w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hlt : i < (w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]).length := by
      rw [List.length_append, List.length_singleton]; omega
    rw [ih _ hlt]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma wires_getD_gate (C : Circuit) (inp : List Bool) (j : ℕ)
    (hj : j < C.gates.length) (hrb : ReadsBack inp.length C) :
    (C.wires inp).getD (inp.length + j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map fun i => (C.wires inp).getD i false) := by
  let step : List Bool → Gate → List Bool :=
    fun acc g => acc ++ [g.op.eval (g.inputs.map fun k => acc.getD k false)]
  have hsplit : C.gates = C.gates.take j ++ C.gates[j] :: C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    have h2 : C.gates.drop j = C.gates[j] :: C.gates.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [← h2]; exact h1.symm
  have hg : gateAt C j = C.gates[j] := by
    simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  set w0 := (C.gates.take j).foldl step inp
  have hw0_len : w0.length = inp.length + j := by
    dsimp only [w0]; rw [wires_foldl_len, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
  have hwires_eq : C.wires inp =
      (C.gates.drop (j + 1)).foldl step (step w0 C.gates[j]) := by
    unfold Circuit.wires
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons]
  have hval_at : (C.wires inp).getD (inp.length + j) false =
      C.gates[j].op.eval (C.gates[j].inputs.map fun k => w0.getD k false) := by
    rw [hwires_eq]
    have hlt : inp.length + j < (step w0 C.gates[j]).length := by
      dsimp only [step]; rw [List.length_append, List.length_singleton, hw0_len]; omega
    rw [wires_foldl_getD_lt _ _ _ hlt]
    dsimp only [step]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : w0.length ≤ inp.length + j),
      hw0_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  rw [hval_at, hg]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hilt : i < inp.length + j := hrb j hj i (hg.symm ▸ hi)
  have hilt0 : i < w0.length := by omega
  rw [hwires_eq]
  have hlt1 : i < (step w0 C.gates[j]).length := by
    dsimp only [step]; rw [List.length_append, List.length_singleton]; omega
  rw [wires_foldl_getD_lt _ _ _ hlt1]
  dsimp only [step]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hilt0]

def raw {t : ℕ} (x : Fin t → Bool) : List Bool := List.ofFn x ++ [false, true]

def read {t : ℕ} (C : Circuit) (x : Fin t → Bool) (u : ℕ) : Bool :=
  (C.wires (raw x)).getD u false

lemma raw_length {t : ℕ} (x : Fin t → Bool) : (raw x).length = t + 2 := by simp [raw]

lemma validGate (C : Circuit) (hf : FanInTwo C) {j : ℕ} (hj : j < C.gates.length) :
    ((gateAt C j).op = .and ∨ (gateAt C j).op = .or ∨ (gateAt C j).op = .not) ∧
      (gateAt C j).inputs.length ≤ 2 := by
  have hm : gateAt C j ∈ C.gates := by
    rw [gateAt, List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hf _ hm

lemma read_gate {t : ℕ} (C : Circuit) (hb : ReadsBack (t+2) C) (x : Fin t → Bool)
    {j : ℕ} (hj : j < C.gates.length) :
    read C x (t+2+j) = (gateAt C j).op.eval ((gateAt C j).inputs.map (read C x)) := by
  have he := wires_getD_gate C (raw x) j hj (by rw [raw_length]; exact hb)
  rw [raw_length] at he
  exact he

lemma read_in {t : ℕ} (C : Circuit) (x : Fin t → Bool) {u : ℕ} (hu : u < t+2) :
    read C x u = (raw x).getD u false := by
  unfold read Circuit.wires
  exact wires_foldl_getD_lt C.gates (raw x) u (by simpa [raw_length] using hu)

lemma raw_in {t : ℕ} (x : Fin t → Bool) (i : Fin t) : (raw x).getD i.val false = x i := by
  unfold raw
  rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]
  simp

lemma raw_zero {t : ℕ} (x : Fin t → Bool) : (raw x).getD t false = false := by
  unfold raw
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp

lemma raw_one {t : ℕ} (x : Fin t → Bool) : (raw x).getD (t+1) false = true := by
  unfold raw
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp

def value (g : Gate) (w : ℕ → Bool) := g.op.eval (g.inputs.map w)

def good (w : ℕ → Bool) (g : Gate) : Bool := decide (g.inputs.length = 2) &&
  match g.op with
  | .and => value g w
  | .or => !value g w
  | _ => false

lemma good_not (w : ℕ → Bool) (g : Gate) (h : g.op = .not) : good w g = false := by
  simp [good, h]

lemma gate_certificate (g : Gate) (w : ℕ → Bool)
    (hop : g.op = .and ∨ g.op = .or ∨ g.op = .not) (hlen : g.inputs.length ≤ 2) :
    ∃ F : Finset ℕ, (∀ i ∈ F, i ∈ g.inputs) ∧ F.card ≤ 1 + (good w g).toNat ∧
      ∀ w' : ℕ → Bool, (∀ i ∈ F, w' i = w i) → value g w' = value g w := by
  rcases g with ⟨op, l⟩
  cases l with
  | nil => exact ⟨∅, by simp, by simp, fun _ _ => rfl⟩
  | cons a l => cases l with
    | nil =>
      refine ⟨{a}, by simp, by simp, ?_⟩
      intro w' h
      simp [value, h a (by simp)]
    | cons b l => cases l with
      | cons c l => simp at hlen
      | nil =>
        rcases hop with rfl | rfl | rfl
        · cases ha : w a <;> cases hb : w b
          · refine ⟨{a}, by simp, by simp, ?_⟩
            intro w' h
            simp [value, GateOp.eval, ha, h a (by simp)]
          · refine ⟨{a}, by simp, by simp, ?_⟩
            intro w' h
            simp [value, GateOp.eval, ha, h a (by simp)]
          · refine ⟨{b}, by simp, by simp, ?_⟩
            intro w' h
            simp [value, GateOp.eval, hb, h b (by simp), ha]
          · refine ⟨{a,b}, by simp, ?_, ?_⟩
            · simpa [good, value, GateOp.eval, ha, hb] using Finset.card_insert_le a ({b} : Finset ℕ)
            · intro w' h
              simp [value, h a (by simp), h b (by simp)]
        · cases ha : w a <;> cases hb : w b
          · refine ⟨{a,b}, by simp, ?_, ?_⟩
            · simpa [good, value, GateOp.eval, ha, hb] using Finset.card_insert_le a ({b} : Finset ℕ)
            · intro w' h
              simp [value, h a (by simp), h b (by simp)]
          · refine ⟨{b}, by simp, by simp, ?_⟩
            intro w' h
            simp [value, GateOp.eval, hb, h b (by simp), ha]
          · refine ⟨{a}, by simp, by simp, ?_⟩
            intro w' h
            simp [value, GateOp.eval, ha, h a (by simp)]
          · refine ⟨{a}, by simp, by simp, ?_⟩
            intro w' h
            simp [value, GateOp.eval, ha, h a (by simp)]
        · refine ⟨{a}, by simp, by simp, ?_⟩
          intro w' h
          simp [value, GateOp.eval, h a (by simp)]

lemma frontier {t : ℕ} (C : Circuit) (v : Fin t → Bool) (hf : FanInTwo C)
    (hb : ReadsBack (t+2) C) (m : ℕ) (hm : m ≤ C.gates.length)
    (F : Finset ℕ) (hF : ∀ u ∈ F, u < t+2+m) :
    ∃ G : Finset ℕ,
      (∀ u ∈ G, u < t+2) ∧ G.card ≤ F.card + ((C.gates.take m).countP (good (read C v))) ∧
        ∀ x : Fin t → Bool, (∀ u ∈ G, (raw x).getD u false = (raw v).getD u false) →
          ∀ u ∈ F, read C x u = read C v u := by
  induction m generalizing F with
  | zero =>
      refine ⟨F, by simpa using hF, by simp, ?_⟩
      intro x hx u hu
      have hu' : u < t+2 := by simpa using hF u hu
      rw [read_in _ _ hu', read_in _ _ hu', hx _ hu]
  | succ m ih =>
      have hml : m < C.gates.length := by omega
      have hc : ((C.gates.take (m+1)).countP (good (read C v))) =
          ((C.gates.take m).countP (good (read C v))) + (good (read C v) (gateAt C m)).toNat := by
        rw [List.take_succ_eq_append_getElem hml, List.countP_append, gateAt, List.getD_eq_getElem _ _ hml]
        cases h : good (read C v) C.gates[m] <;> simp [h]
      by_cases hmem : t+2+m ∈ F
      · obtain ⟨A, hA, hcard, hvalue⟩ := gate_certificate (gateAt C m) (read C v)
          (validGate C hf hml).1 (validGate C hf hml).2
        let F' := (F.erase (t+2+m)) ∪ A
        have hF' : ∀ u ∈ F', u < t+2+m := by
          intro u hu
          rcases Finset.mem_union.mp hu with hu | hu
          · obtain ⟨hne, hu⟩ := Finset.mem_erase.mp hu
            have := hF u hu
            omega
          · exact hb m hml u (hA _ hu)
        obtain ⟨G, hGl, hGc, hG⟩ := ih (by omega) F' hF'
        have hFc : F'.card ≤ F.card + (good (read C v) (gateAt C m)).toNat := by
          have h := Finset.card_union_le (F.erase (t+2+m)) A
          have h' := Finset.card_erase_add_one hmem
          dsimp [F']
          omega
        refine ⟨G, hGl, by omega, ?_⟩
        intro x hx u hu
        by_cases he : u = t+2+m
        · subst u
          rw [read_gate C hb x hml, read_gate C hb v hml]
          exact hvalue (read C x) (fun i hi => hG x hx i (Finset.mem_union_right _ hi))
        · exact hG x hx u (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨he, hu⟩))
      · have hF' : ∀ u ∈ F, u < t+2+m := fun u hu => by
          have h := hF u hu
          have hne : u ≠ t+2+m := fun he => hmem (he ▸ hu)
          omega
        obtain ⟨G, hGl, hGc, hG⟩ := ih (by omega) F hF'
        exact ⟨G, hGl, by omega, hG⟩

noncomputable def flipInput {t : ℕ} (v : Fin t → Bool) (i : Fin t) : Fin t → Bool :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  fun j => if i = j then !(v j) else v j

lemma enoughGood {t : ℕ} (C : Circuit) (v : Fin t → Bool) (hf : FanInTwo C)
    (hb : ReadsBack (t+2) C) {u : ℕ} (hu : u < t+2+C.size)
    (hc : read C v u = true) (hn : ∀ i, read C (flipInput v i) u = false) :
    t ≤ 1 + C.gates.countP (good (read C v)) := by
  obtain ⟨G, hGl, hGc, hG⟩ := frontier C v hf hb _ (le_refl _) {u} (by simpa [Circuit.size] using hu)
  have hall : Finset.range t ⊆ G := by
    intro j hj
    have hjt : j < t := Finset.mem_range.mp hj
    let i : Fin t := ⟨j, hjt⟩
    by_contra hnot
    have hagree : ∀ w ∈ G, (raw (flipInput v i)).getD w false = (raw v).getD w false := by
      intro w hw
      have hlt := hGl w hw
      by_cases hwt : w < t
      · rw [raw_in (flipInput v i) ⟨w, hwt⟩, raw_in v ⟨w, hwt⟩]
        have hne : i ≠ ⟨w, hwt⟩ := by
          intro he
          have hwj : j = w := congrArg Fin.val he
          exact hnot (hwj.symm ▸ hw)
        simp [flipInput, hne]
      · have he : w = t ∨ w = t+1 := by omega
        rcases he with rfl | rfl
        · rw [raw_zero, raw_zero]
        · rw [raw_one, raw_one]
    have he := hG (flipInput v i) hagree u (by simp)
    rw [hc, hn] at he
    contradiction
  have h := Finset.card_le_card hall
  simpa using h.trans hGc

lemma monotone_value (g : Gate) (hop : g.op = .and ∨ g.op = .or)
    (x y : ℕ → Bool) (h : ∀ w ∈ g.inputs, x w = true → y w = true) :
    value g x = true → value g y = true := by
  unfold value
  rcases hop with hop | hop <;> rw [hop]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂]
    intro ha u hu
    exact h u hu (ha u hu)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq, exists_exists_and_eq_and]
    rintro ⟨u, hu, hx⟩
    exact ⟨u, hu, h u hu hx⟩

lemma monotone_read {t : ℕ} (C : Circuit) (hb : ReadsBack (t+2) C)
    (hOnly : ∀ j < C.gates.length, (gateAt C j).op = .and ∨ (gateAt C j).op = .or)
    (x y : Fin t → Bool) (hxy : ∀ i, x i = true → y i = true)
    (u : ℕ) (hu : u < t+2+C.size) : read C x u = true → read C y u = true := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
      by_cases hi : u < t+2
      · rw [read_in _ _ hi, read_in _ _ hi]
        by_cases ht : u < t
        · rw [raw_in x ⟨u, ht⟩, raw_in y ⟨u, ht⟩]
          exact hxy _
        · have he : u = t ∨ u = t+1 := by omega
          rcases he with rfl | rfl
          · rw [raw_zero, raw_zero]; exact id
          · rw [raw_one, raw_one]; exact id
      · let j := u-(t+2)
        have he : t+2+j = u := by dsimp [j]; omega
        have hj : j < C.gates.length := by unfold Circuit.size at hu; omega
        rw [← he, read_gate C hb x hj, read_gate C hb y hj]
        apply monotone_value _ (hOnly j hj) (read C x) (read C y)
        intro k hk
        have hku := hb j hj k hk
        exact ih k (by omega) (by omega)

lemma needsNot {t : ℕ} (C : Circuit) (v : Fin t → Bool) (hf : FanInTwo C)
    (hb : ReadsBack (t+2) C) (hv : ∃ i, v i = false) {u : ℕ} (hu : u < t+2+C.size)
    (hc : read C v u = true) (hn : ∀ i, read C (flipInput v i) u = false) :
    ∃ j < C.gates.length, (gateAt C j).op = .not := by
  by_contra! hno
  obtain ⟨i, hi⟩ := hv
  have honly : ∀ j < C.gates.length, (gateAt C j).op = .and ∨ (gateAt C j).op = .or := by
    intro j hj
    rcases (validGate C hf hj).1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hno j hj h).elim
  have he := monotone_read C hb honly v (flipInput v i) (fun k hk => by
    by_cases h : i = k
    · subst k; simp [hi] at hk
    · simp [flipInput, h, hk]) u hu hc
  rw [hn] at he
  contradiction

lemma count_partition {α : Type} (l : List α) (p : α → Bool) :
    l.length = l.countP p + l.countP (fun a => !p a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.length_cons, List.countP_cons]
      cases p a <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] <;> omega

lemma boundedGood {t : ℕ} (C : Circuit) (v : Fin t → Bool) {j : ℕ}
    (hj : j < C.gates.length) (hNot : (gateAt C j).op = .not) :
    1 + C.gates.countP (good (read C v)) ≤ C.size := by
  have h := count_partition C.gates (good (read C v))
  have hg := good_not (read C v) (gateAt C j) hNot
  rw [gateAt, List.getD_eq_getElem _ _ hj] at hg
  have h1 := List.boole_getElem_le_countP (p := fun g => !(good (read C v) g)) hj
  simp only [hg, Bool.not_false, ite_true] at h1
  change C.gates.length = _ at h
  unfold Circuit.size
  omega

lemma good_except {α : Type} (p : α → Bool) {l : List α}
    (h : l.countP (fun a => !p a) ≤ 1) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hne : i ≠ j) (hb : p l[i] = false) :
    p l[j] = true := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a l ih =>
      cases i with
      | zero =>
          cases j with
          | zero => exact (hne rfl).elim
          | succ j =>
              have hba : p a = false := hb
              have hzero : l.countP (fun a => !p a) = 0 := by
                simp only [List.countP_cons, hba, Bool.not_false, ite_true] at h
                omega
              simpa using List.countP_eq_zero.mp hzero _ (List.getElem_mem (by simpa using hj))
      | succ i =>
          have hi' : i < l.length := by simpa using hi
          have hbi : p l[i] = false := hb
          have h1 := List.boole_getElem_le_countP (p := fun a => !p a) hi'
          simp only [hbi, Bool.not_false, ite_true] at h1
          have ha : p a = true := by
            cases hp : p a with
            | false => simp only [List.countP_cons, hp, Bool.not_false, ite_true] at h; omega
            | true => rfl
          cases j with
          | zero => exact ha
          | succ j =>
              have hj' : j < l.length := by simpa using hj
              exact ih (by simpa only [List.countP_cons, ha, Bool.not_true, Bool.false_eq_true, ite_false, Nat.add_zero] using h) hi' hj'
                (fun he => hne (congrArg Nat.succ he)) hbi

lemma other_good {t : ℕ} (C : Circuit) (v : Fin t → Bool)
    (hn : t ≤ 1 + C.gates.countP (good (read C v))) (hle : C.size ≤ t)
    {j : ℕ} (hj : j < C.gates.length) (hNot : (gateAt C j).op = .not)
    {k : ℕ} (hk : k < C.gates.length) (hne : k ≠ j) : good (read C v) (gateAt C k) = true := by
  have h := count_partition C.gates (good (read C v))
  have hgood := good_not (read C v) (gateAt C j) hNot
  rw [gateAt, List.getD_eq_getElem _ _ hj] at hgood
  unfold Circuit.size at hle
  change C.gates.length = _ at h
  rw [gateAt, List.getD_eq_getElem _ _ hk]
  exact good_except (good (read C v)) (by omega) hj hk hne.symm hgood

lemma good_binary (w : ℕ → Bool) (g : Gate) (h : good w g = true) :
    ∃ a b, g.inputs = [a,b] ∧
      ((g.op = .and ∧ w a = true ∧ w b = true) ∨ (g.op = .or ∧ w a = false ∧ w b = false)) := by
  rcases g with ⟨op, l⟩
  have hlen : l.length = 2 := by
    rw [good, Bool.and_eq_true] at h
    exact of_decide_eq_true h.1
  obtain ⟨a,b,rfl⟩ : ∃ a b, l = [a,b] := by
    cases l with
    | nil => simp at hlen
    | cons a l => cases l with
      | nil => simp at hlen
      | cons b l => cases l with
        | nil => exact ⟨a,b,rfl⟩
        | cons c l => simp at hlen
  refine ⟨a,b,rfl,?_⟩
  cases op <;> simp_all [good, value, GateOp.eval]

def signedNormal {t : ℕ} (C : Circuit) (v : Fin t → Bool) (p u : ℕ) : Prop :=
  ∃ S : Finset (Fin t), ∃ usePivot : Bool,
    (∀ i ∈ S, v i = read C v u) ∧
    (usePivot = true → p ≤ u ∧ read C v p = read C v u) ∧
      ∀ x, read C x u = read C v u ↔
        (∀ i ∈ S, x i = v i) ∧ (usePivot = true → read C x p = read C v p)

lemma signedNormal_all {t : ℕ} (C : Circuit) (v : Fin t → Bool) (hb : ReadsBack (t+2) C)
    (p : ℕ) (hgood : ∀ j < C.gates.length, t+2+j ≠ p → good (read C v) (gateAt C j) = true) :
    ∀ u < t+2+C.size, signedNormal C v p u := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
      intro hu
      by_cases hp : u = p
      · subst u
        exact ⟨∅, true, by simp, fun _ => ⟨le_rfl, rfl⟩, fun x => by simp⟩
      by_cases hi : u < t+2
      · by_cases ht : u < t
        · let i : Fin t := ⟨u, ht⟩
          have hraw (x : Fin t → Bool) : read C x u = x i :=
            (read_in _ _ hi).trans (raw_in x i)
          refine ⟨{i}, false, ?_, by simp, ?_⟩
          · simp [hraw]
          · intro x; simp [hraw]
        · have he : u = t ∨ u = t+1 := by omega
          rcases he with he | he
          · subst u
            have hraw (x : Fin t → Bool) : read C x t = false := (read_in _ _ hi).trans (raw_zero x)
            exact ⟨∅, false, by simp, by simp, fun x => by simp [hraw]⟩
          · subst u
            have hraw (x : Fin t → Bool) : read C x (t+1) = true := (read_in _ _ hi).trans (raw_one x)
            exact ⟨∅, false, by simp, by simp, fun x => by simp [hraw]⟩
      let j := u-(t+2)
      have he : t+2+j = u := by dsimp [j]; omega
      have hj : j < C.gates.length := by unfold Circuit.size at hu; omega
      obtain ⟨a,b,hins,hjgood⟩ := good_binary _ _ (hgood j hj (by rwa [he]))
      have ha := hb j hj a (by simp [hins])
      have hB := hb j hj b (by simp [hins])
      have hab : read C v a = read C v u ∧ read C v b = read C v u ∧
          ∀ x : Fin t → Bool, read C x u = read C v u ↔ read C x a = read C v a ∧ read C x b = read C v b := by
        have hgate (x : Fin t → Bool) : read C x u = (gateAt C j).op.eval [read C x a,read C x b] := by
          rw [← he, read_gate C hb x hj, hins]
          rfl
        rcases hjgood with ⟨hop, ha', hb'⟩ | ⟨hop, ha', hb'⟩
        · have hu' : read C v u = true := by simp [hgate, hop, GateOp.eval, ha', hb']
          refine ⟨ha'.trans hu'.symm, hb'.trans hu'.symm, fun x => ?_⟩
          simp [hgate x, hop, GateOp.eval, ha', hb', hu']
        · have hu' : read C v u = false := by simp [hgate, hop, GateOp.eval, ha', hb']
          refine ⟨ha'.trans hu'.symm, hb'.trans hu'.symm, fun x => ?_⟩
          simp [hgate x, hop, GateOp.eval, ha', hb', hu', Bool.or_eq_false_iff]
      obtain ⟨Sa, pa, hSa, hpa, hea⟩ := ih a (by omega) (by omega)
      obtain ⟨Sb, pb, hSb, hpb, heb⟩ := ih b (by omega) (by omega)
      refine ⟨Sa ∪ Sb, pa || pb, ?_, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_union.mp hi with hi | hi
        · exact (hSa i hi).trans hab.1
        · exact (hSb i hi).trans hab.2.1
      · intro h
        have hor : pa = true ∨ pb = true := by simpa only [Bool.or_eq_true] using h
        rcases hor with h | h
        · exact ⟨by have := (hpa h).1; omega, (hpa h).2.trans hab.1⟩
        · exact ⟨by have := (hpb h).1; omega, (hpb h).2.trans hab.2.1⟩
      · intro x
        rw [hab.2.2, hea, heb]
        constructor
        · rintro ⟨⟨haS,hpa⟩,⟨hbS,hpb⟩⟩
          refine ⟨fun i hi => (Finset.mem_union.mp hi).elim (haS i) (hbS i), ?_⟩
          intro h
          have hor : pa = true ∨ pb = true := by simpa only [Bool.or_eq_true] using h
          exact hor.elim hpa hpb
        · rintro ⟨hS,hp⟩
          exact ⟨⟨fun i hi => hS i (Finset.mem_union_left _ hi), fun h => hp (by simp [h])⟩,
                 ⟨fun i hi => hS i (Finset.mem_union_right _ hi), fun h => hp (by simp [h])⟩⟩

lemma flip_agree {t : ℕ} {v : Fin t → Bool} {i : Fin t} {S : Finset (Fin t)} (hi : i ∉ S) :
    ∀ j ∈ S, flipInput v i j = v j := by
  intro j hj
  have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
  simp [flipInput, hne]

lemma pivotShape {t : ℕ} (C : Circuit) (v : Fin t → Bool) (hb : ReadsBack (t+2) C)
    (j : ℕ) (hj : j < C.gates.length) (hNot : (gateAt C j).op = .not)
    (hNormal : ∀ u < t+2+C.size, signedNormal C v (t+2+j) u)
    (hp : read C v (t+2+j) = true) :
    ∃ S : Finset (Fin t), (∀ i ∈ S, v i = false) ∧
      ∀ x, read C x (t+2+j) = true ↔ ∀ i ∈ S, x i = false := by
  cases hi : (gateAt C j).inputs with
  | nil =>
      refine ⟨∅, by simp, fun x => ?_⟩
      rw [read_gate C hb x hj, hNot, hi]
      simp [GateOp.eval]
  | cons a tail =>
      have ha := hb j hj a (by simp [hi])
      have hval (x : Fin t → Bool) : read C x (t+2+j) = !(read C x a) := by
        rw [read_gate C hb x hj, hNot, hi]
        rfl
      have hca : read C v a = false := by
        rw [hval] at hp
        cases h : read C v a <;> simp_all
      have halim : a < t+2+C.size := by unfold Circuit.size; omega
      obtain ⟨S,q,hS,hp,hform⟩ := hNormal a halim
      have hq : q = false := by
        cases e : q
        · rfl
        · have h := (hp e).1; omega
      have hneg : ∀ i ∈ S, v i = false := fun i hi => (hS i hi).trans hca
      refine ⟨S,hneg,fun x => ?_⟩
      have hagree : (∀ i ∈ S, x i = v i) ↔ ∀ i ∈ S, x i = false := by
        constructor <;> intro h i hi <;> simpa only [hneg i hi] using h i hi
      have hInv (r : Bool) : ((!r) = true) ↔ r = false := by cases r <;> decide
      rw [hval, hInv]
      simpa only [hca, hq, Bool.false_eq_true, false_implies, and_true, hagree] using hform x

lemma agree_const {t : ℕ} {x v : Fin t → Bool} {S : Finset (Fin t)} {b : Bool}
    (h : ∀ i ∈ S, v i = b) : (∀ i ∈ S, x i = v i) ↔ ∀ i ∈ S, x i = b := by
  constructor <;> intro h' i hi <;> simpa only [h i hi] using h' i hi

lemma bool_eq_of_true {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

lemma bool_eq_of_false {a b : Bool} (h : a = false ↔ b = false) : a = b := by
  cases a <;> cases b <;> simp_all

lemma classify {t : ℕ} (C : Circuit) (v : Fin t → Bool) (hf : FanInTwo C)
    (hb : ReadsBack (t+2) C) (hv : ∃ i, v i = false) (hs : C.size ≤ t)
    {a : ℕ} (ha : a < t+2+C.size) (hc : read C v a = true)
    (hn : ∀ i, read C (flipInput v i) a = false) {b : ℕ} (hbnd : b < t+2+C.size) :
    ∃ S : Finset (Fin t),
      ((∀ i ∈ S, v i = false) ∧ ∀ x, read C x b = decide (∃ i ∈ S, x i = true)) ∨
      ((∀ i ∈ S, v i = true) ∧ ∀ x, read C x b = decide (∀ i ∈ S, x i = true)) ∨
      ((∀ i ∈ S, v i = true) ∧ ∀ x, read C x b =
        (decide (∀ i, v i = false → x i = false) && decide (∀ i ∈ S, x i = true))) := by
  obtain ⟨j,hj,hnot⟩ := needsNot C v hf hb hv ha hc hn
  have hgood := enoughGood C v hf hb ha hc hn
  let p := t+2+j
  have hNormal : ∀ u < t+2+C.size, signedNormal C v p u :=
    signedNormal_all C v hb p (fun k hk hne => other_good C v hgood hs hj hnot hk (by
      intro e; subst k; exact hne rfl))
  obtain ⟨S,used,hS,hused,hform⟩ := hNormal a ha
  have hpos : ∀ i ∈ S, v i = true := fun i hi => (hS i hi).trans hc
  have hdisj : ∀ i, v i = false → i ∉ S := by
    intro i hi his
    have h := hpos i his
    simp_all
  have hu : used = true := by
    cases he : used
    · obtain ⟨i,hi⟩ := hv
      have hx := (hform (flipInput v i)).2 ⟨flip_agree (hdisj i hi),by simp [he]⟩
      rw [hc, hn] at hx
      contradiction
    · rfl
  have hp : read C v p = true := (hused hu).2.trans hc
  obtain ⟨N,hN,hpivot⟩ := pivotShape C v hb j hj hnot hNormal hp
  have hcover : ∀ i, v i = false → i ∈ N := by
    intro i hi
    by_contra hni
    have hneg : ∀ k ∈ N, flipInput v i k = false := fun k hk => (flip_agree hni k hk).trans (hN k hk)
    have hpt := (hpivot (flipInput v i)).2 hneg
    have hx := (hform (flipInput v i)).2 ⟨flip_agree (hdisj i hi), fun _ => hpt.trans hp.symm⟩
    rw [hc, hn] at hx
    contradiction
  have hnor (x : Fin t → Bool) : read C x p = true ↔ ∀ i, v i = false → x i = false := by
    rw [hpivot]
    exact ⟨fun h i hi => h i (hcover i hi), fun h i hi => h i (hN i hi)⟩
  obtain ⟨T,q,hT,hq,hTap⟩ := hNormal b hbnd
  refine ⟨T,?_⟩
  cases hcB : read C v b
  · have hqf : q = false := by
      cases eq : q
      · rfl
      · have h := (hq eq).2
        rw [hp,hcB] at h
        contradiction
    refine Or.inl ⟨fun i hi => (hT i hi).trans hcB,fun x => ?_⟩
    apply bool_eq_of_false
    rw [← hcB, hTap]
    rw [hcB]
    simp [hqf, agree_const (fun i hi => (hT i hi).trans hcB), Bool.not_eq_true]
  · have hposT : ∀ i ∈ T, v i = true := fun i hi => (hT i hi).trans hcB
    cases hqB : q
    · refine Or.inr (Or.inl ⟨hposT,fun x => ?_⟩)
      apply bool_eq_of_true
      rw [← hcB, hTap]
      rw [hcB]
      simp [hqB, agree_const hposT]
    · refine Or.inr (Or.inr ⟨hposT,fun x => ?_⟩)
      apply bool_eq_of_true
      rw [← hcB, hTap]
      rw [hcB]
      simp [hqB, agree_const hposT, hp, hnor, Bool.and_eq_true, and_comm]

def legal (t : ℕ) (gs : List Gate) : Prop := FanInTwo ⟨gs,0⟩ ∧ ReadsBack (t+2) ⟨gs,0⟩

lemma legal_nil (t : ℕ) : legal t [] := by
  constructor
  · intro g hg; simp at hg
  · intro j hj; simp at hj

lemma legal_snoc {t : ℕ} {gs : List Gate} {g : Gate} (hgs : legal t gs)
    (hop : g.op = .and ∨ g.op = .or ∨ g.op = .not) (hlen : g.inputs.length ≤ 2)
    (hin : ∀ u ∈ g.inputs, u < t+2+gs.length) : legal t (gs++[g]) := by
  constructor
  · intro h hh
    rcases List.mem_append.mp hh with hh | hh
    · exact hgs.1 _ hh
    · have he := List.mem_singleton.mp hh
      subst h
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using And.intro hop hlen
  · intro j hj u hu
    change j < (gs++[g]).length at hj
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hj' : j < gs.length
    · change u ∈ ((gs++[g]).getD j ⟨.or,[]⟩).inputs at hu
      rw [List.getD_append _ _ _ _ hj'] at hu
      exact hgs.2 j hj' u hu
    · have he : j = gs.length := by omega
      subst j
      change u ∈ ((gs++[g]).getD gs.length ⟨.or,[]⟩).inputs at hu
      rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self] at hu
      exact hin u hu

lemma read_prefix {t : ℕ} (x : Fin t → Bool) {gs hs : List Gate} (h : gs <+: hs)
    {u : ℕ} (hu : u < t+2+gs.length) : read ⟨hs,0⟩ x u = read ⟨gs,0⟩ x u := by
  obtain ⟨tail,rfl⟩ := h
  unfold read Circuit.wires
  simp only [List.foldl_append]
  apply wires_foldl_getD_lt
  rw [wires_foldl_len, raw_length]
  exact hu

lemma read_snoc {t : ℕ} (x : Fin t → Bool) (gs : List Gate) (g : Gate) :
    read ⟨gs++[g],0⟩ x (t+2+gs.length) = value g (read ⟨gs,0⟩ x) := by
  unfold read Circuit.wires value
  let w := (Circuit.mk gs 0).wires (raw x)
  have hw : w.length = t+2+gs.length := by
    dsimp [w, Circuit.wires]
    rw [wires_foldl_len, raw_length]
  change ((gs++[g]).foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)])
    (raw x)).getD (t+2+gs.length) false = g.op.eval (g.inputs.map fun i => w.getD i false)
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  change (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]).getD (t+2+gs.length) false = _
  rw [← hw, List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
  rfl

def join (a : Bool) (bits : List Bool) := if a then bits.all id else bits.any id

def mix (a b c : Bool) := if a then b && c else b || c

lemma join_cons (a b : Bool) (l : List Bool) : join a (b::l) = mix a b (join a l) := by cases a <;> rfl

lemma join_append (a : Bool) (l r : List Bool) : join a (l++r) = mix a (join a l) (join a r) := by
  cases a <;> simp [join, mix, List.all_append, List.any_append]

lemma chain {t : ℕ} (a : Bool) (gs : List Gate) (hgs : legal t gs) (ws : List ℕ)
    (hws : ∀ u ∈ ws, u < t+2+gs.length) :
    ∃ hs : List Gate, ∃ u : ℕ, legal t hs ∧ gs <+: hs ∧
      hs.length = gs.length + (ws.length-1) ∧ u < t+2+hs.length ∧
      ∀ x : Fin t → Bool, read ⟨hs,0⟩ x u = join a (ws.map (read ⟨gs,0⟩ x)) := by
  induction ws with
  | nil =>
      cases a
      · refine ⟨gs,t,hgs,⟨[],by simp⟩,by simp,by omega,fun x => ?_⟩
        exact (read_in _ _ (by omega)).trans (raw_zero x)
      · refine ⟨gs,t+1,hgs,⟨[],by simp⟩,by simp,by omega,fun x => ?_⟩
        exact (read_in _ _ (by omega)).trans (raw_one x)
  | cons w ws ih =>
      have hw := hws w (by simp)
      cases ws with
      | nil =>
          exact ⟨gs,w,hgs,⟨[],by simp⟩,by simp,hw,fun x => by cases a <;> simp [join]⟩
      | cons z ws =>
          obtain ⟨hs,u,hhs,hPre,hLen,hU,hread⟩ := ih (fun i hi => hws i (List.mem_cons_of_mem _ hi))
          let g : Gate := ⟨if a then .and else .or,[w,u]⟩
          have hop : g.op = .and ∨ g.op = .or ∨ g.op = .not := by cases a <;> simp [g]
          have hwl : w < t+2+hs.length := by omega
          have hfin := legal_snoc hhs hop (by simp [g]) (fun i hi => by
            simp [g] at hi
            rcases hi with rfl | rfl <;> assumption)
          refine ⟨hs++[g], t+2+hs.length, hfin, hPre.trans ⟨[g],rfl⟩,?_,by simp,?_⟩
          · simp only [List.length_append, List.length_cons, List.length_nil] at hLen ⊢
            omega
          · intro x
            rw [read_snoc, List.map_cons, join_cons, ← hread x]
            have hwv := read_prefix x hPre hw
            cases a <;> simp [value, g, GateOp.eval, mix, hwv]

lemma split_chain {t : ℕ} (a : Bool) (gs : List Gate) (hgs : legal t gs) (l r : List ℕ)
    (hl : ∀ w ∈ l, w < t+2+gs.length) (hr : ∀ w ∈ r, w < t+2+gs.length) :
    ∃ hs : List Gate, ∃ u v : ℕ, legal t hs ∧ gs <+: hs ∧
      hs.length = gs.length + ((l++r).length - 1) ∧ u < t+2+hs.length ∧ v < t+2+hs.length ∧
      ∀ x : Fin t → Bool,
        read ⟨hs,0⟩ x u = join a (l.map (read ⟨gs,0⟩ x)) ∧
        read ⟨hs,0⟩ x v = join a ((l++r).map (read ⟨gs,0⟩ x)) := by
  cases l with
  | nil =>
      obtain ⟨hs,v,hhs,hp,hlen,hv,hvEq⟩ := chain a gs hgs r hr
      cases a
      · exact ⟨hs,t,v,hhs,hp,by simpa using hlen,by omega,hv,fun x =>
          ⟨(read_in _ _ (by omega)).trans (raw_zero x),by simpa using hvEq x⟩⟩
      · exact ⟨hs,t+1,v,hhs,hp,by simpa using hlen,by omega,hv,fun x =>
          ⟨(read_in _ _ (by omega)).trans (raw_one x),by simpa using hvEq x⟩⟩
  | cons w l =>
      obtain ⟨ms,u,hm,hpre,hlen,hu,huEq⟩ := chain a gs hgs (w::l) hl
      obtain ⟨hs,v,hh,hpre',hlen',hv,hvEq⟩ := chain a ms hm (u::r) (by
        intro z hz
        rcases List.mem_cons.1 hz with rfl | h
        · exact hu
        · have := hr _ h; omega)
      refine ⟨hs,u,v,hh,hpre.trans hpre',?_,by omega,hv,fun x => ?_⟩
      · simp only [List.length_append, List.length_cons] at hlen hlen' ⊢
        omega
      · refine ⟨(read_prefix x hpre' hu).trans (huEq x), ?_⟩
        have hmap : r.map (read ⟨ms,0⟩ x) = r.map (read ⟨gs,0⟩ x) := by
          apply List.map_congr_left
          intro z hz
          exact read_prefix x hpre (hr _ hz)
        rw [hvEq, List.map_cons, join_cons, huEq, hmap, List.map_append, join_append]

def zeros {t : ℕ} (v : Fin t → Bool) : Finset (Fin t) := Finset.univ.filter fun i => v i = false

def ones {t : ℕ} (v : Fin t → Bool) : Finset (Fin t) := Finset.univ \ zeros v

lemma mem_zeros {t : ℕ} {v : Fin t → Bool} {i : Fin t} : i ∈ zeros v ↔ v i = false := by
  simp [zeros]

lemma mem_ones {t : ℕ} {v : Fin t → Bool} {i : Fin t} : i ∈ ones v ↔ v i = true := by
  simp [ones, mem_zeros, Bool.not_eq_false]

lemma card_parts {t : ℕ} (v : Fin t → Bool) : (ones v).card + (zeros v).card = t := by
  simpa [ones] using Finset.card_sdiff_add_card_eq_card (s := zeros v) (t := Finset.univ) (Finset.subset_univ _)

noncomputable def names {t : ℕ} (S : Finset (Fin t)) := S.toList.map Fin.val

lemma names_length {t : ℕ} (S : Finset (Fin t)) : (names S).length = S.card := by simp [names]

lemma names_bound {t : ℕ} {S : Finset (Fin t)} {w : ℕ} (hw : w ∈ names S) : w < t := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
  exact i.isLt

lemma names_bits {t : ℕ} (S : Finset (Fin t)) (gs : List Gate) (x : Fin t → Bool) :
    (names S).map (read ⟨gs,0⟩ x) = S.toList.map x := by
  unfold names
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  exact (read_in _ _ (by have := i.isLt; omega)).trans (raw_in x i)

lemma names_and {t : ℕ} (S : Finset (Fin t)) (gs : List Gate) (x : Fin t → Bool) :
    join true ((names S).map (read ⟨gs,0⟩ x)) = true ↔ ∀ i ∈ S, x i = true := by
  rw [names_bits]
  simp [join, List.all_eq_true]

lemma names_or {t : ℕ} (S : Finset (Fin t)) (gs : List Gate) (x : Fin t → Bool) :
    join false ((names S).map (read ⟨gs,0⟩ x)) = true ↔ ∃ i ∈ S, x i = true := by
  rw [names_bits]
  simp [join, List.any_eq_true]

lemma make_negative {t : ℕ} (v : Fin t → Bool) (hv : ∃ i, v i = false)
    (S : Finset (Fin t)) (hS : S ⊆ zeros v) :
    ∃ gs : List Gate, ∃ u p : ℕ, legal t gs ∧ gs.length = (zeros v).card ∧
      u < t+2+gs.length ∧ p < t+2+gs.length ∧
      ∀ x : Fin t → Bool,
        (read ⟨gs,0⟩ x u = true ↔ ∃ i ∈ S, x i = true) ∧
        (read ⟨gs,0⟩ x p = true ↔ ∀ i, v i = false → x i = false) := by
  let T := zeros v \ S
  have hST : S ∪ T = zeros v := Finset.union_sdiff_of_subset hS
  have hsizes := Finset.card_sdiff_add_card_eq_card hS
  obtain ⟨i,hi⟩ := hv
  have hz : 0 < (zeros v).card := Finset.card_pos.mpr ⟨i,mem_zeros.mpr hi⟩
  obtain ⟨ms,u,o,hm,hpre,hLen,hU,hO,hvals⟩ := split_chain false [] (legal_nil t) (names S) (names T)
    (by intro w hw; have := names_bound hw; omega)
    (by intro w hw; have := names_bound hw; omega)
  have hlength : ms.length+1 = (zeros v).card := by
    simp only [List.length_nil, List.length_append, names_length, Nat.zero_add] at hLen
    dsimp [T] at hLen
    omega
  let g : Gate := ⟨.not,[o]⟩
  have hm' := legal_snoc hm (g := g) (Or.inr (Or.inr rfl)) (by simp [g])
    (fun w hw => by
      have he : w = o := by simpa [g] using hw
      simpa [he] using hO)
  refine ⟨ms++[g],u,t+2+ms.length,hm',by simpa using hlength,by simp; omega,by simp,?_⟩
  intro x
  obtain ⟨hvalU,hvalO⟩ := hvals x
  constructor
  · rw [read_prefix x (show ms <+: ms++[g] from ⟨[g],rfl⟩) hU, hvalU]
    exact names_or S [] x
  · have hjoin : read ⟨ms,0⟩ x o = true ↔ ∃ i ∈ zeros v, x i = true := by
      rw [hvalO, List.map_append, join_append]
      simp only [mix, Bool.false_eq_true, ite_false, Bool.or_eq_true, names_or]
      rw [← hST]
      simp only [Finset.mem_union]
      constructor
      · rintro (⟨i,hi,hx⟩ | ⟨i,hi,hx⟩)
        · exact ⟨i,Or.inl hi,hx⟩
        · exact ⟨i,Or.inr hi,hx⟩
      · rintro ⟨i,hi|hi,hx⟩
        · exact Or.inl ⟨i,hi,hx⟩
        · exact Or.inr ⟨i,hi,hx⟩
    rw [read_snoc]
    change ((!read ⟨ms,0⟩ x o) = true) ↔ _
    have hneg (r : Bool) : ((!r) = true) ↔ ¬ r = true := by cases r <;> decide
    rw [hneg, hjoin]
    simp [mem_zeros, Bool.not_eq_true]

lemma make_positive {t : ℕ} (v : Fin t → Bool) (gs : List Gate) (hg : legal t gs)
    (p : ℕ) (hp : p < t+2+gs.length) (S : Finset (Fin t)) (hS : S ⊆ ones v) (withPivot : Bool) :
    ∃ hs : List Gate, ∃ b a : ℕ, legal t hs ∧ gs <+: hs ∧ hs.length = gs.length + (ones v).card ∧
      b < t+2+hs.length ∧ a < t+2+hs.length ∧
      ∀ x : Fin t → Bool,
        (read ⟨hs,0⟩ x b = true ↔ (∀ i ∈ S, x i = true) ∧ (withPivot = true → read ⟨gs,0⟩ x p = true)) ∧
        (read ⟨hs,0⟩ x a = true ↔ (∀ i ∈ ones v, x i = true) ∧ read ⟨gs,0⟩ x p = true) := by
  let T := ones v \ S
  let l := if withPivot then p :: names S else names S
  let r := if withPivot then names T else p :: names T
  have hST : S ∪ T = ones v := Finset.union_sdiff_of_subset hS
  have hparts := Finset.card_sdiff_add_card_eq_card hS
  have hnames : ∀ (X : Finset (Fin t)) (u : ℕ), u ∈ names X → u < t+2+gs.length := by
    intro X u hu; have := names_bound hu; omega
  have hcons : ∀ (X : Finset (Fin t)) (u : ℕ), u ∈ p :: names X → u < t+2+gs.length := by
    intro X u hu
    rcases List.mem_cons.mp hu with rfl | h
    · exact hp
    · exact hnames _ _ h
  obtain ⟨hs,b,a,hhs,hPre,hLen,hB,hA,hval⟩ := split_chain true gs hg l r
    (by
      cases withPivot
      · simpa [l] using hnames S
      · simpa [l] using hcons S)
    (by
      cases withPivot
      · simpa [r] using hcons T
      · simpa [r] using hnames T)
  refine ⟨hs,b,a,hhs,hPre,?_,hB,hA,?_⟩
  · cases withPivot <;> simp only [l,r,Bool.false_eq_true,ite_false,ite_true,List.length_append,List.length_cons,names_length] at hLen
    all_goals dsimp [T] at hLen; omega
  · intro x
    obtain ⟨hBval,hAval⟩ := hval x
    have hJoin (X : Finset (Fin t)) : join true ((p::names X).map (read ⟨gs,0⟩ x)) = true ↔
        read ⟨gs,0⟩ x p = true ∧ ∀ i ∈ X, x i = true := by
      simp only [List.map_cons, join_cons, mix, ite_true, Bool.and_eq_true, names_and]
    have hU : (∀ i ∈ S, x i = true) ∧ (∀ i ∈ T, x i = true) ↔ ∀ i ∈ ones v, x i = true := by
      rw [← hST]
      exact ⟨fun h i hi => (Finset.mem_union.mp hi).elim (h.1 i) (h.2 i),
        fun h => ⟨fun i hi => h i (Finset.mem_union_left _ hi),fun i hi => h i (Finset.mem_union_right _ hi)⟩⟩
    cases withPivot
    · constructor
      · rw [hBval]; simp [l, names_and]
      · rw [hAval, List.map_append, join_append]
        simp only [l,r,Bool.false_eq_true,ite_false,mix,ite_true,Bool.and_eq_true,names_and,hJoin]
        rw [← hU]
        tauto
    · constructor
      · rw [hBval]; simp only [l, ite_true, hJoin, true_implies, and_comm]
      · rw [hAval, List.map_append, join_append]
        simp only [l,r,mix,ite_true,Bool.and_eq_true,names_and,hJoin]
        rw [← hU]
        tauto

lemma realize {t : ℕ} (v : Fin t → Bool) (hv : ∃ i, v i = false)
    (N P : Finset (Fin t)) (hn : N ⊆ zeros v) (hp : P ⊆ ones v) (withPivot : Bool) :
    ∃ C : Circuit, FanInTwo C ∧ ReadsBack (t+2) C ∧ C.size ≤ t ∧
      ∃ a b c : Fin (t+2+C.size), ∀ x : Fin t → Bool,
        (read C x a.val = true ↔ x = v) ∧
        (read C x b.val = true ↔ ∃ i ∈ N, x i = true) ∧
        (read C x c.val = true ↔ (∀ i ∈ P, x i = true) ∧ (withPivot = true → ∀ i, v i = false → x i = false)) := by
  obtain ⟨gs,b,p,hg,hLen,hB,hP,hval⟩ := make_negative v hv N hn
  obtain ⟨hs,c,a,hhs,hPre,hLen',hC,hA,hspec⟩ := make_positive v gs hg p hP P hp withPivot
  have hcard := card_parts v
  have hB' : b < t+2+hs.length := by omega
  refine ⟨⟨hs,0⟩,hhs.1,hhs.2,by unfold Circuit.size; dsimp; omega,
    ⟨a,hA⟩,⟨b,hB'⟩,⟨c,hC⟩,?_⟩
  intro x
  have ⟨hb,hpval⟩ := hval x
  have ⟨hc,ha⟩ := hspec x
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [ha,hpval]
    constructor
    · rintro ⟨hp,hz⟩
      funext i
      cases hi : v i
      · exact hz i hi
      · exact hp i (mem_ones.mpr hi)
    · rintro rfl
      exact ⟨fun i hi => mem_ones.mp hi,fun _ h => h⟩
  · rw [read_prefix x hPre hB]; exact hb
  · rw [hc,hpval]

end PEqualNP.Outside.L_lib_1915

open PEqualNP.Outside.L_lib_1915 in
theorem PEqualNP.Outside.L_lib_1915 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (t : Nat) (v : Fin t → Bool) (D : Set (Fin t → Bool))
  (g : (Fin t → Bool) → Bool),
  (∃ i, v i = false) → v ∈ D →
  (∀ i : Fin t, (fun j => if i = j then !(v j) else v j) ∈ D) →
  let fits := fun (s : Nat) =>
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (t+2) C ∧ C.size ≤ s ∧
      ∃ a b : Fin (t+2+C.size), ∀ x ∈ D,
        let w := C.wires (List.ofFn x ++ [false,true])
        w.getD a.val false = decide (x = v) ∧ w.getD b.val false = g x
  let pos := fun (S : Finset (Fin t)) => ∀ i ∈ S, v i = true
  let neg := fun (S : Finset (Fin t)) => ∀ i ∈ S, v i = false
  let prod := fun (S : Finset (Fin t)) (x : Fin t → Bool) => decide (∀ i ∈ S, x i = true)
  let nor := fun (x : Fin t → Bool) => decide (∀ i, v i = false → x i = false)
  (¬ fits (t-1)) ∧
    (fits t ↔ ∃ S : Finset (Fin t),
      (neg S ∧ ∀ x ∈ D, g x = decide (∃ i ∈ S, x i = true)) ∨
      (pos S ∧ ∀ x ∈ D, g x = prod S x) ∨
      (pos S ∧ ∀ x ∈ D, g x = (nor x && prod S x)))) := by
  intro t v D g hFalse hCenter hNeighbor
  have hpos : 0 < t := by
    obtain ⟨i,hi⟩ := hFalse
    exact Nat.zero_lt_of_lt i.isLt
  have hSample (C : PEqualNP.CircuitLowerBounds.Circuit) (a : ℕ)
      (h : ∀ x ∈ D, read C x a = @decide (x = v) (Classical.propDecidable _)) :
      read C v a = true ∧ ∀ i, read C (flipInput v i) a = false := by
    constructor
    · simpa using h v hCenter
    · intro i
      have hne : flipInput v i ≠ v := by
        intro he
        have hval := congrFun he i
        cases hv : v i <;> simp [flipInput,hv] at hval
      simpa [hne] using h (flipInput v i) (hNeighbor i)
  constructor
  · rintro ⟨C,hF,hB,hSize,a,b,hSpec⟩
    have hA : ∀ x ∈ D, read C x a.val = @decide (x = v) (Classical.propDecidable _) := fun x hx => (hSpec x hx).1
    obtain ⟨hc,hn⟩ := hSample C a.val hA
    have hl := enoughGood C v hF hB a.isLt hc hn
    obtain ⟨j,hj,hNot⟩ := needsNot C v hF hB hFalse a.isLt hc hn
    have hu := boundedGood C v hj hNot
    omega
  · constructor
    · rintro ⟨C,hF,hB,hSize,a,b,hSpec⟩
      have hA : ∀ x ∈ D, read C x a.val = @decide (x = v) (Classical.propDecidable _) := fun x hx => (hSpec x hx).1
      have hBtap : ∀ x ∈ D, read C x b.val = g x := fun x hx => (hSpec x hx).2
      obtain ⟨hc,hn⟩ := hSample C a.val hA
      obtain ⟨S,hS⟩ := classify C v hF hB hFalse hSize a.isLt hc hn b.isLt
      refine ⟨S,?_⟩
      rcases hS with ⟨hS,ht⟩ | ⟨hS,ht⟩ | ⟨hS,ht⟩
      · refine Or.inl ⟨hS,fun x hx => ?_⟩
        apply bool_eq_of_true
        rw [← hBtap x hx,ht]
        simp
      · refine Or.inr (Or.inl ⟨hS,fun x hx => ?_⟩)
        apply bool_eq_of_true
        rw [← hBtap x hx,ht]
        simp
      · refine Or.inr (Or.inr ⟨hS,fun x hx => ?_⟩)
        apply bool_eq_of_true
        rw [← hBtap x hx,ht]
        simp [Bool.and_eq_true]
    · rintro ⟨S,hS⟩
      rcases hS with ⟨hS,ht⟩ | ⟨hS,ht⟩ | ⟨hS,ht⟩
      · obtain ⟨C,hF,hB,hSize,a,b,c,hSpec⟩ := realize v hFalse S ∅
          (fun i hi => mem_zeros.mpr (hS _ hi)) (Finset.empty_subset _) false
        refine ⟨C,hF,hB,hSize,a,b,fun x hx => ?_⟩
        change read C x a.val = @decide (x = v) (Classical.propDecidable _) ∧ read C x b.val = g x
        refine ⟨bool_eq_of_true (by simpa using (hSpec x).1), bool_eq_of_true ?_⟩
        rw [ht x hx]
        simpa using (hSpec x).2.1
      · obtain ⟨C,hF,hB,hSize,a,b,c,hSpec⟩ := realize v hFalse ∅ S
          (Finset.empty_subset _) (fun i hi => mem_ones.mpr (hS _ hi)) false
        refine ⟨C,hF,hB,hSize,a,c,fun x hx => ?_⟩
        change read C x a.val = @decide (x = v) (Classical.propDecidable _) ∧ read C x c.val = g x
        refine ⟨bool_eq_of_true (by simpa using (hSpec x).1), bool_eq_of_true ?_⟩
        rw [ht x hx]
        simpa using (hSpec x).2.2
      · obtain ⟨C,hF,hB,hSize,a,b,c,hSpec⟩ := realize v hFalse ∅ S
          (Finset.empty_subset _) (fun i hi => mem_ones.mpr (hS _ hi)) true
        refine ⟨C,hF,hB,hSize,a,c,fun x hx => ?_⟩
        change read C x a.val = @decide (x = v) (Classical.propDecidable _) ∧ read C x c.val = g x
        refine ⟨bool_eq_of_true (by simpa using (hSpec x).1), bool_eq_of_true ?_⟩
        rw [ht x hx]
        simpa [Bool.and_eq_true, and_comm] using (hSpec x).2.2
