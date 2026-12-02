import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_123370_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def E (n : Nat) : Nat := n * (n - 1) / 2

private lemma two_mul_E (n : Nat) : 2 * E n = n * (n - 1) := by
  unfold E
  have h : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, ht⟩
    · refine ⟨t * (n - 1), ?_⟩
      rw [ht]; ring
    · refine ⟨n * t, ?_⟩
      have h1 : n - 1 = 2 * t := by omega
      rw [h1]; ring
  exact Nat.mul_div_cancel' h

private lemma E_succ (n : Nat) : E (n + 1) = E n + n := by
  have h1 := two_mul_E (n + 1)
  simp only [Nat.add_sub_cancel] at h1
  have h2 := two_mul_E n
  have h3 : (n + 1) * n = n * (n - 1) + 2 * n := by
    cases n with
    | zero => simp
    | succ k => simp; ring
  omega

private lemma E_mono {a b : Nat} (h : a ≤ b) : E a ≤ E b := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => rw [E_succ]; omega

private lemma E_strict_mono {a b : Nat} (ha : 1 ≤ a) (h : a < b) : E a < E b := by
  have h1 : E (a + 1) ≤ E b := E_mono h
  rw [E_succ] at h1
  omega

private lemma E_add_lt_E {i j n : Nat} (hij : i < j) (hjn : j < n) : E j + i < E n := by
  have h1 : E (j + 1) ≤ E n := E_mono hjn
  rw [E_succ] at h1
  omega

private lemma E_add_inj {i1 j1 i2 j2 : Nat} (h1 : i1 < j1) (h2 : i2 < j2)
    (heq : E j1 + i1 = E j2 + i2) : j1 = j2 ∧ i1 = i2 := by
  by_cases hj : j1 = j2
  · subst hj; exact ⟨rfl, by omega⟩
  · rcases lt_or_gt_of_ne hj with hlt | hgt
    · have := E_add_lt_E h1 hlt
      omega
    · have := E_add_lt_E h2 hgt
      omega

private lemma bound_v (m k : Nat) (hk : 3 ≤ k) (hkm : k ≤ m) :
    m + 2 * (E k + 1) ≤ (m + 1) ^ 2 := by
  have h2 := two_mul_E k
  have hmul : k * (k - 1) ≤ m * (m - 1) := Nat.mul_le_mul hkm (Nat.sub_le_sub_right hkm 1)
  have hsq : m + m * (m - 1) = m * m := by
    cases m with
    | zero => omega
    | succ t => simp; ring
  have hpow : (m + 1) ^ 2 = m * m + 2 * m + 1 := by ring
  omega

private lemma bound_b (m k : Nat) (hk : 3 ≤ k) (hkm : k ≤ m) :
    (E k + 1) + E m < E (m + 2 * (E k + 1)) := by
  set p := E k + 1
  have hp : 4 ≤ p := by
    have h2 := two_mul_E k
    have : 6 ≤ k * (k - 1) := by
      have : 2 ≤ k - 1 := by omega
      exact Nat.mul_le_mul hk this
    omega
  have hE1 := two_mul_E (m + 2 * p)
  have hE2 := two_mul_E m
  have hsub : m + 2 * p - 1 = (m - 1) + 2 * p := by omega
  have hexp : (m + 2 * p) * ((m - 1) + 2 * p) =
      m * (m - 1) + 2 * p * m + 2 * p * (m - 1) + 4 * p * p := by ring
  rw [hsub, hexp] at hE1
  have hpp : 2 * p < 4 * p * p := by nlinarith
  omega

private lemma ofFn_getD_eq {n : Nat} (x : Fin n → Bool) (idx : Nat) (h : idx < n) :
    (List.ofFn x).getD idx false = x ⟨idx, h⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [h]

private lemma count_true_ofFn {n : Nat} (x : Fin n → Bool) :
    (List.ofFn x).count true = (Finset.univ.filter fun i : Fin n => x i = true).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, ih]
    rw [Fin.univ_succ, Finset.cons_eq_insert, Finset.filter_insert, Finset.filter_map]
    have hdisj : (0 : Fin (n + 1)) ∉ (Finset.univ.filter fun i : Fin n => x i.succ = true).map
        ⟨Fin.succ, Fin.succ_injective n⟩ := by
      simp
    by_cases h0 : x 0 = true
    · simp [h0, Finset.card_insert_of_notMem]
    · have h0' : x 0 = false := Bool.eq_false_iff.mpr h0
      simp [h0']

private lemma wt_pad (m k : Nat) (hk : 3 ≤ k) (hkm : k ≤ m) (x : Fin (E m) → Bool) :
    let p := E k + 1
    let v := m + 2 * p
    let pad : Fin (E v) → Bool := fun z =>
      if hz : z.val < E m then x ⟨z.val, hz⟩ else
        decide (∃ h : Fin p, z.val = E (m + 2 * h.val + 1) + (m + 2 * h.val))
    (List.ofFn pad).count true = p + (List.ofFn x).count true := by
  intro p v pad
  rw [count_true_ofFn pad, count_true_ofFn x]
  have hEm_le : E m ≤ E v := E_mono (by omega)
  have hsplit : (Finset.univ.filter fun z : Fin (E v) => pad z = true) =
      (Finset.univ.filter fun z : Fin (E v) => z.val < E m ∧ pad z = true) ∪
      (Finset.univ.filter fun z : Fin (E v) => ¬ z.val < E m ∧ pad z = true) := by
    ext z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hdisj : Disjoint
      (Finset.univ.filter fun z : Fin (E v) => z.val < E m ∧ pad z = true)
      (Finset.univ.filter fun z : Fin (E v) => ¬ z.val < E m ∧ pad z = true) := by
    rw [Finset.disjoint_filter]
    intro z _ h1 h2; exact h2.1 h1.1
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  have hleft : (Finset.univ.filter fun z : Fin (E v) => z.val < E m ∧ pad z = true).card =
      (Finset.univ.filter fun i : Fin (E m) => x i = true).card := by
    refine Finset.card_bij (fun z hz => ⟨z.val, (Finset.mem_filter.mp hz).2.1⟩) ?_ ?_ ?_
    · intro z hz
      have h := (Finset.mem_filter.mp hz).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hpz := h.2
      simp only [pad, h.1, ↓reduceDIte] at hpz
      exact hpz
    · intro z1 _ z2 _ heq
      exact Fin.ext (congrArg (fun a : Fin (E m) => a.val) heq)
    · intro i hi
      have hix := (Finset.mem_filter.mp hi).2
      refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hEm_le⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i.isLt, by simp [pad, i.isLt, hix]⟩
  have hright : (Finset.univ.filter fun z : Fin (E v) => ¬ z.val < E m ∧ pad z = true).card = p := by
    have hcard : (Finset.univ : Finset (Fin p)).card = p := by simp
    rw [← hcard]
    refine Finset.card_bij (fun z hz => ?_) ?_ ?_ ?_
    · exact Classical.choose (by
        have h := (Finset.mem_filter.mp hz).2
        have hpz := h.2
        simp only [pad, h.1, ↓reduceDIte, decide_eq_true_eq] at hpz
        exact hpz)
    · intro _ _; simp
    · intro z1 hz1 z2 hz2 heq
      have h1 : ∃ h : Fin p, z1.val = E (m + 2 * h.val + 1) + (m + 2 * h.val) := by
        have h := (Finset.mem_filter.mp hz1).2
        have hpz := h.2
        simp only [pad, h.1, ↓reduceDIte, decide_eq_true_eq] at hpz
        exact hpz
      have h2 : ∃ h : Fin p, z2.val = E (m + 2 * h.val + 1) + (m + 2 * h.val) := by
        have h := (Finset.mem_filter.mp hz2).2
        have hpz := h.2
        simp only [pad, h.1, ↓reduceDIte, decide_eq_true_eq] at hpz
        exact hpz
      have he1 := Classical.choose_spec h1
      have he2 := Classical.choose_spec h2
      rw [heq] at he1
      exact Fin.ext (he1.trans he2.symm)
    · intro h _
      have hlt : E (m + 2 * h.val + 1) + (m + 2 * h.val) < E v :=
        E_add_lt_E (by omega) (by omega)
      have hge : ¬ E (m + 2 * h.val + 1) + (m + 2 * h.val) < E m := by
        have := E_mono (a := m) (b := m + 2 * h.val + 1) (by omega)
        omega
      refine ⟨⟨E (m + 2 * h.val + 1) + (m + 2 * h.val), hlt⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hge, by simp only [pad, hge, ↓reduceDIte, decide_eq_true_eq]; exact ⟨h, rfl⟩⟩
      · have hex : ∃ h' : Fin p, E (m + 2 * h.val + 1) + (m + 2 * h.val) =
            E (m + 2 * h'.val + 1) + (m + 2 * h'.val) := ⟨h, rfl⟩
        have hspec := Classical.choose_spec hex
        have hinj := E_add_inj (by omega) (by omega) hspec
        exact Fin.ext (by omega)
  omega

private lemma clique_pad (m k : Nat) (hk : 3 ≤ k) (hkm : k ≤ m) (x : Fin (E m) → Bool) :
    let p := E k + 1
    let v := m + 2 * p
    let clique := fun (n : Nat) (y : Fin (E n) → Bool) =>
      ∃ K : Finset (Fin n), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, i.val < j.val →
        (List.ofFn y).getD (E j.val + i.val) false = true
    let pad : Fin (E v) → Bool := fun z =>
      if hz : z.val < E m then x ⟨z.val, hz⟩ else
        decide (∃ h : Fin p, z.val = E (m + 2 * h.val + 1) + (m + 2 * h.val))
    clique v pad ↔ clique m x := by
  intro p v clique pad
  have hmv : m ≤ v := by omega
  constructor
  · rintro ⟨K, hcard, hedge⟩
    have hltm : ∀ u ∈ K, u.val < m := by
      intro u hu
      by_contra hge
      push Not at hge
      have hcard_er : (K.erase u).card ≥ 2 := by
        rw [Finset.card_erase_of_mem hu]; omega
      obtain ⟨w1, hw1, w2, hw2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (K.erase u).card)
      have hw1K : w1 ∈ K := (Finset.mem_erase.mp hw1).2
      have hw2K : w2 ∈ K := (Finset.mem_erase.mp hw2).2
      have hw1u : w1 ≠ u := (Finset.mem_erase.mp hw1).1
      have hw2u : w2 ≠ u := (Finset.mem_erase.mp hw2).1
      have hpartner : ∀ w ∈ K, w ≠ u →
          (∃ h : Fin p, u.val = m + 2 * h.val + 1 ∧ w.val = m + 2 * h.val) ∨
          (∃ h : Fin p, w.val = m + 2 * h.val + 1 ∧ u.val = m + 2 * h.val) := by
        intro w hw hwu
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hwu) with hlt | hgt
        · have he := hedge w hw u hu hlt
          have hidx := E_add_lt_E hlt u.isLt
          rw [ofFn_getD_eq pad _ hidx] at he
          have hnotlt : ¬ E u.val + w.val < E m := by
            have := E_mono hge; omega
          simp only [pad, hnotlt, ↓reduceDIte, decide_eq_true_eq] at he
          obtain ⟨h, hh⟩ := he
          have hinj := E_add_inj hlt (by omega) hh
          exact Or.inl ⟨h, hinj.1, hinj.2⟩
        · have he := hedge u hu w hw hgt
          have hidx := E_add_lt_E hgt w.isLt
          rw [ofFn_getD_eq pad _ hidx] at he
          have hnotlt : ¬ E w.val + u.val < E m := by
            have := E_mono (show m ≤ w.val by omega); omega
          simp only [pad, hnotlt, ↓reduceDIte, decide_eq_true_eq] at he
          obtain ⟨h, hh⟩ := he
          have hinj := E_add_inj hgt (by omega) hh
          exact Or.inr ⟨h, hinj.1, hinj.2⟩
      rcases hpartner w1 hw1K hw1u with ⟨h1, hu1, hw1v⟩ | ⟨h1, hw1v, hu1⟩ <;>
        rcases hpartner w2 hw2K hw2u with ⟨h2, hu2, hw2v⟩ | ⟨h2, hw2v, hu2⟩
      · exact hne (Fin.ext (by omega))
      · omega
      · omega
      · exact hne (Fin.ext (by omega))
    let K' : Finset (Fin m) := K.attach.image fun u => ⟨u.val.val, hltm u.val u.prop⟩
    refine ⟨K', ?_, ?_⟩
    · have hcard_att : K.attach.card = k := by rw [Finset.card_attach]; exact hcard
      rw [← hcard_att]
      refine Finset.card_image_of_injective _ ?_
      intro a b hab
      exact Subtype.ext (Fin.ext (congrArg (fun u : Fin m => u.val) hab))
    · intro i hi j hj hij
      simp only [K', Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hi hj
      obtain ⟨ui, hui, rfl⟩ := hi
      obtain ⟨uj, huj, rfl⟩ := hj
      have he := hedge ui hui uj huj hij
      have hidxv := E_add_lt_E hij uj.isLt
      have hidxm := E_add_lt_E hij (hltm uj huj)
      rw [ofFn_getD_eq pad _ hidxv] at he
      rw [ofFn_getD_eq x _ hidxm]
      simpa [pad, hidxm] using he
  · rintro ⟨K, hcard, hedge⟩
    let K' : Finset (Fin v) := K.map (Fin.castLEEmb hmv)
    refine ⟨K', ?_, ?_⟩
    · simp [K', hcard]
    · intro i hi j hj hij
      simp only [K', Finset.mem_map, Fin.castLEEmb_apply] at hi hj
      obtain ⟨i0, hi0, rfl⟩ := hi
      obtain ⟨j0, hj0, rfl⟩ := hj
      have hij0 : i0.val < j0.val := hij
      have he := hedge i0 hi0 j0 hj0 hij0
      have hidxm := E_add_lt_E hij0 j0.isLt
      have hidxv := E_add_lt_E hij0 (lt_of_lt_of_le j0.isLt hmv)
      rw [ofFn_getD_eq x _ hidxm] at he
      simp only [Fin.val_castLE]
      rw [ofFn_getD_eq pad _ hidxv]
      simpa [pad, hidxm] using he

/-! Partial evaluation of a `Monotone2` circuit when input wires `[M, N)` are fixed to constants. -/

private inductive RVal
  | const (b : Bool)
  | wire (idx : Nat)

private def evalRVal (ws : List Bool) : RVal → Bool
  | .const b => b
  | .wire i => ws.getD i false

private def rvalOf (env : List RVal) (i : Nat) : RVal :=
  env.getD i (.const false)

private def simpAnd (vs : List RVal) (nextWire : Nat) : RVal × Option Gate :=
  let hasFalse := vs.any fun v => match v with | .const false => true | _ => false
  if hasFalse then (.const false, none)
  else
    let wires := vs.filterMap fun v => match v with | .wire i => some i | .const _ => none
    match wires with
    | [] => (.const true, none)
    | [a] => (.wire a, none)
    | [a, b] => (.wire nextWire, some ⟨GateOp.and, [a, b]⟩)
    | _ => (.const false, none)

private def simpOr (vs : List RVal) (nextWire : Nat) : RVal × Option Gate :=
  let hasTrue := vs.any fun v => match v with | .const true => true | _ => false
  if hasTrue then (.const true, none)
  else
    let wires := vs.filterMap fun v => match v with | .wire i => some i | .const _ => none
    match wires with
    | [] => (.const false, none)
    | [a] => (.wire a, none)
    | [a, b] => (.wire nextWire, some ⟨GateOp.or, [a, b]⟩)
    | _ => (.const false, none)

private def stepRestrict (M : Nat) (st : List RVal × List Gate) (g : Gate) : List RVal × List Gate :=
  let env := st.1
  let gs := st.2
  let vs := g.inputs.map (rvalOf env)
  let nextWire := M + gs.length
  let res :=
    match g.op with
    | GateOp.and => simpAnd vs nextWire
    | GateOp.or => simpOr vs nextWire
    | _ => (.const false, none)
  match res.2 with
  | none => (env ++ [res.1], gs)
  | some g' => (env ++ [res.1], gs ++ [g'])

private def initEnv (M N : Nat) (c : Nat → Bool) : List RVal :=
  (List.range N).map fun i => if i < M then RVal.wire i else RVal.const (c i)

private lemma evalRVal_append_of_lt {ws : List Bool} {b : Bool} {r : RVal}
    (hr : match r with | .const _ => True | .wire idx => idx < ws.length) :
    evalRVal (ws ++ [b]) r = evalRVal ws r := by
  cases r with
  | const _ => rfl
  | wire idx =>
    simp only [evalRVal, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left hr]

private lemma foldl_wires_append (gs : List Gate) (g : Gate) (x : List Bool) :
    (gs ++ [g]).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x =
    let w := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
    w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)] := by
  simp [List.foldl_append]

private lemma foldl_wires_length (gs : List Gate) (x : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x).length =
      x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    simp; omega

private lemma simpAnd_spec {ws : List Bool} {vs : List RVal} (hlen : vs.length ≤ 2)
    (hnext : ∀ v ∈ vs, match v with | .const _ => True | .wire idx => idx < ws.length) :
    let res := simpAnd vs ws.length
    (match res.1 with | .const _ => True | .wire idx => idx < ws.length + (if res.2.isSome then 1 else 0)) ∧
    (∀ g', res.2 = some g' → g'.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
    (match res.2 with
      | none => evalRVal ws res.1 = (vs.map (evalRVal ws)).all id
      | some g' => evalRVal (ws ++ [g'.op.eval (g'.inputs.map fun i => ws.getD i false)]) res.1 =
          (vs.map (evalRVal ws)).all id) := by
  rcases vs with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, vs⟩⟩⟩
  · simp [simpAnd, evalRVal]
  · cases v1 with
    | const b => cases b <;> simp [simpAnd, evalRVal]
    | wire i =>
      have hi : i < ws.length := hnext (.wire i) (by simp)
      simp [simpAnd, evalRVal, hi]
  · cases v1 with
    | const b1 =>
      cases b1 <;> cases v2 with
      | const b2 => cases b2 <;> simp [simpAnd, evalRVal]
      | wire i2 =>
        have hi2 : i2 < ws.length := hnext (.wire i2) (by simp)
        simp [simpAnd, evalRVal, hi2]
    | wire i1 =>
      have hi1 : i1 < ws.length := hnext (.wire i1) (by simp)
      cases v2 with
      | const b2 => cases b2 <;> simp [simpAnd, evalRVal, hi1]
      | wire i2 =>
        have hi2 : i2 < ws.length := hnext (.wire i2) (by simp)
        refine ⟨by simp [simpAnd], ?_, ?_⟩
        · intro g' hg'
          simp [simpAnd] at hg'
          subst hg'
          simp
        · simp [simpAnd, evalRVal, GateOp.eval, List.getD_eq_getElem?_getD]
  · simp at hlen

private lemma simpOr_spec {ws : List Bool} {vs : List RVal} (hlen : vs.length ≤ 2)
    (hnext : ∀ v ∈ vs, match v with | .const _ => True | .wire idx => idx < ws.length) :
    let res := simpOr vs ws.length
    (match res.1 with | .const _ => True | .wire idx => idx < ws.length + (if res.2.isSome then 1 else 0)) ∧
    (∀ g', res.2 = some g' → g'.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
    (match res.2 with
      | none => evalRVal ws res.1 = (vs.map (evalRVal ws)).any id
      | some g' => evalRVal (ws ++ [g'.op.eval (g'.inputs.map fun i => ws.getD i false)]) res.1 =
          (vs.map (evalRVal ws)).any id) := by
  rcases vs with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, vs⟩⟩⟩
  · simp [simpOr, evalRVal]
  · cases v1 with
    | const b => cases b <;> simp [simpOr, evalRVal]
    | wire i =>
      have hi : i < ws.length := hnext (.wire i) (by simp)
      simp [simpOr, evalRVal, hi]
  · cases v1 with
    | const b1 =>
      cases b1 <;> cases v2 with
      | const b2 => cases b2 <;> simp [simpOr, evalRVal]
      | wire i2 =>
        have hi2 : i2 < ws.length := hnext (.wire i2) (by simp)
        simp [simpOr, evalRVal, hi2]
    | wire i1 =>
      have hi1 : i1 < ws.length := hnext (.wire i1) (by simp)
      cases v2 with
      | const b2 => cases b2 <;> simp [simpOr, evalRVal, hi1]
      | wire i2 =>
        have hi2 : i2 < ws.length := hnext (.wire i2) (by simp)
        refine ⟨by simp [simpOr], ?_, ?_⟩
        · intro g' hg'
          simp [simpOr] at hg'
          subst hg'
          simp
        · simp [simpOr, evalRVal, GateOp.eval, List.getD_eq_getElem?_getD]
  · simp at hlen

private lemma getD_append_left {α : Type*} (l1 l2 : List α) (i : Nat) (d : α) (h : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]

private lemma getD_append_right_eq {α : Type*} (l : List α) (a d : α) {i : Nat} (h : i = l.length) :
    (l ++ [a]).getD i d = a := by
  subst h
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self]
  simp

private lemma restrict_foldl (M N : Nat) (c : Nat → Bool) (gsC : List Gate)
    (_hM : M ≤ N)
    (hmono : ∀ g ∈ gsC, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (env0 : List RVal) (gs0 : List Gate),
      (∀ r ∈ env0, match r with | .const _ => True | .wire idx => idx < M + gs0.length) →
      (∀ g ∈ gs0, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) →
      (∀ (x : List Bool) (y : List Bool), x.length = M → y.length = N →
        (∀ i < M, y.getD i false = x.getD i false) →
        (∀ i, M ≤ i → i < N → y.getD i false = c i) →
        ∀ (wC0 : List Bool), wC0.length = env0.length →
        (∀ i < env0.length,
          evalRVal (gs0.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x)
            (env0.getD i (.const false)) = wC0.getD i false) →
        let st := gsC.foldl (stepRestrict M) (env0, gs0)
        let wC := gsC.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) wC0
        let ws := st.2.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
        st.2.length ≤ gs0.length + gsC.length ∧
        (∀ g ∈ st.2, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
        st.1.length = wC.length ∧
        (∀ i < st.1.length, evalRVal ws (st.1.getD i (.const false)) = wC.getD i false)) := by
  induction gsC with
  | nil =>
    intro env0 gs0 _ hmono0 x y _ _ _ _ wC0 hlen0 hev0
    exact ⟨le_refl _, hmono0, hlen0.symm, hev0⟩
  | cons g rest ih =>
    intro env0 gs0 hwf0 hmono0 x y hxlen hylen hyx hyc wC0 hlen0 hev0
    have hg := hmono g (by simp)
    have hrest : ∀ g' ∈ rest, g'.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g'.inputs.length ≤ 2 :=
      fun g' hg' => hmono g' (by simp [hg'])
    set ws0 := gs0.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
    have hws0_len : ws0.length = M + gs0.length := by
      rw [foldl_wires_length, hxlen]
    have hvs_wf : ∀ v ∈ g.inputs.map (rvalOf env0),
        match v with | .const _ => True | .wire idx => idx < ws0.length := by
      intro v hv
      simp only [List.mem_map] at hv
      obtain ⟨i, _, rfl⟩ := hv
      unfold rvalOf
      by_cases hi : i < env0.length
      · have hmem : env0.getD i (.const false) ∈ env0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
          exact List.getElem_mem hi
        have := hwf0 _ hmem
        rwa [hws0_len]
      · rw [List.getD_eq_default _ _ (by omega)]
        trivial
    have hvs_eval : (g.inputs.map (rvalOf env0)).map (evalRVal ws0) =
        g.inputs.map fun i => wC0.getD i false := by
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_def, rvalOf]
      by_cases hi : i < env0.length
      · exact hev0 i hi
      · rw [List.getD_eq_default env0 _ (by omega), List.getD_eq_default wC0 _ (by omega)]
        rfl
    have hstep_props :
        let st1 := stepRestrict M (env0, gs0) g
        let wC1 := wC0 ++ [g.op.eval (g.inputs.map fun i => wC0.getD i false)]
        let ws1 := st1.2.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
        st1.2.length ≤ gs0.length + 1 ∧
        (∀ r ∈ st1.1, match r with | .const _ => True | .wire idx => idx < M + st1.2.length) ∧
        (∀ g' ∈ st1.2, g'.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
        st1.1.length = wC1.length ∧
        (∀ i < st1.1.length, evalRVal ws1 (st1.1.getD i (.const false)) = wC1.getD i false) := by
      have hlen_vs : (g.inputs.map (rvalOf env0)).length ≤ 2 := by
        simpa using hg.2
      rcases hg.1 with hop | hop
      · have hsp := simpAnd_spec hlen_vs hvs_wf
        rw [hws0_len] at hsp
        simp only [stepRestrict, hop]
        cases hopt : (simpAnd (g.inputs.map (rvalOf env0)) (M + gs0.length)).2 with
        | none =>
          simp only [hopt, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsp
          dsimp only
          refine ⟨by omega, ?_, hmono0, by simp [hlen0], ?_⟩
          · intro r hr
            simp only [List.mem_append, List.mem_singleton] at hr
            rcases hr with hr | rfl
            · exact hwf0 r hr
            · exact hsp.1
          · intro i hi
            simp only [List.length_append, List.length_singleton] at hi
            by_cases hilt : i < env0.length
            · rw [getD_append_left _ _ _ _ hilt, getD_append_left _ _ _ _ (by omega)]
              exact hev0 i hilt
            · have hieq : i = env0.length := by omega
              rw [getD_append_right_eq _ _ _ hieq, getD_append_right_eq _ _ _ (by omega)]
              rw [hsp.2.2, hvs_eval]
              rfl
        | some g' =>
          simp only [hopt, Option.isSome_some, ↓reduceIte] at hsp
          dsimp only
          have hg' := hsp.2.1 g' rfl
          refine ⟨by simp, ?_, ?_, by simp [hlen0], ?_⟩
          · intro r hr
            simp only [List.mem_append, List.mem_singleton, List.length_append, List.length_singleton] at hr ⊢
            rcases hr with hr | rfl
            · have := hwf0 r hr
              cases r with | const _ => trivial | wire idx => omega
            · have h1 := hsp.1
              cases hres : (simpAnd (g.inputs.map (rvalOf env0)) (M + gs0.length)).1 with
              | const _ => trivial
              | wire idx => rw [hres] at h1; omega
          · intro g'' hg''
            simp only [List.mem_append, List.mem_singleton] at hg''
            rcases hg'' with hg'' | rfl
            · exact hmono0 g'' hg''
            · exact hg'
          · intro i hi
            simp only [List.length_append, List.length_singleton] at hi
            rw [foldl_wires_append]
            by_cases hilt : i < env0.length
            · rw [getD_append_left _ _ _ _ hilt, getD_append_left _ _ _ _ (by omega)]
              have hmem : env0.getD i (.const false) ∈ env0 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt]
                exact List.getElem_mem hilt
              have hltw := hwf0 _ hmem
              rw [← hws0_len] at hltw
              rw [evalRVal_append_of_lt hltw]
              exact hev0 i hilt
            · have hieq : i = env0.length := by omega
              rw [getD_append_right_eq _ _ _ hieq, getD_append_right_eq _ _ _ (by omega)]
              rw [hsp.2.2, hvs_eval]
              rfl
      · rw [Set.mem_singleton_iff] at hop
        have hsp := simpOr_spec hlen_vs hvs_wf
        rw [hws0_len] at hsp
        simp only [stepRestrict, hop]
        cases hopt : (simpOr (g.inputs.map (rvalOf env0)) (M + gs0.length)).2 with
        | none =>
          simp only [hopt, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsp
          dsimp only
          refine ⟨by omega, ?_, hmono0, by simp [hlen0], ?_⟩
          · intro r hr
            simp only [List.mem_append, List.mem_singleton] at hr
            rcases hr with hr | rfl
            · exact hwf0 r hr
            · exact hsp.1
          · intro i hi
            simp only [List.length_append, List.length_singleton] at hi
            by_cases hilt : i < env0.length
            · rw [getD_append_left _ _ _ _ hilt, getD_append_left _ _ _ _ (by omega)]
              exact hev0 i hilt
            · have hieq : i = env0.length := by omega
              rw [getD_append_right_eq _ _ _ hieq, getD_append_right_eq _ _ _ (by omega)]
              rw [hsp.2.2, hvs_eval]
              rfl
        | some g' =>
          simp only [hopt, Option.isSome_some, ↓reduceIte] at hsp
          dsimp only
          have hg' := hsp.2.1 g' rfl
          refine ⟨by simp, ?_, ?_, by simp [hlen0], ?_⟩
          · intro r hr
            simp only [List.mem_append, List.mem_singleton, List.length_append, List.length_singleton] at hr ⊢
            rcases hr with hr | rfl
            · have := hwf0 r hr
              cases r with | const _ => trivial | wire idx => omega
            · have h1 := hsp.1
              cases hres : (simpOr (g.inputs.map (rvalOf env0)) (M + gs0.length)).1 with
              | const _ => trivial
              | wire idx => rw [hres] at h1; omega
          · intro g'' hg''
            simp only [List.mem_append, List.mem_singleton] at hg''
            rcases hg'' with hg'' | rfl
            · exact hmono0 g'' hg''
            · exact hg'
          · intro i hi
            simp only [List.length_append, List.length_singleton] at hi
            rw [foldl_wires_append]
            by_cases hilt : i < env0.length
            · rw [getD_append_left _ _ _ _ hilt, getD_append_left _ _ _ _ (by omega)]
              have hmem : env0.getD i (.const false) ∈ env0 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt]
                exact List.getElem_mem hilt
              have hltw := hwf0 _ hmem
              rw [← hws0_len] at hltw
              rw [evalRVal_append_of_lt hltw]
              exact hev0 i hilt
            · have hieq : i = env0.length := by omega
              rw [getD_append_right_eq _ _ _ hieq, getD_append_right_eq _ _ _ (by omega)]
              rw [hsp.2.2, hvs_eval]
              rfl
    obtain ⟨hlen1, hwf1, hmono1, heq1, hev1⟩ := hstep_props
    have hrec := ih hrest (stepRestrict M (env0, gs0) g).1 (stepRestrict M (env0, gs0) g).2
      hwf1 hmono1 x y hxlen hylen hyx hyc
      (wC0 ++ [g.op.eval (g.inputs.map fun i => wC0.getD i false)]) heq1.symm hev1
    simp only [Prod.mk.eta] at hrec
    simp only [List.foldl_cons, List.length_cons]
    exact ⟨by omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2⟩

private lemma restrict_circuit (M N : Nat) (hM : M ≤ N) (c : Nat → Bool)
    (C : Circuit) (hmono : Monotone2 C)
    (hnonconst_true : ∃ x0 : Fin M → Bool,
      C.eval (List.ofFn fun z : Fin N => if hz : z.val < M then x0 ⟨z.val, hz⟩ else c z.val) = false) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ C.size ∧
      ∀ x : Fin M → Bool,
        D.eval (List.ofFn x) =
          C.eval (List.ofFn fun z : Fin N => if hz : z.val < M then x ⟨z.val, hz⟩ else c z.val) := by
  set env0 := initEnv M N c
  have hwf0 : ∀ r ∈ env0, match r with | .const _ => True | .wire idx => idx < M + ([] : List Gate).length := by
    intro r hr
    simp only [env0, initEnv, List.mem_map, List.mem_range] at hr
    obtain ⟨i, _, rfl⟩ := hr
    split_ifs with hi <;> simp [hi]
  have hrun := fun (x : Fin M → Bool) =>
    restrict_foldl M N c C.gates hM hmono env0 [] hwf0 (by simp)
      (List.ofFn x) (List.ofFn fun z : Fin N => if hz : z.val < M then x ⟨z.val, hz⟩ else c z.val)
      (by simp) (by simp)
      (fun i hi => by
        rw [ofFn_getD_eq _ i (lt_of_lt_of_le hi hM), ofFn_getD_eq _ i hi]
        simp [hi])
      (fun i hi1 hi2 => by
        rw [ofFn_getD_eq _ i hi2]
        have : ¬ i < M := by omega
        simp [this])
      (List.ofFn fun z : Fin N => if hz : z.val < M then x ⟨z.val, hz⟩ else c z.val)
      (by simp [env0, initEnv])
      (fun i hi => by
        have hiN : i < N := by simpa [env0, initEnv] using hi
        rw [List.getD_eq_getElem?_getD]
        simp only [env0, initEnv, List.getElem?_map, List.getElem?_range hiN, Option.map_some,
          Option.getD_some]
        rw [ofFn_getD_eq _ i hiN]
        split_ifs with hlt
        · simp only [evalRVal, List.foldl_nil]
          exact ofFn_getD_eq x i hlt
        · rfl)
  set st := C.gates.foldl (stepRestrict M) (env0, [])
  obtain ⟨x0, hx0⟩ := hnonconst_true
  have hrun0 := hrun x0
  have hsz : st.2.length ≤ C.size := by
    simpa [Circuit.size] using hrun0.1
  have hmonoD : ∀ g ∈ st.2, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 :=
    hrun0.2.1
  cases hout : st.1.getD C.output (.const false) with
  | wire o =>
    refine ⟨⟨st.2, o⟩, hmonoD, hsz, ?_⟩
    intro x
    have hrx := hrun x
    unfold Circuit.eval Circuit.wires
    by_cases hlt : C.output < st.1.length
    · have heq := hrx.2.2.2 C.output hlt
      rw [hout] at heq
      exact heq
    · have : st.1.getD C.output (.const false) = .const false :=
        List.getD_eq_default _ _ (by omega)
      rw [this] at hout
      cases hout
  | const b =>
    cases b with
    | false =>
      refine ⟨⟨[], M⟩, by intro g hg; simp at hg, by simp [Circuit.size], ?_⟩
      intro x
      have hrx := hrun x
      unfold Circuit.eval Circuit.wires
      simp only [List.foldl_nil]
      rw [List.getD_eq_default (List.ofFn x) false (by simp)]
      by_cases hlt : C.output < st.1.length
      · have heq := hrx.2.2.2 C.output hlt
        rw [hout] at heq
        exact heq
      · rw [List.getD_eq_default _ _ (by rw [← hrx.2.2.1]; omega)]
    | true =>
      exfalso
      by_cases hlt : C.output < st.1.length
      · have heq := hrun0.2.2.2 C.output hlt
        rw [hout] at heq
        unfold Circuit.eval Circuit.wires at hx0
        simp only [evalRVal] at heq
        rw [hx0] at heq
        exact Bool.noConfusion heq
      · have : st.1.getD C.output (.const false) = .const false :=
          List.getD_eq_default _ _ (by omega)
        rw [this] at hout
        cases hout

theorem main :
    ∀ m k : Nat, 3 ≤ k → k ≤ m →
      let E := fun n : Nat => n * (n - 1) / 2
      let p := E k + 1
      let v := m + 2 * p
      let a := p
      let b := p + E m
      let clique := fun (n : Nat) (x : Fin (E n) → Bool) =>
        ∃ K : Finset (Fin n), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, i.val < j.val →
          (List.ofFn x).getD (E j.val + i.val) false = true
      let wt := fun {n : Nat} (x : Fin n → Bool) => (List.ofFn x).count true
      let pad := fun (x : Fin (E m) → Bool) (z : Fin (E v)) =>
        if hz : z.val < E m then x ⟨z.val, hz⟩ else
          decide (∃ h : Fin p, z.val = E (m + 2*h.val + 1) + (m + 2*h.val))
      v ≤ (m+1)^2 ∧ E k < a ∧ a ≤ b ∧ b < E v ∧
      (∀ x : Fin (E m) → Bool, wt (pad x) = p + wt x ∧ (clique v (pad x) ↔ clique m x)) ∧
      (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C →
        (∀ y : Fin (E v) → Bool, a ≤ wt y → wt y ≤ b →
          (C.eval (List.ofFn y) = true ↔ clique v y)) →
        ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧
          D.size ≤ C.size ∧ ∀ x : Fin (E m) → Bool, (D.eval (List.ofFn x) = true ↔ clique m x)) := by
  intro m k hk hkm E_ p v a b clique wt pad
  have hv_le : v ≤ (m + 1) ^ 2 := bound_v m k hk hkm
  have hb_lt : b < E_ v := bound_b m k hk hkm
  have hpad_all : ∀ x : Fin (E_ m) → Bool, wt (pad x) = p + wt x ∧ (clique v (pad x) ↔ clique m x) :=
    fun x => ⟨wt_pad m k hk hkm x, clique_pad m k hk hkm x⟩
  refine ⟨hv_le, by omega, by omega, hb_lt, hpad_all, ?_⟩
  intro C hmono hC
  have hEm_le : E_ m ≤ E_ v := E_mono (by omega)
  have hwt_le : ∀ x : Fin (E_ m) → Bool, wt x ≤ E_ m := fun x => by
    have h1 := List.count_le_length (a := true) (l := List.ofFn x)
    simpa [wt] using h1
  have hband : ∀ x : Fin (E_ m) → Bool, a ≤ wt (pad x) ∧ wt (pad x) ≤ b := fun x => by
    have hwx := (hpad_all x).1
    have hle := hwt_le x
    omega
  have hnonconst : ∃ x0 : Fin (E_ m) → Bool, C.eval (List.ofFn (pad x0)) = false := by
    refine ⟨fun _ => false, ?_⟩
    have hiff := (hC (pad fun _ => false) (hband (fun _ => false)).1 (hband (fun _ => false)).2).trans
      (hpad_all (fun _ => false)).2
    by_contra hne
    have ht : C.eval (List.ofFn (pad fun _ => false)) = true := by
      cases h : C.eval (List.ofFn (pad fun _ => false)) <;> simp_all
    obtain ⟨K, hKcard, hKedge⟩ := hiff.mp ht
    obtain ⟨i, hi, j, hj, hneij⟩ := Finset.one_lt_card.mp (by omega : 1 < K.card)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hneij) with hlt | hgt
    · have h1 := hKedge i hi j hj hlt
      have hidx : E_ j.val + i.val < E_ m := E_add_lt_E hlt j.isLt
      rw [ofFn_getD_eq _ _ hidx] at h1
      simp at h1
    · have h1 := hKedge j hj i hi hgt
      have hidx : E_ i.val + j.val < E_ m := E_add_lt_E hgt i.isLt
      rw [ofFn_getD_eq _ _ hidx] at h1
      simp at h1
  obtain ⟨D, hDmono, hDsz, hDeval⟩ := restrict_circuit (E_ m) (E_ v) hEm_le
    (fun z => decide (∃ h : Fin p, z = E_ (m + 2 * h.val + 1) + (m + 2 * h.val)))
    C hmono hnonconst
  refine ⟨D, hDmono, hDsz, ?_⟩
  intro x
  rw [hDeval x]
  exact (hC (pad x) (hband x).1 (hband x).2).trans (hpad_all x).2

end PEqualNP.Outside.L_meta_123370_aux

theorem PEqualNP.Outside.L_meta_123370 : ∀ m k : Nat, 3 ≤ k → k ≤ m →
  let E := fun n : Nat => n * (n - 1) / 2
  let p := E k + 1
  let v := m + 2 * p
  let a := p
  let b := p + E m
  let clique := fun (n : Nat) (x : Fin (E n) → Bool) =>
    ∃ K : Finset (Fin n), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, i.val < j.val →
      (List.ofFn x).getD (E j.val + i.val) false = true
  let wt := fun {n : Nat} (x : Fin n → Bool) => (List.ofFn x).count true
  let pad := fun (x : Fin (E m) → Bool) (z : Fin (E v)) =>
    if hz : z.val < E m then x ⟨z.val, hz⟩ else
      decide (∃ h : Fin p, z.val = E (m + 2*h.val + 1) + (m + 2*h.val))
  v ≤ (m+1)^2 ∧ E k < a ∧ a ≤ b ∧ b < E v ∧
  (∀ x : Fin (E m) → Bool, wt (pad x) = p + wt x ∧ (clique v (pad x) ↔ clique m x)) ∧
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C →
    (∀ y : Fin (E v) → Bool, a ≤ wt y → wt y ≤ b →
      (C.eval (List.ofFn y) = true ↔ clique v y)) →
    ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧
      D.size ≤ C.size ∧ ∀ x : Fin (E m) → Bool, (D.eval (List.ofFn x) = true ↔ clique m x)) :=
  PEqualNP.Outside.L_meta_123370_aux.main
