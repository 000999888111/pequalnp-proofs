import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93711

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

-- The indexed wire equations adapt 057d94d9d0c0b812ac0b9e9b8d277dbcef91776b,
-- lean/PEqualNP/Outside/L_meta_25474.lean, from twelve input wires to eight.
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private lemma traceLen (gs : List Gate) (x : List Bool) :
    (gs.foldl step x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, step, ih, List.length_append, List.length_cons, List.length_nil]
    omega

private lemma tracePrefix (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (gs.foldl step x).getD i false = x.getD i false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hlt : i < (step x g).length := by simp [step]; omega
    rw [ih (step x g) hlt]
    simp only [step, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private def V (C : Circuit) (u v : Fin 4) (w : ℕ) : Bool :=
  (C.wires (oneEach u v)).getD w false

private lemma raw (C : Circuit) (u v : Fin 4) (w : ℕ) (hw : w < 8) :
    V C u v w = if w < 4 then decide (w = u.val) else decide (w - 4 = v.val) := by
  have hl : (oneEach u v).length = 8 := by simp [oneEach]
  change (C.gates.foldl step (oneEach u v)).getD w false = _
  rw [tracePrefix _ _ _ (by omega)]
  unfold oneEach
  by_cases h : w < 4
  · rw [ite_eq_left h, List.getD_append _ _ _ _ (by simpa using h)]
    rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]
    simp [Fin.ext_iff]
  · rw [ite_eq_right h, List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_ofFn]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    simp [Fin.ext_iff]

private def node (C : Circuit) (w : ℕ) (g : Gate) : Prop :=
  8 ≤ w ∧ C.gates[w-8]? = some g

private def arg (C : Circuit) (u v : Fin 4) (w i : ℕ) : Bool :=
  if i < w then V C u v i else false

private lemma nodeEval {C : Circuit} {w : ℕ} {g : Gate} (hg : node C w g) (u v : Fin 4) :
    V C u v w = g.op.eval (g.inputs.map (arg C u v w)) := by
  let x := oneEach u v
  have hx : x.length = 8 := by simp [x, oneEach]
  obtain ⟨hw, hg⟩ := hg
  let k := w - 8
  have hkw : 8 + k = w := by dsimp [k]; omega
  have hk : k < C.gates.length := List.getElem?_eq_some_iff.mp hg |>.choose
  have hsplit : C.gates = C.gates.take k ++ g :: C.gates.drop (k+1) := by
    conv_lhs => rw [← List.take_append_drop k C.gates]
    rw [List.drop_eq_getElem_cons hk]
    have he := (List.getElem?_eq_some_iff.mp hg).choose_spec
    rw [he]
  let a := (C.gates.take k).foldl step x
  let s := C.gates.drop (k+1)
  have ha : a.length = w := by
    rw [traceLen, hx, List.length_take_of_le hk.le, hkw]
  have hh : C.wires x = s.foldl step (step a g) := by
    change C.gates.foldl step x = _
    conv_lhs => rw [hsplit, List.foldl_append, List.foldl_cons]
  change (C.wires x).getD w false = _
  rw [hh, tracePrefix _ _ _ (by simp [step, ha]), ← ha]
  simp only [step, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  congr 1
  apply List.map_congr_left
  intro i _
  unfold arg
  rw [ha]
  split <;> rename_i hi
  · change _ = (C.wires x).getD i false
    rw [hh, tracePrefix _ _ _ (by simp [step, ha]; omega)]
    simp only [step, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < a.length)]
  · simp [List.getElem?_eq_none (by omega : a.length ≤ i)]

private lemma nodeOfTrue {C : Circuit} {w : ℕ} (hw : 8 ≤ w) {u v : Fin 4}
    (hv : V C u v w = true) : ∃ g, node C w g := by
  have hlen : (C.wires (oneEach u v)).length = 8 + C.gates.length := by
    change (C.gates.foldl step _).length = _
    rw [traceLen]
    simp [oneEach]
  have h : w < 8 + C.gates.length := by
    by_contra! hn
    unfold V at hv
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (hlen ▸ hn)] at hv
  refine ⟨C.gates[w-8]'(by omega), hw, ?_⟩
  simp

private lemma nodeLt {C : Circuit} {w : ℕ} {g : Gate} (h : node C w g) : w < 8 + C.size := by
  have hlt := (List.getElem?_eq_some_iff.mp h.2).choose
  unfold Circuit.size
  have := h.1
  omega

private lemma nodeMono {C : Circuit} (hm : Monotone2 C) {w : ℕ} {g : Gate} (h : node C w g) :
    (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  have hmem : g ∈ C.gates := List.mem_of_getElem? h.2
  simpa using hm g hmem

private lemma orTrue {C : Circuit} {w : ℕ} {g : Gate} (hg : node C w g)
    (hop : g.op = .or) {u v : Fin 4} {i : ℕ} (hi : i ∈ g.inputs)
    (ha : arg C u v w i = true) : V C u v w = true := by
  rw [nodeEval hg, hop]
  simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
  exact ⟨true, ⟨i, hi, ha⟩, rfl⟩

private lemma andArg {C : Circuit} {w : ℕ} {g : Gate} (hg : node C w g)
    (hop : g.op = .and) {u v : Fin 4} {i : ℕ} (hi : i ∈ g.inputs)
    (hv : V C u v w = true) : arg C u v w i = true := by
  rw [nodeEval hg, hop] at hv
  exact (List.all_eq_true.mp hv) _ (List.mem_map_of_mem hi)

private lemma andTrue {C : Circuit} {w : ℕ} {g : Gate} (hg : node C w g)
    (hop : g.op = .and) {u v : Fin 4} (h : ∀ i ∈ g.inputs, arg C u v w i = true) :
    V C u v w = true := by
  rw [nodeEval hg, hop]
  apply List.all_eq_true.mpr
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
  exact h i hi

private def diff (C : Circuit) (u v : Fin 4) (w : ℕ) : Prop :=
  V C u v w = true ∧ V C 0 0 w = false

private lemma desc {C : Circuit} (hm : Monotone2 C) {w : ℕ} {g : Gate}
    (hg : node C w g) {u v : Fin 4} (hd : diff C u v w) :
    ∃ i ∈ g.inputs, i < w ∧ diff C u v i := by
  by_contra! h
  rcases (nodeMono hm hg).1 with ha | ho
  · have ht : V C 0 0 w = true := andTrue hg ha (by
      intro i hi
      have hp := andArg hg ha hi hd.1
      have hil : i < w := by by_contra! hn; simp [arg, not_lt.mpr hn] at hp
      simp only [arg, ite_eq_left hil] at hp ⊢
      cases hn : V C 0 0 i
      · exact False.elim (h i hi hil ⟨hp, hn⟩)
      · rfl)
    exact Bool.noConfusion (hd.2.symm.trans ht)
  · have ht := hd.1
    rw [nodeEval hg, ho] at ht
    simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at ht
    obtain ⟨b, ⟨i, hi, rfl⟩, hb⟩ := ht
    have hil : i < w := by by_contra! hn; simp [arg, not_lt.mpr hn] at hb
    simp only [arg, ite_eq_left hil] at hb
    cases hn : V C 0 0 i
    · exact h i hi hil ⟨hb, hn⟩
    · have ht := orTrue hg ho hi (u := 0) (v := 0) (by simp [arg, hil, hn])
      exact Bool.noConfusion (hd.2.symm.trans ht)


private def Cone (C : Circuit) (n : ℕ) (T : Set ℕ) : Prop :=
  ∀ w ∈ T, (w < 8 → w < n ∨ (4 ≤ w ∧ w < 4 + n)) ∧
    (8 ≤ w → ∀ g ∈ C.gates[w-8]?, ∀ i ∈ g.inputs, i < w → i ∈ T)

private def Spec (C : Circuit) (n w : ℕ) : Prop :=
  ∀ u v : Fin 4, u.val < n → v.val < n →
    V C u v w = xor (decide (u.val = 0)) (decide (v.val = 0))

private lemma closed {C : Circuit} {n : ℕ} {T : Set ℕ} (h : Cone C n T)
    {w : ℕ} (hw : w ∈ T) {g : Gate} (hg : node C w g)
    {i : ℕ} (hi : i ∈ g.inputs) (hlt : i < w) : i ∈ T :=
  (h w hw).2 hg.1 g (by rw [hg.2]; simp) i hi hlt

private lemma rawDiffL {C : Circuit} {a : Fin 4} {i : ℕ} (hi : i < 8)
    (h : diff C a 0 i) : i = a.val := by
  obtain ⟨ht, hf⟩ := h
  rw [raw _ _ _ _ hi] at ht hf
  by_cases hb : i < 4
  · simpa [hb] using ht
  · simp only [ite_eq_right hb] at ht hf
    rw [ht] at hf
    contradiction

private lemma rawDiffR {C : Circuit} {a : Fin 4} {i : ℕ} (hi : i < 8)
    (h : diff C 0 a i) : i = 4 + a.val := by
  obtain ⟨ht, hf⟩ := h
  rw [raw _ _ _ _ hi] at ht hf
  by_cases hb : i < 4
  · simp only [ite_eq_left hb] at ht hf
    rw [ht] at hf
    contradiction
  · have h : i - 4 = a.val := by simpa [hb] using ht
    omega

private lemma walk {C : Circuit} (hm : Monotone2 C) {n : ℕ} {T : Set ℕ}
    (hc : Cone C n T) {u v : Fin 4} {a : ℕ}
    (ha : ∀ i < 8, diff C u v i → i = a) (w : ℕ)
    (hw : w ∈ T) (hn : 8 ≤ w) (hd : diff C u v w) :
    ∃ p g, p ≤ w ∧ p ∈ T ∧ node C p g ∧ diff C u v p ∧ a ∈ g.inputs ∧ a ∈ T := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    obtain ⟨g, hg⟩ := nodeOfTrue hn hd.1
    obtain ⟨i, hi, hlt, hdi⟩ := desc hm hg hd
    have hit := closed hc hw hg hi hlt
    by_cases hir : i < 8
    · have he := ha i hir hdi
      subst i
      exact ⟨w, g, le_rfl, hw, hg, hd, hi, hit⟩
    · obtain ⟨p, f, hp, ht, hf, hdp, ham, hat⟩ := ih i hlt hit (by omega) hdi
      exact ⟨p, f, by omega, ht, hf, hdp, ham, hat⟩

private lemma specNeg {C : Circuit} {n w : ℕ} (hs : Spec C n w) {a : Fin 4}
    (ha : a.val ≠ 0) (han : a.val < n) : V C a a w = false := by
  simpa [ha] using hs a a han han

private lemma specL {C : Circuit} {n w : ℕ} (hs : Spec C n w) {a : Fin 4}
    (ha : a.val ≠ 0) (han : a.val < n) : diff C a 0 w := by
  have hn : (0 : Fin 4).val < n := by change 0 < n; omega
  exact ⟨by simpa [ha] using hs a 0 han hn, by simpa using hs 0 0 hn hn⟩

private lemma specR {C : Circuit} {n w : ℕ} (hs : Spec C n w) {a : Fin 4}
    (ha : a.val ≠ 0) (han : a.val < n) : diff C 0 a w := by
  have hn : (0 : Fin 4).val < n := by change 0 < n; omega
  exact ⟨by simpa [ha] using hs 0 a hn han, by simpa using hs 0 0 hn hn⟩

private lemma outputNoRaw {C : Circuit} (hm : Monotone2 C) {n w : ℕ} {T : Set ℕ}
    (hn : 2 ≤ n) (hs : Spec C n w) (hc : Cone C n T) (hw : w ∈ T)
    {g : Gate} (hg : node C w g) {i : ℕ} (hi : i ∈ g.inputs) : 8 ≤ i := by
  by_contra! hir
  have hil : i < w := by have := hg.1; omega
  have hit := (hc i (closed hc hw hg hi hil)).1 hir
  rcases (nodeMono hm hg).1 with ha | ho
  · have h1 := (specL hs (a := 1) (by decide) (by change 1 < n; omega)).1
    have h2 := (specR hs (a := 1) (by decide) (by change 1 < n; omega)).1
    have h1 := andArg hg ha hi h1
    have h2 := andArg hg ha hi h2
    simp only [arg, ite_eq_left hil, raw C _ _ _ hir] at h1 h2
    split at h1 <;> rename_i h
    · simp [h] at h2
      simp at h1
      omega
    · simp [h] at h2
      simp at h1
      omega
  · let a : Fin 4 := ⟨if i < 4 then i else i-4, by split <;> omega⟩
    have han : a.val < n := by dsimp [a]; split <;> omega
    have ht : V C a a i = true := by
      rw [raw C _ _ _ hir]
      by_cases h : i < 4 <;> simp [h, a]
    have hf : V C a a w = false := by
      simpa using hs a a han han
    have := orTrue hg ho hi (u := a) (v := a) (by simp [arg, hil, ht])
    simp_all

private lemma twoInputs {xs : List ℕ} (hlen : xs.length ≤ 2) {a b : ℕ}
    (ha : a ∈ xs) (hb : b ∈ xs) (hab : a ≠ b) : ∀ i ∈ xs, i = a ∨ i = b := by
  obtain _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ := xs
  · simp at ha
  · simp_all
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha hb ⊢
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
  · simp at hlen

private def D (C : Circuit) (a : Fin 4) (w : ℕ) : Prop :=
  diff C a 0 w ∨ diff C 0 a w

private lemma excluded {C : Circuit} (hm : Monotone2 C) {n w : ℕ} {T : Set ℕ}
    (hc : Cone C n T) (ht : w ∈ T) (hw : 8 ≤ w) {a : Fin 4} (ha : n ≤ a.val) :
    ¬ D C a w := by
  intro hd
  rcases hd with hd | hd
  · obtain ⟨p,g,_,_,_,_,_,hat⟩ := walk hm hc (fun _ hi => rawDiffL hi) w ht hw hd
    have h := (hc a.val hat).1 (by have := a.isLt; omega)
    have := a.isLt
    omega
  · obtain ⟨p,g,_,_,_,_,_,hat⟩ := walk hm hc (fun _ hi => rawDiffR hi) w ht hw hd
    have h := (hc (4+a.val) hat).1 (by have := a.isLt; omega)
    omega

private lemma stage {C : Circuit} (hm : Monotone2 C) {n w : ℕ} {T : Set ℕ}
    (hn : 2 ≤ n) (hs : Spec C n w) (hc : Cone C n T) (hw : w ∈ T)
    (a : Fin 4) (ha : a.val + 1 = n) :
    ∃ s : Finset ℕ, s.card = 3 ∧ ∀ i ∈ s, 8 ≤ i ∧ i < 8 + C.size ∧ i ∈ T ∧
      (2 < n → D C a i) := by
  have h0 : a.val ≠ 0 := by omega
  have han : a.val < n := by omega
  have hl := specL hs h0 han
  have hr := specR hs h0 han
  have hwr : 8 ≤ w := by
    by_contra! h
    have h1 := rawDiffL h hl
    have h2 := rawDiffR h hr
    omega
  obtain ⟨g,hg⟩ := nodeOfTrue hwr hl.1
  have noRaw {i : ℕ} : i ∈ g.inputs → 8 ≤ i := outputNoRaw hm hn hs hc hw hg
  obtain ⟨p,f,hpw,hpt,hpf,hpd,hpa,_⟩ := walk hm hc (fun _ hi => rawDiffL hi) w hw hwr hl
  obtain ⟨q,e,hqw,hqt,hqe,hqd,hqa,_⟩ := walk hm hc (fun _ hi => rawDiffR hi) w hw hwr hr
  have hpl : p < w := by
    by_contra! h
    have heq : p = w := by omega
    subst p
    have : f = g := Option.some.inj (hpf.2.symm.trans hg.2)
    subst f
    have := noRaw hpa
    have := a.isLt
    omega
  have hql : q < w := by
    by_contra! h
    have heq : q = w := by omega
    subst q
    have : e = g := Option.some.inj (hqe.2.symm.trans hg.2)
    subst e
    have := noRaw hqa
    have := a.isLt
    omega
  have hmake : ∀ (r : ℕ) (f' : Gate), r < w → r ≠ p → r ∈ T → node C r f' →
      (2 < n → D C a r) → ∃ s : Finset ℕ, s.card = 3 ∧ ∀ i ∈ s,
        8 ≤ i ∧ i < 8 + C.size ∧ i ∈ T ∧ (2 < n → D C a i) := by
    intro r f' hrl hrp hrt hrf hrd
    refine ⟨{w,p,r}, by simp [ne_of_gt hpl, ne_of_gt hrl, Ne.symm hrp], ?_⟩
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact ⟨hwr,nodeLt hg,hw,fun _ => Or.inl hl⟩
    · exact ⟨hpf.1,nodeLt hpf,hpt,fun _ => Or.inl hpd⟩
    · exact ⟨hrf.1,nodeLt hrf,hrt,hrd⟩
  by_cases hpq : q = p
  · subst q
    have : e = f := Option.some.inj (hqe.2.symm.trans hpf.2)
    subst e
    have inp := twoInputs (nodeMono hm hpf).2 hpa hqa (by omega : a.val ≠ 4 + a.val)
    have hal : a.val < p := by have := a.isLt; have := hpf.1; omega
    have har : 4 + a.val < p := by have := a.isLt; have := hpf.1; omega
    have hrawL (u v : Fin 4) : V C u v a.val = decide (a.val = u.val) := by
      have ha4 := a.isLt
      simp [raw C u v a.val (by omega), ha4]
    have hrawR (u v : Fin 4) : V C u v (4 + a.val) = decide (a.val = v.val) := by
      have ha4 := a.isLt
      rw [raw C u v _ (by omega), ite_eq_right (by omega)]
      simp
    have haa : V C a a p = true := by
      rcases (nodeMono hm hpf).1 with hf | hf
      · apply andTrue hpf hf
        intro i hi
        rcases inp i hi with rfl | rfl
        · simp [arg, hal, hrawL]
        · simp [arg, har, hrawR]
      · exact orTrue hpf hf hpa (by simp [arg, hal, hrawL])
    obtain ⟨i,hi,hil,hid⟩ := desc hm hg hl
    by_cases hip : i = p
    · subst i
      rcases (nodeMono hm hg).1 with hga | hgo
      · by_cases hbig : 2 < n
        · have ha1 : a.val ≠ (1 : Fin 4).val := by change a.val ≠ 1; omega
          have hfalse : V C 0 1 p = false := by
            cases ht : V C 0 1 p
            · rfl
            · exfalso
              rcases (nodeMono hm hpf).1 with hf | hf
              · have hh := andArg hpf hf hpa ht
                simp [arg, hal, hrawL, h0] at hh
              · rw [nodeEval hpf, hf] at ht
                simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at ht
                obtain ⟨b,⟨j,hj,rfl⟩,hb⟩ := ht
                rcases inp j hj with rfl | rfl
                · simp [arg, hal, hrawL, h0] at hb
                · simp [arg, har, hrawR] at hb
                  exact ha1 hb
          have hpositive := (specR hs (a := 1) (by decide) (by change 1 < n; omega)).1
          have hbad := andArg hg hga hi hpositive
          simp [arg, hpl, hfalse] at hbad
        · have hf := specNeg hs h0 han
          have hother : ∃ j ∈ g.inputs, j ≠ p := by
            by_contra! hnop
            have hv : V C a a w = true := andTrue hg hga (by
              intro j hj
              rw [hnop j hj]
              simp [arg, hpl, haa])
            simp_all
          obtain ⟨j,hj,hjp⟩ := hother
          have ht := andArg hg hga hj hl.1
          have hjl : j < w := by
            by_contra h
            simp [arg, h] at ht
          have hj8 := noRaw hj
          have hjv : V C a 0 j = true := by simpa [arg, hjl] using ht
          obtain ⟨fj,hfj⟩ := nodeOfTrue hj8 hjv
          exact hmake j fj hjl hjp (closed hc hw hg hj hjl) hfj (fun h => (hbig h).elim)
      · have hv : V C a a w = true := orTrue hg hgo hi (by simp [arg, hpl, haa])
        simp [specNeg hs h0 han] at hv
    · obtain ⟨fi,hfi⟩ := nodeOfTrue (noRaw hi) hid.1
      exact hmake i fi hil hip (closed hc hw hg hi hil) hfi (fun _ => Or.inl hid)
  · exact hmake q e hql hpq hqt hqe (fun _ => Or.inr hqd)

private lemma impossible {C : Circuit} (hm : Monotone2 C) (hb : C.size ≤ 8)
    (o : ℕ → ℕ) (h : ∀ n : ℕ, 2 ≤ n → n ≤ 4 →
      (∃ T : Set ℕ, o n ∈ T ∧ Cone C n T) ∧ Spec C n (o n)) : False := by
  obtain ⟨⟨T2,h2,hc2⟩,hs2⟩ := h 2 (by decide) (by decide)
  obtain ⟨⟨T3,h3,hc3⟩,hs3⟩ := h 3 (by decide) (by decide)
  obtain ⟨⟨T4,h4,hc4⟩,hs4⟩ := h 4 (by decide) (by decide)
  obtain ⟨s2,c2,m2⟩ := stage hm (by decide) hs2 hc2 h2 1 (by decide)
  obtain ⟨s3,c3,m3⟩ := stage hm (by decide) hs3 hc3 h3 2 (by decide)
  obtain ⟨s4,c4,m4⟩ := stage hm (by decide) hs4 hc4 h4 3 (by decide)
  have dis23 : Disjoint s2 s3 := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    exact excluded hm hc2 (m2 i hi).2.2.1 (m2 i hi).1 (by decide : 2 ≤ (2 : Fin 4).val)
      ((m3 i hj).2.2.2 (by decide : 2 < 3))
  have dis24 : Disjoint s2 s4 := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    exact excluded hm hc2 (m2 i hi).2.2.1 (m2 i hi).1 (by decide : 2 ≤ (3 : Fin 4).val)
      ((m4 i hj).2.2.2 (by decide : 2 < 4))
  have dis34 : Disjoint s3 s4 := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    exact excluded hm hc3 (m3 i hi).2.2.1 (m3 i hi).1 (by decide : 3 ≤ (3 : Fin 4).val)
      ((m4 i hj).2.2.2 (by decide : 2 < 4))
  have dis : Disjoint (s2 ∪ s3) s4 := Finset.disjoint_union_left.mpr ⟨dis24,dis34⟩
  have hsub : s2 ∪ s3 ∪ s4 ⊆ Finset.Ico 8 16 := by
    intro i hi
    simp only [Finset.mem_union] at hi
    rw [Finset.mem_Ico]
    rcases hi with (hi | hi) | hi
    · obtain ⟨hlo,hhi,_⟩ := m2 i hi; omega
    · obtain ⟨hlo,hhi,_⟩ := m3 i hi; omega
    · obtain ⟨hlo,hhi,_⟩ := m4 i hi; omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint dis, Finset.card_union_of_disjoint dis23, c2, c3, c4,
    Nat.card_Ico] at hcard
  omega

end PEqualNP.Outside.L_meta_93711

theorem PEqualNP.Outside.L_meta_93711 :
    ¬ (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ → ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 8 ∧ ∀ n : ℕ, 2 ≤ n → n ≤ 4 → (∃ T : Set ℕ, o n ∈ T ∧ ∀ w ∈ T, (w < 8 → w < n ∨ (4 ≤ w ∧ w < 4 + n)) ∧ (8 ≤ w → ∀ g ∈ C.gates[w - 8]?, ∀ i ∈ g.inputs, i < w → i ∈ T)) ∧ ∀ u v : Fin 4, u.val < n → v.val < n → (C.wires (PEqualNP.Represents.oneEach u v)).getD (o n) false = xor (decide (u.val = 0)) (decide (v.val = 0))) := by
  rintro ⟨C,o,hm,hb,h⟩
  exact PEqualNP.Outside.L_meta_93711.impossible hm hb o h
