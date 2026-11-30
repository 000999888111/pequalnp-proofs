import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_94033__k8
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN


def stepW (w : List Bool) (g : PEqualNP.CircuitLowerBounds.Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq (C : PEqualNP.CircuitLowerBounds.Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl stepW x := rfl

theorem gd_left {w u : List Bool} {j : ℕ} (h : j < w.length) :
    (w ++ u).getD j false = w.getD j false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem gd_right {w u : List Bool} {j : ℕ} (h : w.length ≤ j) :
    (w ++ u).getD j false = u.getD (j - w.length) false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem gd_out {w : List Bool} {j : ℕ} (h : w.length ≤ j) : w.getD j false = false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]

theorem foldl_len : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (w : List Bool),
    (gs.foldl stepW w).length = w.length + gs.length
  | [], w => by simp
  | g :: gs, w => by
    rw [List.foldl_cons, foldl_len gs]
    simp only [stepW, List.length_append, List.length_cons, List.length_nil]
    omega

theorem foldl_pre : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (w : List Bool) (j : ℕ),
    j < w.length → (gs.foldl stepW w).getD j false = w.getD j false
  | [], _, _, _ => rfl
  | g :: gs, w, j, h => by
    rw [List.foldl_cons, foldl_pre gs _ j (by simp only [stepW, List.length_append]; omega)]
    exact gd_left h

theorem xr_len (n r : ℕ) : (xr n r).length = n := by simp [xr]

theorem xr_getD {n r j : ℕ} (h : j < n) : (xr n r).getD j false = r.testBit j := by
  simp [xr, List.getD_eq_getElem?_getD, h]

def rm (q t j : ℕ) : ℕ := if j < q then j else if j = q then t else j - 1

def rmG (q t : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate) : PEqualNP.CircuitLowerBounds.Gate :=
  ⟨g.op, g.inputs.map (rm q t)⟩

theorem gd_rm {w u : List Bool} {v : Bool} {q t : ℕ} (j : ℕ) (hq : w.length = q)
    (ht : (t < q ∧ w.getD t false = v) ∨ (q + u.length ≤ t ∧ v = false)) :
    (w ++ v :: u).getD j false = (w ++ u).getD (rm q t j) false := by
  unfold rm
  by_cases h1 : j < q
  · rw [ite_eq_left h1, gd_left (by omega), gd_left (by omega)]
  · rw [ite_eq_right h1]
    by_cases h2 : j = q
    · rw [ite_eq_left h2, gd_right (show w.length ≤ j by omega), show j - w.length = 0 by omega,
        List.getD_cons_zero]
      rcases ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
      · rw [gd_left (by omega), ht2]
      · rw [gd_out (by simp only [List.length_append]; omega), ht2]
    · rw [ite_eq_right h2, gd_right (show w.length ≤ j by omega), gd_right (show w.length ≤ j - 1 by omega),
        show j - w.length = (j - 1 - w.length) + 1 by omega, List.getD_cons_succ]

theorem foldl_rm (q t : ℕ) (w : List Bool) (v : Bool) (hq : w.length = q) :
    ∀ (post : List PEqualNP.CircuitLowerBounds.Gate) (u : List Bool),
      ((t < q ∧ w.getD t false = v) ∨ (q + u.length + post.length ≤ t ∧ v = false)) →
      ∃ u' : List Bool, post.foldl stepW (w ++ v :: u) = w ++ v :: u' ∧
        (post.map (rmG q t)).foldl stepW (w ++ u) = w ++ u' ∧ u'.length = u.length + post.length
  | [], u, _ => ⟨u, rfl, rfl, by simp⟩
  | g :: post, u, ht => by
    obtain ⟨a, ha⟩ : ∃ a, a = g.op.eval (g.inputs.map fun i => (w ++ v :: u).getD i false) :=
      ⟨_, rfl⟩
    have hval : (rmG q t g).op.eval ((rmG q t g).inputs.map fun i => (w ++ u).getD i false) = a := by
      rw [ha]
      simp only [rmG, List.map_map]
      congr 1
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply]
      refine (gd_rm j hq ?_).symm
      rcases ht with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨by omega, h2⟩
    have e1 : stepW (w ++ v :: u) g = w ++ v :: (u ++ [a]) := by
      rw [stepW, ← ha]; simp
    have e2 : stepW (w ++ u) (rmG q t g) = w ++ (u ++ [a]) := by
      rw [stepW, hval, List.append_assoc]
    obtain ⟨u', h1, h2, h3⟩ := foldl_rm q t w v hq post (u ++ [a]) (by
      rcases ht with h | ⟨h1, h2⟩
      · exact Or.inl h
      · refine Or.inr ⟨?_, h2⟩
        simp only [List.length_append, List.length_cons, List.length_nil] at h1 ⊢
        omega)
    refine ⟨u', ?_, ?_, ?_⟩
    · rw [List.foldl_cons, e1, h1]
    · rw [List.map_cons, List.foldl_cons, e2, h2]
    · rw [h3]; simp only [List.length_append, List.length_cons, List.length_nil]; omega

def Reads (i : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate) : Prop :=
  (g.op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ g.inputs.head? = some i) ∨
  ((g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧
    i ∈ g.inputs)

def tgt (q i B : ℕ) : PEqualNP.CircuitLowerBounds.GateOp → List ℕ → ℕ
  | PEqualNP.CircuitLowerBounds.GateOp.not, _ => B
  | PEqualNP.CircuitLowerBounds.GateOp.and, [a, b] =>
    if a = i then (if b < q then b else B) else (if a < q then a else B)
  | _, _ => i

theorem tgt_ok (w : List Bool) (i B : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate)
    (hB : w.length ≤ B) (hi : i < w.length) (hwi : w.getD i false = true)
    (hop : g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨
      g.op = PEqualNP.CircuitLowerBounds.GateOp.not)
    (hlen : g.inputs.length ≤ 2) (hr : Reads i g) :
    (tgt w.length i B g.op g.inputs < w.length ∧
      w.getD (tgt w.length i B g.op g.inputs) false = g.op.eval (g.inputs.map fun j => w.getD j false)) ∨
    (tgt w.length i B g.op g.inputs = B ∧ g.op.eval (g.inputs.map fun j => w.getD j false) = false) := by
  rcases g with ⟨op, ins⟩
  simp only at hop hlen hr ⊢
  rcases hop with rfl | rfl | rfl
  · have hm : i ∈ ins := by
      rcases hr with ⟨h, _⟩ | ⟨_, h⟩
      · cases h
      · exact h
    match ins, hlen, hm with
    | [a], _, hm =>
      have : a = i := by simp only [List.mem_singleton] at hm; exact hm.symm
      subst this
      left
      simp [tgt, PEqualNP.CircuitLowerBounds.GateOp.eval, hwi, hi]
    | [a, b], _, hm =>
      simp only [tgt, PEqualNP.CircuitLowerBounds.GateOp.eval, List.map_cons, List.map_nil,
        List.all_cons, List.all_nil, id, Bool.and_true]
      by_cases hai : a = i
      · subst hai
        rw [ite_eq_left rfl, hwi, Bool.true_and]
        by_cases hb : b < w.length
        · exact Or.inl ⟨by rw [ite_eq_left hb]; exact hb, by rw [ite_eq_left hb]⟩
        · right; rw [ite_eq_right hb]; exact ⟨rfl, gd_out (by omega)⟩
      · have hbi : b = i := by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
          rcases hm with h | h
          · exact absurd h.symm hai
          · exact h.symm
        subst hbi
        rw [ite_eq_right hai, hwi, Bool.and_true]
        by_cases ha : a < w.length
        · exact Or.inl ⟨by rw [ite_eq_left ha]; exact ha, by rw [ite_eq_left ha]⟩
        · right; rw [ite_eq_right ha]; exact ⟨rfl, gd_out (by omega)⟩
    | [], _, hm => simp at hm
    | _ :: _ :: _ :: _, hlen, _ => exact absurd hlen (by simp)
  · have hm : i ∈ ins := by
      rcases hr with ⟨h, _⟩ | ⟨_, h⟩
      · cases h
      · exact h
    left
    refine ⟨by simp only [tgt]; exact hi, ?_⟩
    simp only [tgt, PEqualNP.CircuitLowerBounds.GateOp.eval, hwi]
    symm
    rw [List.any_eq_true]
    exact ⟨true, List.mem_map.2 ⟨i, hm, hwi⟩, rfl⟩
  · have hh : ins.head? = some i := by
      rcases hr with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · rcases h with h | h <;> cases h
    right
    refine ⟨rfl, ?_⟩
    cases ins with
    | nil => simp at hh
    | cons a rest =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      simp only [PEqualNP.CircuitLowerBounds.GateOp.eval, List.map_cons, List.headD_cons, hwi,
        Bool.not_true]

theorem indep (i : ℕ) : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (w w' : List Bool),
    w.length = w'.length → (∀ j, j ≠ i → w.getD j false = w'.getD j false) →
    (∀ g ∈ gs, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨
      g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ ¬ Reads i g) →
    ∀ j, j ≠ i → (gs.foldl stepW w).getD j false = (gs.foldl stepW w').getD j false
  | [], _, _, _, h, _ => h
  | g :: gs, w, w', hl, h, hg => by
    rw [List.foldl_cons, List.foldl_cons]
    have hv : g.op.eval (g.inputs.map fun k => w.getD k false) =
        g.op.eval (g.inputs.map fun k => w'.getD k false) := by
      obtain ⟨hop, hnr⟩ := hg g List.mem_cons_self
      rcases g with ⟨op, ins⟩
      simp only at hop hnr ⊢
      rcases hop with rfl | rfl | rfl
      · have hn : i ∉ ins := fun hm => hnr (Or.inr ⟨Or.inl rfl, hm⟩)
        congr 1
        apply List.map_congr_left
        intro k hk
        exact h k (fun e => hn (e ▸ hk))
      · have hn : i ∉ ins := fun hm => hnr (Or.inr ⟨Or.inr rfl, hm⟩)
        congr 1
        apply List.map_congr_left
        intro k hk
        exact h k (fun e => hn (e ▸ hk))
      · cases ins with
        | nil => rfl
        | cons a rest =>
          have ha : a ≠ i := fun e => hnr (Or.inl ⟨rfl, by simp [e]⟩)
          simp only [PEqualNP.CircuitLowerBounds.GateOp.eval, List.map_cons, List.headD_cons]
          rw [h a ha]
    apply indep i gs
    · simp only [stepW, List.length_append, List.length_cons, List.length_nil, hl]
    · intro j hj
      by_cases hjl : j < w.length
      · simp only [stepW]
        rw [gd_left hjl, gd_left (by omega)]
        exact h j hj
      · simp only [stepW]
        rw [gd_right (by omega), gd_right (by omega), hl, hv]
    · intro g' hg'
      exact hg g' (List.mem_cons_of_mem _ hg')

theorem elim_step (n i : ℕ) (hi : i < n) (g : ℕ → Bool) (R : ℕ → Bool) (r0 r1 r2 : ℕ)
    (h0 : R r0 = true) (h1 : R r1 = true) (h2 : R r2 = true)
    (hflip : ∀ j < n, j ≠ i → r0.testBit j = r1.testBit j) (hg : g r0 ≠ g r1)
    (hg2 : g r2 ≠ r2.testBit i)
    (C : PEqualNP.CircuitLowerBounds.Circuit) (hC : PEqualNP.MetaComplexity.FanInTwo C)
    (hev : ∀ r, R r = true → C.eval (xr n r) = g r) :
    ∃ C' : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C' ∧
      C'.gates.length + 1 ≤ C.gates.length ∧
      ∀ r, (R r && r.testBit i) = true → C'.eval (xr n r) = g r := by
  classical
  have hop : ∀ g' ∈ C.gates, (g'.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
      g'.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g'.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧
      g'.inputs.length ≤ 2 := by
    intro g' hg'
    obtain ⟨ha, hb⟩ := hC g' hg'
    refine ⟨?_, hb⟩
    simpa using ha
  by_cases hr : ∃ g' ∈ C.gates, Reads i g'
  · obtain ⟨gg, hmem, hrd⟩ := hr
    obtain ⟨pre, post, hgs⟩ := List.append_of_mem hmem
    obtain ⟨q, hq⟩ : ∃ q, q = n + pre.length := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = n + pre.length + post.length := ⟨_, rfl⟩
    obtain ⟨t, htd⟩ : ∃ t, t = tgt q i B gg.op gg.inputs := ⟨_, rfl⟩
    refine ⟨⟨pre ++ post.map (rmG q t), rm q t C.output⟩, ?_, ?_, ?_⟩
    · intro g' hg'
      rcases List.mem_append.1 hg' with h | h
      · exact hC g' (by rw [hgs]; exact List.mem_append_left _ h)
      · obtain ⟨g'', hg'', rfl⟩ := List.mem_map.1 h
        have := hC g'' (by rw [hgs]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hg''))
        simpa [rmG] using this
    · rw [hgs]
      simp only [List.length_append, List.length_map, List.length_cons]
      omega
    · intro r hr
      simp only [Bool.and_eq_true] at hr
      obtain ⟨hR, hbit⟩ := hr
      rw [← hev r hR]
      obtain ⟨w, hw⟩ : ∃ w, w = pre.foldl stepW (xr n r) := ⟨_, rfl⟩
      have hwl : w.length = q := by rw [hw, foldl_len, xr_len, hq]
      have hwi : w.getD i false = true := by
        rw [hw, foldl_pre _ _ _ (by rw [xr_len]; exact hi), xr_getD hi, hbit]
      have ht := tgt_ok w i B gg (by omega) (by omega) hwi (hop gg hmem).1 (hop gg hmem).2 hrd
      rw [hwl, ← htd] at ht
      obtain ⟨v, hv⟩ : ∃ v, v = gg.op.eval (gg.inputs.map fun j => w.getD j false) := ⟨_, rfl⟩
      rw [← hv] at ht
      obtain ⟨u', e1, e2, e3⟩ := foldl_rm q t w v hwl post [] (by
        rcases ht with h | ⟨h1, h2⟩
        · exact Or.inl h
        · refine Or.inr ⟨?_, h2⟩
          simp only [List.length_nil]
          omega)
      have hs : stepW w gg = w ++ v :: [] := by rw [stepW, hv]
      rw [List.append_nil] at e2
      simp only [PEqualNP.CircuitLowerBounds.Circuit.eval, wires_eq]
      rw [hgs, List.foldl_append, List.foldl_append, List.foldl_cons, ← hw, hs, e1, e2]
      symm
      apply gd_rm _ hwl
      rcases ht with h | ⟨h1, h2⟩
      · exact Or.inl h
      · refine Or.inr ⟨?_, h2⟩
        rw [e3]
        simp only [List.length_nil]
        omega
  · exfalso
    simp only [not_exists, not_and] at hr
    have hout : C.output ≠ i := by
      intro ho
      apply hg2
      rw [← hev r2 h2]
      simp only [PEqualNP.CircuitLowerBounds.Circuit.eval, wires_eq, ho]
      rw [foldl_pre _ _ _ (by rw [xr_len]; exact hi), xr_getD hi]
    apply hg
    rw [← hev r0 h0, ← hev r1 h1]
    simp only [PEqualNP.CircuitLowerBounds.Circuit.eval, wires_eq]
    refine indep i C.gates (xr n r0) (xr n r1) (by rw [xr_len, xr_len]) ?_
      (fun g' hg' => ⟨(hop g' hg').1, hr g' hg'⟩) C.output hout
    intro j hj
    by_cases hjn : j < n
    · rw [xr_getD hjn, xr_getD hjn]
      exact hflip j hjn hj
    · rw [gd_out (by rw [xr_len]; omega), gd_out (by rw [xr_len]; omega)]

theorem sat_of_rows (n s : ℕ) (g : ℕ → Bool) (rows : List ℕ) (hrows : ∀ r ∈ rows, r < 2 ^ n)
    (C : PEqualNP.CircuitLowerBounds.Circuit) (hC : PEqualNP.MetaComplexity.FanInTwo C)
    (hsz : C.gates.length ≤ s) (hev : ∀ r ∈ rows, C.eval (xr n r) = g r) :
    FormulaSat (enc2 n s g rows) := by
  have hv := valid_ofCirc n s g (· ∈ rows) C hC hsz hev
  obtain ⟨M, hM, hnf, hlx⟩ := exists_nf2 ⟨_, hv⟩
  exact ⟨val n s M, enc2_sat hrows hM hnf hlx⟩

theorem elim_at (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (hC : PEqualNP.MetaComplexity.FanInTwo C)
    (pre post : List PEqualNP.CircuitLowerBounds.Gate) (gg : PEqualNP.CircuitLowerBounds.Gate)
    (hgs : C.gates = pre ++ gg :: post) (t : ℕ) (X : List Bool → Prop)
    (hX : ∀ x, X x → x.length = n ∧
      ((t < n + pre.length ∧ (pre.foldl stepW x).getD t false =
          gg.op.eval (gg.inputs.map fun j => (pre.foldl stepW x).getD j false)) ∨
       (t = n + pre.length + post.length ∧
          gg.op.eval (gg.inputs.map fun j => (pre.foldl stepW x).getD j false) = false))) :
    ∃ C' : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C' ∧
      C'.gates.length + 1 ≤ C.gates.length ∧ ∀ x, X x → C'.eval x = C.eval x := by
  refine ⟨⟨pre ++ post.map (rmG (n + pre.length) t), rm (n + pre.length) t C.output⟩, ?_, ?_, ?_⟩
  · intro g' hg'
    rcases List.mem_append.1 hg' with h | h
    · exact hC g' (by rw [hgs]; exact List.mem_append_left _ h)
    · obtain ⟨g'', hg'', rfl⟩ := List.mem_map.1 h
      have := hC g'' (by rw [hgs]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hg''))
      simpa [rmG] using this
  · rw [hgs]
    simp only [List.length_append, List.length_map, List.length_cons]
    omega
  · intro x hx
    obtain ⟨hxl, ht⟩ := hX x hx
    obtain ⟨w, hw⟩ : ∃ w, w = pre.foldl stepW x := ⟨_, rfl⟩
    rw [← hw] at ht
    have hwl : w.length = n + pre.length := by rw [hw, foldl_len, hxl]
    obtain ⟨v, hv⟩ : ∃ v, v = gg.op.eval (gg.inputs.map fun j => w.getD j false) := ⟨_, rfl⟩
    rw [← hv] at ht
    obtain ⟨u', e1, e2, e3⟩ := foldl_rm (n + pre.length) t w v hwl post [] (by
      rcases ht with h | ⟨h1, h2⟩
      · exact Or.inl h
      · refine Or.inr ⟨?_, h2⟩
        simp only [List.length_nil]
        omega)
    have hs : stepW w gg = w ++ v :: [] := by rw [stepW, hv]
    rw [List.append_nil] at e2
    simp only [PEqualNP.CircuitLowerBounds.Circuit.eval, wires_eq]
    rw [hgs, List.foldl_append, List.foldl_append, List.foldl_cons, ← hw, hs, e1, e2]
    symm
    apply gd_rm _ hwl
    rcases ht with h | ⟨h1, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨?_, h2⟩
      rw [e3]
      simp only [List.length_nil]
      omega

theorem indepD (D : ℕ → Prop) : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (w w' : List Bool),
    w.length = w'.length → (∀ j, ¬ D j → w.getD j false = w'.getD j false) →
    (∀ g ∈ gs, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨
      g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ ∀ d, D d → ¬ Reads d g) →
    ∀ j, ¬ D j → (gs.foldl stepW w).getD j false = (gs.foldl stepW w').getD j false
  | [], _, _, _, h, _ => h
  | g :: gs, w, w', hl, h, hg => by
    rw [List.foldl_cons, List.foldl_cons]
    have hv : g.op.eval (g.inputs.map fun k => w.getD k false) =
        g.op.eval (g.inputs.map fun k => w'.getD k false) := by
      obtain ⟨hop, hnr⟩ := hg g List.mem_cons_self
      rcases g with ⟨op, ins⟩
      simp only at hop hnr ⊢
      rcases hop with rfl | rfl | rfl
      · congr 1
        apply List.map_congr_left
        intro k hk
        exact h k (fun hd => hnr k hd (Or.inr ⟨Or.inl rfl, hk⟩))
      · congr 1
        apply List.map_congr_left
        intro k hk
        exact h k (fun hd => hnr k hd (Or.inr ⟨Or.inr rfl, hk⟩))
      · cases ins with
        | nil => rfl
        | cons a rest =>
          have ha : ¬ D a := fun hd => hnr a hd (Or.inl ⟨rfl, rfl⟩)
          simp only [PEqualNP.CircuitLowerBounds.GateOp.eval, List.map_cons, List.headD_cons]
          rw [h a ha]
    apply indepD D gs
    · simp only [stepW, List.length_append, List.length_cons, List.length_nil, hl]
    · intro j hj
      by_cases hjl : j < w.length
      · simp only [stepW]
        rw [gd_left hjl, gd_left (by omega)]
        exact h j hj
      · simp only [stepW]
        rw [gd_right (by omega), gd_right (by omega), hl, hv]
    · intro g' hg'
      exact hg g' (List.mem_cons_of_mem _ hg')

theorem first_dec {α : Type} (P : α → Prop) : ∀ (l : List α), (∃ g ∈ l, P g) →
    ∃ pre g post, l = pre ++ g :: post ∧ P g ∧ ∀ g' ∈ pre, ¬ P g'
  | [], h => by simp at h
  | a :: l, h => by
    classical
    by_cases ha : P a
    · exact ⟨[], a, l, rfl, ha, by simp⟩
    · obtain ⟨g, hg, hp⟩ := h
      have hl : ∃ g ∈ l, P g :=
        ⟨g, (List.mem_cons.1 hg).resolve_left (fun e => ha (e ▸ hp)), hp⟩
      obtain ⟨pre, g', post, h1, h2, h3⟩ := first_dec P l hl
      refine ⟨a :: pre, g', post, by rw [h1]; rfl, h2, ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ha
      · exact h3 x hx

def tgt0 (q i B : ℕ) : PEqualNP.CircuitLowerBounds.GateOp → List ℕ → ℕ
  | PEqualNP.CircuitLowerBounds.GateOp.or, [a, b] =>
    if a = i then (if b < q then b else B) else (if a < q then a else B)
  | _, _ => B

theorem tgt0_ok (w : List Bool) (i B : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate)
    (hwi : w.getD i false = false)
    (hop : g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or)
    (hlen : g.inputs.length ≤ 2) (hm : i ∈ g.inputs) :
    (tgt0 w.length i B g.op g.inputs < w.length ∧
      w.getD (tgt0 w.length i B g.op g.inputs) false = g.op.eval (g.inputs.map fun j => w.getD j false)) ∨
    (tgt0 w.length i B g.op g.inputs = B ∧ g.op.eval (g.inputs.map fun j => w.getD j false) = false) := by
  rcases g with ⟨op, ins⟩
  simp only at hop hlen hm ⊢
  rcases hop with rfl | rfl
  · right
    refine ⟨by cases ins <;> rfl, ?_⟩
    simp only [PEqualNP.CircuitLowerBounds.GateOp.eval]
    rw [List.all_eq_false]
    exact ⟨false, List.mem_map.2 ⟨i, hm, hwi⟩, by simp⟩
  · match ins, hlen, hm with
    | [a], _, hm =>
      have : a = i := by simp only [List.mem_singleton] at hm; exact hm.symm
      subst this
      right
      refine ⟨rfl, ?_⟩
      simp only [PEqualNP.CircuitLowerBounds.GateOp.eval, List.map_cons, List.map_nil, List.any_cons,
        List.any_nil, id, Bool.or_false, hwi]
    | [a, b], _, hm =>
      simp only [tgt0, PEqualNP.CircuitLowerBounds.GateOp.eval, List.map_cons, List.map_nil,
        List.any_cons, List.any_nil, id, Bool.or_false]
      by_cases hai : a = i
      · subst hai
        rw [ite_eq_left rfl, hwi, Bool.false_or]
        by_cases hb : b < w.length
        · exact Or.inl ⟨by rw [ite_eq_left hb]; exact hb, by rw [ite_eq_left hb]⟩
        · right; rw [ite_eq_right hb]; exact ⟨rfl, gd_out (by omega)⟩
      · have hbi : b = i := by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
          rcases hm with h | h
          · exact absurd h.symm hai
          · exact h.symm
        subst hbi
        rw [ite_eq_right hai, hwi, Bool.or_false]
        by_cases ha : a < w.length
        · exact Or.inl ⟨by rw [ite_eq_left ha]; exact ha, by rw [ite_eq_left ha]⟩
        · right; rw [ite_eq_right ha]; exact ⟨rfl, gd_out (by omega)⟩
    | [], _, hm => simp at hm
    | _ :: _ :: _ :: _, hlen, _ => exact absurd hlen (by simp)

def NotI (i : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate) : Prop :=
  g.op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ g.inputs.head? = some i

theorem notI_val {i : ℕ} {g : PEqualNP.CircuitLowerBounds.Gate} (h : NotI i g) (w : List Bool) :
    g.op.eval (g.inputs.map fun j => w.getD j false) = !w.getD i false := by
  rcases g with ⟨op, ins⟩
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  subst h1
  cases ins with
  | nil => simp at h2
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at h2
    subst h2
    simp only [PEqualNP.CircuitLowerBounds.GateOp.eval, List.map_cons, List.headD_cons]

theorem elim_step0 (n i : ℕ) (hi : i < n) (g : ℕ → Bool) (R : ℕ → Bool) (r0 r1 r2 r3 : ℕ)
    (h0 : R r0 = true) (h1 : R r1 = true) (h2 : R r2 = true) (h3 : R r3 = true)
    (hflip : ∀ j < n, j ≠ i → r0.testBit j = r1.testBit j) (hg : g r0 ≠ g r1)
    (hg2 : g r2 ≠ r2.testBit i) (hg3 : g r3 ≠ !r3.testBit i)
    (C : PEqualNP.CircuitLowerBounds.Circuit) (hC : PEqualNP.MetaComplexity.FanInTwo C)
    (hev : ∀ r, R r = true → C.eval (xr n r) = g r) :
    ∃ C' : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C' ∧
      C'.gates.length + 1 ≤ C.gates.length ∧
      ∀ r, (R r && !r.testBit i) = true → C'.eval (xr n r) = g r := by
  classical
  have hop : ∀ g' ∈ C.gates, (g'.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
      g'.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g'.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧
      g'.inputs.length ≤ 2 := by
    intro g' hg'
    obtain ⟨ha, hb⟩ := hC g' hg'
    refine ⟨?_, hb⟩
    simpa using ha
  let X : List Bool → Prop := fun x => ∃ r, x = xr n r ∧ (R r && !r.testBit i) = true
  have fin : (∃ C' : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C' ∧
      C'.gates.length + 1 ≤ C.gates.length ∧ ∀ x, X x → C'.eval x = C.eval x) →
      ∃ C' : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C' ∧
      C'.gates.length + 1 ≤ C.gates.length ∧
      ∀ r, (R r && !r.testBit i) = true → C'.eval (xr n r) = g r := by
    rintro ⟨C', h1, h2, h3⟩
    refine ⟨C', h1, h2, fun r hr => ?_⟩
    rw [h3 _ ⟨r, rfl, hr⟩]
    simp only [Bool.and_eq_true] at hr
    exact hev r hr.1
  have hXi : ∀ x, X x → x.length = n ∧ x.getD i false = false := by
    rintro x ⟨r, rfl, hr⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hr
    exact ⟨xr_len n r, by rw [xr_getD hi, hr.2]⟩
  by_cases hA : ∃ gg ∈ C.gates, (gg.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
      gg.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ i ∈ gg.inputs
  · obtain ⟨gg, hmem, hab, hm⟩ := hA
    obtain ⟨pre, post, hgs⟩ := List.append_of_mem hmem
    apply fin
    refine elim_at n C hC pre post gg hgs (tgt0 (n + pre.length) i (n + pre.length + post.length) gg.op gg.inputs)
      X fun x hx => ⟨(hXi x hx).1, ?_⟩
    have hwl : (pre.foldl stepW x).length = n + pre.length := by rw [foldl_len, (hXi x hx).1]
    have hwi : (pre.foldl stepW x).getD i false = false := by
      rw [foldl_pre _ _ _ (by rw [(hXi x hx).1]; exact hi), (hXi x hx).2]
    have := tgt0_ok (pre.foldl stepW x) i (n + pre.length + post.length) gg hwi hab (hop gg hmem).2 hm
    rw [hwl] at this
    exact this
  by_cases hB : ∃ gg ∈ C.gates, NotI i gg
  · obtain ⟨pre, g1, rest, hgs, hn1, hpre⟩ := first_dec (NotI i) C.gates hB
    by_cases hB1 : ∃ g2 ∈ rest, NotI i g2
    · obtain ⟨g2, hm2, hn2⟩ := hB1
      obtain ⟨mid, post, hrest⟩ := List.append_of_mem hm2
      apply fin
      refine elim_at n C hC (pre ++ g1 :: mid) post g2 (by rw [hgs, hrest]; simp) (n + pre.length)
        X fun x hx => ⟨(hXi x hx).1, Or.inl ⟨by simp only [List.length_append, List.length_cons]; omega, ?_⟩⟩
      have hl : (pre.foldl stepW x).length = n + pre.length := by rw [foldl_len, (hXi x hx).1]
      have hl1 : (stepW (pre.foldl stepW x) g1).length = n + pre.length + 1 := by
        simp only [stepW, List.length_append, List.length_cons, List.length_nil, hl]
      rw [notI_val hn2, List.foldl_append, List.foldl_cons,
        foldl_pre mid _ (n + pre.length) (by omega), foldl_pre mid _ i (by omega)]
      simp only [stepW]
      rw [gd_right (show (pre.foldl stepW x).length ≤ n + pre.length by omega),
        gd_left (show i < (pre.foldl stepW x).length by omega), hl, Nat.sub_self, List.getD_cons_zero,
        notI_val hn1]
    by_cases hB2 : ∃ h ∈ rest, Reads (n + pre.length) h
    · obtain ⟨hh, hmh, hrh⟩ := hB2
      obtain ⟨mid, post, hrest⟩ := List.append_of_mem hmh
      have hmem : hh ∈ C.gates := by rw [hgs]; simp [hmh]
      apply fin
      refine elim_at n C hC (pre ++ g1 :: mid) post hh (by rw [hgs, hrest]; simp)
        (tgt (n + (pre ++ g1 :: mid).length) (n + pre.length)
          (n + (pre ++ g1 :: mid).length + post.length) hh.op hh.inputs)
        X fun x hx => ⟨(hXi x hx).1, ?_⟩
      have hwl : ((pre ++ g1 :: mid).foldl stepW x).length = n + (pre ++ g1 :: mid).length := by
        rw [foldl_len, (hXi x hx).1]
      have hwt : ((pre ++ g1 :: mid).foldl stepW x).getD (n + pre.length) false = true := by
        have hl : (pre.foldl stepW x).length = n + pre.length := by rw [foldl_len, (hXi x hx).1]
        have hl1 : (stepW (pre.foldl stepW x) g1).length = n + pre.length + 1 := by
          simp only [stepW, List.length_append, List.length_cons, List.length_nil, hl]
        rw [List.foldl_append, List.foldl_cons, foldl_pre mid _ (n + pre.length) (by omega)]
        simp only [stepW]
        rw [gd_right (show (pre.foldl stepW x).length ≤ n + pre.length by omega), hl, Nat.sub_self,
          List.getD_cons_zero, notI_val hn1,
          foldl_pre pre x i (by rw [(hXi x hx).1]; exact hi), (hXi x hx).2]
        rfl
      have := tgt_ok ((pre ++ g1 :: mid).foldl stepW x) (n + pre.length)
        (n + (pre ++ g1 :: mid).length + post.length) hh (by omega)
        (by rw [hwl]; simp only [List.length_append, List.length_cons]; omega) hwt
        (hop hh hmem).1 (hop hh hmem).2 hrh
      rw [hwl] at this
      exact this
    exfalso
    simp only [not_exists, not_and] at hA hB1 hB2
    have hm1 : g1 ∈ C.gates := by rw [hgs]; simp
    have hnr : ∀ g' ∈ C.gates, ¬ NotI i g' → ¬ Reads i g' := by
      intro g' hg' hn hr
      rcases hr with h | ⟨h, hm⟩
      · exact hn h
      · exact hA g' hg' h hm
    have runs : ∀ r r' : ℕ, (∀ j < n, j ≠ i → r.testBit j = r'.testBit j) →
        ∀ j, j ≠ i → j ≠ n + pre.length →
        (C.gates.foldl stepW (xr n r)).getD j false = (C.gates.foldl stepW (xr n r')).getD j false := by
      intro r r' hrr j hj1 hj2
      have hl : ∀ r, (pre.foldl stepW (xr n r)).length = n + pre.length := fun r => by
        rw [foldl_len, xr_len]
      have hpre' : ∀ j, j ≠ i → (pre.foldl stepW (xr n r)).getD j false =
          (pre.foldl stepW (xr n r')).getD j false := by
        refine indepD (· = i) pre (xr n r) (xr n r') (by rw [xr_len, xr_len]) ?_ ?_
        · intro j hj
          by_cases hjn : j < n
          · rw [xr_getD hjn, xr_getD hjn]; exact hrr j hjn hj
          · rw [gd_out (by rw [xr_len]; omega), gd_out (by rw [xr_len]; omega)]
        · intro g' hg'
          have hg'C : g' ∈ C.gates := by rw [hgs]; simp [hg']
          refine ⟨(hop g' hg'C).1, fun d hd => ?_⟩
          rw [hd]
          exact hnr g' hg'C (hpre g' hg')
      rw [hgs, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_cons]
      refine indepD (fun d => d = i ∨ d = n + pre.length) rest _ _ (by simp [stepW, hl]) ?_ ?_ j
        (by rintro (h | h) <;> contradiction)
      · intro j' hj'
        simp only [not_or] at hj'
        simp only [stepW]
        by_cases hjl : j' < n + pre.length
        · rw [gd_left (by rw [hl]; exact hjl), gd_left (by rw [hl]; exact hjl)]
          exact hpre' j' hj'.1
        · rw [gd_right (by rw [hl]; omega), gd_right (by rw [hl]; omega), hl, hl]
          have : j' - (n + pre.length) ≠ 0 := by omega
          obtain ⟨m, hm⟩ : ∃ m, j' - (n + pre.length) = m + 1 := ⟨_, (Nat.succ_pred_eq_of_ne_zero this).symm⟩
          rw [hm, List.getD_cons_succ, List.getD_cons_succ]
      · intro g' hg'
        have hg'C : g' ∈ C.gates := by rw [hgs]; simp [hg']
        refine ⟨(hop g' hg'C).1, fun d hd => ?_⟩
        rcases hd with rfl | rfl
        · exact hnr g' hg'C (hB1 g' hg')
        · exact hB2 g' hg'
    by_cases ho1 : C.output = i
    · apply hg2
      rw [← hev r2 h2]
      simp only [PEqualNP.CircuitLowerBounds.Circuit.eval, wires_eq, ho1]
      rw [foldl_pre _ _ _ (by rw [xr_len]; exact hi), xr_getD hi]
    by_cases ho2 : C.output = n + pre.length
    · apply hg3
      rw [← hev r3 h3]
      simp only [PEqualNP.CircuitLowerBounds.Circuit.eval, wires_eq, ho2]
      have hl : (pre.foldl stepW (xr n r3)).length = n + pre.length := by rw [foldl_len, xr_len]
      have hl1 : (stepW (pre.foldl stepW (xr n r3)) g1).length = n + pre.length + 1 := by
        simp only [stepW, List.length_append, List.length_cons, List.length_nil, hl]
      rw [hgs, List.foldl_append, List.foldl_cons, foldl_pre rest _ (n + pre.length) (by omega)]
      simp only [stepW]
      rw [gd_right (show (pre.foldl stepW (xr n r3)).length ≤ n + pre.length by omega), hl,
        Nat.sub_self, List.getD_cons_zero, notI_val hn1,
        foldl_pre pre (xr n r3) i (by rw [xr_len]; exact hi), xr_getD hi]
    apply hg
    rw [← hev r0 h0, ← hev r1 h1]
    simp only [PEqualNP.CircuitLowerBounds.Circuit.eval, wires_eq]
    exact runs r0 r1 hflip C.output ho1 ho2
  · exfalso
    simp only [not_exists, not_and] at hA hB
    have hout : C.output ≠ i := by
      intro ho
      apply hg2
      rw [← hev r2 h2]
      simp only [PEqualNP.CircuitLowerBounds.Circuit.eval, wires_eq, ho]
      rw [foldl_pre _ _ _ (by rw [xr_len]; exact hi), xr_getD hi]
    apply hg
    rw [← hev r0 h0, ← hev r1 h1]
    simp only [PEqualNP.CircuitLowerBounds.Circuit.eval, wires_eq]
    refine indepD (· = i) C.gates (xr n r0) (xr n r1) (by rw [xr_len, xr_len]) ?_ ?_ C.output hout
    · intro j hj
      by_cases hjn : j < n
      · rw [xr_getD hjn, xr_getD hjn]
        exact hflip j hjn hj
      · rw [gd_out (by rw [xr_len]; omega), gd_out (by rw [xr_len]; omega)]
    · intro g' hg'
      refine ⟨(hop g' hg').1, fun d hd => ?_⟩
      rw [hd]
      rintro (h | ⟨h, hm⟩)
      · exact hB g' hg' h
      · exact hA g' hg' h hm

def fn (x : Fin 7 → Bool) : Bool := (22685493823062885049174524584468485431 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [32,33,34,35,40,41,42,43,96,97,98,99,104,105,106,107]

def F : List (List ℕ) := enc2 7 4 (rowFun 7 fn) rows

def c_Kw_0 : List Nat := [
0x125e001e2800000000003c40002a4152351be5816b0de38e3748415f00041c002342bc0016a800000b50000004660000000000000000000000000003c3000b4c000000000000000038c000003c25a40000000000000000000000000000000000000023238ab45e0ad0780efc00000000000000000000000000000000000231460b3c00000000000000000000000000000000000000000000003be00000000000000000000000008bc4b1c459c70d1722d000ef40000059a001de0005980000000000030c5407025c2546e0db2ba57000106384eece0acb774001dc80000036916000380ee00000000000000094126178288c22b68ad152ca000b256422958e8a113ac600000000226000894003b70000000000000000000000000b15db3b5768ecd622c30000000000000000000000000001d9000584000000000000000000000000000000000b04000000000000000000000000000000000000000000000000000000000000000b00002bf000af9d8800000001d800075e000000000006fd1222357a00000000000000000000000015e00000000111000000000003ae000414969be37aaed5d3ad0000000003057288460bac1b28815c21f56ead800000378ead0f000754001d4800000000000000000015aba80000000000000000000000000000001bb0008750e000568000002b300086c00000000000000000000000000074e0000000000000000000208140dd03a74ce9453800000000000000008680021974800000000000e8c002b20000000015a0008602eba2562000002b000085c00000000000000000000000000000000000000000000002160006e46c000742000003a0000abc00000000001cf8113701bd57000180001cf0000000000012c0006dc20b9d55a000002ac00085400000000001ce0102b2101cd84f0161702d85a734e64002ab0005600bb982560000012a00040c270000004a40015705ee5cab000000554001280001b8002aa0006d807396072e5426822728085c9b92000001c89b555285041800426000da2a8000000aa39024e001c7b8e000e34000000000000000000000000000000000000000006cc0038c3640010938b000e2800389000000000000000000000000000000388000000410bf2042f880b8770ce15c204c000844000000000010800000000000000000498001b1360495539af0006b8000000000000000000000000000000000000000006b40000000000107aa6000a95c18000000005320e05ca9052aa3358a8825800000400002a1356a814f9aa2486a4000000000001a1a8038128249a70b2698a98bd0005480001b34a690d19a23426809199f0002f00001a33ce0906a9e000a7400122000204ce8371fe2480c8bb1742905186d0000000019c336a706ba9b702e00000000000000037f000df80019a00000000000000001be800534000000000000000020c00082c00000000000000000000000000000000000000242a6505199530660000b90000000000000000104800000df000000000481bdb7a6f2de1bbb76000000000000000000000000000000000000a5c00000000001040000000007f37532e658511511acdd14b000000001b9b72170dc5b800000081c8f8911fa1601b03f1f8478000fb52a000cab6f328db84836d6d8541b580029e64d0314e6d41200014d40a2dc068a10d823c400a0000a51020fa5263e54920300000000000000000001920000000000000000000000000000003696d0d9db33650000000000000000000000000000003646c6d880014c000000000006c200000360000355af80000000000291000000000000000000000000000000000000000000000000000000000000101000000000000001a8001af35d000a410099132063d4798e6b88000028e51aa304fb5b000d688eb596b0d5dab06b000a2c4f18d31862d451ff16c1a80402d01e0800200c08e0cc01813,
0x1000000000008520000000000000000000000c7e1442784d094000000010900000000000000000000000004230000000000000000000000845084000000010820fc1e83b0720dc1a000c78000002fac74470000000007a000000c720cc180000000041700000000416000000001160000018d8000000020ab1a000000000000000020a0000000005980000095cf8142000000a0800000c6400000000000000d20000018c000000000798f200000000000000000000000004540000082600000000280450001130000018b8f10fe000000b20000018b000000000780b10000f6090002f834458000000158000003de000000002f64fc33800000958000000004f8bd055000000bc8000000003a01f0009540000015e1f84e800000000890004a90458a800628c4c0000000000000000000c48001ee00000129c100007b4f61eb0000000000000103c000000000000f00081c1f41909c2225e129000000002068004a30300008d000000779ea3d2c44771e8000000000000000000000000079c000003cd02e05250812000000150004f42a07c2784ec4608b0000006817762093cbb175000052041e508c0e0678731360ac000002205d0b988a1124e8128000003b4f210f1341ecf181d61e000330ec1d633829824000788000001d41c8f08000000020380061c0000000080c93800000000c340000080a0000000061800185b0a000001848000000000000000000000000001010328ae27278126b0880677c003070000000040200000200a4c000001831de497001ffa4a0000000000000000000000000ff982800000001febfc000001248cd0003a4b90ad608438b89dd00000181b023b8fec003fa2e00d43207a1103a0ed83c08a21d2400048e4e0b79da60239c4cb00000764b70ac2da000b60180883303c83b10c918730237f2434ec0003aefe17f800000001fb8005fc000000007ecfd40000000000000000000000003f4000001f9bf2000000eb3f10000000000000000000000000001228005fafc000000000bf1f780000000000000000001f70e5000000003ed000fb0002fb00000000000000000000000000000000000000000000000000003eb000fa800000000fa57d10c000000002f97d0000003e73aa751f31d34885ac003e53a432df2000000be1f1800000bdc428005ec001f11d15ea000000ab2d4024b49370000012190b000210000ca000000002f45e6bc978af05debb8002ed000000000000000000000000000000000000000000000000000000000000000000000000000005d8000000000000000000000000000000000f84000000000000000000000000000000000000985d6324003e00000000000000000000000000001750000000000000000000000000000000000001900017480000000000000000000000000000000000000000000000000000000000000000000026c0000000000000000000000000000000001e1740c7000f7c000007bc001ee800000f700000018c00173800000000000000000000000000018d730aa7b6000003da5caf65ec3d7000b90002e31c800071800000000000000000000000000000071000484001eb3d5000f51e9bd27a200000241086b89200005c27411fa3e39e8f4e71cd0001891e1350000017000000000000000000000b43d0000000003cf000f38003cd0000016f800000000000000000000000000059de60002cc00000000000001e58000000000000000000000000000000000000001c4851340004cd6f0007940016ebc9000730000005b8f2000000000000000000004c84b8002ca000000000000000000000000000000000000000000000000000000072cb2000000000000000000000000000018470a3b000001e38002c6001e3000000380628002c400000000000000000000001802113147472884a394708dcb09300000c4292db188b696c9c95b07211b2d70001dc2f800,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d31a1443510000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000233b5069e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002878cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d38a58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001430f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a694a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d30a4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034b29000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d400000000000000000000000000000000000000000d2a320000000000000069318c00000000001a4462000000003478c2000003468c117c0045e0000014298a8ba0f83b45c000000ff1fd3f851cfd9463f47e48e0005083de2da8368b169a24598b00000034328ad09a0b403126200033f50515d9f33d502a00fc0758ac0000000000000000000000000000000ae46d3fa7e4fa9f13da7a4f29e19e1876769dd3b33a4eace53a00000000000000000000000006700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007dc69b3766ccd59a3334e67d8c327230a9c53826f4dc9b400332000000004550009b0fa9f43e69acf90000000022a00000000229800001148004518a00000000000000000000000000000f689f13a26c4c89712a249444d4610c19826629a45a11a3e2cc22426865f11e234454ce604c017f1ea99a2206988699532000000000000000000000032e65acb131b2b654ca6214414c51019443f64e985933256489812fa5e4bac8d913216410f88ca5c2fc96c14a5a04c0492c86805850c8c43d22e01a1e43b874000004398710de1b0000010d4028020020012c02802c01c1380000002a1a4330000000000000000000000864000000000000000000086200000000000000000000010c000000000000000000010bc00000000000000000010b800000000000000000010b400000000000000000000021600000000000000000000000000000000000000000000000856000000000000000000085400000000,
0x18e91ce394718e11be3700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d540000000000236800000000000000000000000000000000354000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011b1a9c6b512d480000000000000000000000000000000000046a]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_P_0 : List Nat := [
0x10ea83570624355104541810714ab109c00049dd1e4238c1230b180031a7c45d1aac2681aa42671a9c2661a940f41a8c0681a842641abc0011ab42c39eac005000269030b8c212c245850b1400730b444e30ac44d30a444c309c44b309444a308c449308444830c400400027aa30b86ad0b0c2c02c4802c71343eb2c342612c243275b2835e163800b2c4422116141912c3c2252c2c2242c1c3b66f3c2f45b783f471803f5000801200141d016443591634358162c3571624356161c355001c026164c0062c540150002690593515d45210ca00202c2002c587027858501a85910cf858f0a0564f032964d0210008004858b0ad40030754b130b10b110ed4b0d0ecdc5d096858d0ad85890a000050758b0f08a0b0b089dc620964b1500545930018007075e691009515f08811580acd1480ac10d80ab10cc04a90ca05550c800e1998007999a05e599c04f99a802c1a1803c5a280c654a610954961085426107941a10754181071416106c00068b88e10d44281002c591035058f0a056cb039000800480030909bcd0410b1200b0b110adc58b0ad458709fc585096cb0d0968b090b0cb070b085930018b1500545890a0058d0ad80009a41c5d45250d94324b0e2c28006001025a02a8008110564a027458e002c5910cb059300180009a410c92c4458c162858816185840adc012000c10a0024456592c18c00010c92c3858d00180040ad8012000c10a002433d592c18b00010c92c3058b00180040ad4012000c10a002433c592c18a00010c92c2858900180040a00012000c10a0024280592c28900010c92c20587001800409fc012000c10a002427f592c1fe00010c92c185850018004096c00b162c0d3162433c161c280161427f596c10b0020012000c2421644262163c26116342606f341bc164c0062c1c2c22c242c3000269071750d94324b0d2c28006001025a00b0b0f0ed0b0b0ec9c5c0964b130b20b110b1cb0d0b18b090898b070b14000718915e4564b141648259002c5910cf858f0a0458b0cf45870a0058509fc00800480050fdc58d03e458903e16e009640030754007075cb070b14b090898b0d0b18b110b1cb130b200007189c5c45791591648259002c58d0da05890d996da0fc8004004800904305910a4c58f080c58b0a485870a445850808007075c003075400071716e04579159164825910de8c50458000353421f10da8c504580001f2c21e10d68c5045800008ec17d00388db00848d70081998007835001183570c748dd03608d90adc8d50ad88d30ad5a2f08788df0cdce5e02d4e61073ce5b0738e570734e550731f1a0bb835305f0e5d0bc4e590bbdfb00bb4e6309648e10094e6509688e300a26900014e67096c8e505f67aa04588e71065416106c35510454ad101e9df0f94e691068000a31411600388dd01308d905148d507e08d3046d9990150356011835102348db087c8d708788e505f48e300a08e1009435305f08df0cdce5e02d4e67096ce590bbce6309666900014e61073ce550730e570734e5d0bc5fb00bb4e65096a7aa0458e5b0739f1a0bb88e71065416106c35510454ad101ce69106a9df0f94000a315a2f087800e237c04e236405a235404d234c06d2374146667803c6674055666c066236c21f235c21e0d5804668b83ab0d44073397c23e239417d238c02823840259a400059ea81160d4c17c7ec02ed239c419507431e506841d506041c0d54411505841b52b440700028c57c682ee0bb4000a315fb00bb442868b83ab0d440737c6c2ed505841b00028c57ec02ed02d4e5d08f4e5908f0e67096ce650968e63096669000167aa0458e550bb4e570bb8e5b0bc0e5f0bc8e610bcce691068000a315fb07c6c2ed00388df07ec8dd05188d905148d507e08d3046c35601183530c708db087c8d708788e505f48e300a08e1009669000167aa0458e550bb4e570bb8e5b0bc0e5f0bc8e610bcc8e7106435510454ad101c000a315fb068bc35010a000e236c021235c02066601780d480460d5c31d237c3ab23740d823642b723542b6234c2b5239417d238c02823840259a400059ea8116239c419505841b0d5441152b440700028c57c69a2e0d403ab10ca122101c00052b440710c6122101c00052ac42710c2122101c00052a442610be122101c000529842510ba122101c000527442410b6122101c000526c42310b2122101c000526042210ae122101c000525842110aa122101c00050a842010a6122101c00050a441f10a2122101c000509841e0c7a122101c000507431e108e122101c000506841d108a122101c000506041c1082122101c000505841b10ee9df0f9400039a441a10ea9df0f94000239c41910e69df0f940000d5441110ce9df0f940008488407109611c10650ce0f9611f109800600251e8018e121109e6900014120009d302101e1230c7a7aa045823a10d141c10468c410f035410e210f106a111106e11310721151076117107a11b107e11910921251084000a77c3e5,
0x10001e074c092fd35207c61f107c01ef87bc1ee87b808f0357000c6a903f06ab02d86a501ac6a101fc69f027d76b0769764008811c00086ad03d412100006af000411f021c0009ea9ced47a11e330bc6a61a881220d580460d4c1ef0d4401e68703a466643940d54411526c423505841b00008df0d58355011835303c035100799aa0e759990e4c3551045429107d416106c00023643560cf80460d4c0d00d4401e667839966643920d54411507431e505841b00008d50d5833d01183530340351007999e0e619990e44355104541d0c79416106c000234c3560cf03de39881fc43682ad238000e237c04e236c05b235c059235404d234c11b2364145237414666a8112667803c667405539543db396c3dc397c3dd7cb42e739981f723942f0239c41950a441f507431e506841da314116000130e23883570cdc01f1efc3851ee404b1eec04a1ef42a11f042a21f142a31f2c21e000190362447c81f187c20c740707a1407c352806908e0032352418534ec26c34f426d34fc26e350426f350c2703514184351c271353421f08ec17da3141160001380499c7c708f02360c2c2c649d84064794098048800204740225fe41995d980475d9409f04840009eac02800011e3238c69f04782c6000811d0088123061d765027c69e000c6a90c10c21056c12100006af00040009ea9cec478d0c81ab06aa1a986a41a886a004783040008123092c11d00897e4047d76502d8000498d1e31aac1200478306001cc2f0248c2d0175ce6039411c00081230510c290464c2707c0c250cbc1210000c310010c21056cc230570c2b04b40009ea9cec478d0c81aa411e0c10002048c06404740225fa41985d940a00001266478c6a7048011e0bcc002048c1dc04740225dd00b75d9406b00011f3478c6a5048011e0bc8002048c06404740225fa41975d9408e0001266478c6a3048011e0bc405639980b50d5c112399411a398c27e398427d397c27c397427b396c27a3964279395c278395427766ac39e50a441f39a441aa77c3e5000130e23942f000480030be40050f8965d080564e0278000436d0cc161c0080018289002c5870a2458507f8000592c592164058e163058a16201fe000c6ab0a586a508206a7082c6a308297780c117e60c197f40c2c6a905106a1062069f061cc21056cc230570c2b04b400073b127249911f61ab86ac048c296000c6ab0a586a508206a7082c6a308297780c117e60c197f40c2c6a905106a1062069f061c12200092730599265072d1f7072811d00ede9107b1e830941e15093d1e8010590e0845900083d892083811f0bb8d4a01d07c2007c7c90bbcd3b0f207b9012cd3d0f147bb01287c501247c106987bf01607bd0695e84044190205dde1204e9890022d884026812100006af0004c21056cc230570c2b04b47cb08780009ea9e0773b138c4e0537e4c4130f4c0d3004bf92fc3990d4823887c61ab023c08dc2ee01a4d4b07d8d450cd4d3f08d8d4108dcd4308e0d470724d4d087e8c50458000781cd4834f0d3a1f2423c0bbc0031a8408f1a7c0471aa400c5da416e5d9c0ab5d940851aac0901a9c0571a940351a8c03e479c0304794076478c0a85da80797814089780c09978040cd47a004162081a2620020c61f801835280741f0801f1abc0011f2c21e00027aa781dcec4c012fe4bf0e6423887c81f187c41f007be1ef07ba1ee06ac08dc11f0bb8074352c0e01f240a500027aa784d89147d0e6423882ed000c6a1081c6a9053869f011c6ab02406a7015c6a500d46a300f97790ff176702ad76a01e411e000811d00ed1e505591f706e11e80560123062412100006af000599b019999e00f19ad045142a108141d0c7941810700009ea9cec238c6ac0d5c2c802a4e6407f51e805608e20039f210b948e50e6c8d5013599d01548d901688df013999e00f08e7106541d0c7941a10740004c08e6723808dc23688d623483570b1c01f1f043441ef43431f1445a1f0c2821efc4591eec4581ee445708f003234f410735043c9351c3c708dc07a35143c408e4410350c3ce34fc3cd34ec3cc78002347a101337a0c2db780c12e1f240d27a503cf35204551f1c2c74e442ec4bf80e139980b52384039397c2e439542e3398c3d5399424139843d439743d3396c3d239643d1395c3d07ebc31b68741ef7c8417b7c7025547940985d980470488263432c084593006a452c3ee5b3035f45703f65b7c19145302445b3c14b4320169592c1fe00201182c1802c2c540152c4c4632c3c4612c2c45f2c344602c242c52c44462161000b164c006164414a162c1481634149163c0f71624147161c0b41a780031abc0011ab42c31aac2681aa42671a8c0681a940f41a842641a9c2669eac0051f2c21e08ec17da31411639a441a52ac427526c423507431e506041c00026906668c2e30843530b1403208dc1e208e4314620419d08f4075644838f08ec17d00013904bfd15d43287c700242c7011835105e4353106199b00b9a2c,
0x10ce8e5509cce570ce0e5d09d4e630618e650cec357089df2105ed1e3008976501ac11c000812300d176b00d51e9003d99f034012100027ab095c6af0a5577402dc11f02b177602851f500419ab03c28c50458d4d087d429107d41d0c7a9df0f94e691068000238c6a50d4c23c08dc1d5002c58d06405890639650074d0cf04c058b0d9de0703385910350587027858f047058501a96db0fcd88401216cb039164f032964d021000807e07c208a0593001914805910cc030d0ca04b90c803787c706151580756691019d3030189f2105ec7c50821e0201e92fe0385f1c095599b00b91e505ad7670815e040221300038df1e07b999d00591e70399769064de8003b537c031df9a0c5da19017126309257e50de07b901b07bb02887bd028c7c9067187e008cd4b00a51e3008976501ac11c000812300d176b00d51e9003d99f034011f02b177602851f500419ab03c1e0001492fc0109f1a08f0e6602d4e5f09d8e5909d0e5b0ce4e610ce8e5509cce570ce0e5d09d4e630618e650cec357089c12100027ab095c6af0a5577402de8c5045a9df0f94e691069429107d41d0c79496108541a1075418107000035248e31a9435308f023707540020474022047c0ac048c034478800d47d401047a400f666017866ac0f0667c0d00d480460d440735d9406b5dac0355dd80a10d5c227505841b50a441f507431e0d544110001f1a238c6a5048023c007c7c102e87bf02e47cb087800061fc7c81f187c41f087bc1ee87b808a0002047c1db047404447cc1b647a0158048c18966a40b1667803c5dac0355dd00b7509841e507431e00008e31a9435704802270b1c8dd05188e107f08db07e88d707e48d3046c3560118353082035101cdf2b0315f1b0108e6607dc8e50bc130f022d30d05d130302692fd008d8910a8d88f0a7d885012587f0244e5509cce5909d0e5d09d4e5f09d8e6306183551045416106e8c5045a9df0f94000238c7c51a9423704802080bc811f02b11f201011e200351f500419a80c5599805e19ab03c177602854261079416106d429107c0007ca9f1a238c6a50d4c120082000b163c20316441ff162c360161c36516143645b842fe59382f65b303ed5b683f0000801216342b6162428000141d62c3c2282c2c227718825945601d5457c1347a5c09c64500821f0801f45282db43300c31f140911f040ba1efc0b97a0840b781008861f80234df82e94c000e34bf00427e703187c781ee7c68178686c3a36674016666400d4994400479c0e6478c0220470002047c0ac048c0341ef44661eec34f1ee434e5f9c2085dd80a15dac0355da41935d9406b1f240d2001c026164c0062c5401504840009eac0059a4406747a400f667c0d047d401066ac0f04e4c0837ec417c1f2c21e5260422506841d505841b52b440750a441f507431ea31411600010c9399cd4a35248e31f186a50d4c23700201f8001cc2f0714c290f05d760c21272086da280c69fab0bad38d07ade910594c310010c2103d0c2305f8c2505fcc270600c2b0b35cf90c0cc2d0f09d7910117f60df12750e9da2b105411c000811f02b11f500419ab03c1776028412100027ab0016691019c12300d11e9003d99f034176b00d54a6109541d0c79429107d4a910980004560e6735248e31a9435308dc1d507540020049c5d09680050758b0f08a0b0b089dc62096400700985930018b1500540009a4115e456514943650c900201cf007c7c511cc7c311c87c111c47bf11c07bd11bc7bb11b87b911b47cb08780009ea8d4a1f207c61ab41ce01a4d490614d4506107c6007c7c304007c906707c502447c102e87bf02e47bd028c7bb02887b901b1903026d87e008c23600c8d3b0578d3d041cd3f0370d410718d430374d47057cd4b00a4d4d087e8c504587cb087823b05f40007a15e014e012fd478823c08e01cd08fce6407f51e306d48e200388dd01308e107f08db07e88d707e48df07ec8d507e08d3046c8d905159990150e550730e570734e5908f0e5b0738e5d08f4e61073c8e71065416106c0007c6ce62239035707301b5238800e237404c236c1fa235c1f9237c1fb23541f8234c11b236414566640540d5835e39841cf397423d396c1ce396423c395c1cd39541cc7e780977c6824039981f723943594e0007c4bf00eb78000a87a10070239c419505841ba3141160001267478ce62352c8e008e435f00388e3013c8dd02988db00848d70081a1d0505998007835001188df0d548d90cf88d50cf48d30cf035309588e7106549b108d416106c35510440007e7d26723908e00d5835e0158e6602d43570150e650468e6109f4e5f09f0e5d09ece5b09e8e5909e4e5709e0e5509dd9980aa69df0f94e691069416106c0004bf4e62239435901a4d4b07d8d470cd8d430cd0d410cccd3f0cc8d3b04bcd3d0580d450420d4d087e8c504580007818d481f2423c0d6001f1f242ef1f0c04834f410734ec15e62140ce780005208d803208e40451f2c21e08ec17d,
0x100081230a5811d00edced029d0cf07446ad07ec12100006af00040009eaa69049c926449891f647d51f247a51e647890c830bc58b002027400b0b1306f8b0f0888b1104b1bd20749bcd04d8004004800307440070098b150055651063cb070970b090974b0b0978b0d097c0009a410cf432058b00201d100480050f9c003074565a034d651063c58a002c591098858d0980589098458f047058501a964d0b085870a245930018007002115c0ea50da0ab50ce0e68009117269100951490e850d90e710cd0e5d0cb0e590c90e55999015199b019999d015599e00f19a902c59aa0449a190345a2c03cd4ab109d4961085429107d426107941d0c7941a10754181071416106c000238435709cc02c2c4c32d2c4432c2c3c32b2c342622c2c32a2c243292c1c3282c5401500026901644008098802c2c4c1be2c4412c6f481d26f341360010012000c1d12c3c3262c342602c2c3252c243242c1c3235944190001c0082c540150002690433d0c81634008098002c2c4c1be2c3c2222c342bc2c4412c6f481d26f341360010012000c1d12c2c3222c243212c1c320594418e001c0082c540150002690433d0c81624008098400b16441ff163428d162c28c162428b000164f164858e161858407fc00204741de047c0ab5fa40b85d980470001267479069f048812009680020474170047c16e5ddc0d55da008f00011f547986a10488120090c002047c24a04740445f9011f5dac090000126247a46ab048812009080031a9c3411a8c33f1a841881a7c1871aa41441aac3421a943400000c2c30a8c283098c243088c201ab86ac048c1fc010c12203d576508100009ea91e24320c2f1ab41fb007c7c10a887bd0a847cb087800062447c81f187c41f087be1ee87b807e823d781835835240d234f427234ec1f508f430e1f201fc4bf4023237404c6664054235c059236405a236c05b237c04e667803c1f0c018a314116507431e505841b000187e1f1835708dc1f90908d490348d3d09c87c807f08d905148dd05188db07e88d707e48df07ec356011835305ece610f64e5d0f60e5b0f5ce590f59e0601c9f20018a8c50458355104541d0c78e6602d40004c0ce5e1f187c20d4023c08dc14507d4d3a0bbe8c50458000781cd4834f07c908f02420ba938105ddf9e0f7d9030c7514c0e94e6207f1890022c8e0090930e0cdc8e3090da1c02c8e6602d549b108c00023788dc23688d823587c81f187c20d5c23707f031d6408177624008b4e002ea4c382e77e780c87cb00c649981b947d01b739901fd66a811268700b239980b5526c42350a441f00008e31f207c61f0835708dc24305dd9030c75380040d890022c8e4003930e0cdda1c02c88d301b599b01988d5013599d01548e7106541a1075418107149b108c00023888e023788dc23688d823587c81f187c20d5c23709082ef35240d2a3141160001e0734f0d3a1f2423c08f400b161c28e163c09d59441d4592c0aa433801b43200fe161435a162428b162c28c163428d16441ff164c35b000188561fd64f1f1c00907dc0b5399411a398c27e398427d397c27c397427b396c27a3964279395c278395427723901f739a441aa77c3e5a3141160000e6602d400e23740bf238412a236c021235c02066ac07e667013e666001e0d40046237c355236433e235433d234c33c0d5c1cc2394359239c41950a441f506841d505841b0d544110001f2d7c6d2fd4330e62238835208f007b08e00324c3c07708dc1d57cb431608ec17d50a441f0001891399c8e31a9435308f022300b0b130410b0f06f4b11088dbcc05a1bd3090c0040ad4b0d097cb0b0978b090974b07097164b062c58a082058508f00070098b1500540009a410ce4324008082025b001416a2c1c118594018d001c026000269043390c9161400808f002c2c4c32d2c3c32b2c342622c2c32a2c243292c1c328164000b163c2422c442b7164c0062c54015161c208162423c163423d000269043390c9162858400202080909bcd04100020048b1200b000505a8b0f1100b0d0984b0b10fcb090c9cb0710f965008000070098b1500540009a410ce4324b10163c008090802c2c4c1042c442236f301686f4c24300102b62c3c3262c342602c2c3252c243242c1c323592c18c001c0262c54015000269043390c9163400808f402c2c4c1042c3c1bd2c341bc2c442236f301686f4c24300102802c2c3222c243212c1c320592c18a001c0262c54015000269043390c9162400808f027f001416a2c2431f594028e001c026000269043390c9161c008082000b161c201164428f1634363162c3621624361161414b163c09d59703ea59401d35b38244592c0aa000114c43690ce432459200241f80d5c7c70611e060420d4401a4d490754d4b00a4d47057cd430374d410718d3f0370d3d041cd3b05787c102e87bf02e47bd028c7bb02887b901b1e00014987e008c7c508212fc0109f1a08f13030188e6602d4e5f09d8e5909d0e5b0ce4e61,
0x1015c6a300f86a9003176a01e5765021411e000811d00ec00073b11e947886ae1ab06aa1a906a01a78122048027b000c6a7015c6a300f86a9003176a0111765091411c000811f00e8000739d1e947886ae1ab06aa1a906a01a78122048024503d4c2e0b0c123116c0009ea86ad002425c06f80009ea927749c9267499126247d91f547c91e947991e4478800806f825c43201fb30b82c39a441171ab01be00027aa49dd272499d26449891f647d51f247a51e647911e200201be097c12206f8c2b061c12100006af00040009ea927749c9267499126247d91f547c91e947991e447886ac00201be09986a301a0c20001cc2309e0c2709e8c2509e4c29099cc2d09dcc2f06f86a508c869f09686a1090c6ab0908c310010c2b061c12100006af00040009ea927749c9267499126247d91f547c91e947991e447886ac048800806f82781a8c44300027aa308c6ac1aa86a41a8069e09e0002047c301047403b73d82cb73b40db00011f247a4c27048812009e82751a8c26500027aa30946ac1aa86a41a8069e048827901e411e000976b00f811d00ec6a20979ced025012100000009ea91e930a46ac1aa86a41a8069e0488267061dce806fdce6014000049891f547a51e647911e230ac6ae1ab0120061c0031aa42671a9c2661abc00100027aa30846ac1aa86a41a886a01a78266000c6a9111c6a711106af00040009ea8c231ab06aa1a906a21a8069e09e0002047c1dd047403b75982ce73b406f000126247a4c2d048812009dc0031aa41f01a9c4461abc00100027aa309c6ac1aa86a41a886a01a78276000c6a90cbc6a711146af00040009ea8c251ab06aa1a906a21a8069e09d40031aa41191a9c32e1abc00100027aa30a46ac1aa86a41a886a01a78122097825e432425c162c1be9a4414204840001abc00100027aa49dd272499d26449891f647d51f247a51e647911e230bc6ac048800806f801f1f0438d1ef438c1f2c21e00019131f207c61f107c21ef87ba1ee0274000c6ab02d86a702806a501ac6a302386a101fc69f027c6a90511764010c0004788c2a1ab86ac048c25f000c6a7015c6a300f976a01e411e000811d00edced029d0cf08c06a508c86a9097469f09686a1090c6ab09080009a41277499d26247d51f247a51e647911e24320c2f1ab86ac16281220480008097816d047800273a00d9047404443282305dac03e1a880031a9c25e163426016242611aac2421a84243000269049dd26247d51e947991e4433d0c830bc6ae1ab06a81a9069e1628122048000808c016d047800273a00d90474044432825e5dac057000269049dd26247d51e947991e430bc6a7163058a162012204800080978002047c1db04740445dd00b75dac03500011f247a46a5048812008c800b163c11c161406a59342c2161c289436809545702324524230433410573e00e875e830d759c1dd73ac137047800204740445fe437d5ddc1505dac03e001c026164c0061644262000269049dd26247d51e947990ca30bc6a3163058a1620122048000808c000b163c11c161406a59342c2161c289436809545702324524230433410573e00e875e830d759c1dd73ac137047800204740445fe437e5ddc1955dac057001c026164c0061644262000269049dd26247d51e947990ca30bc6a7163058a16201220480008097800b163c11c161406a161c28959342c216342601624261452423043341054570232432c0d9436809543380a7759c3ff73ac1d975e840573a416c73e010d73b003b0470002047c0855f9037a5da01945d9814e5d9000c001c026164c0061644262000269049dd26247d51e947991e447890c830bc6a91628122048000809740031a9c0571a940351a8c03e1aa400c5da80445d942451a7c25a04700021a842431aac242048c1fc30ac1bf73a4187047c03a30b405d30a40c1309c15a309422a308c22930842c91ab41d27398093433820804840001abc00100027aa9a4126749891f547a51e647911e24324c2f002025c007c7c10e187bd0e107cb0878000640c7c81f187c41f087be1ee87b8088816f04880f55da820600027aa47a50cf30bc6ad074816f04880f55da82061ab018773a00d943283e16f382212c4002c2c4c1be2c3c2226f481d200102b57398093433820843202742c3425f2c2c25e2c2425d2c1c25c594418f04840001abc001001c0262c5401500027aa9a41272499126247d91f547c91e947991e44788c2f162c00806f80031aa41961a9c3411a8c33f1a841881a7c1875ddc2481aac3421a94340048827530842c9308c229309422a309c15a30a40c130b405d0001ce9739d26247d51e947991e447886ae1ab0120061c0031a7c0471a9c0571a940351a8c03e1aa400c5d9c16c5da80445d9424504700021a842431aac242047c03a0001ce9739d26247d51e947991e447886ae1ab01220480275000c6a7015c6a300f869f0dec6a502dc6a9003176a01e57e71005775076d76502146a1090c6ab090811e,
0x1235c059237c04e235404d6674055234c06d666c066236405a667803c237404c6664054238c112353421f505841b507431e506041c506841d239c41908ec17d39980b552984255260422525842150a8420509841ea31411652ac427526c423a77c3e50000d481f18357062430e08f01584bf41cc000187e1f18357056035835240d21f2001f1f041a61ef41a562101e4781c18b1f141241efc12334ec3c31ee412163fc1e8623c30f780c1e3620410e34f42351eec1227814173620c17208e00324c0418c4c082c74bfc1284c3412b66a40b14df415968640d1239000e236c05b2384273235c059237c04e235404d6674055234c06d666c066236405a667803c237404c6664054238c1121f0c01808dc1f9a3141161f2c21e08ec17d505841b507431e506041c506841d239c4195258421509841e39980b5000187e1f1835708f015809986a301a0c20001cc2f09f1ce70914c2309e0c2509e4c29099cc2b061dcec0b206ad097000806f8c2709e8c2d09dc6a508c869f09686a1090c6ab0908c3100106af000412100012760875273087126606e52650861263085d1f706e11f406dd1f306d91e805611e7055d1e505591e306d412306267ab00a1999015199b019999d015599e00f19a902c59aa04499ad0451a190345a1b0501a1c02c9a290455a2c03cd4ab109d4a6109549b108d4981089496108542a1081429107d426107941d0c7941a10754181071416106c000238c35704480e2479c15739901fd238800e23942aa7c782e2237404c6664054234c06d666c066235404d6674055235c059236405a236c05b237c04e667803c2384273239c41939980b5507431e506841d506041c505841b00013010d5c18c01d0e650f68d4b01048e305611e9062c009062a7ab001459300190ce08e50c908d2691019cd48089c7c908f599e00f1e0103ad2fd0731f2001893020114e6602d541d0c78000781cd3c34e87c61f0835708f0239062c18c49981b9498c21747d01b747cc1b6479c1574794156238818b666c066667405566a40b166a811268640d168700b2478c20078040eb4bf41cc526c423525842150a441f509841e506841d506041c00027aa47a47c81f187c20d5c239002018b01d0d4b02a0e650b848e306d59990151f1b01092fd0730e6602d5416106c0009ea9e00478c7c80d5c20006f92760875265086127308711f706e08e2062d9ad0451a1b0501a290455a2c03cd4ab109d4a61095498108942a10800009ea926749891f547c91e947991e447887c81f187c20d5c239002018c0468e6401d08e40038d4b09d08dd013199901508d301b599b01988d5013599d01548d701648d901688db016c8df013999e00f08e109ce9df0f948e7106541d0c7941a10754181071416106c0009ea91e947888e21f207c61f0835708e418b080058e07f85910a2858d063058b062c5890629651075164a05a4000433d0c81648009062818639881cc238800e7c6824023942a9237404c6664054234c06d666c066235404d6674055235c059236405a236c05b237c04e667803c2384273a77c3e5239c41939980b5507431e506841d506041c505841b00012fd0d5c1cc09986a301a0c20001cc2f09f1ce70914c2309e0c2509e4c29099cc2b061dcec0b206ad097000806f8c2709e8c2d09dc69f09686a1090c6ab09092760875273087126606e52650861263085d1f706e11f406dd1f306d91e7055d1e5055812306246a5089c8e209d0c3100106af000412100011e302a11e801067ab0044d4a01a4d450b5599b019999d01559a902c59aa04499ad0451a190345a1b0501a1c02c9a290455a2c03ccd3f08d8d4108dcd4308e0d470724d4d087d4ab109d4a6109549b108d4981089496108542a1081429107d426107941a10754181070000781de003520d3c34e87c81f187c20d5c239089c2661a8c068308000730bc27c73b027b739c245308c278309427930a4267309c27a30b42771a942321a7c25a1a842431aac242048c25f30ac1871ab425c00201be49d81677a50253644c27449981097a1040d640c22247d00e0784813c62441fa479c03049cc16649941cb498c1311f1412447dc1ca1eec38247cc0df1efc12347940761ee412178141737a4440f7a0c40c7a041e963fc1e8785440a624c4097844176623c30f780c1e3620410e4c042aa4e401bb4e341ba4e001034dfc2194df41594c442154c3412b4bfc128239000e4c3833766a40b166b411468640d1686c14068700b268a411568b00f3237404c6664054234c06d666c066235404d6674055235c059236405a236c05b237c04e667803c238427304840001abc00130c40049eac011239c419507431e506841d506041c505841b52ac4275298425526c4235260422525842150a8420509841e00011e94788d4b23887c81f187c20d5c23909d020016381fe164428a163418c162c18b162418a59441d45928169164c00643380a743240939a441420001ced7398c2f002427c000c6a7,
0x11ef419f1efc1a01f041a11f141a3620810f34fc2363504237350c238351c1c9237400a667c0af7c800624c0804508e003208dc0884c000e37c7817a353421f239c41952b440750a441f39980b51f2c21e506841d08ec17d507431e505841b5258421509841ea77c3e50001e077810d3a1f1835108f0188062c6a0000c12306dc6a90a206a70a1c6a50d3c6a30a186ad073869f06d4d4b00c06af00046ab06e412102b51e9003d26201711f6035d1f201011e600591e200367ab00a12670d788e200388e10a05a2f0235fb0020d39201f591406cc8d30cf08d50cf48d90cf88df0d548e50158357045199c04f99a802c19ac044da1803c48d700808db008599800788dd0029f9e025d38000c59020729882043d300038df1e05e88e710654ad101ce6602d541a1075416106d496108542a1081426107a9df0f94000781199e1f207c61eec35108e41cb007c7c304007bb0e0c7b906787bd067c7bf06807c106847c5068c7cb087800064098831f207c6072824c04783065fa02980001266498d1e31aac12006e40031aa42881a9c2871a8c2861ee801f1f0c0a4624407b4c3c0777cb407e66a801047d01451a8418b0484000048c1b71abc00147c804066a00b047d80d766b01131ab41ce1a7c1b5478800d666001e1f2c21e39980b550a441f505841b50a8420509841e00027aa49991e83528c2e238c7c81f187c41f007be1ef07b81aa86a40d4423906e00031a842071aa43721aac0901a9c0571a940351a8c03e5de43fd5dd41dc5da803400011f747cd1e81ab86ac1a7812306dc2661a8418830801fc04880021aac3061a942f21a8c2f1047430030ac1c0308c3b8047c08730b406f30a4094309c0db30940da73ac1c173b00c204840001abc00100027aa499926347cd1e8479d1e3433d0cc30bc6ac1a7818805146a1062c12100000009ea926647d11e8478cc2e1ab06aa1a9069e048814509986a301a0c2005140009ea926647d11e8478cc2e1ab06aa1a906a01a7812205140ac04782f25dd80a100011f447cd1e31a9412006d80e704782c65da811d00011e8478c8e31a7c1b5000811f039c11d008976a03ed76501fc00047a11e31a84122048018b0bc411f05c46a209d9cf808b4c26001cc290624c2b04b5ced0514c2309e0c2509e4c310010c2d056012100000009ea926647d11e8478cc2e30806ac1aa86a41a8069e048814501e011e0bc576502386a20979ce7030412100000009ea9266478cc291ab06aa1a906a01a781220624002047c1df04740e575a82d0739c05d0001266478cc2d048812005600031aa40b31a9c2f31a8c2f130a8007047c08730b406f30a4094309c0db04840001abc00130c40043094279308c27800027aa73b526647a11e330b8c201ab06aa1a906a01a78122051402c2c442212c1c3ad2c342bc2c4c2bf2c3c2be2c2c2bd2c243b06f3c2f46f483e46f783e8000801200141d0593011c161c28900010db433d0cc4328b141648590163058a16200080018140002c58f047058501a80005930592164058c1628588161811c06f91e700c1276059d27305992660425265072d26304c51f3037d1e501d91f707291e80104d4a01d11f40bb51e30800009062a7ab001459300190ce08e50c908d2691019cd4806247c908f5e9107b1e830941e810c41e15093de110939e050225e030264d3d09a8d3b07c590e0845900083d8fe0a99892083988e0a7988206898800831e010335e940c4de840441e1204e9890022de0601c87c2051423600c823d0a1023903a987e056139006ed38d06e9380040d37f086537d0565311085530d04ad2ff04a0e6504688e4003930e0cdc8e304493020b1d3010630e5f08f9f1b01092fd07308e109cc8df01388db016c8d901688d701648d501348d301b435100788dd0131a2c03cda290455a1c02c9a1b0501a1903459ad04519a902c599e00f199d015599b019999901528c5045823b05f69df0f948e71064e6602d5416106d4ab109d4a6109549b108d4981089496108542a1081426107941d0c7941a107541810700001f1835704502661a8c068308000730bc27c739c245308c2781a942321a7c25a1a842431aac242048c25f30b406f30a4094309c0db30940da30ac18773b02ee1ab425c00201be30c40041abc001048400047d00e0479c03049d816749cc166499810949941cb498c13147cc0df479407647dc1ca478c0a847a00419eac0113528069399411a784813a4c383377a101104e0010368700b27a503134e401bb68b00f378040cd34ec1f134f426a34fc1f235041f3350c1f4351426b351c1c97818072780c0994bfc128620020c78140894c0418c62081a2784424e4c3412b66a40b1623829e785424f4c4421566b4114624820e7a043104df415968640d163f82a67a0c2504dfc219686c140640020f7a441ec4e341ba68a411564382111f081454c082c7397c23e7c6c0420d4401e08d803208e40ea61f81584bf41cc08f4284239000e236c05b2384273,
0x10530c2e0b0c0009ea91e343246ad0830002047c071048c09804740225fe837f5d980475d9409f000127847951e31a7c12007f4002047c071048c08604740225fe83805da008f5d9407f0001278479d1e31a8412007e400730ac15d30bc1c430b405d30a40c1309c15a75f40e975a8138739807830942790478002048c1e1047402230840685fec29a5fa41975d9408e1a881cb308c278048400030c400400027aa49e1267478d14c1ab06aa1a906a01a781cb001cc2b0574c2f0710c2d0175d7d03a5d6a04e1ce601e0c29097811e0008123078411d00897fb0a6d7e9066176502806a6000c6a90724c210998c2709d8c2509d412100006af0004c310010c2309e00009ea9278499d1e345306ac1aa86a41a886a01a781cb001cc2f0710c2d0175d6a1009ce6039411c0008c2b02cc11f01c4123005cc2904657fa066976400301210000c3100100009ea9278499d1e34530c263090c2230806a907242281ef40a31eec0a2000187f1f207c61f107c21ee01b808a07bd028c7bb02887b901b187e008c23600c8239068c7c50cc47c309acd4401a52fc0109f1a01cc7c90678d3b0b58d3f071cd410b5cd430720d470b65e04062023b05f68c50458d4d087d416106ce6602d40003528d4834f07c60d4423c068c0031aa43511a9c3501ee01a31efc1b81a8c1a01a8418b30b8145048c1b71a941b61a7c1b51ab41ce1abc0011aac1b904840ad47d401047a400f498805c47d80d747c8040478800d9eac028499c35e238800e2384281237400a68bc08d66ac07e667c0af7ec00837e780977cb00777c800624e480ae4e0007c4c380534c08045234c33c235433d236433e237c35523940560d5c11466a00b066b011368600f1235c020236c021666001e781810878483c67a102dd7a582df239c41952b440750a441f507431e39980b5505841b525842150a8420509841ea77c3e50000d4a35147c81f187c20d44239068c0031a9c4681aa43521abc00100027aa35287c81efc6ac1aa86a41a886a01a781b8007c7c111a47bd119c6a6000c6a906847c50cc46af00047bb067c6ad07387cb087a8c504580009ea8d4a3514c2f1f207c61f087be1ee06aa1a906a21a8069e068c01f1f0446b1ef446a1f2c21e00027aa35287c81f187c41f087be1ee87b81aa41a10309ced021d0ce07f411e0bc412102b400049991f447a11e330bc6a306800031aa42881a9c2871a8c2861abc00100027aa35287c81eec6ac1aa86a41a8069e067c069352c1f635240d2351433534f4272353421fa3141160000d463508d4034f8d3a1f2423c067835835240d21f2019e781c18834ec1c9620810f08e003208dc0884c000e37c7817aa31411608ec17d506841d39980b50001e041f1835108f01880705cea0c010cd0b6811c0008d4801a411f039cd470d4d76a03f06a8000c6a307f46a707f10cf07e46a1062cc2e06e012306dc6ad07386a506d869f06d4d4b00c06af00046ab06e412102b51f500411e9003d26201711f6035d1f201011e600591e200367ab00a12670d788e200388e10a05a2f02359ab01f999f02bdfb0020df2c01ddf20018939201f530e01ed30200dcd4307d0d4107ccd3f07c99140209890029188401207c2007c7bb072c8dd0299a1d0505f9e025d38000c590207288d30cf08d50cf48d90cf88df0d548e50158357045199c04f99a802c19ac044da1803c48d700808db00859980078d3d08d4d450b607b906787bd067c7bf06807c106847c5068cd3b0725882043d300038df1e05e8d4d087c8e710654ad101d429107d41d0c78e6602d68c504587cb087949b108d41a1075416106d496108542a1081426107a9df0f940007819e041f207c60d4423906781f800202084534231436c22e432009275ac1df73e4171739807804782f15d9408e04840ad164c0069a44142000126647d11e34338c2f1a8c1fd07e0008082114d08c50db08b90c80249d6b077dcf905c5ce601e011e0bcd765028012102b4593001a691050800049991f4478d0ce30bc6a707f00031a9c2f31a8c2f11aa4353047c087351806973b00c2352413034fc1f235041f3350c1f404840ad1abc001353421fa31411600027aa781926647a11e3433cd4a3510d3c34e8c2f1f207c31ab06aa1a906a01a781f90189f2102bd30200dd99e072d8840548e6602d541d0c7800078107c81f187bb0d44239072c01f1f241f51f0c1f11eec44f1ee419e1ef419f1efc1a01f041a11f141a31f2c21ea314116000188334ec7c6072418843342da433823930b81b835200691ab41ce1a941b61a7c1b5352c0301aac1b904840ad47d401047a400f498805c47c80404798016478800d9eac028499c35e238800e238428168bc08d66ac07e7ec00837cb00774e4807d4c3807b645008262400a41f0801f1eec1cb7e780974e0003164081ca1f2423d234c33c235433d236433e237c35523940560d5c114667013e66a00b068600f1235c020236c021666001e34f423535142d81ee419e,
0x101dd30e014de120180c2509e4c2906251f40514c2d056012306dc6af0004c31001115e0301a2e0a051f20311e10033d30c0315f2a03bd88f06a11f6058de14079531004d5f2e04fd8930a90c2309e06ad08310c800e199800786ab083812100027ab00452620259e8003b937c031df9a03c98ff06b5429107ce6602d54961085416106d42a1081426107800049e126647a11e3352c8e11ef46a41a8069e0d44239087400730bc106309c2d430842d330ac3c075f40e975ac1df0001278499915f30c0c2c30a0c24308811f077c140162c1d11634260162426116442622c54015164c006001c2f5433811e43680fd43340fa432414c002425c9a44117432c14f1ab01b75d9c0985dd80cc5da40865d940175da803404881451aac20e498809647d816347c80c47a000ee78501e578400cf63fc1ad624c2a4623c1a81ef001f1f042191a7c1fd479005e78080ec620421847d40601efc1ab47a405f1eec152784c053624407b781c04562140374c3c0774c0c0627cb407e7c840af66a80bf667800a4bf80e17c7013d4c300c57ca80ef4c401357cb813f4df00c77e680f21abc0011a94211499c20f1a841f904840009eac0114788029780006561fc1b84bf00427c6807349e42150d5c1141f2c21e39980b550a441f507431e505841b525842150a8420509841e506041c00011e7352c8dd1f207c61f107c21ee035108e421c050058b074458d098058909845910988b15005459300180070bd50ce04790da03f50cd03e90c905300090972691045d0cb053c6ac06dd767026177603317690219765005d76a00d012205146ab083926202591f6058d1f20311e8003b9e140795e10033d8ff06b98930a9588f06a530c0315f2a03bd31004d5f2e04fd37c031df9a03c86af00046a107e469f07f412100027ab00454961084e6602d542a1081426107800049e126647d11e8479d1e5478cd4b1f046a40d44239086401f1f0429d1ef429c1f2c21e00018811f207c61f107c21ef87ba1ee0218050058b074458d098058909845910988b150054593001800700990da03f50cd03e90cb053d0c905300090972691045d0ce047977603306ac06dd76902197670261765005d76a00d012205151e908611f5085c6ab083869f07f526201711f6035d1f201011e400b999a05e59a802c19ac044da1803c46af00046a107e412100027ab0045496108542a10814261079418107000049e1266479d1e3352c8e31a9035108e41fc08310c808106ac0515764008811c0008121000011f06800009ea926647d11e8478c6aa1a906a01a7812205141f84534231436c22e002020875ac30773e4303433c0c2164c0065fa02095dd819673b435643200929a441421aa000330b81451abc0011a8c2f11a9c2f373980e50470002047c1a0048400000027aa49991f447a11e31ab06aa1a906a01a7812205141451ab42c330bc1a0048c0645fa424c00027aa49991f447a11e31aa86a41a8069e047c1a007f06a6000d0cf03086a306806ad03d46af00046a9082412301917e90931ced021c0009ea926647d11e8478cc2f1aa86a41a8069e047c1a00189f2102bd302011599e003de06017ce6602d541d0c7800047a4d4b238c35108e421801ddf2d01f930e014d9aa0041e120180e6602d5429107c00047d4d4b238c35108e421700388e300bc8e10a048dd0361a2f0235fb0020d39202b9e9601848d30cf08d50cf48d90cf88df0d548e501588d700808db008599800788e710654ad101ce6602d5416106e9df0f9400049e4d4b0d5835108e421500388e10a048e300408dd02fda2f02359ab01f9fb0020df2c01dd39202b930e014de960185e12018127801c51f402b011e0008123019011d00897fa03597e90a5d776028576501ac8d30cf08d50cf48d90cf88df0d548e501588d700808db0085998007812100027ab00448e710654ad101d429107ce6602d5416106e9df0f9400049991e3352c6a50d5835108e421101c411e0bc97fa03586a4072c6ab083869f07f526202591f203111e40179e8003b9e10033de0203b18ff06b588f06a18810a707bc007c7c1083c6ad08306a107e527901847bf08487bb06cde9702b991501f5393020dfb1023514d00e5a2e0a050c800e08e00d79a1d0505f9e025d38001f1e8401c08e50158357045199800792fe0385f1c04f530c0315f2a03bd37c031df9a03c812100027ab00451e200a5e00019587f06e12fc0109f1a01cc7cb0878e6602d54ad101d49b108d416106d4961085426107941810729df0f94000499d1e7352c7c81f187c41f087b80d44239083c07104782f25fe80d61a901cb1aac20e1a7c1fd498809647c80c4479005e7a000ee78400cf78080ec63fc1ae623c1a9620429d4bf80e17c7013d4c300c57ca80ef4df00c77e680f204840009eac011525842139980b5509841e506041c0001278499d1e34530d4b1f046ac1a8035108e420f01c411e0c197fa066c00049e1263478c6ab048020e005c12203d5764,
0x100387b805308d30cf08d50cf48d90cf88df0d548e5015835704508d700808db008599800792fc0109f1a01cce6602d423b05f549d10908e71065416106e9df0f94000352cd4823888e01f1835108f016305010ce04790da03f50cd03e90cb053d0c908300090972691045c6ac000c6a9003176a00d1767026177603317690219765005c6a70bcc6a30bc4122051411f068012100006af00040009ea926647d11e8479d1e5478c6aa1a906a01a7814f05306a506d926701c11f501811e9017de85026de1304ede070d5d381025d30f01dd3030189f9f0505f2d01f9f2102bda1c02999aa02fd99e00288dc00388e30ae06a107e46ab083869f07f5279018526202591f6058d1f203111e401791e200a5e970271e8003b5e141021e1005d5e0201e9e00014823600c823901f5393020dfb10235a2e06248d30cf08d50cf48d90cf88df0d548e501588d700808db008599800792fc0109f1a01cd2fe0385f1c04f530c0315f2a03bd31004d5f2e04fd37c031df9a03c812100027ab00458900291902040191402087bb02887bd028c7bf02e47c102e987e00607c205607c5079435704511e60145e040620e6602d549b108d429107d41d0c788e7106423b05f54ad101d496108542a108142610794181071416106e9df0f94000352cd4823807c61ee035108f014c025d380026df9f0d79e8401c126605306a506d91f5083d1e9062423600c823906186a107e46ab083869f07f527900bd26201711f6035d1f201011e400b91e200348e200388dd03608d30cf08d50cf48d90cf88df0d548e5015999a05e59a802c19ac044da1803c48d700808db0085998007812100027ab0045890029190204007c205607c5079435704511e60145e040620e6602d423b05f48e71065416106d496108542a1081426107941810729df0f9400068b8d4b35208e01f187b80d4423c06240777cb407e4c3813b66a8010784806039980b550a441f000189147d4d4b238c35108dc20f05000090972691045d0cb053d0da03f50cd03e90c905310ce04786ac06dd767026177603317690219765005d76a00d012205146af00040009ea926647dd1f447cd1e8479d1e5478c6aa1a906a01a7814c0189f2102bd3020d5d99e003de06017d2fc0109f1a01cc7bb02887bd028c7bf02e47c102e987e00607c205607c5079435704511e60145e040620e6602d541d0c79416106c00047a4d4b35208e31f187b80d4423c0624140162c1d116342601624261001c026164c0062c5401516442620002690436d0cf43310ca432000805000031a9c1981a8c1971aa41445fa0064048818930bc10630b423330ac15d309c2d430842d375f420f1abc00100027aa49e1266478d15f1ab06aa1a906a01a78144001cc2509e4c290624c310010c2309e00009ea9266478cc2e30b0c2a3098c201ab06aa1a906a01a78122062400204741e0048c0175fe819a5d9000c1aa00031a9c2f31a8c2f1047c0e904840001abc00100027aa75f527849991e31ab06aa1a906a01a7820f07f06a506d92670d7d1f5085c12100027ab0044e6306191e2003599800791f201019a802c14261079416106e9df0f9400049e11e7352c8e3238035108e418607f06a508448e200392670d788e10a048dd0299a2f0235a1d0505fb0020df9e025d1e200a539201f538000c52790855e00019423800c8237008d914084d90202f587f02448d30cf08d50cf48d90cf88df0d548e501588d700808db008599800792fc0109f1a01cc8e710654ad101d49b108ce6602d423b05f5416106e9df0f94000479cd4b1f143560d4423c079400730bc09530ac0b373e010d1aa00033084266309c27604700021a9c2f31a8c2f1436c06e047c1df66ac07e308c278309427930a418930b41587cb00771aac20e048c1b74c38053498809647d816347c80c478480607a000ee78501e578400cf47d021963fc1ae624c2a5623c1a91f0001f1ef421d47a405f781c0454c0c0627c840af667803f43382031a7c1fd479005e78080ec62042181efc2121eec1b3645407d4e4c08345780c07ec408d1ab420c68b82819a440254320038238000e237421c238c1fc1a841f949e42151a94211499c20f4788029780006508e003208dc02361fc1b8234c33c235433d236433e237c35523940560d5c114235c020236c021666001e4bf00427c680734bf80e17c7013d4c300c57ca80ef4c401357cb813f4df00c77e680f21f2419e34ec2d634fc1c735042d7350c1c8351c2d94798051781018804840001abc00130c40049eac01150a441f39980b51f2c21e507431e52b4407239c41908ec17d525842150a8420509841e506041c505841ba77c3e50000d4b1f187c41f087b80d4423c056000b1634190162418e1644293163c203162c292161c291161420259401d35b843f80020208164c0060002690457d0ce4324203001cc2f0254c2b02cdcf804346a8000cc210998c2709d811c00086a70bcc6a30bc411f077d0db01b99ab01f9f2c,
0x1433c03f436c06e238000e238c01645341469a4402b234c33c235433d236433e237c355239405666ac0f0237400a667c0d0235c102236c129000199d47987c70d5835308f0237088c22339980b50001891238c6a50d4c23c02d405639980b5a77c3e500008e50d58056046a9df0f9400039948e5046827ea77c3e50000e632394116034a8c5045800035247c90348336a3141160000d471f2427f0cd28c50458000350c7c909f4333a3141160000d411f242740cca8c5045800034fc7c909c81f5a3141160000d3b1f241f506168c5045800035247c708f018509c68c50458000351c7c709c4184a3141160000d451f1c18409c28c50458000350c7c709c026fa3141160000d411f1c26f09ba8c5045800034fc7c709b826da3141160000d3d1f1c26d09b28c5045800034ec7c709b0454a3141160000d3d1f1426b09ae8c5045800035147c308f026a07d28c50458000350c7c307d01f3a3141160000d411f0c1f307ca8c5045800034fc7c307c826aa3141160000d3d1f0c25607c68c5045800034ec7c307c4453a3141160000d3d1f04255114a8c5045800034f47bf0940451a3141160000d3d1ef424f11428c5045800034f47bb08f024c05f14ad101c0007ec435305f031c52b44070001a2f0d4c24002354ad101c0007ec5a2f0d4408d03cd4ab109c00068b035703cc31b52ac4270001faf0d4c23e105d4ab109c0007ebda2d0d4423d10594a9109800068a835708e411552984250001a290d5c1150c694a610940007ea9a280d4c23810514a610940007ea835108dc31952984250001a280d4423602c949b108c000687035702c8256526c4230001f9f0d4c23507bd49b108c000687435307bc141526c4230001f9f6874351050431852604220001f9c686835308d00d152584210001a190d5c0d10c5d49610840007e69a180d4c23103c949610840007e6835103c80f152584210001a180d440f1104942a10800007cb99ac0d4c22e04fd42a10800007cb835104fc11350a842000019ac0d441130c59429107c0007cb435308a00f050a441f00019ab0d4c0f001f9429107c0007cb59ab0d4407e02c5426107800066a435702c4315509841e0001f2a66a0353089c0ef509841e0001f2a0d440ef02c1426107800066a035102c003c507431e000199e0d5c03c05ed41d0c780007c8435305ec0d0507431e000199f0d4c0d002bd41d0c780007c8599f0d440af015541a1074000667435701541ee506841d0001f1e667035307b817a506841d0001f1e0d4417a04f941a1074000667035104f8066506041c000199b0d5c066095541810700007c7199a0d4c22104f541810700007c7035104f4179506041c000199a0d441790151416106c00066643570150178505841b0001f1a666035305e0073505841b0001f1a0d440730079416106c0006660351007808339980b50001fb04e4c0830bb0e6602d40007eb9391087c2eb39980b50001fab4e3021e025ce6602d40007e79381025c2e939980b50001f9d4df821d031ce6602d40007e6d37c031c13539980b50001f2f4c4013501dce6602d40007cb130f01dc0c539980b50001f2b4c300c50188e6602d40007c8130301882e539980b50001f214c0821c0b88e6602d40007c7930108640e339980b50001f1f4c000e30384e6602d40007c752fe038424039980b50001f1a4bf417d0108e6602d40007c6d2fc0108069353421f0000d4a3520d463510d423500d3e34f0d3a01a400e239c41900008e423888e023788dc23688d823588d4234800e007c7cb08780001f207c61f107c21f007be1ef07ba1ee001f011835510440000d583520d4004600c823b05f400008f023808d803200388e300588db04a48d7040999c07b9f1f038d301022023600c823900c590202f88e100e48d30cf08d50cf48d90cf88df0d548e50159e050144d4a01a4d4709c4d3d09b4d4309c0d4109bcd450610d3f09b8d3b09b0d490615a1d07bc8dd002999f0341381025df9f09588e7106541a1074e6602d423b05f549b108d41d0c7a8c50458d4d087e9df0f94000479914d1f1c3560d4c23c05182c7236c05b235c0592374146234c11b2384273667803c39542e3397c2e44c0c06239980b5507431e0001f200d5c11b082000907e059300180009a4114c43690ce43241f8000c6a70db86a30db40005da46ae1ab06aa1aa06a41a8069e085c002047c071048c03404740225fe80d65dac0355d9406b000127847a11e31a941200844002047c24a048c0340474022498c1b95f9011f5dac0905d940b6000126647a11e31aac120083c002048c064047c0ab047402247941fd5fa40b85d980475d9409f000127849991e31a7c12007d80821f081b81ee406c645409c61f802308d803208e42157a580614bf00427c680731f241f61f141e50d5c1144798051781018808ec17da314116505841b39980b5000139249e4d4b1f1835108f018910393830f8023800c9fa1104c237008da1e0e999040e1d87f01b08dc,
0x17c8417b1f0c01861fc01c4bf00427c68178666403843241f89a44025436c06e66ac0f0453403968741ef433c03f667c0d02380288238c02f68bc24049e028a0000d4b235c7c60d4c23d06f82821f0831d35142df1f243907a5c23b62400144c3c0777cb4228640801d4e040977e7c23564502544e4c0837ec417c0001278352c7c60d4c23d0a282661a8c068308000730bc27c73b027b739c24530ac18730a42673094279308c2781ab425c00201be1aac24230b4277309c27a1a942321a842431a7c25a49cc1b24994210498c12547dc1ac47cc0ff479c1a247940bb643c1ed640425163fc08c624c1e6623c08a620c02a62040244e3021e4df821d4df00c74c401354c300c54c000e34bf80e17ea82387e702347e682317cb822e7ca82277c781ee7c7022168a421a686c2b1686421666b42ae66a42146674102666c127235800e236c28749d8153499808147d00a547a0033478c080048c03d1f202221f0c01861fc01c4bf00427c6817866641fc04840001abc00130c40049eac011234c33c235433d236433e237c35523940560d5c114237400a667c0d064481114e4421f7ebc23e1efc0581f1404962100134c0c0627c8417b1eec04a62400144c3c0777cb42281ee404b640801d4e040977e7c2350000d4b23888e01f1835308f428809986a301a0c20001cc2f09f1cec09edce70914c2b061cc29099cc2509e4c2309e06ad097000806f86ab0908c2d09dcc2709e86a508c86a1090c69f096927306c9265084126304951f706b11f303fd1e706891e502ed90f07b590109458ff0231893079988f022988300a9881009138c087937e087537c031d31004d530c0315300038d2fe0385faa08e1f9c08d1f9a08c5f2e08b9f2a089df1e07b9f1c0885a290ac9a1b0e89a190abd9ad0e7d9a90aad99d04a599b055012100006af0004c3100127ab004412300f51e302011e800cd1f402952660205276054d9120445391087dfaf08f87c808887bf01607b9012d9020075381025df9f08d47bb0129890005130f01ddf2d08a07c50125884004d3030189f2105ec7c3006000061f8d4b236c7c60d4c23d0a1c00e236c021235c020234c33c235433d236433e237c3552394056000199923888e0237035607f000e238c00d2384038236c021235c02066601787c6c042478c0a84bf406578040de61fc1b843241f845341331f140bd436c23a1f0c0481ee40bc433c1307a1407c640c031784c0536214037781c0454e040974c3c0774c0c062237400a7e7c2357cb42287c8417b667c0d00d480460d441e508e0032234c33c235433d236433e237c35523940560d5c1149a440671f240d20000d4b35247c608f023607940c068b82812380186237400a667c0af7c800624c0803762101e5457c1347a5c23b479805149e421578101880d5c1140000d4b35247c60d4423c08e41e500388e306188d30cf08d50cf48d90cf88df0d548e5015927908548d700808db00859980078000479cd4b23808dc0d5835108e418605607c301207b902f07c5079435704511e60145e0406200006210d4b1f1835108f01e5007c7c10d107bd0d0cd430720d3f071c7c90545e0400c07bb04887c3068800062091e7352c7c61f107be1ee023d068818649e42154798051238816308e003278101880d5c1140000d4b35208e01f1835108f0236058c1fc49e4215238823c398c2e00d400460d4c2350d5c1cc7c6817d7cb00777e780974bf00eb4c3807b4e0003108e003208dc287624020d64080be08f40f6620c1a478000a835240c378100300001e067809266479d1e345350db43310c8352c7c71a9017d0118353086435104f4357046df1f038df1d0385f21087130104e52ff01e930301c80007819e0262087c708f02370a1c086048818b5da008f00011e8479d1e31a841200a180031ab40fa1aa400c5da40865d940171a9c2f31a8c2f10488145047c1a01abc0011aac20f048400000027aa49991f447a11e7478d0cd1a906a01a780fa000c6ad03e86a900317690219765005c6a70bcc6a30bc4122051411f068069f07d86a107e46af00046ab083c12100000009ea927849991f447a11e7478d0cd1a9022303852ff01e9f1c0885e03017999b00b91e5053c6ab083c69f07d86a107e51e20a01267013d1e9003d1f5004127900bc6a507548e200388e104a90cd00698830225e0400c11e6088cd4a01a4d490614d3b09b0d3d09b4d3f09b8d4109bcd4309c0d450610d4709c412100027ab001669100ac8d30cf08d50cf48d90cf88df0d548e501599ab03c1a1d07bda2f09008dd002999f034130108648d704088db04a599c07b80007c787c70d5835308f023708640424bf40527c681787804029666400d00011e2352c8e30d4c2370a000031ab41201aa400c5fa00645d940171a9c2f31a8c2f10488145047c1a01aac20f1a7c1f61a841f904840001abc00100027aa49e126647d11e8479d1e345306a409f80427c681784bf4023666403861fc0fe43241f8,
0x101190c8087435308d5fae087df9e025d39004453800075913054d9030205277093526707791e30089765027d7e902e17f906646ad0b0e7ab095c6af0dad766011c8d30cf08d50cf48d90cf88df0d548e5015835704507c703d8d49034800030b87c91a7c23d04740d20808c21098c69e06c8c31001012300f587f0670c2908c06ad0b0e7ab009c121032c00047a51e230b8c2c30a87c91a9023d047c19c0315f2a03bd30d0228350011988e03fc35306c91f209e8c26001cc2101a0c2508b8c230898c31001012300f435704507c703d8d490348c2908c06ad0b0e7ab009c121032c00047a51e230b8c2c30a87c91a9069e08f411f06c82661aac2681a8c0681a8426400027aa30846ac1a9069e01a01ff161c35d161435c59382f659683e6000801200141d6433012a718825966701ee45602b343602ac7c7c0e368a023866a02274c0402a00241697eac21e7cac0c56208151592c1fe4e341ed4c3408a4798243164434d163c285163434c162c34b162434a64381b262380ff1a8018749c830947c827a1aac18275d82d11ab42c39eac02704840cb048c03d457c22068bc24047d00a562400144c3c0777cb4228001c026164c0062c5401543241f89a44025436c06e66ac0f0453403968741ef433c03f238000e237400a2394056238c00f667c0d0237c355235433d234c33c236433e0d5c114235c1be236c28735282831f1c0f635240d261fc19c00011e94788c2e30b0c2a309c7c91a9069e0d4c23d047c1b209d46a108b86ab06046a30995cf908b012300f40009ea8c251f246ac1a9069e08f411f08b82781a844421aac33000027aa308c6ac1a9069e04882260899c630bf8b0800b00020048b130d24b0f0d1cb0b0d14b0d0d18b110d2000505a8c22001cb0704616e0080965006340090210c270efcc250ef8584002d64c0471d6a04e058b0520591052858f03dc58d0524589051c58702d0b15005459300180070099266020515f08810cf00fe691009590200750ca05548e00039381025c8e3003c8dd002999a08848db0a1c8d706f9a2f0901f9f08d599f0340352011835104f5f1d03852ff009188002ed1e402ad7e902e1766011cd4a0a0c8d30cf08d50cf48d90cf88df0d548e5015835704507c703d8d49034800061f91e930c0c2e30b0c2a30a0c201f246ac1a7c23d047c202011835308d435104f5f9e025df1d038538000752ff0091903020588002ed26704e11e402ad7e902e1766011c69e000c6a108b86a300f976a01e411e000811d00ec6ab060c6a904646a70cb9d6b0b3dcf90709ced02506af00067ab009c12300f435704507c703d8d49034800047a4c291f246ac1a9023d0480230011835308a035105e9f2c01ddf1f038d30e005130100a9891029588205451f503a11e605b97770355768023c35704507c703d8d49034800073e07c91a8423d047c22e001cc2d01bcc290b3cc2b0141cec01e5d6a04e1ce700e811e000811d0110c270600c2505fcc2305f8c2103d17e90a5d76b00d4c3100127ab009c121032c000499d1e94788c2e1a9412208402661a8c0683080007309c0db308c27873b027b30a426730942791abc00130c40041ab42c39eac02704840cb00011e94788c2e30b0c2a1aa86a41a8069e048818709986a301a0c20001cc2f0508c2309e0c29099cc2509e4c2709e86a508c8c3100106a1090cc2d09dc6ab0908c2b061c12100006af00046ad03d412300f40009ea926247d51f247a51e647911e21f2469e08f414208c06a90975276054d9120445391087dfaf087458b074400909f10c9024e691050835704507c703d8d4903490ce0841ce70915cec09ec6af00046ab09086a1090c6ad03d46a508c812300f412100000009ea926247d51f247a51e647911e230bc7c91a7823d050800e23743a8238c00d2384038236c021235c02068b423d666001e0d400460d4c23e234c33c235433d236433e237c35523940560001faf47890c80d5821d03d4c2e0b0c0009ea86ad04880f509986a301a0c20001cc2f029dcec09ecc2b061cc29099cc2509e4c2309e06af0004c3100106a1090c6a508c8c2709e8c2d09dc6ab090812100000009ea926247d51f247a51e647911e243386ac1a7812208402c5308000730bc27c73b027b739c24530ac18730a42673094279308c2781ab425c00201be1aac24230b4277309c27a1a942321a842431a7c25a49cc1b24994210498c12547dc1ac47cc0ff479c1a247940bb643c1ed640425163fc08c624c1e6623c08a620c02a62040244e3021e4df821d4df00c74c401354c300c54c000e34bf80e17ea82387e702347e682317cb822e7ca82277c781ee7c7022168a421a686c2b1686421666b42ae66a42146674102666c12704840001abc00130c40049eac011048c03d478c08047a003347d00a5499808149d815364481114e4421f7ebc23e1f202221efc0581ee404b640801d4e040977e7c2351eec04a62400144c3c0777cb42281f1404962100134c0c062,
0x1056c6a5084126602059020075381025df9f08d46af0004c3100106ad03d412300f599a07586a107b412100027ab00151f40295890005130f01ddf2d08a11e302007c8080987f00712fc0109f1a05e199900e10c907e2691009514d00e5a1d07bd0cf00fd0db01b99ab03c08e006c88e3003d99f034000047a4c2e0d4c23d05a8210499808147a00331f201ff47d00ac5dd80a11a9015b048c0435d9408562100134c0c0627c8417b640801d4e040977e7c235000199b4788c2e0d4c23d047c15b053576607606a20979ce90edcc28001cc2509e4c2d08cc6ab066dd7d03a57fb01c51e400b927900bc8e206c88e10808c2708b5cf905c51f507fcc230570c21056c6a103ec69f0475ced021d76b039c7c900cd1e905a9a2f0901884004d3030189f2105ec123010d7650214c2b0141ce700e8c3100106ad0b0e7ab009c121032c000666d1e230b86a40d4c23d047c15b01092fd0071f1a05e187e006199900e07c20c750c907e07c704050db01b90cf00fd14d00e6691009599f03419ab03c1a1d07bd890005130f01ddf2d08a19020075381025df9f08d400023847c80d4c23d08082821f0831d35142d51f1c10178040294534039352807423801b239940c6238c01066ac0f068741ef62400144c3c0777cb4228640801d4e040977e7c2359eac02704840cb00011f547887c80d4c23d07fc2fa000801245202b0001416a68602315b2c290594018d00240847e6c0c7161000b593011c4df408c162c148164414a163c0f716341491624147161c0b463f81251a7827b49882771aac14373b406f1a841ed30b019c47d00a51f202221f0c01861fc01c4bf00427c68178666403843241f81f1c101164c006001c0264328155436c06e433c03f45340399a4402523801b2238c00f667c0d066ac0f068741ef1efc0581f1404962100134c0c0627c8417b1eec04a62400144c3c0777cb42281ee404b640801d4e040977e7c235048c0435d9408530ac050739c03a1abc0011ab42c39eac02704840cb000199b47a51e230b86a40d4c23d047c16a0670c2f0254c2d070cc2b0141cf803a1ce700e811e000811d05c06a5064d7770355768023c12300f400047d51e947890da1f246a108f412007b40031aac0901a9c0571a940351a8c03e1aa400c5da80795d940850478002047403b73b40a730b81d61abc00147a0033478c0801ab40f51a7c25a04840009eac005048c03d499808147940bb1f202221f1c1011efc0581ee404b640801d4e040977e7c2351eec04a62400144c3c0777cb42281f1404962100134c0c0627c8417b1f0c01861fc01c4bf00427c68178666403843241f89a44025453403968741ef433c03f667c0d0436c06e66ac0f062040244bf80e17c70221000199a23846a00d4c23d075827b1aac14373b406f30b019c30ac050739c03a047800204741be308c22630a42301a9421030842c51abc00130c400447a0033478c0801ab40f51a7c25a04840009eac005048c03d499808147940bb1f202221f1c1011efc0581ee404b640801d4e040977e7c2351eec04a62400144c3c0777cb42281f1404962100134c0c0627c8417b1f0c01861fc01c4bf00427c68178666403843241f89a44025453403968741ef433c03f667c0d0436c06e66ac0f062040244bf80e17c70221000199a30b88e11a8035308f41d60141ce70914c2a001c6ab0240c2d01bcc27036cc25036976a0111cec00ec00047a51e230c0c2e30a0c2230806ae1ab06a41a8069e048812004741be05010cd00690cb006588300a98810091300038d2fe0385f1e07b9f1c088599d040999b049c8d600388db06c90c900d90da00b50ce006c00901d669100ac7c606f987f00712fc0109f1a05e199907f08d30cf08d50cf48d90cf88df0d548e50158357054c8dd002999f0341884004d3030189f2105ed890005130f01ddf2d08a000023888e00d4c23d06c8283352c2881f202221efc0581f1404962100134c0c0627c8417b1eec04a62400144c3c0777cb42281ee404b640801d4e040977e7c2351f0c01861fc01c4bf00427c6817866641fc0d5c153237400a667c0d000008e223807c60d4c23d06f8140433401a432c0194324036436802d433801b00240759a4402b62100134c0c0627c8417b62400144c3c0777cb422862040244bf80e17c70221666c154620c02a4c000e37c781ee6674129000187e236c7c70d4c23d06c800e237c04e236c05b236405a235c059235404d234c06d237404c2394284238c1122384273667803c6674055666c0666664054000035708f4153001cc270568c2508a8c2308a4000739cc3030b8c2c30a8c2830800f600b0b110ec4b130410b0f06f4b0d06f0b0b0ae8b090ae5c510fbdbcc05a0004096cb070460009021164b07f8584002d64c047058b0520591052858f03dc58d0524589051c58702d0b150054593001800700990ca055514d00e669100948e000388dd02988e300348db00848d70081a1d050599a05e59980078350,
0x107bc8e206c88e108087c900cd884004d3030189f2105ed1e904e0000478835308f404905010cd00690cb006588300a98810091300038d2fe0385f1e07b9f1c088599d005999b00b91e703991e505ac11c0008123010d769064d767081576501ac6a40444121018e69100ac00901d50ce006d0da00b50c900d87c608887bf01607b9012d9020075381025df9f08d47bb0129890005130f01ddf2d08a07c501247c3006187f00712fc0109f1a05e199900348e206c88e108087c900cd884004d3030189f2105ed1e904e0000478835308f411e0444140433401a432c019620c02a62040244c000e34bf80e17c781ee7c702216674016666c02e479c08647940985da01945d9814e1aa00031aac0b61a9c0a01a8c08e1a8407f1a7c09f5d9004304881111abc0019a4402b0024075433801b436802d43240361f182221efc0581ee404b640801d4e040977e7c2351eec04a62400144c3c0777cb42281f140491f0c01861fc01c4bf00427c68178666400d23881b223842021f2403362100134c0c0627c8417b1ab42c39eac027048406347a413830bc16a00011e21a9035308f411e044402c2c343ae2c4c2bf2c3c2be2c2c2bd2c4412c6f742f86f783e96f341360010012000c2f92c2431f2c1c43d5974201161811c59342c245241b043642a0432c01963fc08c623c08a62040244df00c74c300c54bf80e17e682317ca82277c70221686405c66a4040666c02e498c24947cc3f9479416b5f943765dd436f5d9c3691a801c41a7c1d604700020484063436802d457012664481114e4421f7ebc23e001c026164c0062c54015164426216242611634260162c1d1433801b9a4402b002407543240361f182221efc0581ee404b640801d4e040977e7c2351eec04a62400144c3c0777cb42281f140491f0c01861fc01c4bf00427c68178666400d23881b223842021f2403362100134c0c0627c8417b47a413800011e21a9035308f4122047811100b0b130b00b090aedc4d0fb1bd10bdcb0d0b04b0f0894b0b0890b1104b114906c10cd0069c500bf1c600bf5bcd04d98ff023188300a8004004937c031d300038c0030bedf9a08c5f1e07b8b0704616df06456cf052da19017199d0058584002d26309251e7039858f03dc58702d17e50dd57690db114c040515c04999120445391087dfaf08f800700985930018b1500545910988589098458d098058b07450ce006e69100ac00901d50c900d87c608887bf01607b9012d9020075381025df9f08d47bb0129890005130f01ddf2d08a07c501247c3006187f00712fc0109f1a05e199900348e206c88e108087c900cd884004d3030189f2105ec6ad0b0e7ab009c121018d1e904e0c2f05a8000478869f0d4c23d04741d6001cc2d050cc2b09a4c29060cc270608c2506046aa0710c2101a0c230898c3100106ad0b0e7ab009c121018d1e904e0c2f05a800047886a41a8069e0d4c23d048811d07102d030b000775ac30730ac0b330a4119309c1f05fa02091aa01c4309427930c4004499c04f68741ef23881b223842021f2403362100134c0c0627c8417b308c22630840681ab42c39eac027048406347a413830bc16a00011e21aa86a41a8069e0d4c23d048811d07100031a9c1921a8c14d5d9816b479002e66682217c740e14bfc02462000194328140433401a620c02a4c000e37c781ee6674016479c0e65da42171abc0019a4402b0024075433801b436802d43240361f182221efc0581ee404b640801d4e040977e7c2351eec04a62400144c3c0777cb42281f140491f0c01861fc01c4bf00427c68178666400d23881b223842021f2403362100134c0c0627c8417b1ab42c39eac027048406347a413830bc16a00011e21aa86a81a906a01a7835308f411d07100031a9c1921a8c14d5d9816b479002e66682217c740e14bfc02462000194328140433401a620c02a4c000e37c781ee6674016479c0e65da42171aac19b1a940d61aa40fc1a840fb1a7c11d5fec1e05dac1da0470002048c25f047c08730ac05075f010673b00c2739c0921ab41fb1abc0019eac027048406349e402f68bc2409a4402b0024075433801b436802d45782a864502544e4c0837ec417c43240361f182221efc0581ee404b640801d4e040977e7c2351eec04a62400144c3c0777cb42281f140491f0c01861fc01c4bf00427c68178666400d23881b223842021f2403362100134c0c0627c8417b47a413800011e230bc35308f416a000c69f02e06ab02406a7015c6a500d46a300f86a900317e804e176a01e5765021411e000811d00edd6b0711ced029cc2e05a86a107b51e3020187f00712fc0109f1a05e06ad03d599900e06af0004121000126602051f4029412300f50c907e27ab00147c808090db01b90cf00fd14d00e669100948e006c88e3003d99f03419ab03c1a1d07bd890005130f01ddf2d08a19020075381025df9f08d400047a435308f413806f8c2101a0c23089869f034811c0008c2908c011f,
0x17c7817a478800d666001e4798016667013e47c804066a00b0498805c68600f10d400460d5c1530d4c04904840001abc00130c40041ab40f59eac028048c05800008e31f1c23d01602171a8407f5da02465d9007873ac1c1739c09230b800730b406f30a409430940da73b01111aac086308c22630ac2cd309c22d30843bc1aa41961a7c37373e41715ddc0ac1abc00130c40041ab40f500027aa498d1f447a51e7478d0cf43310c81a90122047c08603d8c2d0174c290305ce601e176501fc6a0018d76a01e4c2f030800073b11e9478d0cf30c0c2a30806ae1ab06a81a9069e047c111001cc2b04b4c2f0248c2d0174c290305ced021dce601e0c27060011e0bc8c2505fcc2305f8c2103d176501ac6a4026069f06d41210000c3100127ab00a0000498d1f347a11e7478d0cc43208e30488098001cc2f0704c2d0ee8c290b28c270ee4c2b04b5cea0919ced021c11e000811d0399769085c6a90260c2509e46ab0218c2101a0c2308986af0004c3100106ad03d46a10a1812100000009ea926347a11e7478d0cc43206a41a7812202601da047000273b0304047c0e71a9c0a01a8c08e5da80fc5d9000c04840001ab40f500027aa47a11e343206aa1aa46a41a80122026009230b8007739807830b4143047830630ac26930a4183309c18230941815d940b6048400030c400400027aa498d1e34320c2230806ab0488086000c6ab02406a7015c6a300f80005dac6ae1ab06a81a906a01a7806301f99aa0041f2c01dd1f4033130e005177703f589100b50db05010ce047976a00d11e902186ac018d0cd00690cb00650c900d800901d669100ac7c6016187f00712fc0109f1a01cd88100912fe0385f1c04f588300a9300038df1e05e83500118357054c3530124000238c23d048c058004d3030189885006df2102bd0cf074999e003c3500118357054c35301247c60160c2e0b0e7ab00a06ac018c00047a48e308f412302180031a9c1951a8c1505dd80cc47d401066ac07e7cb00774c38014624402d436c140433801b62100134c0c0627c840af667800f47a01b747d80d766b01131abc0019eac0281aa400c5d94017478800d666001e1a7c0475d9c098479002e66681791a8408f5da40864798016667013e1a940b75dd41dc47c804066a00b01aac11f5f9424b498805c68600f19a4402b0024075432403661fc01c4bf00427c68073432c01962040244bf80e17c7013d433401a620c02a4c000e37c7817a0d400460d5c1530d4c0491f1805800008e31ab023d048c063000c6a706606a3065d7e80191267013da1d0505f9e025c6ad07393800074d4b068990308887c300607b9048588100912fe0385f1c04f47bb048988300a9300038df1e05e87bf048d88f022930c0315f2a03bc7c504918ff023137c031df9a03c86af00067ab00a07c9020187f00712fc0109f1a01cc6a90031765005d1e20035998007869f011d76702611e400b999a05e46a1023d76902191e6005999c04f86a502dd77507711f201019a802c06ab047d7e5092d2620171a1803c43500118357054c3530124000238c7c608f412301601ce352c28a1f1c0581ab00031aa400c5d9401704881451a8404b1a9c2f31a8c2f1047c04a1aac20f1a7c1b51a942114788049499c04f47d401049e402f23881b21abc00123842029eac0271f24033048406347a413862100134c0c06268bc24068741ef66ac0f07c8417b000035308f404900a9300038d8820069f1e07b90cc0a5199d0059768091d1e7053d1e400b999a01606ac000c6af00046a70bcc6a30bc411f01286a90031765005c12205167ab009c6ab083c69f06d46a50844121018d27900bda2f0901267013da1d07bc6a1012d1f500419ab03c08e206c88e108087c900cd884004d3030189f2105ed1e904e11e201240001f1c35308f4058006588100910ca0da92fe03857660bfdf1c08851e505586ac000c6af00046a70bcc6a30bc411f01286a90031765005c12205167ab009c6ab083c69f06d46a50844121018d27900bda2f0901267013da1d07bc6a1012d1f500419ab03c08e206c88e108087c900cd884004d3030189f2105ed1e904e11e2012400066687c70d4c23d01600cc048818b5ddc0d5048406300011f447a11e31a8404b03ec6a0068176b039e7ab009c6ab083c121018c00049991f447a11e31a9069e047c04a038d30100a9f1e07b9882006999d00590cc05011e709190cb0065ceb0b298810090c28077cc2509e5769085d2fe0384c2d08cc6ab066c6a50358c2305706a103ec69f0474123010c6a90031f1c0885d7d03a57fb01c5ced021d76b039d765021599b056c11e04446ad0b0cc2f05a90c900d915e0aa10da00b50ce006c00901d669100ac7c608887c3006187f00712fc0109f1a05e199900359140951393020dfb105f07bf01607c501247bb0129890005130f01ddf2d08a07b9012d9020075381025df9f08d46af0004c3100127ab009c121018d27900bda2f0901267013da1d,
0x10016691002400700206a103ec6a903f00005da9765432069e00a824847d00e05dd8196784813c1aa0003624402d1a8407f1ab4294436c1405da02475d90043002418a432c019433401a479c030478c200433801b620410e620c172781417378040eb62101e408e00321aac0901a9c0571a940351a8c03e08dc0725da8034781c041164c0061abc0019eac0059a44009001c0083528069351c27134f426d350c2703514184350426f34fc26e34ec26c35241854bf41cc4c0418c4c0821c7c8011b08f4013000130f4bf91e843207c81f1c69e0d5c123009000e2394056237c355236433e235433d234c33c00008e223808dc23688d60d5801d07f0357015000066648e223808dc00700631ab41201aa400c5da80345fa00645d9401704881451a8404b1aac20f1a942111a7c1f6478802945340be47d406047a405f49e42157800065640c031784c053781c04508e0032499c30b08dc0234e040974c3c0774c0c0624bf00427e7c1417cb407e7c840af7c680730d400460d4c0d00d5c05468700a666a80bf667800a666004c04840001abc0013528069351c27134f426d350c2703514184350426f34fc26e34ec26c352418508f401300027aa61f88dd1f1c014005189100b530f01dd0db0501f2d08f0e630b810ce006d0cd00690cb00650c900d800901d669100ac7c6007c7c900747c106987bd0695884004d3030189f2102bd99e02188e301607c504907bf048c7bb04887b904847c300618ff023188f022988300a9881009187f007137c031d30c0315300038d2fe03852fc0109f9a03c9f2a03bdf1e05e9f1c04f5f1a01cc35001183530124357054c00008f401300e10c900cc8e000388dd00748d30cf08d50cf48d90cf88df0d548e501588d700808db008599800783500118357054c35301248e301600001f2423d007419c30bc09330ac050739c03a04780020474098478c08061fc01c4bf00427c68073479c151620c02a4c000e37c7817a47dc1ac624c1e64c401357cb813f1abc00130c4004309c27a30b42771aac242498c12563fc08c4df00c77e680f230a423043703a066b0113238000e238c0582394056236c021237c355235433d234c33c236433e235c020666001e237401d308c22630840681ab40f51a94232048c03d04840009eac25847a003362100134c0c0627c840af667808647cc0ff623c08a4c300c57ca80ef0d400460d5c1530d4c0491a7c08100010c91f2423d00cc1d973a81c05da008f30a80071a801be30bc09830940da73b003b00011f647a51e647890dd4324c3030b0c283098c2230806ae1ab06aa1a9069e04881200474098081d7790fec6a00915cfa0ef5ce6024c00047d91e947890dd4324c2f1ab86ac1aa86a41a78122048011d02600d973a416c30b80d20470002047c0ab5d98047048c03d47940bb62040244bf80e17c7013d04840009eac25843281556668179238000e238c0582394056236c021237c355235433d234c33c236433e235c020666001e0d400460d5c1530d4c049237401d00007c91a7c23d020425a1a78142499808147d00a5640801d62400144e040974c3c0777e7c1417cb407e68700a666a80bf048c03d47a003362100134c0c0627c840af6678086478c08061fc01c4bf00427c6807347940bb62040244bf80e17c7013d479c151620c02a4c000e37c7817a47cc0ff623c08a4c300c57ca80ef498c12563fc08c4df00c77e680f20d400460d5c1530d4c04904840009eac25800008dd1f2423d007420345780c04320038433c03f68b82819a44025238000e237400a234c33c235433d236433e237c3552394056235c020236c021666001e0d400460d5c1530d4c049238c058000199e08f4086053c6a10a1869f06d51e9003d99f02bdf200189302004d88502186a506d86ab06e51f50041267013d9ab01f9a1d0505f2c01ddf9e025d30e0051380007589107e990308887c701607c90200121000126201711f201011e600591e400b91e200367ab00a1998007999a05e599c04f99a802c1a1803c47c3006187f00712fc0109f1a01cc7b9048588100912fe0385f1c04f47bb048988300a9300038df1e05e87bf048d88f022930c0315f2a03bc7c504918ff023137c031df9a03c83500118357054c3530124000238c23d016001f1f041a61ef41a51f0c0181ee412162040244bf80e17c7013d1eec122620c02a4c000e37c7817a1efc123623c08a4c300c57ca80ef1f1412463fc08c4df00c77e680f21f2408061fc01c4bf00427c68073478800d666001e0d400460d5c1530d4c0491f1c0580001885238c23d02180b330a80f61aa006330bc09230b405d30a40c11a8407f5da804473980e55d90022308406804700021a7c2c6047c0861a941b647d401066ac07e7cb00774c38014624402d436c140433801b62100134c0c0627c840af667800f47a0098433401a432c019432403600240759a4402b61fc01c4bf00427c6807362040244bf80e17c7013d620c02a4c000e3,
0x14c012fe47a51e24320e6423887c71a9069e08dc12200cc076479016c780c09973a00d962000193528069351c27134f426d350c2703514184350426f34fc26e34ec26c352418508f401300017674bf90cb30bc7c708dc11d00f82995fd830c1a802671aac18375e42d230a00331ab40f59eac0059a44009001c008000138c4c012fe49d51f547a51e2457514d436d0cf43207c71a9069e08dc122047c03305b51e501d9ce80365e030264c2e00f988000645870a250ca05010cd00ccd4a01a4d4709c4d3d09b4d4309c0d450610d4109bcd3f09b8d3b09b0d490614589098458d098058b0744009062859300186a900317650214c2b0141ce700e8c2500f4c2d01267ab00166910024007002023d004c0004e313004bf91f547a51e2457514d436d0cf4320c281f1c6a41a78237048811f00cc0d51a8027b5dd80e81aac14373e41c373b406f04840001abc0011ab40f500027aa47d51e94788c2d1a9069e048811f012402c2c242bb2c4c2c42c342c12c3c2252c2c2242c4412c6f442f771743f171402fc71802fd6f341360010012000c2fb2c1c1185b7c1915b3c14b456438b161000b643c1ec163c2857a401661a8018749c83091aac18275d82d13098007164c0062c5401530c40043528069351c27134f426d350c2703514184350426f34fc26e34ec26c3524185308c22630840681ab40f59eac00516442629a44009001c00830ac050739c03a08f4013000138c47a51e2457514d43310c830b8c2c30a0c241f1c6a41a7858c16285881618237048811f002003e03546a009d577603a06ab06046a30995cf908b06ad03d40009ea91f530946a41a78122047c03d001cc2d01bcc27036cc250369cec01e4c2f041576b018dceb04dc6a1090d1e700c1e050225882006812100006af0004c310010d4a01a4d4709c4d3d09b4d4309c0d450610d4109bcd3f09b8d3b09b0d490614c230898c2101a06ad03d423d004c0009ea930047d51e94334c2a30a07c71aa06a41a78237048811f00cc0304798137781408973a8105620801a4330140432c0d973a416d479402a002427c433801b436802d30b8007621009a624008b30b406f30a409430ac05008d803273b0079739c03a08e4176047800278400df0474044309c18047c8232309417f308c17e30840f45dac0355d9c205048400030c40049eac0059a44009001c0083528069351c27134f426d350c2703514184350426f34fc26e34ec26c352418508f4013000130f4c313034c012fe47a51e243207c71a9412200a8019432822b620409973a01d878080763528069351c27134f426d350c2703514184350426f34fc26e34ec26c352418508f401300017664bf91e530bc7c708dc11f00a802230840f45d9406b1a9002a433801b436802d621009a624008b08d803208e40eb78000a89eac0059a44009001c0083528069351c27134f426d350c2703514184350426f34fc26e34ec26c352418508f4013000130f4c0d3004bf92fc47a51e343207c71a7812200880331aac0b61a8407f5d9002230840681ab40f59eac0059a44009001c00800013004bf91e9478d0db433d0c81f1c6a41a78237048802a01e1ce7030411e0008c2800a811d008812100027ab0016691002400700200005d913004bf91e3436d0cf4320c201f1c237048802205010cb00650cd006988102658830225e0201d9e0400c11e402ad1e605b811e00ccc2b02cd768065176605386a8000c6a702806a3023976400a8c29099c6af0004d4a01a4d4709c4d3d09b4d4309c0d450610d4109bcd3f09b8d3b09b0d49061400906285930018c2101a06ad03d67ab00166910024007002023d004c0004c012fe47a51e3436d0cf43207c71aa86a41a8069e08dc12200cc0f630bc09230b406f73980e573b03040470002048400030c40041ab40f59eac0059a44009001c00800011e34320c2a30a0c201aa86a61a906a21a80122047803305010cd00690cb006588302258810265e0400c1e0201d91e604dd1e405b5cea0701ce806fcc2a03d8c2f0248c2d0175ce601e011e000811d00881210000c3100127ab0014d4a01a4d4709c4d3d09b4d4309c0d450610d4109bcd3f09b8d3b09b0d4906140090628593001a6910024007002023d004c0005d913004bf91e3436d0cf4320c2830807c708dc12200a80031a9c1921a8c14d5d982ff4794076780c09962000194328140433401a620c089781003047982475da42171aac2981a940a11ab4206002418a5fa44035ddc248433801b436802d499810947d02ed621009a624008b7a10110784813a08d803208e40eb78000a847880435d9402a1aa40fc1a840fb5dac16f47a0024164c0061abc0019eac0059a44009001c0083528069351c27134f426d350c2703514184350426f34fc26e34ec26c35241854bf41cc4c0418c4c383374c0821c7c8011b08f401300013814bf90c839908e21f207c71a78357048c024000c6ad08106ab02d86a702806a501ac6a302386af00067ab,
0x13088007162c148164414a163c0f716341491624147161c0b430ac1bf30bc0a730a409430940da73a416c73b003b047000230b4277309c27a047c0ab498c13147cc0df47940767a041e97844176780c1e308e003208dc09a621401b433c02a47a002430842631ab40f5164c0062c54015048400030c40049eac0059a44009001c0083528069351c27134f426d350c2703514184350426f34fc26e34ec26c35241855d9804708f401300013914e0537c4c3d30c4c0d3004bf90c81f1c69f04880240be800200496cb0a411480b080050740584002d64c047058f03dc58702d0c2f0415ceb04dd1e700c1e05022588200690cc05010cb00650da00b515c04998810265890022d9120c4823600c8239078de0201d91e402ac11e000811d00a858b074458d098058909845910988009062859300181210000d4a01a4d4709c4d3d09b4d4309c0d450610d4109bcd3f09b8d3b09b0d490615766011c6ad03d67ab00166910024007002023d004c0004e453814df130f4c012fe433d0c81f1c69f048802a0435cf902551f40380c2e02d1e1204f0586047189100b564d0b090db050115c049914906c10cb00650cd0069912094d8ff07a1881043988305c823800c82370441e95059de85042527709352670778d4a01a4d4709c4d3d09b4d4309c0d450610d4109bcd3f09b8d3b09b0d4906157e902e17f906645910988589098458d098058b07440090628593001a6910024007002023d004c0004e453814df130f4c012fe433d0c81f1c6ac1a7c11d00a811c59342c2161c0b4162c1d1163426016242611644262457012630bc0c2002418a644825345241b0432c019433801b7a5416763fc1e8620410e62101e449dc24d73b41da08e0032047000208dc072047c0e7781c041164c00604840003528069351c27134f426d350c2703514184350426f34fc26e34ec26c35241855da811d5fe41991ab40f59eac0059a44009001c00808f401300013914df13034bf91e843207c71a7c122009000730ac3bb30bc09530b41c330a41c273dc3fa73e010d0470002047c1db309c180309417f308c17e30840f45dd00b71a9002a1a8424347d00e0784813c624402d436c057498c13147cc0df432c019433401a479c030478c200433801b7a041e97844176620410e620c172781417378040eb62101e408e003208dc072781c04147a4022048c024048400030c40049eac0059a44009001c0083528069351c27134f426d350c2703514184350426f34fc26e34ec26c35241854bf41cc4c0418c4c383374c0821c7c8011b08f401300013914e3d38c4e0537c4c312fe4320e6423887c81f1c69e0d5c02202ccc2a001c6a8000cc2709d8c2f0254c2d070cc290708c2508b06ab0dd06a706546a30541cf8043577605c011c000811f00a8c2101a0c23089812100006af0004c3100106ad03d40009ea926247d51f247a11e243690cf1a906a01a7812200a81505dd80e81a8825e73e41c230a000730b42ce1aac11f309c2cb30bc0c230ac050309403d759c1dd5f9424a73dc30173b4087739c03a30c4004308c22630840681ab40f500027aa49891f547c91e847890cf1a906a01a78122047c02a000c6a706546a3054177603a11f40381e1204f1cf9025589100b50db015d0ce029dcec09ecc2e061c6a1023cc2b01406a9003176905b9ce700e9765021411e000811d00f86ab0908c2d09dcc2709e926304c51f3037d0cb00650cd00691e700c1e8107a5e1105d9881043988305c9e0505cc23800c823700cc6a500a91e3008812100006af0004d4a01a4d4709c4d3d09b4d4309c0d450610d4109bcd3f09b8d3b09b0d4906146ad03d67ab00166910024007002023d004c0004e4538f4e313814df130f4c313034c012fe4bf11e94320e6423887c71a7812200881d95da008f73a81c01a801be30a800730bc0a7433c057436803e30a409430940da73b003b04840001abc00130c4004308c22630840681ab40f59eac0059a44009001c008000130f47a51e647890cc43290c830b0c261f1c6a41a78239048811d00f8140002418a164c0069a44009001c00800010db433d0cc43290c8015c09530b81be73e010d1a8424347d00e0784813c624402d04840001abc00130c40043528069351c27134f426d350c2703514184350426f34fc26e34ec26c3524185308c22630840681ab40f530a409473b003b08f401300027aa4c3d1e947991e243687c71a9069e08e4122047403e00c11e60765e050225cea041588200690cc05010cb00f976806517660538c2e06f86a8018c6a10354c29025177605c176a0111cec00ec11c000811f00cc00906292740b790ce006d0da00b515c049914c04051f40bb5e920c458840269890022d9120c4990205dde1204e8593001812100006af0004c310010d4a01a4d4709c4d3d09b4d4309c0d450610d4109bcd3f09b8d3b09b0d490614c230898c2101a06ad03d67ab00166910024007002023d004c0004e4538f4e313814c3d303,
0x100208e5015835704507c700508e1009023d004c00061fd0c81f2003800306a8000d765005c6a70bcc6a30bc4122051411f012869f07d86a1012d1e200346a502d527900bd267013d1f500411e9003c8e207f199805e1f1b01092fd0149e010378d4801a4d4704c9e85026c23600c823900dd381025d30301888dd0029a2f0901f9f08d5a1d07bd9ab03c1f2105ed99f034012100006af00067ab00166910024007002023d004c000640d89162150c83528d443508d4034f8d3c34e88e01ab06aa0d5835300ec17b0d480467c800620d4414c4c0803735241e508e003208dc0380d5c11408f40130001915640d89162150c8352c8e01f187b800e01fc237400a238c2806660178667c0d00d480460d440737c6c042478c0a84bf405278040380d5c1140001915640d89162150c8352c8e01f187b808dc0380385f1c08852ff01e999b00b9e0301791e5053d1e6005999c00cc8e200b469f07d86a508446a1012c6ab083d279018526701c11f501811e9017de970271e85026de1304ede070339393020d381025d30f01dd3030189fb105f1f9f08d5f2d08a1f2105ec352011835105311e200a4d49037812100027ab001669100240070020357045023d004c0007805915640d89162150c8352c8e01f187b808dc0380221300038de050145f1e07b91e7055c0006670d4b238c35308dc03300748db05508d7049d99a0885f1d03852ff01e9e0301791e5053d1e60145e040221300038df1e07b999d00a88dd002999f03406ab083c12100006a1012c0009ea926647d11e8478cd4b23888e01a9069e0d5835308dc02d00748db04a48d7040800066748e223808dc0d5802a000c6a900306ad0481765005d7e801906a70bcc6a30bc4122051411f012869f07d86a508446a1012c6ab083d1e200a5279018526701c11f501811e9017cd4a01a4d490378d47057de970271e85026de000149e1304ede07033823600c823900dcd4509a8d4307d0d4107ccd3f07c8d3d0958d3b07c591402099020401890029188401207c206e07c502447b901b187e00892fc0109393020d381025d14d00e530f01dd3030189f1a05e1fb105f1f9f08d5a1d07bdf2d08a1f2105ec3520118351007999900e012100006af00067ab00166910024007002035704507c7005023d004c00043208e11f20024000c6a900306ad0481765005d7e801906a70bcc6a30bc4122051411f012869f07d86a508446a1012c6ab083d1e200a5279018526701c11f501811e9017cd4a01a4d490378d430374d3f0370d4704c8d410588d450420d3d0580d3b04bde000195e9702b9e8501f1e13014de07011423800c8237008c12100006af00067ab00166910024007002023d004c00061f93924e0130e4c092fd45310c8008802466640380d5c273238001461fc0fe9eac0059a44009001c00800010c81f207c7005003208e418608dc02347980164bf0042667013e7c680730d400460d4c02a0d5c11223880223528069351c27134f426d350c2703514184350426f34fc26e34ec26c352418523740149eac0059a44009001c00861fc0fe08f401300010c823807c81f1c0140179e0205f51e5053d0cd088d1e6051914c04810da03f46ac018c6a90031765005d776033176a00d17e8019012205146a508446a1012c6ab083de07010469f06d527900bd267013d1f500411e9003da2f0901a1d07bd9ab03c199f034012100006af0004d4a01a4d4709c4d3d09b4d4309c0d450610d4109bcd3f09b8d3b09b0d4906151e2003599800927ab00166910024007002187f03f8357044823d004c00043208e31f1c35300a80460d4c0240d4401e00027aa666187e1f1c3560090022236c05b235c059667803c0d580460d4c0240d4401e666401c23740149eac0059a44009001c00861fc0fe00010c823888e01f207c7008800c1aa00631ab41205d940175da80345fa006404881451a7c1f61a942111a8404b1aac20f478802949e406145340be47d406047a405f78000657a5c0ae640c031784c053781c045499c30b08e003208dc0234bf00424e4c0834e040974c3c0774c0c0627c681787ec417c7e7c2357cb42287c8417b04840001abc0013528069351c27134f426d350c2703514184350426f34fc26e34ec26c352418508f401300027aa666187e1f1c353009003208dc07208e435f781c041499806447a416f478804304880245fa40b85da811d5d9409f1a780224e401bb4e382b44e341ba4e001034df41594c3412b4bfc128399411a398c116239000e4c0821c237c04e236405a235404d234c06d4c383377c8011b4c0418c68b00f368a823968a411568700b268640d166a40b1667803c6674055666c0660d5801d3528069351c27134f426d350c2703514184350426f34fc26e34ec26c352418523740149eac0059a44009001c00861fc0fe08f401300010c823888e023688d61f207c7008802c2c1c11800241692c4c3492c3c3472c2c3452c343462c2445e2c44348161000b592c1fe,
0x10371e00019587f06e0d4704c87c502f4d410588d450420d3d0580d3b04bc7c301207b902f1e8501f190300c5e13014de07011588500dc23800c82370088d49019e69000613030189f2105ed30f01ddf2d08a1381025df9f08d52fc0109f1a05e0352011835704483510079999003423d004c0004788d4a238c7c81f1801801a4d4509a8d47057cd430374d410718d3f0370d3d041cd3b05787c206e07c502447b901b1e00014987e008c23d004c0004bf4d4a35207c81f1823700881f84534133436c23a433c130784c13b781c0ce3520069351426a62400a462100487a141cd351c15f350c0dd35041c634fc0dc34f410734ec15e1f081b81f140911ee406c780005261f802308d803208e401443200084c0c0627c8417b4c3c0777cb42284e040977e7c2354bf00427c681780d480460d5c1120d4401e666400d08f401300026904788d4a238c7c81f1801807e114d04cd0db08e90cf04c0d4801a4d430374d3f0371e00019587f06e0d4704c87c502f4d410588d450420d3d0580d3b04bc7c301207b902f1e8501f190300c5e13014de07011588500dd0c800200009a413804c393024bf4d4a1f207c608e401401a4d430374d3f0370d4904cde00019514c00892fc0109f1a05e199900348e200d11e30060d4704c8d410588d450420d3d0580d3b04bde8501f1e13014de07011423800c8237011c6ad0738d4b00cd393020d381025d30f01dd3030189fb105f1f9f08d5f2d08a1f2105ec352011835100ed87f00e08e1009035704507c700527ab00166910024007002023d004c00043207c8002023f7c681783990074666401c9eac0059a44009001c008237400a667c0d00d480460d5c1140d4403b1f1c014238402461fc038352c033478c01800010c823887c800d003404881455dac0631a7c1f61a942111a8404b1aac20f49e40c9499c0c847d40c647a40a93990074238c04a04840001abc001667c0d066ac0f068741ef68bc2407ec417c1aa41a11f0c0181f140bd640c0314e040977e7c2351eec1521ee40bc62140374c0c0627c8417b1efc1ab624407b4c3c0777cb422808e003208dc0470d480460d5c1140d4403b238402461fc0381ab41ce1f1c0149eac0059a44009001c008352c03308f401300011e343207c800600345dac06304881451a942111a8404b1aac20f1a7c1b549e402f499c04f47d401047a400f04840001abc00100027aa68b9a1c66a999e478c8e31ab06a8012800c1aa00035d940171a9c2f31a8c2f104881451a8404b1aac20f047c04a1a7c1b5478800d1a941d5499c04f47d401047a400f23881fc66601787c6c0424bf402304840001abc00166ac0f068741ef237400a667c0d008f401300027aa61f88e01ab03560d4c237011c0e17c702214bfc07a666c02e780c05e479414f47980161a8404b1aac20f1a7c1b5667003347882801a941d5499c04f47d401047a400f23881fc66601787c6c0424bf402308d803208e404704840009eac0059a44009001c00866ac0f068741ef237400a667c0d00d480460d5c1140d4403b1f1c014238402461fc03808f401300010c8352c7c800cc00d23881fc66601787c6c0424bf40657804029478c03e6204218620c1ca1f140bd1efc1ab1eec1521ee40bc640c031624407b62140379eac0059a44009001c0081f0c018237400a667c0d04c0c0627c8417b4c3c0777cb42284e040977e7c2350d480460d5c1140d4403b1f1c014238402461fc03800010c8352c7c808e404700748db05508d7049d99a0885f1d03852ff03b1e0301791e5053d1e60145e04043d300038df1e07b999d00a88e300f869f07d86a508446a1012c6ab083c12100008dd002999f03411e9017de0701153030189f2105ed1f50181e13014d30f01ddf2d08a126701c1e8501f1381025df9f08d52790185e9702b9393020dfb105f00009ea988262011e3352c8e00d5835308e403e038df1e07b9301043d99d0059e0501451e7053d1e400f86ab083c6a1012d1f50181e13014d30f01ddf2d08a06a508451e9017de0701153030189f2105ec69f07d8121000126701c1e8501f1381025df9f08d52790185e9702b9393020dfb105f00009ea988262011e3352c8e30d4c23900f80e17c702214bfc0ec666c02e780c05e00018804790d4b238c35308e403e058cd4a068cd490378d3d041de00019423800c8237008d2fc0109f1a01cc23d004c00061f90c823807c60d4403b053c6a508446a1012c69f06d51e600591e400b927900bd1f500411e9003c8e207f08dd0029a2f02351e208752670d799ab01f999f02bdfb0020dfae087df9e025df2c01ddf20018939201f53900c5138000c530e01ed30200dc23800c82370149e0103792fc0108d48068d99c04f999a05e5f1a01cd9980078350011835300ec6ab0d506ad0738d4b00e0d4509a8d4307d0d4107ccd3f07c8d3d0958d3b07c591402099120e399020401890029188401207c206e07c502447b901b012100027ab00166910024007,
0x10b3115f0418c2e001cc2b0574c2d0174c290304c270569ce80761d760c29d660c15cf60c09d7d03a5ce601e011e0008c2509e412307857fb0a697f508297e50ddd7750dc1767053576502386a2008811d0399769085c6af0004c3100105930018c2101a0c2309e06a107e46ab083869f07f412100000009eaa69049e1273498d1f3479d1e5478d0cd43246ac1aa06a4008800b16440d4162c0d3161c09e161406a163c09d16340f916240f85b2c0e4596c10b593c0ca5934084592c0aa5b8010c00201cf432822b45601c5452022f43602cc457c10630b800730ac15d30b405d73a01d875d830a759830573d830275f40e9739807830a425e0478002048c1e15fec29b5fd420b5f943795dd43715d9c1925d940a01a98003309c27630942751abc00130c4004164c0063084068308c2781aac20e1a7c1fd048400000027aa9a4127849cd26347cd1e5478d0cd43246ac1aa06a41a886a0047002200bda2f023527807f5fb0020c69e000d39201f46ab11b06a90d446a70d406a311946a111906a50d399140a9d1e2006012100006af00046ad07387c700927ab00a11e400b88e2001599a05e400035287c81ee435108e40140e207b8007d90e094823800c87bb09307c509ac7c309587c109547bf09407bd093de910f282370088d3c068c7c700912fc0109f1a01cd38c0879faa08dc23d004c0003528d481f20351002403208e407c08dc0227a102dc4bf004234f01a37c680730d400460d4c0144e040977e7c35e49980ad04800279ea8009238402535240679a4000523940560d5c1141f1c02408f40130000d4a23887c80014069350c1c834fc1c7781010f350416234ec12f351c13235142dd34f42dc620c1ca784c053781c0457a1407c640c03108e003208dc0224c000e34bf00427c781ee7c68178667402a666401c4c3c0774c0c062237400a7cb42287c8417b667c0d035240674e040977e7c35e23840259a4000523940560d5c1141f1c02449980ad04800279ea800908f40130000d4a23887c80d4c014051069f07d86a1012c6a508446ab083d279032526703211f503191e902a5fb105f1f9f08d5f2d08a1f2105ec35201183510050e6401d0121000035704507c700911e200606ad045c8e1009515e075c006002669000140009ea8d4a23887c800241fc2374034666001e00027aa478ce6523888e00d5835100500a947a02117c840af1a901441a841f9667803f1aac1b91a7c1f649e40c94338203499c0c87ec408d45780c07e7c14168b82816870039238001c237403449882e847980e27e680f27c7817a666001e0d400460d4c014453003339900741ab41ce04840009eac00543200080d5c1141f1c0244788018000269035288e21f20005053c69f07d86ab083c6a506d86a10a19279032526703211f503191e902a5fb10235f9f0505f2d01f9f2102bda2e0361a1c02999aa02fd99e002812100011e40905f1c04f51e60389f1e05e91f20b99f2a03bc0009ea91e339948dd0d44034030d0cd03e9e040220d4800891e60389300038c23600c9f1e07b86a5084469f07d8239005199d00a86a1012d27903252670321381025c8e100e51f5031930f01dd1e902a530301888dd0029fb105f1f9f08d5a1d07bdf2d08a1f2105ed99f034012100012fc0109f1a0b8514c00cd0c8002035704511e200606ad07387c70090e6401d27ab001423d004c0009a40d4a23887c80d4c01403891e709f9f1e07b86a5084599d00a9279032526703211f503188e101b91e902a48dd0029fb105f1f9f08d5f2d08a19ab03c1f2105ed99f0340352011835100d10cd032964e0278586002c585052c58f02745910a3c58d064058b063c58906396ce091164b02a9650074d0da07e000808210cf00cc593001812100027ab00140009a411e345310c939948e21ab035600cc02a238412a2374034667013e00027aa478d14c4330e6523883560d440340511267072c6ab083869f07f46a508446a10a1927903251e902a5fb1023515e0301f2102bda2e0a0599e00fc8e000a88dd00d12620ba11e603891e40905f9a03c9f1e05e999c04f9f1c04f4350011835300cc12100000009ea91e345310cf39948e21ab035600cc27e1a941b649e40c9499c0c847d40c647a40a97ec408d7e7c1417cb407e7c840af68b80d868700a666a80bf667800a048400047980e27c7817a47c82e67ca80ef00027aa478d14c39948dd0d4403403891e709f9f1e07b86a5084599d00a9279032526703211f503191e902a48e100fc8dd0029fb105f1f9f08d5f2d08a1f2105ed99f034012100000009ea91e345310cf39948e20d5835300cc1f84534039436c06e433c03f9a44025238001c237400a666017868741ef66ac0f0667c0d00d480460d440737c6c23f3990074238c0189eac02704840cb43200080d5c1141f1c02400011e235287c800600693524185351c2713514184350c270350426f34fc26e34f426d34ec26c08f40130000d4a1f1c02401a4d430374d3f,
0x11ee40bc640c031624407b62140379eac0114c0c0627c8417b4c3c0777cb42284e040977e7c2354788029352800578000104bf00427c6817866641fc238c00d237400a667c0d0238400f432000800007c81f183560d4c23900501b81f140bd1f0c0481ee40bc61f8065640c031621403708e003208dc0524c0c0627c8417b4e040977e7c23508f40130001e004bf47c81f1835300401f84534039436c06e433c03f9a44025667c0d066ac0f068741ef00010c92384353003c1b861f80651f140bd1f0c0481ee40bc4bf0042640c03162140377c6817808e0032666400d08dc2807804029478c00935280054c0c0627c8417b4e040977e7c23508f401300008e31f207c60d4c00d005d764003012205146a1012c69f06d46a508446ab083c6a801286ad08310c8002012100027ab0044d4a00151e9003d99f03411f500419ab03c1267013da1d07bd27900bda2f0900000478c8e31f2035300240175d9000c04881451a8404b1a7c1b51a942111aac20f49e402f1aa004a499c04f47d401047a400f68bc24068741ef66ac0f0667c0d00d480460d440091ab41ce04840009eac028238800547880180d5c1141f1c0240000d4a1f20005007c7c302087c502447c102e87bf02e47bd028c7bb02887b901b1915027187e008c23600c823902b9393020de9604d1fb1023515e0301a2e0a048e00050d4800252fc0109f1a01cc7c7009023d004c00035287c80d440090235fb0020da2e00bd3920271278009de9604d115e00b86ab0d51914020988401207c2007d158059514805910d805850ca04b990207287c502447c102e87bf02e47bd028c7bb02887b901b1e9007ade8003b5e1005d5e0201e988204e587e008c23600c823900510c8002035704511e200606ad073a7ab00a08e200152fc0109f1a01cd2fe0385f1c04f5300038df1e05e930c0315f2a03bd37c031df9a03c938c0879faa08de691019d0cc030de0406207c70090d48002423d004c00035288e01f20351005000b16440d4162c0d3161c09e161406a163c09d16340f916240f85b2c0e4596c10b593c0ca5934084592c0aa5b8010c00201cf164c0060002690457915945250d943350cb432402e026de8404cd381025d14c0725f9f0d78c2707c0c2509e52660510c2309e0c2101a06a8008812306dc6a508451e9003d99f02bdf2001893020339e0604c10ce080c8e501586af00051f201019a802c11f6035d9ac044d2620171a1803c5272086da2808da691019c69f07f51e400b999a05e46a107e412100027ab00a11e6005999c04f8000640d88549e11e3457d0cd4324d49238c8e01ab06aa0d5835108dc027088c6a5084527900bd1f500411e9003da2f02352670d799ab01f999f02bdfb0020df9e025df2c01ddf20018939201f538000c530e01ed30200dd91402099020401890029188401207c200508e5015835704511e2006012100027ab00a11e600588e2001599c04f90cc030de0406207c70090d48002423d004c00035288e01f2035108e4014002c591035058b034c587027858501a858f027458d03e458903e16cb039165b042d64f032964d021164b02a96e00430008073d158059514805910d80585e900949e8003b9e10033d90f0e258ff06b588f06a07bc007c7c100cd0ca04b9e0203b188108607c5084c7bf08487bb06cd15f04d191501f5e9702b9393020dfb10235a2e00bd278009d0c800208e200152fe0385f1c04f530c0315f2a03bd37c031df9a03c938c0879faa08dd0cc030de0406207c70090593001a691019cd4800247b9005023d004c00035287c81f0835108e4014002c591035058b034c587027858501a858f027458d03e458903e16cb039165b042d64f032964d021164b02a96e00430008073d158059514805910d80585e900949e8003b9e10033d90f0e298ff06b988f06a4593001a691019c0004e3537d4c3515e43350cb4324d491f0423900cc07104782f25fe80d61a90027478801804840009eac02847c8040238800566a00b0000127835287c81f0835108e4027002c591035058b034c587027858501a858f027458d03e458903e16cb039165b042d64f032964d021164b02a96e00430008073d158071514808bd15f04190d805850ca04b8c2e03d8c2d0175e10033de0203b1d760c21d660ff9d7d0781ce6039588f0a7d8810e0411c0008c2b02cc7c4068411f01c4123005c7bf0d48c2904657fa066976400306a800887bb067cc2101a10c80020c3100106ad07392fe0385f1c04f51f201019a802c130c0315f2a03bd272086da2808d90cc030de0406207c70090593001a691019cd4800247b9005069f07f51e400b999a05e46a107e51e6005999c04f86ab083812100027ab00a11e2006126201708e20015a1803c423d004c00049e0d4a1f207c21a9035108e4027002c591035058b034c587027858501a858f027458d03e458903e16cb039165b042d64f032964d021164b02a96e00430008073d0ca08ad158071514808bd0d8,
0x1001423d004c0001f20357000401200241d4000c10a00141d0594018d592c1fe593011c161000b162c148164414a163c0f716341491624147161c0b4432c01930bc0936204099739c03a78080760478002479025a04741de048c0435fa40b85d9409f0484000001c026164c0069a4402b4bfc12849981097a101104e0010368700b2239000e2384273234c06d666c066235c059237c04e235404d6674055238c112236405a237404c6664054236c05b667803c478c20078040cd1ab40109eac01147a004135280057818072433801b621009a4c0821c7c8011b08d803208e40ea4bf41cc61f803643200081f1811408f401300007c81a7c357000c093739c03a30b8007047800230b41430474044048c04330ac26930a4183309c1823094181308c3305dac0905d940b61aa80011a840033084068048400030c4004478c20078040cd1ab40109eac01147a004135280057818072433801b621009a4c0821c7c8011b08d803208e40ea4bf41cc61f803643200081f1811408f401300007c81a9069e0d5c0010f8d64f07dc0080048005000d0d90a8188f09380030429e10037d64b07f91f209e858f0a145910d3458d0d3058b0d2c5890d28c26001cc290b48c2f024cc2b01410cd0068c2d0125d780c30c2500f5ce700e9883022411e0008c230899e0400c011d05c0123010d1e6003d7f70a65777035576501fc1210000c310011301063000700985930018b15005669100ad30d04ad9a902c52740b79e920c4538e0ad1a2a08e51f40bb5890022ce6504688e400388e109cc8d301b599b01988d701648df01388d5013599d01548d901688dd013199901508db016d99e00f1e1204e930e0cdc8e304491e30801e010334c2101a06ad00427ab00451e80104d4a0015e0601c90ce006d88402693020871f20046c23600c823903a92fd073187e00d90c800207c6045023d004c0001f206a41a8469e0d5c00300b0b110ebcb130410b0f06f4b0d06f0b0b0ae8b090ae4b070eb1bdd0be1bcc05a000059290d84324b140014003000c6a903f06a702806a3023976b05bd764010c12200346af00051e30801e0103346ad00427ab00451e80104d4a0015e0601c90ce006d88402693020871f20046c23600c823903a92fd073187e00d90c800207c6045023d004c0001f206aa1a906a01a7835700041d230b82c300027aa47a50cf1ab4010010c122090d76501fc00047d51e647886a1048000f001cc2f024cc2b0140c2d01bcc27036dce70914c29099dcec09ecc2509e412100006af0004c3100111e30801e0103351e80105e0601c93020871f20046c23600c823903a92fd073187e00d90c800207c60450c2101a0c2309e27ab0044d4a001423d004c0001f206ac1aa86a41a8069e0d5c12200341f845340be436c20d433c1a7640c031624407b621403708e003208dc0099a4402b1f1800d4e040974c3c0774c0c0627e7c2357cb42287c8417b0d48046432000808f401300007c80d5835000240be640c09b45301cb7a1007049981441a9421147a405f1aac20e1a7c1fd1a841f9781c0ce49e406162101a77a5c09c433820364501b4457802e45601b1498809645201af43601aa64381ea7a000ed63f81e762381744e3021e4df00c74c300c57ea82387e682317ca822768a421a686421666a4214235800e236c018479005e432819d780807a62001e24bf80e17c70221666c010238c0091ab420c4788014479805143301a4781008862081394c000e37c7821904840009eac0113528005234c33c235433d236433e237c3552394056237400a667c0d04c0c0627c8417b4e040977e7c2354e4c0837ec417c238400f43200089a4402b1f1800d08f401300007c80d5835308dc00902f9903026d14c072de8401c126605106a508451e9017c6ab083869f07f46a107e5e0703392790185884069de9702710ce080d91406d115e00b915806c5262025914806bd0d806a990e07a9e8003b58fe079d88e05d138c087937c031d30c0315faa08e1f9a08c5f2a089da290ac9a190abd9a90aac12100013030189f2105ed381025df9f08d5393020dfb105f269100ac6ad08327ab0044d4a00150c80020000479d1e5478d0cd432c8db1f207c70d4c23700601787c6c04266641fc4bf4052238c2807804029237400a667c0d000011e2352c8e00d5835308dc01400748db05508d7049c000666c8e223808dc0d5801008446a400b51e9017c69f07d9e07033927901851f50181e970271e1304ed26701c1914020989002918840121e85026c7c2007d90207287c502447c102e87bf02e47bd028c7bb02887b901b188204e587e008c23600c823900511e200a5e000041300038d2fc0109f1e07b9f1a05e199d00a999907f08e3003412100027ab0044d4a00148dd002999f03413030189f2105ed30f01ddf2d08a1381025df9f08d5393020dfb105f08e1003d0c8002023d004c0001f207c60d58353003403e6204218620c1ca1f140bd1efc1ab1f0c0481eec152,
0x1067823d004cd3b0004d3f0008d41000cd430010d4700147c80000000000027f1f200000000d47001427d1f200000000d4300102741f200000000d41000c2721f200000000d3f00081f51f200000000d3b00040f630bc10630b405d75f41e073980e530ac0b30470002047c071048c01730a41195fe819a5d9000c1aa002245780c0433012a68b82819a44025238000a30840681a7c1fd1ab420c49c83cb498809647c80c44798051479005e47880291a940077a401eb7a000ed78401757810088780807a780005208d803208e400349e40064e3021e4df00c74c300c54c000e34bf80e14bf00427ea82377e680f27ca80ef7c7817a667013e7c7013d7c680730d400090d5c00130c400404840009eac0113528005432000808f401300007c8000009b64080be4e0409745301cb7e7c35e7a100704998144457802e45601b145201af43601aa43301a4432819d9a4402b1f1814c239405662001e2620813962381744c300c57ca80ef63f81e764381ea4e3021e7ea82371a940071ee406c61f80231ab420c43200081a7c1fd479005e780807a4bf80e17c7013d1a841f9479805178100884c000e37c7817a1aac20e04840009eac011478802978000524bf00427c6807349e4006498809635280057a000ed4df00c77e680f20d400090d5c00108d803208e4003352400a08f401300008e01f2000a00b914805910ca04b915805950d8058515f04d10cc030e691019d0c80021e9708ecd4a00152790019e0201e92fe0385f1c04f5e040221300038df1e05e9e1005d530c0315f2a03bde8003b537c031df9a03c9e9007ad38c0879faa08dc3500024357000423600c8239000c23d004c00035247c80028016238801c479c186238428123740d868bc0033528005666001e667013e0d400090d5c00100007c808e400305607c5084c7b90a9c7c7000c7c3020991501f5393020dfb10234d4a00143500024357000423d004c00068bc7c808e400300c5381025d90202f9f9f050514c000da1c02988dc00708e1030115f06d199800788e30ae1279001991501f5393020dfb102343500024357000400068bc7c81f1c239000c2f247c80c447880297840175780005204840009eac01135280054bf00427c680734c300c57ca80ef0d400090d5c001047c0715fe80d649e400600007c81a94237001c02e457c1b445601b145201af43601aa43301a4432819d9a4402b645409c1f181894e4c0837ec408d68b800664381ea63f81e76238174620813962001e208d803208e42157a58061432000835280054bf80e17c7013d4c000e37c7817a4c300c57ca80ef4df00c77e680f24e3021e7ea82370d400090d5c00108f401300012791f2000600748e300bc8e10a048dd03608d700808db008599800783500024357000400068b92791f2000607e10db08350cf069d89101ed88500dd30f01dd3030189f2d01f9f2102bd9aa02fd99e00290c800203500024357000669100ac00045308dd1f207c708e400300e9ce6024c11e0008c2e084011d0110123010d76b00d576501ac6a4000469f000d1e801051e308012660425e0601c9e010335e84044023600c9380040c23903a88e40039302087187e00d88df01388db016c8d901688d701648d501348d301b48dd0131f20046c7c604508e304492fd07308e109cda1c02c999e00f199d015599b019999901510c8002012100027ab0044d4a]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 14 c_P (by decide +kernel)

def R0 : ℕ → Bool := fun _ => true
def R1 : ℕ → Bool := fun r => R0 r && !r.testBit 2
def R2 : ℕ → Bool := fun r => R1 r && !r.testBit 4
def R3 : ℕ → Bool := fun r => R2 r && r.testBit 5

set_option maxRecDepth 100000 in
theorem rows_ok : ∀ r ∈ rows, R3 r = true := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685493823062885049174524584468485431 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
    8 ≤ t := by
  rintro t ⟨C0, hC0, hs0, hev0⟩
  have e0 : ∀ r, R0 r = true → C0.eval (xr 7 r) = rowFun 7 fn r :=
    fun r _ => hev0 (fun i => r.testBit i)
  have hs : C0.gates.length ≤ t := hs0
  obtain ⟨C1, hC1, hs1, e1⟩ := elim_step0 7 2 (by decide) (rowFun 7 fn) R0 6 2 0 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) C0 hC0 e0
  obtain ⟨C2, hC2, hs2, e2⟩ := elim_step0 7 4 (by decide) (rowFun 7 fn) R1 17 1 0 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) C1 hC1 e1
  obtain ⟨C3, hC3, hs3, e3⟩ := elim_step 7 5 (by decide) (rowFun 7 fn) R2 98 66 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) C2 hC2 e2
  by_contra hlt
  exact unsat (sat_of_rows 7 4 (rowFun 7 fn) rows (by decide) C3 hC3 (by omega)
    (fun r hr => e3 r (rows_ok r hr)))

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [3, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [0, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [5, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [2, 9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 10], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [1, 11], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [8, 12], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [13]] 14

set_option maxRecDepth 100000 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 8 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩

end PEqualNP.Outside.V_meta_94033__k8

theorem PEqualNP.Outside.V_meta_94033__k8 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685493823062885049174524584468485431 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685493823062885049174524584468485431 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94033__k8.upper, PEqualNP.Outside.V_meta_94033__k8.lower⟩
