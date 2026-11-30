import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_94025__k8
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

def fn (x : Fin 7 → Bool) : Bool := (9924253296757582773772941160397371255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,63]

def F : List (List ℕ) := enc2 7 4 (rowFun 7 fn) rows

def c_Kw_0 : List Nat := [
0x15b000000000000000003cc0003301da4727a32de59c5278f29e4800000440e213b274b5d6b1395aaf20000000000000000000000000000000000000000000000000078e000001c348cf19e2800000f10e12d4000001e1800000f080000000000000000000000003c10000000000000000000000000f0000000000000001c1270efddf2d3000000000000000000000000000000000000000000000000000000077a000000000007009ba455a46fd68ad0488000001be306ef167800486000000000006f4879bc7766ec513ba000000000ea21c908dd2ce59a904c1000000434862cc372ee5dc2cb000b28000ca0741d0748a114042c4fa400004d89aa3f47c6051e9b800000000000000000000000000000000000000000000000edd1e2c9590b1c000000000000000000000000000000000003b60000000000000000000000000000000000008ec003b50000000000000000000000000000000000000000000000000000000000000003b4000001630000008e80000058a000000000006dd1c9b636a000000000008e0da000000b111b8000006011b2c3766ec9d8bb00005fdd79b3364eb91abad0000007400f584149d60c94688cd192314608bc000000000e4003ab0000000000000000000000000001d503600000000000000000000000000000000016e160d8863752001d4000000e9c0000000000000030000e98000000006c000000000000003a500000000000000b040000000000000000000b00000000000000000000000000000000000001af0008b80dba42fcafc0000000000000000000000000350000000000000000000000000000003a30000000000000000000000000000000000000006408057c1cdd1000742000d73a0000000001ad0008b40cb9f2faaf4000000000000000000000063845458189cf22b73a5f0bdb9c3586ac0017a0008a80c39b2688a400000000000bc8000005e00022802ee6830a27000000000000005dc000c67321fc1639811a5d8ba9332645d09890a000e5d1310904c4c09792e25a39c5b08c000000000000006a912a244465ccd49720000000000072caf0003950000015db94000000961a804a69d5d393724ae55c07e00000000000000adc002b6722e41c7a220000000038e71a00000000000000000000000000038c00000000000000000000000004ac000722e25c15a8c5716ad00000000000000000000acc002b2000e29c4b880000000000000000000000000000000000000015896f03c1c55809e55e884383870004a8000602dc5b5103861cc87c00000000000729a6048390b616b0fa4a50f21d0004a00002324e5a88438570841c83000000498000212d2495c1b82702e00000e30004155702016a1f0458e21c22282b851000ab44e82b2d059cb31652c858c000006fedf80037d6f8001bda1c0000000000000000000000558000002ab43669555000000aa49208900000000000000001540000000000000000000000000000001538000000000037a00000000000000de40021a000865530b4000a940000000000000000000a90000000000000000000000000000000001bc000000ddd0c217348589bb1a3208dd4002166e885551b730de585b9000000851098e042437c441a26e2dc00021100084151160342a841a36f00083db720e41a83105a0a540074000b353e1ec1795f1640a90489c00040c4389b1622184d0990000000000000000000000000000000000000000036d000a79b636b6d4821b49230000000000000000000000000da000000000000003670000000000053a001b30000000014e207000a6c0000000000000000000000000000000000000000000000000000d9400364000000d00000000014d00040ca6400000000815021021bc579b1a980000014b80000067ccf00000000080a03404400ce9220008050019c2ba7fd4b12152a2c00b0291300480280a00e0540100d,
0x1000000000000000000043a000000000000000000031a8730e21bc3686a0000000086800000000000000000000010cc00000000000000000010ca188000000021842f85d0b61642b0006480000008812c27800000000000000003102f9570000000042a000000f206e2ac000000003c6000000ae23e37400000000000000002aa1b4aa0000010a4000008500000000084f09a1280000000000000000000002670000004a0000000005687a000000000003c41b08f000001090000000000000000000000000319000000560dc32200000266000000498000000006186b00054e118000f22486100000054800000122000000001561a8a88000002a8000000002a43495000000024800000000168a8844138001900902146098f0f00007f80063036cf0c2100000000317000c586d315000000000000bc0007f0c029e780a705d000c50004201b25360f80000000000000000c4c0041e0010740000000000189000838000000430000007e8bf23ac447e265000c400041b1f69900000000000000000001068000000000020c8900003605f0fa2984702e0470000007c8841aec3c7c2630000de0c11b1ac3dc8d0bd0d0100000001aa29c6a0f623277c1f80000034c530bc1ea3d0ef03e82e0005d9181a452c2503331c158001dd3b81085d14a82d05531000000000000000000000030e00000000000001050002611a200186a60618c2ca4917000c2800000000000000000000000000000000209c120000000041100000000000820000000a581e0020730961076cc6c0d000c1c0000000000000000000000000000000000040c000001830a4000c152fb044bc3cd2e8673b4002059d9606520c640a3b028e049d74b8c09809471e4134eb0004b63c4a30f028b0201e9d5000968a211622a50e0383c80c7505c8831de9641907711e74c680001dc4506798b000000000000000000000000000202800000000000000000000000028400202403601008002ff00000000000000000000000000020080000100000000000ffc002fe0000000000000000000141000000000007fc0017e80000000000000000000000000000000000000000000000000000001d200000000000000bf1fe940000ff0003fb7f40017d8003a23b5fcafa5f2741fc1cf39c44c00000000be1fbaf75ec0007625800095d7a9cd7ecbd0002562240012a8005e600075911000020e618a000bc8000005e295129a524a2bc0000310009400000000000000000000000000000002080024f000000000000000000000000000000014000fd4003f4000000000000000000000000016c0024e00000000000000000000000000000000049a00000000000000000000000000000000000000000000000000000000000000000000000000026001778007e600000000000000000000002040024c00000000000000000000000000000000000000000000000000000000000000000000007df93f1000bb8000000000000000000000000000034001768007e0000000000000000000000002c003ef000bb0000000000000000000000000000022001758007dc0000000000000000000000000070005d4001f680000000000000000000002e9006000e58007d8fac003ea7d2001f40000001543b1895d0f9c9f9ca27c72573be60006217300000000172ae4000001f280000061d71800000001713e47c6000000000002e04724b7c4000000005c200000000000721f08000000017024a00000000000000b7c003e00000000000000000000000000b78003df00000000000000000000000001d4332dd7bc000003dd00000000000000619ee0000000016e0007b600000000000f68000000000000000000000000000000338329c77b2000000005b6001ec000000150322da7ae001eb0007aaf5000000000334299c67a6f48c2bd17a0611e7bce0001182d24979a000000000000016c8000001042ca48,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011fcfe35f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023f1fb6bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028d6ba00000000000000000000000000047d0011f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035c00000000000000000000000000023d800000000000008f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011e63c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004776b71d9ad1fa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001acb580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d5d4600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004753f200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057b568e856c4ba8b000001aa800000d51a9b52514d45a80008e6d3da728969ad314434b6940000019a6927dcfb34850ea180000050ad1da33455087d40e3448e40000000000000000000000000000006867d1a14718e11be3746d8d91ac4b2830000000000000000000000000000000000000000046a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a08f99f23e27c0f79ee3da7b0f5a81682a013fa7e680cfcccc6967ccf59e4688cf1999db3a6731963233866ecda31c6266acd230c6066717e2f45d8b916c000000000000000000000000022664cc59832f65ccb59632b4fa9f0f527b4f49e4f4c5a4f0ca994b2864e9de2cb2664a9da2c3248af15a2ac5464714e29000000000000000000000015a4ea9d139a724e29c137a6e4da9b0f41e7644c859026b4d4c7d8f2694d0660cb99663ac70acc513cd1400231b05c130f2895018140ac44f32a0a22744d8980000044b8951262400000111c1c00100c0000019404e0240800000064e23445000000000000000000000000111000000000000000000000022180000000000000000000004420000000000000000000441000000000000000000000000110000000000000000000010fc00000000000000000010f800000000000000000010f400000000000000000000000043c000000000000000021d800,
0x15287f949a92240570cd80000000000000000000000000000024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a45b13615207f547800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051cd8000000000000000000000000000000000000000]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_P_0 : List Nat := [
0x100dc0009eaa6905e89220482d1fb47bd1ed47ac40a0441653080000200305900024009074858f021858d026858b02c058902145870264585026168910f000503b5c0a10ed107043d0f004dd0e006090d404350d2042d0d000e5d25076dd0e1035cfe1029cf20969cf00965cee02e011e0004c2e005411d01d8c2b09f0c2909ecc2707a4c2509e8c2309e4c2109e178d086177d0851771083d76f083576d01e86aa0010c2d0e4012100146af0000c3100dc007003c593002069f05886a1058c6a305906a505946a705986a9059c12301540009eaa6905e89220482d1fb47bd1ed47ac6ac10280091634206162c205161c19d1614121163c1ff16241fe59cc140598c13f595c11259540eb594c255002000c000c0ce1644102001c00f164c00800140ed702843b00026905a2510643c50e143550d3434443c002458f0a1058d0d1858b0d145890d105870a0c58507d00080030005044c591040968810e800303a9bd505f8b1200a0b1104d0b0f08f8b0d08f4b0b0600b0908f0b0706dc007003c5930020b1500980009a41c0a44190d110ec159164000900241d2163c086163409a162c0b01624085161c0991614098164c00800026905a211062c4c43a01d976d01e811c00046aa001012301546a9059c6a705986a505946a305906a1058c69f05897a30f9411f076dd240f1c6ad055c12100146af00000009eaa691488121e487121048011eb0f940041aa402e1a8c0291a9c2a31a942a71a842ab1a7c21b5db403b5e083065e483095e7830d5e80261048800104740b91aac02a04840051abc0001ab4157047c1db74903c700027aa9a457a3488121e487121048011eb0f940041aa43481a9c1f61a941f51a8c3471a842861a7c2850488001047c0411aac02a5e88390047403173bc07330b001530ac13930a42d6309c2d53094138308c2d430843c704840051abc00030c40371ab415730bc04f00027aa9a45d2448811eb0f1c32a1aa8004048c0551aa41671a9c1661a941651a8c1641a841631a7c1621abc00000027aa5e8922030b46ac0e40032621c07b08d80141f1001108f404d1f0c12e1f0412d1efc12c1ef40e61eec0b51ee408b62f439008e404778f83e51f1c00b1f241e49a4002708ec1e51f2c3ea00027ab4ce93384cd932a4c6930507900111f0c08a1ef40891f042b11efc3901eec2ba1ee4171621c03d627030f62b031362e031662e80fe08f001408dc0c01f1412f1f241e41f1c00b9a4002708e404778f83e51f2c3ea08ec1e500027ab62f533a4ce13364ca931a4c1439000447c30a207c10d307bf0d2c7bd0a1c7bb0d287b90d2423c005023902107c504bd8bc10e82370125e090328d4602bcd4504f8d430724d4104f4d3f0720d3d0b98d3b0f947c90790d4b012c7c7002cd490252690009c7cb0fa823b0794d4d10e40009eade3e4ce93050f941981f1001108f404d1f0c12e1f0412d1efc12c1ef40e61eec0b51ee408b1f241e41f1c00b9a40027a3141941f2c3ea00027ab62f133a351c43a11268c50650000353443911228c506500001f2c3ea111e8c5065000008ec1e5029d9a105d435000188de025c35706448dd08cc8db08c88d908c48d708c08d508bc8d308b99d710e4353010df580fa88e100b48e3000e690009c8e507967aa065141e10ac355105c8e710894551020000a314194025c8db05ec8d905e88d505e08d305d88dd05d08d705cd9a605499a505459a305419a1053c356001835101388df03208e507948e3000c8e100b6690009e7aa0650353010df580fa88e710894250c6542210b542010b141e10ac355105d4551020000a3159d710e40972374353236c3522364351235c2892354350234c34f0d580060d4c04a237c0c867584390d4402c7c8c3ea3980294397c2f03974253396c2523964251395c25039542ef23941e5399c450238c003399444f238402d398c31a9a400279ea8194239c4220d544175154408507842b39a442a00028c57d603ea11a48de025c35706448dd08cc8db08c88d908c48d708c08d508bc8d308b88e507948e3000c8e100b6690009e7aa06529df0fe08e710894551020000a3159d63984439111212210200005154408110e1221020000514c438110a1221020000514443711061221020000513c43611021221020000511443510fe1221020000510843410fa1221020000510043310f6122102000050f843210f2122102000050d443110ee122102000050c843010ea122102000050c442f10e6122102000050b842e0c661221020000509431910ce1221020000508842d10ca1221020000508042c10c21221020000507842b11369df0fe000039a442a11329df0fe0000239c422112e9df0fe00000d5441711169df0fe0000848840810da11c10a90d60fe211f10dc00606491f0102212110e2690009c120064d30a105e1230c667aa065023a1119424108a8c41138354112a10f10ae11110b211510b611710ba11b10be11310d211910d612510c4000a77c3f8,
0x147e806347b805947b005878a00fc78600f878300d478280d2629c170625c16d622c126622416843c4140438413f4354112434c0eb002000c000c0ce5a2008659c829b59882995958296595010004840051abc00030c40379a4400b001c0cf00140ed00027aa702d3254c553094c1d220487921c484120047ad106352c7c71ab058f08e41ff003000909540030339688021965207fc58e002458d0d9058b09d058907f858709cc58509c8b0909c4b0709c059109bc00503b4b1304d5c0a10ec007033c59300200009a4110644010e243590d107f800c00240ec000c1105964101594c19b00010d6434458d00180040d9000c00240ec000c11059640dd594c15c00010d6434458b001800409d000c000c0ce00242555a2008559481fe001c0cf00140ed0001c0b44190d116241fe003000304400090a0d6530a540004344b08161c00600102730030003044000907d165304800004344b06161400600102720024587067c58507d16640744008003000303a858f079c58d09a858b09a05890659bd508d059300200009a410e24344b092c18590001800409c41415a0c122002000c1610009000c0ea163c1e61634269162c2671624195161c31b6f543ac164c008000269044010d12c1c590001800409c00282c442742c3c2732c342722c2c2712c242702c1c26f2c5402600026902c4859109bc36759d83fe1640009000800c00241d2163c086163409a162c0b01624085161c099161409800140ed5a2443c702843b43d038c43c0170438016d4350126434816843400b462a841c6298264625826262281de62201dd6218032001c0cf164c0089a4400b00013294c953154c253074c151061f1c237074803b5db00b247a803a43400b47820049621803208d801408e404778f80544880055048802130b832b5e8c09c08ec1e500027aa4ce93054418d4b1f1c6ad08f033100a0b130564b1109d0b0f09ccb0d09c8b0b09c4b0909c0b0709bc590002458f0bc858d0cbc58b0c345890c245870c185850aad0f108650e108550d508410d308390d102c90d608490e2085d100086978d029177d0199771013176f00f176d00ed772028977e028d79c03400090a28122008510602706ac0a9cc2e0cb4d490cb17a21028b1500985930020007003e6910f95221015121f061d21d061921b02dd211071d20106151fd03351f1033120a01951fa018d1ee01651ec01611ea00e9e3f011de3d0369e3b0365e3902fde2f0361e1f03e9e1b02f5e0f0355e2803f1e1803e1e0c0351e0a0349e0802e8238005023700c98a705bd89705b188b05a5889049188701ec7c400467ab07907b9022c7bb02d47bd03987bf04b07c104b47c304b823d013423b07947cb0fa800062f133a4ce13364cd132a4c9531a4c593154c293094c1d3053988d4b23807c81f183300629c0b04d40020030b1200a00050bc8b1109b8b0f09b4b0d09b0b0b09acb09079cb07079965207fc007003cb1500980009a41107434058f00202f200300050ff400307356720819659040400043c10d71634008001832f00300050fe400307356620815659037400043810d7162c008001830d00a0b1106ccb0f06d4b0d06d0b1304d5bd90bd9bda0739c0a062800200300050bc8b0b065cb090658b070655656067965207f8007003cb1500980009a41107435d0d44340589002030900300030ff00050fd9665067d6560674000438d0d4161c008001830600300030bf800507316830489654048400044050d2161400800182ab10f1107043d0f004dd0e006090d404350d2042d0d000e5d2502e5d0e0631cfe062dcf20511cf00509cee00c411c00041230a8d6880cb812100146af00006ab00a811f01057a2102a6910f940009ea9220487921c484120b48011fb47bd1ed47acc2f1ab02a700106a900b86a300a46a70a8c6a50a9c6a10aac69f086d76d00ed7820c197920c2579e0c357a00984000487921c484120047ac6ae1ab06aa048c2a300106a900b86a300a469f0a146a10a186a707d86a507d576d00ecc210b4cc23090cc2906e8c2702841220005d1e0709d0006fdcf406f011d02e510005050e207450d603b1d24043c008056510610e8b1200a0b1109d0b0f09ccb0d09c8b0b09c4b0909c0b0709bd6830a756650d916590810590002458f021858d026858b02c058902145870264585026012100146af00005930020b1500986ab00a811f01040009eaa6905e8d68848811eb30bc6ac0cb84711ab432b00027aa9a40e623520c2e23807c60cb4110594c200000800c164000900241d2163c086163409a162c0b01624085161c099161409800140ed5a2443c702843b441c18843c03dd43803d643503cc43482d7434013c001c00f164c008000269078f9e297865e0d782de09352432c0054c2d0cc4c2b0cc0c290cbcc270cb8c250cb4c230cb0c210cacc3100dc0009ea8c2e1ab432b0054c2f0084c2d0cc4c2b0cc0c290cbcc270cb8c250cb4c230cb0c210cac6ac10281230154c31,
0x10b60d410f50d430f70d450f28d3f0f25e3e0151e0b0161e0d0165e19018de290195e0900e8d4a0954e650625f59072d4250c6541e10ac23b07940009ea933a488520a47e91ee47b11ea399c8e223807c81f182940a248d30d3c8e5039c8df032035600188db08c88d908c48d508bd9d608b8e550bbce570940e590944e5b0948e5d094ce5f0bc1f59072c355105c0004ce8e6723888e00d483500a240111f0c2881f0434c1efc34b1ef42871eec34a1ee43491f1434d1f2c3ea0000d463510d423500d3e34f0d3a1f207c608f4294025c8dd0d4c8d70a248e710880003978e5823908e223808de23688d823508d20d5c289025c8dd0e708d70e6c8e7108800066988e423888e023788da23608d423482840018351029c3570d519a100ac355105d41e10ac00047a8e64238c3520a0c1f339902943984470397c46f397446e396c46d396446c395c46b395446a239001ba77c3f839a442aa3141940000e6639882330018351029c3570d499a104c8355105d41e10ac00039708db0d482320018351029c3570d459a104c4355105d41e10ac00039688d90d48231001835106403570a259b20e7c355105d43110bc0007cd4e58235c35208c00060d440a70d5c35066841300d54417507842b0000e56235435208bc2c0671042523780970d4000623943420d5c1912374233236c2322364231235c230235422f234c22e5108434239c4220d54417a77c3f8515440800019d6399c8e2238035208b8009163432f162c30d1624309161c30616142ab163c2f200241f416442002c3c3b42c342c42c242362c1c3af2c443ae2c2c3ad6fd423a6f942396f642376f5c17f6f5417e001c00f164c0080002690441d10143c10e343810d743510d24340b1307d00091634346162c3451624344161c28316141f4163c2840000b102c38b0c2c28b082c18592164000907d01110020159594c20000026904340b13164420000106a702cc6a501b86a100cc69f00706a900b86a300a578d0c1d77d0c09771051576f045576d03b800048291fa47b91ec47a86ae1ab06aa047c30200106a702cc6a501b86a100cc69f00706a900b86a300a46ab00a978d0c1d77d0c09771051576f045576d03b97a2077011e000411d05246ad0085d25070cc2e0cb66910648007033c12100146af00000009ea922148291fa47b91ec47a91063988d4823807c6048827102bcd4907c8d4707c4d4507c0d4307bcd4107b8d3f07b4d3d07b0d3b07ac7c80d0e8c50650d4d10e40009ea8e6435288e209540af352c28135241f2351c1f135141f0350c1ef35041ee34fc1ed34f41ec34ec1eb1f201ff08f404d3534439a31419400018bc4ce93384cd93344ca93294c9531a4c593154c293094c1d3053990e6223888e007fc43a2c4826f5a2410216400ed47a803a78200ba621c0b443441fe4884054487c187487418644041a748441c74804185438c16e435c1a578fc04778f40da78ec0d962dc14e78bc0d8787c0fa62640f962340f608e001408dc1d21ab43319a4400b441c1081f1833035283439eac1e408f404d08ec1e500018bc4ce93384cd93344ca93294c9531a4c593154c293094c1d3053990e6223888e01f201ff095458f0a10008003000307fc005044d68810e8b1200a0b1104d0b0f08f8b0d08f4b0b0600b0908f0b0706ddc0b03b4007033cb15009a691002c0009ea93254c553094c1d220487921c484120047ad10644010e24358d4b1f1c6ac164023903b401530ac139309413830b407330a40a0309c09f308c09e308423f74940b973b80310470001048c2a3047c0411aac02a30bc2a75e8840a482806547e806347b805947b005878a00fc78600f878300d478280d2629c170625c16d622c126622416843c42fc43842fa43542f5434c2f304840051abc00030c40379a4400b6f5c17f6f642376f942396fd423a00027aa4c953154c25307488121e487121048011eb352cb131f1c6ac08e400307fc009163409a162c0b01624085161c09916140985a240ce000800c0024255163c1ff00140ed001c0cf164c0089a4400b00027aa702d3254c553094c1d220487921c484120047ad10644010e24358d4b1f1c6ac164023903b401530ac139309413830b407330a40a0309c09f308c09e308423f74940b973b80310470001048c2a3047c0411aac02a30bc2a75e8840a482806547e806347b805947b005878a00fc78600f878300d478280d2629c170625c16d622c126622416843c4140438413f4354112434c0eb59c829a5988298595819e59500ff16200091614122161c19f1634101162c0dd5a0814159901d159600ec04840051abc00030c4037164c0089a4400b00027aa4c953154c25307488121e487121048011eb44010e24358d4b1f1c6ac164058e08e4009095407330b001573b803130ac1e830a4459309c2773094329308c328308432704700011aa0004048c2a31a9c4761a9435a1a843591a7c1f91a8c475047c0411aac02a30bc2a75e8840a4828065,
0x105499b109959b20c619c109999d007899d60645455102144f10d943e10c943110bd42e10b94250c6542210b542010b141e10ac00023843570ca4233399c342398c341a77c3f800008e50d5823300a46a2001176d09606a907a1cee03a06af00006ad0d0e7ab064c121074c69f02206a1048c0005e751ea30ac6aa1a986a4048811d09600041aa43291a8c4551abc0001ab43431a7c0881a8412300027aa5e74c251aa86a61a901220a50015308c18130842c930ac0e8309410a73cc0f073c414373bc08230c40379eac19304841d330a41ba30b41bb0001cf547b91ec47a8c2e309811f02680df5dc81d61aa8302047800104741461abc0001ab43439eac19304841d30001cf448291fa47c51ee47b11ea0488086002458f021858d026858902145850d9858b0a705870d95689023859109bc593002167610016740bf40080cbcb1307d269102511060b9d1000f850f50f7d0f30f790f10b710e20f610e10b650d60f490d509210d3091d0d1091800078fde3978b1e2a78a1e1b7861e0f7831e0a7820d4902140041a841231a7c0885e7011648682941f242891a8c1605df414747c41460470001047c1d81aac1e91aa42771a9c2761a9427573f824273d40a104840051abc0001ab434300027aa488520a47e91ee47b11ea399cd48309c8e01f181220a24284234c10923940e7237c0c8669c0c166800a7675822e236c2322364231235422f0d40289238c2830d4c07839941ca39743e9396c3e8395c3e77ca000a7c882e84c280364cec4214c1041608f028135280af62340e462f0396621c2ad351c1f135141f0350c1ef35041ee34fc1ed34f41ec34ec1eb5094319507842ba3141943534439000122147c11ea399cd4823807c90a24009163c086163409a162c0b01624085161c09916140985a2408e164426f002032f2c4c1f443c41c043841bd43540e9434c10c43440c9743c1da73fc14773cc0ef73c411473bc2585e302a55df02a25dc02a15db820c5db002e1aa00041a8c3451a940871a9c1611a841231a7c0884388136435810e44002455dc80f15df825c5e7011674000f273d014674781480470001047c3021aac344164c0089a4404f000121b48291fd47e91f147b91ec47a910730bc6ae1ab012204800b0002458f021858d026858b02c0589021458702645850261689023859109bc0080cbcb1307d10f107010e106f50d503a50d304310d10325d0f0769cff051dcf303bdcf10451cef096178c0a9177c05817700a8176e082576c00a45930022691013c00048291fa47b91ec47a910744050e3435cc2f1a8c11d0d14009163c086163409a162c0b01624085161c09916140985a2408e002032f164426f2c4c1f44388136435810e440024543c41c043841bd43540e9434c10c43440c9740030473d01d6747830c743c30873fc1d873cc0f073c414373bc082047800104740f15e741a45dfc2165dcc0df164c0089a4404f000121b48291fd47e91f147b91ec47a910730bc6ab04881200d10009163432f162c30d16142ab163c2f21624309161c306001c00f164c008164426f2c4c1f40002690441d10143c10e343810d743510d243400080cbc02130b832b00027aa1ab41220d0c19835180af1f10011352c330350c2491f042b535042da1efc2ae351418434fc18334f43ce34ec3cd1f0c16b1ef41281eec21d1ee421c62f408478bc0d862b414c786c0bd62640f9783c0d562340f6a31419435344391f2c3ea000133a4ce13364cd132a4c9531a4c593154c293094c1d3053988d4823807c81f1823c08e430709bc5900024b1310e858f021858d026858b02c058902145870264585026059300200009a4168844182f3002458f040058903fc58d066c58b05705870da0585048965503ad6520445682050400800300030bbc005044c5910408007003c5930020b1500980009a416894419100434d0d00bc00282c441342c2c1802c1c1b72c4c17f2c3c2c22c343b22c243b0702c0ce6f582f3000168944190d32c500030bbc0060d4c04a0d5c1e20d440a7675800e67441b0668402b2388294507842b513c43651544080d5441700027aa488521a48291fa47b91ec47a8e6723807c81f1829400447c103107bf03947c302287bd02247c506987bb0adc7b901f58a70471897035988703458b603f423800502370535e390234d4a095423d02b8e6507cd33402d932506b931506b130503148e4025c8db05ec8d905e88d505e08d305d88dd05d08d705cd9d007899c109999b109959a605499a505459a305419a1053c356001835101388df03219d608b8353010df58001d33a0a507cb0fa823b07969df0fe08e7108944f10d943e10c942e10b94250c6542210b542010b141e10ac355105d45510200009ea9221486920a47e91ee47b11ea399c8e223807c81f182940a108e50e608df05d48db04c88d904c48d504c08d304259a702459a001203520a2435100b1f2300093050124236005023d0a50239011cd470f98d3b0f2cd3d,
0x11f187ba08f42e8001835102b035301e1f430049f280029325010930a00d98a6031188d05a87c000447bf0984e66006c8e508cc7b905c47c506a47bd02247c30228355105d43e10c94250c647cb0faa8c5065000062ed8861f207c61ee835608f42ad0018351030835301e1f330065f280029315011930a00d9896039588d01f0e66006c8e508cc355105d42e10b94250c668c506500001efc35608f4261059c7c90ab47c702d07bb01587b9014188602e82380050237012423b079400078213384c151ea434023c086c0111f0c2241ef41721f1407b1f040e11efc0e062ec1e062180ba08e001408dc0491f2c3ea08ec1e50001e084ce13051f207c61ee87b808f016707f90d00231107014510101890e301c90d701859a001219d701299d104799b3036d9a70244352001835100b141e10ad455102144f10d943110bd4250c64355105c0009a41f222384356059837e1ab02a344143aa487424e484424d480424b675405e7d541e37d241547ce41e10d480060d441661aac37d1a7c21b5e80261487c1655db403b1abc0009eac027514c4385144437511443550d44310d54417000269047ace652384356048c16500106a702cc6a501b86a100cd78d029177d019977101306ad02c920a0bb91fa0bb11ee0ba90d00231f4202b1f320309f2602a99a0029c6a300a46a900b943e10c942e10b942210b541e10ac0005db0e6523846ae1aa869e0d4412305981fe441c0514404062438c072435c061675c04e67440dc66cc190669c0c17d601897d483f47cd03f07ca03ee488005548680d047f00a347c00a25e8c02a5e741a45dfc2165dcc0df1aa80041a7c01c5dbc03c1ab40b247b02e9434008c7c900a866800a70d400060d4c0c31a9c37c1a9437b1a8437a7d5824f5e844141abc0009eac0271a8c0291aa402e5154408513c43650c442f5094319508042c507842b0d54417514c43800026905db121f39948e10d5812305941f323900973990255237c22a236c17b236417a2354178234c1762374174235c1732384329238c35566981526694151668c150668414fa77c3f8239c4225094319508842d508042c507842b00027aa3528357048c1640054c2b04e4c2504e0c2d01ccc290280c27027cc230279d2502e5cee00c411c000411f01057a20588c210c906ab0ca812100146af0000c3100dc6ad0cac0009ea922047acc2e048816300106a9059c6a705986a505946a305906a1058c69f05880005e886ae1ab06aa058832a1aa8004048c0551aa41671a9c1661a941651a8c1641a841631a7c1625e8c3464884054487c187487418648441c7480418578fc04778f40da78ec0d978bc0d8787c0fa4cec0074ce40304cdc0814cac05a4c6c0807d640437d5c0c37d541e37d241547ce41e11abc0001ab432b5154408514c4385144437511443550d443100027aa47ace67352cc2e0d4c2390d2401530ac139309413830b407330a40a0309c09f308c09e74940b973b803104700013084324048c2a3047c0411aac02a04840051abc00030c40371ab432b00027aa5e8d220487921c484120047acc2e0d180060d4c0430d4402c7d600077c8c0024ce80c04c14032399801b23942330d544175154408507842ba3141940001e3f62f58860d582370264009161c099161409800016881648590163858c16285880260009161c30616142ab001c00f164c008000269044050e343510d2164058e163058a16200080c9c0041aa43271a9c3241a944561a8c4531a844521a7c4511abc0001ab434300027aa30846aa04883240054c2d0ca8c2b09f0c2909ecc2707a4c2509e8c2309e4c2109e0c3100dc0009ea8c2e1aac1220ca81bb30b001573d01d630a4326308c32530843245dcc0de30c403700027aa47c4c2e30a8c2630906a7048811f0b4c1601a880045df41471aa41e873f82ce30a801530942941a9c0de1a940871aac1a41a841231a7c088308c1c130842d330b41bb30a41ba309c0a15dc80f15e70116747814873d01461abc00030c40371ab434300027aa486d1fa47c4c2e048811d048c0111f140e31f040c41f1c05f1efc0e51eec1051ee40e21f0c08a1ef4089623011a629c11c625c0d6622c0d362240bb621c0d108e001408dc0bc1f2c3ea08ec1e50001e0e4c913144c2d3084c1930443847c808f034502c11fc0d0812100146af00006ad0d0c0009ea9d01486d20a47e91f147b91ec47a910730bc1220d080111f1c05f1f0c21f1ef421e1ee407d1eec06f1f0416a1efc07c1f1412f625c30e62d805c626005b623006762f007708d801408e40831f2c3ea08ec1e50001e194ced3354c5d3144c2d0e11f2023c0d100041aa41a31a8c1a21a841231a7c0881aac0df1a9c0de1a940875dfc25d5e701165dc80f10470001047c25e04840051abc0001ab434300027aa740521b47f11f104883420cbd1060ead0f10e8d0e10e790d60e750d50e690d30e6400911ce69100b51000ea10e20e850d10e5d9a1053d9a305419a505459a6,
0x1438405f625c0464c500197cc80c243c4071629c0424c900127d080ac513c436509431950f843250b842e508842d508042c507842b0001107438ce67238c7c71aa435108f411f068c2c91aa41a31a8c1a21a7c09b1a940b11aac07a000177e5db46ae1ab01a200106a9068c6a306886ab01e86a705786a502c46a1082069f026d77f0c0d76c02e011e000411d00c5cef00e4c2e0a1812308592200a146ad085d0e305b91fd01fd89910619b306413160fc412100146af00027ab000e691002d1ec00599a201a11ee005d9a401a51fa00619b001a920a00699c001e50d1007d88700f53040009f2200b10d3008188900f93060035f2402a10d5008988b00fd3080041f2602a90f101c58a701093240049f4202b143110bd43e10c942210b542010b141e10ad42e10b80007cd51eb399c8e31f1c35108f42160054c2b0b44c250b3cc2d01ccc290280c27027cc230279d010979cee02e011e000411d01d976d0b246a9068c6a50dd46a3068869f0dd177f0a18c210c906ab0ca812100146af0000c3100dc0009ea91fc47acc2e1ab01220a180041a9c15e1a84208000176d1ab86ac1aa86a81a906a21a782c90054c2b0b44c250b3cc2d01ccc290280c27027cc230279d010975cee00c411c000411f0c0c1210014c3100dcc210c906ab0ca80009ea977f47f11eb30b81220a182161aa81625df80a35e8c18d000122147f06ae1ab012308580041a7c01c1a9406e1a9c1611a841031aa402e1a8c0295df40665dbc03c5df80a35db403b048816330bc285047c0411aac02a5e8840a1abc0001ab421700027aa9a41220482d1fc47ed1ef47b51eb43c10e243510d2434028500106a90d206a30d1c6a507d46a707d86a10a1869f0a141220004c270b40c290b48c230604c210b2411d00c4c2b03a0c250429d0104d9d0f04ddcf30435cf1042dcef00e412100146af00000009ea91eb43c10e243510d24340c2f1ab06aa0478285028d77f085c1220084c2e0cac0009ea91fc43886ad085c0a35dfc21704880211ab028830b834600027aa5e8d220487921c484120b48011fc47ed1ef47b51eb438830f001835302ac35102a9f340079f270041316023d30900fd89901bd88a0414e66006c8e508cc355105d43110bd42210b68c506500001eec35608f42ad0a21221003921d00d521100bd20100d06ad0a4d9d701399d305559c7054d9b70474d4b032df58001df540205f480169f380201e09032933a01353360c5932a0c4d31a0c3cd460d358bd04bd8b90aed8ad0ad989d0ac87c40d2c7b9038988900f921f00e120a00691fa00611ee005d30600351ec00599d505599c001e59b001a99a401a5f2402a19a201a03500018353030df5600c11ea00ad33803f87c1088d9a00d298bb0a1ce66006c8e508ce7ab000c7bf0985455102145110dd44510d543510c545310e143e10c942e10b942210b542010b0355105e8c50650000238c7c81f187ba0d5823d0a9c3465e8840a9a443e530bc2a700027aa488121e4871210482d20047ed1ef47b51eb1ab02880d18c2f0a9d7a2058920a00691fa00611ee005c6ad07f46ab0a419c0024d9b002499a40240d4b0149f430049f330065f270041e0e06113250109315011930900fcd440a218a60ad1896087d88a041c7c200447bd0a1c6af00011ec0059221003921f00e121d00d521100bd20100d11f101127ab000d1ea00ac8e20a108e105999a202a5f2500359d701299d501799d301b59c701b19b701ad9a7024530700f835200198880d2c35100b07c10385f2300098860ab53050ba07c506a47b905c47bf09848d304248d504c08d904c48db04c88df05d59a00d28e66006c8e508cd43e10c942e10b942210b47cb0fa942010b1455102145310e145110dd44510d543510c54250c64355105d41e10ae8c5065000062ec7c81f187ba0d5823d0a1c34c670009366c009266900907d0c0127ccc0197c9c01078381834c940424c540464c2403f34f828762982b3625821e6228106669c09166dc06b671c06c674c06d675405e675c04a50f843250b842e508842d5154408514c4385144437511443550d4431509431900019a36684e67238c7c81ef435308f4287059a69100b40007c888e10d581660a9cc2e0d186ad047d7a2102a6910f94d4b014920a00691fa00611ee005d1ec0059221003921f00e121d00d521100bd20100d11f101127ab000d1ea00ac000783d9d667519d267199c166d99b166999a5668d9a1238c7c81ef434c00447c30e087bd0dfc7cb0fa800062207c81f187c41f007be1ee87b80d2c2e862e80fe4c100024ce40307c880487d5c0c30d480060d440a7507842b514c4380d5441700019a0399c7c81f187ba0d5823d0d281ca399035447ac07e7c882e82388097399801b237c22a236c17b236417a2354178234c1762374174235c17323940ae238432966981526694151668c150668414f0d582ad621c03d239c422a3141945094319508842d508042c507842b00018bb4c147c8,
0x100d930b0029f2901e10e20075898023d3170079f3502ad10000918b60175335004df5302b510600958bc013533b001df59010d41e10ad455102144f10d943110bd4250c64000399c8e31f1c6ad0d4c23d06900a97c9400d668c0164c1c03e47b403c62200205db820e048802130b832b9eac003508042c00010d3399c8e31f1c6ad0d4c23d08fc0907c9c01066940174c2403f47bc04c62280225dc0210048802130b832b9eac003508842d00010d5399c8e31f1c6ad0d4c23d08580937d0c012670401a4c94042482c0a462980715e30219048802130b832b9eac00350f843200010f1399c8e31f1c6ad0d4c23d07a009266c40187ccc01947ec0664c540465df0215625805f048802130b832b9eac00350b842e00010e1399c8e31f1c6ad0d4c23d069004e7d60007675800e4ce804d488005562f40255e8c09c441c32f43582125dc80a247c41e8440021a5e700d0486c1a4048802130b832b1ab01a3438801d626008f4c5c01e7cd421643c4071438405f4354022434c020434401f629c042625c046622c03f622403e621c03d4c900124c500194c200104c1800d4c100027d080ac7cc80c27c980aa7c900a87c8802c47a82830d40006399801b23942339eac00339940959a4400b0024096515440850f843250b842e508842d508042c507842b0d54417a77c3f8a31419400008e31f1c3560d4823d068c0364c2c00a62340237ca40c1435c21366980445dcc1d7048802130b832b9eac003509431900011f1399c8e31f1c6ad0d4423d07a005d4cd401362dc0247d4c0dc44042aa67400575e74260048802130b832b9eac003513c436000121b399c8e31f1c6ad0d4423d069032f44180254400024435802362f004d62d805d62300364cec0074cd40134c2c00a7d6404e7d4c0dc7ca40c1675800e67400576698044488005548680d047c00a25e8c02a5e741a45dcc0df1aa80041a9c0b31a9406e1a840331a7c01c1aa402e1a8c0295e340a45df40665dc404c5dbc03c5db403b04881a31abc0009eac0039a4400b002409647b0016668806847b8017669006947e801866c006a482801a6700079434401f621c03d4c100027c8802c434c020622403e4c1800d7c900a84354022622c03f4c200107c980aa438405f625c0464c500197cc80c243c4071629c0424c900127d080ac438801d626008f4c5c01e7cd42165154408513c436509431950f843250b842e508842d508042c507842b00011eb399c8e31f1c6ac0d4423d068c0364c2c00a62340237ca40c1435c32f6698044440002447c030062d805d5dc81a14cd40131a882c97d4c0dc1aa41e8674005730a8015486830a30942945e702a81a9c15e1a940b11a7c09b5db00760470001047c2d173d02cf7478285441802562f004d4cec0077d6404e675800e1aac32a488016330bc03930b407330a40a0309c09f308c09e308423f73b81a304840051abc00030c40379eac0039a4400b0024096434401f621c03d4c100027c8802c434c020622403e4c1800d7c900a84354022622c03f4c200107c980aa438405f625c0464c500197cc80c243c4071629c0424c900127d080ac438801d626008f4c5c01e7cd42165094319513c436515440850f843250b842e508842d508042c507842b00011eb399c8e31f1c6ac0d4423d04881a30b246a90aa46a30aa069f026c6a502c40005e7176d1ab86ac1aa82a80cbd0d6008d100009188c00d98b6017530b0029335004df290305f5303719a601119d0015d1f0096d21a097e691002c00902590d1007d88700f53040009f2200b10d3008188900f93060035f2402a10d5008988b00fd3080041f2602a90e1017d89701193140065f3203090f101c58a701093240049f4202b14250c6544f10d943e10c942e10b942210b542010b141e10ac000747dcf5441d0e3399c8e31f1c35108f411f0b4401530ac3ba30943b90001cf430c0c2e30b0c283098c2230802cf0054c2b0f10c250f0c0007478c3030b8c2c30a0c263088c200a1432f4400024435802362d805d62300364cd40134c2c00a7d4c0dc7ca40c167400576698044486830b47c03015e702a85dc81a11a882c91aa41a3441802562f004d4cec0077d6404e675800e48800415e881621aac07a1a940b11a7c09b5db00b80478001047403104840051abc0009eac0039a4400b0024096434401f621c03d4c100027c8802c434c020622403e4c1800d7c900a84354022622c03f4c200107c980aa438405f625c0464c500197cc80c243c4071629c0424c900127d080ac438801d626008f4c5c01e7cd4216513c4365094319515440850f843250b842e508842d508042c507842b0001cee47ace67238c7c71ab035108f4122068c32f4400024435802362d805d62300364cd40134c2c00a7d4c0dc7ca40c167400576698044486830b47c03015e702a95dc82119a4400b0024096434401f621c03d4c100027c8802c434c020622403e4c1800d7c900a84354022622c03f4c200107c980aa,
0x101e035207ac6ad047d898088188c04a07bc0044e66006c8e508ce7ab000c7c904e5e1a0b687bf0cd07c10cd87c30ce47c50cf07c709f87b907a023d04e023b079543110bd4250c647cb0faa8c506500003528d41238c7ba0d581e80a21221003921d00d521100bd20100d19d701399d305559c7054d9b7047521f00e1f58001df540205f480169f3802019d5055933a011d336036532a053131a03e9f5600c02380051338059c237012520a00691fa00611ee005d1ec005930400099c001e59b001a99a401a59a201a1f2200b11ea0a0c3500018e66006c8e508ce7ab000ce650255e0904ede1e0f69e3a0f89e3e04f58ac0e3c7bc00447c50cf07c10cd87bf0cd07c709f87c904e47c30ce47b907a023d04e1455102145110dd44510d543510c545310e023b079543e10c942e10b942210b542010b141e10ac355105e8c506507cb0faa9df0fe000035048e31ee86ac0d5835207ac0060d4c0ad0d4402c7d480137c8c0024cd00bf4c140ba08e001408dc09962f008b621c050399801b2394233782413b78e02e078f813d0d54417513c436507842b08ec1e5a3141940000d411ee435608f01e80018353030c35100b1f5600c1f230009338036930502e8238005023702658bc022d88701407b800447c70cfc7c5119c7c311907c111887bf11807bd11787bb1171e3e0b99e3c0f91e090f20e66006c8e508cc7c904e4355105d45310e141e10ac23b07947cb0faa8c5065000034f435608f01a400447c70cf87c511987c3118c7c111847bf117c7bd11747bb116c7b911687c904e47cb0faa8c5065000034ec23c068c0af352c28135241f2351c1f135141f0350c1ef35041ee34fc1ed34f41ec34ec1eb3534439a31419400007c908f013900f530400098860411f2200b11ea0a0c350001835304e47c80a9c7c704e07bb0ab4e66006c8e508cce65025541e10ac355105e9df0fe28c50650000238c35608f413800d988d039130b00291f10111f2901e19a702454250c64000399c8e31f2435308f41390cbd0f101c50e1017d0d500890d300810d1007d8a70109897011988b00fd88900f988700f532400493140065308004130600353040009f42024df320249f260241f2402a5f2201219c100699b100619a5005d9a300599a100ad20b10311fb10251ef101d1ed10191eb01d811c000411f0979d0006fcc2e0ca978d086177d0851771083d76f083576d01e86aa04e012307a1106009510000910e200750d6008d8bc01358b60175898023d88c00d933b001d335004d31700791fd01fd30b0029f59010df5302b5f3502ad9b3036df2901e0352068c009025a691002ce66006c8e508cc12100167ab000d43e10c942e10b942210b542010b141e10ad455102144f10d943110bd4250c668c50650000238c7c70d5823d04e032f43c4071438405f4354022434c020629c042625c046622c03f622403e4c900124c500194c200104c1800d434401f7d080937cc80927c980907c900a9621c03d670401a66c40186694017668c0164c10002482c18c47ec18b47bc14447b41427c88048743c3be73fc3bb73cc24173c42cb668402b30b001547ac16330bc10f30ac13930a42d6309c2d53094138308c2d474940b90470001047c04130843245e8816204840051abc00030c40379eac0039a4400b0024096488400e675c04a435802362300364c2c00a7ca4078438801d626008f4c5c01e7cd40ab440002462d805d4cd40137d4c0ad441802562f004d4cec0077d640431ab41a4048c1e850f843250b842e508842d508042c507842b5154408513c43650c442f50943190000e67238c7c71aa835308f413800106a908306a3082576f00f11ec00599a202a5f25003530700f988800810d20cbd0d5008988b00fd3080041f2602419a5005d1ef013177008fd0f101c58a701093240049f42024d9c1006920b029178c08590e1017d89701193140065f3202499b100611fb019977c07a10d1007d88700f53040009f2201219a100ad1eb0a8c69f02206a1040c6ab037c6a703786a5021d79c034177e028d77202886af00027ab000e691002c00902591f101119a702451fd01fd9b3036d20100d19b701ad21100bd9c701b121b015d9d1047921d00d59d301b521f00e19d501790d6008d88c00d930b0029f2901e10e20075898023d3170079f3502ad10000918b60175335004df5302b510600958bc013533b001df59010c6ad069142010b142210b543e10c942e10b941e10ad455102144f10d943110bd4250c6545310e145110dd44510d543510c4000399c8e31f1c35308f412307a00041aa42a11a8c2a000017701ab86ac1aa86a61a906a01a7823f00106a90a946a30a900005e306ae1ab06aa1a986a41a8069e08580041aa42a21a8c160000177c1ab86ac1aa86a61a906a01a781e801219a100adf2300091eb00ed30500f576c02c9886007d0d00cbd0d308fd0d508590f107a10e106901220084c2e0cae7ab000e691002c00902590d6008d88c,
0x135248e31f207c60d4c237077402b47ac346668004830bc47a7c8c0025e881621a780044c140321ab419a1aac28e1aa435f1a9c35e1a9435d1a8c35c1a8435b621c0501abc0009eac003480403466dc06b484402f671c06c4874035674c06d487c038675405e488400e675c04a507842b5154408514c4385144437511443550d44310000e673528d49238c7c81ee435308dc1ef00c5cef00e411c0004c2e0d181230a8d1ea00ad9a00121f2300093050125e0904f10d107f811f0105107062110109290e307190d707157a20589e3f0301e39077de1b052de0f04646ad047c6ab0a3d8bc03998b60ae1898088188c04a012100146af00027ab000e691025130b0029f2901e13170079f3502ad20100d19b701ad21100bd9c701b1335004df5302b521d00d59d301b521f00e19d5017922100399d7012933b001df59010d41e10ad455102145310e145110dd44f10d944510d543510c543110bd4250c64000399cd4a35248e31f207bd0d4c2370778288482801a47e801847b801747b001647a802b670009366c0092669009066880a966800487d0c0127ccc0197c9c0107c9400d7c8c0024c942644c542624c241de4c1c1dd4c140321ab4293629c16f625c16c622c1696224124621c07b9eac003480403466dc06b484402f671c06c4874035674c06d487c038675405e488400e675c04a50f843250b842e508842d508042c507842b5154408514c4385144437511443550d44310000e6735288e31f207c50d4c237077432c78a00fb78602d97830248782824778202464c900124380182435010d434810b43400397d0809373f818b73c814473c014273b8031670401a0470001482c288048c2a330b834647e801847b801747b001647a802b66c0092669009066880a96680048047c0417ccc0197c9c0107c9400d7c8c0025e8816278fc0c04c542624c241de4c1c1dd4c140321ab42921aac36162f012d625c385622c3846224381621c0e104840051abc0009eac0039a44094480403466dc06b484402f671c06c4874035674c06d487c038675405e488400e675c04a4cec0077d6404350f843250b842e508842d508042c507842b5154408514c4385144437511443550d44310000e673528d49238c7c81f0435308dc1ee0cb1e1803dde280b71e0c0921e0a091de08091931400650f004dd0d404350d2042d0d000e5f320249d0e0631cf20511cf00509cee00c59b1006011c00051fb0a201230a8cc2e0d1920a00691ee005d1ec00591ea00ad9c0024d9a402419a202a59a0012011f0105f430049f270041f250035f2300097a20589e3f030132509913090779307077530500c86ad0a446ab0d818bc04b18a70e2988b0e0d8890e01887038012100146af00027ab000e691025120100d19b701ad21100bd9c701b121d00d59d301b521f00e19d5017922100399d7012933b001df59010d42e10b943e10c942210b542010b141e10ad455102145310e145110dd44510d543510c4000399cd4a35248e31f207bf0d4c23707b4031047000173bc039048c2a330b834647a802b66800487c8c0024c14049782413c43441fe047c041441c188440424a438c1c6435c1c55e8816278fc0c078e41df786c14b783c1191ab41fd1aac29062f012e62d82b962602af623016b04840051abc0009eac0039a440944c2c00a7ca40784c5c01e7cd40ab480403466dc06b484402f671c06c4cd40137d4c0ad4874035674c06d487c038675405e488400e675c04a4cec0077d64043507842b5154408514c4385144437513c436511443550d443150c442f50943190000e673528d49238c7c81f0c35308dc1ec00447b908847bf08887bd05c87bb06a18ad10798bb10802360050239036133900c132b0169f57030df49055035207ac7c709fc7c50cf47c30ce87c10cdde3c0b8de2e0924e66006c8e508cc7c904e423d04e07cb0fa823b079545310e144510d68c506500003528d43238c35607ac11d66d80347ce008048002884c68263488400e4874035484402f487c0381ab411f6270389675c04e674c155671c15367541561ef00117d600077d500817d2005a7d580301efc0e01eec0561ee40504ce80474cd80d94ca80d84ce00da62180ba08e001408dc049482801a47e801847b801747b00164c10002670007966c006a669006966880687c8802c47a82830d40006399801b23942339eac00339940951f2413978241c478b824978e83e378f02e378f81c91f0433708f41381f0c33a1f1433d1f1c27f50d4431515440851444375114435514c4381f2c3ea08ec1e550f843250b842e508842d508042c507842b0d54417a314194a77c3f80000d4a350c8e30d5835207ac0060d4c0ad0d4402c7d480137c8c0024cd00bf4c140ba08e001408dc09962f00b5621c0561ee81e878f813d78e02e0782413b399801b239423308f41380d54417513c436507842b08ec1e5a3141940000d4a35048e30d581e80050237052c23903d9317007930b0029f3502adf29,
0x101a11ea0a0c3500018353010df58001d33a07b46ad047c6ab0a3c6a711f86a511f58bc0398e66006c8e508cce6502546af00027ab000c7c904e423d04e1455102143e10c942e10b942210b542010b0355105e9df0fe28c5065000078fcd4a238c7bd0d581f108586a702cc6a501b86a100cc69f00706ab066578d029177d0199771013176f00f0c2d04e8122058dd240f1cc2f013e69007b06ad07bd221003920a00691fa00611ee005d1ec00599d701399c001e59b001a99a401a59a201a11ea0a0c3500018353010df58001d33a07b58bc07b8e66006c8e508cce6502546af00027ab000c7c904e5e3e04f87c3119423d04e07c511a07c70d01455102143e10c942e10b942210b542010b0355105e8c506529df0fe00003528d45238c7bc1ee87b80d581f000447c10a487bf0a447cb0fa80009ea8d4a1f207c61f107c21ef07ba1ee06ad07bc01408dc0c008e404708ec1e50001e3f62f533a08f01ed00447bb02d47b9022d8bd03002360050239011d33b001df5904b87c709f47c50cec7c30ce07c10cd47bf0ccc7bd0cc9e3e0720e66006c8e508cc7c904e423d04e07cb0fa823b07968c506500003528d3f238c35604b81ee1eec0561ee405000018bc621c7c81f187c41ef01dd08fc6a100cc69f0071771013176f00f0122058cc2f013e69007b06ad056c6ab07f06a707ec6a507e87ba00447b904b9221003920a00691fa00611ee005d1ec00599d701399c001e59b001a99a401a59a201a11ea0a0c3500018353010ce6502546af00027ab000c7c904e47bd0cc823d04e07bf0ccc7c10cd47c30ce07c50cec7c709f47cb0fa9455102143e10c942e10b942210b542010b0355105e8c506529df0fe00007d64d4a34fc8e30d5812e058c12300f0c2f11e576e007069e00106ad06686ab0a386a90d7c6a70d786a50d746a30d706a10d6c6af00000009ea922047b51eb3528d3f1f207b904b80111f142931f0c1fd1f042921efc2911ef411f1eec15b1ee419a1ab01ec488400e675c04e7d600074ce812c4c90012482801a4c5001947e80184c2001047b80174c1800d47b00164c100027d080ac67000797cc80c266c006a7c980aa66900697c900a866880687c8802c47a82830d400060d4c1dd1f1c1ea9a44094399801b23942339eac00339940951f2413908f41381f2c3ea515440850f843250b842e508842d508042c507842b0d54417a314194a77c3f80000d4a35248e30d5812d00447bb02d47b9022c7c304b87c104b47bf04b07bd03998bd07bc7c507b47c904e47c707a87cb0faa8c506500004ce93254c553094c1d305352423c04b032c78fc0c078a00fb78600f7783011878280f3782004908d801408e40849a4409408ec1e500018bd4ce93254c553094c1d305352423c07bc0111f0c12e1f0412d1efc12c1f2c3ea00018bc1f207c61f107bc1ee87b807b832c78a00fc78600f878300d478280d278200ba78fc04708e001408dc032629c16f625c16c622c1696224124621c07b9a4409408ec1e5000133a4c953154c253074c14d491f1423c07b40041a7c01c1a840331a9c0b31a9406e1aa402e1a8c0295e340a45df40665dc404c5dbc03c5db403b04881ec1aac02a5e8840a1abc00000027aa9a41220482d1fb47bd1ed47ac6ac07b01ec5a2032e047000130b81630484005047c0415e8840a00027aa9a41220482d1fb47bd1ed47ac6ac04881ec10f10f004dd0e006090d404350d2042d0d000e5107043dd0e0631cfe062dcf20511cf00509cee00c5d2502e40009a417a35a25220482d1fb47bd1ed47acc2f04741ec11fc11e0004c2e0a18123028811d01d9773037d76d01e86aa07791ea00ad9a00121f230009305059de0904f07c400446ad085d0d107f910706207b908850e307190d707147c308907c1088c7bf08887bd05c87bb06a11010929e3f011d8ad0531e1b02f5e0f03558bb0781e3902fc2380050237077533b001d221003933900c121f00e121d00d5335004d32b016921100bd20100d131700791fd01fd30b00291f10111f59010d9d70129f57030d9d501799d301b5f5302b5f4905519c701b19b701adf3502ad9b3036df2901e19a7024412100167ab000c7c904e669102507c707a941e10ac7cb0fa823b0795455102145310e145110dd44f10d944510d543510c543110bd4250c668c50650000399cd4a35248e30d4c23c077403173bc039047000130b8346047c041048c2a35e8816204840051abc00000027aa488121e487121048011eb43406ac1aa81de026c69e001176c01d86a111f011c0004c2e0d181230a8d1ea00ad9a0012011f0105f2300097a2058930500c86ad056c6ab07f06a90a346a707ec6a507e86a30a3188701587ba00447b907bc7bd07787c507747c107b87bf07b47c307b012100146af00027ab000d20100d19b701ad21100bd9c701b121d00d59d301b521f00e19d5017922100399d7012941e10ac7cb0fa9455102145310e145110dd44510d543510c4000399cd4a,
0x1513c436507842b0d54417a3141940001e0867458b70d5823c07e801408e40f908dc0494c5c01e4c100027cd41907c8802c0d400060d4c0db399801b239423308ec1e550c442f507842b0d54417a3141940001e0866cd8990d5823c07c40060d4406a0d4c09166c4018669804447ec06647c00a25df006e5dcc0871a900041a7c0881a9c1611a841031aa402e1a8c0295e700d05df80a35db403b048816330bc1ef1abc0009eac0030d5441750b842e5094319000122048691fc47ac8e31ab06aa0d581ef00e121e07bd9d5017921d00d59d301b521100bd20100d19c701b19b701ac352001835107c2691013d45310e145110dd44510d543510c4355105c000488121a47f11eb30bc8e31ab06aa0d581ef07b120a00691fa00611ee005d1ec00599c001e59b001a99a401a59a201a27ab000d43e10c942e10b942210b542010b00009a4122047ac8e31ab035107c0288482801a47e801847b801747b0016670007966c006a669006966880680d400060d4c091669804447c00b99eac00350f843250b842e508842d508042c0d5441750943190001220487921c486921048011fc47acc2f238c6ac1aa835607bc1ef1f0c1fd1ef411f00027aa35287c81f187c41ee87b81ab411f07bc7b906686ac02e46ab07c0c2e0cb66910f951ea00ad221003921f00e121d00d521b015d21100bd20100d11fd01fd1f101119a001219d701299d501799d301b59d104799c701b19b701ad9b3036d9a70244352001835100b1f23000930502e87c302287bd0224e66006c8e508ce7ab000ce630a087c904e5e0903287c70a007c50660d4602bcd3b068cd3f04b8d4107a0d4904b4d4307acd3d069023d04e0d4502647bb056d41e10ad455102145310e145110dd44f10d944510d543510c543110bd4250c64355105cd4d10e68c506529df0fe00006218d4a238c8e00d5819a02e41230a8c6af00000009ea9220487921c486921048011fc47c11eb30bc6ac1aa80b900447c10d847bf0d807b90a387bd02247c302287cb0fa80009ea988635287c81f187c41ee86ab07c02c91aa42111a8c1a15dcc30073d01bc43581fe44041c2438c1bf747c30a740425d5e702a85df81a21a940b11a7c09b441c10f5db007674940b90470001047c04143401de5e8816204840051abc0009a443e500027aa488121e487121a484120047f11f047acc2f1ab06aa04880b907c51ea00ad22100399a001219d70128352001835100b1f23000930502e812307c06ad056c6ab07f06a90a346a707ec6a507e86a30a318870158e66006c8e508ce7ab000c7c904e5e090328d4602bcd3b068cd3f04b8d4107a0d4904b4d4307acd3d069023d04e0d45026541e10ad4551020355105cd4d10e68c5065000035288e31eec356056c01408e40ba08dc03208ec1e50001e08621930508f00ba034121b015d79d02219d1047869e001035200186a10a7c35101a176e07519a300591ed07c06af00027ab000d44f10d8355105d42010b0000238c6ac1aa86a81a986a41a88356048c1f001fd9b3036d1fc028c352001977f040c35101a46a000119a5005c69f00711ef07c176f00f06af00027ab000d43110bc355105d42210b400047b48e31ab06aa1aa06a61a906a20d5812307c009b1a780045db00761a8447b047000130b816304840051a8c28c1a941fa1a9c1fb1aa428d047c0415e881621abc0001ab415b1aac1fc00027aa48811eb3528d471f207bb04881f108fc6a100cc69f0071771013176f00f000047bd1ed1ab86ac1aa86a61a9012307c0288488400e482801a47e801847b801747b0016487c0384874035484402f4804034675c04e670007966c006a669006966880686754156674c155671c15366dc11d47a82830d400067d580307d500817d2005a7ce00800d4c0434ce00da4cd80d94ca80d84c680fa7d6000708e00144ce81ed08dc0991ab415b62f00b5621c0561ee81f01ee42461ef41f178f813e78f02e478e82e178b82df78782db399801b23942339eac00339940951f2413908f4138515440850f843250b842e508842d508042c514c4385144437511443550d44310d5441708ec1e5a77c3f8a3141940000d4a35148e30d580990a21221003920a00691fa00611ee005d1ec005921f00e121d00d521100bd20100d19d701399c001e59b001a99a401a59a201a19d505599d305559c7054d9b704751ea0a0c3500019f5600c1f540205f480169f380200353010d3380369336036532a036131a03e9f58001c238005133a07b423702646ad06698bc022d8870140e66006c8e508ce7ab000ce6502547c904e423d04e1e1e0b6de2e0b7de3a0b85e3c0b91e3e04f9455102143e10c942e10b942210b542010b145310e145110dd44510d543510c4355105c23b07969df0fe28c506500003528d45238c7b90d5824608fc6a100cc69f0071771013176f00f0122058cc2f013e69007b1221003920a00691fa00611ee005d1ec00599d701399c001e59b001a99a401a59a2,
0x10d5c1e202b544f10d80007d4c35302b411e513c43600019d10d4c11e037144f10d80007d4d9d10d440dc055144510d40007d24353055006c511443500019c70d4c06c054d44510d40007d259c70d4415310a144210d00006714357086842751084340001f466710353086442651084340001f460d44215109144010cc000670c357084826650f843200019c10d5c210024d43e10c80007d099c00d4c09302b143e10c80007d0835102b007950f843200019c00d44079078543510c40007ce4353078406b50d443100019b70d4c06b047543510c40007ce59b70d4411d108d43210c000066d4357083831850c442f00019b20d5c1fc02ad43110bc0007cd435302ac0db50c442f00019b30d4c0db064143110bc0007cd59b30d44190099542e10b800066c4357079409250b842e0001f3266c035302480c250b842e0001f320d440c201a942e10b800066c035101a8152509431900019a60d5c15201e14250c640007ca435301e0091509431900019a70d4c09103054250c640007ca59a70d440c1054542210b400066943570544090508842d0001f26669035302400aa508842d0001f260d440aa01a542210b4000669035101a4150508042c00019a30d5c15002a542010b00007c919a20d4c0a902a142010b00007c9035102a0068508042c00019a20d44068053d41e10ac0006684357053c048507842b0001f226680353012002c507842b0001f220d4402c029d41e10ac0006680351029c0af35344390000d4a3520d463510d423500d3e34f0d3a02bc097239c42200008e423888e023788dc23688d823588d4234809700447cb0fa80001f207c61f107c21f007be1ef07ba1ee00110018355105c0000d583520d40006005023b079400008f023808d801400d12000f6d9b70475e1e1069f38020143510c4000627131b399cd4b238c35108e41fa01111f001499a70305e0e0469f2800294250c64000623130b399cd4b238c35108e41f10cc1304045d32407a13080669306059d314056d8bd0210238005023704b933b001d33900c13370205335004d32b016931b0201317007930b0029f59010df57030df55078df5302b5f490551f390785f3502adf2901e0e630a087c904e51ea00e823b0795455102145310e145110dd44f10d944510d543510c543110bd4250c669df0fe00007824e67352c8e323807c60d4c23c07ac01a482c074670009378a40be7d0c01250f84320001324399cd4b238c35308e41e8005d1ef01159a40241e0d0299f27004142210b40004c20e67352c8e30d4c239066801647b404066880a9782c0a57c9400d508042c0001306399cd4b238c35308e416700611fb014d9b00249e19020df33006542e10b80004c50e67352c8e30d4c239056c02130b8346048c1dd438830f441809c1ab01ec5e8840a482819a47b816747b015b47e812e47c4044669c09147f407f66cc0db486c057674411e9a443e59eac003480403466dc06b484402f671c06c4874035674c06d488400e675c04a487c038675405e514c43851544085144437511443550d4431513c43650c442f509431900011eb399cd4b238c35308dc12e0cbd0d608490f108650e108550d508410d3083910008690d102c9772028978d029177d0199771013176f00f179c034176d00ec0090a280009a4121a482d1fb47c11ef47b51eb441d0e31ab412307740127d080934c940fb670401a78a406550f8432000120a399cd4b238c35308dc19a0041f26024130904619a5005de0d016542210b400047b8e67352c8e30d4c237059c00d4c1c0f37c900a9782c058668c016508042c00011ec399cd4b238c35308dc15b0065f32024931503dd9b10061e19018d42e10b800047e8e67352c8e30d4c23704b81671eec0561ee405062180ba4c100027c880480d48283668402b47ac0cb507842b0001e08399ce64352c8e31f1823c04b41dd1ef40e662f41fb675800e48801ef486c05767441fa62d822047f407f66cc1f162601fd1aac1fc47a81671ab411f1f040e11efc0e01ee4050621819a1eec15b1f141981f1c28078240ca35180af351409934fc12e352412d350c1eb35041e8399801b23942339eac00339940951f2413934ec1a334f41a408f4138a3141943534439a77c3f80000d4a238c8e00d5809900447c30ae47bd0ae07cb0fa800062d87c81f187c41f007be1ee87b808800111f0c2af1ef42201f2c3ea00018981f207c61f107c01ef87ba1ee01fd00447c30a407bd0a3c7cb0fa80009ea8d4a1f207c61f107c01ef87ba1ee06ab07f01674c100024ce40307c880487d5c0c30d48283668402b1f24139507842b514c4380001e0847a8e6739908e31f187ba1ee023c059c01408e408408dc0494cec0074c100027d6404e7c8802c0d400060d4c04a399801b239423308ec1e55154408507842b0d54417a3141940001e08675d8bd0d5823c07ec01408e414e08dc0494cd40134c100027d4c0dc7c8802c0d400060d4c11e399801b239423308ec1e5,
0x1399cd4b238c35108dc17108586a702cc6a501b86a100cc69f00706ab066578d029177d0199771013176f00f0c2d04e8122058dd240f1cc2f013e69007c06af00027ab000d1ec00599a201a11ee005d9a401a51fa00619b001a920a00699c001e400048811eb238c6ac0d441560139f58001d9d6003933a07b522001d400078fd8bd399cd4b238c35108f014c07b87bd039800062f07c81f187c41ee87b803980077d6404e4ce8047675800e78f8054488011d0d400060d4c1eb782012d399801b2394233399409508f4138352809900008e323807c60d58239047401530b439030bc04f30ac27c30a427b309c1e9309427a308c27930842785e8c02a9a401f01aa81ef1ab415547f407f66cc1907cd001e4c5814c486c05767440dc7d480134cd011d30c40379eac0031f2413947a803a47b0016668806847b8017669006947e801866c006a482801a670007947c41530d400060d4c1eb782012d399801b2394233399409508f413835280990001220238c8e01f1835608e411d027110707757a210290e2085c1220084c2e0cae691055c0009ea9220486920b47f11fb47c11ef47b51eb1ab41550029f29030530a03559a60111e0e033000047c4e67352c8e30d44239054c1dd441809c438821704880215e8840a30b832d352432c1ab02889a443e54874035484402f674c155671c153480418547c40cc7d500817d2005a787c0fa783c0d54cd83144ca814c4c6c1fa4c2c1f162e039462b02b562742b1623416a1f001fd1efc2ae47f40cd62640f9786c0bd9eac003398c26447a803a782804047b00166688068783004547b80176690069786005347e801866c006a78a0074482801a67000791ee41711f141a962e831778f42e5487c03867541567d580304ce017278fc0751eec2b762d827e486c05767440dc7d480134cd011d0001e094c59220399cd4b238c8e01f207c60d4423905301dd441809c438821704880215e8840a30b832d352432c1ab02889a443e5484402f480403447c40444874186671c15366dc11d47f40cd669c0c178ec0d97d2005a7ce0080786c0bd7ca000a4cdc1944ca814c4c682634c5c27d4c280f662e42ba62b038e6270388626406f623021d1ee82201f043921efc391486c0b762dc14e78e40bf9eac003398c26447a803a782804047b00166688068783004547b80176690069786005347e801866c006a78a0074482801a67000791ee41711f141a962e831778f42e5487c03867541567d580304ce017278fc0750001e094cd1220399cd4b238c8e01f207c60d4423904741dd441809c438821704880215e8840a30b832d352432c1ab02889a443e54874035484402f480403447f407f47c4044674c155486c0b7671c15366dc11d66cc190669c0c178fc0757d5008178e40bf7d2005a7ce00807cd001e7ca000a488400e4cd83144cd427e4ca814c4c682634c580f94c280f6675c04e62e039362dc07d62b022162703876260386623021c7d600071ee00114ce80841f1412f62f02661f0c2241f042231efc2221ef41721eec1a8487c18762ec1e078f40da9eac003398c26447a803a782804047b00166688068783004547b80176690069786005347e801866c006a78a0074482801a67000790001e094ce0e67352c8e323807c81f1835108e4172003922001d59d70139e3e063df58001d33a0cc133509f931709f532b0999337065131b07e930b07c58b90aed8b706998ad0ad989d0ac989901c188d038c7c407b87b9022ce6309913040009f2200b13060035f2402a13080041f2602a93140065f3203093240049f4202b07bb06a07bd05c98bb078000062f1338399cd4b238c8e01f207c60d442390998057486808d67440dc78e00fd7d4801300018b64cd4e67352c8e30d4423909f807f47f006466cc19078680d77cd001e00018984c5ce67352c8e30d4423909f402f48403e0671c15378b841f7d2005a00018ac4cace67352c8e30d44239099803548702e2674c15578e83157d5008100018b84cdce67352c8e30d44239065001ba3141940000e66239001b07ce9df0fe000039948e507cc341a77c3f80000e63239426502569df0fe000039948e30d580950a0a9df0fe0000398c8e309901f2a3141940000d491f241f207aa8c5065000035247c708f01ea0a028c50650000351c7c70988340a3141940000d451f1c25e09fe8c50650000350c7c7097427ea3141940000d411f1c24a09f68c5065000034fc7c7092433fa3141940000d3d1f1c2480cfa8c5065000034ec7c7091c198a3141940000d471f1423c0660191515440800019d60d5c191010d45510200007d64353010c04a515440800019d70d4c04a013945510200007d659d70d4404e030d45310e00007d5c353030c05e514c43800019d50d4c05e055945310e00007d5d9d50d4415610a545110dc000674835709181e351444370001f550d4c1e301b545110dc000674c35301b415551444370001f55674c35105541e2513c43600019d0,
0x10d4c00e000411f026811d048c12100140009ea9cf5486d1fa47c51ee47b11ea30b8c26048802b0cbd0f101c50e1017d0d500890d3008110000910e200750d6008d10600950d1007c009025a691002c00062f58b76299899625988d622988862187c708f401a04f10d1007cd480d387c60d287c90411e08032ce66006c8e508cc7bb0ab4000668188647acd4b0d5823d00601ff62f41ed399418978f80544880017398c2f14418016482806547e806347b805947b005847a803a78a00fb78600f7783011878280f36218032782004908d801408e400e1f241394c2c00a7ca40784c5c01e7cd40ab4c6c0807ce41e14cac05a7d241544cd40137d4c0ad4cdc0817d541e34ce40307d5c0c34cec0077d640434c100020001f234ca53254c553094c1ce67352c8e2238035308f000e08586a702cc6a501b86a100cc69f00706ab066578d029177d0199771013176f00f0c2d04e8122058dd240f1cc2f013e69007b06ad005c6af00027ab012c000621d3344c5930a488120b47ed1ef47b51eb352c7c808dc01700447c305ac7bd04a188d0465e0e03311f0055521b02dd1fd0335e39077de1b052d8b6088189807f47c702d10d102c976d00ec1220084c2e0cae7ab012c7b901407bb01587bf03807c103847c501ec000621d3344c5930a488120b47ed1ef47b51eb352c7c81ab4237005c09c5e8840a1ab01ec488405478fc1ed62f00e69a441921f1c1d2001c0cf9eac04b1f2413947a803a78200491ee40501eec0561f1407b621803247b005878280f347b8059783011847e806378600f7482806578a00fb000133a4ca53254c553094c1d3054418d4b08f02370058016441c10f434003974941db73b80b80478001048c0a204740765dcc0df5db407a1aa80b91ab4217438c01730b834947a800e487c1874874186486c0b748441c7480418547f40cd47c40cc488405478f40da78ec0d978e40bf78bc0d8787c0fa786c0bd783c0d578fc04762f408404840059eac04b4c2c00a7ca40784c5c01e7cd40ab4c6c0807ce41e14cac05a7d241544cd40137d4c0ad4cdc0817d541e34ce40307d5c0c34cec0077d640434c100020001f234ca53254c553094c1ce67352c8e2238035308f023900383071f1c16e398c2ed1f24139352412c62640f90001f344ce93384cd93344ca93254c693164c5530a4c253074c150e3238023c08e401707f910107090d706f1d1f097dcf5096c11e000411d01d8123066576d01e86aa02e46ad085c12100166910f94c2d01cdcee03240009ea9220487921c486921048011fc47c11eb44190e24344c2f00581fe435c2eb441c2f144043f3438c2ed9a4431a39881ff434021b782403a39941ca0001f587d49f347ca1f2362f133a4ce13364cd132a4ca53254c693164c5530a4c253074c151ea352c8e2238023c00380027c880484c1421b782403a668402b47ac0ed164410243441fe1ab42175a202f344041a7438c16e435c1a5441c10862dc14e62640f962340f662f40844c901e84c2019a4c181674c5015b08e001408dc0174cec007488400e4ce4030487c03848740354cd4013484402f48040344c5c01e47f407f4c2c00a7d64043675c04a7d5c0c3675405e674c06d7d4c0ad671c06c66dc06b7cd40ab66cc0db7ca40780d480060d440169a4400b1f18044352809908f41389eac003399801b239423300008e32380356000c0170000e67352c8e30d4c237005c0024c140497c88048782403a668402b47ac12e0000e67352c8e30d4c237005c01408e404708dc1d24cec007441c1087d6404e62f414c675800e78f805448800164ca024c4c900124c500194c200104c1800d4c100027d182157d080ac7cc80c27c980aa7c900a87c8802c0000e67352c8e31f1c35108f00160058238005023700c988702d10d102c976d00ec1220084c2e0cac6ac055a7ab000d1ea00ad9a0029d3040009f2200b00004880e67352c8e31f1c35108f0016004d33402fdf530371e3802dd9d0015d21a00580004880e67352c8e31f1c35108e401609f531602f58990075e1a03350e307751fc05541220084c2e0cad10602706ac05597a2102a7ab000d1ea00ad9a0029d1ec00599a201a11ee005d9a401a51fa00619b001aa691002d20a00699c001e51f1054c000488121a399cd4b238c7c70d4423900580111f0c16b1ef4128623404447c0155486c17247f41711ab0156488405478fc14c62f00e662601fd62d82201f1407b1f040e11efc0e01eec0561ee4050621803208d801408e411d482801a47e801847b801747b00164c10002670007966c006a669006966880687c8802c0d400060d4c1eb47a803a782012d399801b23942339eac00339940951f2413908f4138352809900008e323807c60d58044004d334077df530371e3802dd9d0015c00062dd21b399cd4b238c35108dc1720029f29030530a04659a60111e0e033000062351f1399cd4b238c35108dc0440079f350641316052d9b201fde1a033400062651fd,
0x1488405447a803a08e408478fc1ed78201fb62f00e61f1c0161f1407b1eec0561ee4050621801a1f2413908f40184cd40137d4c0dc67400344c5c01e7cd402f4c2c00a7ca40c166982844cec0074ca024c4c900124c500194c200104c1800d4c10002236c13223641312354130234c1097d6404e237c0c87d182157d080ac7cc80c27c980aa7c900a87c8802c66800a7675822e0d400060d4c00e399801b2394233238c0030000d4b2380356003803a47ac0177820049488405478fc0c047b8059783011847b005878280f362f0108482806547e8063441801678a00fb78600f708d801408e403843400b41f24139621801a000133a4cd13294c953164c5530a4c253074c14d4b1f1c23c00581fe44041a7438c16e435c1a5441c10862dc14e62640f962340f662f40849a4400b000133a4cd13164c290d11f1c23900e0001047c1d8047403173f81bd73bc03930b8163048c05747b8044438016d62580f8786406347ec03847b005878280d26224168434c2f01ab43315a202f3434401f44041a7441c1089a4400b1f180e61f1401a486c0b747f40cd47c40cc48840541eec0b51ee408b78e40bf786c0bd783c0d562dc14e78fc04762f408447a803a08e001478200ba08dc03204840051abc0009eac04b1f2413900018864ce93344c953164c5530a4c253074c14d4b08f001a00106a5021c6a70dc86a100cc69f00706a900b86a300a46ab00a9772028977c0765771013176f00f176d00ed7a2015400048811fa47c11ef47b51eb1ab86ac048c05700106a10dc46a7057c6a5068069f00706a900b86a300a46ab00a977c0765770075576f00f176d00ed7a2015412201110d4049988a0351e0d01646af00027ab012c0004c2522047e91ee47b51eb4340d4b1f1c6ac08e404400106a1040c6a7057c6a501b869f00706a900b86a300a46ab00a977e028d770075577d019976f00f176d00ed7a2015412201110d4049988a0351e0d01651ef00e06af00027ab012c0004c9530948811fc47ed1f047b51eb4340d4b1f1c6ac08e4038000411f03c011d00c5cf203a5cef00e4c2e058c12100140009ea922047b91eb43550d00488044000411f0c2011d00c5d0e0701cef00e4c2e058c12300d50f005c18a603f1e29019520b07b012100146af00027ab012e691002c0004c9522047ed1f047bd1ed47ad0d0352c7c71ab023900e00041a9c0de1a9406e1a840331a7c01c1aa402e1a8c0291aac02a5dc80a25df40665dc404c5dbc03c5db403b5e88055000122047ed1f047bd1ed47ac6ae1ab012300d42161a9c0b31a9406e1a840331a7c01c1aac1995e340a45df40665dc404c5dbc03c30b413a048816374903c730bc04f9a401ec1ab4155482806547e806347b805947b005878a00fc78600f878300d478280d2629c16f625c16c622c16962241241abc0009eac04b00013254c553094c1d22048691fc47c11eb352c7c508e401a0d2c7c700687c900618b60175898023c7b903887c5038c7c105a98a70109897011988b00fd88900f988700f58bc013588c00d87bb0ab47bf09867ab012d3040009f2200b13060035f2402a13080041f2602a93140065f3203093240049f4202b133b001df59013930b0029f2903059a60a113170079f3500bd335004df5303719d000d08df03219d608b88e3000ce66006c8e508cc8d304248d504c08d904c48db04c99a0029c35000183530038000352c8e00d5823d00600b030b802b486812b47f02b0441801873d0086309c2891ab43431f1c34e488022547c00e4482c12a47ec12947bc12747b412547ac104048c15a35241f204840051abc000621c03d4c10002622403e4c1800d622c03f4c20010625c0464c50019629c0424c9001200027aa7d0df337c9df257c8d8bd62dd8996234e6723807c908f4018025c8dd0e9c8d70e9800067408e423888e023788da23608d423480340e808dc025d9b306408d708c08df03208d304248d504c08d904c48db04c99a0029ce590945f5901399d608b8e66006c0007cd48e423888e00d4835100bc43c5a202f343803ef43c03f243503ed43483ec43403eb9a441923988271001c0cf00027aa7d0df337c9df257c8d22148291fa47b91ec47a910635208e01f1812200602eb3988271435810e441c0b030b802b73d0086309c2891ab43434880225486812b47f02b047c00e4482c12a47ec12947bc12747b4125048c15a35241f21f202871f1c01a47ac018629c042625c046622c03f622403e621c03d62f004d62e80fe62d805d626008f62300361eec2ad08f000e4ca024c4c900124c500194c200104c1800d4c100027d182197d080937cc80927c980907c900a97c8804867142c067042be66c42bc6694228668c226668417523782844cec0074ce40304cd4013236c1af4c5c01e23641ad4c2c00a23541ab234c1aa7d640437d5c0c37d4c0ad671c06c7cd40ab66cc0db7ca4078669c091399801b2394233238c00304840051abc0009eac04b0000d4b2380356,
0x10d90b0d0c80b0b0c7cb0909a8b0709a4007003cb1500980009a410d64344b12163400801100282c442382c3c1b22c341b16f6c3f76f500ea000800c00141cf2c2c1972c241962c1c195596015d001c00f2c54026000269043590d12c485890020034073c00409ccb090c716580d88007003c0009a410d64344587002002c00a0b1108e0b0f0b09bdb0be1bd60958b0d0c7800409d0b0b0c74b0909a0b07099d6550804007003cb150098b1300600009a410d6434d0d1162c0080068009163c203162415d16142971634202162c201161c19c59641cf5950256001000c000c0ea6f5c17f6f5417e001c00f164c0081644017000269043590d34344b1300200180564b1209bc0009a40591002001700d988d008d30b00290d70185f2901e19a702443520018351029d9a102310d1007d88700f53040008e66006c8e508cdf2205988e0000c0001f1c35608f400e0564b1209bc5900024585017858f016858d012058900d05870c190d5008988b00fd3080041f26000c58b00e10d300810e2007510600950d6008c009025988900f9898023d8bc013588c00d823c07a8d4802bc5930020007003cd470988d450978d430974d410928d3f0924d3d0920d3b091e691002c7c600693060035f24011130b0029f29005d33b001df5900b13170079f350060d4b0038e66006c8e508cc0002380356000c0282c442352c2c3b12c341b42c3c3b32c242c52c4c1356f5c3f56f681ce6f982fb702818a000800c00141cc2c1c1585950121001c00f2c540260002690441d0e3435d0d21614008017818a702c135000800c2c4802800141cc2c4426e2c3c26d2c3426c2c2c26b2c241e72c1c1e65950100001c00f2c540260002690441d0d2163c00801680282c442352c4c1b66f5c2f46f682f9001000c000c1cd2c3c3212c343202c2c31f2c2426a2c1c2695964101001c00f2c540260002690435d0d2163400801200282c441b32c3c1b22c341b12c4c1356f642f66f500ea702818a000800c00141cc2c2c19743403092c241962c1c195595819e59500ff001c00f2c540260002690441d0d743510d2162400800d02282378034236c1af23641ad23541ab234c1aa6690090674411e671c06c66cc0db669c0910d480060d440aa2394233238c0030001f262380356000c0282c442352c4c1b62c3c1b56f5c2f46f682f9001000c000c1cd2c3431e2c2c31d2c242682c1c26759640dd001c00f2c540260002690435d0d2162c00800e0009163c10016240ff1614121162c0dd1634363161c19f59540eb59600ec59901d1002000c000c2ef43482d778280d2001411316441025a202f32c54026164c008001c00f438c1c6435c1c5441c1889a4409435200af351c1986224124351413e350c1c9350413d34fc1c81f100e61eec0b51ee408b786c0bd783c0d578fc04762f408408e001a34f41a434ec1a31f2413908f4038352c00e4c5c01e7cd40184cec0074c2c00a7ca40177d6402c4c1800d399801b23942337c9004400008e01f1835600682262378034236c1af23641ad23541ab234c1aa66880a9674411e671c06c66cc0db669c0910d480060d440a82394233238c0030001f24238035601100060d440a80d4c0c37c9400d7d580304c1c03e4ce00fe622002f1f140e31f0416a62ec2871f2447262300361eec2ad1efc261352c00e4c2c00a399801b23942337ca40177d6402c00008e01f1835608f40380d2c7b9038800062207c81f187c41f007be1ee802f0068236005133b001ce66006c8e508cdf5900b000023807c60d5823c08e001a01399d608b83500018353010ce66006c8e508cc8e3000c0007d648e00d5802c02bcd450610d3f060de0f046588c0058d470328d430710d4104ecd4904b188600c9e08012532400493140065308004130600353040009f4202b1f320309f2602a9f2402a1f2200b03500018353006930b0029f29005df59072ce66006c8e508cc8e3000cd4b00387c904e4d3b068cd3d06900004ce88e01f1835608f0237006828848282ee47e82ec47b82ea47b02e9487c24f487424e484424d480424b488418947a81ca1ab411f39902551f1407b1eec0561ee40509eac1e462180324c100027d080937cc80927c980907c900a97c8804867042be66c42bc6694228668c22666841754ce40304cdc08123780344cac05a236c1af4c6c08023641ad23541ab234c1aa7d5c0c37d541e3674411e7d24154671c06c7ce41e166cc0db669c0917d641cb399801b000133a35288e423888e01f207c60d4c23700680060d4402f0d4c0ab2394233238c0030001f3523803560060284234c109237c0c8669c0c166800a7236c2322364231235422f675822e0d400060d4c078399801b2394233238c003395c250396c25239742530001f587ca48e00d5801700447c305ac7bd04a07b901407bb01587bf03807c103847c501ec00062318871f207c60058017482806547e806347b805947b005878a00fb78600f7783011878280f308d8014,
0x10041f2602a93060035f2402a13240049f4202b13140064e66006c8e508cdf320308350001835302459a601848e0000c000623133a435d0d10d5802c0024587067458f040058903fc5850484591081058d040458b0375657044965503ad65803b0008006059300200009a410d643550d3434401a01859a703050d60068350001835301e08e0000c0007ca4356005c0981634206162c205164429d163c10016240ff5a2408e59cc140598c13f5a0814159540eb0020017440406267440dc7d480134cd005d62dc12b486c02b30bc044488022562f004d4cec0077d6404e67580514418034309c0a173d0086482c12a47ec12947bc12747b412547c00e447ac104048c15a1f2002f1f140e31f040c46230036629c042625c046622c03f622403e4c2c00a4c9001243c017d4c50019438017c4c2001043501334c1800d4348060434008c7ca40c17d080ac67000797cc80c266c006a7c980aa66900697c900a8668806866800a70d400060d4c0916698061435802c1f1c00e621c03d1eec2ad1efc261164c0089eac0279a4402d4c10002399801b23942337c881662380003000035608f400e08fc6a100cc69f00706a703786a5021c6ab00a977103bd76f045177203c57a2105411c000411f0209cf203a5cf00431cee032412100146af00006ad0d0c0009ea922147c51ee47b11ea43550d34344c2f048804410f16880bcc0009a4110643c50e143550d3434403408ecb1000a1c051004b0b065d682081c588002458d066c58b05705870a54b0f06c8b0d06c4b0908d058509c96520441bd403a8b0709c00020030005011058f0168b1300d0007003c5930020b150098591005c0009a41100434d0d1002001708d0b0800a1bd40950b07056165304805840024587011058d0da858b0da4589081cb1108ecb0f0b20b0d0b1cb0b0b196830bfdc0510085930020b150098591005c58f01680009a411004344b12002000501100282c2431c2c1c31b2c540262c2c2c62c342c72c3c2c82c4423b00026907010b12161c0080110009163c36b162420716141201634202162c201161c19c5a0c2ff59482545950256001000c000c0ea6f5c17f6f5417e001c00f164c0081644017000269044010d34344b13002003400acc2f0438c270285cf4021920b04a91fb04a51ef049d8a70109897011988b00fd324004931400653080041f42024df320249f2602419c105f59b105f19a504cd0f10bf10e10be90d50bd5bf508e9be508e5bd908dcb1200a0b1104d0b0f08f8b0d08f4b0b0600b0908f0b0706ddc0b0338002003000900b11ed049588900f93060035f2402a59a3018121a04ad1f003911eb041012305690d30bc07c80ba0005044d0d107f96880bcd8ba03f98b6017588c00d9107014533900c1335004d10101890e301c930b00299d70129f57030df5302b59d104799b3036df2901e035200183510068007003cb15009a7ab009e69100b47bb0ab588700f53040008e66006c8e508cdf2205988e0000c7c70038000435835608f402c00acc2f0438c270285cf4021920b04a91fb04a51ef049d8a70109897011988b00fd324004931400653080041f42024df320249f2602419c105f59b105f19a504cd0f105010e104fd0d504496720a6d6620a656560a5858e002458900b05850488587067058d040458b03756820505654095d65803b059300227ab009c591040812305691eb041188700f51f0039188c00d930b0029f2901e121a04ad8b60175335004df5302b51ed04947c80ba13040009f2205987c700387bb0ab58ba03f933900c1f57030d88900f93060034e66006c8e508cdf2402a59a301810d30bc16880bcd0d107f910101899d1047a69100b50e301c99b3036d10701459d70128352001835100688e0000c000435835608f400900b002b30bc10e309c0a173d0086482c12a47ec12947bc127629c042625c046622c03f4c900124c500194c200107d080937cc80927c98090670417d66c417c669413343c4140438413f435411259c829a5988298595819e9eac027048c15a47ac104621c03d47c00e462300364c2c00a7ca4078486812b62d805d4cd40137d4c0ad47b41251f202e84c100027c881661f1c00e1eec2ad62e80fe4ce40307d5c0c3622403e4c1800d399801b23942337c900a9668c060434c2f05a202f343441fe4404062674411e9a4402d438c07266cc0db441c051675c04a0d480060d4401a238000300010d6162435608f400900b0009161c19d163c10016240ff161412116442041634101162c0dd595c11259540eb59600ec002001843501334348060434008c6690069668806866800a7164c0089a4402d00010d62384351006827200141cf2c1c15859602971610009163c05a16340441624034161c02c162c01a2c4c0181644017001c00f164c008000269043590d3434400800600282c4426e2c3c26d2c3426c2c2c26b2c241e72c1c1e62c5402600026902c4858f002005a08e0b1000a1bdb0be0b0f0c84004,
0x11f1c0b41f1407b1f040e11efc0e01eec0561ee4050626414b621803208d801408e40bd78680cd47f00a35dfc1031a800041a9c15f1a941a01a7c36e1aa402e1a8c0291aac02a5dc01d55db403b5e88055048801a1ab40163528255488401247bc00a3994019238c07e47a8007668408c43441fe441c05144040624c5c01e438c072435c061675c04a674411e7cd40ab66cc0db669c0910d480060d44068668c060434c0101f2413908f400e1abc0004c100029eac0277c881669a4402d2380003399801b2394233000035600080af352413c351c0ca352c03a782021b4c100027c8816634ec1a334f41a408f400e4ce4030399801b23942337d5c0c343441fe438c07266cc0db9a4402d435c061669c0914404062674411e441c051675c04a0d480060d44068668c0602380003434c01034fc1c8350413d350c1c9351413e78fc00700011ea0d5800702dd21a0341e3902fd79d0220238005069e001023703cc6a7082c6a508286a100cde0b016176e075177101311ed00286af000023d0039335004df5302b53060034e66006c8e508cdf2402a4d4a09567ab009ce6500646ab00a97a201546a300a46a900b976d00ec12200686ad005922100488e301f99a102310d107f90e301c99b3036e69100b50d701859a7024510101899d1047910701459d70128352001835101a19a301808e0000d0d3004000047bd1eb0d5800a01557a302701220084c2e0cae7ab009e69100b510701459d70128352001835101a19a301808e0000d0d3004000048806ad0d5801600d11f10331e0f046588c00587c702d188600c823600502390d24c2f00b069f00706ab00a9771013176f00f17a2015412200693040009f2205986af00007c904e423d003930b0028e66006c8e508cdf29005d2210048d4a09548e301f99a102310d107f90e301c99b3036d0d701859a7024510101899d1047910701459d70128352001835101a19a301810d300427ab009e69100b48e0000ce65006400047bd1ed47ac6ac0d5800a015d1fb00d400048811f047bd1ed47ac6ae1ab012300d023f1a9c1f61a941f530a43c1309c2d074543c274041361abc0009eac0279a4402d438c07266cc0db43dc3a5671c06c0d480060d44068668c0602380003434c0101a84033000177030bc6ac1aa869e0d5812300b01621aac07a5e8c0415db00b80478001047403173bc03930b816304840051abc0009eac0274884012238c07e668408c43441fe438c07266cc0db9a4402d435c061669c0914404062674411e441c051675c04a0d480060d44068668c0602380003434c01000011eb1ab0356048801a000411f02e011d00c576d01e9cef00e46aa0778c2e058c6ad0d0d21f093d21d09392110935201092c123059412100167ab009df390785f490551f55078df57030d22100488e301f99a102310d107f90e301c99b3036e69100b50d701859a7024510101899d1047910701459d70128352001835101a19a301808e0000d0d3004000047ace650d580190954d4b0150e6506267ab009e69100b5f59010c352001835101a19a301808e0000d0d30041e3f001c00048848e20d5801203987c702d07c501ed88600c87bb02d47b9022c23600518bd07b4239011d3040009f2205987c904e423d003933b001ce66006c8e508cdf59010d0d107f90e301c99b3036e69100b50d701859a7024510101899d1047910701459d70128352001835101a19a301808e0000d0d3004000078fc356001c012441c0514404062675c04a674411e0d480060d440a7668408c43440109a4402d238000300010d30d580100bcd6890bc00009a4110644010d3434001207f9107014510101890e301c90d701859d701299d104799b3036d9a70244352001835101a59a504cd0d5004269100b48e0000c000434d0d10d5801004207c603998bd07b5e3e015122007b06ad00d920a01951fa018d1ee01651ec01611ea00e8d4a02bcd450610d3f060c7bb01587b90140d470328d430710d4104ede0f0465e2803ede1803dde0c0461e0a03cd88600c9e080124236005023903d87c5038d88c00b0d4904b133b001df5901399d6014510600d132400490f005f531400650e005f130800413060035f4202b19c001e5f3203099b001a9f2602a9f2402a0350001835302459a601850d6006a7ab009e69100b53040009f2205988e0000c7c904e4d3b068cd3d069023d003930b0028e66006c8e508cdf29005c00043550d34344356004003b5db00b2048802130b832b00027aa47ad0d11ab403600ed76c02c81220084c2e0cac6ac07b120a01951fa018d1ee01651ec0161e2803f1e1803e1e0c0351e0a034922101511ea00e98a705bd89705b188b05a58890490d4a02bc7c40398d450610d3f060de3f011d8bd0211e0f0354d470328d430710d4104ec2380051e0802e823700c988700587c706947bb08747b908727ab009e69100b47c904e4d3b068cd3d069130b0029f29005cd4904b023d00393040009f220599308,
0x103d1e0a01011ec00f4c210c906ab00ec12300d930705dd30905e41210014c3100de7ab012e691002d0d1007d0d6008d0e20075100009110600958bc01dd33a039c7c600447c501c07bb01bc7bd02247b901f58b6017133402d87c904e47c10275898016d316031c7bf01f188c019d30a03187c302298870528236005023d02b8239045d30503148e4025c8e301f9e08032d9a1000c8db00d08e1006c8d300b48d500c08d700788dd00b08df00d48d900c835600099a600299b200399d0005d9d600699a5001d9a3001800047acd4b1ab00050054c2b06e4c2f00e4c2d01ccc290280c27027cc230279cf303bdcee00c411c000411f0514c250a5177008fd79c0aa06a705786a502c46a1082069f026c12100146af0000c3100dcc210c927ab012c6ab00ec12300d91ef0115e0d03d530905e588a00890d400e2691002d0d1007d0d6008d0e20075100009110600958bc01dd33a039d0d300807c600447c501c07bb01bc7bd02247b901f58b6017133402d87c904e47c10275898016d316031c7bf01f188c019d30a03187c30229887052988903d0236005023d02b8239045d3050315e08032d30705dc8e4025c8e301f9e0a01011ec00f59a1000c8db00d08e1006c8d300b48d500c08d700788dd00b08df00d48d900c99a3001835600099a600299b200399d0005d9d600699a5001c0005db51eb352c6ac00c403930b801530ac1b830b407330a40a0309c09f308c09e73c411473b80310470001047c1155db804330942945e702a81a9c15e1a940b15db003d04840051abc00030c403730843249eac04b1aac03b048c036434401f1f180111f140701eec06f1ef40891ee407d62d805c4cd00b61f241391f0409d626005b4c580c71efc07c62300674c280c61f0c08a621c14a08d801408f40ae08e41174c140c52390097238c07e78200cb6684003236c034238401b234c02d2354030235c01e237402c237c03523640320d58002669800a66c800e674001700011ec47acd4b1ab003d0b246a908306a3082469f026c6a502c40005db976d1ab86ac1aa80430054c2b06e0c250b29cf1050cc2f00e4c2d01ccc290280c27027cc230279cee02e011e000411d01d81210014c3100dd0d1007c7c600447c501c07bb01bc7bd02247b901f58b6017133402d87c904e47c10275898016d316031c7bf01f188c019d30a03187c302298870528236005023d02b8239045d30503148e4025c8e301f9e08032cc210c927ab012c6ab00ed9a1000c8db00d08e1006c8d300b48d500c08d700788dd00b08df00d48d900c835600099a600299b200399d0005c0005db11ec47acd4b048803d044400800e1653057058a00f458d010459100f058f010858900fc0009a4110744050e3435d0d443490d000e01d000202f259602030002690441d0d7434058f01081110020048594c19b0002690435d0d2434058d01041d00020309596015d0002690441d0d743510d0162403f04440080c35653057000043810d7434058b001803e02380080c9d688026059300200009a4110744050e343510d2164058e163058a162003d0800b1209bc0009a410d0164403c02e011e0005cef00e411d01d8c2e0ca976d01e812100167ab012d0d1007c7c600447c501c07bb01bc7bd02247b901f58b6017133402d87c904e47c10275898016d316031c7bf01f188c019d30a03187c302298870528236005023d02b8239045d30503148e4025c8e301f9e08032d9a1000c8db00d08e1006c8d300b48d500c08d700788dd00b08df00d48d900c835600099a600299b200399d0005c00047acd4b1aac12200ec098163c203162415d1634202162c29c164426f5a2408e59641d0595025759d02fd2c4c1f4002032f43cc38b43c40714354022434c02062a441b629c3104384344622c0f562240f478a82dd78a00747860053783004578280404830410482840e47e81d947b81d547b01d45e3c3795e342185df42145dc420f5dbc20d1aa81625e8c18d4c1c1774c241794c541ac4c941ae4c9c2bf1f2413908f40ae1abc0009eac04b488007578f818e435802362300674c280c6438801d626005b4c580c7440002462d805c4cd00b6441802562f00774ce80e7164c0089a4400b675801a674001766c800e669800a0d58002670c013670401266c400d6694007668c00600010d0352c8e51f1c6ac08dc12300d822a669800a00008df00d417b669800a00008db00d017a669800a00008d900c8178669400700008d500c0176668c00600008d300b4174668400300008dd00b0173668400300008d700783290d5800200008e1006c1910d5800200019d600682460d5800200019d200641e20d5800200019d0005c21a0d5800200019c500582120d5800200019c3004c2100d5800200019c1004820e0d5800200019b500401fc0d5800200019b200381e50d5800200019b100341520d5800200019a600281510d5800200019a5001c1500d5800200019a3001814f0d5800200019a1000c1fd,
0x14c5400d4c1c0064c140034c2400708f4002000120a47e91ee47b0c2f048801b01911fd03c9e1a035dd0104d98990074d4a00d931600380004388c2f1f1c239047402b01911fd03c9e1a035dd0104d989900750e300e11000915d1e052011c000411f096dcf406f10d300810d1007d0d5008910600a90d6008c7c600447c5038c7c103107bf03947b903887c3041c7bd04187bb041588c04698a70471897035988902ed887034588b034c238005023702f1e0f01491f1006e691013cd4a00d9316003812100847c9007930a0029325004931500353070019305000d309001c23d0008000486d20a47e91ee47b0c2f048801b09c510702c122001d4d4902151fc0191e3e063de1a035d8bd04bd89901c07c400bc7c103107bf03947bb0415e2d0c49e2b0c458a70471897035988902ed88b034c238005023700b47c700b1e0e03306ad0d0de0d0165e0b0161e19018de290195e3802dc8e1006ce6300ad1eb00167ab009c6af00001210084d4a00d9e0900dd33a006931600387c900793290059327004d325004931500353070019309001c23d0008000486d20a47e91f147b91ec30bc122006c2e73520271441c0b0488007547f006478f818e786811b1ab43431f1c02c238401b398c02b47ac0059eac0271abc000048402135280364ce801a4c5800e000121b48291fa47c51ee47b0c2f08dc12200b40b0441802547f006462f0077786811b08d801408e402c1ab434347ac0051abc000048402135280364ce801a4c5800e08f40029eac027000121b48291fa47c51ee47b0c2f1f1c12200b001d62600d7438c1bf786c064740434247f40b0441802a1ab43434c5800e352803647ac0059eac0271abc0000484021000121b48291fa47c51ee47b0c2f1f1c239048802c00a86aa0c097a2077011e000411d052522001d5e3e063d8bd0095d25070c6ad0d0d1eb00146af00001210084d4a00d933a006a7ab009c00048291fa47b91ec4418c2f1f1c239048802a04e423d00080001f2401e039d9d600688e400780004ce801a0ea59d200648e400780004cd801903199a600288e400780004c2800a02b835600088e4007800008f400202d99d0005c8e400780004cd00170e919c500588e400780004ca40160afd9c3004c8e400780004c9c01306b99c100488e400780004c940120e899b500408e400780004c64010031d9b200388e400780004c5800e06b19b100348e400780004c5400d05e59a5001c8e400780004c2400705dd9a300188e400780004c1c00603159a1000c8e400780004c1400309948e40078000398c02b025c8d900c88df00d48dd00b08d700788d500c08d300b48e1006c8db00d08e300ac000239001e00a86aa0c097a2077011e000411d0525d25070d10702c06ad0d0cc2e00ad21a06c120b08b51fc0af51fb08b11ed089d1ef08a52200b051f008ac1230d551eb00146af000012100867ab009d9d0005d9c100499b200399b100359a300199a5001d9d600699a600283560008000238c02b00e91eb0014d4a00d8000782403700a86aa0c097a2077011e000411d0525d25070d10702c0c2e00ad21a06c120b08b51fc0af51fb08b11ed089d1ef08a52200b051f008ac8e200d86ad0d0c12305911eb00146af000012100859d0005d9c100499b200399b100359a300199a5001d9d600699a6002a7ab009c3560008000352803607cce6409548e4025e7ab009c8db00d08e1006c8d300b48d500c08d700788dd00b08df00d48d900c800035288e200d802b309c0a173d008648681b0482c22d47ec22c47b422747bc22947c022b47ac0059eac0276740017670401266c400d668c0066694007669800a0000c2e238c12200ac0379eac0270000c3100c40009eac02700006af0000193048402100027ab009c1d347ac0050000121008401408dc11b08e40a6786c3d778302d834f00af35143d534fc3d3351c3d1350c3d035043cf7864344783834543803fb352409400181929a400279ea8255352c00534ec1a31f241394ce80e74c280c608f40ae4cd00b64c941ae4c580c74c541ac4c241794c1c1774c140c539941f32390097238c07e675801a669800a0d580026740017670401266c800e66c400d6694007668c0066684003236c034238401b234c02d2354030235c01e237402c237c035236403200011eb001418d5e882ac048802130b832b1ab000544180251f1801148800751efc07c1ee407d1f140701f0409d1eec06f1f0c08a1ef408962f007778f818e623006762d805c626005b621c14a08d801408e411778200cb9eac04b4c140c54c580c74cd00b64c280c64ce80e71f2413908f40ae2390097238c07e6684003236c034238401b234c02d2354030235c01e237402c237c03523640320d58002675801a669800a674001766c800e00011eb352c0050054c2b06e4c250900c2f00e4c2d01ccc290280c27027cc230279cf303c1cee02e011e000411d01d976d00c51ef0115e0d03d588a00890d400e10d30081889,
0x1434002a1abc0004c24007352803647ac0054ce801a4c2800a4c5800e9eac0270001cf21f1c237048811f00a408e00202ab5a200981610009162c28b161c1f7163c1f9163435716241f816444771a78004434c0201a9c20b1a9420a1a8429f62240f45db825978280401ab43431aac32a30bc01b001c00f164c0089a4400b440002462d805c441802562f00771a8c0291aa402e5db40ee1abc0004c1c006352803647ac0054ce801a4cd00179eac0270001cf047b47c708dc122047c03002380080aad6880260584002458b0a2c58707dc58907e069e00106a7082c6a5082976e0965cf100b4c2306046a100cdcf303c177105151ef0115e0d03d588a008858d01050d400e10d3008188903d1e0a01011ec00a858f010859100f06ad0d0c6ab0ca8c2f006c007003c5930022691002d0e20075898016d10000918b601710d6008d88c019d10600958bc01ddcef02086a300a46a900b976d03b86af0000d4a00d9309001d30700191eb001533a006930a0029334005d316003a7ab009c00043407c708dc122047c02a0054c2d0b2cc290ee0c270edcc210c906ab0ca8c2f006cc250428c2b03a0c3100c67ab009c00073c5cee308812200b4022622c0f5435002a783004547b802c73cc02b1a7c01c5dbc11547c005278380bc4c2400735280364c2800a00011ec43407c708dc122047c02a00106a709d86a509d4c2600b06a100cd77105146ad0d0c6ab0ca8c2f006c6a300a46a900b976d03b869f007176f04546af00027ab009d1eb001400047c51ee47b0122047c02c021d77207586a408fdcf502686a70b4c6ad0d0c6ab0ca8c2f006cc250428c2b03a1cef020869f007176f04546a100cd77105146af00011eb00167ab009c00047c51ee47b0c26048811f00b00041a943231a8432230880151a9c2d330b424130a42cd309c2cc1ab434330843241aac32a30bc01b309410a30ac0e873bc0821a8c0291aa402e5db40ee1abc0009eac02730c403147ac0050001cf347c469e048811f00ac0282c3c3b52c4c3b62c342c42c441b32c2c2c32c242366fe43ff70104036f943fa6f642f7001000c4384344000c2fe78600532c1c1585a0c12247e81d8161000943d438d73f8242161c30662ac41d3098015002408e78b02de30b424430a41be5a20098483841274003041634358162c3565e402a65dfc1031a800041a9c15f1a941a05dc025a308c1811ab434330843241aac32a30bc01b001c00f164c0082c5402647f0064786811b438801d626005b440002462d805c309410a30ac0e873bc0821a8c0291aa402e5db40ee164403c163c042162403f9a4400b43580236230067441802562f00774c5400d4cd00174c2800a08f40021f2401e4c5800e4ce801a35280364ca401630c40311abc00047ac0059eac0270001cf247bd0d443407c71a78237048811f00a804047b0143782c0f473c010c6220020434803843440c973bc0820478001047414473cc10d435402244180254358023438801d44000241f180111f0c1071ef41061efc07c1ee407d1f140701f0409d1eec06f622c0f562f0077623006762d805c626005b08d801408e40a6783004547b801b9a4404f35280364c1c00647ac00504840211f2401e4c240074ce801a4c2800a4cd00174c5800e08f40020000c2f048801b00e10d503a50d10325cf303c1cef020811e000411d0509cf1042d10600950d6008d0e2007510000910d300807c600bc7bf01f07c501c07c102747bb01bd88903d18bc01dd88c019d8b60171898016c23600502390295e0a01011ec006e691013d1eb001412100847c90079307001933a006930a0029334005d316003823d0008d4a00d800047b8c2f048801b00e10d304310d503a50d1032510600950d6008d0e200751000091cf1050dcf303c1cef02087c6004411e00047c3087c7bd08787bf01f07b901f47c501c07c102747bb01bc11d062d8970c398bc01dd88c019d8b60171898016dcff060823600510e10d10239020de18014d1fa006d20b00aa691013d1eb00147c900781210085315003533a006930a0029334005d316003823d0008d4a00d800047b91ec30bc122006c038434c10c43540e943440c973c414373cc0f073bc0820478001047418c743c13744180254358023438801d440002443c40711f180111f0c2b41ef42b31efc07c1ee407d1f140701f0409d1eec06f629c31062f0077623006762d805c626005b08d801408e40be78a00749a4404f47ac00504840211f2401e4c940124ce801a4c2800a4cd00174c5800e08f40023528036000120b47b91ec30bc12200a805247c4086783811a73d410e6234023435c038438802b0470001047c25f74781c24400024434c020434401f4354022441802a1f180111f141a61f040c41efc0e51ee40e21f0c1071ef41061eec10562d80fd629c11c625c0d662240bb621c0d1622c0d308e001408dc14d78e408d486c01b9a4404f352803647ac0054c2800a04840211f2401e4cd00174c94012,
0x100080001f1c12200102ab4400024002411162d80fd594c12078e408d1610009486c116161c1f7163c1f916241f85e740881a780041a843771a8c1605e0440b5df41471aa42771a9c2761a9427574083bc73f8242309801530a400c30b402d1634041162c03e4358023623011a783c05247c402b3084324001c00f164c008434c02062240bb438405f625c0d647fc3d97874419164403c9a4400b434401f621c0d10470001047c30247bc04578340a61aac32a30bc01b47ec053786408347b4040782c0a51ab4343482c07478a40be30ac01c309401308e001408dc0294cd001735280361abc0009eac02730c40314c2800a08f40024c940124c1c0064c5400d4c2400747ac00504840214c140034c640100000c221f1c122003023f1a843701a7c36f5dc40ef5dcc02a1a9c4581a9445773c82400470001047c30247bc04578340a61aac32a30bc01b47ec053786408347b4040782c0a51ab4343482c07478a40be1abc0009eac0274c9401235280364c1c0064c5400d4c2400747ac00504840210000c2508e4122004c0282c441342c4c1b62c3c1b52c341b4702c0ce6f681ce2c2c197000800c00241d02c241962c1c195596015d162003000141135a202f3441c02e163c35a438801d1a9021662600d71a842a61a7c378786c0645e444115e3c40f5e341da47f40f21a9c32674483c074403bf74382d274041be2c540264354022622c0d3434c02062240bb48342dd78ac311483c2de78b43120470001047c30247bc04578340a61aac32a30bc01b47ec053786408347b4040782c0a51ab4343482c07478a40be162c03e438405f625c0d6434401f621c0d108e001408dc029001c00f9a4400b1abc0004c5800e35280369eac02708f40024c140034c5400d4c940124c1c0064c2400747ac00504840214ca40164c9c01300010d730a47c7048800c0024585048058706716520445654095c00800c0593002059100f058d010510700b80009a410e3435d0d443490d0163858a162003000a0b1104d0b0b0600b090b14b1306d8b0f06d4b0d06d0b070561c0b0339be60bedbda0738584002400200305870c18007003c5930020b150098005044d6880bcc0009a41106438d0d74350590163858c1628588002003000245870c1858501780090239688026058900fc007003c593002059100f058d01040009a41107438d0d743510d2434058e162802e00e1106009510000910e200758bc063d8b603f5898035de3f01d5e390235e1b0191221052521b05211fd03c9d2504e9d1f0f15d010912691002d0d5008988b034d0d1007d88703450d3008188902ed33a0069334005d3160038d4a00d93070019305000d309001c000435cc2d1f1c239047402d08586a702cc6a501b86a100cc69f007178d076977d051d77103bd76f0451d0e0ef5cfe0b39cf206e5cf006e011c000411f0c091ef0115e0d02986ab0ca8c2f006d1fb014de19020d1ed0101e0b02946ad0d0d20b01d1e2902f86af00013250048d4a00da7ab009d30700193150035309001d1eb0014121008400030ac239048801c08fc6a100cc69f007177103bd76f0451cf206e5cf006e0c2a0054c2500a86a703786a5021cc2d06ecc2906e8c27028577203c5cf40218c210c9011c000411f0c091ef0115e0d02986ab0ca8c2f006d1fb014de19020d1ed0101e0b02946ad0d0d20b01d1e2902f86af0000c3100c51eb00153250048d4a00da7ab009d30700193150035309001c121008400047c4c2208e412200ac23f1a840331a7c01c5dc40ef5dbc11473c824073c02ca0470001047c30247bc04578340a61aac32a30bc01b47ec053786408347b4040782c0a51ab4343482c07478a40be1a940871a9c0de1abc0004c9401235280369eac0274c1c0064c5400d4c2400747ac005048402100017733094239048802a0054c2b0960c250a50c2702846a5021c6a70584c2906f8c230704c2d04e9cf4051977203c577e0971d0003c9d1e052179c0459d24052411c000411f00a522001d51f0014921a02351fc0191e3e0639e0e02f1e380535e1a046cc210c906ab0ca8c2f006cc3100c51eb00167ab009c1210084d4a00d933a006930a0029334005d31600380001f1c23704880290c31d1f070579d0220c22005469e00acc2d0904c290b34c270b31cf200a4c2b03a0c250429cef0208c210c906ab0ca8c2f006d21a0235e3805351f00149e0e02f0c3100c51eb001530a0028d4a00d9334005e7ab009c0001f1c237048811f00a40282c4c17e2c3c1b22c341b12c441b32c2c2c32c242366f502546f642f700102722c1c158594c1201610009161c306002408e5a200981634358163c3591624474162c35616444781a8000443540221a9c15f1a941a0622c0f55dc025a78300451a7c01c47b802c5dbc11547b403073c402d308c1811ab43431aac32a30bc01b001c00f164c0082c540269a4400b438801d626005b47c005278380bc441802562f007773bc0821a8c0291aa402e5db40ee,
0x10b246af000069f001576c00106ab00246ad00086a500206a900046a3000c00000002115dcc00100006a900041a15dcc00100006a3000c1d7048800147c0003000177300040523528036783800300011f0000c11a08e000c4c2800a62340030001e0e000c0231f1800d435c003000188d000c0389a4400b4400006434c010435400e434400f4388003441800700010d7000c02062240151f1800d00010d3004001f621c0131f1800d00010d1003c022622c00f1f1800d00010d5003802562f00071f1800d0001106001c02462d80061f1800d0001100001801d62600031f1800d00010e2000c00b1f1800d0002691002c0111ef401c1ee40261f0c0211eec01b1f2401e1f040191efc0161f1400d00007c60034070626000300007c5003418f4ce801a08e000c78fc00700018bc001c0fd4cd001708e000c78e400600018b600180d74c5800e08e000c786c0030001898000c075352803648840070001e3f001c08d3528036486c0060001e390018064352803647f40030001e1b000c18d04880015e880070001221001c26004880015e70006000121b001830504880015df800300011fd000c1621abc0001aac0091ab400200017a2001c2a81abc0005db00041aac0091ab4002000179c00181a21abc0005db00041ab4002000177e000c1d75dc821347c005243580187838345434836d4380373002428a434029e9a44157048800135280361f2401e4c2800a4c9401208f40024c5400d4c240074c1c0064c140035db80145df00105db000400006ad00081d4048800147b4014000176e00501d9048800147ec010000177c00400c4629c01900007c100640e5625c01600007bf00580e2622401500007b900980403528036782c01400011ed00500533528036786401000011fb0040107622c00f00007c30084106622c00f00007bd0070105622c00f00007bb006c11c4c9401208e000c00018a700640d64c5400d08e000c000189700580bb4c1c00608e000c000188900540a54c1c00608e000c0001e0b00500d14c1400308e000c0001887004c0834c5400d08e000c0001e1900400d34c2400708e000c000188b003c01408f400208dc00c000023800301fe438c376434029e9a44157441c2ac435c21344042aa1ab01a25e8c18d5dcc1d75e742605dfc305488007547c0052486808d47f006478f818e78380bc78e014d786811b5db00041abc000048800135280364ce801a4c2800a4cd00174c5800e0000237003007a5db000400006ab00240b15db000400006a5002009b5db0004000069f001440547ac0050488001000176c0010001047c00400001220004008047000104840210000122047800101491f103c5e0e02f1773021c23600506a40024239002023d000930a0028d4a00d8000048811d0020302482c07447bc04547b404047ec05378a40be78340a6782c0a5786408308e001408dc0041ab43431aac32a30bc01b47ac0051abc00035280364c940124c240074c1c0064c5400d08f40029eac0270000122047c00400447c3041c7bd041988b03d5e0c01151ee00b11ed0101e0b03d188800bc7bf01f11f001487b901f47c501c07c102747bb01bd88c019de0e02f18b60171898016c7c700107c90079309001cd4a00d9307001930a0029334005d316003800008dc122047c0040054c270284c250a50c2b09606a70584c2d0910c2906f8c23090dcf4051979c045977e0971d0003c91f0014921a02351fc0191e0e02f1e380535e1a046c23600502390020c210c906ab0ca8c2f006cc3100c67ab009d1eb0014d4a00d930a0029334005d316003823d00080001a901220474009048d21a02351f00149e3803f5e0e04698b7069988d038c7c400447c103107bf03947b903891fb014c7c3041c7bd04187bb04158a70471897035988902ede19020d88b034cc2f006c7c700127ab009cd4a00d9334005d30a00287c90079325004931500353070019309001c00008e4122047400810100080c9d6840db11020e5510000910e2007458400258b80c558b603f5898035c58b0a2c58707dc58f07e458d0d5c58907e1e3b0b89e390235e1b019069e001121d104d21b05211fd03c86a90ca06a70c946a50c8c6a311506a10c89d210f19d1f0705d01090cc22003011c000411f0c0859100f120b01d11ef01150d300811ed01010d1007d1fb014d0d50089e2902f9e0d029988902ede0b02958870345e19020d88b034c238005023700a45930022691002c6ad0d0c6ab0ca8c2f006d3360065334005d3160038d4a00d86af00027ab009c12100851eb00153250049309001d3070019305000d315003423d]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 14 c_P (by decide +kernel)

def R0 : ℕ → Bool := fun _ => true
def R1 : ℕ → Bool := fun r => R0 r && r.testBit 2
def R2 : ℕ → Bool := fun r => R1 r && !r.testBit 6
def R3 : ℕ → Bool := fun r => R2 r && r.testBit 5

set_option maxRecDepth 100000 in
theorem rows_ok : ∀ r ∈ rows, R3 r = true := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (9924253296757582773772941160397371255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
    8 ≤ t := by
  rintro t ⟨C0, hC0, hs0, hev0⟩
  have e0 : ∀ r, R0 r = true → C0.eval (xr 7 r) = rowFun 7 fn r :=
    fun r _ => hev0 (fun i => r.testBit i)
  have hs : C0.gates.length ≤ t := hs0
  obtain ⟨C1, hC1, hs1, e1⟩ := elim_step 7 2 (by decide) (rowFun 7 fn) R0 28 24 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) C0 hC0 e0
  obtain ⟨C2, hC2, hs2, e2⟩ := elim_step0 7 6 (by decide) (rowFun 7 fn) R1 77 13 4 7
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) C1 hC1 e1
  obtain ⟨C3, hC3, hs3, e3⟩ := elim_step 7 5 (by decide) (rowFun 7 fn) R2 45 13 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) C2 hC2 e2
  by_contra hlt
  exact unsat (sat_of_rows 7 4 (rowFun 7 fn) rows (by decide) C3 hC3 (by omega)
    (fun r hr => e3 r (rows_ok r hr)))

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [2, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [5, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [7, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [1, 9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [0, 10], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [4, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [11, 12], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [13]] 14

set_option maxRecDepth 100000 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 8 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩

end PEqualNP.Outside.V_meta_94025__k8

theorem PEqualNP.Outside.V_meta_94025__k8 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (9924253296757582773772941160397371255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (9924253296757582773772941160397371255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94025__k8.upper, PEqualNP.Outside.V_meta_94025__k8.lower⟩
