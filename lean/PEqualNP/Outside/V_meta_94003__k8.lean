import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_94003__k8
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

def fn (x : Fin 7 → Bool) : Bool := (1334440654591934506251037353264088341 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [0,2,4,6,8,10,12,14,32,34,36,38,40,42,44,46]

def F : List (List ℕ) := enc2 7 4 (rowFun 7 fn) rows

def c_Kw_0 : List Nat := [
0x149600000000000000d380000007cb01f50580600d81704a09011816000328af8af4942b8af1a65c025000000752ea0003a7000001d33a5000000000000000000000000000000000000001248000000000000000000000000000000000000000000000000000000000000000000000004e4499a52ba7d064892490b7c003a448ee8cf9ba2000000000000000000000000000000000000000002de2b8e85d00000000012300000000000000000000000000000000000048ae7c0039e2b600000000000320870c71224e063000000b74000ad3e47c4001f000031400000000435cea44000b70000001d400000243738b6dcdb9a732e60f7ada0003a49b9363dc7b4f615a000000000000000000000000000000000000e5c00000000e580039572800000393000000000007240000000000000000000000000000000007ac002d95b07a9c8b90000e3cd200071ce340000000000000000000000000000007a56b9e8718e2d2100000000120800714b5800000000b55c4b883ce001c3800000b50d1b863cc00000000000901c2ad300056400000000688f29e447ee10ac3830006856923e5a2b411eb820000004800b3c655cd019f2186788590a21267400000478000000000000000000000000000000000001c0800000000000000000000000000000000380000000000006fe000000000000000037e000001be8000000000000000000000000000000000000000000000000000000000000000000000000006203d3381c8f100011e00000000000000000ac0007847437c3c0b3c002ce000000002cd000001bd8000000000000000000000000000000000001561311d8e76f40000000011c00000000000b30000000000006180000000000000000de40008d00077c1c3783bc8e800239000000001dd000000258424701ad6582b05e0a8198e61180a40006a0007700a3772ac8dc002360000a0001550001a4001db04edd83f2ca000b240000005c66c003750007682bb74116420ec9073b075ceb0e5000000550681c80c87183c1c44187083b000001640006e600000000000000ea8000000016380058c00000000000b1400000000dc800371000000000000000000000000000000000588000000006e0000000000000000000000000000000000000000000000005499a0ce4d51a9343a83080015400041400199468dbc60b6e000db5b636b000000000000000016180000000000000000000822c20ba661b51d3466da4819d2000000003686ced9800365000000000000004cc00132582d9000363180d89b0b600000005f9970b81f45408a1c08c91887c00037c00056460744001d000029daf9cf0003780006645e739af1cd6bab00449cc00054ce59312602f82a8bd0b61682a0bc1baafc3292f1b84b86d8a617629400000000000000000000015f000000000000000000000035c00000000000000001ad8006b40000000000000000000000000000000000000000000000000000000000000000006595e902394404800643923680022e000d645d3580000015e1520000000000000000000000000000000000f65455da2d574000318ff000001ab8000000000000057200000356000ae0002b708200000150000d545207a1b2220519953281c4000626a8d4d5b35256a0dd5a14f0001e40022c6a2721a834f0323f8000a2326d39a6b4c696d291594e566534c90fd38e644968a100000000000000001a4800000000000000000000034800000000000000d1da334500000000000000000003440000000000000000000000000718c818f31c3f0a612c000d0c7da2a684d05a02b2000000000000000000000000000158800000000a59c50000000033f000000002b0000cf80022931a0019eaaf000710c618b256cf1570d8000ced9d2280006299ca27000ce00022655acdc9514a000cd894a25386891119c23121c0090110620400600e03c03c03009,
0x100108000000000000000000000000030c83f07a0e8000000020e000000000000000000000000000106c00000000000000000000000041a8320000000083105e0b41582904e094110001480000013c5f54400000000208000000844000000000000040f000001080000000000040e000001858000000000000000103400000818000000000000000000000000000000000000001210000003089d2f8000001200000008f8000000005c14400102c0000081400000000000000a1800000354429ba00000185000001024000000010206a11e000000bd8000000005b8d30002da038000f01dc5a8000003480000023a0000000013826c7a0000003cc000000002d02517a000000bc800000000790360000fc0011c10834478a872360014300080c00000000000c240020f0000000000000000202c040000000000000100c00000000c2000000000000000008040000000000000000000000000000510001d88d178802a148c883000001421182ef001ff9b9000ff800000000000000007fa0001d000166268dc0005066dc00000000c1dfe0007f6001fd099000001411172ecc19fca0e0000d5fc0820c05d5fbb0522c0e400000284260ba1b6502834248000005cc5914136a831058d06080001f115414c0c7800a16204d4011412e6d13fb0210200000000000000000007ecc040000000000000000000001fabf40000000027e7e60000000000000000000000000000000000000000000000000000000000b904800033ca027d7e46ccb88ef7e2000d92094f80000027b0000000000000000000000000fc0168001dcc017f8007de5c1f73ed000000003ec0000000005f000000d896f4f4000002fe2dc075f58754f2821f52070b20713c0002da1d13bbe97d04fc10afd000818671b07cef988993e068815f2afc7c8000000b01da33423a044ec5b1f196b4ea0000000000000000000000f8800000000f840000000000000000000001f03df000000003de000000003dd000000000000000000000000000000000000000d796a03480dee3db00080900a004e8001399ae3fe000003da0000000000000000000000000000d6800358f64000007b09c8000000009c5eb800000000002704de001371fe5f6000003d60003b1ea9690009b4002fa27a7f4fe3d44d85a1e9800000f48fd9fa00059cb326b000f457c8000400c0280000000006606e0001cde8165000be0003cf4d4f3934a684cef34001f90000000000000000000000000000000000007e000000000000000000000000000000000000000798001e58000000000000000000000000000f28000000000000000000000000000000000000000000000000000000000000000000000000001188911179299932a645ee98d312612c89800000009e0017b0000000017a80000000000000000f200000000000000000000000000000000000006d000bd1e3bc600000000000000001e2800000001e20007860000000000000000000000000000000bc00179800000000000005e400000000000099e1163000f04003c077eef9dea5f778eec0000008a0017880077400000000000ee400000000000220005e0000000000000000000077000000162086978880005debb92eaed4b896d2d2ec000258271615d69652c2574ac9552a253000001db8000000000000000000000000000ed800000000ed4003b4000000003b3000ec80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f02c2523ee001d8800000000000000003ad75000356ba4d52e84a294127ae700000000000000000000000000000000000032c402e67600000000075e00000000000b94000005c800000000000000000000004ed7180049c00000000352000000000001b026bae75a7d80024d000eb1d5baa0001fc9d2e2498000000000006a00000000025487ae1,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000662000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033000000000000000000000000000000046e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000236800000cbd97000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046c0011acc3b2d0000000000000000000000000000000008d40000000000000000469000000000000000000000000000000000000000000000000000000000000000000000001102a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d087d9600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001866560000000000000000000000000000000000000000000000000000000002338000000000000000000000000001198000008ca0000000000000000000000ca800000000000000000000000000000000000000000002320000000000000000118c0000000000000462000000000008c2000000008c00000045f000000439c18bc3e8e00a00011750f18543a4a10e0f91ae49d0d8008b82187c1261ee494921231ec0022db298b4ca0a494854ea980000000116400000000c9c910221ac0000000000000000000000000000000de61152c588af15a2ac548a7149933258a314227c4e89b1322580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008684faa4546a8950aa053ea78c1a9d538a6d4d299530a5e2544989111e2344588800000000000000004430000000044200000000000000000000000011040000000000000000000000003248810fe1f43d8790ee1d296646a55912945270e549321640c7d48b1e432c754828f870c718db1a6326fd0c28e51ac60c1000000000000000000000043762f0d98b3156290d50ba1642aa310a21337c604c017f37ac4d893116200000000028e8485cb0f516a2806b0e080c34de1460a6a24a2c342fc01619c328620000043085f0ba168000010b00200200e0007a9bb0100040a80000000e15c2a00000000000000000004290000000000000000214000000000000000000021380000000000000000000004260000000000000000000000000000000000000000000084a0000000000000000424000000000000000000000000108c000000000000000084400000000000000004210000000000000000000000,
0x1444ab110aab554aa4c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cd000000000000000000000000000000000000000]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_P_0 : List Nat := [
0x10bb012303e51fe02a51e602a11e304111ba040d1b304c91ae02f91ab03791a703747c8003c7c30b087bf0dbc7bd0b107bb07507c7021587f020984f026184700e1843012184a00d185600e585a0ff5882014188a0c1d89208398960a147c500c47c100ec7b900e823c003989a0968d4907d023703bc12100186af0004c31000c239020de1c0bac7cb0c3423b0a280009ea9dc04c613144c413084c012fd4b612d44b352c84b152c14af51a243950890dbc01130ac1f2309c15a30940c4308c0e930bc242739c20872dc16e72bc07372ac0cd729c2fb00011e246c91aa46991a24224c3030b0c28308011f0ed001130bc32330ac43e309c43c309443b308c43a30c400300027aa30b0c2830806ad04883b3001411f09ec11d016176402e5731036000047891af1aa412204803b2001411f09e411d01617340101731028800046c91af1a9412204803a9001411d05c011f09d9769018d72c00d8000479d1aa1a8c1220480374001411d05bc11f06bd73d0189728006000046ed1a61a8412204802ed002c6a902e46a501006a300d86a100606ad02846ab04b86a704b469f029176509ed73509e572d09d972906bd7250f8d780044c11e001411d0c0400074091ff47891b246a91a646890891ab812204802ec02a47c8003d1ff02547c702147c304947bf04907bd048c7bb0488d4a01bc23c0038d470ed0d430eccd3b0ec823903407c500c47c100ec7b900e9e140bad89a096823703bddc10970d490580d45095cd410954d3f0950d3d094c7cb0c34d4d0c3823b0a2800078713184c412c84af51a243942eb0b191f70ed47c8003cd4a01bc7c7021589208387c304947bf04907bd048c7bb0488d4707d4d430930d3b0ea423c0039dcc096c23903407c500c47c100ec7b900e989a0969dc10970d3d094cd3f0950d410954d45095cd4905807cb0c34d4d0c3823b0a280007871e144c613104b212bd46890e508d82eb01bcd4b057cd47005cd430058d3b0054d4d0c3800077051a23520d443500d3e34f025c01acd4a116d1ae02f87c8003c7c7021584a00d07c304947bf04907bd048c7bb048823c003823903407c500c47c100ec7b900e87cb0c3423b0a28000773189b4c612c83520d443500d3e34f0236096c00f1f241ca1f140bd1f040bc1ee40bb60f803d08e000e1f1c06708f403e1f0c0e21efc0e11ef41051eec0e01f2c30d08ec28a0001dc062693184af51a243942360968188399c06e3994183398c2a439542eb395c259396425a396c25b39742ec397c25c39842ed39a4410a77c3d40001edb23943560964042399845c4af43742390030238c3cc2384373237412723640f8235c0d623541266564179395c259396425a396c25b397c25c234c19c236c19d237c19e239c4064f584110001edb66d43570dcc10f399021d468c1d965641794f584110001edb238c3570f302ee3988184422437365641794f584110001edb23843570dcc42ea31417d0000d4d0c3842da31417d00007cb0c3442ca31417d000023b0a28188397c25c396c25b396425a395c2597b6828a39843ce39743cd39543cc7cd841f398c30d39942899a40004399c30e9ea817d39a441000028c505f4030237402e2364032235c027235402d65900b565840d165740f3237c19e236c19d234c19c0d5801d66d041e0d440f1239428a238c00c238403f9a400049ea817d0d4c09d7cd841f239c4064f8c30b4f784134f684120d543f74f5841150cc3ea00028c57b6828a107c000a315f36107c41f66d041e0d440f17b6c4204f5841100028c57cd841f0620e610bb4e5d0bb0e550bace670c38e650a24e630c3669000127aa05f4e570998e59099ce5b09a0e5f09a4e691040000a315f367b6c42000c08dd049c8d903e08d703588d50498356007435305f08df06788db06748d306708e50a288e300308e100fe69000127aa05f4e570998e59099ce5b09a0e5f09a48e710183550fdd4330fa8000a315f3666d4350107c030237c107236c106234c0e465601780d4801d0d5c051237410b236410a235c1092354108239428a238c00c238403f9a400049ea817d239c4064f584110d543f750cc3ea00028c57b699b40d4041e10a61220fa800050cc3ea10a21220fa800050bc41d109e1220fa800050ac41c109a1220fa8000509841b10961220fa8000508c41a10921220fa8000506c419108e1220fa80005058418108a1220fa80004fcc41710861220fa80004fbc41610821220fa80004fa8415107e1220fa80004f984140c2e1220fa80004f8c30b106e1220fa80004f78413106a1220fa80004f6841210621220fa80004f5841110ca9df0f5000039a441010c69df0f50000239c40610c29df0f500000d543f710aa9df0f5000084883ea107211c10410940f5211f107400600091ae0faa121107a690001012006e92c80fde1230c2e7aa05f423a10ad3e2101a8c410cc35410be10f1046111104a113104e11510521171056119105a11b105e1251064000a77c3d4,
0x19a4403fa31417d353430e4fa84154f684124f5841100013184af50e5399c8e11f243510abc00d16441c3163418a16140d758580eb00200080014203163c191162c1c61624190161c12c599c2af000c16a6fa4270001c014164c0000002690439509d425108d42242700040b130680b0f08f5b8c013cb070c3d60b070858a0b1858f09d000400205890abc00903b0591053058d03f000700505930000b15001cb0907acb0b07b0b0d07b4b1104d800305a80009a41be8599d0e542510890abc1a02c480106e3004f2c3c2152c1c212582c1282c540072c241eb2c2c1ec2c341ed2c4413600026906fa1089163c00509d00102c442162c342142c2c28b2c2421316382c6162c2c716242af00240ec16340fc599827416442702c4c0e82c3c1352c1c159001c014164c0002c5400700026906fa50e54275094423508909c01666e441e400100082c40010000c06d2c343122c2c3112c24310583c2ac582c1c2001c0142c54007000269042350892c48b0e2c1858b00202c7002000509b000301b56160ced60b088c0004251089162400800182af090058c0abc00309d058f064458b0718589064000700505930000b15001c59109c00009a41be959990e5427508d42242740040b110c58b0d0c54b0b0c50b090c4cb15001cb070564b0f04d4b1303a00009a41be9164427009c1ba109000040020b1000400091160b0d0600b0b05fcb0905f961f0cf80070050b15001cb070564b0f04d4b1303a00009a41be9427458d0008240002000509b000301b56160ab560b0888586003400903b05850280000599d0e542510891648590163858c162858800182c60040b0908f0b0d08f8b110900b0b0b55b8c013db900599ba009c000400200090c9961f0abd60f052560b0704584003400309d058704b0b070564b0f04d4b1303a00006fa5666439509d42350892c50592164058e163058a16200060abc0102c243902c341e52c442402c2c2d56f443db6e601686e8027000100080024326587c2af585c0d7161000d000c274161c12c599c2c72c4c0e82c3c1352c1c1596fa02c64334071667417b7c780454c00050620c0a842840e6479c1b265c41b973ac0917bc806c3090011164432e163c186163421f162c21e16241854b5003930bc10c615c10372ac3e646ec2ed308c28c5ca00181a8000b1a8c2c430ac090309c0c51aac0791a9c0871a7c07072c82065cc00580470005047c3b41ab43b330b40ae30a40ad30840931aa43b21a943a974082ec048c0f947f80a9478c10446cc13246b80be46ac0de469c0dd1f2000f1f0c0a71efc0df61280344b2402542502ca7b9c0b4422008a6560035423007d65700494240155658009a42700c265b00d3001c014164c0002c5400704840061abc00130c40039eac0049a4403f1ee403a1f0403b1f14031613c0984b3005d7ba80b661fc0824bf004e7c680b71ef40a6611c0384b100447b8809b1eec088610c0484b000437b780b3506c4194fbc4161f2c30d4f8c30b4f684124f7841350584184f984144fa84154f584110001965626d1a24394e6723847c60d4423d0b100102c444662c344652c2c4642c24146161800d00240ec16140a0164c0002c540071624185162c21e163421f163c186164432e0002690599d0e530b8c252c48b0e2c186ac1a8411d0b1c3da593814b0010008161800d00240ec16140a059982c6000c16a0001be843950cc4280592164058e163058a16200060b181ac588c1c40020008161000d0014203161c12c000c16a0001be859990e54280592164058e163058a16200060b180ac30b801172bc3e830941be308c2175cb003630c400300027aa46a909130b0c2a30a0c2630806a3048811d0b1000f1efc0df1f242bd1f0c0a71ef42c41eec1d41f1c08561fc082613c098611c038610c0486128034624820e625828508f000e08e408378702eb1ee403a1f0403b1f140311f2c30d08ec28a00027aa626d3184c513104bf52cd4b212c54b052bd46890e54224d4808d82bd002c6a10af46a30d6c6ab01e46a7021c69f01c177c0c017780fd1730016011c001411f0ed06ad0eccc2d02b8c2902b4c21024c6a90ec86a50ea5d020bb012303e51fe02a51fa0b1d1f60b191e304111b304c91ae02f91ab03791a7037412100186af0004c31000c0009ea989b625d89361f984e612d84661091a242247c908f42bd002c6a10af46ab01e46a7021c69f01c177c0c01730016011c001411f0ed06ad0eccc2d02b8c2902b4c21024c6a90ec86a50ea46a30dd1d020bb012303e51fe02a51fa0b1d1e602a11e304111b304c91ae02f91ab03791a7037412100186af0004c31000c0009ea989b625d88361f984e612d84661091a242247c908f43cd02787c80084d480970d4b057cd450068d410090d3f008cd3d008a8c505f40009ea9dc14688e6423883b501e46aa002c6a7021c69f01c1730016011c001411f0ed06ad0ecc6a90ec86a50ea46a30dd06a10bb4c2d02b8c2902b4c21024dd02,
0x10b6800f1f141cd1f041cc1ee41cb61081721f1c0671f0c0e21efc0e11ef41051eec0e008e000e626c25b35242e008dc20b773404c771410e46bc16d469c0205cc01935ca00181a802c74b000437b780b34b240257b9c0b4659006a4250270422008a6560035423007d657004942700c265b00d31f242af34f402234fc0233504024351401a770001e46880335c9422a1abc0019eac0049a4403f1f2c30d08ec28a4fa84154f684124f584114f8c30b00013184af50e5399cd4b23846ac0d4423c048c2c7002c6ab0b1c6a50ced2cc0175eea02d86a90cf92fc0139f1a02dc69f0d246a70d286a30b692c40111ee2026d090055596002692c90095ee702d196401a909409c1088022995800d508c01f595c012509c030996c034c7c90abcd3d0088d3f008cd410090d450069dc000791a200cd72508a86af00067ab001269100fd3ea10553da10493d610453e30c2d3de104d41610613e610500004c612bd4394e67352c8e11ab06a00d4423c048c2c7003c7c507407c1073c7b9073984605047c7019c7c303887bf03847bd04147bb0380238003989b096cd490b842370a01dcd0131dc904e51af05b51ab006d730065172c00d87cb0c3423b0a280004c612c84b150e54244d4b3510d4034f8d3c1f206a308f01230b6800f1f1c0661f140bd1f0c0541f040bc1efc05a1ef40591eec0531ee40bb4334071620811860f8009667417b08d800e7c7804508e405f4c0034b773006b729c2da46b801c30b03285cc40794b100447b8809b4b3005d7ba80b64bf004e7c680b704840064b240257b9c0b4659006a4250270422008a6560035423007d657004942700c265b00d31f242af46880335c9422a1abc0019eac0049a4403f1f2c30d506c41908ec28a4fa84154f684124f584114f8c30b50584184f984144f7841300013184af50e5399cd4b23846ac1aac6a00d4423c048c2c70b1c6a108a80005c946ae1ab022a096d89a0968d4506a4d4106a0d3f069cd3d0698d4907d023703bde010ba5dd10b89dcd0131dc904e5dc50439dc10ed51e303b91b301791af05b51ab006d1a700811a304f576408b57340d557300d5172c018572801e172402840009ea93184b212bd43950c94265095424508d4224e64352c8e21ab41230b882c71a8422a5c900af04700051ab432304840061abc00100027aa468cc2f048811e0c8c00f1f1c0671f140bd1f0c0541f040bc1efc05a1ef40591eec0531ee40bb626c0f060f800908d800e08e405f7870095773006b47f809646b82781f2c30d08ec28a0001d0372cd3184b212bd4394d4b1f2023c047c34d00382390264237082ddd80329dc504391ba00b11a700801220b5573d0189728006172508a823b0a2800072992d44b051a3352c6a108f01200d3000f1f1c0671f140bd1f0c0541f040bc1efc05a1ef40591eec0531ee40bb626c0f060f800908d800e08e405f7870095773006b47f801246b801c5e0412e5cc40791aa800b1a9c34a1a7c3491aa433e1a9433b1a8c32e04882d55c942c71f2c30d08ec28a0001ca64c613004bf52cd4b212c54af51a34394d4b1f206ae1ab06a008f01200d2c00f1f1c0671f140bd1f0c0541f040bc1efc05a1ef40591eec0531ee40bb626c0f060f800908d800e08e405f7870095773006b47f801246b801c5e0412d5cc40871f2c30d08ec28a00013184b212bd4394d4b1f206a708f01230d2800f1f1c0671f140bd1f0c0541f040bc1efc05a1ef40591eec0531ee40bb626c0f060f800908d800e08e405f7870095773006b47f801246b801c5e040a45cc40701f2c30d08ec28a00013184b212bd4394d4b1f2069f08f01230d2400e08dc3fe08e405f78042e9773006b478c0ee46b801c5d900b95cc40d808ec28a00012fd4b20d4b1aa423c048c33e00382370fe0239017ddd10b89dcc01ad1b301791ae00717340101731028823b0a280004b352c8352c6a508f01230cec00e08e411908dc280781013b7724139479804746ac01b5da40635cb003608ec28a00013004b14d4b1a8c23c048c32e0044c2d0b68c290e64c2b0e68c270e60c250e5cc2307b8c210b64000729cc3030b83260dbddc10ed40009ea93184c513104c213004bf52d84b512cd4b212c54b052bd46890e54224e642388300001411f0f9011d02bc0007299724468c12204802d5002c6ab0d346a90d306a70d2c6a50d286a30d2469f05340005c946ae1ab06a00b1c00f1f0c0541efc05a1ef40591eec05360f800908d800e08e40d01f140311f0403b1ee403a1f2c30d08ec28a000189b4c612bd1f207c608f02c6003c7c303007bf02fc7bd02987bb02207c500c47c100ec7b900e87c706fd87f020984f026184700e1843012189a00f87cb0c340004c612fd4b352c54b047c808f40090b102c4468c1521f1c08560fc0cf626803e08f0219352806f352409e351c2a335142a2350c2a135042a034fc29f34f429e34ec29d659006a4250270422008a6560035423007d657004942700c265b00d3,
0x1164c0004234065610c0484b000437b780b34244055611c0384b100447b8809b4264131613c0984b3005d7ba80b6432419861fc0824bf004e7c680b772cc3281abc0019eac00c1a840185ca4020469802665700491a8c0365cb401b46a8013658009a1a940405cd405e46c803765a00d21aa40b95d940ee47880e7666014316443139a44002506c4194fbc41650584184f984144f784134f6841200010e54254e67238c7c71ab035108f412300200060c500102c4c4362c443162c3c4352c343152c2c3142c243132c1c4342c54007000269016440080c4c0102c441a22c4c0e86e601686fa02030010008000c13c2c3c1bd2c341802c2c17f2c2417e2c1c1bc599c0fc585c18a2c540079a4400200010e5425458d0020006080c0102c4c4692c444682c3c1bd2c341802c2c17f2c2417e2c1c1bc163000d16243b3161c3ad4330066428005c620805061580394c040454b5406c7c7c17b7bcc1b9667003c65c004b479804746e802c164446c163c46b30a03275da41005cf422c164c0002c540079a440024234065610c0484b000437b780b34244055611c0384b100447b8809b506c4194fbc4164f784134f684120000e6730b88e31f1c6ac1a9c58a161035108f412300200060c9c00800142fa000c13c586818c585c12a0001098425458b00200060f38008000c20000143d2593c0fb584818900010cd424058900200060ecc008000c271001426a588c14a583812900010a1423058700200060eb40102c2c1582c241572c441a22c341e52c4c0e82c3c1356e541676e441656e601686fa02030010008000c13c2c1c0b8599c0a0585c0d72c540079a4400200010e54255090423058500200060e6c00b1aac4381a9c4371abc00100027aa30846ac1aa06a41a886a01a7839a0040b13118cb0f1184b0702e0b111188b0d1180b0b117cb091178584003458f0cb058b0cac5890ca85870ca45910cb458d0a9cc200a945930000b15001c0009a40c2e1ab069f048c0080e6400b1aac3281a9c3271a7c2a530b40c630a413730842dc0001cb31ab86ac1aa06a41a886a0048c32808a97240b546ad0d2412100186af00040009ea9ca6468c1220e6032630bc39b0001ca74220c300e5c083787035408e000e77002da08ec28a00013184af51ff43947c808f02360d5034d1f1c12f1f0c0541efc05a1ef40591eec053000183f42207c80e4021908f40cf352806f60f8152352409e351c2a335142a2350c2a135042a034fc29f34f429e34ec29da31417d353430e00012bd468c7c90d6c0671f1834d1f0c0541efc05a1ef40591eec053626c0f060f800908d800e08e4083787035477002da08f42e208ec28a00013184bf52cd4b152c14af51ff43950891f2035501bcd4b0254d490580d3b0054d3d0088d3f008cd410090d430058d450068d47005cd4d0c380007871dc147fd0e50d5000f1f140bd1f040bc1ee40bb1f2c30d000183f1f207c61f087be1ef07ba0d3400f1f140bd1f040bc1ee40bb60f80091f0c0e21efc0e11ef41051eec0e008d800e626c2c608e405f1f1c18277303ad1f2c30d08ec28aa31417d00013184b212bd4254d491f2023c0d2c00f1f1c0671f140bd1f0c0541f040bc1efc05a1ef40591eec0531ee40bb626c0d060f803d08e000e08dc0ef1f2c30d08ec28a0001dc04c612bd43947c808f02da034189a0968238003823703bddc10ed51a30d2972508a86ad0d2423d0b881230b68d4a00847c90abd2c90095ee702d196401a909409c0c31000c6af0004121001a7ab001269100fd0e4067d09c030908c01f508802288e000c08d306708db06748df067995c012596c034c8d507548d707588d9075c8dd076195800d52c0010dede02cd2c40111ee2026d2cc0175eea02d92fc0139f1a02dd31901c9f370a1ce66048423b0a293e30c2c8e7101a8c505f54330fa941610613e610513de104d3da10493d610453ea105400066d52bd39908e42388351096834d74080c972c80c730b8326047800572982d504740af00017244c612c84af51a34395095352cc301f2023c04881200d283b330b443f30a443d308443900027aa1ab41220d240c772cc27830b8326047800572982d504740af000172446b91a34254c3004881200ba400f1f0c0c01efc0bf1ef40a61eec0881f1c1301f140311f0403b1ee403a61fc082613c098611c038610c04860fc0cf626803e1f2c30d00013184bf52cd4b152c14af50891f2023d0b881301f1800f60fc0cf1f140f71f0c1251f040f61efc1241ef41231eec1221ee40f508f02c7351c017351401a350c016350402434fc02334f402234ec015770001e46880335c9422a1ab42e24240155658009a42601dd65a00d243201df66601431abc0014b240257b9c0b4659006a4250270422008a6560035423007d657004942700c265b00d335280219eac0049a4403f1f242af1f2c30d4fa84154f684124f584114f8c30b50584184f984144f7841300013184af50e5399ce6423888e10d44123,
0x110553d610453da10493e30c2d41610613e610513de104cd4d0c380004c612bd4394e672384351048c2230020005013d60b070858f064458d09005850b645910c4c00700505930000003032db8d0680b15001c0009a4109d4224008088800d162c1c21624223161c222000160b1648590163858c16101c20040b130680b110b44b0f08f4b0d0b40b0b0b3cb0908f0b070e040006e34b1406802746fa40e800100082c48010000c06d2c442162c3c2152c342142c2c28b2c242132c1c212582c128001c0142c540070002690422458f0020191002000505ac00301b5666064560b04a058e003458d090058b0cbc5890c9c5870c585850b645910c4c0090b550c808cd09c0d990980b0109008bd08c08b908804bd87e06e18520fe584e08358460831842082983e00242360038239020de1c0254d4a01bcd490608d470a70d450a6cd430a68d410a64d3f0a60d3d0a5cd3b0a587c6092823d0c545930002691000800701190e50c507c90d6e7ab00311fe07891a2015995800d52c0010dede02cd2c40111ee2026d2cc0175eea02d92d00f0deee101d2fc0139f1a02dd31901c9f370a1c23b0a28d4d0c3a8c505f54330fa941610613ea10553e610513de104d3da10493d6104400066d52bd399c8e30d4416b002000505ac00301b5666064560b04a058e003458d090058b0cbc5890c9c5870c585850b645910c4c0090b550c806a909c0b8d0980935090092d08c0929e000a0ddd40c19dd00a05dc80505dc405c987f0db98530d9584f0d8d847074184307347c4003c7c10cc07b90a9508800acd4801bcd4b0254d47005cd450068d430058d410090d3f008cd3d0088d3b0055e1d020ddc000f42380038237002583f0d347c303887bf03847bd04147bb038189b0b1859300026910008007011823d0c547c90d6c7cb0c34d4d0c3823b0a280009ea93184bf52d14b352c54b052bd47fd1a343907c60928008001416b000c06d5998191582c128163800d1634240162c32f1624327161c31616142d9164431300242d543201aa42702e3426024d424024b423024a7800283775030677402817720141771017261fc36d614c364613c362611c1cf610c1cc164c0009a44002001c04600012fd4b452cd4b152c1439108935247c108e43300680b120041b8c013cb1104d80040021be9090000301b4b0f06f4b0d0600b0b05fcb0905f8b0706f160b0890b15001e6910008000427508916340080018240002000505ac00301b5666071960b070800701180004391089162c0080cbc008001416b000c06d5998190582c223001c04600010e442245890020327002000505ac00301b566604b160b088800701180004391089161c0080c580102c4c1a02c442d12c3c23d2c342d02c2c2cf2c2423c6e3004f0010008000c06d2c1c0b8582c1c12c540079a440020001089161400800182d90034591053058d03f0585028058f03e858b0630589062458704a5666033164b07fd61b09bd61307f160f07e859300026910008007011800043910c9426509142340090b5400d164414c16340fc16140a0163c0fa162c18c1624189161c12959980cc592c1ff586c26f584c1fc583c1fa00202a504882d543201aa426024d424024b423024a1a7800b78002837740281772014177101721aac3341a9c3321ab41871aa43331a943311a8c3301a8432f61fc36a613c35f611c1ce610c1cb1abc001164c0009a44002001c04600027aa4bf52cd4b152c1468d0e44224d4a35247c81ee42390a9446d30b8326047800572982d5048400630c40031a7800b1aa43331a943311a9c3321a8432f1a8c3301aac33404740af5c9422a1abc0011ab418700027aa468cd4a35247c81ee41220b54242729c2d930b839930802a5000269042246ac1a7c12300202a5003c7c303007bf02fc7bd02987bb02207c7038c7c500c47c100ec7b900e987f020984f026184700e1843012189a00f87cb0c340004c612fd4b352c54b050e41f2023d0c5400b1aac0791a9c0871a7c0705cc001c46bc04165940b47b980254b20034612c05b42543141ab42be1aa40b91a940401a8c0361a840185e040b05d940ee5cd405e5cb401b5ca40200488398729c3971f1800f1f0c0c01efc0bf1ef40a61eec0881f140311f0403b1ee403a00242c461fc082613c098611c038610c048626803e08f035408dc00960fc390001c02f42243554b000437b780b34b100447b8809b4b3005d7ba80b64bf004e7c680b74698026657004946a8013658009a46c803765a00d247880e766601431abc00130c40039eac00c1f2435b468805665600354f8c30b1f2c30d4f5841150584184f984144f784134f6841200013184af51ff4394e67238c3510c5000800141fe000c13c59280fa585c18b163800d163420316243b3161c3ad4330066428005c620805061580394c040454b5406c7c7c17b7bcc1b9667003c65c004b479804746e802c5da41015cf41501aa800b1a9c327162c3ce161439b1a7c39930bc0c7,
0x103606a7021c6a5028869f01c1768011d73c00b173000701220e611e704ed1bb03291af01ad1a20970d4a01bcd4900acd47005cd450068d430058d410090d3f008cd3d0088d3b0055e050465dd90265dcd017ddc000f4238003823700246af0005ca70e5cc31000cd4d0c3823b0a280009ea983e4c012d44b212bd425108808f019c002c6ad028c6ab01e46a7021c69f01c06a902e46a501006a300d86a10061730007176503b9735017972d006d72900801220e611af05891e20bd51b20bc91aa0bc11a60bbd1a2043ce6400847c9088cd4b067023d06792c0010d2c401112cc01752fc0139ede03c9ee20471eea05e9f1a047995d01f596105559690775999077d08d0be10910f450990f550c90f64002002000508f164b08a561b08a1613089d60f08952bc010800701186af00052c90095ee701dd2d501b1ef303513010114e6604848e50965f1f0181ca70e5cc31000e7ab00110890644009034c593000269100fd09501a996501d90a1039997102110cd01c599d02703520074357014435103090e505599b505ad3da10493de104d3e6105141610603550fdd4330fa941b10653ef10593e30c2e8c505f40007b6d31823888e11634155002c6ad028c6ab01e46a7021c69f01c06a902e46a501006a300d86a10061730007176503b9735017972d006d72900801220e611af05891e20bd51b20bc91aa0bc11a60bbd1a2043ce6400847c9088cd4b067023d06792fc01392cc01752c401112c0010df1a0479eea05e9ee20471ede03c9999077d9690775961055595d01f50c909c909909b509109ad08d0599bcd0e39b9d0b51b9508fdb910684b120040b1104d9be909d52bc0108b15001c6af00052c90095ee701dd2d501b1ef303513010114e6604848e50965f1f0181ca70e5cc31000e7ab0011089064560f0895613089d61b08a164b08a4b0706f0b0905f8b0b05fcb0d0600b0f06f4009034c593000109501a996501d90a1039997102110cd01c599d02703520074357014435103090e505599b505ae69100fd41610613e610513de104d3da10483550fdd4330fa941b10653ef10593e30c2e8c505f40007b6d31823888e1163400508f006f352409e351c2a335142a2350c2a135042a034fc29f34f429e34ec29d353430ea31417d0000d4a1f2422301d011e0015cb3043411d0160c2e0a9d73101c069e06746a30dd06a10bb46ad0d246a90ec86a50ea51e602a11ba040d1ae02f812303e51e304111b304c91ab03791a70375882014185600e584a00d07c80c5587f020984f026184700e18430120121001a7ab00100009a413184c012fd4b512cd4b212c54b050e4425058d08f419e01d1cb3043411e0014c2e004411d0160c2d0a54c2b0c88c290a50c270c84c250a4cc230a4973101e46aa002c6a70674c210e6812100186af0004c31000c6ad0d240009ea91af42506a81a906a21a8069e048819d0044c2f0434c2d0318c2b0241cb201d011e001411d0160c290860c270c70c250a3cc230a39731021c1210018c31000c0009ea91af4250c201a9c122067400b1ab40a31aac0791a9c0871a7c0701a8c32e5cc001c1aa433e1a9433b1a8434c048839846bc06b468815f773405f770003d08e000e08dc00960fc3901f2421904840061abc001729c39730c400308ec28aa31417d00027aa4c012fd4b512cd4b212c54b052bd4251088352c23c0670224582804f163000d0010008163c191162c32f1624327161c31616142d9000c0cb001c046164c0006e341a02c540071644313000269043910890020191003458903ec587052858f062c58b04a8591053058d03f0585028164e05a562206b161603ad666033000043910cc42810941648009034c2d5002022243201df42700c242601dd4240155423007d422008a666014365b00d365a00d2658009a657004965600359a4403f50584184fa84154f984144f784134f684124f5841100010e42384351030822a5c9034a1ab4349048c223352806f352434b4b240257b9c0b4351c017351401a350c016350402434fc02334f402234ec015659006a77002da30c40031abc001048427f425027008f42e29eac28947fc164468810f1f242af9a4403f439019f42700c2423007d422008a399025a2380030238c16b4c640724bf004e4b3005d4b100444b000434af00423998121239425923741d823641d7235c1d623541d57cdc2877c680b765b00d37ba80b67b8809b7b780b3657004965600350d4001d0d5c3730d4c17c237c19e236c19d234c19c353430e4f8c30b239c406a31417d50cc3ea50584184fa84154f984144f784134f684124f584110d543f70001edb66d416b0b1c6ad027cd4a01bcd3b0054d3f008cd47005cd450068d3d0088d410090d430059dc00b68d490d2c23d0b892c0010dede02cd2c40111ee2026d2cc0175eea02d92fc0139f1a02dc7c90abd2c90095ee702d196401a909409c108c01f595c01240080889088022995800d509c030996c034e69100fd3ea,
0x105e0352007435100d47c9027859300026910514585035c58b04a858d062858f062c591070ce660620e5b1134e551128e591130e5d1138e5f113ce57112ce611140e630c90e650c9423b0a2a8c505f54330fa941b10653ef10593d610443550fde9df0f50e691040000656161735248e31ef035600242400d347c303887bf03847bb038183e002589b0b1823600387c70608239026423d0555dd80b950e503b10a006b166604b162305287c9027823b0a2a8c505f40007b6d3184b512bd47f8d491ef05870024240007435302103510125970012d95d00991ba00b11a7008173d018972800606a0002c6a908f06ab04046a704006a503fc6a3018c69f0365768011c6ad027c357048199d066c3550fdd3ef10593da104941b106400047988e31ab8123002423d0074351050c35301d9999039d96401051e303b91ae007176402e573103603550fdd41610613e30c2c000238c6a90d5812308f004146b804c65940b477300817b980254f8c30b000184a4b24e67352c8e30d4423907b404b46e807f65c41b977600b27bc806c4fbc41600018564b54e67352c8e30d4423907b045a04883981ab00d5729c326398c32430c40039eac00ca77c3d40002690468cd4830b88e323807c607ac3154bf004e4b3005d4b100444b000437c680b77ba80b67b8809b7b780b30d4001d0d4c0c21f240a91f1c0e31f140311f0403b1ee403a626803e399812123942590d5c05166d416b50584184f984144f784134f684120d543f750cc3eaa31417d0001edb4c611fe439023d055400f1ef40c11eec1021f0c0a71efc0df6208050615803961280344c040454b5406c4b240257c7c0607bcc0d47b9c0771f2c30d506c4194fbc4164f8c30b0000e671f207c61f107c01ee035308f40c200291fe02a48e201f47c8003d89a00f931901c87c7016c7c501f07c102247b901edf3702747bd03047bb04087c3029c7bf037d882014185600e584a00d023c067183f06790890644009034d30101150cd01c52d501b10a103992c9009509501a9f1f018199d0271ef303519710211ee701dd96501d83520074351030a7ab0010593000269100fd0e505592bc0108e6604848e5096435701459b505ac7cb0c354330fa941b10653ef10593e30c2c3550fde8c505f40007b6c8e101f40113094091308c24530bc10d30b40c630ac09030a4137309c0c573a80ce72f80ed72c80740478005047405830841815da40d95cf40fe5cc40701a7819d1a8407d1a8c23c1aa41df1a941dd47980a846e810346b80be048c0f91f2000f1f1c0e31f140311f0403b1ee403a626803e1634155048400630c40031efc0df1f0c0a761280341eec10261580391ef40c1620805008f019c9eac0044b240257b9c0774b5406c7bcc0d44c040457c7c06060fc19e4af004239981212394259422419100240d3164c0009a4403f425406a659407642840e665c40844334071667409c0d4801d0d5c0510d440c2439415666d416b1f2c30d0d543f750cc3ea506c4194fbc4164f8c30ba31417d0001edb4c608e2238407d0518b0800405860034b130684b110790b0f078cb0d08f8b0b0e0cb070e085850525b900f4160e0be0002002000507ad08c01f458f061858b0878589061595c03c8c2f056dedf010dcbe03b52c1012011e0015842037411d05bd1a60bb573d01880070118b15001c12100185910c4c009034c593000109501a996501d90a1039997102110cd01c599d02711ba040d85600e52d501b1ef303506ad0d267ab001269100fc12303e53da10493ef105941b10653e30c2c0004390e6723847c91a8458c0d4c23d01f40102c4c1a12c3c1e36e401662c1c0b8583c149161000d2c441362c341ed2c2c1ec2c241eb161c2ad6fa4275585c26c164c0002c54007164431300026904391094423458e163058a162000800141eb0040b130e54b0f0e50b070e48b1104d8b0d07b4b0b07b0b0907adbdc0f7dbe909d400400200030f7565b08f10d80df99a80c29f2b0f2d30d100d88e0dc51f209f5cf60920c2a004458f11a858b119cc2f0248c2d0690c2907ccc270321cea033811e001411d05c0c2506f8c23085cc210a35769018c0070118b15001c1210018c31000c5910c4c009034c593000109501a996501d90a1039997102110cd01c599d02711e602a188201413010115f1f01806ad0d267ab001269100fc12303e5426106d41b10653ef10593e30c2c0004390e6723847c91a8c58c0d4c23d08f000d1624346161c3451614344000165b1648590163858c162823c0044c2f0434c2d0319cb201d011e001411d0160c2b0a44c290c80c270c7cc250c78c230a40c210c7573103601210018c31000c0009ea91af42506a904881df0044c2f0434c2d0318c2b0240c2904ddcb201d011e001411d0160c270c6cc250c68c230c64c210c6173102881210018c31000c0009ea91af42506a504881dd07291a30d6c7c80e4000060fd2bd422019e002c6a3018c6a101886ad028c6ab01e46a9,
0x1770001e35280211f2435b30bc0c7468803372cc3285c9422a1abc001238407d4af00424b240254c6407239941647cdc09d398c3c07b9c0770d4801d0d4403565641d5239406e0d5c05166d416b1ab409f1a840ba1a8c0a51a940da1aa40db5e040b01f2c30d50cc3eaa77c3d439981214f584110d543f74f8c30b00027aa7b6d1ff46bd095238812300241d70d347c7019c7c301507bf01687bd01647bb014d89b03c183e002400078753184af50e51f2023707603f608d800e612819608f40851f180d59a4400235242ea001c04608ec28a0001e1d77352c843910953988c2e23806ac08e01d70d550e4011908800bc00600087c906ee69000100009ead3184bf52cd4b152c14af51ff0758030237c107236c106234c0e4238407d2354108235c109236410a237410b66d416b239c4060001edb65648e423881d500c08e101a88df041c8dd07608db04188d9075c8d707588d507548d3039196501d995805e0352007435103c48e501b88e710193e30c2d3d610443550fde9df0f50e6604840007b69095238835601a800b1aac2b71a9c2b65cd01b072dc24442642d5432024642401f173981b172b816c5d942745cb42701abc0019eac0049a4428800011e346cd1ab439108d30bc6ac1aa06a41a886a01a7811f0024244002c6ab0adc6a70ad973406c1cb709110990b550c80919ce606c576509d109007c5cae05b172d09c069f062108c09291e2039d1b200dd1aa004d1a60099998050d9680349960026995c012435000743530275f3601c9318055400806450e503246a9036c6a503686a302946a102e9d03025978106cc11e0c8e6910a210880e5cc2e0c99ca60e606ad0d24c31000c6af00051ff00291a2015a7ab00319b505ac8e209b1eda05848d303908d507548d707588d9075c8db04188dd07608df041c35705e541610613e610513de104d3da10483550fdd4330fa8e6604853d6104400065652bd08f412209d400b1aac3581a9c35700017651ab86ac1aa06a41a886a01a78274002c6ab0d486a70d440005cb46ae1ab06a81a906a21a8069e09c02d54320246426024442401f173981b172d81b072b816c5d941515cd414f5cb414e00011e346cd1ab439108d30bc69f047c00906201883994183398c2a43984457397c4563974455396c4543964453395c4523954451239012139a4410a77c3d4a31417d0000e66048407d23800307b68161239406e239c406a77c3d400012bd399c8e223788dc23688d823588d4234835609b03291618259000269030b86ac1a7c584096424330b001172a820530a42185ca41c730c400300027aa469cc2e30a8c263090c2230806a7048811f03e400b1a940ff1aa42ba1aac12e1a9c12d1a7c0a45da01705cf016f5e000800470005047c3b430b40ae30a40ad308409374082ec1a842ed1a8c37400011ff479d1e246ed1b246a91a6468908930c06ae1ab012204800bd002c6ab04b86a704b469f0291780020011c001411f0ed0c2d02b8c2902b4c21024dd020bb06a90ec86a50ea46a30dd06a10bb46ad0d251e304111b304c91ab03791a7037412303e51e602a11ba040d1ae02f91fe02a587f020984f026184700e18430121882014185600e584a00d07c80b8989a00f823c003823902ed088007d60b09b05850281666033012100186af0004c31000e7ab00126910008007011823703bc23b0a2800077013184c012fd4b512cd4b212c54b052bd46890e400240bc034d0cd06650a10b0509506587c6003c7c907287c502f47c102f07b902ec7c308d07bf08c87bd08c47bb08c183e00f588305dd85706dd84b05d05930ac966603307cb0c3400077013004b512c84af51a2439023900240bb070858f04a058d03f059105305930ac8000599d60b161026c0970d450068d410090d3f008cd3d008800077051a2352025a003458f0cb058b0cac5910cb458d0a9c5890ca859300000009a40c2e1ab069f1618584096434b08f42e21f2409e352025c351401a350402434fc02334f4022770036f43900cc42500eb422001f599c0a0585c0d7582c1c1a31417d00027aa4c613144c413084c012fd4b612d44b352c84b152c14af51a21614009093400b1aac12e1a9c12d1a7c0a41a940401a8c0361a841c85e000125cd405e5cb401b5da41711aa423c1ab409f048824a47fc00a46c803746a8013469802666d416b65a00d2658009a65700497b680f10d4001d46880560d5c1791abc0014f984144f784134f684124f584110d543f700027aa65651e742308e30d48009092c00b1aac22b1a9c1c71a7c0fd1aa40db1a940da1a8c0a51a840ba5ca02055e041b372ac39c047832330b832672983981ab43491abc00130c400300027aa47f91a7468d08c048824a0d347c303887bf03847bb038183e002589b0b1823600387c70608239046423d0555e0409450e503b10cc05a5666064164f03ec5880034587090131901c91ff002930101152d501b12bc0109f3702759b505f1f1f0181ef30351eda,
0x11f1c0671f0c0e21efc0e11ef41051eec0e0626c25b08e000e08dc0094af00427b6806a4c640724b240250d5c0b57cdc09d7b9c07765940761f2c30d39981214f7841308ec28a4f8c30b50cc3ea0001dcc772183e43950953520d443500d3e34f08e21f2035308f027409d08d305500007b6d961238816a03a0b090904b0b07a4b070565ba40f5dbd00805be805a800043950cd42850952c50003056400d163c18b162c29d2c241576e441652c2c1586e54167164c000164431300026904255090423058c16205861610008001429e0b4cb120041b9805a0b110858b0f0854b0d0850b070849617062cb15001c0009a410952c28b08163c008001418b0688b100040b130b4cb0f0e15b9805a0b0d0c48b070c3d61704a8b15001c0009a410952c28b08162c008001429d010d2c1082dede03c9dc5043995d0098e6604853da10480004698d4b238c35308dc28001112c50a01ee20471dc904e5961004ce6604853de104c00046a8d4b238c35308dc27801bcd490608d470a70d450a6cd430a68d410a64d3f0a60d3d0a5cd3b0a587c6003c7c508847c30aac7c108807bf0aa87bd0aa47bb0aa07b9061cd4d0c3a8c505f47cb0c340009ea8d4a1f206ad08f0224055423c06710e50325095031dd0309f9cb30fa57800295730065183f06792bc0108e6604840009ea9edb4c613004b512c847f91ae4220c2f1a8c11d070819c08f415542540c743940c972cc278740c09660fc19e4af0042399812100027aa7b6d3184c012d44b211fe46b908830bc11f07041c21644335163c128163422416141c1000160b16481280044c2d02b8c2902b4c21024cc2b07c8c270568c2f02b0c250310c2303a5d02044dce70821cb705b9caf01cdcab033411e001411d02017810a0c6a90ec86a50ea46a30dd06a10bb51fe07891e6066d1e307811ba08e91b307791ae08dd1ab076d1a707699b4014599c0481999047d9700509969047596402d5961034595d03cc12100186af0004c31000c6ad0d254330fa941b106541610613ef10593e610513e30c2d3de104d3da10480009ea9091238c357048828909d08d305519600471ee301112c500e184603791aa01cc11e001411d06c9cae02b1ceb0248c2e03551e602a0d4902787c8003c7c701987bd03047bb04087c501f07c3029c7c102247bf037c7b901ed882014185600e584a00d130101152d501b12c90095f1f0181ef30351ee701dc23c0038352007423900f435100d5dc10ed5959075412100186ad0d267ab00108e101f4e65043c23700248e501b835701459b505adeda05853de104ce6604868c505f47cb0c3541b10653ef10593e30c2c23b0a283550fdd3d610454330faa9df0f500009a4183e4af51a2433109139888e204881350040b110688b0d0794b1303a0b0f04d5b980be5be805a800043950952c50b0a2c20b06000c0e8002000507f800304f164a03e9617062c0004321095163c0080018287002c6ab04b86a704b469f02900005e046ae1ab06a81a906a21a802830af52fc01392cc01752c401112c0010df1a0479eea05e9ee20471ede03c99990b319690771961055195d06688d20a052c90095ee701dd31107ddf2f083d31507e1f33084189a00f931901c9f370274352007435100d595907548e501b835701459b505ac23700267ab06ecd4902791a3054983f033d2bc0108e66048541610613e610513de104d3da104a8c505f54330faa9df0f513d610443550fdd42f107542b10713e30c2c0007b6d0e542248e21f2423d0a042bd4bf004e4b3005d7c6811e7ba817a66642ce65a42392378030236c2814b100447b8811c65842744b000437b780f26574246238407d2354108235c109236410a237410b4b240257b9c0774c441f77cbc20f4c541f87ccc210626803e4c640727cdc09d0d4801d0d4403565641d5239406e0d5c05166d416b08dc0099eac1bb352409e468c15260fc0cf4af0042399812150584184f98414239c4064f784134f68412a31417d50cc3eaa77c3d44f584110d543f750bc41d50ac41c4f8c30b0001edb439508923888d21f2423d0a042bd4bf004e4b3005d7c6811e7ba817a66642cd65a42384b240257b9c0774c441f77cbc20f4c541f87ccc210626803e4c640727cdc09d08dc0099eac1bb352409e468c15260fc0cf399812150584184f98414a31417d50cc3ea50bc41d50ac41c4f8c30b00012c54b052bd4395089236c7c90d4c23d0a04030237c236236c235238407d2354108235c109236410a237410b239406e0d5c05166d416b239c40650cc3eaa77c3d439981210001edb65848e2234827400c08df0b248db0b208e101f48d504208d704248d904288dd042c8e501b835701459b505ac8e710194330faa9df0f50e6604840007b6d95d23888d2091800f1f140f71f0c1251f040f61efc1241ef41231eec1221ee40f51f1c1bf08f035408dc1d843901d708e4083351c017351401a350c016350402434fc02334f402234ec015773006b7870095,
0x10244c210b7976805c1cea06c86a30dd06ad0d251e6015c1230a7c5870eb4009007de0401d50a0017109904c5091015508d019508904c188301987c6003c7c5065c7c107487b9074560b04a0593000012100186af0004c31000d83f08252bd0585edb0dcd1a70251dc502c51ab01f8d4a0084e65060e7ab001269100080070065dc9025c7bb022184305012c101a07bd029984705cd2c501a596103447bf02fd84f05d52cd023196904747c3030187f05d92fd02ad999047c23800382370a812c801292d402a99700509318023d9b401447c9086423d02188e400c08d903e0e5b09848d70358e5909808d500b595d03cc8df0870e61098c8dd00b996402d48db086ce5d09888d30868e55097c8e10610e63099035607543530181f1e01147cb0c34e66048541b10653e30c2d3da10488e710194330fa93ef105823b0a2941610613e610513de104e9df0f50000615d30143308e2047413c0040b0d0798b0b0560b1307a0b110b58b0f079cb090905b9d07f5b95059dba406ac004002000304f1094016cb0702e16230711617035d84a02045840035dcd013058f061858d087c58b087858906151af0a885930000b15001dee6009588301985910c4c6ad0d267ab001269100080070064e6604840004b552c946990cc42850984240d4b30b87c71a8458608f0239048800804f001130bc092309409173a81b2479805778100754c001df238c14330b40c630ac09030a4137309c0c508e000e478c27a72c820608dc282047000539943c6776407f047c1af46ec2ed0d4c077048400630c4003395c3c47bc806c5ca00185d942bb3084317308c28c9eac0049a44002001c01908ec28a39981214f8c30b0001ee762092d546bd1a64330d4b1a8423c04882a20074351050c3570875999039c3550fdd41610600004788e64238c352050c03023841e123940c3235c0272354126237c21c2374127236c21b23640f8234c21a667012065840d10d581d539543ba396c3bc39743bd397c3be39843bf0d4c077239c406506c4194f784134f8c30b0001ee74c010cc39588e2077c01130940c4308c24530bc10d30b40c630ac09030a4137309c0c572bc07372f80ed72c8074047800530841815cf40fe5cc407004740801a7819d5e042831a842ed04840061abc00130c40031ab43491a941dd1aa41df00027aa47fd1bb46bd1aa46990941a88122077400b1aac1011a9c1001a7c0d95da00ce0478005047408073ac0925e0428330b80d51a8c3741a842ed1aa43b21a943a947f804d35241f6479805746e807f46b804c787011b781007577600b27730081626c03a620c153615c1d1612c07b1ee000f1f142a21f042a104840061abc0011ab43499eac0041f2c30d00026904c653014b552c947891b246a91a64330e62352c8e01f207c61f087be1ef07ba08e41220a8400b1aac1011a9c1001a7c0d95da00ce0478005047408073ac0925e0428330b80d51a8c3741a842ed1aa43b21a943a947f804d35241f6479805746e807f46b804c787011b781007577600b27730081626c031620c134615c197612c07c04840061abc0011ab43499eac00400026904c653014b552c947891b246a91a64330e62352c8e01f187c508e41220a8800b1aac1011a9c1001a7c0d95da00ce0478005047408073ac0925e0428330b80d51a8c3741a842ed1aa43b21a943a947f804d35241f6479805746e807f46b804c787011b781007577600b27730081626c03b620c133615c1d2612c08904840061abc0011ab43499eac00400026904c653014b552c947891b246a91a64330e62352c8e01f187c108e41220a8400f1eec1021f0c0a71f1c0661efc1d31ef40c11f140311f0403b1ee403a61581b661281156208118626811a1f2c30d00013194c052d54b250cc1f202370a802193528223a31417d00007c908f0219003c7bb04087c3029c7c701987bf074c7bd03047c500c47c100ec7b900e985606d984a0455882046189a04682360038239025ddc801f91aa09dd72d0a7cd4a00846af00047cb0c3423b0a280009ea93194c052d54b252c44af10cc4240e6423887c808f01230a7c30408d800e773404c08e411446bc16d770001e5cc019446880331a882705c9422a1ab43531aa42b51a942b41a842b31a7c14e08ec28a000172d4b252bc4240d4b1ab823c048c29f002000304f00050a7561704a800700500009a41095162c0080a7429d2c2c3112c243100002690425458b00200050a7400d161439b161c3ad163c287162c3ce16243b316342031644313164c000001c0144280379423437543301e1432437b4264377424437642502ca002445d9a4403f65740f365840d165900b565a411d65c0142666411f6670120506c41950584184fbc4164f984144f8c30b4f784134f6841200010e5238435700fc1d57b680f165600350d4001d239406e4f584110d543f7a77c3d4399812100008e20d5835207541ce1ee000f1f141d01f041cf61181414b100447b8811c658416a,
0x1667409c0d481d5239c4064f58411506c4194fbc4164f8c30b50cc3eaa77c3d439981210001eda43308e20d5808a034c00806450a1039908802290e5055909501a995805e08e000c1edb05a88df08d88db08d48d305505930002691000800700648e501b99b505f08d5022c8d7039596501d88d9023597102108dd023999d027035207553d610448e7101941b10653ef10593e30c2d4330faa9df0f50e66048400065850cc2388356086823c0d5c1c000008e31aa412305ec2831ab42bc1a940401a8c0361a840185e000125da00475cd405e5cb401b5ca402047fc00a479c03c46c803746a8013469802666d416b667417b65a00d2658009a65700497b680f10d4001d1aa423c0d5c1c0048821a238813c0d4c0607c780451abc0019eac0049a44002001c019506c4194f984144f784134f684124f584110d543f739981210001301433013c0a0d78002006a10bb46a90ec86a50ea46a30dd11fe07891e6066d1e307811ba08e91b307791ae08dd1ab076d1a707699b4014599c0481999047d9700509969047596402d5961034595d03cc356007435100d595901591a302bc11c086972508a86ad0d2412100186af00067ab0012691000800700643530181f1e01148e204f14330fa941b106541610613ef10593e610513e30c2d3de104d3da10483550fdd3d61044e6604840004c050cc048821a08b11e307811b307791ab076d1a70769999047d9690475961034595d03cc356007435105ed99c00f11e6086811e0014121001a7ab0012691000800700643530181f1e01148e204f141610613e610513de104d3da10483550fdd41b1064e6604840004c050cc048811c08682441a7c188002000843940c91a940da1a8c0a5001404f000c0cb740c096423024a5e041b3422039730b832647fc00a729839846c803746a8013469802666d416b468805665a00d2658009a65700497b680f165600350d4001d1aa41c91a841c847881430d5c21d5da427c39943c8582c128164c0006e341a02c5400730c40030d4c0601ab43499eac0049a440024f984144f784134f684124f584110d543f7506c4190001f1f47988e3048811f001821a01d5e05015d88301991e708b07c60a84123088811d04f07c303011b70b907bf02fc7bd02987bb02211ab01f91e303a91b304e91a702511a3007987f05d9dd50fed84f05d584705cd8430501dc9025de01045ddd10459dc502c5dc104502380038d4a00842370a807c90865318023d2d402a92c801292fd02ad2d10b2d2cd02312c501a52c101a023d0218e65060c8e400c12bd05848dd00b88d500b48e106108d703588df08708db086c8d903e08d30869edb0dcd9b40145999047d970050996d0c25969047596402d5961034595d03cc35607567ab001269100080070064e55097ce590980e5b0984e5d0988e61098ce6309903530181f1e011423b0a2a9df0f508e71018e6604854330fa941610613ef10593ea10553e610513e30c2d3de104d3da104941b10640004c050cc238813c088909c0d590880648009027c6ac08a97380fb172400cc6af00067ab00100009a411b64688123088801130bc09230b41a430a41f373a80ce30841815da40d91a782181aa40b930ac1f21a94040309c15a1a84018308c0e930940c45d9427b739c2085cd427972dc16e5ca41af72ac0cd72bc0731a8c3740478005048400630c40039eac0049a44002001c01900011e747891b246a91a64330122047022c0044c2f0248c2d0691cea0338c29086176904006a6002c6ab08b0c210e686af0004c31000c6ad0d267ab001269100080070064000479d0cc30a8c263090c221aa06a41a886a01a78122047c2180248c2e0045cea0338c2d0a54c290a517690404c31000e7ab001269100080070064000479d0cc30a8c263090c2230806ab048811f08b001130bc15b30b43a072f80ed30a42185cf422c30c400300027aa46ed0a030a8c263090c2230806a7048811f08780ff1a9000b5da01701a8c37447980577810075620c0661f182a11ab4349048c3ef1aac1501aa42ba1a9c22c1a840621a7c0fe5cf016f46e807f77600b2615c13c04840061abc001469c09477140b146cc13a7744116478c0ea780411746ac07e352802139941839eac0049a44002001c01977240971eec088610c1404b040681ef40a6611c1734b1406965840d11efc0bf613c1754b3408c65a411d1f0c0c061fc1764bf40ab666411f08e000e08dc2a04b2004a4b500aa65c01424c6008f66d00511f2421908f4086239003023640f8396c261235c0d63964260235402d65740f3237c21c3984263237402e65900b5236c21b3974262234c21a395425f2384184398c2640d581d50d4c0607c780453998121506c4194f8c30b4f68412239c40650cc3ea4fbc41608ec28a50584184f984144f78413a77c3d4000130143308e2047413c0044c2b0a44c230a406a8002c6a104f06ab04046a704006a503fc69f0364c2f0248c2d0690c2907ccc270320c25,
0x1003c01d0d543f700003560d48350007400e08ec28a000023c08e02360038129161800d583c1fa163c0fa16441c5163418e162c18d16240fb161412b423022e592c1ff5938169610820a00200084b00043001404f000c0cb7b780f2422019e657421c43202331f1834d1f0c0541efc05a1ef40591eec05361f81b860f800908d800e08f421b08e411935241f6351c017350c01634ec015781013b770001e35280211f2435b46880335c9422a1ab41aa4bf004e7c6811e66640e6237408e236408d235408b4af0042238407d235c027667409c65c408465940767b6808a658421a0d481d5239406e0d5c1e1238c156399411047980475da4100582c128164c0006e341a02c540071abc0019eac0049a44002001c0197c7c1114c0413c39981214f6841208ec28a5058418506c4194fbc4164f8c30ba77c3d400010cc048c10009188d306680007b6d95d238821c03087c702147c503dc7c103d87b903d4e6604840003520d463508d3a1f2035308f421b0020005013c003032d088064972400cd1a306a8009027d60b04a05930001b8d0680b15001e6910008007006400043306ad048c1aa03087c702147c503dc7c103d87b903d423c00382390464d4900acd47005cd430058d3b00542370025e0404eddc0007983f0e40d4a008508902847c90d6d72504f67ab001269100080070064e650441f1f044530104f11e6011d769040035207552bc0109eda022835707848e30558e66048423b0a28000468d0cc1ab412306a800f1f1c0851f140f71f0c1251f040f61efc1241ef41231eec1221ee40f508f000e08e4119351401a35241aa351c2e8350c2e7350425034fc24f34f424e34ec2e6781013b770001e78000ea352815608dc00960fc39042240a1432422d1ab02831a940401a8c0365e000125cd405e5cb401b1f2435b47fc00a5c9413d46c803746a80134af004266d416b46880565d940ee65a00d2658009a7b680f1656003547881430d4001d0d4c09c667003c0d5c1c01abc0019eac0049a44002001c0191a841c81aa41c939941107c7c1114c0413c47980475da41001f2c30d08ec28a39981214f984144f784134f584110d543f7506c41900010cc238c123055806662080501f1800f08f02241f142211f0c2ab1f042201efc2aa1ef42a91eec2a81ee41879eac0049a44002001c0194c0413c1f2c30d00010cc35287c81ab4156003c7c702147c503dc7c304947c103d87bf04907bd048c7bb04887b903d423c00382390264d450068d4906a8d470ba0d430b9cd410940d3f093cd3d0938d3b0b99dd80329dc00079e0003a87cb0c3423b0a280004b511e346ed1a34320d4b1f20236040401d0d440490d4c084657402665c004b0d5c1c0238821b729c1ee47fc0b047883f046e802c46bc16d469c02030882a65e000ba5d942bb5cf40625cc01935ca00181a8000b1aa415646880335c9422a1ab42bc1aac1011a9c1001a940ff1a8c0631a7c0d91abc0019eac0049a44002001c0190d543f74f684124fbc416000176943301230400246234c19a65700f27b7c0434b0420b350425034fc24f34f424e773404c771410e78000ea35280211f2435b4c6407239942f34b5406c4af00427cdc09d7bcc0d47b6808a0d481d50d5c1e14b240257b9c1df04840069eac0049a44002001c019395c1637c7c1114c0413c4f68412399812150cc3ea4fbc4160001ca647f91e346ed1ae46991a343308e21a8421b096cd49058189a00f90e40554237082c23c0d31e1d0134d450069dc000780007b6ddcc7711ca64c612d44b212c147f91a3352cd4034f8d3c1a84120082c03023841e1239404a237c02a236c0292364032234c02823741272354126235c0d6667012065900b5397c2f6396425e4b240257b9c1df395c1637c7c1114c0413c239c406506c4194f8c30b399812100010cc2388357078403023841e1239404a237c02a236c0292364032234c02823741272354126235c0d6667012065900b50d581564b24025396425e7b9c1df238c17b395c163397c2f67c7c1114c0413c239c406506c4194f8c30b399812100010cc1ab06a9048c15601987c60354e630bdcd4905810e40555882014023c0cf92fc0139f1a04799990399e1d0134d4a00847c90d6d2bc01088e101f5eda022931901c88dd02388d902348d703948d5022df37027599d0271971021196501d835207548e501b91a200cd72508a86af00067ab0012691000800700651ff02c1780036cc2f0249cea0570c2a11652c90094e6505891ae00717310361ee7077ce57058df1f044530104f08e305ece66048541610614330fa941b10653ef10593e30c2e9df0f5000043306ac1aa4356048c15600c08df0b388db0b348d30b308e7101800066648e423888e023708d823588d403980d3002019142840e6422008a43941562380030237c107236c106234c0e4425406a6560178164c0009a44002001c019239406e66d417c235408b235c0e56594076236408d65c4084237408e,
0x11f041331ee41531f1c1bf620805008f00e00020008001404f000c0cb42203971f2435b7298398582c128164c0006e341a02c5400730c40039eac0049a44002001c0194c0413c048c1000d481d54af00427b6808a0d5c1e100011a343308e203800ca352806f35242e5351c017350c01634ec0153514257350425534fc25434f4253770003d7764099787408308e000e08dc00960fc34d1f0c0e21efc0e11ef41051eec0e0626c2c61f1c1fa4b5406c7bcc0d44c640727cdc09d0d481d51f2435b4af00427b6808a0d5c1e146e82ff0478005048400604740af5c9422a1abc0011ab434972f82dd30b832642801ac588c1ff59381690020008000c0cb001404f6e341a02c54007582c128164c000422039730c40037298398048c1009eac0049a44002001c01900011a343308e208f00e0003458f0ac0587052858504ac58903ec58b063458d06385910714000593d62316481ff034d0e5019d0a10b05095065989b034185706dd84b05d0238003823707e85930002691000800700652c90095ee7077ce57058df1f044530104f12d501b1ef3035131901c9f3702752c0010dede03c995d08712fc0139f1a047999903988e501b88d5022d96501d88d7009d96108688d9023597102108dd023999d027035207548e101f5eda0228357078458504ac58903ec58b063458d0638591071564e05a400043308e21f1c23c00241fa003458704a458f03e960f07e964b07fd08c08b90c808cd842082987e06e00004bf52c11f1c592164058c1628588161023700241fa09b0e6604840004af48e223788dc23688d823588d4234835604841ed3998121000184a4b24d4b238c35108e41ed07b0e66048400061592d5352c8e30d4423907b00c2399812100007c81f187c41f007b80d4c23d030806e3998121a77c3d400008e50d5806e060e9df0f5000039948e5060c2a4a77c3d40000e6323942a40c969df0f5000039948e30d5817d027a8c505f400035247c90278182a31417d0000d491f1c23c060829ca31417d0000d471f1c29c0a6e8c505f400035147c70a6c29aa31417d0000d431f1c29a0a668c505f400035047c70a64298a31417d0000d3f1f1c2980a5e8c505f400034f47c70a5c296a31417d0000d3b1f1c29611268c505f4000351c7c508f02a311228c505f400035147c50a88447a31417d0000d431f142a1111a8c505f400035047c50a80445a31417d0000d3f1f1429f11128c505f400034f47c50a28443a31417d0000d3b1f1427b110a8c505f4000350c7c108f027911068c505f400034ec7c10990440a31417d0000d3b1ee423c098c05150cc3ea00019b40d5c05102754330fa80007cdc353027417c50cc3ea00019b50d4c17c103d42f107400066c0357098821050bc41d0001f330d4c210103942b107000066b0357098420f50ac41c0001f2f0d4c20f1035426106c00066a4357098030a509841b0001f2a66a0353097c40c508c41a00019a40d5c250102d42310680007c9c353093c120506c419000199c0d5c120018141b10640007c7c353018009c506c419000199d0d4c09c047d41610600006664357047c11e50584180001f1a666035304780b750584180001f1a0d440b710293f3105c00065d035709384094fcc4170001ef70d4c24605093ef105800065c035705080d44fbc4160001ef30d4c0d402113ef105800065c435302101b94fbc4160001ef365c435106e43094fa8415000196d0d5c23c10213ea10540007bb996c0d4c22c04753e6105000065a4357047417a4f984140001eea65a035305e80b64f984140001eea0d440b603493e6105000065a035103480b54f8c30b00019640d5c0b501dd3e30c2c0007b9c35301dc0764f8c30b00019650d4c07602d13e30c2c0007b9d9650d440b403453de104c0006584357034411c4f784130001ee26580353047009b4f784130001ee20d4409b02693de104c000658035102680f34f68412000195d0d5c0f303c93da10480007b7995c0d4c0f202cd3da10480007b7835102cc0494f68412000195c0d4404905e53d61044000656435705e41784f584110001eda656035305e00f14f584110001eda0d440f100d53d61044000656035100d407239981210001f364c640720f3ce6604840007cdd31808881f839981210001f324c541f807dce6604840007cb931107dc3c939981210001f264c241f60114e6604840007c79301011411139981210001f1f4c001110138e6604840007c6d2fc01383c739981210001ef64b641aa01b0e6604840007bc92d501b005d39981210001eeb4b3005d0094e6604840007b992c900943c139981210001ee74b201610110e6604840007b8d2c4011004339981210001edf4b000430584e6604840007b692bd055804239981210001edb4af004201bcd4d0c380003528d483518d443508d4034f8d3c34e806f00c08e7101800023908e223808de23708da23608d623508d200c000f1f2c30d00007c81f187c41f087c01ef87bc1ee87b8,
0x12c441e42c3c1e36e901ab6e401662c1c0b8588c1c4583c1492c540070002690428508d2c30b0a161400800140e10040b090e18b130684b110790b0f078cb0d08f9b9c09b5b900598b0702e161b0ab960f0524584003458702485930000b15001c5910c4c0009a410c9426508d2c2858e163058a16200080014092062cb09084c0009a410952c2858f0020005032c0102c3438d2c4c2d42c443882c3c3876f302726e7026d2c241462c1c211592c33f586c33c2c54007000269043250992c285870020005024813f047832373a813830b8326729839830c4003433001900027aa47991a3048808a07a4b0a03a1bd00804002002000509a8b090518b07084560e04a4586003458d080c5850e6c58f0a1d0e405790c90e8d08d0430c2e0044c2d02b8c2902b4c21024cc2b07c8c270568c250310c2303a458b0a745890ecc5910c4dd02044dce70821cb705b9caf01cdcab0334009007c11e001560b04a011d0200b15001c59300017810a0e6910009094077508902f46a50ea46a90ec86a30dd06a10bb40070f4c6ad0d251fe07891e6066d1e307811ba08e91b307791ae08dd1ab076d1a707690910a2412307019b4014599c0481999047d9700509969047596402d5961034595d03cc356007435305e1959015812100186af0004c31000e7ab003035103c50cc00640007b691a2238c06604411e6066ce64087599c048035600648e20229f1f044530104f0000433001902491a201591ff002995805e19b505f0352007435103c5edb01092bd00648e20228000433035600640e043940c91aa40db1a940da1a8c0a51a840ba0020008740c0965e041b3001404f000c0cb0478005422039730b8326423024a04740af729839846c803746a80134698026468805665a00d2658009a6570049656003547881430d4001d0d4c06647fc00a66d416b7b68156582c128164c0006e341a02c54007048400630c40035c9422a1abc0011ab43499eac0049a44002001c019048c100399417d238808a00012bd433035600641881a7824400011e346cd1ab439108d30bc6ac1aa06a41a886a0047c0090380008001404f000c0cb422002b352025a77000d900240e0468c0924c640727cdc09d582c128164c0006e341a02c540079a44002001c01908f406647fc00a238808a66d416b7b6815600012bd43303560d4c06602ec23800390e50b6823703bddc10968d49034d30104f07c9086423d01992c90095ee701dd2d501b1ef3035131901c9f37027595901591a302491ff00288e202299b505adeda05580004af50cc0d5835300240e004147bc090189b0b1961603ac7c706090950d2c7c9086400065613184b212bd35248e30d5823c00240d3034d0a10b750e503240080021cbf0bfdd030258005013c003032c11e00150880e5cc2e0c990950ba411d02bdca60e6160b04a05930001b8d0680b15001c1210018c31000d72508a86af00046ad0d267ab00126910008007006412304011af010596501d91bb012c8e20229971021000047f91a34330353024809d7cd80720d4801d4c6003e0d44035626c09265642754af00e01f1c06662080504c0413c048c100238808a00010cc0d5823d019803c47980a8667409c1f2034d0d4801d1f0c0541eec0530d440f160f83037b6c0421ef40c11efc1d300018834af08e31f1835608f40e003087c902a435200751ff002835100d59b505ad95909d5eda055812304008e202287b9054c7c104cc7c504d07c70199882014130104f0000626d2bd433035608f409206450e50bdd0880bb8e6204d5090024983f033c23c03640090385dc10ed4e65043d1a3038131901c92bc0109f370275eda0228352075435707867ab001269100080070064123040000043308e2022819e60f803d422419108e000e43942da1f2421908dc0ef000269077013184af423c00200d908606a503fc69f0365768033811e0014c270314c25031011d06c8c2b0570c23091dcb2031dcaf07c5ceb024909407746a30dd06a90ec86a10bb4c2e03551ba040d1fe02a51ab03791e304111e602a11ae02f91a70374d4902787c803087c701987c504d07c104cc7b9054d843012189a00f985600e584a00d187f020984700e1882014012100186ad0d267ab00126910008007006412304012c90095ee7077ce57058df1f044530104f12d501b1ef3035131901c9f3702752c401112c0010dede03c995d08712fc0139f1a047999903988e501b88d5022d96501d88d7009c8d9023597102108dd023999d02708e101f5eda0228e630ee5ee204719610868352075435707840004331090238823d02481fa1f1834d1f241ca08f40cf1f0c0541efc05a1ef40591eec05360f813542401fb584c0e1398c3c542801ac588c1ff5938169164c0009a44002001c019048c1007bcc0d40d481d54af00427b6808a0d5c1e1468c0e000010cc2388009038400d163c339161c338161412b16240fb162c18d163418e16441c5000164f584c59203840c21f14134,
0x11a840185ca40204698105620c153615c1d1612c07b611c1ce610c1cb1abc0010d5c3cc002401f582c128164c0009a44002001c02f352806f1aa417b5e0001247fc00a66d416b7b6815608e000e08dc00960fc19e08f40e834ec015350c016351c0171f2435b4af00661a8c14730940911a941480488398729c39730c40039eac00c468825c34f402234fc023352402b3504024351401a309c0c843300190001dc173ad088238c7b9048807a42840e25cf002c424406146ec0ca5cb401b7764099425019c46a80134b541ec4b241ed658009a0d4001d0d4c1224c040757814057479c171423407843900645da01951ab02831a840185ca40204698105620c134615c197612c07c611c1d0610c1cd1abc0010d5c3cc002401f582c128164c0009a44002001c02f352806f1aa417b5e0001247fc00a66d416b7b6815608e000e08dc00960fc19e08f40e834ec015350c016351c0171f2435b4af00661a8c14730940911a941480488398729c39730c40039eac00c468825c34f402234fc023352402b3504024351401a309c0c843300190001dc173ad088238c7c5048c0444b141417b8811c7724139658401346ac01b5cb006142400e2428007a425019c5cf002c4b5406c46ec04b4b240257bcc0d465c40847b9c077002401f582c128164c0009a44002001c02f352806f08e000e08dc00960fc19e08f40e834ec015350c016351c0171f2435b43900645e0001247fc00a66d416b7b681564af00660488398729c39730c40039eac00c468825c34f402234fc023352402b3504024351401a0001dc161193004231088238c6ad0d4c12201e108c03c46ac0a0c6a1006172900811a6041584307306af0004d4a01bc6a905ed78000491ff00299b505adeda05582380038237002583f067823d03a0d3b0054d430058d47005c7c90d6d2bc01986a3051cc2502446a505201220e61ca70e5cc31000e7ab00311a20970d3d0088d3f008cd4900acd410090d450068c2703200007705ceb42208e31f040f103c9edf010c35200752c105c83510125dc5043995d00983570f31eda05592bc019800061091a6352c8e308e410501112c50505ee20471dc904e5961004d1ab006d72c018509003890a001e9094067173c00b12d501b11bb012d2c90095ef303519710211ee701dc352007435103c43570f30009007d60b04a05930002691000800700bd847073d0e4019178000491ff00299b505adeda055930101d588304cc2380038237002583f067823d03a07c90d6d2bc0199e05015cd4a01bcd3b0054d430058d47005d1e705c41220e61ca70e5cc31000e7ab00311a20970d3d0088d3f008cd4900acd410090d45006976806550cc0064000770508c42208e31f046ad03c407a42840e25cf002c424406146ec0ca5cb401b7764099425019c46a80134b541ec4b241ed658009a002401f582c128164c0009a44002001c02f612c089615c1d243900645e0001247fc00a66d416b7b681564c04075620c13308e000e08dc00960fc19e08f40e81f2435b4af00667814057352806f34ec015350c016351c017479c1710488398729c39730c40039eac00c468825c34f402234fc023352402b3504024351401a5da019543300190001dc14231088238c7c11ab435103c400f1f1c0851f140f71f0c1251f040f61efc1241ef41231eec1221ee40f50000d483518d443508d4034f8d3c34e87c808f40e800f989b096c23c003823709e11ab006d72c0185090038908d01e172900811a603a0d4900ac2390450d450068d410090d3f008cd3d0089dcd0131dc00078d4a04010e401910a001e9094028d089028669105106ac0a0c6a3018c6a101886a50289780004800908f5768011d73c00b1730007172504f46a905ec122022931901c91ff00291e700f11bb012d2c900951af0105f3702759b505f199d02719710211ee701dd96501d8352007435705e595807651a2019835103c5edb01086af00067ab00300004af08e3019830360fc39008f02241f2422300027aa4af108835286ad040003e626c25b08f000e773404c08dc280352806f352402b08e4114351c017351401a350c016350402434fc02334f402234ec0154b240257b9c0774c640727cdc09d42240a15c9413d1ab02831abc0011a8c0635da00475e0001247fc00a66d417c1aa417b1a840625cf002c46ec04b65c40841a940a25cc001c46bc0416594076048808a9eac00c479c03c667409c0d4801d0d440f10d5c17965601d946880667b6c0420001dc14af11a6238c0e80e45bd80f70b0c03856570d0c0009a410d5428508d2c285850020005038429e161439b161c3ad16342030010008000c1592c5400716243b3001c0144330019000269043950a14255090423000803880102c4c1e82c442d62c3c1e76e901ab2c241462c1c211588c14a161800d16140e12c341e66e741fd4264092164c0002c540071644313000269043250a14234b0a163858c1628588002000502480102c242412c4c1a1,
0x1164c0009a44002001c02f1f24223352c0ee43900f108f000e08dc00908e403d60fc19e4af006677040e80001088238c351026c1b97bc806c65c004b4b5003946e802c615c05c5cf407a1ab02831abc0019eac00c1a8c0365cb401b46a8013658009a5e0001247fc00a66d416b7b681561aa417b1a940405cd405e46c803765a00d21a840185ca402004882754af006665600354698026657004900010a0238c7c70d4423d04042831a940401a8c0361a840181ab40645cd405e5cb401b5ca40205e000121aa417b46c803746a80134698026048827565a00d2658009a657004965600350d4001d0d4c09d7cd80724c601551abc0019eac00c0d5c3cc47fc00a66d416b7b681564af006600010e4238c23d03c415543942eb4c640724c441f74b240257cdc09d7cbc20f7b9c0770d4801d0d440356564056787404d468c01e0d5c3cc47fc00a66d416b7b6815608f000e08dc00908e403d60fc19e4af006677040e80001088352c8e303b805f773006b4b241ed46b801c612c05b5cc40a342540e242800ee4244061423407843900641ab02831a940401a8c0361a840185cd405e5cb401b5ca402046c803746a8013469802665a00d2658009a65700490d4001d0d4c0607c780454c0017762081991f180f108e000e08f40e85e000121aa417b04883981f2435b352806f468825c352402b351c017351401a350c016350402434fc02334f402234ec0151abc0010d5c3cc47fc00a66d416b7b68156729c39730c40039eac00c08dc00960fc19e4af0066002401f582c128164c0009a44002001c02f43300190001dc142208e303a01014b541ec46e802c615c05c5cf407a1f2435b432422d5d940ee4788143399417d1ab02831abc0019eac00c1a8c0365cb401b46a8013658009a5e0001247fc00a66d416b1aa417b1a940405cd405e46c803765a00d21a840185ca4020469802665700490d4001d0d5c3cc7b681564af00660d4c0607c780454c001776208199433001900011a34280d4b238c7c708e4236048c0ee03890a001e9094028d091018573c00b1730007172d006d1bb012d1af01051aa004d97106e596502d1960026908d01e10e4019035000746ac0a0c35301dc6a10061ef201b1ee6009572900812d406dd2c805d11a604158560da184a08c58430afc7bc003c7c304d47bf04947bb04907b904887c5048c7c103c46a505206a3051cc270320c250245cea04e0c2e07ac6af00048e101f43570f30009007d60b04a05930002691000800700bcd4a01bc6a905ed78000491ff00299b505adeda05581220e61ca70e5cc31000e7ab00302380038237002583f067823d03a0d3b0054d430058d47005c7c90d6d2bc01991a20970d3d0088d3f008cd4900acd410090d4500690cc00640007705088238c7c603c40e2428007a42500a35cf002c5cc001c424406146ec0ca46bc06b5cb401b7764099773405f46a80134b541ec4b241ed658009a423407843900640d4001d1ab02830d4c0601a840187c780455ca40204c0017746981056208234615c369612c0a7610c35d1abc0010d5c3cc002401f582c128164c0009a44002001c02f352806f1aa417b5e0001247fc00a66d416b7b6815608e000e08dc00960fc19e08f40e834ec015350c016351c0171f2435b4af00661a8c14730940911a941480488398729c39730c40039eac00c468825c34f402234fc023352402b3504024351401a309c0c80001dc173ad088238c7c304d40e242500a3428007a5cc001c42440615cf002c46bc06b5cb401b46ec04b773405f46a801365c41b94b241ed658009a423407843900640d4001d1ab02830d4c0d41a840187bc806c5ca40204b501b746981056158232612c0df610c35c1abc0010d5c3cc002401f582c128164c0009a44002001c02f352806f1aa417b5e0001247fc00a66d416b7b6815608e000e08dc00960fc19e08f40e834ec015350c016351c0171f2435b4af00661a8c14730940911a941480488398729c39730c40039eac00c468825c34f402234fc023352402b3504024351401a309c0c80001dc173ad088238c7bf049407a42840e242500a3423407843900645cf002c42440615cc001c1ab028346ec0ca5cb401b5ca402046bc0411a8434c776409946a8013469802665940b44b541ec658009a65700490d4001d0d4c0777b980254b201744b00140615c1026128230610808804840061abc0010d5c3cc002401f582c128164c0009a44002001c02f352806f1aa417b5e0001247fc00a66d416b7b6815608e000e08dc00960fc19e08f40e834ec015350c016351c0171f2435b4af00661a8c14730940911a941480488398729c39730c40039eac00c468825c34f402234fc023352402b3504024351401a309c0c80001dc173ad088238c7bb049007a42840e25cf002c424406146ec0ca5cb401b7764099425019c46a80134b541ec4b241ed658009a0d4001d0d4c1224c040757814057479c171423407843900645da01951ab0283,
0x1001c02f425005b428005c61580394b5406c7bcc0d41f180c21f24223352c0ee1f040891f1407c1ee407b61280344b240257b9c0770d4801d0d5c3cc7b681560d4409b43900f108f000e08dc00908e403d60fc19e4af006677040e842340790001088238c6a302d0005047c2fe047413e5cf02b95cb42b400011ba46ac6a5048812002cc01130b41f030a41ef309c15d30941a530ac15c308c24772b816c740c09630bc1c173ac13f0478005047413e5cb4270308439a1abc00130c400347fc00a66d416b479c03c667409c4c040457c7c0604c640727cdc09d1ab43491a8408704840069eac00c46bc0416594076048c0a346a8013658011c7b8c0444b14038611805542400e2002401f582c128164c0009a44002001c02f425005b428005c61580394b5406c7bcc0d41f180c21f24223352c0ee1f040891f1407c1ee407b61280344b240257b9c0770d4801d0d5c3cc7b681560d4409b43900f108f000e08dc00908e403d60fc19e4af006677040e842340790001088238c6a81a906a21a78087001411f081c11d04f9730064d72d0acc00046b91ab1a8412204800870044c2d090cc290b6cc270574c250694c2f04e0c2b0571caa0f95d0309f9ceb0fc411c001411f081cc230a30c210c5d78002e97680721730064c6a001e469f021c58502dc6a902d86a302d06a502cd1a6009995c03c9edf010d2c1012184201941210018c31000e7ab00311ff00299b505ad1af010596501d91bb012d97102111e700f199d02710d40b0d88a0c1d30907d9f27093d0dc0b15892083931107ddf2f083c0040020009007d60b04a059300000030564b15001e691000800700bd0e403c50a0017185600e52d501b1ef30351094016c7c603087c9088cd4b03b87c102247c501f07b901ed84a00d023c0038237002423900f583f0679dc103a12c90095ee701dc35200743570f31eda05592bc0198351026c123028d0cc00640004235088238c0790e59be00f80b0a038565f0d1c0009a410dd43550a14234585002000502dc005047c27c04741125da01c95ca435000011e6469c6a9048812002d8005047c20704741125cc01945ca434e00011ae469c6a3048812002d0005047c2fe04741125cf02b95ca434f00011ba469c6a5048812002cc005047c1c1047411230b82595ca40fd048400647fc00a66d416b9a44002001c02f46bc04165940764b240257b9c0774b5406c7bcc0d44c040457c7c0604c640727cdc09d0d4801d0d5c3cc7b681564af00660d4409b1ab43499eac00c048c0a300011a742208e31a7c584021c1c1047800530b8011047411230b429530ac32230a4294309c3213094293308c2925ca422b1aa800b1a9c079308439a04840061abc00130c400347fc00a66d416b46bc04165940764b240257b9c0774b5406c7bcc0d44c040457c7c0604c640727cdc09d0d4801d0d5c3cc7b681564af00660d4409b1ab43499eac00c048c0a300011a742208e31aa06a41a886a01a7807903e4c2b0570c2f0705ceb04fc11e001411d0448c270c70c250a3cc230a39729071c121001a7ab00311ff00299b505ad1af010596501d92c90095ee701dd2d501b1ef303511e700f199d02713010115f1f018131901c9f37027435200743570f31eda05592bc0198351026c123028c000469d08830808e31a9c079002c6ab01e46a7021c69f01c00005cc46ae1ab06a81a906a21a8007003c9edf010d95d00992c101211a70081842019572801e108c0389091028c6ac0a0c6a3018c6a101886a50289768011d73c00b1730007178000486a905ec6af00067ab00311ff00299b505ac009007d60b04a05930002691000800700bd0e403c51af010596501d91bb012d97102111e700f199d0271094016d0a0017185600e52d501b1ef303507c603087c9088cd4b03b87c102247c501f07b901ed84a00d023c0038237002423900f583f0679dc103a12c90095ee701dc35200743570f31eda05592bc0198351026c00042208e3048c0a30471ee30111961004d2c500e11ab006d846015572c01847c603087c9088cd4b03b87c102247c501f07b901ed84a00d023c0038237002423900f583f0679dc103a12c90095ee701dc6ac0a0c6af00067ab00306a3018d768011d1e700f199d027178000491ff00299b505ac6a905ec6a5028973000711af010596501d86a1018973c00b11bb012d971021035200743570f31eda05592bc0198351026c0004245088238c123028c0b47b9802565900414b2003446b801c612c05b5cc40a342540e242801011f1800f1f142211f042201ee4187424406142340781ab02831f0c0c01efc0bf1a940401ef40a61a8c0361eec0881a8401861fc082613c0985cd405e611c0385cb401b610c0485ca40205e000121aa417b4bf004e4b3005d46c80374b1004446a80134b00043469802604882757c680b77ba80b665a00d27b8809b658009a7b780b3657004965600351abc0019eac00c47fc00a66d416b7b68156002401f582c128,
0x10960d430958d3b0949e1c0bad0e4026d1ff00299b505ad2c90095ee701dd31107ddf2f083d31901c9f37027435200743570f31eda05592bc019835100d5959015800046888e3002409b003823902ec23703bddc10968d49034c23d03c52c90095ee701dd2d501b1ef303513010115f1f018131901c9f37027435200743570f31eda05592bc019835100d5959015800046890e4238c009026c2e208f00d31f24223352025a352c15f770036f43900b30020008001404f000c06d6e341a0582c1282c54007164c000001c0149a4409b4b3005d4b000434bf004e4b100444c640724c541f84c441f74c241f64c040454b641aa4b5406c4b240257ba817a7b780f27c6811e7b8811c7cdc09d7ccc2107cbc20f7c9c24f7c7c0607bdc2467bcc0d47b9c077658401365a4037657402666640e70d48143656405646ac13e46cc2fd469c112478c27a468c0af0470005047c087048c0125e040a45d941515cd414f5cb414e5ca40fd5c9414d04840069eac00c47fc00a66d416b399417d0d5c3cc7b681564af0066422007900008e31a7c0870968d49034ddc002f023d03c595901580080020007005000301b4005013d60b04a0593000108801e5b8d0680b15001e691026d2c90095ee701dd2d501b1ef303512d906a9ef709193010115f1f018130907d9f27093d31107ddf2f083d31507e1f33084131901c9f3702752c40111ee20471961004d1ab04f972d05391a302bd72505352c0010dede03c995d00991a7044972903f52cc0175eea05e996900dd1b30bf5735053d2fc0139f1a0478352050ce6505f43570f31999039d1e309e9765054411c001412300491ff00299b505adeda05592bc01997810290121001a7ab003011f021c00043908e31a7c0b300345910cdc58d089458b0ab05890cd8000583c592163858616100a309340080b6458409640070052691026d2fc01392cc01752c0010df1a0479eea05e9ede03c9999039d96900dd95d00991e306c51b306c11a70815ce70e85cb70e75cab0b6cc280044c2d028cc2f04e1ceb04fd1a302292c4011131901c931507e131107dd30907d930101151e700f12d906a92d501b12c90095ee20471f370275f330841f2f083df27093df1f018199d0271ef70919ef30351ee701dc35200743510269961004d1ab021cc2b0924c270574c250694c230b7dd030258c31000c3570f3172903f5735053d76505446ad028508801e57250534c2106067ab003012300491ff00299b505adeda05592bc019978102910cc0064000238c69f047c08709340080b6458409640070052691026d2fc01392cc01752c0010df1a0479eea05e9ede03c9999039d96900dd95d00991e306c51b306c11a70815ce70e89cb70e79cab090d72903f5735053d76505446ad028508801e572505352c90095ee701dd2d501b1ef303512d906a9ef709193010115f1f018130907d9f27093d31107ddf2f083d31507e1f33084131901c9f3702752c40111ee204711a3022a7ab003012300491ff00299b505ad7810290c2f04e1ceb04fd1e700f199d027035200743570f31eda05592bc01983510269961004d1ab021d0cc006400030b48e31a7c11f028c36f770425a4390046352414500180029eac00c4af0066422007900026914c613144c413084c012fd4b612d44b352c84b152c146888e3026c03746cc0e065a00d2423024b47881430d4001d0d4c09c65601d9667003c002019146882fb479813f43940c9729824273a81389a4428830b801130b41f030a41ef72b816c30c4003399417d0d5c3cc1ab40a142200795c9414d1a840185ca40fd1a8c0365cb414e1a940405cd414f1aa40b95d9415130841819eac00c048c0125e040a4308c2df30941a5309c15d30ac249740c09647fc00a66d416b7b681564af0066433001900011ab238c69f047c0870044c2d07c0c2907bcc270574c250694c2b0570c23091dcae05b1d030258c2f0705ceb04fc11e001411d04f8c21060572d053869e021c6a902d86a302d06a502cd1aa004d9600471ee301112c500e18460155090038908d01e4123028d0a00171094016c7c603087c501f07c102247b901ed85600e584a00d131901c930101151e700f12d501b11bb012d2c900951af0105f370275f1f018199d0271ef303519710211ee701dd96501d83520074351026d0e403c47c9088cd4b03b823c003823900f5dc103a0009007d60b04a059300002370026691000983f067800700bc1210018c31000e7ab00303570f311ff00299b505adeda05592bc019800042208e301e4005047c27c047413e5da01c95cb42b500011e646ac6a9048812002d801130b41f030a41ef30ac249309c15d72b83e7740c27e30bc1c20470005047c20730941be308c217308428d5e000a55cc0194048400630c40039eac00c47fc00a66d416b46bc04165940764c040457c7c0604c640727cdc09d048c0a346a8013658011c7b8c0444b14038611805542400e2002401f582c128164c0009a44002,
0x101806a3004c8e501b8352075435700311ff02c27ab03d11a200cd72508a86af03710cc00648e300280005e052bd1ab06a8048c0130580d48086d0e4055531901c9f3702740007b6de1c47f8d463508d3a1f2035308f4037082ddcd0131dc50439ca707b91af05b51a70080c220a99730064d728006012109fcd3d0088d3f008cd410091dc000780007b6d3184b512c84b051fe468cd4b1a8412300d40621a800701a940ff5cf002c5cc001c5da004746ec2f346bc162479c1100001f1e7bc9ee639946ae1ab06a81a8812300980701a842b81a943595cc001c5ce43ed5dd43f346bc16246d83c247c83ca3990021352c01d1f2435b4af00427ca825f7bb822c7b6817866a437d65b437865640e47b9c0771a8c013239406e0d481d50d5c00c47fc0b09eac0f446880335c9422a1abc0dc238c00a0001781234c6ac1aa012300741ee729834c30882a61a802831a9433b08f401d770001e048427f4b240257b9c0774b5406c7bcc0d41a8c013239406e4b000437b780f2657419a4b100447b8811c65841544b3005d7ba817a65a41dc1f2435b4af00427b681780d481d50d5c00c47fc0b09eac0f446880335c9422a1abc0dc65640e4238c00a0001781352c8d31ab06a8048c01d00acd48086d0890b8931901c9f3702752fc0139f1a047999903988e501b88d5022c8d7039596501d88d9023597102108dd02388e101c599d02703520754d3b0054d430058d47005c8e300290cc006400077052cd4b152c14af47c80d5823d007402b352021b42242e2351c017350c01634ec01508f032e770001e35280211f2435b4b3005d4b100444b000434af00427ba817a7b8811c7b780f27b6817865a41dc6584154657419a65640e42348030237c01d236c013399411047980475da40634c040457c7c0604c640727cdc09d4bf004e7c6811e66640e6235408b235c0e56594076236408d65c4084237408e2384071667409c238c00a433001900027aa468c8e41a8c353048c01300acd48086d0890b88d47005cd430058d3b005423c0cb9dc00078d4a00847c90d6d2cc01752c401112c0010d2bc0109eea05e9ee20471ede03c9eda05e196908e596108d995d0b25959041d301011531901c9f370274e6504411e6011d769018df1f01808e300280009ea92fd468c8df1a8c353048c01d00acd48086d0890b88d47005cd430058d3b005423c0cb9dc00078d4a00847c90d6d2cc01752c401112c0010d2bc0109eea05e9ee20471ede03c9eda05e196908e196108d595d0b219590419301011531901c9f370274e6504411e6011d769018df1f01808e300280009ea92fd468c8db1a8c353048c01300fd0e4067c8e000c08e500308df00a88dd00b88db00a48d900c88d300a08d7009c8d500b59b4014596402d5961034595d03cc8e300280009ea91fe468c357003000e08dc28608e4114787404d770001e35280211f242194c6008f08f40864af4156399425d7b6c37366d0051238c00a00027aa47f91a32394357003001d0d4c09c0d4409a667003c6584013479804746ac01b5da40635cb00361a882831a940371a840261ab40a15c9413d5e000121aa417b04880564688035422007947fc00a0d5c3cc66d416b7b681564af00661abc0019eac00c00008e3002801d0d440d20d4c07665a4037659004146cc05e46b801c5cd00405cc40a20d5c3cc7b681564af0066048805600008e31a94037007435302103510125970012d95d00991ba00b11a7008173d018972800603570f31eda05592bc01981220158000238c6a1009809674080c9047832330b8326729839830c40039eac00c47fc00a66d416b7b681564af00664688035439005600008e3048805603806a9036c6a503686a302946a102e978106cc11e0c8cc2e0c99ca60e606ad0d24123021d1b200dd1aa004d968034996002691e2050c3500074353027199c00f11e6015908c07e560f028c585028058f063c587052d666033164f06b80080644593000269100080070118c31000e7ab00311ff00299b505ace6505f43570f31eda05592bc019908801e51a200d50cc006400043908e3015800b1a840181a8c0361a940401aac12e1a9c12d5ca40205cb401b1ab409f5cd405e5e000121aa417b1abc0019eac00c47fc00a66d416b1a7c0874698026657004946a8013658009a46c803765a00d20d4001d0d5c3cc7b681564af00660d4c09c667003c479805600008e3048c009021c23d048808a1abc0019eac00c468803500011e6238c00901580029a40191001c0464394035002409b422007900011a2238c03503087c704c07c503dc7c103d87b903d583f033c23c003823707607c9088cd4b0134239020cd470960d430958d3b0949e1c0bad1ff00299b505ad08801e52c90095ee701dd31107ddf2f083d31901c9f37027435200743570f31eda05592bc019835100d5959015800046890e5238c03503087c503dc7c103d87b903d47c706fc23c003823707607c9088cd4b0134239020cd47,
0x10d6c008007459300011ae00711a200ce691000973101c172508a800700886af00067ab07592cc0175eea05e996900812fc01392c0010d2c40110e65059131901c9f1a0479ede03c9ee20471f370275999039835207548e501b835701448dd042c8d904288d704248d5042195d087196105a92bc01088e101f59b505ac6a102e86a302946a503686a9036d1fe004978100306ad00688e300290cc00640007b6c123004835b46883001f203554390046422002f4b240257b9c0774b5406c7bcc0d44b641aa7bdc2464c040457c7c0604c241f67c9c24f4c441f77cbc20f4c541f87ccc21039941649eac1d64af00424c640727cdc09d4b000437b780f2657421c4b100447b8811c658416a4bf004e7c6811e66640e6238407d2354108235c109236410a237410b239406e4b3005d7ba817a0d481d50d5c05166d416b65a4020238c00a0001edb47fc0070088121237c239236c238234c1dc4af00422354108235c109236410a237410b0d5c05166d416b238c00a0001edb65a4020003823d086c239020cd4900acd47005cd430058d3b0055e1c0255dc00078d4a00847c9054823700251a200cd83f067972508a9089006c6af0005b8d068160b04a27ab0010b15001c593000000700506ad00692bc010931901c8e6505911fe00497810031f370274352075435701459b505ac8e300280009a41edb048c008007400e08f421b08e4083352402b351c017350c01634ec0157870095770001e352802139941644c640727cdc09d08dc0090d481d51f2435b60fc19e0d5c0514af004266d416b7b6801a46880335c94192479c17142241919eac00443942be5da0195002409f9a4414447f80125e0400c238c00a433001900006ad048c01a0a102360039300030c23d02188e400c08e1067c8df00a88dd00b88db00a48d900c88d300a08d7009c8d500b59b4014599c048196402d5961034595d03cc3560754353004c2390451e05015ddc00078d4a04012bd055a7ab001269105108e300280007b691e6468d0e442206ad006801d0d5c0b5656017865940760001eda0d4c01305e19590074352075435700311a200cd7250649089006dedb0069b8d068160b04a0b15001c59300000070050009027e69105106ac004e7ab03d11ff02c06af03708e300280005e041230030008001404f000c06d0001b8c58290890020006006c21b35241f41f24281351c258350c25634ec252422019208f00d978702eb5c9003377043b5399410f468c01a4c640724c441f74b240257cdc09d7cbc20f7b9c0770d481d50d5c0514af004266d416b9eac0f41abc0dc9a44144002409f43900641ab0013238c00a0001edb5e0412300680e2425005b42440554234065428005c1f1800f610c048611c038615803961280341f142211f0c2ab1f042201efc2aa1ef42a91eec2a81ee418708f0224352c01a1f2435b9eac0f41abc0dc9a44144002409f43900641ab00134af00424b240257b9c0774b5406c7bcc0d44b100447b8811c658416a4b000437b780f2657421c0d481d50d5c05166d416b238c00a0001edb5e051a3048c01a003c7c507347c107307b9072d84205c9dc504391a7008172801e108c038909101850a001e972d006d73c00b11aa04e47c308d07bf08c91bb0329dc809d07c706587bd08c47bb08c188305dd85706dddd90265dcd017d84b05d10940670238003823d00dcd4900acd47005cd450068d430058d410090d3f008cd3d0088d3b0055e1d0135dc000791ff02c27ab03d06af03726910510009027d0e401912c90095ee701dd2d501b1ef303513010115f1f01812c0010dede03c995d0870352075435701459b505ac7c90d6c237002583f06792bc010908902846ac004d72504f48e300280007b6d781468cd4b048c01a00dcd47005cd430058d3b005423c0cf9e1d0135dc00078d4a00847c90d6d2bc0109eda05e19590074e6505891ae007173103606a8004d2fc0139f1a047999903988e101c48dd02388d902352c900948d703948d5022d99d02719710211ee701dd96501d835207548e501b835700311a200cd72508a91ff02c27ab03d06af03708e300290cc00640005e046ac048c01300c08df041c8db04188d303908e501b88d5022c8d7039596501d88d9023597102108dd02388e101c599d027035207548e300290cc006400065643560074030237c107236c10665601787b6c0424af4013234c01d239406e235408b235c0e56594076236408d65c4084237408e2384071667409c0d481d50d5c00c47fc0b09eac0f446880335c9422a1abc0dc238c00a433001900017811ab06a8048c0130d347c706647c301507bf01687bd01647bb014d883100183e0024236003823d00dc239017de0404eddcc01ad1e6011d1ae007176903fd73102886a40a0c6a100d4d47005cd430058d3b0055e1d0135dc00078d4a00852c0010dede03c995d08707c90d6deda05592c900952d501b1301011531901c9f370274e650099ee701ddef30351f1f,
0x10ba90a00ebd0940eb10910b8508d0b81e1c046ddd802c9dcc0205dc9025ddc502c5318023d2d402a92c801292c501a52c101a08e400c08df00a88dd00b88db00a48d900c88d300a08d7009c8d500b4009007c8e100719b40145970050996402d5961034595d03cd60b04a035607545930000353004d08907d26910515edb0108d4800492bd00f5dc1057d84b01f1857065d89b00c48e3002800060f91a2352c7c61f142390048030239404a237c02a236c029234c02865900b52384184237412723640f8235c0d623541260d581d5398c265397c269396c2683964267395c2660d4c0137c7c1117cdc2227b6c0424c041184b241154c6411a4af4009612c07c620c134626c031238c00a4330019000183e1f14237006800b1aac1501a7c0fe5cf00ed72fc15b1a9c21e42840e2002401f42440ac30940c4423410c308c0e930ac090309c0c5439015e3084093582c12872bc07372ac0cd72c8074740811330b80d5164c00004780059a440020474080001c02f5cc40705e0428342240bd1a842ed42501dd1a943a91aa43b21a8c37447f804d46e807f46b804c478c0ea46cc13a46ac07e469c0944798057787011b77600b2773008178041177744116772409777140b178100754c6008f4b500aa4b2004a4bf40ab4b3408c4b140694b040684c000c3398c2a42390030237c02a237402e236c0292364032234c028235c027235402d238401c66d00516670120666411f65c014265a411d65900b565840d165740f30d581d50d4c0137b6c0424af403d612c07c615c197620c134626c0311abc00130c40031ab43499eac1ba0484204770415f048c00c238c00a000183e4688d4b35207c61f1423900482701a7c0fd1abc0015cb02775ca02fc9eac30c46ac07e469c094352801d772409777140b108e000e08dc0234b140694b0406808f40862390030238401c237c02a237402e236c0292364032234c028235c027235402d65900b565840d165740f30d581d50d4c0137b6c0121ab401a1aa40db1a940da1a8c0a51a840ba5e0400c238c00a0000123003006f351c2a3350c2a134ec27b1f1000f1f040261ee40241f1c05235241459a4001d1f2421934f41a677140b11eec088610c1404b0406834fc1a777240971ef40a6611c1734b1406935141a978041171f0c0c061fc1764bf40ab666411f35041a877441161efc0bf613c1754b3408c65a411d08e000e08f408623900302364032235c02765840d1235402d65740f3236c029234c028237402e237c02a65900b5238401c0d581d50d4c0137b6c01208dc023238c00a0000d4a048c01d07d4d4601bddcc0204d4309e4d3b099184b02252c80128d49051669000747c90864d3d0699dc502c52c101a0d3f069ddc9025d2c501a4d4506a5e01045d2fd02ad999047cd4106a1dd104592cd02319690474238003823d02188e400c08d900c88d7009d96103448d500b595d03cc8db00a48d300a08dd00b88df00a996402d48e100703560754353004dedb0048237008c8e3002800035287c1048c02601bcd4707d4d430931dcc0204d3b098d84b01ed2c80128d49051669000747c90864d3d0699dc502c52c101a0d3f069ddc9025d2c501a4d4506a5e01045d2fd02ad999047cd4106a1dd104592cd02319690474238003823d02188e400c08d900c88d7009d96103448d500b595d03cc8db00a48d300a08dd00b88df00a996402d48e100703560754353004dedb0048237008c8e3002800035287b9048c024003c7bb07507bd03047c3029c7bf037c7c500c47c100ec7b900e98960c21882046184a045589a0469300030d99c048131408ed9b009892c80129318023d9b401447c7014a69000747c9086423d02188e400c08d900c88d7009d96103448d500b595d03cc8db00a48d300a08dd00b88df00a996402d48e100703560754353004dedb00488e3002800008dc123008c00b1aac22b1a9c1c75ca02fc469c09477141b4610806542300e24244055611c1b5772007e46a82775cb42701a7c39930bc0c7002401f428005c425005b43900e342241301f1800f1eec1d41ef40c11f0c0a71efc0df1f140311f0403b1ee403a61581b6625830862081186128115626811a60fc30208d800e08e4114770001e35280214af415608f40864c000c366701204b040684b140694c5023b66c02624b2004a4b500aa65c01424c6008f66d005123900302364032235c02765840d1235402d65740f3236c029234c028237402e237c02a65900b5238401c0d581d50d4c013582c128164c00072cc3281aa40db1a940da1a8c0a51a840ba5e0400c399425d7b6c01246880335c9422a1ab401a1abc0019eac004238c00a00026901f20123007403f439019f66d005100008e10d5c01c0d347c708bc7c301507bf01687bd01647bb014d09107f1846083183e0025612062423600385880034239020c591070c58d062858b04a8585035de1c025561603ac58f063c587052cd4a0085095075c23d0b1164f06b87c9,
0x165840d165740f3238c00a00008e40d5c01c00c08e5030c8df00a88db00a48d300a08d7009d99c048196402d596103448e106108dd049c8d903e08d504983560754e630994e5f0bd0e5b0bc4e570edc353004df1f0445f1b0139eeb0175edf010dedb010930104612fd06e12cd08352c108292bd0025883030587f0db184f0d858430afd83f01648e300290cc00640001ef4237005c030237c02a237402e236c0292364032234c0282394069235c027235402d238401c65900b565840d165740f30d581d54b101730d4c01561180a660fc0591ef000f1f0c01d1efc0171eec016238c00a00007c81f1823c08e400f00c08e502ac8df00a88dd00b88db00a48d900c88d300a08d7009c8d500b48e10071999047d96402d5961034595d03cc35607552fc05d8353005587e030183f01508e300280001f207c308e401d00c08e502308df00a88dd00b88db00a48d900c88d300a08d7009c8d500b48e10071969047596402d5961034595d03cc35607552cc05d4353005584e02fd83f01688e300280001f207bf08e401700c08df00a88dd00b88db00a48d900c88d300a08d7009c8e501a08d500b48e1007196402d5961034595d03cc35607552c00500353005423800382370059842022183f014c8e300280001f207bb08f001600c08e502a88df00a88db00a48d300a08d500b48e10071970050996402d595d03cc8dd049c8d903e08d703583560754e5f0bd0e5b0bc4e590ee0353004df1b0139eeb0175ee30111edb01092fd06e12d506d92cd08352c508312bd002583f014d8470d7984f0d81857040987f0dac8e300280001eec2370058030239404a237c02a237402e236c0292364032234c028238401c65900b5235c0d623541260d581d5396425e395c3bb0d4c0137b9c1617b6c0424b241154af400908d800e08e400f612c01a1f1401260fc34d238c00a00007c81f187c21ef87bc1ee823c003c00b1aac1501a7c0fe5cf00ed72fc15b1a9c21e42840e242440ac423410c439015e30b801130940c4308c0e930ac090309c0c530b40ae30a40ad3084093002401f72bc07372ac0cd72c80747408113582c1280478005164c00004740809a4400242501dd5cc40705e04283001c02f1a8c37442240bd1a842ed47f804d479805746e807f787011b781007577600b2626c03b620c133615c1d21f0000f1ee40231a943a91aa43b246b804c478c0ea46cc13a46ac07e469c09435280211ab434930c40031abc0019eac1ba0484204468c01d351c1f57730081350c01735141a935041a834fc1a734f41a678041177744116772409777140b14c6008f4b500aa4b2004a4bf40ab4b3408c4b140694b040684c000c339941832390030237c02a237402e236c0292364032234c028235c027235402d238401c66d00516670120666411f65c014265a411d65900b565840d165740f30d581d50d4c01534ec016612c01a1f1401260fc34d048c00c238c00a00007c81f187c21ef87bc1ee823c08e400f002c6ab054069f03f973c03b5cbf056c6a708790a1038909102b108d04310e40578c2e0044c250310c2303a4c2b0240c270314c2d02b8c2902b4c21024c009007dcaf01cdcab0335cb201d1d02044d60b04a011e0014593000011d02026910009094077573101c17810a0c00700bc6a30dd108902f46a10bb51fe01351e6015d1ba01fde1c046de0401d5dd802c989b00e9883054d85707446af0004c31000c6ad0d267ab06e86a90ec86a50ea4121081012300300004c653014b551e246c91af46a91a64688d4b1ee4239008c00f1f040891ee407b000184b1f207c61f107c21ef87bc1ee801a01ec7b8003d84a02047c109e5dcd09307c500492c801288e400c08d900c88d7009d96103448d500b595d03cc8db00a48d300a08dd00b88e100708df00a996402d43560754353005583f0d348e30028000350c7c81f187c21ef87bc1ee823c08e4017003c7b9098c7c109907c5004983f0d3400034ec7c81f187c21ef87bc1ee823c005801d468825a351c017350c01634ec015352425135143b035043ae34fc3ab34f43aa770003d78141197764099773405f4af00424c040454b5406c4b240257b680137c7c0607bcc0d47b9c0774330019000183e1f2035308e401500751a2004823800382370068d470a8cd450a88d430a84d410a80d3f0a7cd3d0a28d3b09ec00060f87c81f187c508f001202291e704ee7ab0c30d4a01bcd490945e0504653010115f1f0180352075435701459b505adeda00748e300290cc00641230030000468cd463510d423500d3e34f0d3a1f2023900741459a40004352006f9ea8021352c01e7704114399425d4af4156238c00a0001eda468cd463510d423500d3e34f0d3a1f202390074030237c02a237402e236c0292364032234c028235c027235402d238401c65900b565840d165740f30d581d50d4c0137b6c10f23941833990021352c0129eac1ba0484204238c00a000183e46887c81f187c508e401203890e4,
0x100013194b552c946990c842610904230d4b1f1c6a108e40080058081612c05b773404c42540c746bc20672cc01600013194b250a1424108c352cc2f1f1c23904740080058008000c20000142fa593c18d586818c43300190001098162c008001801d0040b1307a0b0f079cb11068cb0d0798b0b0560b09055dba406adbcd06b5b9d07f5b95059db910594004002000309c4b0702e162307100070050b15001c0009a410c84285098424108c1614008005c04d47fc301787011b740c15e626c0e343940e2425010d9a440520001cb34c650a1424108c352cc2f1f1c239047400800580102c2c38c2c4c23f2c443842c3c2d22c343896f302726e5026b6e843d62c1c0b8592c2b1584c2264274367161000d2c24157614c3fa163c18616241856e44165161c3ad77502e430bc0ac423406546d83eb72bc073610c1b404780057710094047416f46ac07e46982ed5cf40625ce02b877241b51a800176118055424001d432001600100081634203000c159162c29d47f804d43900e346e807f428005c46b804c425005b43702c543502c347980577870286626811a776028261581b6773030461281156248404622840178102844c6008f4b500aa4b2004a4c403804c3437f4c2037c4b442cb4b3408c4b140694b040684c000c3239001c66d005166b026166a42606690250667012065c014265b423c65a411d65900b565840d165740f30d581d50d4c0137b6c0424af4009001c0142c5400704840061ab43499eac0041644313002401f582c128164c0009a440524224130048c00c4330019238c00a000183e352c7c708dc009024858f032cb0b0561b95059d08c03885890ecc58b0a7458d080c004002000700500030564b15001d0cc00640009a410e543250a14255090002001d0044c2d0690c2907ccc2b0920c270568c2f0431cea0339cf709f5cb705b9cab033411e001411d05c0c2506f8c23085cc210a35769018c6a200746a10bb51a70251dc506d184201951f30ec508c0eb51b304e9e1110085860035dd10c1588e0dc058903ed84e04c4585035d0d80f7964e080909807f561605a1bdc0e4dbd10b5db9c0799b990794b0c005858f0a1c59300001210018c31000e7ab00105910c4c58b0a7458d080c004002000700500030564b15001e691014812300310cc00640004c312cc4b112c047fd1e746ed1af43950dd43550c84285095352c7c708dc008005800b1aac2931a9c28f30900111a7c25930b40c630a413730842dc1aa435a30ac248309c15a30bc10c308c0e972c80745dd43f273dc27d72dc16e72ac0cd047800504740585cc401a1abc00130c40031ab43491a943a904840069eac004048c00c000269047c91b246bd1a642346a21a8058400740701aa40d81abc0011ab4349048c00c00027aa5cc46a41a886a000680102c4c1e82c3c1e76e901ab2c241462c1c211588c14a2c2c158161800d6e5416716243b342440171a842ed469c09477141b416140b761080654230016164c00004840069eac0041644313162c29d1634203163c2872c441a36f341ad0010008001c014000c1592c540079a440524330019048c00c00012c44b011ff479d1bb46bd0e543750d543210a14254d4b2c307c708dc00800580121a8c37446ac07e77241b5611805504840069eac0049a44052048c00c00012c447fd1e746ed1af4244d4b1f1c6a008dc0170040b0b07a4b1308fcb0f0b49bd00809b9409acb0702e164f04ad613089858400345890614c2f02b1caf01cc11e001411d05bd73d01886a000486a30dd11ab01f9dc906d4b09055d8460155b91059509003885870eb4593000012100186ad0d267ab00105910c4c58b0a7458d080c58f0a1cb11068dbcd06b4004002000700500030564b15001e69101490cc006412300300004b111ff479d1bb46bd0e543210a1425508c352cb0c1f1c237002001603f869e002d73c03b46ab0a486a70a39cbf0914c220044c2f02b0c250310c2b0240c270314c2d02b8c2902b4c21024dcaf01cdcb201d1d02044c11e001411d020173101c17810a0c12100186af0004c31000c6ad0d246a500486a9005812300300009ea91ff46ed1af46a90911a886a0004801130bc0ac30b40c672bc07372c80740478005047405830ac29130a4320309c31f309431e308c290308431d5cc40d8048400630c4003048c00c00027aa46bd1aa42446a9005801130bc0ac30b40c630ac09030a413772bc07372c807404780050474058309c31b309431a308c31930843185cc40a2048400630c4003048c00c00027aa46bd1aa42446a5004801a1f0c2c21efc1d3612811561683fc62081184b2004a4b6037a4c000c3239001c667012065d024e65900b50d581d50d4c0137b6c0424af40091f1401260fc01d1ef401708d800e08e400f1eec016238c00a00007c81f1823c003c34d1f0c0541efc05a000183f1f207c61ef07ba0074030237c02a237402e236c0292364032234c028235c027235402d238401c65900b5,
0x1611c22f43940ec42441fc599819058481896208199002001b6e341a02c54007001c014582c128164c0009a44052422012f238c00a4330019000183f1f1c58908f00170559edb0dcd9b401452bc08243560754238003835302742370469f3601c88e30028000626983f4c6423c005c00e08e420908dc11a4af41564c600117b6c37366d00510d58016626c0e3613c2c0612819643940ec426426f42500eb59981c6586818c585c12a002001b6e341a02c54007001c014582c128164c0009a44052422012f000183f1f1c58b08f0016083423600392cc017423905d1eea05e92c900959690081ee701ddeda01a835207548e30028000613984b425435608f00160bad1a30d2931107dd2c900952bc0109f2f083dee701dde1d03c1eda01a83520754236003835700442390341319004189a019d84e04c5846015584201950e4033109809b909403ad09007ed08c07e5667028161b0ab9617035d613089960f0524d4a01bcd470a70d3f0a60d430a68d450a6cd3d0a5cd410a64d3b0a58d4906081210018c31000d72508a86ad0d246af00067ab001187e06610c809cd64b0024587052c58f063d64f06b8008006db8d0680b15001c007005160b04a05930002691014908804bc7c6003d83e002012300308e300290cc00640001f2058508f00150bad1a30d2931107dd2c900952bc0109f2f083dee701ddeda01a835207543570045e1d03c023600382390341319004189a019d84e04c5846015584201950e4033109809b909403ad09007ed08c07e5667053161b0cf5617070d6130ce960f028c5900034d4a01bcd470a70d3f0a60d430a68d450a6cd3d0a5cd410a64d3b0a58d4906081210018c31000d72508a86ad0d246af00067ab001187e06610c809cd64b0024587052c58f063d64f06b8008006db8d0680b15001c007005160b04a05930002691014908804bc7c6003d83e002012300308e300290cc00640001f2058c1628588161023c003408f239001c66d005100013180d5c01102f51ba01fd1ab01f91a702511e6015d1fe01351b304e91e303a91a30079dd80a09dc906d5dc506d1e040a11e1c0a19dd10c15e010ffddc10c08236003823908252d402a92fd02ad2cd02312c501a52c101a1300030d2bd05588e40071edb0dcd9b4014599c0481999047d97005099690475961034595d03cc35607543530275f3601c812300308e3002800061fd84f611d84360fd3194224d4b30c06ae1ab023c048001000345910d0858d08a458b0d045890d005850ac4000592c592163858600240102c4c1ea2c441a36f402026f341ad0010008000c2002c3c1bd2c341802c2c17f2c2417e2c1c1bc593c18e16300111a840164324198478c0ea426413146cc13a424405546ac07e4234065469c09461fc1767804117613c1757744116611c1737724097610c14077140b14c6008f4b500aa4b2004a4c5023b4bf40ab4b3408c4b140694b04068239001c66d005166c0262666411f65c014265a411d65900b565840d165740f30d581d50d4c01508e000e08dc009002401f4224130001c0142c54007352806f351c29c34fc298350c29a351429b34f4297350429934ec2963524182582c128164c0009a440521f1800f4330019238c00a000183e1f2023c00200102c4c1ea2c3c2d86f402022c1c0b8593c12b161000d2c441a32c24157161c1292c3438b2c2c38a6f341ad6e44165583c26a6e943d80010008000c01146e807f77600b2615c05c4284017164c0002c54007164431316243b3162c01d001c014163c0189a44052433001900013154b552c947891b246a91a64321098424108c352c7c71a8058c08e400800440c930b8259740c0961a7819d47fc1dd1a8c0365cb4276047800504740111aa43b21a943a946b804c7730081612c05b47e83b643903e242542f978604056fa01366e641a2625c3722c4001043843e12c24146599812c598c348161800d2c4c1ea2c3c2d82c342d72c2c1e92c1c38f161412b6f402015938200164c0002c5400704840061ab43499eac00416443139a44052048c00c433001900013154b251e246ed1b246a91a6352c7c71a8058e163058a16202390020003004401130941be309c0c530ac39f30bc3a830b43a730a43a6308c3a530843a41a8807072c820672f83ee73f83f55cc00581abc00130c40031ab4349048c00c00027aa47ed1bb46bd0e01aa06a41a8011d00442016f441ea00080082c4801000141fe2c442162c3c2152c342142c2c28b2c242132c1c21259280fa001c0142c5400743300190002690432058f0020018002000507f800309c564a03e96230ac058e0034585005c5870eb459300005910c4c5890ecc58b007400700510cc00640009a410c84285098424108c1630008005c00d163421f163c18630bc0161614017161c3ad428005c61580b20470005776407f047c1af46ec2ed5ca0018164c00004840061ab43499eac004164431316243b3162c01d001c0149a44052048c00c4330019,
0x10010123003011e0014c25004cc230050c27003d1ba0054c2b0058c2100210a100000001a9c000056cc2e001d0a1000000072fc00203880090002691000909400410e40045091004908d001800042840000578c2e001dd02004400043900110430c2e001dcab0018000423400603a5cab0018000308c014044d1fe0081781005011e0014000740801103351a7008411e001400072ac00600141230030121001811d004400004780050241cb2005800030ac01601611ae007973100440000474011031cc2e001d094004000072c80160321cea003c000309c00f0245cea003c00030940130b79cea003c0003084008007d089002160b00000000024000004a7ab00111ae00791ba00551fe00806a300291ab004c6a1003400042440120a0c6af00046a9000c6ad00246a500386a100346a300280005e04014006a7ab00106a500386a100346a300280005cc401107767ab00111a700851fe008012300311ba00551ae00791ab004c6a30028000425001004e10cc0064c2e001c00073a800f04a05930000000582c0000ec8121001812300311ae00791e3000c0001aa40030ea4121001812300311ae00791b300880001a9400e0bb412100191ba005412300311a700840001a8400d0dd012100191e6003812300311ab004c0001a8c00a03546ad00247c700348e10058d49001ce63005e691000800030b800700026910008000164c00004107c8000d87f0028000478c0030f35882003e7ab0011843007189a005023c0021896004184a0045847006c7c8000d1a3006187f002984f0074000422400804c87c8000d84f007400046cc02203747c8000d8430070000469c02103787c8000d847006c00046ac0130008007004c0009a44002020823c00212fc002800061fc00a026023c00212cc0074000613c01d012023c00212c00070000610c01c00e023c00212c4006c000611c01b0089eda004d1fe0080000001c0130139f1a00280004bf000a0175eea00740004b3001d010dede00700004b0001c0111ee2006c0004b1001b02a47c8000d89a005000047f802002a07c8000d882003c000479800e0478352003999900280007c6800a040c7c8000d856005400046e801502f87c8000d84a004400046b801e05e8352003996900800007ba801d03c8352003995d00900007b7801c04703520039961008c0007b8801b0d6c7c8000d2bc0084000468c01800f823c0021319006c00062680140a1423c002131500600006258010014023c00213010078000620800f03988e300288e5003c8d500708d700408d900508dd00748e10058000666400a00e423c00212d50054000615801500d023c00212c9004400061280110081eda004c00065a402008708e30029eda004c000657402405a88e30029eda004c00065840230109eda004c0004af002101c9f37006c0004c6401b07e1f3300600004c5401809950cc0065f1f005c000398c0170115f1f005c0004c0401e01c50cc006599d00580002384016023999d0058000237401d01b1ef300540004b540150235971005000023640140095ee700440004b2401103959650040000235c010022d9650040000235401c004c35200380007b68013027435200380007cdc01b084035200380007ccc018018035200380007c7c017027035200380006674016035035200380007bcc0150210352003800065c401401dc35200380007b9c01101d83520038000659401007548e3002835700380000d4800e01b83570038000239400f02188e4007023c00200000d5c00e021423c0020d49001c0001f1c00d0d2412300327ab00100001ab400900067ab00100001abc001001a7ab0010000048400608647c8000c00008f000802787c8000c000352400706ec7c8000c0009eac00402188e4007035607543530275f3601c9318001023c000c8e300280001f20003038908d01950910155843012184700e12c0010d2c401110a00171094016dede03c9ee2047185600e584a00d10e4038c00906fe691014995d087196105a92d501b12c900947c60309eda004def30351ee701dc7c500c47c100ec7b900e8352075589a00f8357004423c000c8e300280004c607c8001000300007c808f00030bad1a30d2931107dd2c900952bc0109f2f083dee701dde1d03c1eda01a83520754236003835700442390341319004189a019d84e04c584601550e4033109809b909403ad09007ed66703f161b08a16170629613089c58c0034589005c58b0059842019508c07e560f028c585005587e06610c809cd64b002458f063c587052d64f06b8008006d08804bd83e002172508a86ad0d24c31000c6af00041210019b8d068160b04a0d4a01be7ab0010b15001c59300000070050d490608d470a70d450a6cd430a68d410a64d3f0a60d3d0a5cd3b0a5a69101487c6003d0cc00648e3002812300300001f2023c000c20c4b1004408d800e7b8811c08e4177658416a4c040457b680137c7c0600d481d50d5c0114c64017626c0e3,
0x400b1a9400e1a8400d1aa40031abc0011a8c00a1a9c0001ab40091a7c0041aac0020000000054173c00080001aac00203f973c00080001a7c00403b51ba005411e0015cbf00080005cf0002087a7ab]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 14 c_P (by decide +kernel)

def R0 : ℕ → Bool := fun _ => true
def R1 : ℕ → Bool := fun r => R0 r && !r.testBit 0
def R2 : ℕ → Bool := fun r => R1 r && !r.testBit 4
def R3 : ℕ → Bool := fun r => R2 r && !r.testBit 6

set_option maxRecDepth 100000 in
theorem rows_ok : ∀ r ∈ rows, R3 r = true := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1334440654591934506251037353264088341 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
    8 ≤ t := by
  rintro t ⟨C0, hC0, hs0, hev0⟩
  have e0 : ∀ r, R0 r = true → C0.eval (xr 7 r) = rowFun 7 fn r :=
    fun r _ => hev0 (fun i => r.testBit i)
  have hs : C0.gates.length ≤ t := hs0
  obtain ⟨C1, hC1, hs1, e1⟩ := elim_step0 7 0 (by decide) (rowFun 7 fn) R0 1 0 0 6
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) C0 hC0 e0
  obtain ⟨C2, hC2, hs2, e2⟩ := elim_step0 7 4 (by decide) (rowFun 7 fn) R1 18 2 0 6
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) C1 hC1 e1
  obtain ⟨C3, hC3, hs3, e3⟩ := elim_step0 7 6 (by decide) (rowFun 7 fn) R2 68 4 0 6
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) C2 hC2 e2
  by_contra hlt
  exact unsat (sat_of_rows 7 4 (rowFun 7 fn) rows (by decide) C3 hC3 (by omega)
    (fun r hr => e3 r (rows_ok r hr)))

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [1, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [4, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [6, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [2, 9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 10], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [1, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [11, 12], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [13]] 14

set_option maxRecDepth 100000 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 8 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩

end PEqualNP.Outside.V_meta_94003__k8

theorem PEqualNP.Outside.V_meta_94003__k8 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1334440654591934506251037353264088341 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1334440654591934506251037353264088341 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94003__k8.upper, PEqualNP.Outside.V_meta_94003__k8.lower⟩
