import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_100377__k8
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

def fn (x : Fin 7 → Bool) : Bool := (340282366920938463463373199992456478720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [1,9,17,25,33,41,49,57]

def F : List (List ℕ) := enc2 7 3 (rowFun 7 fn) rows

def c_Kw_0 : List Nat := [
0x1000000000000000000000000000000000000000000000000000000000000000000000059800000000000000000000000000000000000000000000000000000000000000002630000000262000000000000000000000000000000000b1986600000036dc75950f4396458d620025f7180000000715c4978000000000000975c30025c0d80000000000000000000000000505865b96a599625795a55000000000000000000000025494e52000009465093e4e000009340000000000000000000000000009300092e4a000000000000000000000010d709c1701bf6f9bd6f2496edba6e64891db85810c42db76d95f429b56d1b357a46000009164490e4290640368000000000000000000015d250b03655c56d096c95a5663f6c5586c15700156555546bd536b952545508f90841cd8418d724c7b8f63c1ea3b8ea39000008e2378da35000008d01304012000002be33002320000000000000008c4000000000000000008c00000000000000022f00000000008ba2d000008b22b8aa298a000002270022600000894006b62488e2288479000000ac00000001e03c53c000003f0000000059161ac0000009c0000000114480014e0000007c0e1dc0000076000002b800000000983b0014d00000078350e80000000000000001d0d03e0000000044880000700d41400000750000087dab410d62b474000000014c878006a89252d03000001ce1d001a91c90200101001a815cd569d4a00056870001c5a686da513c70001490014811cac245a48680068c0086443400d4862176882a858ff1bcab3f8fd3f0392a9a16806e2a4d31b547519450014450e15850fb5099f84c003e8d200000344f98485f678901b141500d033c6b4fc002a13e00000338f8844f7000f629ca68413d4f0004ee0f838a52919d83400670cd66e0c000cc0006a82c0032c19000a323c00000002388d000008280f0019a00000000000000000000824090013a00000000000000000000045393d400000ca00000000008200081c0c6648c00206816040000080c00028f43240000000288000000000000020c84e00000000000a1000000000002cf3156024dd364d5344cd32804002808b109314c12f1384d660004b88a00000000f200000000004b43d65c0031c00801ff00000178f17f8c67f5fc7edfa00000314542246900000310f000000118c30000022000000007e40014d960000000068000007e000130ef4b1f74ad954a929650000cc4b21c670c829308003b92849d2649593000007d8c13b5927d400000003004a27c9e2fd24000003b086645f4641f3000002f923214eb489f2000000018f7c46600000000007c0ea4858e7bc00000002f4007b8254818d6318b194bc62800624007b42f2ec00001ec210ba000006200000021274007ac001748300000001870b9ea0001b7a5e8000002080047c00478412051d00000190632700000186055e700000614000000047000000000500000000001840000046c00001e60b5e5200b93a4e81fc7e090004680026c5c16c521887d12400000007900000183609e3604006000039d7f46400398e55f8000017d390e3789e14611745800781df268995f17b38915144000017a779dd2e1dc5e5db1f000001da765d875d14758002dc00755780c4400e0370b030168000a02308820060170680000000000b6751d338400001d22d4005dd76744005d5132d0982cc612c8005d0975cdd0448e037c00001cf44572738de2580000000734dd73110370005c4005c16f72d6e180950580601c0500c0101002,
0x19aa699a2679996d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000099664000005b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016b729c95a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c85a56800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001670000000000000000000000000000000000000000]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 10 c_Kw

def c_P_0 : List Nat := [
0x123440122314028231c031233c0320001ea259551f53654d8535d4d553510d34349022c00148cd06c48cb05648c905608c3055c8d100488c500a08c700c48cf00c80007a8965511b400808ac001000c0f800140a547540b446901100000d75351046b002000608a8001000c14100140a347940b546500dc0000d8534d0469002000608a40dc11a000211ac11011b4112118c05f471414046940a546540a346140cb0010001002403811bc027119c017119401647d01ca000c06c001c01111c400f0001ea25950d953590d4434d0d24087800211bc170119c1ca119416d46100cc0020001001419f11b402211ac02111a401f118c019001c01111c400f000c06c0001ea259511f43654d24072801527941ba278c1b927841b8276c1b7161800415fc1eb15f41ea046c073161405b160c05a160405115ec0484c3418c279c041277c04d277404c5db018927a407a162423c27ac1057eec079162c0d70001ea33ab4e9d3a34e7c39b4e5c3930e3c081401527940c5278c08727840675cf40565c740465c34042047000304841c4276c24127ac105047c0d67eec0790000e7c3970e4c27a09e627789dc15fc11a07ac01527940c5278c08727840675cf40565c740465c34042047000304841c3276c23f27ac105047c0d67eec0790000e7c3970e4c27a09e627789dc15f411a07a8015279415f278c10b278410a276c15e161000415ec18c160c18b160418a0484074161c09a15fc06115f407c27ac1057eec079162c0d7000130d3ab4e9d3a34e6d3970e4c38f09e827989de277058806300152794068278c08727840675cb004e5c740905c340d3046800304740aa276c0d94af007b4ab00b64a7005927ac105047c0d67eec0790000e6d3970e4c38f09e827989de277057b048018c000c11b040411d02ad2ed04612bc02dc11f03580003a34e5c160c120062c003046c14a04740ff4bf41824ab0113047c0d60000e9d3930581048018a044c580001058302dc585038857b01652dd03512bd02ad2ad03fd29d02a811c000c12101d0587026857f018457d01f130c062411b02b058b035c11f03580005db0ead39f0e5c3930e3c16201890010587038c57f045c57d04592dc0400120000c11d0878585016c5830168581014457b012011b02b058b035c11f03580005db130c3ab4e7c162018908d9fbb01e400027ac10508d5fbb01e4000162c0d708d1fbb01e4000047c0d60250afd094cafb0948af90944af3094069e0018697081469507ac69d063069b062c6990628693062542507a8aff0238af70234af5023188408a4b0103586a10248b03035c6a30415ea201e4b05088a0d308546a508840007eec0790250afd0324afb0284af902818550079835007582500702340000239058caf3092cb03035cb010359ea201e4af50230af70234aff023988408a423300ed42507a8b050888f950898f750890f65088c23708820d30854fc4087c0007eec69708140942bf40c92bec0a12be40a0615401e60d401d609401c08d000008e41622bcc24a2c0c0d72c040d67a880792bd408c2bdc08d2bfc08e621022908cc03b50941ea2c142223e542263dd42243d9422308dc220834c2153f1021f0001fbb1a541eb0250afd0814afb0284af90281844009583500e582500f423200002350030af309253d4046d3c404693b4008c692001869d07a869b0610699060c23901e069f047c697019069502ec6a30414b03035c6a10248b010359ea201e4af50230af70234aff023988408a4b050888f840894f750890f65088c2370880f5506b20d308546a50884fc4087c0007eed42507a80942bf424f2bec24e2be424d2bcc24c2c0c0d72c040d67a880792bd408c2bdc08d2bfc08e62102292c14222834c2150001fbb1a7423807a800008cc04708d403450141ea4f5018408dc2203e902273dd4224000069b08e01840000233015c23500cd41507ad3c4060c2370880fb408a0f65088c0001a64238060c1831a600061a6c1841a7401a1a4c0234fd400d4f540344f140334ed400c08d000008e40781a7c11f1a5c0641a540bb509022908cc0771a8c1051a840927a880791a942213e542263dd42243d942233d541ac08dc2203f1021f0001fbb6210229001869f01fc69701f869501f53b4010c238000023500a869d063069b062c699062869306246a304146a10249ea201e423301dc6a50884f5506b02370880fc4087c0007eed884509022908c5a54087c0003f1021f08c1a54087c0003ed022808bda54087c0003e9022708b9a54087c0003e5422608b1a54087c0003e10225089da54087c0003dd42240895a54087c0003d9422306b1a54087c0003d541ac08ea0d308540002c1422208e60d308540001a9422108e20d3085400008dc22008ca0d30854000695021f0889a500880d240669a53088c00602b8e3c0855a5506b1ea201e411e08ccf54087dfba08ec23608dda430885a490891a4b0899a4508a1a4708a5a4d08a9a4f08ada5708b4000834c215,
0x135940f4355008b35140c834d413734940542c001be7a8c205611020660d40f360940c76154138619020861d020960540f262100ca0000ead3a74e8d39f0e6d3970e4c38f0b031a8019908b165408791f40710d940288d840664d7404e4d6503d0d54022cd450320d3504dcd250150b0006f9ea30814e9c0038e8c0020e6c002ce7d0040e5d0024e4d001ce3d0028eac006187400f9864009984402b5855007983500758250071815006d88400a8234000023300e8239010d425047d41502e940502713e502013b501fcfb408a0fa4089cf840894f950898f750890f65088cf5506b0fc4087c23708800002c0c6a01a7c11f08b165408791f40710d450114d350148d25012d71d024170d034d6fd03f52bc01ed2ac02d929c016457a0010d840224d7400f0d54014c585026175c024574c01c572c01392cc01bc11a000c11d06f4d65017573d06f0d9402289e800d576c062458906ec583062c581062812101d0587026857f018457d01f130c077dea3081458b035c11f03580003ab4e9d3a34e7c39b4e5c3930e3c2c006a006f800416140e215ec0594b740d44a740aa162c0d70000e7c38f05881618582160057e15f011d06f400415ec11516140984b741a64b3006f0468003047405616241bb162c0d7047c0d6000173d39f0e6d1618582160057e15f012006f001527a410c279c1c127941c0278c1bf27841be277c1bd27741bc276c1bb27ac1057eec079000058904801bb0004005034400301a563403015e503a48cc00148cb08c08c907cc8c308bc8cf07bc8c707b88c508b846d008846b0084469007c46300651f508b4d7505fcd55077cd2405dcd4405e4d6405f12ed04092cd015529c00a52bc05212dc0400009097c12004309e800549e707049e507009e306fc9e106f89df06f49dd06f09db06ecd950464588083c00700448d10049ea30815fbb01e49eb04140004c30ead3a74e8d39f0e6d3970e4c38f0b001a801df000400504f400301a561406415e504800003550d25232c0080018230000400504f400301a561407cd5e506340003550d25232400800181f3000846f0420467053c465041c471003c4630064469007c46b008446d00880007a891f4230c22f000846702c846501811c4023c004000400301a446f057162502fd5e507bc0070044471003c0007a88d6534948cf11b046a11a046200201ef023d1c501800040004464000800301a446f056c467054562502f95e507b80070044471003c0007a88d6534948c711b046a11a046200201ee000846f0568467054046508f4471003c0007a888c511b046a11a0462002022e00148c303048cd04888cf02fc8cb02788c902748c702f88c5048d655034960404f1624033c002000400502a000700448d100480007a891f53650d65351400808b400415fc0e515f40e44bb00725d3403c35d422a11a800211a422936100895d7014b4bf41e2118c1ca11b422b233c032231c0312314028002403811bc027119c0171194016595021e47d01c4359405d351404534d4052349404b5cf40565c740465c340425bf406e047000304841c3161c1e3365008a279c041277c04d277404c27a00355db0189001c01111c400f7a8c20515ec0481604051160c05a161405b046c073162c0d7047c0d6000130c3ab4e9d3a34e7c39b4e5c3930e3c2c006a0162020f001057f060457d078857b012058101445830168585016c58b035c0004c312fd162058607880052334049232c0842324065589413f581420f57d419c000800100140cb230c10647100b1469009546500db461005f001c01123440120001ea23590d4434d0d2423388c6231046300201ca00148cd024c8cb02bc8c903608c3042046e000846708b846508b48cf00c88c700c48c500a16540728003051846d008846b0084469007c4630064471003c8d100480007a891f43654d643510d3434901c4001057f071057d070c57b012058101445830168585016c58b035c0004c309de27705881618121070c0052334093232c0af23240d8230c10811b8002119c22e119422d000c14611b402211ac02111a401f118c01947d422c233c032231c0312314028595021e361008935d003c3550053359405d351404534d4052349404b5d7014b5d300725cb00705cf40565c740465c340425bf406e047000304841c54bf41e34bb40e64b3409911c400f2344012047c0d60001ea23a74e8d39f0e6d3970e4c38f0d9527a49e6161c11a078c0052334049232c0842324065589406b58140a657d40a40010001002425c230c14f001c01123440120001ea23590d4434d08ce23188c4119c00208b80052334049232c0842324065589406b58140a657d40a40010001230c10700241c2001c01123440120001ea23590d4434d08ce23188c4119400208b40052334085232c0ec232412558500cd58d00d059100fa000800100140cb230c106461005f118800211b422b11ac22a11a4229002403811bc027119c0171194016001c01111c400f,
0x10064469007c46b008446d00880007a891f435148c711b8008001421200148cb03b08cf02f48cd04888c903a88c70485634034160404f000035d4d4523408c4230800303b020411bc17400011f447144700810002119c176119417547500f911bc0af58d40ec11c400f118c01911a401f11ac02111b40220001ea247d0d75232c005083c0061a841ed1a4c09b1a7c07f1a740b81a6c0e81a640e71a5c07e1a5407d50940784f940754ed00431a942213f1021f3e102253d541ac0000d951a8823907b42090000d743554d451a8820900186a10474693026c69f01fc69d02e069b03a0699039c69701f869501f53e501d53b4010c2380824f5506b0f8408946a5088400035d0d5535146a2082400008cc04708d403450140204f500141a8020f1a7c0801a7411c1a5c0631a540624f9020908dc2203e902273dd42240000d743554d451a8823808241be3ab00183a7000e3a3000839f40102c040c83974009393400738f400a621007761d00586190044615407660d4039609403d605410408c800008d400c4fd00814f5011b4f1011a4ed002339b000b1a4800661101c01a641831a6c1842c080943f1021f3ed02283e902273e542263dd42243d942233d541ac08dc2201a942210000d451a886a01a7869c1a5869408e020f06f8eac0060e9c0038e8c002188400a987400f986400994250191415020d405017069600186950820e7d004069d0068b010320e5d0024e4d001ce3d0028e6c002d85500793f5003583500758250071815006d844070069f047c23400006a1047423300e8693026c699060c69b0610b020250fc4087cfb408a0fa4089c6a50884f950898f750890f65088cf5506b02370880f8408940004f90d5535146a208e020906f8eac0060e9c0038e8c002188400a987400f9864009942502ed41502e54050208e3d0029815006ce4d001d8250070e5d00258350074e7d00418550078b020250fc4087cfb408a0fa4089cf950898f750890f65088cf5506b000039b4b001a8069508d42080018693026c6a1079069f01fc69d02e069b03a0699039c69701f869501f53e501d53b4010c6a50884f840894f5506b000034906a208e41e402f0eac077d42501e0e3c070412102c0238013cfc4087cb0202520d308540005db46a3077c0942c041602bfc25a2bf42592bec2582be42572bdc2562bd42552bcc2541a8825b2c14222834c2157eec0790000b0202500754f9011e08e004f1a882082c0420160d0009605000a3e10225834c2150000e6d3974e3d3514d242c0c201001869f020069d0470697018c69501886a10050693008d3e400e93d500e53b50410232000069b0610699060c2390818af504c4af704c8af904ccafb04d0afd04d4aff04d8235006c6a50884f840894f750890f5506b0237088000060d58153514b001a882080018693026c6a1036869d0590697058c695058869f071869b043869904353e501d46a50884f8408940002c00afe2bf0afa2be0af62bd06a208e4206000846702c846501804630064469007c46b008446d008800047d11c511c046e081000100140d1000c06958d00c057940e92330005232c23023241f3233c1ef231c1ee231422e230c22f00240a911b402211ac02111a401f118c01947d4202365409f361412d35d412c35900f035540c435100c25db41df5d7421d5d3421c5cf01a75cb41a55c701473ab40bc3a741883a3418739f018639b411e39701855094078505414e50141ab4fd014d4f940754f5014c08e004f001c01123440127a8c07a3f1021f3ed02283e902273e542263e102253dd4224834c21500012dc4af0e3d3494b0327a46a3048011d080c002118c05f11a40b511ac0b411b4096461419b4790144475021246d013e002022d11bc027119c017119401611c400f0001ea247d4d943610d743594d543514d25080800415fc02b15f402f15ec0481604051160c05a161405b162c0d7000130c4a7458816181e5001057b012058700c058500fc58300dc58100d857f00ac57d00bd30d035529c03ec11a000c11d06a858906ec58b035c11f03580005db4eac38f4120077c0061a740b81a5c07e1a5407d1a6c10e1a6410d1a4c1614ed004308e01c02bcc2022be42032bec2041a942213d541ac00018441a886a01a781c0010c238013d3b50794f5506b20d3085400038f0b031a8c1c10018697018c695018869d0068693008d3e402b53f500353b50030234000069b0610699060c23300946a50884f840894f950898f5506b0237088000061106a21a8069e08e01c0000846906b44630418471003c4650058467005c46f009c0007a891f5230c46c11a800806b4005232c0ec233408558d00d058500cd000800100140a32324153230c1ad46500dc11a0002118c1ca11c400f23440121194016119c01711bc02711ac22a2314028231c031233c03211b422b7a8c0ae001c19d000165547d4d753590d553510d34349000806fc22c595021e47d01c436500a2361019935d0139,
0x10894f950898f5506b0237088011f0358b0202500005db530c3ab4e7c39b0e5c39306a20480179070d30d01d058707140003ab49e627789dc162012105b420935d417f351017935501de4bb41024af01484b3021b04801bb0000e8d39b0e5c1a88589052c00d08d000008e42064fd002d08cc03b2c040a2359017c5094024365409f5db410c27a016d1a801991a8c1c12bd408c2bdc08d2bfc08e62100ca2bec0a160d40f32bf40c961541382be40a060940c73e5422608dc2203f1021f2c080940000ead3a74e8d39f0e6d3970e4c38f010c01d0120043130c0464588052c57b0630d940229ea308149e805b5fbb01e40005db4ead3a74e8d39f0e6d3970e4c38f010c08b11f407116540878d25012cd350148d450114d840224d7400f0d54014d6fd03f570d034d71d024175c024574c01c572c0138d65017411a000d73d06f0121015411d02a858700c058300dc58100d857f00ac57d00bd2cc01412bc01ed2ac02d929c016411f03580007a88e9d3a34e7c39b4e5c3930e3c36549e915ec18c052c0005db4ead3a74e8d39f0e6d3970e4c38f058815e814b01bd2cd026011a000c584001011d06f45810628583062c12101d0587026857f018457d01f130c052c58b035c11f03580005db4ead3a74e8d39f0e6d3970e4c38f058815e814b001057f039457d03912ec01c974d00f0d7508a846a000846d08ac46908a4463072800900e046f009c467005c46500588cf00c88c700c48c500a11f407116540878d840224d350148d650174d450114d25012d75c052d70d010973d015971d01196fd01b811c000d2fd0788121070c587078c11b01cc585016c583016858101440070044471003dea308149dd01309df01349e70104d9402289e805b458b035c11f03580005db530c3ab4e9d3a34e7c39b4e5c3930e3c162057a052c1b815ec0484c3418c279c041277c04d277404c5db018916241d20000ead3a74e8d39f0e6d3970e4c38f09e805b4005233c0bf231c0be000162523408cc23288c823108c204401be3ab00183a7000e3a30008621002a61d003e619002650940645054083501405c1a5800639f40103974009393400738f400a1a54208615401e60d401d609401c605401b08d000008cc11a1a7401a1a4c0812c0408b39b000b1a6c1841a641834fd41d361101c01a8c04f08e41b9365006d35540a7595004a58540852330005233c0bf232c09e232409d231c0be589008f0010001231422e00241ba1a7c11f001c011234401246d40df230c107118c05f461416d11a40dc465410f11ac11046940dd11b4112000c0ce47140602c080943f1021f3ed02283e902271a942213e542263dd42243d942233d541ac08dc220834c2150001ea235946a011940dc04682320000235003469b07a0699079c6a3013c2370880f95089a0d30854b0202500004fd46a008e01d3046c6a3013c23906e4d3404e8d9402a5195043d1f5005a0d30854b0202500007a886a0119400906e803527a409f16241bb5db41df04840b02c041601a881ed834c2150001ea236546a008e41b9001057f07ac57d07a811b01cc585016c58301685810144589074858706dc58b035c0004c30ead39f0e5c39309e827989de277057a06e001527941ba278c1b927841b8276c1b727ac1057eec07900009e827989de277058706dc25e04801bb00009e816241d204012dd05f01200430588062576d0229fbb01e40003ab4e7c3970e4c38f0d9435909e905f0005233c1f5231c1f4000163523408cc23288c823108c204dc002119c1d311941d2118c01911a401f11ac02111b402200011f4479447011b811c06f8eac0060e9c0038e8c002188400a987400f986400994250191415020d405017069600186950820e7d004069d0068e5d0024b0104dce4d001ce3d0028693008d85500793f5003583500758250071815006d3b5003023400002330468e6c002d844070069f047c699060c69b0610b020250fc4087cfb408a0fa4089c6a50884f950898f750890f65088cf5506b0237088000034d46a21a80238046c19939f40103974009393400738f400a615407660d4039609403d60541044fd00814f5011b4f1011a4ed00231a480063ab00183a7000e3a300081a7411c1a5c0631a54062621007761d005861900444f9003a39b000b61101c01a7c11f2c080943e542263dd42243d942233d541ac1a942213f1021f3ed02283e902273e1022500006a21a8069a1a60233046800008cc05708d4033505402e4f1001308dc2203ed02283d942230000d8434d46a108e01900824d5404f4d75083d61406408ca00148cf02f48c903a88cd012560403d48c7084962501ac004000400304ec00700448d100488c308bd1a507348c508b846d00884630064469007c46b008400901791c50810471003c0007a891f43590d451a8846e04f4002119c1cd11940dd118c01911a401f11ac02111b402200011f4469447011b81cd037446400091a403d446705456050484471003c463,
0x13d541ac08dc220000186435946a208e008c001869f02e8697020c69502e46a100b469d0068693008d41400f93f500353b5003023400002330160699060c69b06106a50884fb408a0f950898f5506b0237088000061d0d651a8823802240061a840201a7c09c1a5c05c1a540821a7401a1a4c02350100264fd400d4ed400c08d000008cc04461940083a340725d3403c35d41bf002403847d01c4595021e34d40523514045349404b35500535c340425c740465bf406e5cb0070047000339b0179046c0734c3407c4bb40e44b3411415f0063160c08c160406215fc0891a641831a6c18408e41ed1a8c1c1048416d279c041277404c277c04d7a8c07a1a942213e902273e542263d541ac08dc2202c08094047c0d6000176d3ab4e7c3970e4c38f0d9535909e91620586018804e39b000b5cb4053611017f35541bf002403847d01c4595021e34d4013349402c1a800061a7c09c1a5c05c1a540821a7401a1a4c02350100264fd400d4f140334ed400c351404535d003c08d00005c740905d3008008cc0440468003619400804740ab3a3418b4af00b71a641831a6c18408e41ed7a8c07a2c080941a942213e902273e542263d942233d541ac08dc220047c0d60000e5c3654d6427a46a2160c120023004e5cb405339b000b355422c611006247d01c4595021e361002e3514014349402c1a800061a7c0ba1a5c0831a540b91a7401a1a4c023505003e4fd400d4f540344ed400c34d405235d003c08d00005c340d35d3008008cc058046800361d400e04740ff3a7418a4ab01131a641831a6c18408e41ed7a8c07a2c080941a942213ed02283e542263dd42243d541ac08dc220047c0d60000e4c3654d6427a46a2160412001880061a840201a7c09c1a5c05c1a540821a7401a1a4c02350100264fd400d4ed400c08d000008cc04461940083a340725d3403c35d41bf002403847d01c4595021e34d40523514045349404b35500535c340425c740465bf406e5cb0070047000339b0179046c0734c340614bb40e54b340e11a641831a6c18408e41ed1a8c1c17a8c07a1a942213e902273e542263d541ac08dc2202c08094047c0d6000176d3ab4e7c3970e4c38f0d9535909e915fc12002240061a8402e1a7c0ba1a5c0831a540b91a7401a1a4c023505003e4fd400d4ed400c08d000008cc05861d400e3a74091361412d5d740635d30080046800304741bd1a641831a6c18408e41ed1a8c1c11a942213ed02283e542263d541ac08dc2202c08094047c0d60000ead39f0e5c3930e3c3654d6427a45881618582160057e15f0120018c0061a840201a7c09c1a5c05c1a540821a7401a1a4c02350100264fd400d4ed400c08d000008cc04461940083a3407135d412c1a641831a6c1841a942213e902273e542263d541ac08dc2202c08094000174c27a46a208e011b020008a3a701a93a301a84bf01804bb017d15e800416140984b3006f39b000b611006235d003c1a8c1c17a8c07a3610089162c0d72c08094000175d5d34ead39f0e5c3930e3c3654d6427a45881618582160057e15f011b018c22c47d01c4595021e351401434d4013349402c1a800061a7c0801a5c0631a540621a7401a1a4c0234f900ad4fd400d4f540344f140334ed400c08d0000355017f08cc0251a641831a6c18408e41ed1a942213e102253e542263dd42243d942233d541ac08dc2200001ea26110d953614d7535906a2018822c47d01c4595021e361008935d003c365008a27a008e351401434d4013349402c359402d7a8c0921a800061a7c0801a5c0631a540621a7401a1a4c0234f900ad4fd400d4f540344f140334ed400c355017f08d000027840f1278c0c65d700915d30071046800304741bd161c09a15fc06115f407c4c30179160418a160c18b048416d279c041277c04d277404c5db0189162414b08cc025611400b39b410c1a8c1c11a641831a6c18408e408c62100ca2bec0a160d40f32bf40c961541382be40a060940c71a942213e102253e542263dd42243d942233d541ac08dc220047c0d62c080940000ead3a74e8d39f0e5c3930e3c02280c527900155cf41a6276c0d94b7011515e8004161408d27ac1057eec079162c0d70000e7c27a09e627889e027789dc1620586160858015f857c048011b0238015279415f276c15e27ac1057eec07900009e827989e227809de2770585048008d0150b000818d24079181503c86a30704af50230af70234aff0238b0202500006214e3c2bf0afa2be023902300061a840401a7c0801a5c0631a540621a7401a1a4c0234f900ad4fd400d4ed400c08d00001a6c1841a6418308cc0251a942213e102253e542263d541ac08dc220000184435506a208e017f00186a1010069f0200697018c695018869d0068693008d3e402b53f500353b50030234000069b0610699060cd55031023907b572d0694d94022811c000c9e806e011b01cc57b01202330095845002c9dd01309df01349e701046a50884f84,
0x17a88d943614d643510d3411b846c11a807f0008463038046905c51e505151a403d80003614d4411c046e11b046a119846400240920008463037846905b91b501a91840330008020c471003c4650058467005c0007a891f53650d55349046e11b046a020c005233c0eb231c18f23141f2233404a232c086232406658500cd59540d20008001230c1ad001c011234401200140a80001ea247d4d94355446c11a8008020c005233c0ed231c12423240652334049232c084591014357d40a4589406b58140a60010001000c141231422e00240a9479411c230c22f11a401f118c019001c01111c400f23440120001ea247d0d943614d643510d3411b846c11a807f00148cf00c88c700c48c901948cd01248cb083d654067d5f5029162501ac8c508b80040004009017800305191c508108c308bc469007c46300651f501f80070044471003c8d100480007a88d953614d753590d34349446e11b046a01f8137232c12023240652314028233404958d00d0579006957d419c595006c589413f000800100140a347100b146500db1188002230c1ad11a42290024038119c0171194016001c01111c400f23440120001ea247d4d953614d753590d34349446e11b046a01f80da1a800062c040541a7c07f1a740b81a6c0e81a640e71a5c07e1a5407d1a4c16134901e44ed00431a8c1c12bcc20060540f21a942213d541ac2c080940000e3c08e407d07b4238046cd940680d3408386a1024800602b80007a8c6a201cc0921a800067a880d31a7c0ba1a5c0831a540b91a7401a1a4c0235010026505003e4fd400d4ed400c08d000035940891a6c1841a6418308e40c908cc0252bec0a12be40a0621401861d400e6194008611400b60d40f360940c71a8c1c160540f23ab40733a7414a3a3410139b406f3974219393421638f40fb4c340614bf41814bb40e54b340e14af41784ab41d54a7402b1a942213e902273ed02283e542263d541ac08dc2203e102252c08094000185427a057f046c02308b11f407116540878d740080d8400b8d450050d35004cd2500b06a000d4d9402385890748b010660d5405fd3b500313c500cd3d500d0234000023300942370880f840894f750890f65088cf5506b00007a8988461114155014d6427a06a208e00d303686a00018b01015069f01fc69701f869501f469d0590693058469b04386990434d2407913b4010caf3081cafd03246a50884f5506b000061518142be8af81a8823903240241a80035509002a2c0419808d0000355017f16241d208cc0253f1021f08dc2203e102250001ea2621184436509e81a88238023804827840d316241d20000e7c27a09e627789dc1618582160057e15f0120046c0480354ead02b530c012129c016457a0010e3d03f0585042d76c04bd6fd04a89e20239fbb01e458b035c00039f09e827989e027789dc1620586160858015f857c048011b01200d53ab40ad4c300484a7005915e800438f40fc161410a5db012e5bf419416241d2162c0d77eec0790000e7c27a09e11618582160057e15f011b034c08e278c08727840675c740905c340d33974009393400760d401d609401c08d000008cc03b509402408e40da1a800357a8c0ae2c040a2001c1a03654100279c041277c04d277404c5db00ac4af007b4ab00b6046800315e800404740aa161c030161403f160c037160403615fc02b15f402f1a8c1c162100ca04840ad16241d22c080943dd42243d9422308dc2203f1021f047c0d6162c0d7000129d3ab4e7c38f09e802b400008cc04408d401d619400860d00093a3407139700905d340c65c70087278808e278410c233c032231c03123140282334049595006c589413f230c1ad00080010024038001414047d001947100b1118800211bc16c11b416b11ac16911a4167119c166119416511c400f7a8c0ae001c19d359410008e41ed16241d24af007b08dc2203e902273dd42242c080940000e7c36549e827989de27706a21618582160057e15f057b048011b0400005232c26223242612344012118800211c400f11a416711bc16c119416511b416b119c16611ac16916241d20001ea227a09e123388cc23188c4230857b046c10c02389e303189e103c574c01c575c0244e8c0020e9c0039864023187402245890748b02025000039f0d6527a09e627789dc1a88586160858015f857c08e0120046c1000794587038d30d01d129c00a52dc04000003ab4e7c38f058804840ad019142400a8696001988500606950820ead0228b0103d0e7d0040e5d0024e4d001d855007983500758250070e6c002c234000069d00686930205844070023304693f5074c69f047c699060c69b0610e9c00398740224e8c002186402306a30704fc4087c6a50884b020250f950898f750890f65088c237088000038f0d651a8023802700061a7c09c1a5c05c1a540821a8402d1a7401a1a4c02350100264fd400d4ed400c08d000008cc0441a641831a6c1841a942213e902273e54226,
0x100ac58300dc58500fc58700c011d016ce3d0028b01015181501cc11f0358b0202506a3013dea3016858901d058b035c0004a74d251a800780000235003023300ed3b400b1425009023901f4e3d002981501cc2370880f5506b0fc4087cb0202500003650d251a84075028046d008846b008446f02851f508b4d6407a4d440798d5504740090980d8507b06a00018693026c69f071869d059069b04386990434697058c6950588d9507b541505393f405353e501d53d4053023801ccaff04d8afd04d4afb04d0af904ccaf704c8af504c5ea301686a3013c6a50884fb408a0f950898f840894f7508900006054d2501cc0a22c0020636541ed08e0073349005b2bfc1362bf41352bec1342be41332bdc1322bd41316090007615001062100ca605000a39700ab39300ff39b021a39f00d43ab010338f00aa4c301e54ab00b64af007b4b300504b7011515e8004160403615f402f15fc02b160c037161403f161c0301a8c04f2c080941624074162c0d7000129d047405b00b13b504106a00468232000069b0610699060c235006cf5506b06a3013c23708800006054d2508e007308b165408791f40710d6500b4d35004cd740080d8400b8d540100d9400913f501d93c500f46a0046942400ed414015d404011d3e400e8232000069b0610699060cd4508042390790235006d8140029ea30168f950898f65088c6a3013cfc4087cfb408a0fa4089cf8408942370880b020250f5506b0000615582539b4e5d38f4d24016c0127a8c05a00008d1004800f7a8c05a0000471003c0117a8c05a000000700440731a8c04f0001ea301681e5161c0304c341034a700fe0470003046c0fc5bf40ee27a00357a8c0ae001c19a349405a3ab40bc04840b050940781a840da38f01c108e004f2c041601624074047c0d63f1021f2c08094834c21500006a3013c004161c0e315fc11715f41164b702034af40b827a0015161405b160c05a1604051279c12b277c12927741284c341035bf00fe0470003046c0fb15ec0594a7407a38f01c104840b0276c197278412e278c12f27941305db41df3ab40bc509407808e004f1624074162c0d72c0809427ac105047c0d6834c2153f1021f0000d251a8c05a0010587077457f05e057d076858901d058b035c0004af4584160858015e80b805708ce001400904f88cd024c8cb02bc8c903608c7056c8c505688c304211b505cc8d100480007a88d5411bc0a1024c8cc00148cb08c08c907cc46e02808c707b88cf07bc8c508b800902a48c308bc46d008846b0084469007c46300651f508088d100480070044d7504b0d550310d440308d6403c0d8504b4d95027dea301e89e800549e707f49df07e89dd07e574d06a172d069171c068d73c052575d06a411a000d2fc06012ec05f52cc014011d040c57a001130c079458700c058500fc58300dc58100d857f00ac57d00bc12102c09db065c9e104b89e304bc9e504c176d077ce5c06153d40530e6d04793e501d4e7c06193f40534e8d061d40506ace9d06214150538ead02f142501e0238013c9eb041411f035858901d058b035e0d30854b020250fc4087cfb408a0fa4089cf950898f840894f7508900004a74d251a8c07a02c0238013c6a201d012006ee0d30854b0202500001624074068529c0750e3c01f4d24079023801d012006ec0001a8858901d011b1a8402c34d01d934901774ab01a24a70029393400738f400a609401c605401b4ed400c08d000008cc07404801bb2c080943d942233d541ac08dc22000006a2162423801d01194c3407436500243ab00181a8011a6210077509003b04801bb1a641831a6c1842c080943f1021f00006a2162423808cc07400148cf02f48c903a88cd049c8cb04988c7084960403d564505088c508b80040004009051000304ed1e504711a507348c308bc469007c46300651f502800070044471003c8d100480007a88d84351446e11b046a0280005232c126233c0bd233412223240ea231c12123141f15914213581013c0008001001421447900e0118800211a40a1230c1ad00240a0119c0171194016001c01111c400f23440120001ea247d4d84351446e11b046a0280005233c0bd2334127232c12658100f559141420010001000c13b2324153231c1ae23141524694171001c01123440120001ea23610d45230846900200a10008463025446902d51a508411e405104650058467005c00047d4d84351447011b846c11a80090280002118c0e011a40974794145471005e0020092119c017119401647d013d351007f11c400f7a8c0730000d943614d6434d06a211b846c11a807f00148cf03b48c704908c506488cd01288cb02188c9019964403e9655034800200048c306b400700448d1004800502a00007a891f53650d8511b046a002009200148cf03b48c704908c506488cd01288cb02188c9019964403e9655034800200048c306b4009024800502a0467005c46500591f401fc0070044471003c8d10048000,
0x1279c088277c0c327740ef5cb00c43ab00183550040048000362100774f9003a04740fe08c80005bf40ee08e41e4349407308d401b046c0fb605000a1a8001a16240742c08094047c0d63f1021f3e102254a7402b08dc2201a8c04f3d541ac0000e3d27a4036006800027a46a0006811a08c80001a6c1841a6418308e41e4349407308d401b605000a38f001a2c080943d541ac08dc2201a8c04f00009e91a8001a06fcd7400f000900e174c01c965408791f40710e8c0020d25012d86400996fd01b94050018d54014d72c01c0d4501152ed03992cd026571d0118586018811c000d76c062411b00d8d9405f0eac006188400a942500c0e7d0040e5d0024e4d001d85500798350075825007023400002330468d650270d35046c69b0610699060c12100a423901f4e6c002d844070069f047dea30168b020250fa4089c58901d011f0358fc4087cf950898f750890f65088c23708806a3013d29d00ac00038f09e91a8001a00186970170695020869f047c699060c69b0610693020469d00693f5074c6a3013c6a50884b02025000050146a008e0006018976c02b058702652cc01bcd9405f058901d00003ab4e7c39b4e5c3930e3c35909e9046c0360018697019069502ec69f047c699060c69b0610693020469d00693f5074c6a3013c6a50884b02025000050946a008e0030016529d00ac00015ec02f0018697019069502ed42400a98850060ead05f0d95018ce7d0040e5d0024e4d001c9e801e81210155855007983500758250070e6c002c234000069d0068693020584407002330468d6502713f5074c69f047c6a101ece3d016c69b0610699060c2390790d2501e12cc014057a001058700c058500fc58300dc58100d857f00ac57d00bc6a3013c6a50884fc4087cb020250f950898f750890f65088c237088058901d058b035c0004a7402b00549e903b89e704ac9e507d89e304a89e106509df04a49dd04a16fc03f011a000c9db0364121068457a001058100d857d00bc57f00ac58300dc58500fc58700c011d016cd2501e09eb041411f0359fbb01e458901d058b035c0004a74e3d016c1ca233c032231c0312314028595021e002406a365008e46d00de621401811880023ab40ad11bc16c11b416b11ac16911a4167119c166119416527a409039f4010359402d351401434d4013615401e4fd400d4f540344f1403308d0000355017f08cc025611400b39b407b15e8004160403615f402f15fc02b160c037161403f161c03008e41e434940787a8c05a1a8c04f2c0809411c400f16240743e542263dd42243d9422308dc2203e10225162c0d7000129d38f06a101ec25d0480003276c193046c1a45bf40ee5cb00c44b3005015e8004160403615f402f15fc02b160c037161403f161c030047405b355017f08e41e43494078611400b047c0d62c080941a8c04f1624074162c0d7000129d39b09e90240018621002a3ab417c509402436540633974009393400760d401d609401c08d000008cc07b359405d5cf41bc39f409b27a007a046800304840554b3005015e8004160403615f402f15fc02b160c037161403f161c030047405b08e41e434940782c080943f1021f3dd42243d9422308dc220047c0d61a8c04f1624074162c0d7000129d39b4e3c1a8407b0354ead018d76c027c57d00bc57f00ac58100d858300dd30c079458700c011a000c11d016c58901d011f03580004a74e7c3970e4c38f0d9535909e90480063004cd3406553c500f570c085d824001ce4c018ce5d068d71d0308d450240eac0060d94009188401dd42400ed2bc01ecd65017573d06f0e7d026c2390790d2501e011a000c11d016c12101552cc014057a001058100d857d00bc57f00ac58300dc58500fc58700c09e801e8f65088cb02025058901d0fc4087c58b035c11f03586a3013c0004a74e6d38f06a108cc07b002583500e4e5c02413d4005171c0114b020250f7508900004af4d4527a46a108cc11b02400764fd002d08c800035900f008d401e5cf014961500103e5422608dc2202c080940000e7d27a46a108e011b026c015278c1fc27841fb5cf014939f0048276c0d927740ef277c0c32794068279c0885cb004e0468003047405b04840554b3005015e8004160403615f402f15fc02b160c037161403f161c03027ac1051624074162c0d7047c0d67eec079000129d39b49e801e801527840f1278c0c6279c0882794068277c0c327740ef27a404b5d700915d300715cb004e5bf40fd0468003276c0d904840553a7000e3a3000839b000b61d00586190044611002508c800008d400c4ed002c1a8007808e407d38f400a60540734b3005015e8004160403615f402f15fc02b160c037161403f161c030047405b27ac105047c0d67eec0792c080943ed02283e902273e1022508dc2203d541ac1624074162c0d7000129d3494078000c121015411b03f4e6c002d6fc012d84407009e800d469f047d2cc014057a001058100d857d00bc57f,
0x1160446c1188235002003c02b176d0104eac008c9e6005411a000c9e5057c9e3042c9e104289df06d89dd06d49db057811d06f45840010e7d0041855007858700d812100a4e3d0029815006c57f00dc57d00f046d08ac4630728d2500b13b500308c500a0d35004d3c500cc8c700c4d4500513d500d08cf00c89e900689eb041411f0359fbb01e458901d057b00bc58b035cf750890f65088cf5506b1ea30168b02025129d00acf95089800059551f535906a1160858008d400800dc00211ac1c811a41681194016119c01711bc02711c400f7a8c05a162407427a401a00011f515f446c118803c000846b0724469071c4650058467005c46f009c471003dea3016858901d09e9006800047d457f11b046200dc1b7279c248277c247277424627a401a7eec0790000587048003600549e304249db057458201209e103c4581062975c0244e9c00389e702209e501a09df030c9dd03bc587026587400f972c01392cc01bd41500b8e6c002c57d05a0d8508a584405fc4680008d5506fc46b08a8d74008140400998650020e8d00d857f008c4650058467005c46f009c239010ce4d001d8250070e7d0041855007812100a4e3d0029815006c46d08ac4630728d2500b13b500308c500a0d35004d3c500cc8c700c4d4500513d500d08cf00c89e900689eb0415fbb01e4b020250fb408a1ea3016858901d000700446a3013c471003cfa4089cf750890f65088cf5506b129d00acf95089800059551f53ab0d641a84235046c008008c13027900155db40d52784245276c2444c300511600048161c0e615f40e4279c196278c0c6277c1ff27741fe4bb0101160c18b5d30071397400960d401d39f4010048402938f400a605401b15fc023615401e27a401a27ac1057eec0793e542263d541ac2c080944a7402b3dd42240000eac3a34235046c036087965506fc00900e11f40710d940140d54012cd7400f174c020011a000c11d0114d6500b4d450050d35004cd2500b13f500353d500d13c500cd3b50030234000023300dc12100a423901f4e3d00d86a00069ea301686a3013c11f0358f950898f750890f65088cf5506b0237088129d00ac00027a401a006188400a8ead05f14250090e4d001d8250070e5d00258350074d6500b46a000693f50034e7d00418550078234000023901f4e3d00d823300dcb020250fc4087c2370880f950898f750890f65088c00036509e9014000b39b404e611017f5cb405308e407d0468003048402938f403604740452c080941a8c04f047c0d64a7402b0000d5427a404b00218640098e8d01c9405008174d00f0d7506fcd54014d72c01c0e6c05e400900e130d02692ed03992cd026565408791f40710586018976c0624d9405f0eac011412100a4d2500b13b50030d35004d3c500cce4d001d8250070d4500513d500d0e5d00258350074d6500b46a000693f50034e7d00418550078234000023901f4e3d00d823300dcb020250fa4089c6a3013dea3016858901d02370880f950898f750890f65088cf5506b129d00ac00027a411d0114024365409f509002a5db41aa62140181a8001a08d000008e407d38f403608cc0373f1021f2c0809408dc2200000eac27a411d011404b34900375bf406e0470003046c03f048402938f4036047c0d64a7402b00009e908cc0370010581060858304605870264585026057f038457d04512fc05292ec04052cc01bce6c002d8440094e8c00218640110e9c0039874016057b00bc58901d058b035cfb408a0b020250fa4089cf84089400008cc11b00fc22c595021e47d01c435140455c74046397405034d40525c340423934007609403f4af41dc4ab41d71610004161c0e3160c1e116041e015fc11715f41164b701a75cf40f0359402d4fd4076615001039f003735500404f9003a35d00205010047361002e505005736500241a8001a509003b7a8c05a2c0809415ec02f1624074162c0d73e542263f1021f3ed02283e902273e102250000d2427a423304740370050d4403093d500e571c051d83400246a00068f750890b0202500004af0e5d27a4233047405008b165408791f40710d35014970d0108e4d001d82500fd2ad075858202e0581076d2bc051d71d0308d4500513d500e58340024e5c00dcd650174585038973d01592dd0350d5401013e400e8d740081404011cd8400b9414015cd9400906a0006942400edea30168b02025057b00bcf750890fc4087cfb408a0fa4089cf84089400039f0d2427a423304740370654d35004d70c08613c500f4e4c031c6a00068f65088cb02025000060952ac27a4233047403f08b165408791f40710d35004d3c500f4d450115824001d71d0118e4c0228e3d00d8d5401013e400e8d740081404011ce8c00218640110d8400b9414015ce9c00398740160d9400906a0006942400eceac006188401dcd65017573d0159ea30168f65088cb020250fc4087cfb408a0fa4089cf84089400039f0e5c34909e908cc11d00dc16d,
0x10081404011c46908a4d8400b9414015cd35004d3c500f5824001ce4c00f011b00fce6c002d8440094e8c00218640110e9c00398740160e5d002583500e53d400506a0046869b0610699060c232000023500182390790d44008c00700448d10049ea301686a3013c2370880f750890b020250fb408a0fa4089cf840894f65088c00059551f53590d240020023032c0040005184017c00303b046200088c306b44650058467005c46f009c8c500a046d08ac00700448d10048471003dea3016800059551f535d4d45349046a11a0008010c015279c0882794068277c0c35cb007027742404b3411415f003c15fc04327840675c34042276c1f8278c0875c740460470003048404127a401a27ac1057eec079047c0d60000e9d3a34e6d3970e4c046803c00549e702209e501a172c01c09df090c9dd09092cd03849e900689eb0415fbb01e400039b49e227809da15fc120047404302e058505f858305ec58105e92bc05212ed04092cd015457b00bc0003a34e6d397012101040885cb0070279808d277c1b627741b54b34098278c087278406716100045c740465c34042160c18b160418a0470003161c03627a401a7eec07915ec02f1624074162c0d7047c0d60000e9d3a34e6d3970e4c15f857c048011a00f00052324125233418e232c1f059100fa57d020c000800100140cb461005f118800211a4037230c1ad11b422b233c032231c0312314028595003034d002311ac22a1194016119c01711bc02735d00205010047361002e1a8011a1a6c1841a64183505005708c800008d400608e41e42344012001c01111c400f7a8c05a1a8c04f08dc2203ed02283e9022700011f53590d443490008008c0052334049232c084589406b58140a60010001000c141232415347940b52344012001c0117a8c05a0000d853590d4423388c623108c211a400800dc0ed23380055910143231c1ae231415247940b511a000211b4112118c0b147141400010001000c06c233404a232c0862324066230c0c11194016119c01711bc027361002e505005736500241a8011a1a6c1841a64183509003b08c800008d400623440127a8c05a11c400f001c01108dc2203f1021f1a8c04f3ed0228000165447d4d6411a82380020030087965506fcd5401013e400e8d740081404011cd9400906a0046869b0610699060d42400ec232000023500182390791ea301686a3013c2370880fc4087cfa4089cf84089400047d4d643510d343490008008c1bf595021e35d013936500a26190026621002a35140c8355008b349405461101c05014006509403034d411b2c000351a7c11f1a8402308e404360d401d605401b4ed400c7a8c05a3e902273f1021f1a8c04f27a401a16240742c080943d541ac3dd422400011f53590235002000600f046d098c5800010585011458300dc57f018457d01f130c06e09e701049df01349dd013176c0624eac006188400a94250090d950879655008cd450050d35004cd2500b13b500313c500cd3d500d0e4d001d8250070e5d00258350074e7d0041855007858700d812100a4e3d0029815006dea3016858901d09e9006857b00bc58b035cb020250fc4087cf5506b129d00acf950898f750890f65088c00047d4d641a84235002002302349e3042c9e104289dd01309df01349e701049e90069fbb01e40005db4585048004500f941500b98750038d850248e9d062846b05a8e4d001d825007012100a4e3d0029815006cfb408a0b020251ea3016858901d09e90068f5506b129d00acf65088c00047d4d941a8458111b0235002003c020cd5405fc46b08a9845002cd740080e6d0139404009972d01a011a000d86500209e4005411d02ace8d062c46d09909e304249e106d09db05752bc02dc46f009c239010c12100a4d2500b13b50030d4500513d500d09dd01309df01349e7010576c0624e7d00418550078e3d0029815006ce5d00258350074e4d001d8250070eac006188400a94250091ea301686a3013c0070044b020250fa4089c11f03589e900689eb041458901d1fbb01e4fc4087cf65088cf750890f5506b0f95089929d00ac00047d4d941a8458308d400800dc04e5cb406839b000b2790015611017f279c04135541bf5db00ac35d00203ab002350100260468003619400804740ab3a3418b278c10927841b4277c1b327741b2276c15d4af00b71608037160403c118c1ca11b422b233c032231c031231402808e4043397400960d401d048402938f400a605401b349402c4ed400c34d40134f1403335140144f540342c0809427a401a27ac1051a8c04f3e90227047c0d67eec0797a8c05a3dd42243d942233d541ac4a7402b000165547d4d641a84235002002300b941400f8d8508a587500384680008e9d062846b05a84650058467005c46f009ce4d001d825007012100a4e3d0029815006cd35004d3c500ccfb408a00070044b020250471003dea3016858901d09e90068f65088cf5506b129d00ac00047d46a1,
0x1035c11f0359ea301689e90068471003cf750890b020250f65088cd640018f95089823708806a3013cf84089400034d48cd1a840050030015279c12b278c12a277c129277412827940c52784067276c1f75bf00fe5cf40565c3404227a401a27ac1054a7402b0000e7c3930e3d047401506589e6005574c01c89e304249df06cc9dd06c92ed04609e503149e1019c9db064c58206f573d015970d01096fd01b8581062811c000c58700d812100a4e9c00398740224e8c0021864023011b00fce7d004185501d8232000023500349e900689eb0415fbb01e458901d011f035929d00acf9508982370880b020250d6400186a3013c0004fd4e4c38f057e15f023800300492330137232c20f232401c58d00f9589406b0010001000c0f8475401b35d000c11bc018231422e002405e4714204230c22f11b402211ac02111a401f118c01947d400623440127a8c05a001c01111c400f0000d6400181901a8011b08e41ed365006d361414334d00a45950066591412557d0065479411c0010001002405e471420447d4006000c0f835d000c11bc018475401b1a8c04f11c400f001c0110000d64232401c000846705d846505d44630064469007c46b008446d00891f5001846f0060471003c0004754d64006c005233c15c2334093232c0af23240d8231c15b230c22f231422e11b402211a401f118c01911ac021002405e471420447d400623440127a8c05a11c400f0000d6411bc01800148cf03ac8c7063c8cd03008c906448cb0211614029d63503456050298004000400303dd1b5037c46400084670060d540030d4504f48c308bc8c508b846d0088469007c463006446b008400901791c508111f500188d100480070044471003c6a3013dea3016800035d0d6411b800c00148cf03ac8cd03008c906448cb0211614029d63503456050298004000400303dc8c705451b504448c308bc8c508b846d0088469007c463006446b008400901791c50810d4504f51f50018d5400308d100480070045ea301686a3013c471003c00035d0d6411b8467006000c0000d743590d5411b800c000023300e823500313e501013b400b023901f46a000d4e3d0028b01015181501ccd240060b02025058901d09e90069ea30168f5506b0f840894237088000035d0d64355046e003000e3a7408a61d003e3ab0018505402e621002a361407f509402436541c43a3000839f40103974009393400734d401338f400a6190026615401e60d401d609401c4f14033605401b08d000008cc03a50140204f940401a800352c0408b611017f08e41e411ac02111b4022351413d47d40062c080943ed02283f1021f1a8c04f7a8c05a3e902273e542263dd42243d942233d541ac08dc2203e1022527a401a16240740000d743590d54349046e006008a3a7000e3a300083ab001839f40103974009393400738f400a61d003e6190026621002a615401e60d401d609401c605401b08d000008cc03b505402e501402050940241a800352c0408b611017f08e41e4361414535d419e355406a349419b47900e047501d046d00de461005f118800211b402311ac0b311a4097471005e3654038002000611bc027119c01711940162c080943ed02283e902273f1021f3e542263dd42243d942233d541ac08dc2207a8c05a27a401a16240741a8c04f11c400f00011f535900060824d750678d5404f8d4403d91d407451b502591a507386a3013c00011b4009008c13723340e9232c120232418d58d00d05790069000800100140a54690095118800211a403735140144f5403960d0009397003c3934007609403d4f1001334d007e230c1ad11ac04311b422b233c032231c031231402859500303a7000e361002e3a3000835d002039b000b046c03f61d0058505005761900445010047611002508c8000365007508e407d1a8003538f400a2c040546054073349002308d40061194016119c01711bc0272344012001c01111c400f3dd42242c080943d942237a8c05a3ed02283e902273e1022508dc22027a401a162407400011f53590008001820b57940e900100012330005000c20a232c1af2324156230c154461416f001c01123440127a8c05a0000d2523388c6231046b002004304dd63403e48c505551d502d0004000446a00c000301b08cd01288cb02188c901988c30304d9401d4d7400806a000d4b010151404011c2320000235001823901f4e3d002981501ccd24008c8d10049ea301680070044b0202502370880fa4089c9e9006858901d000059511f5359000800c013758d00f9231415547540b4001000111a8030000c06c233404a232c0862324066230c0c15954023365002435d00201a8011a509003b501004708c80001a6c1841a6418308e41e408d400623440127a8c05a001c0111a8c04f3f1021f3e9022708dc22000011f53590d24002002301ad624012400400048cc001400303e08cb06bc8c905588c305511d502d046a010c8cf00c88c700c48c500a0d74,
0x10014003001c0113590006000046b0010001000c0ce002406a47140b346d017211a800011b400811a400711bc004355001808e41ed0014003001c01135900061a8c04f0000d950000001000c0f7002402346d40960014003001c0110000d5511b40080004003033800901a91c5025d1b4073c005000c0070044d6400180003554469001c00a605407338f002934900cc048003600200011618004000c0f71614269160c268160426715fc26615f426546d417346141702c080944a7402b0014003001c01115ec02f1624074162c0d77a8c05a27a401a0000d5511bc0040335615021400200048cc004000900548c50000d54006023907b4005000c00700446a3013c000365446e11b046a11a000000f0e5d0024e4d001ce6c002d83500e582500f411b00fd8440094232000023500353d400513c4004d3f400b4d4403d8d3404e86a003711a50375195043c464000800808b84670540e9c00398740224e8c0021864023023907b44630030b020250f750890f65088cf8408942370880f950898d640019ea30168471003c6a3013c00036548c511b846c11a84680000110232c09e232409d58900cf00080010024015230c010118c00c234401235900060014003001c0110000d9523308c411b846c11a8468004003c3974009393400739b000b60d4039609403d046c03f611002508c800008d400d4f500144f100134fd002d1a8011b34d013a46541cb35100f6119800246941cd11941c247d40383a7000e61d00893a30008619008c08e41ed118c00c2c080943dd42243d942233e1022508dc2203e5422635900061a8c04f11c400f0000d95231046e11b046a11a00090054002119c14f119410711c400f7a8c05a00008c311b846c11a8468118801004408cd02148cb02788c902748c500a16140335624033d65401b000200048c3041800901a91b40378d54006023907b48d10048d640018005000c0070045ea301686a3013c000365446300300032314015232c0100000005000c0d135d400358d00c0233000c00008ca2310005000c1ed08e001536500a8118800247d02041194060471008f11bc15a119c15011b41b011ac15511a415258941231a8c04f11c400f35900067a8c05a00008c500140150054462000823907b446b02cc469025c46702c84650180d9401b51c4023c46f02bc46d056565402196250278471003c6a3013cd640019ea30168000232c005004001835540a758540eb2338005231c23e46d409611b0002118c01508e41ed36500a847d020411bc17411ac0b311a4097119c0b21194060471008f5894110232400c230c01023440127a8c05a11c400f1a8c04f359000600008cc23288c4001400c000023300e823500353e501013f400b46a000d4b01022d84405fc6a3013c58901d09e90069ea30168d640018f950898f84089423708800003550238006003c3974009393400739b000b60d4039609403d046c03f611002508c800008d40344f100134f500141a8011b35100a534d00a3469009546500db3a7000e61d00893a30008619008c2c080943dd42243d942233e1022508dc2201a8c04f3590006000046308e0005005403800201ad365006d47d022f11b415711ac15459500c17a8c05a00008c3001401000f0e4d001ce6c002ce5d002582500f411b00fd844009583500e423200013d400502350034d4402953c4004d3f400b4e8c0020e9c00391a402546a0046d86402318740224462000823907b4469025c46702c84650180d9401b51c4023cd34029046f036046d056046b0559654019962502755f40194b020250f65088cf840894f7508902370880f950898d6400186a3013c471003dea301680002324005003001e08d000061500f408cc11a2c000351a840031a6c1841a6418308e41ed365006d595004a3e5422608dc22035900061a8c04f7a8c05a27a401a16240740000d752334005000c0e24b740d416100040470003161c036160c18b0484041397400960d40394f50014351022a160416a15fc1c915f41c811a8002118c0db46540a311a422934d400c002406a11b4096119c11111940df46d00a739f401039b000b35500406154076046c03f61100254f9003a08c800008d400d4fd002d585408511bc093361014259101273a30008619008c08e41ed365006d595004a15ec02f1624074162c0d7047c0d62c080943dd4224001c0117a8c05a27a401a11c400f3e542263e1022508dc22035900061a8c04f0000d7523346a1001400305e85800010587076058505f858305ed2ac06892ed04092cd0154120000c11d0054e3c003057f071c57d05a0468000846302551a50294d4500513d500e58340024e5c00f0e4d001d82500f446b07313c4004d19408355f5063846f024ce9c00398740224e8c0021864023011b00fce6c002d8440094e7d004185501d8465037c467044446d02591b4029d6150214d5401013e400e8232000023907b4d9401b5654012823500353f400b457b00bc58901d058b,
0x1033cd64001800200056250000000000011023440122324005230c002232c0072314004233400000016250000001001c01100140030024008000000200041b111b00007a8c05a002400800008cd000002311b0000000000900201597a8c05a11b000000008cb001c1587a8c05a11b000000008c900141b07a8c05a11b000000008c500101577a8c05a11b000000008c3000800211bc02747d00a900200043654000000046c000000a38f007d605407308e001834900cc3554007461416e11a00022c08094000046e11b0009000804a233000559540d2230c1ad233c0bf232c09e232409d231c0be231412347d020458900cf47100ce00080012344012365400011ac0047a8c05a11c400f35900060014003001c011000046c0020004000846302c4467005c46500591c508451f402a446b0010471003cd640018d95000000011b846c11a0009000800a38f007d605407308e001834900cc355406a0020001000c0ce47140b346d0172461416f2c08094]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 14 c_P (by decide +kernel)

def R0 : ℕ → Bool := fun _ => true
def R1 : ℕ → Bool := fun r => R0 r && r.testBit 0
def R2 : ℕ → Bool := fun r => R1 r && !r.testBit 1
def R3 : ℕ → Bool := fun r => R2 r && !r.testBit 2
def R4 : ℕ → Bool := fun r => R3 r && !r.testBit 6

set_option maxRecDepth 100000 in
theorem rows_ok : ∀ r ∈ rows, R4 r = true := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463373199992456478720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
    8 ≤ t := by
  rintro t ⟨C0, hC0, hs0, hev0⟩
  have e0 : ∀ r, R0 r = true → C0.eval (xr 7 r) = rowFun 7 fn r :=
    fun r _ => hev0 (fun i => r.testBit i)
  have hs : C0.gates.length ≤ t := hs0
  obtain ⟨C1, hC1, hs1, e1⟩ := elim_step 7 0 (by decide) (rowFun 7 fn) R0 19 18 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) C0 hC0 e0
  obtain ⟨C2, hC2, hs2, e2⟩ := elim_step0 7 1 (by decide) (rowFun 7 fn) R1 19 17 3 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) C1 hC1 e1
  obtain ⟨C3, hC3, hs3, e3⟩ := elim_step0 7 2 (by decide) (rowFun 7 fn) R2 37 33 5 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) C2 hC2 e2
  obtain ⟨C4, hC4, hs4, e4⟩ := elim_step0 7 6 (by decide) (rowFun 7 fn) R3 65 1 25 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) C3 hC3 e3
  by_contra hlt
  exact unsat (sat_of_rows 7 3 (rowFun 7 fn) rows (by decide) C4 hC4 (by omega)
    (fun r hr => e4 r (rows_ok r hr)))

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [0, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [1, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [2, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [8, 9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [3, 10], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [4, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [11, 12], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [6, 13]] 14

set_option maxRecDepth 100000 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 8 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩

end PEqualNP.Outside.V_meta_100377__k8

theorem PEqualNP.Outside.V_meta_100377__k8 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463373199992456478720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463373199992456478720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100377__k8.upper, PEqualNP.Outside.V_meta_100377__k8.lower⟩
