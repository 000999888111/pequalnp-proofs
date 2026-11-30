import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_94029__k8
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

def fn (x : Fin 7 → Bool) : Bool := (9924902358623851528661599985318983543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [84,85,86,87,92,93,94,95,116,117,118,119,124,125,126,127]

def F : List (List ℕ) := enc2 7 4 (rowFun 7 fn) rows

def c_Kw_0 : List Nat := [
0x1556e1d55386552e15c22a8000120150002fca9c82aa6208a94678b4000001c1b82548e0551b80544a840000000000000000000000000000000000000000000000000000000002a02fa520e117c3827010da1a000000000000000000000000000000000000dfc000006fc00000000000000000000000000000000000000000432001be8006f8001bda9f000001bd000000000000006f2000000000000000000000000000000000860df97b37c5e94f217000859bc00042addd4ea1437a001bb29c00016c46121378480dd9796eadd00011f374a6c0029a6e6dc94c8000006e48f1b836e5e0bba1336c848000b30d840c4e90216440458900000dc5b836f6dcdb5b636b00000000000000000000000000000000000000000000000845b52986d2da14b8000000000000000000000000000d9d4b366000d9400000000d9000363000d8800000000d85b0000000000000000000000000000000000000000d7c0035e6ba00000000000d714a8000000014a000000d6c000006b40000000000051cdaa93420d654900000083c00291000a41ac000000838001b40006cc00000364474a30ff51e515ab800000001ab08b6aa6c54728d000a300028b00000000000000d500000000000000000000000000000000000000000000000000000000000000000000000003a228d805a0005d8001750005100000000000000353000000000001fc00000000000000000ce000000ba3526a200000000000000000000003f40000041ad41a780000000000000000000001af000a2844b4e2e6000000000000000000000000000000000d340000000000000000000000002890000010634c0000000000000000000000000000108885101ad43a0b000829a5a090000000004c000a184e34a2380000000000000000000000d24100261c62c0a18fc012389428cd690d1c0003a0006b87d9ad1f400000000000001420000000c8001ac072a0c7c80000000000000000a08002815002bc1689b15c0202c8074fe0193f27d0000000027c68c9eda2a7a6889e400000000000000000000000000000000000000000000000000000000000000000000000000000d58f80b09e1042774ec9d5a1836000001a10000000013a000000000000000009cc000cc000d0400340000cfc000000009c8000f7000cf80033d000cf000000000000000f62e4000b88000000019d800000000000000000000000000000000000000000000f500000000000000000000000000010394204a46d9d11a40c4641c0000008140007b2e0ce59c337282cd99ab34000000b788706232c0f88603c1e8d516e0009c4000402da8100020300080856b330009c00003f2306a4a01a827e69cb604b000699990290d40642501808e05cb59a50000000026f6628059820065ecb800000000000000000000019680000000000000000000000004dc000000002d4cb0d213e3fecac6505700000000000000000000000000000013d000ca936b29650c9cd18000005a4000004d800000000000c9800117000c948b26b0009a8003240000000000000000000000000000001680000000000000000191800000c884d2692ce7f9342671c27f4000e0000c859031f1be7f18f1fb000264561a20ac7e81a9f92cc7e0000f463a7dd8e1f66367d4648000004f0001a122a6808a19f2762ad8d0852741e46f0781901a4898c70009980026500099000319000000000000000000000000000000000000000000000000018c31762cc558a098000000000000000000000000000189b120007d0cf00000000000000000c440019d00000131800000000000000000000000000000000000000000000004c4000000000009840026062097c4b80000000000000338c3d870000000004b25e108974f9965000c340030c000c2c4ab0a000c24001f200066c000460003746306818a1406e0aa3341240b0140260300e0050060380080d,
0x17ca0000000000000000000000001f200000000000000000b89f1be27c2f81efbde000000003dd00000000000000000003dc00000000000000001edbda000000003d97b0f5deb3d5000b84000001523c52400000000000000000001ea00000000000000000001e9800000000000005c00000003e150644000000000000000032043c00000000b7c0000048e000000001e09196f000000b74000000004d16e245000001220000000004993300000000000000f4800000000b6c000007a200000000264b68002430000003309217c000001dd000000988000000005e90e0001d9e80000500f453800000434000005b20000000014c58cb10000003bc000000001945e03c0000003a8000000003203079e00000000484b60c7a41000000000000000000000000000000000000001e7000000000000001220012018e1dc4c03a043000f3400000000b5c000000003b4000000007716b1db25e000860000000011fad547c8f4000d3000000ed2d44780005dad30000000000000000000000000584000000000016900047600000055000634c610b1d8208270810000011d12e2c057c5d2393b2091e61d81000ec3f8540e61c9e58004708dc968902bcb442100000062cc50eb0fc2e4c482c46c0005c0a51d42901102f1d2000000005a03a0c400000000000000000001e5000000000002cf00000000000000000000001a4575e49d746a61cae0a300000000000000000000000004b000000000001673c878ef18ad800000000003c50000000006300000000000788f0cc33c200000000000000000000000005680000000000000000000001668620008d11995946475895861000000002314608bcc2a2e0c00d1e0acc2b0610478d116e1c5e000077e754953be45a000298000008b0949574564a0ab02316c000aa9833a839c2f87d000001658002a80011500000000000000000000000000000000000000000000000000000000003a6749653bd3a2b24001530000000000000000000000000ef000000000b21dda29000001dd000000000003b9450000003b8000000003b7000ed800000000000000000000000000000000000000000ed4002c7000001631523a0b15da3b3000b10e7ac3000000003b2584ec4003b044e49ce73af39a730c118139672800000000b04932c0000eb8a8bad000001130a257e000001252a02395f0a129e724e40a000071d5eabc758aec003ab754ea5d43a774ce9400000000000000000000000000000000000000000e90003a300000000000000000000000000000002b0000000000000000000000000000000000008940000000000000000448000000000000000000016a000000000000000000000000000000000000850000000000000000000000000000000003a20bc0015d00000000000000000000000000000000000000000000000000000000000000000000021200000000000000000000000000000000009c00000000e840000000000000000000000003a00a40015c80000000000000000000000000000448414e73ee79ce92400048c0014d570adc0039c11a001118000000000000000000000000000e6c170004440000000073400000000000000000510660004f80056cad4382b438cacd592b100039883800000e65cc39772ce54a6221000000000000000000000000000000000000e500000000000000000000000000000006003794b000881c9ab0724e44002af0000000000000000000000000000000000004189100000000000000000000000000005290f8000000000000000000000000000e4037000000001c7800000000000000000000000000000000000000000000000000010f00000000000000000000000000003402e9c500000000000000001570000002783e000000001c700071a001c638b0001040d17f7147110e9c3438ab4729490001b47200071200000000000001563880001342e000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000468000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004678cd1958380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c918e3130600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c31822fb0500000000000000000000000000000000000117800000000000000008ba000000000000022e000000000000000000000000000000000000000000000008b71698200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004596060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c08000000000000000000000000000000000000000000022c0000000000000000115c0000000000000456000000000008aa000000008a8000004530000008904f4b6250798670000009c9112703c86d9ed1887b0cc0008a436a28c504b4964cb9eb1b313d809963d4654f499432644000000000000000000000022700b3d000000000000000000000000000000018696226c4c60112e2544989111c002570000000000000000000000000bfc00000000000004465fd116224438851040044087f0fa1ec3c8770ea1cc3886e0021b4358690ce194310010c00000000000000000000000000000010bd7ec2e85b0b215c2a8530a06c0c21ae304600bf1ac354f3c274ad09a12c248460017e4228430820fafb83d0760e41b00106a0cc1882f05a0aafa82904c00000000000000000000000041282304207c0e81b03205a5581479a049e55f2be20440780d0157baf65eb0117a2f35e4bc5782ef5dcbb5762eb4a894d2900000000000000000000001645d4791749e35d100d73a515cc942014013c493cf0a4e80078172ae47fe77d26bfe498ff5fe24b26e9280aa4906e6497193603620c093fb1a8029fd3f97f0000003f77ecfd5fa000000fcc228040eefc9f8935020008079de000111f83ef0000000000000000000000000001f700000000000000000000000007da0000000000000000000000001f600000000000000000000003eb0000000000000000000000000001f500000000000000000fa400000000000000007d000000000000000003e70000000000000000000000000001f300000000000000,
0x13e2c20f825c3de7b8cc80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_P_0 : List Nat := [
0x108ec136a3140d3000136a4d94d451f207c61ee87b808e03a5002c7bd01e47bf01198ed01f98e600b87c10be8236003423d0e947c509547c30bede6e0708d410e907cb09228c5034c23b04d80004da9365350c7c81f187ba1ee02380bec0171f0000b639c02b1efc2581ef419634fc3981f0c2fb1f142551f2c248a3140d30001365350cd401f207c61ee87b808f43a500747be002d8ec008c7bd065823c003423700847c510947c310847c11075e69040cd3f0e607cb092023b04da8c5034c0004da936535047c81f187ba1ee02380e9002b08f041663980161ef000b1f144241f0c4201f0441c1efc419a3140d31f2c248000136534fc7c81f187ba1ee0398003423700b823d03618e7069023b04d80004d94d3a1ee42380e5c00d08dc02e08f41ea639c16a08ec136000136534f07bb08e039602b07ba002d8eb01c47b9036023c003423700847c5108c7c3107c7c1106c7bf10607bd1055e6903387cb092023b04da8c5034c0004da536534f4d3a1f207c608e039501058e8012823c00347b8002c23700847c510887c310787c110687bf105c7bd10507bb104de6902cc23b04d87cb09228c5034c0004d9d36534ec7c81f182380e50048351c3983514397350c396350439534fc39434f414b34ec220352c19135241359a40009353424900027ab7af824a0fd68c5034c00035342490fd28c5034c0001f2c2480fce8c5034c00008ec13600ec3561115a00001c8de00488dd0e908db0fa08d70f91f88048ce600664e5f0f9ce5d0f988d90f94e5b0ea8e590ea48d50ea08d30e9ce570e98e550e94e6309208e100d8e6509248e300526900024e6709288e504da7aa034d47e0f5a9df0f008e70f50e690f54000a3140d3000835100bc35703c5a01016035302a1fd80e90e5f0f9c3550f3d47e0f594d50f2c000a3148dd0e900020d440a60d5c0da68180e10d4c0a87f603a47e201233980199399c24a39543a5395c3a639743e6396c3aa39643a9398c2489a4000939942499ea80d3397c3e70d543cf52142e139a43d553543cb00028c5236c3e800488dd00208db03688d7030da0601d43560008351018c8df0bf5f8301bc8e504d88e300508e100da69000267aa034c35302a1fd80e908d30e9c8d50ea0e590ea48d90f94e5d0f988e70f514850b843550f3d47e0f5a9df0f014d50f2c000a314e5f0f9c03b0d5843a68000062368012235c3e4237c444237443f7e201222394136238c01423840369a400099ea80d3234c3a723543a823643e551f83d6a77c3c0239c3d400028c539743e6000835100bc35707b1a0109f835302a1fd80e90e5b0ea83550f3d47e0f594d50f2c000a3148d90f940020d440a60d5c0c368180cc0d4c0a87f603a439643a90d543cf52142e153543cb00028c57e248d70f900122364284235c0c368180750d580020d44063237c443237443e236c4397e0c1c52394136238c01423840369a400099ea80d30d4c0a87f603a4234c3a723543a839643a9239c3d452142e10d543cf51f83d6a77c3c053543cb00028c5396c3aa00ec35610c9a0000148d600488df11088dd10f48db10e08d910d48e504d88e300508e100da69000267aa034c8d30e9c8d50ea147e0f5a9df0f008e70f50000a314e590ea40020d4402f0d5c1eb680427d0d4c0a87f603a4395c3a60d543cf51f83d653543cb00028c523543a8000835100bc357065da0109f035302a1fd80e90e550e943550f3d47e0f594d50f2c000a3148d30e9c0122354283234c197681410c0d580020d44063237c441237443c236c4372364434235c4317e0c2b12394136238c01423840369a400099ea80d30d4c0a87f603a439543a5239c3d452083d80d543cf51f83d6a77c3c053543cb00028c5395c3a60585a020a0435600088d20048351018c8df11008dd10ec8db10d88d910cc8d710c08d510bdf830ac08e504d88e300508e100da69000267aa034c35302a1fd80e914800f5c3550f3c8e70f5147e0f5a9df0f014d50f2c000a314e550e9419939843aa397c3a939743a8396c3a739643a6395c3a539543a4399c24a3994249398c2489a400099ea80d339a43d500028c57f603a40fba1220f2c00053543cb0fb61220f2c000534c3e30fb21220f2c00053443e20fae1220f2c000533c3e10faa1220f2c00053143e00fa61220f2c00053083df0fa21220f2c00053003de0f9e1220f2c00052f83dd0f9a1220f2c00052543dc0f961220f2c00052483db0f921220f2c00052443da0f8e1220f2c00052383d90b861220f2c00052142e10f721220f2c00052083d80f6e1220f2c00052003d70f661220f2c00051f83d60fe69df0f0000039a43d50fe29df0f00000239c3d40fde9df0f000000d543cf0fbe9df0f0000084883cb0f8211c0f51136073611f0f84006010d2500f021210f8a690002412004d136a0f2e1230b867aa034c23a0fc94840f3e8c40fe83540fda10f0f561110f5a1150f5e1190f621130f761170f7a11b0f7e1250f68000a77c3c0,
0x163b002363ac07163a4041639c02b4ea00b44e981094e9005d4de01084ddc0264dd00514dac0104da008c4d9802d4d900327f180ef7f101337f080927e581317e540bd7e480bc7e240a67e180a57e100647e080630d400020d4c03c0d5c03b684820868180cc68000051f240931f2c248399819953083df53003de52f83dd52483db52443da52383d952142e152083d852003d751f83d60d543cf00008d708f4123089c00c00143b6000c18071d035f70ec1b4000117044dcb1100200060ac4004162c261161419c16241f3161c19d5b1c2c65bd42275bdc228000800c00140a016441e3163c25016341e171e036571d8362712035d70d00fe001c08d164c001000269045d117245111302c3c0080ac000c00143b1000c180711035970ec20f000114044dcb0d00200060a0c004161419c161c19d5bd42275bdc228000800c00140a016441e2163c24f16341e0162c2e416241de71e036471d836170d0144001c08d164c001000269045d117244c0b0b002028100300030b0c0050b01c470a4dc380d5c000450d1342c24008001827d0010591100858f100058d0ffc58b0ff85890ff45870ff05850fec59300040009a40b07002027c004cb130dc0b110dbcb0f0db8b0d0db4b0b0db0b090dacb070da80007228b1407b010c0d581eb681028352083d800008d507ac1610d581c5680828152003d700008d307140020d4c03c0d4402f6818347680427d0d543cf52142e151f83d600008d50d581eb000835300f035100bda060d19a0109f03550f3d4850b8547e0f58000234c3560714012238409a237c13723740f1236c0da23641ec235c0c323541eb234c1972394111238c04e680403b0d580020d4c03d0d440647f4802a7e1402d4ed00904d9c04164dc03563a004a1ee000b1f1c02839542b6395c2b7396414c397412239841231ef40161f040171f14018639c02b396c1c5397c06f7e080501f24093239c3d451f83d60d543cf533c3e152003d739981991f2c2480001f884d951311f087be1ee823d048c19700488e106b08df04dc8dd03c48db03688d907b08d7030c8d507ac8d3065c8e504448e30139a0504311340c7035600097d00efc35300f4351019124f01b1fd200a9f8500b5e6d0e1d3b402413670104d4a0660d3a036193700d58e801287b8002c7bb02b18eb01c536809647c700a113004e4e550ad8e570adce590530e5d0488e61048df89041c7bf00747c300798ec008c7bd00587c1005c7c500618e700ace5b0714e5f01bdf8201407c9024e7ab0fc06af0c648e70f514820f603550f3d4cf0f854800f5ce6606647cb09200005f3536a4d946ad08f412309640371ee800b63e00541ee43324ddc25963a83ca1efc01d1f0c01e63b00231ef40161f040171f140181f240931f1c028639c02b1f2c2483998199000136a4da136544c423d048c2590664e65095ce631130e61112ce5f0bfce5d1128e5b1124e591120e57111ce5511188e41134e690f569df0f028c5034c000399819900488e102688df04dc8dd03c48db03688d907b08d7030c8d507ac8d3065c8e504448e30139a0100ec356000835301943510294e61048ce5d0488e590530e5f01bce5b0714e570ac4e550ac1f940099f870231f89041df8201408e70f5147e0f583550f3d4910f694820f600004ddd36a4da136544c4e6708f4123096400b1f0c01e1efc01d63b00231f144501f042591ef41961ee40d808f000d08e43a834ec2a734fc384350c385351c38608dc0b81f2c24808ec1360001e6a4da93671f207c61ee819606282380e598e905ac00079a93674d94d3c1eec3a9002c7c503287c102147bd01e47b905b47c304fc7bf04f98ed00e98e806287cb092000079a936a4d9c7c81f187ba08e43a800881220bb17cc01a00009ea924b30946a30e9c000047407c048c10f5f340c6000124b308069f048011e0e98000047407c048c1925f34112000124b30886a1048011e0e540c91a8001b60700d11a7c10f0488000047405e1aac2f81aa42f61a9c2f21a942ee1a8c2eb753c0b004840761abc00300027aa4a6924b308cc201ab011e0e040525f380aa04880001a7801b047405e1aac2f71aa42f51a9c2f11a942ed1a8c2ea1a84252753c0ff04840761abc00300027aa493524b30846ac04783800054c2d0e04c2b0a8cc290e00c270a88c250dfcc230a84c210a800007690c3030b837f002c7c102147bd01e47c301247bf01198ed01f98e600b87c50798236003423d0961e6e070cd460120d450e94d430becd410e90d3f0e607b90e5c7bb0e58d3d0e54d3b0e502390905ebe0928d4904d47c70068d4b06447c90b8a69000247cb09228c5034c23b04d8d4d09240009ead3ba4da93694d9d36509280181f1000b639c02b1f0c44f1f042591efc2581ef419634fc3981f2c24800013653510d4235007c81f187ba1ee023d096001e1f0800b63b00231f042591efc2581ef419608f000d08dc0211f1442679a410434fc39835043a4350c2fb1f2c248,
0x1308c40b308440a30c404400027aa1ab41220a4c0132c442e62c342e52c244012c5400f2c1c27c00026902c48b0e2c2858f002028406d0b10004dc3a0eb8b0d077cb090b8d6b9020cb15003cb0709f00009a411372c48b0e2c2858b002000509f80132c3c1e32c2c1e21640004163427e16242351614097161c096163c095162c0832c242932c441b42c3420f5c081525b101ce5ae01ca71182c370e8180164c0012c5400f2c1c27c0002690460514344dd1302c48008000c235004cb0f0784b0b0780b15003cb0709f00009a40b122c40b0c2c2058d002027e03f8b0e004dc350720b0b07796b2013cb15003cb0709f00009a411302c48b102c30b081624008000c2350010591099458d0990589098c58f031458b0310587036c58502a570908a56b2027c0020030005054d18709ed13001a5c8a07b193d0f398e608d4b15003c593000400700393ba0af1365014000903ca6910069fd80aedf8302787c60a112a00d5124b02b8e6404e08e200488e10af8b1309f88dd00208df001c8db00188d700148e50445a560b81a0601d5a0100ece6606648d908a08d307148d507ac8e70f514d50f2d4850b8547e0f580000d5c23d04440132c442b12c342832c2427d2c1c27c2c5400f2c3c2b02c2c281001c08d002425a9a4403645d435145cc34f45c434d451434b4508286450434944d814244d41ac44c409a680403b681410c681807568441dc684824268542da6904244690c2dd69142de53083df53003de52f83dd52483db52443da52383d952142e152083d851f83d60000b1223843570af825a00202b744d814244d41ac44cc28244c409a2380012238c2841f1c27e680c161681410c2394111235c005236c006237c007680403b237400868180752364228234c1c523541eb239c3d452142e151f83d652083d852003d70000b130d5c23d09f800c000c2b6164416370d820d70e020e001c00e9a441dd2c541b100140a070d011c000113744d113244c0b1300202b7001058d019c589013c5870250585011458f025458b020d6b807296b70afd6b50af96b3072059300066910774b1506c400070e5c3770d513744d113244c0590000c2b6002c7c503287c102147bd01e47c90cc47c301247bf01187bb05a87b906918ed07618e608d536a041d3650141f880535f830279250038924b02b8e6404e1a0100eda0601d47cb0920e6606654850b8547e0f58000238c7c60d5c23d0a10004163425d162425c163c0c5162c0c4161c0db16140a95ae41815ac809f000800c00141cc44dc08663b41d84da81077e2014d49400e239901382388012238409a164416344c026100240f22394111235c005236c006237c007680403b2374008681807570e8146001c00e164c0019a441dd2c541b170d011c39981992364228234c1c523541eb239c3d452142e151f83d60000b131f1c35708f427e027924b02b8e6404e08e200488df001c8db00188d700148e104408dd03c48e50445a0100ec356000835109f858707c85850590353009d6b90605f880041137021936a008d8ed0984e630ad4e5f01bc58d019c589013df8201416b3072136408d400200318e701a4005028000700385930005c340471c3a0518591058c00903c88d908a08d307148d507ac8e70f5147e0f583550f3d4850b84e6606640009a411302c4c7c708f4261001058f098858b066d6f30ed56c30ec117103d514101e992703498f702013a401753740145fc20249f9202f1c440d69c740d80e6606654be0f7548e0f640002c4c7c71648590163058816185840d4423d000c27e0010585025c587025970205496c40739180015d142009193602418f801513b500a93770099fd300f5f950194352000835109f8357098458f025458b020d6b80729f89041d13600c136b0760e6606654cf0f854910f683550f3c0007e0d8ed3988b131f1c592164058c162023d000c2610010587025058501156b70afd6b50af913500fd13300f98eb01c58e90105368023136600b5f860295f840191c360835c38083858b020c58f0254e6606654820f614800f5c0005ae4b131f1c592164058c162035108f400309f809e3990138492c0ae23880122384110237c13723740f1236c0da235c0c32394111680403b397c06f396414c397412239841232364228234c1c523541eb239c3d451f83d60001f887e0ce620d5c23d09840020d4c0910d5c0750d4402f684834a681c284680427e0d543cf52443da52142e151f83d600008d908a0004162c261161419c163c312163431116241f3161c19d5b1c2c65bd42275bdc228000800c00140a0164416371e036671d8363712035e70d011c2c480132c442b12c3c2b02c342832c2c2812c2427d2c1c27c2c5400f164c001001c08d00240f29a4401a45d40cb45cc0f645c40f545140f44508024450407a44d803044d403f44c41971f1800b1f0c01e1efc01d1eec0ac1ee404a1f140181f040171ef401664ac0ec64a410b649c0d263ec16063e005463dc080,
0x10b8400044cc8e31ab435308f41230b0c0bd68480877e5002649700614dd80545f7c09963e4024450c27d2c200132c3c2b02c2c2812c442b12c342831f1800b45d413c45cc1681f0c17045c411645141671efc14045040df1eec0ac44d40f31ee404a1f140181f040171ef4016604412b603c15a649c0d260340625f8415963dc0805f7406063ac0715f4407063a4041639c02b4a381734a3020c4e9005d4a28088497820b4dd0051496809b4da008c49380fa4d9802d4d90032691024569082db7f08092690013268502d97e480bc684010d7e180a568101627e100647e080631f24093001c08d2c5400f2c1c27c9a44011002406652443da39981991f2c24853083df53003de52f83dd52483db52383d952083d852003d751f83d6000113744c0b12238c6ad0d4423d048c29b000835302443510589a12021da0503e925c018524f01c17df03817d003203550f3d4910f694820f60000238c6a10d5812308b40020d4c0a70d440bb6940089680c0384a680d1493405260740565f380aa0d543cf533c3e152003d700008e31a7c356048c19d006c69f01586a500d06ad04f06ab0ca46a909b06a70ca06a30c986a1068981c03457d200cd81104ac12207e925a026da1004c1f93014528e05cd3750201a4409198f601e9fc702d11400a0d3a903b0b0c004d92a032cb110a511740ee9c460b10b09092d6f606756c502585860010585067058f0a1058b09f8b0f03f8b0b0510591037058d019c589013dc3502816b30538004003000308d4b0709f0b15003c59300040070039180015d142009113600c113100a000903ca69100687c6002c6af000c7b900d47c90d052a1022929b02252910d4924b02b925100967ab00507bb00dc7c300787bf00747c500607c1005c7bd0059936024192c0f308e200498f801518ec008d8e700ad3b500a93ab08908dd03f5377009936b004136400c9a5703c1fd300f5a51029dfc9063da470439f950195f89009da0700f1f8201d0352000835100bc8df001c8db00188d700148e50308357044548e0f64e6606654c20f7c7cb09208d908a08d307148d507ac8e70f514d50f2d4cf0f854c50f814910f694850b8547e0f583550f3e9df0f000006800b12238023d067005a30b8015755408e30b425430a41e530941e45f481a11aa801b309c37d1a9432730ac29c308c375308429b1aa431f1a8431d1a7c1fa1a9c3111a8c2c676483c660403c575781845f7022d04700001ab429304840761abc003047c2c330c404400027aa4a8128f496d25044dc12207e805a30b8015755408e30b425430a41e530941e45f481a11aa801b1a9c3111a8c2c6308429e1a7c32330ac1b6309c176308c1b51aa41141a941131a8413a763818560303c175401275f3815504700001ab4293048c2bf4a381734a28088691024669002437f1c0b47f0c05d4ea40ec4e940d264a80cb64980f545d02c745c02b171e02952c400132c3419c493003868080ee7e1402d4d9c0412c2429663a003e72102c944c80a15c0c0975ad004504840761abc003460005764d80904ed402a7f4c03d001c00e2c5400f2c1c27c9a4401a00240f2047c2c34944025681c03c4a8408a695c0f030c40449eac01444d803063b00234dac0107e2402753083df52f83dd399819952003d752142e153543cb533c3e1000124a2c48b0e2c288e31f1c5850d4c23d001419c0dfcc2f0169da5061dd55023982208017d207e40004a8125044dcc301a9c11d0c4437f30bc05a7694187755408e60881ff5f481f800012a0494113730c06a304742c6006c6a500d06a106886a904546ad04ec6ab06806a7067c6a3067869f02a97d200cd81104ad80d01897cf01480004a3d28b494124d44cc6ae048c2bf006c6a909ac6a10c886a503786ad04ec6ab06806a7067c6a3067869f02a980f05697e105657dd01817cf01481220afd25e082d25a026da140f41a1004c1f970421f930145379058137502018fa03d18f601e91440ed11400a0dc480d706af000c00903c8007003a691006811f0b0d2510095a0700f12a10229a5703c0c3101127ab005113600c18ec008d36b0041f89009d24c00e1a0203b9f8500b536701058e800f913202856b4011528c0831a420b71fc504253a7042d92803d91720ee16f406714920f6d48e0f64e6606654c00f794800f5d4850b854d50f2c0004928b0d238c7c7161435308f4005067001b1aac1a11a9c1f91a8c1f85f4c08e755005a30b801530b410230a41013094100753c0e6308429b1a7c1fa30ac1b6309c176308c1b51aa41141a941131a8413a5f302bf75781845f7022d75401275f3815504700001ab429304840761abc00330c404400027aa496d250493524a44dc12204782bf0dfcc2f0169da50b3dd55055c0004a8125044dcc30047c2c3006c69f07e86a904506a5044c6a104e97dc08b57ce05546a301a06a701dc6ab01e00005f3125b49346ae1ab011d0afc01530bc41130b441030ac40f30a440e309c40d309440c,
0x144c458700200060c8800c00141cb000c09f5ae01645acc0a9000113644c458500200060c7c00c00141d0000c09f5c083175acc0c5000118044c458f00200060c5c00c00143b2000c09f5b1030f5acc0c4001c1cf000114244c458b002030f0010585025c587025858f025458b020c591037058d019c589013d70207496c405456b804996b304905930006691010c007073c000460114244d9131002431d0010585025c587025858f025458b020c591037058d019c589013d70207496c405456b804996b304900080030003098c005054d13002b518706c05930005c8a07b0b15003e691010c007073c0006959a01460114244d88e10c7000b1f0c1701efc140649c0d263dc0804e9005d4dd00517f080927e480bc0d400020d4c0277e200101f140181f040171ef40164da8258639c02b0d5c1111f2c248399819952f83dd52383d90d543cf52142e100013651f207c61ee87b808f42580010585025c587025858f025458b020c591037058d019c589013d70207496c405456b804996b304900080030003098d13002b5a0001d1f8300c936509607c90c64005054dd55022dd9f05f07c70091d6106f918706c113702bd181016514301a88e000488e30c487b900d47bb00dd93602418f801518ec008d3b500a88dd03f5377009936b00408df03ec8db03848d70331a5703c1fd300f5a51029da470439f950195a130245f89009da0700f08e503083570444007003859300067ab0025c8a07b0b15003e691020947e0f58e6606648d908a08d307148d507ac8e70f514d50f2d4cf0f854c50f814910f694850b869df0f000004928c2f0d4c23d0c6401b1a7c0561a840e01aa40551a940341aac0781a9c0771a8c06860703c85f782335f482cb5f341d304780001ab429304740d0048c0934a681aa4970206494016e04840761abc00300027aa7679d60755193763e58ed49287c908f43190960d430becd450e94d410e9023900e98ec008c0004da93651f207c61ee87b808f425806708e101a8b130985142009113100a07c6002c7c500607c1005c7bd00598e700ad36400c87c905b9f8201d12510095a0100b1a0700f1a1302447bf00747c300798ec008d36b0041f89009c7bb00dd8f801513770099f9501947b900d593602413b500a9fd300f47cb0920e66066547e0f594cf0f854910f694850b840009a4124a238c35308f4312002c7c305c07bf05007bb02b07b901287c700a07c906947c500607c1005c7bd005992703498f702018eb01c58e901058e700ad3a401753740145368023136600b536400c9fc20249f9202f1f860295f840191f82018c7cb0920e6606654be0f7548e0f654820f614800f5d47e0f58000492d1310d4423d0c4401b1a8432c1aa41a31aac2681a9c1fd1a942671a8c26660843c960742345f7c158000129e4a6925c1ab86ac1a7811f0b1801b1aa41151a940de1a840c81aac0781a9c0771a8c06860343c35f7422f5f441295f341d34a2c289496c285493c1ad492c0ae690424468441dc681410c680403b52f83dd52383d952083d851f83d600008e31ab86ac1a78357047c265008d8ed00c023c035c7c606587c90bf28c5034c00079a936a4d9d13635247ba0990004164426516342641624263163c0c5162c0c4161c0db16140a95c242295ac809f0001c8b46191311648003098c29b44d80301ab001b44c41971f1800b1aa41151a940de1f0c01e1efc01d1eec0ac1ee404a1f140181f040171ef401660340625f7406063b002363ac07163a4041639c02b4a28088496809b4dac0104da008c4d9802d4d900326900132684010d7e240a67e180a57e100647e080630d400020d4c03c681802549400335f4c2c31a8422d1a7c19d1aac0781a9c0771a8c0685f340221f240930d5c1111abc0039eac0141f2c248399819952f83dd52383d952142e152083d852003d751f83d60d543cf000124b2c488e308f41230a6c00b1f1c03f1f142031f042021ef420163ac0714da008c7e182d868140fa493c0705f400f344d01255ad8094161800416140455ad40a144cc2c3162c27e163c2842c3c0fe2c2c14416440dc1634067162404f70d40a05acc14e001000c000c2351ee403546001691eec03745080991f0c01e1efc01d64d809060700d163e00545f7806163b00234ed402a4a6c0894ddc02649740874dac0107f4c03d69440a77e54065684c0917e240270d480020d4429b164c001001c08d44d80ab00240669a4401144c40841ab001b1aa40551a940341abc0039eac0141f240931a8c0681a9c0771aac0781a7c19d1a8422d0d5c1111f2c248399819952083d8533c3e152443da52142e10d543cf00017d35f30b12238c23d048c2c3002c7c700f87c506a07c1069c7bd06998e9010536600b5f8403b9a0300e124d01497ce04ec7c9024c7bf00747c300798ec008d36b0041f89009c7bb00dd8f801513770099f9501947b900d593602413b500a9fd300f47cb0920e6606654800f5d4cf0f854910f69485,
0x100f513602ad7d200cd2510095a0700f023d0a6d3740145f9204c1a11026c7cb092023b04d948e0f64e6606654850b854cf0f84000496924b2c488e31f206ad0d4c1230b6c04835240d7351c0c1350c0c035040bf34fc0be1f1800b1efc25b352c07b351438d34f438b34ec38a1f0c3371eec3341ee433379e00b963d82383534249a3140d31f2c24800027aa4dd525a1f207c41f007bc1ab423c08dc2db04c1f930144352000937502e43510435e7901eda11026d25b01817dc037d140092d14202657de018525d0c7513602ac23600357d200cc23900e92510ba0d4a07c18f804698ec032823d0a6c6ac006c6af000e7ab00506a701dc69f06746ab01e06a90b3c6a5078c6a108b435701386a301a17cd008948e0f64e6606643550f3c23b04d80004da924b2c488e31f207c5048c2d904c1f930144352000937502e43510435e7901eda11026d25b01817dc037d140092d14202657de018525d0c7513602ac23600357d200cc23900e92510b9cd4a07bd8f804658ec021423d0a6c6ac006c6af000e7ab00506a701dc69f06746ab01e06a90b3c6a5078c6a108b435701386a301a17cd008948e0f64e6606643550f3c23b04d80004da924b2c488e31f207c1048c2c904c1f930144352000937502e43510435e7901eda11026d25b01817dc037d140092d14202657de018525d0c7513602ac23600357d200cc23900e92510b8cd4a07b98f804618ec01e423d0a6c6ac006c6af000e7ab00506a701dc69f06746ab01e06a90b3c6a5078c6a108b435701386a301a17cd008948e0f64e6606643550f3c23b04d80004da924b2c488e31f207bd048c29601753a502e9fc2090dea901b5a41022128b018980c04591700ac4b10004cb09083058f0a1058b066cb0f03f8b0b051058d019c589013d6c30b05c3502816b30538004003000308d518005a581c034529b0225a51029c3520008351082cb0d0a0d13102100070038b15003cb0709f2691004400901986ac006c6af000e7ab00506a701dc69f06746ab01e06a90b3c6a5078c6a108b435701386a301a0e6606654be0f754cf0f843550f3c0005f311434501137352cb12238c237048c24b025c58400117020b24587092dc850a585930004591058c0009a411812c2458e163058a1620008001420c004cb0f0ac0b0b0a04b110ac4b0909f517504f117305a11710459145059d13503cd81104ad80f056980d01897e105657d101c128e05cd28c083128a022125e082d24e03e9a440915a420b6da4004c9a140b65a04058913102100070038b15003cb0709f2691004400901986ac006c6af000e7ab00506a701dc69f06746ab01e06a90b3c6a5078c6a108b435701386a301a14c20f7d4c00f794be0f754920f6d4820f600005f3114344dcb122c308e30d44123082c0bd7e500260d400024dd80eb0d4c09179e80cf684808752443da39981990d543cf00018f94974d4b238c35608dc31d00e82380e5cd3b10498ec05b68c5034c0004da93651ee423c0ba407e08d800d79b804008e403a35281f063b00ca9eac0099a4401108ec136000136a49447c81f146ad08f02e801f82360035e6e010023900e8d4a07bd8ec02167ab0026691004423b04d80004da92511f207c11ab423c0b9c07e08d800d79b804008e403a35281ee63b007908ec13600027aa4da92511f207bd1ab423c0b8c0020d441320d4c03c690408868180254a2c062494003360301155f4c0550d543cf52f83dd52142e100008e31aa4356048c2cf000835104c835300f1a410221a06009528b018925000cd80c04557d301546a8006c6a5078c6ab01e06a701dc6a301a06ad0c006a108b469f06757cd00881220789da40dfc6af000cc3101103550f3d4be0f754850b840009ea92a0492cc2e238c35609740020d4410d0d4c03c684409b6818025496c06049400335f700de5f4c0340d543cf52383d952142e100008e31a94356048c1e3006c6ab09b86a708006a307fc6a903746a5031c6a1044869f0319823061d7cc01f011c00006ad0a4c12101d86af000c11f0b3c0009ea9da54a8124b04881e206056b8059000200305840010005073058d093458b0b8c5890930587092dc3a0a445930004591058e691010c00044d8b0916380080018181004cb13058cb110ba4b0f078cb0d0ba0b0b0788b090b9cb15003cb0709f00009a405910020163004cb13058cb110ba4b0f078cb0d0ba0b0b0788b090b9c590001058d072c58909705870c885850c7c58f0c5c58b0c3cb0709f00090c745930004b15003e691010c007073c000460114244d9131073c0132c4c1462c4414570ec18170d01c7000800c00141cb2c3c1e12c3424e2c2c1e02c2424d5ae025d2c5400f2c1c27c9a44043000113644c458d0020006072c0132c4c1462c3c2922c441452c3428e70ec18170d01c7000800c00141cb2c2c1de2c2424c5ae025c2c5400f2c1c27c9a44043000113644c45890020006097000c00141cb000c09f5ae01f25acc0db0001136,
0x1002c7c500607c1005c7bd00587b900d47bb00dc7c700c07c300787bf00758e7028d93601098f801358ec01c8236003423902907c90bf07cb092023b04d800079a53b54ddd36b4d9113608f029400488e105088e5007d137041c8dd00208d908a08d307148d507ac8e70f500007e09a074da88e223788da23586ad041c31c4604059450c06a238001244dc107239427f23740fd4dac010237c0fb236c0e1235c0cc6800074695c0f069440a7691c10e684c0917e24027681c03c7e0c0322364228234c1c523541eb239c3d4399819951f83d653543cb533c3e153143e052443da52142e1000136423886ad0d4c27f00f03520009a06009435701394850b843550f3c00049448e30d4012309d401223840ad239427f23740fd237c0fb236c0e1235c0cc6800074691c10e681c03c7e0c0322364228234c1c523541eb239c3d451f83d653143e052142e13998199000136444c08e20d4c24b011de6902ccd4a0660d3a03607b8002c7bb092d24a02d47c500607c1005c7bd00587c700c07c300787bf00757cd09658e700ac7c9024d8ec008c23c053125000cc1220a4e7ab002669100457d302ac7cb09200004da936544d86ad05300ce79a004734f01ea35281ed1f2409304882939eac0099a44011000124b1eec6ad08f424b0338d3c092de680084236003423901fde6e0100d4a0c747b90ba47c50ba07c10b9c7bd0b8c7c90bf27ab0026691004423b04d80004da936549446ad08f014c092c7b90ba536400c9f82041cd3d0391e6f0065251017d7d202601220a4c7c90bf0d4a0c767ab002669100442360034e66066423b04d80004da91371f107c01ef06ad08f023804880122374008236c0da235c0c368180750d580020d4c18f23942ff23842fe237c2fd7f202233978123238c1ca0d44063396414c39741227e241072364228234c1c523541eb239c3d452142e10d543cf53143e0a77c3c051f83d639981990001f824da91371ab4107008924a00b17cc0211a0001d1130072118005a5142026581c03457de018529b022525d021da51029da130245c3404703520008b12083035701381220a4e7ab00266910044351018d47e0f594cf0f854910f683550f3c0007e09137238c6ad07280041614097161c0965c081525b101ce1634067162404f163c095162c0835acc1c85ae01ca000800c00140a0001c00e164c0011644163002406604882939eac0099a440110001c35460514344dd1301ab41c800488dd03f48e102bc8df03ec8db03848d70331a470439a0700f035200088e50308357048ce630e75f89041c8d908a08d307148d507ac8e70f514c50f814850b843550f3e9df0f00e6606640004da913739788e20d4012300488e5007c8e104408df04dc8dd03c48db03688d7030da0601d4e590530e5d0488e61048df89041c8d908a08d307148d507ac8e70f514850b84e6606640004da8e6239788e20d5c1230008353083035701381220a4e7ab002669100443550f3c0002c488e31ab4350083008444c00695f340221f1800b49280291f0c0491efc0461eec39679a0021639802e04882939eac0099a440111f2c2480001365352cd3c1f207c41f007bc1ee06ad08e0237092c31d1f141f01f041ef1ef41ee352c02979a002108d800d08e42431ee42e94d900327e080741f242fc680402c08f4319492c20c44d80ab5f480334ed402a4dac01049440257f4c03d7e24027681c03c9eac01430b830008ec136399819951f83d6533c3e152142e10000b12238c6ad0d4c123083000b1f0c2071efc2751f1c0861f140ca1f040851ef40791eec1a964dc0ed63b403a1f2c24800013b44da91371f207b808e424306587c702187bb0ce98ed00e992607642380035e6b016dea901b4237092cd4a0c7536600b5f8403b9a0300e124d01497ce04ed3a401751320285fc2090d6b40115a410220584001128b0188587025980c04596c40b111700ac5c470a50b10004cb09083058b09f858f0a10b0d0a0cb0f03f8b0b051058d019c589013d141037dc3502816b305397dd0180004003125a0b6c7c50b647c10b247bd0a5800308d47c90bf1131021023d0a6d7cd008a7ab005000700385930004b15003cb0709f0591058e6910044009019936b0041f89009d13602ad7d200cd2510095a0700f114202657de018525d021da13024518005a581c034529b0225a51029c23b04d8e6606654800f5d4be0f754cf0f854910f694850b84000492cb12238c6ad0d4c123083004835240d7351c0c135140d6350c0c035040bf34fc0be34f40d534ec0d41f1800b1f0c3071efc25b1eec1ed1ee41981f242fc3534249a3140d31f2c24800027aa35287c41f007bc1ab423c0c74048352c42e35242fc351c42d351442c350c42b350442a34fc42934f442834ec4273534249a3140d300007c908f02fc002c7c3081c7bf09d47c702187bb06a47b905b593703b58ed00e823800342370b6c7c50b647c10b247bd0a5a7ab005136b0041f89009d3b500a9fd3,
0x101c128e048528c087928a01b525e087525a01ed24e038d24c016cd4a04ec7c701a513102117cd008924a04dc7c301247bf01187bb05a9eac04b9eaa08f1ea802e9e7c08e9e7802e5e6c0575e6a02e18e600b82360034239090d3b500a937700987b90ba47c90bf1fd30641f9502f423d089da50050da1208200070038b15003c6af000cb0709f00090199251017c1220a4e7ab002669100457d2026136600b5f8401913680231f8602953740145f9202f13780421f9604c53a40175fc202493a60425fc404cd3a802d1fc603bc350048ce5f01bdf82014136b0041f8903c513602ac3570369364030c7cb092023b04d8e6606654cf0f854910f694c20f7d4c00f794be0f754920f6d48e0f654820f614800f5c00023888d71ab41370c747c507c07c107bc7bd07ba7ab002669100447c90bf000035286ad08f013b0028d4b00a4e650279e6800842360034239090c7b90ba47c90bf023d089c1220a4e7ab002669100453b500a9fd30640350048ce5f01bdf82014136b0041f8903c513602ac3570369364030da50050d4cf0f84e66066423b04d800049288e2235c6ad04dc08663b403a1f1819608e000d1eec3a908dc02134f40e479ac05b79a402979bc019352800a1f242fc399409e493405208f4259492c0225f3813b5f3008444c80f844c00ad494405f04882939eac0099a440115f48098680002f68080bb4d9802d7e100640d40123397c06f7e080504dac0107e240f144d80ab0d5c0da4d900c308ec136399819952003d751f83d600008e223846ad041c01223840af237c0fb236c0e1235c0cc2374058681c0a6680002f0d400020d4c02723940c22364228234c1c523541eb239c3d452142e151f83d60d543cfa77c3c039981990001f8944dc8e20d580f10ad51310268e6204408e000488e50a008df001c8db00188d700148dd03c5a0100ece5f01bdf8201408d908a08d307148d507ac8e70f5147e0f58e6606640004d948e20d5c0da00488e50a008df001c8db00188d700148e104408dd03c5a0100ec3560008351041c8e30368e630e70353009df88004125000cd36a05317d302ac1220a4e7ab00266910044e5f01bdf820141364030c8d908a08d307148d507ac8e70f5147e0f583550f3d4850b84e66066400044d86ad02ac2581ee416d1eec0371f1c02863b41d863e0054639c02b1f2409308f01074ddc0267e540bd684806a493c0704934052450829b492c0225f400f35f3813b16341cb162425c161c322161431f5f3008444d00f944c80f844c00ad23800122394348237c0fb236c0e1235c0cc4d9802d2374058681c0a668101627e1006468080bb680002f001c00e0024066238c0da494003304882939eac0099a440115f4c0ab7e200104da814c4d900c3399819952443da2364228234c1c523541eb239c3d452142e152083d852003d751f83d600011361ab4351041c00b1f1c1411f1411a1f041191ef41181f0c0491efc0461ee41a463e410a63980b71eec3a908e000d34f42ab08dc02179b40e379ac05b79a4029352800a1f242fc9eac0099a44011399409e7e080504d900c31f2c24808ec136399819900013764d9d24e493124a450c8e21ab423c041c0a668180250d4027552142e10001f8949448e3048c0da00cd7d302ad25109d513707288e2030c351018df8300c81220a4e7ab0026691004547e0f58e6606640004d906ad030c00b1eec0ac1ee404a63ac12c63a40ea4da40394d9c03123900121f1c028238409a44c01395f300b51f140181f040171ef4016492c0471f0c01e1efc01d639c0e979a40a463b01d708e000d08dc05379bc019352800a399439e494405f5f4809844d82c47e200104da81071f242fc2374008237c137236c0da235c0c308f41116818075681410c680c161680403b0d580020d4c27f04882939eac0099a4401139642b239742b339842b40d440637e0c0321f2c2482364228234c1c523541eb239c3d408ec136399819952142e152083d852003d751f83d60d543cf000136423886ad030c00b1efc1401ee404a1f1c0281f140181f040171ef40161f0c3391eec03763dc15f63a40ea639c0e963e018c08e000d08dc08179ec05c49742cc5f78321450829b16341cb162425c161c322161431f44c01395f300b5492c04779a4294352800a39942574ed001c4dd80204dd404b4d9c03123900122384142001c00e002406604882939eac0099a44011680c16168441dc684824269402df23740081f242fc08f41114da81076818075235c0c339642b2236c0da39742b3237c13739842b40d580020d440637e0c0320d4c27f1f2c24808ec136a77c3c02364228234c1c523541eb239c3d40d543cf399819951f83d652142e1533c3e152443da52383d952003d7000136444d88e21ab42c40ecdc460d6c0040030b120a10003027cb0f0940b0b093d6b3031458e001058b0c3c00700385930004591058c00901981220a4e7ab0026691004400045091311ab458c1620586161029b,
0x1003800901987c9065c8e201bde6f0065251017d7d2026113602acd4a04ec23d041d24a02d41220a4e7ab0026691004423b04d8e6606654910f6948e0f640005f30b121ab40df0391e6f0064d3c07a8d4a07b47ba09607b904587c7041d364030d251017d7d2026113602ac7c9065c1220a4e7ab002669100440001ab423d041c01979b8148352819834e80d8494405f5f4809844d80ab1f2419704882939eac0099a4401100007b91ab423d04582c35f341392c4c26144c402804882939eac0099a440115f4809844d80ab238806f639c02b4d900c300007c71ab423d041c0132c3c2b02c2c2812c442b12c342832c2427d45d40cb45cc0f645c40f545140f4450407a44d403f45080242c4c2611f1800b1ee404a1eec03744c40841f140181f040171ef40161f0c01e1efc01d64ac0ec64a410b649c0d263ec16063dc08063ac07163a404163e00545f34259639c02b63b002308f01164ddc0267e540bd684820a2378012236c14c235c13723841074ea00b44e981094e9005d4de01084dd00514da008c4d9802d23740587f180ef7f101337f080927e581317e480bc7e180a57e10064680002f0d401234dac0107e240f123940c20d5c0da001c00e2c5400f2c1c27c0024066397c06f7e080504d900c344d80ab1f2419704882939eac0099a440111f2c248399819952443da2364228234c1c523541eb239c3d453083df53003de52f83dd52483db52383d952083d852003d751f83d6a77c3c000008e21ab406f002c7c504687c104647bd04618f903ade7a033d25c01857df026514309f4b08004cb0f0ac0b0b0a04b110ac4b0d0a0cb130adc7c7045d17504f117305a11710459145059d141037d13503cd13102111330afd81104ad80f056980d01897e105657dd01817d101c17cd008928e048528c087928a01b525e087525a01ed24e038d24c016d24a00a47c301247bf01187bb0e59eac04b9eaa08f1ea802e9e7c08e9e7802e5e6c05758e80621e6a02e1e6800858e600b8d3d03902360035e6f0064239090cd4a04ec7b90ba40070038b15003c6af000cb0709f00090199251017d7d2026136600b5f8401913680231f8602953740145f9202f13780421f9604c53a40175fc202493a60425fc404cd3a802d1fc603bd3770099f9502f5a1208293b500a9fd30641a5005d48de00488e1041c8d704dc8dd0161a0000bc350048ce5f01bdf82014136b0041f8903c513602ac8e503083570369364030c8db05307c9065c1220a4e7ab002669100447cb092023b04da9df0f00e66066547e0f588d908a08d307148d507ac8e70f514cf0f854910f694c20f7d4c00f794be0f754920f6d48e0f654820f614800f5c00023886ad08f0116024c0001f24123065c2fc08f409300007c9048c093004cb0f0ac0b0b0a04b110ac4b0d0a0cb0909f5175032d17303d917103d514503d114101e913500fd1420090b13098592b03b1929042d92703498fb05818f702018eb01c58f80151131065c7c6096023c04ec7c30c1c7bf096c7bb07b47b90660d4b05300070038b15003cb0709f000901981220a4e7ab002669100453680231f8602953740145f9202f13780421f9604c53a40175fc202493a60425fc404cd3a802d1fc603bd3770099f9502f4350048ce5f01bdf82014136b0041f8903c513602ac3570369364030da1208254910f68e6606654c20f7d4c00f794be0f754920f6d48e0f654820f6000023888db1f206ad05302581f1c0d91eec1ea1ee40d808f014c352417e34f40e434ec14879bc0194d900c3494405f04882939eac0099a440115f4809844d80ab0000d4b23888db1f206ad053000b1f1411a1f041191ef411863e40eb79e80cf49700615f7c099450c27d2c200132c3c2b02c2c2812c442b12c342832c4c2b71f1c11745d413c45cc16845c4116451416745040df44d40f344c408444cc2bf604412b603c15a60340625f841595f740605f440705f340224a381214a3021e4a2806d497821d496807b49380e3493005b49280291f0c0491efc0467ab012e7aa823c7aa00ba79f023a79e00b979b015d63a018879a80b879a0021639802e1eec39608d800d08e42431ee42e9001c00e2c5400f1abc0032c1c27c00240664d9802d7e100644da008c7e180a54dd00517e480bc4de01087e581314e9005d7f080924e981097f101334ea00b47f180ef4ddc0267e540bd68482094ed402a7f4c1900d40123397c06f7e080504dac0107e240f10d5c0da4d900c3694017434f40e479bc019494405f04882939eac0099a440115f4809844d80ab1f2c24808ec136533c3e1399819952443da53083df53003de52f83dd52483db52383d952083d852003d70000d4b23888db1f206ad08f014c002c7c504687c104647bd04618f903ade7a033d25c01857df026514309f4b08004cb0f0ac0b0b0a04b110ac4b0d0a0cb130add17504f117305a11710459145059d141037d13503cd1330afd81104ad80f056980d01897e105657dd01817d1,
0x1238409a1f240934dac0107e240274ed402a7f4c03d4d9802d7e100ee4d900327e080740d480020d440bb680c03849340525f38066680402c492c0225f300981abc0039eac0141a7c19d1a8422d1a941e31aa42cf0d5c04e1f2c248a3140d3353424908ec13652003d70d543cf51f83d63998199533c3e152142e10001131238c1230264048351c0c135140d6350c0c035040bf34fc0be34f40d534ec0d41f181e730bc08b35240ab75501201eec46930b01951aa801b1a9c0df1a8c099352c0c344dc08408f4312398c2561f2409349442754dac0107e240274ddc0267e540654ed402a7f4c03d4d9802d7e100ee4d900327e080740d480020d440bb680c03849340525f38066238409a680402c492c0225f300981abc0039eac0141a7c19d1a8422d1a941e31aa42cf0d5c04e3534249a3140d31ab401152003d70d543cf51f83d63998199533c3e152443da52142e1a77c3c0000269044c48e3048c0990120d470304d450358d430300d4102fcd3f02f8d3d0354d3b03507c6079cc2f022cd4902add54047c7bb11a0c280650e6309588e10268d4b030d25109d536b0041f89009d3770099f9501953b500a9fd300f536600b5f8403b936400c9f8201d1a0100b023d0c4913702107c9024c352000835102eda0300e124d01497ce019924b00897cc02606af000e7ab005069f06746a108b46a5078c6a90b3c3570138d4d09268c5034c6ad00454800f5c3550f3d47e0f58e6606654cf0f854910f694850b869df0f000009a41131238c6a7048c0df073d18103dd143050593703b58f9042823800347c606587bb0ea42370084d3d0391e6b016de6900a5e6f006423b04d80004ed13764da93674d95250493124a44d9131352c7c808f00c30120d450358d4102fc7c6079cd4902acd47070cd430708d3f0ab0d3d0390d3b0521e6f02647bb119ce63095936400c9f8201d08e10269a0100b023d0c48c2f022d13702107c9024c352000835102eda0300e124d01497ce019924b00897cc02606af000e7ab005069f06746a108b46a5078c6a90b3c3570139d5405e0c24064cd4d09268c5034c6ad00454800f5c3550f3d47e0f58e6606669df0f000009a4113135288e31a8c123026400b1f0c2731efc2051f140ca1f040851ef407964b42d663e410a63b403a08e000d08dc0ab1f1c0d74ddc0267e540654eac2247f2418f1ee42e94dac0107e240271f2c24808ec136a3140d352142e1399819953143e052443da000136544d913135247c81ee835308f00ab073d18105291430711eb904bde7b03ad93609d18f804607bc002c7c5030c7c102ac7c301247bf01198e600b93770099f9501953b500a9fd300f47cb09214cf0f84e6606654910f680004d9513644c4d491f207c61ee87b80d4c23702ac1cf460414a450c1c47ae412f79ec0eb64d827763e011a4ddc0267e540654ed402a7f4c03d533c3e1399819952443da000113644c4d491f1435308dc0c3073d18105291430711eb904bde7b03ad93609d98f804653770099f9501953b500a9fd300f54cf0f84e6606654910f6800044d913135247c10d4c23702ac048351c0c1350c0c034fc0be34f40d534ec0d41f181e73524389351421c350421b3534249a3140d31ab4011000269079bd1363988d4a30b88e0026401b1aac0781a9c0771a8c0681ab401100017cc1ab86a81a906a01a78098002c7c702187c503287c102147bd01e58ed01f9e6e01bcd4b00a4d450410d41040cd3d0338d3b02cc7c301247bf01187bb05a9e6800858e600b82360034239090c7b90ba536400c9f8201d023d0c49a0100b136b0041f89009d3b500a9fd300f47cb092023b04d8e66066547e0f594cf0f854850b840009a4124a44dc8e31f203530210048352417e351c1c3350c1c234fc2ac35342490001e6e44dcd4a3510d4034f0d3a01bc01b1aac1a01a9c19f1a8c19e1ab401100017ce1ab86a81a906a01a78066019a7ab002669100440001ab4011090c7b906913b500a936b00418e602ddfd300f5f89009c23800343520008237008435100bde6900a5a0100b124b00897cc02111300198d4a04ec23d041c35701388e201bc7c9065d13602ad364030c1220a4d47e0f583550f3c23b04d94850b854cf0f84e6606640009ea86ad01981c84600169450809960700d15f780614a6c089497408769440a7684c0910d480020d4406670d011c2c480df5f3413944d80ab0d5c04e04882939eac0099a44011238806f533c3e152443da0d543cf00011301ab40660add13503cd1330afd7d101c128e05cd28a022124e03e924c00e1a440915a4004c9a040589a0202ec6af000c0090199251017c1220a4e7ab002669100457d2026113602ac8e201bcb12037d7cd04e54c20f7d4be0f754820f614800f5c00044c06ad0d4406604887bd0a587c50b647c10b2536b014c2360034239062d3770099f9502f5e7a033da12021d25c01857df0265143082cb0d0a0d141037d7dd018125a026da1004343500830007,
0x12380356065c0020d4c0f00d4402f69581b068040ad0d543cf53543cb51f83d6000118744c08e10d5817300bda0102b435000088e005a4353009d47e0f583550f3d4850b840007e25130238835605a8012237c0fb236c0e1235c0cc2374058681c0a6680002f0d400020d4c02723940c22364228234c1c523541eb239c3d452142e151f83d60d543cfa77c3c039981990001f8923888e00d581690054c2d0950c290794c250790c310110c210a78c230de8c270dec0009ea9d8f30b8c2a1aac12205a00041644260163425f162425e163c0c5162c0c4161c0db16140a95b142c55ac814f000114344c05920024167004cb130840b110515c850b21c34071c00200300050740b0f0784b0d0938b0b0780b0909357020c5858c001058905a0587036c58502a56b2059c58b056858f0c5c591058cb0709f05930004b15003e691010c00707440004601131002015a004cb130840b0f0a5cb110514b0d0a39c850b21c34071c00200300050740b0b0778b0909317020c50b15003cb0709f2691010c00707440004601131162400805a00132c243562c4c2102c443692c3c2972c343682c2c36770d02bd72143bc001000c000c09f2c5400f2c1c27c9a44043001c1d100016b24601131002016700300050740003027d7020c556b3031000707440004601131162c008056801b1aac26e1aa43301a9c2001a9432f1a8c1ff1a8432e1a7c32d1ab401100018221ab81590041f89029936a00e9a0600942380035250023823704f1d5401698ec0218d4a0120d430300d3d0354d450358d4102fcd3f02f8d3b0350d470304d49035d7d204ac6af000e7ab005069f03197cc01f124a00b1a0000bce6606654850b8423b04d947e0f5a8c5034cd4d092400044dcc2f238c7c70d4423c047413c04e46a707f46a104486a5031c6a903740005f797cd1ab869e05300104da807e7e240a679b80406818025494008e755005a63b0086399819952142e100017d344dcd4b30bc8e31f1c35108dc11d04f001b1aac32b1a8c32a1ab4011000181c1ab86a81a986a41a8069e04ec01b1aac2681a8c2661ab401100017de1ab86a81a986a41a8069e04e401530b412030a411f3094178755408e30bc06b30ac09c309c0b1308c0b05f4812b753805e5f3007c30843800470000047c1371a7c122493003868080bb0d400020d4c0990d5c075681c0e24928029494404079a00b779bc07f08e000d08dc02e639c06904840761abc00330c40449eac014048c04e3528048350c0c034f40d535140d635040bf34fc0be34ec0d4351c0c135240d71ab401152003d70d543cf52142e108ec136a3140d33534249000136a4d95130238c7c708f00990054c2f01acc2b0270c2702c5d4e05517cd04acc2d0480c29047cc2505e0c230dd0c210dcd7d3060dd55055c6af000cc3101100009ea9250492d1301a7811f04dc01b1aa40dd1a940c71a841651a8c1f81a9c1f91aac1a11ab401100017d25f346ae1a7812b060c11e0e98c2109457d207dc12101da7ab00501230138000494124b238c69f04881fc1a782c65f7c1580478000047405e753c06b30b825d4a8408a4a7c3534a6c0894974087695c0f069543d369440a7684c09104840761abc0039eac014048c04e1ab401153543cb534c3e3533c3e152443da000124b44c08e30d5835302640b7639c06908e000d1f180f308dc02179a402935281071eec11634f411c08f43129a44043001c08d44c40994d900324d9802d4dac0107e080747e100ee7e24027680402c0d48002492c0220d440bb5f30098680c03849340525f380661aa42cf1a941e31a8422d1a7c19d0d5c04e1f240931abc0039eac01408ec136399819951f83d652003d752142e10d543cf00008e3048c04e03cc7bb0be47c70355e69033a8c5034c0004da936534f47c808f011c041c7bb04580004da93674d951303528d3c1f2023c041c04835240d7351c0c135140d6350c0c035040bf34fc0be34ec0d41f18107a3140d33534249000136a4d9d36544c0d4a34f07c81ee823c041c03a08e039663b01a9000136a4d94d3c1eec1160120d4905f4d3b02cde6803ccd43037cd47030cd450aa4d410aa1e6a0658d3f0e607b90ba4d4d09240004da93674d951303528d3c1f207c61ee823c041c00b1f140ca1f040851ef40791f0c0491efc04663b403a63980b708e000d08dc0211ee42e91f2c24808ec1360001e684da93651f207c61ee823c03cc07f08e02fb79b81c2000136a4d94d431f207c61ee87b8037c00b1f040851ef40791f0c0491efc04663b407e639802e08d800d08e407f1f141e679b81c31ee42e91f2c24808ec136a3140d3000136a4d94d471f207c61ee823c030c00b1f040851ef40791f141e663b407e351804879b806f350c2fb34fc398352c0293514104350410334f40ce1f0c0491efc0461eec16a79a0021639802e34ec39408d800d08e42431ee42e908f419c2c4c11c70d41b144d81cd35241351f1c01a2c501dd00180439a40099,
0x1017410839981990001f974de01080098e6606640007e51377009839f39981990001f924dd41360144e6606640007e4d374014401039981990001f884dac0100e6ce6606640007e19369046808c39981990001f874da008c0e68e6606640007e1136703ec02d39981990001f854d9802d0140e6606640007e09365014003239981990001f834d900320120d4d09240003528d483518d443508d4034f8d3c34e804800488e70f508d507ac8d307148d908a000023908e223808de23708da2358012002c7cb09200001f207c61f107c21f007be1ef07ba1ee000b006c6ad00440001ab86aa1aa06a61a906a21a8069e006c0020d543cf00003560d48350000800d08ec136000023c08e0236003400b1ee40351eec0371f1c0301f0c01e1efc01d1f140181f040171ef401664d809063e005463b0023639c02b4ed402a4ddc0264dac0104d9024b7f4c03d7e540657e2416a08f00cc0d480020d4402f0d5c07568040ad681c1421f24093238c04e1f2c2483998199533c3e152443da0d543cf51f83d652142e100027aa44d913030b88e1048c0e102606a109b46a901546a500d069f04657cd008981e0b397d200cc122078929d0e8925105352a10aed24a0278e640028d4b0469364092df8201d1131073da010c7114301a9181016669100d9137048d18706908e000493bb07193b70e8ce5f088c8dd03f5377009936b00408df03ec8db03848d70331fd902a1a5703c1fd50f49a51029dfc9063da470439f950195a130245f89009da0700f035200088e503086af000dda40dfcc3101107c90bf147e0f588d908a08d307148d507ac8e70f50e6606654d50f2d4d10f894cf0f854c50f814910f694850b843550f3e9df0f000009ea8c2e23883560d4023c03300981a8426d1aa40551a940341a7c1195f3402260782ce5f4803304881e24a74393492802949440404a840e57aec3cd79a00b779bc07f7afc24108e000d08dc02e639c0691f1800b1f1427a1f0c3441f042791efc3431ef427864f411a1abc003769037f30c40441ee42e91eec11634f411c1f242fc08ec1361f2c24800027aa9a413ba4ed93764da93654619130352cc2e08f011a002c7c503287c102147bd01e58ed01f9e6e010125000cd7d300d06a402606a9059869f04646a103817de018525d033de7b03ad8f804617cd008812207892a103947c301247bf0119ebf06398e600b924a00a42360035e6803cc2390b5c7c70d146af000dda40dfcc3101107b90ba47bb0458d3d04707c90bf07cb092023b04d80009eaa69064f53ba4dd936a4d9518644c0d4b30b823c04680132c344542c444562c1c27c002414f2c3c4552c2c4532c4c4572c244525acc0a91610004161c301164430616343041624302163c305162c303308010f164c0012c5400f1ab4011000269044c0c2e1a7c123046400b1f1411a1f041191ef41181f2c24800018f81f207c61f087be1ee87b804602bf04881e249440404a840e579bc07e7afc18e4eec1c67f6424769581a44a381214a2806d493005b49280297ab012e7aa00ba79a80b879a002108d800d08e403a4dac0107e240f1238c1a1769037f30bc19d352804835240d708f402b23940c24ea00b44e9005d4d9802d4d900320d5c03b23740587f180ef7f080927e100647e08063680002f1abc00330c404434ec0d434f40d534fc0be35040bf350c0c035140d6351c0c164f027b63b0086399819953543cb08ec1363534249a3140d3a77c3c051f83d653083df52f83dd52003d700027aa639d18744dd1331f1c351068401223841b0237c28c236c28b235c28a2364228234c1c523541eb239c3d40001a56461c8e423888dc069000d08e42d708dc18e4eec1c67f64247695808a7af80e54a8025d492802c0d5c03b680002f08ec136399819953543cb51f83d600027aa64f4d4b30b88e30d4423c068415704780004944025047413c048c04e681c0a623880f17e200104da8198755005a04840760d5c03b680002f35240d752142e13998199a3140d351f83d600027aa44dcc2f1f1c35108f019d001058f098858b066c58702505850114591037058d019c589013d6f30edd6c30b096b707256b505416b3049000045c514144d513344c4592002419c04ad7d302397cc01f069f0e9811c0000c2103fc11f055c1230afdd4e02c9251010128e048528a01b5132045d24c016d24a00a513001a5e6f01f9eac04b9ea802e98e80621e6a02e1e6800858e600b8236003423900e9d5401698ec021936400c9f82018d36600b5f8401913a40175fc202493a802d1fc603bc12101d86af000c23d0364d4a0120d430300d3d0354d450358d4102fcd3f02f8d3b0350d47030423b04da8c5034cd4d09254c20f7ce6606654be0f754800f5d47e0f580009ea936a44dcd4830bc7c70d441980439a4603f435200088dc004835100bc8df001c8db00188d700148e503094c50f803550f3c8d908a08d307148d507ac8e70f5147e0f5a9df0f00e66066400068008e2,
0x10901ebf04192a103a18220564d4a00286af000c7c9024c8e301386a3064cc2504006a70650c2904046ab0654c2d04086a507a0c2707e40009ea9d4e4eed364399023c048c1f9003423902902370901e68011debf041924a02d52a103a17cd031d8220564d4a00286a4006c6af113a7ab0fc46a907a46a1064869f043cc310ddcc2b0a70c230a60c210845d5e06f1d530dc9d5105d87c9024c8e301386a3064cc2504006a70650c2904046ab0654c2d040800075393bb4d90e64309c23c048c1f90e811420a18e620441a12071c35605cc0009ea9f947695d4e23888e10d4023c05cc173461838244c40b230b80cc00027aa7695d4e23888e10d5835008f0173004cb130800b1107fcb0f07e4b0d077cb0b0b9058a0010b09060458909705870c885850c7cb0709f0009067117005c9140046d13403e513203e0591090858d087458f08a0b15003c5930005a4004c9a100435a040589a0202ecc2f02ca69100d80070734350000913005a88e005a513703c4353009df880040357036936a01fd3640291d4f02c400079bde69309c8e21a94239060400d08e418d08dc0b87ae017f79ac05b4a680d1493405260740565f380aa00013b44d9cd4b1a7c23c048c20a0034239062c2370575e7a033de6d038d25c018524f01c17df03817d003200004dd9369352c6a108f01230824012237c20a236c209235c20823940c2237405868001970001a1223888e00d5820809946ad0044000238c6ae1a78357047c0110e046ad00440009ea929a492cc23308011e09143801ab401100027aa493524b308411e09104661ab4011000269030b86a5164424211946ad00440009a40c2e1a8c59108f04641ab4011000269030b86a1164423a0c186ad00440009a40c2e1a7c59108b44631ab4011000269030b86a5163c22811886ad00440009a40c2e1a8c58f089c4611ab4011000269030b86a1163c2240c146ad00440009a40c2e1a7c58f08784601ab4011000269030b86a5163421d117c6ad00440009a40c2e1a8c58d084045e1ab4011000269030b86a1163420c0c106ad00440009a40c2e1a7c58d082c45d1ab4011000269030b8c272c4c6a5162c20011706ad00440009a40c2e309cb111a9458b07fc45b1ab4011000269030b8c272c3c6a5162c1f911686ad00440009a40c2e1a8c58b07e04591ab4011000269030b86a1162c1f00c0c6ad00440009a40c2e1a7c58b07bc4581ab4011000269030b86a116241ee0c086ad00440009a40c2e1a7c58907b43011ab4011000269030b869f161c1990308e6606669df0f0000023943560308257a77c3c00000e6523941eb0bfa9df0f00000397c8e1035c0d7a3140d30000d491f1c23c034c0c1a3140d30000d471f1c0c1035a8c5034c00035147c703580c0a3140d30000d431f1c0c002fe8c5034c00035047c702fc0bea3140d30000d3f1f1c0be03568c5034c00034f47c703540d4a3140d30000d3b1f1c0d4079a8c5034c000351c7c508f01e609568c5034c000350c7c507a82faa3140d30000d431f0423c079c2f9a3140d30000d3d1eec23c078c2e053543cb0001a560d5c1e102a14d50f2c0007f6435302a00f053543cb0001a570d4c0f0091d4d50f2c0007f65a570d441e00b7d4cf0f840006940357077803d533c3e10001fd30d4c03d029d4cf0f840006944353029c190533c3e10001fd36944351064018f53143e00001fc90d4c18f04394c50f80000691c35304382de53083df0001a450d5c1dd09194c20f7c0007f19a440d4c1dc03bd4c20f7c0007f1835103bc2dd53003de0001a430d5c1d80b714c00f780007f11a420d4c1d104cd4c00f780007f1035104cc24452f83dd0001a410d5c1d002494be0f740007f08351024813252f83dd0001a400d441320f454950f70000685c35307282da52483db0001a150d5c1c804c54920f6c0007e5835104c424252443da0001a120d5c1c701954910f680007e54353019409152443da0001a130d4c09102f54910f680007e55a130d440bd077148e0f640006844357071813052383d90001f92684035304c00bc52383d90001f920d440bc043548e0f640006840351043407552142e10001a060d5c075009d4850b840007e24353009c03c52142e10001a070d4c03c02994850b840007e25a070d440a604314820f60000681435704302d852083d80001f86681035307140a552083d80001f860d440a505894820f600006810351058816152003d70001a030d5c16103b94800f5c0007e11a020d4c0ee01914800f5c0007e1035101900bb52003d70001a020d440bb00ed47e0f58000680435700ec07451f83d60001f82680035301d006351f83d60001f820d4406300bd47e0f58000680035100bc1c639981990001fd84eec1c30af0e6606640007f653ba070802a39981990001fd24ed402a0890e6606640007f213ab06c40b439981990001fc74ea00b40424e6606640007f153a604243a139981990001fc24e941b00174e6606640007f0d3a4,
0x101e06a701dc6a301a06a901546a500d181c02897cd03997d202d811c000011f060929a06bd24b02b9250038812101d86af000da0100eda0601d5a50077812304400009ea9d4f238c35701a009e3990138492c0ae23880da7e08050680403b00013650d5c050073d18103dd143050593703b58f904293b500a93770099fd300f5f95019400044d91311f1c35308e41e1000011f060c11d055412306497d205957cf04e8000494124d30886a104801d900488e101648df05d48db05d08d7050da510641fd200a93b403b593603dd1800568009067117005c514005bd92607658f608e53a4017537401448dd0161fc20249f9202f1a0000bd13405b035003318ea08dcc2f022dea901b5e7901ede6d038dd54047d28b018925b018124f01c0c28065180c09a97dc0c797d007d46a6006c6ab078513001a5132045d8e602dd8e8062823800346a306b023d0364d4909911370708593000669100687c606582370085e6f0065e6b016de6900a5251017d24d014924b00897d204ad7ce01997cc02607c9024c8e301388e5030835704407bb0458d3d052debf04192a103a182205646af000c0009ea936a4da53674d94d4b1aa06a41a8069e048c1ac00488e101648df05d48db05d08d7050da510641fd200a93b403b593603dd1800568009067117005c514005bd92607658f608e53a4017537401448dd0161fc20249f9202f1a0000bd13405b035003318ea08dcc2f022dea901b5e7901ede6d038dd54048128b018925b018124f01c0c2c065580c0c917dc0c817d007d88e301388e503083570440593000669100680009ea936944d913344c4d4b1f1c6ab08f0239048c1e1033035106b0c2f022dea901b5e7901ede6d038dd5405e128b018925b018124f01c0c24064d80c09a57dc07ed7d007d08e30138357044023d03647c606587c9024cd4909907bb0458d3d052debf04192a103a182205646af000c0009ea9e6a79a136a4da53674d95136352c6a3048c1ac003423900e823d03658ec0218d4905f800079b936a44dc7c708d81c2001058909705870c885850c7c009067117005c513405b113001a514005bd132045d92607658ea08dd8e602dd8f608e58e80628238003459108f058d084058b07e058f089c23d0364c2f022cd49099023700840070038593000669100693740145f9202f13a40175fc202480007aa1e7879b1e6a79a1d554da93694d9d36544d87c71ee86a30d441ac006c6a1032069f043c6a901546a500d06ab01e06a701dc6a301a17d101c0c2109117d200cd7cd008924e088924c0885251053524a027811f039d2a103a182205646af000df8905a5f82018df840191f86029435000083530245a1208208e3013835704400009ea8e65238012305080132c2c2812c3c2b02c342832c2427d2c4c2b72c442b12c1c27c00241672c5400f164c001001c00e450802444d803045d40cb45cc0f645c40f545140f4450407a44d403f44cc03e44c40289a4401a1f1800b1f0c01e1efc01d1eec0ac1ee404a64ac2d564a42d4649c23b63ec2d163e018c63dc15f63b01d763ac12c63a40ea4ea40cd4e9c0fc4e941ae4de42884dd80204dd404b4da801f4da40394d9c0312390012238409a79ec05c79bc0191f140181f040171ef401649742cc494405f639c0e95f7814c5f4812b08e000d5f3009808dc2401aa41e91a941e81a841921a7c10f7afc10630ac09c309c0b1308c0b030840ff352800a75381f92374008237c007236c006235c005399421d4ee81104d940da08f411169141dd690c1d869041d068541c868481c768441c66818075681410c680c161680403b1f24093238c04e4a840e860881591abc00300027aa0d5c12304402b744d814244d41ac44cc28244c409a2c482be002425a680403b680c161681410c681807500008e10d5c09a0ae91860a34e6204408e000488e50d55fd90709a5607848d700148db00188df001da0100ec8dd0021a0601d40004ee88e20d5c1100ae91860a34e6204408e00049fd90eac8e507ada5607848d700148db00188df001da0100ec8dd0021a0601d40004a80e652388357087400b1f140181f040171ef4016639c0a379a02001ee40351eec0371f0c01e1efc01d34ec2ae34f42ad351421c350421b64d804263e004d63b00727ae007379e808179b805308d800d08e41ff4ed001c4e941ae4dd80204dd404b4da801f4da40394d9c0312390012238403635241351f1c01a352c1919a400091f24093680c161681410c68441c668481c769041d069401de4d940da238c04e235c005236c006237c007680403b2374008681807500027ab0d5c23c048c1ff0120d470a98d430a94d3f0a9000079a0d4a3520d443500d3c34e82000120d410e30d450e38d3d0aacd3b0a9cd470a98d430a94d3f0a91e7904b5ea90b4de6d08d9e6b0625e690290d4b0644d4904d669000240009ead3a44dd13684d9936408e41ff006c6a903746a1044869f03197cc02d524b011de6902902380034237,
0x134ec0b379b804079e407b79a0047352800a399414d4dac0107e2416a44c413b76902a2753c0b1496c060494003330981e85f700de5f4c0341f24093238c04e0d5c11000027aa492c6a5048c06003647c6096023c05cc7b90e5c7bb04588e00821364092df950195a13024435200087c9024d36b0041f8905a88e3013835704400009ea9da575391303520d3c34e835008e012305001cf4604059450c06a44dc1232380208397c2234dac01069440a77f2418f684c0917e240270d480020d4413b00027aa4969251492d131309c8e21f206a50d5813b0034239060423702e5e6e0101e7901ede68011cd4a0028e650ae1374014423d0c45f9202f00009ea925a494524b44c4c2723887c81a9435104ec01b1aac2f71aa42f51a9c2f11a942ed1a8c2ea1a842521abc00300027aa308469e04e001b1a842531aac2f81aa42f61a9c2f21a942ee1a8c2eb1abc00300027aa308c69e048813404ec6a704f46a903746a5031d81d06197cc01f06a10e5411c000011f0759d9e04e06af000cc3101127ab04d0121057069f03440004a6924b30b8c223080122034401530b414730ac1c130a417b309c1c030941bf0001d9e30c0c2e3088c2004e0015308c0b030b414730ac1c130a417b309c1c030941bf7538154767c1d630842510478000048c0d1047407c60740565f340c630c40449eac134048415c000129a492cc2e1a7c0d102c0c220055d4e0550c2109457cd031869e04ec6a104d8c2d051cc2b0704c2905ecc270700c2506fc6a9068c6a704f46a507f9d9f075981d08d011e046928a022124c00e1a4004c9a0202ec350000835303c1a5602292a0097435700ecc2f0369a0002b812301386af000cc3101127ab04d012105700004a6924b4605131238c0da0054c23094cc210948c3101100009ea8c2e30b0c2a30a0c2630906a10488136051cc2c0055d9f0618c290bd0c250bcd81c04f46a604686ab05a06a904506a5044c6a104e8c2b06d8c2705d869f0e98c230915d8e06157ce0555d50049cc21091011c0000c3101127ab04d012105700004a6928b493524b30b8122047811a0054c2d051cc2905edd9f0618c250bb181c04ec6a2006c6af000cc3101127ab04d012105700004a68c2e30a8c263088c201aa86a81a986a41a8069e048811d046813b1a9c13d1aa41141a9411360741865f381551a7c3a61a843950470000047c1d6308c0b030840ff767829f75380b21abc0039eac134048415c048c04e493003868080bb0d400020d4c0f0695808a4a800da0d5c03b68000ae000129a492d18144c4c2f238c0da04ec6a9068c6a704f46a507f981d061869f0e986a10e5411c0001d9e0a7cc230a84c210a8011f039cc2e0975da50788123013812101d982205646af000e7ab00500004a8129a492d181238c356036800b1f1427a1f042791ef4278000193c1f207c61f087be1ee87b80328048352414a351c21f350c2af7ae412f64d82741ef000b1f140ca1f0409f34fc3981f242fc34ec0b334f40ce3504103351410479a002100013b44d9518135287c61f087be1ee87b808f0237027c14a35200487ae412f351c1e6350c1ea64d827700013b44604d4a3510d4034f8d3c34e87c508f02370328048352414a351c21f7ae412f350c1e764d827600013b44604d4a3510d4034f8d3c34e87c108f0237027c004163c0c5162c0c45ac809f000800c001408516341cb162425c161c322161431f001c00e164c0011644163000269044d913100200850514b10004dc340af4b0d077d6b3031058a001058f0a10b130518b0f0a48b0b0d60b090a45c3b07305930004b15003cb0709f0591058c5850c7c5870c88589097058d072c00700380009a4113644c400800140850731c3a05180040030b120a10003027cb0f0940b0b093d6b3031458e001058d072c58909705870c885850c7c591058c58b0c3c00906705930004007073513403e513203e114301a917005c9140046e69100d913005a913703c48e00821a0202eda040589a100435a4004c80007e25a1223883560d44079002c7c503287c102147bd01e400063b07c81f187c21ef87ba1ee007804607c309cc7bf08147bb06a47b905b592d0b598f904298ed00e93ab06c5377009936b0041fc9063df950195f89009c0001f207c60d4c23900e800b1f0c1701efc1401eec0ac1ee404a649c23b63dc15f63ac12c63a40ea4e941b04dd41364da411a4d9c0fb7f0c2b97e4c2b87e1c2227e14221496c2853990138493c1ad49341ab4a2c289238801223940771f140181f040171ef4016639c0e94d940502374008237c007236c006235c005238409a69041d068441c66818075681410c680c161680403b00007c81f1835708e4077002c7c305c07bf05007bb02b07b9012992708ed8f7057d8eb04b18e903a93a506b9375012d36900e536700c5a030585a050431a110719a4107407bd00587c1005c7c500618e703a5365014000023947c81f1835708e4077006c6a1032469f01586ab,
0x1008136a007c8e4004823600348dd00208df001c8db00188d7001423901dd365014023d0445a500779a12071da0601d5a0100ec7c90b88d4b06448e300507c70068d4904d48e100da69000240009eac35700cc1ff08f41110d580339ea80220000123008824a4da008c4d9802d4d900324eec1c37e180a57e100647e080637f641e00d4000269581a44dac0100d4c09123740587e241696848208680019723940c2238c04e238403646182ca00180439a400099ea80220000356048c03303c53b500a87bb0ea4d3d052cd3b0881fd30641e6b016debf0419a5001e4d4a00288e102b4e65088513100cd24d014924a02d57ce02a97cd031869e00886a1017d36600b536400c88dd0161f840191f82018da0000bc350000835301852a103a08e50309822056435704406af000c7c9024c8e301380009ea812300881161ee80e14ddc02634f414b34ec2207e540bd7afc1066848208352800a23840ad399422244c4033493c07049280b55f400c85f341121f240934a840e860881591abc003680002f4d900327e080634da008c7e180a54dac0107e24062238c04e0d400020d5c1100d4c06100027aa1a84123017c0861aa009844c40335f34022492805f1abc0031a9406000027aa1a8069e048c022017cd4a00286a90374e6502797cc02d47c9024df82018d36600b5f84019136b0041f8901888e301383500008357044035301840009ea924a1a8069e048c05f018913005a80007e248e20d5835101881cf44dc0af4604059450c06a238020844c006169440a7684c091681c03c238c04e0d5c11000027aa0d4c12301841e144c006108e000d0d4800208f40230d440a563b403044dc1c27e1c08c1f181964da41ac1eec1164d9010f397c39908dc0b87e100fb1f24093238c04e0d5c11079ac05b49340525f3806679bc019494405f5f4812b5f300981a9406034f414b7afc1064a840e860881591abc00300027aa4da9367352c6a81a8069e048c05f073d181016514301a88e00821130092da51029da130245137048c3520008351018df8300c80004da936439788e20d5810f02d524b01817cd031c0009ea86a5048c06000f913204747c609618e901047b90361d50084423c0828c20043cc2e04647c9024e691010c00702340004ed13674d95130352cd3a1ee869f048c0f100c1137070823700b9e6f00647c609618e700ac7b903618ec008d251017c23c08257d205947c9024c0004dd936a4da5365352cd3a1ee86a1048c0e102d524b04ed7cd03740009ea91301aa41230218012237c175236c174235c1430001a5023908e223808dc01e401b1a841921a7c10f1aac1951aa41e91a9c1941a941e81a8c193308c378308421530b414730ac1c130a417b309c1c030941bf759437975841be767c17c30b80e144dc0af4604059451c34c450c06a238020869440a7685c1ca684c091681c03c238c04e1abc0030d5c11000027aa44c0353048c061073d13702bd181016514301a88e00821a51029da130245a0700f0352000835100cc8e3013835704400009ea924b44c412300cc012237c175236c174235c14369441907f4802a4ed020a1a780981a842094ddc026352800a7e540bd3994142684820823840794dac0107e240621aa40555f4803349440614da008c4d9802d237405808f43117e180a57e10064680002f1f24093238c04e5f340221abc0031a9406023940c20d5c11000027aa492d1310d4412300cc2bf4a38121493005b4a2806d352806f79bc0793514104350410334ec0b37ab012e7aa00ba79a80b879a002108d800d08e42434ed402a7f4c190694005944d8085460015a002419c164c00145c0172450011b44d00f944c80f89a4403668080bb6810162684010d69001324d9802d7e100644e9005d7f080924ea00b47f180ef1ee42e91eec11634f411c1f240934d900327e08063000136a494113123846ae0d4423c048c07902187c6027d8ed01f8d4b00647b90ba47bf01187c301258e600b800079bd3b44da9365494118144dc7ba08f023701e419c0020085164c00145c0172450011b44d00f944c80f89a44036238016944dc0f168080bb6810162684010d69001320001f8944c48e20d5835101880bd68480797e500267e200104dd818b4da807f08e000d08dc0ba79e80cf79b80407aa406d352800a39942b94a2c062497006160301155f7c1661aa00981a841651a7c1f75f4c05f1f24093238c04e1abc0030d5c1104e9005d7f0809200027aa5f312511a9035108f012301842581f1c0d908f000d08dc0ba1ee43971eec1164e9005d4d900327f080927e080630d4014008e407f352417d34f40ce34ec0b379b80407aa406d79a0047352800a399414d4dac0107e2416a1f24093238c04e0d5c11049400335f4c0554a2c0626030115753c09c76902a330a81e900027aa492d1301aa412304ec2581f1c0d908f000d08dc0b91ee43971eec1164dd00514d900327e480bc7e080630d4014008e4181352417d34f40ce,
0x101058e802187c6065823702e07bb01807c901f8123008800079a93b44ea53a74e953794dd93754da93694d9d365352c11d02340132c2427d2c2c2812c3c2b02c442b12c342832c4c2b72c1c27c450802445d40cb45cc0f645c40f545140f4450407a44d403f44c402844d803000240f263e005464ac0ec64a410b649c0d263ec16063dc08063ac071639c02b63b002308f000d44cc03e08e418a08dc0b8001c00e2c5400f9a4401a0001e6a63a13a94e9d3a54de53764dd536a4da53674d947c7021804344c40b244d411e753c0e630b80155f300981a940341aa4166309c1ba30ac1bd1a840c91a7c0565f480b65f7812a75500d075801d560700a2047000030b41b730a41773094212047c070308c298754c06f308421175440764a681aa49702064a3c2724a34271496c204493c270493426f492c1a5494016e64d809063e005464ac0ec64a410b63dc08063ac07163a4041639c02b63b002308f02fc30c40331abc0030484014048c02200013b44ea53a74dd93754da93694d9d3651f2407e01986a106886a909ac69f0c946a503797cf05598110b3580f0f117dd08bc6af000c0004a3928c496924c047c070010d136022d14206f9d540341d60075513306e1d5101d80004a6d25d494524c44d113030bc11d010c01b1aac1f61a9c1f51a8c1f41a940341aa41661a840c91a7c0565f443bd5f480b65f7812a60700a20470000047c1d41abc0030484014048c0220001d534a6d25d494524e01bc004161c0941614045162404f5adc1255ad40a15acc14e001000c000c180163c2e5163424e162c1df70ec20f2c300702c440782c2c06f2c4c2b716441630024167164c0019a44043001c08d000129b493114344dd13444c913030bc04300105870250585011458d019c589013c58b09f96b704956b502856b3053800400300030600b0f03f858f0b99c3b06d1c3505145930004591058e691010c0070234b130adc00044dd13444c91302c44b0a0020078006c6a500d06ab06806a7067c6a306786a905986a1032469f01597d202d97cf08a97de04a981c028811c000011f04a06af000c12100501230088000754529b49752514930076000011f04a011d056dd5006e1d9f05f11320ad918108d400200300050281c380a41c3606cdc3403f8b0e004cb0b01bcb15003cb0709f0591058cb0909f4009059c5930006691010c0070234121005012300880004a6d24c450d13744d113030bcb122c40b0c01c0000047c128047415b75401b8767c17c44c82b64604235000800c00140a070e028f70d81b270d014416441630024167164c0019a44043001c08d0484014048c022000129b493114344dd13444c0c2f2c48b0b01bc06100013764da8d4a2388351018445108f02fc1f2006100013764da8d4a2388351018409e492c052399000a1eec0604d900327e080634da008c7e180a59eac00900013764da8d4a23887c80d44061078c23d01c4d3c04598ea02b00004da93694d947bb01801961f1c0d579ac38334f005234ec05f4d900327e080634d9802d7e1006400013764da924b35287c81ee8351014807f08e03941f1c0d479b8148000136a4d9d36534ec7c8017c0132c1c27c2c5400f2c2427d2c2c2812c3c2b02c442b12c3428344d803000240f22c4c2619a44043450802445d40cb45cc0f645c40f545140f4450407a44d403f1f18258001c08d63e005464ac0ec64a410b649c0d263ec16063dc08063ac0711ee40d863b002344c431108f00524d900327e080634d9802d7e100644da008c7e180a54dd00517e480bc4de01087e581314e9005d7f080924e981097f101334ea00b47f180ef00013764da924b3528d3c34e87c81ee8351014805200013764da93694d9d3653528d3c34e87c81ee823c014804835240d3351c0c135140d6350c0c035040bf34fc0be1f1805200013764da93694d9d3653528d3c34e87c81ee823c014800d08e418b08dc15d79e81c479b4388450815144d41c95b140965ad80941618004163c095162c083161404516440dc1634067162404f5ae01265ad41505acc124002008544dc06f79bc04e164c00144c82aa9a44135352004835142a935042a834fc398350c0df351c0c379a81961ee42e944c010700013764da93694d9d3653528d3c34e87c81f187ba08f005201e07c301247bf01198ed01f98e600b8236003423901fc7b90ba400079bd36a4d947c81f187ba08f004e05646af000c000608804401127ab002400030c4033000e7ab00240001abc00301da7ab002400004840140929368023136600b536400c93bb070df860295f840191f82018dfd907803500009a56069136b004035302448dd0161f8905a5a120821a00065c8e5030835700cd1860b288e100d8006010c8e3005269000240009eac009002c7c500607c1005c7bd00598e7028de6808007b900d4d3b0ab87bb00dcd3d0ab47c300787bf0074d450870d41086d9360109eb801cd8f80135e7a02058ec01c9e6e014d3b40071376,
0x1039524a00a5ebf0638d4a012193c0328d3f0e60d43037cd47030c7c701a47c301247bf0118d4905f4d450410d41040cd3b02cd8e600b9e6800847b90ba47bb0458d3d04707c90bf012100501230089822011000075393ba4da936544c023c08dc02e0030003098c005054d1870691a570781fd8070d3ba01e42360034239090c7b90ba47c90bf023d01853b500a9fd30641a50016513602151800568009067136b004117005c9140046d13403e513203e136400c913002b48dd0161f890189a4004c9a100435a040589a0202edf82018da0000bc8e5030800700385930005c8a07b0b15003e69100d88e0017400023883560d4405807e928e048525a01ed25101012a10394d4a027de6f01387c301247bf0119ebf02787c70235eac04b9e7802e58e600b93740145f9202f13a802d1fc603bc7bb01813680231f8602947c90bf07b90ba536400c9f82018c123008a7ab00240004ee93b44da918144dc35108f023701e401530bc0b230b410230a41013094100753c0e65f30098308c21a30842191a840c91a7c0561aa40551a9403430ac1bb309c1ba767815b60700a25f480b675500d00470000047c0704a681aa4a3c2724a34271496c204493426f494016e1f2000b1ee404a1f1c0281f140181f040171ef40161f0c01e1efc01d492c31164d809064ac0ec64a410b63dc08063a4041639c02b63b00234d9802d7e100644dd00517e480bc4e981097f101334ea00b47f180ef1eec0604d900327e080634da008c7e180a530c40331abc0030484014048c02200013b44da91310d4423d01840a079a80861f1825863a404108f000d08dc09e4eec1c37f641e01ee4397695809308e406d7af80e54a800e7047805b34ec05f1f2407e35280611eec0604ddc0264ea00b44e981094e9005d4de01084dd00514da008c4d9802d4d900324ed402a7e540bd7f180ef7f101337f080927e581317e480bc7e180a57e100647e080637f4c1900d4000269400794dac0100d4c09123740587e241696848208680019723940c2608804400008e2238035601740ca1f0c0491efc04664f418e1f1c08d639802e4d900327e080630001ebf4ee87c81ee87b80d442370278012237c28c236c28b235c28a0001a5623908e223808dc024c00c000c2630014153461c1a144d8085002419c45c0171450016f44d016c44c811744c006972281ec2c5400f164c001001c00e9a4401a639802e4d900327e0806363a01884d9802d7e1006463a82d04da008c7e180a563d82384dd00517e480bc64982d24e9005d7f080929eac00900007c70d4423702341391a841651a7c1f71aa41a31a9c13d1a941fe5f7c1585f4c183607423449740cf49440404a6c17f79ec18b79bc07f7ae418d1abc00300013b44dd936a352c239047c06d0279130024d14305047c6002c7c3081c7bf081593703b58f90428238003423d028023706207c506a07c1069c7bd06987b901298e901b524c016de6a023411c00013780421f9604c53a40175fc202487bb01807c901f936400c9f82018d36600b5f8401913680231f8602953740145f9202f13a60425fc404cd3a802d1fc603bc121005012300880004ed13764da8d4b0d4411e016c2aa35200d944cc03e1f182581ee404a0001e6b63a13651f207ba08f40a002392510101d540169e6f013913602147c7009000906705930005143085d1700861140085113406e5132047513001ae6910208c2e0054c2d05e8c2905e4c250859d6108c57de05317d204ac69f0319d8e0615d5e0611d5208b0c210911d4e01797cc01f125d033d28a01b525a01ed24e038d24a00a5e7b03adea802e9e7802e5e6c0575e680084236003423904298f8028023d01047bb01807c901f8c2306d4c2705d8c2b06d9d50049d24c016de6a023536400c9f82018d36600b5f8401913680231f8602953740145f9202f13780421f9604c53a40175fc202493a60425fc404cd3a802d1fc603bc11c0000c3100cc6af000e7ab00241210050123008800063a53b44dd936a352c351047806d05fd29a0469eb904bcc2f066193603dd13602151800568009067117005c528a01b514005bd13405b124a00a59260b49ea802e98f608e18ea0b41e68008423600342390279130024c59300051430504d49034d132045e69100687c604613740145f9202f13a40175fc202487bb01813680231f8602947bf04f87c304fc7b90ba536400c9f82018c23d010536600b5f840190123008a7ab002400063e18e94ed136a4934d4b1f2035104780a003dd180073d93703b5137090c0004ed136a45091311f207c71ee023902780d130bc06b3084244753805e49280294a6c17f79a00b77ae418d08e000d08dc02e639c069308c1b575401270470000048c0229eac009048401400013b44d9524d44c0d4b1f1c23c04780930344c2f01acc2302c0c2103fdd4e017924a00a5e6802dd8e701a5131073d18103dd143050529b05fd93703b58f90429137090deb9063423800347b90ba423d,
0x14a6806e49400197ae007379b80534da801f4ed001c69401de352800a1f242fc08f411139941eb2390012236c00623740086818075238409a235c005237c007680403b0d580239eac009000124a30b88e208dc11d012404516100045ad40a1164422d163420b16241ed163c21e162c1ef161c199164c00144cc03e9a4401a1f1803d63a4036001002e5f380aa000124a30b88e21a7c036002c7bb00dc7c300787bf00758f801358ec01c8236003423901dc7c90bf023d044536a007d3760081a12071c8e400488db00188dd0021a0601d48e102688d700148df001da0100ec356008c7b901287bd06987c1069c7c506a000063a08e21f1803d000011d011811f055929a01b9250006524d0131eb801cde6e014de6b01f4236003423903a936700c5a03058536a007d3b40071a500778d4a00287c90bf023d0444e6507ac8e400488db00188dd0021a0601d48e102688d700148df001da0100ec356008c1210050123008a7ab002400063a57cf4928c2e238803600300030548009053d703025d6b302a4584001059108b458d082c58907b458f087858b07bc58706645930004007003913100a1180015e691006993608fd8e703a47c601dc238003423701cdeb901b929b028811c000011f055924d0131e6b00b936501413b40071a500778d4a00287c90bf023d0444e6507ac8e400488db00188dd0021a0601d48e102688d700148df001da0100ec356008d7ce02a981d01581210050123008a7ab002400030b88e21a7c00400b800c000c15200242265c0c0975ae01641610004164422d163420b16241ed163c21e162c1ef161c199164c001001c00e460005744d80309a4401a1f1800b1eec0371f0c01e1efc01d1f141a81f041a71ef41a61ee404a64d804263e004d63b007263a407d08d800d08e41891f242fc08f41114d9c031680c1614da801f4dd802068481c74ed001c69401de2390012236c00623740086818075238409a235c005237c007680403b0d580230001e6b30b88e21a7c00400b8229000800c5c2031800240511610004164422d163420b16241ed163c21e162c1ef161c1991a780591a8404930b410230a41013094100753c1825f341d30478000047404630bc319492c1a54a681aa494016e1f2000b1eec3421ee40351f140181f040171ef40161f1c0301f0c01e1efc01d64d8090639c02b63b002308f002e00141534d9010f461c1a44ed402a23740fd4dac01044dc0af695c0f07f4c03d691c10e7e24027681c03c0d480020d4405872281ec2c5400f164c001001c00e397c0d79a44036238005d23940c20484014048c02200008e20d5802306ecc2a0055d540b2cc270bc17d300d06a402606a90150c2304d0c2104e0c3100ce7ab002412300886af000c0005f3125130b8c2c30a0c241a8069e047c0590010589014458f031458b0310587036c58502a56b2053c593000669100d9131073d13702bda0700f114301a9a1302451810165a51029c0004d948e11f24590163035300240510054c2b101cc271014c2104e0c2304d0c3100ce7ab0024123008800030b8c2c30a0c241aa469e015007e4ea00b44e981094dd00514d9802d7f181dc7f101d17e481307e100ee6914350690c34e684411b680c0f845d43bb45cc3b945042c244cc1505bd81f35bd03105b0830e5ad019a4dac0107e240274ddc0267e540654ed402a7f4c03d4da008c7e181c568140f944d41c95ad8054164c0019a440365ac814f44c41cf44dc0af681c03c450c06a684c091460405969440a7000136523847c91624353002405100105910c3058d0c2c5890c2858502a4587036c58b031058f03140005ad96b316480540010587036c58502a56b2053c00800300030125140046da1004c1f93014537502018f6081113403e525a08c1a040715d5e06f1f870230c2604d936901c4c2b06f58ea09c1d6008cd24e04a459108e858d083058907b858f089058b07c17df03817d003200070038593000669100d9131073d13702bda0700f114301a9a1302451810165a51029d25c08198f801513770099f950194123008a7ab002400030b8c2c30a0c2423847c91a8435308f411f001004900105870c345850c256c20ebd6b60eb400045051351648590163858c1628588000c0490054c2d0408c290404c250401d4f03997cc0260c230868c2108646a1032469f01586a901546a500d0c2b06ecc2706e9d9e056d81c02897d202d9d540340c3100cc6af000c0004a6d2514928c2e0474046000011d017811f01b524a00a5e6802dcd4a01218e701a4d49034cd3b0520d47087cd450e48d430abcd410e44d3f0e407c600e9e6f01fdeb90634238003423700b9d4f01acd3d0470c2e03307c90bf13770099f9501953b500a9fd300f53bb070dfd902a1364043ce5f035d36b0041f89009d131073d13702bda0700f114301a9a13024518101648e00175a51029c352000835101601210050123008a7ab0024000238835608f002e000011f039c11d01792a1,
0x1450d13744d113244c0061003000308d40050128b130add14101e913500fd8f705798eb023de780275e6c01b125a08c124e0751d5e084dd520a6536900e5a050431375012da110718d4a00287c90bf023d0444e6507ad180015d93601093b40071a5007780070038009059c5930006691006914200918f801353760081a12071c8e400488db00188dd0021a0601d48e102688d700148df001da0100ec356008e7ab002400044dd13244c0c2923887c708dc11f017404a001000c450407a000c23563dc15e2c4c2b779e009d44d403f44cc03e496822e63ac08f63a407d5f701fb79b006c79a804c1a8801b493806f493022a1aac1e51a9c2f475782137548299754017730a0015309405830b40515f3806630ac09c309c0b1308c0b030840ff1aa40dd1a940c71a7c0c6753805e5f3007c4d9c031680c1614da4039681410c4dd404b68441c644d8294494001979b8053497005c79e80814a6806e7ae00734600057001c00e0024167164c0019a4401a44c402845080241f1800b1ee403564d80424ed001c69401de1f140181f040171efc01d1ef4016639c0a31f0c01e63b00724da801f1eec03763e004d4dd802068481c708d800d08e40a44d9405079a0047352800a1f242fc08f411139941eb2390012236c00623740086818075238409a235c005237c007680403b0d5802349280361abc0039eac009048c02230c40330000c2e23886a00474051006c6a30e9c6ab07906a70bcc69f03186a5031c6a903746af000e7ab00240005f3524b30946a00160004163c284162c27e161c0942c3c1b32c2c1b216341f1162419a16140455adc12570dc2255ad40a1001000c000c2352c4c2b744d403f44cc03e63ac08f63a407d79b006c79a804c493806f493022a754829a75401b74d9c031680c1614da4039681410c44d8294494001979b8053497005c79e80814a6806e352800a39941eb7ae00734600057001c00e16441630024167164c0019a4401a44c402845080241f1800b1ee403564d80424ed001c69401de1f140181f040171efc01d1ef4016639c0a31f242fc1f0c01e63b00724da801f1eec03763e004d4dd802068481c72390012236c00623740086818075238409a235c005237c007680403b08d800d08f411108e40a44d940500d580239eac0090001e695f3cc2d238811d014437e764c3c730b005430a44063094404604026c1aa00981a940584a3c105496c09d7ab41db79e412d08e000d5f340e608dc0490470000047c18230ac09c309c0b17538051308c13430841381a7c0364dd404b68441c64ea40cd69141dd352800a1f242fc08f411139941eb2390012236c00623740086818075238409a235c005237c007680403b0d580239eac0091abc0030484014048c022000124a30b88e21a800360054c2d0dd8c29084dd5f08b8c250bbd7dc0378c3100ce7ab00240004968c2e30a8c263088c201a9411d016007708e000d1f1c05808dc0490470000047c05975841bd30a8015309c2f05f700de5f4c0345f340c71a9005130b410230a410130941001f242fc08f41110d580233084138308c1341a7c0360484014048c02230c40339eac0090001d4e4928c2e23886a0014400d08e412d08dc05379e009d79bc019496822f49440594da801f4dd404b68441c6352800a1f242fc08f411139941eb2390012236c00623740086818075238409a235c005237c007680403b0d580239eac00900017dd5f30c2e30b0c2830908e21a8069e047c059004cb130adcb0d0a0cb1101e0b0b0a04b0f0ac0b0709f0b0909f4009059d1420091175032d17303d914503d114101e913500fd13300f913100a113600c18f8063192b0b559290b518fb0b458f7057d8eb04b18e903a98e703a58ec075de7b01702380035e6f006525d0754237012525102d9365014136700c5a03058536900e5a05043136a007d375012da1107193760081a12071d3790a21a1507213a703f1a4307613a90335a450774d4a00287c90bf023d0444e6507ac8e400488db00188dd0021a0601d48e102688d700148df001da0100ec356008c00700385930004b15003e691006a7ab002400075817d24928c2e23887c70474058006c6a709a86a309a580d0f086ab1025d8e0df0c2a0054c27014528b0e3d25b0275ea90b4de7904b42380034237012411c000011f074d7cc0261375012da1107193a506b9a410740d4a00287c90bf023d0444e6507ac8e400488db00188dd0021a0601d48e102688d700148df001da0100ec356008cc2104e0c2304d06a90150c250400c290404c2d040869f00d86af000e7ab0024c3100cc12100501230088000753924a30b88e21a906a001441fb1a8801b5f7422e1aac4081a9c40375781bc1abc0039eac009000125a309c6a81a906a01a7811d0144004162c19b161c0945b0c2c15adc125163c2842c4c20d2c3c1b32c2c1b200243ac164430816341f1162419a161404570dc2255ad40a1164c0010002690450113444c80050128046,
0x1163420c164423a9a4401a1f180131a8001b0001e6d4604c2e238801e002c7c5080c7c108087bd08058eb023de6c01b124e04a411e000011d04a87b900d525c01719360109e7a02047c304fc7bf04f87bb05ac23600358e800f423901dd36900e5a0504313760081a12071d3b40071a500778d4a00287c90bf023d0444e6507ac8e400488db00188dd0021a0601d48e102688d700148df001da0100ec356008d7d003217df03801210050123008a7ab002400023887c61a84013004cb110a54b130838b0f0a40b0b0a3dc790b1dc390b000040030b0d0a0cb0909f4b0709f000908996b80078003007514101e98f70579e78027525a08c1d5e06f1175032d13500fcc2604d992b07698eb023cc2b06f5eac0415e6c01b1d6008cd28e0b3524e04a4c2d06dcc2905dcc25084811e0001d5101d811d04a924d0131180015d29a01b9142009125c017113600c12500065e6b01f59360109eb801cd8f80135e7a02058ec01c9e6e014c236003423903a859108e858d083058907b858f089058b07c0b15003c593000400700398e800fa691006936700c5a03058536900e5a05043136a007d375012da1107193760081a12071d3a90335a4507753b40071a500778d4a00287c90bf023d0444e6507ac8e400488db00188dd0021a0601d48e102688d700148df001da0100ec356008d7d003217df038181006886a0006c123008a7ab0024121005000044ccc2e23887c7003c004161c1f2161416400016b81648590163858c162858800780041614097161c0965c081525b101ce0001181450c592164058e163058a1620003007407d79a804c63a003e493012844c805d754017730a00591a7c0aa30942ef5f700de5f3c1135f340c71a9001b30b40620478000047405144c40281f1800b1f140181f040171ef40161ee40351eec0371f0c01e1efc01d639c0a364d804263e004d63b007208d800d08e40a444d829479a004749280364d940504d9c031680c1614da801f4dd802068481c74ed001c69401de352800a1f242fc08f411139941eb2390012236c00623740086818075238409a235c005237c007680403b0d580239eac0090484014048c0220000c2e23886a0006c05430a417730942121aa00661a7c0aa75441285f3c156493404c79ac07d63a003e44c801b4d9c031680c16130b406244d829444c40281f1800b1ee403564d80424ed001c69401de1f140181f040171efc01d1ef4016639c0a31f0c01e63b00724da801f1eec03763e004d4dd802068481c708d800d08e40a44d9405079a0047352800a1f242fc08f411139941eb2390012236c00623740086818075238409a235c005237c007680403b0d580234928036047800004740511abc0030484014048c0229eac0090000c2e23886a41a8001b011458400116b5028458d082c58907b458f087858b07bc587066400400b869e006c591058c009059c5930006691006913100a114200907c6002c7b900d593601093b40071a5007787c500607c1005c7bf00747bd00598e7028c7c300798ec01c936a007c7bb00dd8f801353760081a12071c236003423902913650141e68011cd4a00287c90bf023d0444e6507ac8e400488db00188dd0021a0601d48e102688d700148df001da0100ec356008d24a00da7ab002400044c8c2e23886a41a8001b01506a8006cc2d0188c290174c250dc5d53075011e000011d014524f01b1e6d023d36900e5a0504318ea00fd13401851360a5269100691420091180015d13100a07c6002c7b900d593601093b40071a5007787c500607c1005c7bf00747bd00598e7028c7c300798ec01c936a007c7bb00dd8f801353760081a12071c236003423902913650141e68011cd4a00287c90bf023d0444e6507ac8e400488db00188dd0021a0601d48e102688d700148df001da0100ec356008d24a00da7ab00241210050123008800044c8c2e23886a41a8069e006c06144d403f44cc03e63ac08f63a407d79b006c79a804c49381d44930128754829a75401b74d9c031680c1614da4039681410c352800a1f242fc08f411139941eb9a4401a450802463e004d4dd802068481c7460005764d80424ed001c69401de2390012236c00623740086818075238409a235c005237c007680403b0d580239eac009000113744c0c2d23887c708dc11f018801b1aac1f61a9c1f51a8c1f45f44129493c06c79b408f63a803f44d006144cc03e63a407d79a804c49301565f380664d9c031680c1614da4039681410c352800a1f242fc08f411139941eb9a4401a450802463e004d4dd802068481c7460005764d80424ed001c69401de2390012236c00623740086818075238409a235c005237c007680403b0d580231abc0039eac009000113744c08e21f1c6a81a906a01a78237047c01b001058f0a1058b09f85870250b0f06ccb0b06c858d07c4589066858501156b70495c3708956b50284004003000308d4b130adc0070038591058c009059c59300040009a41181,
0x1002400044c08e21f0401a002c7c50ce07c10cd87bd0cd47bb05ac7bf04f87c304fd8e800f47b900d593601093b40071a5007788e400488db00188dd0021a0601d48e102688d700148df001da0100ec236003423901dc7c90bf023d0444356008c7c7003800063d88e2003c04c79ac07d493012863a003e75401b844c806144c401d0478000047401b44d401a450802444d803063e004d63b007208d800d08e400f460005764d800e4d9c031680c1614da801f4dd802068481c7352800a1f242fc08f411139941eb2390012236c00623740086818075238409a235c005237c007680403b0d580239a4408230b800c0484014048c0229eac00900008e21f1c00e011d24a0609e69028dd4e02c98e600a13650140d4a00287c90bf0e6507ac8e400488db00188dd0021a0601d48e102688d700148df001da0100ecc2e0030236003423d0444356008c239003c11e000011d006c1210050123008a7ab002400044c48e21f1c01d011d24a0399e69028dd4e02c98e600a1130006d7cc026069f01586a103806a901546a500d181c02897de04a97d202d93650140c2e00312500065e6e014d36a007d25c0171e7a02053760081a12071d29a01b8d4a00287c90bf0e6507adeb801cd3b40071a5007788e400488db00188dd0021a0601d48e102688d700148df001da0100ec236003423d0444356008c239003c6af000e7ab002400023887c7047401b01f5e6a01318e800f924c010d132018536700c5a0305866910208c2e0031180015d93600392500065e6e014d13600c18ec01c936a007d25c0171e7a020514200918f801353760081a12071d29a01b8d4a00287c90bf0e6507adeb801cd3b40071a5007788e400488db00188dd0021a0601d48e102688d700148df001da0100ec236003423d0444356008c239003d135006a7ab002400044c08e21f1c11d006c06c79b408f493806f63a803f754811e4da4039681410c30b800c494001979b80534da801f497005c79e80814dd802068481c74a6806e352800a1f242fc39941eb7ae00734ed001c69401de2390012236c00623740086818075238409a235c005237c007680403b08d800d08f41110d5802308e400f9eac009000113523887c7006805c49741d579e818c75841be63e4024450c06144d800f0470000047c0704a3c1054a34149496c09d44d403f44cc03e493404c44c40287ab41db7aac23e79e412d63ac12c63a40ea79ac189639c0e94d940504d9c031680c1614da4039681410c4dd404b68441c64dd802068481c74e9c0fc690c1d84ea40cd69141dd352800a1f242fc08f411139941eb2390012236c00623740086818075238409a235c005237c007680403b0d580239a4408230b800c460005764d800e0484014048c0229eac00900008e21f1c239003c01949440d079b81d7755408b63b40304da801f30b800c0470000047c070493404c79ac1894d9c031680c161496c09d79e412d4dd404b68441c64a341497aac23e4e9c0fc690c1d84a3c105352800a1f242fc08f411139941eb7ab41db4ea40cd69141dd2390012236c00623740086818075238409a235c005237c007680403b0d580239eac0090484014048c022000113623887c708e400f000011d056c11f01c129a01b928f041528d052525b027524d0131eb808fdead076deab08f9e7904b5e6b0625d9f05f0238003518103dc237010936700c5a030585375012da1107193a703f1a4307613a90335a4507753b40071a500778d4a00287c90bf023d0444e6507ac8e400488db00188dd0021a0601d48e102688d700148df001da0100ec356008cc2e00301210050123008a7ab002400064d88e21f1c00e000011d028811f04a529a01b924f01b1eb808fde6d08d823800342370109937015d18100307c6004d81d03257d003206a0006d36900e5a0504313b40071a500778d4a00287c90bf023d0444e6507ac8e400488db00188dd0021a0601d48e102688d700148df001da0100ec356008c1210050123008a7ab002400030b88e2003000c001404a0024167000c01d450407a44d403f44c4028450802463dc15f63ac12c639c0e963e018c08e000d79ec05c08dc049497412a492c3950470000047c129493c06c79b401e4d940504da4039681410c4dd404b68441c64dd802068481c7352800a1f242fc08f411139941eb2390012236c00623740086818075238409a235c005237c007680403b0d580235f400c85f7c0e0308c25344cc00f001c00e164c001162c1f0163c22416241ee163420c164423a9a4401a1f180131a8001b0484014048c0229eac009000118130b88e20030004161c09416140455adc1255ad40a1001000c000c01d002422644d403f450802444d803063ac08f63e004d63b007208d800d08e423608f41114da4039681410c4da801f4dd802068481c72390012236c00623740086818075238409a235c005237c007680403b0d5802344cc00f001c00e5ae001e164c001162c1f0163c22416241ee,
0x102a924d06ac69e0045a0305848e200146af000c0000d5c11f002019c45c0218450021444d01b944c811d76381857578184754822c75401270020085164c0014a28088496809b49380fa493003844dc05a44c006b9a440826900132684010d681016268080bb30b80150d4000230b412030a411f0d4c0a7755408e694008930940585f4812b1a8411230ac09c309c0b1308c0b030840ff4a680071a7c1225f3007c753805e49280080d5c075681c0e249440060470000238800530c40331abc0030484014048c0220000d4b04780060265131078513702107c603cc23800347c90bf023d0c666910208c2e0dfc7bb04582370085da5061d36400c92a1022936b0041f8201d1a5703c1f89009c352000835100bde6900a5a0100b011c000035701d5a070388d3d0391e6f006525100188e20014c3100cd8220110121005012300880004928d4b04780080010591098058d097c58909785870c4c585025c58f025458b020d6c50b1570207496b80499142073c008021518103685930005137016913001ae6910209d550238c2e03457d204acc2302c0c2103fc69f04897cc01f1d4e01788e2001412300886af000c0004a69250492c11d001c04e1f1c13c1f242fc08f431144c006b44d808b30b811a1eec060753805e4dac0104a280884da008c49300384d90032492802c7e240a669001327e180a568080bb7e08063680002f0d400020d5c1de69441af4a6c0060d4c03c75500d079b8040681802504700002388005048c02204840140001251352c11e001811e44d0043754c06f4970287493c1ad49341ab68481c7681410c680c1610d5800244c40b20d4402f30b8046753c0e6680402c492c0065f300981a840c91a7c05660700a20d4c03c68180251a940341aa40555f480b6047000023880051abc0030484014048c022000129b4944d4b047800601ad1310c44c2e005423c0034c2d05e8c2905e42370205d6108c5e7b017125d021da1302f5f94009823901fd376016d3b500a936b0041fd30641f890298350000835701a0c250161d4e0179e6e010035300f1a060094c2706e8c2b06edd540341a500224c210864c230869d9e056d7de05317cc02606a500d06a901557d202d869f01586a1032581c028811c0000c3100cc8e200167ab0024121005012300886af000c0004a6d251492cd4b0478006002c7c500607c1005c7bd00598e7028de68011d24a00307b900d593601087c304fc7bf04f87bb05ac23600358e800f423901dc7c70038d4a00293b40070e6507ac8e400487c90bf08dd00208df001c8db00188d7001536501408e1026823d0445a500779a0601d5a0100ec356008e7ab00240002388005026069f01586a901546a500d17cd039981c02897d202d811c000011f06086a1004d2500065e6e014d36a007d29a01b8d4a0028e6507adeb801cd3b40071a5007788e400488db00188dd0021a0601d48e102688d700148df001da0100ec236003423901dc7c90bf023d0444356008c7c70039d4e02c8c2e0031130003c6af000c1210050123008a7ab002400049288e20030043047000044d411e047c070754c06f4a3c1054a34149493c06c7ab41da7aac23d79b408f64a833e64a033b63a82011ef000b1f1401b1f0401a4da4039681410c4e9c0fc690c1d84ea40cd69141dd30b800c1eec16b1efc13e1f0c13f493404c79ac07d4d9c031680c16163a003d494001979b80534da801f497005c79e80814dd802068481c74a6806e7ae00731ee403564d80424ed001c69401de496c09d352800a39941eb79e415e08d800d08e40771f242fc08f41111f1c00e4dd404b68441c62390012236c00623740086818075238409a235c005237c007680403b0d5802363d800f0484014048c0229eac0090001130238800f010c11c0001135047811f01c1d5301bd28f041528d052524f01b1ead0769eab08f5e6d023d92a0d019280cf58ea080d36900e5a0504313a703f1a4307613a90335a450774c2e003124d0131e6b01f536700c5a0305858e800f52500065e6e014d36a007d25c0171e7a02053760081a12071d29a01b9eb801cd3b40071a50077925b0274d4a0028e6507ade790578236003423901dc7c90bf023d04447c70039375012da1107188e400488db00188dd0021a0601d48e102688d700148df001da0100ec356008d8f6003c1210050123008a7ab002400044c08e21f1401b010c11c0001135047811f01c1d5301bd28f041528d052524f01b1ead0769eab08f5e6d023d92a0cfd9280cf18ea080936900e5a0504313a703f1a4307613a90335a450774c2e003124d0131e6b01f536700c5a0305858e800f52500065e6e014d36a007d25c0171e7a02053760081a12071d29a01b9eb801cd3b40071a50077925b0274d4a0028e6507ade790578236003423901dc7c90bf023d04447c70039375012da1107188e400488db00188dd0021a0601d48e102688d700148df001da0100ec356008d8f6003c1210050123008a7ab,
0x106b524d06ac11f0021d4f01a1a500779a12071da0601d5a050431a0305843560008353000c121005012300888e200167ab0024351000400030bc0030bf07c8021023d0c6524b001c11c000011f055d29b02252510095a51029da0700f26910209d540169136000c8e200141210050123008800030bc353000c0074928312047000008f0003047c0e74d900324a8408a4a6c08949440257e08004695c0f069440a7681c03c0d480020d5c006755408b9a4408223880050484014048c02260880440d44001000113630bc003034011c0001250038811f0021a0601d4121005012300888e20014000755035700180000474007047c0e7492802c4a8408a4a6c08949440256800074695c0f069440a7681c03c0484014048c022608804423880050001f820d4c0040120d49034cd470304d450358d430300d4102fcd3f02f8d3b03507c6000cd3d047136b0041f89009c352000835701407c90bf0d4b001835100040004d9513608f000302ad13005f4d480120d3b0520d450e94d410e90d3f0e60d43037de6803cde6f013823900e8d47030c7b90ba47bb0458d3d04707c90bf136b0041f89009c35200083570140d4b001835100040004d951361f1823c000c11d44cc150754022b5ad00455f3c13a16100041a8000a161c09616440dc1634067162404f163c095162c0835b101515acc1245ae0126002008544dc00e164c001450c21744c006b9a4408230b801530ac09c7538154308c1345f3414c1a9c1fd1a7c1fc30b417a30a4179309c29d309421630842155f7c1587584232047800d4974087684c0bd7e500264dd80521eec0604dac0107e240a66818025494000c4da008c49300384d90032492802c1f2400b7e180a568080bb7e08063680002f30c4033048c0229eac0091abc0032388005352c0060000351000404835141043504103352417e34fc398350c0df79a00f379bc04e351c0c31f1c19d34ec05f4d9802d7e1006434f411c1ee42e908f431144c006b30b80153094216309c29d30b417a308c134308421530a4179758423230ac09c75381545f3414c1a7c1fc5f7c1584974087684c0bd7e500264dd8052492802c680002f1f2400b1eec0604da008c7e180a54d900327e080634dac0107e240a66818025494000c047800d352c0069eac00923880051abc003048c02230c403300011370d4400e0120d450410d41040cd4905f8d3f0e60d43037de6803cde6f0138d47030c7b90ba4d3d04707c704f023d0c45136022d13001acc2e0054c2d05e8c2905e5d6108c4c2501617de05306a10448c2b0270c2702c4c2302c069f0e99d5403417cc01f1d4e0178c21091011c000124c00e1a0202ecd3b017d36600b5f84019125d021da1302f5f940099376014924a00b1a0000bc7c9002c7bb01813680231f86029536400c9f82018d36b0041f890299a0600952500030d4b00188e20014c3100cc6af000c12100527ab002412300880000d4411e003419c0020085164c00145c0218450021444d01b944c811d44dc05a44c006b9a4408230b801530b412030a411f755408e30940585f4812b30ac09c309c0b176381857578184754822c75401275f3007c753805e0470000047c00c1a841d9308c13430841381a7c122492802c680002f493003868080bb49380fa6810162496809b684010d4a28088690013230c40331abc0030484014048c0229eac009238800500012500d4400c02606a904506a5044d7ce08add51047513305416b40114584001058702516b7072513406e5d520ef97d10030591037058d019c589013c58f025458b020d6b304916b8049800802145930005137016a6910208c2e0054c2b0270c2702c5d4e0550c2d0480c29047cc2505e17cd04ad13004ddd55055d7d3060d24e03e9a040588c2104e06a1076524c00e1a0202ecc2304d069f048924a00b1a0000bc6af000cc3100ce7ab00248e20014123008812100500004940351047c00c02606a90c6c6a50c686af000c0005f457cc1a8069e00301505ad004544c811d1610004754022b161c0965f3c1145b101511aa01391a94267450c2175f7c1587584232164c0019a440821abc003000125c4934c2f1a986a01a78590163858c1628588047c009002800d08f431108dc09e44c01371a7c1221ee43971eec396494400a08e42411f2400b34f40ce34ec0b379a00474eec1c34d90032492802c7f641e07e08063680002f0d400020d5c0080d4c0f0695808a7af80e54a800e704780069eac009238800560880440000d4b001802b63981a508f02fc492802c680002f4d900327e08063238800500007c90d4400b02818e9010423c00342370279ebe039536600b5f8401913bb070dfd90781e6a013124c00e1a0202ec7bb01813680231f8602947b90e5cd3b02cde68011d24a00b1a0000bd36400c9f82018c23901fde6e010136b0041f890299a060094350000835303c1a5602292a0039c357002011e001982201108e200140004944d4b1f2000a05597ce,
0x4000048c0220484014047c00204740010000000061dda4001182201112a100040000474001039d82201112a10004000047c00202288e20015a5700040004a8400103c03520004000695c00100083510004357000c0000d48001011811c000129a06bd250038924b02b811f0021a500779a0601d5a0100ecc2f000c121005012300888e200140000d5c0030dfcc3100ccc2f000c00076900040479134010dd5301bc11c000113102c929a06bd25c0a1d250038924f]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 14 c_P (by decide +kernel)

def R0 : ℕ → Bool := fun _ => true
def R1 : ℕ → Bool := fun r => R0 r && r.testBit 2
def R2 : ℕ → Bool := fun r => R1 r && r.testBit 4
def R3 : ℕ → Bool := fun r => R2 r && r.testBit 6

set_option maxRecDepth 100000 in
theorem rows_ok : ∀ r ∈ rows, R3 r = true := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (9924902358623851528661599985318983543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
    8 ≤ t := by
  rintro t ⟨C0, hC0, hs0, hev0⟩
  have e0 : ∀ r, R0 r = true → C0.eval (xr 7 r) = rowFun 7 fn r :=
    fun r _ => hev0 (fun i => r.testBit i)
  have hs : C0.gates.length ≤ t := hs0
  obtain ⟨C1, hC1, hs1, e1⟩ := elim_step 7 2 (by decide) (rowFun 7 fn) R0 60 56 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) C0 hC0 e0
  obtain ⟨C2, hC2, hs2, e2⟩ := elim_step 7 4 (by decide) (rowFun 7 fn) R1 60 44 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) C1 hC1 e1
  obtain ⟨C3, hC3, hs3, e3⟩ := elim_step 7 6 (by decide) (rowFun 7 fn) R2 93 29 20
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) C2 hC2 e2
  by_contra hlt
  exact unsat (sat_of_rows 7 4 (rowFun 7 fn) rows (by decide) C3 hC3 (by omega)
    (fun r hr => e3 r (rows_ok r hr)))

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [0, 1], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [0, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [2, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [5, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [3, 10], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [9, 11], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [7, 12], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [13]] 14

set_option maxRecDepth 100000 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 8 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩

end PEqualNP.Outside.V_meta_94029__k8

theorem PEqualNP.Outside.V_meta_94029__k8 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (9924902358623851528661599985318983543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (9924902358623851528661599985318983543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94029__k8.upper, PEqualNP.Outside.V_meta_94029__k8.lower⟩
