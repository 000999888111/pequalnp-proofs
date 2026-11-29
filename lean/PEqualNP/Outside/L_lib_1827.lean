import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1827_aux

open Classical
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover

section CircuitWires

def evalGate (g : Gate) (w : List Bool) : Bool :=
  g.op.eval (g.inputs.map (fun i => w.getD i false))

lemma wires_append_gate (gs : List Gate) (g : Gate) (o : Nat) (inp : List Bool) :
    (Circuit.mk (gs ++ [g]) o).wires inp =
      (Circuit.mk gs o).wires inp ++ [evalGate g ((Circuit.mk gs o).wires inp)] := by
  simp [Circuit.wires, evalGate, List.foldl_append]

lemma wires_length (C : Circuit) (inp : List Bool) :
    (C.wires inp).length = inp.length + C.gates.length := by
  rcases C with ⟨gs, o⟩
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih =>
    rw [wires_append_gate gs g o inp, List.length_append, ih]
    simp; omega

lemma wires_take_prefix (gs1 gs2 : List Gate) (o : Nat) (inp : List Bool) (w : Nat)
    (hw : w < inp.length + gs1.length) :
    ((Circuit.mk (gs1 ++ gs2) o).wires inp).getD w false =
      ((Circuit.mk gs1 o).wires inp).getD w false := by
  induction gs2 using List.reverseRecOn with
  | nil => simp
  | append_singleton gs2 g ih =>
    rw [← List.append_assoc, wires_append_gate]
    have hlen : w < ((Circuit.mk (gs1 ++ gs2) o).wires inp).length := by
      rw [wires_length]; simp; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]
    simpa [List.getD_eq_getElem?_getD] using ih

lemma wires_getD_input (C : Circuit) (inp : List Bool) (w : Nat) (hw : w < inp.length) :
    (C.wires inp).getD w false = inp.getD w false := by
  rcases C with ⟨gs, o⟩
  have h := wires_take_prefix [] gs o inp w (by simpa using hw)
  simpa [Circuit.wires] using h

lemma wires_getD_gate (C : Circuit) (inp : List Bool) (j : Nat) (hj : j < C.gates.length)
    (hrb : ∀ i ∈ (gateAt C j).inputs, i < inp.length + j) :
    (C.wires inp).getD (inp.length + j) false =
      evalGate (gateAt C j) (C.wires inp) := by
  rcases C with ⟨gs, o⟩
  have hsplit : gs = gs.take j ++ [gs[j]] ++ gs.drop (j + 1) := by
    have h1 := (List.take_append_drop j gs).symm
    have h2 : gs.drop j = gs[j] :: gs.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [h2] at h1
    simpa [List.append_assoc] using h1
  have htake_len : (gs.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
  have hgate : gateAt ⟨gs, o⟩ j = gs[j] := by
    simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  have h1 : ((Circuit.mk gs o).wires inp).getD (inp.length + j) false =
      ((Circuit.mk (gs.take j ++ [gs[j]]) o).wires inp).getD (inp.length + j) false := by
    have hp := wires_take_prefix (gs.take j ++ [gs[j]]) (gs.drop (j + 1)) o inp (inp.length + j)
      (by simp [htake_len]; omega)
    conv_lhs => rw [hsplit]
    exact hp
  rw [h1, wires_append_gate]
  have hlen : ((Circuit.mk (gs.take j) o).wires inp).length = inp.length + j := by
    rw [wires_length, htake_len]
  have hget : (((Circuit.mk (gs.take j) o).wires inp) ++
      [evalGate gs[j] ((Circuit.mk (gs.take j) o).wires inp)]).getD (inp.length + j) false =
      evalGate gs[j] ((Circuit.mk (gs.take j) o).wires inp) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hlen), hlen]
  rw [hget, hgate]
  have hinp_eq : ∀ i ∈ gs[j].inputs,
      ((Circuit.mk (gs.take j) o).wires inp).getD i false =
        ((Circuit.mk gs o).wires inp).getD i false := by
    intro i hi
    have hilt : i < inp.length + j := hrb i (hgate ▸ hi)
    have hp := wires_take_prefix (gs.take j) (gs.drop j) o inp i (by rw [htake_len]; exact hilt)
    conv_rhs => rw [← List.take_append_drop j gs]
    exact hp.symm
  unfold evalGate
  congr 1
  apply List.map_congr_left
  intro i hi
  exact hinp_eq i hi

def wireSupp (n : Nat) (C : Circuit) (w : Nat) : Finset (Fin (2 * n)) :=
  Finset.univ.filter (fun l : Fin (2 * n) =>
    (C.wires (List.ofFn (fun h : Fin (2 * n) => decide (h = l)))).getD w false = true)

lemma wireSupp_input (n : Nat) (C : Circuit) (w : Nat) (hw : w < 2 * n) :
    wireSupp n C w = {⟨w, hw⟩} := by
  ext l
  simp only [wireSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  have hlen : (List.ofFn (fun h : Fin (2 * n) => decide (h = l))).length = 2 * n := by simp
  rw [wires_getD_input C _ w (by rw [hlen]; exact hw)]
  simp [List.getD_eq_getElem?_getD, hw, Fin.ext_iff, eq_comm]

lemma wireSupp_or_gate (n : Nat) (C : Circuit) (j : Nat) (hj : j < C.gates.length)
    (hrb : ReadsBack (2 * n) C)
    (a b : Nat) (hg : gateAt C j = ⟨GateOp.or, [a, b]⟩) :
    wireSupp n C (2 * n + j) = wireSupp n C a ∪ wireSupp n C b := by
  ext l
  simp only [wireSupp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  have hlen : (List.ofFn (fun h : Fin (2 * n) => decide (h = l))).length = 2 * n := by simp
  have hw := wires_getD_gate C (List.ofFn (fun h : Fin (2 * n) => decide (h = l))) j hj
    (fun i hi => by rw [hlen]; exact hrb j hj i hi)
  rw [hlen] at hw
  rw [hw, hg]
  simp [evalGate, GateOp.eval]

end CircuitWires

section UpperBound

structure Dag (n : Nat) where
  gates : List (Nat × Nat)
  lvls : List Nat
  hlen : lvls.length = gates.length
  hrb : ∀ j (hj : j < gates.length), (gates[j]).1 < 2 * n + j ∧ (gates[j]).2 < 2 * n + j
  hlvl : ∀ j (hj : j < gates.length),
    (if (gates[j]).1 < 2 * n then 0 else lvls.getD ((gates[j]).1 - 2 * n) 0) < lvls.getD j 0 ∧
    (if (gates[j]).2 < 2 * n then 0 else lvls.getD ((gates[j]).2 - 2 * n) 0) < lvls.getD j 0

def Dag.size {n : Nat} (d : Dag n) : Nat := d.gates.length

def Dag.lvl {n : Nat} (d : Dag n) (w : Nat) : Nat :=
  if w < 2 * n then 0 else d.lvls.getD (w - 2 * n) 0

def Dag.toCircuit {n : Nat} (d : Dag n) : Circuit :=
  ⟨d.gates.map (fun p => ⟨GateOp.or, [p.1, p.2]⟩), 0⟩

def Dag.supp {n : Nat} (d : Dag n) (w : Nat) : Finset (Fin (2 * n)) :=
  wireSupp n d.toCircuit w

def Dag.empty (n : Nat) : Dag n where
  gates := []
  lvls := []
  hlen := rfl
  hrb := fun _ hj => by simp at hj
  hlvl := fun _ hj => by simp at hj

lemma Dag.toCircuit_size {n : Nat} (d : Dag n) : d.toCircuit.size = d.size := by
  simp [Dag.toCircuit, Dag.size, Circuit.size]

lemma Dag.toCircuit_readsBack {n : Nat} (d : Dag n) : ReadsBack (2 * n) d.toCircuit := by
  intro j hj i hi
  simp only [Dag.toCircuit, List.length_map] at hj
  have hgat : gateAt d.toCircuit j = ⟨GateOp.or, [(d.gates[j]).1, (d.gates[j]).2]⟩ := by
    simp [gateAt, Dag.toCircuit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, hj]
  rw [hgat] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · exact (d.hrb j hj).1
  · exact (d.hrb j hj).2

lemma Dag.toCircuit_allOr {n : Nat} (d : Dag n) :
    ∀ g ∈ d.toCircuit.gates, g.op = GateOp.or ∧ g.inputs.length = 2 := by
  intro g hg
  simp only [Dag.toCircuit, List.mem_map] at hg
  rcases hg with ⟨p, _, rfl⟩
  simp

lemma Dag.toCircuit_shallow {n : Nat} (d : Dag n) (h : Nat)
    (hbound : ∀ j < d.size, d.lvl (2 * n + j) ≤ h) :
    ∃ level : Nat → Nat, (∀ w < 2 * n, level w = 0) ∧
      ∀ j < d.toCircuit.size, level (2 * n + j) ≤ h ∧
        ∀ w ∈ (gateAt d.toCircuit j).inputs, level w < level (2 * n + j) := by
  refine ⟨d.lvl, fun w hw => by simp [Dag.lvl, hw], ?_⟩
  intro j hj
  rw [d.toCircuit_size] at hj
  refine ⟨hbound j hj, ?_⟩
  have hjg : j < d.gates.length := hj
  have hgat : gateAt d.toCircuit j = ⟨GateOp.or, [(d.gates[j]).1, (d.gates[j]).2]⟩ := by
    simp [gateAt, Dag.toCircuit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, hjg]
  rw [hgat]
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  have hlv := d.hlvl j hj
  have hdj : d.lvl (2 * n + j) = d.lvls.getD j 0 := by
    simp [Dag.lvl]
  rw [hdj]
  rcases hw with rfl | rfl
  · exact hlv.1
  · exact hlv.2

def DagExt {n : Nat} (d d' : Dag n) : Prop :=
  (∃ sg, d'.gates = d.gates ++ sg) ∧ (∃ sl, d'.lvls = d.lvls ++ sl)

lemma dagExt_refl {n : Nat} (d : Dag n) : DagExt d d :=
  ⟨⟨[], (List.append_nil _).symm⟩, ⟨[], (List.append_nil _).symm⟩⟩

lemma dagExt_trans {n : Nat} {d1 d2 d3 : Dag n} (h1 : DagExt d1 d2) (h2 : DagExt d2 d3) :
    DagExt d1 d3 := by
  rcases h1 with ⟨⟨g1, hg1⟩, ⟨l1, hl1⟩⟩
  rcases h2 with ⟨⟨g2, hg2⟩, ⟨l2, hl2⟩⟩
  exact ⟨⟨g1 ++ g2, by rw [hg2, hg1, List.append_assoc]⟩,
    ⟨l1 ++ l2, by rw [hl2, hl1, List.append_assoc]⟩⟩

lemma dagExt_size_le {n : Nat} {d d' : Dag n} (h : DagExt d d') : d.size ≤ d'.size := by
  rcases h.1 with ⟨sg, hsg⟩
  simp [Dag.size, hsg]

lemma dagExt_lvl {n : Nat} {d d' : Dag n} (h : DagExt d d') {w : Nat} (hw : w < 2 * n + d.size) :
    d'.lvl w = d.lvl w := by
  rcases h.2 with ⟨sl, hsl⟩
  by_cases hlt : w < 2 * n
  · simp [Dag.lvl, hlt]
  · simp only [Dag.lvl, hlt, ↓reduceIte, hsl]
    have hidx : w - 2 * n < d.lvls.length := by rw [d.hlen]; unfold Dag.size at hw; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx]

lemma dagExt_supp {n : Nat} {d d' : Dag n} (h : DagExt d d') {w : Nat} (hw : w < 2 * n + d.size) :
    d'.supp w = d.supp w := by
  rcases h.1 with ⟨sg, hsg⟩
  ext l
  simp only [Dag.supp, wireSupp, Finset.mem_filter, Finset.mem_univ, true_and]
  have hmap : d'.toCircuit = Circuit.mk (d.toCircuit.gates ++ sg.map (fun p => ⟨GateOp.or, [p.1, p.2]⟩)) 0 := by
    simp [Dag.toCircuit, hsg]
  rw [hmap]
  have hlen : (List.ofFn (fun h : Fin (2 * n) => decide (h = l))).length = 2 * n := by simp
  have hpre := wires_take_prefix d.toCircuit.gates (sg.map (fun p => ⟨GateOp.or, [p.1, p.2]⟩)) 0
    (List.ofFn (fun h : Fin (2 * n) => decide (h = l))) w
    (by rw [hlen]; simpa [Dag.toCircuit, Dag.size] using hw)
  rw [hpre]
  rfl

def Dag.addOr {n : Nat} (d : Dag n) (a b : Nat)
    (ha : a < 2 * n + d.size) (hb : b < 2 * n + d.size) : Dag n where
  gates := d.gates ++ [(a, b)]
  lvls := d.lvls ++ [max (d.lvl a) (d.lvl b) + 1]
  hlen := by simp [d.hlen]
  hrb := by
    intro j hj
    rw [List.length_append] at hj; simp at hj
    by_cases hlt : j < d.gates.length
    · simp only [List.getElem_append_left hlt]
      exact d.hrb j hlt
    · have hjeq : j = d.gates.length := by omega
      subst hjeq
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
      exact ⟨ha, hb⟩
  hlvl := by
    intro j hj
    rw [List.length_append] at hj; simp at hj
    by_cases hlt : j < d.gates.length
    · simp only [List.getElem_append_left hlt]
      have hrbj := d.hrb j hlt
      have hlj := d.hlvl j hlt
      have hgetj : (d.lvls ++ [max (d.lvl a) (d.lvl b) + 1]).getD j 0 = d.lvls.getD j 0 := by
        have hjl : j < d.lvls.length := by rw [d.hlen]; exact hlt
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hjl]
      rw [hgetj]
      constructor
      · by_cases h1 : (d.gates[j]).1 < 2 * n
        · simp only [h1, ↓reduceIte]; simpa [h1] using hlj.1
        · simp only [h1, ↓reduceIte]
          have hi : (d.gates[j]).1 - 2 * n < d.lvls.length := by rw [d.hlen]; omega
          rw [show (d.lvls ++ [max (d.lvl a) (d.lvl b) + 1]).getD ((d.gates[j]).1 - 2 * n) 0 =
              d.lvls.getD ((d.gates[j]).1 - 2 * n) 0 by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]]
          simpa [h1] using hlj.1
      · by_cases h2 : (d.gates[j]).2 < 2 * n
        · simp only [h2, ↓reduceIte]; simpa [h2] using hlj.2
        · simp only [h2, ↓reduceIte]
          have hi : (d.gates[j]).2 - 2 * n < d.lvls.length := by rw [d.hlen]; omega
          rw [show (d.lvls ++ [max (d.lvl a) (d.lvl b) + 1]).getD ((d.gates[j]).2 - 2 * n) 0 =
              d.lvls.getD ((d.gates[j]).2 - 2 * n) 0 by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]]
          simpa [h2] using hlj.2
    · have hjeq : j = d.gates.length := by omega
      subst hjeq
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
      have hgetj : (d.lvls ++ [max (d.lvl a) (d.lvl b) + 1]).getD d.gates.length 0 =
          max (d.lvl a) (d.lvl b) + 1 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq d.hlen.symm), d.hlen]
      rw [hgetj]
      have hlva : (if a < 2 * n then 0 else (d.lvls ++ [max (d.lvl a) (d.lvl b) + 1]).getD (a - 2 * n) 0) =
          d.lvl a := by
        by_cases h1 : a < 2 * n
        · simp [Dag.lvl, h1]
        · simp only [Dag.lvl, h1, ↓reduceIte]
          have hi : a - 2 * n < d.lvls.length := by rw [d.hlen]; unfold Dag.size at ha; omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      have hlvb : (if b < 2 * n then 0 else (d.lvls ++ [max (d.lvl a) (d.lvl b) + 1]).getD (b - 2 * n) 0) =
          d.lvl b := by
        by_cases h2 : b < 2 * n
        · simp [Dag.lvl, h2]
        · simp only [Dag.lvl, h2, ↓reduceIte]
          have hi : b - 2 * n < d.lvls.length := by rw [d.hlen]; unfold Dag.size at hb; omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      rw [hlva, hlvb]
      omega

lemma dag_addOr_props {n : Nat} (d : Dag n) (a b : Nat)
    (ha : a < 2 * n + d.size) (hb : b < 2 * n + d.size) :
    let d' := d.addOr a b ha hb
    let w := 2 * n + d.size
    DagExt d d' ∧ d'.size = d.size + 1 ∧ w < 2 * n + d'.size ∧
    d'.lvl w = max (d.lvl a) (d.lvl b) + 1 ∧
    d'.supp w = d.supp a ∪ d.supp b := by
  intro d' w
  have hext : DagExt d d' := ⟨⟨[(a, b)], rfl⟩, ⟨[max (d.lvl a) (d.lvl b) + 1], rfl⟩⟩
  have hsz : d'.size = d.size + 1 := by simp [d', Dag.addOr, Dag.size]
  have hwlt : w < 2 * n + d'.size := by omega
  have hlvl : d'.lvl w = max (d.lvl a) (d.lvl b) + 1 := by
    simp [d', w, Dag.addOr, Dag.lvl, Dag.size, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (le_of_eq d.hlen.symm), d.hlen]
  have hsupp : d'.supp w = d.supp a ∪ d.supp b := by
    unfold Dag.supp
    have hlt : d.size < d'.toCircuit.gates.length := by
      simp [d', Dag.toCircuit, Dag.addOr, Dag.size]
    have hgat : gateAt d'.toCircuit d.size = ⟨GateOp.or, [a, b]⟩ := by
      simp [gateAt, d', Dag.toCircuit, Dag.addOr, Dag.size, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (le_refl _)]
    have hwo := wireSupp_or_gate n d'.toCircuit d.size hlt d'.toCircuit_readsBack a b hgat
    rw [hwo]
    change d'.supp a ∪ d'.supp b = d.supp a ∪ d.supp b
    rw [dagExt_supp hext ha, dagExt_supp hext hb]
  exact ⟨hext, hsz, hwlt, hlvl, hsupp⟩

lemma addOrBatch {n : Nat} :
    ∀ (m : Nat) (d : Dag n) (as bs : Fin m → Nat) (M : Nat),
      (∀ i, as i < 2 * n + d.size ∧ bs i < 2 * n + d.size ∧
        max (d.lvl (as i)) (d.lvl (bs i)) + 1 ≤ M) →
      ∃ (d' : Dag n) (ws : Fin m → Nat),
        DagExt d d' ∧ d'.size = d.size + m ∧
        (∀ j, d.size ≤ j → j < d'.size → d'.lvl (2 * n + j) ≤ M) ∧
        (∀ i, ws i < 2 * n + d'.size ∧
          d'.lvl (ws i) = max (d.lvl (as i)) (d.lvl (bs i)) + 1 ∧
          d'.supp (ws i) = d.supp (as i) ∪ d.supp (bs i)) := by
  intro m
  induction m with
  | zero =>
    intro d _ _ _ _
    exact ⟨d, Fin.elim0, dagExt_refl d, rfl, fun _ h1 h2 => by omega, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro d as bs M hbd
    obtain ⟨d1, ws1, hext1, hsz1, hnew1, h1⟩ := ih d (fun i => as i.castSucc) (fun i => bs i.castSucc) M
      (fun i => hbd i.castSucc)
    have hlast := hbd (Fin.last m)
    have hle1 : d.size ≤ d1.size := dagExt_size_le hext1
    have ha1 : as (Fin.last m) < 2 * n + d1.size := by omega
    have hb1 : bs (Fin.last m) < 2 * n + d1.size := by omega
    let d2 := d1.addOr (as (Fin.last m)) (bs (Fin.last m)) ha1 hb1
    have hp2 := dag_addOr_props d1 (as (Fin.last m)) (bs (Fin.last m)) ha1 hb1
    have hext2 : DagExt d1 d2 := hp2.1
    have hsz2 : d2.size = d1.size + 1 := hp2.2.1
    have hwlt2 : 2 * n + d1.size < 2 * n + d2.size := hp2.2.2.1
    have hlvl2 : d2.lvl (2 * n + d1.size) = max (d1.lvl (as (Fin.last m))) (d1.lvl (bs (Fin.last m))) + 1 := hp2.2.2.2.1
    have hsupp2 : d2.supp (2 * n + d1.size) = d1.supp (as (Fin.last m)) ∪ d1.supp (bs (Fin.last m)) := hp2.2.2.2.2
    refine ⟨d2, Fin.snoc ws1 (2 * n + d1.size), dagExt_trans hext1 hext2, by omega, ?_, ?_⟩
    · intro j hj1 hj2
      by_cases hlt : j < d1.size
      · rw [dagExt_lvl hext2 (by omega)]
        exact hnew1 j hj1 hlt
      · have hjeq : j = d1.size := by omega
        subst hjeq
        rw [hlvl2, dagExt_lvl hext1 hlast.1, dagExt_lvl hext1 hlast.2.1]
        exact hlast.2.2
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.snoc_last]
        refine ⟨hwlt2, ?_, ?_⟩
        · rw [hlvl2, dagExt_lvl hext1 hlast.1, dagExt_lvl hext1 hlast.2.1]
        · rw [hsupp2, dagExt_supp hext1 hlast.1, dagExt_supp hext1 hlast.2.1]
      · intro j
        simp only [Fin.snoc_castSucc]
        have hj := h1 j
        have hle2 : d1.size ≤ d2.size := dagExt_size_le hext2
        refine ⟨by omega, ?_, ?_⟩
        · rw [dagExt_lvl hext2 hj.1]; exact hj.2.1
        · rw [dagExt_supp hext2 hj.1]; exact hj.2.2

lemma build_P0_P1 (n : Nat) :
    ∀ k : Nat,
      (∀ (d : Dag n) (xs : Fin (2 ^ k) → Nat) (L : Nat),
        (∀ i, xs i < 2 * n + d.size ∧ d.lvl (xs i) ≤ L) →
        ∃ (d' : Dag n) (ys : Fin (2 ^ k) → Nat),
          DagExt d d' ∧ d'.size ≤ d.size + 4 * 2 ^ k ∧
          (∀ j, d.size ≤ j → j < d'.size → d'.lvl (2 * n + j) ≤ L + k) ∧
          (∀ i, ys i < 2 * n + d'.size ∧ d'.lvl (ys i) ≤ L + k ∧
            d'.supp (ys i) = Finset.biUnion (Finset.univ.filter (fun j : Fin (2 ^ k) => j ≤ i)) (fun j => d.supp (xs j)))) ∧
      (∀ (d : Dag n) (xs : Fin (2 ^ k) → Nat) (L : Nat),
        (∀ i, xs i < 2 * n + d.size ∧ d.lvl (xs i) ≤ L) →
        ∃ (d' : Dag n) (ys : Fin (2 ^ k) → Nat),
          DagExt d d' ∧ d'.size ≤ d.size + 3 * 2 ^ k ∧
          (∀ j, d.size ≤ j → j < d'.size → d'.lvl (2 * n + j) ≤ L + k + 1) ∧
          (∀ i, ys i < 2 * n + d'.size ∧ d'.lvl (ys i) ≤ L + k + 1 ∧
            d'.supp (ys i) = Finset.biUnion (Finset.univ.filter (fun j : Fin (2 ^ k) => j ≤ i)) (fun j => d.supp (xs j))) ∧
          d'.lvl (ys ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) (by omega)⟩) ≤ L + k) := by
  intro k
  induction k with
  | zero =>
    constructor
    · intro d xs L hxs
      refine ⟨d, xs, dagExt_refl d, by omega, fun _ h1 h2 => by omega, fun i => ?_⟩
      refine ⟨(hxs i).1, by have := (hxs i).2; omega, ?_⟩
      ext l
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hl; exact ⟨i, le_refl i, hl⟩
      · rintro ⟨j, _, hj⟩
        have hij : j = i := Fin.ext (by have := j.isLt; have := i.isLt; omega)
        rwa [← hij]
    · intro d xs L hxs
      refine ⟨d, xs, dagExt_refl d, by omega, fun _ h1 h2 => by omega, fun i => ?_,
        by have := (hxs ⟨0, by omega⟩).2; simpa using this⟩
      refine ⟨(hxs i).1, by have := (hxs i).2; omega, ?_⟩
      ext l
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hl; exact ⟨i, le_refl i, hl⟩
      · rintro ⟨j, _, hj⟩
        have hij : j = i := Fin.ext (by have := j.isLt; have := i.isLt; omega)
        rwa [← hij]
  | succ k ih =>
    obtain ⟨ih0, ih1⟩ := ih
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have h2pos : 0 < 2 ^ k := Nat.two_pow_pos k
    constructor
    · intro d xs L hxs
      let xsL : Fin (2 ^ k) → Nat := fun i => xs ⟨i.val, by have := i.isLt; omega⟩
      let xsR : Fin (2 ^ k) → Nat := fun i => xs ⟨2 ^ k + i.val, by have := i.isLt; omega⟩
      obtain ⟨d1, ysL, hext1, hsz1, hnew1, h1, htot1⟩ := ih1 d xsL L (fun i => hxs ⟨i.val, by have := i.isLt; omega⟩)
      have hle1 : d.size ≤ d1.size := dagExt_size_le hext1
      obtain ⟨d2, ysR, hext2, hsz2, hnew2, h2⟩ := ih0 d1 xsR L (fun i => by
        have h := hxs ⟨2 ^ k + i.val, by have := i.isLt; omega⟩
        dsimp only [xsR]
        exact ⟨by omega, by rw [dagExt_lvl hext1 h.1]; exact h.2⟩)
      have hle2 : d1.size ≤ d2.size := dagExt_size_le hext2
      let tL : Nat := ysL ⟨2 ^ k - 1, Nat.sub_lt h2pos (by omega)⟩
      have htL_lt1 : tL < 2 * n + d1.size := (h1 ⟨2 ^ k - 1, _⟩).1
      have htL_lt2 : tL < 2 * n + d2.size := by omega
      obtain ⟨d3, ysR', hext3, hsz3, hnew3, h3⟩ := addOrBatch (2 ^ k) d2 (fun _ => tL) ysR (L + k + 1)
        (fun i => ⟨htL_lt2, (h2 i).1, by
          rw [dagExt_lvl hext2 htL_lt1]
          have := (h2 i).2.1
          dsimp only [tL]
          omega⟩)
      have hle3 : d2.size ≤ d3.size := dagExt_size_le hext3
      let ys : Fin (2 ^ (k + 1)) → Nat := fun i =>
        if hi : i.val < 2 ^ k then ysL ⟨i.val, hi⟩ else ysR' ⟨i.val - 2 ^ k, by have := i.isLt; omega⟩
      refine ⟨d3, ys, dagExt_trans (dagExt_trans hext1 hext2) hext3, by omega, ?_, ?_⟩
      · intro j hj1 hj2
        by_cases hj_1 : j < d1.size
        · rw [dagExt_lvl (dagExt_trans hext2 hext3) (by omega)]
          have := hnew1 j hj1 hj_1; omega
        · by_cases hj_2 : j < d2.size
          · rw [dagExt_lvl hext3 (by omega)]
            have := hnew2 j (by omega) hj_2; omega
          · have := hnew3 j (by omega) hj2; omega
      · intro i
        by_cases hi : i.val < 2 ^ k
        · simp only [ys, dif_pos hi]
          have h1i := h1 ⟨i.val, hi⟩
          have hext13 : DagExt d1 d3 := dagExt_trans hext2 hext3
          refine ⟨by omega, ?_, ?_⟩
          · rw [dagExt_lvl hext13 h1i.1]; exact h1i.2.1
          · rw [dagExt_supp hext13 h1i.1, h1i.2.2]
            ext l
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨j, hjle, hl⟩
              exact ⟨⟨j.val, by have := j.isLt; omega⟩, by exact hjle, hl⟩
            · rintro ⟨j, hjle, hl⟩
              have hjlt : j.val < 2 ^ k := lt_of_le_of_lt hjle hi
              exact ⟨⟨j.val, hjlt⟩, hjle, hl⟩
        · simp only [ys, dif_neg hi]
          have hi_sub : i.val - 2 ^ k < 2 ^ k := by have := i.isLt; omega
          have h3i := h3 ⟨i.val - 2 ^ k, hi_sub⟩
          have h2i := h2 ⟨i.val - 2 ^ k, hi_sub⟩
          refine ⟨h3i.1, ?_, ?_⟩
          · rw [h3i.2.1, dagExt_lvl hext2 htL_lt1]
            have := h2i.2.1
            dsimp only [tL]
            omega
          · rw [h3i.2.2, dagExt_supp hext2 htL_lt1, (h1 ⟨2 ^ k - 1, _⟩).2.2, h2i.2.2]
            ext l
            simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro (⟨j, _, hl⟩ | ⟨j, hjle, hl⟩)
              · exact ⟨⟨j.val, by have := j.isLt; omega⟩, by simp only [Fin.le_def]; have := j.isLt; omega, hl⟩
              · have hle_j : 2 ^ k + j.val ≤ i.val := by
                  have : j.val ≤ i.val - 2 ^ k := hjle
                  omega
                have hxs_lt : (xsR j) < 2 * n + d.size := (hxs ⟨2 ^ k + j.val, by have := j.isLt; omega⟩).1
                rw [dagExt_supp hext1 hxs_lt] at hl
                exact ⟨⟨2 ^ k + j.val, by have := j.isLt; omega⟩, hle_j, hl⟩
            · rintro ⟨j, hjle, hl⟩
              by_cases hj : j.val < 2 ^ k
              · left
                exact ⟨⟨j.val, hj⟩, by simp only [Fin.le_def]; omega, hl⟩
              · right
                have hxs_lt : xs j < 2 * n + d.size := (hxs j).1
                have hj_sub : j.val - 2 ^ k < 2 ^ k := by have := j.isLt; omega
                refine ⟨⟨j.val - 2 ^ k, hj_sub⟩, by simp only [Fin.le_def]; have : j.val ≤ i.val := hjle; omega, ?_⟩
                have heq_j : xsR ⟨j.val - 2 ^ k, hj_sub⟩ = xs j := by
                  dsimp only [xsR]; congr 1; apply Fin.ext; dsimp only; omega
                rw [heq_j, dagExt_supp hext1 hxs_lt]
                exact hl
    · intro d xs L hxs
      let as : Fin (2 ^ k) → Nat := fun t => xs ⟨2 * t.val, by have := t.isLt; omega⟩
      let bs : Fin (2 ^ k) → Nat := fun t => xs ⟨2 * t.val + 1, by have := t.isLt; omega⟩
      obtain ⟨d1, qs, hext1, hsz1, hnew1, h1⟩ := addOrBatch (2 ^ k) d as bs (L + 1)
        (fun t => ⟨(hxs ⟨2 * t.val, by have := t.isLt; omega⟩).1, (hxs ⟨2 * t.val + 1, by have := t.isLt; omega⟩).1,
          by
            dsimp only [as, bs]
            have := (hxs ⟨2 * t.val, by have := t.isLt; omega⟩).2
            have := (hxs ⟨2 * t.val + 1, by have := t.isLt; omega⟩).2
            omega⟩)
      have hle1 : d.size ≤ d1.size := dagExt_size_le hext1
      obtain ⟨d2, Qs, hext2, hsz2, hnew2, h2⟩ := ih0 d1 qs (L + 1) (fun t => by
        have ht := h1 t
        have ha := (hxs ⟨2 * t.val, by have := t.isLt; omega⟩).2
        have hb := (hxs ⟨2 * t.val + 1, by have := t.isLt; omega⟩).2
        exact ⟨ht.1, by rw [ht.2.1]; dsimp only [as, bs]; omega⟩)
      have hle2 : d1.size ≤ d2.size := dagExt_size_le hext2
      have hext02 : DagExt d d2 := dagExt_trans hext1 hext2
      let oA : Fin (2 ^ k - 1) → Nat := fun t => Qs ⟨t.val, by have := t.isLt; omega⟩
      let oB : Fin (2 ^ k - 1) → Nat := fun t => xs ⟨2 * t.val + 2, by have := t.isLt; omega⟩
      obtain ⟨d3, odds, hext3, hsz3, hnew3, h3⟩ := addOrBatch (2 ^ k - 1) d2 oA oB (L + k + 2) (fun t => by
        have htQ := (h2 ⟨t.val, by have := t.isLt; omega⟩).1
        have htx := (hxs ⟨2 * t.val + 2, by have := t.isLt; omega⟩).1
        have hlQ := (h2 ⟨t.val, by have := t.isLt; omega⟩).2.1
        have hlx := (hxs ⟨2 * t.val + 2, by have := t.isLt; omega⟩).2
        dsimp only [oA, oB]
        refine ⟨htQ, by omega, ?_⟩
        rw [dagExt_lvl hext02 htx]
        omega)
      have hle3 : d2.size ≤ d3.size := dagExt_size_le hext3
      have hext03 : DagExt d d3 := dagExt_trans hext02 hext3
      let ys : Fin (2 ^ (k + 1)) → Nat := fun i =>
        if hi0 : i.val = 0 then xs ⟨0, by omega⟩
        else if hi1 : i.val % 2 = 1 then Qs ⟨i.val / 2, by have := i.isLt; omega⟩
        else odds ⟨i.val / 2 - 1, by have := i.isLt; omega⟩
      refine ⟨d3, ys, hext03, by omega, ?_, ?_, ?_⟩
      · intro j hj1 hj2
        by_cases hj_1 : j < d1.size
        · rw [dagExt_lvl (dagExt_trans hext2 hext3) (by omega)]
          have := hnew1 j hj1 hj_1; omega
        · by_cases hj_2 : j < d2.size
          · rw [dagExt_lvl hext3 (by omega)]
            have := hnew2 j (by omega) hj_2; omega
          · have := hnew3 j (by omega) hj2; omega
      · intro i
        by_cases hi0 : i.val = 0
        · simp only [ys, dif_pos hi0]
          have hx0 := hxs ⟨0, by omega⟩
          refine ⟨by omega, ?_, ?_⟩
          · rw [dagExt_lvl hext03 hx0.1]; omega
          · rw [dagExt_supp hext03 hx0.1]
            ext l
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hl
              have hi_eq : (⟨0, by omega⟩ : Fin (2 ^ (k + 1))) = i := Fin.ext hi0.symm
              exact ⟨i, le_refl i, hi_eq ▸ hl⟩
            · rintro ⟨j, hjle, hl⟩
              have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by
                have hle : j.val ≤ i.val := hjle
                dsimp only; omega)
              rwa [← hj0]
        · by_cases hi1 : i.val % 2 = 1
          · simp only [ys, dif_neg hi0, dif_pos hi1]
            have hi_div : i.val / 2 < 2 ^ k := by have := i.isLt; omega
            have h2i := h2 ⟨i.val / 2, hi_div⟩
            refine ⟨by omega, ?_, ?_⟩
            · rw [dagExt_lvl hext3 h2i.1]; have := h2i.2.1; omega
            · rw [dagExt_supp hext3 h2i.1, h2i.2.2]
              ext l
              simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨t, htle, hl⟩
                rw [(h1 t).2.2] at hl
                rcases Finset.mem_union.mp hl with hl1 | hl2
                · exact ⟨⟨2 * t.val, by have := t.isLt; omega⟩, by simp only [Fin.le_def]; have : t.val ≤ i.val / 2 := htle; omega, hl1⟩
                · exact ⟨⟨2 * t.val + 1, by have := t.isLt; omega⟩, by simp only [Fin.le_def]; have : t.val ≤ i.val / 2 := htle; omega, hl2⟩
              · rintro ⟨j, hjle, hl⟩
                have hj_div : j.val / 2 < 2 ^ k := by have := j.isLt; omega
                refine ⟨⟨j.val / 2, hj_div⟩, by simp only [Fin.le_def]; have : j.val ≤ i.val := hjle; omega, ?_⟩
                rw [(h1 ⟨j.val / 2, hj_div⟩).2.2, Finset.mem_union]
                by_cases hje : j.val % 2 = 0
                · left
                  have heq : as ⟨j.val / 2, hj_div⟩ = xs j := by
                    dsimp only [as]; congr 1; apply Fin.ext; dsimp only; omega
                  rwa [heq]
                · right
                  have heq : bs ⟨j.val / 2, hj_div⟩ = xs j := by
                    dsimp only [bs]; congr 1; apply Fin.ext; dsimp only; omega
                  rwa [heq]
          · simp only [ys, dif_neg hi0, dif_neg hi1]
            have hi_sub : i.val / 2 - 1 < 2 ^ k - 1 := by have := i.isLt; omega
            have hi_lt : i.val / 2 - 1 < 2 ^ k := by omega
            have h3i := h3 ⟨i.val / 2 - 1, hi_sub⟩
            have h2i := h2 ⟨i.val / 2 - 1, hi_lt⟩
            have hxi := hxs ⟨2 * (i.val / 2 - 1) + 2, by have := i.isLt; omega⟩
            refine ⟨h3i.1, ?_, ?_⟩
            · rw [h3i.2.1]
              have hlvA : d2.lvl (oA ⟨i.val / 2 - 1, hi_sub⟩) ≤ L + 1 + k := h2i.2.1
              have hlvB : d2.lvl (oB ⟨i.val / 2 - 1, hi_sub⟩) ≤ L := by
                rw [dagExt_lvl hext02 hxi.1]; exact hxi.2
              omega
            · rw [h3i.2.2]
              dsimp only [oA, oB]
              rw [h2i.2.2, dagExt_supp hext02 hxi.1]
              ext l
              simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro (⟨t, htle, hl⟩ | hl)
                · rw [(h1 t).2.2] at hl
                  rcases Finset.mem_union.mp hl with hl1 | hl2
                  · exact ⟨⟨2 * t.val, by have := t.isLt; omega⟩, by simp only [Fin.le_def]; have : t.val ≤ i.val / 2 - 1 := htle; omega, hl1⟩
                  · exact ⟨⟨2 * t.val + 1, by have := t.isLt; omega⟩, by simp only [Fin.le_def]; have : t.val ≤ i.val / 2 - 1 := htle; omega, hl2⟩
                · have heq : (⟨2 * (i.val / 2 - 1) + 2, by have := i.isLt; omega⟩ : Fin (2 ^ (k + 1))) = i := by
                    apply Fin.ext; dsimp only; omega
                  exact ⟨i, le_refl i, heq ▸ hl⟩
              · rintro ⟨j, hjle, hl⟩
                by_cases hjeq : j.val = i.val
                · right
                  have heq : (⟨2 * (i.val / 2 - 1) + 2, by have := i.isLt; omega⟩ : Fin (2 ^ (k + 1))) = j := by
                    apply Fin.ext; dsimp only; omega
                  rwa [heq]
                · left
                  have hj_div : j.val / 2 < 2 ^ k := by have := j.isLt; omega
                  refine ⟨⟨j.val / 2, hj_div⟩, by simp only [Fin.le_def]; have : j.val ≤ i.val := hjle; omega, ?_⟩
                  rw [(h1 ⟨j.val / 2, hj_div⟩).2.2, Finset.mem_union]
                  by_cases hje : j.val % 2 = 0
                  · left
                    have heq : as ⟨j.val / 2, hj_div⟩ = xs j := by
                      dsimp only [as]; congr 1; apply Fin.ext; dsimp only; omega
                    rwa [heq]
                  · right
                    have heq : bs ⟨j.val / 2, hj_div⟩ = xs j := by
                      dsimp only [bs]; congr 1; apply Fin.ext; dsimp only; omega
                    rwa [heq]
      · have hne0 : 2 ^ (k + 1) - 1 ≠ 0 := by omega
        have hmod1 : (2 ^ (k + 1) - 1) % 2 = 1 := by omega
        simp only [ys, dif_neg hne0, dif_pos hmod1]
        have h2last := h2 ⟨(2 ^ (k + 1) - 1) / 2, by omega⟩
        rw [dagExt_lvl hext3 h2last.1]
        have := h2last.2.1
        omega

lemma build_F (n : Nat) :
    ∀ k : Nat, ∀ (d : Dag n) (es ps : Fin (2 ^ k) → Nat),
      (∀ i, es i < 2 * n + d.size ∧ d.lvl (es i) = 0 ∧ ps i < 2 * n + d.size ∧ d.lvl (ps i) = 0) →
      ∃ (d' : Dag n) (ys : Fin (2 ^ k) → Nat),
        DagExt d d' ∧ d'.size ≤ d.size + 6 * 2 ^ k ∧
        (∀ j, d.size ≤ j → j < d'.size → d'.lvl (2 * n + j) ≤ k) ∧
        (∀ i, ys i < 2 * n + d'.size ∧ d'.lvl (ys i) ≤ k ∧
          d'.supp (ys i) = d.supp (ps i) ∪
            Finset.biUnion (Finset.univ.filter (fun j : Fin (2 ^ k) => j < i)) (fun j => d.supp (es j))) := by
  intro k
  induction k with
  | zero =>
    intro d es ps h
    refine ⟨d, ps, dagExt_refl d, by omega, fun _ h1 h2 => by omega, fun i => ?_⟩
    refine ⟨(h i).2.2.1, by have := (h i).2.2.2; omega, ?_⟩
    ext l
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hl; exact Or.inl hl
    · rintro (hl | ⟨j, hjlt, _⟩)
      · exact hl
      · exfalso; have := j.isLt; have := i.isLt; simp only [Fin.lt_def] at hjlt; omega
  | succ k ih =>
    intro d es ps h
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have h2pos : 0 < 2 ^ k := Nat.two_pow_pos k
    let esL : Fin (2 ^ k) → Nat := fun i => es ⟨i.val, by have := i.isLt; omega⟩
    let esR : Fin (2 ^ k) → Nat := fun i => es ⟨2 ^ k + i.val, by have := i.isLt; omega⟩
    let psR : Fin (2 ^ k) → Nat := fun i => ps ⟨2 ^ k + i.val, by have := i.isLt; omega⟩
    obtain ⟨d1, prefL, hext1, hsz1, hnew1, h1⟩ := (build_P0_P1 n k).1 d esL 0 (fun i => by
      have hi := h ⟨i.val, by have := i.isLt; omega⟩
      dsimp only [esL]
      exact ⟨hi.1, by omega⟩)
    have hle1 : d.size ≤ d1.size := dagExt_size_le hext1
    let lA : Fin (2 ^ k - 1) → Nat := fun t => prefL ⟨t.val, by have := t.isLt; omega⟩
    let lB : Fin (2 ^ k - 1) → Nat := fun t => ps ⟨t.val + 1, by have := t.isLt; omega⟩
    obtain ⟨d2, leftSig, hext2, hsz2, hnew2, h2⟩ := addOrBatch (2 ^ k - 1) d1 lA lB (k + 1) (fun t => by
      have ht1 := (h1 ⟨t.val, by have := t.isLt; omega⟩).1
      have htp := (h ⟨t.val + 1, by have := t.isLt; omega⟩).2.2.1
      have hl1 := (h1 ⟨t.val, by have := t.isLt; omega⟩).2.1
      have hlp := (h ⟨t.val + 1, by have := t.isLt; omega⟩).2.2.2
      dsimp only [lA, lB]
      refine ⟨ht1, by omega, ?_⟩
      rw [dagExt_lvl hext1 htp]
      omega)
    have hle2 : d1.size ≤ d2.size := dagExt_size_le hext2
    have hext02 : DagExt d d2 := dagExt_trans hext1 hext2
    obtain ⟨d3, rightSig, hext3, hsz3, hnew3, h3⟩ := ih d2 esR psR (fun i => by
      have hi := h ⟨2 ^ k + i.val, by have := i.isLt; omega⟩
      dsimp only [esR, psR]
      exact ⟨by omega, by rw [dagExt_lvl hext02 hi.1]; exact hi.2.1,
        by omega, by rw [dagExt_lvl hext02 hi.2.2.1]; exact hi.2.2.2⟩)
    have hle3 : d2.size ≤ d3.size := dagExt_size_le hext3
    let tL : Nat := prefL ⟨2 ^ k - 1, Nat.sub_lt h2pos (by omega)⟩
    have htL_lt1 : tL < 2 * n + d1.size := (h1 ⟨2 ^ k - 1, _⟩).1
    have htL_lt3 : tL < 2 * n + d3.size := by omega
    have hext13 : DagExt d1 d3 := dagExt_trans hext2 hext3
    obtain ⟨d4, rightFull, hext4, hsz4, hnew4, h4⟩ := addOrBatch (2 ^ k) d3 (fun _ => tL) rightSig (k + 1)
      (fun i => ⟨htL_lt3, (h3 i).1, by
        rw [dagExt_lvl hext13 htL_lt1]
        have := (h1 ⟨2 ^ k - 1, Nat.sub_lt h2pos (by omega)⟩).2.1
        have := (h3 i).2.1
        dsimp only [tL]
        omega⟩)
    have hle4 : d3.size ≤ d4.size := dagExt_size_le hext4
    have hext04 : DagExt d d4 := dagExt_trans (dagExt_trans hext02 hext3) hext4
    have hext14 : DagExt d1 d4 := dagExt_trans (dagExt_trans hext2 hext3) hext4
    have hext24 : DagExt d2 d4 := dagExt_trans hext3 hext4
    let ys : Fin (2 ^ (k + 1)) → Nat := fun i =>
      if hi0 : i.val = 0 then ps ⟨0, by omega⟩
      else if hiL : i.val < 2 ^ k then leftSig ⟨i.val - 1, by omega⟩
      else rightFull ⟨i.val - 2 ^ k, by have := i.isLt; omega⟩
    refine ⟨d4, ys, hext04, by omega, ?_, ?_⟩
    · intro j hj1 hj2
      by_cases hj_1 : j < d1.size
      · rw [dagExt_lvl hext14 (by omega)]
        have := hnew1 j hj1 hj_1; omega
      · by_cases hj_2 : j < d2.size
        · rw [dagExt_lvl hext24 (by omega)]
          have := hnew2 j (by omega) hj_2; omega
        · by_cases hj_3 : j < d3.size
          · rw [dagExt_lvl hext4 (by omega)]
            have := hnew3 j (by omega) hj_3; omega
          · exact hnew4 j (by omega) hj2
    · intro i
      by_cases hi0 : i.val = 0
      · simp only [ys, dif_pos hi0]
        have hp0 := h ⟨0, by omega⟩
        refine ⟨by omega, ?_, ?_⟩
        · rw [dagExt_lvl hext04 hp0.2.2.1]; omega
        · rw [dagExt_supp hext04 hp0.2.2.1]
          have hi_eq : (⟨0, by omega⟩ : Fin (2 ^ (k + 1))) = i := Fin.ext hi0.symm
          ext l
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hl; exact Or.inl (hi_eq ▸ hl)
          · rintro (hl | ⟨j, hjlt, _⟩)
            · exact hi_eq.symm ▸ hl
            · exfalso; simp only [Fin.lt_def] at hjlt; omega
      · by_cases hiL : i.val < 2 ^ k
        · simp only [ys, dif_neg hi0, dif_pos hiL]
          have h2i := h2 ⟨i.val - 1, by omega⟩
          have h1i := h1 ⟨i.val - 1, by omega⟩
          have hpi := h ⟨i.val, i.isLt⟩
          have heq_p : lB ⟨i.val - 1, by omega⟩ = ps i := by
            dsimp only [lB]; congr 1; apply Fin.ext; dsimp only; omega
          refine ⟨by omega, ?_, ?_⟩
          · rw [dagExt_lvl hext24 h2i.1, h2i.2.1, heq_p, dagExt_lvl hext1 hpi.2.2.1]
            dsimp only [lA]
            have := h1i.2.1; have := hpi.2.2.2; omega
          · rw [dagExt_supp hext24 h2i.1, h2i.2.2, heq_p, dagExt_supp hext1 hpi.2.2.1]
            dsimp only [lA]
            rw [h1i.2.2]
            ext l
            simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro (⟨j, hjle, hl⟩ | hl)
              · exact Or.inr ⟨⟨j.val, by omega⟩, by simp only [Fin.lt_def]; have : j.val ≤ i.val - 1 := hjle; omega, hl⟩
              · exact Or.inl hl
            · rintro (hl | ⟨j, hjlt, hl⟩)
              · exact Or.inr hl
              · exact Or.inl ⟨⟨j.val, by simp only [Fin.lt_def] at hjlt; omega⟩,
                  by simp only [Fin.le_def]; simp only [Fin.lt_def] at hjlt; omega, hl⟩
        · simp only [ys, dif_neg hi0, dif_neg hiL]
          have hi_sub : i.val - 2 ^ k < 2 ^ k := by have := i.isLt; omega
          have h4i := h4 ⟨i.val - 2 ^ k, hi_sub⟩
          have h3i := h3 ⟨i.val - 2 ^ k, hi_sub⟩
          have h1t := h1 ⟨2 ^ k - 1, Nat.sub_lt h2pos (by omega)⟩
          refine ⟨h4i.1, ?_, ?_⟩
          · rw [h4i.2.1, dagExt_lvl hext13 htL_lt1]
            dsimp only [tL]
            have := h1t.2.1; have := h3i.2.1; omega
          · rw [h4i.2.2, dagExt_supp hext13 htL_lt1, h1t.2.2, h3i.2.2]
            have heq_p : psR ⟨i.val - 2 ^ k, hi_sub⟩ = ps i := by
              dsimp only [psR]; congr 1; apply Fin.ext; dsimp only; omega
            rw [heq_p, dagExt_supp hext02 (h i).2.2.1]
            ext l
            simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro (⟨j, _, hl⟩ | (hl | ⟨j, hjlt, hl⟩))
              · exact Or.inr ⟨⟨j.val, by have := j.isLt; omega⟩, by simp only [Fin.lt_def]; have := j.isLt; omega, hl⟩
              · exact Or.inl hl
              · have he_lt : (esR j) < 2 * n + d.size := (h ⟨2 ^ k + j.val, by have := j.isLt; omega⟩).1
                rw [dagExt_supp hext02 he_lt] at hl
                exact Or.inr ⟨⟨2 ^ k + j.val, by have := j.isLt; omega⟩,
                  by simp only [Fin.lt_def]; simp only [Fin.lt_def] at hjlt; omega, hl⟩
            · rintro (hl | ⟨j, hjlt, hl⟩)
              · exact Or.inr (Or.inl hl)
              · by_cases hjL : j.val < 2 ^ k
                · exact Or.inl ⟨⟨j.val, hjL⟩, by simp only [Fin.le_def]; omega, hl⟩
                · have hj_sub : j.val - 2 ^ k < 2 ^ k := by have := j.isLt; omega
                  refine Or.inr (Or.inr ⟨⟨j.val - 2 ^ k, hj_sub⟩,
                    by simp only [Fin.lt_def]; simp only [Fin.lt_def] at hjlt; omega, ?_⟩)
                  have heq_e : esR ⟨j.val - 2 ^ k, hj_sub⟩ = es j := by
                    dsimp only [esR]; congr 1; apply Fin.ext; dsimp only; omega
                  rw [heq_e, dagExt_supp hext02 (h j).1]
                  exact hl

lemma upper_bound (n h : Nat) (hn3 : 3 ≤ n) (hnh : n < 2 ^ (h + 1)) :
    let M : Bool → Fin n → Finset (Fin n) := fun _ i => Finset.univ.filter (fun j : Fin n => j ≤ i)
    ∃ C : Circuit,
      ReadsBack (2 * n) C ∧
      (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
      (∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
        (C.wires (List.ofFn (fun h' : Fin (2 * n) => decide (h' = l)))).getD w false =
          decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0))) ∧
      (∃ level : Nat → Nat, (∀ w < 2 * n, level w = 0) ∧
        ∀ j < C.size, level (2 * n + j) ≤ h + 1 ∧
          ∀ w ∈ (gateAt C j).inputs, level w < level (2 * n + j)) ∧
      C.size ≤ 6 * 2 ^ (h + 1) := by
  intro M
  let d0 := Dag.empty n
  let es : Fin (2 ^ (h + 1)) → Nat := fun j => if j.val < n then 2 * j.val else 0
  let ps : Fin (2 ^ (h + 1)) → Nat := fun j => if j.val < n then 2 * j.val + 1 else 0
  have h0 : ∀ j : Fin (2 ^ (h + 1)),
      es j < 2 * n + d0.size ∧ d0.lvl (es j) = 0 ∧ ps j < 2 * n + d0.size ∧ d0.lvl (ps j) = 0 := by
    intro j
    by_cases hj : j.val < n
    · simp only [es, ps, if_pos hj, d0, Dag.empty, Dag.size, Dag.lvl]
      refine ⟨by omega, by simp [show 2 * j.val < 2 * n by omega],
        by omega, by simp [show 2 * j.val + 1 < 2 * n by omega]⟩
    · simp only [es, ps, if_neg hj, d0, Dag.empty, Dag.size, Dag.lvl]
      refine ⟨by omega, by simp [show 0 < 2 * n by omega],
        by omega, by simp [show 0 < 2 * n by omega]⟩
  obtain ⟨d', ys, hext, hsz, hnew, hys⟩ := build_F n (h + 1) d0 es ps h0
  refine ⟨d'.toCircuit, d'.toCircuit_readsBack, d'.toCircuit_allOr, ?_, ?_, ?_⟩
  · intro b i
    let ii : Fin (2 ^ (h + 1)) := ⟨i.val, lt_trans i.isLt hnh⟩
    have hyi := hys ii
    refine ⟨ys ii, by rw [d'.toCircuit_size]; exact hyi.1, ?_⟩
    intro l
    have hmem : (d'.toCircuit.wires (List.ofFn (fun h' : Fin (2 * n) => decide (h' = l)))).getD (ys ii) false = true ↔
        l ∈ d'.supp (ys ii) := by
      simp [Dag.supp, wireSupp]
    rw [Bool.eq_iff_iff, hmem, hyi.2.2]
    simp only [decide_eq_true_eq, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, M]
    have hps_supp : d0.supp (ps ii) = {⟨2 * i.val + 1, by omega⟩} := by
      have hp_eq : ps ii = 2 * i.val + 1 := by simp [ps, ii, i.isLt]
      rw [hp_eq]
      exact wireSupp_input n d0.toCircuit (2 * i.val + 1) (by omega)
    rw [hps_supp, Finset.mem_singleton]
    constructor
    · rintro (hl | ⟨j, hjlt, hl⟩)
      · refine ⟨i, le_refl i, ?_⟩
        have : l.val = 2 * i.val + 1 := by simpa [Fin.ext_iff] using hl
        simpa using this
      · have hjlt_n : j.val < n := lt_trans hjlt i.isLt
        have hes_eq : es j = 2 * j.val := by simp [es, hjlt_n]
        have hes_supp : d0.supp (es j) = {⟨2 * j.val, by omega⟩} := by
          rw [hes_eq]
          exact wireSupp_input n d0.toCircuit (2 * j.val) (by omega)
        rw [hes_supp, Finset.mem_singleton] at hl
        refine ⟨⟨j.val, hjlt_n⟩, by simp only [Fin.le_def]; simp only [Fin.lt_def, ii] at hjlt; omega, ?_⟩
        have hne : (⟨j.val, hjlt_n⟩ : Fin n) ≠ i := by
          intro heq; simp only [Fin.ext_iff] at heq; simp only [Fin.lt_def, ii] at hjlt; omega
        rw [if_neg hne]
        have : l.val = 2 * j.val := by simpa [Fin.ext_iff] using hl
        simpa using this
    · rintro ⟨j, hjle, hl⟩
      by_cases hji : j = i
      · subst hji
        left
        apply Fin.ext
        simpa using hl
      · right
        have hjlt : j.val < i.val := by
          have hle : j.val ≤ i.val := hjle
          have hne : j.val ≠ i.val := fun heq => hji (Fin.ext heq)
          omega
        refine ⟨⟨j.val, lt_trans j.isLt hnh⟩, by simp only [Fin.lt_def]; exact hjlt, ?_⟩
        have hes_eq : es ⟨j.val, lt_trans j.isLt hnh⟩ = 2 * j.val := by simp [es, j.isLt]
        have hes_supp : d0.supp (es ⟨j.val, lt_trans j.isLt hnh⟩) = {⟨2 * j.val, by have := j.isLt; omega⟩} := by
          rw [hes_eq]
          exact wireSupp_input n d0.toCircuit (2 * j.val) (by have := j.isLt; omega)
        rw [hes_supp, Finset.mem_singleton]
        apply Fin.ext
        rw [if_neg hji] at hl
        simpa using hl
  · apply d'.toCircuit_shallow (h + 1)
    intro j hj
    exact hnew j (by simp [d0, Dag.empty, Dag.size]) hj
  · rw [d'.toCircuit_size]
    simpa [d0, Dag.empty, Dag.size] using hsz

end UpperBound

section LowerBound

lemma wireSupp_card_le_two_pow (n : Nat) (D : Circuit) (h : Nat)
    (hrb : ReadsBack (2 * n) D)
    (hallOr : ∀ g ∈ D.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (level : Nat → Nat)
    (hlev0 : ∀ w < 2 * n, level w = 0)
    (hlevG : ∀ j < D.size, level (2 * n + j) ≤ h ∧
      ∀ w ∈ (gateAt D j).inputs, level w < level (2 * n + j)) :
    ∀ k : Nat, ∀ w < 2 * n + D.size, level w ≤ k → (wireSupp n D w).card ≤ 2 ^ k := by
  intro k
  induction k with
  | zero =>
    intro w hw hlw
    by_cases hw0 : w < 2 * n
    · rw [wireSupp_input n D w hw0]; simp
    · exfalso
      have hj : w - 2 * n < D.gates.length := by unfold Circuit.size at hw; omega
      have hgate_mem : gateAt D (w - 2 * n) ∈ D.gates := by
        simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      have hlen2 := (hallOr _ hgate_mem).2
      rcases hgi : (gateAt D (w - 2 * n)).inputs with _ | ⟨a, _⟩
      · rw [hgi] at hlen2; simp at hlen2
      · have hlt := (hlevG (w - 2 * n) hj).2 a (by rw [hgi]; exact List.mem_cons_self)
        have heq : 2 * n + (w - 2 * n) = w := by omega
        rw [heq] at hlt
        omega
  | succ k ih =>
    intro w hw hlw
    by_cases hw0 : w < 2 * n
    · rw [wireSupp_input n D w hw0, Finset.card_singleton]
      exact Nat.one_le_two_pow
    · have hj : w - 2 * n < D.gates.length := by unfold Circuit.size at hw; omega
      have hgate_mem : gateAt D (w - 2 * n) ∈ D.gates := by
        simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      obtain ⟨hop, hlen2⟩ := hallOr _ hgate_mem
      rcases hgi : (gateAt D (w - 2 * n)).inputs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · rw [hgi] at hlen2; simp at hlen2
      · rw [hgi] at hlen2; simp at hlen2
      · have hgat : gateAt D (w - 2 * n) = ⟨GateOp.or, [a, b]⟩ := by
          cases hgv : gateAt D (w - 2 * n) with
          | mk op inps =>
            rw [hgv] at hop hgi; dsimp only at hop hgi; rw [hop, hgi]
        have heq : 2 * n + (w - 2 * n) = w := by omega
        have hsupp := wireSupp_or_gate n D (w - 2 * n) hj hrb a b hgat
        rw [heq] at hsupp
        have ha_lt : a < 2 * n + D.size := by
          have := hrb (w - 2 * n) hj a (by rw [hgat]; simp)
          unfold Circuit.size; omega
        have hb_lt : b < 2 * n + D.size := by
          have := hrb (w - 2 * n) hj b (by rw [hgat]; simp)
          unfold Circuit.size; omega
        have hla : level a ≤ k := by
          have := (hlevG (w - 2 * n) hj).2 a (by rw [hgat]; simp)
          rw [heq] at this; omega
        have hlb : level b ≤ k := by
          have := (hlevG (w - 2 * n) hj).2 b (by rw [hgat]; simp)
          rw [heq] at this; omega
        calc (wireSupp n D w).card
            = (wireSupp n D a ∪ wireSupp n D b).card := by rw [hsupp]
          _ ≤ (wireSupp n D a).card + (wireSupp n D b).card := Finset.card_union_le _ _
          _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add (ih a ha_lt hla) (ih b hb_lt hlb)
          _ = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      · rw [hgi] at hlen2; simp at hlen2

lemma full_gate_children (n : Nat) (D : Circuit) (h : Nat)
    (hrb : ReadsBack (2 * n) D)
    (hallOr : ∀ g ∈ D.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (level : Nat → Nat)
    (hlev0 : ∀ w < 2 * n, level w = 0)
    (hlevG : ∀ j < D.size, level (2 * n + j) ≤ h ∧
      ∀ w ∈ (gateAt D j).inputs, level w < level (2 * n + j))
    {w k : Nat} (hw : w < 2 * n + D.size) (hlev : level w = k + 1)
    (hcard : (wireSupp n D w).card = 2 ^ (k + 1)) :
    2 * n ≤ w ∧
    ∃ a b : Nat, a < 2 * n + D.size ∧ b < 2 * n + D.size ∧
      level a = k ∧ level b = k ∧
      (wireSupp n D a).card = 2 ^ k ∧ (wireSupp n D b).card = 2 ^ k ∧
      Disjoint (wireSupp n D a) (wireSupp n D b) ∧
      wireSupp n D w = wireSupp n D a ∪ wireSupp n D b := by
  have hge : 2 * n ≤ w := by
    by_contra hlt
    have := hlev0 w (by omega)
    omega
  have hj : w - 2 * n < D.gates.length := by unfold Circuit.size at hw; omega
  have hgate_mem : gateAt D (w - 2 * n) ∈ D.gates := by
    simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  obtain ⟨hop, hlen2⟩ := hallOr _ hgate_mem
  rcases hgi : (gateAt D (w - 2 * n)).inputs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · rw [hgi] at hlen2; simp at hlen2
  · rw [hgi] at hlen2; simp at hlen2
  · have hgat : gateAt D (w - 2 * n) = ⟨GateOp.or, [a, b]⟩ := by
      cases hgv : gateAt D (w - 2 * n) with
      | mk op inps =>
        rw [hgv] at hop hgi; dsimp only at hop hgi; rw [hop, hgi]
    have heq : 2 * n + (w - 2 * n) = w := by omega
    have hsupp := wireSupp_or_gate n D (w - 2 * n) hj hrb a b hgat
    rw [heq] at hsupp
    have ha_lt : a < 2 * n + D.size := by
      have := hrb (w - 2 * n) hj a (by rw [hgat]; simp); unfold Circuit.size; omega
    have hb_lt : b < 2 * n + D.size := by
      have := hrb (w - 2 * n) hj b (by rw [hgat]; simp); unfold Circuit.size; omega
    have hla_lt : level a < k + 1 := by
      have := (hlevG (w - 2 * n) hj).2 a (by rw [hgat]; simp); rw [heq, hlev] at this; exact this
    have hlb_lt : level b < k + 1 := by
      have := (hlevG (w - 2 * n) hj).2 b (by rw [hgat]; simp); rw [heq, hlev] at this; exact this
    have hca : (wireSupp n D a).card ≤ 2 ^ (level a) :=
      wireSupp_card_le_two_pow n D h hrb hallOr level hlev0 hlevG (level a) a ha_lt (le_refl _)
    have hcb : (wireSupp n D b).card ≤ 2 ^ (level b) :=
      wireSupp_card_le_two_pow n D h hrb hallOr level hlev0 hlevG (level b) b hb_lt (le_refl _)
    have hpa : 2 ^ (level a) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hpb : 2 ^ (level b) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hun : 2 ^ (k + 1) ≤ (wireSupp n D a).card + (wireSupp n D b).card := by
      rw [← hcard, hsupp]; exact Finset.card_union_le _ _
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hca_eq : (wireSupp n D a).card = 2 ^ k := by omega
    have hcb_eq : (wireSupp n D b).card = 2 ^ k := by omega
    have hla_eq : level a = k := by
      by_contra hne
      have : level a + 1 ≤ k := by omega
      have : 2 ^ (level a) * 2 ≤ 2 ^ k := by
        calc 2 ^ (level a) * 2 = 2 ^ (level a + 1) := by rw [Nat.pow_succ]
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) this
      have : 0 < 2 ^ (level a) := Nat.two_pow_pos _
      omega
    have hlb_eq : level b = k := by
      by_contra hne
      have : level b + 1 ≤ k := by omega
      have : 2 ^ (level b) * 2 ≤ 2 ^ k := by
        calc 2 ^ (level b) * 2 = 2 ^ (level b + 1) := by rw [Nat.pow_succ]
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) this
      have : 0 < 2 ^ (level b) := Nat.two_pow_pos _
      omega
    have hdisj : Disjoint (wireSupp n D a) (wireSupp n D b) := by
      have hci := Finset.card_union_add_card_inter (wireSupp n D a) (wireSupp n D b)
      rw [← hsupp, hcard, hca_eq, hcb_eq] at hci
      have hinter : (wireSupp n D a ∩ wireSupp n D b).card = 0 := by omega
      exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter)
    exact ⟨hge, a, b, ha_lt, hb_lt, hla_eq, hlb_eq, hca_eq, hcb_eq, hdisj, hsupp⟩
  · rw [hgi] at hlen2; simp at hlen2

def evenProj {n : Nat} (S : Finset (Fin (2 * n))) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n => (⟨2 * j.val, by omega⟩ : Fin (2 * n)) ∈ S)

def isPureEven {n : Nat} (S : Finset (Fin (2 * n))) : Prop :=
  ∀ l ∈ S, l.val % 2 = 0

lemma card_evenProj_le {n : Nat} (S : Finset (Fin (2 * n))) :
    (evenProj S).card ≤ S.card := by
  let f : Fin n → Fin (2 * n) := fun j => ⟨2 * j.val, by omega⟩
  apply Finset.card_le_card_of_injOn f
  · intro j hj; exact (Finset.mem_filter.mp hj).2
  · intro j1 _ j2 _ heq
    apply Fin.ext
    have : 2 * j1.val = 2 * j2.val := congrArg Fin.val heq
    omega

lemma evenProj_union {n : Nat} (A B : Finset (Fin (2 * n))) :
    evenProj (A ∪ B) = evenProj A ∪ evenProj B := by
  ext j; simp [evenProj]

lemma card_evenProj_of_unique_odd {n : Nat} {S : Finset (Fin (2 * n))} {i : Fin n}
    (hodd : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ S)
    (huniq : ∀ l ∈ S, l.val % 2 = 1 → l = ⟨2 * i.val + 1, by omega⟩) :
    (evenProj S).card + 1 = S.card := by
  let o : Fin (2 * n) := ⟨2 * i.val + 1, by omega⟩
  have hcard_er : (S.erase o).card + 1 = S.card := Finset.card_erase_add_one hodd
  rw [← hcard_er]
  congr 1
  apply Finset.card_bij (fun (j : Fin n) _ => (⟨2 * j.val, by omega⟩ : Fin (2 * n)))
  · intro j hj
    have hmem : (⟨2 * j.val, by omega⟩ : Fin (2 * n)) ∈ S := (Finset.mem_filter.mp hj).2
    refine Finset.mem_erase.mpr ⟨?_, hmem⟩
    intro heq
    have : 2 * j.val = 2 * i.val + 1 := congrArg Fin.val heq
    omega
  · intro j1 _ j2 _ heq
    apply Fin.ext
    have : 2 * j1.val = 2 * j2.val := congrArg Fin.val heq
    omega
  · intro l hl
    rcases Finset.mem_erase.mp hl with ⟨hne, hlS⟩
    have hmod : l.val % 2 = 0 := by
      by_contra h1
      have h1' : l.val % 2 = 1 := by omega
      exact hne (huniq l hlS h1')
    refine ⟨⟨l.val / 2, by omega⟩, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have heq : (⟨2 * (l.val / 2), by omega⟩ : Fin (2 * n)) = l := by
        apply Fin.ext; dsimp only; omega
      rwa [heq]
    · apply Fin.ext; dsimp only; omega

lemma exists_odd_gate_at_level (n : Nat) (D : Circuit) (h : Nat)
    (hrb : ReadsBack (2 * n) D)
    (hallOr : ∀ g ∈ D.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (level : Nat → Nat)
    (hlev0 : ∀ w < 2 * n, level w = 0)
    (hlevG : ∀ j < D.size, level (2 * n + j) ≤ h ∧
      ∀ w ∈ (gateAt D j).inputs, level w < level (2 * n + j))
    (i : Fin n) :
    ∀ (k : Nat) (w : Nat), w < 2 * n + D.size → level w = k →
      (wireSupp n D w).card = 2 ^ k →
      (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ wireSupp n D w →
      (∀ l ∈ wireSupp n D w, l.val % 2 = 1 → l = ⟨2 * i.val + 1, by omega⟩) →
      ∀ r : Nat, 1 ≤ r → r ≤ k →
        ∃ j : Fin D.size, level (2 * n + j.val) = r ∧
          (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ wireSupp n D (2 * n + j.val) ∧
          (∀ l ∈ wireSupp n D (2 * n + j.val), l.val % 2 = 1 → l = ⟨2 * i.val + 1, by omega⟩) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ r hr1 hr0; omega
  | succ k ih =>
    intro w hw hlev hcard hodd huniq r hr1 hrle
    obtain ⟨hge, a, b, ha_lt, hb_lt, hla, hlb, hca, hcb, _, hsupp⟩ :=
      full_gate_children n D h hrb hallOr level hlev0 hlevG hw hlev hcard
    by_cases hreq : r = k + 1
    · subst hreq
      refine ⟨⟨w - 2 * n, by unfold Circuit.size at hw ⊢; omega⟩, ?_, ?_, ?_⟩
      · have heq : 2 * n + (w - 2 * n) = w := by omega
        rw [heq]; exact hlev
      · have heq : 2 * n + (w - 2 * n) = w := by omega
        rw [heq]; exact hodd
      · have heq : 2 * n + (w - 2 * n) = w := by omega
        rw [heq]; exact huniq
    · have hrk : r ≤ k := by omega
      have hmem : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ wireSupp n D a ∪ wireSupp n D b :=
        hsupp ▸ hodd
      rcases Finset.mem_union.mp hmem with ha_odd | hb_odd
      · exact ih a ha_lt hla hca ha_odd
          (fun l hl => huniq l (hsupp ▸ Finset.mem_union_left _ hl)) r hr1 hrk
      · exact ih b hb_lt hlb hcb hb_odd
          (fun l hl => huniq l (hsupp ▸ Finset.mem_union_right _ hl)) r hr1 hrk

lemma pureEven_cone_subset_Ur (n : Nat) (D : Circuit) (h : Nat)
    (hrb : ReadsBack (2 * n) D)
    (hallOr : ∀ g ∈ D.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (level : Nat → Nat)
    (hlev0 : ∀ w < 2 * n, level w = 0)
    (hlevG : ∀ j < D.size, level (2 * n + j) ≤ h ∧
      ∀ w ∈ (gateAt D j).inputs, level w < level (2 * n + j))
    (r : Nat) (hr1 : 1 ≤ r) :
    let Geven_r := Finset.univ.filter (fun j : Fin D.size =>
      level (2 * n + j.val) = r ∧ isPureEven (wireSupp n D (2 * n + j.val)))
    let Ur := Geven_r.biUnion (fun j => evenProj (wireSupp n D (2 * n + j.val)))
    ∀ (k : Nat) (w : Nat), w < 2 * n + D.size → level w = k → r ≤ k →
      (wireSupp n D w).card = 2 ^ k → isPureEven (wireSupp n D w) →
      evenProj (wireSupp n D w) ⊆ Ur := by
  intro Geven_r Ur k
  induction k with
  | zero => intro _ _ _ hle; omega
  | succ k ih =>
    intro w hw hlev hrle hcard heven
    by_cases hreq : r = k + 1
    · have hge : 2 * n ≤ w := by
        by_contra hlt; have := hlev0 w (by omega); omega
      let j : Fin D.size := ⟨w - 2 * n, by unfold Circuit.size at hw ⊢; omega⟩
      have heq : 2 * n + j.val = w := by dsimp only [j]; omega
      have hjmem : j ∈ Geven_r := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ j, by rw [heq, hlev, hreq], by rw [heq]; exact heven⟩
      intro x hx
      exact Finset.mem_biUnion.mpr ⟨j, hjmem, by rw [heq]; exact hx⟩
    · have hrk : r ≤ k := by omega
      obtain ⟨_, a, b, ha_lt, hb_lt, hla, hlb, hca, hcb, _, hsupp⟩ :=
        full_gate_children n D h hrb hallOr level hlev0 hlevG hw hlev hcard
      have ha_ev : isPureEven (wireSupp n D a) :=
        fun l hl => heven l (hsupp ▸ Finset.mem_union_left _ hl)
      have hb_ev : isPureEven (wireSupp n D b) :=
        fun l hl => heven l (hsupp ▸ Finset.mem_union_right _ hl)
      rw [hsupp, evenProj_union]
      exact Finset.union_subset (ih a ha_lt hla hrk hca ha_ev) (ih b hb_lt hlb hrk hcb hb_ev)

lemma odd_cone_inter_Tr_le (n : Nat) (D : Circuit) (h : Nat)
    (hrb : ReadsBack (2 * n) D)
    (hallOr : ∀ g ∈ D.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (level : Nat → Nat)
    (hlev0 : ∀ w < 2 * n, level w = 0)
    (hlevG : ∀ j < D.size, level (2 * n + j) ≤ h ∧
      ∀ w ∈ (gateAt D j).inputs, level w < level (2 * n + j))
    (r : Nat) (hr1 : 1 ≤ r) (i : Fin n) :
    let Geven_r := Finset.univ.filter (fun j : Fin D.size =>
      level (2 * n + j.val) = r ∧ isPureEven (wireSupp n D (2 * n + j.val)))
    let Ur := Geven_r.biUnion (fun j => evenProj (wireSupp n D (2 * n + j.val)))
    let Tr := Finset.univ \ Ur
    ∀ (k : Nat) (w : Nat), w < 2 * n + D.size → level w = k →
      (wireSupp n D w).card = 2 ^ k →
      (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ wireSupp n D w →
      (∀ l ∈ wireSupp n D w, l.val % 2 = 1 → l = ⟨2 * i.val + 1, by omega⟩) →
      (evenProj (wireSupp n D w) ∩ Tr).card ≤ 2 ^ (min k r) - 1 := by
  intro Geven_r Ur Tr k
  induction k with
  | zero =>
    intro w _ _ hcard hodd huniq
    have hc := card_evenProj_of_unique_odd hodd huniq
    have : (evenProj (wireSupp n D w)).card = 0 := by omega
    have hle : (evenProj (wireSupp n D w) ∩ Tr).card ≤ (evenProj (wireSupp n D w)).card :=
      Finset.card_le_card Finset.inter_subset_left
    omega
  | succ k ih =>
    intro w hw hlev hcard hodd huniq
    by_cases hkr : k + 1 ≤ r
    · have hc := card_evenProj_of_unique_odd hodd huniq
      have hle : (evenProj (wireSupp n D w) ∩ Tr).card ≤ (evenProj (wireSupp n D w)).card :=
        Finset.card_le_card Finset.inter_subset_left
      rw [Nat.min_eq_left hkr]
      omega
    · have hrk : r ≤ k := by omega
      obtain ⟨_, a, b, ha_lt, hb_lt, hla, hlb, hca, hcb, hdisj, hsupp⟩ :=
        full_gate_children n D h hrb hallOr level hlev0 hlevG hw hlev hcard
      have hmem : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ wireSupp n D a ∪ wireSupp n D b :=
        hsupp ▸ hodd
      have hmin : min (k + 1) r = r := Nat.min_eq_right (by omega)
      have hmink : min k r = r := Nat.min_eq_right hrk
      rw [hmin]
      rcases Finset.mem_union.mp hmem with ha_odd | hb_odd
      · have hb_nodd : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∉ wireSupp n D b :=
          Finset.disjoint_left.mp hdisj ha_odd
        have hb_ev : isPureEven (wireSupp n D b) := by
          intro l hl
          by_contra h1
          have h1' : l.val % 2 = 1 := by omega
          have heq := huniq l (hsupp ▸ Finset.mem_union_right _ hl) h1'
          exact hb_nodd (heq ▸ hl)
        have hb_sub : evenProj (wireSupp n D b) ⊆ Ur :=
          pureEven_cone_subset_Ur n D h hrb hallOr level hlev0 hlevG r hr1 k b hb_lt hlb hrk hcb hb_ev
        have hsub : evenProj (wireSupp n D w) ∩ Tr ⊆ evenProj (wireSupp n D a) ∩ Tr := by
          intro x hx
          rw [hsupp, evenProj_union] at hx
          rcases Finset.mem_inter.mp hx with ⟨hxab, hxT⟩
          rcases Finset.mem_union.mp hxab with hxa | hxb
          · exact Finset.mem_inter.mpr ⟨hxa, hxT⟩
          · exfalso; exact (Finset.mem_sdiff.mp hxT).2 (hb_sub hxb)
        have hiha := ih a ha_lt hla hca ha_odd
          (fun l hl => huniq l (hsupp ▸ Finset.mem_union_left _ hl))
        rw [hmink] at hiha
        exact le_trans (Finset.card_le_card hsub) hiha
      · have ha_nodd : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∉ wireSupp n D a :=
          Finset.disjoint_right.mp hdisj hb_odd
        have ha_ev : isPureEven (wireSupp n D a) := by
          intro l hl
          by_contra h1
          have h1' : l.val % 2 = 1 := by omega
          have heq := huniq l (hsupp ▸ Finset.mem_union_left _ hl) h1'
          exact ha_nodd (heq ▸ hl)
        have ha_sub : evenProj (wireSupp n D a) ⊆ Ur :=
          pureEven_cone_subset_Ur n D h hrb hallOr level hlev0 hlevG r hr1 k a ha_lt hla hrk hca ha_ev
        have hsub : evenProj (wireSupp n D w) ∩ Tr ⊆ evenProj (wireSupp n D b) ∩ Tr := by
          intro x hx
          rw [hsupp, evenProj_union] at hx
          rcases Finset.mem_inter.mp hx with ⟨hxab, hxT⟩
          rcases Finset.mem_union.mp hxab with hxa | hxb
          · exfalso; exact (Finset.mem_sdiff.mp hxT).2 (ha_sub hxa)
          · exact Finset.mem_inter.mpr ⟨hxb, hxT⟩
        have hihb := ih b hb_lt hlb hcb hb_odd
          (fun l hl => huniq l (hsupp ▸ Finset.mem_union_right _ hl))
        rw [hmink] at hihb
        exact le_trans (Finset.card_le_card hsub) hihb

lemma sum_even_lb (h : Nat) (hh : 2 ≤ h) :
    (∑ r ∈ Finset.Ico 1 h, (2 ^ (h + 1 - r) - 1)) + h + 2 = 2 ^ (h + 1) - 1 := by
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases hh2 : h = 1
    · subst hh2; decide
    · have hhge : 2 ≤ h := by omega
      have hih := ih hhge
      have hsplit : Finset.Ico 1 (h + 1) = insert 1 (Finset.Ico 2 (h + 1)) := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hshift : ∑ r ∈ Finset.Ico 2 (h + 1), (2 ^ (h + 1 + 1 - r) - 1) =
          ∑ r ∈ Finset.Ico 1 h, (2 ^ (h + 1 - r) - 1) := by
        apply Finset.sum_bij (fun r _ => r - 1)
        · intro r hr; simp only [Finset.mem_Ico] at hr ⊢; omega
        · intro r1 hr1 r2 hr2 heq; simp only [Finset.mem_Ico] at hr1 hr2; omega
        · intro b hb; refine ⟨b + 1, by simp only [Finset.mem_Ico] at hb ⊢; omega, by omega⟩
        · intro r hr; simp only [Finset.mem_Ico] at hr; congr 2; omega
      rw [hshift]
      have hsub1 : h + 1 + 1 - 1 = h + 1 := by omega
      rw [hsub1]
      have hpow : 2 ^ (h + 1 + 1) = 2 ^ (h + 1) + 2 ^ (h + 1) := by rw [Nat.pow_succ]; omega
      have hpos : 2 ≤ 2 ^ (h + 1) := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ h + 1)
        simpa using this
      omega

lemma lower_bound (n h : Nat) (hn3 : 3 ≤ n) (hh2 : 2 ≤ h) (hn_eq : n + 1 = 2 ^ (h + 1))
    (P : Bool → Fin n → Finset (Fin n)) (D : Circuit)
    (hfits : ∀ i z, i ≠ z → ∃ j ∈ P false i, j ∈ P true z ∧ (j = i ↔ j ≠ z))
    (hrb : ReadsBack (2 * n) D)
    (hallOr : ∀ g ∈ D.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (hmakes : ∀ b i, ∃ w < 2 * n + D.size, ∀ l : Fin (2 * n),
      (D.wires (List.ofFn (fun h' : Fin (2 * n) => decide (h' = l)))).getD w false =
        decide (∃ j ∈ P b i, l.val = 2 * j.val + (if j = i then 1 else 0)))
    (level : Nat → Nat)
    (hlev0 : ∀ w < 2 * n, level w = 0)
    (hlevG : ∀ j < D.size, level (2 * n + j) ≤ h ∧
      ∀ w ∈ (gateAt D j).inputs, level w < level (2 * n + j)) :
    n * h + n ≤ D.size + h + 2 := by
  have hpow2 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ]; omega
  have h2h_ge4 : 4 ≤ 2 ^ h := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hh2
    simpa using this
  let wOf : Bool → Fin n → Nat := fun b i => Classical.choose (hmakes b i)
  have hw_lt : ∀ b i, wOf b i < 2 * n + D.size := fun b i => (Classical.choose_spec (hmakes b i)).1
  have hw_supp : ∀ b i, ∀ l : Fin (2 * n),
      l ∈ wireSupp n D (wOf b i) ↔ ∃ j ∈ P b i, l.val = 2 * j.val + (if j = i then 1 else 0) := by
    intro b i l
    have hsp := (Classical.choose_spec (hmakes b i)).2 l
    simp only [wireSupp, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hsp, decide_eq_true_eq]
  have hw_card : ∀ b i, (wireSupp n D (wOf b i)).card = (P b i).card := by
    intro b i
    apply Finset.card_bij (fun (l : Fin (2 * n)) _ => (⟨l.val / 2, by omega⟩ : Fin n))
    · intro l hl
      rcases (hw_supp b i l).mp hl with ⟨j, hjP, hlv⟩
      have hj_eq : (⟨l.val / 2, by omega⟩ : Fin n) = j := by
        apply Fin.ext; dsimp only; split_ifs at hlv <;> omega
      rwa [hj_eq]
    · intro l1 hl1 l2 hl2 heq
      rcases (hw_supp b i l1).mp hl1 with ⟨j1, _, hlv1⟩
      rcases (hw_supp b i l2).mp hl2 with ⟨j2, _, hlv2⟩
      have hdiv : l1.val / 2 = l2.val / 2 := congrArg Fin.val heq
      have hj1 : j1.val = l1.val / 2 := by split_ifs at hlv1 <;> omega
      have hj2 : j2.val = l2.val / 2 := by split_ifs at hlv2 <;> omega
      have hjeq : j1 = j2 := Fin.ext (by omega)
      subst hjeq
      apply Fin.ext; omega
    · intro j hjP
      refine ⟨⟨2 * j.val + (if j = i then 1 else 0), by split_ifs <;> omega⟩, ?_, ?_⟩
      · exact (hw_supp b i _).mpr ⟨j, hjP, rfl⟩
      · apply Fin.ext; dsimp only; split_ifs <;> omega
  have hlev_le : ∀ w < 2 * n + D.size, level w ≤ h := by
    intro w hw
    by_cases hlt : w < 2 * n
    · rw [hlev0 w hlt]; omega
    · have hj : w - 2 * n < D.size := by omega
      have := (hlevG (w - 2 * n) hj).1
      have heq : 2 * n + (w - 2 * n) = w := by omega
      rwa [heq] at this
  have hP_le : ∀ b i, (P b i).card ≤ 2 ^ h := by
    intro b i
    rw [← hw_card b i]
    exact wireSupp_card_le_two_pow n D h hrb hallOr level hlev0 hlevG h (wOf b i) (hw_lt b i)
      (hlev_le _ (hw_lt b i))
  have hdiag : ∀ b i, i ∈ P b i := by
    intro b i
    by_contra hni
    cases b
    · have hsub : Finset.univ.erase i ⊆ P false i := by
        intro z hz
        have hne : i ≠ z := (Finset.mem_erase.mp hz).1.symm
        rcases hfits i z hne with ⟨j, hjF, hjT, hiff⟩
        by_cases hji : j = i
        · exfalso; exact hni (hji ▸ hjF)
        · have hjz : j = z := by
            by_contra hnz; exact hji (hiff.mpr hnz)
          rwa [← hjz]
      have hc : (Finset.univ.erase i).card ≤ (P false i).card := Finset.card_le_card hsub
      have her : (Finset.univ.erase i).card = n - 1 := by simp
      have hle := hP_le false i
      omega
    · have hsub : Finset.univ.erase i ⊆ P true i := by
        intro z hz
        have hne : z ≠ i := (Finset.mem_erase.mp hz).1
        rcases hfits z i hne with ⟨j, hjF, hjT, hiff⟩
        by_cases hji : j = i
        · exfalso; exact hni (hji ▸ hjT)
        · have hjz : j = z := hiff.mpr hji
          rwa [← hjz]
      have hc : (Finset.univ.erase i).card ≤ (P true i).card := Finset.card_le_card hsub
      have her : (Finset.univ.erase i).card = n - 1 := by simp
      have hle := hP_le true i
      omega
  have hpair_cov : ∀ i z : Fin n, i ≠ z → z ∈ P false i ∨ i ∈ P true z := by
    intro i z hne
    rcases hfits i z hne with ⟨j, hjF, hjT, hiff⟩
    by_cases hji : j = i
    · right; rwa [← hji]
    · left
      have hjz : j = z := by by_contra hnz; exact hji (hiff.mpr hnz)
      rwa [← hjz]
  have hsum_ge : n * (n - 1) ≤ (∑ i : Fin n, ((P false i).erase i).card) +
      (∑ z : Fin n, ((P true z).erase z).card) := by
    have h1 : ∀ i : Fin n, (∑ z ∈ Finset.univ.erase i,
        ((if z ∈ P false i then 1 else 0) + (if i ∈ P true z then 1 else 0))) ≥ n - 1 := by
      intro i
      calc n - 1 = (Finset.univ.erase i).card := by simp
        _ = ∑ _z ∈ Finset.univ.erase i, 1 := by simp
        _ ≤ ∑ z ∈ Finset.univ.erase i,
            ((if z ∈ P false i then 1 else 0) + (if i ∈ P true z then 1 else 0)) := by
          apply Finset.sum_le_sum
          intro z hz
          have hne : i ≠ z := (Finset.mem_erase.mp hz).1.symm
          rcases hpair_cov i z hne with hF | hT
          · simp [hF]
          · simp [hT]
    have h2 : n * (n - 1) ≤ ∑ i : Fin n, ∑ z ∈ Finset.univ.erase i,
        ((if z ∈ P false i then 1 else 0) + (if i ∈ P true z then 1 else 0)) := by
      calc n * (n - 1) = ∑ _i : Fin n, (n - 1) := by simp
        _ ≤ _ := Finset.sum_le_sum (fun i _ => h1 i)
    have h3 : (∑ i : Fin n, ∑ z ∈ Finset.univ.erase i, (if z ∈ P false i then 1 else 0)) =
        ∑ i : Fin n, ((P false i).erase i).card := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.card_filter]
      congr 1; ext z; simp [and_comm]
    have h4 : (∑ i : Fin n, ∑ z ∈ Finset.univ.erase i, (if i ∈ P true z then 1 else 0)) =
        ∑ z : Fin n, ((P true z).erase z).card := by
      have hswap : (∑ i : Fin n, ∑ z : Fin n, if z ≠ i ∧ i ∈ P true z then 1 else 0) =
          (∑ z : Fin n, ∑ i : Fin n, if z ≠ i ∧ i ∈ P true z then 1 else 0) :=
        Finset.sum_comm
      have hL : (∑ i : Fin n, ∑ z ∈ Finset.univ.erase i, (if i ∈ P true z then 1 else 0)) =
          ∑ i : Fin n, ∑ z : Fin n, if z ≠ i ∧ i ∈ P true z then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        have hflt : (Finset.univ.erase i) = Finset.univ.filter (fun z : Fin n => z ≠ i) := by
          ext z; simp
        rw [hflt, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro z _
        by_cases hne : z ≠ i <;> simp [hne]
      have hR : (∑ z : Fin n, ∑ i : Fin n, if z ≠ i ∧ i ∈ P true z then 1 else 0) =
          ∑ z : Fin n, ((P true z).erase z).card := by
        apply Finset.sum_congr rfl
        intro z _
        rw [← Finset.card_filter]
        congr 1; ext i; simp [ne_comm]
      rw [hL, hswap, hR]
    have hsplit : (∑ i : Fin n, ∑ z ∈ Finset.univ.erase i,
        ((if z ∈ P false i then 1 else 0) + (if i ∈ P true z then 1 else 0))) =
        (∑ i : Fin n, ∑ z ∈ Finset.univ.erase i, (if z ∈ P false i then 1 else 0)) +
        (∑ i : Fin n, ∑ z ∈ Finset.univ.erase i, (if i ∈ P true z then 1 else 0)) := by
      simp_rw [Finset.sum_add_distrib]
    rw [hsplit, h3, h4] at h2
    exact h2
  have hP_eq : ∀ b i, (P b i).card = 2 ^ h := by
    have hsum_full : (∑ i : Fin n, (P false i).card) + (∑ i : Fin n, (P true i).card) =
        2 * n * 2 ^ h := by
      have hF : ∑ i : Fin n, (P false i).card =
          (∑ i : Fin n, ((P false i).erase i).card) + n := by
        have := fun i : Fin n => Finset.card_erase_add_one (hdiag false i)
        calc ∑ i : Fin n, (P false i).card
            = ∑ i : Fin n, (((P false i).erase i).card + 1) :=
              Finset.sum_congr rfl (fun i _ => (this i).symm)
          _ = (∑ i : Fin n, ((P false i).erase i).card) + ∑ _i : Fin n, 1 := Finset.sum_add_distrib
          _ = _ := by simp
      have hT : ∑ i : Fin n, (P true i).card =
          (∑ i : Fin n, ((P true i).erase i).card) + n := by
        have := fun i : Fin n => Finset.card_erase_add_one (hdiag true i)
        calc ∑ i : Fin n, (P true i).card
            = ∑ i : Fin n, (((P true i).erase i).card + 1) :=
              Finset.sum_congr rfl (fun i _ => (this i).symm)
          _ = (∑ i : Fin n, ((P true i).erase i).card) + ∑ _i : Fin n, 1 := Finset.sum_add_distrib
          _ = _ := by simp
      have hubF : ∑ i : Fin n, (P false i).card ≤ n * 2 ^ h := by
        calc ∑ i : Fin n, (P false i).card ≤ ∑ _i : Fin n, 2 ^ h :=
              Finset.sum_le_sum (fun i _ => hP_le false i)
          _ = n * 2 ^ h := by simp
      have hubT : ∑ i : Fin n, (P true i).card ≤ n * 2 ^ h := by
        calc ∑ i : Fin n, (P true i).card ≤ ∑ _i : Fin n, 2 ^ h :=
              Finset.sum_le_sum (fun i _ => hP_le true i)
          _ = n * 2 ^ h := by simp
      have hlb : n * (n - 1) + 2 * n = 2 * n * 2 ^ h := by
        have : n * (n - 1) + 2 * n = n * (n + 1) := by
          cases n with | zero => omega | succ m => simp only [Nat.add_sub_cancel]; ring
        rw [this, hn_eq, hpow2]; ring
      have h2n : 2 * n * 2 ^ h = n * 2 ^ h + n * 2 ^ h := by ring
      omega
    intro b i
    by_contra hne
    have hlt : (P b i).card < 2 ^ h := lt_of_le_of_ne (hP_le b i) hne
    have hsum_b : ∑ j : Fin n, (P b j).card < n * 2 ^ h := by
      calc ∑ j : Fin n, (P b j).card
          < ∑ _j : Fin n, 2 ^ h :=
            Finset.sum_lt_sum (fun j _ => hP_le b j) ⟨i, Finset.mem_univ i, hlt⟩
        _ = n * 2 ^ h := by simp
    have hubF : ∑ j : Fin n, (P false j).card ≤ n * 2 ^ h := by
      calc ∑ j : Fin n, (P false j).card ≤ ∑ _j : Fin n, 2 ^ h :=
            Finset.sum_le_sum (fun j _ => hP_le false j)
        _ = n * 2 ^ h := by simp
    have hubT : ∑ j : Fin n, (P true j).card ≤ n * 2 ^ h := by
      calc ∑ j : Fin n, (P true j).card ≤ ∑ _j : Fin n, 2 ^ h :=
            Finset.sum_le_sum (fun j _ => hP_le true j)
        _ = n * 2 ^ h := by simp
    have h2n : 2 * n * 2 ^ h = n * 2 ^ h + n * 2 ^ h := by ring
    cases b <;> omega
  have hw_lev : ∀ b i, level (wOf b i) = h := by
    intro b i
    have hle := hlev_le (wOf b i) (hw_lt b i)
    by_contra hne
    have hlt : level (wOf b i) < h := lt_of_le_of_ne hle hne
    have hle1 : level (wOf b i) + 1 ≤ h := by omega
    have hc := wireSupp_card_le_two_pow n D h hrb hallOr level hlev0 hlevG
      (level (wOf b i)) (wOf b i) (hw_lt b i) (le_refl _)
    rw [hw_card b i, hP_eq b i] at hc
    have hpowlt : 2 ^ (level (wOf b i)) * 2 ≤ 2 ^ h := by
      calc 2 ^ (level (wOf b i)) * 2 = 2 ^ (level (wOf b i) + 1) := by rw [Nat.pow_succ]
        _ ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hle1
    have hpos : 0 < 2 ^ (level (wOf b i)) := Nat.two_pow_pos _
    omega
  have hw_odd : ∀ b i, (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ wireSupp n D (wOf b i) := by
    intro b i
    exact (hw_supp b i _).mpr ⟨i, hdiag b i, by simp⟩
  have hw_uniq : ∀ b i, ∀ l ∈ wireSupp n D (wOf b i), l.val % 2 = 1 →
      l = ⟨2 * i.val + 1, by omega⟩ := by
    intro b i l hl hmod
    rcases (hw_supp b i l).mp hl with ⟨j, _, hlv⟩
    by_cases hji : j = i
    · subst hji; apply Fin.ext; simpa using hlv
    · rw [if_neg hji] at hlv; omega
  have hw_evenProj : ∀ b i, evenProj (wireSupp n D (wOf b i)) = (P b i).erase i := by
    intro b i
    ext j
    simp only [evenProj, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    rw [hw_supp b i]
    constructor
    · rintro ⟨k, hkP, hlv⟩
      dsimp only at hlv
      by_cases hki : k = i
      · rw [if_pos hki] at hlv; omega
      · rw [if_neg hki] at hlv
        have hjk : j = k := Fin.ext (by omega)
        exact ⟨hjk ▸ hki, hjk ▸ hkP⟩
    · rintro ⟨hne, hjP⟩
      exact ⟨j, hjP, by simp [hne]⟩
  let Godd : Nat → Finset (Fin D.size) := fun r =>
    Finset.univ.filter (fun j : Fin D.size =>
      level (2 * n + j.val) = r ∧ ¬ isPureEven (wireSupp n D (2 * n + j.val)))
  let Geven : Nat → Finset (Fin D.size) := fun r =>
    Finset.univ.filter (fun j : Fin D.size =>
      level (2 * n + j.val) = r ∧ isPureEven (wireSupp n D (2 * n + j.val)))
  have hGodd_lb : ∀ r ∈ Finset.Ico 1 (h + 1), n ≤ (Godd r).card := by
    intro r hr
    simp only [Finset.mem_Ico] at hr
    have hex : ∀ i : Fin n, ∃ j ∈ Godd r,
        (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ wireSupp n D (2 * n + j.val) ∧
        (∀ l ∈ wireSupp n D (2 * n + j.val), l.val % 2 = 1 → l = ⟨2 * i.val + 1, by omega⟩) := by
      intro i
      obtain ⟨j, hjlev, hjodd, hjuniq⟩ := exists_odd_gate_at_level n D h hrb hallOr level hlev0 hlevG
        i h (wOf false i) (hw_lt false i) (hw_lev false i)
        (by rw [hw_card, hP_eq]) (hw_odd false i) (hw_uniq false i) r hr.1 (by omega)
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjlev, ?_⟩, hjodd, hjuniq⟩
      intro hev
      have := hev _ hjodd
      dsimp only at this
      omega
    let f : Fin n → Fin D.size := fun i => Classical.choose (hex i)
    calc n = (Finset.univ : Finset (Fin n)).card := by simp
      _ ≤ (Godd r).card := by
        apply Finset.card_le_card_of_injOn f
        · intro i _; exact (Classical.choose_spec (hex i)).1
        · intro i1 _ i2 _ heq
          have h1 := Classical.choose_spec (hex i1)
          have h2 := Classical.choose_spec (hex i2)
          have hodd1 : (⟨2 * i1.val + 1, by omega⟩ : Fin (2 * n)) ∈ wireSupp n D (2 * n + (f i2).val) :=
            heq ▸ h1.2.1
          have huniq2 := h2.2.2 _ hodd1 (by dsimp only; omega)
          apply Fin.ext
          have : 2 * i1.val + 1 = 2 * i2.val + 1 := congrArg Fin.val huniq2
          omega
  have hGeven_lb : ∀ r ∈ Finset.Ico 1 h, 2 ^ (h + 1 - r) - 1 ≤ (Geven r).card := by
    intro r hr
    simp only [Finset.mem_Ico] at hr
    by_contra hlt
    have hle : (Geven r).card ≤ 2 ^ (h + 1 - r) - 2 := by omega
    let Ur := (Geven r).biUnion (fun j => evenProj (wireSupp n D (2 * n + j.val)))
    let Tr := Finset.univ \ Ur
    have hUr_le : Ur.card ≤ (Geven r).card * 2 ^ r := by
      calc Ur.card
          ≤ ∑ j ∈ Geven r, (evenProj (wireSupp n D (2 * n + j.val))).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ Geven r, 2 ^ r := by
          apply Finset.sum_le_sum
          intro j hj
          have hjlev : level (2 * n + j.val) = r := (Finset.mem_filter.mp hj).2.1
          have hcard_le := wireSupp_card_le_two_pow n D h hrb hallOr level hlev0 hlevG
            r (2 * n + j.val) (by unfold Circuit.size; omega) (le_of_eq hjlev)
          exact le_trans (card_evenProj_le _) hcard_le
        _ = (Geven r).card * 2 ^ r := by simp
    have hUr_bound : Ur.card ≤ 2 ^ (h + 1) - 2 ^ (r + 1) := by
      have hmul : (2 ^ (h + 1 - r) - 2) * 2 ^ r = 2 ^ (h + 1) - 2 ^ (r + 1) := by
        have h1 : 2 ^ (h + 1 - r) * 2 ^ r = 2 ^ (h + 1) := by
          rw [← Nat.pow_add]; congr 1; omega
        have h2 : 2 * 2 ^ r = 2 ^ (r + 1) := by rw [Nat.pow_succ]; omega
        rw [Nat.sub_mul, h1, h2]
      exact le_trans hUr_le (by rw [← hmul]; exact Nat.mul_le_mul_right _ hle)
    have hTr_ge : 2 ^ (r + 1) - 1 ≤ Tr.card := by
      have hcard_Tr : Tr.card + Ur.card = n := by
        have hsd : Tr.card = (Finset.univ : Finset (Fin n)).card - Ur.card := by
          dsimp only [Tr]
          rw [Finset.card_sdiff]
          simp
        have hle_u : Ur.card ≤ n := by simpa using Finset.card_le_univ Ur
        simp at hsd
        omega
      have h2r_le : 2 ^ (r + 1) ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hinter_le : ∀ x : Fin n, (((P false x).erase x) ∩ Tr).card ≤ 2 ^ r - 1 := by
      intro x
      rw [← hw_evenProj false x]
      have hle_x := odd_cone_inter_Tr_le n D h hrb hallOr level hlev0 hlevG r hr.1 x
        h (wOf false x) (hw_lt false x) (hw_lev false x)
        (by rw [hw_card, hP_eq]) (hw_odd false x) (hw_uniq false x)
      rw [Nat.min_eq_right (le_of_lt hr.2)] at hle_x
      exact hle_x
    have hpair_Tr : Tr.card * (n - 1) ≤
        (∑ x : Fin n, (((P false x).erase x) ∩ Tr).card) +
        (∑ y ∈ Tr, ((P true y).erase y).card) := by
      have h1 : ∀ y ∈ Tr, n - 1 ≤ ∑ x ∈ Finset.univ.erase y,
          ((if y ∈ (P false x).erase x then 1 else 0) + (if x ∈ (P true y).erase y then 1 else 0)) := by
        intro y _
        calc n - 1 = (Finset.univ.erase y).card := by simp
          _ = ∑ _x ∈ Finset.univ.erase y, 1 := by simp
          _ ≤ _ := by
            apply Finset.sum_le_sum
            intro x hx
            have hne : x ≠ y := (Finset.mem_erase.mp hx).1
            rcases hpair_cov x y hne with hF | hT
            · simp [Finset.mem_erase, hne.symm, hF]
            · simp [Finset.mem_erase, hne, hT]
      have h2 : Tr.card * (n - 1) ≤ ∑ y ∈ Tr, ∑ x ∈ Finset.univ.erase y,
          ((if y ∈ (P false x).erase x then 1 else 0) + (if x ∈ (P true y).erase y then 1 else 0)) := by
        calc Tr.card * (n - 1) = ∑ _y ∈ Tr, (n - 1) := by simp
          _ ≤ _ := Finset.sum_le_sum h1
      have hsplit : (∑ y ∈ Tr, ∑ x ∈ Finset.univ.erase y,
          ((if y ∈ (P false x).erase x then 1 else 0) + (if x ∈ (P true y).erase y then 1 else 0))) =
          (∑ y ∈ Tr, ∑ x ∈ Finset.univ.erase y, if y ∈ (P false x).erase x then 1 else 0) +
          (∑ y ∈ Tr, ∑ x ∈ Finset.univ.erase y, if x ∈ (P true y).erase y then 1 else 0) := by
        simp_rw [Finset.sum_add_distrib]
      have hA : (∑ y ∈ Tr, ∑ x ∈ Finset.univ.erase y, if y ∈ (P false x).erase x then 1 else 0) ≤
          ∑ x : Fin n, (((P false x).erase x) ∩ Tr).card := by
        have hle1 : (∑ y ∈ Tr, ∑ x ∈ Finset.univ.erase y, if y ∈ (P false x).erase x then 1 else 0) ≤
            ∑ y ∈ Tr, ∑ x : Fin n, if y ∈ (P false x).erase x then 1 else 0 := by
          apply Finset.sum_le_sum
          intro y _
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        rw [Finset.sum_comm] at hle1
        have heq1 : (∑ x : Fin n, ∑ y ∈ Tr, if y ∈ (P false x).erase x then 1 else 0) =
            ∑ x : Fin n, (((P false x).erase x) ∩ Tr).card := by
          apply Finset.sum_congr rfl
          intro x _
          rw [← Finset.card_filter]
          congr 1; ext y; simp [and_comm, and_assoc, and_left_comm]
        rwa [heq1] at hle1
      have hB : (∑ y ∈ Tr, ∑ x ∈ Finset.univ.erase y, if x ∈ (P true y).erase y then 1 else 0) =
          ∑ y ∈ Tr, ((P true y).erase y).card := by
        apply Finset.sum_congr rfl
        intro y _
        rw [← Finset.card_filter]
        congr 1; ext x; simp [and_comm]
      rw [hsplit, hB] at h2
      omega
    have hsumA : ∑ x : Fin n, (((P false x).erase x) ∩ Tr).card ≤ n * (2 ^ r - 1) := by
      calc ∑ x : Fin n, (((P false x).erase x) ∩ Tr).card
          ≤ ∑ _x : Fin n, (2 ^ r - 1) := Finset.sum_le_sum (fun x _ => hinter_le x)
        _ = n * (2 ^ r - 1) := by simp
    have hsumB : ∑ y ∈ Tr, ((P true y).erase y).card = Tr.card * (2 ^ h - 1) := by
      calc ∑ y ∈ Tr, ((P true y).erase y).card
          = ∑ _y ∈ Tr, (2 ^ h - 1) := by
            apply Finset.sum_congr rfl
            intro y _
            have := Finset.card_erase_add_one (hdiag true y)
            have := hP_eq true y
            omega
        _ = Tr.card * (2 ^ h - 1) := by simp
    have hmain : Tr.card * (2 ^ h - 1) ≤ n * (2 ^ r - 1) := by
      have hn1 : n - 1 = 2 * (2 ^ h - 1) := by omega
      have h1 : Tr.card * (2 * (2 ^ h - 1)) ≤ n * (2 ^ r - 1) + Tr.card * (2 ^ h - 1) := by
        rw [← hn1, ← hsumB]; omega
      have h2 : Tr.card * (2 * (2 ^ h - 1)) = Tr.card * (2 ^ h - 1) + Tr.card * (2 ^ h - 1) := by ring
      omega
    have hcontra : (2 ^ (r + 1) - 1) * (2 ^ h - 1) ≤ (2 ^ (h + 1) - 1) * (2 ^ r - 1) := by
      have hn' : n = 2 ^ (h + 1) - 1 := by omega
      rw [← hn']
      exact le_trans (Nat.mul_le_mul_right _ hTr_ge) hmain
    have h2r_pos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have h2h_pos : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    have h2r_lt : 2 ^ r < 2 ^ h := Nat.pow_lt_pow_right (by omega) hr.2
    have h2r1 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ]; omega
    zify [h2r_pos, h2h_pos, show 1 ≤ 2 ^ (r + 1) from Nat.one_le_two_pow,
      show 1 ≤ 2 ^ (h + 1) from Nat.one_le_two_pow] at hcontra h2r1 hpow2 h2r_lt
    nlinarith
  let allOdd := (Finset.Ico 1 (h + 1)).biUnion Godd
  let allEven := (Finset.Ico 1 h).biUnion Geven
  have hdisj_odd : (Finset.Ico 1 (h + 1) : Set Nat).PairwiseDisjoint Godd := by
    intro r1 _ r2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j h1 h2
    have e1 := (Finset.mem_filter.mp h1).2.1
    have e2 := (Finset.mem_filter.mp h2).2.1
    exact hne (e1.symm.trans e2)
  have hdisj_even : (Finset.Ico 1 h : Set Nat).PairwiseDisjoint Geven := by
    intro r1 _ r2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j h1 h2
    have e1 := (Finset.mem_filter.mp h1).2.1
    have e2 := (Finset.mem_filter.mp h2).2.1
    exact hne (e1.symm.trans e2)
  have hdisj_oe : Disjoint allOdd allEven := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    rcases Finset.mem_biUnion.mp h1 with ⟨_, _, hj1⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨_, _, hj2⟩
    exact (Finset.mem_filter.mp hj1).2.2 (Finset.mem_filter.mp hj2).2.2
  have hcard_total : allOdd.card + allEven.card ≤ D.size := by
    rw [← Finset.card_union_of_disjoint hdisj_oe]
    simpa using Finset.card_le_univ (allOdd ∪ allEven)
  have hcard_odd : n * h ≤ allOdd.card := by
    rw [Finset.card_biUnion hdisj_odd]
    calc n * h = (Finset.Ico 1 (h + 1)).card * n := by simp; ring
      _ = ∑ _r ∈ Finset.Ico 1 (h + 1), n := by simp
      _ ≤ ∑ r ∈ Finset.Ico 1 (h + 1), (Godd r).card := Finset.sum_le_sum hGodd_lb
  have hcard_even : ∑ r ∈ Finset.Ico 1 h, (2 ^ (h + 1 - r) - 1) ≤ allEven.card := by
    rw [Finset.card_biUnion hdisj_even]
    exact Finset.sum_le_sum hGeven_lb
  have hsum_ev := sum_even_lb h hh2
  omega

end LowerBound

end PEqualNP.Outside.L_lib_1827_aux

theorem PEqualNP.Outside.L_lib_1827 : (∀ n : Nat, 3 ≤ n →
  let fits := fun (M : Bool → Fin n → Finset (Fin n)) =>
    ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)
  let makes := fun (M : Bool → Fin n → Finset (Fin n)) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*n) C ∧
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
    ∀ b i, ∃ w < 2*n+C.size, ∀ l : Fin (2*n),
      (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
        decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0))
  let shallow := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (h : Nat) =>
    ∃ level : Nat → Nat, (∀ w < 2*n, level w = 0) ∧
      ∀ j < C.size, level (2*n+j) ≤ h ∧
        ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2*n+j)
  ∀ h : Nat, 2^h ≤ n → n < 2^(h+1) →
  let M := fun (_ : Bool) (i : Fin n) => Finset.univ.filter (fun j : Fin n => j ≤ i)
  (fits M ∧ ∃ C, makes M C ∧ shallow C (h+1) ∧ C.size ≤ 6*2^(h+1)) ∧
  (2 ≤ h → n+1 = 2^(h+1) → ∀ P D, fits P → makes P D → shallow D h →
    n*h+n ≤ D.size+h+2)) := by
  intro n hn3 fits makes shallow h _ hnh M
  constructor
  · constructor
    · intro i z hne
      by_cases hlt : i ≤ z
      · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_refl i⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩, by simp [hne]⟩
      · have hzi : z ≤ i := le_of_not_ge hlt
        refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzi⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_refl z⟩, by simp [hne.symm]⟩
    · obtain ⟨C, hrb, hallOr, hmk, hsh, hsz⟩ := PEqualNP.Outside.L_lib_1827_aux.upper_bound n h hn3 hnh
      exact ⟨C, ⟨hrb, hallOr, hmk⟩, hsh, hsz⟩
  · intro hh2 hneq P D hfits ⟨hrb, hallOr, hmk⟩ ⟨level, hlev0, hlevG⟩
    exact PEqualNP.Outside.L_lib_1827_aux.lower_bound n h hn3 hh2 hneq P D hfits hrb hallOr hmk
      level hlev0 hlevG
